import { execFileSync, spawn } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import { once } from 'node:events';
import { HDKey } from 'viem/accounts';
import { expect, it } from 'vitest';
import { enrollLocalSigner, pqCardPath, type LocalPqBackend, type TangemCard } from '../../src/pq/tangem.ts';

const fixture = 'lean/.lake/build/bin/testBackend';

// Test-only binary protocol. Nothing in the application spawns this simulator.
it('signs distinct forests through one enrollment and checks both factors inside Lean', async () => {
    const root = HDKey.fromMasterSeed(randomBytes(32));
    const keyIndex = 3;
    const pinned = root.derive(pqCardPath(keyIndex)).publicKey!;
    const phone = randomBytes(32);
    const card: TangemCard = {
        async derivePublicKey(path) { return root.derive(path).publicKey!; },
        async signHash(path, digest) { return root.derive(path).sign(digest); },
    };
    const proc = spawn(fixture, ['fixture'], { stdio: ['pipe', 'pipe', 'inherit'] });
    const closed = once(proc, 'close');
    const stream = proc.stdout[Symbol.asyncIterator]();
    let buffer = Buffer.alloc(0);
    async function read(size: number) {
        while (buffer.length < size) {
            const next = await stream.next();
            if (next.done) throw new Error('Unexpected end of fixture response');
            buffer = Buffer.concat([buffer, next.value]);
        }
        const result = buffer.subarray(0, size);
        buffer = buffer.subarray(size);
        return result;
    }
    try {
        proc.stdin.write(Buffer.concat([pinned, phone]));
        const pqKey = await read(40);
        expect(pqKey.toString('hex')).toBe('4b63438300850703518aa350eae47e8f786ec3f6759fa3bee2fadfab29a18c6a067d5ec9a48c4e48');
        const backend: LocalPqBackend = {
            async complete(message, cardKey, reply) {
                expect(cardKey).toEqual(pinned);
                proc.stdin.write(Buffer.concat([message, phone, reply]));
                return (await read(1))[0] === 1 ? read(6772) : null;
            },
            verify(pk, message, signature) {
                return execFileSync(fixture, ['verify'], {
                    input: Buffer.concat([pk, message, signature]),
                }).equals(Buffer.from([1]));
            },
        };
        const signer = await enrollLocalSigner({
            chainId: 1n, sender: '0x1111111111111111111111111111111111111111', pqKey, keyIndex,
        }, card, backend);
        const first = Uint8Array.from({ length: 40 }, (_, i) => 0xa0 + i);
        const second = new Uint8Array(40);
        second.set([0x6b, 0xc9], 38);
        const digest = (data: Uint8Array) => createHash('shake256', { outputLength: 32 }).update(data).digest('hex');
        const sig = await signer.sign(first);
        expect(digest(sig)).toBe('61d35520260ceebe5bd63bc42d7e5f820aa269dfff1015b1d84350132e9478d5');
        expect(backend.verify(pqKey, second, sig)).toBe(false);
        phone[0] ^= 1;
        await expect(signer.sign(second)).rejects.toThrow('Local PQ signing failed');
        phone[0] ^= 1;
        // Submit a bad approval directly to the inner check, bypassing the adapter only in this test.
        expect(await backend.complete(second, pinned, new Uint8Array(64))).toBeNull();
        expect(digest(await signer.sign(second))).toBe('a4d1392161bf8bba27af19367b850cf92471643d7d3c6fa1ccc87853720e4132');
        expect(await signer.sign(first)).toEqual(sig);
    } finally {
        phone.fill(0);
        proc.stdin.end();
        await closed;
    }
}, 30_000);
