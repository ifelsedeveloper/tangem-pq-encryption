import { randomBytes } from 'node:crypto';
import { encodePacked, hexToBytes, keccak256, toHex } from 'viem';
import { HDKey } from 'viem/accounts';
import { describe, expect, it, vi } from 'vitest';
import { enrollLocalSigner, pqCardPath, type LocalPqBackend, type PqAccount, type TangemCard } from '../../src/pq/tangem.ts';

const message = new Uint8Array(40).fill(7);
const account: PqAccount = {
    sender: '0x1111111111111111111111111111111111111111',
    chainId: 1n,
    pqKey: new Uint8Array(40).fill(8),
    keyIndex: 3,
};

// Real BIP32 and secp256k1 on disposable keys. Only the PQ backend is a test double.
function fixture() {
    const root = HDKey.fromMasterSeed(randomBytes(32));
    const paths: string[] = [];
    let reply: Uint8Array | undefined;
    let witnessKey: Uint8Array | undefined;
    let signedHash: Uint8Array | undefined;
    const card: TangemCard = {
        async derivePublicKey(path) {
            paths.push(path);
            return root.derive(path).publicKey!;
        },
        async signHash(path, digest) {
            paths.push(path);
            signedHash = digest;
            reply = root.derive(path).sign(digest);
            return reply;
        },
    };
    const complete = vi.fn<LocalPqBackend['complete']>(async (_m, key, approval) => {
        witnessKey = key;
        if (approval !== reply || !approval.some(Boolean)) throw new Error('Missing local witness');
        return new Uint8Array(6772).fill(9);
    });
    const verify = vi.fn<LocalPqBackend['verify']>(() => true);
    return {
        card, paths, backend: { complete, verify },
        digest: () => signedHash,
        wiped: () => reply?.every(x => x === 0) && (witnessKey?.every(x => x === 0) ?? true),
    };
}

describe('local Tangem approval for one PQ account', () => {
    it('pins a hardened key and signs the domain and full 40-byte message without a second hash', async () => {
        const f = fixture();
        const session = await enrollLocalSigner(account, f.card, f.backend);
        const result = await session.sign(message);
        const path = "m/20561'/60'/3'";
        expect(f.paths).toEqual([path, path]);
        const expected = keccak256(encodePacked(
            ['string', 'uint256', 'address', 'bytes', 'bytes'],
            ['Tangem/FORS/v1', account.chainId, account.sender, toHex(account.pqKey), toHex(message)],
        ));
        expect(f.digest()).toEqual(hexToBytes(expected));
        expect(f.backend.verify).toHaveBeenCalledWith(account.pqKey, message, result);
        expect(result.length).toBe(6772);
        expect(f.wiped()).toBe(true);
        expect(JSON.stringify(session)).toBe('{}');
    });

    it.each([-1, 1.5, 2 ** 31, NaN])('rejects invalid index %s', index => {
        expect(() => pqCardPath(index)).toThrow('Invalid PQ key index');
    });

    it('never falls back to the spending key on an unsupported card', async () => {
        const f = fixture();
        f.card.derivePublicKey = vi.fn(async () => { throw new Error('SDK details'); });
        await expect(enrollLocalSigner(account, f.card, f.backend)).rejects.toThrow(/^Cannot enroll dedicated Tangem key$/);
        expect(f.card.derivePublicKey).toHaveBeenCalledTimes(1);
        expect(f.digest()).toBeUndefined();
    });

    it('rejects a different key after enrollment, before touching the PQ engine', async () => {
        const f = fixture();
        const signer = await enrollLocalSigner(account, f.card, f.backend);
        const sign = f.card.signHash;
        f.card.signHash = (_, digest) => sign(pqCardPath(4), digest);
        await expect(signer.sign(message)).rejects.toThrow('Local PQ signing failed');
        expect(f.backend.complete).not.toHaveBeenCalled();
        expect(f.wiped()).toBe(true);
    });

    it('rejects a reply to a different digest, even from the pinned card', async () => {
        const f = fixture();
        const signer = await enrollLocalSigner(account, f.card, f.backend);
        const sign = f.card.signHash;
        f.card.signHash = (path, digest) => sign(path, digest.fill(0));
        await expect(signer.sign(message)).rejects.toThrow('Local PQ signing failed');
        expect(f.backend.complete).not.toHaveBeenCalled();
        expect(f.wiped()).toBe(true);
    });

    it('rejects malformed input before signing and erases malformed card replies', async () => {
        const f = fixture();
        const signer = await enrollLocalSigner(account, f.card, f.backend);
        await expect(signer.sign(message.slice(0, 32))).rejects.toThrow('Invalid byte length');
        expect(f.digest()).toBeUndefined();
        const bad = new Uint8Array(65).fill(1);
        f.card.signHash = async () => bad;
        await expect(signer.sign(message)).rejects.toThrow('Local PQ signing failed');
        expect(bad.every(x => x === 0)).toBe(true);
        expect(f.backend.complete).not.toHaveBeenCalled();
    });

    it('does not export an unverified result or backend errors, and releases the lock on failure', async () => {
        const f = fixture();
        const signer = await enrollLocalSigner(account, f.card, f.backend);
        f.backend.complete.mockRejectedValueOnce(new Error('sensitive SDK details'))
            .mockResolvedValueOnce(null).mockResolvedValueOnce(new Uint8Array(64));
        f.backend.verify.mockReturnValueOnce(false);
        for (let i = 0; i < 4; i++) {
            await expect(signer.sign(message)).rejects.toThrow(/^Local PQ signing failed$/);
            expect(f.wiped()).toBe(true);
        }
        expect(f.backend.verify).toHaveBeenCalledTimes(1);
        await expect(signer.sign(message)).resolves.toHaveLength(6772);
    });

    it('isolates a pending request from mutations, concurrent signing and shared output buffers', async () => {
        const f = fixture();
        const input = message.slice();
        const key = account.pqKey.slice();
        const signer = await enrollLocalSigner({ ...account, pqKey: key }, f.card, f.backend);
        const backing = new Uint8Array(6772 + 64).fill(9);
        f.backend.complete.mockResolvedValueOnce(backing.subarray(64));
        const pending = signer.sign(input);
        input.fill(0);
        key.fill(0);
        await expect(signer.sign(message)).rejects.toThrow('Signing already in progress');
        const result = await pending;
        expect(f.backend.verify).toHaveBeenCalledWith(account.pqKey, message, result);
        expect(result.buffer.byteLength).toBe(6772);
        expect(result.buffer).not.toBe(backing.buffer);
    });
});
