import { secp256k1 } from '@noble/curves/secp256k1';
import { concatBytes, hexToBytes, isAddress, keccak256, numberToBytes, stringToBytes, type Address } from 'viem';

// Research profile from lean/OneAccount.lean. Not an Ethereum or Tangem path standard.
const TAG = stringToBytes('Tangem/FORS/v1');
const SIGNATURE_BYTES = 6772;

export interface PqAccount {
    chainId: bigint;
    sender: Address;
    pqKey: Uint8Array;
    keyIndex: number;
}

/** Local NFC adapter bound to one secp256k1 wallet. Never export the root key.
 * Return fresh, owned buffers: a compressed public key and a raw r || s reply. */
export interface TangemCard {
    derivePublicKey(path: string): Promise<Uint8Array>;
    signHash(path: string, digest: Uint8Array): Promise<Uint8Array>;
}

/** Trusted, on-device code only. No RPC, persistence or telemetry. The phone
 * share lives in the backend. Borrowed witness buffers expire after complete. */
export interface LocalPqBackend {
    complete(message: Uint8Array, cardKey: Uint8Array, reply: Uint8Array): Promise<Uint8Array | null>;
    verify(pqKey: Uint8Array, message: Uint8Array, signature: Uint8Array): boolean;
}

export function pqCardPath(index: number): string {
    if (!Number.isSafeInteger(index) || index < 0 || index >= 2 ** 31) throw new Error('Invalid PQ key index');
    // 0x5051 = "PQ". All three components are hardened. No fallback to an ETH spending key.
    return `m/20561'/60'/${index}'`;
}

function bytes(value: Uint8Array, length: number): Uint8Array {
    if (!(value instanceof Uint8Array) || value.length !== length) throw new Error('Invalid byte length');
    // Buffer.slice() can retain the original backing store, including unrelated bytes.
    return Uint8Array.from(value);
}

/** In-memory enrollment, not a persistent wallet. The returned object has no
 * public card metadata. Keep it for the account lifetime; never re-enroll per tap. */
export async function enrollLocalSigner(account: PqAccount, card: TangemCard, backend: LocalPqBackend) {
    const path = pqCardPath(account.keyIndex);
    if (account.chainId <= 0n || account.chainId >= 1n << 256n || !isAddress(account.sender)) {
        throw new Error('Invalid PQ account');
    }
    if (typeof backend?.complete !== 'function' || typeof backend.verify !== 'function') {
        throw new Error('Local PQ backend required');
    }
    const pqKey = bytes(account.pqKey, 40);
    const domain = concatBytes([TAG, numberToBytes(account.chainId, { size: 32 }), hexToBytes(account.sender), pqKey]);
    const cardKey = await pinCardKey(card, path);
    let busy = false;

    return {
        /** Input: canonical 40-byte signing hash, already binding the transaction nonce.
         * Output: only a locally verified, detached leanSPHINCS signature. */
        async sign(signingHash: Uint8Array): Promise<Uint8Array> {
            if (busy) throw new Error('Signing already in progress');
            const message = bytes(signingHash, 40);
            const digest = keccak256(concatBytes([domain, message]), 'bytes');
            busy = true;
            try {
                const signature = await completeOnDevice(card, path, cardKey, digest, message, backend);
                if (backend.verify(pqKey.slice(), message.slice(), signature.slice()) !== true) {
                    throw new Error();
                }
                return signature;
            } catch {
                // SDK/backend exceptions may contain local card material. Never forward them.
                throw new Error('Local PQ signing failed');
            } finally {
                busy = false;
            }
        },
    };
}

async function pinCardKey(card: TangemCard, path: string): Promise<Uint8Array> {
    try {
        const key = bytes(await card.derivePublicKey(path), 33);
        secp256k1.ProjectivePoint.fromHex(key).assertValidity();
        return key;
    } catch {
        throw new Error('Cannot enroll dedicated Tangem key');
    }
}

async function completeOnDevice(
    card: TangemCard, path: string, cardKey: Uint8Array, digest: Uint8Array,
    message: Uint8Array, backend: LocalPqBackend,
): Promise<Uint8Array> {
    const reply = await card.signHash(path, digest.slice());
    const localKey = cardKey.slice();
    try {
        // This is a card response, not an EIP-2098 signature or an Ethereum transaction.
        if (!(reply instanceof Uint8Array) || reply.length !== 64 ||
            !secp256k1.verify(reply, digest, cardKey, { format: 'compact', prehash: false, lowS: false })) {
            throw new Error();
        }
        const result = await backend.complete(message.slice(), localKey, reply);
        if (!result) throw new Error();
        return bytes(result, SIGNATURE_BYTES);
    } finally {
        if (reply instanceof Uint8Array) reply.fill(0);
        localKey.fill(0);
    }
}
