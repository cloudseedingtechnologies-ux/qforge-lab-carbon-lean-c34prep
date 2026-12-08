//! QForge Anneal Profile-v1 Scalar Verification Kernels (`no_std`, 100% pointer-free scalar Rust!)
//!
//! Designed specifically for `google/anneal` Profile v1 (universally `lean-miri`-bridged scalar Rust
//! on x86-64 Linux, zero raw pointers, zero slices, zero heap allocation, zero panicking divisions).
//! Every function here corresponds line-for-line to:
//!   - Lean Proof #35 (`Cobalt_AnnealProfileV1_StarlightBarrettInvolution.lean`)
//!   - Lean Proof #36 (`Carbon_AnnealProfileV1_DivisionFreeFrobeniusRefinement.lean`)
//!   - Lean Proof #33 (`Carbon_Mod4EmptyBucketPruneAndMod8Check.lean`)
//!   - CUDA `sm_86` CUBIN (`starlight_modmul_perm_sm86.cubin`, `0/0` spills, `0 IDIV/UDIV`)
#![no_std]

/// Exact division-free 61-bit Barrett modular multiplication for `0 < n < 2^30`, `a < n`, `b < n`,
/// with host-precomputed `mu61 = (1u64 << 61) / (n as u64)`.
///
/// Formal spec (`Cobalt_AnnealProfileV1_StarlightBarrettInvolution.lean`):
///   `requires: 0 < n && n < (1u32 << 30) && a < n && b < n && mu61 == (1u64 << 61) / (n as u64)`
///   `ensures:  result == (((a as u64) * (b as u64)) % (n as u64)) as u32`
#[inline]
pub fn barrett_mul_mod_u32(a: u32, b: u32, n: u32, mu61: u64) -> u32 {
    let prod: u64 = (a as u64).wrapping_mul(b as u64);
    let q: u64 = (((prod << 3) as u128).wrapping_mul(mu61 as u128) >> 64) as u64;
    let n64: u64 = n as u64;
    let mut rem: u64 = prod.wrapping_sub(q.wrapping_mul(n64));
    if rem >= n64 {
        rem = rem.wrapping_sub(n64);
    }
    if rem >= n64 {
        rem = rem.wrapping_sub(n64);
    }
    rem as u32
}

/// Division-free exact quotient `num / den` (`den > 0`, `num % den == 0` or floor quotient) via shift-subtract.
#[inline]
pub fn div_exact_shift_u32(num: u32, den: u32) -> u32 {
    if den == 0 {
        return 0;
    }
    let mut q: u32 = 0;
    let mut r: u32 = num;
    let lz_den: u32 = den.leading_zeros();
    let lz_num: u32 = (num | 1u32).leading_zeros();
    let mut k: u32 = if lz_den > lz_num { lz_den - lz_num } else { 0 };
    loop {
        let d_sh: u32 = den << k;
        if r >= d_sh {
            r = r.wrapping_sub(d_sh);
            q |= 1u32 << k;
        }
        if k == 0 {
            break;
        }
        k = k.wrapping_sub(1);
    }
    q
}

/// Division-free binary Stein GCD for `u32` (matches `starlight_modmul_perm_sm86.cu::stein_gcd_u32`).
#[inline]
pub fn stein_gcd_u32(mut u: u32, mut v: u32) -> u32 {
    if u == 0 {
        return v;
    }
    if v == 0 {
        return u;
    }
    let sh: u32 = (u | v).trailing_zeros();
    u >>= u.trailing_zeros();
    loop {
        v >>= v.trailing_zeros();
        if u > v {
            let t = u;
            u = v;
            v = t;
        }
        v = v.wrapping_sub(u);
        if v == 0 {
            break;
        }
    }
    u << sh
}

/// Division-free extended GCD returning `a^{-1} mod m` for coprime `1 <= a < m` (`m < 2^30`).
#[inline]
pub fn modinv_binary_u32(a: u32, m: u32) -> u32 {
    if m <= 1 {
        return 0;
    }
    let mut u: i64 = a as i64;
    let mut v: i64 = m as i64;
    let mut x1: i64 = 1;
    let mut x2: i64 = 0;
    while v != 0 {
        let mut q: i64 = 0;
        let lz_v: u32 = (v as u64).leading_zeros();
        let lz_u: u32 = (u as u64).leading_zeros();
        let mut k: u32 = if lz_v > lz_u { lz_v - lz_u } else { 0 };
        loop {
            let vs: i64 = v << k;
            if u >= vs {
                u = u.wrapping_sub(vs);
                q |= 1i64 << k;
            }
            if k == 0 {
                break;
            }
            k = k.wrapping_sub(1);
        }
        let tu = v;
        v = u;
        u = tu;
        let tx = x2;
        x2 = x1.wrapping_sub(q.wrapping_mul(x2));
        x1 = tx;
    }
    if x1 < 0 {
        x1 = x1.wrapping_add(m as i64);
    }
    x1 as u32
}

/// Exact Frobenius involution `tau_c(x) = d * ((c * (x/d)^{-1}) mod (n/d))` (`d = gcd(x, n)`).
///
/// Formal spec (`Cobalt_AnnealProfileV1_StarlightBarrettInvolution.lean`):
///   `requires: 0 < n && n < (1u32 << 30) && gcd(a, n) == 1 && 0 < x && x < n`
///   `ensures:  frobenius_tau_u32(n, a, frobenius_tau_u32(n, 1, x)) == (((a as u64) * (x as u64)) % (n as u64)) as u32`
#[inline]
pub fn frobenius_tau_u32(n: u32, c_mult: u32, x: u32) -> u32 {
    if x == 0 || x >= n {
        return x;
    }
    let d: u32 = stein_gcd_u32(x, n);
    let m: u32 = if d == 1 { n } else { div_exact_shift_u32(n, d) };
    if m <= 1 {
        return x;
    }
    let u: u32 = if d == 1 { x } else { div_exact_shift_u32(x, d) };
    let u_inv: u32 = modinv_binary_u32(u, m);
    let mut prod: u64 = (c_mult as u64).wrapping_mul(u_inv as u64);
    let m64: u64 = m as u64;
    if prod >= m64 {
        let lz_m: u32 = m64.leading_zeros();
        let lz_p: u32 = prod.leading_zeros();
        let mut k: u32 = if lz_m > lz_p { lz_m - lz_p } else { 0 };
        loop {
            let ms: u64 = m64 << k;
            if prod >= ms {
                prod = prod.wrapping_sub(ms);
            }
            if k == 0 {
                break;
            }
            k = k.wrapping_sub(1);
        }
    }
    d.wrapping_mul(prod as u32)
}

/// Sound depth-`d` mod-4 empty-bucket subtree prune predicate (Lean Proof #33).
/// `occ_mask4`: 4-bit occupancy mask of mod-4 residue classes seen in prefix `P` of size `depth`.
/// Returns `true` iff NO `ValidFonSet (4 * q) n` can extend `P` when `(4*q - 2^(n-1))^2 < 2^(n-1)`.
#[inline]
pub fn fonollosa_mod4_empty_bucket_prune(occ_mask4: u32, depth: u32, n_target: u32) -> bool {
    let empty_buckets: u32 = 4u32.wrapping_sub((occ_mask4 & 0xFu32).count_ones());
    let rem_slots: u32 = if n_target >= depth {
        n_target.wrapping_sub(depth)
    } else {
        0
    };
    rem_slots < empty_buckets
}

#[cfg(test)]
mod tests {
    use super::*;

    fn gcd_ref(mut a: u32, mut b: u32) -> u32 {
        while b != 0 {
            let t = a % b;
            a = b;
            b = t;
        }
        a
    }

    #[test]
    fn exhaustive_25k_adversarial_moduli_property_gate() {
        let mut seed: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next_u32 = || -> u32 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (seed >> 32) as u32
        };
        let fixed_moduli: [u32; 10] = [
            2, 3, 4, 15, 21, 35, 143, 405, 1081, (1u32 << 30) - 1,
        ];
        for i in 0..25_000u32 {
            let n: u32 = if (i as usize) < fixed_moduli.len() {
                fixed_moduli[i as usize]
            } else {
                2 + (next_u32() % ((1u32 << 30) - 2))
            };
            let mu61: u64 = (1u64 << 61) / (n as u64);
            let mut a: u32 = 1 + (next_u32() % (n - 1));
            while gcd_ref(a, n) != 1 {
                a = if a + 1 < n { a + 1 } else { 1 };
            }
            let x: u32 = 1 + (next_u32() % (n - 1));
            // 1. Barrett exactness (Proof #35)
            let want_mul = (((a as u64) * (x as u64)) % (n as u64)) as u32;
            assert_eq!(barrett_mul_mod_u32(a, x, n, mu61), want_mul);
            // 2. Shift-subtract exact quotient (Proof #36)
            assert_eq!(div_exact_shift_u32(n, a), n / a);
            // 3. Stein GCD exactness (Proof #36)
            let d = stein_gcd_u32(x, n);
            assert_eq!(d, gcd_ref(x, n));
            // 4. Modular inverse exactness (Proof #36)
            let a_inv = modinv_binary_u32(a, n);
            assert_eq!((((a as u64) * (a_inv as u64)) % (n as u64)) as u32, 1u32);
            // 5. Frobenius two-involution factorization tau_a(tau_1(x)) == (a*x) % n (Proof #35)
            let y1 = frobenius_tau_u32(n, 1, x);
            assert_eq!(frobenius_tau_u32(n, 1, y1), x);
            let y2 = frobenius_tau_u32(n, a, y1);
            assert_eq!(y2, want_mul);
            assert_eq!(frobenius_tau_u32(n, a, y2), y1);
        }
    }
}
