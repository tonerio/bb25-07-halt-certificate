//! Exact arithmetic that agrees with `SevenSpliceSpec.lean` and `SevenCalPrimitives.lean`,
//! without dependencies:
//! - `Ring3`: 21 base-3^18 limbs (`MOD3 = BASE^21 = 3^378`)
//! - `Lo4`: 4 base-3^18 limbs (`MODLO = BASE^4 = 3^72`)
//! - `DecBig`: base-10^9 big unsigned integer for exact `KSTRIDE = 2^235` Kronecker packing
//!   and fast exact decimal formatting.

pub const BASE: u64 = 387_420_489; // 3^18
pub const LIMBS: usize = 21;       // 21 * 18 = 378 trits
pub const LO_LIMBS: usize = 4;     // 4 * 18 = 72 trits

pub const POW3: [u64; 19] = [
    1,
    3,
    9,
    27,
    81,
    243,
    729,
    2_187,
    6_561,
    19_683,
    59_049,
    177_147,
    531_441,
    1_594_323,
    4_782_969,
    14_348_907,
    43_046_721,
    129_140_163,
    387_420_489,
];

/// Exact element of `Z / (3^378 Z)` in 21 base-`3^18` limbs (least-significant first).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Ring3(pub [u64; LIMBS]);

/// Exact element of `Z / (3^72 Z)` in 4 base-`3^18` limbs (least-significant first).
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Lo4(pub [u64; LO_LIMBS]);

impl Lo4 {
    pub const ZERO: Self = Self([0; LO_LIMBS]);

    #[inline]
    pub fn of_ring3(x: Ring3) -> Self {
        Self([x.0[0], x.0[1], x.0[2], x.0[3]])
    }

    #[inline]
    pub fn from_u64(v: u64) -> Self {
        let mut a = [0u64; LO_LIMBS];
        let mut rem = v;
        for limb in &mut a {
            *limb = rem % BASE;
            rem /= BASE;
            if rem == 0 {
                break;
            }
        }
        Self(a)
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; LO_LIMBS];
        let mut carry = 0u64;
        for i in 0..LO_LIMBS {
            let s = self.0[i] + rhs.0[i] + carry;
            if s >= BASE {
                out[i] = s - BASE;
                carry = 1;
            } else {
                out[i] = s;
                carry = 0;
            }
        }
        Self(out)
    }

    #[allow(dead_code)]
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let b = BASE as u128;
        let mut out = [0u64; LO_LIMBS];
        let mut carry = 0u128;
        for i in 0..LO_LIMBS {
            let mut sum = carry;
            for j in 0..=i {
                sum += (self.0[j] as u128) * (rhs.0[i - j] as u128);
            }
            out[i] = (sum % b) as u64;
            carry = sum / b;
        }
        Self(out)
    }

    #[inline]
    pub fn mul_add(self, f: Self, c: Self) -> Self {
        let b = BASE as u128;
        let mut out = [0u64; LO_LIMBS];
        let mut carry = 0u128;
        for i in 0..LO_LIMBS {
            let mut sum = carry + c.0[i] as u128;
            for j in 0..=i {
                sum += (self.0[j] as u128) * (f.0[i - j] as u128);
            }
            out[i] = (sum % b) as u64;
            carry = sum / b;
        }
        Self(out)
    }

    /// Extract trit at index `depth` (0 <= depth < 72).
    #[inline]
    pub fn trit(self, depth: usize) -> u64 {
        let limb = depth / 18;
        let pos = depth % 18;
        (self.0[limb] / POW3[pos]) % 3
    }

    /// Check if `self % 3^depth == 0` (0 <= depth <= 72).
    #[inline]
    pub fn is_zero_mod_pow3(self, depth: usize) -> bool {
        let full = depth / 18;
        let rem = depth % 18;
        for i in 0..full {
            if self.0[i] != 0 {
                return false;
            }
        }
        rem == 0 || self.0[full] % POW3[rem] == 0
    }

    pub fn to_dec_big(self) -> DecBig {
        let mut acc = DecBig::zero();
        for &limb in self.0.iter().rev() {
            acc.mul_u64_add(BASE, limb);
        }
        acc
    }
}

impl Ring3 {
    pub const ZERO: Self = Self([0; LIMBS]);
    pub const ONE: Self = {
        let mut a = [0u64; LIMBS];
        a[0] = 1;
        Self(a)
    };

    #[inline]
    pub fn from_u64(mut v: u64) -> Self {
        let mut a = [0u64; LIMBS];
        for limb in &mut a {
            *limb = v % BASE;
            v /= BASE;
            if v == 0 {
                break;
            }
        }
        Self(a)
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u64; LIMBS];
        let mut carry = 0u64;
        for i in 0..LIMBS {
            let s = self.0[i] + rhs.0[i] + carry;
            if s >= BASE {
                out[i] = s - BASE;
                carry = 1;
            } else {
                out[i] = s;
                carry = 0;
            }
        }
        Self(out)
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        let mut out = [0u64; LIMBS];
        let mut borrow = 0u64;
        for i in 0..LIMBS {
            let need = rhs.0[i] + borrow;
            if self.0[i] >= need {
                out[i] = self.0[i] - need;
                borrow = 0;
            } else {
                out[i] = self.0[i] + BASE - need;
                borrow = 1;
            }
        }
        Self(out)
    }

    #[inline]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline]
    pub fn mul_small(self, k: u64) -> Self {
        let b = BASE as u128;
        let mut out = [0u64; LIMBS];
        let mut carry = 0u128;
        for i in 0..LIMBS {
            let s = (self.0[i] as u128) * (k as u128) + carry;
            out[i] = (s % b) as u64;
            carry = s / b;
        }
        Self(out)
    }

    #[allow(dead_code)]
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let b = BASE as u128;
        let mut out = [0u64; LIMBS];
        let mut carry = 0u128;
        for i in 0..LIMBS {
            let mut sum = carry;
            for j in 0..=i {
                sum += (self.0[j] as u128) * (rhs.0[i - j] as u128);
            }
            out[i] = (sum % b) as u64;
            carry = sum / b;
        }
        Self(out)
    }

    pub fn pow2(mut exp: u64) -> Self {
        let mut base = Self::from_u64(2);
        let mut acc = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                acc = acc.mul(base);
            }
            exp >>= 1;
            if exp > 0 {
                base = base.mul(base);
            }
        }
        acc
    }

    #[inline]
    pub fn is_zero_mod_pow3(self, trits: usize) -> bool {
        let full = trits / 18;
        let rem = trits % 18;
        for i in 0..full.min(LIMBS) {
            if self.0[i] != 0 {
                return false;
            }
        }
        rem == 0 || full >= LIMBS || self.0[full] % POW3[rem] == 0
    }

    #[inline]
    pub fn equiv_mod_pow3(self, rhs: Self, trits: usize) -> bool {
        self.sub(rhs).is_zero_mod_pow3(trits)
    }

    #[inline]
    pub fn lo4(self) -> Lo4 {
        Lo4::of_ring3(self)
    }

    /// Multiply by `3^d` (trit shift left by `d`, mod `3^378`).
    pub fn mul_pow3(self, d: usize) -> Self {
        let limb_shift = d / 18;
        let trit_shift = d % 18;
        if limb_shift >= LIMBS {
            return Self::ZERO;
        }
        let mut tmp = [0u64; LIMBS];
        for i in (limb_shift..LIMBS).rev() {
            tmp[i] = self.0[i - limb_shift];
        }
        Self(tmp).mul_small(POW3[trit_shift])
    }

    pub fn to_dec_string(self) -> String {
        let mut acc = DecBig::zero();
        for &limb in self.0.iter().rev() {
            acc.mul_u64_add(BASE, limb);
        }
        acc.to_string()
    }
}

/// Exact unsigned big integer in base `10^9` (least-significant digit first).
/// Makes decimal formatting instant and `packS` exact for `KSTRIDE = 2^235`.
const DEC_BASE: u64 = 1_000_000_000;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DecBig {
    limbs: Vec<u32>,
}

impl DecBig {
    pub fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    pub fn from_u64(mut v: u64) -> Self {
        let mut limbs = Vec::new();
        while v > 0 {
            limbs.push((v % DEC_BASE) as u32);
            v /= DEC_BASE;
        }
        Self { limbs }
    }

    pub fn mul_u64_add(&mut self, factor: u64, addend: u64) {
        let mut carry = addend as u128;
        let f = factor as u128;
        let b = DEC_BASE as u128;
        for d in &mut self.limbs {
            let v = (*d as u128) * f + carry;
            *d = (v % b) as u32;
            carry = v / b;
        }
        while carry > 0 {
            self.limbs.push((carry % b) as u32);
            carry /= b;
        }
    }

    pub fn add_assign(&mut self, rhs: &Self) {
        let n = self.limbs.len().max(rhs.limbs.len());
        self.limbs.resize(n, 0);
        let mut carry = 0u64;
        for i in 0..n {
            let r = if i < rhs.limbs.len() { rhs.limbs[i] as u64 } else { 0 };
            let s = self.limbs[i] as u64 + r + carry;
            if s >= DEC_BASE {
                self.limbs[i] = (s - DEC_BASE) as u32;
                carry = 1;
            } else {
                self.limbs[i] = s as u32;
                carry = 0;
            }
        }
        if carry > 0 {
            self.limbs.push(carry as u32);
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        if self.limbs.is_empty() || rhs.limbs.is_empty() {
            return Self::zero();
        }
        let mut out = vec![0u64; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let a64 = a as u64;
            let mut carry = 0u64;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let s = out[i + j] + a64 * (b as u64) + carry;
                out[i + j] = s % DEC_BASE;
                carry = s / DEC_BASE;
            }
            let mut idx = i + rhs.limbs.len();
            while carry > 0 {
                let s = out[idx] + carry;
                out[idx] = s % DEC_BASE;
                carry = s / DEC_BASE;
                idx += 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        Self {
            limbs: out.into_iter().map(|x| x as u32).collect(),
        }
    }

    pub fn pow2(exp: u32) -> Self {
        let mut acc = Self::from_u64(1);
        let mut rem = exp;
        while rem >= 30 {
            acc.mul_u64_add(1u64 << 30, 0);
            rem -= 30;
        }
        if rem > 0 {
            acc.mul_u64_add(1u64 << rem, 0);
        }
        acc
    }

    pub fn to_string(&self) -> String {
        if self.limbs.is_empty() {
            return "0".to_string();
        }
        let mut s = String::with_capacity(self.limbs.len() * 9);
        let last = self.limbs.len() - 1;
        s.push_str(&self.limbs[last].to_string());
        for i in (0..last).rev() {
            let d = self.limbs[i];
            let chunk = format!("{d:09}");
            s.push_str(&chunk);
        }
        s
    }
}

/// Precomputed powers `KSTRIDE^k = (2^235)^k` for `k = 0..=24`.
pub struct StridePows {
    pub pows: Vec<DecBig>,
}

impl StridePows {
    pub fn new() -> Self {
        let kstride = DecBig::pow2(235);
        assert_eq!(
            kstride.to_string(),
            "55213970774324510299478046898216203619608871777363092441300193790394368"
        );
        let mut pows = Vec::with_capacity(25);
        let mut cur = DecBig::from_u64(1);
        for _ in 0..=24 {
            pows.push(cur.clone());
            cur = cur.mul(&kstride);
        }
        Self { pows }
    }

    #[cfg(test)]
    pub fn pow_count(&self) -> usize {
        self.pows.len()
    }

    pub fn pack_taps(&self, taps: &[Lo4]) -> String {
        let mut acc = DecBig::zero();
        for (k, &t) in taps.iter().enumerate() {
            let tb = t.to_dec_big();
            let term = tb.mul(&self.pows[k]);
            acc.add_assign(&term);
        }
        acc.to_string()
    }
}

pub fn sanity_check_constants() {
    // MOD3 = BASE^21
    let mut m3 = DecBig::from_u64(1);
    for _ in 0..21 {
        m3.mul_u64_add(BASE, 0);
    }
    assert_eq!(
        m3.to_string(),
        "2248196586272044059213853793611548797861625119632120060285731800677963702203390889858568718333526752332901198907548842668747559086663107287625721818070915638085147532143687888829289"
    );
    // MODLO = BASE^4
    let mut mlo = DecBig::from_u64(1);
    for _ in 0..4 {
        mlo.mul_u64_add(BASE, 0);
    }
    assert_eq!(mlo.to_string(), "22528399544939174411840147874772641");
    // Check Ring3::ZERO.sub(Ring3::ONE) + 1 == 0
    let neg1 = Ring3::ZERO.sub(Ring3::ONE);
    assert_eq!(neg1.add(Ring3::ONE), Ring3::ZERO);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constants_agree_with_the_lean_literals() {
        sanity_check_constants();
        let _ = StridePows::new();
    }

    #[test]
    fn pow2_agrees_in_both_representations() {
        for e in [0u32, 1, 29, 30, 31, 235, 599] {
            assert_eq!(Ring3::pow2(e as u64).to_dec_string(), DecBig::pow2(e).to_string(), "2^{e}");
        }
    }

    #[test]
    fn pow2_wraps_modulo_3_pow_378() {
        // 3^378 < 2^600, so 2^600 is reduced.
        let big = DecBig::pow2(600).to_string();
        let reduced = Ring3::pow2(600).to_dec_string();
        assert_ne!(big, reduced);
        assert!(reduced.len() <= 181);
    }

    #[test]
    fn add_sub_are_inverse_and_wrap() {
        let x = Ring3::pow2(300);
        let y = Ring3::from_u64(123_456_789_012);
        assert_eq!(x.add(y).sub(y), x);
        assert_eq!(Ring3::ZERO.sub(Ring3::ONE).add(Ring3::ONE), Ring3::ZERO);
        assert_eq!(x.double(), x.add(x));
    }

    #[test]
    fn mul_pow3_shifts_trits() {
        let five = Ring3::from_u64(5);
        assert_eq!(five.mul_pow3(20).to_dec_string(), (5u64 * 3u64.pow(20)).to_string());
        assert_eq!(five.mul_pow3(0), five);
        assert_eq!(five.mul_pow3(378), Ring3::ZERO);
    }

    #[test]
    fn divisibility_by_powers_of_three() {
        let x = Ring3::from_u64(7).mul_pow3(40);
        assert!(x.is_zero_mod_pow3(40));
        assert!(!x.is_zero_mod_pow3(41));
        assert!(Ring3::ZERO.is_zero_mod_pow3(378));
        let a = Ring3::from_u64(10);
        assert!(a.equiv_mod_pow3(Ring3::from_u64(10 + 3u64.pow(5)), 5));
        assert!(!a.equiv_mod_pow3(Ring3::from_u64(10 + 3u64.pow(5)), 6));
    }

    #[test]
    fn lo4_trits() {
        // 5 = 12 in base 3 (least significant trit first: 2, 1)
        let v = Lo4::from_u64(5);
        assert_eq!((v.trit(0), v.trit(1), v.trit(2)), (2, 1, 0));
        assert!(v.is_zero_mod_pow3(0));
        assert!(!v.is_zero_mod_pow3(1));
        assert_eq!(v.add(Lo4::from_u64(4)).to_dec_big().to_string(), "9");
    }

    #[test]
    fn packing_uses_the_kronecker_stride() {
        let sp = StridePows::new();
        let taps = [Lo4::from_u64(7), Lo4::from_u64(11)];
        let want = {
            let mut acc = DecBig::from_u64(11).mul(&DecBig::pow2(235));
            acc.add_assign(&DecBig::from_u64(7));
            acc.to_string()
        };
        assert_eq!(sp.pack_taps(&taps), want);
        assert_eq!(sp.pow_count(), 25);
    }

    #[test]
    fn decimal_formatting_pads_inner_limbs() {
        let mut x = DecBig::from_u64(1);
        x.mul_u64_add(1_000_000_000, 5);
        assert_eq!(x.to_string(), "1000000005");
        assert_eq!(DecBig::zero().to_string(), "0");
    }
}
