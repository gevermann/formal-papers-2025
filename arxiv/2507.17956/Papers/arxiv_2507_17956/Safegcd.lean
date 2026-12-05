module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell O'Connor, Andrew Poelstra, "Formal
   Verification of the Safegcd Implementation", arXiv:2507.17956,
   https://arxiv.org/abs/2507.17956. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17956.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import Mathlib.Data.Int.GCD
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# High-Level Safegcd Theory, Transition Matrices, and Section 7.1 "Close Call" Bounds

This module formalizes the mathematical properties of the Bernstein–Yang safegcd algorithm and its
batched 2×2 transition matrices from Sections 1, 2, 4, 6.1, and 7.1 of *Formal Verification of the
Safegcd Implementation* (`arXiv:2507.17956`).

## Main results

* `divstep_odd_f`, `divstepN_odd_f`: `f` remains odd in every iteration (Section 1, Figure 1).
* `divstep_gcd`, `divstepN_gcd`, `divstepN_natAbs_f_eq_gcd`: `gcd(f, g)` is invariant and equals
  `|f|` once `g = 0` (Section 1).
* `divstepN_fixed_of_g_eq_zero`: constant-time padding invariance once `g = 0` (Section 1).
* `bezout_identity`, `bezout_modInv`: Bézout relation and modular inverse (Figure 2).
* `fermat_little_theorem`, `fermat_modular_inverse`: Fermat's little theorem and modular inverse
  for prime moduli, referencing `Mathlib` and `CslibFrontier` (Section 2, Figure 3).
* `transN_apply`, `transN_det`, `transN_congr_mod_pow`: batched transition-matrix linearity,
  determinant `2^n`, and dependence on the lowest `n` bits (Section 4, Appendix B).
* `transN_l1_bounds`, `transN_sum_gt_neg_pow`: the `L¹` bounds `|u| + |v| ≤ 2^n`, `|q| + |r| ≤ 2^n`
  and the refined "close call" bounds `-2^n < u + v`, `-2^n < q + r` (Section 7.1).
* `divstepN_preserves_twos_complement_range`, `divstepN_preserves_mod_range`: preservation of the
  asymmetric two's-complement interval `[-M, M)` (preventing the Section 7.1 signed62 overflow
  scenario) and of the modular bounds `-m < f ≤ m`, `-m < g < m` (Figure 14).
* `divstepN_of_dvd_g`, `divstepN_nonpos_batch`, `divstepN_pos_odd_batch`: multi-step batching
  identities used to verify `secp256k1_modinv64_divsteps_62_var` (Section 6.1, Figure 9, Figure 13).
-/

public section

namespace Papers.arxiv_2507_17956

/-! ### Section 1 & 2: High-Level Safegcd Invariants, Bézout, and Fermat's Little Theorem -/

/-- A single `divstep` preserves oddness of `f` (Section 1, Figure 1). -/
theorem divstep_odd_f {s : DivstepState} (hf : Odd s.f) : Odd (divstep s).f := by
  by_cases hg : Odd s.g
  · by_cases hd : 0 < s.delta
    · rw [divstep_of_pos_odd hd hg]; exact hg
    · rw [divstep_of_nonpos_odd (by omega) hg]; exact hf
  · rw [divstep_of_even (Int.not_odd_iff_even.mp hg)]; exact hf

/-- Iterated `divstepN` preserves oddness of `f` (Section 1, Figure 1). -/
theorem divstepN_odd_f (n : ℕ) {s : DivstepState} (hf : Odd s.f) : Odd (divstepN n s).f := by
  induction n with
  | zero => simpa using hf
  | succ k ih => rw [divstepN_succ]; exact divstep_odd_f ih

private theorem int_gcd_two_mul_right_of_odd {a b : ℤ} (ha : Odd a) :
    Int.gcd a (2 * b) = Int.gcd a b := by
  have hcop : Nat.Coprime 2 a.natAbs := by
    rw [Nat.coprime_two_left]
    rcases ha with ⟨k, rfl⟩
    exact Nat.odd_iff.mpr (by omega)
  simp only [Int.gcd, Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl]
  rw [Nat.gcd_comm a.natAbs (2 * b.natAbs), hcop.gcd_mul_left_cancel b.natAbs, Nat.gcd_comm]

/-- A single `divstep` preserves `gcd(f, g)` when `f` is odd (Section 1). -/
theorem divstep_gcd {s : DivstepState} (hf : Odd s.f) :
    Int.gcd (divstep s).f (divstep s).g = Int.gcd s.f s.g := by
  by_cases hg : Odd s.g
  · by_cases hd : 0 < s.delta
    · rw [divstep_of_pos_odd hd hg]
      have heven : (s.g - s.f) % 2 = 0 := by
        have h1 := Int.odd_iff.mp hf
        have h2 := Int.odd_iff.mp hg
        omega
      have hmul : 2 * ((s.g - s.f) / 2) = s.g - s.f := by omega
      rw [← int_gcd_two_mul_right_of_odd hg, hmul]
      have hsub : Int.gcd s.g (s.g - s.f) = Int.gcd s.g (-s.f) := by
        simp [sub_eq_add_neg]
      rw [hsub, Int.gcd_neg, Int.gcd_comm]
    · rw [divstep_of_nonpos_odd (by omega) hg]
      have heven : (s.g + s.f) % 2 = 0 := by
        have h1 := Int.odd_iff.mp hf
        have h2 := Int.odd_iff.mp hg
        omega
      have hmul : 2 * ((s.g + s.f) / 2) = s.g + s.f := by omega
      rw [← int_gcd_two_mul_right_of_odd hf, hmul]
      exact Int.gcd_add_self_right s.f s.g
  · have hev : Even s.g := Int.not_odd_iff_even.mp hg
    rw [divstep_of_even hev]
    have hmul : 2 * (s.g / 2) = s.g := by
      have h2 := Int.even_iff.mp hev
      omega
    rw [← int_gcd_two_mul_right_of_odd hf, hmul]

/-- Iterated `divstepN` preserves `gcd(f, g)` when `f` is odd (Section 1). -/
theorem divstepN_gcd (n : ℕ) {s : DivstepState} (hf : Odd s.f) :
    Int.gcd (divstepN n s).f (divstepN n s).g = Int.gcd s.f s.g := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [divstepN_succ, divstep_gcd (divstepN_odd_f k hf), ih]

/-- Once `g = 0`, `divstep` fixes `(f, g)` and increments `delta` (Section 1 constant-time
property). -/
theorem divstep_of_g_eq_zero {s : DivstepState} (hg : s.g = 0) :
    divstep s = ⟨s.delta + 1, s.f, 0⟩ := by
  have hev : Even s.g := by rw [hg]; exact ⟨0, rfl⟩
  rw [divstep_of_even hev, hg]
  ext <;> simp [add_comm]

/-- Once `g = 0`, running `m` extra divsteps leaves `f` and `g = 0` unchanged (Section 1). -/
theorem divstepN_of_g_eq_zero (m : ℕ) {s : DivstepState} (hg : s.g = 0) :
    divstepN m s = ⟨s.delta + m, s.f, 0⟩ := by
  induction m with
  | zero =>
    ext <;> simp [hg]
  | succ k ih =>
    rw [divstepN_succ, ih, divstep_of_g_eq_zero rfl]
    ext
    · simp; ring
    · rfl
    · rfl

/-- Constant-time padding theorem: if `(divstepN k s).g = 0`, then for all `m ≥ k`,
`(divstepN m s).f = (divstepN k s).f` and `(divstepN m s).g = 0` (Section 1). -/
theorem divstepN_fixed_of_g_eq_zero {k m : ℕ} {s : DivstepState}
    (hkm : k ≤ m) (hg : (divstepN k s).g = 0) :
    (divstepN m s).f = (divstepN k s).f ∧ (divstepN m s).g = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hkm
  rw [divstepN_add, divstepN_of_g_eq_zero r hg]
  exact ⟨rfl, rfl⟩

/-- Upon termination (`(divstepN k s).g = 0`), `|(divstepN k s).f| = gcd(s.f, s.g)` (Section 1). -/
theorem divstepN_natAbs_f_eq_gcd {k : ℕ} {s : DivstepState} (hf : Odd s.f)
    (hg : (divstepN k s).g = 0) :
    (divstepN k s).f.natAbs = Int.gcd s.f s.g := by
  have h := divstepN_gcd k hf
  rw [hg, Int.gcd_zero_right] at h
  exact h

/-- Bézout's identity `u * f + v * g = gcd(f, g)` (Section 1, Figure 2). -/
theorem bezout_identity (f g : ℤ) :
    ∃ u v : ℤ, u * f + v * g = (Int.gcd f g : ℤ) :=
  ⟨Int.gcdA f g, Int.gcdB f g, by rw [Int.gcd_eq_gcd_ab f g]; ring⟩

/-- When `u * f + v * g = 1`, `u` is a multiplicative inverse of `f` modulo `g` (Section 1,
Figure 2). -/
theorem bezout_modInv {u v f g : ℤ} (h : u * f + v * g = 1) :
    u * f ≡ 1 [ZMOD g] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨v, by linarith⟩

/-- Fermat's little theorem `a ^ p = a` in `ZMod p` for prime `p` (Section 2, Figure 3). -/
theorem fermat_little_theorem {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    a ^ p = a :=
  ZMod.pow_card a

/-- Modular inversion via Fermat's little theorem: for prime `p` and `a ≠ 0` in `ZMod p`,
`a ^ (p - 2) = a⁻¹` (Section 2, Figure 3; via `CslibFrontier`). -/
theorem fermat_modular_inverse {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p - 2) = a⁻¹ :=
  ZMod.pow_card_sub_two_eq_inv ha

/-! ### Section 4 & 6.1: Batched 2×2 Transition Matrices -/

/-- Determinant of a single-step transition matrix is `2` (Appendix B, Figure 13). -/
theorem stepTrans_det (s : DivstepState) : (stepTrans s).det = 2 := by
  by_cases hg : Odd s.g
  · by_cases hd : 0 < s.delta
    · rw [stepTrans_of_pos_odd hd hg, Trans2x2.det_eq]; norm_num
    · rw [stepTrans_of_nonpos_odd (by omega) hg, Trans2x2.det_eq]; norm_num
  · rw [stepTrans_of_even (Int.not_odd_iff_even.mp hg), Trans2x2.det_eq]; norm_num

/-- Determinant of the `n`-step aggregate transition matrix is `2 ^ n` (Appendix B, Figure 13,
line 605). -/
theorem transN_det (n : ℕ) (s : DivstepState) : (transN n s).det = 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [transN_succ, Trans2x2.det_mul, stepTrans_det, ih, pow_succ']

/-- Single-step linearity `stepTrans s * (f, g) = 2 * (f', g')` when `f` is odd. -/
theorem stepTrans_apply {s : DivstepState} (hf : Odd s.f) :
    (stepTrans s).u * s.f + (stepTrans s).v * s.g = 2 * (divstep s).f ∧
    (stepTrans s).q * s.f + (stepTrans s).r * s.g = 2 * (divstep s).g := by
  by_cases hg : Odd s.g
  · have h1 := Int.odd_iff.mp hf
    have h2 := Int.odd_iff.mp hg
    by_cases hd : 0 < s.delta
    · rw [stepTrans_of_pos_odd hd hg, divstep_of_pos_odd hd hg]
      constructor <;> dsimp only <;> omega
    · rw [stepTrans_of_nonpos_odd (by omega) hg, divstep_of_nonpos_odd (by omega) hg]
      constructor <;> dsimp only <;> omega
  · have hev : Even s.g := Int.not_odd_iff_even.mp hg
    have h2 := Int.even_iff.mp hev
    rw [stepTrans_of_even hev, divstep_of_even hev]
    constructor <;> dsimp only <;> omega

/-- Batched transition-matrix linearity: `transN n s * (f, g) = 2^n * (f_n, g_n)` when `f` is odd
(Section 4, Figure 9, Figure 13). -/
theorem transN_apply (n : ℕ) {s : DivstepState} (hf : Odd s.f) :
    (transN n s).u * s.f + (transN n s).v * s.g = 2 ^ n * (divstepN n s).f ∧
    (transN n s).q * s.f + (transN n s).r * s.g = 2 ^ n * (divstepN n s).g := by
  induction n with
  | zero => simp
  | succ k ih =>
    obtain ⟨ihf, ihg⟩ := ih
    have hstep := stepTrans_apply (divstepN_odd_f k hf)
    rw [transN_succ, divstepN_succ]
    simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r]
    constructor
    · calc ((stepTrans (divstepN k s)).u * (transN k s).u +
              (stepTrans (divstepN k s)).v * (transN k s).q) * s.f +
            ((stepTrans (divstepN k s)).u * (transN k s).v +
              (stepTrans (divstepN k s)).v * (transN k s).r) * s.g
          = (stepTrans (divstepN k s)).u * ((transN k s).u * s.f + (transN k s).v * s.g) +
            (stepTrans (divstepN k s)).v * ((transN k s).q * s.f + (transN k s).r * s.g) := by ring
        _ = (stepTrans (divstepN k s)).u * (2 ^ k * (divstepN k s).f) +
            (stepTrans (divstepN k s)).v * (2 ^ k * (divstepN k s).g) := by rw [ihf, ihg]
        _ = 2 ^ k * ((stepTrans (divstepN k s)).u * (divstepN k s).f +
              (stepTrans (divstepN k s)).v * (divstepN k s).g) := by ring
        _ = 2 ^ k * (2 * (divstep (divstepN k s)).f) := by rw [hstep.1]
        _ = 2 ^ (k + 1) * (divstep (divstepN k s)).f := by ring
    · calc ((stepTrans (divstepN k s)).q * (transN k s).u +
              (stepTrans (divstepN k s)).r * (transN k s).q) * s.f +
            ((stepTrans (divstepN k s)).q * (transN k s).v +
              (stepTrans (divstepN k s)).r * (transN k s).r) * s.g
          = (stepTrans (divstepN k s)).q * ((transN k s).u * s.f + (transN k s).v * s.g) +
            (stepTrans (divstepN k s)).r * ((transN k s).q * s.f + (transN k s).r * s.g) := by ring
        _ = (stepTrans (divstepN k s)).q * (2 ^ k * (divstepN k s).f) +
            (stepTrans (divstepN k s)).r * (2 ^ k * (divstepN k s).g) := by rw [ihf, ihg]
        _ = 2 ^ k * ((stepTrans (divstepN k s)).q * (divstepN k s).f +
              (stepTrans (divstepN k s)).r * (divstepN k s).g) := by ring
        _ = 2 ^ k * (2 * (divstep (divstepN k s)).g) := by rw [hstep.2]
        _ = 2 ^ (k + 1) * (divstep (divstepN k s)).g := by ring

private theorem modEq_div_two_of_modEq_pow {a b : ℤ} {k : ℕ}
    (ha : 2 ∣ a) (hb : 2 ∣ b) (h : a ≡ b [ZMOD (2 ^ (k + 1) : ℤ)]) :
    a / 2 ≡ b / 2 [ZMOD (2 ^ k : ℤ)] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  rcases h with ⟨c, hc⟩
  rcases ha with ⟨a', rfl⟩
  rcases hb with ⟨b', rfl⟩
  refine ⟨c, ?_⟩
  have h1 : 2 * b' - 2 * a' = 2 * (2 ^ k * c) := by
    calc 2 * b' - 2 * a' = 2 ^ (k + 1) * c := hc
      _ = 2 * (2 ^ k * c) := by ring
  have h2 : b' - a' = 2 ^ k * c := by linarith
  have ha' : 2 * a' / 2 = a' := by omega
  have hb' : 2 * b' / 2 = b' := by omega
  rw [ha', hb']
  exact h2

/-- Locality theorem (Section 4, Figure 9): `transN n s`, `(divstepN n s).delta`, and the low
`k - n` bits of `(divstepN n s).f` and `(divstepN n s).g` depend only on `s.delta` and the low `k`
bits of `s.f` and `s.g` (`n ≤ k`). -/
theorem transN_congr_mod_pow :
    ∀ {n k : ℕ}, n ≤ k → ∀ {s₁ s₂ : DivstepState},
      s₁.delta = s₂.delta → Odd s₁.f →
      s₁.f ≡ s₂.f [ZMOD (2 ^ k : ℤ)] → s₁.g ≡ s₂.g [ZMOD (2 ^ k : ℤ)] →
      transN n s₁ = transN n s₂ ∧
      (divstepN n s₁).delta = (divstepN n s₂).delta ∧
      (divstepN n s₁).f ≡ (divstepN n s₂).f [ZMOD (2 ^ (k - n) : ℤ)] ∧
      (divstepN n s₁).g ≡ (divstepN n s₂).g [ZMOD (2 ^ (k - n) : ℤ)]
  | 0, k, _, s₁, s₂, hd, _, hfmod, hgmod => by
    simp [hd, hfmod, hgmod]
  | n + 1, k, hnk, s₁, s₂, hd, hf1, hfmod, hgmod => by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hnm : n ≤ m := by omega
    have h2dvd : (2 : ℤ) ∣ (2 ^ (m + 1) : ℤ) := ⟨2 ^ m, by ring⟩
    have hf2 : s₁.f ≡ s₂.f [ZMOD 2] := Int.ModEq.of_dvd h2dvd hfmod
    have hg2 : s₁.g ≡ s₂.g [ZMOD 2] := Int.ModEq.of_dvd h2dvd hgmod
    have hfodd2 : Odd s₂.f := by
      rw [Int.odd_iff] at hf1 ⊢
      have : s₁.f % 2 = s₂.f % 2 := hf2
      omega
    have hgm : s₁.g % 2 = s₂.g % 2 := hg2
    have hpow_dvd : (2 ^ m : ℤ) ∣ (2 ^ (m + 1) : ℤ) := ⟨2, by ring⟩
    have hfmod_m : s₁.f ≡ s₂.f [ZMOD (2 ^ m : ℤ)] := Int.ModEq.of_dvd hpow_dvd hfmod
    have hgmod_m : s₁.g ≡ s₂.g [ZMOD (2 ^ m : ℤ)] := Int.ModEq.of_dvd hpow_dvd hgmod
    have hstepAll : stepTrans s₁ = stepTrans s₂ ∧
        (divstep s₁).delta = (divstep s₂).delta ∧
        (divstep s₁).f ≡ (divstep s₂).f [ZMOD (2 ^ m : ℤ)] ∧
        (divstep s₁).g ≡ (divstep s₂).g [ZMOD (2 ^ m : ℤ)] := by
      by_cases hg1 : Odd s₁.g
      · have hg1m : s₁.g % 2 = 1 := Int.odd_iff.mp hg1
        have hg2' : Odd s₂.g := Int.odd_iff.mpr (by omega)
        have hf1m : s₁.f % 2 = 1 := Int.odd_iff.mp hf1
        have hf2m : s₂.f % 2 = 1 := Int.odd_iff.mp hfodd2
        by_cases hdp : 0 < s₁.delta
        · have hdp2 : 0 < s₂.delta := hd ▸ hdp
          rw [stepTrans_of_pos_odd hdp hg1, stepTrans_of_pos_odd hdp2 hg2',
            divstep_of_pos_odd hdp hg1, divstep_of_pos_odd hdp2 hg2']
          refine ⟨rfl, by dsimp only; omega, hgmod_m,
            modEq_div_two_of_modEq_pow ?_ ?_ (hgmod.sub hfmod)⟩
          · exact ⟨(s₁.g - s₁.f) / 2, by omega⟩
          · exact ⟨(s₂.g - s₂.f) / 2, by omega⟩
        · have hdn1 : s₁.delta ≤ 0 := by omega
          have hdn2 : s₂.delta ≤ 0 := hd ▸ hdn1
          rw [stepTrans_of_nonpos_odd hdn1 hg1, stepTrans_of_nonpos_odd hdn2 hg2',
            divstep_of_nonpos_odd hdn1 hg1, divstep_of_nonpos_odd hdn2 hg2']
          refine ⟨rfl, by dsimp only; omega, hfmod_m,
            modEq_div_two_of_modEq_pow ?_ ?_ (hgmod.add hfmod)⟩
          · exact ⟨(s₁.g + s₁.f) / 2, by omega⟩
          · exact ⟨(s₂.g + s₂.f) / 2, by omega⟩
      · have hev1 : Even s₁.g := Int.not_odd_iff_even.mp hg1
        have hg1m : s₁.g % 2 = 0 := Int.even_iff.mp hev1
        have hev2 : Even s₂.g := Int.even_iff.mpr (by omega)
        rw [stepTrans_of_even hev1, stepTrans_of_even hev2,
          divstep_of_even hev1, divstep_of_even hev2]
        refine ⟨rfl, by dsimp only; omega, hfmod_m, modEq_div_two_of_modEq_pow ?_ ?_ hgmod⟩
        · exact ⟨s₁.g / 2, by omega⟩
        · exact ⟨s₂.g / 2, by omega⟩
    obtain ⟨hstepT, hstepD, hstepF, hstepG⟩ := hstepAll
    have ih := transN_congr_mod_pow hnm hstepD (divstep_odd_f hf1) hstepF hstepG
    have hsub : m + 1 - (n + 1) = m - n := by omega
    rw [hsub]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show n + 1 = 1 + n by omega, transN_add, transN_add, transN_one, transN_one,
        divstepN_one, divstepN_one, hstepT, ih.1]
    · rw [divstepN_succ', divstepN_succ']; exact ih.2.1
    · rw [divstepN_succ', divstepN_succ']; exact ih.2.2.1
    · rw [divstepN_succ', divstepN_succ']; exact ih.2.2.2

/-- Single-step growth bound `|(divstep s).delta| ≤ |s.delta| + 1`. -/
theorem divstep_delta_abs_le (s : DivstepState) : |(divstep s).delta| ≤ |s.delta| + 1 := by
  by_cases hg : Odd s.g
  · by_cases hd : 0 < s.delta
    · rw [divstep_of_pos_odd hd hg]; dsimp only
      rw [abs_of_pos hd]; cases abs_cases (1 - s.delta) <;> omega
    · rw [divstep_of_nonpos_odd (by omega) hg]; dsimp only
      cases abs_cases s.delta <;> cases abs_cases (1 + s.delta) <;> omega
  · rw [divstep_of_even (Int.not_odd_iff_even.mp hg)]; dsimp only
    cases abs_cases s.delta <;> cases abs_cases (1 + s.delta) <;> omega

/-- Iterated growth bound `|(divstepN n s).delta| ≤ |s.delta| + n`. -/
theorem divstepN_delta_abs_le (n : ℕ) (s : DivstepState) :
    |(divstepN n s).delta| ≤ |s.delta| + n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [divstepN_succ]
    have h := divstep_delta_abs_le (divstepN k s)
    push_cast
    linarith

/-- Iterated growth bound `|(divstepN n s).eta| ≤ |s.eta| + n` (justifying `-745 ≤ eta ≤ 745`
across 744 divsteps starting from `eta = -1`, Figure 13 line 560). -/
theorem divstepN_eta_abs_le (n : ℕ) (s : DivstepState) :
    |(divstepN n s).eta| ≤ |s.eta| + n := by
  simpa [DivstepState.eta_eq, abs_neg] using divstepN_delta_abs_le n s

/-! ### Section 7.1: Matrix Bounds and the "Close Call" Theorem -/

/-- Section 7.1 `L¹` bounds on `transN n s`:
`|u| + |v| ≤ 2^n`, `|q| + |r| ≤ 2^n`, and `|q| < 2^n` (Section 7.1, line 385). -/
theorem transN_l1_bounds (n : ℕ) (s : DivstepState) :
    |(transN n s).u| + |(transN n s).v| ≤ 2 ^ n ∧
    |(transN n s).q| + |(transN n s).r| ≤ 2 ^ n ∧
    |(transN n s).q| < 2 ^ n := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨huv, hqr, hq⟩ := ih
    rw [transN_succ]
    set M := transN k s
    set sk := divstepN k s
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    by_cases hg : Odd sk.g
    · by_cases hd : 0 < sk.delta
      · rw [stepTrans_of_pos_odd hd hg]
        simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
          zero_mul, zero_add, neg_one_mul, one_mul]
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), hpow]
          linarith
        · have h1 : |-M.u + M.q| ≤ |M.u| + |M.q| := by
            simpa [abs_neg] using abs_add_le (-M.u) M.q
          have h2 : |-M.v + M.r| ≤ |M.v| + |M.r| := by
            simpa [abs_neg] using abs_add_le (-M.v) M.r
          linarith
        · have h1 : |-M.u + M.q| ≤ |M.u| + |M.q| := by
            simpa [abs_neg] using abs_add_le (-M.u) M.q
          have hu : |M.u| ≤ 2 ^ k := by linarith [abs_nonneg M.v]
          linarith
      · rw [stepTrans_of_nonpos_odd (by omega) hg]
        simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
          zero_mul, add_zero, one_mul]
        refine ⟨?_, ?_, ?_⟩
        · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), hpow]
          linarith
        · have h1 : |M.u + M.q| ≤ |M.u| + |M.q| := abs_add_le M.u M.q
          have h2 : |M.v + M.r| ≤ |M.v| + |M.r| := abs_add_le M.v M.r
          linarith
        · have h1 : |M.u + M.q| ≤ |M.u| + |M.q| := abs_add_le M.u M.q
          have hu : |M.u| ≤ 2 ^ k := by linarith [abs_nonneg M.v]
          linarith
    · rw [stepTrans_of_even (Int.not_odd_iff_even.mp hg)]
      simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
        zero_mul, add_zero, zero_add, one_mul]
      have hp : (0 : ℤ) < 2 ^ k := by positivity
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 2), hpow]
        linarith
      · linarith
      · linarith

/-- Section 7.1 "close call" refined matrix bounds (line 417):
`-(2^n) < u + v` and `-(2^n) < q + r` for every `n`-step transition matrix. -/
theorem transN_sum_gt_neg_pow (n : ℕ) (s : DivstepState) :
    -(2 ^ n : ℤ) < (transN n s).u + (transN n s).v ∧
    -(2 ^ n : ℤ) < (transN n s).q + (transN n s).r := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    obtain ⟨huv_gt, hqr_gt⟩ := ih
    obtain ⟨huv_le, _, _⟩ := transN_l1_bounds k s
    have huv_top : (transN k s).u + (transN k s).v ≤ 2 ^ k := by
      linarith [le_abs_self (transN k s).u, le_abs_self (transN k s).v]
    rw [transN_succ]
    set M := transN k s
    set sk := divstepN k s
    have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
    have hp : (0 : ℤ) < 2 ^ k := by positivity
    by_cases hg : Odd sk.g
    · by_cases hd : 0 < sk.delta
      · rw [stepTrans_of_pos_odd hd hg]
        simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
          zero_mul, zero_add, neg_one_mul, one_mul]
        constructor <;> linarith
      · rw [stepTrans_of_nonpos_odd (by omega) hg]
        simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
          zero_mul, add_zero, one_mul]
        constructor <;> linarith
    · rw [stepTrans_of_even (Int.not_odd_iff_even.mp hg)]
      simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r,
        zero_mul, add_zero, zero_add, one_mul]
      constructor <;> linarith

/-- Every entry of the 62-divstep transition matrix lies in `[-2^62, 2^62]`, fitting strictly
inside a signed 64-bit integer `[-2^63, 2^63)` (Section 4, line 98). -/
theorem transN_62_fits_int64 (s : DivstepState) :
    -(2 ^ 63 : ℤ) ≤ (transN 62 s).u ∧ (transN 62 s).u < 2 ^ 63 ∧
    -(2 ^ 63 : ℤ) ≤ (transN 62 s).v ∧ (transN 62 s).v < 2 ^ 63 ∧
    -(2 ^ 63 : ℤ) ≤ (transN 62 s).q ∧ (transN 62 s).q < 2 ^ 63 ∧
    -(2 ^ 63 : ℤ) ≤ (transN 62 s).r ∧ (transN 62 s).r < 2 ^ 63 := by
  obtain ⟨huv, hqr, _⟩ := transN_l1_bounds 62 s
  have hu : |(transN 62 s).u| ≤ 2 ^ 62 := by linarith [abs_nonneg (transN 62 s).v]
  have hv : |(transN 62 s).v| ≤ 2 ^ 62 := by linarith [abs_nonneg (transN 62 s).u]
  have hq : |(transN 62 s).q| ≤ 2 ^ 62 := by linarith [abs_nonneg (transN 62 s).r]
  have hr : |(transN 62 s).r| ≤ 2 ^ 62 := by linarith [abs_nonneg (transN 62 s).q]
  rw [abs_le] at hu hv hq hr
  have hlt : (2 ^ 62 : ℤ) < 2 ^ 63 := by norm_num
  refine ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

private theorem lin_comb_lt_of_bounds {a b x y B M : ℤ} (hM : 0 < M)
    (hl1 : |a| + |b| ≤ B) (hsum : -B < a + b)
    (hxlo : -M ≤ x) (hxhi : x < M) (hylo : -M ≤ y) (hyhi : y < M) :
    -B * M ≤ a * x + b * y ∧ a * x + b * y < B * M := by
  have hax_lo : -|a| * M ≤ a * x := by
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]; nlinarith
    · rw [abs_of_neg (by omega)]; nlinarith
  have hby_lo : -|b| * M ≤ b * y := by
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]; nlinarith
    · rw [abs_of_neg (by omega)]; nlinarith
  have hax_hi : a * x ≤ |a| * M := by
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]; nlinarith
    · rw [abs_of_neg (by omega)]; nlinarith
  have hby_hi : b * y ≤ |b| * M := by
    by_cases hb : 0 ≤ b
    · rw [abs_of_nonneg hb]; nlinarith
    · rw [abs_of_neg (by omega)]; nlinarith
  refine ⟨by nlinarith, ?_⟩
  by_cases hpos : 0 < a ∨ 0 < b
  · rcases hpos with ha | hb
    · have hstrict : a * x < |a| * M := by rw [abs_of_pos ha]; nlinarith
      nlinarith
    · have hstrict : b * y < |b| * M := by rw [abs_of_pos hb]; nlinarith
      nlinarith
  · push Not at hpos
    have hab : |a| + |b| = -(a + b) := by
      rw [abs_of_nonpos hpos.1, abs_of_nonpos hpos.2]; ring
    have hlt : |a| + |b| < B := by linarith
    nlinarith

/-- Section 7.1 "close call" consequence: any batch of `n` divsteps preserves the asymmetric
two's-complement interval `[-M, M)` (`-M ≤ f < M`, `-M ≤ g < M`), showing that negating the most
negative signed62 value `-M` to `+M` is impossible. -/
theorem divstepN_preserves_twos_complement_range (n : ℕ) {s : DivstepState} {M : ℤ}
    (hM : 0 < M) (hf : Odd s.f)
    (hflo : -M ≤ s.f) (hfhi : s.f < M) (hglo : -M ≤ s.g) (hghi : s.g < M) :
    -M ≤ (divstepN n s).f ∧ (divstepN n s).f < M ∧
    -M ≤ (divstepN n s).g ∧ (divstepN n s).g < M := by
  obtain ⟨hl1_uv, hl1_qr, _⟩ := transN_l1_bounds n s
  obtain ⟨hsum_uv, hsum_qr⟩ := transN_sum_gt_neg_pow n s
  obtain ⟨happ_f, happ_g⟩ := transN_apply n hf
  have hpow : (0 : ℤ) < 2 ^ n := by positivity
  have hbf := lin_comb_lt_of_bounds hM hl1_uv hsum_uv hflo hfhi hglo hghi
  have hbg := lin_comb_lt_of_bounds hM hl1_qr hsum_qr hflo hfhi hglo hghi
  rw [happ_f] at hbf
  rw [happ_g] at hbg
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Modular range invariant checked in `secp256k1_modinv64_var` (Figure 14, lines 637–640 and
667–670): if `-m < f ≤ m` and `-m < g < m`, then after any `n` divsteps, `-m < f' ≤ m` and
`-m < g' < m`. -/
theorem divstepN_preserves_mod_range (n : ℕ) {s : DivstepState} {m : ℤ}
    (hm : 0 < m) (hf : Odd s.f)
    (hflo : -m < s.f) (hfhi : s.f ≤ m) (hglo : -m < s.g) (hghi : s.g < m) :
    -m < (divstepN n s).f ∧ (divstepN n s).f ≤ m ∧
    -m < (divstepN n s).g ∧ (divstepN n s).g < m := by
  obtain ⟨hl1_uv, hl1_qr, hq_lt⟩ := transN_l1_bounds n s
  obtain ⟨hsum_uv, _⟩ := transN_sum_gt_neg_pow n s
  obtain ⟨happ_f, happ_g⟩ := transN_apply n hf
  have hpow : (0 : ℤ) < 2 ^ n := by positivity
  -- Apply `lin_comb_lt_of_bounds` to `(-s.f, -s.g)` for `f'` lower bound and directly for upper.
  have hneg_f := lin_comb_lt_of_bounds hm hl1_uv hsum_uv
    (x := -s.f) (y := -s.g) (by linarith) (by linarith) (by linarith) (by linarith)
  have hf_lo : -(2 ^ n : ℤ) * m < (transN n s).u * s.f + (transN n s).v * s.g := by linarith
  have hf_hi : (transN n s).u * s.f + (transN n s).v * s.g ≤ (2 ^ n : ℤ) * m := by
    have h1 : |(transN n s).u * s.f| ≤ |(transN n s).u| * m := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hfhi⟩) (abs_nonneg _)
    have h2 : |(transN n s).v * s.g| ≤ |(transN n s).v| * m := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
        (abs_nonneg _)
    have h3 : |(transN n s).u * s.f + (transN n s).v * s.g| ≤
        |(transN n s).u * s.f| + |(transN n s).v * s.g| := abs_add_le _ _
    have h4 : (transN n s).u * s.f + (transN n s).v * s.g ≤
        |(transN n s).u * s.f + (transN n s).v * s.g| := le_abs_self _
    nlinarith
  have hg_abs : |(transN n s).q * s.f + (transN n s).r * s.g| < (2 ^ n : ℤ) * m := by
    have h1 : |(transN n s).q * s.f| ≤ |(transN n s).q| * m := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hfhi⟩) (abs_nonneg _)
    have h3 : |(transN n s).q * s.f + (transN n s).r * s.g| ≤
        |(transN n s).q * s.f| + |(transN n s).r * s.g| := abs_add_le _ _
    by_cases hr0 : (transN n s).r = 0
    · simp only [hr0, zero_mul, abs_zero, add_zero] at h3 ⊢
      nlinarith
    · have hrpos : 0 < |(transN n s).r| := abs_pos.mpr hr0
      have hgabs : |s.g| < m := abs_lt.mpr ⟨hglo, hghi⟩
      have h2 : |(transN n s).r * s.g| < |(transN n s).r| * m := by
        rw [abs_mul]; exact mul_lt_mul_of_pos_left hgabs hrpos
      nlinarith
  rw [abs_lt] at hg_abs
  rw [happ_f] at hf_lo hf_hi
  rw [happ_g] at hg_abs
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ### Multi-Step Batching Identities for `secp256k1_modinv64_divsteps_62_var` -/

/-- If `2^z ∣ s.g`, then `z` consecutive divsteps simply halve `g` `z` times, increment `delta`
by `z`, leave `f` unchanged, and produce transition matrix `⟨2^z, 0, 0, 1⟩`. -/
theorem divstepN_of_dvd_g :
    ∀ (z : ℕ) {s : DivstepState}, (2 ^ z : ℤ) ∣ s.g →
      divstepN z s = ⟨s.delta + z, s.f, s.g / 2 ^ z⟩ ∧
      transN z s = ⟨2 ^ z, 0, 0, 1⟩
  | 0, s, _ => by
    refine ⟨by simp, ?_⟩
    rw [transN_zero]
    exact Trans2x2.ext (by simp) (by simp) (by simp) (by simp)
  | z + 1, s, hdvd => by
    rcases hdvd with ⟨q, hq⟩
    have hev : Even s.g := ⟨2 ^ z * q, by rw [hq]; ring⟩
    have hstep : divstep s = ⟨1 + s.delta, s.f, 2 ^ z * q⟩ := by
      rw [divstep_of_even hev]
      congr 1
      have : s.g = 2 * (2 ^ z * q) := by rw [hq]; ring
      omega
    have hst : stepTrans s = ⟨2, 0, 0, 1⟩ := stepTrans_of_even hev
    have hdvd' : (2 ^ z : ℤ) ∣ (divstep s).g := by rw [hstep]; exact ⟨q, rfl⟩
    obtain ⟨ihs, iht⟩ := divstepN_of_dvd_g z hdvd'
    constructor
    · rw [divstepN_succ', ihs, hstep]
      ext
      · dsimp only; push_cast; ring
      · rfl
      · dsimp only
        have h1 : 2 ^ z * q / (2 ^ z : ℤ) = q :=
          Int.mul_ediv_cancel_left q (by positivity)
        have h2 : s.g / (2 ^ (z + 1) : ℤ) = q := by
          rw [hq]; exact Int.mul_ediv_cancel_left q (by positivity)
        rw [h1, h2]
    · rw [show z + 1 = 1 + z by omega, transN_add, transN_one, divstepN_one, iht, hst]
      ext
      · simp only [Trans2x2.mul_u]; ring
      · simp
      · simp
      · simp

/-- Multi-step batching when `delta ≤ 1 - k` (i.e., `eta ≥ k - 1`): any `w ∈ [0, 2^k)` cancelling
`s.g + w * s.f ≡ 0 (mod 2^k)` encodes the exact `k`-step transition matrix `⟨2^k, 0, w, 1⟩`. -/
theorem divstepN_nonpos_batch :
    ∀ (k : ℕ) {s : DivstepState} {w : ℤ},
      Odd s.f → s.delta + k ≤ 1 → 0 ≤ w → w < 2 ^ k → (2 ^ k : ℤ) ∣ (s.g + w * s.f) →
      (divstepN k s).delta = s.delta + k ∧
      (divstepN k s).f = s.f ∧
      2 ^ k * (divstepN k s).g = s.g + w * s.f ∧
      transN k s = ⟨2 ^ k, 0, w, 1⟩
  | 0, s, w, _, _, hw0, hw1, _ => by
    have hw : w = 0 := by omega
    subst hw
    refine ⟨by simp, by simp, by simp, ?_⟩
    rw [transN_zero]
    exact Trans2x2.ext (by simp) (by simp) (by simp) (by simp)
  | k + 1, s, w, hf, hd, hw0, hw1, hdvd => by
    have hd0 : s.delta ≤ 0 := by omega
    have hbit_even : 2 ∣ (s.g + w * s.f) := dvd_trans ⟨2 ^ k, by ring⟩ hdvd
    have hfm : s.f % 2 = 1 := Int.odd_iff.mp hf
    have hparity : s.g % 2 = w % 2 := by
      rcases hbit_even with ⟨t, ht⟩
      have hmul : (w * s.f) % 2 = (w % 2 * (s.f % 2)) % 2 := Int.mul_emod w s.f 2
      rw [hfm, mul_one] at hmul
      omega
    have hw_div_nn : 0 ≤ w / 2 := by omega
    have hw_div_lt : w / 2 < 2 ^ k := by
      have : (2 : ℤ) ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hw_eq : w = 2 * (w / 2) + w % 2 := by omega
    -- Determine single step based on parity of `g` (which equals parity of `w`).
    have hstep_all : (divstep s).delta = 1 + s.delta ∧ (divstep s).f = s.f ∧
        2 * (divstep s).g = s.g + (w % 2) * s.f ∧
        stepTrans s = ⟨2, 0, w % 2, 1⟩ := by
      by_cases hg : Odd s.g
      · have hgm : s.g % 2 = 1 := Int.odd_iff.mp hg
        have hwm : w % 2 = 1 := by omega
        rw [divstep_of_nonpos_odd hd0 hg, stepTrans_of_nonpos_odd hd0 hg, hwm]
        refine ⟨rfl, rfl, ?_, rfl⟩
        dsimp only; omega
      · have hev : Even s.g := Int.not_odd_iff_even.mp hg
        have hgm : s.g % 2 = 0 := Int.even_iff.mp hev
        have hwm : w % 2 = 0 := by omega
        rw [divstep_of_even hev, stepTrans_of_even hev, hwm]
        refine ⟨rfl, rfl, ?_, rfl⟩
        dsimp only; omega
    have hdvd' : (2 ^ k : ℤ) ∣ ((divstep s).g + (w / 2) * (divstep s).f) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : 2 * ((divstep s).g + (w / 2) * (divstep s).f) = s.g + w * s.f := by
        rw [hstep_all.2.1]
        have h2 := hstep_all.2.2.1
        calc 2 * ((divstep s).g + w / 2 * s.f)
            = 2 * (divstep s).g + 2 * (w / 2) * s.f := by ring
          _ = (s.g + w % 2 * s.f) + 2 * (w / 2) * s.f := by rw [h2]
          _ = s.g + (2 * (w / 2) + w % 2) * s.f := by ring
          _ = s.g + w * s.f := by rw [← hw_eq]
      have h2 : 2 * ((divstep s).g + (w / 2) * (divstep s).f) = 2 * (2 ^ k * q) := by
        calc 2 * ((divstep s).g + (w / 2) * (divstep s).f) = s.g + w * s.f := h1
          _ = 2 ^ (k + 1) * q := hq
          _ = 2 * (2 ^ k * q) := by ring
      linarith
    have ih := divstepN_nonpos_batch k (s := divstep s) (w := w / 2)
      (hstep_all.2.1 ▸ hf) (by rw [hstep_all.1]; omega) hw_div_nn hw_div_lt hdvd'
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [divstepN_succ', ih.1, hstep_all.1]; push_cast; ring
    · rw [divstepN_succ', ih.2.1, hstep_all.2.1]
    · rw [divstepN_succ']
      have h1 := ih.2.2.1
      have h2 := hstep_all.2.2.1
      rw [hstep_all.2.1] at h1
      calc (2 : ℤ) ^ (k + 1) * (divstepN k (divstep s)).g
          = 2 * (2 ^ k * (divstepN k (divstep s)).g) := by ring
        _ = 2 * ((divstep s).g + (w / 2) * s.f) := by rw [h1]
        _ = 2 * (divstep s).g + 2 * (w / 2) * s.f := by ring
        _ = (s.g + (w % 2) * s.f) + 2 * (w / 2) * s.f := by rw [h2]
        _ = s.g + (2 * (w / 2) + w % 2) * s.f := by ring
        _ = s.g + w * s.f := by rw [← hw_eq]
    · rw [show k + 1 = 1 + k by omega, transN_add, transN_one, divstepN_one,
        ih.2.2.2, hstep_all.2.2.2]
      ext <;> simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r]
      · ring
      · ring
      · linarith
      · ring

/-- Multi-step batching starting from a swap (`delta > 0`, `g` odd, `1 ≤ k ≤ delta + 1`):
any `w ∈ [0, 2^k)` cancelling `-s.f + w * s.g ≡ 0 (mod 2^k)` encodes the exact `k`-step transition
matrix `⟨0, 2^k, -1, w⟩` (Figure 13, `eta < 0` branch). -/
theorem divstepN_pos_odd_batch {k : ℕ} {s : DivstepState} {w : ℤ}
    (hf : Odd s.f) (hg : Odd s.g) (hd : 0 < s.delta)
    (hk1 : 1 ≤ k) (hkd : (k : ℤ) ≤ s.delta + 1)
    (hw0 : 0 ≤ w) (hw1 : w < 2 ^ k) (hdvd : (2 ^ k : ℤ) ∣ (-s.f + w * s.g)) :
    (divstepN k s).delta = k - s.delta ∧
    (divstepN k s).f = s.g ∧
    2 ^ k * (divstepN k s).g = -s.f + w * s.g ∧
    transN k s = ⟨0, 2 ^ k, -1, w⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hstep : divstep s = ⟨1 - s.delta, s.g, (s.g - s.f) / 2⟩ := divstep_of_pos_odd hd hg
  have hst : stepTrans s = ⟨0, 2, -1, 1⟩ := stepTrans_of_pos_odd hd hg
  have hfm : s.f % 2 = 1 := Int.odd_iff.mp hf
  have hgm : s.g % 2 = 1 := Int.odd_iff.mp hg
  have h2dvd : 2 ∣ (-s.f + w * s.g) := dvd_trans ⟨2 ^ m, by ring⟩ hdvd
  have hwm : w % 2 = 1 := by
    rcases h2dvd with ⟨t, ht⟩
    have hmul : (w * s.g) % 2 = (w % 2 * (s.g % 2)) % 2 := Int.mul_emod w s.g 2
    rw [hgm, mul_one] at hmul
    omega
  have hw_eq : w = 2 * (w / 2) + 1 := by omega
  have hw_div_nn : 0 ≤ w / 2 := by omega
  have hw_div_lt : w / 2 < 2 ^ m := by
    have : (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  have h2g1 : 2 * (divstep s).g = s.g - s.f := by
    rw [hstep]; dsimp only; omega
  have hdvd' : (2 ^ m : ℤ) ∣ ((divstep s).g + (w / 2) * (divstep s).f) := by
    rcases hdvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : 2 * ((divstep s).g + (w / 2) * (divstep s).f) = -s.f + w * s.g := by
      have hf' : (divstep s).f = s.g := by rw [hstep]
      rw [hf']
      calc 2 * ((divstep s).g + w / 2 * s.g)
          = 2 * (divstep s).g + 2 * (w / 2) * s.g := by ring
        _ = (s.g - s.f) + 2 * (w / 2) * s.g := by rw [h2g1]
        _ = -s.f + (2 * (w / 2) + 1) * s.g := by ring
        _ = -s.f + w * s.g := by rw [← hw_eq]
    have h2 : 2 * ((divstep s).g + (w / 2) * (divstep s).f) = 2 * (2 ^ m * q) := by
      calc 2 * ((divstep s).g + (w / 2) * (divstep s).f) = -s.f + w * s.g := h1
        _ = 2 ^ (m + 1) * q := hq
        _ = 2 * (2 ^ m * q) := by ring
    linarith
  have ih := divstepN_nonpos_batch m (s := divstep s) (w := w / 2)
    (by rw [hstep]; exact hg) (by rw [hstep]; dsimp only; omega) hw_div_nn hw_div_lt hdvd'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [divstepN_succ', ih.1, hstep]; dsimp only; push_cast; ring
  · rw [divstepN_succ', ih.2.1, hstep]
  · rw [divstepN_succ']
    have h1 := ih.2.2.1
    have hf' : (divstep s).f = s.g := by rw [hstep]
    rw [hf'] at h1
    calc (2 : ℤ) ^ (m + 1) * (divstepN m (divstep s)).g
        = 2 * (2 ^ m * (divstepN m (divstep s)).g) := by ring
      _ = 2 * ((divstep s).g + (w / 2) * s.g) := by rw [h1]
      _ = 2 * (divstep s).g + 2 * (w / 2) * s.g := by ring
      _ = (s.g - s.f) + 2 * (w / 2) * s.g := by rw [h2g1]
      _ = -s.f + (2 * (w / 2) + 1) * s.g := by ring
      _ = -s.f + w * s.g := by rw [← hw_eq]
  · rw [show m + 1 = 1 + m by omega, transN_add, transN_one, divstepN_one, ih.2.2.2, hst]
    ext <;> simp only [Trans2x2.mul_u, Trans2x2.mul_v, Trans2x2.mul_q, Trans2x2.mul_r]
    · ring
    · ring
    · ring
    · linarith

end Papers.arxiv_2507_17956
