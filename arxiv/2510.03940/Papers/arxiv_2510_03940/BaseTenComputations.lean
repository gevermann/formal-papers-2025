module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doron Zeilberger, "Every Fifth Real Number
   is Evil", arXiv:2510.03940, https://arxiv.org/abs/2510.03940. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NormalNumber.Basic
public import PaperLib.NumberTheory.NormalNumber.Champernowne
public import Papers.arxiv_2510_03940.EvilLocation

/-!
# Certified Base-`10` Computations, First-Moment Convolution, and Normality Bridge

This module formalizes the exact base-`b` first-moment generating series and convolution identity
for all `b > 1`, certifies exact rational values and decimal enclosures at `b = 10`, `n = 666` for
`a_{10}(666)`, `a_{10}(666)⁻¹`, and the conditional expected evil-location, and connects
`Real.IsNormalInBase` to asymptotic digit-word frequencies and base-`b` Champernowne normality.

## Main declarations

* `Papers.«arxiv-2510.03940».reducedDenomPoly_sq_mul_rawMomentSeries_one`,
  `Papers.«arxiv-2510.03940».rawMomentSeries_one_eq_mul_evilSeries_sq`: exact formal power series
  identities for the first raw moment in any base `b > 1`.
* `Papers.«arxiv-2510.03940».scaledEvilCount10`,
  `Papers.«arxiv-2510.03940».evilProb_ten_eq_scaledEvilCount10`,
  `Papers.«arxiv-2510.03940».evilProb_ten_666_lower`,
  `Papers.«arxiv-2510.03940».evilProb_ten_666_upper`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_lower`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_upper`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_lt_footnote`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_fact_lower`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_fact_upper`,
  `Papers.«arxiv-2510.03940».inv_evilProb_ten_666_ne_footnote`,
  `Papers.«arxiv-2510.03940».normLebIco1_ten_666_bounds`,
  `Papers.«arxiv-2510.03940».volume_Ico_ten_666_bounds`: certified `89`-, `69`-, and `67`-decimal
  enclosures for `a_{10}(666)`, `a_{10}(666)⁻¹`, and Lebesgue measures on `[1, 10)` and `[0, 1)`.
* `Papers.«arxiv-2510.03940».scaledEvilConv10`,
  `Papers.«arxiv-2510.03940».rawMomentSum_ten_one_666_eq`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico1_error_bounds`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico01_error_bounds`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico1_typo_discrepancy`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico01_typo_discrepancy`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico1_ne_line181_typo`,
  `Papers.«arxiv-2510.03940».moment_evilLocReal_ten_666_ico01_ne_line181_typo`,
  `Papers.«arxiv-2510.03940».line181_asymptotic_discrepancy`: exact rational formula,
  `8.054743192... × 10^{-62}` asymptotic-error enclosures, and genuine-carrier discrepancy check
  for conditional expected evil-location.
* `Papers.«arxiv-2510.03940».tailDigitPMF_cylinder_toReal`,
  `Papers.«arxiv-2510.03940».exists_word_of_isNormalInBase`,
  `Papers.«arxiv-2510.03940».champernowneReal`,
  `Papers.«arxiv-2510.03940».isNormalInBase_ofDigits_of_isNormalWordSeq`,
  `Papers.«arxiv-2510.03940».isNormalInBase_champernowneReal`: finite-word occurrences,
  `1 / b^k` asymptotic frequencies, and base-`b` normality of `champernowneReal b hb`.

## Source correspondence

* `hodes.tex` (`arXiv:2510.03940v1`):
  - Footnote 1 (line 30) & `Fact` (lines 79-87): `evilProb_ten_666_lower`,
    `evilProb_ten_666_upper`, `inv_evilProb_ten_666_lower`, `inv_evilProb_ten_666_upper`,
    `inv_evilProb_ten_666_lt_footnote`, `inv_evilProb_ten_666_fact_lower`,
    `inv_evilProb_ten_666_fact_upper`, `inv_evilProb_ten_666_ne_footnote`,
    `normLebIco1_ten_666_bounds`, `volume_Ico_ten_666_bounds`.
  - Theorem 3(i) numerical check (line 181): `moment_evilLocReal_ten_666_ico1_error_bounds`,
    `moment_evilLocReal_ten_666_ico01_error_bounds`,
    `moment_evilLocReal_ten_666_ico1_typo_discrepancy`,
    `moment_evilLocReal_ten_666_ico1_ne_line181_typo`,
    `moment_evilLocReal_ten_666_ico01_ne_line181_typo`, `line181_asymptotic_discrepancy`.
  - Normality remark (lines 233-236): `tailDigitPMF_cylinder_toReal`,
    `exists_word_of_isNormalInBase`, `champernowneReal`,
    `isNormalInBase_ofDigits_of_isNormalWordSeq`, `isNormalInBase_champernowneReal`.

## Formalization notes

* Line 181 writes `(2 / 9) * 666 + 10 / 27 = 148.1851852...`, where `10 / 27` is a transcription
  slip for `(10 - 5) / (3 * (10 - 1)) = 5 / 27` (`4001 / 27 = 148.185185185...`, whereas
  `4006 / 27 = 148.370370...`); certified in `moment_evilLocReal_ten_666_ico1_typo_discrepancy`,
  `moment_evilLocReal_ten_666_ico1_ne_line181_typo`, and
  `moment_evilLocReal_ten_666_ico1_error_bounds`.
* Footnote 1 (line 30) prints the final digit of `a_{10}(666)⁻¹` as `...5415558` (`62` zeros),
  whereas the exact value satisfies `5.000...005415556 < a_{10}(666)⁻¹ < 5.000...005415557`
  (`5.000...005415556709...`); certified in `inv_evilProb_ten_666_lower`,
  `inv_evilProb_ten_666_upper`, `inv_evilProb_ten_666_lt_footnote`, and
  `inv_evilProb_ten_666_ne_footnote`.
-/

public section

namespace Papers.arxiv_2510_03940

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal PowerSeries ProbabilityTheory Topology

/-! ### Exact base-`b` first-moment generating series and convolution identity -/

section FirstMomentSeries

private lemma one_sub_sq_mul_weighted_geom (T : ℝ⟦X⟧) (M : ℕ) :
    (1 - T) ^ 2 * ∑ m ∈ Finset.range M, PowerSeries.C ((m + 2 : ℕ) : ℝ) * T ^ m =
      (PowerSeries.C 2 - T) - PowerSeries.C ((M + 2 : ℕ) : ℝ) * T ^ M +
        PowerSeries.C ((M + 1 : ℕ) : ℝ) * T ^ (M + 1) := by
  induction M with
  | zero =>
    push_cast
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero, pow_one, mul_one, map_one]
    ring
  | succ M ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast; simp only [map_add, map_one, map_ofNat]
    rw [pow_succ T M, pow_succ T (M + 1)]; ring

private lemma one_sub_tailPoly_sq_mul_rawMomentSeries_one (b : ℕ) [NeZero b] (hb : 1 < b) :
    (1 - (tailPoly b : ℝ⟦X⟧)) ^ 2 * rawMomentSeries b hb 1 =
      (1 - (tailPoly b : ℝ⟦X⟧)) ^ 2 * (leadPoly b : ℝ⟦X⟧) +
        (leadPoly b : ℝ⟦X⟧) * (hitTailPoly b : ℝ⟦X⟧) *
          (PowerSeries.C 2 - (tailPoly b : ℝ⟦X⟧)) := by
  ext n
  let T : ℝ⟦X⟧ := (tailPoly b : ℝ⟦X⟧); let L : ℝ⟦X⟧ := (leadPoly b : ℝ⟦X⟧)
  let H : ℝ⟦X⟧ := (hitTailPoly b : ℝ⟦X⟧); let p : ℝ⟦X⟧ := (1 - T) ^ 2
  let S : ℕ → ℝ⟦X⟧ := fun K ↦
    ∑ k ∈ Finset.range K, PowerSeries.C (k : ℝ) * (slicePoly b k : ℝ⟦X⟧)
  have hS_lim : ∀ m : ℕ, Tendsto (fun K : ℕ ↦ PowerSeries.coeff m (S K)) atTop
      (𝓝 (PowerSeries.coeff m (rawMomentSeries b hb 1))) := fun m ↦ by
    have hc : ∀ K : ℕ, PowerSeries.coeff m (S K) =
        ∑ k ∈ Finset.range K, (k : ℝ) * evilHitProb b hb m k := fun K ↦ by
      simp [S, coeff_slicePoly_eq_evilHitProb b hb m]
    simp_rw [hc, coeff_rawMomentSeries, rawMomentSum_def]
    simpa only [pow_one] using (summable_pow_mul_evilHitProb b hb m 1).hasSum.tendsto_sum_nat
  have hLHS : Tendsto (fun K : ℕ ↦ PowerSeries.coeff n (p * S K)) atTop
      (𝓝 (PowerSeries.coeff n (p * rawMomentSeries b hb 1))) := by
    simp_rw [PowerSeries.coeff_mul n p]
    exact tendsto_finsetSum _ fun ij _ ↦ tendsto_const_nhds.mul (hS_lim ij.2)
  have hS_id : ∀ M : ℕ, p * S (M + 2) =
      (p * L + L * H * (PowerSeries.C 2 - T)) -
        PowerSeries.C ((M + 2 : ℕ) : ℝ) * (L * T ^ M * H) +
        PowerSeries.C ((M + 1 : ℕ) : ℝ) * (L * T ^ (M + 1) * H) := fun M ↦ by
    have hsum : S (M + 2) = L + L * H *
        ∑ m ∈ Finset.range M, PowerSeries.C ((m + 2 : ℕ) : ℝ) * T ^ m := by
      simp only [S, Finset.sum_range_succ' _ (M + 1), Finset.sum_range_succ' _ M]
      have hr : ∑ m ∈ Finset.range M,
            PowerSeries.C ((m + 1 + 1 : ℕ) : ℝ) * (slicePoly b (m + 1 + 1) : ℝ⟦X⟧) =
          L * H * ∑ m ∈ Finset.range M, PowerSeries.C ((m + 2 : ℕ) : ℝ) * T ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        change PowerSeries.C ((m + 2 : ℕ) : ℝ) * (slicePoly b (m + 2) : ℝ⟦X⟧) = _
        simp only [slicePoly_add_two, Polynomial.coe_mul, Polynomial.coe_pow, L, T, H]; ring
      rw [hr]
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, zero_add, Nat.cast_one, map_one,
        one_mul, slicePoly_one, L]; ring
    rw [hsum, mul_add, mul_left_comm p (L * H), one_sub_sq_mul_weighted_geom T M]; ring
  have hs_n : Summable fun k : ℕ ↦ (k : ℝ) * evilHitProb b hb n k := by
    simpa only [pow_one] using summable_pow_mul_evilHitProb b hb n 1
  have hsc : ∀ k : ℕ,
      PowerSeries.coeff n (L * T ^ k * H) = evilHitProb b hb n (k + 2) := fun k ↦ by
    rw [← Polynomial.coe_pow, ← Polynomial.coe_mul, ← Polynomial.coe_mul, ← slicePoly_add_two,
      Polynomial.coeff_coe, coeff_slicePoly_eq_evilHitProb b hb n (k + 2)]
  have htail1 : Tendsto (fun M : ℕ ↦
      PowerSeries.coeff n (PowerSeries.C ((M + 2 : ℕ) : ℝ) * (L * T ^ M * H))) atTop (𝓝 0) := by
    simp_rw [PowerSeries.coeff_C_mul, hsc]
    exact hs_n.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 2)
  have htail2 : Tendsto (fun M : ℕ ↦
      PowerSeries.coeff n (PowerSeries.C ((M + 1 : ℕ) : ℝ) * (L * T ^ (M + 1) * H)))
      atTop (𝓝 0) := by
    simp_rw [PowerSeries.coeff_C_mul, hsc]
    refine squeeze_zero (fun M ↦ mul_nonneg (by positivity) (evilHitProb_nonneg b hb n (M + 3)))
      (fun M ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : M + 1 ≤ M + 3))
        (evilHitProb_nonneg b hb n (M + 3)))
      (hs_n.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 3))
  have hsub : ∀ M : ℕ, PowerSeries.coeff n (p * S (M + 2)) =
      PowerSeries.coeff n (p * L + L * H * (PowerSeries.C 2 - T)) -
        PowerSeries.coeff n (PowerSeries.C ((M + 2 : ℕ) : ℝ) * (L * T ^ M * H)) +
        PowerSeries.coeff n (PowerSeries.C ((M + 1 : ℕ) : ℝ) * (L * T ^ (M + 1) * H)) :=
    fun M ↦ by rw [hS_id M, map_add, map_sub]
  have hRHS : Tendsto (fun M : ℕ ↦ PowerSeries.coeff n (p * S (M + 2))) atTop
      (𝓝 (PowerSeries.coeff n (p * L + L * H * (PowerSeries.C 2 - T)))) := by
    simp_rw [hsub]
    simpa only [sub_zero, add_zero] using (tendsto_const_nhds.sub htail1).add htail2
  exact tendsto_nhds_unique (hLHS.comp (tendsto_add_atTop_nat 2)) hRHS

private lemma reducedDenomPoly_eq_C_mul_one_sub_leadPoly {b : ℕ} (hb : 1 < b) :
    reducedDenomPoly b = Polynomial.C ((b - 1 : ℕ) : ℝ) * (1 - leadPoly b) := by
  rw [reducedDenomPoly_def, leadPoly_def, ← Finset.mul_sum, mul_sub, mul_one, ← mul_assoc,
    ← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Polynomial.C_1, one_mul]

/-- Exact cleared-denominator algebraic identity in `ℝ⟦X⟧` for the first raw moment generating
series `rawMomentSeries b hb 1` in any base `b > 1`. -/
theorem reducedDenomPoly_sq_mul_rawMomentSeries_one (b : ℕ) [NeZero b] (hb : 1 < b) :
    (reducedDenomPoly b : ℝ⟦X⟧) ^ 2 * rawMomentSeries b hb 1 =
      PowerSeries.C ((b - 1 : ℕ) : ℝ) * (leadPoly b : ℝ⟦X⟧) *
        (PowerSeries.C ((b - 1 : ℕ) : ℝ) + (leadPoly b : ℝ⟦X⟧)) := by
  let S : Polynomial ℝ := ∑ d ∈ Finset.Ico 1 b, Polynomial.X ^ d
  let u : Polynomial ℝ := Polynomial.C ((b - 1 : ℕ) : ℝ)
  have hCb : Polynomial.C (b : ℝ) = u + 1 := by
    have hcb_R : (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_sub hb.le, Nat.cast_one]; ring
    dsimp only [u]; rw [hcb_R, map_add, map_one]
  have hS_range : ∑ d ∈ Finset.range b, Polynomial.X ^ d = 1 + S := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (NeZero.pos b), zero_add, pow_zero]
  have hmul_bT : Polynomial.C (b : ℝ) * (1 - tailPoly b) = reducedDenomPoly b := by
    rw [tailPoly_def, ← Finset.mul_sum, hS_range, reducedDenomPoly_def, mul_sub, mul_one,
      ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)),
      Polynomial.C_1, one_mul, hCb]; dsimp only [u, S]; ring
  have hmul_bH : Polynomial.C (b : ℝ) * hitTailPoly b = u * leadPoly b := by
    have h1 : Polynomial.C (b : ℝ) * hitTailPoly b = S := by
      rw [hitTailPoly_def, ← Finset.mul_sum, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne b)), Polynomial.C_1, one_mul]
    have h2 : u * leadPoly b = S := by
      rw [leadPoly_def, ← Finset.mul_sum, ← mul_assoc, ← Polynomial.C_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Polynomial.C_1, one_mul]
    exact h1.trans h2.symm
  have hpoly : Polynomial.C (b : ℝ) ^ 2 * ((1 - tailPoly b) ^ 2 * leadPoly b +
        leadPoly b * hitTailPoly b * (Polynomial.C 2 - tailPoly b)) =
      u * leadPoly b * (u + leadPoly b) := by
    have hmul_b2T : Polynomial.C (b : ℝ) * (Polynomial.C 2 - tailPoly b) =
        u + 1 + reducedDenomPoly b := by
      rw [show Polynomial.C (2 : ℝ) - tailPoly b = 1 + (1 - tailPoly b) by rw [map_ofNat]; ring,
        mul_add, mul_one, hmul_bT, hCb]
    calc Polynomial.C (b : ℝ) ^ 2 * ((1 - tailPoly b) ^ 2 * leadPoly b +
          leadPoly b * hitTailPoly b * (Polynomial.C 2 - tailPoly b))
        = (Polynomial.C (b : ℝ) * (1 - tailPoly b)) ^ 2 * leadPoly b +
            leadPoly b * (Polynomial.C (b : ℝ) * hitTailPoly b) *
              (Polynomial.C (b : ℝ) * (Polynomial.C 2 - tailPoly b)) := by ring
      _ = u * leadPoly b * (u + leadPoly b) := by
            rw [hmul_bT, hmul_bH, hmul_b2T, reducedDenomPoly_eq_C_mul_one_sub_leadPoly hb]
            dsimp only [u]; ring
  have hmul_bT_ser : PowerSeries.C (b : ℝ) * (1 - (tailPoly b : ℝ⟦X⟧)) =
      (reducedDenomPoly b : ℝ⟦X⟧) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C]
      using congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) hmul_bT
  rw [show (reducedDenomPoly b : ℝ⟦X⟧) ^ 2 * rawMomentSeries b hb 1 =
      PowerSeries.C (b : ℝ) ^ 2 * ((1 - (tailPoly b : ℝ⟦X⟧)) ^ 2 * rawMomentSeries b hb 1) by
        rw [← hmul_bT_ser]; ring, one_sub_tailPoly_sq_mul_rawMomentSeries_one b hb]
  simpa only [u, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_pow,
    Polynomial.coe_one, Polynomial.coe_C] using congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧)) hpoly

/-- First-moment convolution identity expressing `(b - 1) * rawMomentSeries b hb 1` in terms of
`evilSeries b hb ^ 2` for all `b > 1`. -/
theorem rawMomentSeries_one_eq_mul_evilSeries_sq (b : ℕ) [NeZero b] (hb : 1 < b) :
    PowerSeries.C ((b - 1 : ℕ) : ℝ) * rawMomentSeries b hb 1 =
      (leadPoly b : ℝ⟦X⟧) * (PowerSeries.C ((b - 1 : ℕ) : ℝ) + (leadPoly b : ℝ⟦X⟧)) *
        evilSeries b hb ^ 2 := by
  let D : ℝ⟦X⟧ := (reducedDenomPoly b : ℝ⟦X⟧); let u : ℝ⟦X⟧ := PowerSeries.C ((b - 1 : ℕ) : ℝ)
  let P : ℝ⟦X⟧ := (leadPoly b : ℝ⟦X⟧) * (u + (leadPoly b : ℝ⟦X⟧))
  have hDM : D ^ 2 * rawMomentSeries b hb 1 = u * P := by
    dsimp only [D, u, P]; rw [← mul_assoc]; exact reducedDenomPoly_sq_mul_rawMomentSeries_one b hb
  refine ((isUnit_reducedDenomPoly hb).pow 2).mul_right_inj.mp ?_
  calc D ^ 2 * (u * rawMomentSeries b hb 1) = u * (D ^ 2 * rawMomentSeries b hb 1) := by ring
    _ = u * (u * P) := by rw [hDM]
    _ = P * (D * evilSeries b hb) ^ 2 := by rw [reducedDenomPoly_mul_evilSeries b hb]; ring
    _ = D ^ 2 * (P * evilSeries b hb ^ 2) := by ring

private lemma rawMomentSum_one_eq_conv (b : ℕ) [NeZero b] (hb : 1 < b) {n : ℕ} (hn : 1 ≤ n) :
    ((b - 1 : ℕ) : ℝ) * rawMomentSum b hb 1 n =
      (b : ℝ) * (∑ j ∈ Finset.range (n + 1), evilProb b hb j * evilProb b hb (n - j)) -
        ((b + 1 : ℕ) : ℝ) * evilProb b hb n := by
  have hu : IsUnit (PowerSeries.C ((b - 1 : ℕ) : ℝ) : ℝ⟦X⟧) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_C]
    exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hrel := reducedDenomPoly_mul_evilSeries b hb
  have hd_coe : (reducedDenomPoly b : ℝ⟦X⟧) =
      PowerSeries.C ((b - 1 : ℕ) : ℝ) * (1 - (leadPoly b : ℝ⟦X⟧)) := by
    simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C]
      using congrArg (fun q : Polynomial ℝ ↦ (q : ℝ⟦X⟧))
        (reducedDenomPoly_eq_C_mul_one_sub_leadPoly hb)
  rw [hd_coe, mul_assoc] at hrel
  have h1 : (1 - (leadPoly b : ℝ⟦X⟧)) * evilSeries b hb = 1 :=
    hu.mul_right_inj.mp (hrel.trans (mul_one _).symm)
  have hL : (leadPoly b : ℝ⟦X⟧) * evilSeries b hb = evilSeries b hb - 1 := by
    linear_combination -h1
  have hcb : PowerSeries.C (b : ℝ) = PowerSeries.C ((b - 1 : ℕ) : ℝ) + 1 := by
    rw [show (b : ℝ) = ((b - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hb.le, Nat.cast_one]; ring,
      map_add, map_one]
  have hcb1 : PowerSeries.C ((b + 1 : ℕ) : ℝ) = PowerSeries.C ((b - 1 : ℕ) : ℝ) + 2 := by
    rw [show ((b + 1 : ℕ) : ℝ) = ((b - 1 : ℕ) : ℝ) + 2 by
      rw [Nat.cast_add, Nat.cast_sub hb.le, Nat.cast_one]; ring, map_add, map_ofNat]
  have hser : PowerSeries.C ((b - 1 : ℕ) : ℝ) * rawMomentSeries b hb 1 =
      PowerSeries.C (b : ℝ) * evilSeries b hb ^ 2 -
        PowerSeries.C ((b + 1 : ℕ) : ℝ) * evilSeries b hb + 1 := by
    calc PowerSeries.C ((b - 1 : ℕ) : ℝ) * rawMomentSeries b hb 1
        = ((leadPoly b : ℝ⟦X⟧) * evilSeries b hb) *
            (PowerSeries.C ((b - 1 : ℕ) : ℝ) * evilSeries b hb +
              (leadPoly b : ℝ⟦X⟧) * evilSeries b hb) := by
            rw [rawMomentSeries_one_eq_mul_evilSeries_sq b hb]; ring
      _ = PowerSeries.C (b : ℝ) * evilSeries b hb ^ 2 -
            PowerSeries.C ((b + 1 : ℕ) : ℝ) * evilSeries b hb + 1 := by rw [hL, hcb, hcb1]; ring
  have hc := congrArg (PowerSeries.coeff n) hser
  have hsq : PowerSeries.coeff n (evilSeries b hb ^ 2) =
      ∑ j ∈ Finset.range (n + 1), evilProb b hb j * evilProb b hb (n - j) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_evilSeries, coeff_evilSeries]
  rw [PowerSeries.coeff_C_mul, coeff_rawMomentSeries, map_add, map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, hsq, coeff_evilSeries, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero] at hc
  exact hc

end FirstMomentSeries

/-! ### Certified base-`10` `n = 666` probability and reciprocal bounds -/

section BaseTenProbability

private abbrev Vec9 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
private abbrev Mat9 := Vec9 × Vec9 × Vec9 × Vec9 × Vec9 × Vec9 × Vec9 × Vec9 × Vec9

private def ofFnV (f : ℕ → ℕ) : Vec9 := (f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8)

private def getV : Vec9 → ℕ → ℕ
  | (x0, _, _, _, _, _, _, _, _), 0 => x0 | (_, x1, _, _, _, _, _, _, _), 1 => x1
  | (_, _, x2, _, _, _, _, _, _), 2 => x2 | (_, _, _, x3, _, _, _, _, _), 3 => x3
  | (_, _, _, _, x4, _, _, _, _), 4 => x4 | (_, _, _, _, _, x5, _, _, _), 5 => x5
  | (_, _, _, _, _, _, x6, _, _), 6 => x6 | (_, _, _, _, _, _, _, x7, _), 7 => x7
  | (_, _, _, _, _, _, _, _, x8), 8 => x8 | _, _ + 9 => 0

private def ofFnM (f : ℕ → ℕ → ℕ) : Mat9 :=
  (ofFnV (f 0), ofFnV (f 1), ofFnV (f 2), ofFnV (f 3), ofFnV (f 4),
   ofFnV (f 5), ofFnV (f 6), ofFnV (f 7), ofFnV (f 8))

private def getM : Mat9 → ℕ → ℕ → ℕ
  | (r0, _, _, _, _, _, _, _, _), 0, j => getV r0 j
  | (_, r1, _, _, _, _, _, _, _), 1, j => getV r1 j
  | (_, _, r2, _, _, _, _, _, _), 2, j => getV r2 j
  | (_, _, _, r3, _, _, _, _, _), 3, j => getV r3 j
  | (_, _, _, _, r4, _, _, _, _), 4, j => getV r4 j
  | (_, _, _, _, _, r5, _, _, _), 5, j => getV r5 j
  | (_, _, _, _, _, _, r6, _, _), 6, j => getV r6 j
  | (_, _, _, _, _, _, _, r7, _), 7, j => getV r7 j
  | (_, _, _, _, _, _, _, _, r8), 8, j => getV r8 j
  | _, _ + 9, _ => 0

private def sum9 (f : ℕ → ℕ) : ℕ :=
  ((f 0 + f 1) + (f 2 + f 3)) + ((f 4 + f 5) + (f 6 + (f 7 + f 8)))

private def initV : Vec9 := (1, 0, 0, 0, 0, 0, 0, 0, 0)
private def zeroV : Vec9 := (0, 0, 0, 0, 0, 0, 0, 0, 0)
private def addV (u v : Vec9) : Vec9 := ofFnV fun i ↦ getV u i + getV v i
private def matVec (m : Mat9) (v : Vec9) : Vec9 :=
  ofFnV fun i ↦ sum9 fun j ↦ getM m i j * getV v j
private def matMul (a b : Mat9) : Mat9 := ofFnM fun i k ↦ sum9 fun j ↦ getM a i j * getM b j k
private def matAdd (a b : Mat9) : Mat9 := ofFnM fun i j ↦ getM a i j + getM b i j

private def matId9 : Mat9 :=
  ((1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0, 0),
   (0, 0, 0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0, 0),
   (0, 0, 0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 0, 0, 0, 1))

private def matZero9 : Mat9 := (zeroV, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV)
private def companionRow0 : Vec9 := (1, 9, 81, 729, 6561, 59049, 531441, 4782969, 43046721)

private def companion9 : Mat9 :=
  (companionRow0, (1, 0, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0, 0),
   (0, 0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0, 0),
   (0, 0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 0, 1, 0, 0), (0, 0, 0, 0, 0, 0, 0, 1, 0))

private def topRow9 : Mat9 :=
  (companionRow0, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV, zeroV)

private def dualMul9 (p q : Mat9 × Mat9) : Mat9 × Mat9 :=
  (matMul p.1 q.1, matAdd (matMul p.2 q.1) (matMul p.1 q.2))

private def dualPowFuel : ℕ → ℕ → Mat9 × Mat9
  | 0, _ => (matId9, matZero9)
  | _ + 1, 0 => (matId9, matZero9)
  | fuel + 1, n =>
      let h := dualPowFuel fuel (n / 2)
      let sq := dualMul9 h h
      if n % 2 = 1 then dualMul9 sq (companion9, topRow9) else sq

private def dualAct9 (p : Mat9 × Mat9) (vw : Vec9 × Vec9) : Vec9 × Vec9 :=
  (matVec p.1 vw.1, addV (matVec p.2 vw.1) (matVec p.1 vw.2))

private def evilDualStep10 (vw : Vec9 × Vec9) : Vec9 × Vec9 :=
  dualAct9 (companion9, topRow9) vw

/-- Scaled base-`10` numerator sequence `c(n) = 9^n * a_{10}(n)` satisfying `c(0) = 1` and
`c(n) = ∑_{1 ≤ d < 10, d ≤ n} 9^(d - 1) * c(n - d)` for `n ≥ 1`, evaluated via fast binary
exponentiation of the `9`-tuple sliding-window companion operator. -/
def scaledEvilCount10 (n : ℕ) : ℕ := (dualPowFuel n n).1.1.1

private def fastConv10 (n : ℕ) : ℕ :=
  let p := dualPowFuel n n; p.1.1.1 + p.2.1.1

/-- At `n = 0`, `scaledEvilCount10 0 = 1`. -/
@[simp]
theorem scaledEvilCount10_zero : scaledEvilCount10 0 = 1 := (rfl)

private lemma getV_zero (v : Vec9) : getV v 0 = v.1 := by
  rcases v with ⟨_, _, _, _, _, _, _, _, _⟩; rfl

private lemma getV_ofFnV (f : ℕ → ℕ) {i : ℕ} (hi : i < 9) : getV (ofFnV f) i = f i := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> solve | rfl | omega

private lemma vec9_ext {u v : Vec9} (h : ∀ i < 9, getV u i = getV v i) : u = v := by
  rcases u with ⟨_, _, _, _, _, _, _, _, _⟩; rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
  exact Prod.ext (h 0 (by omega)) (Prod.ext (h 1 (by omega)) (Prod.ext (h 2 (by omega))
    (Prod.ext (h 3 (by omega)) (Prod.ext (h 4 (by omega)) (Prod.ext (h 5 (by omega))
      (Prod.ext (h 6 (by omega)) (Prod.ext (h 7 (by omega)) (h 8 (by omega)))))))))

private lemma getM_ofFnM (f : ℕ → ℕ → ℕ) {i j : ℕ} (hi : i < 9) (hj : j < 9) :
    getM (ofFnM f) i j = f i j := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    solve | exact getV_ofFnV (f _) hj | omega

private lemma sum9_eq_sum (f : ℕ → ℕ) : sum9 f = ∑ k ∈ Finset.range 9, f k := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sum9]; ring

private lemma addV_assoc (u v w : Vec9) : addV (addV u v) w = addV u (addV v w) :=
  vec9_ext fun i hi ↦ by simp only [addV, getV_ofFnV _ hi, add_assoc]

private lemma matVec_addV (m : Mat9) (u v : Vec9) :
    matVec m (addV u v) = addV (matVec m u) (matVec m v) := by
  refine vec9_ext fun i hi ↦ ?_
  have hL : getV (matVec m (addV u v)) i =
      ∑ j ∈ Finset.range 9, (getM m i j * getV u j + getM m i j * getV v j) := by
    rw [matVec, getV_ofFnV _ hi, sum9_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [addV, getV_ofFnV _ (Finset.mem_range.mp hj), mul_add]
  have hR : getV (addV (matVec m u) (matVec m v)) i =
      (∑ j ∈ Finset.range 9, getM m i j * getV u j) +
        ∑ j ∈ Finset.range 9, getM m i j * getV v j := by
    rw [addV, getV_ofFnV _ hi, matVec, matVec, getV_ofFnV _ hi, getV_ofFnV _ hi,
      sum9_eq_sum, sum9_eq_sum]
  rw [hL, hR, Finset.sum_add_distrib]

private lemma matVec_matAdd (a b : Mat9) (v : Vec9) :
    matVec (matAdd a b) v = addV (matVec a v) (matVec b v) := by
  refine vec9_ext fun i hi ↦ ?_
  have hL : getV (matVec (matAdd a b) v) i =
      ∑ j ∈ Finset.range 9, (getM a i j * getV v j + getM b i j * getV v j) := by
    rw [matVec, getV_ofFnV _ hi, sum9_eq_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [matAdd, getM_ofFnM _ hi (Finset.mem_range.mp hj), add_mul]
  have hR : getV (addV (matVec a v) (matVec b v)) i =
      (∑ j ∈ Finset.range 9, getM a i j * getV v j) +
        ∑ j ∈ Finset.range 9, getM b i j * getV v j := by
    rw [addV, getV_ofFnV _ hi, matVec, matVec, getV_ofFnV _ hi, getV_ofFnV _ hi,
      sum9_eq_sum, sum9_eq_sum]
  rw [hL, hR, Finset.sum_add_distrib]

private lemma matVec_matMul (a b : Mat9) (v : Vec9) :
    matVec (matMul a b) v = matVec a (matVec b v) := by
  refine vec9_ext fun i hi ↦ ?_
  have hL : getV (matVec (matMul a b) v) i =
      ∑ k ∈ Finset.range 9, ∑ j ∈ Finset.range 9, getM a i j * (getM b j k * getV v k) := by
    rw [matVec, getV_ofFnV _ hi, sum9_eq_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [matMul, getM_ofFnM _ hi (Finset.mem_range.mp hk), sum9_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  have hR : getV (matVec a (matVec b v)) i =
      ∑ j ∈ Finset.range 9, ∑ k ∈ Finset.range 9, getM a i j * (getM b j k * getV v k) := by
    rw [matVec, getV_ofFnV _ hi, sum9_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [matVec, getV_ofFnV _ (Finset.mem_range.mp hj), sum9_eq_sum, Finset.mul_sum]
  rw [hL, hR, Finset.sum_comm]

private lemma dualAct9_dualMul9 (p q : Mat9 × Mat9) (vw : Vec9 × Vec9) :
    dualAct9 (dualMul9 p q) vw = dualAct9 p (dualAct9 q vw) := by
  simp only [dualAct9, dualMul9, matVec_matMul, matVec_matAdd, matVec_addV, addV_assoc]

private lemma dualAct9_id (vw : Vec9 × Vec9) : dualAct9 (matId9, matZero9) vw = vw := by
  rcases vw with ⟨⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩⟩
  simp [dualAct9, matId9, matZero9, zeroV, matVec, addV, ofFnV, sum9, getM, getV]

private lemma dualAct9_dualPowFuel :
    ∀ (fuel n : ℕ), n ≤ fuel → ∀ vw : Vec9 × Vec9,
      dualAct9 (dualPowFuel fuel n) vw = evilDualStep10^[n] vw
  | 0, n, hn, vw => by
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0; simpa [dualPowFuel] using dualAct9_id vw
  | _ + 1, 0, _, vw => by simpa [dualPowFuel] using dualAct9_id vw
  | fuel + 1, n + 1, hn, vw => by
      have ih := dualAct9_dualPowFuel fuel ((n + 1) / 2) (by omega)
      simp only [dualPowFuel]
      split_ifs with hodd
      · rw [dualAct9_dualMul9, dualAct9_dualMul9, ih, ih]
        change evilDualStep10^[(n + 1) / 2]
          (evilDualStep10^[(n + 1) / 2] (evilDualStep10 vw)) = evilDualStep10^[n + 1] vw
        rw [← Function.iterate_add_apply evilDualStep10,
          ← Function.iterate_succ_apply evilDualStep10]
        exact congrArg (fun m ↦ evilDualStep10^[m] vw) (by omega)
      · rw [dualAct9_dualMul9, ih, ih, ← Function.iterate_add_apply evilDualStep10]
        exact congrArg (fun m ↦ evilDualStep10^[m] vw) (by omega)

private lemma matVec_initV_fst (m : Mat9) : (matVec m initV).1 = m.1.1 := by
  rcases m with ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _⟩
  simp [matVec, ofFnV, sum9, getM, getV, initV]

private lemma scaledEvilCount10_eq_iter (n : ℕ) :
    scaledEvilCount10 n = (evilDualStep10^[n] (initV, initV)).1.1 := by
  rw [← dualAct9_dualPowFuel n n le_rfl (initV, initV)]
  simp [scaledEvilCount10, dualAct9, matVec_initV_fst]

private lemma fastConv10_eq_iter (n : ℕ) :
    fastConv10 n = (evilDualStep10^[n] (initV, initV)).2.1 := by
  rw [← dualAct9_dualPowFuel n n le_rfl (initV, initV)]
  simp [fastConv10, dualAct9, addV, ofFnV, getV_zero, matVec_initV_fst, Nat.add_comm]

private lemma getV_companion_succ (v : Vec9) {k : ℕ} (hk : k < 8) :
    getV (matVec companion9 v) (k + 1) = getV v k := by
  rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    solve | simp [matVec, ofFnV, sum9, companion9, getM, getV] | omega

private lemma getV_dual_snd_succ (vw : Vec9 × Vec9) {k : ℕ} (hk : k < 8) :
    getV (evilDualStep10 vw).2 (k + 1) = getV vw.2 k := by
  rcases vw with ⟨⟨_, _, _, _, _, _, _, _, _⟩, ⟨_, _, _, _, _, _, _, _, _⟩⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    solve | simp [evilDualStep10, dualAct9, addV, matVec, ofFnV, sum9, companion9, topRow9,
              zeroV, getM, getV] | omega

private lemma getV_init_succ (k : ℕ) : getV initV (k + 1) = 0 := by
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;> rfl

private lemma getV_iter_fst (k : ℕ) (hk : k < 9) (n : ℕ) :
    getV (evilDualStep10^[n] (initV, initV)).1 k =
      if k ≤ n then scaledEvilCount10 (n - k) else 0 := by
  induction k generalizing n with
  | zero =>
    rcases h : (evilDualStep10^[n] (initV, initV)).1 with ⟨_, _, _, _, _, _, _, _, _⟩
    simp [getV, scaledEvilCount10_eq_iter, h]
  | succ k ih =>
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply, getV_init_succ, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    | succ n =>
      rw [Function.iterate_succ_apply']
      change getV (matVec companion9 (evilDualStep10^[n] (initV, initV)).1) (k + 1) = _
      rw [getV_companion_succ _ (by omega), ih (by omega) n]; simp

private lemma getV_iter_snd (k : ℕ) (hk : k < 9) (n : ℕ) :
    getV (evilDualStep10^[n] (initV, initV)).2 k =
      if k ≤ n then fastConv10 (n - k) else 0 := by
  induction k generalizing n with
  | zero =>
    rcases h : (evilDualStep10^[n] (initV, initV)).2 with ⟨_, _, _, _, _, _, _, _, _⟩
    simp [getV, fastConv10_eq_iter, h]
  | succ k ih =>
    cases n with
    | zero =>
      rw [Function.iterate_zero_apply, getV_init_succ, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    | succ n =>
      rw [Function.iterate_succ_apply', getV_dual_snd_succ _ (by omega), ih (by omega) n]; simp

private lemma matVec_companion_fst_eq_sum (v : Vec9) :
    (matVec companion9 v).1 = ∑ d ∈ Finset.Ico 1 10, 9 ^ (d - 1) * getV v (d - 1) ∧
      (matVec topRow9 v).1 = (matVec companion9 v).1 := by
  refine ⟨?_, rfl⟩
  rcases v with ⟨_, _, _, _, _, _, _, _, _⟩
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [show 10 - 1 = 9 from rfl, Nat.add_sub_cancel_left, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, matVec, ofFnV, sum9, companion9, companionRow0,
    getM, getV]
  ring

/-- Exact `9`-term linear recurrence satisfied by `scaledEvilCount10` for all `1 ≤ n`. -/
theorem scaledEvilCount10_recurrence {n : ℕ} (hn : 1 ≤ n) :
    scaledEvilCount10 n =
      ∑ d ∈ Finset.Ico 1 10, if d ≤ n then 9 ^ (d - 1) * scaledEvilCount10 (n - d) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, scaledEvilCount10_eq_iter (m + 1), Function.iterate_succ_apply']
  change (matVec companion9 (evilDualStep10^[m] (initV, initV)).1).1 = _
  rw [(matVec_companion_fst_eq_sum _).1]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_mem := Finset.mem_Ico.mp hd
  rw [getV_iter_fst (d - 1) (by omega) m]
  split_ifs with h1 h2 h2 <;> [rw [show m - (d - 1) = m + 1 - d by omega]; omega; omega; simp]

private lemma fastConv10_recurrence {n : ℕ} (hn : 1 ≤ n) :
    fastConv10 n = scaledEvilCount10 n +
      ∑ d ∈ Finset.Ico 1 10, if d ≤ n then 9 ^ (d - 1) * fastConv10 (n - d) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 1 m, fastConv10_eq_iter (m + 1), Function.iterate_succ_apply']
  let st := evilDualStep10^[m] (initV, initV)
  change (addV (matVec topRow9 st.1) (matVec companion9 st.2)).1 = _
  have hadd : (addV (matVec topRow9 st.1) (matVec companion9 st.2)).1 =
      (matVec topRow9 st.1).1 + (matVec companion9 st.2).1 := by simp [addV, ofFnV, getV_zero]
  have hfst : (matVec companion9 st.1).1 = scaledEvilCount10 (m + 1) := by
    rw [scaledEvilCount10_eq_iter (m + 1), Function.iterate_succ_apply']; rfl
  rw [hadd, (matVec_companion_fst_eq_sum st.1).2, hfst, (matVec_companion_fst_eq_sum st.2).1]
  congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_mem := Finset.mem_Ico.mp hd
  rw [getV_iter_snd (d - 1) (by omega) m]
  split_ifs with h1 h2 h2 <;> [rw [show m - (d - 1) = m + 1 - d by omega]; omega; omega; simp]

private lemma sum_Ico_scale_nine (f : ℕ → ℕ) {g : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hg : ∀ m < n, g m = (f m : ℝ) / (9 : ℝ) ^ m) :
    (∑ d ∈ Finset.Ico 1 10, if d ≤ n then g (n - d) else 0) =
      ((∑ d ∈ Finset.Ico 1 10, if d ≤ n then 9 ^ (d - 1) * f (n - d) else 0 : ℕ) : ℝ) /
        (9 : ℝ) ^ (n - 1) := by
  rw [Nat.cast_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
  split_ifs with hdn
  · rw [hg (n - d) (by omega)]
    have hpow : (9 : ℝ) ^ (n - 1) = (9 : ℝ) ^ (d - 1) * (9 : ℝ) ^ (n - d) := by
      rw [← pow_add]; congr 1; omega
    push_cast; rw [hpow]
    have h9d : (9 : ℝ) ^ (d - 1) ≠ 0 := by positivity
    have h9nd : (9 : ℝ) ^ (n - d) ≠ 0 := by positivity
    field_simp [h9d, h9nd]
  · simp

/-- Exact rational representation of `evilProb 10 (by decide) n` for every `n : ℕ`:
`a_{10}(n) = scaledEvilCount10 n / 9^n`. -/
theorem evilProb_ten_eq_scaledEvilCount10 (n : ℕ) :
    evilProb 10 (by decide) n = (scaledEvilCount10 n : ℝ) / (9 : ℝ) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hrec := evilProb_recurrence 10 (by decide) hn
      rw [show ((10 - 1 : ℕ) : ℝ) = 9 by norm_num, sum_Ico_scale_nine scaledEvilCount10 hn ih,
        ← scaledEvilCount10_recurrence hn] at hrec
      have h9m1 : (9 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      rw [show (9 : ℝ) ^ n = 9 * (9 : ℝ) ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
      field_simp [h9m1] at hrec ⊢; linarith

private lemma scaledEvilCount10_pos (n : ℕ) : 0 < scaledEvilCount10 n := by
  have hp := evilProb_pos 10 (by decide) n
  rw [evilProb_ten_eq_scaledEvilCount10, div_pos_iff_of_pos_right (by positivity)] at hp
  exact_mod_cast hp

/-- Exact rational representation of the base-`10` `666`-evil probability `a_{10}(666)`. -/
theorem evilProb_ten_666_eq :
    evilProb 10 (by decide) 666 = (scaledEvilCount10 666 : ℝ) / (9 : ℝ) ^ 666 :=
  evilProb_ten_eq_scaledEvilCount10 666

/-- Certified `89`-decimal-place lower bound on `evilProb 10 (by decide) 666`. -/
theorem evilProb_ten_666_lower :
    ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794625 :
        ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) ≤ evilProb 10 (by decide) 666 := by
  have hnat :
      19999999999999999999999999999999999999999999999999999999999999978337773162864760552794625 *
          (9 ^ 222) ^ 3 ≤ scaledEvilCount10 666 * 10 ^ 89 := by decide
  rw [evilProb_ten_666_eq, div_le_div_iff₀ (by positivity) (by positivity),
    show (9 : ℝ) ^ 666 = ((9 : ℝ) ^ 222) ^ 3 by rw [← pow_mul]]
  exact_mod_cast hnat

/-- Certified `89`-decimal-place strict upper bound on `evilProb 10 (by decide) 666`. -/
theorem evilProb_ten_666_upper :
    evilProb 10 (by decide) 666 <
      ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794626 :
          ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) := by
  have hnat : scaledEvilCount10 666 * 10 ^ 89 <
      19999999999999999999999999999999999999999999999999999999999999978337773162864760552794626 *
        (9 ^ 222) ^ 3 := by decide
  rw [evilProb_ten_666_eq, div_lt_div_iff₀ (by positivity) (by positivity),
    show (9 : ℝ) ^ 666 = ((9 : ℝ) ^ 222) ^ 3 by rw [← pow_mul]]
  exact_mod_cast hnat

/-- Certified `69`-decimal-place lower bound on `(evilProb 10 (by decide) 666)⁻¹`. -/
theorem inv_evilProb_ten_666_lower :
    ((5000000000000000000000000000000000000000000000000000000000000005415556 : ℕ) : ℝ) /
        ((10 ^ 69 : ℕ) : ℝ) ≤ (evilProb 10 (by decide) 666)⁻¹ := by
  have hnat : 5000000000000000000000000000000000000000000000000000000000000005415556 *
      scaledEvilCount10 666 ≤ (9 ^ 222) ^ 3 * 10 ^ 69 := by decide
  have hpos : (0 : ℝ) < scaledEvilCount10 666 := by exact_mod_cast scaledEvilCount10_pos 666
  rw [evilProb_ten_666_eq, inv_div, div_le_div_iff₀ (by positivity) hpos,
    show (9 : ℝ) ^ 666 = ((9 : ℝ) ^ 222) ^ 3 by rw [← pow_mul]]
  exact_mod_cast hnat

/-- Certified `69`-decimal-place strict upper bound on `(evilProb 10 (by decide) 666)⁻¹`. -/
theorem inv_evilProb_ten_666_upper :
    (evilProb 10 (by decide) 666)⁻¹ <
      ((5000000000000000000000000000000000000000000000000000000000000005415557 : ℕ) : ℝ) /
        ((10 ^ 69 : ℕ) : ℝ) := by
  have hnat : (9 ^ 222) ^ 3 * 10 ^ 69 <
      5000000000000000000000000000000000000000000000000000000000000005415557 *
        scaledEvilCount10 666 := by decide
  have hpos : (0 : ℝ) < scaledEvilCount10 666 := by exact_mod_cast scaledEvilCount10_pos 666
  rw [evilProb_ten_666_eq, inv_div, div_lt_div_iff₀ hpos (by positivity),
    show (9 : ℝ) ^ 666 = ((9 : ℝ) ^ 222) ^ 3 by rw [← pow_mul]]
  exact_mod_cast hnat

/-- Strict inequality certifying `(evilProb 10 (by decide) 666)⁻¹ < 5.000...005415558`
(`62` zeros after the decimal point). -/
theorem inv_evilProb_ten_666_lt_footnote :
    (evilProb 10 (by decide) 666)⁻¹ <
      ((5000000000000000000000000000000000000000000000000000000000000005415558 : ℕ) : ℝ) /
        ((10 ^ 69 : ℕ) : ℝ) := by
  refine inv_evilProb_ten_666_upper.trans ?_
  exact div_lt_div_of_pos_right (by exact_mod_cast (by decide :
    5000000000000000000000000000000000000000000000000000000000000005415557 <
      5000000000000000000000000000000000000000000000000000000000000005415558)) (by positivity)

/-- Certified `67`-decimal-place lower bound `5 + 54155 / 10^67 ≤ a_{10}(666)⁻¹` matching the
`Fact` display (`hodes.tex`, lines 85-87). -/
theorem inv_evilProb_ten_666_fact_lower :
    5 + (54155 : ℝ) / ((10 ^ 67 : ℕ) : ℝ) ≤ (evilProb 10 (by decide) 666)⁻¹ := by
  refine le_trans ?_ inv_evilProb_ten_666_lower
  norm_num

/-- Certified `67`-decimal-place strict upper bound `a_{10}(666)⁻¹ < 5 + 54156 / 10^67` matching
the `Fact` display (`hodes.tex`, lines 85-87). -/
theorem inv_evilProb_ten_666_fact_upper :
    (evilProb 10 (by decide) 666)⁻¹ < 5 + (54156 : ℝ) / ((10 ^ 67 : ℕ) : ℝ) := by
  refine inv_evilProb_ten_666_upper.trans ?_
  norm_num

/-- Explicit inequality certifying that `(evilProb 10 (by decide) 666)⁻¹` is strictly less than
(hence not equal to) the rounded Footnote 1 value `5.000...005415558` (`hodes.tex`, line 30). -/
theorem inv_evilProb_ten_666_ne_footnote :
    (evilProb 10 (by decide) 666)⁻¹ ≠
      ((5000000000000000000000000000000000000000000000000000000000000005415558 : ℕ) : ℝ) /
        ((10 ^ 69 : ℕ) : ℝ) :=
  inv_evilProb_ten_666_lt_footnote.ne

/-- Certified `89`-decimal-place enclosure from `Fact` (`hodes.tex`, lines 79-82) for the
normalized Lebesgue probability on `[1, 10)` of base-`10` `666`-evil numbers. -/
theorem normLebIco1_ten_666_bounds :
    ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794625 :
        ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) ≤ (normLebIco1 10 {x : ℝ | IsEvil 10 x}).toReal ∧
      (normLebIco1 10 {x : ℝ | IsEvil 10 x}).toReal <
      ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794626 :
          ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) := by
  have heq : (normLebIco1 10 {x : ℝ | IsEvil 10 x}).toReal = evilProb 10 (by decide) 666 := by
    simp only [isEvil_def]
    rw [normLebIco1_isEvilAt (by decide) 666, ← evilProb_def 10 (by decide) 666]
  rw [heq]
  exact ⟨evilProb_ten_666_lower, evilProb_ten_666_upper⟩

/-- Certified `89`-decimal-place enclosure from `Fact` (`hodes.tex`, lines 79-82) for the
Lebesgue measure on `[0, 1)` of base-`10` `666`-evil numbers. -/
theorem volume_Ico_ten_666_bounds :
    ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794625 :
        ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) ≤
        (volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvil 10 x}).toReal ∧
      (volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvil 10 x}).toReal <
      ((19999999999999999999999999999999999999999999999999999999999999978337773162864760552794626 :
          ℕ) : ℝ) / ((10 ^ 89 : ℕ) : ℝ) := by
  have heq : (volume {x ∈ Set.Ico (0 : ℝ) 1 | IsEvil 10 x}).toReal =
      evilProb 10 (by decide) 666 := by
    simp only [isEvil_def]
    rw [volume_Ico_isEvilAt (by decide) 666, ← evilProb_def 10 (by decide) 666]
  rw [heq]
  exact ⟨evilProb_ten_666_lower, evilProb_ten_666_upper⟩

end BaseTenProbability

/-! ### Certified base-`10` `n = 666` expected evil-location -/

section BaseTenExpectation

/-- Cauchy self-convolution `∑_{j=0}^n c(j) * c(n - j)` of `scaledEvilCount10`. -/
def scaledEvilConv10 (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), scaledEvilCount10 j * scaledEvilCount10 (n - j)

/-- Definitional expansion of `scaledEvilConv10`. -/
theorem scaledEvilConv10_def (n : ℕ) :
    scaledEvilConv10 n =
      ∑ j ∈ Finset.range (n + 1), scaledEvilCount10 j * scaledEvilCount10 (n - j) := (rfl)

private lemma coeff_evilSeries_ten_sq (n : ℕ) :
    PowerSeries.coeff n (evilSeries 10 (by decide) ^ 2) =
      (scaledEvilConv10 n : ℝ) / (9 : ℝ) ^ n := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    scaledEvilConv10_def, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpow : (9 : ℝ) ^ n = (9 : ℝ) ^ j * (9 : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj_le]
  rw [coeff_evilSeries, coeff_evilSeries, evilProb_ten_eq_scaledEvilCount10 j,
    evilProb_ten_eq_scaledEvilCount10 (n - j), hpow, Nat.cast_mul, div_mul_div_comm]

private lemma scaledEvilConv10_recurrence {n : ℕ} (hn : 1 ≤ n) :
    scaledEvilConv10 n =
      scaledEvilCount10 n +
        ∑ d ∈ Finset.Ico 1 10, if d ≤ n then 9 ^ (d - 1) * scaledEvilConv10 (n - d) else 0 := by
  have hid : (reducedDenomPoly 10 : ℝ⟦X⟧) * evilSeries 10 (by decide) ^ 2 =
      PowerSeries.C 9 * evilSeries 10 (by decide) := by
    calc (reducedDenomPoly 10 : ℝ⟦X⟧) * evilSeries 10 (by decide) ^ 2
        = ((reducedDenomPoly 10 : ℝ⟦X⟧) * evilSeries 10 (by decide)) *
            evilSeries 10 (by decide) := by ring
      _ = PowerSeries.C 9 * evilSeries 10 (by decide) := by
            rw [reducedDenomPoly_mul_evilSeries 10 (by decide)]; norm_num
  have hcoeff := congrArg (PowerSeries.coeff n) hid
  have hsum_coe : ((∑ d ∈ Finset.Ico 1 10, Polynomial.X ^ d : Polynomial ℝ) : ℝ⟦X⟧) =
      ∑ d ∈ Finset.Ico 1 10, (PowerSeries.X : ℝ⟦X⟧) ^ d := by
    ext k; simp [Polynomial.coeff_coe]
  rw [reducedDenomPoly_def, Polynomial.coe_sub, Polynomial.coe_C, hsum_coe, sub_mul,
    Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_evilSeries_ten_sq, coeff_evilSeries, evilProb_ten_eq_scaledEvilCount10,
    show ((10 - 1 : ℕ) : ℝ) = 9 by norm_num] at hcoeff
  have hsum_eq : (∑ d ∈ Finset.Ico 1 10,
        PowerSeries.coeff n ((PowerSeries.X : ℝ⟦X⟧) ^ d * evilSeries 10 (by decide) ^ 2)) =
      ∑ d ∈ Finset.Ico 1 10,
        if d ≤ n then PowerSeries.coeff (n - d) (evilSeries 10 (by decide) ^ 2) else 0 :=
    Finset.sum_congr rfl fun d _ ↦ PowerSeries.coeff_X_pow_mul' _ d n
  rw [hsum_eq, sum_Ico_scale_nine scaledEvilConv10 hn (fun m _ ↦ coeff_evilSeries_ten_sq m),
    show (9 : ℝ) ^ n = 9 * (9 : ℝ) ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]] at hcoeff
  have h9pos : (9 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  have hreal : (scaledEvilConv10 n : ℝ) = (scaledEvilCount10 n : ℝ) +
      ((∑ d ∈ Finset.Ico 1 10,
          if d ≤ n then 9 ^ (d - 1) * scaledEvilConv10 (n - d) else 0 : ℕ) : ℝ) := by
    field_simp [h9pos] at hcoeff; linarith
  exact_mod_cast hreal

private lemma scaledEvilConv10_eq_fastConv10 (n : ℕ) :
    scaledEvilConv10 n = fastConv10 n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [scaledEvilConv10_def]; rfl
    · rw [scaledEvilConv10_recurrence hn, fastConv10_recurrence hn]; congr 1
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      split_ifs with hdn
      · rw [ih (n - d) (by omega)]
      · rfl

/-- Exact rational formula for `rawMomentSum 10 (by decide) 1 n` (`1 ≤ n`) in terms of
`scaledEvilConv10 n` and `scaledEvilCount10 n`. -/
theorem rawMomentSum_ten_one_eq {n : ℕ} (hn : 1 ≤ n) :
    rawMomentSum 10 (by decide) 1 n =
      (10 * (scaledEvilConv10 n : ℝ) - 11 * (scaledEvilCount10 n : ℝ)) / (9 : ℝ) ^ (n + 1) := by
  have hc := rawMomentSum_one_eq_conv 10 (by decide) hn
  have hconv : (∑ j ∈ Finset.range (n + 1),
        evilProb 10 (by decide) j * evilProb 10 (by decide) (n - j)) =
      (scaledEvilConv10 n : ℝ) / (9 : ℝ) ^ n := by
    rw [← coeff_evilSeries_ten_sq, sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_evilSeries, coeff_evilSeries]
  rw [show ((10 - 1 : ℕ) : ℝ) = 9 by norm_num, show ((10 + 1 : ℕ) : ℝ) = 11 by norm_num,
    hconv, evilProb_ten_eq_scaledEvilCount10 n] at hc
  have h9n : (9 : ℝ) ^ n ≠ 0 := by positivity
  rw [pow_succ 9 n]; field_simp [h9n] at hc ⊢; push_cast at hc; linarith

/-- Exact rational formula for `rawMomentSum 10 (by decide) 1 666` via the `667`-term convolution
`scaledEvilConv10 666`. -/
theorem rawMomentSum_ten_one_666_eq :
    rawMomentSum 10 (by decide) 1 666 =
      (10 * (scaledEvilConv10 666 : ℝ) - 11 * (scaledEvilCount10 666 : ℝ)) / (9 : ℝ) ^ 667 :=
  rawMomentSum_ten_one_eq (by decide)

private lemma moment_evilLocReal_ten_ico1_eq {n : ℕ} (hn : 1 ≤ n) :
    moment (evilLocReal 10 n) 1 (condEvilLebIco1 10 n) =
      (10 * (scaledEvilConv10 n : ℝ) - 11 * (scaledEvilCount10 n : ℝ)) /
        (9 * (scaledEvilCount10 n : ℝ)) := by
  rw [moment_evilLocReal_ico1 (by decide) n 1, rawMomentSum_ten_one_eq hn,
    evilProb_ten_eq_scaledEvilCount10 n, pow_succ' 9 n]
  have h9n : (9 : ℝ) ^ n ≠ 0 := by positivity
  have hc_ne : (scaledEvilCount10 n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (scaledEvilCount10_pos n).ne'
  field_simp [h9n, hc_ne]

/-- Exact rational formula for the conditional expected evil-location on `[1, 10)` at
`b = 10`, `n = 666`. -/
theorem moment_evilLocReal_ten_666_ico1_eq :
    moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) =
      (10 * (scaledEvilConv10 666 : ℝ) - 11 * (scaledEvilCount10 666 : ℝ)) /
        (9 * (scaledEvilCount10 666 : ℝ)) :=
  moment_evilLocReal_ten_ico1_eq (by decide)

/-- Exact rational formula for the conditional expected evil-location on `[0, 1)` at
`b = 10`, `n = 666`. -/
theorem moment_evilLocReal_ten_666_ico01_eq :
    moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666) =
      (10 * (scaledEvilConv10 666 : ℝ) - 11 * (scaledEvilCount10 666 : ℝ)) /
        (9 * (scaledEvilCount10 666 : ℝ)) := by
  rw [moment_evilLocReal_ico01 (by decide) 666 1, ← moment_evilLocReal_ico1 (by decide) 666 1,
    moment_evilLocReal_ten_666_ico1_eq]

/-- Certified `10`-digit bounds `8.054743192 × 10^{-62} <
|E[evilLocation | IsEvil] - (2/9 * 666 + 5/27)| < 8.054743193 × 10^{-62}` on the conditional
Lebesgue space `[1, 10)`. -/
theorem moment_evilLocReal_ten_666_ico1_error_bounds :
    8054743192 / 10 ^ 71 <
        |moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) - (2 / 9 * 666 + 5 / 27)| ∧
      |moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) - (2 / 9 * 666 + 5 / 27)| <
        8054743193 / 10 ^ 71 := by
  have hpos_err : 4034 * scaledEvilCount10 666 < 30 * fastConv10 666 := by decide
  have hlo : 8054743192 * 27 * scaledEvilCount10 666 <
      (30 * fastConv10 666 - 4034 * scaledEvilCount10 666) * 10 ^ 71 := by decide
  have hhi : (30 * fastConv10 666 - 4034 * scaledEvilCount10 666) * 10 ^ 71 <
      8054743193 * 27 * scaledEvilCount10 666 := by decide
  have hc_pos : (0 : ℝ) < scaledEvilCount10 666 := by exact_mod_cast scaledEvilCount10_pos 666
  have hconv_eq : (scaledEvilConv10 666 : ℝ) = (fastConv10 666 : ℝ) := by
    exact_mod_cast scaledEvilConv10_eq_fastConv10 666
  have hdiff : moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) - (2 / 9 * 666 + 5 / 27) =
      ((30 * fastConv10 666 - 4034 * scaledEvilCount10 666 : ℕ) : ℝ) /
        (27 * (scaledEvilCount10 666 : ℝ)) := by
    rw [moment_evilLocReal_ten_666_ico1_eq, hconv_eq, Nat.cast_sub hpos_err.le]; push_cast
    have hc_ne : (scaledEvilCount10 666 : ℝ) ≠ 0 := hc_pos.ne'
    field_simp [hc_ne]; ring
  rw [hdiff, abs_of_nonneg (by positivity)]
  have hden_pos : 0 < 27 * (scaledEvilCount10 666 : ℝ) := by positivity
  refine ⟨(div_lt_div_iff₀ (by positivity) hden_pos).mpr ?_,
    (div_lt_div_iff₀ hden_pos (by positivity)).mpr ?_⟩
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
      (Nat.cast_lt (α := ℝ)).mpr hlo
  · simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using
      (Nat.cast_lt (α := ℝ)).mpr hhi

/-- Certified `10`-digit bounds `8.054743192 × 10^{-62} <
|E[evilLocation | IsEvil] - (2/9 * 666 + 5/27)| < 8.054743193 × 10^{-62}` on the conditional
Lebesgue space `[0, 1)`. -/
theorem moment_evilLocReal_ten_666_ico01_error_bounds :
    8054743192 / 10 ^ 71 <
        |moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666) - (2 / 9 * 666 + 5 / 27)| ∧
      |moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666) - (2 / 9 * 666 + 5 / 27)| <
        8054743193 / 10 ^ 71 := by
  rw [moment_evilLocReal_ten_666_ico01_eq, ← moment_evilLocReal_ten_666_ico1_eq]
  exact moment_evilLocReal_ten_666_ico1_error_bounds

/-- Certifies that `(2 / 9) * 666 + 10 / 27` differs from the conditional expected evil-location
`moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666)` on `[1, 10)` by more than `1 / 10`. -/
theorem moment_evilLocReal_ten_666_ico1_typo_discrepancy :
    (1 / 10 : ℝ) <
      |moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) - (2 / 9 * 666 + 10 / 27)| := by
  have hhi := (abs_lt.mp moment_evilLocReal_ten_666_ico1_error_bounds.2).2
  have hlt : (1 / 10 : ℝ) <
      -(moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) - (2 / 9 * 666 + 10 / 27)) := by
    linarith
  exact lt_abs.mpr (Or.inr hlt)

/-- Certifies that `(2 / 9) * 666 + 10 / 27` differs from the conditional expected evil-location
`moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666)` on `[0, 1)` by more than `1 / 10`. -/
theorem moment_evilLocReal_ten_666_ico01_typo_discrepancy :
    (1 / 10 : ℝ) <
      |moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666) - (2 / 9 * 666 + 10 / 27)| := by
  rw [moment_evilLocReal_ten_666_ico01_eq, ← moment_evilLocReal_ten_666_ico1_eq]
  exact moment_evilLocReal_ten_666_ico1_typo_discrepancy

/-- Explicit inequality refuting the line-`181` printed expression `(2 / 9) * 666 + 10 / 27` for
the conditional expected evil-location on `[1, 10)`. -/
theorem moment_evilLocReal_ten_666_ico1_ne_line181_typo :
    moment (evilLocReal 10 666) 1 (condEvilLebIco1 10 666) ≠ 2 / 9 * 666 + 10 / 27 := by
  intro h
  have hd := moment_evilLocReal_ten_666_ico1_typo_discrepancy
  rw [h, sub_self, abs_zero] at hd
  norm_num at hd

/-- Explicit inequality refuting the line-`181` printed expression `(2 / 9) * 666 + 10 / 27` for
the conditional expected evil-location on `[0, 1)`. -/
theorem moment_evilLocReal_ten_666_ico01_ne_line181_typo :
    moment (evilLocReal 10 666) 1 (condEvilLebIco01 10 666) ≠ 2 / 9 * 666 + 10 / 27 := by
  intro h
  have hd := moment_evilLocReal_ten_666_ico01_typo_discrepancy
  rw [h, sub_self, abs_zero] at hd
  norm_num at hd

/-- Arithmetic verification comparing `(2 / 9) * 666 + 10 / 27 = 4006 / 27` against the true
leading asymptotic value `(2 / 9) * 666 + (10 - 5) / (3 * (10 - 1)) = 4001 / 27`. -/
theorem line181_asymptotic_discrepancy :
    (2 / 9 : ℝ) * 666 + 10 / 27 = 4006 / 27 ∧ (2 / 9 : ℝ) * 666 + 5 / 27 = 4001 / 27 ∧
      (4006 / 27 : ℝ) ≠ 4001 / 27 := by norm_num

end BaseTenExpectation

/-! ### Normality, asymptotic digit-block frequencies, and Champernowne's constant -/

section NormalityBridge

open PaperLib

/-- Under the i.i.d. uniform digit product measure induced by `tailDigitPMF b`, every length-`k`
word `w : Fin k → Fin b` has cylinder probability `1 / b^k`. -/
theorem tailDigitPMF_cylinder_toReal (b : ℕ) [NeZero b] {k : ℕ} (w : Fin k → Fin b) :
    (Measure.infinitePi (fun _ : ℕ ↦ (tailDigitPMF b).toMeasure)
        {ω : ℕ → Fin b | ∀ t : Fin k, ω (t : ℕ) = w t}).toReal = 1 / (b : ℝ) ^ k := by
  classical
  have hset_pi : {ω : ℕ → Fin b | ∀ t : Fin k, ω (t : ℕ) = w t} =
      Set.pi ((Finset.range k : Finset ℕ) : Set ℕ)
        (fun j ↦ if hj : j < k then {w ⟨j, hj⟩} else Set.univ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    exact ⟨fun h j hj ↦ by simp [hj, h ⟨j, hj⟩], fun h t ↦ by simpa [t.isLt] using h t t.isLt⟩
  rw [hset_pi, Measure.infinitePi_pi _ (fun _ _ ↦ by
    split_ifs <;> [exact measurableSet_singleton _; exact MeasurableSet.univ])]
  rw [← Fin.prod_univ_eq_prod_range (fun j ↦ (tailDigitPMF b).toMeasure
    (if hj : j < k then {w ⟨j, hj⟩} else Set.univ))]
  have hcongr : ∏ t : Fin k, (tailDigitPMF b).toMeasure
        (if hj : (t : ℕ) < k then {w ⟨(t : ℕ), hj⟩} else Set.univ) =
      ∏ t : Fin k, (tailDigitPMF b).toMeasure {w t} :=
    Finset.prod_congr rfl fun t _ ↦ by simp [t.isLt]
  rw [hcongr, ENNReal.toReal_prod]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), tailDigitPMF_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, one_div, inv_pow]

/-- If `x` is normal in base `b`, then every finite base-`b` word `w : Fin k → Fin b` occurs in
`Real.digits (Int.fract x) b` and has asymptotic occurrence frequency `1 / b^k`, matching the
`k`-step cylinder probability of `tailDigitPMF b`. -/
theorem exists_word_of_isNormalInBase {b : ℕ} [NeZero b] {x : ℝ} (hx : Real.IsNormalInBase b x)
    {k : ℕ} (w : Fin k → Fin b) :
    (∃ i : ℕ, ∀ t : Fin k, Real.digits (Int.fract x) b (i + (t : ℕ)) = w t) ∧
      Tendsto (fun N : ℕ ↦ (Real.wordCount b x w N : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (b : ℝ) ^ k)) ∧
      (Measure.infinitePi (fun _ : ℕ ↦ (tailDigitPMF b).toMeasure)
          {ω : ℕ → Fin b | ∀ t : Fin k, ω (t : ℕ) = w t}).toReal = 1 / (b : ℝ) ^ k := by
  have hb : 1 < b := hx.one_lt
  have hpos : (0 : ℝ) < 1 / (b : ℝ) ^ k := by positivity
  have hev : ∀ᶠ N : ℕ in atTop, 0 < (Real.wordCount b x w N : ℝ) / (N : ℝ) :=
    (tendsto_order.mp (hx.tendsto_wordCount_div w)).1 0 hpos
  obtain ⟨N, _, hlt⟩ := (Filter.eventually_ge_atTop 1 |>.and hev).exists
  have hcard_pos : 0 < Real.wordCount b x w N := by
    by_contra h0; have hz : Real.wordCount b x w N = 0 := by omega
    simp [hz] at hlt
  rw [Real.wordCount_eq_card_digits, Finset.card_pos] at hcard_pos
  obtain ⟨i, hi⟩ := hcard_pos
  exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, hx.tendsto_wordCount_div w,
    tailDigitPMF_cylinder_toReal b w⟩

/-- Base-`b` Champernowne constant `0.(1)(2)...(b-1)(10)(11)...` (`2 ≤ b`), defined as
`Real.ofDigits (Nat.champernowneSeq b hb)`. -/
noncomputable def champernowneReal (b : ℕ) (hb : 2 ≤ b) : ℝ :=
  Real.ofDigits (Nat.champernowneSeq b hb)

/-- Definitional expansion of `champernowneReal`. -/
theorem champernowneReal_def (b : ℕ) (hb : 2 ≤ b) :
    champernowneReal b hb = Real.ofDigits (Nat.champernowneSeq b hb) :=
  (rfl)

private def blockCount {b : ℕ} (s : ℕ → Fin b) (m step len : ℕ) (w : Fin len → Fin b) (N : ℕ) :
    ℕ :=
  ((Finset.range N).filter fun j ↦ ∀ idx : Fin len, s (j * step + m + (idx : ℕ)) = w idx).card

private def flattenBlock {b R len : ℕ} (hlen : 0 < len) (W : Fin R → (Fin len → Fin b)) :
    Fin (R * len) → Fin b :=
  fun idx ↦
    W ⟨(idx : ℕ) / len, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm R len))⟩
      ⟨(idx : ℕ) % len, Nat.mod_lt _ hlen⟩

private def wordAt {b : ℕ} (s : ℕ → Fin b) (m step k len R j : ℕ) :
    Fin R → (Fin len → Fin b) :=
  fun r idx ↦ s ((j + (r : ℕ) * k) * step + m + (idx : ℕ))

private def occCount {b R len : ℕ} (w : Fin len → Fin b) (W : Fin R → (Fin len → Fin b)) : ℕ :=
  ((Finset.univ : Finset (Fin R)).filter fun r ↦ W r = w).card

private lemma card_wordAt_eq_le_subwordCount {b : ℕ} (s : ℕ → Fin b) {m step k len R : ℕ}
    (hstep : 0 < step) (hlen : 0 < len) (hklen : len = k * step)
    (W : Fin R → (Fin len → Fin b)) (N : ℕ) :
    ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card ≤
      Nat.subwordCount s (flattenBlock hlen W) (N * step + m) := by
  rw [Nat.subwordCount_def]
  refine Finset.card_le_card_of_injOn (fun j ↦ j * step + m) ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; dsimp only
    refine ⟨?_, fun idx ↦ ?_⟩
    · have hmul : j * step < N * step := Nat.mul_lt_mul_of_pos_right hj.1 hstep; omega
    · have hjW := congrFun (congrFun hj.2 ⟨(idx : ℕ) / len,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm R len))⟩)
        ⟨(idx : ℕ) % len, Nat.mod_lt _ hlen⟩
      simp only [wordAt, flattenBlock] at hjW ⊢; rw [← hjW]; congr 1
      have hdm : ((idx : ℕ) / len) * len + ((idx : ℕ) % len) = (idx : ℕ) :=
        Nat.div_add_mod' _ _
      calc (j * step + m) + (idx : ℕ)
          = (j * step + m) + (((idx : ℕ) / len) * (k * step) + ((idx : ℕ) % len)) := by
              rw [← hklen, hdm]
        _ = (j + ((idx : ℕ) / len) * k) * step + m + ((idx : ℕ) % len) := by ring
  · intro j₁ _ j₂ _ heq; dsimp only at heq
    exact Nat.eq_of_mul_eq_mul_right hstep (by omega)

private lemma sum_card_wordAt_eq {b : ℕ} (s : ℕ → Fin b) (m step k len R N : ℕ) :
    ∑ W : Fin R → (Fin len → Fin b),
      ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card = N := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R → (Fin len → Fin b))))]
  simp [Finset.sum_const, Finset.card_range]

private lemma sum_card_wordAt_mul_occCount {b R len : ℕ} (s : ℕ → Fin b) (m step k : ℕ)
    (w : Fin len → Fin b) (N : ℕ) :
    ∑ W : Fin R → (Fin len → Fin b),
      ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card * occCount w W =
    ∑ r : Fin R, ((Finset.range N).filter fun j ↦
      ∀ idx : Fin len, s ((j + (r : ℕ) * k) * step + m + (idx : ℕ)) = w idx).card := by
  classical
  have h1 : ∀ W : Fin R → (Fin len → Fin b),
      ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card * occCount w W =
      ∑ j ∈ Finset.range N, ∑ r : Fin R,
        if wordAt s m step k len R j = W ∧ W r = w then (1 : ℕ) else 0 := fun W ↦ by
    simp only [Finset.card_filter, occCount, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hW : W r = w
    · simp only [hW, ↓reduceIte, and_true]
    · simp only [hW, ↓reduceIte, and_false, Finset.sum_const_zero]
  simp_rw [h1]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R → (Fin len → Fin b))))]
  have h2 : ∑ j ∈ Finset.range N, ∑ W : Fin R → (Fin len → Fin b), ∑ r : Fin R,
        (if wordAt s m step k len R j = W ∧ W r = w then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.range N, ∑ r : Fin R,
        (if ∀ idx : Fin len, s ((j + (r : ℕ) * k) * step + m + (idx : ℕ)) = w idx
          then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R → (Fin len → Fin b))))]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h3 : (∑ W : Fin R → (Fin len → Fin b),
          if wordAt s m step k len R j = W ∧ W r = w then (1 : ℕ) else 0) =
        if wordAt s m step k len R j r = w then (1 : ℕ) else 0 := by
      by_cases hr : wordAt s m step k len R j r = w
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h)]
        have heq : (fun W : Fin R → (Fin len → Fin b) ↦
            if wordAt s m step k len R j = W ∧ W r = w then (1 : ℕ) else 0) =
          fun W ↦ if wordAt s m step k len R j = W then (1 : ℕ) else 0 := by
          ext W; split_ifs with ha hb hb <;> simp_all
        rw [heq]; simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
        refine Finset.sum_eq_zero fun W _ ↦ ite_eq_right_iff.mpr ?_
        rintro ⟨rfl, hw⟩; exact absurd hw hr
    rw [h3]
    by_cases hr : wordAt s m step k len R j r = w
    · have hr' : ∀ idx : Fin len, s ((j + (r : ℕ) * k) * step + m + (idx : ℕ)) = w idx :=
        fun idx ↦ congrFun hr idx
      simp [hr, hr']
    · have hr' : ¬ ∀ idx : Fin len, s ((j + (r : ℕ) * k) * step + m + (idx : ℕ)) = w idx :=
        fun h ↦ hr (funext h)
      simp [hr, hr']
  rw [h2, Finset.sum_comm (s := Finset.range N)]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.card_filter]

private lemma shift_le_blockCount_add {b : ℕ} (s : ℕ → Fin b) (m step len shift N : ℕ)
    (w : Fin len → Fin b) :
    ((Finset.range N).filter fun j ↦
        ∀ idx : Fin len, s ((j + shift) * step + m + (idx : ℕ)) = w idx).card ≤
      blockCount s m step len w N + shift := by
  classical
  let P : ℕ → Prop := fun j ↦ ∀ idx : Fin len, s ((j + shift) * step + m + (idx : ℕ)) = w idx
  have hsplit : (Finset.range N).filter P =
      ((Finset.range N).filter (fun j ↦ P j ∧ j + shift < N)) ∪
        ((Finset.range N).filter (fun j ↦ P j ∧ N ≤ j + shift)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hjs : j + shift < N <;> simp [hjs]; omega
  rw [hsplit]
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine Finset.card_le_card_of_injOn (fun j ↦ j + shift) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj ⊢; dsimp only
      exact ⟨hj.2.2, hj.2.1⟩
    · intro j₁ _ j₂ _ heq; dsimp only at heq; omega
  · have hsub : (Finset.range N).filter (fun j ↦ P j ∧ N ≤ j + shift) ⊆
        Finset.Ico (N - shift) N := by
      intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
      exact Finset.mem_Ico.mpr ⟨by omega, hj.1⟩
    exact (Finset.card_le_card hsub).trans (by simp; omega)

private lemma sum_occCount_le_mul_blockCount {b R len : ℕ} (s : ℕ → Fin b) (m step k : ℕ)
    (w : Fin len → Fin b) (N : ℕ) :
    (∑ W : Fin R → (Fin len → Fin b),
        ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card * occCount w W) ≤
      R * blockCount s m step len w N + R * (R * k) := by
  rw [sum_card_wordAt_mul_occCount]
  have hsum : ∑ r : Fin R, ((Finset.range N).filter fun j ↦
        ∀ idx : Fin len, s ((j + (r : ℕ) * k) * step + m + (idx : ℕ)) = w idx).card ≤
      ∑ r : Fin R, (blockCount s m step len w N + R * k) :=
    Finset.sum_le_sum fun r _ ↦
      (shift_le_blockCount_add s m step len ((r : ℕ) * k) N w).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right k r.isLt.le) _)
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_add] using hsum

private lemma card_fun_eq_on_set {α : Type*} [Fintype α] [DecidableEq α] {R : ℕ}
    (S : Finset (Fin R)) (w : α) :
    ((Finset.univ : Finset (Fin R → α)).filter fun W ↦ ∀ i ∈ S, W i = w).card =
      (Fintype.card α) ^ (R - S.card) := by
  classical
  have hbij : ((Finset.univ : Finset (Fin R → α)).filter fun W ↦ ∀ i ∈ S, W i = w).card =
      ((Finset.univ : Finset ({i : Fin R // i ∉ S} → α))).card := by
    refine Finset.card_bij (fun W _ i ↦ W i.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro W₁ hW₁ W₂ hW₂ heq; rw [Finset.mem_filter] at hW₁ hW₂; ext i
      by_cases hiS : i ∈ S
      · exact (hW₁.2 i hiS).trans (hW₂.2 i hiS).symm
      · exact congrFun heq ⟨i, hiS⟩
    · intro f _; refine ⟨fun i ↦ if hiS : i ∈ S then w else f ⟨i, hiS⟩, ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, fun i hiS ↦ dite_eq_left_iff.mpr fun h ↦ absurd hiS h⟩
      · ext ⟨i, hiS⟩; simp [hiS]
  rw [hbij, Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_coe, Fintype.card_fin]

private lemma sum_occCount_sub_sq {b R len : ℕ} (hb : 1 < b) (hR : 2 ≤ R) (w : Fin len → Fin b) :
    let p : ℝ := (b : ℝ)⁻¹ ^ len
    p ^ R * ∑ W : Fin R → (Fin len → Fin b), ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2 ≤ (R : ℝ) := by
  classical
  intro p; let α := Fin len → Fin b
  have hb_ne : (b : ℝ) ≠ 0 := by positivity
  have hcardα : (Fintype.card α : ℝ) = (b : ℝ) ^ len := by simp [α, Fintype.card_fin]
  have hp_card : p * (Fintype.card α : ℝ) = 1 := by
    rw [hcardα]; dsimp only [p]; rw [← mul_pow, inv_mul_cancel₀ hb_ne, one_pow]
  have hp_nonneg : 0 ≤ p := by positivity
  have hp_le_one : p ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hb.le))
  have hcf : ∀ (Q : (Fin R → α) → Prop) [DecidablePred Q],
      (∑ W : Fin R → α, if Q W then (1 : ℝ) else 0) = ((Finset.univ.filter Q).card : ℝ) :=
    fun Q _ ↦ by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have h1c : ∀ r : Fin R, ((Finset.univ.filter fun W : Fin R → α ↦ W r = w).card : ℝ) =
      (Fintype.card α : ℝ) ^ (R - 1) := fun r ↦ by
    have heq : (Finset.univ.filter fun W : Fin R → α ↦ W r = w) =
        Finset.univ.filter fun W : Fin R → α ↦ ∀ i ∈ ({r} : Finset (Fin R)), W i = w := by
      ext W; simp
    rw [heq, card_fun_eq_on_set, Finset.card_singleton, Nat.cast_pow]
  have hsum1 : ∑ _W : Fin R → α, (1 : ℝ) = (Fintype.card α : ℝ) ^ R := by simp [Finset.card_univ]
  have hsum_occ : ∑ W : Fin R → α, (occCount w W : ℝ) =
      (R : ℝ) * (Fintype.card α : ℝ) ^ (R - 1) := by
    have h1 : ∀ W : Fin R → α, (occCount w W : ℝ) = ∑ r : Fin R, if W r = w then (1 : ℝ) else 0 :=
      fun W ↦ by simp only [occCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    simp_rw [h1]; rw [Finset.sum_comm]
    simp_rw [hcf, h1c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_occ_sq : ∑ W : Fin R → α, (occCount w W : ℝ) ^ 2 =
      (R : ℝ) * (Fintype.card α : ℝ) ^ (R - 1) +
        (R : ℝ) * ((R : ℝ) - 1) * (Fintype.card α : ℝ) ^ (R - 2) := by
    have h1 : ∀ W : Fin R → α, (occCount w W : ℝ) ^ 2 =
        ∑ r₁ : Fin R, ∑ r₂ : Fin R, if W r₁ = w ∧ W r₂ = w then (1 : ℝ) else 0 := fun W ↦ by
      rw [sq]; simp only [occCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, Finset.mul_sum, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      by_cases h1 : W r₁ = w
      · simp only [h1, ↓reduceIte, true_and]
      · simp only [h1, ↓reduceIte, false_and, Finset.sum_const_zero]
    simp_rw [h1]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin R → α)))]
    have hpair : ∀ r₁ r₂ : Fin R,
        (∑ W : Fin R → α, if W r₁ = w ∧ W r₂ = w then (1 : ℝ) else 0) =
          (Fintype.card α : ℝ) ^ (R - 2) +
            if r₁ = r₂ then (Fintype.card α : ℝ) ^ (R - 1) - (Fintype.card α : ℝ) ^ (R - 2)
            else 0 := fun r₁ r₂ ↦ by
      split_ifs with heq
      · subst heq
        have heq' : (fun W : Fin R → α ↦ if W r₁ = w ∧ W r₁ = w then (1 : ℝ) else 0) =
            fun W ↦ if W r₁ = w then (1 : ℝ) else 0 := by
          ext W; by_cases hW : W r₁ = w <;> simp [hW]
        rw [heq', hcf, h1c]; ring
      · have h2f : (Finset.univ.filter fun W : Fin R → α ↦ W r₁ = w ∧ W r₂ = w) =
            Finset.univ.filter fun W : Fin R → α ↦ ∀ i ∈ ({r₁, r₂} : Finset (Fin R)), W i = w := by
          ext W; constructor <;> intro h <;> simp_all
        have hcard2 := congrArg (fun n : ℕ ↦ (n : ℝ))
          ((congrArg Finset.card h2f).trans (card_fun_eq_on_set ({r₁, r₂} : Finset (Fin R)) w))
        rw [Finset.card_pair heq, Nat.cast_pow] at hcard2
        rw [hcf, hcard2]; ring
    simp only [hpair, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hpow0 : p ^ R * (Fintype.card α : ℝ) ^ R = 1 := by rw [← mul_pow, hp_card, one_pow]
  have hpow1 : p ^ R * (Fintype.card α : ℝ) ^ (R - 1) = p := by
    rw [show R = (R - 1) + 1 by omega, pow_succ p (R - 1)]
    calc (p ^ (R - 1) * p) * (Fintype.card α : ℝ) ^ (R - 1)
        = p * (p * (Fintype.card α : ℝ)) ^ (R - 1) := by rw [mul_pow]; ring
      _ = p := by rw [hp_card, one_pow, mul_one]
  have hpow2 : p ^ R * (Fintype.card α : ℝ) ^ (R - 2) = p ^ 2 := by
    rw [show R = (R - 2) + 2 by omega, pow_add p (R - 2) 2]
    calc (p ^ (R - 2) * p ^ 2) * (Fintype.card α : ℝ) ^ (R - 2)
        = p ^ 2 * (p * (Fintype.card α : ℝ)) ^ (R - 2) := by rw [mul_pow]; ring
      _ = p ^ 2 := by rw [hp_card, one_pow, mul_one]
  have hexpand : ∑ W : Fin R → α, ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2 =
      (∑ W : Fin R → α, (occCount w W : ℝ) ^ 2) -
        2 * (R : ℝ) * p * (∑ W : Fin R → α, (occCount w W : ℝ)) +
        (R : ℝ) ^ 2 * p ^ 2 * (∑ _W : Fin R → α, (1 : ℝ)) := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [hexpand, hsum_occ_sq, hsum_occ, hsum1, mul_add, mul_sub,
    show p ^ R * ((R : ℝ) * (Fintype.card α : ℝ) ^ (R - 1) +
        (R : ℝ) * ((R : ℝ) - 1) * (Fintype.card α : ℝ) ^ (R - 2)) =
      (R : ℝ) * (p ^ R * (Fintype.card α : ℝ) ^ (R - 1)) +
        (R : ℝ) * ((R : ℝ) - 1) * (p ^ R * (Fintype.card α : ℝ) ^ (R - 2)) by ring,
    show p ^ R * (2 * (R : ℝ) * p * ((R : ℝ) * (Fintype.card α : ℝ) ^ (R - 1))) =
      2 * (R : ℝ) ^ 2 * p * (p ^ R * (Fintype.card α : ℝ) ^ (R - 1)) by ring,
    show p ^ R * ((R : ℝ) ^ 2 * p ^ 2 * (Fintype.card α : ℝ) ^ R) =
      (R : ℝ) ^ 2 * p ^ 2 * (p ^ R * (Fintype.card α : ℝ) ^ R) by ring,
    hpow0, hpow1, hpow2,
    show (R : ℝ) * p + (R : ℝ) * ((R : ℝ) - 1) * p ^ 2 - 2 * (R : ℝ) ^ 2 * p * p +
      (R : ℝ) ^ 2 * p ^ 2 * 1 = (R : ℝ) * p * (1 - p) by ring]
  nlinarith [hp_nonneg, hp_le_one, show (0 : ℝ) ≤ (R : ℝ) by positivity]

private lemma tendsto_subwordCount_block_div {b R len : ℕ} {s : ℕ → Fin b}
    (hnorm : Nat.IsNormalWordSeq s) {step : ℕ} (hstep : 0 < step) (hlen : 0 < len) (hR : 1 ≤ R)
    (m : ℕ) (W : Fin R → (Fin len → Fin b)) :
    Tendsto (fun N : ℕ ↦ (Nat.subwordCount s (flattenBlock hlen W) (N * step + m) : ℝ) / (N : ℝ))
      atTop (𝓝 (((b : ℝ)⁻¹ ^ len) ^ R * (step : ℝ))) := by
  have hlim1 := (Nat.isNormalWordSeq_iff s).mp hnorm (R * len) (Nat.mul_pos hR hlen)
    (flattenBlock hlen W)
  have ht : Tendsto (fun N : ℕ ↦ N * step + m) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun N hN ↦ by
      have : B * 1 ≤ N * step := Nat.mul_le_mul hN hstep; omega⟩
  have hdiv0 : Tendsto (fun N : ℕ ↦ (m : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim2 : Tendsto (fun N : ℕ ↦ ((N * step + m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (step : ℝ)) := by
    have heq : (fun N : ℕ ↦ ((N * step + m : ℕ) : ℝ) / (N : ℝ)) =ᶠ[atTop]
        fun N : ℕ ↦ (step : ℝ) + (m : ℝ) / (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hNne]
    simpa only [add_zero] using (tendsto_const_nhds.add hdiv0).congr' heq.symm
  have hmul := (hlim1.comp ht).mul hlim2
  rw [show (b : ℝ)⁻¹ ^ (R * len) = ((b : ℝ)⁻¹ ^ len) ^ R by rw [Nat.mul_comm, pow_mul]] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hLpos : 0 < N * step + m := Nat.add_pos_left (Nat.mul_pos (by omega) hstep) m
  have hLne : ((N * step + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  dsimp only [Function.comp_apply]; rw [div_mul_div_cancel₀ hLne]

private lemma eventually_lower_blockCount {b : ℕ} (hb : 1 < b) {s : ℕ → Fin b}
    (hnorm : Nat.IsNormalWordSeq s) {step k len : ℕ} (hstep : 0 < step) (hlen : 0 < len)
    (hklen : len = k * step) (m : ℕ) (w : Fin len → Fin b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (b : ℝ)⁻¹ ^ len - ε ≤ (blockCount s m step len w N : ℝ) / (N : ℝ) := by
  classical
  let p : ℝ := (b : ℝ)⁻¹ ^ len
  let R : ℕ := max 2 (Nat.ceil ((step : ℝ) / ε ^ 2) + 1)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
  have hR_gt : (step : ℝ) / ε ^ 2 < (R : ℝ) := by
    have h2 : ((Nat.ceil ((step : ℝ) / ε ^ 2) + 1 : ℕ) : ℝ) ≤ (R : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    push_cast at h2; linarith [Nat.le_ceil ((step : ℝ) / ε ^ 2)]
  have hgap : (step : ℝ) * (R : ℝ) < ((R : ℝ) * ε) ^ 2 := by
    have h1 : (step : ℝ) < (R : ℝ) * ε ^ 2 := (div_lt_iff₀ (by positivity)).mp hR_gt; nlinarith
  let M : ℝ := ((step : ℝ) * (R : ℝ) + ((R : ℝ) * ε) ^ 2) / 2
  have hM_gt : (step : ℝ) * (R : ℝ) < M := by dsimp [M]; linarith
  have hM_lt : M < ((R : ℝ) * ε) ^ 2 := by dsimp [M]; linarith
  let C : ℝ := (R : ℝ) * ((R : ℝ) * (k : ℝ))
  have hdivC : Tendsto (fun N : ℕ ↦ C / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ((R : ℝ) * ε - C / (N : ℝ)) ^ 2)
      atTop (𝓝 (((R : ℝ) * ε) ^ 2)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hdivC).pow 2
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∑ W : Fin R → (Fin len → Fin b),
        ((Nat.subwordCount s (flattenBlock hlen W) (N * step + m) : ℝ) / (N : ℝ)) *
          ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2)
      atTop (𝓝 ((step : ℝ) * (p ^ R * ∑ W : Fin R → (Fin len → Fin b),
        ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2))) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin R → (Fin len → Fin b))) fun W _ ↦
      (tendsto_subwordCount_block_div hnorm hstep hlen (by omega) m W).mul
        (tendsto_const_nhds (x := ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2))
    have heq : (∑ W : Fin R → (Fin len → Fin b),
          (p ^ R * (step : ℝ)) * ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2) =
        (step : ℝ) * (p ^ R * ∑ W : Fin R → (Fin len → Fin b),
          ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rwa [heq] at hsum
  have hlim_le : (step : ℝ) * (p ^ R * ∑ W : Fin R → (Fin len → Fin b),
      ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2) ≤ (step : ℝ) * (R : ℝ) :=
    mul_le_mul_of_nonneg_left (sum_occCount_sub_sq hb hR2 w) (by positivity)
  filter_upwards [Filter.eventually_ge_atTop 1, (tendsto_order.mp hlim_lhs).1 M hM_lt,
    (tendsto_order.mp hlim_rhs).2 M (hlim_le.trans_lt hM_gt),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C / ((R : ℝ) * ε))] with N hN1 h1 h2 h3
  by_contra hlt; push Not at hlt
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set c : (Fin R → (Fin len → Fin b)) → ℕ :=
    fun W ↦ ((Finset.range N).filter fun j ↦ wordAt s m step k len R j = W).card
  have hsumc : (∑ W : Fin R → (Fin len → Fin b), (c W : ℝ)) = (N : ℝ) := by
    exact_mod_cast sum_card_wordAt_eq s m step k len R N
  have hlin : (∑ x : Fin R → (Fin len → Fin b), (c x : ℝ) * (occCount w x : ℝ)) ≤
      (R : ℝ) * (blockCount s m step len w N : ℝ) + C := by
    have hnat : ((∑ W : Fin R → (Fin len → Fin b), c W * occCount w W : ℕ) : ℝ) ≤
        ((R * blockCount s m step len w N + R * (R * k) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_occCount_le_mul_blockCount s m step k w N)
    push_cast at hnat; dsimp only [C]; linarith
  have hdiff_ge : (R : ℝ) * (N : ℝ) * ε - C ≤
      ∑ W : Fin R → (Fin len → Fin b), (c W : ℝ) * ((R : ℝ) * p - (occCount w W : ℝ)) := by
    have hbc : (blockCount s m step len w N : ℝ) < (p - ε) * (N : ℝ) := (div_lt_iff₀ hNpos).mp hlt
    have hsum_rp : ∑ W : Fin R → (Fin len → Fin b), (c W : ℝ) * ((R : ℝ) * p) =
        (N : ℝ) * ((R : ℝ) * p) := by rw [← Finset.sum_mul, hsumc]
    have hmul_lt : (R : ℝ) * (blockCount s m step len w N : ℝ) <
        (N : ℝ) * ((R : ℝ) * p) - (R : ℝ) * (N : ℝ) * ε := by
      calc (R : ℝ) * (blockCount s m step len w N : ℝ) < (R : ℝ) * ((p - ε) * (N : ℝ)) :=
            mul_lt_mul_of_pos_left hbc hRpos
        _ = (N : ℝ) * ((R : ℝ) * p) - (R : ℝ) * (N : ℝ) * ε := by ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_rp]; linarith
  have hnonneg : 0 ≤ (R : ℝ) * ε - C / (N : ℝ) := by
    have hRle : C ≤ ((R : ℝ) * ε) * (N : ℝ) := (div_le_iff₀' (by positivity)).mp h3
    rw [sub_nonneg, div_le_iff₀ hNpos]; linarith
  have h0 : 0 ≤ (R : ℝ) * (N : ℝ) * ε - C := by
    have h0' := mul_nonneg hnonneg hNpos.le; rw [sub_mul,
      div_mul_cancel₀ _ hNpos.ne'] at h0'; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin R → (Fin len → Fin b)))
    (fun W ↦ Real.sqrt (c W : ℝ)) (fun W ↦ Real.sqrt (c W : ℝ) * ((R : ℝ) * p - (occCount w W : ℝ)))
  have hcs_lhs : (∑ W : Fin R → (Fin len → Fin b),
        Real.sqrt (c W : ℝ) * (Real.sqrt (c W : ℝ) * ((R : ℝ) * p - (occCount w W : ℝ)))) =
      ∑ W : Fin R → (Fin len → Fin b), (c W : ℝ) * ((R : ℝ) * p - (occCount w W : ℝ)) :=
    Finset.sum_congr rfl fun W _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hcs_rhs1 : (∑ W : Fin R → (Fin len → Fin b), Real.sqrt (c W : ℝ) ^ 2) = (N : ℝ) := by
    simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)]; exact hsumc
  have hcs_rhs2 : (∑ W : Fin R → (Fin len → Fin b),
        (Real.sqrt (c W : ℝ) * ((R : ℝ) * p - (occCount w W : ℝ))) ^ 2) =
      ∑ W : Fin R → (Fin len → Fin b), (c W : ℝ) * ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2 :=
    Finset.sum_congr rfl fun W _ ↦ by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [hcs_lhs, hcs_rhs1, hcs_rhs2] at hcs
  have hsq_le : ((R : ℝ) * (N : ℝ) * ε - C) ^ 2 ≤
      (N : ℝ) * ∑ W : Fin R → (Fin len →
        Fin b), (c W : ℝ) * ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2 :=
    (pow_le_pow_left₀ h0 hdiff_ge 2).trans hcs
  have hdiv_le : ((R : ℝ) * ε - C / (N : ℝ)) ^ 2 ≤ ∑ W : Fin R → (Fin len → Fin b),
      ((Nat.subwordCount s (flattenBlock hlen W) (N * step + m) : ℝ) / (N : ℝ)) *
        ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2 := by
    have hstep1 : ((R : ℝ) * ε - C / (N : ℝ)) ^ 2 ≤
        (∑ W : Fin R → (Fin len → Fin b), (c W : ℝ) * ((occCount w W : ℝ) - (R : ℝ) * p) ^ 2) /
          (N : ℝ) := by
      rw [le_div_iff₀ hNpos]
      have heq : ((R : ℝ) * ε - C / (N : ℝ)) ^ 2 * (N : ℝ) =
          (((R : ℝ) * (N : ℝ) * ε - C) ^ 2) / (N : ℝ) := by field_simp [hNpos.ne']
      rw [heq, div_le_iff₀ hNpos]; exact hsq_le.trans (mul_comm _ _).le
    refine hstep1.trans ?_
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun W _ ↦ ?_
    rw [mul_div_right_comm]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_wordAt_eq_le_subwordCount s hstep hlen hklen W N)) hNpos.le
  linarith

/-- If `s : ℕ → Fin b` is a proper base-`b` digit sequence (`1 < b`) in which every finite word
occurs with asymptotic frequency `1 / b^k`, then `Real.ofDigits s` is normal in base `b`. -/
theorem isNormalInBase_ofDigits_of_isNormalWordSeq {b : ℕ} [NeZero b] (hb : 1 < b)
    {s : ℕ → Fin b} (hprop : Real.IsProperDigits s) (hnorm : Nat.IsNormalWordSeq s) :
    Real.IsNormalInBase b (Real.ofDigits s) := by
  refine Real.isNormalInBase_of_isSimplyNormal_pow_mul_lt hb fun n hn m _ ↦ ?_
  have hbn_gt1 : 1 < b ^ n := Nat.one_lt_pow hn.ne' hb
  let s' : ℕ → Fin (b ^ n) :=
    fun j ↦ Fin.radixBlockEquiv b n (fun t : Fin n ↦ s (j * n + m + (t : ℕ)))
  have hs' : Nat.IsNormalWordSeq s' := by
    refine Nat.isNormalWordSeq_of_lower_bound hbn_gt1.le fun k hk u ε hε ↦ ?_
    let w : Fin (k * n) → Fin b :=
      flattenBlock hn (fun i : Fin k ↦ (Fin.radixBlockEquiv b n).symm (u i))
    have hcount : ∀ N : ℕ, Nat.subwordCount s' u N = blockCount s m n (k * n) w N := fun N ↦ by
      rw [Nat.subwordCount_def, blockCount]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro _
      constructor
      · intro hj idx
        have hji := hj ⟨(idx : ℕ) / n,
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k n))⟩
        dsimp only [s'] at hji
        have hji' := congrFun (((Fin.radixBlockEquiv b n).eq_symm_apply).mpr hji)
          ⟨(idx : ℕ) % n, Nat.mod_lt _ hn⟩
        dsimp only [w, flattenBlock] at hji' ⊢; rw [← hji']; congr 1
        have hdm : ((idx : ℕ) / n) * n + ((idx : ℕ) % n) = (idx : ℕ) := Nat.div_add_mod' _ _
        calc j * n + m + (idx : ℕ)
            = j * n + m + (((idx : ℕ) / n) * n + ((idx : ℕ) % n)) := by rw [hdm]
          _ = (j + (idx : ℕ) / n) * n + m + (idx : ℕ) % n := by ring
      · intro hj i
        dsimp only [s']; rw [← (Fin.radixBlockEquiv b n).eq_symm_apply]; ext t
        have hidx : (i : ℕ) * n + (t : ℕ) < k * n := by
          calc (i : ℕ) * n + (t : ℕ) < (i : ℕ) * n + n := Nat.add_lt_add_left t.isLt _
            _ = ((i : ℕ) + 1) * n := by ring
            _ ≤ k * n := Nat.mul_le_mul_right n i.isLt
        have hjt := hj ⟨(i : ℕ) * n + (t : ℕ), hidx⟩
        dsimp only [w, flattenBlock] at hjt
        have hdiv : ((i : ℕ) * n + (t : ℕ)) / n = (i : ℕ) := by
          rw [Nat.mul_comm (i : ℕ) n, Nat.mul_add_div hn, Nat.div_eq_of_lt t.isLt, add_zero]
        have hmod : ((i : ℕ) * n + (t : ℕ)) % n = (t : ℕ) := by
          rw [Nat.mul_comm (i : ℕ) n, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
        have hfin1 : (⟨((i : ℕ) * n + (t : ℕ)) / n,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hidx (Nat.mul_comm k n))⟩ : Fin k) = i :=
          Fin.ext hdiv
        have hfin2 : (⟨((i : ℕ) * n + (t : ℕ)) % n, Nat.mod_lt _ hn⟩ : Fin n) = t := Fin.ext hmod
        rw [hfin1, hfin2] at hjt
        have harg : (j + (i : ℕ)) * n + m + (t : ℕ) = j * n + m + ((i : ℕ) * n + (t : ℕ)) := by
          ring
        rw [harg, ← hjt]
    have hp_eq : ((b ^ n : ℕ) : ℝ)⁻¹ ^ k = (b : ℝ)⁻¹ ^ (k * n) := by
      rw [Nat.cast_pow, ← inv_pow, ← pow_mul, Nat.mul_comm]
    rw [hp_eq]
    simpa only [hcount] using
      eventually_lower_blockCount hb hnorm hn (Nat.mul_pos hk hn) rfl m w hε
  rw [Real.isSimplyNormal_iff_fin hbn_gt1]; intro d
  have hdig : ∀ j : ℕ,
      Real.digits (Int.fract ((b : ℝ) ^ m * Real.ofDigits s)) (b ^ n) j = s' j := fun j ↦ by
    rw [Real.digits_fract_pow_mul_pow hb hn (Real.ofDigits s) m j,
      Int.fract_eq_self.mpr (hprop.ofDigits_mem_Ico hb),
      Real.digits_ofDigits_of_isProperDigits hb hprop]
  have hdc : ∀ N : ℕ,
      Real.digitCount (b ^ n) ((b : ℝ) ^ m * Real.ofDigits s) (d : ℕ) N =
        Nat.subwordCount s' (fun _ : Fin 1 ↦ d) N := fun N ↦ by
    rw [Real.digitCount_eq_card_digits, Nat.subwordCount_def]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff, hdig]; intro _
    exact ⟨fun h _ ↦ by simpa using h, fun h ↦ by simpa using h 0⟩
  have hlim := (Nat.isNormalWordSeq_iff s').mp hs' 1 le_rfl (fun _ : Fin 1 ↦ d)
  rw [pow_one, ← one_div] at hlim
  simpa only [hdc] using hlim

/-- For every base `b ≥ 2`, the base-`b` Champernowne constant `champernowneReal b hb` is
normal in base `b`. -/
theorem isNormalInBase_champernowneReal (b : ℕ) [NeZero b] (hb : 2 ≤ b) :
    Real.IsNormalInBase b (champernowneReal b hb) := by
  rw [champernowneReal_def]
  refine isNormalInBase_ofDigits_of_isNormalWordSeq (by omega) ?_
    (Nat.isNormalWordSeq_champernowneSeq hb)
  rw [Real.isProperDigits_iff]; intro N
  obtain ⟨i, hiN, hi0⟩ := Nat.exists_ge_subword_champernowneSeq hb (fun _ : Fin 1 ↦ (0 : Fin b)) N
  refine ⟨i, hiN, ?_⟩
  have h0 := hi0 0; simp only [Fin.val_zero, add_zero] at h0
  rw [h0]; simp only [Fin.val_zero, zero_add]; omega

end NormalityBridge

end Papers.arxiv_2510_03940
