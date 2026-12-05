module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18928.CayleyHaar
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.LagrangeExtrapolation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haar Rotation-Invariance Tail Bounds for the Cayley Denominator (`arXiv:2501.18928`)

This module proves the Haar-measure upper tail bounds on `gateCayleyDenom` and
`ArchCircuit.cayleyDenom` needed to control denominator amplification in the repaired Lemma 1 and
Theorem 1 (`QFSSScheme.lean`):

* `measurable_gateCayleyDenom`: Borel measurability of `U ↦ gateCayleyDenom U θ`.
* `gateCayleyDenom_one_eq_div_norm_sq`: exact identity
  `gateCayleyDenom U 1 = 4^N / ‖det (1 + U)‖²`.
* `haarUnitary_norm_det_one_add_le`: rotation-invariance tail bound
  `(haarUnitary ι).real {U | ‖det (1 + U)‖ ≤ η} ≤ (N / 2) * η^(1 / N)`.
* `haarUnitary_gateCayleyDenom_ge_le`: single-gate tail bound
  `(haarUnitary ι).real {U | M ≤ gateCayleyDenom U 1} ≤ N / M^(1 / (2 N))`.
* `haarMeasure_cayleyDenom_ge_le`: circuit-level union bound
  `(ArchCircuit.haarMeasure A).real {H | M^m ≤ H.cayleyDenom 1} ≤ m * 2^r / M^(1 / (2 * 2^r))`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

section DenominatorTail

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `U ↦ gateCayleyDenom U θ` is Borel measurable on `Matrix.unitaryGroup ι ℂ`. -/
theorem measurable_gateCayleyDenom (θ : ℝ) :
    Measurable (fun U : Matrix.unitaryGroup ι ℂ ↦ gateCayleyDenom U θ) := by
  have hcont : Continuous (fun A : Matrix ι ι ℂ ↦
      (1 + ((θ ^ 2 : ℝ) : ℂ) • A ^ 2).det.re) :=
    Complex.continuous_re.comp
      ((continuous_const.add ((continuous_id.pow 2).const_smul ((θ ^ 2 : ℝ) : ℂ))).matrix_det)
  have hfun : (fun U : Matrix.unitaryGroup ι ℂ ↦ gateCayleyDenom U θ) =
      (fun A : Matrix ι ι ℂ ↦ (1 + ((θ ^ 2 : ℝ) : ℂ) • A ^ 2).det.re) ∘
        invCayley ∘ Subtype.val :=
    funext fun U ↦ gateCayleyDenom_eq_re_det U θ
  rw [hfun]
  exact hcont.measurable.comp (measurable_invCayley.comp measurable_subtype_coe)

/-- Exact formula `gateCayleyDenom U 1 = 4^N / ‖det(1 + U)‖²` whenever `IsUnit (1 + U).det`. -/
theorem gateCayleyDenom_one_eq_div_norm_sq (U : Matrix.unitaryGroup ι ℂ)
    (hdet : IsUnit (1 + (U : Matrix ι ι ℂ)).det) :
    gateCayleyDenom U 1 = (4 : ℝ) ^ Fintype.card ι / ‖(1 + (U : Matrix ι ι ℂ)).det‖ ^ 2 := by
  have hh := isHermitian_invCayley U hdet
  have h1 : 1 - Complex.I • invCayley (U : Matrix ι ι ℂ) =
      (2 : ℂ) • (1 + (U : Matrix ι ι ℂ))⁻¹ := by
    rw [invCayley_eq, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add]
    calc 1 + (1 - (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))⁻¹
        = (1 + (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))⁻¹ +
            (1 - (U : Matrix ι ι ℂ)) * (1 + (U : Matrix ι ι ℂ))⁻¹ := by
          rw [Matrix.mul_nonsing_inv _ hdet]
      _ = ((1 + (U : Matrix ι ι ℂ)) + (1 - (U : Matrix ι ι ℂ))) *
            (1 + (U : Matrix ι ι ℂ))⁻¹ := by
          rw [← add_mul]
      _ = (2 : ℂ) • (1 + (U : Matrix ι ι ℂ))⁻¹ := by
          have hadd : (1 + (U : Matrix ι ι ℂ)) + (1 - (U : Matrix ι ι ℂ)) = (2 : ℂ) • 1 := by
            ext i j; simp; ring
          rw [hadd, Matrix.smul_mul, Matrix.one_mul]
  have hnorm := norm_sq_det_one_sub_I_smul_eq_det_one_add_sq hh 1
  simp only [one_pow, Complex.ofReal_one, one_smul] at hnorm
  rw [gateCayleyDenom_eq_re_det, one_pow, Complex.ofReal_one, one_smul, ← hnorm, h1,
    Matrix.det_smul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_mul,
    norm_pow, norm_inv, mul_pow, inv_pow, ← div_eq_mul_inv]
  have h2 : (‖(2 : ℂ)‖ ^ Fintype.card ι) ^ 2 = (4 : ℝ) ^ Fintype.card ι := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h2]

/-- Every eigenvalue (root of `U.charpoly`) of a unitary matrix has unit modulus. -/
private theorem norm_eq_one_of_isRoot_charpoly (U : Matrix.unitaryGroup ι ℂ) {r : ℂ}
    (hr : (U : Matrix ι ι ℂ).charpoly.IsRoot r) : ‖r‖ = 1 := by
  have hdet0 : (Matrix.scalar ι r - (U : Matrix ι ι ℂ)).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hr
  obtain ⟨v, hv_ne, hv_mul⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  have hUv : (U : Matrix ι ι ℂ) *ᵥ v = r • v := by
    have hsub : Matrix.scalar ι r *ᵥ v - (U : Matrix ι ι ℂ) *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec] using hv_mul
    have hsc : Matrix.scalar ι r *ᵥ v = r • v := by
      ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [hsc, sub_eq_zero] at hsub
    exact hsub.symm
  have hUstar : star (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) = 1 :=
    Matrix.UnitaryGroup.star_mul_self U
  have hdot : star ((U : Matrix ι ι ℂ) *ᵥ v) ⬝ᵥ ((U : Matrix ι ι ℂ) *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hUstar, Matrix.vecMul_one]
  rw [hUv, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.star_def, mul_comm (starRingEnd ℂ r), Complex.mul_conj',
    ← Complex.ofReal_pow] at hdot
  have hsum_pos : 0 < ∑ i : ι, ‖v i‖ ^ 2 := by
    have hex : ∃ i : ι, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
      ⟨i₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
  have hdot_re : (star v ⬝ᵥ v).re = ∑ i : ι, ‖v i‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
      mul_comm (starRingEnd ℂ _), Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hre := congrArg Complex.re hdot
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hdot_re] at hre
  have hsq : ‖r‖ ^ 2 = 1 := by nlinarith
  nlinarith [norm_nonneg r]

/-- Periodicity of Lebesgue measure on intervals of length `2π`: for any `2π`-periodic predicate
`P : ℝ → Prop` and any `a : ℝ`,
`volume ({t ∈ Set.Ioc a (a + 2π) | P t}) = volume ({u ∈ Set.Ioc (-π) π | P u})`. -/
private theorem volume_Ioc_periodic {P : ℝ → Prop}
    (hP : ∀ t, P (t + 2 * Real.pi) ↔ P t) (a : ℝ) :
    (volume : Measure ℝ) (Set.Ioc a (a + 2 * Real.pi) ∩ {t | P t}) =
      (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi ∩ {t | P t}) := by
  have hP_int : ∀ (k : ℤ) (t : ℝ), P (t + (k : ℝ) * (2 * Real.pi)) ↔ P t := by
    intro k
    induction k using Int.induction_on with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      have h1 : t + ((n + 1 : ℤ) : ℝ) * (2 * Real.pi) =
          (t + ((n : ℤ) : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
      rw [h1, hP, ih]
    | pred n ih =>
      intro t
      have h1 : t + ((-↑n - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
          t + ((-↑n : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [← hP, h1, ih]
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(a + Real.pi) / (2 * Real.pi)⌋
  let a' : ℝ := a - (k : ℝ) * (2 * Real.pi)
  have ha'_lo : -Real.pi ≤ a' := by
    have hfl : (k : ℝ) ≤ (a + Real.pi) / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ hpi).mp hfl
    dsimp [a']; linarith
  have ha'_hi : a' < Real.pi := by
    have hfl : (a + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ hpi).mp hfl
    dsimp [a']; linarith
  have hshift : (volume : Measure ℝ) (Set.Ioc a (a + 2 * Real.pi) ∩ {t | P t}) =
      (volume : Measure ℝ) (Set.Ioc a' (a' + 2 * Real.pi) ∩ {t | P t}) := by
    have hpre : (fun t ↦ t + (k : ℝ) * (2 * Real.pi)) ⁻¹'
        (Set.Ioc a (a + 2 * Real.pi) ∩ {t | P t}) =
        Set.Ioc a' (a' + 2 * Real.pi) ∩ {t | P t} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, hP_int]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by dsimp [a'] at *; linarith,
        by dsimp [a'] at *; linarith⟩, h3⟩
    rw [← hpre, measure_preimage_add_right]
  rw [hshift]
  let S1 : Set ℝ := Set.Ioc a' Real.pi ∩ {t | P t}
  let S2 : Set ℝ := Set.Ioc Real.pi (a' + 2 * Real.pi) ∩ {t | P t}
  let S2' : Set ℝ := Set.Ioc (-Real.pi) a' ∩ {t | P t}
  have hunion1 : Set.Ioc a' (a' + 2 * Real.pi) ∩ {t | P t} = S1 ∪ S2 := by
    ext t
    simp only [S1, S2, Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases ht : t ≤ Real.pi
      · exact Or.inl ⟨⟨h1, ht⟩, h3⟩
      · exact Or.inr ⟨⟨lt_of_not_ge ht, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by linarith⟩, h3⟩
      · exact ⟨⟨by linarith, h2⟩, h3⟩
  have hunion2 : Set.Ioc (-Real.pi) Real.pi ∩ {t | P t} = S2' ∪ S1 := by
    ext t
    simp only [S1, S2', Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases ht : t ≤ a'
      · exact Or.inl ⟨⟨h1, ht⟩, h3⟩
      · exact Or.inr ⟨⟨lt_of_not_ge ht, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by linarith⟩, h3⟩
      · exact ⟨⟨by linarith, h2⟩, h3⟩
  have hS2_eq : (volume : Measure ℝ) S2 = (volume : Measure ℝ) S2' := by
    have hpre : (fun t ↦ t + 2 * Real.pi) ⁻¹' S2 = S2' := by
      ext t
      simp only [S2, S2', Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, hP]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hpre, measure_preimage_add_right]
  have hmeas_cut : MeasurableSet (Set.Ioc a' Real.pi) := measurableSet_Ioc
  have hsplit1 : (volume : Measure ℝ) (S1 ∪ S2) =
      (volume : Measure ℝ) S1 + (volume : Measure ℝ) S2 := by
    have h1 : (S1 ∪ S2) ∩ Set.Ioc a' Real.pi = S1 := by
      ext t; simp only [S1, S2, Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨(h | ⟨⟨h2, _⟩, _⟩), ⟨_, h3⟩⟩
        · exact h
        · linarith
      · intro h; exact ⟨Or.inl h, h.1⟩
    have h2 : (S1 ∪ S2) \ Set.Ioc a' Real.pi = S2 := by
      ext t; simp only [S1, S2, Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨(⟨h1, _⟩ | h2), hnot⟩
        · exact absurd h1 hnot
        · exact h2
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨Or.inr ⟨⟨h1, h2⟩, h3⟩, fun ⟨_, hle⟩ ↦ by linarith⟩
    rw [← measure_inter_add_sdiff (S1 ∪ S2) hmeas_cut, h1, h2]
  have hsplit2 : (volume : Measure ℝ) (S2' ∪ S1) =
      (volume : Measure ℝ) S1 + (volume : Measure ℝ) S2' := by
    have h1 : (S2' ∪ S1) ∩ Set.Ioc a' Real.pi = S1 := by
      ext t; simp only [S1, S2', Set.mem_inter_iff, Set.mem_union, Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨(⟨⟨_, h1⟩, _⟩ | h2), ⟨h3, _⟩⟩
        · linarith
        · exact h2
      · intro h; exact ⟨Or.inr h, h.1⟩
    have h2 : (S2' ∪ S1) \ Set.Ioc a' Real.pi = S2' := by
      ext t; simp only [S1, S2', Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc,
        Set.mem_ofPred_eq]
      constructor
      · rintro ⟨(h1 | ⟨h2, _⟩), hnot⟩
        · exact h1
        · exact absurd h2 hnot
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨Or.inl ⟨⟨h1, h2⟩, h3⟩, fun ⟨hlt, _⟩ ↦ by linarith⟩
    rw [← measure_inter_add_sdiff (S2' ∪ S1) hmeas_cut, h1, h2]
  rw [hunion1, hunion2, hsplit1, hsplit2, hS2_eq]

/-- Circle chord-length tail bound: for any `r : ℂ` with `‖r‖ = 1` and any `ε ≥ 0`,
`volume ({t ∈ Set.Ioc 0 (2π) | ‖exp (-i t) + r‖ ≤ ε}) ≤ ENNReal.ofReal (π * ε)`. -/
private theorem volume_circle_chord_le {r : ℂ} (hr : ‖r‖ = 1) {ε : ℝ} :
    (volume : Measure ℝ)
      (Set.Ioc 0 (2 * Real.pi) ∩ {t : ℝ | ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ ≤ ε}) ≤
      ENNReal.ofReal (Real.pi * ε) := by
  let α : ℝ := (-r).arg
  have hneg_r : -r = Complex.exp (Complex.I * (α : ℂ)) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (-r)
    rw [norm_neg, hr, Complex.ofReal_one, one_mul, mul_comm (α : ℂ)] at h1
    exact h1.symm
  have hnorm_eq : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ =
      2 * |Real.sin ((t + α) / 2)| := by
    intro t
    have h1 : Complex.exp (-Complex.I * (t : ℂ)) + r =
        Complex.exp (-Complex.I * (t : ℂ)) *
          (1 - Complex.exp (Complex.I * ((t + α : ℝ) : ℂ))) := by
      have hexp_mul : Complex.exp (-Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * ((t + α : ℝ) : ℂ)) = Complex.exp (Complex.I * (α : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [mul_sub, mul_one, hexp_mul, ← hneg_r, sub_neg_eq_add]
    rw [h1, norm_mul]
    have hunit : ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := by
      have harg : -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg]
      exact Complex.norm_exp_ofReal_mul_I (-t)
    rw [hunit, one_mul]
    have hsq : ‖1 - Complex.exp (Complex.I * ((t + α : ℝ) : ℂ))‖ ^ 2 =
        (2 * |Real.sin ((t + α) / 2)|) ^ 2 := by
      have harg : Complex.I * ((t + α : ℝ) : ℂ) = ((t + α : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.exp_mul_I, ← Complex.normSq_eq_norm_sq]
      have hsub : (1 : ℂ) - (Complex.cos (t + α : ℝ) + Complex.sin (t + α : ℝ) * Complex.I) =
          ((1 - Real.cos (t + α) : ℝ) : ℂ) + ((-Real.sin (t + α) : ℝ) : ℂ) * Complex.I := by
        simp [Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [hsub, Complex.normSq_add_mul_I]
      have hhalf : Real.cos (t + α) = 1 - 2 * Real.sin ((t + α) / 2) ^ 2 := by
        have h2 := Real.cos_two_mul ((t + α) / 2)
        have hsin2 := Real.sin_sq_add_cos_sq ((t + α) / 2)
        have harg2 : 2 * ((t + α) / 2) = t + α := by ring
        rw [harg2] at h2
        linarith
      have hsin2 : Real.sin (t + α) ^ 2 + Real.cos (t + α) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
      rw [mul_pow, sq_abs]
      nlinarith
    have hnonneg1 : 0 ≤ ‖1 - Complex.exp (Complex.I * ((t + α : ℝ) : ℂ))‖ := norm_nonneg _
    have hnonneg2 : 0 ≤ 2 * |Real.sin ((t + α) / 2)| := by positivity
    nlinarith
  simp_rw [hnorm_eq]
  have hshift : (volume : Measure ℝ)
      (Set.Ioc 0 (2 * Real.pi) ∩ {t : ℝ | 2 * |Real.sin ((t + α) / 2)| ≤ ε}) =
      (volume : Measure ℝ)
      (Set.Ioc α (α + 2 * Real.pi) ∩ {u : ℝ | 2 * |Real.sin (u / 2)| ≤ ε}) := by
    have hpre : (fun t ↦ t + α) ⁻¹'
        (Set.Ioc α (α + 2 * Real.pi) ∩ {u : ℝ | 2 * |Real.sin (u / 2)| ≤ ε}) =
        Set.Ioc 0 (2 * Real.pi) ∩ {t : ℝ | 2 * |Real.sin ((t + α) / 2)| ≤ ε} := by
      ext t
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hpre, measure_preimage_add_right]
  rw [hshift]
  have hper : ∀ u : ℝ, (2 * |Real.sin ((u + 2 * Real.pi) / 2)| ≤ ε) ↔
      (2 * |Real.sin (u / 2)| ≤ ε) := by
    intro u
    have hsin : Real.sin ((u + 2 * Real.pi) / 2) = -Real.sin (u / 2) := by
      rw [show (u + 2 * Real.pi) / 2 = u / 2 + Real.pi by ring, Real.sin_add_pi]
    rw [hsin, abs_neg]
  rw [volume_Ioc_periodic hper α]
  have hsub : Set.Ioc (-Real.pi) Real.pi ∩ {u : ℝ | 2 * |Real.sin (u / 2)| ≤ ε} ⊆
      Set.Icc (-(Real.pi * ε / 2)) (Real.pi * ε / 2) := by
    rintro u ⟨⟨hu1, hu2⟩, hle⟩
    have habs_u : |u| / 2 ≤ Real.pi / 2 := by
      have : |u| ≤ Real.pi := abs_le.mpr ⟨by linarith, hu2⟩
      linarith
    have hsin_abs : |Real.sin (u / 2)| = Real.sin (|u| / 2) := by
      by_cases hu : 0 ≤ u
      · rw [abs_of_nonneg hu, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith))]
      · push Not at hu
        have hpos_sin : 0 ≤ Real.sin (-u / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hneg_sin : Real.sin (u / 2) ≤ 0 := by
          have := Real.sin_neg (u / 2)
          rw [neg_div] at hpos_sin
          linarith
        rw [abs_of_neg hu, neg_div, Real.sin_neg, abs_of_nonpos hneg_sin]
    have hjordan : 2 / Real.pi * (|u| / 2) ≤ Real.sin (|u| / 2) :=
      Real.mul_le_sin (by positivity) habs_u
    change 2 * |Real.sin (u / 2)| ≤ ε at hle
    rw [hsin_abs] at hle
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have habs_le : |u| ≤ Real.pi * ε / 2 := by
      have h1 : 2 / Real.pi * |u| ≤ ε := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hpi_pos.le
      have h3 : Real.pi * (2 / Real.pi * |u|) = 2 * |u| := by field_simp
      linarith
    exact abs_le.mp habs_le
  calc (volume : Measure ℝ) (Set.Ioc (-Real.pi) Real.pi ∩ {u : ℝ | 2 * |Real.sin (u / 2)| ≤ ε})
      ≤ (volume : Measure ℝ) (Set.Icc (-(Real.pi * ε / 2)) (Real.pi * ε / 2)) := measure_mono hsub
    _ = ENNReal.ofReal (Real.pi * ε) := by
        rw [Real.volume_Icc]; congr 1; ring

/-- **Rotation-invariance tail bound for `det (1 + U)` under Haar measure**: for nonempty `ι`
(`N = Fintype.card ι`) and any `η ≥ 0`,
`(haarUnitary ι).real {U | ‖(1 + U).det‖ ≤ η} ≤ (N / 2) * η ^ (1 / N)`. -/
theorem haarUnitary_norm_det_one_add_le [Nonempty ι] {η : ℝ} (hη : 0 ≤ η) :
    (haarUnitary ι).real {U : Matrix.unitaryGroup ι ℂ | ‖(1 + (U : Matrix ι ι ℂ)).det‖ ≤ η} ≤
      ((Fintype.card ι : ℝ) / 2) * η ^ (1 / (Fintype.card ι : ℝ)) := by
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let rot : ℝ → Matrix.unitaryGroup ι ℂ := fun t ↦
    ⟨Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      have hstar : star (Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix ι ι ℂ)) =
          Complex.exp (-Complex.I * (t : ℂ)) • (1 : Matrix ι ι ℂ) := by
        rw [star_smul, star_one, Complex.star_def, ← Complex.exp_conj]
        congr 1; simp
      rw [hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, ← Complex.exp_add]
      have h0 : Complex.I * (t : ℂ) + -Complex.I * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero, one_smul]⟩
  have hcont_rot : Continuous rot := by
    refine Continuous.subtype_mk ?_ _
    exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const
  let E : Set (Matrix.unitaryGroup ι ℂ) := {U | ‖(1 + (U : Matrix ι ι ℂ)).det‖ ≤ η}
  have hE_meas : MeasurableSet E := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup ι ℂ ↦ ‖(1 + (U : Matrix ι ι ℂ)).det‖) :=
      ((continuous_const.add continuous_subtype_val).matrix_det).norm
    exact (isClosed_le hcont continuous_const).measurableSet
  let μ_t : Measure ℝ :=
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hμt_univ : μ_t Set.univ = 1 := by
    simp only [μ_t, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpi_pos).ne' ENNReal.ofReal_ne_top
  have _ : IsProbabilityMeasure μ_t := ⟨hμt_univ⟩
  have hslice_bound : ∀ U : Matrix.unitaryGroup ι ℂ,
      μ_t {t : ℝ | rot t * U ∈ E} ≤ ENNReal.ofReal (((N : ℝ) / 2) * η ^ (1 / (N : ℝ))) := by
    intro U
    let p : Polynomial ℂ := (U : Matrix ι ι ℂ).charpoly
    have hmonic : p.Monic := Matrix.charpoly_monic _
    have hdeg : p.natDegree = N := Matrix.charpoly_natDegree_eq_dim _
    have hsplits : p.Splits := IsAlgClosed.splits p
    have hcard_roots : p.roots.card = N := by
      rw [← hdeg]
      exact Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
    have hprod_eval : ∀ z : ℂ, p.eval z = (p.roots.map fun r ↦ z - r).prod := fun z ↦
      hsplits.eval_eq_prod_roots_of_monic hmonic z
    have hdet_rot : ∀ t : ℝ, ‖(1 + ((rot t * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).det‖ =
        (p.roots.map fun r ↦ ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖).prod := by
      intro t
      have hmat : 1 + ((rot t * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) =
          (-Complex.exp (Complex.I * (t : ℂ))) •
            (Matrix.scalar ι (-Complex.exp (-Complex.I * (t : ℂ))) - (U : Matrix ι ι ℂ)) := by
        rw [Submonoid.coe_mul]
        change 1 + (Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix ι ι ℂ)) *
          (U : Matrix ι ι ℂ) = _
        rw [Matrix.smul_mul, Matrix.one_mul, smul_sub, Matrix.scalar_apply]
        have hsc : (-Complex.exp (Complex.I * (t : ℂ))) •
            Matrix.diagonal (fun _ : ι ↦ -Complex.exp (-Complex.I * (t : ℂ))) = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              smul_eq_mul, mul_neg, neg_mul, neg_neg, ← Complex.exp_add]
            have h0 : Complex.I * (t : ℂ) + -(Complex.I * (t : ℂ)) = 0 := by ring
            rw [h0, Complex.exp_zero]
          · simp [hij]
        rw [hsc, neg_smul, sub_neg_eq_add]
      rw [hmat, Matrix.det_smul, norm_mul, norm_pow, norm_neg]
      have hunit : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
        rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
      have hnorm_mprod : ∀ s : Multiset ℂ, ‖s.prod‖ = (s.map norm).prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih => simp [ih]
      rw [hunit, one_pow, one_mul, ← Matrix.eval_charpoly, hprod_eval,
        hnorm_mprod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ ↦ ?_
      change ‖-Complex.exp (-Complex.I * (t : ℂ)) - r‖ = ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖
      rw [show -Complex.exp (-Complex.I * (t : ℂ)) - r =
        -(Complex.exp (-Complex.I * (t : ℂ)) + r) by ring, norm_neg]
    let ε : ℝ := η ^ (1 / (N : ℝ))
    have hε_nonneg : 0 ≤ ε := Real.rpow_nonneg hη _
    have hsub_union : {t : ℝ | rot t * U ∈ E} ⊆
        ⋃ r ∈ p.roots.toFinset, {t : ℝ | ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ ≤ ε} := by
      intro t ht
      change ‖(1 + ((rot t * U : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).det‖ ≤ η at ht
      rw [hdet_rot t] at ht
      by_contra hnot
      simp only [Set.mem_iUnion, Multiset.mem_toFinset, Set.mem_ofPred_eq, not_exists,
        not_le] at hnot
      have hgt : ε ^ N < (p.roots.map fun r ↦ ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖).prod := by
        have hlen : (p.roots.map fun _ ↦ ε).prod = ε ^ N := by
          rw [Multiset.map_const', Multiset.prod_replicate, hcard_roots]
        rw [← hlen]
        have hpos_card : 0 < p.roots.card := by rw [hcard_roots]; exact Fintype.card_pos
        have hne_roots : p.roots ≠ 0 := Multiset.card_pos.mp hpos_card
        have hlt_prod : ∀ s : Multiset ℂ, s ≠ 0 →
            (∀ r ∈ s, ε < ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖) →
            (s.map fun _ ↦ ε).prod <
              (s.map fun r ↦ ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖).prod := by
          intro s
          induction s using Multiset.induction_on with
          | empty => intro h0; exact absurd rfl h0
          | cons a s ih =>
            intro _ hall
            rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons]
            have ha := hall a (Multiset.mem_cons_self a s)
            by_cases hs : s = 0
            · subst hs; simpa using ha
            · have ihs := ih hs (fun r hr ↦ hall r (Multiset.mem_cons_of_mem hr))
              have hnonneg_s : 0 ≤ (s.map fun _ ↦ ε).prod :=
                Multiset.prod_nonneg fun x hx ↦ by
                  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hx; exact hε_nonneg
              have hpos_a : 0 < ‖Complex.exp (-Complex.I * (t : ℂ)) + a‖ :=
                lt_of_le_of_lt hε_nonneg ha
              exact mul_lt_mul' ha.le ihs hnonneg_s hpos_a
        exact hlt_prod p.roots hne_roots hnot
      have hεN : ε ^ N = η := by
        dsimp [ε]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hη, one_div_mul_cancel hN_pos.ne', Real.rpow_one]
      linarith
    calc μ_t {t : ℝ | rot t * U ∈ E}
        ≤ μ_t (⋃ r ∈ p.roots.toFinset, {t : ℝ | ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ ≤ ε}) :=
          measure_mono hsub_union
      _ ≤ ∑ r ∈ p.roots.toFinset,
            μ_t {t : ℝ | ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ ≤ ε} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ p.roots.toFinset, ENNReal.ofReal (ε / 2) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hr_root : p.IsRoot r := Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp hr)
          have hr_norm : ‖r‖ = 1 := norm_eq_one_of_isRoot_charpoly U hr_root
          simp only [μ_t, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Ioc,
            Set.inter_comm]
          have hvol := volume_circle_chord_le hr_norm (ε := ε)
          calc (ENNReal.ofReal (2 * Real.pi))⁻¹ *
                volume (Set.Ioc 0 (2 * Real.pi) ∩
                  {t : ℝ | ‖Complex.exp (-Complex.I * (t : ℂ)) + r‖ ≤ ε})
              ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (Real.pi * ε) := by gcongr
            _ = ENNReal.ofReal (ε / 2) := by
                rw [← ENNReal.ofReal_inv_of_pos hpi_pos, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; field_simp
      _ = (p.roots.toFinset.card : ℝ≥0∞) * ENNReal.ofReal (ε / 2) := by
          simp
      _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal (ε / 2) := by
          gcongr
          calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
            _ = N := hcard_roots
      _ = ENNReal.ofReal (((N : ℝ) / 2) * ε) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; ring
  have hmeas_ind : Measurable (fun p : ℝ × Matrix.unitaryGroup ι ℂ ↦
      E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rot p.1 * p.2)) := by
    have hmul_meas : Measurable (fun p : ℝ × Matrix.unitaryGroup ι ℂ ↦ rot p.1 * p.2) :=
      (hcont_rot.comp continuous_fst).mul continuous_snd |>.measurable
    exact (measurable_const.indicator hE_meas).comp hmul_meas
  have hmeas_eq : haarUnitary ι E =
      ∫⁻ U, μ_t {t : ℝ | rot t * U ∈ E} ∂(haarUnitary ι) := by
    have hconst : haarUnitary ι E =
        ∫⁻ t, haarUnitary ι ((rot t * ·) ⁻¹' E) ∂μ_t := by
      have hleft : ∀ t : ℝ, haarUnitary ι ((rot t * ·) ⁻¹' E) = haarUnitary ι E := fun t ↦ by
        have hinv := Measure.IsMulLeftInvariant.map_mul_left_eq_self (μ := haarUnitary ι) (rot t)
        rw [← Measure.map_apply (continuous_const_mul (rot t)).measurable hE_meas, hinv]
      simp_rw [hleft]
      simp [hμt_univ]
    rw [hconst]
    have hinner : ∀ t : ℝ, haarUnitary ι ((rot t * ·) ⁻¹' E) =
        ∫⁻ U, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (rot t * U) ∂(haarUnitary ι) := fun t ↦ by
      rw [← lintegral_indicator_one ((continuous_const_mul (rot t)).measurable hE_meas)]
      refine lintegral_congr fun U ↦ ?_
      by_cases hmem : rot t * U ∈ E <;> simp [hmem]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap hmeas_ind.aemeasurable]
    refine lintegral_congr fun U ↦ ?_
    have hmeas_U : MeasurableSet {t : ℝ | rot t * U ∈ E} :=
      ((hcont_rot.mul continuous_const).measurable) hE_meas
    rw [← lintegral_indicator_one hmeas_U]
    refine lintegral_congr fun t ↦ ?_
    by_cases hmem : rot t * U ∈ E <;> simp [hmem]
  have hbound_enn : haarUnitary ι E ≤ ENNReal.ofReal (((N : ℝ) / 2) * η ^ (1 / (N : ℝ))) := by
    rw [hmeas_eq]
    calc ∫⁻ U, μ_t {t : ℝ | rot t * U ∈ E} ∂(haarUnitary ι)
        ≤ ∫⁻ _U, ENNReal.ofReal (((N : ℝ) / 2) * η ^ (1 / (N : ℝ))) ∂(haarUnitary ι) :=
          lintegral_mono hslice_bound
      _ = ENNReal.ofReal (((N : ℝ) / 2) * η ^ (1 / (N : ℝ))) := by simp
  rw [Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound_enn

/-- **Single-gate Cayley denominator tail bound**: for nonempty `ι` (`N = Fintype.card ι`) and
any `M > 0`,
`(haarUnitary ι).real {U | M ≤ gateCayleyDenom U 1} ≤ N / M ^ (1 / (2 * N))`. -/
theorem haarUnitary_gateCayleyDenom_ge_le [Nonempty ι] {M : ℝ} (hM : 0 < M) :
    (haarUnitary ι).real {U : Matrix.unitaryGroup ι ℂ | M ≤ gateCayleyDenom U 1} ≤
      (Fintype.card ι : ℝ) / M ^ (1 / (2 * (Fintype.card ι : ℝ))) := by
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let η : ℝ := (2 : ℝ) ^ N / Real.sqrt M
  have hη_pos : 0 < η := by positivity
  let Sbad : Set (Matrix.unitaryGroup ι ℂ) := {U | ¬ IsUnit (1 + (U : Matrix ι ι ℂ)).det}
  let Sdet : Set (Matrix.unitaryGroup ι ℂ) := {U | ‖(1 + (U : Matrix ι ι ℂ)).det‖ ≤ η}
  have hsub : {U : Matrix.unitaryGroup ι ℂ | M ≤ gateCayleyDenom U 1} ⊆ Sbad ∪ Sdet := by
    intro U hU
    by_cases hdet : IsUnit (1 + (U : Matrix ι ι ℂ)).det
    · right
      change ‖(1 + (U : Matrix ι ι ℂ)).det‖ ≤ η
      change M ≤ gateCayleyDenom U 1 at hU
      rw [gateCayleyDenom_one_eq_div_norm_sq U hdet] at hU
      have hnorm_pos : 0 < ‖(1 + (U : Matrix ι ι ℂ)).det‖ := norm_pos_iff.mpr hdet.ne_zero
      have hsq_le : ‖(1 + (U : Matrix ι ι ℂ)).det‖ ^ 2 ≤ (4 : ℝ) ^ N / M := by
        rw [le_div_iff₀ (sq_pos_of_pos hnorm_pos)] at hU
        rw [le_div_iff₀ hM]
        linarith
      have hη_sq : η ^ 2 = (4 : ℝ) ^ N / M := by
        dsimp [η]
        rw [div_pow, Real.sq_sqrt hM.le, ← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [← hη_sq] at hsq_le
      nlinarith [hnorm_pos, hη_pos]
    · exact Or.inl hdet
  have hSbad_zero : (haarUnitary ι).real Sbad = 0 := by
    rw [Measure.real, haarUnitary_det_one_add_eq_zero, ENNReal.toReal_zero]
  have hmeas_bound : (haarUnitary ι).real {U | M ≤ gateCayleyDenom U 1} ≤
      (haarUnitary ι).real Sdet := by
    calc (haarUnitary ι).real {U | M ≤ gateCayleyDenom U 1}
        ≤ (haarUnitary ι).real (Sbad ∪ Sdet) := measureReal_mono hsub
      _ ≤ (haarUnitary ι).real Sbad + (haarUnitary ι).real Sdet := measureReal_union_le _ _
      _ = (haarUnitary ι).real Sdet := by rw [hSbad_zero, zero_add]
  refine hmeas_bound.trans ((haarUnitary_norm_det_one_add_le hη_pos.le).trans ?_)
  have hη_rpow : η ^ (1 / (N : ℝ)) = 2 / M ^ (1 / (2 * (N : ℝ))) := by
    dsimp [η]
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) N,
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hN_pos.ne', Real.rpow_one,
      Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le]
    congr 2; ring
  rw [hη_rpow]
  have hcalc : ((N : ℝ) / 2) * (2 / M ^ (1 / (2 * (N : ℝ)))) =
      (N : ℝ) / M ^ (1 / (2 * (N : ℝ))) := by ring
  exact hcalc.le

/-- **Circuit-level Cayley denominator tail bound**: for any architecture `A` with maximum gate
arity `≤ r` and any `M ≥ 1`,
`(ArchCircuit.haarMeasure A).real {H | M ^ m < H.cayleyDenom 1} ≤ m * 2^r / M ^ (1 / (2 * 2^r))`. -/
theorem haarMeasure_cayleyDenom_ge_le {n m r : ℕ} {A : CircuitArchitecture n m}
    (harity : ∀ k : Fin m, (A k).arity ≤ r) {M : ℝ} (hM : 1 ≤ M) :
    (ArchCircuit.haarMeasure A).real {H : ArchCircuit A | M ^ m < H.cayleyDenom 1} ≤
      (m : ℝ) * (2 ^ r : ℝ) / M ^ (1 / (2 * (2 ^ r : ℝ))) := by
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let S : Fin m → Set (ArchCircuit A) := fun k ↦
    {H | M ≤ gateCayleyDenom (H k) 1 ∨ ¬ IsUnit (1 + (H k).val).det}
  have hsub : {H : ArchCircuit A | M ^ m < H.cayleyDenom 1} ⊆ ⋃ k : Fin m, S k := by
    intro H hH
    by_contra hnot
    simp only [Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_or, not_le, not_not] at hnot
    have hle_prod : H.cayleyDenom 1 ≤ M ^ m := by
      rw [ArchCircuit.cayleyDenom_eq_prod]
      calc ∏ k : Fin m, gateCayleyDenom (H k) 1
          ≤ ∏ _k : Fin m, M :=
            Finset.prod_le_prod₀
              (fun k _ ↦ le_trans zero_le_one (one_le_gateCayleyDenom (H k) (hnot k).2 1))
              (fun k _ ↦ (hnot k).1.le)
        _ = M ^ m := by simp
    change M ^ m < H.cayleyDenom 1 at hH
    linarith
  have hunion : (ArchCircuit.haarMeasure A).real {H | M ^ m < H.cayleyDenom 1} ≤
      ∑ k : Fin m, (ArchCircuit.haarMeasure A).real (S k) := by
    calc (ArchCircuit.haarMeasure A).real {H | M ^ m < H.cayleyDenom 1}
        ≤ (ArchCircuit.haarMeasure A).real (⋃ k : Fin m, S k) := measureReal_mono hsub
      _ ≤ ∑ k : Fin m, (ArchCircuit.haarMeasure A).real (S k) := measureReal_iUnion_fintype_le _
  refine hunion.trans ?_
  have hterm : ∀ k : Fin m, (ArchCircuit.haarMeasure A).real (S k) ≤
      (2 ^ r : ℝ) / M ^ (1 / (2 * (2 ^ r : ℝ))) := by
    intro k
    have hmp : MeasurePreserving (fun H : ArchCircuit A ↦ H k)
        (ArchCircuit.haarMeasure A) (haarUnitary (Fin (A k).arity → Bool)) := by
      rw [ArchCircuit.haarMeasure_eq_pi]
      exact measurePreserving_eval (fun j ↦ haarUnitary (Fin (A j).arity → Bool)) k
    let Tk1 : Set (Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ) :=
      {U | M ≤ gateCayleyDenom U 1}
    let Tk2 : Set (Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ) :=
      {U | ¬ IsUnit (1 + U.val).det}
    have hpre : S k = (fun H : ArchCircuit A ↦ H k) ⁻¹' (Tk1 ∪ Tk2) := rfl
    have hTk1_meas : MeasurableSet Tk1 :=
      measurableSet_le measurable_const (measurable_gateCayleyDenom 1)
    have hTk2_meas : MeasurableSet Tk2 := by
      have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ ↦
          (1 + U.val).det) :=
        (continuous_const.add continuous_subtype_val).matrix_det
      simpa [Tk2, isUnit_iff_ne_zero] using (isClosed_eq hcont continuous_const).measurableSet
    have hmeas_S : (ArchCircuit.haarMeasure A).real (S k) =
        (haarUnitary (Fin (A k).arity → Bool)).real (Tk1 ∪ Tk2) := by
      rw [hpre, Measure.real, Measure.real,
        hmp.measure_preimage (hTk1_meas.union hTk2_meas).nullMeasurableSet]
    rw [hmeas_S]
    have hTk2_zero : (haarUnitary (Fin (A k).arity → Bool)).real Tk2 = 0 := by
      rw [Measure.real, haarUnitary_det_one_add_eq_zero, ENNReal.toReal_zero]
    have hle1 : (haarUnitary (Fin (A k).arity → Bool)).real (Tk1 ∪ Tk2) ≤
        (haarUnitary (Fin (A k).arity → Bool)).real Tk1 := by
      calc (haarUnitary _).real (Tk1 ∪ Tk2)
          ≤ (haarUnitary _).real Tk1 + (haarUnitary _).real Tk2 := measureReal_union_le _ _
        _ = (haarUnitary _).real Tk1 := by rw [hTk2_zero, add_zero]
    refine hle1.trans ((haarUnitary_gateCayleyDenom_ge_le hM_pos).trans ?_)
    have hcard : Fintype.card (Fin (A k).arity → Bool) = 2 ^ (A k).arity := by
      simp [Fintype.card_pi]
    rw [hcard]
    push_cast
    have hpow_le : (2 ^ (A k).arity : ℝ) ≤ (2 ^ r : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (harity k)
    have hpow_pos : (0 : ℝ) < (2 ^ (A k).arity : ℝ) := by positivity
    have hexp_le : 1 / (2 * (2 ^ r : ℝ)) ≤ 1 / (2 * (2 ^ (A k).arity : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hrpow_le : M ^ (1 / (2 * (2 ^ r : ℝ))) ≤ M ^ (1 / (2 * (2 ^ (A k).arity : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hM hexp_le
    exact div_le_div₀ (by positivity) hpow_le (by positivity) hrpow_le
  calc ∑ k : Fin m, (ArchCircuit.haarMeasure A).real (S k)
      ≤ ∑ _k : Fin m, (2 ^ r : ℝ) / M ^ (1 / (2 * (2 ^ r : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (m : ℝ) * (2 ^ r : ℝ) / M ^ (1 / (2 * (2 ^ r : ℝ))) := by
        simp [mul_div_assoc]

end DenominatorTail

end Papers.arxiv_2501_18928
