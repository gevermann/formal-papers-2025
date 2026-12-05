module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "Trigonometric Interpolation
   Based Approach for Second Order Fredholm Integro-Differential Equations",
   arXiv:2508.09413 (v1), https://arxiv.org/abs/2508.09413v1. Original paper copyright (c) 2025
   Xiaorong Zou, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Collocation.SineCollocation
public import Papers.arxiv_2508_09413.AnsatzCollocation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spectral Differentiation Matrix `A` for Integrated Trigonometric Ansatz

This module formalizes under standard Lean axioms the truncated cotangent kernel, paired cotangent
coefficients, and `(M + 1) × (M + 1)` spectral differentiation matrix `A` mapping the extended
grid-value vector `V_e` of an integrated trigonometric ansatz to its extended first-derivative
vector `U_e = A V_e`, together with the concrete counterexample for the reversed interior-row
cotangent argument in the source preprint.

## Main declarations

* `Papers.arxiv_2508_09413.truncCot`, `Papers.arxiv_2508_09413.truncCot_neg`,
  `Papers.arxiv_2508_09413.truncCot_zero`,
  `Papers.arxiv_2508_09413.truncCot_eq_cos_div_sin_of_pos_of_lt_pi`,
  `Papers.arxiv_2508_09413.truncCot_pi_div_two`: truncated cotangent `Cot(x)` vanishing at integer
  multiples of `π`.
* `Papers.arxiv_2508_09413.cotPair`, `Papers.arxiv_2508_09413.diffMatrix`,
  `Papers.arxiv_2508_09413.diffMatrix_eq_spectralFirstDerivMatrix`: paired truncated cotangent
  kernel `cot(k, i)`, `(M + 1) × (M + 1)` spectral differentiation matrix `A`, and its
  identification with `SineCollocation.spectralFirstDerivMatrix`.
* `Papers.arxiv_2508_09413.ansatzDerivExtVec_eq_diffMatrix_mulVec`,
  `Papers.arxiv_2508_09413.ansatzDerivExtVec_eq_diffMatrix_mulVec_pow_two`: exact spectral
  differentiation identity `U_e = A V_e` for every even `M ≥ 2` and dyadic `M = 2 ^ q` (`q ≥ 1`).
* `Papers.arxiv_2508_09413.diffMatrixLiteral`,
  `Papers.arxiv_2508_09413.counterexample_diffMatrixLiteral`: literal source interior-row formula
  and concrete counterexample on `M = 4, b = 4`.

## Source correspondence

* `IDE_Fredholm.tex` (`arXiv:2508.09413v1`):
  * Section 3, Equation (19) (lines 315–337): `truncCot`, `cotPair`, `diffMatrix`,
    `ansatzDerivExtVec_eq_diffMatrix_mulVec`, `ansatzDerivExtVec_eq_diffMatrix_mulVec_pow_two`.

## Source notes

* Lines 324–327 and 335 of `arXiv:2508.09413v1` write `cot(i, :)` in interior rows `0 < i < M`
  with `cot(k, i) = Cot((k + i) π / N) + Cot((k - i) π / N)`, reversing `k` and `i` on the odd
  second term; see `diffMatrixLiteral` and `counterexample_diffMatrixLiteral`.
-/

public section

namespace Papers.arxiv_2508_09413

/-! ### 1. Truncated Cotangent and Spectral Differentiation Matrix `A` -/

/-- Truncated cotangent `Cot(x)` equal to `0` at integer multiples of `π` and `cos x / sin x`
otherwise. -/
public noncomputable abbrev truncCot : ℝ → ℝ := SineCollocation.cotZero

/-- Definitional unfolding of `truncCot`. -/
theorem truncCot_def (x : ℝ) : truncCot x =
    @ite ℝ (∃ n : ℤ, x / Real.pi = (n : ℝ)) (Classical.propDecidable _) 0
      (Real.cos x / Real.sin x) := by
  classical
  have heq : (∃ z : ℤ, x = (z : ℝ) * Real.pi) ↔ (∃ n : ℤ, x / Real.pi = (n : ℝ)) :=
    exists_congr fun n ↦ (div_eq_iff Real.pi_ne_zero).symm
  rw [truncCot, SineCollocation.cotZero_def, Real.cot_eq_cos_div_sin]
  by_cases h : ∃ n : ℤ, x / Real.pi = (n : ℝ)
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (heq.mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h (heq.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- Evaluation formula for `truncCot`. -/
theorem truncCot_apply (x : ℝ) : truncCot x =
    @ite ℝ (∃ n : ℤ, x / Real.pi = (n : ℝ)) (Classical.propDecidable _) 0
      (Real.cos x / Real.sin x) :=
  truncCot_def x

/-- `truncCot` is an odd function: `truncCot (-x) = -truncCot x`. -/
theorem truncCot_neg (x : ℝ) : truncCot (-x) = -truncCot x :=
  SineCollocation.cotZero_neg x

/-- `truncCot 0 = 0`. -/
theorem truncCot_zero : truncCot 0 = 0 :=
  SineCollocation.cotZero_zero

/-- On `(0, π)`, `truncCot x = cos x / sin x`. -/
theorem truncCot_eq_cos_div_sin_of_pos_of_lt_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    truncCot x = Real.cos x / Real.sin x := by
  rw [truncCot, SineCollocation.cotZero_eq_cot_of_sin_ne_zero
    (Real.sin_pos_of_pos_of_lt_pi hx0 hxpi).ne', Real.cot_eq_cos_div_sin]

/-- `truncCot (π / 2) = 0`. -/
theorem truncCot_pi_div_two : truncCot (Real.pi / 2) = 0 := by
  rw [truncCot_eq_cos_div_sin_of_pos_of_lt_pi Real.pi_div_two_pos (by linarith [Real.pi_pos]),
    Real.cos_pi_div_two, zero_div]

/-- Paired truncated cotangent kernel `cot(k, i) = Cot((k + i) π / N) + Cot((k - i) π / N)`. -/
public noncomputable abbrev cotPair : ℕ → ℕ → ℕ → ℝ := SineCollocation.cotPairKernel

/-- Definitional unfolding of `cotPair`. -/
theorem cotPair_def (N k i : ℕ) : cotPair N k i =
    truncCot (((k + i : ℕ) : ℝ) * Real.pi / (N : ℝ)) +
      truncCot ((((k : ℤ) - (i : ℤ)) : ℝ) * Real.pi / (N : ℝ)) := by
  rw [cotPair, SineCollocation.cotPairKernel_def, Int.cast_sub]

/-- Evaluation formula for `cotPair`. -/
theorem cotPair_apply (N k i : ℕ) : cotPair N k i =
    truncCot (((k + i : ℕ) : ℝ) * Real.pi / (N : ℝ)) +
      truncCot ((((k : ℤ) - (i : ℤ)) : ℝ) * Real.pi / (N : ℝ)) :=
  cotPair_def N k i

/-- Spectral `(M + 1) × (M + 1)` differentiation matrix `A` mapping `V_e` to `U_e = A V_e` with
interior rows evaluated via `cotPair (2 * M) k i`. -/
noncomputable def diffMatrix (b : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then (Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
          (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
            Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
      else if j.1 < M then
        -(Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.cot (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
      else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
        Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b
    else if i.1 < M then
      if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
          cotPair (2 * M) (k.1 + 1) i.1 * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
          (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) (k.1 + 1) i.1 *
            modeIdxVec M k) - 1 / b
      else if j.1 < M then
        (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) j.1 i.1
      else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
        cotPair (2 * M) (k.1 + 1) i.1 * modeIdxVec M k) + 1 / b
    else if j.1 = 0 then -(Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
        Real.tan (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
        (∑ k : Fin (M - 1), modeIdxVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
    else if j.1 < M then
      (Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.tan (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
    else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1),
      modeIdxVec M k * Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b

/-- Definitional unfolding of `diffMatrix`. -/
theorem diffMatrix_def (b : ℝ) (M : ℕ) : diffMatrix b M = Matrix.of fun i j ↦
    if i.1 = 0 then
      if j.1 = 0 then (Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
          (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
            Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
      else if j.1 < M then
        -(Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.cot (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
      else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
        Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b
    else if i.1 < M then
      if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
          cotPair (2 * M) (k.1 + 1) i.1 * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
          (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) (k.1 + 1) i.1 *
            modeIdxVec M k) - 1 / b
      else if j.1 < M then
        (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) j.1 i.1
      else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
        cotPair (2 * M) (k.1 + 1) i.1 * modeIdxVec M k) + 1 / b
    else if j.1 = 0 then -(Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
        Real.tan (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
        (∑ k : Fin (M - 1), modeIdxVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
    else if j.1 < M then
      (Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.tan (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
    else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1),
      modeIdxVec M k * Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b := by rfl

/-- Entry formula for `diffMatrix`. -/
@[simp, grind =]
theorem diffMatrix_apply (b : ℝ) (M : ℕ) (i j : Fin (M + 1)) : diffMatrix b M i j =
    if i.1 = 0 then
      if j.1 = 0 then (Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
          (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
            Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
      else if j.1 < M then
        -(Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.cot (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
      else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1), altSignVec M k * modeIdxVec M k *
        Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b
    else if i.1 < M then
      if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
          cotPair (2 * M) (k.1 + 1) i.1 * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
          (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) (k.1 + 1) i.1 *
            modeIdxVec M k) - 1 / b
      else if j.1 < M then
        (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) j.1 i.1
      else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
        cotPair (2 * M) (k.1 + 1) i.1 * modeIdxVec M k) + 1 / b
    else if j.1 = 0 then -(Real.pi / b) * (∑ k : Fin (M - 1), altSignVec M k *
        Real.tan (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - (Real.pi / (b * (M : ℝ))) *
        (∑ k : Fin (M - 1), modeIdxVec M k *
          Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) - 1 / b
    else if j.1 < M then
      (Real.pi / b) * ((-1 : ℝ) ^ j.1 * Real.tan (Real.pi * (j.1 : ℝ) / (2 * (M : ℝ))))
    else (Real.pi / (b * (M : ℝ))) * (∑ k : Fin (M - 1),
      modeIdxVec M k * Real.cot (Real.pi * modeIdxVec M k / (2 * (M : ℝ)))) + 1 / b := by rfl

private lemma sum_fin_sub_one_eq_sum_Ico {M : ℕ} (hM : 1 ≤ M) (f : ℕ → ℝ) :
    (∑ k : Fin (M - 1), f (k.1 + 1)) = ∑ r ∈ Finset.Ico 1 M, f r := by
  refine Finset.sum_bij (fun k _ ↦ k.1 + 1) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro k₁ _ k₂ _ h; ext; omega
  · intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrM⟩
    exact ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, Nat.sub_add_cancel hr1⟩
  · intro _ _; rfl

/-- Identification of the explicit differentiation matrix `diffMatrix b M` with
`SineCollocation.spectralFirstDerivMatrix b M` for every even `M ≥ 2`. -/
theorem diffMatrix_eq_spectralFirstDerivMatrix (b : ℝ) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) :
    diffMatrix b M = SineCollocation.spectralFirstDerivMatrix b M := by
  have hM1 : 1 ≤ M := by omega
  ext i j
  by_cases hi0 : i.1 = 0
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    by_cases hj0 : j.1 = 0
    · have hj : j = 0 := Fin.ext hj0
      subst hj
      rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_zero_zero hM b]
      simp only [Fin.val_zero, ite_true, altSignVec_apply, modeIdxVec_apply]
      rw [sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (-1 : ℝ) ^ r *
          Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ)))),
        sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (-1 : ℝ) ^ r * (r : ℝ) *
          Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))))]
    · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
      by_cases hjM : j.1 < M
      · rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_zero_of_pos_of_lt hM b hjpos
          hjM]
        simp only [Fin.val_zero, hj0, hjM, ite_true, ite_false]; ring
      · have hj : j = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hj
        rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_zero_last hM b]
        simp only [Fin.val_zero, Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, ite_true,
          ite_false, altSignVec_apply, modeIdxVec_apply]
        rw [sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (-1 : ℝ) ^ r * (r : ℝ) *
          Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))))]
  · have hipos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    by_cases hiM : i.1 < M
    · by_cases hj0 : j.1 = 0
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_zero hM b hipos
          hiM]
        simp only [hi0, hiM, Fin.val_zero, ite_true, ite_false, altSignVec_apply, modeIdxVec_apply]
        have h1 : (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * cotPair (2 * M) (k.1 + 1) i.1 *
            (-1 : ℝ) ^ (k.1 + 1)) =
            ∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.1 + r) *
              SineCollocation.cotPairKernel (2 * M) r i.1 := by
          rw [← sum_fin_sub_one_eq_sum_Ico hM1]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_add]; ring
        have h2 : (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (k.1 + 1) *
            cotPair (2 * M) (k.1 + 1) i.1 * ((k.1 + 1 : ℕ) : ℝ)) =
            ∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.1 + r) * (r : ℝ) *
              SineCollocation.cotPairKernel (2 * M) r i.1 := by
          rw [← sum_fin_sub_one_eq_sum_Ico hM1]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [pow_add]; ring
        rw [h1, h2]
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        by_cases hjM : j.1 < M
        · rw [diffMatrix_apply,
            SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_of_pos_of_lt hM b hipos hiM hjpos
              hjM]
          simp only [hi0, hiM, hj0, hjM, ite_true, ite_false]
          rw [pow_succ, pow_add]; change _ = _; ring
        · have hj : j = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hj
          rw [diffMatrix_apply,
            SineCollocation.spectralFirstDerivMatrix_of_pos_of_lt_last hM b hipos hiM]
          simp only [hi0, hiM, Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, ite_true,
            ite_false, altSignVec_apply, modeIdxVec_apply]
          have h2 : (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * (-1 : ℝ) ^ (k.1 + 1) *
              cotPair (2 * M) (k.1 + 1) i.1 * ((k.1 + 1 : ℕ) : ℝ)) =
              ∑ r ∈ Finset.Ico 1 M, (-1 : ℝ) ^ (i.1 + r) * (r : ℝ) *
                SineCollocation.cotPairKernel (2 * M) r i.1 := by
            rw [← sum_fin_sub_one_eq_sum_Ico hM1]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pow_add]; ring
          rw [h2]
    · have hi : i = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi
      by_cases hj0 : j.1 = 0
      · have hj : j = 0 := Fin.ext hj0
        subst hj
        rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_last_zero hM heven b]
        simp only [Fin.val_last, Fin.val_zero, show M ≠ 0 by omega, lt_self_iff_false, ite_true,
          ite_false, altSignVec_apply, modeIdxVec_apply]
        rw [sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (-1 : ℝ) ^ r *
            Real.tan (Real.pi * (r : ℝ) / (2 * (M : ℝ)))),
          sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (r : ℝ) *
            Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))))]
      · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
        by_cases hjM : j.1 < M
        · rw [diffMatrix_apply,
            SineCollocation.spectralFirstDerivMatrix_last_of_pos_of_lt hM heven b hjpos hjM]
          simp only [Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, hj0, hjM, ite_true,
            ite_false]
          ring
        · have hj : j = Fin.last M := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hj
          rw [diffMatrix_apply, SineCollocation.spectralFirstDerivMatrix_last_last hM heven b]
          simp only [Fin.val_last, show M ≠ 0 by omega, lt_self_iff_false, ite_false,
            modeIdxVec_apply]
          rw [sum_fin_sub_one_eq_sum_Ico hM1 (fun r ↦ (r : ℝ) *
            Real.cot (Real.pi * (r : ℝ) / (2 * (M : ℝ))))]

/-- Exact spectral differentiation identity `U_e = A V_e` for every integrated trigonometric
ansatz on `[0, b]` whenever `b ≠ 0`, `2 ≤ M`, and `M` is even. -/
theorem ansatzDerivExtVec_eq_diffMatrix_mulVec {b : ℝ} (hb : b ≠ 0) {M : ℕ} (hM : 2 ≤ M)
    (heven : Even M) (aNeg1 a₀ : ℝ) (B : Fin (M - 1) → ℝ) :
    ansatzDerivExtVec b M a₀ B = (diffMatrix b M).mulVec (ansatzExtVec b M aNeg1 a₀ B) := by
  rw [ansatzDerivExtVec_def, ansatzExtVec_def, diffMatrix_eq_spectralFirstDerivMatrix b hM heven]
  exact SineCollocation.trigAntiderivDeriv_halfGridNode_eq_mulVec hb (by omega) a₀ aNeg1 B

/-- Power-of-two specialization `M = 2 ^ q` (`1 ≤ q`) of `ansatzDerivExtVec_eq_diffMatrix_mulVec`
matching the dyadic FFT grid sizes of the algorithm. -/
theorem ansatzDerivExtVec_eq_diffMatrix_mulVec_pow_two {b : ℝ} (hb : b ≠ 0) {q : ℕ} (hq : 1 ≤ q)
    (aNeg1 a₀ : ℝ) (B : Fin (2 ^ q - 1) → ℝ) : ansatzDerivExtVec b (2 ^ q) a₀ B =
      (diffMatrix b (2 ^ q)).mulVec (ansatzExtVec b (2 ^ q) aNeg1 a₀ B) :=
  ansatzDerivExtVec_eq_diffMatrix_mulVec hb ((pow_one 2).symm.trans_le
    (Nat.pow_le_pow_right (by omega) hq)) (Even.pow_of_ne_zero even_two (by omega)) aNeg1 a₀ B

/-! ### 2. Literal Interior-Row Formula and Counterexample -/

/-- Unrepaired differentiation matrix using reversed `cotPair (2 * M) i k` (`cot(i, :)`) in
interior rows `0 < i < M`. -/
noncomputable def diffMatrixLiteral (b : ℝ) (M : ℕ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.of fun i j ↦ if i.1 = 0 then diffMatrix b M i j else if i.1 < M then
    if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
        cotPair (2 * M) i.1 (k.1 + 1) * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
        (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) i.1 (k.1 + 1) *
          modeIdxVec M k) - 1 / b
    else if j.1 < M then
      (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) i.1 j.1
    else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
      cotPair (2 * M) i.1 (k.1 + 1) * modeIdxVec M k) + 1 / b
  else diffMatrix b M i j

/-- Definitional unfolding of `diffMatrixLiteral`. -/
theorem diffMatrixLiteral_def (b : ℝ) (M : ℕ) : diffMatrixLiteral b M = Matrix.of fun i j ↦
    if i.1 = 0 then diffMatrix b M i j else if i.1 < M then
      if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
          cotPair (2 * M) i.1 (k.1 + 1) * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
          (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) i.1 (k.1 + 1) *
            modeIdxVec M k) - 1 / b
      else if j.1 < M then
        (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) i.1 j.1
      else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
        cotPair (2 * M) i.1 (k.1 + 1) * modeIdxVec M k) + 1 / b
    else diffMatrix b M i j := by rfl

/-- Entry formula for `diffMatrixLiteral`. -/
@[simp, grind =]
theorem diffMatrixLiteral_apply (b : ℝ) (M : ℕ) (i j : Fin (M + 1)) :
    diffMatrixLiteral b M i j = if i.1 = 0 then diffMatrix b M i j else if i.1 < M then
      if j.1 = 0 then (Real.pi / (2 * b)) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 *
          cotPair (2 * M) i.1 (k.1 + 1) * altSignVec M k) - (Real.pi / (2 * b * (M : ℝ))) *
          (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k * cotPair (2 * M) i.1 (k.1 + 1) *
            modeIdxVec M k) - 1 / b
      else if j.1 < M then
        (Real.pi / (2 * b)) * (-1 : ℝ) ^ (i.1 + 1) * (-1 : ℝ) ^ j.1 * cotPair (2 * M) i.1 j.1
      else (Real.pi / (2 * b * (M : ℝ))) * (∑ k : Fin (M - 1), (-1 : ℝ) ^ i.1 * altSignVec M k *
        cotPair (2 * M) i.1 (k.1 + 1) * modeIdxVec M k) + 1 / b
    else diffMatrix b M i j := by rfl

private lemma mulVec_split_endpoints {M : ℕ} (hM : 1 ≤ M) (A : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ)
    (Ve : Fin (M + 1) → ℝ) (i : Fin (M + 1)) : A.mulVec Ve i = A i 0 * Ve 0 +
      (∑ k : Fin (M - 1), A i ⟨k.1 + 1, by omega⟩ * Ve ⟨k.1 + 1, by omega⟩) +
      A i (Fin.last M) * Ve (Fin.last M) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero]; rfl

private lemma sin_three_pi_div_four_dm : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
  rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]

private lemma ansatzV_four_mode0_dm (k : ℕ) :
    ansatzV 4 4 0 0 ![1, 0, 0] (collocNode 4 4 k) =
      -(16 / Real.pi ^ 2) * Real.sin ((k : ℝ) * Real.pi / 4) := by
  rw [ansatzV_apply, collocNode_apply, Fin.sum_univ_three]; simp; ring_nf

private lemma ansatzU_four_mode0_dm (k : ℕ) :
    ansatzU 4 4 0 ![1, 0, 0] (collocNode 4 4 k) =
      -(4 / Real.pi) * Real.cos ((k : ℝ) * Real.pi / 4) := by
  rw [ansatzU_apply, collocNode_apply, Fin.sum_univ_three]; simp; ring_nf

/-- Counterexample on the dyadic grid `M = 2² = 4, b = 4` (`q = 2, N = 8`, first sine mode
`B = (1, 0, 0)ᵀ`): at interior node `i = 1`, `ansatzDerivExtVec` evaluates to `-2 √2 / π < 0`,
whereas `diffMatrixLiteral` produces `+4 / π > 0`. -/
theorem counterexample_diffMatrixLiteral :
    ansatzDerivExtVec 4 4 0 ![1, 0, 0] 1 ≠
      ((diffMatrixLiteral 4 4).mulVec (ansatzExtVec 4 4 0 0 ![1, 0, 0])) 1 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos; have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hlhs : ansatzDerivExtVec 4 4 0 ![1, 0, 0] 1 = -2 * Real.sqrt 2 / Real.pi := by
    rw [ansatzDerivExtVec_apply, Fin.val_one, ansatzU_four_mode0_dm,
      show ((1 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 by norm_num, Real.cos_pi_div_four]; ring
  let Ve := ansatzExtVec 4 4 0 0 ![1, 0, 0]
  have hVe0 : Ve 0 = 0 := by
    dsimp only [Ve]; rw [ansatzExtVec_apply, Fin.val_zero, ansatzV_collocNode_zero]
  have hVe4 : Ve (Fin.last 4) = 0 := by
    dsimp only [Ve]
    rw [ansatzExtVec_apply, Fin.val_last, ansatzV_collocNode_M (by norm_num) (by omega)]; ring
  have hVe1 : Ve 1 = -8 * Real.sqrt 2 / Real.pi ^ 2 := by
    dsimp only [Ve]; rw [ansatzExtVec_apply, Fin.val_one, ansatzV_four_mode0_dm]
    simp [Real.sin_pi_div_four]; ring
  have hVe2 : Ve 2 = -16 / Real.pi ^ 2 := by
    dsimp only [Ve]; rw [ansatzExtVec_apply, Fin.val_two, ansatzV_four_mode0_dm]
    simp [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring]; ring
  have hVe3 : Ve 3 = -8 * Real.sqrt 2 / Real.pi ^ 2 := by
    dsimp only [Ve]
    rw [ansatzExtVec_apply, show ((3 : Fin 5) : ℕ) = 3 by rfl, ansatzV_four_mode0_dm]
    simp [sin_three_pi_div_four_dm]; ring
  have hcot11 : cotPair 8 1 1 = 1 := by
    rw [cotPair_apply, show (((1 + 1 : ℕ) : ℝ) * Real.pi / ((8 : ℕ) : ℝ)) = Real.pi / 4 by ring,
      show (((((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) : ℝ) * Real.pi / ((8 : ℕ) : ℝ)) = 0 by norm_num,
      truncCot_zero, truncCot_eq_cos_div_sin_of_pos_of_lt_pi (by positivity) (by linarith),
      Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity), add_zero]
  have hcot12 : cotPair 8 1 2 = -2 := by
    let θ := Real.pi / 8; have hθ0 : 0 < θ := by dsimp [θ]; positivity
    have hθhalf : θ < Real.pi / 2 := by dsimp [θ]; linarith
    rw [cotPair_apply, show (((1 + 2 : ℕ) : ℝ) * Real.pi / ((8 : ℕ) : ℝ)) = Real.pi / 2 - θ by
        dsimp [θ]; ring, show (((((1 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) : ℝ) * Real.pi / ((8 : ℕ) : ℝ))
        = -θ by dsimp [θ]; norm_num; ring, truncCot_neg,
      truncCot_eq_cos_div_sin_of_pos_of_lt_pi (by linarith) (by linarith),
      truncCot_eq_cos_div_sin_of_pos_of_lt_pi hθ0 (by linarith), Real.cos_pi_div_two_sub,
      Real.sin_pi_div_two_sub]
    have h2θ : 2 * θ = Real.pi / 4 := by dsimp [θ]; ring
    have hsin2 : 2 * Real.sin θ * Real.cos θ = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
      rw [← Real.sin_two_mul, ← Real.cos_two_mul', h2θ, Real.sin_pi_div_four, Real.cos_pi_div_four]
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)).ne'
    have hcos_ne : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, hθhalf⟩).ne'
    field_simp; linarith
  have hcot13 : cotPair 8 1 3 = -1 := by
    rw [cotPair_apply, show (((1 + 3 : ℕ) : ℝ) * Real.pi / ((8 : ℕ) : ℝ)) = Real.pi / 2 by ring,
      show (((((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ)) : ℝ) * Real.pi / ((8 : ℕ) : ℝ)) = -(Real.pi / 4) by
        norm_num; ring, truncCot_pi_div_two, truncCot_neg, truncCot_eq_cos_div_sin_of_pos_of_lt_pi
        (by positivity) (by linarith), Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity), zero_add]
  have hrhs : ((diffMatrixLiteral 4 4).mulVec Ve) 1 = 4 / Real.pi := by
    rw [mulVec_split_endpoints (by omega : 1 ≤ 4) (diffMatrixLiteral 4 4) Ve 1,
      hVe0, hVe4, mul_zero, mul_zero, zero_add, add_zero, Fin.sum_univ_three]
    have hA (j : Fin 5) (hj0 : j.1 ≠ 0) (hj4 : j.1 < 4) :
        diffMatrixLiteral 4 4 1 j = (Real.pi / 8) * (-1 : ℝ) ^ j.1 * cotPair 8 1 j.1 := by
      rw [diffMatrixLiteral_apply]; change (if (1 : ℕ) = 0 then _ else if (1 : ℕ) < 4 then
        (if j.1 = 0 then _ else if j.1 < 4 then _ else _) else _) = _
      simp only [one_ne_zero, hj0, hj4, (by omega : 1 < 4), ite_true, ite_false]; norm_num
    change diffMatrixLiteral 4 4 1 1 * Ve 1 + diffMatrixLiteral 4 4 1 2 * Ve 2 +
        diffMatrixLiteral 4 4 1 3 * Ve 3 = _
    rw [hA 1 (by decide) (by decide), hA 2 (by decide) (by decide), hA 3 (by decide) (by decide),
      Fin.val_one, Fin.val_two, show ((3 : Fin 5) : ℕ) = 3 by rfl, hcot11, hcot12, hcot13,
      hVe1, hVe2, hVe3]; field_simp; ring
  rw [hlhs, hrhs]; exact ne_of_lt ((div_neg_of_neg_of_pos (by linarith [Real.sqrt_pos.mpr two_pos])
    hpi_pos).trans (by positivity))

end Papers.arxiv_2508_09413
