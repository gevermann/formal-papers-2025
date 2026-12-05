module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_22038.TransitionAlgebra

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Dynamics.FixedPoints.Topology

/-!
# Equilibrium Dynamics and Red Queen Ceiling (`arxiv-2512.22038`)

Formalization of the reduced one-dimensional accuracy dynamics `r_{t+1} = Φ(r_t)` under optimal
filtering, including monotonicity and invariance of `Φ`, existence and uniqueness of the fixed
point `r_∞ ∈ (0, λ)` (the "Red Queen" ceiling), global monotone convergence of orbits, and
Section 4.2 benchmark witnesses for Wataru Nozawa, *Mean-Field Analysis and Optimal Control of a
Dynamic Rating and Matchmaking System* (`arXiv:2512.22038`,
`main_1225.tex`).

## Main declarations

* **Kinetic square map, derivative, and monotonicity**: `kineticSqMap`, `kineticSqMap_def`,
  `kineticSqMap_zero`, `kineticSqMap_one`, `invariantPhi_eq_mul_sqrt_kineticSqMap`,
  `kineticSqMap_pos`, `kineticSqMap_lt_one`, `kineticSqMap_le_one`, `hasDerivAt_kineticSqMap`,
  `hasDerivAt_kineticSqMap_of_lt`, `hasDerivAt_kineticSqMap_of_ne_zero`,
  `kineticSqMap_deriv_eq_one_sub`, `kineticSqMap_deriv_pos`, `paperProofGDerivLiteral`,
  `paperProofGDerivLiteral_def`, `paperProofGDerivLiteral_half_zero`,
  `continuousOn_kineticSqMap`, `continuousOn_kineticSqMap_Ico`, `strictMonoOn_kineticSqMap`,
  `strictMonoOn_kineticSqMap_Ico`, `continuousAt_invariantPhi`, `continuousOn_invariantPhi`,
  `continuousOn_invariantPhi_Ico`, `strictMonoOn_invariantPhi`, `strictMonoOn_invariantPhi_Ico`,
  `monotoneOn_invariantPhi`, `monotoneOn_invariantPhi_Ico`, `mapsTo_invariantPhi_Icc_Ioc`,
  `mapsTo_invariantPhi_Ico_Ioo`, `mapsTo_invariantPhi_Icc_lam_Ioo`,
  `mapsTo_invariantPhi_Icc_lam` (all in `Papers.arxiv_2512_22038.MeanFieldRating`).
* **Fixed-point quadratic and equilibrium accuracy**: `fixedPtQuad`, `fixedPtQuad_def`,
  `fixedPtQuad_zero`, `fixedPtQuad_one`, `fixedPtQuad_sq_lam`, `fixedPtQuad_zero_neg`,
  `fixedPtQuad_sq_lam_pos`, `fixedPtQuad_one_pos`, `sq_invariantPhi_sub_sq_eq`,
  `invariantPhi_eq_self_iff_fixedPtQuad`, `equilibriumAccuracySq`, `equilibriumAccuracySq_def`,
  `equilibriumAccuracy`, `equilibriumAccuracy_def`, `sq_equilibriumAccuracy`,
  `equilibriumAccuracySq_mem_Ioo`, `fixedPtQuad_equilibriumAccuracySq`,
  `equilibriumAccuracy_mem_Ioo`, `equilibriumAccuracy_mem_Icc`, `invariantPhi_equilibriumAccuracy`,
  `fixedPtQuad_lt_zero_iff_of_mem_Icc`, `fixedPtQuad_pos_iff_of_mem_Icc`,
  `fixedPtQuad_eq_zero_iff_of_mem_Icc`, `existsUnique_fixedPtQuad_Ioo`,
  `existsUnique_fixedPtQuad_Icc`, `eq_equilibriumAccuracy_of_invariantPhi_eq`,
  `existsUnique_fixedPt_invariantPhi_Ioo`, `existsUnique_fixedPt_invariantPhi`,
  `lt_invariantPhi_iff`, `invariantPhi_lt_iff`, `lt_invariantPhi_and_lt_equilibrium`,
  `equilibrium_lt_invariantPhi_and_lt`.
* **Global monotone convergence and benchmarks**: `iterate_invariantPhi_mem_Icc`,
  `iterate_invariantPhi_strictMono`, `iterate_invariantPhi_const`,
  `iterate_invariantPhi_strictAnti`, `tendsto_iterate_invariantPhi`,
  `tendsto_iterate_invariantPhi_Ico`, `equilibriumAccuracy_benchmark_99_1`,
  `equilibriumAccuracy_benchmark_99_2_lt`, `tendsto_iterate_invariantPhi_zero_benchmark`.

## Source correspondence

* `main_1225.tex`:
  * Section 3.2, Proposition `\ref{prop:equilibrium}` (lines 660–708):
    `mapsTo_invariantPhi_Icc_lam`, `mapsTo_invariantPhi_Icc_lam_Ioo`,
    `mapsTo_invariantPhi_Icc_Ioc`, `strictMonoOn_invariantPhi`, `fixedPtQuad`,
    `equilibriumAccuracy`, `invariantPhi_equilibriumAccuracy`,
    `existsUnique_fixedPt_invariantPhi_Ioo`, `existsUnique_fixedPt_invariantPhi`,
    `iterate_invariantPhi_strictMono`, `iterate_invariantPhi_const`,
    `iterate_invariantPhi_strictAnti`, `tendsto_iterate_invariantPhi`,
    `tendsto_iterate_invariantPhi_Ico`.
  * Section 3.2, Remark `\ref{rem:red_queen}` (lines 710–716): `equilibriumAccuracy_mem_Ioo`.
  * Section 4.2 (lines 941–958): `equilibriumAccuracy_benchmark_99_1`,
    `equilibriumAccuracy_benchmark_99_2_lt`, `tendsto_iterate_invariantPhi_zero_benchmark`.

## Formalization Notes

Proposition `\ref{prop:equilibrium}` itself holds as stated, and its proof in
`main_1225.tex` contains a sign discrepancy in the quotient-rule
derivative of `g(x)` at line 683: the paper writes
`1 - 2(1 - x)[\beta^2 + 3(1 - x)] / (\beta^2 + 2(1 - x))^2` instead of the true derivative
`1 - 2(1 - x)[\beta^2 + (1 - x)] / (\beta^2 + 2(1 - x))^2`. For small positive noise such as
`\beta = 1/2` at `x = 0`, the literal expression in line 683 evaluates to `-23 / 81 < 0`
(`paperProofGDerivLiteral_half_zero`), whereas the corrected derivative `kineticSqMap_deriv_pos` is
strictly positive for all `\beta \ne 0` or `x < 1`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2512_22038.MeanFieldRating

/-! ### Kinetic Square Map, Derivative, and Monotonicity of `Φ` -/

/-- Reduced kinetic map on squared correlation `g(x) = x + (1 - x)^2 / (β^2 + 2 (1 - x))`. -/
def kineticSqMap (β x : ℝ) : ℝ :=
  x + (1 - x) ^ 2 / (β ^ 2 + 2 * (1 - x))

/-- Definitional unfolding of `kineticSqMap`. -/
theorem kineticSqMap_def (β x : ℝ) :
    kineticSqMap β x = x + (1 - x) ^ 2 / (β ^ 2 + 2 * (1 - x)) := rfl

/-- Evaluation of `kineticSqMap` at `x = 0`. -/
@[simp, grind =]
theorem kineticSqMap_zero (β : ℝ) : kineticSqMap β 0 = 1 / (β ^ 2 + 2) := by
  rw [kineticSqMap_def]; ring

/-- Evaluation of `kineticSqMap` at `x = 1`. -/
@[simp, grind =]
theorem kineticSqMap_one (β : ℝ) : kineticSqMap β 1 = 1 := by
  rw [kineticSqMap_def]; norm_num

/-- Connection between `invariantPhi` and `kineticSqMap`: `Φ(r) = λ * √(g(r^2))`. -/
theorem invariantPhi_eq_mul_sqrt_kineticSqMap (lam β r : ℝ) :
    invariantPhi lam β r = lam * Real.sqrt (kineticSqMap β (r ^ 2)) := by
  rw [invariantPhi_def, kineticSqMap_def]

private lemma kineticSqMap_den_pos_of_lt (β : ℝ) {x : ℝ} (hx : x < 1) :
    0 < β ^ 2 + 2 * (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx; positivity

private lemma kineticSqMap_den_pos_of_ne_zero {β x : ℝ} (hβ : β ≠ 0) (hx : x ≤ 1) :
    0 < β ^ 2 + 2 * (1 - x) := by
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx
  have hβ2 : 0 < β ^ 2 := sq_pos_of_ne_zero hβ; positivity

/-- Strict positivity of `kineticSqMap β x` on `x ∈ [0, 1]`. -/
theorem kineticSqMap_pos {β x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 < kineticSqMap β x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · rw [kineticSqMap_zero]; positivity
  · rw [kineticSqMap_def]
    have hden : 0 ≤ β ^ 2 + 2 * (1 - x) := by nlinarith [sq_nonneg β]
    have hfrac : 0 ≤ (1 - x) ^ 2 / (β ^ 2 + 2 * (1 - x)) := div_nonneg (sq_nonneg _) hden
    linarith

/-- Strict upper bound `kineticSqMap β x < 1` for all `x < 1`. -/
theorem kineticSqMap_lt_one {β x : ℝ} (hx1 : x < 1) : kineticSqMap β x < 1 := by
  have hden : 0 < β ^ 2 + 2 * (1 - x) := kineticSqMap_den_pos_of_lt β hx1
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [kineticSqMap_def, ← sub_pos, sub_add_eq_sub_sub, sub_div' hden.ne']
  rw [show (1 - x) * (β ^ 2 + 2 * (1 - x)) - (1 - x) ^ 2 = (1 - x) * (β ^ 2 + (1 - x)) by ring]
  positivity

/-- Non-strict upper bound `kineticSqMap β x ≤ 1` for all `x ≤ 1`. -/
theorem kineticSqMap_le_one {β x : ℝ} (hx1 : x ≤ 1) : kineticSqMap β x ≤ 1 := by
  rcases eq_or_lt_of_le hx1 with rfl | hlt
  · rw [kineticSqMap_one]
  · exact (kineticSqMap_lt_one hlt).le

/-- Exact derivative of `kineticSqMap β` whenever `β^2 + 2 (1 - x) ≠ 0`. -/
theorem hasDerivAt_kineticSqMap (β : ℝ) {x : ℝ} (hden : β ^ 2 + 2 * (1 - x) ≠ 0) :
    HasDerivAt (kineticSqMap β)
      ((β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2) x := by
  have h1x : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1 : ℝ)
  have hsum := (hasDerivAt_id x).fun_add
    ((by simpa [Nat.cast_ofNat] using h1x.fun_pow 2 :
        HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) * (-1)) x).fun_div
      (by simpa using (h1x.const_mul (2 : ℝ)).const_add (β ^ 2) :
        HasDerivAt (fun y : ℝ ↦ β ^ 2 + 2 * (1 - y)) (2 * (-1)) x) hden)
  rw [show 1 + (2 * (1 - x) * (-1) * (β ^ 2 + 2 * (1 - x)) - (1 - x) ^ 2 * (2 * (-1))) /
      (β ^ 2 + 2 * (1 - x)) ^ 2 =
      (β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2 by
    field_simp [hden]; ring] at hsum
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ (kineticSqMap_def β y).symm)

/-- Derivative of `kineticSqMap β` at any `x < 1`. -/
theorem hasDerivAt_kineticSqMap_of_lt (β : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (kineticSqMap β)
      ((β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2) x :=
  hasDerivAt_kineticSqMap β (kineticSqMap_den_pos_of_lt β hx).ne'

/-- Derivative of `kineticSqMap β` at any `x ≤ 1` when `β ≠ 0`. -/
theorem hasDerivAt_kineticSqMap_of_ne_zero {β x : ℝ} (hβ : β ≠ 0) (hx : x ≤ 1) :
    HasDerivAt (kineticSqMap β)
      ((β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2) x :=
  hasDerivAt_kineticSqMap β (kineticSqMap_den_pos_of_ne_zero hβ hx).ne'

/-- Equivalence between the expanded derivative of `kineticSqMap` and the corrected quotient-rule
form `1 - 2 (1 - x) (β^2 + (1 - x)) / (β^2 + 2 (1 - x))^2`. -/
theorem kineticSqMap_deriv_eq_one_sub (β x : ℝ) (hden : β ^ 2 + 2 * (1 - x) ≠ 0) :
    (β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2 =
      1 - 2 * (1 - x) * (β ^ 2 + (1 - x)) / (β ^ 2 + 2 * (1 - x)) ^ 2 := by
  field_simp [hden]; ring

/-- Strict positivity of the derivative of `kineticSqMap` whenever `β ≠ 0` or `x < 1`. -/
theorem kineticSqMap_deriv_pos (β x : ℝ) (h : β ≠ 0 ∨ x < 1) (hden : β ^ 2 + 2 * (1 - x) ≠ 0) :
    0 < (β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) / (β ^ 2 + 2 * (1 - x)) ^ 2 := by
  have hnum_pos : 0 < β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2 := by
    rcases h with hβ | hx
    · have hβ4 : 0 < β ^ 4 := by positivity
      rw [show β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2 =
        β ^ 4 / 2 + (β ^ 2 + 2 * (1 - x)) ^ 2 / 2 by ring]; positivity
    · have h1x : 0 < 1 - x := sub_pos.mpr hx
      rw [show β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2 =
        (β ^ 2 + (1 - x)) ^ 2 + (1 - x) ^ 2 by ring]; positivity
  exact div_pos hnum_pos (sq_pos_of_ne_zero hden)

/-- Literal quotient-rule derivative expression with `β^2 + 3 (1 - x)` instead of
`β^2 + (1 - x)`, illustrating a sign error in the derivative numerator. -/
def paperProofGDerivLiteral (β x : ℝ) : ℝ :=
  1 - 2 * (1 - x) * (β ^ 2 + 3 * (1 - x)) / (β ^ 2 + 2 * (1 - x)) ^ 2

/-- Definitional unfolding of `paperProofGDerivLiteral`. -/
theorem paperProofGDerivLiteral_def (β x : ℝ) :
    paperProofGDerivLiteral β x =
      1 - 2 * (1 - x) * (β ^ 2 + 3 * (1 - x)) / (β ^ 2 + 2 * (1 - x)) ^ 2 := rfl

/-- Witness showing that `paperProofGDerivLiteral` can be strictly negative even when
`β^2 > 0` and `x ∈ [0, 1)`. -/
theorem paperProofGDerivLiteral_half_zero :
    (0 : ℝ) < (1 / 2 : ℝ) ^ 2 ∧ (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 ∧
      paperProofGDerivLiteral (1 / 2) 0 = -23 / 81 ∧ paperProofGDerivLiteral (1 / 2) 0 < 0 := by
  refine ⟨by norm_num, ⟨le_rfl, one_pos⟩, ?_, ?_⟩ <;> (rw [paperProofGDerivLiteral_def]; norm_num)

/-- Continuity of `kineticSqMap β` on `[0, 1]` for `β ≠ 0`. -/
theorem continuousOn_kineticSqMap {β : ℝ} (hβ : β ≠ 0) :
    ContinuousOn (kineticSqMap β) (Icc 0 1) :=
  fun _ hx ↦ (hasDerivAt_kineticSqMap_of_ne_zero hβ hx.2).continuousAt.continuousWithinAt

/-- Continuity of `kineticSqMap β` on `[0, 1)` for all `β : ℝ`. -/
theorem continuousOn_kineticSqMap_Ico (β : ℝ) :
    ContinuousOn (kineticSqMap β) (Ico 0 1) :=
  fun _ hx ↦ (hasDerivAt_kineticSqMap_of_lt β hx.2).continuousAt.continuousWithinAt

/-- Strict monotonicity of `kineticSqMap β` on `[0, 1]` for `β ≠ 0`. -/
theorem strictMonoOn_kineticSqMap {β : ℝ} (hβ : β ≠ 0) :
    StrictMonoOn (kineticSqMap β) (Icc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
    (f' := fun x ↦ (β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) /
      (β ^ 2 + 2 * (1 - x)) ^ 2) (continuousOn_kineticSqMap hβ) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_kineticSqMap_of_lt β hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact kineticSqMap_deriv_pos β x (Or.inl hβ) (kineticSqMap_den_pos_of_lt β hx.2).ne'

/-- Strict monotonicity of `kineticSqMap β` on `[0, 1)` for all `β : ℝ`. -/
theorem strictMonoOn_kineticSqMap_Ico (β : ℝ) :
    StrictMonoOn (kineticSqMap β) (Ico 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 1)
    (f' := fun x ↦ (β ^ 4 + 2 * β ^ 2 * (1 - x) + 2 * (1 - x) ^ 2) /
      (β ^ 2 + 2 * (1 - x)) ^ 2) (continuousOn_kineticSqMap_Ico β) ?_ ?_
  · intro x hx
    rw [interior_Ico] at hx
    exact (hasDerivAt_kineticSqMap_of_lt β hx.2).hasDerivWithinAt
  · intro x hx
    rw [interior_Ico] at hx
    exact kineticSqMap_deriv_pos β x (Or.inr hx.2) (kineticSqMap_den_pos_of_lt β hx.2).ne'

/-- Continuity of `invariantPhi lam β` at any `r` where `β^2 + 2 (1 - r^2) ≠ 0`. -/
theorem continuousAt_invariantPhi (lam : ℝ) {β r : ℝ} (hden : β ^ 2 + 2 * (1 - r ^ 2) ≠ 0) :
    ContinuousAt (invariantPhi lam β) r := by
  have hden_c : ContinuousAt (fun t : ℝ ↦ β ^ 2 + 2 * (1 - t ^ 2)) r :=
    (continuous_const.add
      (continuous_const.mul (continuous_const.sub (continuous_pow 2)))).continuousAt
  have hnum_c : ContinuousAt (fun t : ℝ ↦ (1 - t ^ 2) ^ 2) r :=
    ((continuous_const.sub (continuous_pow 2)).pow 2).continuousAt
  have hrad : ContinuousAt (fun t : ℝ ↦ t ^ 2 + (1 - t ^ 2) ^ 2 / (β ^ 2 + 2 * (1 - t ^ 2))) r :=
    (continuous_pow 2).continuousAt.add (hnum_c.div hden_c hden)
  have hphi := (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ lam) r).mul
    (Real.continuous_sqrt.continuousAt.comp hrad)
  exact hphi.congr (Eventually.of_forall fun t ↦ (invariantPhi_def lam β t).symm)

/-- Continuity of `invariantPhi lam β` on `[0, 1]` when `β ≠ 0`. -/
theorem continuousOn_invariantPhi (lam : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    ContinuousOn (invariantPhi lam β) (Icc 0 1) := fun r hr ↦
  (continuousAt_invariantPhi lam
    (kineticSqMap_den_pos_of_ne_zero hβ (by nlinarith [hr.1, hr.2])).ne').continuousWithinAt

/-- Continuity of `invariantPhi lam β` on `[0, 1)` for all `lam, β : ℝ`. -/
theorem continuousOn_invariantPhi_Ico (lam β : ℝ) :
    ContinuousOn (invariantPhi lam β) (Ico 0 1) := fun r hr ↦
  (continuousAt_invariantPhi lam
    (kineticSqMap_den_pos_of_lt β (by nlinarith [hr.1, hr.2])).ne').continuousWithinAt

/-- Strict monotonicity of `invariantPhi lam β` on `[0, 1]` for `0 < lam` and `β ≠ 0`. -/
theorem strictMonoOn_invariantPhi {lam β : ℝ} (hlam : 0 < lam) (hβ : β ≠ 0) :
    StrictMonoOn (invariantPhi lam β) (Icc 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [invariantPhi_eq_mul_sqrt_kineticSqMap, invariantPhi_eq_mul_sqrt_kineticSqMap]
  have hsq₁ : r₁ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r₁, by nlinarith [hr₁.1, hr₁.2]⟩
  have hsq₂ : r₂ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r₂, by nlinarith [hr₂.1, hr₂.2]⟩
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (kineticSqMap_pos hsq₁.1 hsq₁.2).le
    (strictMonoOn_kineticSqMap hβ hsq₁ hsq₂ (by nlinarith [hr₁.1, hr₂.1]))) hlam

/-- Strict monotonicity of `invariantPhi lam β` on `[0, 1)` for `0 < lam` and all `β : ℝ`. -/
theorem strictMonoOn_invariantPhi_Ico {lam : ℝ} (hlam : 0 < lam) (β : ℝ) :
    StrictMonoOn (invariantPhi lam β) (Ico 0 1) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [invariantPhi_eq_mul_sqrt_kineticSqMap, invariantPhi_eq_mul_sqrt_kineticSqMap]
  have hsq₁ : r₁ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg r₁, by nlinarith [hr₁.1, hr₁.2]⟩
  have hsq₂ : r₂ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg r₂, by nlinarith [hr₂.1, hr₂.2]⟩
  exact mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (kineticSqMap_pos hsq₁.1 hsq₁.2.le).le
    (strictMonoOn_kineticSqMap_Ico β hsq₁ hsq₂ (by nlinarith [hr₁.1, hr₂.1]))) hlam

/-- Nondecreasing monotonicity of `invariantPhi lam β` on `[0, 1]` for `0 ≤ lam` and `β ≠ 0`. -/
theorem monotoneOn_invariantPhi {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : β ≠ 0) :
    MonotoneOn (invariantPhi lam β) (Icc 0 1) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · intro _ _ _ _ _; simp
  · exact (strictMonoOn_invariantPhi hpos hβ).monotoneOn

/-- Nondecreasing monotonicity of `invariantPhi lam β` on `[0, 1)` for `0 ≤ lam` and all `β`. -/
theorem monotoneOn_invariantPhi_Ico {lam : ℝ} (hlam : 0 ≤ lam) (β : ℝ) :
    MonotoneOn (invariantPhi lam β) (Ico 0 1) := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · intro _ _ _ _ _; simp
  · exact (strictMonoOn_invariantPhi_Ico hpos β).monotoneOn

/-- Invariance of `[0, 1]` into `(0, λ]` under `invariantPhi lam β` for `λ ∈ (0, 1)`. -/
theorem mapsTo_invariantPhi_Icc_Ioc {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    MapsTo (invariantPhi lam β) (Icc 0 1) (Ioc 0 lam) := fun r hr ↦
  let h := abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  ⟨invariantPhi_pos hlam.1 β h, invariantPhi_le_lam hlam.1.le β h⟩

/-- Invariance of `[0, 1)` into `(0, λ)` under `invariantPhi lam β` for `λ ∈ (0, 1)`. -/
theorem mapsTo_invariantPhi_Ico_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    MapsTo (invariantPhi lam β) (Ico 0 1) (Ioo 0 lam) := fun r hr ↦
  ⟨invariantPhi_pos hlam.1 β (abs_le.mpr ⟨by linarith [hr.1], hr.2.le⟩),
    invariantPhi_lt_lam hlam.1 β ⟨by linarith [hr.1], hr.2⟩⟩

/-- Strict invariance of `[0, λ]` into `(0, λ)` under `invariantPhi lam β` for `λ ∈ (0, 1)`. -/
theorem mapsTo_invariantPhi_Icc_lam_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    MapsTo (invariantPhi lam β) (Icc 0 lam) (Ioo 0 lam) :=
  (mapsTo_invariantPhi_Ico_Ioo hlam β).mono_left fun _ hx ↦ ⟨hx.1, hx.2.trans_lt hlam.2⟩

/-- Self-invariance of `[0, λ]` under `invariantPhi lam β` for `λ ∈ (0, 1)`. -/
theorem mapsTo_invariantPhi_Icc_lam {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    MapsTo (invariantPhi lam β) (Icc 0 lam) (Icc 0 lam) :=
  (mapsTo_invariantPhi_Icc_lam_Ioo hlam β).mono_right Ioo_subset_Icc_self

/-! ### Fixed-Point Quadratic and Equilibrium Accuracy -/

/-- Fixed-point quadratic `H(x) = x (1 - λ^2) (β^2 + 2 - 2 x) - λ^2 (1 - x)^2`. -/
def fixedPtQuad (lam β x : ℝ) : ℝ :=
  x * (1 - lam ^ 2) * (β ^ 2 + 2 - 2 * x) - lam ^ 2 * (1 - x) ^ 2

/-- Definitional unfolding of `fixedPtQuad`. -/
theorem fixedPtQuad_def (lam β x : ℝ) :
    fixedPtQuad lam β x = x * (1 - lam ^ 2) * (β ^ 2 + 2 - 2 * x) - lam ^ 2 * (1 - x) ^ 2 := rfl

/-- Evaluation `H(0) = -λ^2`. -/
@[simp, grind =]
theorem fixedPtQuad_zero (lam β : ℝ) : fixedPtQuad lam β 0 = -lam ^ 2 := by
  rw [fixedPtQuad_def]; ring

/-- Evaluation `H(1) = (1 - λ^2) β^2`. -/
@[simp, grind =]
theorem fixedPtQuad_one (lam β : ℝ) : fixedPtQuad lam β 1 = (1 - lam ^ 2) * β ^ 2 := by
  rw [fixedPtQuad_def]; ring

/-- Factored evaluation `H(λ^2) = λ^2 (1 - λ^2) (β^2 + 1 - λ^2)`. -/
theorem fixedPtQuad_sq_lam (lam β : ℝ) :
    fixedPtQuad lam β (lam ^ 2) = lam ^ 2 * (1 - lam ^ 2) * (β ^ 2 + 1 - lam ^ 2) := by
  rw [fixedPtQuad_def]; ring

/-- Strict negativity `H(0) < 0` when `λ ∈ (0, 1)`. -/
theorem fixedPtQuad_zero_neg {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    fixedPtQuad lam β 0 < 0 := by
  rw [fixedPtQuad_zero]; have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam.1; linarith

/-- Strict positivity `0 < H(λ^2)` when `λ ∈ (0, 1)`. -/
theorem fixedPtQuad_sq_lam_pos {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    0 < fixedPtQuad lam β (lam ^ 2) := by
  rw [fixedPtQuad_sq_lam]
  have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam.1
  have h1 : 0 < 1 - lam ^ 2 := sub_pos.mpr (by nlinarith [hlam.1, hlam.2])
  have h2 : 0 < β ^ 2 + 1 - lam ^ 2 := by nlinarith [sq_nonneg β, hlam.1, hlam.2]
  positivity

/-- Strict positivity `0 < H(1)` when `λ ∈ (0, 1)` and `β ≠ 0`. -/
theorem fixedPtQuad_one_pos {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    0 < fixedPtQuad lam β 1 := by
  rw [fixedPtQuad_one]; exact mul_pos (by nlinarith [hlam.1, hlam.2]) (sq_pos_of_ne_zero hβ)

/-- Exact algebraic sign relation `(Φ(r))^2 - r^2 = -H(r^2) / (β^2 + 2 (1 - r^2))`. -/
theorem sq_invariantPhi_sub_sq_eq (lam : ℝ) {β r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hden : β ^ 2 + 2 * (1 - r ^ 2) ≠ 0) :
    invariantPhi lam β r ^ 2 - r ^ 2 = -fixedPtQuad lam β (r ^ 2) / (β ^ 2 + 2 * (1 - r ^ 2)) := by
  have hg_nonneg : 0 ≤ kineticSqMap β (r ^ 2) :=
    (kineticSqMap_pos (sq_nonneg r) (by nlinarith [hr.1, hr.2])).le
  rw [invariantPhi_eq_mul_sqrt_kineticSqMap, mul_pow, Real.sq_sqrt hg_nonneg, kineticSqMap_def,
    fixedPtQuad_def, eq_div_iff hden, sub_mul, mul_assoc (lam ^ 2), add_mul,
    div_mul_cancel₀ _ hden]
  ring

/-- Equivalence `Φ(r) = r ↔ H(r^2) = 0` for `r ∈ [0, 1]`, `λ ∈ (0, 1)`, and `β ≠ 0`. -/
theorem invariantPhi_eq_self_iff_fixedPtQuad {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hr : r ∈ Icc (0 : ℝ) 1) :
    invariantPhi lam β r = r ↔ fixedPtQuad lam β (r ^ 2) = 0 := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hden := (kineticSqMap_den_pos_of_ne_zero hβ hr2).ne'
  have hphi_nonneg : 0 ≤ invariantPhi lam β r := invariantPhi_nonneg hlam.1.le β r
  have hsq : invariantPhi lam β r = r ↔ invariantPhi lam β r ^ 2 = r ^ 2 :=
    ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [hr.1]⟩
  rw [hsq, ← sub_eq_zero, sq_invariantPhi_sub_sq_eq lam hr hden, div_eq_zero_iff, neg_eq_zero]
  simp [hden]

/-- Closed-form squared equilibrium accuracy `x_∞ ∈ (0, λ^2)` solving `fixedPtQuad lam β x = 0`. -/
def equilibriumAccuracySq (lam β : ℝ) : ℝ :=
  let b := (1 - lam ^ 2) * (β ^ 2 + 2) + 2 * lam ^ 2
  (b - Real.sqrt (b ^ 2 - 4 * (2 - lam ^ 2) * lam ^ 2)) / (2 * (2 - lam ^ 2))

/-- Definitional unfolding of `equilibriumAccuracySq`. -/
theorem equilibriumAccuracySq_def (lam β : ℝ) :
    equilibriumAccuracySq lam β =
      let b := (1 - lam ^ 2) * (β ^ 2 + 2) + 2 * lam ^ 2
      (b - Real.sqrt (b ^ 2 - 4 * (2 - lam ^ 2) * lam ^ 2)) / (2 * (2 - lam ^ 2)) := rfl

/-- Closed-form unique fixed point `r_∞ = √x_∞` of the optimal kinetic map `Φ`. -/
def equilibriumAccuracy (lam β : ℝ) : ℝ :=
  Real.sqrt (equilibriumAccuracySq lam β)

/-- Definitional unfolding of `equilibriumAccuracy`. -/
theorem equilibriumAccuracy_def (lam β : ℝ) :
    equilibriumAccuracy lam β = Real.sqrt (equilibriumAccuracySq lam β) := rfl

private lemma equilibriumAccuracySq_bounds_aux {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    0 < equilibriumAccuracySq lam β ∧ equilibriumAccuracySq lam β < lam ^ 2 ∧
      fixedPtQuad lam β (equilibriumAccuracySq lam β) = 0 := by
  set b : ℝ := (1 - lam ^ 2) * (β ^ 2 + 2) + 2 * lam ^ 2
  set a₂ : ℝ := 2 - lam ^ 2
  set disc : ℝ := b ^ 2 - 4 * a₂ * lam ^ 2
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam.1
  have hlam2_lt : lam ^ 2 < 1 := by nlinarith [hlam.1, hlam.2]
  have ha₂_pos : 0 < a₂ := by dsimp [a₂]; linarith
  have hb_pos : 0 < b := by dsimp [b]; nlinarith [sq_nonneg β]
  have hgap_pos : 0 < b - 2 * a₂ * lam ^ 2 := by
    rw [show b - 2 * a₂ * lam ^ 2 = (1 - lam ^ 2) * β ^ 2 + 2 * (1 - lam ^ 2) ^ 2 by
      dsimp [b, a₂]; ring]
    have h1 : 0 < 1 - lam ^ 2 := sub_pos.mpr hlam2_lt
    have h2 : 0 ≤ (1 - lam ^ 2) * β ^ 2 := by positivity
    positivity
  have hdisc_gt : (b - 2 * a₂ * lam ^ 2) ^ 2 < disc := by
    rw [show disc = (b - 2 * a₂ * lam ^ 2) ^ 2 + 4 * a₂ * fixedPtQuad lam β (lam ^ 2) by
      dsimp [disc, b, a₂]; rw [fixedPtQuad_sq_lam]; ring]
    nlinarith [fixedPtQuad_sq_lam_pos hlam β]
  have hdisc_pos : 0 < disc := lt_trans (sq_pos_of_pos hgap_pos) hdisc_gt
  have hsqrt_gt : b - 2 * a₂ * lam ^ 2 < Real.sqrt disc := (Real.lt_sqrt hgap_pos.le).mpr hdisc_gt
  have hsqrt_lt_b : Real.sqrt disc < b := (Real.sqrt_lt' hb_pos).mpr (by dsimp [disc]; nlinarith)
  have hx_eq : equilibriumAccuracySq lam β = (b - Real.sqrt disc) / (2 * a₂) :=
    equilibriumAccuracySq_def lam β
  refine ⟨by rw [hx_eq]; exact div_pos (sub_pos.mpr hsqrt_lt_b) (by positivity),
    by rw [hx_eq, div_lt_iff₀ (by positivity)]; linarith, ?_⟩
  have h4 : 4 * a₂ * fixedPtQuad lam β (equilibriumAccuracySq lam β) = 0 := by
    rw [show 4 * a₂ * fixedPtQuad lam β (equilibriumAccuracySq lam β) =
      disc - (2 * a₂ * equilibriumAccuracySq lam β - b) ^ 2 by
        dsimp [disc, b, a₂]; rw [fixedPtQuad_def]; ring, hx_eq,
      show 2 * a₂ * ((b - Real.sqrt disc) / (2 * a₂)) - b = -Real.sqrt disc by
        field_simp [ha₂_pos.ne']; ring, neg_sq, Real.sq_sqrt hdisc_pos.le, sub_self]
  exact (mul_eq_zero.mp h4).resolve_left (by positivity)

/-- Containment `x_∞ ∈ (0, λ^2)` for `λ ∈ (0, 1)`. -/
theorem equilibriumAccuracySq_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    equilibriumAccuracySq lam β ∈ Ioo 0 (lam ^ 2) :=
  ⟨(equilibriumAccuracySq_bounds_aux hlam β).1, (equilibriumAccuracySq_bounds_aux hlam β).2.1⟩

/-- `equilibriumAccuracySq lam β` solves `fixedPtQuad lam β x = 0` for `λ ∈ (0, 1)`. -/
theorem fixedPtQuad_equilibriumAccuracySq {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    fixedPtQuad lam β (equilibriumAccuracySq lam β) = 0 :=
  (equilibriumAccuracySq_bounds_aux hlam β).2.2

/-- Squaring `equilibriumAccuracy lam β` recovers `equilibriumAccuracySq lam β` for `λ ∈ (0, 1)`. -/
theorem sq_equilibriumAccuracy {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    equilibriumAccuracy lam β ^ 2 = equilibriumAccuracySq lam β := by
  rw [equilibriumAccuracy_def]
  exact Real.sq_sqrt (equilibriumAccuracySq_mem_Ioo hlam β).1.le

/-- Red Queen ceiling: `0 < equilibriumAccuracy lam β < λ` whenever `λ ∈ (0, 1)`. -/
theorem equilibriumAccuracy_mem_Ioo {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    equilibriumAccuracy lam β ∈ Ioo 0 lam := by
  have hx := equilibriumAccuracySq_mem_Ioo hlam β
  rw [equilibriumAccuracy_def]
  exact ⟨Real.sqrt_pos.mpr hx.1, (Real.sqrt_lt' hlam.1).mpr hx.2⟩

/-- Containment `equilibriumAccuracy lam β ∈ [0, 1]` whenever `λ ∈ (0, 1)`. -/
theorem equilibriumAccuracy_mem_Icc {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    equilibriumAccuracy lam β ∈ Icc (0 : ℝ) 1 :=
  have h := equilibriumAccuracy_mem_Ioo hlam β; ⟨h.1.le, h.2.le.trans hlam.2.le⟩

/-- Fixed-point property `Φ(r_∞) = r_∞` for `λ ∈ (0, 1)` and `β ≠ 0`. -/
theorem invariantPhi_equilibriumAccuracy {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    invariantPhi lam β (equilibriumAccuracy lam β) = equilibriumAccuracy lam β := by
  refine (invariantPhi_eq_self_iff_fixedPtQuad hlam hβ (equilibriumAccuracy_mem_Icc hlam β)).mpr ?_
  rw [sq_equilibriumAccuracy hlam β]
  exact fixedPtQuad_equilibriumAccuracySq hlam β

private lemma fixedPtQuad_strictConcave_id (lam β x₁ x₂ t : ℝ) :
    fixedPtQuad lam β ((1 - t) * x₁ + t * x₂) -
        ((1 - t) * fixedPtQuad lam β x₁ + t * fixedPtQuad lam β x₂) =
      (2 - lam ^ 2) * t * (1 - t) * (x₂ - x₁) ^ 2 := by
  rw [fixedPtQuad_def, fixedPtQuad_def, fixedPtQuad_def]; ring

private lemma fixedPtQuad_neg_of_lt {lam β x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hx_lt : x < equilibriumAccuracySq lam β) : fixedPtQuad lam β x < 0 := by
  set xInf := equilibriumAccuracySq lam β
  have hxInf_lt1 : xInf < 1 :=
    (equilibriumAccuracySq_mem_Ioo hlam β).2.trans (by nlinarith [hlam.1, hlam.2])
  have h1x : 0 < 1 - x := by linarith
  set t : ℝ := (xInf - x) / (1 - x)
  have ht0 : 0 < t := div_pos (sub_pos.mpr hx_lt) h1x
  have ht1 : t < 1 := (div_lt_one h1x).mpr (by linarith)
  have hconc := fixedPtQuad_strictConcave_id lam β x 1 t
  rw [show (1 - t) * x + t * 1 = xInf by dsimp [t]; field_simp [h1x.ne']; ring,
    fixedPtQuad_equilibriumAccuracySq hlam β, zero_sub] at hconc
  have hdiff : 0 < (2 - lam ^ 2) * t * (1 - t) * (1 - x) ^ 2 := by
    have ha₂ : 0 < 2 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    positivity
  have htH1 : 0 < t * fixedPtQuad lam β 1 := mul_pos ht0 (fixedPtQuad_one_pos hlam hβ)
  nlinarith

private lemma fixedPtQuad_pos_of_gt_of_le_one {lam β x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hx_gt : equilibriumAccuracySq lam β < x) (hx1 : x ≤ 1) :
    0 < fixedPtQuad lam β x := by
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
  · exact fixedPtQuad_one_pos hlam hβ
  · set xInf := equilibriumAccuracySq lam β
    have hden : 0 < 1 - xInf := by
      have hxInf := equilibriumAccuracySq_mem_Ioo hlam β; nlinarith [hxInf.2, hlam.1, hlam.2]
    set t : ℝ := (x - xInf) / (1 - xInf)
    have ht0 : 0 < t := div_pos (sub_pos.mpr hx_gt) hden
    have ht1 : t < 1 := (div_lt_one hden).mpr (by linarith)
    have hconc := fixedPtQuad_strictConcave_id lam β xInf 1 t
    rw [show (1 - t) * xInf + t * 1 = x by dsimp [t]; field_simp [hden.ne']; ring,
      fixedPtQuad_equilibriumAccuracySq hlam β, mul_zero, zero_add] at hconc
    have hdiff : 0 < (2 - lam ^ 2) * t * (1 - t) * (1 - xInf) ^ 2 := by
      have ha₂ : 0 < 2 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      positivity
    have htH1 : 0 < t * fixedPtQuad lam β 1 := mul_pos ht0 (fixedPtQuad_one_pos hlam hβ)
    linarith

/-- Sign characterization on `[0, 1]`: `H(x) < 0 ↔ x < x_∞`. -/
theorem fixedPtQuad_lt_zero_iff_of_mem_Icc {lam β x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    fixedPtQuad lam β x < 0 ↔ x < equilibriumAccuracySq lam β := by
  refine ⟨fun hneg ↦ ?_, fixedPtQuad_neg_of_lt hlam hβ⟩
  rcases lt_trichotomy x (equilibriumAccuracySq lam β) with hlt | heq | hgt
  · exact hlt
  · rw [heq, fixedPtQuad_equilibriumAccuracySq hlam β] at hneg; exact absurd hneg (lt_irrefl 0)
  · exact absurd (fixedPtQuad_pos_of_gt_of_le_one hlam hβ hgt hx.2) (not_lt.mpr hneg.le)

/-- Sign characterization on `[0, 1]`: `0 < H(x) ↔ x_∞ < x`. -/
theorem fixedPtQuad_pos_iff_of_mem_Icc {lam β x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < fixedPtQuad lam β x ↔ equilibriumAccuracySq lam β < x := by
  refine ⟨fun hpos ↦ ?_, fun hgt ↦ fixedPtQuad_pos_of_gt_of_le_one hlam hβ hgt hx.2⟩
  rcases lt_trichotomy x (equilibriumAccuracySq lam β) with hlt | heq | hgt
  · exact absurd (fixedPtQuad_neg_of_lt hlam hβ hlt) (not_lt.mpr hpos.le)
  · rw [heq, fixedPtQuad_equilibriumAccuracySq hlam β] at hpos; exact absurd hpos (lt_irrefl 0)
  · exact hgt

/-- Root characterization on `[0, 1]`: `H(x) = 0 ↔ x = x_∞`. -/
theorem fixedPtQuad_eq_zero_iff_of_mem_Icc {lam β x : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hx : x ∈ Icc (0 : ℝ) 1) :
    fixedPtQuad lam β x = 0 ↔ x = equilibriumAccuracySq lam β := by
  refine ⟨fun hzero ↦ ?_, fun heq ↦ heq ▸ fixedPtQuad_equilibriumAccuracySq hlam β⟩
  rcases lt_trichotomy x (equilibriumAccuracySq lam β) with hlt | heq | hgt
  · exact absurd hzero (fixedPtQuad_neg_of_lt hlam hβ hlt).ne
  · exact heq
  · exact absurd hzero (fixedPtQuad_pos_of_gt_of_le_one hlam hβ hgt hx.2).ne'

/-- Existence and uniqueness of a root of `fixedPtQuad lam β` in `(0, λ^2)`. -/
theorem existsUnique_fixedPtQuad_Ioo {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    ∃! x ∈ Ioo 0 (lam ^ 2), fixedPtQuad lam β x = 0 :=
  ⟨equilibriumAccuracySq lam β,
    ⟨equilibriumAccuracySq_mem_Ioo hlam β, fixedPtQuad_equilibriumAccuracySq hlam β⟩,
    fun _ ⟨hx, hz⟩ ↦ (fixedPtQuad_eq_zero_iff_of_mem_Icc hlam hβ
      ⟨hx.1.le, hx.2.le.trans (by nlinarith [hlam.1, hlam.2])⟩).mp hz⟩

/-- Existence and uniqueness of a root of `fixedPtQuad lam β` in `[0, 1]`. -/
theorem existsUnique_fixedPtQuad_Icc {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    ∃! x ∈ Icc (0 : ℝ) 1, fixedPtQuad lam β x = 0 :=
  have hx := equilibriumAccuracySq_mem_Ioo hlam β
  ⟨equilibriumAccuracySq lam β, ⟨⟨hx.1.le, hx.2.le.trans (by nlinarith [hlam.1, hlam.2])⟩,
      fixedPtQuad_equilibriumAccuracySq hlam β⟩,
    fun _ ⟨hx', hz⟩ ↦ (fixedPtQuad_eq_zero_iff_of_mem_Icc hlam hβ hx').mp hz⟩

/-- Any fixed point `r ∈ [0, 1]` of `invariantPhi lam β` equals `equilibriumAccuracy lam β`. -/
theorem eq_equilibriumAccuracy_of_invariantPhi_eq {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hr : r ∈ Icc (0 : ℝ) 1) (hfix : invariantPhi lam β r = r) :
    r = equilibriumAccuracy lam β := by
  have hr2 : r ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
  have hsq_eq := (fixedPtQuad_eq_zero_iff_of_mem_Icc hlam hβ hr2).mp
    ((invariantPhi_eq_self_iff_fixedPtQuad hlam hβ hr).mp hfix)
  rw [← sq_equilibriumAccuracy hlam β] at hsq_eq
  nlinarith [hr.1, (equilibriumAccuracy_mem_Ioo hlam β).1]

/-- Existence and uniqueness of the fixed point of `invariantPhi lam β` in `(0, λ)`. -/
theorem existsUnique_fixedPt_invariantPhi_Ioo {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) :
    ∃! r ∈ Ioo 0 lam, invariantPhi lam β r = r :=
  ⟨equilibriumAccuracy lam β,
    ⟨equilibriumAccuracy_mem_Ioo hlam β, invariantPhi_equilibriumAccuracy hlam hβ⟩,
    fun _ ⟨hr, hf⟩ ↦ eq_equilibriumAccuracy_of_invariantPhi_eq hlam hβ
      ⟨hr.1.le, hr.2.le.trans hlam.2.le⟩ hf⟩

/-- Existence and uniqueness of the fixed point of `invariantPhi lam β` on `[0, 1]`. -/
theorem existsUnique_fixedPt_invariantPhi {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) :
    ∃! r ∈ Icc (0 : ℝ) 1, invariantPhi lam β r = r :=
  ⟨equilibriumAccuracy lam β,
    ⟨equilibriumAccuracy_mem_Icc hlam β, invariantPhi_equilibriumAccuracy hlam hβ⟩,
    fun _ ⟨hr, hf⟩ ↦ eq_equilibriumAccuracy_of_invariantPhi_eq hlam hβ hr hf⟩

/-- Characterization of upward step `r < Φ(r)` on `[0, 1]` as `r < r_∞`. -/
theorem lt_invariantPhi_iff {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    r < invariantPhi lam β r ↔ r < equilibriumAccuracy lam β := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hden := kineticSqMap_den_pos_of_ne_zero hβ hr2
  have hphi := invariantPhi_pos hlam.1 β (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)
  have hrInf := (equilibriumAccuracy_mem_Ioo hlam β).1.le
  have h1 : r < invariantPhi lam β r ↔ r ^ 2 < invariantPhi lam β r ^ 2 :=
    ⟨fun h ↦ by nlinarith [hr.1], fun h ↦ by nlinarith [hr.1, hphi]⟩
  have h2 : r ^ 2 < invariantPhi lam β r ^ 2 ↔ fixedPtQuad lam β (r ^ 2) < 0 := by
    rw [← sub_pos, sq_invariantPhi_sub_sq_eq lam hr hden.ne', lt_div_iff₀ hden, zero_mul, neg_pos]
  have h3 : r ^ 2 < equilibriumAccuracySq lam β ↔ r < equilibriumAccuracy lam β := by
    rw [← sq_equilibriumAccuracy hlam β]
    exact ⟨fun h ↦ by nlinarith [hr.1, hrInf], fun h ↦ by nlinarith [hr.1, hrInf]⟩
  exact h1.trans (h2.trans
    ((fixedPtQuad_lt_zero_iff_of_mem_Icc hlam hβ ⟨sq_nonneg r, hr2⟩).trans h3))

/-- Characterization of downward step `Φ(r) < r` on `[0, 1]` as `r_∞ < r`. -/
theorem invariantPhi_lt_iff {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    invariantPhi lam β r < r ↔ equilibriumAccuracy lam β < r := by
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [hr.1, hr.2]
  have hden := kineticSqMap_den_pos_of_ne_zero hβ hr2
  have hphi := invariantPhi_pos hlam.1 β (abs_le.mpr ⟨by linarith [hr.1], hr.2⟩)
  have hrInf := (equilibriumAccuracy_mem_Ioo hlam β).1.le
  have h1 : invariantPhi lam β r < r ↔ invariantPhi lam β r ^ 2 < r ^ 2 :=
    ⟨fun h ↦ by nlinarith [hphi], fun h ↦ by nlinarith [hr.1, hphi]⟩
  have h2 : invariantPhi lam β r ^ 2 < r ^ 2 ↔ 0 < fixedPtQuad lam β (r ^ 2) := by
    rw [← sub_neg, sq_invariantPhi_sub_sq_eq lam hr hden.ne', div_lt_iff₀ hden, zero_mul,
      neg_lt_zero]
  have h3 : equilibriumAccuracySq lam β < r ^ 2 ↔ equilibriumAccuracy lam β < r := by
    rw [← sq_equilibriumAccuracy hlam β]
    exact ⟨fun h ↦ by nlinarith [hr.1, hrInf], fun h ↦ by nlinarith [hr.1, hrInf]⟩
  exact h1.trans (h2.trans
    ((fixedPtQuad_pos_iff_of_mem_Icc hlam hβ ⟨sq_nonneg r, hr2⟩).trans h3))

/-- Below equilibrium (`r < r_∞`), one step strictly increases accuracy while staying below
`r_∞`. -/
theorem lt_invariantPhi_and_lt_equilibrium {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hr : r ∈ Icc (0 : ℝ) 1) (hlt : r < equilibriumAccuracy lam β) :
    r < invariantPhi lam β r ∧ invariantPhi lam β r < equilibriumAccuracy lam β :=
  ⟨(lt_invariantPhi_iff hlam hβ hr).mpr hlt, by
    rw [← invariantPhi_equilibriumAccuracy hlam hβ]
    exact strictMonoOn_invariantPhi hlam.1 hβ hr (equilibriumAccuracy_mem_Icc hlam β) hlt⟩

/-- Above equilibrium (`r_∞ < r`), one step strictly decreases accuracy while staying above
`r_∞`. -/
theorem equilibrium_lt_invariantPhi_and_lt {lam β r : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1)
    (hβ : β ≠ 0) (hr : r ∈ Icc (0 : ℝ) 1) (hlt : equilibriumAccuracy lam β < r) :
    equilibriumAccuracy lam β < invariantPhi lam β r ∧ invariantPhi lam β r < r :=
  ⟨by conv_lhs => rw [← invariantPhi_equilibriumAccuracy hlam hβ]
      exact strictMonoOn_invariantPhi hlam.1 hβ (equilibriumAccuracy_mem_Icc hlam β) hr hlt,
    (invariantPhi_lt_iff hlam hβ hr).mpr hlt⟩

/-! ### Global Monotone Convergence and Benchmarks -/

/-- Forward invariance of `[0, 1]` along orbits of `invariantPhi lam β` for `λ ∈ (0, 1)`. -/
theorem iterate_invariantPhi_mem_Icc {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (β : ℝ) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (t : ℕ) : (invariantPhi lam β)^[t] r₀ ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => exact hr₀
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    have hmem := mapsTo_invariantPhi_Icc_Ioc hlam β hk
    exact ⟨hmem.1.le, hmem.2.trans hlam.2.le⟩

private lemma eq_equilibriumAccuracy_of_tendsto_iterate {lam β r₀ L : ℝ}
    (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) (hL_mem : L ∈ Icc (0 : ℝ) 1)
    (htend : Tendsto (fun t ↦ (invariantPhi lam β)^[t] r₀) atTop (𝓝 L)) :
    L = equilibriumAccuracy lam β := by
  have hL2 : L ^ 2 ≤ 1 := by nlinarith [hL_mem.1, hL_mem.2]
  exact eq_equilibriumAccuracy_of_invariantPhi_eq hlam hβ hL_mem
    (isFixedPt_of_tendsto_iterate htend
      (continuousAt_invariantPhi lam (kineticSqMap_den_pos_of_ne_zero hβ hL2).ne'))

/-- Monotone increasing orbit when `r₀ ∈ [0, r_∞)`: `t ↦ Φ^[t] r₀` is strictly increasing and
stays strictly below `r_∞`. -/
theorem iterate_invariantPhi_strictMono {lam β r₀ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hlt : r₀ < equilibriumAccuracy lam β) :
    StrictMono (fun t ↦ (invariantPhi lam β)^[t] r₀) ∧
      ∀ t, (invariantPhi lam β)^[t] r₀ < equilibriumAccuracy lam β := by
  have hlt_all : ∀ t, (invariantPhi lam β)^[t] r₀ < equilibriumAccuracy lam β := fun t ↦ by
    induction t with
    | zero => exact hlt
    | succ k hk =>
      rw [Function.iterate_succ_apply']
      exact (lt_invariantPhi_and_lt_equilibrium hlam hβ
        (iterate_invariantPhi_mem_Icc hlam β hr₀ k) hk).2
  exact ⟨strictMono_nat_of_lt_succ fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact (lt_invariantPhi_and_lt_equilibrium hlam hβ
      (iterate_invariantPhi_mem_Icc hlam β hr₀ t) (hlt_all t)).1, hlt_all⟩

/-- Stationary orbit at equilibrium: `Φ^[t] r_∞ = r_∞` for all `t`. -/
theorem iterate_invariantPhi_const {lam β : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0) (t : ℕ) :
    (invariantPhi lam β)^[t] (equilibriumAccuracy lam β) = equilibriumAccuracy lam β :=
  Function.IsFixedPt.iterate (invariantPhi_equilibriumAccuracy hlam hβ) t

/-- Monotone decreasing orbit when `r₀ ∈ (r_∞, 1]`: `t ↦ Φ^[t] r₀` is strictly decreasing and
stays strictly above `r_∞`. -/
theorem iterate_invariantPhi_strictAnti {lam β r₀ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) (hlt : equilibriumAccuracy lam β < r₀) :
    StrictAnti (fun t ↦ (invariantPhi lam β)^[t] r₀) ∧
      ∀ t, equilibriumAccuracy lam β < (invariantPhi lam β)^[t] r₀ := by
  have hgt_all : ∀ t, equilibriumAccuracy lam β < (invariantPhi lam β)^[t] r₀ := fun t ↦ by
    induction t with
    | zero => exact hlt
    | succ k hk =>
      rw [Function.iterate_succ_apply']
      exact (equilibrium_lt_invariantPhi_and_lt hlam hβ
        (iterate_invariantPhi_mem_Icc hlam β hr₀ k) hk).1
  exact ⟨strictAnti_nat_of_succ_lt fun t ↦ by
    rw [Function.iterate_succ_apply']
    exact (equilibrium_lt_invariantPhi_and_lt hlam hβ
      (iterate_invariantPhi_mem_Icc hlam β hr₀ t) (hgt_all t)).2, hgt_all⟩

/-- Global convergence on `[0, 1]`: for any `r₀ ∈ [0, 1]`, `(invariantPhi lam β)^[t] r₀`
converges to `equilibriumAccuracy lam β`. -/
theorem tendsto_iterate_invariantPhi {lam β r₀ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr₀ : r₀ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun t ↦ (invariantPhi lam β)^[t] r₀) atTop (𝓝 (equilibriumAccuracy lam β)) := by
  rcases lt_trichotomy r₀ (equilibriumAccuracy lam β) with hlt | rfl | hgt
  · obtain ⟨hmono, hlt_all⟩ := iterate_invariantPhi_strictMono hlam hβ hr₀ hlt
    have hbdd : BddAbove (range fun t ↦ (invariantPhi lam β)^[t] r₀) :=
      ⟨equilibriumAccuracy lam β, by rintro _ ⟨t, rfl⟩; exact (hlt_all t).le⟩
    have htend := tendsto_atTop_ciSup hmono.monotone hbdd
    have hL : (⨆ t, (invariantPhi lam β)^[t] r₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨hr₀.1.trans (le_ciSup hbdd 0),
        (ciSup_le fun t ↦ (hlt_all t).le).trans (equilibriumAccuracy_mem_Icc hlam β).2⟩
    rwa [eq_equilibriumAccuracy_of_tendsto_iterate hlam hβ hL htend] at htend
  · simpa only [iterate_invariantPhi_const hlam hβ] using tendsto_const_nhds
  · obtain ⟨hanti, hgt_all⟩ := iterate_invariantPhi_strictAnti hlam hβ hr₀ hgt
    have hbdd : BddBelow (range fun t ↦ (invariantPhi lam β)^[t] r₀) :=
      ⟨equilibriumAccuracy lam β, by rintro _ ⟨t, rfl⟩; exact (hgt_all t).le⟩
    have htend := tendsto_atTop_ciInf hanti.antitone hbdd
    have hL : (⨅ t, (invariantPhi lam β)^[t] r₀) ∈ Icc (0 : ℝ) 1 :=
      ⟨(equilibriumAccuracy_mem_Icc hlam β).1.trans (le_ciInf fun t ↦ (hgt_all t).le),
        (ciInf_le hbdd 0).trans hr₀.2⟩
    rwa [eq_equilibriumAccuracy_of_tendsto_iterate hlam hβ hL htend] at htend

/-- Global convergence on the half-open state domain `r₀ ∈ [0, 1)`. -/
theorem tendsto_iterate_invariantPhi_Ico {lam β r₀ : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) (hβ : β ≠ 0)
    (hr₀ : r₀ ∈ Ico (0 : ℝ) 1) :
    Tendsto (fun t ↦ (invariantPhi lam β)^[t] r₀) atTop (𝓝 (equilibriumAccuracy lam β)) :=
  tendsto_iterate_invariantPhi hlam hβ (Ico_subset_Icc_self hr₀)

/-- Non-degenerate benchmark witness: for `λ = 99/100` and `β = 1`, the unique equilibrium
accuracy satisfies `9/10 < r_∞ < 99/100` and `Φ(r_∞) = r_∞`. -/
theorem equilibriumAccuracy_benchmark_99_1 :
    equilibriumAccuracy (99 / 100) 1 ∈ Ioo (9 / 10 : ℝ) (99 / 100) ∧
      invariantPhi (99 / 100) 1 (equilibriumAccuracy (99 / 100) 1) =
        equilibriumAccuracy (99 / 100) 1 := by
  have hlam : (99 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem := equilibriumAccuracy_mem_Ioo hlam 1
  have hneg : fixedPtQuad (99 / 100) 1 ((9 / 10 : ℝ) ^ 2) < 0 := by rw [fixedPtQuad_def]; norm_num
  have hsq_lt := (fixedPtQuad_lt_zero_iff_of_mem_Icc hlam one_ne_zero ⟨by norm_num, by norm_num⟩).mp
    hneg
  rw [← sq_equilibriumAccuracy hlam 1] at hsq_lt
  exact ⟨⟨by nlinarith [hmem.1], hmem.2⟩, invariantPhi_equilibriumAccuracy hlam one_ne_zero⟩

/-- High-noise benchmark witness: increasing noise from `β = 1` to `β = 2` at `λ = 99/100` pushes
the equilibrium accuracy strictly below `9/10`. -/
theorem equilibriumAccuracy_benchmark_99_2_lt :
    equilibriumAccuracy (99 / 100) 2 < 9 / 10 ∧
      equilibriumAccuracy (99 / 100) 2 < equilibriumAccuracy (99 / 100) 1 := by
  have hlam : (99 / 100 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < fixedPtQuad (99 / 100) 2 ((9 / 10 : ℝ) ^ 2) := by rw [fixedPtQuad_def]; norm_num
  have hsq_lt := (fixedPtQuad_pos_iff_of_mem_Icc hlam (by norm_num : (2 : ℝ) ≠ 0)
    ⟨by norm_num, by norm_num⟩).mp hpos
  rw [← sq_equilibriumAccuracy hlam 2] at hsq_lt
  have hlt910 : equilibriumAccuracy (99 / 100) 2 < 9 / 10 := by
    nlinarith [(equilibriumAccuracy_mem_Ioo hlam 2).1]
  exact ⟨hlt910, hlt910.trans equilibriumAccuracy_benchmark_99_1.1.1⟩

/-- Concrete convergence witness from `r₀ = 0` at `λ = 99/100` and `β = 1`. -/
theorem tendsto_iterate_invariantPhi_zero_benchmark :
    Tendsto (fun t ↦ (invariantPhi (99 / 100) 1)^[t] 0) atTop
      (𝓝 (equilibriumAccuracy (99 / 100) 1)) :=
  tendsto_iterate_invariantPhi ⟨by norm_num, by norm_num⟩ one_ne_zero ⟨le_rfl, zero_le_one⟩

end Papers.arxiv_2512_22038.MeanFieldRating

end
