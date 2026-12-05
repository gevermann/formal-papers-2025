module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artavazd Maranjyan, Peter Richtárik,
   "Ringleader ASGD: The First Asynchronous SGD with Optimal Time Complexity under Data
   Heterogeneity", arXiv:2509.22860, https://arxiv.org/abs/2509.22860. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22860.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smoothness Constant Hierarchy and Finite-Sum Gradient Calculus

Establishes finite-sum gradient calculus, attainment of minimal `L`-smoothness and joint
smoothness constants, the smoothness hierarchy relating global, joint, root-mean-square, and
maximal local smoothness constants (together with local `(√n * L)`-smoothness), and the affine
`L = 0` boundary counterexample under standard Lean axioms.

## Main declarations

- **Finite-sum gradients & minimal smoothness attainment**:
  `Papers.arxiv_2509_22860.differentiable_finiteSumObj`,
  `Papers.arxiv_2509_22860.gradient_finiteSumObj`,
  `Papers.arxiv_2509_22860.differentiable_globalObj`,
  `Papers.arxiv_2509_22860.gradient_globalObj`,
  `Papers.arxiv_2509_22860.minSmoothConst_nonneg`,
  `Papers.arxiv_2509_22860.hasLipschitzGrad_minSmoothConst`,
  `Papers.arxiv_2509_22860.minSmoothConst_le`,
  `Papers.arxiv_2509_22860.minJointSmoothConst_nonneg`,
  `Papers.arxiv_2509_22860.isJointSmooth_minJointSmoothConst`,
  `Papers.arxiv_2509_22860.minJointSmoothConst_le`.
- **Smoothness hierarchy & local smoothness**:
  `Papers.arxiv_2509_22860.hasLipschitzGrad_of_isJointSmooth`,
  `Papers.arxiv_2509_22860.minSmoothConst_finiteSumObj_le`,
  `Papers.arxiv_2509_22860.hasLipschitzGrad_local_of_isJointSmooth`,
  `Papers.arxiv_2509_22860.rmsSmoothConst`,
  `Papers.arxiv_2509_22860.maxSmoothConst`,
  `Papers.arxiv_2509_22860.isJointSmooth_rms_of_local_smooth`,
  `Papers.arxiv_2509_22860.exists_hasJointSmoothness_of_local_smooth`,
  `Papers.arxiv_2509_22860.smoothness_relation_chain`,
  `Papers.arxiv_2509_22860.hasJointSmoothness_rms_of_local_smooth`,
  `Papers.arxiv_2509_22860.minJointSmoothConst_eq_of_identical`,
  `Papers.arxiv_2509_22860.not_exists_pos_le_rmsSmoothConst_zero`.

## Source correspondence

- `paper.tex` (`arXiv:2509.22860`), Section 2.3 (`sec:assumption`), Lemma
  `lemma:smoothness_relation` and its proof in Appendix C (`proof:smoothness`).

## Formalization Notes

In `paper.tex` (`arXiv:2509.22860`), Assumption `ass:lipschitz_constant` requires `L > 0`,
whereas Definition `eq:lipschitz_gradient` defines `L_{f_i}` as the minimal smoothness constant
(`≥ 0`). When every local objective is affine (e.g., `f_i = 0`), `L_{f_i} = 0` for all `i`, so no
strictly positive `L > 0` can satisfy `L ≤ √(n⁻¹ * ∑_i L_{f_i}^2) = 0`
(`not_exists_pos_le_rmsSmoothConst_zero`). Relaxing `L > 0` to `L ≥ 0` in the infimal joint
smoothness constant `minJointSmoothConst` gives the unconditional chain `smoothness_relation_chain`
and `minJointSmoothConst_eq_of_identical`, while `hasJointSmoothness_rms_of_local_smooth` proves
strict positivity whenever some `L_{f_i} > 0` and `exists_hasJointSmoothness_of_local_smooth`
proves `∃ L > 0` unconditionally via `max 1 (rmsSmoothConst f)`. See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_22860

open InnerProductSpace MeasureTheory Set
open scoped RealInnerProductSpace

/-! ### Finite-Sum Gradient Calculus and Minimal Smoothness Constants -/

section FiniteSumAndMinimalConstants

private theorem toDual_eq_innerSL {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (v : H) :
    toDual ℝ H v = innerSL ℝ v := by
  ext w
  simp

private theorem hasFDerivAt_innerSL_gradient {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → ℝ} {x : H}
    (h : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (gradient φ x)) x := by
  rw [← toDual_eq_innerSL]
  exact h.hasGradientAt.hasFDerivAt

private theorem hasGradientAt_finiteSumObj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (x : H) :
    HasGradientAt (TauCeti.finiteSumObj f) ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, f i y)
      (∑ i : Fin n, toDual ℝ H (gradient (f i) x)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hf i x).hasGradientAt.hasFDerivAt
  have hmul : HasFDerivAt (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y)
      ((n : ℝ)⁻¹ • ∑ i : Fin n, toDual ℝ H (gradient (f i) x)) x :=
    hsum.const_mul (n : ℝ)⁻¹
  have hfun : (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) = TauCeti.finiteSumObj f :=
    funext fun y ↦ (TauCeti.finiteSumObj_def f y).symm
  have hdual : (n : ℝ)⁻¹ • ∑ i : Fin n, toDual ℝ H (gradient (f i) x) =
      toDual ℝ H ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x) := by
    rw [map_smul, map_sum]
  rwa [hfun, hdual] at hmul

/-- Uniform finite-sum averages of globally differentiable functions are differentiable. -/
theorem differentiable_finiteSumObj {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {n : ℕ} {f : Fin n → H → ℝ} (hf : ∀ i : Fin n, Differentiable ℝ (f i)) :
    Differentiable ℝ (TauCeti.finiteSumObj f) := by
  have hfun : TauCeti.finiteSumObj f = fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y :=
    funext fun y ↦ TauCeti.finiteSumObj_def f y
  rw [hfun]
  exact (Differentiable.fun_sum fun i _ ↦ hf i).const_mul (n : ℝ)⁻¹

/-- The gradient of a finite-sum average of differentiable functions equals the uniform average
of their component gradients. -/
theorem gradient_finiteSumObj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {n : ℕ} {f : Fin n → H → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (x : H) :
    gradient (TauCeti.finiteSumObj f) x = (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) x :=
  (hasGradientAt_finiteSumObj hf x).gradient

/-- The distributed global objective `globalObj loss μ` is differentiable whenever every local
objective `localObj loss μ i` is differentiable. -/
theorem differentiable_globalObj {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ}
    (hf : ∀ i : Fin n, Differentiable ℝ (localObj loss μ i)) :
    Differentiable ℝ (globalObj loss μ) := by
  rw [globalObj_def]
  exact differentiable_finiteSumObj hf

/-- The gradient of `globalObj loss μ` equals the uniform average of the local objective
gradients `gradient (localObj loss μ i)`. -/
theorem gradient_globalObj {d n : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {loss : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {μ : Fin n → Measure Ξ}
    (hf : ∀ i : Fin n, Differentiable ℝ (localObj loss μ i))
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (globalObj loss μ) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (localObj loss μ i) x := by
  rw [globalObj_def]
  exact gradient_finiteSumObj hf x

/-- The minimal `L`-smoothness constant `minSmoothConst φ` is always nonnegative. -/
theorem minSmoothConst_nonneg {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ minSmoothConst φ := by
  rw [minSmoothConst_def]
  exact Real.sInf_nonneg fun _ hM ↦ hM.nonneg

/-- Any valid smoothness constant `M` bounds `minSmoothConst φ` from above. -/
theorem minSmoothConst_le {d : ℕ} {M : ℝ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : TauCeti.HasLipschitzGrad M φ (gradient φ)) :
    minSmoothConst φ ≤ M := by
  rw [minSmoothConst_def]
  exact csInf_le ⟨0, fun _ hM ↦ hM.nonneg⟩ h

/-- Whenever `φ` admits some finite smoothness constant, its infimal constant `minSmoothConst φ`
is attained as a valid `TauCeti.HasLipschitzGrad` constant. -/
theorem hasLipschitzGrad_minSmoothConst {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : ∃ M, TauCeti.HasLipschitzGrad M φ (gradient φ)) :
    TauCeti.HasLipschitzGrad (minSmoothConst φ) φ (gradient φ) := by
  rcases h with ⟨M₀, hM₀⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨minSmoothConst_nonneg φ, hM₀.hasFDerivAt, fun x y ↦ ?_⟩
  by_cases hxy : ‖x - y‖ = 0
  · have hEq : x = y := sub_eq_zero.1 (norm_eq_zero.1 hxy)
    simp [hEq]
  · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
    have hle : ‖gradient φ x - gradient φ y‖ / ‖x - y‖ ≤ minSmoothConst φ := by
      rw [minSmoothConst_def]
      refine le_csInf ⟨M₀, hM₀⟩ fun M hM ↦ ?_
      exact (div_le_iff₀ hpos).2 (hM.lipschitz x y)
    exact (div_le_iff₀ hpos).1 hle

/-- The minimal joint smoothness constant `minJointSmoothConst f` is always nonnegative. -/
theorem minJointSmoothConst_nonneg {d n : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ minJointSmoothConst f := by
  rw [minJointSmoothConst_def]
  exact Real.sInf_nonneg fun _ hL ↦ (isJointSmooth_iff.1 hL).1

/-- Any valid joint smoothness constant `L` bounds `minJointSmoothConst f` from above. -/
theorem minJointSmoothConst_le {d n : ℕ} {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : IsJointSmooth L f) :
    minJointSmoothConst f ≤ L := by
  rw [minJointSmoothConst_def]
  exact csInf_le ⟨0, fun _ hL ↦ (isJointSmooth_iff.1 hL).1⟩ h

/-- Whenever `f` admits some finite joint smoothness constant, its infimal constant
`minJointSmoothConst f` is attained as a valid `IsJointSmooth` constant. -/
theorem isJointSmooth_minJointSmoothConst {d n : ℕ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (h : ∃ L, IsJointSmooth L f) :
    IsJointSmooth (minJointSmoothConst f) f := by
  rcases h with ⟨L₀, hL₀⟩
  rw [isJointSmooth_iff]
  refine ⟨minJointSmoothConst_nonneg f, (isJointSmooth_iff.1 hL₀).2.1, fun x y ↦ ?_⟩
  set A : ℝ := ‖gradient (TauCeti.finiteSumObj f) x -
    (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f i) (y i)‖ ^ 2
  set B : ℝ := (∑ i : Fin n, ‖x - y i‖ ^ 2) / (n : ℝ)
  have hB_nonneg : 0 ≤ B :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg n)
  have hrew : ∀ L : ℝ, L ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖x - y i‖ ^ 2 = L ^ 2 * B := fun L ↦ by
    simp only [B]; ring
  rw [hrew]
  by_cases hB0 : B = 0
  · have hA0 : A ≤ 0 := by
      have h0 := (isJointSmooth_iff.1 hL₀).2.2 x y
      rw [hrew, hB0, mul_zero] at h0
      exact h0
    rw [hB0, mul_zero]
    exact hA0
  · have hB_pos : 0 < B := lt_of_le_of_ne hB_nonneg (Ne.symm hB0)
    have hsqrt_le : Real.sqrt (A / B) ≤ minJointSmoothConst f := by
      rw [minJointSmoothConst_def]
      refine le_csInf ⟨L₀, hL₀⟩ fun L hL ↦ ?_
      have hL_nonneg : 0 ≤ L := (isJointSmooth_iff.1 hL).1
      have hAL : A ≤ L ^ 2 * B := by
        simpa [hrew] using (isJointSmooth_iff.1 hL).2.2 x y
      have hdiv : A / B ≤ L ^ 2 := (div_le_iff₀ hB_pos).2 hAL
      calc
        Real.sqrt (A / B) ≤ Real.sqrt (L ^ 2) := Real.sqrt_le_sqrt hdiv
        _ = L := Real.sqrt_sq hL_nonneg
    have hAB_nonneg : 0 ≤ A / B := div_nonneg (sq_nonneg _) hB_pos.le
    have hsq : A / B ≤ (minJointSmoothConst f) ^ 2 := by
      calc
        A / B = (Real.sqrt (A / B)) ^ 2 := (Real.sq_sqrt hAB_nonneg).symm
        _ ≤ (minJointSmoothConst f) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    exact (div_le_iff₀ hB_pos).1 hsq

end FiniteSumAndMinimalConstants

/-! ### Smoothness Hierarchy and Constant-Function Boundary Behavior -/

section SmoothnessHierarchy

/-- Joint averaged-gradient smoothness with constant `L` implies global `L`-smoothness of the
averaged objective `TauCeti.finiteSumObj f`. -/
theorem hasLipschitzGrad_of_isJointSmooth {d n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hL : IsJointSmooth L f) :
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f)
      (gradient (TauCeti.finiteSumObj f)) := by
  rcases isJointSmooth_iff.1 hL with ⟨hL0, hdiff, hineq⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨hL0, fun x ↦ hasFDerivAt_innerSL_gradient (differentiable_finiteSumObj hdiff x),
    fun x z ↦ ?_⟩
  have hspec := hineq x (fun _ ↦ z)
  rw [← gradient_finiteSumObj hdiff z] at hspec
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrhs : L ^ 2 / (n : ℝ) * ∑ _i : Fin n, ‖x - z‖ ^ 2 = (L * ‖x - z‖) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [hrhs] at hspec
  nlinarith [norm_nonneg (gradient (TauCeti.finiteSumObj f) x -
      gradient (TauCeti.finiteSumObj f) z), mul_nonneg hL0 (norm_nonneg (x - z))]

/-- Any joint smoothness constant `L` bounds the minimal smoothness constant of
`TauCeti.finiteSumObj f` from above. -/
theorem minSmoothConst_finiteSumObj_le {d n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hL : IsJointSmooth L f) :
    minSmoothConst (TauCeti.finiteSumObj f) ≤ L :=
  minSmoothConst_le (hasLipschitzGrad_of_isJointSmooth hn hL)

/-- Joint smoothness with constant `L` across `n > 0` workers forces every individual local
objective `f i` to be `(√n * L)`-smooth. -/
theorem hasLipschitzGrad_local_of_isJointSmooth {d n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hL : IsJointSmooth L f) (i : Fin n) :
    TauCeti.HasLipschitzGrad (Real.sqrt n * L) (f i) (gradient (f i)) := by
  classical
  rcases isJointSmooth_iff.1 hL with ⟨hL0, hdiff, hineq⟩
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨mul_nonneg (Real.sqrt_nonneg _) hL0,
    fun x ↦ hasFDerivAt_innerSL_gradient (hdiff i x), fun u v ↦ ?_⟩
  let y : Fin n → EuclideanSpace ℝ (Fin d) := Function.update (fun _ ↦ u) i v
  have hspec := hineq u y
  rw [gradient_finiteSumObj hdiff u, ← smul_sub, ← Finset.sum_sub_distrib] at hspec
  have hsum_grad : ∑ j : Fin n, (gradient (f j) u - gradient (f j) (y j)) =
      gradient (f i) u - gradient (f i) v := by
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsum_norm : ∑ j : Fin n, ‖u - y j‖ ^ 2 = ‖u - v‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [y]
    · intro j _ hji
      simp [y, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_grad, hsum_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)),
    mul_pow] at hspec
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmul := mul_le_mul_of_nonneg_left hspec (sq_nonneg (n : ℝ))
  have hlhs : (n : ℝ) ^ 2 * (((n : ℝ)⁻¹) ^ 2 * ‖gradient (f i) u - gradient (f i) v‖ ^ 2) =
      ‖gradient (f i) u - gradient (f i) v‖ ^ 2 := by
    field_simp [hn_pos.ne']
  have hrhs : (n : ℝ) ^ 2 * (L ^ 2 / (n : ℝ) * ‖u - v‖ ^ 2) =
      (Real.sqrt n * L * ‖u - v‖) ^ 2 := by
    have hsq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc
      (n : ℝ) ^ 2 * (L ^ 2 / (n : ℝ) * ‖u - v‖ ^ 2) = (n : ℝ) * L ^ 2 * ‖u - v‖ ^ 2 := by
        field_simp [hn_pos.ne']
      _ = (Real.sqrt (n : ℝ)) ^ 2 * L ^ 2 * ‖u - v‖ ^ 2 := by rw [hsq]
      _ = (Real.sqrt n * L * ‖u - v‖) ^ 2 := by ring
  rw [hlhs, hrhs] at hmul
  have hnonneg : 0 ≤ Real.sqrt n * L * ‖u - v‖ := by positivity
  nlinarith [norm_nonneg (gradient (f i) u - gradient (f i) v), hnonneg]

/-- Root-mean-square smoothness constant `√(n⁻¹ * ∑_i L_{f_i}^2)` across local objectives. -/
def rmsSmoothConst {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2)

theorem rmsSmoothConst_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    rmsSmoothConst f =
      Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2) := by rfl

/-- Maximal local smoothness constant `max_{i : Fin n} L_{f_i}` for `0 < n`. -/
def maxSmoothConst {d n : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ minSmoothConst (f i))

theorem maxSmoothConst_def {d n : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    maxSmoothConst hn f =
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ minSmoothConst (f i)) := by rfl

/-- If every local objective `f i` admits a finite smoothness constant, then `f` is jointly
smooth with constant `rmsSmoothConst f`. -/
theorem isJointSmooth_rms_of_local_smooth {d n : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : ∀ i : Fin n, ∃ M, TauCeti.HasLipschitzGrad M (f i) (gradient (f i))) :
    IsJointSmooth (rmsSmoothConst f) f := by
  have hmin : ∀ i : Fin n, TauCeti.HasLipschitzGrad (minSmoothConst (f i)) (f i)
      (gradient (f i)) := fun i ↦ hasLipschitzGrad_minSmoothConst (hloc i)
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f i) :=
    fun i x ↦ ((hmin i).hasFDerivAt x).differentiableAt
  rw [isJointSmooth_iff]
  refine ⟨by rw [rmsSmoothConst_def]; exact Real.sqrt_nonneg _, hdiff, fun x y ↦ ?_⟩
  rw [gradient_finiteSumObj hdiff x, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  have htri : ‖∑ i : Fin n, (gradient (f i) x - gradient (f i) (y i))‖ ≤
      ∑ i : Fin n, minSmoothConst (f i) * ‖x - y i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (hmin i).lipschitz x (y i))
  have hnorm_le : (n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradient (f i) x - gradient (f i) (y i))‖ ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, minSmoothConst (f i) * ‖x - y i‖ :=
    mul_le_mul_of_nonneg_left htri (inv_nonneg.2 (Nat.cast_nonneg n))
  have hcs : (∑ i : Fin n, minSmoothConst (f i) * ‖x - y i‖) ^ 2 ≤
      (∑ i : Fin n, (minSmoothConst (f i)) ^ 2) * ∑ i : Fin n, ‖x - y i‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i ↦ minSmoothConst (f i)) (fun i ↦ ‖x - y i‖)
  have hrad_nonneg : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_rms : (rmsSmoothConst f) ^ 2 = (n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2 := by
    rw [rmsSmoothConst_def, Real.sq_sqrt hrad_nonneg]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  calc
    ((n : ℝ)⁻¹ * ‖∑ i : Fin n, (gradient (f i) x - gradient (f i) (y i))‖) ^ 2
      ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, minSmoothConst (f i) * ‖x - y i‖) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 hn_pos.le) (norm_nonneg _)) hnorm_le 2
    _ = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, minSmoothConst (f i) * ‖x - y i‖) ^ 2 := mul_pow _ _ 2
    _ ≤ ((n : ℝ)⁻¹) ^ 2 *
          ((∑ i : Fin n, (minSmoothConst (f i)) ^ 2) * ∑ i : Fin n, ‖x - y i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = (rmsSmoothConst f) ^ 2 / (n : ℝ) * ∑ i : Fin n, ‖x - y i‖ ^ 2 := by
        rw [hsq_rms]; ring

/-- The RMS local smoothness constant never exceeds the maximal local smoothness constant. -/
theorem rmsSmoothConst_le_maxSmoothConst {d n : ℕ} (hn : 0 < n)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    rmsSmoothConst f ≤ maxSmoothConst hn f := by
  rw [rmsSmoothConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmax_nonneg : 0 ≤ maxSmoothConst hn f := by
    rw [maxSmoothConst_def]
    exact (minSmoothConst_nonneg (f ⟨0, hn⟩)).trans
      (Finset.le_sup' (fun i ↦ minSmoothConst (f i)) (Finset.mem_univ ⟨0, hn⟩))
  have hsum : ∑ i : Fin n, (minSmoothConst (f i)) ^ 2 ≤
      (n : ℝ) * (maxSmoothConst hn f) ^ 2 := by
    calc
      ∑ i : Fin n, (minSmoothConst (f i)) ^ 2
        ≤ ∑ _i : Fin n, (maxSmoothConst hn f) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine pow_le_pow_left₀ (minSmoothConst_nonneg (f i)) ?_ 2
          rw [maxSmoothConst_def]
          exact Finset.le_sup' (fun j ↦ minSmoothConst (f j)) (Finset.mem_univ i)
      _ = (n : ℝ) * (maxSmoothConst hn f) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrad : (n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2 ≤ (maxSmoothConst hn f) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq (by field_simp [hn_pos.ne'])
  calc
    Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (minSmoothConst (f i)) ^ 2)
      ≤ Real.sqrt ((maxSmoothConst hn f) ^ 2) := Real.sqrt_le_sqrt hrad
    _ = maxSmoothConst hn f := Real.sqrt_sq hmax_nonneg

/-- Smoothness inequality chain relating global, joint, RMS, and maximal local smoothness
constants: `L_f ≤ L_joint ≤ L_rms ≤ L_max`. -/
theorem smoothness_relation_chain {d n : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : ∀ i : Fin n, ∃ M, TauCeti.HasLipschitzGrad M (f i) (gradient (f i))) :
    minSmoothConst (TauCeti.finiteSumObj f) ≤ minJointSmoothConst f ∧
      minJointSmoothConst f ≤ rmsSmoothConst f ∧
      rmsSmoothConst f ≤ maxSmoothConst hn f := by
  have hrms : IsJointSmooth (rmsSmoothConst f) f := isJointSmooth_rms_of_local_smooth hn hloc
  have hmin : IsJointSmooth (minJointSmoothConst f) f :=
    isJointSmooth_minJointSmoothConst ⟨rmsSmoothConst f, hrms⟩
  exact ⟨minSmoothConst_finiteSumObj_le hn hmin,
    minJointSmoothConst_le hrms, rmsSmoothConst_le_maxSmoothConst hn f⟩

/-- If every local objective `f i` admits a finite smoothness constant, then `f` satisfies strict
positive joint smoothness `HasJointSmoothness L f` for `L = max 1 (rmsSmoothConst f) > 0`. -/
theorem exists_hasJointSmoothness_of_local_smooth {d n : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : ∀ i : Fin n, ∃ M, TauCeti.HasLipschitzGrad M (f i) (gradient (f i))) :
    ∃ L : ℝ, HasJointSmoothness L f := by
  have hrms := isJointSmooth_rms_of_local_smooth hn hloc
  rcases isJointSmooth_iff.1 hrms with ⟨hrms0, hdiff, hineq⟩
  refine ⟨max 1 (rmsSmoothConst f), ?_⟩
  rw [hasJointSmoothness_iff, isJointSmooth_iff]
  have hpos : 0 < max 1 (rmsSmoothConst f) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hpos, hpos.le, hdiff, fun x y ↦ (hineq x y).trans ?_⟩
  have hsq : (rmsSmoothConst f) ^ 2 ≤ (max 1 (rmsSmoothConst f)) ^ 2 :=
    pow_le_pow_left₀ hrms0 (le_max_right 1 _) 2
  refine mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hsq (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Under local smoothness, if at least one local objective has strictly positive minimal
smoothness constant, then `rmsSmoothConst f` satisfies strict positive joint smoothness. -/
theorem hasJointSmoothness_rms_of_local_smooth {d n : ℕ} (hn : 0 < n)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hloc : ∀ i : Fin n, ∃ M, TauCeti.HasLipschitzGrad M (f i) (gradient (f i)))
    (hpos : ∃ i : Fin n, 0 < minSmoothConst (f i)) :
    HasJointSmoothness (rmsSmoothConst f) f := by
  rw [hasJointSmoothness_iff]
  refine ⟨?_, isJointSmooth_rms_of_local_smooth hn hloc⟩
  rcases hpos with ⟨i₀, hi₀⟩
  rw [rmsSmoothConst_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hterm : 0 < (minSmoothConst (f i₀)) ^ 2 := sq_pos_of_pos hi₀
  have hsum : (minSmoothConst (f i₀)) ^ 2 ≤ ∑ i : Fin n, (minSmoothConst (f i)) ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin n ↦ (minSmoothConst (f i)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  exact Real.sqrt_pos.2 (mul_pos (inv_pos.2 hn_pos) (hterm.trans_le hsum))

/-- When all workers share the same smooth local objective `φ`, the finite-sum objective equals
`φ` and the minimal joint smoothness constant equals `minSmoothConst φ`. -/
theorem minJointSmoothConst_eq_of_identical {d n : ℕ} (hn : 0 < n)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∃ M, TauCeti.HasLipschitzGrad M φ (gradient φ))
    (hid : ∀ i : Fin n, f i = φ) :
    TauCeti.finiteSumObj f = φ ∧ minJointSmoothConst f = minSmoothConst φ := by
  have havg : TauCeti.finiteSumObj f = φ := by
    ext x
    rw [TauCeti.finiteSumObj_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    simp only [hid, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hloc : ∀ i : Fin n, ∃ M, TauCeti.HasLipschitzGrad M (f i) (gradient (f i)) := fun i ↦ by
    simpa [hid i] using hφ
  rcases smoothness_relation_chain hn hloc with ⟨hle1, hle2, hle3⟩
  have hmax : maxSmoothConst hn f = minSmoothConst φ := by
    rw [maxSmoothConst_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hid i]) ?_
    simpa [hid ⟨0, hn⟩] using
      Finset.le_sup' (fun i ↦ minSmoothConst (f i)) (Finset.mem_univ ⟨0, hn⟩)
  rw [havg] at hle1
  exact ⟨havg, le_antisymm (hle2.trans (hle3.trans_eq hmax)) hle1⟩

/-- Boundary witness for constant zero local objectives: every local objective is `0`-smooth and
both `rmsSmoothConst f` and `maxSmoothConst hn f` vanish, so no strictly positive `L > 0`
satisfies `HasJointSmoothness L f ∧ L ≤ rmsSmoothConst f`. -/
theorem not_exists_pos_le_rmsSmoothConst_zero {d n : ℕ} (hn : 0 < n) :
    let f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
    (∀ i : Fin n, TauCeti.HasLipschitzGrad 0 (f i) (gradient (f i))) ∧
      rmsSmoothConst f = 0 ∧
      maxSmoothConst hn f = 0 ∧
      ¬ ∃ L : ℝ, HasJointSmoothness L f ∧ L ≤ rmsSmoothConst f := by
  intro f
  have hzero : ∀ i : Fin n, TauCeti.HasLipschitzGrad 0 (f i) (gradient (f i)) := by
    intro i
    rw [TauCeti.hasLipschitzGrad_iff]
    refine ⟨le_rfl, fun x ↦ ?_, fun x y ↦ ?_⟩
    · have hgrad : gradient (f i) x = 0 := gradient_fun_const x (0 : ℝ)
      rw [hgrad, map_zero]
      exact hasFDerivAt_const (0 : ℝ) x
    · simp [f, gradient_fun_const]
  have hmin0 : ∀ i : Fin n, minSmoothConst (f i) = 0 := fun i ↦
    le_antisymm (minSmoothConst_le (hzero i)) (minSmoothConst_nonneg (f i))
  have hrms0 : rmsSmoothConst f = 0 := by
    rw [rmsSmoothConst_def]
    simp [hmin0]
  have hmax0 : maxSmoothConst hn f = 0 := by
    rw [maxSmoothConst_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by simp [hmin0 i]) ?_
    simpa [hmin0 ⟨0, hn⟩] using
      Finset.le_sup' (fun i ↦ minSmoothConst (f i)) (Finset.mem_univ ⟨0, hn⟩)
  refine ⟨hzero, hrms0, hmax0, ?_⟩
  rintro ⟨L, hL, hle⟩
  have hpos : 0 < L := (hasJointSmoothness_iff.1 hL).1
  linarith

end SmoothnessHierarchy

end Papers.arxiv_2509_22860

end
