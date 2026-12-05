module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2511_03347.OrthogonalAveraging
public import Papers.arxiv_2511_03347.Reversibility

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Higher-Dimensional Slow-Fast Block System, Bochner Effective Diffusion, and Gibbs Lift

This module formalizes the $(d+m)$-dimensional slow-fast block-diagonal Klimontovich Langevin
system, the block decomposition of its reversibility condition, the Case-1 flat-versus-Riemannian
Gibbs erratum, the Bochner matrix integral effective diffusion tensor and its symmetric square
root, and the higher-dimensional confining Gibbs measures and isometric lift from Sections 4.4 and
4.5 of Ayala, Dirr, Pavliotis, and Zimmer (`arXiv:2511.03347v1`) under standard Lean axioms.

## Main declarations

* **Canonical $(d+m)$-dimensional splitting**: `blockJoin`, `blockFst`, `blockSnd`,
  `blockFst_blockJoin`, `blockSnd_blockJoin`, `blockJoin_blockFst_blockSnd`,
  `blockJoin_measurableEquiv`, `measurePreserving_blockJoin`,
  `coordPartial_finSumFinEquiv_inl_blockJoin`, `coordPartial_finSumFinEquiv_inr_blockJoin`.
* **Block-diagonal slow-fast system and repaired Proposition**: `slowFastBlockVol`,
  `diffusionMatrix_slowFastBlockVol`, `isUniformlyElliptic_slowFastBlockVol`,
  `euclideanRowDiv_diffusionMatrix_slowFastBlockVol_split`,
  `euclideanRowDiv_transpose_slowFastBlockVol_split`, `slowFastBlockDrift`,
  `slowFastBlockGenerator`, `flatGibbsReversibilityCondition_slowFastBlockVol_iff`,
  `isReversibleFor_slowFastBlockGenerator_flatGibbs_iff`,
  `not_slowFastBlock_flatGibbs_implies_gibbsReversibilityCondition`.
* **Bochner matrix effective diffusion and square root**: `effectiveDiffMatrix`,
  `effectiveDiffMatrix_entry`, `effectiveDiffMatrix_isSymm`,
  `dotProduct_effectiveDiffMatrix_mulVec`, `effectiveDiffMatrix_posSemidef`,
  `effectiveDiffMatrix_posDef`, `effectiveDiffMatrix_uniformElliptic`, `effectiveSqrtMatrix`,
  `effectiveSqrtMatrix_isSymm`, `effectiveSqrtMatrix_mul_transpose_self`,
  `isUniformlyElliptic_effectiveSqrtMatrix`, `effectiveDiffMatrix_diagOrthogonal_eq`.
* **Higher-dimensional confining potentials, Gibbs measures, and lift**: `IsHigherDimConfining`,
  `isHigherDimConfining_quadratic`, `effectiveDiffMatrix_quadratic_one`, `higherDimGibbsMeasure`,
  `higherDimMarginalGibbsMeasure`, `higherDimConditionalSliceMeasure`,
  `isFiniteMeasure_higherDimGibbsMeasure`, `isProbabilityMeasure_higherDimGibbsMeasure`,
  `measurePreserving_fst_higherDim`, `isFiniteMeasure_higherDimMarginalGibbsMeasure`,
  `isProbabilityMeasure_higherDimMarginalGibbsMeasure`,
  `isProbabilityMeasure_higherDimConditionalSliceMeasure`, `higherDimLiftEmbedding`,
  `higherDimLiftEmbedding_ae_eq`, `higherDimLiftEmbedding_ae_eq_volume`.

## Source correspondence

Corresponds to `main.tex` lines `886-940` (§4.4) and `950-953`
(§4.5).

## Formalization Notes

One Case-1 citation discrepancy in `arXiv:2511.03347v1` (§4.4) is repaired and disproved on a
smooth uniformly elliptic confining 2D block witness ($d = 1, m = 1$):
* `main.tex:902, 933`: the Proposition states reversibility with respect to `flatGibbsMeasure`
  ($\mu_n(dx\,dy) = Z_V^{-1} e^{-V(x,y)}\,dx\,dy$), yet cites `MainThmKlimGeo` with
  `\eqref{eq: geom cons}` (`gibbsReversibilityCondition 1`).
  `isReversibleFor_slowFastBlockGenerator_flatGibbs_iff` proves the sharp equivalence with
  `flatGibbsReversibilityCondition 1` for `0 < n`, while
  `not_slowFastBlock_flatGibbs_implies_gibbsReversibilityCondition` refutes the literal
  `gibbsReversibilityCondition 1` conclusion for $\sigma_1(x, y) = [2 + \sin(x_0)]$,
  $\sigma_2 = [1]$, $V(z) = \frac{1}{2}\sum z_i^2$, and every $n \ge 1$.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory
open scoped ContDiff ENNReal

/-! ### Section 4.4.1: Canonical `finSumFinEquiv` coordinate splitting -/

/-- Canonical concatenation of `x : Fin d → ℝ` and `y : Fin m → ℝ` into `Fin (d + m) → ℝ`. -/
def blockJoin {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) : Fin (d + m) → ℝ :=
  Sum.elim x y ∘ finSumFinEquiv.symm

/-- Definitional function equality for `blockJoin`. -/
theorem blockJoin_def {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) :
    blockJoin x y = Sum.elim x y ∘ finSumFinEquiv.symm := by rfl

/-- Pointwise evaluation of `blockJoin`. -/
@[simp, grind =] theorem blockJoin_apply {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ)
    (k : Fin (d + m)) : blockJoin x y k = Sum.elim x y (finSumFinEquiv.symm k) := by rfl

/-- Slow-block projection `Fin (d + m) → ℝ` onto `Fin d → ℝ` via `finSumFinEquiv`. -/
def blockFst {d m : ℕ} (z : Fin (d + m) → ℝ) : Fin d → ℝ :=
  fun i ↦ z (finSumFinEquiv (Sum.inl i))

/-- Definitional function equality for `blockFst`. -/
theorem blockFst_def {d m : ℕ} (z : Fin (d + m) → ℝ) :
    blockFst z = fun i ↦ z (finSumFinEquiv (Sum.inl i)) := by rfl

/-- Pointwise evaluation of `blockFst`. -/
@[simp, grind =] theorem blockFst_apply {d m : ℕ} (z : Fin (d + m) → ℝ) (i : Fin d) :
    blockFst z i = z (finSumFinEquiv (Sum.inl i)) := by rfl

/-- Fast-block projection `Fin (d + m) → ℝ` onto `Fin m → ℝ` via `finSumFinEquiv`. -/
def blockSnd {d m : ℕ} (z : Fin (d + m) → ℝ) : Fin m → ℝ :=
  fun a ↦ z (finSumFinEquiv (Sum.inr a))

/-- Definitional function equality for `blockSnd`. -/
theorem blockSnd_def {d m : ℕ} (z : Fin (d + m) → ℝ) :
    blockSnd z = fun a ↦ z (finSumFinEquiv (Sum.inr a)) := by rfl

/-- Pointwise evaluation of `blockSnd`. -/
@[simp, grind =] theorem blockSnd_apply {d m : ℕ} (z : Fin (d + m) → ℝ) (a : Fin m) :
    blockSnd z a = z (finSumFinEquiv (Sum.inr a)) := by rfl

/-- Left inverse of `blockJoin` on the slow block. -/
@[simp] theorem blockFst_blockJoin {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) :
    blockFst (blockJoin x y) = x := by ext i; simp [blockFst_apply, blockJoin_apply]

/-- Left inverse of `blockJoin` on the fast block. -/
@[simp] theorem blockSnd_blockJoin {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) :
    blockSnd (blockJoin x y) = y := by ext a; simp [blockSnd_apply, blockJoin_apply]

/-- Evaluation of `blockJoin` on `finSumFinEquiv (Sum.inl i)`. -/
theorem blockJoin_inl {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) (i : Fin d) :
    blockJoin x y (finSumFinEquiv (Sum.inl i)) = x i := by simp [blockJoin_apply]

/-- Evaluation of `blockJoin` on `finSumFinEquiv (Sum.inr a)`. -/
theorem blockJoin_inr {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) (a : Fin m) :
    blockJoin x y (finSumFinEquiv (Sum.inr a)) = y a := by simp [blockJoin_apply]

/-- Reconstructing `z : Fin (d + m) → ℝ` from `blockFst z` and `blockSnd z`. -/
@[simp] theorem blockJoin_blockFst_blockSnd {d m : ℕ} (z : Fin (d + m) → ℝ) :
    blockJoin (blockFst z) (blockSnd z) = z := by
  ext k; rw [← finSumFinEquiv.apply_symm_apply k]
  rcases finSumFinEquiv.symm k with i | a <;> simp

/-- Measurable equivalence `(Fin d → ℝ) × (Fin m → ℝ) ≃ᵐ (Fin (d + m) → ℝ)`. -/
def blockJoin_measurableEquiv (d m : ℕ) : (Fin d → ℝ) × (Fin m → ℝ) ≃ᵐ (Fin (d + m) → ℝ) where
  toFun p := blockJoin p.1 p.2
  invFun z := (blockFst z, blockSnd z)
  left_inv _ := Prod.ext (blockFst_blockJoin _ _) (blockSnd_blockJoin _ _)
  right_inv z := blockJoin_blockFst_blockSnd z
  measurable_toFun := by
    rw [measurable_pi_iff]; intro k
    change Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ blockJoin p.1 p.2 k)
    rcases hk : finSumFinEquiv.symm k with i | a
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ blockJoin p.1 p.2 k) = fun p ↦ p.1 i from
        funext fun p ↦ by rw [blockJoin_apply, hk, Sum.elim_inl]]
      exact (measurable_pi_apply i).comp measurable_fst
    · rw [show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ blockJoin p.1 p.2 k) = fun p ↦ p.2 a from
        funext fun p ↦ by rw [blockJoin_apply, hk, Sum.elim_inr]]
      exact (measurable_pi_apply a).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

/-- Pointwise forward evaluation of `blockJoin_measurableEquiv`. -/
@[simp, grind =] theorem blockJoin_measurableEquiv_apply (d m : ℕ)
    (p : (Fin d → ℝ) × (Fin m → ℝ)) :
    blockJoin_measurableEquiv d m p = blockJoin p.1 p.2 := by rfl

/-- Pointwise inverse evaluation of `blockJoin_measurableEquiv`. -/
@[simp, grind =] theorem blockJoin_measurableEquiv_symm_apply (d m : ℕ) (z : Fin (d + m) → ℝ) :
    (blockJoin_measurableEquiv d m).symm z = (blockFst z, blockSnd z) := by rfl

/-- `blockJoin` is Lebesgue volume-preserving from `(Fin d → ℝ) × (Fin m → ℝ)` to
`Fin (d + m) → ℝ`. -/
theorem measurePreserving_blockJoin (d m : ℕ) :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ blockJoin p.1 p.2) volume volume := by
  let e₁ := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d ⊕ Fin m ↦ ℝ)).symm
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : Fin (d + m) ↦ ℝ) finSumFinEquiv
  have he : (e₂ ∘ e₁ : (Fin d → ℝ) × (Fin m → ℝ) → Fin (d + m) → ℝ) =
      fun p ↦ blockJoin p.1 p.2 := by
    ext p k; rw [← finSumFinEquiv.apply_symm_apply k]
    dsimp only [Function.comp_def, e₂]
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases finSumFinEquiv.symm k with i | a
    · rw [blockJoin_inl]; rfl
    · rw [blockJoin_inr]; rfl
  rw [← he]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (d + m) ↦ ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d ⊕ Fin m ↦ ℝ))

/-- `blockJoin_measurableEquiv` is Lebesgue volume-preserving. -/
theorem measurePreserving_blockJoin_measurableEquiv (d m : ℕ) :
    MeasurePreserving (blockJoin_measurableEquiv d m) volume volume :=
  measurePreserving_blockJoin d m

private lemma contDiff_blockFst {d m : ℕ} {r : ℕ∞ω} :
    ContDiff ℝ r (blockFst : (Fin (d + m) → ℝ) → Fin d → ℝ) :=
  contDiff_pi.mpr fun i ↦ by
    simpa [blockFst_apply] using contDiff_apply ℝ (fun _ : Fin (d + m) ↦ ℝ)
      (finSumFinEquiv (Sum.inl i))

private lemma contDiff_blockSnd {d m : ℕ} {r : ℕ∞ω} :
    ContDiff ℝ r (blockSnd : (Fin (d + m) → ℝ) → Fin m → ℝ) :=
  contDiff_pi.mpr fun a ↦ by
    simpa [blockSnd_apply] using contDiff_apply ℝ (fun _ : Fin (d + m) ↦ ℝ)
      (finSumFinEquiv (Sum.inr a))

private lemma update_blockJoin_inl {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) (i : Fin d)
    (t : ℝ) : Function.update (blockJoin x y) (finSumFinEquiv (Sum.inl i)) t =
      blockJoin (Function.update x i t) y := by
  ext k; rw [← finSumFinEquiv.apply_symm_apply k]
  rcases finSumFinEquiv.symm k with j | a
  · by_cases hji : j = i
    · subst hji; rw [Function.update_self, blockJoin_inl, Function.update_self]
    · rw [Function.update_of_ne (finSumFinEquiv.injective.ne (by simp [hji])),
        blockJoin_inl, blockJoin_inl, Function.update_of_ne hji]
  · rw [Function.update_of_ne (finSumFinEquiv.injective.ne (by simp)),
      blockJoin_inr, blockJoin_inr]

private lemma update_blockJoin_inr {d m : ℕ} (x : Fin d → ℝ) (y : Fin m → ℝ) (a : Fin m)
    (t : ℝ) : Function.update (blockJoin x y) (finSumFinEquiv (Sum.inr a)) t =
      blockJoin x (Function.update y a t) := by
  ext k; rw [← finSumFinEquiv.apply_symm_apply k]
  rcases finSumFinEquiv.symm k with j | b
  · rw [Function.update_of_ne (finSumFinEquiv.injective.ne (by simp)),
      blockJoin_inl, blockJoin_inl]
  · by_cases hba : b = a
    · subst hba; rw [Function.update_self, blockJoin_inr, Function.update_self]
    · rw [Function.update_of_ne (finSumFinEquiv.injective.ne (by simp [hba])),
        blockJoin_inr, blockJoin_inr, Function.update_of_ne hba]

/-- Slow coordinate partial derivative on `Fin (d + m) → ℝ` evaluated at `blockJoin x y`. -/
theorem coordPartial_finSumFinEquiv_inl_blockJoin {d m : ℕ} (i : Fin d)
    (F : (Fin (d + m) → ℝ) → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    coordPartial (finSumFinEquiv (Sum.inl i)) F (blockJoin x y) =
      coordPartial i (fun x' ↦ F (blockJoin x' y)) x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, blockJoin_inl]
  simp_rw [update_blockJoin_inl]

/-- Fast coordinate partial derivative on `Fin (d + m) → ℝ` evaluated at `blockJoin x y`. -/
theorem coordPartial_finSumFinEquiv_inr_blockJoin {d m : ℕ} (a : Fin m)
    (F : (Fin (d + m) → ℝ) → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    coordPartial (finSumFinEquiv (Sum.inr a)) F (blockJoin x y) =
      coordPartial a (fun y' ↦ F (blockJoin x y')) y := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, blockJoin_inr]
  simp_rw [update_blockJoin_inr]

private lemma sum_fin_add_eq {d m : ℕ} (f : Fin (d + m) → ℝ) :
    (∑ k : Fin (d + m), f k) = (∑ i : Fin d, f (finSumFinEquiv (Sum.inl i))) +
      (∑ a : Fin m, f (finSumFinEquiv (Sum.inr a))) := by
  rw [← Fintype.sum_equiv finSumFinEquiv (fun s ↦ f (finSumFinEquiv s)) f (fun _ ↦ rfl)]
  exact Fintype.sum_sum_type _

private lemma coordPartial_const_mul {d : ℕ} (i : Fin d) (c : ℝ) (f : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : coordPartial i (fun y ↦ c * f y) x = c * coordPartial i f x := by
  rw [coordPartial_eq_deriv_update, coordPartial_eq_deriv_update, deriv_const_mul_field]

private lemma coordPartial_inl_zero {d m : ℕ} (F : (Fin (d + m) → ℝ) → ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) (j : Fin d) (h0 : ∀ x', F (blockJoin x' y) = 0) :
    coordPartial (finSumFinEquiv (Sum.inl j)) F (blockJoin x y) = 0 := by
  rw [coordPartial_finSumFinEquiv_inl_blockJoin, show (fun x' ↦ F (blockJoin x' y)) = fun _ ↦ 0
    from funext h0, coordPartial_const]

private lemma coordPartial_inr_zero {d m : ℕ} (F : (Fin (d + m) → ℝ) → ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) (b : Fin m) (h0 : ∀ y', F (blockJoin x y') = 0) :
    coordPartial (finSumFinEquiv (Sum.inr b)) F (blockJoin x y) = 0 := by
  rw [coordPartial_finSumFinEquiv_inr_blockJoin, show (fun y' ↦ F (blockJoin x y')) = fun _ ↦ 0
    from funext h0, coordPartial_const]

private lemma coordPartial_inl_eq {d m : ℕ} (F : (Fin (d + m) → ℝ) → ℝ) (g : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (y : Fin m → ℝ) (j : Fin d) (heq : ∀ x', F (blockJoin x' y) = g x') :
    coordPartial (finSumFinEquiv (Sum.inl j)) F (blockJoin x y) = coordPartial j g x := by
  rw [coordPartial_finSumFinEquiv_inl_blockJoin, funext heq]

private lemma coordPartial_inr_mul_eq {d m : ℕ} (F : (Fin (d + m) → ℝ) → ℝ) (c : ℝ)
    (g : (Fin m → ℝ) → ℝ) (x : Fin d → ℝ) (y : Fin m → ℝ) (b : Fin m)
    (heq : ∀ y', F (blockJoin x y') = c * g y') :
    coordPartial (finSumFinEquiv (Sum.inr b)) F (blockJoin x y) = c * coordPartial b g y := by
  rw [coordPartial_finSumFinEquiv_inr_blockJoin, funext heq, coordPartial_const_mul]

/-! ### Section 4.4.2: Block-diagonal $(d+m)$-dim volatility, divergences, and repair -/

/-- Block-diagonal $(d+m)$-dimensional slow-fast volatility matrix
$\sigma_n(\mathbf{x}, \mathbf{y}) = \mathrm{diag}\bigl(\sigma_1(\mathbf{x}, \mathbf{y}),\,
\sqrt{n}\,\sigma_2(\mathbf{x}, \mathbf{y})\bigr)$ reindexed via `finSumFinEquiv`. -/
noncomputable def slowFastBlockVol {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) : Matrix (Fin (d + m)) (Fin (d' + m')) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (σ₁ (blockFst z) (blockSnd z)) 0 0
      (Real.sqrt (n : ℝ) • σ₂ (blockFst z) (blockSnd z)))

/-- Definitional function equality for `slowFastBlockVol`. -/
theorem slowFastBlockVol_def {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ) (n : ℕ) :
    slowFastBlockVol σ₁ σ₂ n = fun z ↦ Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (σ₁ (blockFst z) (blockSnd z)) 0 0
        (Real.sqrt (n : ℝ) • σ₂ (blockFst z) (blockSnd z))) := by rfl

/-- Pointwise evaluation of `slowFastBlockVol`. -/
@[simp, grind =] theorem slowFastBlockVol_apply {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) :
    slowFastBlockVol σ₁ σ₂ n z = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (σ₁ (blockFst z) (blockSnd z)) 0 0
        (Real.sqrt (n : ℝ) • σ₂ (blockFst z) (blockSnd z))) := by rfl

private lemma slowFastBlockVol_inl_inl {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) (i : Fin d) (j' : Fin d') :
    slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j')) =
      σ₁ (blockFst z) (blockSnd z) i j' := by simp [slowFastBlockVol_apply]

private lemma slowFastBlockVol_inl_inr {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) (i : Fin d) (b' : Fin m') :
    slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr b')) = 0 := by
  simp [slowFastBlockVol_apply]

private lemma slowFastBlockVol_inr_inl {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) (a : Fin m) (j' : Fin d') :
    slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl j')) = 0 := by
  simp [slowFastBlockVol_apply]

private lemma slowFastBlockVol_inr_inr {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) (a : Fin m) (b' : Fin m') :
    slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b')) =
      Real.sqrt (n : ℝ) * σ₂ (blockFst z) (blockSnd z) a b' := by simp [slowFastBlockVol_apply]

/-- Block-diagonal $(d+m)$-dimensional diffusion tensor (`main.tex:912-915`):
$M_n(z) = \mathrm{diag}\bigl(\sigma_1\sigma_1^\top,\, n\,\sigma_2\sigma_2^\top\bigr)$. -/
theorem diffusionMatrix_slowFastBlockVol {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) :
    diffusionMatrix (slowFastBlockVol σ₁ σ₂ n) z =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks
          (σ₁ (blockFst z) (blockSnd z) * (σ₁ (blockFst z) (blockSnd z)).transpose) 0 0
          ((n : ℝ) • (σ₂ (blockFst z) (blockSnd z) *
            (σ₂ (blockFst z) (blockSnd z)).transpose))) := by
  rw [diffusionMatrix_apply, slowFastBlockVol_apply, Matrix.transpose_reindex,
    Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.reindex_apply,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  congr 1
  simp only [Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero,
    Real.mul_self_sqrt (Nat.cast_nonneg n)]

private lemma blockMatrix_mulVec {d m d' m' : ℕ}
    (A : Matrix (Fin d) (Fin d') ℝ) (B : Matrix (Fin m) (Fin m') ℝ) (v : Fin (d' + m') → ℝ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B) *ᵥ v =
      blockJoin (A *ᵥ blockFst v) (B *ᵥ blockSnd v) := by
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
  have hv : v ∘ finSumFinEquiv = Sum.elim (blockFst v) (blockSnd v) := by
    ext (i | a) <;> simp [blockFst_apply, blockSnd_apply]
  simp only [Equiv.symm_symm]
  rw [hv, Matrix.fromBlocks_mulVec]; simp only [Matrix.zero_mulVec, add_zero, zero_add]; rfl

/-- Uniform ellipticity of `slowFastBlockVol` for every `0 < n` when $\sigma_1\sigma_1^\top$ and
$\sigma_2\sigma_2^\top$ satisfy uniform quadratic lower bounds. -/
theorem isUniformlyElliptic_slowFastBlockVol {d m d' m' : ℕ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {n : ℕ} (hn : 0 < n) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hbd₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (hbd₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η)) :
    IsUniformlyElliptic (slowFastBlockVol σ₁ σ₂ n) := by
  rw [isUniformlyElliptic_iff]; refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun z ζ ↦ ?_⟩
  rw [diffusionMatrix_slowFastBlockVol, blockMatrix_mulVec]
  have hζ_dot : ∀ w₁ w₂, dotProduct ζ (blockJoin w₁ w₂) =
      dotProduct (blockFst ζ) w₁ + dotProduct (blockSnd ζ) w₂ := fun w₁ w₂ ↦ by
    simp only [dotProduct, sum_fin_add_eq (fun k ↦ ζ k * blockJoin w₁ w₂ k),
      blockJoin_inl, blockJoin_inr, blockFst_apply, blockSnd_apply]
  rw [hζ_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum : (∑ k : Fin (d + m), ζ k ^ 2) =
      (∑ i : Fin d, blockFst ζ i ^ 2) + (∑ a : Fin m, blockSnd ζ a ^ 2) := by
    simpa [blockFst_apply, blockSnd_apply] using sum_fin_add_eq (fun k ↦ ζ k ^ 2)
  have h1 := hbd₁ (blockFst z) (blockSnd z) (blockFst ζ)
  have h2 := hbd₂ (blockFst z) (blockSnd z) (blockSnd ζ)
  have h2_nn : 0 ≤ dotProduct (blockSnd ζ) ((σ₂ (blockFst z) (blockSnd z) *
      (σ₂ (blockFst z) (blockSnd z)).transpose) *ᵥ blockSnd ζ) :=
    le_trans (mul_nonneg hc₂.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) h2
  have h2n := h2.trans (le_mul_of_one_le_left h2_nn (Nat.one_le_cast.mpr hn : (1 : ℝ) ≤ n))
  have hm1 : min c₁ c₂ * ∑ i : Fin d, blockFst ζ i ^ 2 ≤ c₁ * ∑ i : Fin d, blockFst ζ i ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hm2 : min c₁ c₂ * ∑ a : Fin m, blockSnd ζ a ^ 2 ≤ c₂ * ∑ a : Fin m, blockSnd ζ a ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [hsum, mul_add]; linarith

/-- Block decomposition (`main.tex:919-922`) of the row-wise Euclidean divergence of
`diffusionMatrix (slowFastBlockVol σ₁ σ₂ n)`. -/
theorem euclideanRowDiv_diffusionMatrix_slowFastBlockVol_split {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    blockFst (euclideanRowDiv (diffusionMatrix (slowFastBlockVol σ₁ σ₂ n)) (blockJoin x y)) =
        euclideanRowDiv (diffusionMatrix (fun x' ↦ σ₁ x' y)) x ∧
      blockSnd (euclideanRowDiv (diffusionMatrix (slowFastBlockVol σ₁ σ₂ n)) (blockJoin x y)) =
        (n : ℝ) • euclideanRowDiv (diffusionMatrix (fun y' ↦ σ₂ x y')) y := by
  constructor
  · ext i; rw [blockFst_apply, euclideanRowDiv_apply, euclideanRowDiv_apply, sum_fin_add_eq]
    have h1 : ∀ j : Fin d,
        coordPartial (finSumFinEquiv (Sum.inl j)) (fun w ↦
          diffusionMatrix (slowFastBlockVol σ₁ σ₂ n) w
            (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j))) (blockJoin x y) =
          coordPartial j (fun x' ↦ diffusionMatrix (fun x'' ↦ σ₁ x'' y) x' i j) x :=
      fun j ↦ coordPartial_inl_eq _ _ x y j fun x' ↦ by
        rw [diffusionMatrix_slowFastBlockVol]; simp [diffusionMatrix_apply]
    have h2 : ∀ b : Fin m,
        coordPartial (finSumFinEquiv (Sum.inr b)) (fun w ↦
          diffusionMatrix (slowFastBlockVol σ₁ σ₂ n) w
            (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr b))) (blockJoin x y) = 0 :=
      fun b ↦ coordPartial_inr_zero _ x y b fun y' ↦ by
        rw [diffusionMatrix_slowFastBlockVol]; simp
    simp_rw [h1, h2, Finset.sum_const_zero, add_zero]
  · ext a
    rw [blockSnd_apply, Pi.smul_apply, smul_eq_mul, euclideanRowDiv_apply,
      euclideanRowDiv_apply, Finset.mul_sum, sum_fin_add_eq]
    have h1 : ∀ j : Fin d,
        coordPartial (finSumFinEquiv (Sum.inl j)) (fun w ↦
          diffusionMatrix (slowFastBlockVol σ₁ σ₂ n) w
            (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inl j))) (blockJoin x y) = 0 :=
      fun j ↦ coordPartial_inl_zero _ x y j fun x' ↦ by
        rw [diffusionMatrix_slowFastBlockVol]; simp
    have h2 : ∀ b : Fin m,
        coordPartial (finSumFinEquiv (Sum.inr b)) (fun w ↦
          diffusionMatrix (slowFastBlockVol σ₁ σ₂ n) w
            (finSumFinEquiv (Sum.inr a)) (finSumFinEquiv (Sum.inr b))) (blockJoin x y) =
          (n : ℝ) * coordPartial b (fun y' ↦ diffusionMatrix (fun y'' ↦ σ₂ x y'') y' a b) y :=
      fun b ↦ coordPartial_inr_mul_eq _ (n : ℝ) _ x y b fun y' ↦ by
        rw [diffusionMatrix_slowFastBlockVol]; simp [diffusionMatrix_apply, smul_eq_mul]
    simp_rw [h1, h2, Finset.sum_const_zero, zero_add]

/-- Block decomposition (`main.tex:928-931`) of the row-wise Euclidean divergence of
`(slowFastBlockVol σ₁ σ₂ n)ᵀ`. -/
theorem euclideanRowDiv_transpose_slowFastBlockVol_split {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    blockFst (euclideanRowDiv (fun w ↦ (slowFastBlockVol σ₁ σ₂ n w).transpose) (blockJoin x y)) =
        euclideanRowDiv (fun x' ↦ (σ₁ x' y).transpose) x ∧
      blockSnd (euclideanRowDiv (fun w ↦ (slowFastBlockVol σ₁ σ₂ n w).transpose)
          (blockJoin x y)) =
        Real.sqrt (n : ℝ) • euclideanRowDiv (fun y' ↦ (σ₂ x y').transpose) y := by
  constructor
  · ext i'; rw [blockFst_apply, euclideanRowDiv_apply, euclideanRowDiv_apply, sum_fin_add_eq]
    have h1 : ∀ j : Fin d,
        coordPartial (finSumFinEquiv (Sum.inl j)) (fun w ↦
          (slowFastBlockVol σ₁ σ₂ n w).transpose
            (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inl j))) (blockJoin x y) =
          coordPartial j (fun x' ↦ (σ₁ x' y).transpose i' j) x :=
      fun j ↦ coordPartial_inl_eq _ _ x y j fun x' ↦ by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, slowFastBlockVol_inl_inl]; simp
    have h2 : ∀ b : Fin m,
        coordPartial (finSumFinEquiv (Sum.inr b)) (fun w ↦
          (slowFastBlockVol σ₁ σ₂ n w).transpose
            (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inr b))) (blockJoin x y) = 0 :=
      fun b ↦ coordPartial_inr_zero _ x y b fun y' ↦ by
        rw [Matrix.transpose_apply, slowFastBlockVol_inr_inl]
    simp_rw [h1, h2, Finset.sum_const_zero, add_zero]
  · ext b'
    rw [blockSnd_apply, Pi.smul_apply, smul_eq_mul, euclideanRowDiv_apply,
      euclideanRowDiv_apply, Finset.mul_sum, sum_fin_add_eq]
    have h1 : ∀ j : Fin d,
        coordPartial (finSumFinEquiv (Sum.inl j)) (fun w ↦
          (slowFastBlockVol σ₁ σ₂ n w).transpose
            (finSumFinEquiv (Sum.inr b')) (finSumFinEquiv (Sum.inl j))) (blockJoin x y) = 0 :=
      fun j ↦ coordPartial_inl_zero _ x y j fun x' ↦ by
        rw [Matrix.transpose_apply, slowFastBlockVol_inl_inr]
    have h2 : ∀ b : Fin m,
        coordPartial (finSumFinEquiv (Sum.inr b)) (fun w ↦
          (slowFastBlockVol σ₁ σ₂ n w).transpose
            (finSumFinEquiv (Sum.inr b')) (finSumFinEquiv (Sum.inr b))) (blockJoin x y) =
          Real.sqrt (n : ℝ) * coordPartial b (fun y' ↦ (σ₂ x y').transpose b' b) y :=
      fun b ↦ coordPartial_inr_mul_eq _ (Real.sqrt (n : ℝ)) _ x y b fun y' ↦ by
        rw [Matrix.transpose_apply, Matrix.transpose_apply, slowFastBlockVol_inr_inr]; simp
    simp_rw [h1, h2, Finset.sum_const_zero, zero_add]

/-- Equivalent Itô drift of the $(d+m)$-dim slow-fast Klimontovich SDE (`main.tex:892-893`). -/
noncomputable def slowFastBlockDrift {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) : (Fin (d + m) → ℝ) → Fin (d + m) → ℝ :=
  langevinLambdaDrift 1 V (slowFastBlockVol σ₁ σ₂ n)

/-- Definitional function equality for `slowFastBlockDrift`. -/
theorem slowFastBlockDrift_def {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ) (n : ℕ) :
    slowFastBlockDrift V σ₁ σ₂ n = langevinLambdaDrift 1 V (slowFastBlockVol σ₁ σ₂ n) := by rfl

/-- Pointwise evaluation of `slowFastBlockDrift`. -/
@[simp, grind =] theorem slowFastBlockDrift_apply {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (z : Fin (d + m) → ℝ) :
    slowFastBlockDrift V σ₁ σ₂ n z =
      langevinLambdaDrift 1 V (slowFastBlockVol σ₁ σ₂ n) z := by rfl

/-- Infinitesimal generator of the $(d+m)$-dim slow-fast Klimontovich SDE (`main.tex:908`). -/
noncomputable def slowFastBlockGenerator {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) : ((Fin (d + m) → ℝ) → ℝ) → (Fin (d + m) → ℝ) → ℝ :=
  langevinLambdaGenerator 1 V (slowFastBlockVol σ₁ σ₂ n)

/-- Definitional function equality for `slowFastBlockGenerator`. -/
theorem slowFastBlockGenerator_def {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (f : (Fin (d + m) → ℝ) → ℝ) :
    slowFastBlockGenerator V σ₁ σ₂ n f =
      langevinLambdaGenerator 1 V (slowFastBlockVol σ₁ σ₂ n) f := by rfl

/-- Pointwise evaluation of `slowFastBlockGenerator`. -/
@[simp, grind =] theorem slowFastBlockGenerator_apply {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (f : (Fin (d + m) → ℝ) → ℝ) (z : Fin (d + m) → ℝ) :
    slowFastBlockGenerator V σ₁ σ₂ n f z =
      langevinLambdaGenerator 1 V (slowFastBlockVol σ₁ σ₂ n) f z := by rfl

/-- `slowFastBlockGenerator` annihilates constant observables. -/
@[simp] theorem slowFastBlockGenerator_const {d m d' m' : ℕ} (V : (Fin (d + m) → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    (n : ℕ) (c : ℝ) : slowFastBlockGenerator V σ₁ σ₂ n (fun _ ↦ c) = 0 :=
  langevinLambdaGenerator_const 1 V (slowFastBlockVol σ₁ σ₂ n) c

/-- Pointwise equivalence between the $(d+m)$-dimensional Klimontovich flat-Gibbs condition for
`slowFastBlockVol σ₁ σ₂ n` at `blockJoin x y` and the component-wise conditions for $\sigma_1$ and
$\sigma_2$ (when `0 < n`). -/
theorem flatGibbsReversibilityCondition_slowFastBlockVol_iff {d m d' m' : ℕ}
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ)
    {n : ℕ} (hn : 0 < n) (x : Fin d → ℝ) (y : Fin m → ℝ) :
    flatGibbsReversibilityCondition 1 (slowFastBlockVol σ₁ σ₂ n) (blockJoin x y) ↔
      flatGibbsReversibilityCondition 1 (fun x' ↦ σ₁ x' y) x ∧
        flatGibbsReversibilityCondition 1 (fun y' ↦ σ₂ x y') y := by
  have hdivM := euclideanRowDiv_diffusionMatrix_slowFastBlockVol_split σ₁ σ₂ n x y
  have hdivσT := euclideanRowDiv_transpose_slowFastBlockVol_split σ₁ σ₂ n x y
  have hmul : slowFastBlockVol σ₁ σ₂ n (blockJoin x y) *ᵥ
        euclideanRowDiv (fun w ↦ (slowFastBlockVol σ₁ σ₂ n w).transpose) (blockJoin x y) =
      blockJoin (σ₁ x y *ᵥ euclideanRowDiv (fun x' ↦ (σ₁ x' y).transpose) x)
        ((n : ℝ) • (σ₂ x y *ᵥ euclideanRowDiv (fun y' ↦ (σ₂ x y').transpose) y)) := by
    rw [slowFastBlockVol_apply, blockFst_blockJoin, blockSnd_blockJoin, blockMatrix_mulVec,
      hdivσT.1, hdivσT.2, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hblock_eq : ∀ u v : Fin (d + m) → ℝ,
      u = v ↔ blockFst u = blockFst v ∧ blockSnd u = blockSnd v := fun u v ↦
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ ↦ by
      rw [← blockJoin_blockFst_blockSnd u, ← blockJoin_blockFst_blockSnd v, h1, h2]⟩
  rw [flatGibbsReversibilityCondition_klimontovich_iff,
    flatGibbsReversibilityCondition_klimontovich_iff,
    flatGibbsReversibilityCondition_klimontovich_iff, hmul, hblock_eq]
  have hfst : blockFst ((2 : ℝ) • blockJoin
      (σ₁ x y *ᵥ euclideanRowDiv (fun x' ↦ (σ₁ x' y).transpose) x)
      ((n : ℝ) • (σ₂ x y *ᵥ euclideanRowDiv (fun y' ↦ (σ₂ x y').transpose) y))) =
      (2 : ℝ) • (σ₁ x y *ᵥ euclideanRowDiv (fun x' ↦ (σ₁ x' y).transpose) x) := by
    ext i; simp only [blockFst_apply, Pi.smul_apply, smul_eq_mul, blockJoin_inl]
  have hsnd : blockSnd ((2 : ℝ) • blockJoin
      (σ₁ x y *ᵥ euclideanRowDiv (fun x' ↦ (σ₁ x' y).transpose) x)
      ((n : ℝ) • (σ₂ x y *ᵥ euclideanRowDiv (fun y' ↦ (σ₂ x y').transpose) y))) =
      (n : ℝ) • ((2 : ℝ) • (σ₂ x y *ᵥ euclideanRowDiv (fun y' ↦ (σ₂ x y').transpose) y)) := by
    ext a; simp only [blockSnd_apply, Pi.smul_apply, smul_eq_mul, blockJoin_inr]; ring
  rw [hdivM.1, hdivM.2, hfst, hsnd]
  exact and_congr_right fun _ ↦ smul_right_inj (Nat.cast_ne_zero.mpr hn.ne')

/-- Sharp repair of Proposition at `main.tex:897-934`: for `0 < Z_V`, `0 < n`, `ContDiff ℝ 1 V`,
and entrywise $C^1$ block volatilities $\sigma_1, \sigma_2$, reversibility of
`slowFastBlockGenerator V σ₁ σ₂ n` on $C_c^\infty(\mathbb{R}^{d+m})$ with respect to
`flatGibbsMeasure Z_V V` holds if and only if $\sigma_1(\cdot, \mathbf{y})$ and
$\sigma_2(\mathbf{x}, \cdot)$ satisfy the Euclidean flat-Gibbs Klimontovich conditions
everywhere. -/
theorem isReversibleFor_slowFastBlockGenerator_flatGibbs_iff {d m d' m' : ℕ} {Z_V : ℝ}
    (hZ : 0 < Z_V) {V : (Fin (d + m) → ℝ) → ℝ} (hV : ContDiff ℝ 1 V)
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    (hσ₁ : ∀ (i : Fin d) (j' : Fin d'),
      ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hσ₂ : ∀ (a : Fin m) (b' : Fin m'),
      ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
    {n : ℕ} (hn : 0 < n) :
    IsReversibleFor (slowFastBlockGenerator V σ₁ σ₂ n) (smoothCompactSupport (d + m))
        (flatGibbsMeasure Z_V V) ↔
      (∀ x y, flatGibbsReversibilityCondition 1 (fun x' ↦ σ₁ x' y) x) ∧
        (∀ x y, flatGibbsReversibilityCondition 1 (fun y' ↦ σ₂ x y') y) := by
  have hσ_c1 : ∀ (k : Fin (d + m)) (l : Fin (d' + m')),
      ContDiff ℝ 1 (fun z ↦ slowFastBlockVol σ₁ σ₂ n z k l) := fun k l ↦ by
    obtain ⟨sk, rfl⟩ := finSumFinEquiv.surjective k
    obtain ⟨sl, rfl⟩ := finSumFinEquiv.surjective l
    rcases sk with i | a <;> rcases sl with j' | b'
    · rw [funext fun z ↦ slowFastBlockVol_inl_inl σ₁ σ₂ n z i j']
      exact (hσ₁ i j').comp (contDiff_blockFst.prodMk contDiff_blockSnd)
    · rw [funext fun z ↦ slowFastBlockVol_inl_inr σ₁ σ₂ n z i b']; exact contDiff_const
    · rw [funext fun z ↦ slowFastBlockVol_inr_inl σ₁ σ₂ n z a j']; exact contDiff_const
    · rw [funext fun z ↦ slowFastBlockVol_inr_inr σ₁ σ₂ n z a b']
      exact contDiff_const.mul ((hσ₂ a b').comp (contDiff_blockFst.prodMk contDiff_blockSnd))
  rw [funext (slowFastBlockGenerator_def V σ₁ σ₂ n),
    isReversibleFor_langevinLambdaGenerator_flatGibbs_iff 1 hZ hV hσ_c1]
  refine ⟨fun h ↦ ⟨fun x y ↦ ((flatGibbsReversibilityCondition_slowFastBlockVol_iff
      σ₁ σ₂ hn x y).mp (h (blockJoin x y))).1,
    fun x y ↦ ((flatGibbsReversibilityCondition_slowFastBlockVol_iff
      σ₁ σ₂ hn x y).mp (h (blockJoin x y))).2⟩,
    fun ⟨h1, h2⟩ z ↦ by
      rw [← blockJoin_blockFst_blockSnd z]
      exact (flatGibbsReversibilityCondition_slowFastBlockVol_iff σ₁ σ₂ hn
        (blockFst z) (blockSnd z)).mpr ⟨h1 _ _, h2 _ _⟩⟩

/-- Case-1 disproof of `main.tex:902, 933`: on the smooth uniformly elliptic 2D block system
($d = m = 1$) with $V(z) = \frac{1}{2}(z_0^2 + z_1^2)$, $\sigma_1(x, y) = [2 + \sin(x_0)]$,
$\sigma_2(x, y) = [1]$, for every $n \ge 1$, `slowFastBlockVol σ₁ σ₂ n` is $C^\infty$ and
uniformly elliptic, `slowFastBlockGenerator V σ₁ σ₂ n` IS reversible on $C_c^\infty(\mathbb{R}^2)$
with respect to `flatGibbsMeasure 1 V`, yet `gibbsReversibilityCondition 1 (fun x' ↦ σ₁ x' 0) 0`
fails. -/
theorem not_slowFastBlock_flatGibbs_implies_gibbsReversibilityCondition (n : ℕ) (hn : 1 ≤ n) :
    let V : (Fin (1 + 1) → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin 2, z i ^ 2
    let σ₁ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ :=
      fun x _ ↦ !![2 + Real.sin (x 0)]
    let σ₂ : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ !![1]
    (∀ i j : Fin 2, ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ slowFastBlockVol σ₁ σ₂ n z i j)) ∧
      IsUniformlyElliptic (slowFastBlockVol σ₁ σ₂ n) ∧
      IsReversibleFor (slowFastBlockGenerator V σ₁ σ₂ n) (smoothCompactSupport 2)
        (flatGibbsMeasure 1 V) ∧
      ¬ gibbsReversibilityCondition 1 (fun x' ↦ σ₁ x' 0) 0 := by
  intro V σ₁ σ₂
  have hσ₁_smooth : ∀ i j : Fin 1, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ σ₁ p.1 p.2 i j) := fun i j ↦ by
    fin_cases i; fin_cases j
    change ContDiff ℝ (⊤ : ℕ∞) fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ 2 + Real.sin (p.1 0)
    exact contDiff_const.add
      (Real.contDiff_sin.comp ((contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) 0).comp contDiff_fst))
  have hσ₂_smooth : ∀ a b : Fin 1, ContDiff ℝ (⊤ : ℕ∞)
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ σ₂ p.1 p.2 a b) := fun a b ↦ by
    fin_cases a; fin_cases b; exact contDiff_const
  have hblock_smooth : ∀ i j : Fin 2,
      ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ slowFastBlockVol σ₁ σ₂ n z i j) := fun i j ↦ by
    have h00 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 0 0) := by
      rw [show (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 0 0) =
          fun z ↦ 2 + Real.sin (z 0) from funext fun z ↦ by
        change slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inl 0))
          (finSumFinEquiv (Sum.inl 0)) = _
        rw [slowFastBlockVol_inl_inl]
        change 2 + Real.sin (z (finSumFinEquiv (m := 1) (n := 1) (Sum.inl 0))) =
          2 + Real.sin (z 0)
        rfl]
      exact contDiff_const.add (Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0))
    have h01 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 0 1) := by
      rw [show (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 0 1) = fun _ ↦ 0 from
        funext fun z ↦ slowFastBlockVol_inl_inr σ₁ σ₂ n z 0 0]; exact contDiff_const
    have h10 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 1 0) := by
      rw [show (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 1 0) = fun _ ↦ 0 from
        funext fun z ↦ slowFastBlockVol_inr_inl σ₁ σ₂ n z 0 0]; exact contDiff_const
    have h11 : ContDiff ℝ (⊤ : ℕ∞) (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 1 1) := by
      rw [show (fun z : Fin 2 → ℝ ↦ slowFastBlockVol σ₁ σ₂ n z 1 1) =
          fun _ ↦ Real.sqrt (n : ℝ) from funext fun z ↦ by
        change slowFastBlockVol σ₁ σ₂ n z (finSumFinEquiv (Sum.inr 0))
          (finSumFinEquiv (Sum.inr 0)) = _
        rw [slowFastBlockVol_inr_inr]; simp [σ₂]]
      exact contDiff_const
    fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11]
  have hell : IsUniformlyElliptic (slowFastBlockVol σ₁ σ₂ n) := by
    refine isUniformlyElliptic_slowFastBlockVol (n := n) hn zero_lt_one zero_lt_one
      (fun x y ξ ↦ ?_) (fun x y η ↦ ?_)
    · have hsin : 1 ≤ 2 + Real.sin (x 0) := by linarith [Real.neg_one_le_sin (x 0)]
      have hs : 1 ≤ (2 + Real.sin (x 0)) ^ 2 := by nlinarith
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, σ₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        one_mul]
      nlinarith [sq_nonneg (ξ 0)]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.mul_apply,
        Matrix.transpose_apply, σ₂, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        one_mul, mul_one]; nlinarith
  have hV_c1 : ContDiff ℝ 1 V := by
    simpa [V, quadraticV_def] using (contDiff_quadraticV 2).of_le (by simp)
  have hrev : IsReversibleFor (slowFastBlockGenerator V σ₁ σ₂ n) (smoothCompactSupport 2)
      (flatGibbsMeasure 1 V) := by
    rw [isReversibleFor_slowFastBlockGenerator_flatGibbs_iff (Z_V := 1) zero_lt_one hV_c1
      (fun i j ↦ (hσ₁_smooth i j).of_le (by simp))
      (fun a b ↦ (hσ₂_smooth a b).of_le (by simp)) hn]
    refine ⟨fun x y ↦ flatGibbsReversibilityCondition_klimontovich_oneDim ?_,
      fun x y ↦ flatGibbsReversibilityCondition_klimontovich_oneDim ?_⟩
    · exact ((hσ₁_smooth 0 0).comp (contDiff_id.prodMk (contDiff_const (c := y)))).differentiable
        (by simp) x
    · exact ((hσ₂_smooth 0 0).comp ((contDiff_const (c := x)).prodMk contDiff_id)).differentiable
        (by simp) y
  have hnot : ¬ gibbsReversibilityCondition 1 (fun x' ↦ σ₁ x' 0) 0 := by
    simpa [σ₁, ← sinPerturbedVol1D_def] using
      not_gibbsReversibilityCondition_klimontovich_sinPerturbedVol1D.2.2.1
  exact ⟨hblock_smooth, hell, hrev, hnot⟩

/-! ### Section 4.4.3 & 4.5: Bochner matrix effective diffusion and square root -/

open scoped Matrix.Norms.Elementwise in
/-- Effective matrix-valued diffusion tensor (`main.tex:938, 952`), defined via the Bochner
integral over the fast variables:
$\bar{M}_1(\mathbf{x}) := Z_V(\mathbf{x})^{-1} \int_{\mathbb{R}^m} e^{-V(\mathbf{x},
\mathbf{y})}\,\sigma_1(\mathbf{x}, \mathbf{y})\,\sigma_1(\mathbf{x}, \mathbf{y})^\top\,
d\mathbf{y}$. -/
noncomputable def effectiveDiffMatrix {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (avgPartitionZ V x)⁻¹ •
    ∫ y : Fin m → ℝ, Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)

open scoped Matrix.Norms.Elementwise in
/-- Definitional function equality for `effectiveDiffMatrix`. -/
theorem effectiveDiffMatrix_def {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) :
    effectiveDiffMatrix V σ₁ = fun x ↦ (avgPartitionZ V x)⁻¹ •
      ∫ y : Fin m → ℝ, Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose) := by rfl

open scoped Matrix.Norms.Elementwise in
/-- Pointwise evaluation of `effectiveDiffMatrix`. -/
@[simp, grind =] theorem effectiveDiffMatrix_apply {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    effectiveDiffMatrix V σ₁ x = (avgPartitionZ V x)⁻¹ •
      ∫ y : Fin m → ℝ, Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose) := by rfl

section EffectiveDiffMatrixHelpers

open scoped Matrix.Norms.Elementwise

private noncomputable def matrixToPiCLE {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] (Fin d → Fin d → ℝ) :=
  { toFun := fun A i j ↦ A i j, invFun := Matrix.of, left_inv := fun _ ↦ rfl,
    right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    continuous_toFun := (Isometry.of_dist_eq fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, Matrix.norm_def]; rfl).continuous,
    continuous_invFun := (Isometry.of_dist_eq fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, Matrix.norm_def]; rfl).continuous }

private lemma matrixToPiCLE_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    matrixToPiCLE A i j = A i j := rfl

private noncomputable def matrixTransposeCLE {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ ≃L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  { toFun := Matrix.transpose, invFun := Matrix.transpose,
    left_inv := Matrix.transpose_transpose, right_inv := Matrix.transpose_transpose,
    map_add' := Matrix.transpose_add, map_smul' := Matrix.transpose_smul,
    continuous_toFun := (Isometry.of_dist_eq fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← Matrix.transpose_sub, Matrix.norm_transpose]).continuous,
    continuous_invFun := (Isometry.of_dist_eq fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← Matrix.transpose_sub, Matrix.norm_transpose]).continuous }

end EffectiveDiffMatrixHelpers

private lemma integrable_exp_mul_quadForm {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {x : Fin d → ℝ}
    (hint : ∀ i j : Fin d, Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume) (ξ : Fin d → ℝ) :
    Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) volume := by
  rw [show (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
        (ξ i * ξ j) * (Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) from
    funext fun y ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ (hint i j).const_mul _

open scoped Matrix.Norms.Elementwise in
/-- Entrywise evaluation of `effectiveDiffMatrix` under entrywise integrability. -/
theorem effectiveDiffMatrix_entry {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {x : Fin d → ℝ}
    (hint : ∀ i j : Fin d, Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    (i j : Fin d) :
    effectiveDiffMatrix V σ₁ x i j =
      (avgPartitionZ V x)⁻¹ *
        ∫ y : Fin m → ℝ, Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j := by
  let F : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun y ↦ Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)
  have hpi_ij : ∀ a b : Fin d, Integrable (fun y ↦ matrixToPiCLE (F y) a b) volume :=
    fun a b ↦ by simpa [F, matrixToPiCLE_apply, Matrix.smul_apply, smul_eq_mul] using hint a b
  have hpi : ∀ a : Fin d, Integrable (fun y ↦ matrixToPiCLE (F y) a) volume := fun a ↦
    integrable_pi_iff.mpr (hpi_ij a)
  have hcomm := (matrixToPiCLE (d := d)).integral_comp_comm (μ := volume) F
  have hval : (∫ y, F y) i j = ∫ y, F y i j := by
    have h1 : matrixToPiCLE (∫ y, F y) i j = (∫ y, matrixToPiCLE (F y)) i j :=
      congrFun (congrFun hcomm.symm i) j
    rw [eval_integral hpi i, eval_integral (hpi_ij i) j] at h1; exact h1
  rw [effectiveDiffMatrix_apply, Matrix.smul_apply, smul_eq_mul, hval]
  simp [F, Matrix.smul_apply, smul_eq_mul]

open scoped Matrix.Norms.Elementwise in
/-- Symmetry of the Bochner effective diffusion tensor `effectiveDiffMatrix V σ₁ x`. -/
theorem effectiveDiffMatrix_isSymm {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    (effectiveDiffMatrix V σ₁ x).IsSymm := by
  have hF_sym : ∀ y : Fin m → ℝ,
      matrixTransposeCLE (Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)) =
        Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose) := fun y ↦ by
    change (Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)).transpose = _
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]
  have hcomm := (matrixTransposeCLE (d := d)).integral_comp_comm (μ := volume)
    (fun y : Fin m → ℝ ↦ Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose))
  change (∫ y : Fin m → ℝ, matrixTransposeCLE (Real.exp (-V x y) •
      (σ₁ x y * (σ₁ x y).transpose))) =
    (∫ y : Fin m → ℝ, Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)).transpose at hcomm
  simp_rw [hF_sym] at hcomm
  rw [Matrix.IsSymm, effectiveDiffMatrix_apply, Matrix.transpose_smul, ← hcomm]

/-- Quadratic-form identity for `effectiveDiffMatrix` under entrywise integrability. -/
theorem dotProduct_effectiveDiffMatrix_mulVec {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {x : Fin d → ℝ}
    (hint : ∀ i j : Fin d, Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    (ξ : Fin d → ℝ) :
    dotProduct ξ (effectiveDiffMatrix V σ₁ x *ᵥ ξ) =
      (avgPartitionZ V x)⁻¹ * ∫ y : Fin m → ℝ,
        Real.exp (-V x y) * dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ) := by
  rw [show (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) =
      fun y ↦ ∑ i : Fin d, ∑ j : Fin d,
        (ξ i * ξ j) * (Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) from
    funext fun y ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hint i j).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦ (hint _ j).const_mul _, integral_const_mul]
  simp only [dotProduct, Matrix.mulVec, effectiveDiffMatrix_entry hint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

open scoped Matrix.Norms.Elementwise in
/-- Positive semidefiniteness of `effectiveDiffMatrix V σ₁ x`. -/
theorem effectiveDiffMatrix_posSemidef {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    (effectiveDiffMatrix V σ₁ x).PosSemidef := by
  by_cases hint : ∀ i j : Fin d, Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨effectiveDiffMatrix_isSymm V σ₁ x, fun ξ ↦ ?_⟩
    rw [star_trivial, dotProduct_effectiveDiffMatrix_mulVec hint]
    exact mul_nonneg (inv_nonneg.mpr (avgPartitionZ_nonneg V x)) (integral_nonneg fun y ↦
      mul_nonneg (Real.exp_pos _).le (by
        simpa [star_trivial, diffusionMatrix_apply] using
          (diffusionMatrix_posSemidef (fun _ : Fin d → ℝ ↦ σ₁ x y) 0).dotProduct_mulVec_nonneg ξ))
  · let F : (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
      fun y ↦ Real.exp (-V x y) • (σ₁ x y * (σ₁ x y).transpose)
    have hnot : ¬ Integrable (fun y ↦ matrixToPiCLE (F y)) volume := fun h ↦
      hint fun i j ↦ by
        simpa [F, matrixToPiCLE_apply, Matrix.smul_apply, smul_eq_mul] using
          integrable_pi_iff.mp (integrable_pi_iff.mp h i) j
    have hcomm := (matrixToPiCLE (d := d)).integral_comp_comm (μ := volume) F
    have hpi0 := hcomm.symm.trans (integral_undef hnot)
    rw [show effectiveDiffMatrix V σ₁ x = 0 by
      rw [effectiveDiffMatrix_apply,
        show (∫ y, F y) = 0 from matrixToPiCLE.injective (hpi0.trans matrixToPiCLE.map_zero.symm),
        smul_zero]]
    exact Matrix.PosSemidef.zero

/-- Positive definiteness of `effectiveDiffMatrix V σ₁ x` under positive `avgPartitionZ V x`,
continuity, entrywise integrability, and pointwise positive definiteness of
$\sigma_1(x, y)\sigma_1(x, y)^\top$. -/
theorem effectiveDiffMatrix_posDef {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {x : Fin d → ℝ}
    (hZ : 0 < avgPartitionZ V x) (hV_cont : Continuous (fun y : Fin m → ℝ ↦ V x y))
    (hσ_cont : ∀ (i : Fin d) (j' : Fin d'), Continuous (fun y : Fin m → ℝ ↦ σ₁ x y i j'))
    (hint : ∀ i j : Fin d, Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    (hpos : ∀ (y : Fin m → ℝ) (ξ : Fin d → ℝ), ξ ≠ 0 →
      0 < dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) :
    (effectiveDiffMatrix V σ₁ x).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨effectiveDiffMatrix_isSymm V σ₁ x, fun ξ hξ ↦ ?_⟩
  rw [star_trivial, dotProduct_effectiveDiffMatrix_mulVec hint]
  refine mul_pos (inv_pos.mpr hZ) ?_
  have hcont_m : ∀ i j : Fin d,
      Continuous (fun y : Fin m → ℝ ↦ (σ₁ x y * (σ₁ x y).transpose) i j) := fun i j ↦ by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun k _ ↦ (hσ_cont i k).mul (hσ_cont j k)
  have hcont : Continuous (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) := by
    refine (Real.continuous_exp.comp hV_cont.neg).mul ?_
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (continuous_finsetSum _ fun j _ ↦ (hcont_m i j).mul continuous_const)
  refine integral_pos_of_integrable_nonneg_ne_zero hcont (integrable_exp_mul_quadForm hint ξ)
    (fun y ↦ mul_nonneg (Real.exp_pos _).le (by
      simpa [star_trivial, diffusionMatrix_apply] using
        (diffusionMatrix_posSemidef (fun _ : Fin d → ℝ ↦ σ₁ x y) 0).dotProduct_mulVec_nonneg ξ))
    (x := 0) (mul_pos (Real.exp_pos _) (hpos 0 ξ hξ)).ne'

/-- Uniform ellipticity lower bound for `effectiveDiffMatrix V σ₁` (`main.tex:938`). -/
theorem effectiveDiffMatrix_uniformElliptic {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {C : ℝ}
    (hZ_pos : ∀ x : Fin d → ℝ, 0 < avgPartitionZ V x)
    (hZ_int : ∀ x : Fin d → ℝ, Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y)) volume)
    (hint : ∀ (x : Fin d → ℝ) (i j : Fin d), Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    (hell : ∀ (x : Fin d → ℝ) (y : Fin m → ℝ) (ξ : Fin d → ℝ),
      C * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (x ξ : Fin d → ℝ) :
    C * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ (effectiveDiffMatrix V σ₁ x *ᵥ ξ) := by
  rw [dotProduct_effectiveDiffMatrix_mulVec (hint x)]
  have hmono := integral_mono ((hZ_int x).mul_const _) (integrable_exp_mul_quadForm (hint x) ξ)
    fun y ↦ mul_le_mul_of_nonneg_left (hell x y ξ) (Real.exp_pos _).le
  rw [integral_mul_const, ← avgPartitionZ_apply V x] at hmono
  have hle := mul_le_mul_of_nonneg_left hmono (inv_pos.mpr (hZ_pos x)).le
  rwa [← mul_assoc, inv_mul_cancel₀ (hZ_pos x).ne', one_mul] at hle

open scoped MatrixOrder in
/-- Symmetric positive-semidefinite square root of `effectiveDiffMatrix` (`main.tex:950-952`). -/
noncomputable def effectiveSqrtMatrix {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ)
    (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt (effectiveDiffMatrix V σ₁ x)

open scoped MatrixOrder in
/-- Definitional function equality for `effectiveSqrtMatrix`. -/
theorem effectiveSqrtMatrix_def {d m d' : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) :
    effectiveSqrtMatrix V σ₁ = fun x ↦ CFC.sqrt (effectiveDiffMatrix V σ₁ x) := by rfl

open scoped MatrixOrder in
/-- Pointwise evaluation of `effectiveSqrtMatrix`. -/
@[simp, grind =] theorem effectiveSqrtMatrix_apply {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    effectiveSqrtMatrix V σ₁ x = CFC.sqrt (effectiveDiffMatrix V σ₁ x) := by rfl

open scoped MatrixOrder in
/-- Symmetry of `effectiveSqrtMatrix V σ₁ x`. -/
theorem effectiveSqrtMatrix_isSymm {d m d' : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    (effectiveSqrtMatrix V σ₁ x).IsSymm := by
  rw [effectiveSqrtMatrix_apply, Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)).isHermitian.eq

open scoped MatrixOrder in
/-- Exact Bochner factorization (`main.tex:952`):
$\bar{\sigma}_1(\mathbf{x})\,\bar{\sigma}_1(\mathbf{x})^\top = \bar{M}_1(\mathbf{x})$. -/
theorem effectiveSqrtMatrix_mul_transpose_self {d m d' : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ) (x : Fin d → ℝ) :
    effectiveSqrtMatrix V σ₁ x * (effectiveSqrtMatrix V σ₁ x).transpose =
      effectiveDiffMatrix V σ₁ x := by
  rw [effectiveSqrtMatrix_apply]
  exact (effectiveDiffMatrix_posSemidef V σ₁ x).sqrt_mul_transpose_sqrt

/-- `effectiveSqrtMatrix` is uniformly elliptic whenever $\sigma_1\sigma_1^\top$ satisfies a
uniform positive quadratic lower bound and `avgPartitionZ` is positive and integrable. -/
theorem isUniformlyElliptic_effectiveSqrtMatrix {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {C : ℝ} (hC : 0 < C)
    (hZ_pos : ∀ x : Fin d → ℝ, 0 < avgPartitionZ V x)
    (hZ_int : ∀ x : Fin d → ℝ, Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y)) volume)
    (hint : ∀ (x : Fin d → ℝ) (i j : Fin d), Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
    (hell : ∀ (x : Fin d → ℝ) (y : Fin m → ℝ) (ξ : Fin d → ℝ),
      C * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ)) :
    IsUniformlyElliptic (effectiveSqrtMatrix V σ₁) := by
  rw [isUniformlyElliptic_iff]; refine ⟨C, hC, fun x ξ ↦ ?_⟩
  rw [diffusionMatrix_apply, effectiveSqrtMatrix_mul_transpose_self]
  exact effectiveDiffMatrix_uniformElliptic hZ_pos hZ_int hint hell x ξ

/-- Compatibility with `OrthogonalAveraging.diffusionMatrix_effectiveOrthogonalSigma_eq_integral`:
when $\sigma_1(\mathbf{x}, \mathbf{y}) = U\,\Lambda(\mathbf{x}, \mathbf{y})\,U^\top$ with
$U \in \mathrm{O}(d)$, `effectiveDiffMatrix V (diagOrthogonalMatrix U Λ) x` agrees with
`diffusionMatrix (effectiveOrthogonalSigma V U Λ) x`. -/
theorem effectiveDiffMatrix_diagOrthogonal_eq {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Λ : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (x : Fin d → ℝ)
    (hint : ∀ ℓ : Fin d,
      Integrable (fun y : Fin m → ℝ ↦ Λ x y ℓ ^ 2 * Real.exp (-V x y)) volume) :
    effectiveDiffMatrix V (diagOrthogonalMatrix U Λ) x =
      effectiveOrthogonalSigma V U Λ x * (effectiveOrthogonalSigma V U Λ x).transpose := by
  rw [effectiveDiffMatrix_apply,
    diffusionMatrix_effectiveOrthogonalSigma_eq_integral V hU Λ x hint]

/-! ### Section 4.4.4: Higher-dimensional confining potentials, Gibbs measures, and lift -/

/-- Standing confining and fast-marginal normalization assumption for
$V : \mathbb{R}^d \times \mathbb{R}^m \to \mathbb{R}$. -/
def IsHigherDimConfining {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) ∧
    (∀ β : ℝ, 0 < β →
      Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-β * V p.1 p.2))
        (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ)))) ∧
    (∀ x : Fin d → ℝ,
      Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y)) (volume : Measure (Fin m → ℝ)))

/-- Definitional proposition equality for `IsHigherDimConfining`. -/
theorem isHigherDimConfining_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) :
    IsHigherDimConfining V =
      (ContDiff ℝ 2 (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) ∧
        (∀ β : ℝ, 0 < β →
          Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-β * V p.1 p.2))
            (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ)))) ∧
        (∀ x : Fin d → ℝ,
          Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y))
            (volume : Measure (Fin m → ℝ)))) := by rfl

/-- Logical characterization of `IsHigherDimConfining`. -/
@[simp, grind =] theorem isHigherDimConfining_iff {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) :
    IsHigherDimConfining V ↔
      ContDiff ℝ 2 (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) ∧
        (∀ β : ℝ, 0 < β →
          Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-β * V p.1 p.2))
            (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ)))) ∧
        (∀ x : Fin d → ℝ,
          Integrable (fun y : Fin m → ℝ ↦ Real.exp (-V x y))
            (volume : Measure (Fin m → ℝ))) := by rfl

/-- Under `IsHigherDimConfining V`, the global partition function $Z_{V,\beta}$ is positive. -/
theorem IsHigherDimConfining.globalPartitionZ_pos {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) {β : ℝ} (hβ : 0 < β) :
    0 < ∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-β * V p.1 p.2) := by
  rw [isHigherDimConfining_iff] at hV
  exact integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp (continuous_const.mul hV.1.continuous)) (hV.2.1 β hβ)
    (fun _ ↦ (Real.exp_pos _).le) (x := (0, 0)) (Real.exp_pos _).ne'

/-- Under `IsHigherDimConfining V`, $Z_V(\mathbf{x}) > 0$ for every $\mathbf{x} \in \mathbb{R}^d$.
-/
theorem IsHigherDimConfining.avgPartitionZ_pos {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (x : Fin d → ℝ) :
    0 < avgPartitionZ V x := by
  rw [isHigherDimConfining_iff] at hV; rw [avgPartitionZ_apply]
  exact integral_pos_of_integrable_nonneg_ne_zero
    (Real.continuous_exp.comp (hV.1.continuous.comp (continuous_const.prodMk continuous_id)).neg)
    (hV.2.2 x) (fun _ ↦ (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'

/-- The harmonic quadratic potential $V(\mathbf{x}, \mathbf{y}) = \frac{1}{2}(\sum_i x_i^2 +
\sum_a y_a^2)$ satisfies `IsHigherDimConfining` in every dimension pair $(d, m)$. -/
theorem isHigherDimConfining_quadratic (d m : ℕ) :
    IsHigherDimConfining (fun (x : Fin d → ℝ) (y : Fin m → ℝ) ↦
      (1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ a : Fin m, y a ^ 2)) := by
  rw [isHigherDimConfining_iff]
  refine ⟨contDiff_const.mul ((ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).comp contDiff_fst).pow 2).add
      (ContDiff.sum fun a _ ↦
        ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) a).comp contDiff_snd).pow 2)),
    fun β hβ ↦ ?_, fun x ↦ ?_⟩
  · rw [Measure.volume_eq_prod, show (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        Real.exp (-β * ((1 / 2 : ℝ) * (∑ i : Fin d, p.1 i ^ 2 + ∑ a : Fin m, p.2 a ^ 2)))) =
        fun p ↦ (∏ i : Fin d, Real.exp (-(β / 2) * p.1 i ^ 2)) *
          (∏ a : Fin m, Real.exp (-(β / 2) * p.2 a ^ 2)) from funext fun p ↦ by
      rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; ring]
    exact (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (half_pos hβ)).mul_prod
      (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (half_pos hβ))
  · rw [show (fun y : Fin m → ℝ ↦
        Real.exp (-((1 / 2 : ℝ) * (∑ i : Fin d, x i ^ 2 + ∑ a : Fin m, y a ^ 2)))) =
        fun y ↦ Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2) *
          ∏ a : Fin m, Real.exp (-(1 / 2 : ℝ) * y a ^ 2) from funext fun y ↦ by
      rw [← Real.exp_sum, ← Real.exp_add, ← Finset.mul_sum]; congr 1; ring]
    exact (Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq (by norm_num)).const_mul _

/-- Non-vacuity witness: on the harmonic quadratic potential with $\sigma_1 \equiv I_d$,
`effectiveDiffMatrix` and `effectiveSqrtMatrix` both equal $I_d$. -/
theorem effectiveDiffMatrix_quadratic_one (d m : ℕ) (x : Fin d → ℝ) :
    let V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ :=
      fun u v ↦ (1 / 2 : ℝ) * (∑ i : Fin d, u i ^ 2 + ∑ a : Fin m, v a ^ 2)
    let σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun _ _ ↦ 1
    effectiveDiffMatrix V σ₁ x = 1 ∧ effectiveSqrtMatrix V σ₁ x = 1 := by
  intro V σ₁; have hV := isHigherDimConfining_quadratic d m
  have hZ_pos := hV.avgPartitionZ_pos x
  have hZ_int := ((isHigherDimConfining_iff V).mp hV).2.2 x
  have hint : ∀ i j : Fin d, Integrable
      (fun y : Fin m → ℝ ↦ Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume :=
    fun i j ↦ by by_cases hij : i = j <;> simp [σ₁, hij, hZ_int]
  have hM : effectiveDiffMatrix V σ₁ x = 1 := by
    ext i j; rw [effectiveDiffMatrix_entry hint i j]
    by_cases hij : i = j
    · subst hij
      simp only [σ₁, Matrix.transpose_one, Matrix.one_apply_eq, mul_one,
        ← avgPartitionZ_apply V x]
      exact inv_mul_cancel₀ hZ_pos.ne'
    · simp [σ₁, Matrix.one_apply_ne hij]
  refine ⟨hM, ?_⟩
  open scoped MatrixOrder in rw [effectiveSqrtMatrix_apply, hM, CFC.sqrt_one]

/-- Higher-dimensional Gibbs measure $\mu(d\mathbf{x}\,d\mathbf{y}) =
Z_V^{-1} \exp(-V(\mathbf{x}, \mathbf{y}))\,d\mathbf{x}\,d\mathbf{y}$. -/
noncomputable def higherDimGibbsMeasure {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Z_V : ℝ) : Measure ((Fin d → ℝ) × (Fin m → ℝ)) :=
  volume.withDensity (fun p ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)))

/-- Definitional equality for `higherDimGibbsMeasure`. -/
theorem higherDimGibbsMeasure_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) :
    higherDimGibbsMeasure V Z_V =
      volume.withDensity (fun p ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) := by rfl

/-- Higher-dimensional marginal Gibbs measure $\mu_\infty(d\mathbf{x}) =
Z_V^{-1} Z_V(\mathbf{x})\,d\mathbf{x}$. -/
noncomputable def higherDimMarginalGibbsMeasure {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * avgPartitionZ V x))

/-- Definitional equality for `higherDimMarginalGibbsMeasure`. -/
theorem higherDimMarginalGibbsMeasure_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Z_V : ℝ) : higherDimMarginalGibbsMeasure V Z_V =
      volume.withDensity (fun x ↦ ENNReal.ofReal (Z_V⁻¹ * avgPartitionZ V x)) := by rfl

/-- Higher-dimensional frozen conditional slice measure $\mu^{\mathbf{x}}(d\mathbf{y}) =
Z_V(\mathbf{x})^{-1} \exp(-V(\mathbf{x}, \mathbf{y}))\,d\mathbf{y}$. -/
noncomputable def higherDimConditionalSliceMeasure {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (x : Fin d → ℝ) : Measure (Fin m → ℝ) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal ((avgPartitionZ V x)⁻¹ * Real.exp (-V x y)))

/-- Definitional equality for `higherDimConditionalSliceMeasure`. -/
theorem higherDimConditionalSliceMeasure_def {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (x : Fin d → ℝ) :
    higherDimConditionalSliceMeasure V x = volume.withDensity
      (fun y ↦ ENNReal.ofReal ((avgPartitionZ V x)⁻¹ * Real.exp (-V x y))) := by rfl

private lemma integrable_exp_neg_of_higherDimConfining {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) :
    Integrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-V p.1 p.2)) volume := by
  simpa using (isHigherDimConfining_iff V).mp hV |>.2.1 1 one_pos

private lemma measurable_higherDimGibbsDensity {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ)
    (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)) :
    Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
  (ENNReal.continuous_ofReal.comp
    (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg))).measurable

private lemma measurable_avgPartitionZ {d m : ℕ} {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)) :
    Measurable (avgPartitionZ V) := by
  have hsm : StronglyMeasurable
      (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ Real.exp (-V p.1 p.2)) :=
    (Real.continuous_exp.comp hV_cont.neg).stronglyMeasurable
  simpa [avgPartitionZ_def] using
    (hsm.integral_prod_right' (ν := (volume : Measure (Fin m → ℝ)))).measurable

/-- Under `IsHigherDimConfining V`, `higherDimGibbsMeasure V Z_V` is a finite measure. -/
theorem isFiniteMeasure_higherDimGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (Z_V : ℝ) :
    IsFiniteMeasure (higherDimGibbsMeasure V Z_V) := by
  constructor; rw [higherDimGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hint := (integrable_exp_neg_of_higherDimConfining hV).const_mul |Z_V⁻¹|
  have hle : (∫⁻ p : (Fin d → ℝ) × (Fin m → ℝ),
        ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) ∂volume) ≤
      ∫⁻ p : (Fin d → ℝ) × (Fin m → ℝ),
        ENNReal.ofReal (|Z_V⁻¹| * Real.exp (-V p.1 p.2)) ∂volume :=
    lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun p ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)] at hle
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- When normalized by $Z_V = \int_{\mathbb{R}^d \times \mathbb{R}^m} e^{-V(\mathbf{x},
\mathbf{y})}\,d\mathbf{x}\,d\mathbf{y}$, `higherDimGibbsMeasure` is a probability measure. -/
theorem isProbabilityMeasure_higherDimGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) :
    IsProbabilityMeasure
      (higherDimGibbsMeasure V (∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-V p.1 p.2))) := by
  let Z_V : ℝ := ∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-V p.1 p.2)
  have hZ : 0 < Z_V := by simpa [Z_V] using hV.globalPartitionZ_pos (β := 1) one_pos
  constructor; rw [higherDimGibbsMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      ((integrable_exp_neg_of_higherDimConfining hV).const_mul Z_V⁻¹)
      (ae_of_all _ fun p ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- Projection onto `Prod.fst` is measure-preserving from `higherDimGibbsMeasure` to
`higherDimMarginalGibbsMeasure`. -/
theorem measurePreserving_fst_higherDim {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (Z_V : ℝ) :
    MeasurePreserving Prod.fst (higherDimGibbsMeasure V Z_V)
      (higherDimMarginalGibbsMeasure V Z_V) := by
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  refine ⟨measurable_fst, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply measurable_fst hs, higherDimGibbsMeasure_def,
    higherDimMarginalGibbsMeasure_def, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    Measure.volume_eq_prod]
  have hind : (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (Prod.fst ⁻¹' s).indicator
      (fun q ↦ ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V q.1 q.2))) p) =
      fun p ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 *
        ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2)) := by
    ext p; by_cases hp : p.1 ∈ s <;> simp [hp]
  have hm : Measurable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V p.1 p.2))) :=
    ((measurable_one.indicator hs).comp measurable_fst).mul
      (measurable_higherDimGibbsDensity V Z_V hV_cont)
  rw [hind, lintegral_prod _ hm.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ s
  · simp only [indicator_of_mem hx, one_mul]
    by_cases hZ : 0 < Z_V
    · have hint := (((isHigherDimConfining_iff V).mp hV).2.2 x).const_mul Z_V⁻¹
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun y ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
        integral_const_mul, avgPartitionZ_apply]
    · have hle : Z_V⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hZ)
      have h0 : ∀ y, ENNReal.ofReal (Z_V⁻¹ * Real.exp (-V x y)) = 0 := fun y ↦
        ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg hle (Real.exp_pos _).le)
      simp only [h0, lintegral_zero, ENNReal.ofReal_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg hle (avgPartitionZ_nonneg V x))]
  · simp [hx]

/-- Under `IsHigherDimConfining V`, `higherDimMarginalGibbsMeasure V Z_V` is a finite measure. -/
theorem isFiniteMeasure_higherDimMarginalGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (Z_V : ℝ) :
    IsFiniteMeasure (higherDimMarginalGibbsMeasure V Z_V) := by
  have := isFiniteMeasure_higherDimGibbsMeasure hV Z_V
  rw [← (measurePreserving_fst_higherDim hV Z_V).map_eq]; infer_instance

/-- When normalized by $Z_V = \int_{\mathbb{R}^d \times \mathbb{R}^m} e^{-V(\mathbf{x},
\mathbf{y})}\,d\mathbf{x}\,d\mathbf{y}$, `higherDimMarginalGibbsMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_higherDimMarginalGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) :
    IsProbabilityMeasure (higherDimMarginalGibbsMeasure V
      (∫ p : (Fin d → ℝ) × (Fin m → ℝ), Real.exp (-V p.1 p.2))) := by
  have := isProbabilityMeasure_higherDimGibbsMeasure hV
  rw [← (measurePreserving_fst_higherDim hV _).map_eq]; infer_instance

/-- Under `IsHigherDimConfining V`, `higherDimConditionalSliceMeasure V x` is a probability
measure. -/
theorem isProbabilityMeasure_higherDimConditionalSliceMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (x : Fin d → ℝ) :
    IsProbabilityMeasure (higherDimConditionalSliceMeasure V x) := by
  have hZ := hV.avgPartitionZ_pos x
  have hint := ((isHigherDimConfining_iff V).mp hV).2.2 x
  constructor; rw [higherDimConditionalSliceMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hint.const_mul (avgPartitionZ V x)⁻¹)
      (ae_of_all _ fun y ↦ mul_nonneg (inv_pos.mpr hZ).le (Real.exp_pos _).le),
    integral_const_mul, ← avgPartitionZ_apply V x, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- `higherDimGibbsMeasure V Z_V` is absolutely continuous with respect to Lebesgue `volume`. -/
theorem higherDimGibbsMeasure_absolutelyContinuous_volume {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) :
    higherDimGibbsMeasure V Z_V ≪ volume := withDensity_absolutelyContinuous _ _

/-- For continuous $V$ and $Z_V > 0$, Lebesgue `volume` is absolutely continuous with respect to
`higherDimGibbsMeasure V Z_V`. -/
theorem volume_absolutelyContinuous_higherDimGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)) (hZ : 0 < Z_V) :
    (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ))) ≪ higherDimGibbsMeasure V Z_V := by
  rw [higherDimGibbsMeasure_def]
  refine withDensity_absolutelyContinuous'
    (measurable_higherDimGibbsDensity V Z_V hV_cont).aemeasurable
    (ae_of_all _ fun _ ↦ (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _))).ne')

/-- `higherDimMarginalGibbsMeasure V Z_V` is absolutely continuous with respect to `volume`. -/
theorem higherDimMarginalGibbsMeasure_absolutelyContinuous_volume {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) :
    higherDimMarginalGibbsMeasure V Z_V ≪ volume := withDensity_absolutelyContinuous _ _

/-- Under `IsHigherDimConfining V` and $Z_V > 0$, `volume` is absolutely continuous with respect
to `higherDimMarginalGibbsMeasure V Z_V`. -/
theorem volume_absolutelyContinuous_higherDimMarginalGibbsMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V) :
    (volume : Measure (Fin d → ℝ)) ≪ higherDimMarginalGibbsMeasure V Z_V := by
  have hm : Measurable (fun x : Fin d → ℝ ↦ ENNReal.ofReal (Z_V⁻¹ * avgPartitionZ V x)) :=
    (measurable_const.mul (measurable_avgPartitionZ
      ((isHigherDimConfining_iff V).mp hV).1.continuous)).ennreal_ofReal
  rw [higherDimMarginalGibbsMeasure_def]
  exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun x ↦
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ) (hV.avgPartitionZ_pos x))).ne')

/-- `higherDimConditionalSliceMeasure V x` is absolutely continuous with respect to `volume`. -/
theorem higherDimConditionalSliceMeasure_absolutelyContinuous_volume {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (x : Fin d → ℝ) :
    higherDimConditionalSliceMeasure V x ≪ volume := withDensity_absolutelyContinuous _ _

/-- Under `IsHigherDimConfining V`, `volume` is absolutely continuous with respect to
`higherDimConditionalSliceMeasure V x`. -/
theorem volume_absolutelyContinuous_higherDimConditionalSliceMeasure {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} (hV : IsHigherDimConfining V) (x : Fin d → ℝ) :
    (volume : Measure (Fin m → ℝ)) ≪ higherDimConditionalSliceMeasure V x := by
  have hm : Measurable (fun y : Fin m → ℝ ↦
      ENNReal.ofReal ((avgPartitionZ V x)⁻¹ * Real.exp (-V x y))) :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      ((((isHigherDimConfining_iff V).mp hV).1.continuous.comp
        (continuous_const.prodMk continuous_id)).neg)))).measurable
  have hZ := hV.avgPartitionZ_pos x
  rw [higherDimConditionalSliceMeasure_def]
  exact withDensity_absolutelyContinuous' hm.aemeasurable (ae_of_all _ fun _ ↦
    (ENNReal.ofReal_pos.mpr (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _))).ne')

/-- `blockJoin_measurableEquiv d m` pushes `higherDimGibbsMeasure V Z_V` forward to the flat Gibbs
measure on `Fin (d + m) → ℝ` with potential `fun z ↦ V (blockFst z) (blockSnd z)`. -/
theorem measurePreserving_blockJoin_higherDimGibbsMeasure {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) :
    MeasurePreserving (blockJoin_measurableEquiv d m) (higherDimGibbsMeasure V Z_V)
      (flatGibbsMeasure Z_V (fun z ↦ V (blockFst z) (blockSnd z))) := by
  have he_mp := measurePreserving_blockJoin_measurableEquiv d m
  refine ⟨(blockJoin_measurableEquiv d m).measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply (blockJoin_measurableEquiv d m).measurable hs, higherDimGibbsMeasure_def,
    flatGibbsMeasure_def, withDensity_apply _ ((blockJoin_measurableEquiv d m).measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator ((blockJoin_measurableEquiv d m).measurable hs),
    ← lintegral_indicator hs,
    ← he_mp.lintegral_comp_emb (blockJoin_measurableEquiv d m).measurableEmbedding]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : blockJoin p.1 p.2 ∈ s <;> simp [hp]

/-- Isometric pullback embedding $\Phi_n \colon L^2(\mathbb{R}^d, \mu_\infty) \to
L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$, $(\Phi_n f)(\mathbf{x}, \mathbf{y}) =
f(\mathbf{x})$. -/
noncomputable def higherDimLiftEmbedding {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) :
    Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V) →ₗᵢ[ℝ]
      Lp ℝ 2 (higherDimGibbsMeasure V Z_V) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Prod.fst (measurePreserving_fst_higherDim hV Z_V)

/-- Definitional equality for `higherDimLiftEmbedding`. -/
theorem higherDimLiftEmbedding_def {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V) :
    higherDimLiftEmbedding V Z_V hV =
      MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ Prod.fst
        (measurePreserving_fst_higherDim hV Z_V) := by rfl

/-- Almost-everywhere evaluation of `higherDimLiftEmbedding` wrt `higherDimGibbsMeasure`. -/
theorem higherDimLiftEmbedding_ae_eq {d m : ℕ} (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ)
    (Z_V : ℝ) (hV : IsHigherDimConfining V)
    (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :
    (higherDimLiftEmbedding V Z_V hV f : (Fin d → ℝ) × (Fin m → ℝ) → ℝ) =ᵐ[
        higherDimGibbsMeasure V Z_V]
      fun p ↦ f p.1 := by
  rw [higherDimLiftEmbedding_def]
  exact Lp.coeFn_compMeasurePreserving f (measurePreserving_fst_higherDim hV Z_V)

/-- Almost-everywhere evaluation of `higherDimLiftEmbedding` wrt Lebesgue `volume`. -/
theorem higherDimLiftEmbedding_ae_eq_volume {d m : ℕ} {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (f : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :
    (higherDimLiftEmbedding V Z_V hV f : (Fin d → ℝ) × (Fin m → ℝ) → ℝ) =ᵐ[volume]
      fun p ↦ f p.1 :=
  (volume_absolutelyContinuous_higherDimGibbsMeasure
    ((isHigherDimConfining_iff V).mp hV).1.continuous hZ).ae_eq
    (higherDimLiftEmbedding_ae_eq V Z_V hV f)

end Papers.arxiv_2511_03347
end
