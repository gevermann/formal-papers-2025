module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.Flow.SlowManifold
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Papers.arxiv_2507_00747.AutoencoderErratum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Latent-Space Linear Reduction, Petrov–Galerkin Projection, and Slow–Fast Split

This module formalizes the full-state ODE representation, linear Petrov–Galerkin and Galerkin
projections, and slow–fast biorthogonal subspace splitting from Sections 2.1, 2.2, and 3.1 of
Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds* (`arXiv:2507.00747v1`).

## Main declarations

* `IsFullStateSol`, `hasDerivAt_encoder_comp_linear`.
* `petrovGalerkinDynamics`, `galerkinDynamics`, `hasDerivAt_petrovGalerkin_of_eq_mulVec`,
  `hasDerivAt_petrovGalerkin_of_obliqueProj`, `hasDerivAt_galerkin_of_eq_mulVec`,
  `hasDerivAt_lift_of_petrovGalerkin`, `isFullStateSol_lift_of_petrovGalerkin`,
  `hasDerivAt_lift_of_petrovGalerkin_of_mem_range`.
* `IsSlowFastBiorthogonal`, `isSlowFastBiorthogonal_iff_isBiorthogonalPair_fromCols`,
  `obliqueProj_fromCols_eq_add`, `obliqueProj_slow_mul_fast`, `obliqueProj_fast_mul_slow`,
  `euclideanSlowProj`, `euclideanSlowIncl`, `euclideanFastProj`, `euclideanFastIncl`,
  `isAmplitudeSplitting_of_isSlowFastBiorthogonal`, `slowFastSplitting_clm_eq`,
  `fastComplement_eq_comp_of_obliqueProj_add_eq_one`, `inducedSlowDynamics`, `inducedFastDynamics`,
  `transpose_fromCols_mulVec_fromCols`, `hasDerivAt_inducedSlow_of_eq_add`,
  `hasDerivAt_inducedFast_of_eq_add`, `hasDerivAt_split_of_fullState`,
  `hasDerivAt_split_of_fullState_of_eq_add`, `hasDerivAt_lift_of_split`,
  `isFullStateSol_lift_of_split`.

## Source correspondence

* `manuscript_arxiv.tex` (`arXiv:2507.00747v1`), Sections 2.1, 2.2,
  and 3.1 (`\label{sys_full}`, `\label{autoencoder}`, `\label{modal}`,
  `\label{modal_slowfast}`, `\label{modal_slowfast_conditions}`,
  `\label{modal_slowfast_split}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open Dynamics Filter Topology
open scoped Matrix

/-! ### 1. Full-State ODE and Linear Encoder Specialization -/

section FullStateAndAutoencoder

private noncomputable def mulVecCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)

private lemma mulVecCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    mulVecCLM A v = A *ᵥ v := rfl

private lemma hasDerivAt_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {q : ℝ → Fin n → ℝ} {q' : Fin n → ℝ} {t : ℝ} (hq : HasDerivAt q q' t) :
    HasDerivAt (fun s ↦ A *ᵥ q s) (A *ᵥ q') t :=
  (mulVecCLM A).hasFDerivAt.comp_hasDerivAt t hq

/-- A trajectory `q : ℝ → Fin n_q → ℝ` solves the full-state autonomous ODE
$\dot{\boldsymbol{q}} = \tilde{\boldsymbol{F}}(\boldsymbol{q})$ at time `t` if
`HasDerivAt q (Ftilde (q t)) t`. -/
def IsFullStateSol {n_q : ℕ} (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (q : ℝ → Fin n_q → ℝ) (t : ℝ) : Prop :=
  HasDerivAt q (Ftilde (q t)) t

/-- Unfolded definition of `IsFullStateSol`. -/
theorem isFullStateSol_def {n_q : ℕ} (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (q : ℝ → Fin n_q → ℝ) (t : ℝ) :
    IsFullStateSol Ftilde q t = HasDerivAt q (Ftilde (q t)) t := rfl

/-- Characterization of `IsFullStateSol`. -/
@[simp, grind =]
theorem isFullStateSol_iff {n_q : ℕ} {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)}
    {q : ℝ → Fin n_q → ℝ} {t : ℝ} :
    IsFullStateSol Ftilde q t ↔ HasDerivAt q (Ftilde (q t)) t := Iff.rfl

/-- Linear specialization of `hasDerivAt_autoencoder_linear` for a biorthogonal encoder–decoder
pair `E q = W_zᵀ *ᵥ q`, `D z = V_z *ᵥ z` (`Matrix.IsBiorthogonalPair V_z W_z`) when `q t` lies
in the decoder image `V_z *ᵥ z₀`. -/
theorem hasDerivAt_encoder_comp_linear {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ} (hVW : Matrix.IsBiorthogonalPair V_z W_z)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {z : ℝ → Fin n_z → ℝ}
    {t : ℝ} {z₀ : Fin n_z → ℝ}
    (hq : IsFullStateSol Ftilde q t) (hz : z = fun s ↦ W_zᵀ *ᵥ q s)
    (hq_dec : q t = V_z *ᵥ z₀) :
    HasDerivAt z (W_zᵀ *ᵥ Ftilde (V_z *ᵥ z t)) t := by
  have hD : V_z *ᵥ (mulVecCLM W_zᵀ) (q t) = q t := by
    rw [mulVecCLM_apply, hq_dec, Matrix.mulVec_mulVec z₀ W_zᵀ V_z,
      Matrix.isBiorthogonalPair_real_iff.mp hVW, Matrix.one_mulVec]
  subst hz
  simpa [Function.comp_def, mulVecCLM_apply] using
    hasDerivAt_autoencoder_linear (mulVecCLM W_zᵀ) hD (isFullStateSol_iff.mp hq)

end FullStateAndAutoencoder

/-! ### 2. Linear Petrov–Galerkin and Galerkin Projection -/

section PetrovGalerkin

/-- Linear Petrov–Galerkin reduced dynamics $\boldsymbol{F}(\boldsymbol{z}) =
\boldsymbol{W}_z^{\mathsf{T}} \tilde{\boldsymbol{F}}(\boldsymbol{V}_z \boldsymbol{z})$ induced by
trial basis `V_z` and test basis `W_z`. -/
def petrovGalerkinDynamics {n_q n_z : ℕ} (V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) (z : Fin n_z → ℝ) : Fin n_z → ℝ :=
  W_zᵀ *ᵥ Ftilde (V_z *ᵥ z)

/-- Unfolded definition of `petrovGalerkinDynamics`. -/
theorem petrovGalerkinDynamics_def {n_q n_z : ℕ} (V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) :
    petrovGalerkinDynamics V_z W_z Ftilde = fun z ↦ W_zᵀ *ᵥ Ftilde (V_z *ᵥ z) := rfl

/-- Pointwise evaluation of `petrovGalerkinDynamics`. -/
@[simp, grind =]
theorem petrovGalerkinDynamics_apply {n_q n_z : ℕ} (V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) (z : Fin n_z → ℝ) :
    petrovGalerkinDynamics V_z W_z Ftilde z = W_zᵀ *ᵥ Ftilde (V_z *ᵥ z) := rfl

/-- Orthogonal Galerkin reduced dynamics $\boldsymbol{F}(\boldsymbol{z}) =
\boldsymbol{V}_z^{\mathsf{T}} \tilde{\boldsymbol{F}}(\boldsymbol{V}_z \boldsymbol{z})$, obtained as
the special case `W_z = V_z` of `petrovGalerkinDynamics`. -/
def galerkinDynamics {n_q n_z : ℕ} (V_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) : (Fin n_z → ℝ) → (Fin n_z → ℝ) :=
  petrovGalerkinDynamics V_z V_z Ftilde

/-- Unfolded definition of `galerkinDynamics`. -/
theorem galerkinDynamics_def {n_q n_z : ℕ} (V_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) :
    galerkinDynamics V_z Ftilde = petrovGalerkinDynamics V_z V_z Ftilde := rfl

/-- Pointwise evaluation of `galerkinDynamics`. -/
@[simp, grind =]
theorem galerkinDynamics_apply {n_q n_z : ℕ} (V_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) (z : Fin n_z → ℝ) :
    galerkinDynamics V_z Ftilde z = V_zᵀ *ᵥ Ftilde (V_z *ᵥ z) := rfl

private lemma obliqueProj_mulVec_eq {n_q n_z : ℕ} (V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (q₀ : Fin n_q → ℝ) :
    Matrix.obliqueProj V_z W_z *ᵥ q₀ = V_z *ᵥ (W_zᵀ *ᵥ q₀) := by
  rw [Matrix.obliqueProj_def, Matrix.mulVec_mulVec]

/-- Petrov–Galerkin projection of a full-state ODE trajectory: if
`q t = V_z *ᵥ (W_zᵀ *ᵥ q t)` and `HasDerivAt q (Ftilde (q t)) t`, then `s ↦ W_zᵀ *ᵥ q s` solves
the Petrov–Galerkin reduced dynamics at `t`. -/
theorem hasDerivAt_petrovGalerkin_of_eq_mulVec {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_proj : q t = V_z *ᵥ (W_zᵀ *ᵥ q t)) (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (fun s ↦ W_zᵀ *ᵥ q s)
      (petrovGalerkinDynamics V_z W_z Ftilde (W_zᵀ *ᵥ q t)) t := by
  rw [petrovGalerkinDynamics_apply]
  simpa [Function.comp_def, mulVecCLM_apply] using
    hasDerivAt_autoencoder_linear (mulVecCLM W_zᵀ) hq_proj.symm hq

/-- Oblique-projector form of `hasDerivAt_petrovGalerkin_of_eq_mulVec`: if
`Matrix.obliqueProj V_z W_z *ᵥ q t = q t` and `HasDerivAt q (Ftilde (q t)) t`, then
`s ↦ W_zᵀ *ᵥ q s` solves the Petrov–Galerkin reduced dynamics at `t`. -/
theorem hasDerivAt_petrovGalerkin_of_obliqueProj {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_proj : Matrix.obliqueProj V_z W_z *ᵥ q t = q t)
    (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (fun s ↦ W_zᵀ *ᵥ q s)
      (petrovGalerkinDynamics V_z W_z Ftilde (W_zᵀ *ᵥ q t)) t :=
  hasDerivAt_petrovGalerkin_of_eq_mulVec
    (hq_proj.symm.trans (obliqueProj_mulVec_eq V_z W_z (q t))) hq

/-- Galerkin specialization of `hasDerivAt_petrovGalerkin_of_eq_mulVec`. -/
theorem hasDerivAt_galerkin_of_eq_mulVec {n_q n_z : ℕ}
    {V_z : Matrix (Fin n_q) (Fin n_z) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_proj : q t = V_z *ᵥ (V_zᵀ *ᵥ q t)) (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (fun s ↦ V_zᵀ *ᵥ q s)
      (galerkinDynamics V_z Ftilde (V_zᵀ *ᵥ q t)) t :=
  hasDerivAt_petrovGalerkin_of_eq_mulVec hq_proj hq

/-- Lifting a Petrov–Galerkin reduced trajectory: if `HasDerivAt z (petrovGalerkinDynamics V_z W_z
Ftilde (z t)) t` and the vector field `Ftilde (V_z *ᵥ z t)` is fixed by `Matrix.obliqueProj V_z
W_z`, then the lifted curve `s ↦ V_z *ᵥ z s` satisfies `HasDerivAt (fun s ↦ V_z *ᵥ z s)
(Ftilde (V_z *ᵥ z t)) t`. -/
theorem hasDerivAt_lift_of_petrovGalerkin {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {z : ℝ → Fin n_z → ℝ} {t : ℝ}
    (hz : HasDerivAt z (petrovGalerkinDynamics V_z W_z Ftilde (z t)) t)
    (hproj : Matrix.obliqueProj V_z W_z *ᵥ Ftilde (V_z *ᵥ z t) = Ftilde (V_z *ᵥ z t)) :
    HasDerivAt (fun s ↦ V_z *ᵥ z s) (Ftilde (V_z *ᵥ z t)) t := by
  have hlift := hasDerivAt_mulVec V_z hz
  rw [petrovGalerkinDynamics_apply, ← obliqueProj_mulVec_eq V_z W_z, hproj] at hlift
  exact hlift

/-- Full-state lifting and coordinate recovery for a biorthogonal pair `(V_z, W_z)`: if
`Matrix.IsBiorthogonalPair V_z W_z`, `z` solves the Petrov–Galerkin system at `t`, and
`Ftilde (V_z *ᵥ z t)` is fixed by `Matrix.obliqueProj V_z W_z`, then `s ↦ V_z *ᵥ z s` is a
full-state ODE solution at `t` satisfying `W_zᵀ *ᵥ (V_z *ᵥ z s) = z s` everywhere. -/
theorem isFullStateSol_lift_of_petrovGalerkin {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ} (hVW : Matrix.IsBiorthogonalPair V_z W_z)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {z : ℝ → Fin n_z → ℝ} {t : ℝ}
    (hz : HasDerivAt z (petrovGalerkinDynamics V_z W_z Ftilde (z t)) t)
    (hproj : Matrix.obliqueProj V_z W_z *ᵥ Ftilde (V_z *ᵥ z t) = Ftilde (V_z *ᵥ z t)) :
    IsFullStateSol Ftilde (fun s ↦ V_z *ᵥ z s) t ∧ ∀ s, W_zᵀ *ᵥ (V_z *ᵥ z s) = z s := by
  refine ⟨isFullStateSol_iff.mpr (hasDerivAt_lift_of_petrovGalerkin hz hproj), fun s ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.isBiorthogonalPair_real_iff.mp hVW, Matrix.one_mulVec]

/-- Range-membership variant of `hasDerivAt_lift_of_petrovGalerkin`: under
`Matrix.IsBiorthogonalPair V_z W_z`, if `Ftilde (V_z *ᵥ z t) ∈ Set.range V_z.mulVec`, then
any solution `z` of the Petrov–Galerkin dynamics lifts to a full-state solution at `t`. -/
theorem hasDerivAt_lift_of_petrovGalerkin_of_mem_range {n_q n_z : ℕ}
    {V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ} (hVW : Matrix.IsBiorthogonalPair V_z W_z)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {z : ℝ → Fin n_z → ℝ} {t : ℝ}
    (hz : HasDerivAt z (petrovGalerkinDynamics V_z W_z Ftilde (z t)) t)
    (hrange : Ftilde (V_z *ᵥ z t) ∈ Set.range V_z.mulVec) :
    HasDerivAt (fun s ↦ V_z *ᵥ z s) (Ftilde (V_z *ᵥ z t)) t := by
  rcases hrange with ⟨u, hu⟩
  have hproj : Matrix.obliqueProj V_z W_z *ᵥ Ftilde (V_z *ᵥ z t) = Ftilde (V_z *ᵥ z t) := by
    rw [← hu, Matrix.mulVec_mulVec u (Matrix.obliqueProj V_z W_z) V_z,
      Matrix.obliqueProj_mul_left hVW]
  exact hasDerivAt_lift_of_petrovGalerkin hz hproj

end PetrovGalerkin

/-! ### 3. Slow–Fast Linear Embedding Split -/

section SlowFastBiorthogonalSplit

/-- Slow–fast biorthogonality predicate for trial bases `V_x`, `V_y` and test bases `W_x`, `W_y`:
`W_xᵀ * V_x = 1`, `W_yᵀ * V_y = 1`, `W_yᵀ * V_x = 0`, and `W_xᵀ * V_y = 0`. -/
def IsSlowFastBiorthogonal {n_q n_x n_y : ℕ}
    (V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ) : Prop :=
  Matrix.IsBiorthogonalPair V_x W_x ∧ Matrix.IsBiorthogonalPair V_y W_y ∧
    W_yᵀ * V_x = 0 ∧ W_xᵀ * V_y = 0

/-- Unfolded definition of `IsSlowFastBiorthogonal`. -/
theorem isSlowFastBiorthogonal_def {n_q n_x n_y : ℕ}
    (V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    IsSlowFastBiorthogonal V_x W_x V_y W_y =
      (Matrix.IsBiorthogonalPair V_x W_x ∧ Matrix.IsBiorthogonalPair V_y W_y ∧
        W_yᵀ * V_x = 0 ∧ W_xᵀ * V_y = 0) := rfl

/-- Characterization of `IsSlowFastBiorthogonal`. -/
@[simp, grind =]
theorem isSlowFastBiorthogonal_iff {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ} :
    IsSlowFastBiorthogonal V_x W_x V_y W_y ↔
      Matrix.IsBiorthogonalPair V_x W_x ∧ Matrix.IsBiorthogonalPair V_y W_y ∧
        W_yᵀ * V_x = 0 ∧ W_xᵀ * V_y = 0 := Iff.rfl

/-- Column concatenation `[V_x V_y]` and `[W_x W_y]` form a biorthogonal pair if and only if
`(V_x, W_x, V_y, W_y)` satisfies `IsSlowFastBiorthogonal`. -/
theorem isSlowFastBiorthogonal_iff_isBiorthogonalPair_fromCols {n_q n_x n_y : ℕ}
    (V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    IsSlowFastBiorthogonal V_x W_x V_y W_y ↔
      Matrix.IsBiorthogonalPair (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) := by
  rw [isSlowFastBiorthogonal_iff, Matrix.isBiorthogonalPair_real_iff,
    Matrix.isBiorthogonalPair_real_iff, Matrix.isBiorthogonalPair_real_iff,
    Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj]
  tauto

/-- The oblique projector associated with the concatenated split `[V_x V_y]` and `[W_x W_y]`
equals the sum of the slow and fast oblique projectors. -/
theorem obliqueProj_fromCols_eq_add {n_q n_x n_y : ℕ}
    (V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) =
      Matrix.obliqueProj V_x W_x + Matrix.obliqueProj V_y W_y := by
  rw [Matrix.obliqueProj_def, Matrix.obliqueProj_def, Matrix.obliqueProj_def,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

/-- Under `IsSlowFastBiorthogonal`, the slow and fast oblique projectors satisfy
$P_{V_x, W_x} P_{V_y, W_y} = 0$. -/
theorem obliqueProj_slow_mul_fast {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y) :
    Matrix.obliqueProj V_x W_x * Matrix.obliqueProj V_y W_y = 0 := by
  rw [Matrix.obliqueProj_def, Matrix.obliqueProj_def]
  calc V_x * W_xᵀ * (V_y * W_yᵀ)
      = V_x * (W_xᵀ * V_y) * W_yᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsf.2.2.2, Matrix.mul_zero, Matrix.zero_mul]

/-- Under `IsSlowFastBiorthogonal`, the fast and slow oblique projectors satisfy
$P_{V_y, W_y} P_{V_x, W_x} = 0$. -/
theorem obliqueProj_fast_mul_slow {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y) :
    Matrix.obliqueProj V_y W_y * Matrix.obliqueProj V_x W_x = 0 := by
  rw [Matrix.obliqueProj_def, Matrix.obliqueProj_def]
  calc V_y * W_yᵀ * (V_x * W_xᵀ)
      = V_y * (W_yᵀ * V_x) * W_xᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hsf.2.2.1, Matrix.mul_zero, Matrix.zero_mul]

/-- Continuous linear slow projection $\Pi_x(q) = \boldsymbol{W}_x^{\mathsf{T}} q$ on Euclidean
spaces. -/
noncomputable def euclideanSlowProj {n_q n_x : ℕ} (W_x : Matrix (Fin n_q) (Fin n_x) ℝ) :
    EuclideanSpace ℝ (Fin n_q) →L[ℝ] EuclideanSpace ℝ (Fin n_x) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) W_xᵀ)

/-- Unfolded definition of `euclideanSlowProj`. -/
theorem euclideanSlowProj_def {n_q n_x : ℕ} (W_x : Matrix (Fin n_q) (Fin n_x) ℝ) :
    euclideanSlowProj W_x =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) W_xᵀ) := rfl

/-- Pointwise evaluation of `euclideanSlowProj`. -/
@[simp, grind =]
theorem euclideanSlowProj_apply {n_q n_x : ℕ} (W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (q : EuclideanSpace ℝ (Fin n_q)) :
    euclideanSlowProj W_x q = WithLp.toLp 2 (W_xᵀ *ᵥ q.ofLp) := rfl

/-- Continuous linear slow inclusion $\iota_x(x) = \boldsymbol{V}_x x$ on Euclidean spaces. -/
noncomputable def euclideanSlowIncl {n_q n_x : ℕ} (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) :
    EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_q) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) V_x)

/-- Unfolded definition of `euclideanSlowIncl`. -/
theorem euclideanSlowIncl_def {n_q n_x : ℕ} (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) :
    euclideanSlowIncl V_x =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) V_x) := rfl

/-- Pointwise evaluation of `euclideanSlowIncl`. -/
@[simp, grind =]
theorem euclideanSlowIncl_apply {n_q n_x : ℕ} (V_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (x : EuclideanSpace ℝ (Fin n_x)) :
    euclideanSlowIncl V_x x = WithLp.toLp 2 (V_x *ᵥ x.ofLp) := rfl

/-- Continuous linear fast projection $\Pi_y(q) = \boldsymbol{W}_y^{\mathsf{T}} q$ on Euclidean
spaces. -/
noncomputable def euclideanFastProj {n_q n_y : ℕ} (W_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    EuclideanSpace ℝ (Fin n_q) →L[ℝ] EuclideanSpace ℝ (Fin n_y) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) W_yᵀ)

/-- Unfolded definition of `euclideanFastProj`. -/
theorem euclideanFastProj_def {n_q n_y : ℕ} (W_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    euclideanFastProj W_y =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) W_yᵀ) := rfl

/-- Pointwise evaluation of `euclideanFastProj`. -/
@[simp, grind =]
theorem euclideanFastProj_apply {n_q n_y : ℕ} (W_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (q : EuclideanSpace ℝ (Fin n_q)) :
    euclideanFastProj W_y q = WithLp.toLp 2 (W_yᵀ *ᵥ q.ofLp) := rfl

/-- Continuous linear fast inclusion $\iota_y(y) = \boldsymbol{V}_y y$ on Euclidean spaces. -/
noncomputable def euclideanFastIncl {n_q n_y : ℕ} (V_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    EuclideanSpace ℝ (Fin n_y) →L[ℝ] EuclideanSpace ℝ (Fin n_q) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) V_y)

/-- Unfolded definition of `euclideanFastIncl`. -/
theorem euclideanFastIncl_def {n_q n_y : ℕ} (V_y : Matrix (Fin n_q) (Fin n_y) ℝ) :
    euclideanFastIncl V_y =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (𝕜 := ℝ) V_y) := rfl

/-- Pointwise evaluation of `euclideanFastIncl`. -/
@[simp, grind =]
theorem euclideanFastIncl_apply {n_q n_y : ℕ} (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (y : EuclideanSpace ℝ (Fin n_y)) :
    euclideanFastIncl V_y y = WithLp.toLp 2 (V_y *ᵥ y.ofLp) := rfl

/-- Any slow–fast biorthogonal split `(V_x, W_x, V_y, W_y)` induces a
`Dynamics.IsAmplitudeSplitting` for the continuous linear slow projection `euclideanSlowProj W_x`
and slow inclusion `euclideanSlowIncl V_x`. -/
theorem isAmplitudeSplitting_of_isSlowFastBiorthogonal {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y) :
    IsAmplitudeSplitting (euclideanSlowProj W_x) (euclideanSlowIncl V_x) := by
  intro x
  apply WithLp.ofLp_injective 2
  simp only [euclideanSlowProj_apply, euclideanSlowIncl_apply, Matrix.mulVec_mulVec,
    Matrix.isBiorthogonalPair_real_iff.mp hsf.1, Matrix.one_mulVec]

/-- Complete continuous-linear-map slow–fast splitting equations under
`IsSlowFastBiorthogonal`. -/
theorem slowFastSplitting_clm_eq {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y) :
    IsAmplitudeSplitting (euclideanSlowProj W_x) (euclideanSlowIncl V_x) ∧
      IsAmplitudeSplitting (euclideanFastProj W_y) (euclideanFastIncl V_y) ∧
      (euclideanFastProj W_y).comp (euclideanSlowIncl V_x) = 0 ∧
      (euclideanSlowProj W_x).comp (euclideanFastIncl V_y) = 0 := by
  refine ⟨isAmplitudeSplitting_of_isSlowFastBiorthogonal hsf, ?_, ?_, ?_⟩
  · intro y
    apply WithLp.ofLp_injective 2
    simp only [euclideanFastProj_apply, euclideanFastIncl_apply, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1, Matrix.one_mulVec]
  · ext x i
    simp [Matrix.mulVec_mulVec, hsf.2.2.1]
  · ext y i
    simp [Matrix.mulVec_mulVec, hsf.2.2.2]

/-- When the slow and fast oblique projectors form a partition of the identity
(`Matrix.obliqueProj V_x W_x + Matrix.obliqueProj V_y W_y = 1`), the fast complement
`Dynamics.fastComplement` equals the fast reconstruction `(euclideanFastIncl V_y) ∘L
(euclideanFastProj W_y)`. -/
theorem fastComplement_eq_comp_of_obliqueProj_add_eq_one {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ}
    {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsum : Matrix.obliqueProj V_x W_x + Matrix.obliqueProj V_y W_y = 1) :
    fastComplement (euclideanSlowProj W_x) (euclideanSlowIncl V_x) =
      (euclideanFastIncl V_y).comp (euclideanFastProj W_y) := by
  ext q i
  have hq : Matrix.obliqueProj V_x W_x *ᵥ q.ofLp + Matrix.obliqueProj V_y W_y *ᵥ q.ofLp =
      q.ofLp := by
    rw [← Matrix.add_mulVec, hsum, Matrix.one_mulVec]
  have hqi := congrFun hq i
  simp only [Pi.add_apply, obliqueProj_mulVec_eq] at hqi
  simp only [fastComplement_apply, ContinuousLinearMap.comp_apply, euclideanSlowProj_apply,
    euclideanSlowIncl_apply, euclideanFastProj_apply, euclideanFastIncl_apply, PiLp.sub_apply]
  linarith

/-- Slow component $\boldsymbol{f}(\boldsymbol{x}, \boldsymbol{y}) =
\boldsymbol{W}_x^{\mathsf{T}} \tilde{\boldsymbol{F}}(\boldsymbol{V}_x \boldsymbol{x} +
\boldsymbol{V}_y \boldsymbol{y})$ of the reduced slow–fast dynamics induced by
`(V_x, V_y, W_x)` and `Ftilde`. -/
def inducedSlowDynamics {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) : Fin n_x → ℝ :=
  W_xᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y)

/-- Unfolded definition of `inducedSlowDynamics`. -/
theorem inducedSlowDynamics_def {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) :
    inducedSlowDynamics V_x V_y W_x Ftilde =
      fun x y ↦ W_xᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y) := rfl

/-- Pointwise evaluation of `inducedSlowDynamics`. -/
@[simp, grind =]
theorem inducedSlowDynamics_apply {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_x : Matrix (Fin n_q) (Fin n_x) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) :
    inducedSlowDynamics V_x V_y W_x Ftilde x y = W_xᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y) := rfl

/-- Fast component $\boldsymbol{g}(\boldsymbol{x}, \boldsymbol{y}) =
\boldsymbol{W}_y^{\mathsf{T}} \tilde{\boldsymbol{F}}(\boldsymbol{V}_x \boldsymbol{x} +
\boldsymbol{V}_y \boldsymbol{y})$ of the reduced slow–fast dynamics induced by
`(V_x, V_y, W_y)` and `Ftilde`. -/
def inducedFastDynamics {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) : Fin n_y → ℝ :=
  W_yᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y)

/-- Unfolded definition of `inducedFastDynamics`. -/
theorem inducedFastDynamics_def {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) :
    inducedFastDynamics V_x V_y W_y Ftilde =
      fun x y ↦ W_yᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y) := rfl

/-- Pointwise evaluation of `inducedFastDynamics`. -/
@[simp, grind =]
theorem inducedFastDynamics_apply {n_q n_x n_y : ℕ}
    (V_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (W_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ))
    (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) :
    inducedFastDynamics V_x V_y W_y Ftilde x y = W_yᵀ *ᵥ Ftilde (V_x *ᵥ x + V_y *ᵥ y) := rfl

/-- Block-split identity: the Petrov–Galerkin vector field formed from `Matrix.fromCols V_x V_y`
and `Matrix.fromCols W_x W_y` evaluated at `Sum.elim x y` splits into
`Sum.elim (inducedSlowDynamics ...) (inducedFastDynamics ...)`. -/
theorem transpose_fromCols_mulVec_fromCols {n_q n_x n_y : ℕ}
    (V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ) (V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ)
    (Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)) (x : Fin n_x → ℝ) (y : Fin n_y → ℝ) :
    (Matrix.fromCols W_x W_y)ᵀ *ᵥ Ftilde (Matrix.fromCols V_x V_y *ᵥ Sum.elim x y) =
      Sum.elim (inducedSlowDynamics V_x V_y W_x Ftilde x y)
        (inducedFastDynamics V_x V_y W_y Ftilde x y) := by
  rw [Matrix.fromCols_mulVec_sumElim, Matrix.transpose_fromCols, Matrix.fromRows_mulVec]
  rfl

/-- Slow-coordinate projection of a full-state ODE trajectory when
`q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t)`. -/
theorem hasDerivAt_inducedSlow_of_eq_add {n_q n_x n_y : ℕ}
    {V_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_split : q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t))
    (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (fun s ↦ W_xᵀ *ᵥ q s)
      (inducedSlowDynamics V_x V_y W_x Ftilde (W_xᵀ *ᵥ q t) (W_yᵀ *ᵥ q t)) t := by
  rw [inducedSlowDynamics_apply, ← hq_split]
  exact hasDerivAt_mulVec W_xᵀ hq

/-- Fast-coordinate projection of a full-state ODE trajectory when
`q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t)`. -/
theorem hasDerivAt_inducedFast_of_eq_add {n_q n_x n_y : ℕ}
    {V_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_split : q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t))
    (hq : HasDerivAt q (Ftilde (q t)) t) :
    HasDerivAt (fun s ↦ W_yᵀ *ᵥ q s)
      (inducedFastDynamics V_x V_y W_y Ftilde (W_xᵀ *ᵥ q t) (W_yᵀ *ᵥ q t)) t := by
  rw [inducedFastDynamics_apply, ← hq_split]
  exact hasDerivAt_mulVec W_yᵀ hq

/-- Combined slow–fast projection of a full-state ODE trajectory fixed by the split projector
`Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y)`. -/
theorem hasDerivAt_split_of_fullState {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    (hq_proj : Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) *ᵥ q t =
      q t)
    (hq : IsFullStateSol Ftilde q t) :
    HasDerivAt (fun s ↦ W_xᵀ *ᵥ q s)
        (inducedSlowDynamics V_x V_y W_x Ftilde (W_xᵀ *ᵥ q t) (W_yᵀ *ᵥ q t)) t ∧
      HasDerivAt (fun s ↦ W_yᵀ *ᵥ q s)
        (inducedFastDynamics V_x V_y W_y Ftilde (W_xᵀ *ᵥ q t) (W_yᵀ *ᵥ q t)) t := by
  have hsplit : q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t) := by
    calc q t
        = Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) *ᵥ q t :=
            hq_proj.symm
      _ = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t) := by
            rw [obliqueProj_fromCols_eq_add, Matrix.add_mulVec,
              obliqueProj_mulVec_eq, obliqueProj_mulVec_eq]
  exact ⟨hasDerivAt_inducedSlow_of_eq_add hsplit (isFullStateSol_iff.mp hq),
    hasDerivAt_inducedFast_of_eq_add hsplit (isFullStateSol_iff.mp hq)⟩

/-- Slow–fast projection and coordinate recovery for a full-state ODE trajectory passing through
`V_x *ᵥ x₀ + V_y *ᵥ y₀` under `IsSlowFastBiorthogonal`. -/
theorem hasDerivAt_split_of_fullState_of_eq_add {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)} {q : ℝ → Fin n_q → ℝ} {t : ℝ}
    {x₀ : Fin n_x → ℝ} {y₀ : Fin n_y → ℝ}
    (hq_dec : q t = V_x *ᵥ x₀ + V_y *ᵥ y₀) (hq : IsFullStateSol Ftilde q t) :
    W_xᵀ *ᵥ q t = x₀ ∧
      W_yᵀ *ᵥ q t = y₀ ∧
      HasDerivAt (fun s ↦ W_xᵀ *ᵥ q s)
        (inducedSlowDynamics V_x V_y W_x Ftilde x₀ y₀) t ∧
      HasDerivAt (fun s ↦ W_yᵀ *ᵥ q s)
        (inducedFastDynamics V_x V_y W_y Ftilde x₀ y₀) t := by
  have hx0 : W_xᵀ *ᵥ q t = x₀ := by
    rw [hq_dec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero]
  have hy0 : W_yᵀ *ᵥ q t = y₀ := by
    rw [hq_dec, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsf.2.2.1, Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1, Matrix.zero_mulVec,
      Matrix.one_mulVec, zero_add]
  have hsplit : q t = V_x *ᵥ (W_xᵀ *ᵥ q t) + V_y *ᵥ (W_yᵀ *ᵥ q t) := by
    rw [hx0, hy0, hq_dec]
  refine ⟨hx0, hy0, ?_, ?_⟩
  · simpa only [hx0, hy0] using
      hasDerivAt_inducedSlow_of_eq_add hsplit (isFullStateSol_iff.mp hq)
  · simpa only [hx0, hy0] using
      hasDerivAt_inducedFast_of_eq_add hsplit (isFullStateSol_iff.mp hq)

/-- Lifting a split slow–fast trajectory `(x, y)` back to `q s = V_x *ᵥ x s + V_y *ᵥ y s`
when `Ftilde (V_x *ᵥ x t + V_y *ᵥ y t)` is fixed by the split oblique projector. -/
theorem hasDerivAt_lift_of_split {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)}
    {x : ℝ → Fin n_x → ℝ} {y : ℝ → Fin n_y → ℝ} {t : ℝ}
    (hx : HasDerivAt x (inducedSlowDynamics V_x V_y W_x Ftilde (x t) (y t)) t)
    (hy : HasDerivAt y (inducedFastDynamics V_x V_y W_y Ftilde (x t) (y t)) t)
    (hproj : (Matrix.obliqueProj V_x W_x + Matrix.obliqueProj V_y W_y) *ᵥ
        Ftilde (V_x *ᵥ x t + V_y *ᵥ y t) = Ftilde (V_x *ᵥ x t + V_y *ᵥ y t)) :
    HasDerivAt (fun s ↦ V_x *ᵥ x s + V_y *ᵥ y s) (Ftilde (V_x *ᵥ x t + V_y *ᵥ y t)) t := by
  have hsum := (hasDerivAt_mulVec V_x hx).add (hasDerivAt_mulVec V_y hy)
  change HasDerivAt (fun s ↦ V_x *ᵥ x s + V_y *ᵥ y s) _ t at hsum
  rwa [inducedSlowDynamics_apply, inducedFastDynamics_apply, ← obliqueProj_mulVec_eq V_x W_x,
    ← obliqueProj_mulVec_eq V_y W_y, ← Matrix.add_mulVec, hproj] at hsum

/-- Full-state lifting and slow–fast coordinate recovery under
`IsSlowFastBiorthogonal` when `Ftilde (V_x *ᵥ x t + V_y *ᵥ y t)` lies in the
span of `[V_x V_y]`. -/
theorem isFullStateSol_lift_of_split {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)}
    {x : ℝ → Fin n_x → ℝ} {y : ℝ → Fin n_y → ℝ} {t : ℝ}
    (hx : HasDerivAt x (inducedSlowDynamics V_x V_y W_x Ftilde (x t) (y t)) t)
    (hy : HasDerivAt y (inducedFastDynamics V_x V_y W_y Ftilde (x t) (y t)) t)
    (hrange : ∃ u v, Ftilde (V_x *ᵥ x t + V_y *ᵥ y t) = V_x *ᵥ u + V_y *ᵥ v) :
    IsFullStateSol Ftilde (fun s ↦ V_x *ᵥ x s + V_y *ᵥ y s) t ∧
      (∀ s, W_xᵀ *ᵥ (V_x *ᵥ x s + V_y *ᵥ y s) = x s) ∧
      (∀ s, W_yᵀ *ᵥ (V_x *ᵥ x s + V_y *ᵥ y s) = y s) := by
  rcases hrange with ⟨u, v, huv⟩
  have hproj : (Matrix.obliqueProj V_x W_x + Matrix.obliqueProj V_y W_y) *ᵥ
      Ftilde (V_x *ᵥ x t + V_y *ᵥ y t) = Ftilde (V_x *ᵥ x t + V_y *ᵥ y t) := by
    rw [← obliqueProj_fromCols_eq_add, huv, ← Matrix.fromCols_mulVec_sumElim,
      Matrix.mulVec_mulVec (Sum.elim u v)
        (Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y))
        (Matrix.fromCols V_x V_y),
      Matrix.obliqueProj_mul_left
        ((isSlowFastBiorthogonal_iff_isBiorthogonalPair_fromCols V_x W_x V_y W_y).mp hsf)]
  refine ⟨isFullStateSol_iff.mpr (hasDerivAt_lift_of_split hx hy hproj), fun s ↦ ?_, fun s ↦ ?_⟩
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero]
  · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsf.2.2.1, Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1, Matrix.zero_mulVec,
      Matrix.one_mulVec, zero_add]

end SlowFastBiorthogonalSplit

end Papers.arxiv_2507_00747
