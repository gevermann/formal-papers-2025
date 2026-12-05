module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serena Dipierro, Enrico Valdinoci,
   "Stability and Self-Organized Patterns in Coupled Ecohydrological--Fire Dynamics: A Model of
   Vegetation--Rainfall--Bushfire Interactions", arXiv:2509.04766 (v1),
   https://arxiv.org/abs/2509.04766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04766.DiffusiveStabilization
public import Papers.arxiv_2509_04766.Model
public import PaperLib.Analysis.ODE.RouthHurwitz

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Plant Competition and Small-Wavenumber, Small-Rainfall Instability

This module formalizes Section 5 of Dipierro and Valdinoci (`arXiv:2509.04766v1`), analyzing
short-range plant competition `-ℓ v Δ v` in (`\eqref{NUOVO}`) and the resulting Turing instability
at low wavenumbers and low rainfall (`Theorem TR5r3ee`), verified under standard Lean axioms.

## Main declarations

* `ModelParams.competitionMatrix`: single-mode competition matrix `L` (`\eqref{pkdweLL}`).
* `isLinearizedCompetitionPDESolution_singleMode`,
  `isLinearizedCompetitionPDESolution_singleMode_iff`: single-mode Fourier reduction and
  equivalence between `IsLinearizedCompetitionPDESolution` and `Ẋ = L X`.
* `exists_real_eigenvector_of_eval_charpoly_eq_zero`,
  `exists_growing_singleMode_of_pos_eigenvalue`: nonzero real eigenvector and exponentially
  growing single-mode linearized competition PDE solution from a positive real root of `L.charpoly`.
* `compCoeffA₂`, `compCoeffA₁`, `compCoeffA₀`, `charpoly_competitionMatrix`,
  `charpoly_competitionMatrix_sub`: characteristic polynomial `Q(λ)` of `L`
  (`\eqref{qi0dwfuojvrbthwq8nc7rvtb9mA}`, `\eqref{i02ro48bmn87X0}`, `\eqref{i02ro48bmn87X02}`).
* `scaledCompCoeffA₂`, `scaledCompCoeffA₁`, `scaledCompCoeffA₀`, `charpoly_competitionMatrix_div`,
  `tendsto_scaledCompCoeffA₂_zero`, `tendsto_scaledCompCoeffA₁_zero`,
  `tendsto_scaledCompCoeffA₀_zero`, `tendsto_scaledCubic_zero`: rescaled coefficients at
  `ℓ = ς / (μ v_⋆)` (`\eqref{i-dpbXJm0nXZ01}`, `\eqref{i-dpbXJm0nXZ0}`) and `(γ, μ) → (0, 0)` limit.
* `pWithGamma`, `upsilonOfGamma`, `tendsto_upsilonOfGamma_nhds_zero`, `theorem_TR5r3ee`,
  `theorem_TR5r3ee_competition_induced_instability`, `exists_competition_instability_unitParams`:
  small-wavenumber, small-rainfall Turing instability induced by plant competition when `Υ > 0`.

## Source correspondence

- Source file: `FTuring-250804.tex` (`arXiv:2509.04766v1`),
  Section 5: `\eqref{pkdweLL}`, `\eqref{qi0dwfuojvrbthwq8nc7rvtb9mA}`,
  `\eqref{i02ro48bmn87X0}`, `\eqref{i02ro48bmn87X02}`, `\eqref{i-dpbXJm0nXZ01}`,
  `\eqref{i-dpbXJm0nXZ0}`, Theorem `\label{TR5r3ee}`, lines 451–456, and Figure `RootPlot.pdf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_04766

open Matrix Polynomial Topology Filter
open scoped Laplacian InnerProductSpace

/-! ### 1. Competition Mode Matrix `L` (`\eqref{pkdweLL}`) -/

namespace ModelParams

/-- Single-mode linearization matrix `L` for the plant-competition system (`\eqref{pkdweLL}`) at
wavenumber squared `μ = ‖k‖^2` and competition strength `ℓ`:
`L = [[-c μ, α f_⋆, -β f_⋆], [-η v_⋆, ℓ μ v_⋆, ζ v_⋆], [0, -δ w_⋆, -δ v_⋆ - ε - d μ]]`. -/
noncomputable def competitionMatrix (p : ModelParams) (μ ℓ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -p.c * μ | 0, 1 => p.α * p.fStar | 0, 2 => -p.β * p.fStar
    | 1, 0 => -p.η * p.vStar | 1, 1 => ℓ * μ * p.vStar | 1, 2 => p.ζ * p.vStar
    | 2, 0 => 0 | 2, 1 => -p.δ * p.wStar | 2, 2 => -p.δ * p.vStar - p.ε - p.d * μ

/-- Definitional unfolding of `ModelParams.competitionMatrix`. -/
theorem competitionMatrix_def (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => -p.c * μ | 0, 1 => p.α * p.fStar | 0, 2 => -p.β * p.fStar
      | 1, 0 => -p.η * p.vStar | 1, 1 => ℓ * μ * p.vStar | 1, 2 => p.ζ * p.vStar
      | 2, 0 => 0 | 2, 1 => -p.δ * p.wStar | 2, 2 => -p.δ * p.vStar - p.ε - p.d * μ := rfl

/-- Entry `(0, 0)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_zero_zero_entry (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 0 0 = -p.c * μ := rfl

/-- Entry `(0, 1)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_zero_one (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 0 1 = p.α * p.fStar := rfl

/-- Entry `(0, 2)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_zero_two (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 0 2 = -p.β * p.fStar := rfl

/-- Entry `(1, 0)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_one_zero (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 1 0 = -p.η * p.vStar := rfl

/-- Entry `(1, 1)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_one_one (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 1 1 = ℓ * μ * p.vStar := rfl

/-- Entry `(1, 2)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_one_two (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 1 2 = p.ζ * p.vStar := rfl

/-- Entry `(2, 0)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_two_zero (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 2 0 = 0 := rfl

/-- Entry `(2, 1)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_two_one (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 2 1 = -p.δ * p.wStar := rfl

/-- Entry `(2, 2)` of `ModelParams.competitionMatrix`. -/
@[simp, grind =] theorem competitionMatrix_two_two (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ 2 2 = -p.δ * p.vStar - p.ε - p.d * μ := rfl

/-- At `μ = 0` and `ℓ = 0`, `ModelParams.competitionMatrix` reduces to `J(E₁)` (`\eqref{JE1}`). -/
theorem competitionMatrix_zero_zero (p : ModelParams) :
    p.competitionMatrix 0 0 = p.jacobian_E₁ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [jacobian_E₁_eq]

/-- Rank-one decomposition `L = A + ℓ μ v_⋆ E₁₁` (`\eqref{pkdweLL}`). -/
theorem competitionMatrix_eq_add_single (p : ModelParams) (μ ℓ : ℝ) :
    p.competitionMatrix μ ℓ =
      p.competitionMatrix μ 0 + Matrix.single 1 1 (ℓ * μ * p.vStar) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.single]

end ModelParams

/-! ### 2. Single-Mode PDE Linearization Reduction and Growing Modes for `\eqref{NUOVO}` -/

private lemma hasDerivAt_compMode_coord {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    (k : EuclideanSpace ℝ (Fin n)) (ρ u₀ : ℝ) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hX₁ : ∀ t : ℝ, HasDerivAt X₁ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) t)
    (hX₂ : ∀ t : ℝ, HasDerivAt X₂ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) t)
    (i : Fin 3) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ u₀ + ρ * (X₁ s i * Real.sin ⟪k, x⟫_ℝ + X₂ s i * Real.cos ⟪k, x⟫_ℝ))
      (ρ * ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) i * Real.sin ⟪k, x⟫_ℝ +
        (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) i * Real.cos ⟪k, x⟫_ℝ)) t := by
  let pr : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd1 : HasDerivAt (fun s ↦ X₁ s i) ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) i) t :=
    pr.hasFDerivAt.comp_hasDerivAt t (hX₁ t)
  have hd2 : HasDerivAt (fun s ↦ X₂ s i) ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) i) t :=
    pr.hasFDerivAt.comp_hasDerivAt t (hX₂ t)
  exact ((hd1.mul_const (Real.sin ⟪k, x⟫_ℝ)).add (hd2.mul_const (Real.cos ⟪k, x⟫_ℝ))).const_mul ρ
    |>.const_add u₀

private lemma compMode_rhs_eq {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    (k : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (X₁ X₂ : ℝ → Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
    (p.fStar * (p.α * (v x t - p.vStar) - p.β * (w x t - p.wStar)) +
        p.c * Δ (fun y ↦ f y t) x =
      ρ * ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) 0 * Real.sin ⟪k, x⟫_ℝ +
        (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) 0 * Real.cos ⟪k, x⟫_ℝ)) ∧
    (p.vStar * (p.ζ * (w x t - p.wStar) - p.η * (f x t - p.fStar)) -
        ℓ * p.vStar * Δ (fun y ↦ v y t) x =
      ρ * ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) 1 * Real.sin ⟪k, x⟫_ℝ +
        (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) 1 * Real.cos ⟪k, x⟫_ℝ)) ∧
    (-p.δ * p.vStar * (w x t - p.wStar) - p.δ * p.wStar * (v x t - p.vStar) -
        p.ε * (w x t - p.wStar) + p.d * Δ (fun y ↦ w y t) x =
      ρ * ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) 2 * Real.sin ⟪k, x⟫_ℝ +
        (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) 2 * Real.cos ⟪k, x⟫_ℝ)) := by
  simp only [singleModePerturbation_def]
  refine ⟨?_, ?_, ?_⟩ <;>
  · rw [laplacian_singleMode_component]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ModelParams.competitionMatrix_def,
      Matrix.of_apply]
    ring

/-- **Single-mode reduction for the linearized plant-competition PDE (`\eqref{NUOVO}`)**:
if `X₁, X₂ : ℝ → Fin 3 → ℝ` both solve `X' = p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X`, then for
every `ρ : ℝ` the single-mode perturbation `singleModePerturbation p k ρ X₁ X₂` solves
`IsLinearizedCompetitionPDESolution p ℓ`. -/
theorem isLinearizedCompetitionPDESolution_singleMode {n : ℕ} (p : ModelParams) (ℓ ρ : ℝ)
    (k : EuclideanSpace ℝ (Fin n)) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hX₁ : ∀ t : ℝ, HasDerivAt X₁ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) t)
    (hX₂ : ∀ t : ℝ, HasDerivAt X₂ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) t) :
    let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
    IsLinearizedCompetitionPDESolution p ℓ f v w := by
  intro x t
  obtain ⟨h0, h1, h2⟩ := compMode_rhs_eq p ℓ k ρ X₁ X₂ x t
  dsimp only
  refine ⟨?_, contDiffAt_singleMode_component k x p.fStar ρ (X₁ t 0) (X₂ t 0), ?_,
    contDiffAt_singleMode_component k x p.vStar ρ (X₁ t 1) (X₂ t 1), ?_,
    contDiffAt_singleMode_component k x p.wStar ρ (X₁ t 2) (X₂ t 2)⟩
  · rw [h0]; exact hasDerivAt_compMode_coord p ℓ k ρ p.fStar hX₁ hX₂ 0 x t
  · rw [h1]; exact hasDerivAt_compMode_coord p ℓ k ρ p.vStar hX₁ hX₂ 1 x t
  · rw [h2]; exact hasDerivAt_compMode_coord p ℓ k ρ p.wStar hX₁ hX₂ 2 x t

private lemma hasDerivAt_compMode_point {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    (k x : EuclideanSpace ℝ (Fin n)) (ρ : ℝ) (hρ : ρ ≠ 0) {X₁ X₂ : ℝ → Fin 3 → ℝ}
    (hX₁d : Differentiable ℝ X₁) (hX₂d : Differentiable ℝ X₂)
    (hpde :
      let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
      IsLinearizedCompetitionPDESolution p ℓ f v w) (t : ℝ) :
    ∀ i : Fin 3,
      deriv X₁ t i * Real.sin ⟪k, x⟫_ℝ + deriv X₂ t i * Real.cos ⟪k, x⟫_ℝ =
        (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) i * Real.sin ⟪k, x⟫_ℝ +
          (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) i * Real.cos ⟪k, x⟫_ℝ := by
  have hp := hpde x t
  obtain ⟨hr0, hr1, hr2⟩ := compMode_rhs_eq p ℓ k ρ X₁ X₂ x t
  dsimp only at hp hr0 hr1 hr2
  rcases hp with ⟨hf_d, _, hv_d, _, hw_d, _⟩
  have extract : ∀ (u₀ : ℝ) (g : ℝ → ℝ) (g' : ℝ),
      HasDerivAt (fun s ↦ u₀ + ρ * g s) (ρ * g') t → HasDerivAt g g' t := fun u₀ g g' hg ↦ by
    have h1 : HasDerivAt (fun s ↦ (u₀ + ρ * g s) - u₀) (ρ * g' - 0) t :=
      hg.sub (hasDerivAt_const t u₀)
    convert h1.const_mul ρ⁻¹ using 1
    · ext s; field_simp [hρ]; ring
    · field_simp [hρ]; ring
  have hfrom_pde : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ X₁ s i * Real.sin ⟪k, x⟫_ℝ + X₂ s i * Real.cos ⟪k, x⟫_ℝ)
        ((p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) i * Real.sin ⟪k, x⟫_ℝ +
          (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) i * Real.cos ⟪k, x⟫_ℝ) t := by
    intro i; fin_cases i
    · exact extract p.fStar _ _ (hr0 ▸ hf_d)
    · exact extract p.vStar _ _ (hr1 ▸ hv_d)
    · exact extract p.wStar _ _ (hr2 ▸ hw_d)
  intro i
  let pr : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hd1 := pr.hasFDerivAt.comp_hasDerivAt t (hX₁d t).hasDerivAt
  have hd2 := pr.hasFDerivAt.comp_hasDerivAt t (hX₂d t).hasDerivAt
  exact ((hd1.mul_const (Real.sin ⟪k, x⟫_ℝ)).add
    (hd2.mul_const (Real.cos ⟪k, x⟫_ℝ))).unique (hfrom_pde i)

/-- **Full single-mode equivalence for the linearized plant-competition PDE (`\eqref{NUOVO}`)**:
for `k ≠ 0`, `ρ ≠ 0`, and differentiable `X₁, X₂`, the single-mode perturbation
`singleModePerturbation p k ρ X₁ X₂` solves `IsLinearizedCompetitionPDESolution p ℓ` iff `X₁` and
`X₂` both solve `Ẋ = p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X`. -/
theorem isLinearizedCompetitionPDESolution_singleMode_iff {n : ℕ} (p : ModelParams) (ℓ : ℝ)
    {k : EuclideanSpace ℝ (Fin n)} (hk : k ≠ 0) {ρ : ℝ} (hρ : ρ ≠ 0)
    {X₁ X₂ : ℝ → Fin 3 → ℝ} (hX₁d : Differentiable ℝ X₁) (hX₂d : Differentiable ℝ X₂) :
    (let (f, v, w) := singleModePerturbation p k ρ X₁ X₂
     IsLinearizedCompetitionPDESolution p ℓ f v w) ↔
      (∀ t : ℝ, HasDerivAt X₁ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t) t) ∧
      (∀ t : ℝ, HasDerivAt X₂ (p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t) t) := by
  refine ⟨fun hpde ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ isLinearizedCompetitionPDESolution_singleMode p ℓ ρ k h1 h2⟩
  · have hk_sq : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hk)
    set x₁ : EuclideanSpace ℝ (Fin n) := (Real.pi / (2 * ‖k‖ ^ 2)) • k
    have hinner : ⟪k, x₁⟫_ℝ = Real.pi / 2 := by
      dsimp only [x₁]; rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hk_sq]
    have hderiv : deriv X₁ t = p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₁ t := by
      ext i
      simpa [hinner, Real.sin_pi_div_two, Real.cos_pi_div_two] using
        hasDerivAt_compMode_point p ℓ k x₁ ρ hρ hX₁d hX₂d hpde t i
    simpa [hderiv] using (hX₁d t).hasDerivAt
  · have hderiv : deriv X₂ t = p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ X₂ t := by
      ext i
      simpa [inner_zero_right, Real.sin_zero, Real.cos_zero] using
        hasDerivAt_compMode_point p ℓ k 0 ρ hρ hX₁d hX₂d hpde t i
    simpa [hderiv] using (hX₂d t).hasDerivAt

/-- Every real root `lam` of `M.charpoly` admits a nonzero real eigenvector `v : Fin 3 → ℝ`
satisfying `M *ᵥ v = lam • v`. -/
theorem exists_real_eigenvector_of_eval_charpoly_eq_zero
    {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ} (h : M.charpoly.eval lam = 0) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M *ᵥ v = lam • v := by
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h
  refine h.imp fun v ⟨hv, hmv⟩ ↦ ⟨hv, ?_⟩
  ext i
  simpa [Matrix.sub_mulVec, sub_eq_zero, eq_comm] using congrFun hmv i

/-- Given `0 < lam` and `(p.competitionMatrix (‖k‖ ^ 2) ℓ).charpoly.eval lam = 0`, there exists
a nonzero eigenvector `v` such that `X₁ t := Real.exp (lam * t) • v` and `X₂ _ := 0` solve
`IsLinearizedCompetitionPDESolution p ℓ` for every `ρ : ℝ` with `‖X₁ t‖ → +∞` as `t → +∞`. -/
theorem exists_growing_singleMode_of_pos_eigenvalue {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ℓ lam : ℝ) (hlam : 0 < lam)
    (hroot : (p.competitionMatrix (‖k‖ ^ 2) ℓ).charpoly.eval lam = 0) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧
      p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ v = lam • v ∧
      let X₁ : ℝ → Fin 3 → ℝ := fun t ↦ Real.exp (lam * t) • v
      let X₂ : ℝ → Fin 3 → ℝ := fun _ ↦ 0
      (∀ ρ : ℝ,
        let (f, vSol, w) := singleModePerturbation p k ρ X₁ X₂
        IsLinearizedCompetitionPDESolution p ℓ f vSol w) ∧
      (∀ t : ℝ, ‖X₁ t‖ = Real.exp (lam * t) * ‖v‖) ∧
      Tendsto (fun t : ℝ ↦ ‖X₁ t‖) atTop atTop := by
  obtain ⟨v, hv, hmv⟩ := exists_real_eigenvector_of_eval_charpoly_eq_zero hroot
  refine ⟨v, hv, hmv, ?_⟩
  dsimp only
  set L := p.competitionMatrix (‖k‖ ^ 2) ℓ
  set X₁ : ℝ → Fin 3 → ℝ := fun t ↦ Real.exp (lam * t) • v
  set X₂ : ℝ → Fin 3 → ℝ := fun _ ↦ 0
  have hX₁ : ∀ t : ℝ, HasDerivAt X₁ (L *ᵥ X₁ t) t := fun t ↦ by
    have hexp :=
      (Real.hasDerivAt_exp (lam * t)).comp t (by simpa using (hasDerivAt_id t).const_mul lam)
    have heq : (Real.exp (lam * t) * lam) • v = L *ᵥ X₁ t := by
      rw [Matrix.mulVec_smul, hmv, smul_smul]
    simpa [heq] using hexp.smul_const v
  have hX₂ : ∀ t : ℝ, HasDerivAt X₂ (L *ᵥ X₂ t) t := fun t ↦ by
    simpa [X₂] using hasDerivAt_const t (0 : Fin 3 → ℝ)
  have hnorm : ∀ t : ℝ, ‖X₁ t‖ = Real.exp (lam * t) * ‖v‖ := fun t ↦ by
    simp [X₁, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have htend : Tendsto (fun t : ℝ ↦ ‖X₁ t‖) atTop atTop := by
    simp_rw [hnorm]
    exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)).atTop_mul_const
      (norm_pos_iff.mpr hv)
  exact ⟨fun ρ ↦ isLinearizedCompetitionPDESolution_singleMode p ℓ ρ k hX₁ hX₂, hnorm, htend⟩

/-! ### 3. Characteristic Polynomial of `L` (`\eqref{qi0dwfuojvrbthwq8nc7rvtb9mA}`,
`\eqref{i02ro48bmn87X0}`, `\eqref{i02ro48bmn87X02}`) -/

/-- Quadratic coefficient `â₂(μ)` of the characteristic polynomial of `L`
(`\eqref{i02ro48bmn87X02}`). -/
noncomputable def compCoeffA₂ (p : ModelParams) (μ ℓ : ℝ) : ℝ :=
  (p.c + p.d) * μ + p.δ * p.vStar + p.ε - ℓ * μ * p.vStar

/-- Definitional unfolding of `compCoeffA₂`. -/
theorem compCoeffA₂_def (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₂ p μ ℓ = (p.c + p.d) * μ + p.δ * p.vStar + p.ε - ℓ * μ * p.vStar := rfl

/-- Linear coefficient `â₁(μ)` of the characteristic polynomial of `L`
(`\eqref{i02ro48bmn87X02}`). -/
noncomputable def compCoeffA₁ (p : ModelParams) (μ ℓ : ℝ) : ℝ :=
  p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
    p.δ * p.ζ * p.vStar * p.wStar -
    ℓ * μ * p.vStar * (p.δ * p.vStar + p.ε + (p.c + p.d) * μ)

/-- Definitional unfolding of `compCoeffA₁`. -/
theorem compCoeffA₁_def (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₁ p μ ℓ =
      p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
        p.δ * p.ζ * p.vStar * p.wStar - ℓ * μ * p.vStar * (p.δ * p.vStar + p.ε + (p.c + p.d) * μ) :=
  rfl

/-- Constant coefficient `â₀(μ)` of the characteristic polynomial of `L`
(`\eqref{i02ro48bmn87X02}`). -/
noncomputable def compCoeffA₀ (p : ModelParams) (μ ℓ : ℝ) : ℝ :=
  p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
    p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
    p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar - p.c * ℓ * μ ^ 2 * p.vStar * (p.δ * p.vStar +
      p.ε + p.d * μ)

/-- Definitional unfolding of `compCoeffA₀`. -/
theorem compCoeffA₀_def (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₀ p μ ℓ =
      p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
        p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
        p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar -
        p.c * ℓ * μ ^ 2 * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) := rfl

/-- Decomposition `â₂(μ) = a₂(μ) - ℓ μ v_⋆` (`\eqref{i02ro48bmn87X02}`). -/
theorem compCoeffA₂_eq_sub (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₂ p μ ℓ = compCoeffA₂ p μ 0 - ℓ * μ * p.vStar := by
  rw [compCoeffA₂_def, compCoeffA₂_def]; ring

/-- Decomposition `â₁(μ) = a₁(μ) - ℓ μ v_⋆ (δ v_⋆ + ε + (c + d) μ)`
(`\eqref{i02ro48bmn87X02}`). -/
theorem compCoeffA₁_eq_sub (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₁ p μ ℓ =
      compCoeffA₁ p μ 0 - ℓ * μ * p.vStar * (p.δ * p.vStar + p.ε + (p.c + p.d) * μ) := by
  rw [compCoeffA₁_def, compCoeffA₁_def]; ring

/-- Decomposition `â₀(μ) = a₀(μ) - c ℓ μ^2 v_⋆ (δ v_⋆ + ε + d μ)`
(`\eqref{i02ro48bmn87X02}`). -/
theorem compCoeffA₀_eq_sub (p : ModelParams) (μ ℓ : ℝ) :
    compCoeffA₀ p μ ℓ =
      compCoeffA₀ p μ 0 - p.c * ℓ * μ ^ 2 * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) := by
  rw [compCoeffA₀_def, compCoeffA₀_def]; ring

/-- **Exact characteristic polynomial of the competition matrix `L`**
(`\eqref{qi0dwfuojvrbthwq8nc7rvtb9mA}`, `\eqref{i02ro48bmn87X0}`):
`det(λ I - L) = λ^3 + â₂(μ) λ^2 + â₁(μ) λ + â₀(μ)`. -/
theorem charpoly_competitionMatrix (p : ModelParams) (μ ℓ : ℝ) :
    (p.competitionMatrix μ ℓ).charpoly =
      X ^ 3 + C (compCoeffA₂ p μ ℓ) * X ^ 2 + C (compCoeffA₁ p μ ℓ) * X +
        C (compCoeffA₀ p μ ℓ) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp only [ModelParams.competitionMatrix_def, Matrix.of_apply,
    compCoeffA₂_def, compCoeffA₁_def, compCoeffA₀_def,
    map_add, map_sub, map_mul, map_neg, map_pow, map_zero]
  ring

/-- Evaluation of `(p.competitionMatrix μ ℓ).charpoly` at `r : ℝ`. -/
theorem eval_charpoly_competitionMatrix (p : ModelParams) (μ ℓ r : ℝ) :
    (p.competitionMatrix μ ℓ).charpoly.eval r =
      r ^ 3 + compCoeffA₂ p μ ℓ * r ^ 2 + compCoeffA₁ p μ ℓ * r + compCoeffA₀ p μ ℓ := by
  rw [charpoly_competitionMatrix]; simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]

/-- Rank-one determinant identity `\eqref{qi0dwfuojvrbthwq8nc7rvtb9mA}` expressing `Q(λ)` as
`P(λ) - ℓ μ v_⋆ (λ^2 + (δ v_⋆ + ε + (c + d) μ) λ + c μ (δ v_⋆ + ε + d μ))`. -/
theorem charpoly_competitionMatrix_sub (p : ModelParams) (μ ℓ : ℝ) :
    (p.competitionMatrix μ ℓ).charpoly =
      (p.competitionMatrix μ 0).charpoly -
        C (ℓ * μ * p.vStar) *
          (X ^ 2 + C (p.δ * p.vStar + p.ε + (p.c + p.d) * μ) * X +
            C (p.c * μ * (p.δ * p.vStar + p.ε + p.d * μ))) := by
  rw [charpoly_competitionMatrix, charpoly_competitionMatrix,
    compCoeffA₂_eq_sub, compCoeffA₁_eq_sub, compCoeffA₀_eq_sub]
  simp only [map_sub, map_mul, map_pow]; ring

/-! ### 4. Scaled Coefficients at `ℓ = ς / (μ * p.vStar)` and Small-Rainfall Limits
(`\eqref{i-dpbXJm0nXZ01}`, `\eqref{i-dpbXJm0nXZ0}`) -/

/-- Rescaled quadratic coefficient `ã₂(γ, μ) = a₂(μ) - ς` (`\eqref{i-dpbXJm0nXZ0}`). -/
noncomputable def scaledCompCoeffA₂ (p : ModelParams) (ς μ : ℝ) : ℝ :=
  (p.c + p.d) * μ + p.δ * p.vStar + p.ε - ς

/-- Definitional unfolding of `scaledCompCoeffA₂`. -/
theorem scaledCompCoeffA₂_def (p : ModelParams) (ς μ : ℝ) :
    scaledCompCoeffA₂ p ς μ = (p.c + p.d) * μ + p.δ * p.vStar + p.ε - ς := rfl

/-- Rescaled linear coefficient `ã₁(γ, μ) = a₁(μ) - ς (δ v_⋆ + ε + (c + d) μ)`
(`\eqref{i-dpbXJm0nXZ0}`). -/
noncomputable def scaledCompCoeffA₁ (p : ModelParams) (ς μ : ℝ) : ℝ :=
  p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
    p.δ * p.ζ * p.vStar * p.wStar - ς * (p.δ * p.vStar + p.ε + (p.c + p.d) * μ)

/-- Definitional unfolding of `scaledCompCoeffA₁`. -/
theorem scaledCompCoeffA₁_def (p : ModelParams) (ς μ : ℝ) :
    scaledCompCoeffA₁ p ς μ =
      p.c * μ * (p.d * μ + p.δ * p.vStar + p.ε) + p.α * p.η * p.fStar * p.vStar +
        p.δ * p.ζ * p.vStar * p.wStar - ς * (p.δ * p.vStar + p.ε + (p.c + p.d) * μ) := rfl

/-- Rescaled constant coefficient `ã₀(γ, μ) = a₀(μ) - c μ ς (δ v_⋆ + ε + d μ)`
(`\eqref{i-dpbXJm0nXZ0}`). -/
noncomputable def scaledCompCoeffA₀ (p : ModelParams) (ς μ : ℝ) : ℝ :=
  p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
    p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
    p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar - p.c * μ * ς * (p.δ * p.vStar + p.ε + p.d * μ)

/-- Definitional unfolding of `scaledCompCoeffA₀`. -/
theorem scaledCompCoeffA₀_def (p : ModelParams) (ς μ : ℝ) :
    scaledCompCoeffA₀ p ς μ =
      p.c * μ * p.δ * p.ζ * p.vStar * p.wStar +
        p.α * p.η * p.fStar * p.vStar * (p.δ * p.vStar + p.ε + p.d * μ) +
        p.β * p.δ * p.η * p.fStar * p.vStar * p.wStar -
        p.c * μ * ς * (p.δ * p.vStar + p.ε + p.d * μ) := rfl

/-- For `μ ≠ 0`, `compCoeffA₂ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₂ p ς μ`. -/
theorem compCoeffA₂_div_eq_scaledCompCoeffA₂ (p : ModelParams) (ς : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    compCoeffA₂ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₂ p ς μ := by
  have hv : p.vStar ≠ 0 := p.vStar_pos.ne'
  rw [compCoeffA₂_def, scaledCompCoeffA₂_def]; field_simp [hμ, hv]

/-- For `μ ≠ 0`, `compCoeffA₁ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₁ p ς μ`. -/
theorem compCoeffA₁_div_eq_scaledCompCoeffA₁ (p : ModelParams) (ς : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    compCoeffA₁ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₁ p ς μ := by
  have hv : p.vStar ≠ 0 := p.vStar_pos.ne'
  rw [compCoeffA₁_def, scaledCompCoeffA₁_def]; field_simp [hμ, hv]

/-- For `μ ≠ 0`, `compCoeffA₀ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₀ p ς μ`. -/
theorem compCoeffA₀_div_eq_scaledCompCoeffA₀ (p : ModelParams) (ς : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    compCoeffA₀ p μ (ς / (μ * p.vStar)) = scaledCompCoeffA₀ p ς μ := by
  have hv : p.vStar ≠ 0 := p.vStar_pos.ne'
  have hcancel : (ς / (μ * p.vStar)) * μ * p.vStar = ς := by field_simp [hμ, hv]
  rw [compCoeffA₀_def, scaledCompCoeffA₀_def]
  linear_combination -p.c * μ * (p.δ * p.vStar + p.ε + p.d * μ) * hcancel

/-- Rescaled characteristic polynomial `Q(λ, ν)` at `ℓ = ς / (μ * p.vStar)` for `μ ≠ 0`
(`\eqref{i-dpbXJm0nXZ01}`). -/
theorem charpoly_competitionMatrix_div (p : ModelParams) (ς : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (p.competitionMatrix μ (ς / (μ * p.vStar))).charpoly =
      X ^ 3 + C (scaledCompCoeffA₂ p ς μ) * X ^ 2 + C (scaledCompCoeffA₁ p ς μ) * X +
        C (scaledCompCoeffA₀ p ς μ) := by
  rw [charpoly_competitionMatrix, compCoeffA₂_div_eq_scaledCompCoeffA₂ p ς hμ,
    compCoeffA₁_div_eq_scaledCompCoeffA₁ p ς hμ, compCoeffA₀_div_eq_scaledCompCoeffA₀ p ς hμ]

/-- Family of `ModelParams` obtained by varying the rainfall rate `γ > 0` while fixing positive
`(α, β, δ, ε, η, ζ, c, d)`. -/
noncomputable def pWithGamma {α β δ ε η ζ c d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (γ : ℝ) (hγ : 0 < γ) : ModelParams :=
  ⟨α, β, γ, δ, ε, η, ζ, c, d, hα, hβ, hγ, hδ, hε, hη, hζ, hc, hd⟩

/-- Stability indicator `Υ(γ)` viewed as a function of the rainfall rate `γ` for fixed
structural parameters `(α, β, δ, ε)` (`FTuring-250804.tex`, lines 451–456). -/
noncomputable def upsilonOfGamma (α β δ ε γ : ℝ) : ℝ :=
  2 * β * γ * (δ - α) / (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) + ε

/-- Definitional unfolding of `upsilonOfGamma`. -/
theorem upsilonOfGamma_def (α β δ ε γ : ℝ) :
    upsilonOfGamma α β δ ε γ =
      2 * β * γ * (δ - α) / (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) + ε := rfl

/-- Agreement of `upsilonOfGamma` with `ModelParams.upsilon`. -/
theorem upsilonOfGamma_modelParams (p : ModelParams) :
    upsilonOfGamma p.α p.β p.δ p.ε p.γ = p.upsilon := rfl

/-- Small-rainfall limit `Υ(γ) → ε` as `γ → 0` (`FTuring-250804.tex`, line 454). -/
theorem tendsto_upsilonOfGamma_nhds_zero {α β δ ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (upsilonOfGamma α β δ ε) (𝓝 0) (𝓝 ε) := by
  have hnum : ContinuousAt (fun γ : ℝ ↦ 2 * β * γ * (δ - α)) 0 := by fun_prop
  have hden : ContinuousAt
      (fun γ : ℝ ↦ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * γ * δ) + α * ε) 0 := by fun_prop
  have hden0 : Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * 0 * δ) + α * ε ≠ 0 := by
    have h1 : 0 ≤ Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * 0 * δ) := Real.sqrt_nonneg _
    have h2 : 0 < α * ε := mul_pos hα hε
    linarith
  have h0 : upsilonOfGamma α β δ ε 0 = ε := by simp [upsilonOfGamma_def]
  nth_rw 2 [← h0]
  exact (hnum.div hden hden0).add continuousAt_const

/-- Unconstrained equilibrium formula `w_⋆(γ)` extended continuously to all `γ ∈ ℝ`. -/
noncomputable def wStarOf (α β δ ε γ : ℝ) : ℝ :=
  (Real.sqrt (α ^ 2 * ε ^ 2 + 4 * α * β * δ * γ) - α * ε) / (2 * β * δ)

/-- Unconstrained equilibrium formula `v_⋆(γ)` extended continuously to all `γ ∈ ℝ`. -/
noncomputable def vStarOf (α β δ ε γ : ℝ) : ℝ :=
  β * wStarOf α β δ ε γ / α

/-- Unconstrained equilibrium formula `f_⋆(γ)` extended continuously to all `γ ∈ ℝ`. -/
noncomputable def fStarOf (α β δ ε η ζ γ : ℝ) : ℝ :=
  ζ * wStarOf α β δ ε γ / η

private lemma starOf_zero {α ε : ℝ} (β δ η ζ : ℝ) (hα : 0 < α) (hε : 0 < ε) :
    wStarOf α β δ ε 0 = 0 ∧ vStarOf α β δ ε 0 = 0 ∧ fStarOf α β δ ε η ζ 0 = 0 := by
  have hw : wStarOf α β δ ε 0 = 0 := by
    rw [wStarOf, mul_zero, add_zero, show α ^ 2 * ε ^ 2 = (α * ε) ^ 2 by ring,
      Real.sqrt_sq (mul_pos hα hε).le]
    ring
  exact ⟨hw, by simp [vStarOf, hw], by simp [fStarOf, hw]⟩

private lemma continuous_wStarOf_fst (α β δ ε : ℝ) :
    Continuous (fun ν : ℝ × ℝ ↦ wStarOf α β δ ε ν.1) := by
  unfold wStarOf; fun_prop

/-- Unconstrained rescaled quadratic coefficient `ã₂(γ, μ)` extended continuously to `ℝ × ℝ`. -/
noncomputable def scaledCompCoeffA₂Of (α β δ ε c d ς : ℝ) (ν : ℝ × ℝ) : ℝ :=
  (c + d) * ν.2 + δ * vStarOf α β δ ε ν.1 + ε - ς

/-- Unconstrained rescaled linear coefficient `ã₁(γ, μ)` extended continuously to `ℝ × ℝ`. -/
noncomputable def scaledCompCoeffA₁Of (α β δ ε η ζ c d ς : ℝ) (ν : ℝ × ℝ) : ℝ :=
  let v := vStarOf α β δ ε ν.1
  let f := fStarOf α β δ ε η ζ ν.1
  let w := wStarOf α β δ ε ν.1
  c * ν.2 * (d * ν.2 + δ * v + ε) + α * η * f * v + δ * ζ * v * w -
    ς * (δ * v + ε + (c + d) * ν.2)

/-- Unconstrained rescaled constant coefficient `ã₀(γ, μ)` extended continuously to `ℝ × ℝ`. -/
noncomputable def scaledCompCoeffA₀Of (α β δ ε η ζ c d ς : ℝ) (ν : ℝ × ℝ) : ℝ :=
  let v := vStarOf α β δ ε ν.1
  let f := fStarOf α β δ ε η ζ ν.1
  let w := wStarOf α β δ ε ν.1
  c * ν.2 * δ * ζ * v * w + α * η * f * v * (δ * v + ε + d * ν.2) +
    β * δ * η * f * v * w - c * ν.2 * ς * (δ * v + ε + d * ν.2)

/-- Unconstrained rescaled cubic polynomial `Q(lam, (γ, μ))` extended continuously to all
`(γ, μ) ∈ ℝ × ℝ`. -/
noncomputable def scaledCubicVal (α β δ ε η ζ c d ς : ℝ) (ν : ℝ × ℝ) (lam : ℝ) : ℝ :=
  lam ^ 3 + scaledCompCoeffA₂Of α β δ ε c d ς ν * lam ^ 2 +
    scaledCompCoeffA₁Of α β δ ε η ζ c d ς ν * lam +
    scaledCompCoeffA₀Of α β δ ε η ζ c d ς ν

private lemma continuous_scaledCubicVal (α β δ ε η ζ c d ς lam : ℝ) :
    Continuous (fun ν : ℝ × ℝ ↦ scaledCubicVal α β δ ε η ζ c d ς ν lam) := by
  have hw := continuous_wStarOf_fst α β δ ε
  dsimp only [scaledCubicVal, scaledCompCoeffA₂Of, scaledCompCoeffA₁Of, scaledCompCoeffA₀Of,
    vStarOf, fStarOf]
  fun_prop

/-- Limit `ã₂(γ, μ) → ε - ς` as `(γ, μ) → (0, 0)`. -/
theorem tendsto_scaledCompCoeffA₂_zero {α β δ ε c d ς : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (scaledCompCoeffA₂Of α β δ ε c d ς) (𝓝 (0, 0)) (𝓝 (ε - ς)) := by
  have hw := continuous_wStarOf_fst α β δ ε
  have hc : Continuous (fun ν : ℝ × ℝ ↦ scaledCompCoeffA₂Of α β δ ε c d ς ν) := by
    dsimp only [scaledCompCoeffA₂Of, vStarOf]; fun_prop
  have h0 : scaledCompCoeffA₂Of α β δ ε c d ς (0, 0) = ε - ς := by
    simp only [scaledCompCoeffA₂Of, (starOf_zero β δ 1 1 hα hε).2.1]; ring
  rw [← h0]; exact hc.continuousAt

/-- Limit `ã₁(γ, μ) → -ς ε` as `(γ, μ) → (0, 0)`. -/
theorem tendsto_scaledCompCoeffA₁_zero {α β δ ε η ζ c d ς : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (scaledCompCoeffA₁Of α β δ ε η ζ c d ς) (𝓝 (0, 0)) (𝓝 (-ς * ε)) := by
  have hw := continuous_wStarOf_fst α β δ ε
  have hc : Continuous (fun ν : ℝ × ℝ ↦ scaledCompCoeffA₁Of α β δ ε η ζ c d ς ν) := by
    dsimp only [scaledCompCoeffA₁Of, vStarOf, fStarOf]; fun_prop
  obtain ⟨hw0, hv0, hf0⟩ := starOf_zero β δ η ζ hα hε
  have h0 : scaledCompCoeffA₁Of α β δ ε η ζ c d ς (0, 0) = -ς * ε := by
    simp only [scaledCompCoeffA₁Of, hv0, hf0, hw0]; ring
  rw [← h0]; exact hc.continuousAt

/-- Limit `ã₀(γ, μ) → 0` as `(γ, μ) → (0, 0)`. -/
theorem tendsto_scaledCompCoeffA₀_zero {α β δ ε η ζ c d ς : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    Tendsto (scaledCompCoeffA₀Of α β δ ε η ζ c d ς) (𝓝 (0, 0)) (𝓝 0) := by
  have hw := continuous_wStarOf_fst α β δ ε
  have hc : Continuous (fun ν : ℝ × ℝ ↦ scaledCompCoeffA₀Of α β δ ε η ζ c d ς ν) := by
    dsimp only [scaledCompCoeffA₀Of, vStarOf, fStarOf]; fun_prop
  obtain ⟨hw0, hv0, hf0⟩ := starOf_zero β δ η ζ hα hε
  have h0 : scaledCompCoeffA₀Of α β δ ε η ζ c d ς (0, 0) = 0 := by
    simp only [scaledCompCoeffA₀Of, hv0, hf0, hw0]; ring
  nth_rw 3 [← h0]; exact hc.continuousAt

private lemma scaledCubicVal_zero {α β δ ε η ζ c d ς : ℝ} (hα : 0 < α) (hε : 0 < ε) (lam : ℝ) :
    scaledCubicVal α β δ ε η ζ c d ς (0, 0) lam =
      lam ^ 3 + (ε - ς) * lam ^ 2 - ς * ε * lam := by
  obtain ⟨hw0, hv0, hf0⟩ := starOf_zero β δ η ζ hα hε
  simp only [scaledCubicVal, scaledCompCoeffA₂Of, scaledCompCoeffA₁Of, scaledCompCoeffA₀Of,
    hv0, hf0, hw0]
  ring

private lemma scaledCubicVal_eq_eval_div
    {α β δ ε η ζ c d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (ς : ℝ) {γ μ : ℝ} (hγ : 0 < γ) (hμ : μ ≠ 0) (lam : ℝ) :
    let p := pWithGamma hα hβ hδ hε hη hζ hc hd γ hγ
    (p.competitionMatrix μ (ς / (μ * p.vStar))).charpoly.eval lam =
      scaledCubicVal α β δ ε η ζ c d ς (γ, μ) lam := by
  intro p
  rw [charpoly_competitionMatrix_div p ς hμ]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C,
    scaledCompCoeffA₂_def, scaledCompCoeffA₁_def, scaledCompCoeffA₀_def,
    scaledCubicVal, scaledCompCoeffA₂Of, scaledCompCoeffA₁Of, scaledCompCoeffA₀Of]
  rfl

/-- Convergence of `Q(λ, (γ, μ))` as `(γ, μ) → (0, 0)` to `λ (λ - ς) (λ + ε)` (Section 5). -/
theorem tendsto_scaledCubic_zero
    {α β δ ε η ζ c d ς : ℝ} (hα : 0 < α) (hε : 0 < ε) (lam : ℝ) :
    Tendsto (fun ν : ℝ × ℝ ↦ scaledCubicVal α β δ ε η ζ c d ς ν lam)
      (𝓝 (0, 0)) (𝓝 (lam * (lam - ς) * (lam + ε))) := by
  have hlim : scaledCubicVal α β δ ε η ζ c d ς (0, 0) lam = lam * (lam - ς) * (lam + ε) := by
    rw [scaledCubicVal_zero hα hε]; ring
  rw [← hlim]
  exact (continuous_scaledCubicVal α β δ ε η ζ c d ς lam).continuousAt

/-! ### 5. Plant-Competition Instability for Small Wavenumbers and Small Rainfall
(Theorem `TR5r3ee` and Small-Rainfall Stability Contrast) -/

private lemma isHurwitzStable_jacobian_E₁_of_upsilon_pos (p : ModelParams)
    (hυ : 0 < p.upsilon) : p.jacobian_E₁.IsHurwitzStable := by
  have hfac : 0 < p.δ * p.ζ * p.vStar * p.wStar := by
    have := p.hδ; have := p.hζ; have := p.vStar_pos; have := p.wStar_pos; positivity
  have hpoly : 0 < p.hurwitzPoly 0 := by rw [p.hurwitzPoly_zero]; exact mul_pos hfac hυ
  have hprod : p.modeCoeffA₀ 0 < p.modeCoeffA₂ 0 * p.modeCoeffA₁ 0 := by
    linarith [p.hurwitzPoly_eq 0, mul_comm (p.modeCoeffA₁ 0) (p.modeCoeffA₂ 0)]
  rw [← p.modeMatrix_zero]
  exact Matrix.isHurwitzStable_fin_three_of_routhHurwitz (p.charpoly_modeMatrix 0)
    (p.modeCoeffA₂_pos le_rfl) (p.modeCoeffA₁_pos le_rfl) (p.modeCoeffA₀_pos le_rfl) hprod

private lemma aeval_ofReal_eq_zero_iff {P : ℝ[X]} {lam : ℝ} :
    aeval (lam : ℂ) P = 0 ↔ P.eval lam = 0 := by
  have hcast : aeval (algebraMap ℝ ℂ lam) P = algebraMap ℝ ℂ (P.eval lam) := by
    rw [Polynomial.aeval_algebraMap_apply, Polynomial.aeval_def, Algebra.algebraMap_self,
      Polynomial.eval₂_id]
  change aeval (algebraMap ℝ ℂ lam) P = 0 ↔ _
  rw [hcast, map_eq_zero_iff _ Complex.ofReal_injective]

/-- Unstable plant-competition mode predicate at wavevector `k` and competition strength `ℓ`:
the competition matrix `L = p.competitionMatrix (‖k‖ ^ 2) ℓ` fails to be Hurwitz stable and admits
a positive real eigenvalue `lam > 0` with nonzero eigenvector `v` generating an exponentially
growing single-mode solution of `IsLinearizedCompetitionPDESolution p ℓ`. -/
def HasUnstableCompetitionMode {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) : Prop :=
  ¬ (p.competitionMatrix (‖k‖ ^ 2) ℓ).IsHurwitzStable ∧
    ∃ (lam : ℝ) (v : Fin 3 → ℝ), 0 < lam ∧ v ≠ 0 ∧
      p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ v = lam • v ∧
      (∀ ρ : ℝ,
        let (f, vSol, w) := singleModePerturbation p k ρ
          (fun t ↦ Real.exp (lam * t) • v) (fun _ ↦ 0)
        IsLinearizedCompetitionPDESolution p ℓ f vSol w) ∧
      (∀ t : ℝ, ‖Real.exp (lam * t) • v‖ = Real.exp (lam * t) * ‖v‖) ∧
      Tendsto (fun t : ℝ ↦ ‖Real.exp (lam * t) • v‖) atTop atTop

/-- Definitional unfolding of `HasUnstableCompetitionMode`. -/
theorem hasUnstableCompetitionMode_def {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    HasUnstableCompetitionMode p k ℓ =
      (¬ (p.competitionMatrix (‖k‖ ^ 2) ℓ).IsHurwitzStable ∧
        ∃ (lam : ℝ) (v : Fin 3 → ℝ), 0 < lam ∧ v ≠ 0 ∧
          p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ v = lam • v ∧
          (∀ ρ : ℝ,
            let (f, vSol, w) := singleModePerturbation p k ρ
              (fun t ↦ Real.exp (lam * t) • v) (fun _ ↦ 0)
            IsLinearizedCompetitionPDESolution p ℓ f vSol w) ∧
          (∀ t : ℝ, ‖Real.exp (lam * t) • v‖ = Real.exp (lam * t) * ‖v‖) ∧
          Tendsto (fun t : ℝ ↦ ‖Real.exp (lam * t) • v‖) atTop atTop) :=
  rfl

/-- Characterization of `HasUnstableCompetitionMode`. -/
theorem hasUnstableCompetitionMode_iff {n : ℕ} (p : ModelParams)
    (k : EuclideanSpace ℝ (Fin n)) (ℓ : ℝ) :
    HasUnstableCompetitionMode p k ℓ ↔
      ¬ (p.competitionMatrix (‖k‖ ^ 2) ℓ).IsHurwitzStable ∧
        ∃ (lam : ℝ) (v : Fin 3 → ℝ), 0 < lam ∧ v ≠ 0 ∧
          p.competitionMatrix (‖k‖ ^ 2) ℓ *ᵥ v = lam • v ∧
          (∀ ρ : ℝ,
            let (f, vSol, w) := singleModePerturbation p k ρ
              (fun t ↦ Real.exp (lam * t) • v) (fun _ ↦ 0)
            IsLinearizedCompetitionPDESolution p ℓ f vSol w) ∧
          (∀ t : ℝ, ‖Real.exp (lam * t) • v‖ = Real.exp (lam * t) * ‖v‖) ∧
          Tendsto (fun t : ℝ ↦ ‖Real.exp (lam * t) • v‖) atTop atTop :=
  Iff.rfl

/-- **Theorem `TR5r3ee`**: For positive `(α, β, δ, ε, η, ζ, c, d)` and
`ς ∈ (0, ε)`, there exist `k₀ > 0` and `γ₀ > 0` such that for all `0 < ‖k‖ < k₀` and
`0 < γ < γ₀`, letting `ℓ := ς / (‖k‖ ^ 2 * v_⋆)`, the competition mode matrix `L` has a positive
real eigenvalue, fails to be Hurwitz stable, and admits an exponentially growing single-mode
solution of `IsLinearizedCompetitionPDESolution p ℓ`. -/
theorem theorem_TR5r3ee
    {α β δ ε η ζ c d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (ς : ℝ) (hς : 0 < ς) (hςε : ς < ε) :
    ∃ k₀ γ₀ : ℝ, 0 < k₀ ∧ 0 < γ₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), 0 < ‖k‖ → ‖k‖ < k₀ →
        ∀ (γ : ℝ) (hγ : 0 < γ), γ < γ₀ →
          let p := pWithGamma hα hβ hδ hε hη hζ hc hd γ hγ
          let ℓ := ς / (‖k‖ ^ 2 * p.vStar)
          (∃ lam : ℝ, 0 < lam ∧
            aeval (lam : ℂ) (p.competitionMatrix (‖k‖ ^ 2) ℓ).charpoly = 0) ∧
          HasUnstableCompetitionMode p k ℓ := by
  have hlow0 : scaledCubicVal α β δ ε η ζ c d ς (0, 0) (ς / 2) < 0 := by
    rw [scaledCubicVal_zero hα hε]; nlinarith [sq_pos_of_pos hς, show 0 < ς / 2 + ε by linarith]
  have hhigh0 : 0 < scaledCubicVal α β δ ε η ζ c d ς (0, 0) ((ς + ε) / 2) := by
    rw [scaledCubicVal_zero hα hε]
    nlinarith [mul_pos (mul_pos (by linarith : 0 < (ς + ε) / 2)
      (by linarith : 0 < (ς + ε) / 2 - ς)) (by linarith : 0 < (ς + ε) / 2 + ε)]
  have hev_both : ∀ᶠ ν : ℝ × ℝ in 𝓝 (0, 0),
      scaledCubicVal α β δ ε η ζ c d ς ν (ς / 2) < 0 ∧
        0 < scaledCubicVal α β δ ε η ζ c d ς ν ((ς + ε) / 2) :=
    ((continuous_scaledCubicVal α β δ ε η ζ c d ς (ς / 2)).continuousAt.tendsto.eventually
      (Iio_mem_nhds hlow0)).and
      ((continuous_scaledCubicVal α β δ ε η ζ c d ς
        ((ς + ε) / 2)).continuousAt.tendsto.eventually (Ioi_mem_nhds hhigh0))
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_both
  obtain ⟨Pγ, hPγ, Pμ, hPμ, hP⟩ := hev_both
  obtain ⟨γ₀, hγ₀, hballγ⟩ := Metric.mem_nhds_iff.mp hPγ
  obtain ⟨μ₀, hμ₀, hballμ⟩ := Metric.mem_nhds_iff.mp hPμ
  refine ⟨Real.sqrt μ₀, γ₀, Real.sqrt_pos.mpr hμ₀, hγ₀, fun {n} k hk_pos hk_lt γ hγ hγ_lt ↦ ?_⟩
  dsimp only
  set p := pWithGamma hα hβ hδ hε hη hζ hc hd γ hγ
  set μ := ‖k‖ ^ 2
  set ℓ := ς / (μ * p.vStar)
  have hμ_pos : 0 < μ := sq_pos_of_pos hk_pos
  have hμ_lt : μ < μ₀ := by
    simpa only [μ, Real.sq_sqrt hμ₀.le] using (by nlinarith : ‖k‖ ^ 2 < Real.sqrt μ₀ ^ 2)
  obtain ⟨hlow, hhigh⟩ := hP
    (hballγ (a := γ) (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hγ] using hγ_lt))
    (hballμ (a := μ) (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hμ_pos] using hμ_lt))
  rw [← scaledCubicVal_eq_eval_div hα hβ hδ hε hη hζ hc hd ς hγ hμ_pos.ne'] at hlow hhigh
  have hcont_eval : Continuous (fun r : ℝ ↦ (p.competitionMatrix μ ℓ).charpoly.eval r) := by
    simp_rw [eval_charpoly_competitionMatrix]; fun_prop
  obtain ⟨lam, hlam_mem, hlam_root⟩ := intermediate_value_Icc
    (by linarith : ς / 2 ≤ (ς + ε) / 2) hcont_eval.continuousOn ⟨hlow.le, hhigh.le⟩
  dsimp only at hlam_root
  have hlam_pos : 0 < lam := by linarith [hlam_mem.1]
  have haeval_root : aeval (lam : ℂ) (p.competitionMatrix μ ℓ).charpoly = 0 :=
    aeval_ofReal_eq_zero_iff.mpr hlam_root
  have hnot_stab : ¬ (p.competitionMatrix μ ℓ).IsHurwitzStable := fun hstab ↦ by
    have hre := Matrix.isHurwitzStable_iff.mp hstab (lam : ℂ) haeval_root
    simp only [Complex.ofReal_re] at hre; linarith
  obtain ⟨v, hv, hmv, hsol, hnorm, htend⟩ :=
    exists_growing_singleMode_of_pos_eigenvalue p k ℓ lam hlam_pos hlam_root
  exact ⟨⟨lam, hlam_pos, haeval_root⟩,
    (hasUnstableCompetitionMode_iff p k ℓ).mpr
      ⟨hnot_stab, lam, v, hlam_pos, hv, hmv, hsol, hnorm, htend⟩⟩

/-- **Small-rainfall plant-competition instability contrast (`FTuring-250804.tex`, lines
451–456)**: for positive `(α, β, δ, ε, η, ζ, c, d)` and `ς ∈ (0, ε)`, there exist `k₀ > 0` and
`γ₀ > 0` such that for all `0 < ‖k‖ < k₀` and `0 < γ < γ₀` with `ℓ := ς / (‖k‖ ^ 2 * p.vStar)`:
(i) without plant competition, `0 < p.upsilon`, `p.jacobian_E₁.IsHurwitzStable`, and
`(p.modeMatrix (‖k‖ ^ 2)).IsHurwitzStable`;
(ii) with plant competition, `p.competitionMatrix (‖k‖ ^ 2) ℓ` has a positive real eigenvalue and
satisfies `HasUnstableCompetitionMode p k ℓ`. -/
theorem theorem_TR5r3ee_competition_induced_instability
    {α β δ ε η ζ c d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) (hε : 0 < ε)
    (hη : 0 < η) (hζ : 0 < ζ) (hc : 0 < c) (hd : 0 < d)
    (ς : ℝ) (hς : 0 < ς) (hςε : ς < ε) :
    ∃ k₀ γ₀ : ℝ, 0 < k₀ ∧ 0 < γ₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), 0 < ‖k‖ → ‖k‖ < k₀ →
        ∀ (γ : ℝ) (hγ : 0 < γ), γ < γ₀ →
          let p := pWithGamma hα hβ hδ hε hη hζ hc hd γ hγ
          let ℓ := ς / (‖k‖ ^ 2 * p.vStar)
          (0 < p.upsilon ∧
            p.jacobian_E₁.IsHurwitzStable ∧
            (p.modeMatrix (‖k‖ ^ 2)).IsHurwitzStable) ∧
          (∃ lam : ℝ, 0 < lam ∧
            (p.competitionMatrix (‖k‖ ^ 2) ℓ).charpoly.eval lam = 0) ∧
          HasUnstableCompetitionMode p k ℓ := by
  obtain ⟨k₀, γ₁, hk₀, hγ₁, hTR⟩ := theorem_TR5r3ee hα hβ hδ hε hη hζ hc hd ς hς hςε
  obtain ⟨γ₂, hγ₂, hball⟩ := Metric.mem_nhds_iff.mp
    ((tendsto_upsilonOfGamma_nhds_zero (β := β) (δ := δ) hα hε).eventually (Ioi_mem_nhds hε))
  refine ⟨k₀, min γ₁ γ₂, hk₀, lt_min hγ₁ hγ₂, fun {n} k hk_pos hk_lt γ hγ hγ_lt ↦ ?_⟩
  dsimp only
  set p := pWithGamma hα hβ hδ hε hη hζ hc hd γ hγ
  have hu_pos : 0 < p.upsilon := hball (a := γ) (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hγ] using
      lt_of_lt_of_le hγ_lt (min_le_right γ₁ γ₂))
  obtain ⟨⟨lam, hlam_pos, haeval_root⟩, hunstable⟩ :=
    hTR k hk_pos hk_lt γ hγ (lt_of_lt_of_le hγ_lt (min_le_left γ₁ γ₂))
  exact ⟨⟨hu_pos, isHurwitzStable_jacobian_E₁_of_upsilon_pos p hu_pos,
      p.isHurwitzStable_modeMatrix_of_upsilon_nonneg hu_pos.le (sq_pos_of_pos hk_pos)⟩,
    ⟨lam, hlam_pos, aeval_ofReal_eq_zero_iff.mp haeval_root⟩, hunstable⟩

/-- Non-vacuity witness instantiating `theorem_TR5r3ee_competition_induced_instability` on the
unit parameter regime `α = β = δ = ε = η = ζ = c = d = 1`, `ς = 1 / 2` (Figure `RootPlot.pdf`). -/
theorem exists_competition_instability_unitParams :
    ∃ k₀ γ₀ : ℝ, 0 < k₀ ∧ 0 < γ₀ ∧
      ∀ {n : ℕ} (k : EuclideanSpace ℝ (Fin n)), 0 < ‖k‖ → ‖k‖ < k₀ →
        ∀ (γ : ℝ) (hγ : 0 < γ), γ < γ₀ →
          let p :=
            pWithGamma zero_lt_one zero_lt_one zero_lt_one zero_lt_one
              zero_lt_one zero_lt_one zero_lt_one zero_lt_one γ hγ
          let ℓ := (1 / 2 : ℝ) / (‖k‖ ^ 2 * p.vStar)
          (0 < p.upsilon ∧ p.jacobian_E₁.IsHurwitzStable ∧
            (p.modeMatrix (‖k‖ ^ 2)).IsHurwitzStable) ∧
          (∃ lam : ℝ, 0 < lam ∧
            (p.competitionMatrix (‖k‖ ^ 2) ℓ).charpoly.eval lam = 0) ∧
          HasUnstableCompetitionMode p k ℓ :=
  theorem_TR5r3ee_competition_induced_instability zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one zero_lt_one zero_lt_one zero_lt_one zero_lt_one (1 / 2)
    (by norm_num) (by norm_num)

end Papers.arxiv_2509_04766
