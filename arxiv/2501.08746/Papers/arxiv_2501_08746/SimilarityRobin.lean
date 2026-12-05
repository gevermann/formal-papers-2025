module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julieta Bollati, Ernesto A. Borrego
   Rodriguez, Adriana C. Briozzo, Colin Rogers, "A class of moving boundary problems with an
   exponential source term", arXiv:2501.08746v1, https://arxiv.org/abs/2501.08746v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08746.CalculusHelpers
public import Papers.arxiv_2501_08746.SimilarityODE
public import Papers.arxiv_2501_08746.SimilarityDirichlet
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 3 (Part 2): Robin-Neumann Similarity Solutions (`arXiv:2501.08746`)

Formalizes Theorem 3.3 (`main.tex:731-768`) under standard Lean axioms on top of
`SimilarityODE` and `SimilarityDirichlet`:
1. Transcendental root existence/uniqueness (`existsUnique_robinNeumann_gamma`) and ODE
   characterization (`theorem_3_3_robinNeumann_ode_iff`).
2. Theorem 3.3 similarity solution (`theorem_3_3_robinNeumann_similarity_solution`), existence and
   uniqueness (`theorem_3_3_existsUnique_robinNeumann_similarity`), profile uniqueness
   (`theorem_3_3_robinNeumann_profile_unique`), and PDE uniqueness
   (`theorem_3_3_pde_similarity_unique`).
-/

public section

noncomputable section

open Filter Set Real TauCeti.Real
open scoped Topology

namespace Papers.arxiv_2501_08746

private theorem neg_sq_similarityEta (z : ℝ) {t : ℝ} (ht : 0 < t) :
    -(z / (2 * Real.sqrt t)) ^ 2 = -z ^ 2 / (4 * t) := by
  rw [div_pow, mul_pow, Real.sq_sqrt ht.le]; ring

private theorem robinNeumannGammaG_zero (v₀ h₀ L₀ : ℝ) :
    robinNeumannGammaG v₀ h₀ L₀ 0 = 2 * v₀ * h₀ := by simp [robinNeumannGammaG_apply]

private theorem robinNeumannGammaG_cutoff {v₀ h₀ L₀ : ℝ} (hL₀ : L₀ ≠ 0) :
    robinNeumannGammaG v₀ h₀ L₀ (2 * v₀ * h₀ / L₀) = 0 := by
  rw [robinNeumannGammaG_apply, mul_div_cancel₀ _ hL₀, sub_self, zero_mul]

private theorem robinNeumannGammaF_zero (w_m₀ L₀ h₀ ε : ℝ) :
    robinNeumannGammaF w_m₀ L₀ h₀ ε 0 = 2 * w_m₀ * h₀ * ε := by
  rw [robinNeumannGammaF_apply, erf_zero]; ring

private theorem robinNeumann_denom_pos {γ h₀ ε : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    0 < Real.sqrt Real.pi * erf γ + 2 * h₀ * ε := by
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity

private theorem robinNeumann_denom_ne_zero {γ h₀ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀) :
    Real.sqrt Real.pi * erf γ + 2 * h₀ * ε ≠ 0 :=
  (robinNeumann_denom_pos hγ hε hh₀).ne'

/-! ### 1. Theorem 3.3: Particular Case with a Robin-Neumann Condition -/

/-- Derivative of `robinNeumannGammaG v₀ h₀ L₀`. -/
theorem hasDerivAt_robinNeumannGammaG (v₀ h₀ L₀ γ : ℝ) :
    HasDerivAt (robinNeumannGammaG v₀ h₀ L₀)
      ((-L₀ - 2 * γ * (2 * v₀ * h₀ - L₀ * γ)) * Real.exp (-γ ^ 2)) γ := by
  rw [robinNeumannGammaG_def]
  exact (((hasDerivAt_const γ (2 * v₀ * h₀)).sub ((hasDerivAt_id γ).const_mul L₀)).mul
    ((hasDerivAt_pow 2 γ).neg).exp).congr_deriv (by dsimp; ring)

/-- Strict negativity of `deriv (robinNeumannGammaG v₀ h₀ L₀) γ` on `(0, 2 v₀ h₀ / L₀]`. -/
theorem deriv_robinNeumannGammaG_neg {v₀ h₀ L₀ γ : ℝ}
    (hL₀ : 0 < L₀) (hγ : 0 < γ) (hγ_le : γ ≤ 2 * v₀ * h₀ / L₀) :
    deriv (robinNeumannGammaG v₀ h₀ L₀) γ < 0 := by
  rw [(hasDerivAt_robinNeumannGammaG v₀ h₀ L₀ γ).deriv]
  have hmul := mul_le_mul_of_nonneg_left hγ_le hL₀.le
  rw [mul_div_cancel₀ _ hL₀.ne'] at hmul
  exact mul_neg_of_neg_of_pos (by nlinarith) (Real.exp_pos _)

/-- Derivative of `robinNeumannGammaF w_m₀ L₀ h₀ ε`. -/
theorem hasDerivAt_robinNeumannGammaF (w_m₀ L₀ h₀ ε γ : ℝ) :
    HasDerivAt (robinNeumannGammaF w_m₀ L₀ h₀ ε)
      ((2 * L₀ * γ) * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) +
        (w_m₀ + L₀ * γ ^ 2) * (2 * Real.exp (-γ ^ 2))) γ := by
  rw [robinNeumannGammaF_def]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  convert (((hasDerivAt_const γ w_m₀).add ((hasDerivAt_pow 2 γ).const_mul L₀)).mul
    (((hasDerivAt_erf γ).const_mul (Real.sqrt Real.pi)).add_const (2 * h₀ * ε))) using 1
  dsimp only [Pi.add_apply]; field_simp [hsqrt]; ring

/-- Strict positivity of `deriv (robinNeumannGammaF w_m₀ L₀ h₀ ε) γ` for `γ > 0`. -/
theorem deriv_robinNeumannGammaF_pos {w_m₀ L₀ h₀ ε γ : ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hγ : 0 < γ) :
    0 < deriv (robinNeumannGammaF w_m₀ L₀ h₀ ε) γ := by
  rw [(hasDerivAt_robinNeumannGammaF w_m₀ L₀ h₀ ε γ).deriv]
  have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity

/-- Strict antitonicity of `G(γ) - F(γ)` on `[0, 2 v₀ h₀ / L₀]`. -/
theorem strictAntiOn_robinNeumannGammaDiff {L₀ h₀ v₀ w_m₀ ε : ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) :
    StrictAntiOn (fun γ ↦ robinNeumannGammaG v₀ h₀ L₀ γ - robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
      (Icc 0 (2 * v₀ * h₀ / L₀)) := by
  have hderiv : ∀ γ, HasDerivAt
      (fun x ↦ robinNeumannGammaG v₀ h₀ L₀ x - robinNeumannGammaF w_m₀ L₀ h₀ ε x)
      ((-L₀ - 2 * γ * (2 * v₀ * h₀ - L₀ * γ)) * Real.exp (-γ ^ 2) -
        ((2 * L₀ * γ) * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) +
          (w_m₀ + L₀ * γ ^ 2) * (2 * Real.exp (-γ ^ 2)))) γ :=
    fun γ ↦ (hasDerivAt_robinNeumannGammaG v₀ h₀ L₀ γ).sub
      (hasDerivAt_robinNeumannGammaF w_m₀ L₀ h₀ ε γ)
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (2 * v₀ * h₀ / L₀))
    (continuous_iff_continuousAt.mpr fun γ ↦ (hderiv γ).continuousAt).continuousOn fun γ hγ ↦ ?_
  rw [interior_Icc] at hγ
  have hG' := deriv_robinNeumannGammaG_neg hL₀ hγ.1 hγ.2.le
  have hF' := deriv_robinNeumannGammaF_pos hL₀ hh₀ hwm₀ hε hγ.1
  rw [(hasDerivAt_robinNeumannGammaG v₀ h₀ L₀ γ).deriv] at hG'
  rw [(hasDerivAt_robinNeumannGammaF w_m₀ L₀ h₀ ε γ).deriv] at hF'
  rw [(hderiv γ).deriv]; linarith

/-- Any positive root of `(30)` lies strictly below `2 v₀ h₀ / L₀`. -/
theorem robinNeumann_gamma_lt_cutoff {v₀ h₀ L₀ w_m₀ ε γ : ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hγ : 0 < γ)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    γ < 2 * v₀ * h₀ / L₀ := by
  by_contra hnot; push Not at hnot
  have hmul := mul_le_mul_of_nonneg_left hnot hL₀.le
  rw [mul_div_cancel₀ _ hL₀.ne'] at hmul
  have hG : robinNeumannGammaG v₀ h₀ L₀ γ ≤ 0 := by
    rw [robinNeumannGammaG_apply]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hF : 0 < robinNeumannGammaF w_m₀ L₀ h₀ ε γ := by
    rw [robinNeumannGammaF_apply]
    have := erf_pos hγ; have := Real.sqrt_pos.mpr Real.pi_pos; positivity
  linarith

/-- Existence and uniqueness of a positive root `γ > 0` to `(30)`. -/
theorem existsUnique_robinNeumann_gamma {L₀ h₀ v₀ w_m₀ ε : ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) :
    ∃! γ : ℝ, 0 < γ ∧
      robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ := by
  have hv₀_pos : 0 < v₀ := lt_of_le_of_lt (mul_nonneg hε hwm₀) hv₀
  let γMax : ℝ := 2 * v₀ * h₀ / L₀
  have hγMax_pos : 0 < γMax := by positivity
  let H : ℝ → ℝ := fun γ ↦
    robinNeumannGammaG v₀ h₀ L₀ γ - robinNeumannGammaF w_m₀ L₀ h₀ ε γ
  have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun γ ↦
    ((hasDerivAt_robinNeumannGammaG v₀ h₀ L₀ γ).sub
      (hasDerivAt_robinNeumannGammaF w_m₀ L₀ h₀ ε γ)).continuousAt
  have hH0 : 0 < H 0 := by
    dsimp only [H]; rw [robinNeumannGammaG_zero, robinNeumannGammaF_zero]; nlinarith
  have hHMax : H γMax < 0 := by
    dsimp only [H]; rw [robinNeumannGammaG_cutoff hL₀.ne', robinNeumannGammaF_apply]
    have := erf_pos hγMax_pos; have := Real.sqrt_pos.mpr Real.pi_pos
    have hF_pos : 0 < (w_m₀ + L₀ * γMax ^ 2) * (Real.sqrt Real.pi * erf γMax + 2 * h₀ * ε) := by
      positivity
    linarith
  obtain ⟨γ, hγ_mem, hHγ⟩ := intermediate_value_Icc' hγMax_pos.le hH_cont.continuousOn
    ⟨hHMax.le, hH0.le⟩
  have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_mem.1 (by rintro rfl; linarith)
  refine ⟨γ, ⟨hγ_pos, sub_eq_zero.mp hHγ⟩, fun γ' ⟨hγ'_pos, hEq'⟩ ↦ ?_⟩
  exact (strictAntiOn_robinNeumannGammaDiff hL₀ hh₀ hwm₀ hε).injOn
    ⟨hγ'_pos.le, (robinNeumann_gamma_lt_cutoff hL₀ hh₀ hwm₀ hε hγ'_pos hEq').le⟩ hγ_mem
    ((sub_eq_zero.mpr hEq').trans hHγ.symm)

/-- Algebraic characterization of Robin-Neumann similarity ODE solutions within `similarityFuncT`.
-/
theorem theorem_3_3_robinNeumann_ode_iff {ε L₀ v₀ h₀ w_m₀ C D γ : ℝ}
    (hγ : 0 < γ) (hden : Real.sqrt Real.pi * erf γ + 2 * h₀ * ε ≠ 0) :
    IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ (similarityFuncT C D) γ ↔
      C = robinNeumannCoeffC v₀ h₀ L₀ ε γ ∧
      D = robinNeumannCoeffD v₀ h₀ L₀ ε γ ∧
      robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ := by
  rw [isRobinNeumannSimilarityODESolution_iff, robinNeumannCoeffC_apply,
    robinNeumannCoeffD_apply, robinNeumannGammaG_apply, robinNeumannGammaF_apply]
  constructor
  · rintro ⟨_, _, hderivγ, hvalγ, hderiv0⟩
    rw [deriv_similarityFuncT] at hderivγ
    rw [deriv_similarityFuncT_zero, similarityFuncT_zero] at hderiv0
    have hC : C = (2 * h₀ * v₀ - L₀ * γ) / (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by
      rw [eq_div_iff hden]; linarith
    have hD : D = -(2 * L₀ * γ * h₀ * ε + 2 * h₀ * v₀ * Real.sqrt Real.pi * erf γ) /
        (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε) := by
      rw [eq_div_iff hden, hderiv0, hC]; field_simp [hden]; ring
    rw [similarityFuncT_apply, similarityBasisPhi_apply] at hvalγ
    have hTγ' : C * Real.exp (-γ ^ 2) - L₀ * γ ^ 2 = w_m₀ := by
      calc C * Real.exp (-γ ^ 2) - L₀ * γ ^ 2
          = C * (Real.exp (-γ ^ 2) + Real.sqrt Real.pi * γ * erf γ) + D * γ -
              γ * (C * Real.sqrt Real.pi * erf γ + D) - L₀ * γ ^ 2 := by ring
        _ = w_m₀ := by rw [hvalγ, hderivγ]; ring
    rw [hC] at hTγ'
    have hmul := congrArg (fun u ↦ u * (Real.sqrt Real.pi * erf γ + 2 * h₀ * ε)) hTγ'
    field_simp [hden] at hmul; exact ⟨hC, hD, by linarith⟩
  · rintro ⟨rfl, rfl, htrans⟩
    refine ⟨hγ, fun η _ _ ↦ similarityFuncT_ode _ _ η,
      by rw [deriv_similarityFuncT]; field_simp [hden]; ring,
      by rw [similarityFuncT_apply, similarityBasisPhi_apply]; field_simp [hden]; linarith,
      by rw [deriv_similarityFuncT_zero, similarityFuncT_zero]; field_simp [hden]; ring⟩

/-- Bridge identity rewriting `robinNeumannSimilarityW` via `similarityFuncT` for `t > 0`. -/
theorem robinNeumannSimilarityW_eq_similarityFuncT (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t =
      2 * Real.sqrt t *
        similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
          (robinNeumannCoeffD v₀ h₀ L₀ ε γ) (similarityEta z t) := by
  rw [robinNeumannSimilarityW_apply, similarityFuncT_apply, similarityBasisPhi_apply,
    robinNeumannCoeffC_apply, robinNeumannCoeffD_apply, similarityEta_apply,
    neg_sq_similarityEta z ht]
  field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

/-- Derivative of the Robin-Neumann similarity free boundary `s^ε(t) = 2 γ √t` for `t > 0`. -/
theorem deriv_robinNeumannSimilarityS (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    deriv (robinNeumannSimilarityS γ) t = γ / Real.sqrt t := by
  rw [robinNeumannSimilarityS_def,
    ← dirichletSimilarityS_def]; exact deriv_dirichletSimilarityS γ ht

/-- Similarity variable evaluated along the Robin-Neumann free boundary `z = 2 γ √t`. -/
theorem similarityEta_at_robinNeumann_boundary (γ : ℝ) {t : ℝ} (ht : 0 < t) :
    similarityEta (robinNeumannSimilarityS γ t) t = γ := by
  rw [robinNeumannSimilarityS_apply, ← dirichletSimilarityS_apply]
  exact similarityEta_at_boundary γ ht

/-- Explicit first spatial derivative of `robinNeumannSimilarityW` for `t > 0`. -/
theorem robinNeumannSimilarityW_partialSpace (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t =
      robinNeumannCoeffC v₀ h₀ L₀ ε γ * Real.sqrt Real.pi * erf (z / (2 * Real.sqrt t)) +
        robinNeumannCoeffD v₀ h₀ L₀ ε γ := by
  rw [partialSpace_congr_space (v := fun ξ τ ↦ 2 * Real.sqrt τ *
      similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γ) (robinNeumannCoeffD v₀ h₀ L₀ ε γ)
        (similarityEta ξ τ)) (fun ξ ↦ robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ ξ ht),
    similarity_partialSpace ht (differentiable_similarityFuncT _ _ _),
    deriv_similarityFuncT, similarityEta_apply]

/-- Explicit second spatial derivative of `robinNeumannSimilarityW` for `t > 0`. -/
theorem robinNeumannSimilarityW_partialSpace2 (v₀ h₀ L₀ ε γ z : ℝ) {t : ℝ} (ht : 0 < t) :
    partialSpace2 (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) z t =
      (robinNeumannCoeffC v₀ h₀ L₀ ε γ / Real.sqrt t) * Real.exp (-z ^ 2 / (4 * t)) := by
  rw [partialSpace2_congr_space (v := fun ξ τ ↦ 2 * Real.sqrt τ *
      similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γ) (robinNeumannCoeffD v₀ h₀ L₀ ε γ)
        (similarityEta ξ τ)) (fun ξ ↦ robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ ξ ht),
    similarity_partialSpace2 ht (differentiable_similarityFuncT _ _)
      (differentiable_deriv_similarityFuncT _ _ _),
    deriv2_similarityFuncT, similarityEta_apply, neg_sq_similarityEta z ht]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Theorem 3.3 (sufficiency): if `γ > 0`, `ε ≥ 0`, `h₀ > 0`, and `γ` solves `(30)`, then
`(robinNeumannSimilarityW, robinNeumannSimilarityS)` solves `(P_1^*)`. -/
theorem theorem_3_3_robinNeumann_similarity_solution
    {ε L₀ v₀ h₀ w_m₀ γ : ℝ} (hγ : 0 < γ) (hε : 0 ≤ ε) (hh₀ : 0 < h₀)
    (htrans : robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ) :
    IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat L₀)
      (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀)
      (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) (robinNeumannSimilarityS γ) := by
  let C := robinNeumannCoeffC v₀ h₀ L₀ ε γ
  let D := robinNeumannCoeffD v₀ h₀ L₀ ε γ
  let T := similarityFuncT C D
  obtain ⟨_, _, hT'γ, hTγ, hT'0⟩ := isRobinNeumannSimilarityODESolution_iff.mp
    ((theorem_3_3_robinNeumann_ode_iff hγ (robinNeumann_denom_ne_zero hγ hε hh₀)).mpr
      ⟨rfl, rfl, htrans⟩)
  let W : ℝ → ℝ → ℝ := fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)
  have hW_eq : ∀ ξ τ, 0 < τ → robinNeumannSimilarityW v₀ h₀ L₀ ε γ ξ τ = W ξ τ :=
    fun ξ _ hτ ↦ robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ ξ hτ
  have hw_reg : IsClassicalHeatRegOn (robinNeumannSimilarityW v₀ h₀ L₀ ε γ)
      (movingDomain (robinNeumannSimilarityS γ)) := by
    let Ω := movingDomain (robinNeumannSimilarityS γ)
    have hΩ_pos : ∀ p ∈ Ω, (0 : ℝ) < p.2 := fun p hp ↦ (mem_movingDomain_iff.mp hp).1
    have hη_cont : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 / (2 * Real.sqrt p.2)) Ω :=
      continuousOn_fst.div ((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2)
        fun p hp ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
    have hT_c : ContinuousOn T univ := (differentiable_similarityFuncT C D).continuous.continuousOn
    have hinv_s : ContinuousOn (fun p : ℝ × ℝ ↦ 1 / Real.sqrt p.2) Ω :=
      continuousOn_const.div (continuous_sqrt.comp continuous_snd).continuousOn
        fun p hp ↦ (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
    rw [isClassicalHeatRegOn_iff]
    refine ⟨?_, ?_, ?_, ?_, fun p hp ↦ ?_⟩
    · refine (((continuous_sqrt.comp continuous_snd).continuousOn.const_mul 2).mul
        (hT_c.comp hη_cont (mapsTo_univ _ _))).congr fun p hp ↦ ?_
      dsimp only [Function.uncurry]; rw [hW_eq p.1 p.2 (hΩ_pos p hp)]
      simp only [W, similarityEta_apply, Pi.mul_apply, Function.comp_apply]
    · refine (((continuous_erf.continuousOn.comp hη_cont (mapsTo_univ _ _)).const_mul
        (C * Real.sqrt Real.pi)).add continuousOn_const).congr
        fun p hp ↦ robinNeumannSimilarityW_partialSpace v₀ h₀ L₀ ε γ p.1 (hΩ_pos p hp)
    · have hη_s : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1 / (2 * Real.sqrt p.2)) / Real.sqrt p.2) Ω :=
        hη_cont.div (continuous_sqrt.comp continuous_snd).continuousOn
          fun p hp ↦ (Real.sqrt_pos.mpr (hΩ_pos p hp)).ne'
      refine ((hinv_s.mul (hT_c.comp hη_cont (mapsTo_univ _ _))).sub
        (hη_s.mul ((differentiable_deriv_similarityFuncT C D).continuous.continuousOn.comp
          hη_cont (mapsTo_univ _ _)))).congr fun p hp ↦ ?_
      have hp2 := hΩ_pos p hp; dsimp only [Function.uncurry]
      rw [partialTime_congr_nhds (v := W) (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds hp2, fun τ hτ ↦ hW_eq p.1 τ hτ⟩),
        similarity_partialTime hp2 (differentiable_similarityFuncT C D _)]
      simp only [T, Pi.sub_apply, Pi.mul_apply, Function.comp_apply, similarityEta_apply]
    · exact ((hinv_s.const_mul C).mul (Real.continuous_exp.continuousOn.comp
        (((continuous_pow 2).comp continuous_fst).neg.continuousOn.div
          (continuous_snd.continuousOn.const_mul 4) fun p hp ↦ by linarith [hΩ_pos p hp])
        (mapsTo_univ _ _))).congr fun p hp ↦ by
          dsimp only [Function.uncurry]
          rw [robinNeumannSimilarityW_partialSpace2 v₀ h₀ L₀ ε γ p.1 (hΩ_pos p hp)]
          simp only [C, Pi.mul_apply, Function.comp_apply, Pi.inv_apply, Pi.neg_apply,
            div_eq_mul_inv, one_mul]
    · have hp2 := hΩ_pos p hp
      have h2sqrt : DifferentiableAt ℝ (fun τ ↦ 2 * Real.sqrt τ) p.2 :=
        ((Real.hasDerivAt_sqrt hp2.ne').const_mul 2).differentiableAt
      have hη_t : DifferentiableAt ℝ (fun τ ↦ similarityEta p.1 τ) p.2 := by
        rw [show (fun τ ↦ similarityEta p.1 τ) = fun τ ↦ p.1 / (2 * Real.sqrt τ) from
          funext fun τ ↦ similarityEta_apply p.1 τ]
        exact (differentiableAt_const p.1).div h2sqrt
          (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hp2).ne')
      refine ⟨?_, (Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioi 0, isOpen_Ioi.mem_nhds hp2, fun τ hτ ↦ hW_eq p.1 τ hτ⟩).differentiableAt_iff.mpr
          (h2sqrt.mul ((differentiable_similarityFuncT C D _).comp p.2 hη_t)), ?_⟩
      · rw [show (fun ξ ↦ robinNeumannSimilarityW v₀ h₀ L₀ ε γ ξ p.2) = fun ξ ↦ W ξ p.2 from
          funext fun ξ ↦ hW_eq ξ p.2 hp2]
        exact ((differentiable_similarityFuncT C D _).comp p.1
          (hasDerivAt_similarityEta_space p.1 p.2).differentiableAt).const_mul _
      · have hfn : (fun ξ ↦ partialSpace (robinNeumannSimilarityW v₀ h₀ L₀ ε γ) ξ p.2) =
            fun ξ ↦ deriv T (ξ / (2 * Real.sqrt p.2)) := by
          ext ξ; rw [partialSpace_congr_space (v := W) (fun η ↦ hW_eq η p.2 hp2),
            similarity_partialSpace hp2 (differentiable_similarityFuncT C D _), similarityEta_apply]
        rw [hfn]; exact (differentiable_deriv_similarityFuncT C D _).comp p.1
          ((hasDerivAt_id' p.1).div_const (2 * Real.sqrt p.2)).differentiableAt
  rw [isProblemP1StarSolution_iff]
  refine ⟨fun t ht ↦ by rw [robinNeumannSimilarityS_apply]; positivity,
    fun t ht ↦ by rw [robinNeumannSimilarityS_def]; exact ((Real.hasDerivAt_sqrt ht.ne').const_mul
      (2 * γ)).differentiableAt,
    hw_reg, ?_, ?_, ?_, ?_, by rw [robinNeumannSimilarityS_apply, Real.sqrt_zero, mul_zero]⟩
  · intro z t ht _ _
    rw [partialSpace2_congr_space (v := W) (fun ξ ↦ hW_eq ξ t ht),
      partialTime_congr_nhds (v := W) (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioi 0, isOpen_Ioi.mem_nhds ht, fun τ hτ ↦ hW_eq z τ hτ⟩)]
    exact (similarity_heat_eq_iff_ode ht (differentiable_similarityFuncT C D)
      (differentiable_deriv_similarityFuncT C D (similarityEta z t))).mpr
      (similarityFuncT_ode C D (similarityEta z t))
  · intro t ht; refine ⟨?_, ?_⟩
    · rw [show (fun ξ ↦ robinNeumannSimilarityW v₀ h₀ L₀ ε γ ξ t) = fun ξ ↦ W ξ t from
        funext fun ξ ↦ hW_eq ξ t ht]
      exact ((differentiable_similarityFuncT C D _).comp (robinNeumannSimilarityS γ t)
        (hasDerivAt_similarityEta_space (robinNeumannSimilarityS γ t) t).differentiableAt).const_mul
        _
    · rw [partialSpace_congr_space (fun ξ ↦ hW_eq ξ t ht),
        similarity_partialSpace ht (differentiable_similarityFuncT C D _),
        similarityEta_at_robinNeumann_boundary γ ht, hT'γ,
        specialLatentHeat_apply, deriv_robinNeumannSimilarityS γ ht]
      field_simp [(Real.sqrt_pos.mpr ht).ne']
  · intro t ht; rw [hW_eq _ t ht]; dsimp only [W, T]
    rw [similarityEta_at_robinNeumann_boundary γ ht, hTγ, specialMeltingTemp_apply]; ring
  · intro t ht; refine ⟨?_, ?_⟩
    · rw [show (fun ξ ↦ robinNeumannSimilarityW v₀ h₀ L₀ ε γ ξ t) = fun ξ ↦ W ξ t from
        funext fun ξ ↦ hW_eq ξ t ht]
      exact ((differentiable_similarityFuncT C D _).comp 0
        (hasDerivAt_similarityEta_space 0 t).differentiableAt).const_mul _
    · rw [partialSpace_congr_space (fun ξ ↦ hW_eq ξ t ht),
        similarity_partialSpace ht (differentiable_similarityFuncT C D _), hW_eq 0 t ht]
      dsimp only [W, T]
      rw [similarityEta_apply, zero_div, hT'0, specialHeatTransfer_apply,
        specialFixedFaceTemp_apply]
      field_simp [(Real.sqrt_pos.mpr ht).ne']; ring

/-- Theorem 3.3 (existence and uniqueness). -/
theorem theorem_3_3_existsUnique_robinNeumann_similarity
    {L₀ h₀ v₀ w_m₀ ε : ℝ} (hL₀ : 0 < L₀) (hh₀ : 0 < h₀)
    (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε) (hv₀ : ε * w_m₀ < v₀) :
    ∃! p : ℝ × ℝ × ℝ,
      0 < p.2.2 ∧
      IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ (similarityFuncT p.1 p.2.1) p.2.2 ∧
      IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat L₀)
        (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀)
        (robinNeumannSimilarityW v₀ h₀ L₀ ε p.2.2) (robinNeumannSimilarityS p.2.2) := by
  obtain ⟨γ, ⟨hγ_pos, htrans⟩, huniq⟩ := existsUnique_robinNeumann_gamma hL₀ hh₀ hwm₀ hε hv₀
  refine ⟨(robinNeumannCoeffC v₀ h₀ L₀ ε γ, robinNeumannCoeffD v₀ h₀ L₀ ε γ, γ),
    ⟨hγ_pos,
      (theorem_3_3_robinNeumann_ode_iff hγ_pos (robinNeumann_denom_ne_zero hγ_pos hε hh₀)).mpr
        ⟨rfl, rfl, htrans⟩,
      theorem_3_3_robinNeumann_similarity_solution hγ_pos hε hh₀ htrans⟩, ?_⟩
  rintro ⟨C', D', γ'⟩ ⟨hγ'_pos, hode', _⟩
  obtain ⟨hC', hD', htrans'⟩ :=
    (theorem_3_3_robinNeumann_ode_iff hγ'_pos (robinNeumann_denom_ne_zero hγ'_pos hε hh₀)).mp hode'
  have hγ_eq : γ' = γ := huniq γ' ⟨hγ'_pos, htrans'⟩
  subst hγ_eq; exact Prod.ext hC' (Prod.ext hD' rfl)

/-- Uniqueness of any regular Robin-Neumann similarity ODE profile on `[0, γ]`. -/
theorem theorem_3_3_robinNeumann_profile_unique
    {ε L₀ v₀ h₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} (hh₀ : 0 < h₀) (hε : 0 ≤ ε)
    (hode : IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ T γ)
    (hT_cont : ContinuousOn T (Icc 0 γ)) (hT_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η)
    (hT'_cont : ContinuousOn (deriv T) (Icc 0 γ))
    (hT'_diff : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ (deriv T) η) :
    robinNeumannGammaG v₀ h₀ L₀ γ = robinNeumannGammaF w_m₀ L₀ h₀ ε γ ∧
      (∀ η ∈ Icc 0 γ,
        T η = similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γ)
          (robinNeumannCoeffD v₀ h₀ L₀ ε γ) η) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γ t →
        2 * Real.sqrt t * T (similarityEta z t) = robinNeumannSimilarityW v₀ h₀ L₀ ε γ z t) := by
  obtain ⟨hγ, heq, hT'γ, hTγ, hT'0⟩ := isRobinNeumannSimilarityODESolution_iff.mp hode
  obtain ⟨D, hTeq, hT'eq⟩ := similarity_ode_unique_on_Icc hγ hT_cont hT_diff hT'_cont hT'_diff heq
  have hode_CD : IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ (similarityFuncT (T 0) D) γ :=
    isRobinNeumannSimilarityODESolution_iff.mpr ⟨hγ, fun η _ _ ↦ similarityFuncT_ode _ _ η,
      by rw [← hT'eq γ ⟨hγ.le, le_rfl⟩, hT'γ], by rw [← hTeq γ ⟨hγ.le, le_rfl⟩, hTγ],
      by rw [← hT'eq 0 ⟨le_rfl, hγ.le⟩, similarityFuncT_zero, hT'0]⟩
  obtain ⟨hC, hD, htrans⟩ :=
    (theorem_3_3_robinNeumann_ode_iff hγ (robinNeumann_denom_ne_zero hγ hε hh₀)).mp hode_CD
  refine ⟨htrans, fun η hη ↦ by rw [hTeq η hη, hC, hD], fun z t ht hz hzs ↦ ?_⟩
  have hη_mem : similarityEta z t ∈ Icc 0 γ := by
    rw [similarityEta_apply]; rw [robinNeumannSimilarityS_apply] at hzs
    exact ⟨div_nonneg hz (by positivity),
      (div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr ht))).mpr (by linarith)⟩
  rw [hTeq _ hη_mem, hC, hD, ← robinNeumannSimilarityW_eq_similarityFuncT v₀ h₀ L₀ ε γ z ht]

private theorem rn_similarity_partialSpace2_nhds {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : ∀ᶠ η in 𝓝 (similarityEta z t), DifferentiableAt ℝ T η)
    (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
      (1 / (2 * Real.sqrt t)) * deriv (deriv T) (similarityEta z t) := by
  rw [partialSpace2_apply]
  have hη := hasDerivAt_similarityEta_space z t
  have hev : deriv (fun ξ ↦ 2 * Real.sqrt t * T (similarityEta ξ t)) =ᶠ[𝓝 z]
      deriv T ∘ fun ξ ↦ similarityEta ξ t := by
    filter_upwards [hη.continuousAt.tendsto.eventually hT] with ξ hξ
    rw [← partialSpace_apply (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ))]
    exact similarity_partialSpace ht hξ
  rw [hev.deriv_eq, (hT'.hasDerivAt.comp z hη).deriv]; ring

private theorem rn_similarity_heat_eq_iff_ode_nhds {T : ℝ → ℝ} {z t : ℝ} (ht : 0 < t)
    (hT : ∀ᶠ η in 𝓝 (similarityEta z t), DifferentiableAt ℝ T η)
    (hT' : DifferentiableAt ℝ (deriv T) (similarityEta z t)) :
    partialSpace2 (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t =
        partialTime (fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)) z t ↔
      deriv (deriv T) (similarityEta z t) +
        2 * similarityEta z t * deriv T (similarityEta z t) - 2 * T (similarityEta z t) = 0 := by
  rw [rn_similarity_partialSpace2_nhds ht hT hT', similarity_partialTime ht hT.self_of_nhds]
  have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  constructor
  · intro h; have hmul := congrArg (fun u ↦ 2 * Real.sqrt t * u) h
    field_simp [hsqrt_ne] at hmul; linarith
  · intro h; field_simp [hsqrt_ne]; linarith

private theorem robinNeumann_eventuallyEq_space_one {γ ξ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t)) (hξ : ξ ∈ Ioo 0 (2 * γ)) :
    (fun ζ ↦ w ζ 1) =ᶠ[𝓝 ξ] fun ζ ↦ 2 * Real.sqrt 1 * T (similarityEta ζ 1) := by
  filter_upwards [isOpen_Ioo.mem_nhds hξ] with ζ (hζ : ζ ∈ Ioo 0 (2 * γ))
  exact hw ζ 1 one_pos hζ.1.le
    (by rw [robinNeumannSimilarityS_apply, Real.sqrt_one, mul_one]; exact hζ.2.le)

private theorem robinNeumann_profile_diff_Ioo {ε L₀ v₀ h₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat L₀)
      (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀) w (robinNeumannSimilarityS γ)) :
    (∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η) ∧
      (∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ (deriv T) η) := by
  rcases isProblemP1StarSolution_iff.mp hp1 with ⟨_, _, hw_reg, _⟩
  rcases isClassicalHeatRegOn_iff.mp hw_reg with ⟨_, _, _, _, hw_diff⟩
  have hmem_1 : ∀ η ∈ Ioo 0 γ, (2 * η, (1 : ℝ)) ∈ movingDomain (robinNeumannSimilarityS γ) :=
    fun η hη ↦ by
      rw [mem_movingDomain_iff, robinNeumannSimilarityS_apply, Real.sqrt_one, mul_one]
      exact ⟨one_pos, by linarith [hη.1], by linarith [hη.2]⟩
  have hT_Ioo : ∀ η ∈ Ioo 0 γ, DifferentiableAt ℝ T η := fun η hη ↦ by
    have hev : T =ᶠ[𝓝 η] fun ζ ↦ (1 / 2 : ℝ) * w (2 * ζ) 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hη] with ζ hζ
      rw [hw (2 * ζ) 1 one_pos (by linarith [hζ.1])
        (by rw [robinNeumannSimilarityS_apply, Real.sqrt_one, mul_one]; linarith [hζ.2]),
        Real.sqrt_one, similarityEta_apply, Real.sqrt_one,
        show (2 * ζ) / (2 * 1) = ζ by ring]; ring
    exact hev.differentiableAt_iff.mpr (((hw_diff _ (hmem_1 η hη)).1.comp η
      ((hasDerivAt_id' η).const_mul 2).differentiableAt).const_mul _)
  refine ⟨hT_Ioo, fun η hη ↦ ?_⟩
  have h_wz_eq : (fun ξ ↦ partialSpace w ξ 1) =ᶠ[𝓝 (2 * η)] fun ξ ↦ deriv T (ξ / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds (show 2 * η ∈ Ioo 0 (2 * γ) from
      ⟨by linarith [hη.1], by linarith [hη.2]⟩)] with ξ (hξ : ξ ∈ Ioo 0 (2 * γ))
    rw [partialSpace_apply, (robinNeumann_eventuallyEq_space_one hw hξ).deriv_eq,
      ← partialSpace_apply (fun ζ τ ↦ 2 * Real.sqrt τ * T (similarityEta ζ τ)) ξ 1]
    simpa [similarityEta_apply, Real.sqrt_one] using similarity_partialSpace one_pos (by
      simpa [similarityEta_apply, Real.sqrt_one] using
        hT_Ioo (ξ / 2) ⟨by linarith [hξ.1], by linarith [hξ.2]⟩)
  have hev_deriv : deriv T =ᶠ[𝓝 η] fun ζ ↦ partialSpace w (2 * ζ) 1 := by
    filter_upwards [((continuous_const_mul 2).continuousAt.tendsto).eventually h_wz_eq] with ζ hζ
    rw [hζ]; congr 1; ring
  exact hev_deriv.differentiableAt_iff.mpr
    ((hw_diff _ (hmem_1 η hη)).2.2.comp η ((hasDerivAt_id' η).const_mul 2).differentiableAt)

/-- Reduction of a regular similarity solution of `(P_1^*)` to the Robin-Neumann similarity ODE
problem (28a)–(28d) (`main.tex:754-761`). -/
theorem isProblemP1StarSolution_similarity_to_ode
    {ε L₀ v₀ h₀ w_m₀ γ : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hγ : 0 < γ) (hT_gamma : DifferentiableAt ℝ T γ) (hT_zero : DifferentiableAt ℝ T 0)
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat L₀)
      (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀) w (robinNeumannSimilarityS γ)) :
    IsRobinNeumannSimilarityODESolution ε L₀ v₀ h₀ w_m₀ T γ := by
  rcases isProblemP1StarSolution_iff.mp hp1 with ⟨hs_pos, _, _, h_heat, h_stefan, hws, hw0, _⟩
  obtain ⟨hT_Ioo, hT'_Ioo⟩ := robinNeumann_profile_diff_Ioo hw hp1
  let W : ℝ → ℝ → ℝ := fun ξ τ ↦ 2 * Real.sqrt τ * T (similarityEta ξ τ)
  have hODE : ∀ η, 0 < η → η < γ →
      deriv (deriv T) η + 2 * η * deriv T η - 2 * T η = 0 := fun η hη0 hηγ ↦ by
    have hη : η ∈ Ioo 0 γ := ⟨hη0, hηγ⟩
    have h_space_eq : partialSpace2 w (2 * η) 1 = partialSpace2 W (2 * η) 1 := by
      rw [partialSpace2_apply, partialSpace2_apply, (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Ioo 0 (2 * γ), isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩,
          fun ξ hξ ↦ (robinNeumann_eventuallyEq_space_one hw hξ).deriv_eq⟩).deriv_eq]
    have h_time_eq : partialTime w (2 * η) 1 = partialTime W (2 * η) 1 :=
      partialTime_congr_nhds (Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, (isOpen_Ioi.inter
        ((isOpen_Ioi (a := 2 * η)).preimage (continuous_sqrt.const_mul (2 * γ)))).mem_nhds
        ⟨one_pos, by simp [Real.sqrt_one]; linarith⟩, fun τ hτ ↦ hw (2 * η) τ hτ.1 (by linarith)
        (by rw [robinNeumannSimilarityS_apply]; exact (mem_preimage.mp hτ.2).le)⟩)
    have hpde := h_heat (2 * η) 1 one_pos (by linarith)
      (by rw [robinNeumannSimilarityS_apply, Real.sqrt_one, mul_one]; linarith)
    rw [h_space_eq, h_time_eq] at hpde
    have hη_sim : similarityEta (2 * η) 1 = η := by rw [similarityEta_apply, Real.sqrt_one]; ring
    simpa [hη_sim] using (rn_similarity_heat_eq_iff_ode_nhds one_pos
      (by rw [hη_sim]; exact Filter.Eventually.mono (isOpen_Ioo.mem_nhds hη) hT_Ioo)
      (by simpa [hη_sim] using hT'_Ioo η hη)).mp hpde
  have hs1_pos : 0 < robinNeumannSimilarityS γ 1 := hs_pos 1 one_pos
  have hT'_gamma : deriv T γ = -L₀ * γ := by
    obtain ⟨hd_ws, h_stef⟩ := h_stefan 1 one_pos
    have hW_deriv : HasDerivAt (fun ξ ↦ W ξ 1) (deriv T γ) (robinNeumannSimilarityS γ 1) := by
      have h_at : DifferentiableAt ℝ T (similarityEta (robinNeumannSimilarityS γ 1) 1) := by
        simpa [similarityEta_at_robinNeumann_boundary γ one_pos] using hT_gamma
      exact ((h_at.hasDerivAt.comp (robinNeumannSimilarityS γ 1)
        (hasDerivAt_similarityEta_space (robinNeumannSimilarityS γ 1) 1)).const_mul
        (2 * Real.sqrt 1)).congr_deriv
        (by rw [similarityEta_at_robinNeumann_boundary γ one_pos, Real.sqrt_one]; norm_num; ring)
    have h_w_within : HasDerivWithinAt (fun ξ ↦ W ξ 1)
        (partialSpace w (robinNeumannSimilarityS γ 1) 1)
        (Icc 0 (robinNeumannSimilarityS γ 1)) (robinNeumannSimilarityS γ 1) := by
      rw [partialSpace_apply]; exact hd_ws.hasDerivAt.hasDerivWithinAt.congr_of_mem
        (fun ξ hξ ↦ (hw ξ 1 one_pos hξ.1 hξ.2).symm) ⟨hs1_pos.le, le_rfl⟩
    rw [((uniqueDiffOn_Icc hs1_pos).uniqueDiffWithinAt ⟨hs1_pos.le, le_rfl⟩).eq_deriv _
      hW_deriv.hasDerivWithinAt h_w_within, h_stef, specialLatentHeat_apply,
      deriv_robinNeumannSimilarityS γ one_pos, Real.sqrt_one]; ring
  have hT_gamma_val : T γ = w_m₀ := by
    have h1 := hws 1 one_pos
    rw [hw (robinNeumannSimilarityS γ 1) 1 one_pos hs1_pos.le le_rfl,
      similarityEta_at_robinNeumann_boundary γ one_pos, specialMeltingTemp_apply, Real.sqrt_one]
      at h1
    linarith
  have hT'_zero : deriv T 0 = 2 * h₀ * (ε * T 0 - v₀) := by
    obtain ⟨hd_w0, h_bc0⟩ := hw0 1 one_pos
    have hW_deriv0 : HasDerivAt (fun ξ ↦ W ξ 1) (deriv T 0) 0 := by
      have h_at : DifferentiableAt ℝ T (similarityEta 0 1) := by
        simpa [similarityEta_apply] using hT_zero
      exact ((h_at.hasDerivAt.comp 0 (hasDerivAt_similarityEta_space 0 1)).const_mul
        (2 * Real.sqrt 1)).congr_deriv
        (by rw [similarityEta_apply, zero_div, Real.sqrt_one]; norm_num; ring)
    have h_w0_within : HasDerivWithinAt (fun ξ ↦ W ξ 1) (partialSpace w 0 1)
        (Icc 0 (robinNeumannSimilarityS γ 1)) 0 := by
      rw [partialSpace_apply]; exact hd_w0.hasDerivAt.hasDerivWithinAt.congr_of_mem
        (fun ξ hξ ↦ (hw ξ 1 one_pos hξ.1 hξ.2).symm) ⟨le_rfl, hs1_pos.le⟩
    rw [((uniqueDiffOn_Icc hs1_pos).uniqueDiffWithinAt ⟨le_rfl, hs1_pos.le⟩).eq_deriv _
      hW_deriv0.hasDerivWithinAt h_w0_within, h_bc0, hw 0 1 one_pos le_rfl hs1_pos.le]
    rw [similarityEta_apply, zero_div, specialHeatTransfer_apply, specialFixedFaceTemp_apply,
      Real.sqrt_one]; ring
  exact isRobinNeumannSimilarityODESolution_iff.mpr
    ⟨hγ, hODE, hT'_gamma, hT_gamma_val, hT'_zero⟩

/-- PDE-level uniqueness for Theorem 3.3. -/
theorem theorem_3_3_pde_similarity_unique
    {ε L₀ v₀ h₀ w_m₀ γ γStar : ℝ} {T : ℝ → ℝ} {w : ℝ → ℝ → ℝ}
    (hL₀ : 0 < L₀) (hh₀ : 0 < h₀) (hwm₀ : 0 ≤ w_m₀) (hε : 0 ≤ ε)
    (hγ : 0 < γ) (hγStar : 0 < γStar)
    (htransStar : robinNeumannGammaG v₀ h₀ L₀ γStar = robinNeumannGammaF w_m₀ L₀ h₀ ε γStar)
    (hT_cont : ContinuousOn T (Icc 0 γ)) (hT'_cont : ContinuousOn (deriv T) (Icc 0 γ))
    (hT_gamma : DifferentiableAt ℝ T γ) (hT_zero : DifferentiableAt ℝ T 0)
    (hw : ∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γ t →
      w z t = 2 * Real.sqrt t * T (similarityEta z t))
    (hp1 : IsProblemP1StarSolution ε (specialHeatTransfer h₀) (specialLatentHeat L₀)
      (specialFixedFaceTemp v₀) (specialMeltingTemp w_m₀) w (robinNeumannSimilarityS γ)) :
    γ = γStar ∧
      (∀ η ∈ Icc 0 γ,
        T η = similarityFuncT (robinNeumannCoeffC v₀ h₀ L₀ ε γStar)
          (robinNeumannCoeffD v₀ h₀ L₀ ε γStar) η) ∧
      (∀ z t, 0 < t → 0 ≤ z → z ≤ robinNeumannSimilarityS γStar t →
        w z t = robinNeumannSimilarityW v₀ h₀ L₀ ε γStar z t) := by
  have hode := isProblemP1StarSolution_similarity_to_ode hγ hT_gamma hT_zero hw hp1
  obtain ⟨hT_Ioo, hT'_Ioo⟩ := robinNeumann_profile_diff_Ioo hw hp1
  obtain ⟨htrans, hT_prof, hw_prof⟩ :=
    theorem_3_3_robinNeumann_profile_unique hh₀ hε hode hT_cont hT_Ioo hT'_cont hT'_Ioo
  have hγ_lt := robinNeumann_gamma_lt_cutoff hL₀ hh₀ hwm₀ hε hγ htrans
  have hγStar_lt := robinNeumann_gamma_lt_cutoff hL₀ hh₀ hwm₀ hε hγStar htransStar
  have hγ_eq : γ = γStar :=
    (strictAntiOn_robinNeumannGammaDiff (v₀ := v₀) hL₀ hh₀ hwm₀ hε).injOn
      ⟨hγ.le, hγ_lt.le⟩ ⟨hγStar.le, hγStar_lt.le⟩ (by rw [htrans, htransStar, sub_self, sub_self])
  subst hγ_eq
  exact ⟨rfl, hT_prof, fun z t ht hz hzs ↦ by rw [hw z t ht hz hzs, hw_prof z t ht hz hzs]⟩

end Papers.arxiv_2501_08746

end
