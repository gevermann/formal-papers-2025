module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Wu, Chao Ning, "Distributionally
   Robust Model Predictive Control with Mixture of Gaussian Processes", arXiv:2502.05448 (v1),
   https://arxiv.org/abs/2502.05448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import Papers.arxiv_2502_05448.AmbiguitySet
public import Papers.arxiv_2502_05448.MoGP

import PaperLib.Optimization.Conic.Duality

/-!
# MoGP Moment Bridge, Second-Order Cone Certificates, and Single-Mode Moment Duality

This module formalizes the moment-ambiguity bridge and single-mode conic duality foundations used
in Section IV.C ("Tractable MPC Formulation") of Jingyi Wu and Chao Ning,
*Distributionally Robust Model Predictive Control with Mixture of Gaussian Processes*
(`arXiv:2502.05448v1`), under standard Lean axioms:

1. **MoGP-to-ambiguity-set bridge**: membership of univariate Gaussian and Mixture of Gaussian
   Processes ($\mathrm{MoGP}$) predictive distributions in the unconstrained local and mixture
   moment ambiguity sets (`gaussianReal_mem_localAmbiguitySet_univ`,
   `mogpPredictiveMeasure_mem_mixtureAmbiguitySet_univ`), together with nonemptiness of interval
   local and mixture ambiguity sets parameterized by local GP posterior moments
   (`nonempty_gp_localAmbiguitySet_Icc`, `nonempty_mogp_mixtureAmbiguitySet_Icc`).
2. **Second-order cone characterization of quadratic nonnegativity on `[a, b]`**:
   `IsSOCQuadraticNonneg` and the exact equivalence
   `exists_isSOCQuadraticNonneg_iff_forall_mem_Icc` showing that a quadratic polynomial
   $\Omega \xi^2 + \omega \xi + t$ is nonnegative on $[a, b]$ with $\Omega \ge 0$ if and only if
   it admits nonnegative Lagrange multipliers $(\varphi_1, \varphi_2)$ satisfying a Lorentz
   second-order cone constraint in `ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`.
3. **Single-mode moment duality on `[a, b]`**: `LocalMomentDualFeasible`, weak duality
   `integral_max_affine_le_dual`, exact Slater strong duality
   `exists_localMomentDual_eq_sSup_integral_of_slater` via conic separation in
   `EuclideanSpace ℝ (Fin 4)` with a two-point Slater measure, general $\delta$-approximate dual
   attainment `exists_localMomentDual_le_sSup_add_pos` across all boundary regimes ($\mu = a$,
   $\mu = b$, $\Sigma = 0$), and the minimax identity `sInf_localMomentDual_eq_sSup_integral`.

## Main declarations

- `Papers.arxiv_2502_05448.variance_gaussianReal_eq`,
  `Papers.arxiv_2502_05448.gaussianReal_mem_localAmbiguitySet_univ`,
  `Papers.arxiv_2502_05448.mogpPredictiveMeasure_mem_mixtureAmbiguitySet_univ`,
  `Papers.arxiv_2502_05448.posSemidef_gpGramMatrix_of_isCovarianceKernel`,
  `Papers.arxiv_2502_05448.gpPredictiveVar_nonneg_of_snoc`,
  `Papers.arxiv_2502_05448.nonempty_gp_localAmbiguitySet_Icc`,
  `Papers.arxiv_2502_05448.nonempty_gp_localAmbiguitySet_Icc_of_isCovarianceKernel`,
  `Papers.arxiv_2502_05448.nonempty_mogp_mixtureAmbiguitySet_Icc`,
  `Papers.arxiv_2502_05448.nonempty_mogp_mixtureAmbiguitySet_Icc_of_isCovarianceKernel`.
- `Papers.arxiv_2502_05448.IsSOCQuadraticNonneg`,
  `Papers.arxiv_2502_05448.isSOCQuadraticNonneg_def`,
  `Papers.arxiv_2502_05448.isSOCQuadraticNonneg_iff`,
  `Papers.arxiv_2502_05448.exists_isSOCQuadraticNonneg_iff_forall_mem_Icc`.
- `Papers.arxiv_2502_05448.LocalMomentDualFeasible`,
  `Papers.arxiv_2502_05448.localMomentDualFeasible_def`,
  `Papers.arxiv_2502_05448.localMomentDualFeasible_iff`,
  `Papers.arxiv_2502_05448.localMomentDualFeasible_iff_max_le`,
  `Papers.arxiv_2502_05448.localMomentDualFeasible_iff_exists_isSOCQuadraticNonneg`,
  `Papers.arxiv_2502_05448.localMomentDualFeasible_nonempty`,
  `Papers.arxiv_2502_05448.integral_max_affine_le_dual`,
  `Papers.arxiv_2502_05448.exists_localMomentDual_eq_sSup_integral_of_slater`,
  `Papers.arxiv_2502_05448.exists_localMomentDual_le_sSup_add_pos`,
  `Papers.arxiv_2502_05448.sInf_localMomentDual_eq_sSup_integral`.

## Source correspondence

Corresponds to the moment bridge and single-mode duality steps of Section IV.C
(`\label{mixed-1}`, lines 358–414) of
`main.tex` (`arXiv:2502.05448v1`):

- MoGP-to-ambiguity-set bridge (connecting `\label{gmm}`, and
  `\label{mixed ambiguity set}`): `gaussianReal_mem_localAmbiguitySet_univ`,
  `mogpPredictiveMeasure_mem_mixtureAmbiguitySet_univ`, `nonempty_gp_localAmbiguitySet_Icc`,
  `nonempty_mogp_mixtureAmbiguitySet_Icc`.
- Semi-infinite quadratic-to-SOC reformulation (`\label{constraints_set}`, lines 386–414):
  `IsSOCQuadraticNonneg`, `isSOCQuadraticNonneg_iff`,
  `exists_isSOCQuadraticNonneg_iff_forall_mem_Icc`.
- Single-mode primal-dual moment problem (`\label{mixed-1}` & `\label{sup-dual}`, lines 360–384):
  `LocalMomentDualFeasible`, `integral_max_affine_le_dual`,
  `exists_localMomentDual_eq_sSup_integral_of_slater`, `exists_localMomentDual_le_sSup_add_pos`,
  `sInf_localMomentDual_eq_sSup_integral`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_05448

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Real

/-! ### 1. MoGP-to-Ambiguity-Set Bridge -/

section MoGPAmbiguityBridge

/-- Exact centered second moment `(∫ ξ, (ξ - μ) ^ 2 ∂gaussianReal μ sigmaSq.toNNReal) = sigmaSq`
for any nonnegative variance parameter `0 ≤ sigmaSq`. -/
theorem variance_gaussianReal_eq (μ : ℝ) {sigmaSq : ℝ} (hsigmaSq : 0 ≤ sigmaSq) :
    (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ProbabilityTheory.gaussianReal μ sigmaSq.toNNReal) = sigmaSq := by
  have _ : IsProbabilityMeasure (ProbabilityTheory.gaussianReal μ sigmaSq.toNNReal) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ sigmaSq.toNNReal
  have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := sigmaSq.toNNReal)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hvar
  simpa [Real.coe_toNNReal sigmaSq hsigmaSq] using hvar

/-- Every univariate Gaussian distribution `gaussianReal μ sigmaSq.toNNReal` with `0 ≤ sigmaSq`
belongs to the unconstrained local moment ambiguity set `localAmbiguitySet Set.univ μ sigmaSq`. -/
theorem gaussianReal_mem_localAmbiguitySet_univ (μ : ℝ) {sigmaSq : ℝ} (hsigmaSq : 0 ≤ sigmaSq) :
    ProbabilityTheory.gaussianReal μ sigmaSq.toNNReal ∈
      localAmbiguitySet Set.univ μ sigmaSq :=
  ⟨ProbabilityTheory.instIsProbabilityMeasureGaussianReal μ sigmaSq.toNNReal, by simp,
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl,
    (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq,
    ProbabilityTheory.integral_id_gaussianReal, (variance_gaussianReal_eq μ hsigmaSq).le⟩

/-- Every MoGP predictive Gaussian mixture distribution `mogpPredictiveMeasure γ μ sigmaSq`
with nonnegative component variances belongs to `mixtureAmbiguitySet γ Set.univ μ sigmaSq`. -/
theorem mogpPredictiveMeasure_mem_mixtureAmbiguitySet_univ {M : ℕ} (γ μ : Fin M → ℝ)
    {sigmaSq : Fin M → ℝ} (hsigmaSq : ∀ j : Fin M, 0 ≤ sigmaSq j) :
    mogpPredictiveMeasure γ μ sigmaSq ∈ mixtureAmbiguitySet γ Set.univ μ sigmaSq :=
  ⟨fun j ↦ ProbabilityTheory.gaussianReal (μ j) (sigmaSq j).toNNReal,
    fun j ↦ gaussianReal_mem_localAmbiguitySet_univ (μ j) (hsigmaSq j), rfl⟩

/-- Any covariance kernel `ProbabilityTheory.IsCovarianceKernel k` produces a positive
semidefinite Gram matrix `gpGramMatrix k xs` on every finite sample tuple `xs`. -/
theorem posSemidef_gpGramMatrix_of_isCovarianceKernel {Z : Type*} {k : Z → Z → ℝ}
    (hk : ProbabilityTheory.IsCovarianceKernel k) {m : ℕ} (xs : Fin m → Z) :
    (gpGramMatrix k xs).PosSemidef := by
  classical
  exact (hk.comp xs Finset.univ).submatrix fun i : Fin m ↦ ⟨i, Finset.mem_univ i⟩

/-- Nonnegativity of `gpPredictiveVar k z σSq xStar` when `0 < σSq` and the `(N + 1) × (N + 1)`
augmented Gram matrix `gpGramMatrix k (Fin.snoc (α := fun _ ↦ Z) z xStar)` is PSD. -/
theorem gpPredictiveVar_nonneg_of_snoc {N : ℕ} {Z : Type*} (k : Z → Z → ℝ) (z : Fin N → Z)
    {σSq : ℝ} (hσ : 0 < σSq) (xStar : Z)
    (hGram : (gpGramMatrix k (Fin.snoc (α := fun _ ↦ Z) z xStar)).PosSemidef) :
    0 ≤ gpPredictiveVar k z σSq xStar :=
  gpPredictiveVar_nonneg k z hσ xStar (posSemidef_sumElim_of_fin_snoc k z xStar hGram)

/-- Nonemptiness of the interval local moment ambiguity set parameterized by the local GP
predictive mean and variance at `xStar` when the augmented Gram matrix is PSD, `0 < σSq`, and
`gpPredictiveMean k z y σSq xStar ∈ Set.Icc a b`. -/
theorem nonempty_gp_localAmbiguitySet_Icc {N : ℕ} {Z : Type*} (k : Z → Z → ℝ)
    (z : Fin N → Z) (y : Fin N → ℝ) {σSq : ℝ} (hσ : 0 < σSq) (xStar : Z) {a b : ℝ}
    (hGram : (gpGramMatrix k (Fin.snoc (α := fun _ ↦ Z) z xStar)).PosSemidef)
    (hmean : gpPredictiveMean k z y σSq xStar ∈ Set.Icc a b) :
    (localAmbiguitySet (Set.Icc a b) (gpPredictiveMean k z y σSq xStar)
      (gpPredictiveVar k z σSq xStar)).Nonempty :=
  nonempty_localAmbiguitySet_Icc_iff.mpr
    ⟨hmean, gpPredictiveVar_nonneg_of_snoc k z hσ xStar hGram⟩

/-- Nonemptiness of the interval local moment ambiguity set parameterized by a covariance kernel
`ProbabilityTheory.IsCovarianceKernel k`, `0 < σSq`, and predictive mean in `Set.Icc a b`. -/
theorem nonempty_gp_localAmbiguitySet_Icc_of_isCovarianceKernel {N : ℕ} {Z : Type*}
    {k : Z → Z → ℝ} (hk : ProbabilityTheory.IsCovarianceKernel k)
    (z : Fin N → Z) (y : Fin N → ℝ) {σSq : ℝ} (hσ : 0 < σSq) (xStar : Z) {a b : ℝ}
    (hmean : gpPredictiveMean k z y σSq xStar ∈ Set.Icc a b) :
    (localAmbiguitySet (Set.Icc a b) (gpPredictiveMean k z y σSq xStar)
      (gpPredictiveVar k z σSq xStar)).Nonempty :=
  nonempty_gp_localAmbiguitySet_Icc k z y hσ xStar
    (posSemidef_gpGramMatrix_of_isCovarianceKernel hk _) hmean

/-- Nonemptiness of the interval mixture moment ambiguity set parameterized by `M` local GP
experts at `xStar` when each expert's augmented Gram matrix is PSD, `0 < σSq j`, and
`gpPredictiveMean (k j) (z j) (y j) (σSq j) xStar ∈ Set.Icc a b`. -/
theorem nonempty_mogp_mixtureAmbiguitySet_Icc {M : ℕ} {Z : Type*} (γ : Fin M → ℝ)
    (N : Fin M → ℕ) (k : Fin M → Z → Z → ℝ)
    (z : ∀ j : Fin M, Fin (N j) → Z) (y : ∀ j : Fin M, Fin (N j) → ℝ)
    (σSq : Fin M → ℝ) (xStar : Z) {a b : ℝ}
    (hGram : ∀ j : Fin M,
      (gpGramMatrix (k j) (Fin.snoc (α := fun _ ↦ Z) (z j) xStar)).PosSemidef)
    (hσ : ∀ j : Fin M, 0 < σSq j)
    (hmean : ∀ j : Fin M, gpPredictiveMean (k j) (z j) (y j) (σSq j) xStar ∈ Set.Icc a b) :
    (mixtureAmbiguitySet γ (Set.Icc a b)
      (fun j ↦ gpPredictiveMean (k j) (z j) (y j) (σSq j) xStar)
      (fun j ↦ gpPredictiveVar (k j) (z j) (σSq j) xStar)).Nonempty :=
  (nonempty_mixtureAmbiguitySet_Icc_iff _ _ _ _ _).mpr fun j ↦
    ⟨hmean j, gpPredictiveVar_nonneg_of_snoc (k j) (z j) (hσ j) xStar (hGram j)⟩

/-- Nonemptiness of the interval mixture moment ambiguity set when each local GP expert uses a
covariance kernel `ProbabilityTheory.IsCovarianceKernel (k j)` with `0 < σSq j` and predictive
mean in `Set.Icc a b`. -/
theorem nonempty_mogp_mixtureAmbiguitySet_Icc_of_isCovarianceKernel {M : ℕ} {Z : Type*}
    (γ : Fin M → ℝ) (N : Fin M → ℕ) {k : Fin M → Z → Z → ℝ}
    (hk : ∀ j : Fin M, ProbabilityTheory.IsCovarianceKernel (k j))
    (z : ∀ j : Fin M, Fin (N j) → Z) (y : ∀ j : Fin M, Fin (N j) → ℝ)
    (σSq : Fin M → ℝ) (xStar : Z) {a b : ℝ}
    (hσ : ∀ j : Fin M, 0 < σSq j)
    (hmean : ∀ j : Fin M, gpPredictiveMean (k j) (z j) (y j) (σSq j) xStar ∈ Set.Icc a b) :
    (mixtureAmbiguitySet γ (Set.Icc a b)
      (fun j ↦ gpPredictiveMean (k j) (z j) (y j) (σSq j) xStar)
      (fun j ↦ gpPredictiveVar (k j) (z j) (σSq j) xStar)).Nonempty :=
  nonempty_mogp_mixtureAmbiguitySet_Icc γ N k z y σSq xStar
    (fun j ↦ posSemidef_gpGramMatrix_of_isCovarianceKernel (hk j) _) hσ hmean

end MoGPAmbiguityBridge

/-! ### 2. Second-Order Cone Characterization of Quadratic Nonnegativity on `[a, b]` -/

section SOCQuadratic

/-- Second-order cone certificate that `\Omega \xi^2 + \omega \xi + t` has `\Omega \ge 0` and is
nonnegative on `[a, b]` via multipliers `\varphi_1, \varphi_2 \ge 0` in
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
def IsSOCQuadraticNonneg (a b Ω ω t φ₁ φ₂ : ℝ) : Prop :=
  0 ≤ Ω ∧ 0 ≤ φ₁ ∧ 0 ≤ φ₂ ∧
    WithLp.toLp 2 (Ω + t - b * φ₁ + a * φ₂,
      WithLp.toLp 2 (fun idx : Fin 2 ↦
        if idx = 0 then ω + φ₁ - φ₂ else Ω - t + b * φ₁ - a * φ₂)) ∈
      ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))

/-- Definitional unfolding of `IsSOCQuadraticNonneg`. -/
theorem isSOCQuadraticNonneg_def (a b Ω ω t φ₁ φ₂ : ℝ) :
    IsSOCQuadraticNonneg a b Ω ω t φ₁ φ₂ =
      (0 ≤ Ω ∧ 0 ≤ φ₁ ∧ 0 ≤ φ₂ ∧
        WithLp.toLp 2 (Ω + t - b * φ₁ + a * φ₂,
          WithLp.toLp 2 (fun idx : Fin 2 ↦
            if idx = 0 then ω + φ₁ - φ₂ else Ω - t + b * φ₁ - a * φ₂)) ∈
          ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- Algebraic characterization of `IsSOCQuadraticNonneg` obtained by expanding the Lorentz cone
membership in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem isSOCQuadraticNonneg_iff {a b Ω ω t φ₁ φ₂ : ℝ} :
    IsSOCQuadraticNonneg a b Ω ω t φ₁ φ₂ ↔
      0 ≤ Ω ∧ 0 ≤ φ₁ ∧ 0 ≤ φ₂ ∧
        0 ≤ Ω + t - b * φ₁ + a * φ₂ ∧
        (ω + φ₁ - φ₂) ^ 2 ≤ 4 * Ω * (t - b * φ₁ + a * φ₂) := by
  rw [isSOCQuadraticNonneg_def, ProperCone.mem_secondOrderCone_iff]
  simp only [WithLp.toLp_snd, WithLp.toLp_fst]
  set u : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun idx : Fin 2 ↦
      if idx = 0 then ω + φ₁ - φ₂ else Ω - t + b * φ₁ - a * φ₂)
  set s : ℝ := Ω + t - b * φ₁ + a * φ₂
  have hu_sq : ‖u‖ ^ 2 = (ω + φ₁ - φ₂) ^ 2 + (Ω - t + b * φ₁ - a * φ₂) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [u, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hnorm_iff : ‖u‖ ≤ s ↔ 0 ≤ s ∧ ‖u‖ ^ 2 ≤ s ^ 2 :=
    ⟨fun h ↦ ⟨(norm_nonneg u).trans h, pow_le_pow_left₀ (norm_nonneg u) h 2⟩,
      fun ⟨hs, hsq⟩ ↦ (sq_le_sq₀ (norm_nonneg u) hs).mp hsq⟩
  have hquad_iff : ‖u‖ ^ 2 ≤ s ^ 2 ↔
      (ω + φ₁ - φ₂) ^ 2 ≤ 4 * Ω * (t - b * φ₁ + a * φ₂) := by
    rw [hu_sq]
    have hid : s ^ 2 - (Ω - t + b * φ₁ - a * φ₂) ^ 2 = 4 * Ω * (t - b * φ₁ + a * φ₂) := by
      dsimp [s]; ring
    constructor <;> intro h <;> linarith
  rw [hnorm_iff, hquad_iff]

/-- **Exact second-order cone characterization of quadratic nonnegativity on `[a, b]`**: for
`a ≤ b`, there exist multipliers `φ₁, φ₂ : ℝ` satisfying `IsSOCQuadraticNonneg a b Ω ω t φ₁ φ₂`
if and only if `0 ≤ Ω` and `0 ≤ Ω * ξ ^ 2 + ω * ξ + t` for all `ξ ∈ Set.Icc a b`. -/
theorem exists_isSOCQuadraticNonneg_iff_forall_mem_Icc {a b Ω ω t : ℝ} (hab : a ≤ b) :
    (∃ φ₁ φ₂ : ℝ, IsSOCQuadraticNonneg a b Ω ω t φ₁ φ₂) ↔
      0 ≤ Ω ∧ ∀ ξ ∈ Set.Icc a b, 0 ≤ Ω * ξ ^ 2 + ω * ξ + t := by
  constructor
  · rintro ⟨φ₁, φ₂, h⟩
    rw [isSOCQuadraticNonneg_iff] at h
    rcases h with ⟨hΩ, hφ₁, hφ₂, hs, hquad⟩
    refine ⟨hΩ, fun ξ hξ ↦ ?_⟩
    set w : ℝ := ω + φ₁ - φ₂
    set c : ℝ := t - b * φ₁ + a * φ₂
    have hdecomp : Ω * ξ ^ 2 + ω * ξ + t =
        (Ω * ξ ^ 2 + w * ξ + c) + (b - ξ) * φ₁ + (ξ - a) * φ₂ := by dsimp [w, c]; ring
    have hrem₁ : 0 ≤ (b - ξ) * φ₁ := mul_nonneg (sub_nonneg.mpr hξ.2) hφ₁
    have hrem₂ : 0 ≤ (ξ - a) * φ₂ := mul_nonneg (sub_nonneg.mpr hξ.1) hφ₂
    have hglobal : 0 ≤ Ω * ξ ^ 2 + w * ξ + c := by
      rcases eq_or_lt_of_le hΩ with rfl | hΩ_pos
      · have hw0 : w = 0 := by nlinarith [sq_nonneg w]
        have hc0 : 0 ≤ c := by linarith
        rw [hw0]; linarith
      · have hsq_id : 4 * Ω * (Ω * ξ ^ 2 + w * ξ + c) =
            (2 * Ω * ξ + w) ^ 2 + (4 * Ω * c - w ^ 2) := by ring
        have h4Ω : 0 < 4 * Ω := by linarith
        nlinarith [sq_nonneg (2 * Ω * ξ + w)]
    linarith
  · rintro ⟨hΩ, hq⟩
    have ha : 0 ≤ Ω * a ^ 2 + ω * a + t := hq a ⟨le_rfl, hab⟩
    have hb : 0 ≤ Ω * b ^ 2 + ω * b + t := hq b ⟨hab, le_rfl⟩
    rcases eq_or_lt_of_le hΩ with rfl | hΩ_pos
    · rcases le_or_gt 0 ω with hω | hω
      · exact ⟨0, ω, isSOCQuadraticNonneg_iff.mpr
          ⟨le_rfl, le_rfl, hω, by nlinarith, by nlinarith⟩⟩
      · exact ⟨-ω, 0, isSOCQuadraticNonneg_iff.mpr
          ⟨le_rfl, by linarith, le_rfl, by nlinarith, by nlinarith⟩⟩
    · by_cases hcase₁ : -ω < 2 * Ω * a
      · refine ⟨0, 2 * Ω * a + ω, isSOCQuadraticNonneg_iff.mpr
          ⟨hΩ_pos.le, le_rfl, by linarith, by nlinarith [sq_nonneg a], ?_⟩⟩
        have hid : 4 * Ω * (t - b * 0 + a * (2 * Ω * a + ω)) -
            (ω + 0 - (2 * Ω * a + ω)) ^ 2 = 4 * Ω * (Ω * a ^ 2 + ω * a + t) := by ring
        nlinarith
      · by_cases hcase₂ : 2 * Ω * b < -ω
        · refine ⟨-2 * Ω * b - ω, 0, isSOCQuadraticNonneg_iff.mpr
            ⟨hΩ_pos.le, by linarith, le_rfl, by nlinarith [sq_nonneg b], ?_⟩⟩
          have hid : 4 * Ω * (t - b * (-2 * Ω * b - ω) + a * 0) -
              (ω + (-2 * Ω * b - ω) - 0) ^ 2 = 4 * Ω * (Ω * b ^ 2 + ω * b + t) := by ring
          nlinarith
        · push Not at hcase₁ hcase₂
          let ξ₀ : ℝ := -ω / (2 * Ω)
          have h2Ω : 0 < 2 * Ω := by linarith
          have hq₀ : 0 ≤ Ω * ξ₀ ^ 2 + ω * ξ₀ + t :=
            hq ξ₀ ⟨(le_div_iff₀ h2Ω).mpr (by linarith), (div_le_iff₀ h2Ω).mpr (by linarith)⟩
          have hdisc : ω ^ 2 ≤ 4 * Ω * t := by
            have hid : 4 * Ω * (Ω * ξ₀ ^ 2 + ω * ξ₀ + t) = 4 * Ω * t - ω ^ 2 := by
              dsimp [ξ₀]; field_simp; ring
            nlinarith
          have ht : 0 ≤ t := by nlinarith [sq_nonneg ω]
          exact ⟨0, 0, isSOCQuadraticNonneg_iff.mpr
            ⟨hΩ_pos.le, le_rfl, le_rfl, by linarith, by linarith⟩⟩

end SOCQuadratic

/-! ### 3. Single-Mode Moment Duality on `[a, b]` -/

section SingleModeMomentDuality

private lemma isFiniteMeasure_ennreal_smul (c : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (ENNReal.ofReal c • ν) :=
  ⟨by simpa [smul_apply] using ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)⟩

private lemma integrable_max_affine {c₀ c₁ : ℝ} {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hint : Integrable (fun ξ : ℝ ↦ ξ) ρ) :
    Integrable (fun ξ : ℝ ↦ max (c₀ + c₁ * ξ) 0) ρ :=
  ((integrable_const c₀).add (hint.const_mul c₁)).sup (integrable_const 0)

private lemma integral_quad_eq {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hint1 : Integrable (fun ξ : ℝ ↦ ξ) ρ) (hint2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ)
    (Ω ω t : ℝ) :
    (∫ ξ : ℝ, (Ω * ξ ^ 2 + ω * ξ + t) ∂ρ) =
      Ω * (∫ ξ : ℝ, ξ ^ 2 ∂ρ) + ω * (∫ ξ : ℝ, ξ ∂ρ) + t := by
  have h1 := integral_add (hint2.const_mul Ω) (hint1.const_mul ω)
  have h2 := integral_add ((hint2.const_mul Ω).add (hint1.const_mul ω)) (integrable_const t)
  have hΩ : (∫ ξ : ℝ, Ω * ξ ^ 2 ∂ρ) = Ω * (∫ ξ : ℝ, ξ ^ 2 ∂ρ) :=
    integral_const_mul Ω (fun ξ ↦ ξ ^ 2)
  have hω : (∫ ξ : ℝ, ω * ξ ∂ρ) = ω * (∫ ξ : ℝ, ξ ∂ρ) := integral_const_mul ω (fun ξ ↦ ξ)
  have ht : (∫ _ : ℝ, t ∂ρ) = t := by rw [integral_const, probReal_univ, one_smul]
  dsimp only [Pi.add_apply] at h1 h2
  linarith

private lemma integral_ennreal_smul_add {ν₁ ν₂ : Measure ℝ} {g : ℝ → ℝ}
    (h₁ : Integrable g ν₁) (h₂ : Integrable g ν₂) {θ₁ θ₂ : ℝ} (hθ₁ : 0 ≤ θ₁) (hθ₂ : 0 ≤ θ₂) :
    (∫ ξ : ℝ, g ξ ∂(ENNReal.ofReal θ₁ • ν₁ + ENNReal.ofReal θ₂ • ν₂)) =
      θ₁ * (∫ ξ : ℝ, g ξ ∂ν₁) + θ₂ * (∫ ξ : ℝ, g ξ ∂ν₂) := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
    (h₂.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hθ₁,
    ENNReal.toReal_ofReal hθ₂, smul_eq_mul, smul_eq_mul]

/-- Dual feasibility for the single-mode moment problem on `[a, b]` with piecewise-affine objective
`\xi \mapsto \max(c_0 + c_1 \xi, 0)`: `0 ≤ Ω` and `max(c_0 + c_1 \xi, 0) ≤ Ω \xi^2 + \omega \xi + t`
for all `\xi ∈ [a, b]`. -/
def LocalMomentDualFeasible (a b c₀ c₁ t ω Ω : ℝ) : Prop :=
  0 ≤ Ω ∧ ∀ ξ ∈ Set.Icc a b, 0 ≤ Ω * ξ ^ 2 + ω * ξ + t ∧ c₀ + c₁ * ξ ≤ Ω * ξ ^ 2 + ω * ξ + t

/-- Definitional unfolding of `LocalMomentDualFeasible`. -/
theorem localMomentDualFeasible_def (a b c₀ c₁ t ω Ω : ℝ) :
    LocalMomentDualFeasible a b c₀ c₁ t ω Ω =
      (0 ≤ Ω ∧
        ∀ ξ ∈ Set.Icc a b, 0 ≤ Ω * ξ ^ 2 + ω * ξ + t ∧ c₀ + c₁ * ξ ≤ Ω * ξ ^ 2 + ω * ξ + t) :=
  rfl

/-- Characterization of `LocalMomentDualFeasible`. -/
@[simp, grind =]
theorem localMomentDualFeasible_iff {a b c₀ c₁ t ω Ω : ℝ} :
    LocalMomentDualFeasible a b c₀ c₁ t ω Ω ↔
      0 ≤ Ω ∧
        ∀ ξ ∈ Set.Icc a b, 0 ≤ Ω * ξ ^ 2 + ω * ξ + t ∧ c₀ + c₁ * ξ ≤ Ω * ξ ^ 2 + ω * ξ + t :=
  Iff.rfl

/-- Equivalent `max`-dominance characterization of `LocalMomentDualFeasible`. -/
theorem localMomentDualFeasible_iff_max_le {a b c₀ c₁ t ω Ω : ℝ} :
    LocalMomentDualFeasible a b c₀ c₁ t ω Ω ↔
      0 ≤ Ω ∧ ∀ ξ ∈ Set.Icc a b, max (c₀ + c₁ * ξ) 0 ≤ Ω * ξ ^ 2 + ω * ξ + t := by
  rw [localMomentDualFeasible_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ξ _ ↦ ?_
  rw [max_le_iff, and_comm]

/-- Equivalence between `LocalMomentDualFeasible` on `[a, b]` (`a ≤ b`) and existence of two
second-order cone quadratic certificates. -/
theorem localMomentDualFeasible_iff_exists_isSOCQuadraticNonneg {a b c₀ c₁ t ω Ω : ℝ}
    (hab : a ≤ b) :
    LocalMomentDualFeasible a b c₀ c₁ t ω Ω ↔
      (∃ φ₁ φ₂ : ℝ, IsSOCQuadraticNonneg a b Ω ω t φ₁ φ₂) ∧
        (∃ ψ₁ ψ₂ : ℝ, IsSOCQuadraticNonneg a b Ω (ω - c₁) (t - c₀) ψ₁ ψ₂) := by
  rw [exists_isSOCQuadraticNonneg_iff_forall_mem_Icc hab,
    exists_isSOCQuadraticNonneg_iff_forall_mem_Icc hab, localMomentDualFeasible_iff]
  constructor
  · rintro ⟨hΩ, h⟩
    refine ⟨⟨hΩ, fun ξ hξ ↦ (h ξ hξ).1⟩, ⟨hΩ, fun ξ hξ ↦ ?_⟩⟩
    linarith [(h ξ hξ).2]
  · rintro ⟨⟨hΩ, h₁⟩, ⟨_, h₂⟩⟩
    refine ⟨hΩ, fun ξ hξ ↦ ⟨h₁ ξ hξ, ?_⟩⟩
    linarith [h₂ ξ hξ]

/-- Dual feasibility is always inhabited by a constant upper envelope `(t, 0, 0)`. -/
theorem localMomentDualFeasible_nonempty (a b c₀ c₁ : ℝ) :
    ∃ t ω Ω : ℝ, LocalMomentDualFeasible a b c₀ c₁ t ω Ω := by
  refine ⟨|c₀| + |c₁| * max |a| |b|, 0, 0, localMomentDualFeasible_iff.mpr ⟨le_rfl, fun ξ hξ ↦ ?_⟩⟩
  have hξ_abs : |ξ| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) ((neg_abs_le a).trans hξ.1),
      hξ.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hlin : c₀ + c₁ * ξ ≤ |c₀| + |c₁| * max |a| |b| := by
    have hmul : |c₁| * |ξ| ≤ |c₁| * max |a| |b| :=
      mul_le_mul_of_nonneg_left hξ_abs (abs_nonneg c₁)
    calc
      c₀ + c₁ * ξ ≤ |c₀| + |c₁ * ξ| := add_le_add (le_abs_self c₀) (le_abs_self (c₁ * ξ))
      _ = |c₀| + |c₁| * |ξ| := by rw [abs_mul]
      _ ≤ |c₀| + |c₁| * max |a| |b| := by linarith
  have hnonneg : 0 ≤ |c₀| + |c₁| * max |a| |b| := by positivity
  exact ⟨by linarith, by linarith⟩

/-- **Single-mode weak moment duality**: for every `ρ ∈ localAmbiguitySet (Set.Icc a b) μ sigma`
and every dual feasible triple `(t, ω, Ω)`, the worst-case piecewise-affine expectation is bounded
above by `t + μ * ω + (sigma + μ ^ 2) * Ω`. -/
theorem integral_max_affine_le_dual {a b μ sigma c₀ c₁ t ω Ω : ℝ} {ρ : Measure ℝ}
    (hρ : ρ ∈ localAmbiguitySet (Set.Icc a b) μ sigma)
    (hdual : LocalMomentDualFeasible a b c₀ c₁ t ω Ω) :
    (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ≤ t + μ * ω + (sigma + μ ^ 2) * Ω := by
  have _ : IsProbabilityMeasure ρ := hρ.1
  have hae : ∀ᵐ ξ ∂ρ, ξ ∈ Set.Icc a b := ae_mem_of_mem_localAmbiguitySet hρ
  have hint1 : Integrable (fun ξ : ℝ ↦ ξ) ρ := hρ.2.2.1
  have hint2 : Integrable (fun ξ : ℝ ↦ ξ ^ 2) ρ := hρ.2.2.2.1
  have hmean : (∫ ξ : ℝ, ξ ∂ρ) = μ := hρ.2.2.2.2.1
  have hsec : (∫ ξ : ℝ, ξ ^ 2 ∂ρ) ≤ sigma + μ ^ 2 := secondMoment_le_of_mem_localAmbiguitySet hρ
  rcases localMomentDualFeasible_iff_max_le.mp hdual with ⟨hΩ, hdom⟩
  have hint_lhs : Integrable (fun ξ : ℝ ↦ max (c₀ + c₁ * ξ) 0) ρ := integrable_max_affine hint1
  have hint_rhs : Integrable (fun ξ : ℝ ↦ Ω * ξ ^ 2 + ω * ξ + t) ρ :=
    ((hint2.const_mul Ω).add (hint1.const_mul ω)).add (integrable_const t)
  have hmono : (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ≤ ∫ ξ : ℝ, (Ω * ξ ^ 2 + ω * ξ + t) ∂ρ :=
    integral_mono_ae hint_lhs hint_rhs (hae.mono fun ξ hξ ↦ hdom ξ hξ)
  rw [integral_quad_eq hint1 hint2 Ω ω t, hmean] at hmono
  calc
    (∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ≤ Ω * (∫ ξ : ℝ, ξ ^ 2 ∂ρ) + ω * μ + t := hmono
    _ ≤ Ω * (sigma + μ ^ 2) + ω * μ + t := by linarith [mul_le_mul_of_nonneg_left hsec hΩ]
    _ = t + μ * ω + (sigma + μ ^ 2) * Ω := by ring

private lemma bddAbove_image_integral_max_affine {a b μ sigma c₀ c₁ : ℝ} :
    BddAbove ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
      localAmbiguitySet (Set.Icc a b) μ sigma) := by
  obtain ⟨t, ω, Ω, hdual⟩ := localMomentDualFeasible_nonempty a b c₀ c₁
  refine ⟨t + μ * ω + (sigma + μ ^ 2) * Ω, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact integral_max_affine_le_dual hρ hdual

private def IsSupportedMomentMeasure (a b c₀ c₁ : ℝ) (ν : Measure ℝ) : Prop :=
  IsFiniteMeasure ν ∧ ν (Set.Icc a b)ᶜ = 0 ∧
    Integrable (fun ξ : ℝ ↦ ξ) ν ∧ Integrable (fun ξ : ℝ ↦ ξ ^ 2) ν ∧
    Integrable (fun ξ : ℝ ↦ max (c₀ + c₁ * ξ) 0) ν

private lemma isSupportedMomentMeasure_zero (a b c₀ c₁ : ℝ) :
    IsSupportedMomentMeasure a b c₀ c₁ 0 :=
  ⟨inferInstance, by simp, integrable_zero_measure, integrable_zero_measure,
    integrable_zero_measure⟩

private lemma isSupportedMomentMeasure_smul_dirac {a b c₀ c₁ ξ : ℝ} (hξ : ξ ∈ Set.Icc a b)
    (α : ℝ) :
    IsSupportedMomentMeasure a b c₀ c₁ (ENNReal.ofReal α • Measure.dirac ξ) := by
  have _ : IsProbabilityMeasure (Measure.dirac ξ) := Measure.dirac.isProbabilityMeasure
  have _ : IsFiniteMeasure (ENNReal.ofReal α • Measure.dirac ξ) :=
    isFiniteMeasure_ennreal_smul α (Measure.dirac ξ)
  refine ⟨inferInstance, ?_,
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top,
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top⟩
  simp [hξ]

private lemma isSupportedMomentMeasure_of_mem_localAmbiguitySet {a b μ sigma c₀ c₁ : ℝ}
    {ρ : Measure ℝ} (hρ : ρ ∈ localAmbiguitySet (Set.Icc a b) μ sigma) :
    IsSupportedMomentMeasure a b c₀ c₁ ρ := by
  have _ : IsProbabilityMeasure ρ := hρ.1
  exact ⟨inferInstance, hρ.2.1, hρ.2.2.1, hρ.2.2.2.1, integrable_max_affine hρ.2.2.1⟩

private lemma isSupportedMomentMeasure_smul_add {a b c₀ c₁ : ℝ} {ν₁ ν₂ : Measure ℝ}
    (h₁ : IsSupportedMomentMeasure a b c₀ c₁ ν₁)
    (h₂ : IsSupportedMomentMeasure a b c₀ c₁ ν₂) (u v : ℝ) :
    IsSupportedMomentMeasure a b c₀ c₁ (ENNReal.ofReal u • ν₁ + ENNReal.ofReal v • ν₂) := by
  have _ : IsFiniteMeasure ν₁ := h₁.1
  have _ : IsFiniteMeasure ν₂ := h₂.1
  have _ : IsFiniteMeasure (ENNReal.ofReal u • ν₁) := isFiniteMeasure_ennreal_smul u ν₁
  have _ : IsFiniteMeasure (ENNReal.ofReal v • ν₂) := isFiniteMeasure_ennreal_smul v ν₂
  refine ⟨inferInstance, ?_,
    (h₁.2.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₂.2.2.1.smul_measure ENNReal.ofReal_ne_top),
    (h₁.2.2.2.1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₂.2.2.2.1.smul_measure ENNReal.ofReal_ne_top),
    (h₁.2.2.2.2.smul_measure ENNReal.ofReal_ne_top).add_measure
      (h₂.2.2.2.2.smul_measure ENNReal.ofReal_ne_top)⟩
  simp [add_apply, smul_apply, h₁.2.1, h₂.2.1]

private lemma nonneg_of_forall_pos_add_mul_nonneg' (a : ℝ) {b : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → 0 ≤ a + δ * b) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  let δ : ℝ := (|a| + 1) / (-b)
  have hδ : 0 < δ := div_pos (by positivity) (by linarith)
  have hmul : δ * b = -(|a| + 1) := by
    have hb_ne : b ≠ 0 := hb.ne
    dsimp [δ]; field_simp
  have h0 := h δ hδ
  rw [hmul] at h0
  linarith [le_abs_self a]

private lemma slater_sep_last_pos {a b μ sigma c₀ c₁ v₀ v₁ v₂ v₃ : ℝ}
    (ha : a < μ) (hb : μ < b) (hsigma : 0 < sigma)
    (hv_ne : ¬ (v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0))
    (hv₂_nonneg : 0 ≤ v₂) (hv₃_nonneg : 0 ≤ v₃)
    (hobj_le : v₀ + v₁ * μ + v₂ * (sigma + μ ^ 2) ≤ v₃ * sSup
      ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
        localAmbiguitySet (Set.Icc a b) μ sigma))
    (hpoly_ge : ∀ ξ ∈ Set.Icc a b, v₃ * max (c₀ + c₁ * ξ) 0 ≤ v₂ * ξ ^ 2 + v₁ * ξ + v₀) :
    0 < v₃ := by
  refine lt_of_le_of_ne hv₃_nonneg fun hv₃_zero ↦ ?_
  have hv₃0 : v₃ = 0 := hv₃_zero.symm
  let r : ℝ := min ((μ - a) / 2) (min ((b - μ) / 2) (√sigma / 2))
  have hr_pos : 0 < r :=
    lt_min (by linarith) (lt_min (by linarith) (div_pos (Real.sqrt_pos.mpr hsigma) two_pos))
  have hr_a : a ≤ μ - r := by
    linarith [min_le_left ((μ - a) / 2) (min ((b - μ) / 2) (√sigma / 2))]
  have hr_b : μ + r ≤ b := by
    linarith [(min_le_right ((μ - a) / 2) (min ((b - μ) / 2) (√sigma / 2))).trans
      (min_le_left _ _)]
  have hr_sq : r ^ 2 < sigma := by
    have hr_le : r ≤ √sigma / 2 :=
      (min_le_right ((μ - a) / 2) (min ((b - μ) / 2) (√sigma / 2))).trans (min_le_right _ _)
    have hsq : r ^ 2 ≤ (√sigma / 2) ^ 2 := pow_le_pow_left₀ hr_pos.le hr_le 2
    have hsqrt_sq : (√sigma / 2) ^ 2 = sigma / 4 := by
      rw [div_pow, Real.sq_sqrt hsigma.le]; norm_num
    linarith
  have hq_left : 0 ≤ v₂ * (μ - r) ^ 2 + v₁ * (μ - r) + v₀ := by
    simpa [hv₃0] using hpoly_ge (μ - r) ⟨hr_a, by linarith⟩
  have hq_right : 0 ≤ v₂ * (μ + r) ^ 2 + v₁ * (μ + r) + v₀ := by
    simpa [hv₃0] using hpoly_ge (μ + r) ⟨by linarith, hr_b⟩
  have hobj0 : v₀ + v₁ * μ + v₂ * (sigma + μ ^ 2) ≤ 0 := by simpa [hv₃0] using hobj_le
  have havg : (1 / 2 : ℝ) * (v₂ * (μ - r) ^ 2 + v₁ * (μ - r) + v₀) +
      (1 / 2 : ℝ) * (v₂ * (μ + r) ^ 2 + v₁ * (μ + r) + v₀) =
      v₀ + v₁ * μ + v₂ * (r ^ 2 + μ ^ 2) := by ring
  have hv₂_zero : v₂ = 0 := by
    by_contra hv₂_ne
    have hv₂_pos : 0 < v₂ := lt_of_le_of_ne hv₂_nonneg (Ne.symm hv₂_ne)
    nlinarith
  have hlin_left : 0 ≤ (v₀ + v₁ * μ) - r * v₁ := by
    have := hq_left; rw [hv₂_zero] at this; linarith
  have hlin_right : 0 ≤ (v₀ + v₁ * μ) + r * v₁ := by
    have := hq_right; rw [hv₂_zero] at this; linarith
  have hlin_top : v₀ + v₁ * μ ≤ 0 := by have := hobj0; rw [hv₂_zero] at this; linarith
  have hsum0 : v₀ + v₁ * μ = 0 := by linarith
  have hv₁_zero : v₁ = 0 := (mul_eq_zero.mp (by linarith : r * v₁ = 0)).resolve_left hr_pos.ne'
  have hv₀_zero : v₀ = 0 := by rw [hv₁_zero, zero_mul, add_zero] at hsum0; exact hsum0
  exact hv_ne ⟨hv₀_zero, hv₁_zero, hv₂_zero, hv₃0⟩

/-- **Single-mode Slater strong moment duality**: under the interior Slater condition
`a < μ`, `μ < b`, and `0 < sigma`, the dual minimum over `LocalMomentDualFeasible` attains the
exact primal supremum over `localAmbiguitySet (Set.Icc a b) μ sigma`. -/
theorem exists_localMomentDual_eq_sSup_integral_of_slater {a b μ sigma c₀ c₁ : ℝ}
    (ha : a < μ) (hb : μ < b) (hsigma : 0 < sigma) :
    ∃ t ω Ω : ℝ,
      LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧
        t + μ * ω + (sigma + μ ^ 2) * Ω =
          sSup ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
            localAmbiguitySet (Set.Icc a b) μ sigma) := by
  let f : ℝ → ℝ := fun ξ ↦ max (c₀ + c₁ * ξ) 0
  let 𝒜 : Set (Measure ℝ) := localAmbiguitySet (Set.Icc a b) μ sigma
  let S : Set ℝ := (fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, f ξ ∂ρ) '' 𝒜
  have hμ_mem : μ ∈ Set.Icc a b := ⟨ha.le, hb.le⟩
  have hS_ne : S.Nonempty := ⟨∫ ξ : ℝ, f ξ ∂Measure.dirac μ,
    Measure.dirac μ, dirac_mem_localAmbiguitySet hμ_mem hsigma.le, rfl⟩
  set pStar : ℝ := sSup S
  have hpStar_ge : ∀ ρ ∈ 𝒜, (∫ ξ : ℝ, f ξ ∂ρ) ≤ pStar := fun ρ hρ ↦
    le_csSup bddAbove_image_integral_max_affine ⟨ρ, hρ, rfl⟩
  let vecOf (ν : Measure ℝ) (u δ : ℝ) : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 ![ν.real Set.univ - 1, (∫ ξ : ℝ, ξ ∂ν) - μ,
      (∫ ξ : ℝ, ξ ^ 2 ∂ν) + u - (sigma + μ ^ 2), pStar - (∫ ξ : ℝ, f ξ ∂ν) + δ]
  let W : Set (EuclideanSpace ℝ (Fin 4)) :=
    {z | ∃ (ν : Measure ℝ) (u δ : ℝ),
      IsSupportedMomentMeasure a b c₀ c₁ ν ∧ 0 ≤ u ∧ 0 < δ ∧ z = vecOf ν u δ}
  have hW_ne : W.Nonempty :=
    ⟨vecOf (Measure.dirac μ) sigma 1, Measure.dirac μ, sigma, 1,
      isSupportedMomentMeasure_of_mem_localAmbiguitySet
        (dirac_mem_localAmbiguitySet hμ_mem hsigma.le),
      hsigma.le, zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨ν₁, u₁, δ₁, hν₁, hu₁, hδ₁, rfl⟩ _ ⟨ν₂, u₂, δ₂, hν₂, hu₂, hδ₂, rfl⟩ θ₁ θ₂ hθ₁ hθ₂ hθ
    have _ : IsFiniteMeasure ν₁ := hν₁.1
    have _ : IsFiniteMeasure ν₂ := hν₂.1
    let ν : Measure ℝ := ENNReal.ofReal θ₁ • ν₁ + ENNReal.ofReal θ₂ • ν₂
    have hδ_pos : 0 < θ₁ * δ₁ + θ₂ * δ₂ := by
      rcases eq_or_lt_of_le hθ₁ with rfl | hθ₁'
      · rw [zero_add] at hθ; subst hθ; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hθ₁' hδ₁) (mul_nonneg hθ₂ hδ₂.le)
    refine ⟨ν, θ₁ * u₁ + θ₂ * u₂, θ₁ * δ₁ + θ₂ * δ₂,
      isSupportedMomentMeasure_smul_add hν₁ hν₂ θ₁ θ₂,
      add_nonneg (mul_nonneg hθ₁ hu₁) (mul_nonneg hθ₂ hu₂), hδ_pos, ?_⟩
    have hreal : ν.real Set.univ = θ₁ * ν₁.real Set.univ + θ₂ * ν₂.real Set.univ := by
      simp only [ν, Measure.real, add_apply, smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₁ _))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν₂ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ₁,
        ENNReal.toReal_ofReal hθ₂]
    have hint1 := integral_ennreal_smul_add hν₁.2.2.1 hν₂.2.2.1 hθ₁ hθ₂
    have hint2 := integral_ennreal_smul_add hν₁.2.2.2.1 hν₂.2.2.2.1 hθ₁ hθ₂
    have hintf := integral_ennreal_smul_add hν₁.2.2.2.2 hν₂.2.2.2.2 hθ₁ hθ₂
    ext k; fin_cases k
    · change θ₁ * (ν₁.real Set.univ - 1) + θ₂ * (ν₂.real Set.univ - 1) = ν.real Set.univ - 1
      rw [hreal]; linear_combination -hθ
    · change θ₁ * ((∫ ξ : ℝ, ξ ∂ν₁) - μ) + θ₂ * ((∫ ξ : ℝ, ξ ∂ν₂) - μ) =
        (∫ ξ : ℝ, ξ ∂ν) - μ
      rw [hint1]; linear_combination -μ * hθ
    · change θ₁ * ((∫ ξ : ℝ, ξ ^ 2 ∂ν₁) + u₁ - (sigma + μ ^ 2)) +
          θ₂ * ((∫ ξ : ℝ, ξ ^ 2 ∂ν₂) + u₂ - (sigma + μ ^ 2)) =
        (∫ ξ : ℝ, ξ ^ 2 ∂ν) + (θ₁ * u₁ + θ₂ * u₂) - (sigma + μ ^ 2)
      rw [hint2]; linear_combination -(sigma + μ ^ 2) * hθ
    · change θ₁ * (pStar - (∫ ξ : ℝ, f ξ ∂ν₁) + δ₁) + θ₂ * (pStar - (∫ ξ : ℝ, f ξ ∂ν₂) + δ₂) =
        pStar - (∫ ξ : ℝ, f ξ ∂ν) + (θ₁ * δ₁ + θ₂ * δ₂)
      rw [hintf]; linear_combination pStar * hθ
  have h0_not_mem : (0 : EuclideanSpace ℝ (Fin 4)) ∉ W := by
    rintro ⟨ν, u, δ, hν, hu, hδ, heq⟩
    have _ : IsFiniteMeasure ν := hν.1
    have h0 : ν.real Set.univ - 1 = 0 := by
      simpa [vecOf] using congrFun (congrArg WithLp.ofLp heq.symm) 0
    have h1 : (∫ ξ : ℝ, ξ ∂ν) - μ = 0 := by
      simpa [vecOf] using congrFun (congrArg WithLp.ofLp heq.symm) 1
    have h2 : (∫ ξ : ℝ, ξ ^ 2 ∂ν) + u - (sigma + μ ^ 2) = 0 := by
      simpa [vecOf] using congrFun (congrArg WithLp.ofLp heq.symm) 2
    have h3 : pStar - (∫ ξ : ℝ, f ξ ∂ν) + δ = 0 := by
      simpa [vecOf] using congrFun (congrArg WithLp.ofLp heq.symm) 3
    have hprob : IsProbabilityMeasure ν :=
      ⟨by rw [← ENNReal.ofReal_toReal (measure_ne_top ν Set.univ), ← Measure.real,
        (by linarith : ν.real Set.univ = 1), ENNReal.ofReal_one]⟩
    have hmean : (∫ ξ : ℝ, ξ ∂ν) = μ := by linarith
    have hvar : (∫ ξ : ℝ, (ξ - μ) ^ 2 ∂ν) ≤ sigma := by
      have hid : (fun ξ : ℝ ↦ (ξ - μ) ^ 2) = fun ξ : ℝ ↦ 1 * ξ ^ 2 + (-2 * μ) * ξ + μ ^ 2 := by
        ext ξ; ring
      rw [hid, integral_quad_eq hν.2.2.1 hν.2.2.2.1 1 (-2 * μ) (μ ^ 2), hmean]; linarith
    linarith [hpStar_ge ν ⟨hprob, hν.2.1, hν.2.2.1, hν.2.2.2.1, hmean, hvar⟩]
  obtain ⟨v, hv_ne, hv_nonneg⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  set v₀ : ℝ := v.ofLp 0; set v₁ : ℝ := v.ofLp 1; set v₂ : ℝ := v.ofLp 2; set v₃ : ℝ := v.ofLp 3
  have hsep : ∀ (ν : Measure ℝ) (u δ : ℝ),
      IsSupportedMomentMeasure a b c₀ c₁ ν → 0 ≤ u → 0 < δ →
      0 ≤ v₀ * (ν.real Set.univ - 1) + v₁ * ((∫ ξ : ℝ, ξ ∂ν) - μ) +
        v₂ * ((∫ ξ : ℝ, ξ ^ 2 ∂ν) + u - (sigma + μ ^ 2)) +
        v₃ * (pStar - (∫ ξ : ℝ, f ξ ∂ν) + δ) := fun ν u δ hν hu hδ ↦ by
    have hinner := hv_nonneg (vecOf ν u δ) ⟨ν, u, δ, hν, hu, hδ, rfl⟩
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hinner
    simpa [v₀, v₁, v₂, v₃, vecOf, mul_comm] using hinner
  have hv₂_nonneg : 0 ≤ v₂ :=
    nonneg_of_forall_pos_add_mul_nonneg' (-v₀ - v₁ * μ - v₂ * (sigma + μ ^ 2) + v₃ * (pStar + 1))
      fun u hu ↦ by
        have h0 := hsep 0 u 1 (isSupportedMomentMeasure_zero a b c₀ c₁) hu.le zero_lt_one
        simp [Measure.real] at h0; linarith
  have hv₃_nonneg : 0 ≤ v₃ :=
    nonneg_of_forall_pos_add_mul_nonneg' (-v₀ - v₁ * μ - v₂ * (sigma + μ ^ 2) + v₃ * pStar)
      fun δ hδ ↦ by
        have h0 := hsep 0 0 δ (isSupportedMomentMeasure_zero a b c₀ c₁) le_rfl hδ
        simp [Measure.real] at h0; linarith
  have hsep_zero_delta : ∀ ν : Measure ℝ, IsSupportedMomentMeasure a b c₀ c₁ ν →
      0 ≤ v₀ * (ν.real Set.univ - 1) + v₁ * ((∫ ξ : ℝ, ξ ∂ν) - μ) +
        v₂ * ((∫ ξ : ℝ, ξ ^ 2 ∂ν) - (sigma + μ ^ 2)) +
        v₃ * (pStar - (∫ ξ : ℝ, f ξ ∂ν)) := fun ν hν ↦
    le_of_forall_pos_le_add fun ε hε ↦ by
      have hden_pos : 0 < v₃ + 1 := by linarith
      let δ : ℝ := ε / (v₃ + 1)
      have hδ : 0 < δ := div_pos hε hden_pos
      have h1 := hsep ν 0 δ hν le_rfl hδ
      have hle : δ * v₃ ≤ δ * (v₃ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      have hmul : δ * (v₃ + 1) = ε := div_mul_cancel₀ ε hden_pos.ne'
      linarith
  have hobj_le : v₀ + v₁ * μ + v₂ * (sigma + μ ^ 2) ≤ v₃ * pStar := by
    have h0 := hsep_zero_delta 0 (isSupportedMomentMeasure_zero a b c₀ c₁)
    simp [Measure.real] at h0; linarith
  have hpoly_ge : ∀ ξ ∈ Set.Icc a b, v₃ * f ξ ≤ v₂ * ξ ^ 2 + v₁ * ξ + v₀ := fun ξ hξ ↦ by
    have hnonneg : 0 ≤ v₂ * ξ ^ 2 + v₁ * ξ + v₀ - v₃ * f ξ :=
      nonneg_of_forall_pos_add_mul_nonneg' (-v₀ - v₁ * μ - v₂ * (sigma + μ ^ 2) + v₃ * pStar)
        fun α hα ↦ by
          let ν : Measure ℝ := ENNReal.ofReal α • Measure.dirac ξ
          have _ : IsProbabilityMeasure (Measure.dirac ξ) := Measure.dirac.isProbabilityMeasure
          have h1 := hsep_zero_delta ν
            (isSupportedMomentMeasure_smul_dirac (c₀ := c₀) (c₁ := c₁) hξ α)
          simp [ν, Measure.real, smul_apply, integral_smul_measure,
            ENNReal.toReal_ofReal hα.le, integral_dirac] at h1
          linarith
    linarith
  have hv₃_pos : 0 < v₃ := slater_sep_last_pos ha hb hsigma
    (fun h ↦ hv_ne (by
      ext k; fin_cases k
      · exact h.1
      · exact h.2.1
      · exact h.2.2.1
      · exact h.2.2.2))
    hv₂_nonneg hv₃_nonneg hobj_le hpoly_ge
  let t : ℝ := v₀ / v₃; let ω : ℝ := v₁ / v₃; let Ω : ℝ := v₂ / v₃
  have hdual : LocalMomentDualFeasible a b c₀ c₁ t ω Ω := by
    rw [localMomentDualFeasible_iff_max_le]
    refine ⟨div_nonneg hv₂_nonneg hv₃_pos.le, fun ξ hξ ↦ ?_⟩
    have h1 := hpoly_ge ξ hξ
    dsimp [t, ω, Ω, f]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div, le_div_iff₀ hv₃_pos]
    linarith
  have hdual_le : t + μ * ω + (sigma + μ ^ 2) * Ω ≤ pStar := by
    dsimp [t, ω, Ω]
    have heq : v₀ / v₃ + μ * (v₁ / v₃) + (sigma + μ ^ 2) * (v₂ / v₃) =
        (v₀ + v₁ * μ + v₂ * (sigma + μ ^ 2)) / v₃ := by ring
    rw [heq, div_le_iff₀ hv₃_pos]; linarith
  have hpStar_le : pStar ≤ t + μ * ω + (sigma + μ ^ 2) * Ω :=
    csSup_le hS_ne fun _ ⟨ρ, hρ, hy⟩ ↦ hy ▸ integral_max_affine_le_dual hρ hdual
  exact ⟨t, ω, Ω, hdual, le_antisymm hdual_le hpStar_le⟩

private lemma exists_localMomentDual_secant_of_end {a b μ sigma c₀ c₁ : ℝ}
    (hμ : μ ∈ Set.Icc a b) (hμ_end : μ = a ∨ μ = b) :
    ∃ t ω Ω : ℝ,
      LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧
        t + μ * ω + (sigma + μ ^ 2) * Ω ≤ max (c₀ + c₁ * μ) 0 := by
  let f : ℝ → ℝ := fun ξ ↦ max (c₀ + c₁ * ξ) 0
  by_cases hab_eq : a = b
  · have hμa : μ = a := by
      rcases hμ_end with h | h
      · exact h
      · rw [h, hab_eq]
    refine ⟨f a, 0, 0, localMomentDualFeasible_iff_max_le.mpr ⟨le_rfl, fun ξ hξ ↦ ?_⟩, ?_⟩
    · rw [le_antisymm (hξ.2.trans_eq hab_eq.symm) hξ.1]; simp [f]
    · rw [hμa]; simp [f]
  · have hab_lt : a < b := lt_of_le_of_ne (hμ.1.trans hμ.2) hab_eq
    let m : ℝ := (f b - f a) / (b - a)
    let t : ℝ := f a - m * a
    have hba : 0 < b - a := sub_pos.mpr hab_lt
    have hba_ne : b - a ≠ 0 := hba.ne'
    have hdual : LocalMomentDualFeasible a b c₀ c₁ t m 0 := by
      rw [localMomentDualFeasible_iff_max_le]
      refine ⟨le_rfl, fun ξ hξ ↦ ?_⟩
      let θ : ℝ := (ξ - a) / (b - a)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hξ.1) hba.le
      have hθ1 : θ ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hξ.2 a)
      have hξ_conv : ξ = (1 - θ) * a + θ * b := by dsimp [θ]; field_simp; ring
      have hL_conv : 0 * ξ ^ 2 + m * ξ + t = (1 - θ) * f a + θ * f b := by
        dsimp [t, m, θ]; field_simp; ring
      rw [hL_conv]
      refine max_le ?_ (add_nonneg (mul_nonneg (sub_nonneg.mpr hθ1) (le_max_right _ _))
        (mul_nonneg hθ0 (le_max_right _ _)))
      calc
        c₀ + c₁ * ξ = (1 - θ) * (c₀ + c₁ * a) + θ * (c₀ + c₁ * b) := by rw [hξ_conv]; ring
        _ ≤ (1 - θ) * f a + θ * f b :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hθ1))
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0)
    refine ⟨t, m, 0, hdual, ?_⟩
    rcases hμ_end with hμa | hμb
    · rw [hμa]; exact le_of_eq (by dsimp [t]; ring)
    · rw [hμb]; exact le_of_eq (by dsimp [t, m, f]; field_simp; ring)

private lemma exists_localMomentDual_zero_sigma_le_add_pos {a b μ c₀ c₁ δ : ℝ} (hδ : 0 < δ) :
    ∃ t ω Ω : ℝ,
      LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧
        t + μ * ω + (0 + μ ^ 2) * Ω ≤ max (c₀ + c₁ * μ) 0 + δ := by
  let Ω : ℝ := c₁ ^ 2 / (4 * δ); have hΩ : 0 ≤ Ω := by positivity
  have h4δ : 0 < 4 * δ := by linarith
  have hδ_ne : δ ≠ 0 := hδ.ne'
  let y₀ : ℝ := c₀ + c₁ * μ
  by_cases hy₀ : y₀ ≤ 0
  · let ω : ℝ := -2 * Ω * μ; let t : ℝ := δ + Ω * μ ^ 2
    refine ⟨t, ω, Ω, localMomentDualFeasible_iff.mpr ⟨hΩ, fun ξ _ ↦ ?_⟩, ?_⟩
    · rw [(by dsimp [t, ω]; ring : Ω * ξ ^ 2 + ω * ξ + t = Ω * (ξ - μ) ^ 2 + δ)]
      refine ⟨by positivity, ?_⟩
      have h4 : 0 ≤ (c₁ * (ξ - μ) - 2 * δ) ^ 2 := sq_nonneg _
      have hid : 4 * δ * (Ω * (ξ - μ) ^ 2 + δ - c₁ * (ξ - μ)) = (c₁ * (ξ - μ) - 2 * δ) ^ 2 := by
        dsimp [Ω]; field_simp; ring
      have hlin_eq : c₀ + c₁ * ξ = y₀ + c₁ * (ξ - μ) := by dsimp [y₀]; ring
      nlinarith
    · have hval : t + μ * ω + (0 + μ ^ 2) * Ω = δ := by dsimp [t, ω]; ring
      linarith [le_max_right y₀ 0]
  · push Not at hy₀
    let ω : ℝ := c₁ - 2 * Ω * μ; let t : ℝ := (y₀ + δ) - c₁ * μ + Ω * μ ^ 2
    refine ⟨t, ω, Ω, localMomentDualFeasible_iff.mpr ⟨hΩ, fun ξ _ ↦ ?_⟩, ?_⟩
    · rw [(by dsimp [t, ω]; ring : Ω * ξ ^ 2 + ω * ξ + t = Ω * (ξ - μ) ^ 2 + c₁ * (ξ - μ) + y₀ + δ)]
      have h4 : 0 ≤ (c₁ * (ξ - μ) + 2 * δ) ^ 2 := sq_nonneg _
      have hid : 4 * δ * (Ω * (ξ - μ) ^ 2 + c₁ * (ξ - μ) + δ) = (c₁ * (ξ - μ) + 2 * δ) ^ 2 := by
        dsimp [Ω]; field_simp; ring
      have hlin_eq : c₀ + c₁ * ξ = y₀ + c₁ * (ξ - μ) := by dsimp [y₀]; ring
      have hsq_nonneg : 0 ≤ Ω * (ξ - μ) ^ 2 + δ := by positivity
      exact ⟨by nlinarith, by linarith⟩
    · have hval : t + μ * ω + (0 + μ ^ 2) * Ω = y₀ + δ := by dsimp [t, ω]; ring
      linarith [le_max_left y₀ 0]

/-- **General `δ`-approximate single-mode moment dual attainment**: for ALL `μ ∈ Set.Icc a b`,
`0 ≤ sigma`, and `0 < δ`, there exists a dual feasible triple `(t, ω, Ω)` whose dual objective
is within `δ` of the primal supremum (covering the boundary cases `μ = a`, `μ = b`, and
`sigma = 0` via explicit linear/quadratic upper envelopes). -/
theorem exists_localMomentDual_le_sSup_add_pos {a b μ sigma c₀ c₁ δ : ℝ}
    (hμ : μ ∈ Set.Icc a b) (hsigma : 0 ≤ sigma) (hδ : 0 < δ) :
    ∃ t ω Ω : ℝ,
      LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧
        t + μ * ω + (sigma + μ ^ 2) * Ω ≤
          sSup ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
            localAmbiguitySet (Set.Icc a b) μ sigma) + δ := by
  let f : ℝ → ℝ := fun ξ ↦ max (c₀ + c₁ * ξ) 0
  have hf_le_pStar : f μ ≤ sSup ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, f ξ ∂ρ) ''
      localAmbiguitySet (Set.Icc a b) μ sigma) := by
    have hdirac : f μ = ∫ ξ : ℝ, f ξ ∂Measure.dirac μ := by simp [f, integral_dirac]
    rw [hdirac]
    exact le_csSup bddAbove_image_integral_max_affine
      ⟨Measure.dirac μ, dirac_mem_localAmbiguitySet hμ hsigma, rfl⟩
  by_cases hslater : a < μ ∧ μ < b ∧ 0 < sigma
  · obtain ⟨t, ω, Ω, hdual, heq⟩ :=
      exists_localMomentDual_eq_sSup_integral_of_slater (c₀ := c₀) (c₁ := c₁)
        hslater.1 hslater.2.1 hslater.2.2
    exact ⟨t, ω, Ω, hdual, by linarith⟩
  · by_cases hμ_end : μ = a ∨ μ = b
    · obtain ⟨t, ω, Ω, hdual, hle⟩ :=
        exists_localMomentDual_secant_of_end (sigma := sigma) (c₀ := c₀) (c₁ := c₁) hμ hμ_end
      exact ⟨t, ω, Ω, hdual, by dsimp [f] at hf_le_pStar ⊢; linarith⟩
    · push Not at hμ_end hslater
      have ha_lt : a < μ := lt_of_le_of_ne hμ.1 (Ne.symm hμ_end.1)
      have hb_lt : μ < b := lt_of_le_of_ne hμ.2 hμ_end.2
      have hsigma_zero : sigma = 0 := le_antisymm (hslater ha_lt hb_lt) hsigma
      obtain ⟨t, ω, Ω, hdual, hle⟩ :=
        exists_localMomentDual_zero_sigma_le_add_pos (a := a) (b := b) (μ := μ)
          (c₀ := c₀) (c₁ := c₁) hδ
      rw [hsigma_zero] at hf_le_pStar ⊢
      exact ⟨t, ω, Ω, hdual, by dsimp [f] at hf_le_pStar; linarith⟩

/-- **Single-mode moment minimax identity on `[a, b]`**: for all `μ ∈ Set.Icc a b` and
`0 ≤ sigma`, the infimum of the dual objective over `LocalMomentDualFeasible` equals the
supremum of `∫ ξ, max (c₀ + c₁ * ξ) 0 ∂ρ` over `localAmbiguitySet (Set.Icc a b) μ sigma`. -/
theorem sInf_localMomentDual_eq_sSup_integral {a b μ sigma c₀ c₁ : ℝ}
    (hμ : μ ∈ Set.Icc a b) (hsigma : 0 ≤ sigma) :
    sInf {val : ℝ | ∃ t ω Ω : ℝ,
      LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧ val = t + μ * ω + (sigma + μ ^ 2) * Ω} =
      sSup ((fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
        localAmbiguitySet (Set.Icc a b) μ sigma) := by
  let D : Set ℝ := {val : ℝ | ∃ t ω Ω : ℝ,
    LocalMomentDualFeasible a b c₀ c₁ t ω Ω ∧ val = t + μ * ω + (sigma + μ ^ 2) * Ω}
  let P : Set ℝ := (fun ρ : Measure ℝ ↦ ∫ ξ : ℝ, max (c₀ + c₁ * ξ) 0 ∂ρ) ''
    localAmbiguitySet (Set.Icc a b) μ sigma
  have hD_ne : D.Nonempty := by
    obtain ⟨t, ω, Ω, hdual⟩ := localMomentDualFeasible_nonempty a b c₀ c₁
    exact ⟨t + μ * ω + (sigma + μ ^ 2) * Ω, t, ω, Ω, hdual, rfl⟩
  have hP_ne : P.Nonempty := ⟨_, Measure.dirac μ, dirac_mem_localAmbiguitySet hμ hsigma, rfl⟩
  have hD_bdd : BddBelow D := by
    obtain ⟨p₀, hp₀⟩ := hP_ne
    refine ⟨p₀, ?_⟩
    rintro _ ⟨t, ω, Ω, hdual, rfl⟩
    rcases hp₀ with ⟨ρ, hρ, rfl⟩
    exact integral_max_affine_le_dual hρ hdual
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨t, ω, Ω, hdual, hle⟩ := exists_localMomentDual_le_sSup_add_pos (c₀ := c₀) (c₁ := c₁)
      hμ hsigma hδ
    exact (csInf_le hD_bdd ⟨t, ω, Ω, hdual, rfl⟩).trans hle
  · refine csSup_le hP_ne ?_
    rintro _ ⟨ρ, hρ, rfl⟩
    refine le_csInf hD_ne ?_
    rintro _ ⟨t, ω, Ω, hdual, rfl⟩
    exact integral_max_affine_le_dual hρ hdual

end SingleModeMomentDuality

end Papers.arxiv_2502_05448
