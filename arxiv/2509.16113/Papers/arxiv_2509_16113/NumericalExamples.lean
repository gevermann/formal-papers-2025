module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinh Van Tiep, Duong Thi Viet An, Nguyen
   Thi Ngoc Oanh, Nguyen Thanh Son, "A generalized canonical metric for optimization on the
   indefinite Stiefel manifold", arXiv:2509.16113, https://arxiv.org/abs/2509.16113, DOI:
   https://doi.org/10.1007/s10957-026-02947-x. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.IndefiniteStiefel
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Papers.arxiv_2509_16113.GeneralizedCanonicalMetric
public import Papers.arxiv_2509_16113.Optimization
public import Papers.arxiv_2509_16113.Preliminaries
public import Papers.arxiv_2509_16113.Retraction
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Global Convergence and Model Optimization Problems on $\mathrm{iSt}_{A, J}(k, n)$

Formalization of the global convergence theory and model optimization problems of Section 6
(`\label{sec:NumerExam}`, lines 1047–1210) of Dinh Van Tiep, Duong Thi Viet An, Nguyen Thi Ngoc
Oanh, and Nguyen Thanh Son, *A generalized canonical metric for optimization on the indefinite
Stiefel manifold* (`arXiv:2509.16113`), under standard Lean axioms.

We prove:
1. Reduction of Algorithm 1 at $\alpha = 0$ to the monotone Armijo rule
   (`rgdQ_eq_one_of_alpha_zero`, `rgdC_eq_apply_of_alpha_zero`,
   `rgdIterate_antitone_of_alpha_zero`).
2. Global accumulation-point stationarity (`\cite[Thm. 5.7]{GSAS21}`) for all $\alpha \in [0, 1)$
   (`mgradient_eq_zero_of_isAccumulationPoint`) and specializations to the generalized canonical
   metrics `genCanonRiemannianMetric1` and `genCanonRiemannianMetric2` paired with
   `quasiGeodesicRetraction`, plus compact-iterate stationarity at the boundary parameter
   $\alpha = 1$ (`exists_stationary_in_compact_of_alpha_one`).
3. Mathematical structure of the Section 6 test problems: the dense-$A$ gradient-comparison setup
   (lines 1050–1052), Model 1 trace minimization (`\eqref{eq:trace_fun}`, lines 1119–1126,
   instantiated at $(p, m, k_p, k_m) = (750, 250, 400, 100)$), Model 2 Procrustes minimization on
   the $J$-orthogonal group (`\eqref{eq:procrustes_fun}`, lines 1127–1133, instantiated at
   $(p, m, n) = (375, 125, 500)$), and a concrete non-degenerate optimization witness on
   $\mathrm{iSt}_{\mathrm{diag}(1,-1,1), \mathrm{diag}(1,-1)}(2, 3)$.

## Main declarations

* Monotone reduction & global convergence: `rgdQ_eq_one_of_alpha_zero`,
  `rgdC_eq_apply_of_alpha_zero`, `rgdIterate_antitone_of_alpha_zero`, `rgdQ_le_inv_one_sub`,
  `mgradient_eq_zero_of_isAccumulationPoint`, `mgradient_eq_zero_quasiGeodesic_genCanon1`,
  `mgradient_eq_zero_quasiGeodesic_genCanon2`, `rgdQ_eq_succ_of_alpha_one`,
  `sum_armijo_weighted_le_of_alpha_one`, `exists_stationary_in_compact_of_alpha_one`.
* Dense-$A$ comparison & Model 1 trace problem (`\eqref{eq:trace_fun}`):
  `halfTraceCost`, `gradient_halfTraceCost`, `traceCost`, `contDiff_traceCost`,
  `gradient_traceCost`, `rank_mul_transpose_lt`, `model1A`, `model1J`, `model1Init`,
  `isIndefiniteStiefel_model1Init`, `model1_750_250_400_100_feasible`.
* Model 2 Procrustes problem (`\eqref{eq:procrustes_fun}`):
  `procrustesCost`, `contDiff_procrustesCost`, `gradient_procrustesCost`,
  `isIndefiniteStiefel_one_self`, `isIndefiniteStiefel_fromBlocks_orthogonal`,
  `procrustesCost_target_eq_zero`, `procrustesCost_target_le`,
  `model2_375_125_feasible_and_optimal`.
* Joint non-degenerate witness: `witness_rgd_genCanon2_quasiGeodesic_fin3_fin2`.

## Source correspondence

* `JOTA_2026_iSt_Canon_Metric.tex`, Section 6
  (`\label{sec:NumerExam}`, lines 1047–1210).

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Function Manifold Set Topology
open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Frobenius

attribute [local instance] IndefiniteStiefel.frobeniusTopologicalSpace

noncomputable section

namespace Papers.arxiv_2509_16113

/-! ### 1. Monotone Reduction (`\alpha = 0`) and Global Convergence (`\alpha \in [0, 1)`) -/

section Convergence

variable {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {J : Matrix (Fin k) (Fin k) ℝ}
  [Fact A.IsSymm] [Fact J.IsSymm] [Fact (J * J = 1)] {m : ℕ∞ω}

/-- When `\alpha = 0`, the weight sequence `q_j` in Algorithm 1 stays identically `1`. -/
@[simp] theorem rgdQ_eq_one_of_alpha_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ : ℝ) (j : ℕ) :
    rgdQ g R f X₀ γ₀ γ_min γ_max β δ 0 j = 1 := by
  cases j <;> simp [rgdQ_succ]

/-- When `\alpha = 0`, the reference value `c_j` in Algorithm 1 equals `f(X_j)`, so the
nonmonotone line search reduces to the standard monotone Armijo rule (Section 6, line 1068). -/
@[simp] theorem rgdC_eq_apply_of_alpha_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ : ℝ) (j : ℕ) :
    rgdC g R f X₀ γ₀ γ_min γ_max β δ 0 j =
      f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 0 j) := by
  cases j <;> simp [rgdC_succ]

/-- For `\alpha = 0`, Algorithm 1 produces monotonically nonincreasing cost values `f(X_j)`. -/
theorem rgdIterate_antitone_of_alpha_zero
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Antitone (fun j ↦ f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 0 j)) := fun i j hij ↦ by
  simpa [rgdC_eq_apply_of_alpha_zero] using
    rgdC_antitone g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 le_rfl hij

/-- Geometric upper bound `q_j \le (1 - \alpha)^{-1}` for `\alpha \in [0, 1)`. -/
theorem rgdQ_le_inv_one_sub
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ : ℝ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (j : ℕ) :
    rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j ≤ (1 - α)⁻¹ := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  induction j with
  | zero =>
    rw [rgdQ_zero, inv_eq_one_div]
    exact (one_le_div h1α).mpr (by linarith)
  | succ j ih =>
    rw [rgdQ_succ]
    have hmul : α * rgdQ g R f X₀ γ₀ γ_min γ_max β δ α j ≤ α * (1 - α)⁻¹ :=
      mul_le_mul_of_nonneg_left ih hα0
    have hid : α * (1 - α)⁻¹ + 1 = (1 - α)⁻¹ := by
      field_simp [h1α.ne']
      ring
    linarith

/-- Global convergence of Algorithm 1 (`\cite[Thm. 5.7]{GSAS21}`, Section 6, line 1068): for any
`\alpha \in [0, 1)` and any initial point `X_0 \in \mathrm{iSt}_{A,J}`, every accumulation point
`X^*` of the sequence `{X_j}` generated by Algorithm 1 satisfies the first-order Riemannian
stationarity condition `\mathrm{grad} f(X^*) = 0`. -/
theorem mgradient_eq_zero_of_isAccumulationPoint
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {X_star : IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hacc : MapClusterPt X_star atTop (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α)) :
    manifoldGrad g f X_star = 0 := by
  let X_seq := rgdIterate g R f X₀ γ₀ γ_min γ_max β δ α
  let c_seq := rgdC g R f X₀ γ₀ γ_min γ_max β δ α
  let q_seq := rgdQ g R f X₀ γ₀ γ_min γ_max β δ α
  let γ_seq := rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α
  let τ_seq := rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ α
  have hne : NeBot (𝓝 X_star ⊓ Filter.map X_seq atTop) := by
    simpa [MapClusterPt, ClusterPt] using hacc
  obtain ⟨φ, hφ_mono, hX_lim⟩ := Filter.subseq_tendsto_of_neBot hne
  have hc_anti : Antitone c_seq :=
    rgdC_antitone g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 hα0
  have hfc : ∀ j, f (X_seq j) ≤ c_seq j :=
    apply_rgdIterate_le_rgdC g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 hα0
  have hf_star_le_c : ∀ j, f X_star ≤ c_seq j := fun j ↦ by
    have hf_lim : Tendsto (fun r ↦ f (X_seq (φ r))) atTop (𝓝 (f X_star)) :=
      hf.continuous.continuousAt.tendsto.comp hX_lim
    have hev_le : ∀ᶠ r in atTop, f (X_seq (φ r)) ≤ c_seq j := by
      filter_upwards [eventually_ge_atTop j] with r hr
      exact (hfc (φ r)).trans (hc_anti (hr.trans (hφ_mono.id_le r)))
    exact le_of_tendsto hf_lim hev_le
  have hsum_le : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / q_seq (j + 1)) ≤
        f X₀ - f X_star := fun N ↦ by
    have htele :
        (∑ j ∈ Finset.range N, β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / q_seq (j + 1)) ≤
          ∑ j ∈ Finset.range N, (c_seq j - c_seq (j + 1)) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact armijo_step_le_rgdC_sub g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 hα0 j
    rw [Finset.sum_range_sub' (rgdC g R f X₀ γ₀ γ_min γ_max β δ α) N, rgdC_zero] at htele
    linarith [hf_star_le_c N]
  have hterm_nonneg : ∀ j,
      0 ≤ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / q_seq (j + 1) := fun j ↦ by
    have hτ : 0 ≤ τ_seq j := (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 α j).le
    have hq : 0 ≤ q_seq (j + 1) :=
      le_trans zero_le_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 (j + 1))
    positivity
  have hsumm : Summable
      (fun j ↦ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / q_seq (j + 1)) :=
    summable_of_sum_range_le hterm_nonneg hsum_le
  have hterm_lim : Tendsto
      (fun j ↦ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / q_seq (j + 1))
      atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hprod_lim : Tendsto (fun j ↦ τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2) atTop (𝓝 0) := by
    have h1α : 0 < 1 - α := sub_pos.mpr hα1
    have hc_pos : 0 < β * (1 - α) := mul_pos hβ0 h1α
    refine squeeze_zero
      (fun j ↦ mul_nonneg (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 α j).le (sq_nonneg _))
      (fun j ↦ ?_)
      (by simpa using hterm_lim.div_const (β * (1 - α)))
    have hq_pos : 0 < q_seq (j + 1) :=
      lt_of_lt_of_le zero_lt_one (one_le_rgdQ g R f X₀ γ₀ γ_min γ_max β δ hα0 (j + 1))
    have hq_le : q_seq (j + 1) ≤ (1 - α)⁻¹ :=
      rgdQ_le_inv_one_sub g R f X₀ γ₀ γ_min γ_max β δ hα0 hα1 (j + 1)
    rw [le_div_iff₀ hc_pos, le_div_iff₀ hq_pos]
    have hnonneg : 0 ≤ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 := by
      have hτ : 0 ≤ τ_seq j := (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 α j).le
      positivity
    calc τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 * (β * (1 - α)) * q_seq (j + 1)
        = (β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2) * (q_seq (j + 1) * (1 - α)) := by
          simp only [mul_assoc, mul_left_comm, mul_comm]
      _ ≤ (β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2) * ((1 - α)⁻¹ * (1 - α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_le h1α.le) hnonneg
      _ = β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 := by
          rw [inv_mul_cancel₀ h1α.ne', mul_one]
  by_cases hv_ne : manifoldGrad g f X_star = 0
  · exact hv_ne
  · exfalso
    have hnorm_pos : 0 < ‖manifoldGrad g f X_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hnorm_lim : Tendsto (fun r ↦ ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2)
        atTop (𝓝 (‖manifoldGrad g f X_star‖ ^ 2)) :=
      (continuous_norm_manifoldGrad_sq g hf).continuousAt.tendsto.comp hX_lim
    have hsub_prod_lim : Tendsto (fun r ↦ τ_seq (φ r) * ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2)
        atTop (𝓝 0) :=
      hprod_lim.comp hφ_mono.tendsto_atTop
    have hτ_lim : Tendsto (fun r ↦ τ_seq (φ r)) atTop (𝓝 0) := by
      have hdiv := hsub_prod_lim.div hnorm_lim hnorm_pos.ne'
      rw [zero_div] at hdiv
      refine (tendsto_congr' ?_).mp hdiv
      filter_upwards [hnorm_lim.eventually (lt_mem_nhds hnorm_pos)] with r hr
      exact mul_div_cancel_right₀ _ hr.ne'
    exact hv_ne (manifoldGrad_eq_zero_of_subseq_step_tendsto_zero g hR hf
      (γ_seq := γ_seq) (γ_min := γ_min) hγmin
      (fun j ↦ le_rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ α j)
      hβ1 hδ0 hδ1 hfc hX_lim hτ_lim)

/-- Global convergence of Algorithm 1 specialized to `genCanonRiemannianMetric1` paired with
`quasiGeodesicRetraction`. -/
theorem mgradient_eq_zero_quasiGeodesic_genCanon1
    {ρ : ℝ} (hAdet : IsUnit A.det) (hρ : 0 < ρ)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {X_star : IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hacc : MapClusterPt X_star atTop
      (rgdIterate (genCanonRiemannianMetric1 A J ρ hAdet hρ)
        (quasiGeodesicRetraction (A := A) (J := J)) f X₀ γ₀ γ_min γ_max β δ α)) :
    manifoldGrad (genCanonRiemannianMetric1 A J ρ hAdet hρ) f X_star = 0 :=
  mgradient_eq_zero_of_isAccumulationPoint
    (genCanonRiemannianMetric1 A J ρ hAdet hρ)
    (isManifoldRetraction_quasiGeodesicRetraction A J)
    hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0 hα1 hacc

/-- Global convergence of Algorithm 1 specialized to `genCanonRiemannianMetric2` paired with
`quasiGeodesicRetraction` (the `"gcan-qgeo"` combination tested in Section 6). -/
theorem mgradient_eq_zero_quasiGeodesic_genCanon2
    {ρ : ℝ} (hAdet : IsUnit A.det) (hρ : 0 < ρ)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {X_star : IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hacc : MapClusterPt X_star atTop
      (rgdIterate (genCanonRiemannianMetric2 A J ρ hAdet hρ)
        (quasiGeodesicRetraction (A := A) (J := J)) f X₀ γ₀ γ_min γ_max β δ α)) :
    manifoldGrad (genCanonRiemannianMetric2 A J ρ hAdet hρ) f X_star = 0 :=
  mgradient_eq_zero_of_isAccumulationPoint
    (genCanonRiemannianMetric2 A J ρ hAdet hρ)
    (isManifoldRetraction_quasiGeodesicRetraction A J)
    hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 hα0 hα1 hacc

/-- At the boundary parameter `\alpha = 1`, the weight sequence is `q_j = j + 1`. -/
@[simp] theorem rgdQ_eq_succ_of_alpha_one
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    (R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ γ_min γ_max β δ : ℝ) (j : ℕ) :
    rgdQ g R f X₀ γ₀ γ_min γ_max β δ 1 j = (j : ℝ) + 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [rgdQ_succ, one_mul, ih]
    push_cast
    ring

/-- Harmonic-weighted Armijo summability bound at `\alpha = 1`. -/
theorem sum_armijo_weighted_le_of_alpha_one
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {B : ℝ} (hB : ∀ j, B ≤ rgdC g R f X₀ γ₀ γ_min γ_max β δ 1 j) (N : ℕ) :
    (∑ j ∈ Finset.range N,
        β * rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ 1 j *
          ‖manifoldGrad g f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 1 j)‖ ^ 2 /
          ((j : ℝ) + 2)) ≤ f X₀ - B := by
  have htele :
      (∑ j ∈ Finset.range N,
          β * rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ 1 j *
            ‖manifoldGrad g f (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 1 j)‖ ^ 2 /
            ((j : ℝ) + 2)) ≤
        ∑ j ∈ Finset.range N,
          (rgdC g R f X₀ γ₀ γ_min γ_max β δ 1 j -
            rgdC g R f X₀ γ₀ γ_min γ_max β δ 1 (j + 1)) := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hstep := armijo_step_le_rgdC_sub g hR hf X₀ γ₀ hγmin γ_max hβ0 hβ1 hδ0 hδ1 zero_le_one j
    dsimp only at hstep
    rw [rgdQ_eq_succ_of_alpha_one] at hstep
    convert hstep using 2
    push_cast
    ring
  rw [Finset.sum_range_sub' (rgdC g R f X₀ γ₀ γ_min γ_max β δ 1) N, rgdC_zero] at htele
  linarith [hB N]

/-- Compact-iterate stationarity at the boundary parameter `\alpha = 1`: if the iterates of
Algorithm 1 remain in a compact subset `K` of `\mathrm{iSt}_{A,J}`, then `K` contains an
accumulation point `X^*` satisfying `\mathrm{grad} f(X^*) = 0`. -/
theorem exists_stationary_in_compact_of_alpha_one
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) m
      (Fin (n * k - k * (k + 1) / 2) → ℝ)
      (fun X : IndefiniteStiefel.IndefiniteStiefelManifold A J ↦
        TangentSpace 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) X))
    {R : TangentBundle 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ)
        (IndefiniteStiefel.IndefiniteStiefelManifold A J) →
      IndefiniteStiefel.IndefiniteStiefelManifold A J}
    (hR : IsManifoldRetraction R)
    {f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin (n * k - k * (k + 1) / 2) → ℝ) 𝓘(ℝ) 1 f)
    (X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J)
    (γ₀ : ℝ) {γ_min : ℝ} (hγmin : 0 < γ_min) (γ_max : ℝ)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : Set (IndefiniteStiefel.IndefiniteStiefelManifold A J)}
    (hK : IsCompact K)
    (hmem : ∀ j, rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 1 j ∈ K) :
    ∃ X_star ∈ K,
      MapClusterPt X_star atTop (rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 1) ∧
        manifoldGrad g f X_star = 0 := by
  let X_seq := rgdIterate g R f X₀ γ₀ γ_min γ_max β δ 1
  let c_seq := rgdC g R f X₀ γ₀ γ_min γ_max β δ 1
  let γ_seq := rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ 1
  let τ_seq := rgdStepSize g R f X₀ γ₀ γ_min γ_max β δ 1
  have hK_ne : K.Nonempty := ⟨X_seq 0, hmem 0⟩
  obtain ⟨X_min, hX_min_K, hX_min_le⟩ := hK.exists_isMinOn hK_ne hf.continuous.continuousOn
  have hc_ge : ∀ j, f X_min ≤ c_seq j := fun j ↦
    (hX_min_le (hmem j)).trans
      (apply_rgdIterate_le_rgdC g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 zero_le_one j)
  have hterm_nonneg : ∀ j,
      0 ≤ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / ((j : ℝ) + 2) := fun j ↦ by
    have hτ : 0 ≤ τ_seq j := (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 1 j).le
    positivity
  have hsumm : Summable
      (fun j ↦ β * τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 / ((j : ℝ) + 2)) :=
    summable_of_sum_range_le hterm_nonneg
      (sum_armijo_weighted_le_of_alpha_one g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 hc_ge)
  have hnot_away : ¬ ∃ ε > 0, ∀ j, ε ≤ τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 := by
    rintro ⟨ε, hε, hge⟩
    have hharm_shift : Summable (fun j : ℕ ↦ ((j : ℝ) + 2)⁻¹) := by
      have hcomp : Summable (fun j : ℕ ↦ (β * ε) * ((j : ℝ) + 2)⁻¹) :=
        Summable.of_nonneg_of_le (fun j ↦ by positivity)
          (fun j ↦ by
            rw [← div_eq_mul_inv]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [hge j]) hsumm
      have hmul := hcomp.mul_left (β * ε)⁻¹
      refine hmul.congr fun j ↦ ?_
      rw [← mul_assoc, inv_mul_cancel₀ (mul_pos hβ0 hε).ne', one_mul]
    have hharm2 : Summable (fun j : ℕ ↦ ((j + 2 : ℕ) : ℝ)⁻¹) := by
      refine hharm_shift.congr fun j ↦ ?_
      push_cast
      rfl
    exact Real.not_summable_natCast_inv ((summable_nat_add_iff 2).mp hharm2)
  have hsubseq_zero : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun r ↦ τ_seq (ψ r) * ‖manifoldGrad g f (X_seq (ψ r))‖ ^ 2) atTop (𝓝 0) := by
    have hex_lt : ∀ m : ℕ, ∃ j ≥ m,
        τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2 < ((m : ℝ) + 1)⁻¹ := by
      intro m
      by_contra hall
      push Not at hall
      let S := Finset.range m
      by_cases hm0 : m = 0
      · subst hm0
        refine hnot_away ⟨1, zero_lt_one, fun j ↦ ?_⟩
        simpa using hall j (Nat.zero_le j)
      · have hS_ne : S.Nonempty := Finset.nonempty_range_iff.mpr hm0
        let a : ℕ → ℝ := fun j ↦ τ_seq j * ‖manifoldGrad g f (X_seq j)‖ ^ 2
        by_cases hzero : ∃ j ∈ S, a j = 0
        · obtain ⟨j₀, _, hj₀⟩ := hzero
          have hτpos : 0 < τ_seq j₀ := rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 1 j₀
          have hnorm0 : ‖manifoldGrad g f (X_seq j₀)‖ ^ 2 = 0 :=
            (mul_eq_zero.mp hj₀).resolve_left hτpos.ne'
          have hv0 : manifoldGrad g f (X_seq j₀) = 0 :=
            norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
          have hconst : ∀ d : ℕ, X_seq (j₀ + d) = X_seq j₀ := by
            intro d
            induction d with
            | zero => rfl
            | succ d ih =>
              dsimp only [X_seq]
              rw [← Nat.add_assoc, rgdIterate_succ]
              change R ⟨X_seq (j₀ + d),
                τ_seq (j₀ + d) • (-manifoldGradOnBase g f (X_seq (j₀ + d)))⟩ = X_seq j₀
              rw [ih, (manifoldGradOnBase_eq_zero_iff g f (X_seq j₀)).mpr hv0,
                neg_zero, smul_zero, hR.zero]
          have : a (j₀ + m) = 0 := by
            dsimp only [a]
            rw [hconst m, hv0, norm_zero, zero_pow two_ne_zero, mul_zero]
          have hge := hall (j₀ + m) (Nat.le_add_left m j₀)
          have hinv_pos : 0 < ((m : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
          linarith
        · push Not at hzero
          have ha_pos : ∀ j ∈ S, 0 < a j := fun j hj ↦
            lt_of_le_of_ne
              (mul_nonneg (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 1 j).le (sq_nonneg _))
              (hzero j hj).symm
          obtain ⟨j_min, hj_min_S, hj_min_le⟩ := S.exists_min_image a hS_ne
          let ε := min (a j_min) (((m : ℝ) + 1)⁻¹)
          have hε_pos : 0 < ε := lt_min (ha_pos j_min hj_min_S) (inv_pos.mpr (by positivity))
          refine hnot_away ⟨ε, hε_pos, fun j ↦ ?_⟩
          by_cases hj : j < m
          · exact (min_le_left _ _).trans (hj_min_le j (Finset.mem_range.mpr hj))
          · exact (min_le_right _ _).trans (hall j (not_lt.mp hj))
    let step : ℕ → ℕ := fun m ↦ (hex_lt m).choose
    let ψ : ℕ → ℕ := fun r ↦ Nat.rec (step 0) (fun k prev ↦ step (max (prev + 1) (k + 1))) r
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦ by
      have hge : max (ψ r + 1) (r + 1) ≤ (hex_lt (max (ψ r + 1) (r + 1))).choose :=
        (hex_lt (max (ψ r + 1) (r + 1))).choose_spec.1
      change ψ r < (hex_lt (max (ψ r + 1) (r + 1))).choose
      omega
    have hψ_ub : ∀ r, τ_seq (ψ (r + 1)) * ‖manifoldGrad g f (X_seq (ψ (r + 1)))‖ ^ 2 ≤
        ((r : ℝ) + 2)⁻¹ := fun r ↦ by
      change τ_seq (step (max (ψ r + 1) (r + 1))) *
          ‖manifoldGrad g f (X_seq (step (max (ψ r + 1) (r + 1))))‖ ^ 2 ≤ ((r : ℝ) + 2)⁻¹
      have hlt := (hex_lt (max (ψ r + 1) (r + 1))).choose_spec.2
      refine hlt.le.trans (inv_anti₀ (by positivity) ?_)
      have hle_nat : r + 1 ≤ max (ψ r + 1) (r + 1) := le_max_right _ _
      exact_mod_cast Nat.add_le_add_right hle_nat 1
    refine ⟨fun r ↦ ψ (r + 1), fun a b hab ↦ hψ_mono (Nat.add_lt_add_right hab 1), ?_⟩
    refine squeeze_zero
      (fun r ↦ mul_nonneg (rgdStepSize_pos g R f X₀ γ₀ hγmin γ_max β hδ0 1 _).le (sq_nonneg _))
      hψ_ub ?_
    have htend : Tendsto (fun r : ℕ ↦ ((r + 2 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 2)
    refine htend.congr fun r ↦ ?_
    push_cast
    rfl
  obtain ⟨ψ, hψ_mono, hψ_lim⟩ := hsubseq_zero
  obtain ⟨X_star, hX_star_K, χ, hχ_mono, hX_lim⟩ :=
    hK.tendsto_subseq fun r ↦ hmem (ψ r)
  let φ := ψ ∘ χ
  have hφ_mono : StrictMono φ := hψ_mono.comp hχ_mono
  have hacc : MapClusterPt X_star atTop X_seq := by
    have hsub : MapClusterPt X_star atTop (X_seq ∘ φ) := hX_lim.mapClusterPt
    rw [mapClusterPt_comp] at hsub
    exact hsub.mono (Filter.map_mono hφ_mono.tendsto_atTop)
  refine ⟨X_star, hX_star_K, hacc, ?_⟩
  by_cases hv_ne : manifoldGrad g f X_star = 0
  · exact hv_ne
  · exfalso
    have hnorm_pos : 0 < ‖manifoldGrad g f X_star‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hnorm_lim : Tendsto (fun r ↦ ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2)
        atTop (𝓝 (‖manifoldGrad g f X_star‖ ^ 2)) :=
      (continuous_norm_manifoldGrad_sq g hf).continuousAt.tendsto.comp hX_lim
    have hprod_lim : Tendsto (fun r ↦ τ_seq (φ r) * ‖manifoldGrad g f (X_seq (φ r))‖ ^ 2)
        atTop (𝓝 0) :=
      hψ_lim.comp hχ_mono.tendsto_atTop
    have hτ_lim : Tendsto (fun r ↦ τ_seq (φ r)) atTop (𝓝 0) := by
      have hdiv := hprod_lim.div hnorm_lim hnorm_pos.ne'
      rw [zero_div] at hdiv
      refine (tendsto_congr' ?_).mp hdiv
      filter_upwards [hnorm_lim.eventually (lt_mem_nhds hnorm_pos)] with r hr
      exact mul_div_cancel_right₀ _ hr.ne'
    have hfc : ∀ j, f (X_seq j) ≤ c_seq j :=
      apply_rgdIterate_le_rgdC g hR hf X₀ γ₀ hγmin γ_max hβ0.le hβ1 hδ0 hδ1 zero_le_one
    exact hv_ne (manifoldGrad_eq_zero_of_subseq_step_tendsto_zero g hR hf
      (γ_seq := γ_seq) (γ_min := γ_min) hγmin
      (fun j ↦ le_rgdTrialStep g R f X₀ γ₀ γ_min γ_max β δ 1 j)
      hβ1 hδ0 hδ1 hfc hX_lim hτ_lim)

end Convergence

/-! ### 2. Dense-`A` Gradient Comparison and Model 1: Trace Minimization (`\eqref{eq:trace_fun}`) -/

section TraceModels

private def traceInnerCLMGen {ι κ : Type*} [Fintype ι] [Fintype κ] (C : Matrix ι κ ℝ) :
    Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ (Cᵀ * Z).trace
      map_add' := fun Z₁ Z₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c Z ↦ by simp [Matrix.mul_smul, Matrix.trace_smul] }

private lemma gradient_eq_of_hasFDerivAt {ι κ : Type*} [Fintype ι] [Fintype κ]
    {f : Matrix ι κ ℝ → ℝ} {X G : Matrix ι κ ℝ}
    (hf : HasFDerivAt f (traceInnerCLMGen G) X) : gradient f X = G := by
  refine ext_inner_right ℝ fun Z ↦ ?_
  let instN : NormedAddCommGroup (Matrix ι κ ℝ) := Matrix.frobeniusNormedAddCommGroup
  let instI : InnerProductSpace ℝ (Matrix ι κ ℝ) := Matrix.frobeniusInnerProductSpace
  have hmod : instI.toNormedSpace.toModule = Matrix.module :=
    Module.ext (funext fun r ↦ funext fun M ↦
      @ext_inner_right ℝ (Matrix ι κ ℝ) _ _ instI _ _ fun B ↦ by
        have h0 := @inner_smul_left ℝ _ _ instN.toSeminormedAddCommGroup instI M B r
        rw [starRingEnd_apply, star_trivial] at h0
        refine h0.trans ?_
        change r * ⟪M, B⟫_ℝ = ⟪r • M, B⟫_ℝ
        rw [Matrix.frobenius_inner_smul_left]
        simp)
  have h1 : (@fderiv ℝ _ _ instN.toAddCommGroup Matrix.module
      instN.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f X) Z =
      ⟪gradient f X, Z⟫_ℝ := by
    rw [← hmod]
    exact (inner_gradient_left (𝕜 := ℝ) (F := Matrix ι κ ℝ)
      (f := f) (x := X) (y := Z)).symm
  have h2 : (@fderiv ℝ _ _ instN.toAddCommGroup Matrix.module
      instN.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ℝ _ _ _ f X) Z =
      traceInnerCLMGen G Z :=
    congrArg (fun D ↦ D Z) hf.fderiv
  rw [← h1, h2]
  simpa [traceInnerCLMGen, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.frobenius_inner_eq_trace_conjTranspose_mul G Z).symm

private def traceBilinearCLMGen {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι ι ℝ) :
    Matrix ι κ ℝ →L[ℝ] Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦
        LinearMap.toContinuousLinearMap
          { toFun := fun Y ↦ (Xᵀ * M * Y).trace
            map_add' := fun Y₁ Y₂ ↦ by
              rw [Matrix.mul_add, Matrix.trace_add]
            map_smul' := fun c Y ↦ by
              simp [Matrix.mul_smul, Matrix.trace_smul] }
      map_add' := fun X₁ X₂ ↦ ContinuousLinearMap.ext fun Y ↦ by
        simp [Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun c X ↦ ContinuousLinearMap.ext fun Y ↦ by
        simp [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul] }

private lemma hasFDerivAt_trace_quadratic_gen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) (X : Matrix ι κ ℝ) :
    HasFDerivAt (fun Y : Matrix ι κ ℝ ↦ (Yᵀ * M * Y).trace)
      (traceInnerCLMGen ((M + Mᵀ) * X)) X := by
  have hpair : HasFDerivAt (fun Y : Matrix ι κ ℝ ↦ (Y, Y))
      ((ContinuousLinearMap.id ℝ (Matrix ι κ ℝ)).prod
        (ContinuousLinearMap.id ℝ (Matrix ι κ ℝ))) X :=
    (hasFDerivAt_id (𝕜 := ℝ) (E := Matrix ι κ ℝ) X).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (E := Matrix ι κ ℝ) X)
  have hbil : HasFDerivAt
      (fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ traceBilinearCLMGen M p.1 p.2)
      ((traceBilinearCLMGen M).isBoundedBilinearMap.deriv (X, X)) (X, X) :=
    (traceBilinearCLMGen M).isBoundedBilinearMap.hasFDerivAt (X, X)
  have hcomp := HasFDerivAt.comp (𝕜 := ℝ)
    (g := fun p : Matrix ι κ ℝ × Matrix ι κ ℝ ↦ traceBilinearCLMGen M p.1 p.2)
    (f := fun Y : Matrix ι κ ℝ ↦ (Y, Y)) X hbil hpair
  refine hcomp.congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
  change (Xᵀ * M * Z).trace + (Zᵀ * M * X).trace = (((M + Mᵀ) * X)ᵀ * Z).trace
  have htr : (Zᵀ * M * X).trace = (Xᵀ * Mᵀ * Z).trace := by
    rw [← Matrix.trace_transpose]
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr, ← Matrix.trace_add]
  simp [Matrix.transpose_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_assoc,
    add_comm]

private def entryProjCLMGen {ι κ : Type*} [Fintype ι] [Fintype κ] (i : ι) (j : κ) :
    Matrix ι κ ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ Y i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma contDiff_trace_quadratic_gen {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι ι ℝ) :
    ContDiff ℝ ∞ (fun Y : Matrix ι κ ℝ ↦ (Yᵀ * M * Y).trace) := by
  have hexp : (fun Y : Matrix ι κ ℝ ↦ (Yᵀ * M * Y).trace) =
      fun Y ↦ ∑ j : κ, ∑ r : ι, ∑ s : ι, Y r j * M r s * Y s j := by
    ext Y
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp]
  refine ContDiff.sum fun j _ ↦ ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦ ?_
  exact (((entryProjCLMGen r j).contDiff).mul contDiff_const).mul (entryProjCLMGen s j).contDiff

/-- Half-trace quadratic cost `f(X) = \frac{1}{2} \mathrm{tr}(X^\top M X)` used in the dense-`A`
gradient timing comparison (Section 6, lines 1050–1052). -/
def halfTraceCost {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Xᵀ * M * X).trace

theorem halfTraceCost_def {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    halfTraceCost M X = (1 / 2 : ℝ) * (Xᵀ * M * X).trace := rfl

/-- Smoothness (`C^\infty`) of `halfTraceCost M`. -/
theorem contDiff_halfTraceCost {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (halfTraceCost (k := k) M) :=
  (contDiff_const (c := (1 / 2 : ℝ))).mul (contDiff_trace_quadratic_gen M)

/-- Euclidean gradient `\nabla f(X) = M X` of `f(X) = \frac{1}{2}\mathrm{tr}(X^\top M X)` for
symmetric `M` (Section 6, line 1052). -/
theorem gradient_halfTraceCost {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) : gradient (halfTraceCost M) X = M * X := by
  refine gradient_eq_of_hasFDerivAt ?_
  have hd := (hasFDerivAt_trace_quadratic_gen M X).const_mul (1 / 2 : ℝ)
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
  simp only [smul_apply, smul_eq_mul, traceInnerCLMGen,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [hM.eq, Matrix.add_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  ring

/-- Trace minimization cost function `f(X) = \mathrm{tr}(X^\top M X)` (`\eqref{eq:trace_fun}`,
Section 6, line 1121). -/
def traceCost {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) : ℝ :=
  (Xᵀ * M * X).trace

theorem traceCost_def {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin k) ℝ) :
    traceCost M X = (Xᵀ * M * X).trace := rfl

/-- Smoothness (`C^\infty`) of `traceCost M`. -/
theorem contDiff_traceCost {n k : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ∞ (traceCost (k := k) M) :=
  contDiff_trace_quadratic_gen M

/-- Euclidean gradient `\nabla f(X) = 2 M X` of `f(X) = \mathrm{tr}(X^\top M X)` for symmetric
`M`. -/
theorem gradient_traceCost {n k : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm)
    (X : Matrix (Fin n) (Fin k) ℝ) : gradient (traceCost M) X = (2 : ℝ) • (M * X) := by
  refine gradient_eq_of_hasFDerivAt ?_
  have hd := hasFDerivAt_trace_quadratic_gen M X
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
  simp only [traceInnerCLMGen, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [hM.eq, Matrix.add_mul, Matrix.transpose_add, Matrix.add_mul, Matrix.trace_add]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Any factorized matrix `M = V V^\top` with `V \in \mathbb{R}^{n \times r}` and `r < n` has
`\mathrm{rank}(M) < n`, explaining the Hessian degeneracy noted in Section 6 (line 1138). -/
theorem rank_mul_transpose_lt {n r : ℕ} (hr : r < n) (V : Matrix (Fin n) (Fin r) ℝ) :
    (V * Vᵀ).rank < n :=
  lt_of_le_of_lt (Matrix.rank_mul_le_left V Vᵀ)
    (lt_of_le_of_lt (Matrix.rank_le_width V) (by simpa using hr))

/-- Indefinite weight matrix `A = \mathrm{diag}(1, \dots, p, -1, \dots, -m)` of Model 1
(Section 6, line 1123). -/
def model1A (p m : ℕ) : Matrix (Fin (p + m)) (Fin (p + m)) ℝ :=
  Matrix.diagonal (Sum.elim (fun i : Fin p ↦ (i.1 : ℝ) + 1)
    (fun j : Fin m ↦ -((j.1 : ℝ) + 1)) ∘ finSumFinEquiv.symm)

/-- Signature matrix `J = \mathrm{diag}(I_{k_p}, -I_{k_m})` of Model 1 (Section 6, line 1123). -/
def model1J (kp km : ℕ) : Matrix (Fin (kp + km)) (Fin (kp + km)) ℝ :=
  Matrix.diagonal (Sum.elim (fun _ : Fin kp ↦ (1 : ℝ))
    (fun _ : Fin km ↦ (-1 : ℝ)) ∘ finSumFinEquiv.symm)

/-- Block-diagonal entries of the Model 1 initial point `X_0`. -/
def model1InitEntry {p m kp km : ℕ}
    (a : Fin p ⊕ Fin m) (b : Fin kp ⊕ Fin km) : ℝ :=
  match a, b with
  | Sum.inl i, Sum.inl c => if i.1 = c.1 then 1 / Real.sqrt ((c.1 : ℝ) + 1) else 0
  | Sum.inr j, Sum.inr d => if j.1 = d.1 then 1 / Real.sqrt ((d.1 : ℝ) + 1) else 0
  | _, _ => 0

/-- Initial guess `X_0 \in \mathbb{R}^{(p+m) \times (k_p+k_m)}` for Model 1 with diagonal entries
`1/\sqrt{1}, \dots, 1/\sqrt{k_p}` in the positive block and `1/\sqrt{1}, \dots, 1/\sqrt{k_m}`
in the negative block (Section 6, lines 1124–1125). -/
def model1Init (p m kp km : ℕ) :
    Matrix (Fin (p + m)) (Fin (kp + km)) ℝ :=
  Matrix.of fun row col ↦
    model1InitEntry (finSumFinEquiv.symm row) (finSumFinEquiv.symm col)

theorem isSymm_model1A (p m : ℕ) : (model1A p m).IsSymm :=
  Matrix.isSymm_diagonal _

theorem isUnit_det_model1A (p m : ℕ) : IsUnit (model1A p m).det := by
  rw [model1A, Matrix.det_diagonal]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_)
  rcases h : finSumFinEquiv.symm idx with i | j <;> simp only [Function.comp_apply, h,
    Sum.elim_inl, Sum.elim_inr]
  · positivity
  · have : (0 : ℝ) < (j.1 : ℝ) + 1 := by positivity
    linarith

theorem isSymm_model1J (kp km : ℕ) : (model1J kp km).IsSymm :=
  Matrix.isSymm_diagonal _

theorem mul_self_model1J (kp km : ℕ) : model1J kp km * model1J kp km = 1 := by
  rw [model1J, Matrix.diagonal_mul_diagonal]
  ext idx idx'
  by_cases h : idx = idx'
  · subst h
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rcases hs : finSumFinEquiv.symm idx with a | b <;> simp [hs]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Feasibility `X_0 \in \mathrm{iSt}_{A, J}(k_p + k_m, p + m)` of the Model 1 initial point for
all `k_p \le p` and `k_m \le m` (Section 6, lines 1124–1125). -/
theorem isIndefiniteStiefel_model1Init (p m kp km : ℕ) (hkp : kp ≤ p) (hkm : km ≤ m) :
    IndefiniteStiefel.IsIndefiniteStiefel (model1A p m) (model1J kp km)
      (model1Init p m kp km) := by
  rw [IndefiniteStiefel.isIndefiniteStiefel_iff]
  ext col₁ col₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, model1A, model1J,
    model1Init, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Function.comp_apply]
  have hsum :
      (∑ idx : Fin (p + m),
        model1InitEntry (finSumFinEquiv.symm idx) (finSumFinEquiv.symm col₁) *
          (Sum.elim (fun i : Fin p ↦ (i.1 : ℝ) + 1)
            (fun j : Fin m ↦ -((j.1 : ℝ) + 1)) (finSumFinEquiv.symm idx)) *
          model1InitEntry (finSumFinEquiv.symm idx) (finSumFinEquiv.symm col₂)) =
      ∑ s : Fin p ⊕ Fin m,
        model1InitEntry s (finSumFinEquiv.symm col₁) *
          (Sum.elim (fun i : Fin p ↦ (i.1 : ℝ) + 1)
            (fun j : Fin m ↦ -((j.1 : ℝ) + 1)) s) *
          model1InitEntry s (finSumFinEquiv.symm col₂) :=
    Equiv.sum_comp finSumFinEquiv.symm
      (fun s : Fin p ⊕ Fin m ↦
        model1InitEntry s (finSumFinEquiv.symm col₁) *
          (Sum.elim (fun i : Fin p ↦ (i.1 : ℝ) + 1)
            (fun j : Fin m ↦ -((j.1 : ℝ) + 1)) s) *
          model1InitEntry s (finSumFinEquiv.symm col₂))
  rw [hsum, Fintype.sum_sum_type]
  rcases hc₁ : finSumFinEquiv.symm col₁ with a₁ | b₁ <;>
    rcases hc₂ : finSumFinEquiv.symm col₂ with a₂ | b₂
  · simp only [model1InitEntry, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
    let i₁ : Fin p := ⟨a₁.1, lt_of_lt_of_le a₁.isLt hkp⟩
    rw [Finset.sum_eq_single i₁]
    · by_cases ha : a₁ = a₂
      · subst ha
        have hcol : col₁ = col₂ := finSumFinEquiv.symm.injective (hc₁.trans hc₂.symm)
        have hpos : (0 : ℝ) < (a₁.1 : ℝ) + 1 := by positivity
        simp only [i₁, ↓reduceIte, hcol]
        field_simp [hpos.ne']
        rw [Real.sq_sqrt hpos.le]
      · have hne_val : a₁.1 ≠ a₂.1 := fun hv ↦ ha (Fin.ext hv)
        have hcol : col₁ ≠ col₂ := fun h ↦ ha (Sum.inl.inj (hc₁.symm.trans (h ▸ hc₂)))
        simp [i₁, hne_val, hcol]
    · intro i _ hi
      have hne : i.1 ≠ a₁.1 := fun hv ↦ hi (Fin.ext hv)
      simp [hne]
    · intro hi; exact absurd (Finset.mem_univ i₁) hi
  · have hcol : col₁ ≠ col₂ := fun h ↦ by rw [h, hc₂] at hc₁; cases hc₁
    simp [model1InitEntry, hcol]
  · have hcol : col₁ ≠ col₂ := fun h ↦ by rw [h, hc₂] at hc₁; cases hc₁
    simp [model1InitEntry, hcol]
  · simp only [model1InitEntry, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    let j₁ : Fin m := ⟨b₁.1, lt_of_lt_of_le b₁.isLt hkm⟩
    rw [Finset.sum_eq_single j₁]
    · by_cases hb : b₁ = b₂
      · subst hb
        have hcol : col₁ = col₂ := finSumFinEquiv.symm.injective (hc₁.trans hc₂.symm)
        have hpos : (0 : ℝ) < (b₁.1 : ℝ) + 1 := by positivity
        simp only [j₁, ↓reduceIte, hcol]
        field_simp [hpos.ne']
        rw [Real.sq_sqrt hpos.le]
      · have hne_val : b₁.1 ≠ b₂.1 := fun hv ↦ hb (Fin.ext hv)
        have hcol : col₁ ≠ col₂ := fun h ↦ hb (Sum.inr.inj (hc₁.symm.trans (h ▸ hc₂)))
        simp [j₁, hne_val, hcol]
    · intro j _ hj
      have hne : j.1 ≠ b₁.1 := fun hv ↦ hj (Fin.ext hv)
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j₁) hj

/-- Exact Model 1 problem instance `(p, m, k_p, k_m) = (750, 250, 400, 100)` (`n = 1000`,
`k = 500`, Section 6, lines 1123–1125): `A` is symmetric nonsingular, `J` is symmetric
involutory, and `X_0 \in \mathrm{iSt}_{A, J}(500, 1000)`. -/
theorem model1_750_250_400_100_feasible :
    (model1A 750 250).IsSymm ∧ IsUnit (model1A 750 250).det ∧
      (model1J 400 100).IsSymm ∧ model1J 400 100 * model1J 400 100 = 1 ∧
      model1Init 750 250 400 100 ∈
        IndefiniteStiefel.indefiniteStiefelSet (model1A 750 250) (model1J 400 100) :=
  ⟨isSymm_model1A 750 250, isUnit_det_model1A 750 250,
    isSymm_model1J 400 100, mul_self_model1J 400 100,
    isIndefiniteStiefel_model1Init 750 250 400 100 (by omega) (by omega)⟩

end TraceModels

/-! ### 3. Model 2: Procrustes Minimization on the `J`-Orthogonal Group
(`\eqref{eq:procrustes_fun}`) -/

section ProcrustesModels

/-- Procrustes cost function `f(X) = \|G X - B\|_F^2` (`\eqref{eq:procrustes_fun}`, Section 6,
line 1129). -/
def procrustesCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G B : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) : ℝ :=
  ‖G * X - B‖ ^ 2

theorem procrustesCost_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G B : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) :
    procrustesCost G B X = ‖G * X - B‖ ^ 2 := rfl

/-- Trace expansion `\|G X - B\|_F^2 = \mathrm{tr}((G X - B)^\top (G X - B))`. -/
theorem procrustesCost_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G B : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) :
    procrustesCost G B X = ((G * X - B)ᵀ * (G * X - B)).trace := by
  classical
  rw [procrustesCost_def, sq, ← real_inner_self_eq_norm_mul_norm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Smoothness (`C^\infty`) of `procrustesCost G B`. -/
theorem contDiff_procrustesCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G B : Matrix ι κ ℝ) :
    ContDiff ℝ ∞ (procrustesCost G B) := by
  let leftMul : Matrix κ κ ℝ →L[ℝ] Matrix ι κ ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X : Matrix κ κ ℝ ↦ G * X
        map_add' := fun X₁ X₂ ↦ Matrix.mul_add G X₁ X₂
        map_smul' := fun c X ↦ Matrix.mul_smul G c X }
  have haff : ContDiff ℝ ∞ fun X : Matrix κ κ ℝ ↦ G * X - B :=
    leftMul.contDiff.sub contDiff_const
  have hsq : procrustesCost G B =
      fun X : Matrix κ κ ℝ ↦ ∑ i : ι, ∑ j : κ, ((G * X - B) i j) ^ 2 := by
    ext X
    rw [procrustesCost_def, sq, ← real_inner_self_eq_norm_mul_norm,
      Matrix.frobenius_inner_def]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, sq]
  rw [hsq]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
  exact (((entryProjCLMGen i j).contDiff.comp haff).pow 2)

/-- Euclidean gradient `\nabla f(X) = 2 G^\top (G X - B)` of `f(X) = \|G X - B\|_F^2`. -/
theorem gradient_procrustesCost {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G B : Matrix ι κ ℝ) (X : Matrix κ κ ℝ) :
    gradient (procrustesCost G B) X = (2 : ℝ) • (Gᵀ * (G * X - B)) := by
  classical
  refine gradient_eq_of_hasFDerivAt ?_
  have hexp : procrustesCost G B = fun Y : Matrix κ κ ℝ ↦
      (Yᵀ * (Gᵀ * G) * Y).trace - (2 : ℝ) * ((Gᵀ * B)ᵀ * Y).trace + (Bᵀ * B).trace := by
    ext Y
    calc procrustesCost G B Y
        = ((G * Y - B)ᵀ * (G * Y - B)).trace := procrustesCost_eq_trace G B Y
      _ = ((G * Y)ᵀ * (G * Y) - (G * Y)ᵀ * B - (Bᵀ * (G * Y) - Bᵀ * B)).trace := by
          rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
      _ = ((G * Y)ᵀ * (G * Y)).trace - ((G * Y)ᵀ * B).trace -
            ((Bᵀ * (G * Y)).trace - (Bᵀ * B).trace) := by
          rw [Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]
      _ = (Yᵀ * (Gᵀ * G) * Y).trace - (2 : ℝ) * ((Gᵀ * B)ᵀ * Y).trace + (Bᵀ * B).trace := by
          have h1 : ((G * Y)ᵀ * (G * Y)).trace = (Yᵀ * (Gᵀ * G) * Y).trace := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          have h2 : ((G * Y)ᵀ * B).trace = ((Gᵀ * B)ᵀ * Y).trace := by
            rw [← Matrix.trace_transpose]
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          have h3 : (Bᵀ * (G * Y)).trace = ((Gᵀ * B)ᵀ * Y).trace := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
          rw [h1, h2, h3]
          ring
  have hquad := hasFDerivAt_trace_quadratic_gen (Gᵀ * G) X
  have hlin : HasFDerivAt (fun Y : Matrix κ κ ℝ ↦ ((Gᵀ * B)ᵀ * Y).trace)
      (traceInnerCLMGen (Gᵀ * B)) X :=
    (traceInnerCLMGen (Gᵀ * B)).hasFDerivAt
  have htot := (hquad.sub (hlin.const_mul (2 : ℝ))).add (hasFDerivAt_const (Bᵀ * B).trace X)
  rw [hexp]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul,
    traceInnerCLMGen, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hsym : (Gᵀ * G + (Gᵀ * G)ᵀ) * X = (2 : ℝ) • (Gᵀ * (G * X)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, ← two_smul ℝ (Gᵀ * G),
      smul_mul_assoc, Matrix.mul_assoc]
  rw [hsym, Matrix.mul_sub, smul_sub, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
  simp only [Matrix.transpose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The identity matrix `I` belongs to `\mathrm{iSt}_{J, J}` for every square matrix `J`
(Section 6, line 1132). -/
theorem isIndefiniteStiefel_one_self {κ : Type*} [Fintype κ] [DecidableEq κ]
    (J : Matrix κ κ ℝ) :
    IndefiniteStiefel.IsIndefiniteStiefel J J 1 := by
  rw [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Any block-orthogonal matrix `\mathrm{diag}(U, V)` with `U^\top U = I_p` and `V^\top V = I_m`
lies in the `J`-orthogonal group `\mathrm{iSt}_{J, J}(p + m, p + m)` for
`J = \mathrm{diag}(I_p, -I_m)` (Section 6, line 1131). -/
theorem isIndefiniteStiefel_fromBlocks_orthogonal {p m : ℕ}
    {U : Matrix (Fin p) (Fin p) ℝ} {V : Matrix (Fin m) (Fin m) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    IndefiniteStiefel.IsIndefiniteStiefel
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin m) (Fin m) ℝ))
      (Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin m) (Fin m) ℝ))
      (Matrix.fromBlocks U 0 0 V) := by
  rw [IndefiniteStiefel.isIndefiniteStiefel_iff, Matrix.fromBlocks_transpose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hU, hV]

/-- At the target `B = G X_*`, `procrustesCost G B X_* = 0`. -/
theorem procrustesCost_target_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℝ) (X_star : Matrix κ κ ℝ) :
    procrustesCost G (G * X_star) X_star = 0 := by
  simp [procrustesCost_def]

/-- `X_*` is a global minimizer of `procrustesCost G (G * X_*)`. -/
theorem procrustesCost_target_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : Matrix ι κ ℝ) (X_star X : Matrix κ κ ℝ) :
    procrustesCost G (G * X_star) X_star ≤ procrustesCost G (G * X_star) X := by
  rw [procrustesCost_target_eq_zero, procrustesCost_def]
  exact sq_nonneg _

/-- Exact Model 2 problem instance `(p, m) = (375, 125)` (`n = 500`, Section 6, lines 1131–1133):
both `I_{500}` and `\mathrm{diag}(U, V)` are `J`-orthogonal and `\mathrm{diag}(U, V)` attains
the global minimum `0`. -/
theorem model2_375_125_feasible_and_optimal
    (G : Matrix (Fin 480) (Fin 375 ⊕ Fin 125) ℝ)
    {U : Matrix (Fin 375) (Fin 375) ℝ} {V : Matrix (Fin 125) (Fin 125) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    let J := Matrix.fromBlocks (1 : Matrix (Fin 375) (Fin 375) ℝ) 0 0
      (-1 : Matrix (Fin 125) (Fin 125) ℝ)
    let X_star := Matrix.fromBlocks U 0 0 V
    IndefiniteStiefel.IsIndefiniteStiefel J J 1 ∧
      IndefiniteStiefel.IsIndefiniteStiefel J J X_star ∧
      procrustesCost G (G * X_star) X_star = 0 ∧
      ∀ X, procrustesCost G (G * X_star) X_star ≤ procrustesCost G (G * X_star) X := by
  dsimp only
  exact ⟨isIndefiniteStiefel_one_self _,
    isIndefiniteStiefel_fromBlocks_orthogonal hU hV,
    procrustesCost_target_eq_zero G _,
    procrustesCost_target_le G _⟩

end ProcrustesModels

/-! ### 4. Joint Non-Degenerate Optimization Witness -/

section Witness

/-- Joint non-degenerate witness on
`\mathrm{iSt}_{\mathrm{diag}(1,-1,1), \mathrm{diag}(1,-1)}(2, 3)` instantiating Algorithm 1 with
Choice 2 generalized canonical metric (`\rho = 2`), the quasi-geodesic retraction
`quasiGeodesicRetraction`, a non-constant trace cost function, and the Section 6 algorithmic
parameters `(\gamma_0, \gamma_{\min}, \gamma_{\max}, \beta, \delta, \alpha) =
(10^{-3}, 10^{-15}, 10^5, 10^{-4}, 1/2, 0.85)`: every iterate stays in
`\mathrm{iSt}_{A, J}(2, 3)` and every accumulation point satisfies `\mathrm{grad} f(X^*) = 0`. -/
theorem witness_rgd_genCanon2_quasiGeodesic_fin3_fin2 :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]
    let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
    let _ : Fact A.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact J.IsSymm := ⟨Matrix.isSymm_diagonal _⟩
    let _ : Fact (J * J = 1) := ⟨minkowski32_J_sq⟩
    have hAdet : IsUnit A.det := by
      dsimp only [A]
      rw [Matrix.det_diagonal, Fin.prod_univ_three]
      norm_num
    let X₀ : IndefiniteStiefel.IndefiniteStiefelManifold A J :=
      ⟨Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0, minkowski32_X0_mem⟩
    let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 3, 5]
    let f : IndefiniteStiefel.IndefiniteStiefelManifold A J → ℝ :=
      fun X ↦ traceCost M X.1
    let g₂ := genCanonRiemannianMetric2 A J 2 hAdet two_pos
    let R := quasiGeodesicRetraction (A := A) (J := J)
    let seq := rgdIterate g₂ R f X₀ (1e-3) (1e-15) (1e5) (1e-4) (1 / 2) 0.85
    IsManifoldRetraction R ∧
      (∀ j, (seq j).1 ∈ IndefiniteStiefel.indefiniteStiefelSet A J) ∧
      (∀ X_star, MapClusterPt X_star atTop seq → manifoldGrad g₂ f X_star = 0) := by
  intro A J _ _ _ hAdet X₀ M f g₂ R seq
  have hR : IsManifoldRetraction R := isManifoldRetraction_quasiGeodesicRetraction A J
  have hf_emb := (IndefiniteStiefel.isSmoothEmbedding_coe_indefiniteStiefelManifold
    (n := 3) (k := 2) (Fact.out : A.IsSymm) (Fact.out : J.IsSymm) (Fact.out : J * J = 1)).contMDiff
  have htr_md : ContMDiff 𝓘(ℝ, Matrix (Fin 3) (Fin 2) ℝ) 𝓘(ℝ) ∞ (traceCost (k := 2) M) :=
    (contDiff_traceCost (k := 2) M).contMDiff
  have hf : ContMDiff 𝓘(ℝ, Fin (3 * 2 - 2 * (2 + 1) / 2) → ℝ) 𝓘(ℝ) 1 f :=
    (htr_md.comp hf_emb).of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨hR, fun j ↦ (seq j).2, fun X_star hacc ↦ ?_⟩
  exact mgradient_eq_zero_quasiGeodesic_genCanon2 hAdet two_pos hf X₀
    (1e-3) (by norm_num) (1e5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hacc

end Witness

end Papers.arxiv_2509_16113

end
