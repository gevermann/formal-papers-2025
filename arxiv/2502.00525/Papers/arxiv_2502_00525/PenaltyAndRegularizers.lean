module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Rivera, Pedro Pérez-Aros,
   Emilio Vilches, "A Projected Variable Smoothing for Weakly Convex Optimization and Supremum
   Functions", arXiv:2502.00525, https://arxiv.org/abs/2502.00525. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.SparseSphere.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2502_00525.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Penalty Method, Squared-Distance Penalties, and Weakly Convex Regularizers

Formalizes Appendix A.1, the squared-distance penalty calculus used in Sections 6.1 and 6.3, and
the constrained LASSO and weakly convex regularizer examples from Section 6.2 of López-Rivera,
Pérez-Aros, and Vilches (`arXiv:2502.00525`), using standard Lean axioms:

- **Penalty method (Appendix A.1)**: `penaltyObj`, existence of constrained minimizers
  `exists_isMinOn_constProb`, monotonicity `penalty_monotone` (Lemma A.1), upper/lower bounds
  `penalty_le_opt` (Lemma A.2), and cluster-point optimality `penalty_clusterPt_isMinOn` and
  `penalty_subseq_isMinOn` (Theorem A.1).
- **Squared-distance penalty (Sections 6.1 and 6.3)**: `distSqPenalty`, nonnegativity, zero-set
  characterization, continuity, gradient formula `hasGradientAt_distSqPenalty`, and Lipschitz
  smoothness `hasLipschitzGrad_distSqPenalty`.
- **Constrained LASSO and weakly convex regularizers (Section 6.2)**: least-squares smoothness
  `hasLipschitzGrad_lassoSmoothObj`, convexity/weak convexity of canonical `EuclideanSpace.l1Norm`,
  kernel subspace orthogonal projection, `mcpFun` weak convexity and closed-form proximal operator
  `proximalMap_mcpFun`, `scadFun` weak convexity, and Tukey biweight `tukeyPhi` / `tukeyFun` weak
  convexity.

## Main declarations

- `Papers.arxiv_2502_00525.penaltyObj`,
  `Papers.arxiv_2502_00525.exists_isMinOn_constProb`,
  `Papers.arxiv_2502_00525.penalty_monotone`,
  `Papers.arxiv_2502_00525.penalty_le_opt`,
  `Papers.arxiv_2502_00525.penalty_clusterPt_isMinOn`,
  `Papers.arxiv_2502_00525.penalty_subseq_isMinOn`.
- `Papers.arxiv_2502_00525.distSqPenalty`,
  `Papers.arxiv_2502_00525.hasGradientAt_distSqPenalty`,
  `Papers.arxiv_2502_00525.hasLipschitzGrad_distSqPenalty`.
- `Papers.arxiv_2502_00525.lassoSmoothObj`, `Papers.arxiv_2502_00525.lassoSmoothGrad`,
  `Papers.arxiv_2502_00525.convexOn_l1Norm`, `Papers.arxiv_2502_00525.isWeaklyConvex_l1Norm`,
  `Papers.arxiv_2502_00525.hasOrthogonalProjection_ker_clm`,
  `Papers.arxiv_2502_00525.mcpFun`, `Papers.arxiv_2502_00525.mcpProx`,
  `Papers.arxiv_2502_00525.proximalMap_mcpFun`, `Papers.arxiv_2502_00525.scadFun`,
  `Papers.arxiv_2502_00525.tukeyPhi`, `Papers.arxiv_2502_00525.tukeyFun`.

## Source correspondence

- Appendix A.1: `\label{const_prob}`, Lemma A.1, Lemma A.2, Theorem A.1.
- Sections 6.1 and 6.3: `\label{dro_disc_4}`, `\label{prob_risk_averse_3}`.
- Section 6.2: `\label{lasso_conv}`, MCP, SCAD, and Tukey biweight regularizers.
-/

namespace Papers.arxiv_2502_00525

open scoped InnerProductSpace RealInnerProductSpace NNReal ENNReal Gradient
open Set Filter PaperLib

public section

/-! ### Part 1: Appendix A.1 — Penalty Method -/

section PenaltyMethod

/-- Penalized objective `q(λ, x) = f(x) + λ P(x)` from Appendix A.1. -/
def penaltyObj {H : Type*} (f P : H → ℝ) (lam : ℝ) (x : H) : ℝ :=
  f x + lam * P x

theorem penaltyObj_def {H : Type*} (f P : H → ℝ) (lam : ℝ) :
    penaltyObj f P lam = fun x ↦ f x + lam * P x := by
  rfl

@[simp]
theorem penaltyObj_apply {H : Type*} (f P : H → ℝ) (lam : ℝ) (x : H) :
    penaltyObj f P lam x = f x + lam * P x := by
  rfl

/-- Existence of a minimizer for the constrained problem `\eqref{const_prob}` when `f` is lower
semicontinuous, `V` is a closed subspace, `B` is compact, and `V ∩ B` is nonempty. -/
theorem exists_isMinOn_constProb {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    {f : H → ℝ} (hf : LowerSemicontinuous f) {V : Submodule ℝ H} (hVcl : IsClosed (V : Set H))
    {B : Set H} (hBcmp : IsCompact B) (hne : ((V : Set H) ∩ B).Nonempty) :
    ∃ xStar ∈ (V : Set H) ∩ B, IsMinOn f ((V : Set H) ∩ B) xStar :=
  (hf.lowerSemicontinuousOn ((V : Set H) ∩ B)).exists_isMinOn hne (hBcmp.inter_left hVcl)

/-- Lemma A.1: monotonicity of `q(λ_k, x_k)`, `P(x_k)`, and `f(x_k)`
along penalty-method minimizers. -/
theorem penalty_monotone {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f P : H → ℝ} {V : Submodule ℝ H} {lam : ℕ → ℝ} {x : ℕ → H}
    (hP : ∀ z, 0 ≤ P z) (hlam_pos : ∀ k, 0 < lam k) (hlam_lt : ∀ k, lam k < lam (k + 1))
    (hx_mem : ∀ k, x k ∈ V) (hx_min : ∀ k, IsMinOn (penaltyObj f P (lam k)) (V : Set H) (x k))
    (k : ℕ) :
    penaltyObj f P (lam k) (x k) ≤ penaltyObj f P (lam (k + 1)) (x (k + 1)) ∧
      P (x (k + 1)) ≤ P (x k) ∧ f (x k) ≤ f (x (k + 1)) := by
  have h1 : penaltyObj f P (lam k) (x k) ≤ penaltyObj f P (lam k) (x (k + 1)) :=
    hx_min k (hx_mem (k + 1))
  have h2 : penaltyObj f P (lam (k + 1)) (x (k + 1)) ≤ penaltyObj f P (lam (k + 1)) (x k) :=
    hx_min (k + 1) (hx_mem k)
  simp only [penaltyObj_apply] at h1 h2 ⊢
  have hq : f (x k) + lam k * P (x k) ≤ f (x (k + 1)) + lam (k + 1) * P (x (k + 1)) := by
    have hle : lam k * P (x (k + 1)) ≤ lam (k + 1) * P (x (k + 1)) :=
      mul_le_mul_of_nonneg_right (hlam_lt k).le (hP (x (k + 1)))
    linarith
  have hP_le : P (x (k + 1)) ≤ P (x k) := by
    have hdiff : (lam (k + 1) - lam k) * P (x (k + 1)) ≤ (lam (k + 1) - lam k) * P (x k) := by
      linarith
    exact le_of_mul_le_mul_left hdiff (sub_pos.2 (hlam_lt k))
  have hf_le : f (x k) ≤ f (x (k + 1)) := by
    have hmul : lam k * P (x (k + 1)) ≤ lam k * P (x k) :=
      mul_le_mul_of_nonneg_left hP_le (hlam_pos k).le
    linarith
  exact ⟨hq, hP_le, hf_le⟩

/-- Lemma A.2: if `x*` solves `\eqref{const_prob}`, then
`f(x_k) ≤ q(λ_k, x_k) ≤ f(x*)` for every `k`. -/
theorem penalty_le_opt {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {f P : H → ℝ} {V : Submodule ℝ H} {B : Set H} {lam : ℕ → ℝ} {x : ℕ → H} {xStar : H}
    (hP_nn : ∀ z, 0 ≤ P z) (hP_zero : ∀ z, P z = 0 ↔ z ∈ B)
    (hlam_nn : ∀ k, 0 ≤ lam k) (hx_min : ∀ k, IsMinOn (penaltyObj f P (lam k)) (V : Set H) (x k))
    (hxStar : xStar ∈ (V : Set H) ∩ B) (k : ℕ) :
    f (x k) ≤ penaltyObj f P (lam k) (x k) ∧ penaltyObj f P (lam k) (x k) ≤ f xStar := by
  have hle : penaltyObj f P (lam k) (x k) ≤ penaltyObj f P (lam k) xStar :=
    hx_min k hxStar.1
  have hPxStar : P xStar = 0 := (hP_zero xStar).2 hxStar.2
  simp only [penaltyObj_apply, hPxStar, mul_zero, add_zero] at hle ⊢
  exact ⟨by linarith [mul_nonneg (hlam_nn k) (hP_nn (x k))], hle⟩

private lemma lowerSemicontinuous_le_of_mapClusterPt_tendsto {H : Type*} [TopologicalSpace H]
    {g : H → ℝ} (hg : LowerSemicontinuous g) {x : ℕ → H} {xBar : H} {L : ℝ}
    (hclus : MapClusterPt xBar atTop x) (htend : Tendsto (fun k ↦ g (x k)) atTop (nhds L)) :
    g xBar ≤ L := by
  by_contra hlt
  push Not at hlt
  obtain ⟨a, hLa, hax⟩ := exists_between hlt
  have hU : {z : H | a < g z} ∈ nhds xBar := hg xBar a hax
  have hV : {k : ℕ | g (x k) < a} ∈ atTop := htend (Iio_mem_nhds hLa)
  have hV_map : {z : H | g z < a} ∈ map x atTop := hV
  have hne : ({z : H | a < g z} ∩ {z : H | g z < a}).Nonempty := by
    have : NeBot (nhds xBar ⊓ map x atTop) := hclus
    exact Filter.nonempty_of_mem (Filter.inter_mem_inf hU hV_map)
  obtain ⟨z, hza, hza'⟩ := hne
  exact lt_asymm (mem_ofPred.1 hza) (mem_ofPred.1 hza')

/-- Theorem A.1: every cluster point of a sequence generated by the
penalty method solves the constrained problem `\eqref{const_prob}`. -/
theorem penalty_clusterPt_isMinOn {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    {f P : H → ℝ} {V : Submodule ℝ H} {B : Set H} {lam : ℕ → ℝ} {x : ℕ → H} {xBar : H}
    (hf : LowerSemicontinuous f) (hP_lsc : LowerSemicontinuous P)
    (hVcl : IsClosed (V : Set H)) (hBcmp : IsCompact B) (hne : ((V : Set H) ∩ B).Nonempty)
    (hP_nn : ∀ z, 0 ≤ P z) (hP_zero : ∀ z, P z = 0 ↔ z ∈ B)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_lt : ∀ k, lam k < lam (k + 1))
    (hlam_top : Tendsto lam atTop atTop)
    (hx_mem : ∀ k, x k ∈ V) (hx_min : ∀ k, IsMinOn (penaltyObj f P (lam k)) (V : Set H) (x k))
    (hclus : MapClusterPt xBar atTop x) :
    xBar ∈ (V : Set H) ∩ B ∧ IsMinOn f ((V : Set H) ∩ B) xBar := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
    exists_isMinOn_constProb hf hVcl hBcmp hne
  have hmono : ∀ k,
      penaltyObj f P (lam k) (x k) ≤ penaltyObj f P (lam (k + 1)) (x (k + 1)) ∧
        P (x (k + 1)) ≤ P (x k) ∧ f (x k) ≤ f (x (k + 1)) :=
    fun k ↦ penalty_monotone hP_nn hlam_pos hlam_lt hx_mem hx_min k
  have hopt : ∀ k, f (x k) ≤ penaltyObj f P (lam k) (x k) ∧
      penaltyObj f P (lam k) (x k) ≤ f xStar :=
    fun k ↦ penalty_le_opt hP_nn hP_zero (fun j ↦ (hlam_pos j).le) hx_min hxStar_mem k
  have hf_mono : Monotone (fun k ↦ f (x k)) := monotone_nat_of_le_succ fun k ↦ (hmono k).2.2
  have hq_mono : Monotone (fun k ↦ penaltyObj f P (lam k) (x k)) :=
    monotone_nat_of_le_succ fun k ↦ (hmono k).1
  have hf_bdd : BddAbove (range fun k ↦ f (x k)) :=
    ⟨f xStar, by rintro _ ⟨k, rfl⟩; exact (hopt k).1.trans (hopt k).2⟩
  have hq_bdd : BddAbove (range fun k ↦ penaltyObj f P (lam k) (x k)) :=
    ⟨f xStar, by rintro _ ⟨k, rfl⟩; exact (hopt k).2⟩
  set L : ℝ := ⨆ k, f (x k)
  set qStar : ℝ := ⨆ k, penaltyObj f P (lam k) (x k)
  have hf_tend : Tendsto (fun k ↦ f (x k)) atTop (nhds L) :=
    tendsto_atTop_ciSup hf_mono hf_bdd
  have hq_tend : Tendsto (fun k ↦ penaltyObj f P (lam k) (x k)) atTop (nhds qStar) :=
    tendsto_atTop_ciSup hq_mono hq_bdd
  have hlamP_tend : Tendsto (fun k ↦ lam k * P (x k)) atTop (nhds (qStar - L)) := by
    have hsub : (fun k ↦ lam k * P (x k)) = fun k ↦ penaltyObj f P (lam k) (x k) - f (x k) := by
      funext k
      simp [penaltyObj_apply]
    rw [hsub]
    exact hq_tend.sub hf_tend
  have hinv_tend : Tendsto (fun k ↦ (lam k)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlam_top
  have hP_tend : Tendsto (fun k ↦ P (x k)) atTop (nhds 0) := by
    have hmul : Tendsto (fun k ↦ (lam k)⁻¹ * (lam k * P (x k))) atTop (nhds (0 * (qStar - L))) :=
      hinv_tend.mul hlamP_tend
    rw [zero_mul] at hmul
    refine hmul.congr fun k ↦ ?_
    rw [← mul_assoc, inv_mul_cancel₀ (hlam_pos k).ne', one_mul]
  have hxBar_V : xBar ∈ (V : Set H) := by
    have hmem_map : (V : Set H) ∈ map x atTop :=
      Filter.mem_map.2 (Filter.Eventually.of_forall hx_mem)
    have hcl : ClusterPt xBar (𝓟 (V : Set H)) :=
      ClusterPt.mono hclus (le_principal_iff.2 hmem_map)
    exact hVcl.closure_eq ▸ mem_closure_iff_clusterPt.2 hcl
  have hPxBar_le : P xBar ≤ 0 :=
    lowerSemicontinuous_le_of_mapClusterPt_tendsto hP_lsc hclus hP_tend
  have hxBar_B : xBar ∈ B := (hP_zero xBar).1 (le_antisymm hPxBar_le (hP_nn xBar))
  have hf_le_L : f xBar ≤ L :=
    lowerSemicontinuous_le_of_mapClusterPt_tendsto hf hclus hf_tend
  have hL_le : L ≤ f xStar := ciSup_le fun k ↦ (hopt k).1.trans (hopt k).2
  refine ⟨⟨hxBar_V, hxBar_B⟩, fun y hy ↦ ?_⟩
  exact (hf_le_L.trans hL_le).trans (hxStar_min hy)

/-- Subsequence corollary of Theorem A.1 (`penalty_clusterPt_isMinOn`): any limit of a strictly
increasing subsequence of penalty-method minimizers solves `\eqref{const_prob}`. -/
theorem penalty_subseq_isMinOn {H : Type*} [AddCommMonoid H] [Module ℝ H] [TopologicalSpace H]
    {f P : H → ℝ} {V : Submodule ℝ H} {B : Set H} {lam : ℕ → ℝ} {x : ℕ → H} {xBar : H}
    {φ : ℕ → ℕ} (hf : LowerSemicontinuous f) (hP_lsc : LowerSemicontinuous P)
    (hVcl : IsClosed (V : Set H)) (hBcmp : IsCompact B) (hne : ((V : Set H) ∩ B).Nonempty)
    (hP_nn : ∀ z, 0 ≤ P z) (hP_zero : ∀ z, P z = 0 ↔ z ∈ B)
    (hlam_pos : ∀ k, 0 < lam k) (hlam_lt : ∀ k, lam k < lam (k + 1))
    (hlam_top : Tendsto lam atTop atTop)
    (hx_mem : ∀ k, x k ∈ V) (hx_min : ∀ k, IsMinOn (penaltyObj f P (lam k)) (V : Set H) (x k))
    (hφ : StrictMono φ) (htend : Tendsto (x ∘ φ) atTop (nhds xBar)) :
    xBar ∈ (V : Set H) ∩ B ∧ IsMinOn f ((V : Set H) ∩ B) xBar := by
  have hclus : MapClusterPt xBar atTop x := by
    rw [MapClusterPt, ClusterPt]
    have hle : map (x ∘ φ) atTop ≤ nhds xBar ⊓ map x atTop :=
      le_inf htend (by
        rw [← Filter.map_map]
        exact Filter.map_mono hφ.tendsto_atTop)
    exact Filter.neBot_of_le hle
  exact penalty_clusterPt_isMinOn hf hP_lsc hVcl hBcmp hne hP_nn hP_zero hlam_pos hlam_lt
    hlam_top hx_mem hx_min hclus

end PenaltyMethod

/-! ### Part 2: Squared-Distance Penalty `h(x) = (λ / 2) * d(x, B)^2` -/

section DistSqPenalty

/-- Squared-distance penalty `h(x) = (λ / 2) d(x, B)²` used in Sections 6.1 and 6.3
(`\eqref{dro_disc_4}`, `\eqref{prob_risk_averse_3}`). -/
noncomputable def distSqPenalty {H : Type*} [NormedAddCommGroup H] (B : Set H) (lam : ℝ) (x : H) :
    ℝ :=
  (lam / 2) * Metric.infDist x B ^ 2

theorem distSqPenalty_def {H : Type*} [NormedAddCommGroup H] (B : Set H) (lam : ℝ) :
    distSqPenalty B lam = fun x ↦ (lam / 2) * Metric.infDist x B ^ 2 := by
  rfl

@[simp]
theorem distSqPenalty_apply {H : Type*} [NormedAddCommGroup H] (B : Set H) (lam : ℝ) (x : H) :
    distSqPenalty B lam x = (lam / 2) * Metric.infDist x B ^ 2 := by
  rfl

theorem distSqPenalty_nonneg {H : Type*} [NormedAddCommGroup H] (B : Set H) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : H) :
    0 ≤ distSqPenalty B lam x := by
  rw [distSqPenalty_apply]
  positivity

theorem distSqPenalty_eq_zero_iff {H : Type*} [NormedAddCommGroup H] {B : Set H}
    (hBne : B.Nonempty) (hBcl : IsClosed B) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    distSqPenalty B lam x = 0 ↔ x ∈ B := by
  rw [distSqPenalty_apply, mul_eq_zero]
  have hlam2 : lam / 2 ≠ 0 := by linarith
  simp only [hlam2, false_or, sq_eq_zero_iff]
  exact (hBcl.mem_iff_infDist_zero hBne).symm

theorem continuous_distSqPenalty {H : Type*} [NormedAddCommGroup H] (B : Set H) (lam : ℝ) :
    Continuous (distSqPenalty B lam) := by
  rw [distSqPenalty_def]
  exact continuous_const.mul ((Metric.continuous_infDist_pt (s := B)).pow 2)

theorem lowerSemicontinuous_distSqPenalty {H : Type*} [NormedAddCommGroup H] (B : Set H)
    (lam : ℝ) :
    LowerSemicontinuous (distSqPenalty B lam) :=
  (continuous_distSqPenalty B lam).lowerSemicontinuous

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex set `B` in a real Hilbert space, `d(x, B) = ‖x - P_B(x)‖`. -/
theorem infDist_eq_norm_sub_convexProj {B : Set H} (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBcvx : Convex ℝ B) (x : H) :
    Metric.infDist x B = ‖x - Optimization.convexProj B x‖ := by
  apply le_antisymm
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Optimization.convexProj_mem hBne hBcl hBcvx x)
  · refine (Metric.le_infDist hBne).2 fun y hy ↦ ?_
    rw [dist_eq_norm]
    have hsq := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hBne hBcl hBcvx x hy
    have hnorm_sq : ‖x - Optimization.convexProj B x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [norm_sub_rev x (Optimization.convexProj B x)]
      nlinarith [sq_nonneg ‖Optimization.convexProj B x - y‖]
    nlinarith [norm_nonneg (x - Optimization.convexProj B x), norm_nonneg (x - y)]

private lemma hasGradientAt_half_infDist_sq {B : Set H} (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBcvx : Convex ℝ B) (x : H) :
    HasGradientAt (fun z : H ↦ Metric.infDist z B ^ 2 / 2)
      (x - Optimization.convexProj B x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  set p := Optimization.convexProj B x
  have hp_mem : p ∈ B := Optimization.convexProj_mem hBne hBcl hBcvx x
  have hbound : ∀ y : H,
      0 ≤ (Metric.infDist y B ^ 2 / 2 - Metric.infDist x B ^ 2 / 2 - ⟪x - p, y - x⟫_ℝ) ∧
        (Metric.infDist y B ^ 2 / 2 - Metric.infDist x B ^ 2 / 2 - ⟪x - p, y - x⟫_ℝ) ≤
          ‖y - x‖ ^ 2 / 2 := by
    intro y
    set q := Optimization.convexProj B y
    have hq_mem : q ∈ B := Optimization.convexProj_mem hBne hBcl hBcvx y
    rw [infDist_eq_norm_sub_convexProj hBne hBcl hBcvx y,
      infDist_eq_norm_sub_convexProj hBne hBcl hBcvx x]
    change 0 ≤ (‖y - q‖ ^ 2 / 2 - ‖x - p‖ ^ 2 / 2 - ⟪x - p, y - x⟫_ℝ) ∧
      (‖y - q‖ ^ 2 / 2 - ‖x - p‖ ^ 2 / 2 - ⟪x - p, y - x⟫_ℝ) ≤ ‖y - x‖ ^ 2 / 2
    constructor
    · have hdecom : y - q = (x - p) + ((y - x) - (q - p)) := by abel
      have hsq : ‖y - q‖ ^ 2 =
          ‖x - p‖ ^ 2 + 2 * ⟪x - p, (y - x) - (q - p)⟫_ℝ + ‖(y - x) - (q - p)‖ ^ 2 := by
        rw [hdecom, norm_add_sq_real]
      have hinner : ⟪x - p, (y - x) - (q - p)⟫_ℝ = ⟪x - p, y - x⟫_ℝ - ⟪x - p, q - p⟫_ℝ :=
        inner_sub_right _ _ _
      have horth : ⟪x - p, q - p⟫_ℝ ≤ 0 :=
        Optimization.inner_sub_convexProj_le_zero hBne hBcl hBcvx x hq_mem
      nlinarith [sq_nonneg ‖(y - x) - (q - p)‖]
    · have hle_dist : ‖y - q‖ ≤ ‖y - p‖ := by
        rw [← infDist_eq_norm_sub_convexProj hBne hBcl hBcvx y, ← dist_eq_norm]
        exact Metric.infDist_le_dist_of_mem hp_mem
      have hsq_le : ‖y - q‖ ^ 2 ≤ ‖y - p‖ ^ 2 := by
        nlinarith [norm_nonneg (y - q), norm_nonneg (y - p)]
      have hdecom : y - p = (x - p) + (y - x) := by abel
      have hsq : ‖y - p‖ ^ 2 = ‖x - p‖ ^ 2 + 2 * ⟪x - p, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        rw [hdecom, norm_add_sq_real]
      linarith
  have htend_rhs : Tendsto (fun y : H ↦ ‖y - x‖ / 2) (nhds x) (nhds 0) := by
    have h0 : Tendsto (fun y : H ↦ ‖y - x‖ / 2) (nhds x) (nhds (‖x - x‖ / 2)) :=
      ((continuous_id.sub continuous_const).norm.div_const 2).continuousAt
    simpa only [sub_self, norm_zero, zero_div] using h0
  refine squeeze_zero (fun y ↦ by positivity) (fun y ↦ ?_) htend_rhs
  simp only [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs]
  obtain ⟨hlo, hhi⟩ := hbound y
  rw [abs_of_nonneg hlo]
  by_cases hyx : y = x
  · subst hyx
    simp
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    calc ‖y - x‖⁻¹ * (Metric.infDist y B ^ 2 / 2 - Metric.infDist x B ^ 2 / 2 - ⟪x - p, y - x⟫_ℝ)
        ≤ ‖y - x‖⁻¹ * (‖y - x‖ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.2 hpos.le)
      _ = ‖y - x‖ / 2 := by field_simp [hpos.ne']

/-- Gradient formula for the squared-distance penalty (Sections 6.1 and 6.3):
`∇((λ / 2) d(·, B)²)(x) = λ (x - P_B(x))`. -/
theorem hasGradientAt_distSqPenalty {B : Set H} (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBcvx : Convex ℝ B) (lam : ℝ) (x : H) :
    HasGradientAt (distSqPenalty B lam) (lam • (x - Optimization.convexProj B x)) x := by
  have h1 := hasGradientAt_half_infDist_sq hBne hBcl hBcvx x
  rw [hasGradientAt_iff_hasFDerivAt] at h1 ⊢
  have h2 := h1.const_mul lam
  have hfun : (fun z : H ↦ lam * (Metric.infDist z B ^ 2 / 2)) = distSqPenalty B lam := by
    funext z
    rw [distSqPenalty_apply]
    ring
  rw [hfun, ← map_smul] at h2
  exact h2

/-- Lipschitz smoothness of the squared-distance penalty (Sections 6.1 and 6.3):
`x ↦ (λ / 2) d(x, B)²` has `λ`-Lipschitz gradient `x ↦ λ (x - P_B(x))`. -/
theorem hasLipschitzGrad_distSqPenalty {B : Set H} (hBne : B.Nonempty) (hBcl : IsClosed B)
    (hBcvx : Convex ℝ B) {lam : ℝ} (hlam : 0 ≤ lam) :
    TauCeti.HasLipschitzGrad lam (distSqPenalty B lam)
      (fun x ↦ lam • (x - Optimization.convexProj B x)) := by
  refine ⟨hlam, fun x ↦ hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_distSqPenalty hBne hBcl hBcvx lam x), fun x y ↦ ?_⟩
  set p := Optimization.convexProj B x
  set q := Optimization.convexProj B y
  have hp_mem : p ∈ B := Optimization.convexProj_mem hBne hBcl hBcvx x
  have hq_mem : q ∈ B := Optimization.convexProj_mem hBne hBcl hBcvx y
  have hx_le : ⟪x - p, q - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero hBne hBcl hBcvx x hq_mem
  have hy_le : ⟪y - q, p - q⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero hBne hBcl hBcvx y hp_mem
  have hcross : 0 ≤ ⟪(x - p) - (y - q), p - q⟫_ℝ := by
    have h1 : ⟪x - p, p - q⟫_ℝ ≥ 0 := by
      have : p - q = -(q - p) := by abel
      rw [this, inner_neg_right]
      linarith
    rw [inner_sub_left]
    linarith
  have hnonexp : ‖(x - p) - (y - q)‖ ≤ ‖x - y‖ := by
    have hsq : ‖(x - p) - (y - q)‖ ^ 2 ≤ ‖(x - p) - (y - q)‖ * ‖x - y‖ := by
      calc ‖(x - p) - (y - q)‖ ^ 2
          = ⟪(x - p) - (y - q), (x - p) - (y - q)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ ≤ ⟪(x - p) - (y - q), (x - p) - (y - q)⟫_ℝ + ⟪(x - p) - (y - q), p - q⟫_ℝ := by
            linarith
        _ = ⟪(x - p) - (y - q), x - y⟫_ℝ := by
            rw [← inner_add_right]
            congr 1
            abel
        _ ≤ ‖(x - p) - (y - q)‖ * ‖x - y‖ := real_inner_le_norm _ _
    by_cases h0 : ‖(x - p) - (y - q)‖ = 0
    · rw [h0]; exact norm_nonneg _
    · exact le_of_mul_le_mul_left (by rwa [← sq]) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg hlam]
  exact mul_le_mul_of_nonneg_left hnonexp hlam

end Hilbert

end DistSqPenalty

/-! ### Part 3: Section 6.2 — Constrained LASSO and Weakly Convex Regularizers -/

section ConstrainedLasso

variable {H G K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Least-squares smooth objective `h(x) = ‖B x - b‖²` from constrained LASSO
(`\eqref{lasso_conv}`, Section 6.2). -/
def lassoSmoothObj (B : H →L[ℝ] G) (b : G) (x : H) : ℝ :=
  ‖B x - b‖ ^ 2

theorem lassoSmoothObj_def (B : H →L[ℝ] G) (b : G) :
    lassoSmoothObj B b = fun x ↦ ‖B x - b‖ ^ 2 := by
  rfl

@[simp]
theorem lassoSmoothObj_apply (B : H →L[ℝ] G) (b : G) (x : H) :
    lassoSmoothObj B b x = ‖B x - b‖ ^ 2 := by
  rfl

/-- Gradient `∇h(x) = 2 B*(B x - b)` of `lassoSmoothObj B b`. -/
noncomputable def lassoSmoothGrad [CompleteSpace H] [CompleteSpace G]
    (B : H →L[ℝ] G) (b : G) (x : H) : H :=
  (2 : ℝ) • ContinuousLinearMap.adjoint B (B x - b)

theorem lassoSmoothGrad_def [CompleteSpace H] [CompleteSpace G] (B : H →L[ℝ] G) (b : G) :
    lassoSmoothGrad B b = fun x ↦ (2 : ℝ) • ContinuousLinearMap.adjoint B (B x - b) := by
  rfl

@[simp]
theorem lassoSmoothGrad_apply [CompleteSpace H] [CompleteSpace G]
    (B : H →L[ℝ] G) (b : G) (x : H) :
    lassoSmoothGrad B b x = (2 : ℝ) • ContinuousLinearMap.adjoint B (B x - b) := by
  rfl

/-- Gradient formula for the constrained LASSO least-squares term `‖B x - b‖²`. -/
theorem hasGradientAt_lassoSmoothObj [CompleteSpace H] [CompleteSpace G]
    (B : H →L[ℝ] G) (b : G) (x : H) :
    HasGradientAt (lassoSmoothObj B b) (lassoSmoothGrad B b x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hhalf := (TauCeti.hasLipschitzGrad_half_norm_sq (E := G)).hasFDerivAt (B x - b)
  have hsq : HasFDerivAt (fun y : G ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ (B x - b)) (B x - b) := by
    have h2 := hhalf.const_mul (2 : ℝ)
    have hfun : (fun y : G ↦ (2 : ℝ) * (‖y‖ ^ 2 / 2)) = fun y : G ↦ ‖y‖ ^ 2 := by
      funext y; ring
    rwa [hfun] at h2
  have hcomp := hsq.comp x (B.hasFDerivAt.sub_const b)
  have hlin : ((2 : ℝ) • innerSL ℝ (B x - b)).comp B =
      (InnerProductSpace.toDual ℝ H) (lassoSmoothGrad B b x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, lassoSmoothGrad_apply, smul_eq_mul, inner_smul_left,
      RCLike.conj_to_real]
    rw [ContinuousLinearMap.adjoint_inner_left]
  rwa [hlin] at hcomp

/-- Lipschitz smoothness of the constrained LASSO least-squares term `‖B x - b‖²`:
its gradient is `2 ‖B‖²`-Lipschitz. -/
theorem hasLipschitzGrad_lassoSmoothObj [CompleteSpace H] [CompleteSpace G]
    (B : H →L[ℝ] G) (b : G) :
    TauCeti.HasLipschitzGrad (2 * ‖B‖ ^ 2) (lassoSmoothObj B b) (lassoSmoothGrad B b) := by
  refine ⟨by positivity, fun x ↦ hasGradientAt_iff_hasFDerivAt.1
    (hasGradientAt_lassoSmoothObj B b x), fun x y ↦ ?_⟩
  simp only [lassoSmoothGrad_apply]
  have hsub : (2 : ℝ) • ContinuousLinearMap.adjoint B (B x - b) -
      (2 : ℝ) • ContinuousLinearMap.adjoint B (B y - b) =
      (2 : ℝ) • ContinuousLinearMap.adjoint B (B (x - y)) := by
    rw [← smul_sub, ← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc 2 * ‖ContinuousLinearMap.adjoint B (B (x - y))‖
      ≤ 2 * (‖ContinuousLinearMap.adjoint B‖ * ‖B (x - y)‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ 2 * (‖B‖ * (‖B‖ * ‖x - y‖)) := by
        rw [LinearIsometryEquiv.norm_map]
        gcongr
        exact B.le_opNorm _
    _ = 2 * ‖B‖ ^ 2 * ‖x - y‖ := by ring

/-- Convexity of the canonical `ℓ¹`-norm `EuclideanSpace.l1Norm` on `EuclideanSpace ℝ (Fin n)`
(`\eqref{lasso_conv}`). -/
theorem convexOn_l1Norm (n : ℕ) :
    ConvexOn ℝ Set.univ (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [EuclideanSpace.l1Norm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • x + b • y) i|
      = |a * x i + b * y i| := by simp [PiLp.add_apply, PiLp.smul_apply]
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The canonical `ℓ¹`-norm `EuclideanSpace.l1Norm` is `0`-weakly convex (convex) on
`EuclideanSpace ℝ (Fin n)` (`\eqref{lasso_conv}`). -/
theorem isWeaklyConvex_l1Norm (n : ℕ) :
    NonsmoothOptimization.IsWeaklyConvex 0
      (EuclideanSpace.l1Norm : EuclideanSpace ℝ (Fin n) → ℝ) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  simpa only [zero_div, zero_mul, add_zero] using convexOn_l1Norm n

/-- The linear constraint subspace `ker R` of a continuous linear operator `R : H →L[ℝ] K`
is closed and admits an orthogonal projection when `H` is complete. -/
theorem hasOrthogonalProjection_ker_clm [CompleteSpace H] (R : H →L[ℝ] K) :
    (LinearMap.ker R.toLinearMap).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.2 R.isClosed_ker

end ConstrainedLasso

/-! #### Minimax Concave Penalty (MCP) -/

section MCP

/-- Minimax concave penalty (MCP) function `r_{λ,θ}` from Section 6.2. -/
noncomputable def mcpFun (lam θ x : ℝ) : ℝ :=
  if |x| ≤ θ * lam then lam * |x| - x ^ 2 / (2 * θ) else θ * lam ^ 2 / 2

theorem mcpFun_def (lam θ : ℝ) :
    mcpFun lam θ = fun x ↦
      if |x| ≤ θ * lam then lam * |x| - x ^ 2 / (2 * θ) else θ * lam ^ 2 / 2 := by
  rfl

@[simp]
theorem mcpFun_of_abs_le {lam θ x : ℝ} (hx : |x| ≤ θ * lam) :
    mcpFun lam θ x = lam * |x| - x ^ 2 / (2 * θ) := by
  rw [mcpFun_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem mcpFun_of_abs_gt {lam θ x : ℝ} (hx : θ * lam < |x|) :
    mcpFun lam θ x = θ * lam ^ 2 / 2 := by
  rw [mcpFun_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.2 h)

theorem mcpFun_neg (lam θ x : ℝ) : mcpFun lam θ (-x) = mcpFun lam θ x := by
  rw [mcpFun_def]
  simp only [abs_neg, neg_sq]

theorem mcpFun_nonneg {lam θ : ℝ} (hθ : 0 < θ) (x : ℝ) :
    0 ≤ mcpFun lam θ x := by
  rw [mcpFun_def]
  dsimp only
  split_ifs with hx
  · have h1 : x ^ 2 = |x| * |x| := by rw [← sq, sq_abs]
    have h2 : x ^ 2 ≤ θ * lam * |x| := by
      rw [h1]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg x)
    have h3 : x ^ 2 / (2 * θ) ≤ lam * |x| := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg x]
    linarith
  · positivity

theorem mcpFun_eq_min_form {lam θ : ℝ} (hθ : θ ≠ 0) (x : ℝ) :
    mcpFun lam θ x =
      lam * min |x| (θ * lam) - (min |x| (θ * lam)) ^ 2 / (2 * θ) := by
  rw [mcpFun_def]
  dsimp only
  split_ifs with hx
  · rw [min_eq_left hx, sq_abs]
  · rw [min_eq_right (le_of_not_ge hx)]
    field_simp [hθ]
    ring

theorem continuous_mcpFun {lam θ : ℝ} (hθ : 0 < θ) : Continuous (mcpFun lam θ) := by
  have heq : mcpFun lam θ =
      fun x ↦ lam * min |x| (θ * lam) - (min |x| (θ * lam)) ^ 2 / (2 * θ) :=
    funext (mcpFun_eq_min_form hθ.ne')
  rw [heq]
  have hmin : Continuous (fun x : ℝ ↦ min |x| (θ * lam)) := continuous_abs.min continuous_const
  exact (continuous_const.mul hmin).sub ((hmin.pow 2).div_const _)

private lemma convexOn_sq_max_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (max (|x| - c) 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set ux := max (|x| - c) 0
  set uy := max (|y| - c) 0
  set uz := max (|a * x + b * y| - c) 0
  have hux : 0 ≤ ux := le_max_right _ _
  have huy : 0 ≤ uy := le_max_right _ _
  have huz : 0 ≤ uz := le_max_right _ _
  have hlin : uz ≤ a * ux + b * uy := by
    apply max_le _ (by positivity)
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h1 : |x| - c ≤ ux := le_max_left _ _
    have h2 : |y| - c ≤ uy := le_max_left _ _
    have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hsq1 : uz ^ 2 ≤ (a * ux + b * uy) ^ 2 := by nlinarith
  have hsq2 : (a * ux + b * uy) ^ 2 ≤ a * ux ^ 2 + b * uy ^ 2 := by
    have hdiff : a * ux ^ 2 + b * uy ^ 2 - (a * ux + b * uy) ^ 2 =
        a * b * (ux - uy) ^ 2 := by
      have ha' : a = a * (a + b) := by rw [hab, mul_one]
      have hb' : b = b * (a + b) := by rw [hab, mul_one]
      nlinarith
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (ux - uy))]
  exact hsq1.trans hsq2

/-- Section 6.2: for `λ > 0` and `θ > 0`, the MCP function `r_{λ,θ}` is `θ⁻¹`-weakly convex. -/
theorem isWeaklyConvex_mcpFun {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    NonsmoothOptimization.IsWeaklyConvex θ⁻¹ (mcpFun lam θ) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have heq : (fun x : ℝ ↦ mcpFun lam θ x + (θ⁻¹ / 2) * ‖x‖ ^ 2) =
      fun x : ℝ ↦ lam * |x| + (1 / (2 * θ)) * (max (|x| - θ * lam) 0) ^ 2 := by
    funext x
    rw [Real.norm_eq_abs, sq_abs, mcpFun_def]
    dsimp only
    split_ifs with hx
    · have hmax : max (|x| - θ * lam) 0 = 0 := max_eq_right (sub_nonpos.2 hx)
      rw [hmax]
      field_simp [hθ.ne']
      ring
    · have hlt : θ * lam < |x| := lt_of_not_ge hx
      have hmax : max (|x| - θ * lam) 0 = |x| - θ * lam := max_eq_left (sub_nonneg.2 hlt.le)
      rw [hmax]
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      field_simp [hθ.ne']
      nlinarith [hsq]
  rw [heq]
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ lam * |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have h2 : ConvexOn ℝ Set.univ
      (fun x : ℝ ↦ (1 / (2 * θ)) * (max (|x| - θ * lam) 0) ^ 2) :=
    (convexOn_sq_max_sub (θ * lam)).smul (by positivity)
  exact h1.add h2

/-- Closed-form proximal operator (firm thresholding) of the MCP function (Section 6.2). -/
noncomputable def mcpProx (lam θ γ x : ℝ) : ℝ :=
  if |x| < γ * lam then 0
  else if |x| ≤ θ * lam then (x - lam * γ * Real.sign x) / (1 - γ / θ)
  else x

theorem mcpProx_def (lam θ γ : ℝ) :
    mcpProx lam θ γ = fun x ↦
      if |x| < γ * lam then 0
      else if |x| ≤ θ * lam then (x - lam * γ * Real.sign x) / (1 - γ / θ)
      else x := by
  rfl

@[simp]
theorem mcpProx_of_abs_lt {lam θ γ x : ℝ} (hx : |x| < γ * lam) :
    mcpProx lam θ γ x = 0 := by
  rw [mcpProx_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem mcpProx_of_abs_mem {lam θ γ x : ℝ} (hlo : γ * lam ≤ |x|) (hhi : |x| ≤ θ * lam) :
    mcpProx lam θ γ x = (x - lam * γ * Real.sign x) / (1 - γ / θ) := by
  rw [mcpProx_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.2 hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

@[simp]
theorem mcpProx_of_abs_gt {lam θ γ x : ℝ} (hγθ : γ < θ) (hlam : 0 < lam) (hx : θ * lam < |x|) :
    mcpProx lam θ γ x = x := by
  have h1 : ¬ |x| < γ * lam := not_lt.2 (by nlinarith)
  rw [mcpProx_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.2 h)]

theorem mcpProx_neg (lam θ γ x : ℝ) : mcpProx lam θ γ (-x) = -mcpProx lam θ γ x := by
  rw [mcpProx_def]
  dsimp only
  simp only [abs_neg, Real.sign_neg]
  split_ifs
  · simp
  · ring
  · rfl

private lemma mcp_prox_min_nonneg {lam θ γ x z : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) (hγθ : γ < θ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    mcpFun lam θ (mcpProx lam θ γ x) + (x - mcpProx lam θ γ x) ^ 2 / (2 * γ) ≤
      mcpFun lam θ z + (x - z) ^ 2 / (2 * γ) := by
  have hden : 0 < 1 - γ / θ := by
    rw [sub_pos, div_lt_one hθ]
    exact hγθ
  have hax : |x| = x := abs_of_nonneg hx
  have haz : |z| = z := abs_of_nonneg hz
  by_cases h1 : x < γ * lam
  · have hp : mcpProx lam θ γ x = 0 := mcpProx_of_abs_lt (hax.symm ▸ h1)
    rw [hp, mcpFun_of_abs_le (by simp only [abs_zero]; positivity), abs_zero, mul_zero,
      zero_pow two_ne_zero, zero_div, sub_zero, zero_add, sub_zero]
    by_cases hz1 : z ≤ θ * lam
    · rw [mcpFun_of_abs_le (haz.symm ▸ hz1), haz]
      have hdiff :
          (lam * z - z ^ 2 / (2 * θ) + (x - z) ^ 2 / (2 * γ)) - x ^ 2 / (2 * γ) =
            (1 / (2 * γ) - 1 / (2 * θ)) * z ^ 2 + (lam - x / γ) * z := by
        field_simp [hθ.ne', hγ.ne']
        ring
      have hcoef1 : 0 < 1 / (2 * γ) - 1 / (2 * θ) := by
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      have hcoef2 : 0 < lam - x / γ := by
        rw [sub_pos, div_lt_iff₀ hγ]
        linarith
      nlinarith
    · push Not at hz1
      rw [mcpFun_of_abs_gt (haz.symm ▸ hz1)]
      have hmid : x ^ 2 / (2 * γ) ≤
          lam * (θ * lam) - (θ * lam) ^ 2 / (2 * θ) + (x - θ * lam) ^ 2 / (2 * γ) := by
        have hdiff :
            (lam * (θ * lam) - (θ * lam) ^ 2 / (2 * θ) + (x - θ * lam) ^ 2 / (2 * γ)) -
              x ^ 2 / (2 * γ) =
              (1 / (2 * γ) - 1 / (2 * θ)) * (θ * lam) ^ 2 + (lam - x / γ) * (θ * lam) := by
          field_simp [hθ.ne', hγ.ne']
          ring
        have hcoef1 : 0 < 1 / (2 * γ) - 1 / (2 * θ) := by
          rw [sub_pos]
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        have hcoef2 : 0 < lam - x / γ := by
          rw [sub_pos, div_lt_iff₀ hγ]
          linarith
        nlinarith [mul_pos hθ hlam]
      have hval : lam * (θ * lam) - (θ * lam) ^ 2 / (2 * θ) = θ * lam ^ 2 / 2 := by
        field_simp [hθ.ne']
        ring
      have hx_lt : x < θ * lam := by nlinarith
      have hsq : (x - θ * lam) ^ 2 ≤ (x - z) ^ 2 := by nlinarith
      have hdiv : (x - θ * lam) ^ 2 / (2 * γ) ≤ (x - z) ^ 2 / (2 * γ) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
  · push Not at h1
    by_cases h2 : x ≤ θ * lam
    · have hx_pos : 0 < x := lt_of_lt_of_le (mul_pos hγ hlam) h1
      have hp : mcpProx lam θ γ x = (x - lam * γ) / (1 - γ / θ) := by
        rw [mcpProx_of_abs_mem (hax.symm ▸ h1) (hax.symm ▸ h2), Real.sign_of_pos hx_pos, mul_one]
      set p := (x - lam * γ) / (1 - γ / θ)
      have hp_nn : 0 ≤ p := div_nonneg (by linarith) hden.le
      have hp_le : p ≤ θ * lam := by
        rw [div_le_iff₀ hden]
        have : θ * lam * (1 - γ / θ) = θ * lam - lam * γ := by field_simp [hθ.ne']
        linarith
      have hap : |p| = p := abs_of_nonneg hp_nn
      rw [hp, mcpFun_of_abs_le (hap.symm ▸ hp_le), hap]
      have hquad : ∀ w : ℝ,
          (lam * w - w ^ 2 / (2 * θ) + (x - w) ^ 2 / (2 * γ)) -
            (lam * p - p ^ 2 / (2 * θ) + (x - p) ^ 2 / (2 * γ)) =
            (1 / (2 * γ) - 1 / (2 * θ)) * (w - p) ^ 2 := by
        intro w
        have hp_mul : p * (θ - γ) = θ * (x - lam * γ) := by
          have : p * (1 - γ / θ) = x - lam * γ := div_mul_cancel₀ _ hden.ne'
          field_simp [hθ.ne'] at this ⊢
          linarith
        field_simp [hθ.ne', hγ.ne']
        have hscaled := congrArg (fun t ↦ 2 * (w - p) * t) hp_mul
        linarith
      have hcoef : 0 < 1 / (2 * γ) - 1 / (2 * θ) := by
        rw [sub_pos]
        exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
      by_cases hz1 : z ≤ θ * lam
      · rw [mcpFun_of_abs_le (haz.symm ▸ hz1), haz]
        have := hquad z
        nlinarith [sq_nonneg (z - p)]
      · push Not at hz1
        rw [mcpFun_of_abs_gt (haz.symm ▸ hz1)]
        have hstep1 := hquad (θ * lam)
        have hval : lam * (θ * lam) - (θ * lam) ^ 2 / (2 * θ) = θ * lam ^ 2 / 2 := by
          field_simp [hθ.ne']
          ring
        have hsq : (x - θ * lam) ^ 2 ≤ (x - z) ^ 2 := by nlinarith
        have hdiv : (x - θ * lam) ^ 2 / (2 * γ) ≤ (x - z) ^ 2 / (2 * γ) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        nlinarith [sq_nonneg (θ * lam - p)]
    · push Not at h2
      have hp : mcpProx lam θ γ x = x := mcpProx_of_abs_gt hγθ hlam (hax.symm ▸ h2)
      rw [hp, mcpFun_of_abs_gt (hax.symm ▸ h2), sub_self, zero_pow two_ne_zero, zero_div, add_zero]
      by_cases hz1 : z ≤ θ * lam
      · rw [mcpFun_of_abs_le (haz.symm ▸ hz1), haz]
        have hdiff :
            (lam * z - z ^ 2 / (2 * θ) + (x - z) ^ 2 / (2 * γ)) - θ * lam ^ 2 / 2 =
              (x - z) ^ 2 / (2 * γ) - (θ * lam - z) ^ 2 / (2 * θ) := by
          field_simp [hθ.ne', hγ.ne']
          ring
        have hsq : (θ * lam - z) ^ 2 ≤ (x - z) ^ 2 := by nlinarith
        have hle1 : (θ * lam - z) ^ 2 / (2 * θ) ≤ (x - z) ^ 2 / (2 * θ) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        have hle2 : (x - z) ^ 2 / (2 * θ) ≤ (x - z) ^ 2 / (2 * γ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        linarith
      · push Not at hz1
        rw [mcpFun_of_abs_gt (haz.symm ▸ hz1)]
        have : 0 ≤ (x - z) ^ 2 / (2 * γ) := by positivity
        linarith

private lemma mcp_prox_min {lam θ γ x z : ℝ} (hlam : 0 < lam) (hθ : 0 < θ)
    (hγ : 0 < γ) (hγθ : γ < θ) :
    mcpFun lam θ (mcpProx lam θ γ x) + (x - mcpProx lam θ γ x) ^ 2 / (2 * γ) ≤
      mcpFun lam θ z + (x - z) ^ 2 / (2 * γ) := by
  by_cases hx : 0 ≤ x
  · by_cases hz : 0 ≤ z
    · exact mcp_prox_min_nonneg hlam hθ hγ hγθ hx hz
    · push Not at hz
      have hle := mcp_prox_min_nonneg hlam hθ hγ hγθ hx (neg_nonneg.2 hz.le)
      rw [mcpFun_neg] at hle
      have hsq : (x - -z) ^ 2 ≤ (x - z) ^ 2 := by nlinarith
      have hdiv : (x - -z) ^ 2 / (2 * γ) ≤ (x - z) ^ 2 / (2 * γ) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      linarith
  · push Not at hx
    have hneg : mcpFun lam θ (mcpProx lam θ γ (-x)) +
        (-x - mcpProx lam θ γ (-x)) ^ 2 / (2 * γ) ≤
        mcpFun lam θ (-z) + (-x - -z) ^ 2 / (2 * γ) := by
      by_cases hz : 0 ≤ -z
      · exact mcp_prox_min_nonneg hlam hθ hγ hγθ (neg_nonneg.2 hx.le) hz
      · push Not at hz
        have hle := mcp_prox_min_nonneg hlam hθ hγ hγθ (neg_nonneg.2 hx.le) (by linarith : 0 ≤ z)
        have hsq : (-x - z) ^ 2 ≤ (-x - -z) ^ 2 := by nlinarith
        have hdiv : (-x - z) ^ 2 / (2 * γ) ≤ (-x - -z) ^ 2 / (2 * γ) :=
          div_le_div_of_nonneg_right hsq (by positivity)
        rw [mcpFun_neg]
        linarith
    rw [mcpProx_neg, mcpFun_neg, mcpFun_neg] at hneg
    have hsq1 : (-x - -mcpProx lam θ γ x) ^ 2 = (x - mcpProx lam θ γ x) ^ 2 := by ring
    have hsq2 : (-x - -z) ^ 2 = (x - z) ^ 2 := by ring
    rwa [hsq1, hsq2] at hneg

/-- Section 6.2: closed-form proximal operator of the MCP function for `0 < γ < θ`. -/
theorem proximalMap_mcpFun {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) {γ : ℝ≥0}
    (hγ : 0 < γ) (hγθ : (γ : ℝ) < θ) (x : ℝ) :
    TauCeti.proximalMap (fun z ↦ (mcpFun lam θ z : EReal)) γ x =
      mcpProx lam θ (γ : ℝ) x := by
  have hwc : NonsmoothOptimization.IsErealWeaklyConvex θ⁻¹ (fun z ↦ (mcpFun lam θ z : EReal)) :=
    NonsmoothOptimization.isErealWeaklyConvex_coe_iff.2 (isWeaklyConvex_mcpFun hlam hθ)
  have hlsc : LowerSemicontinuous (fun z ↦ (mcpFun lam θ z : EReal)) := by
    intro y a
    cases a with
    | bot => intro _; exact Filter.Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
    | top => intro h; exact absurd h not_top_lt
    | coe r =>
      intro h
      exact ((continuous_mcpFun hθ).lowerSemicontinuous y r
        (EReal.coe_lt_coe_iff.1 h)).mono fun _ hz ↦ EReal.coe_lt_coe_iff.2 hz
  have hprop : TauCeti.IsProper (fun z ↦ (mcpFun lam θ z : EReal)) := TauCeti.isProper_coe _
  have hργ : 0 < 1 - θ⁻¹ * (γ : ℝ) := by
    rw [sub_pos, inv_mul_lt_iff₀ hθ, mul_one]
    exact hγθ
  symm
  rw [NonsmoothOptimization.eq_proximalMap_iff_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
    hprop hlsc hwc hγ hργ, TauCeti.mem_moreauYosidaResolvent_iff]
  refine ⟨edist_ne_top _ _, fun z _ ↦ ?_⟩
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hcast : ∀ w : ℝ,
      (((edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) : EReal)) =
        (((x - w) ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal) := by
    intro w
    have hnn : 0 ≤ (x - w) ^ 2 / (2 * (γ : ℝ)) := by positivity
    have heq : (edist x w ^ 2 / (2 * (γ : ℝ≥0∞)) : ℝ≥0∞) =
        ENNReal.ofReal ((x - w) ^ 2 / (2 * (γ : ℝ))) := by
      rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
        ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    rw [heq, EReal.coe_ennreal_ofReal, max_eq_left hnn]
  rw [hcast (mcpProx lam θ (γ : ℝ) x), hcast z, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  exact mcp_prox_min hlam hθ hγpos hγθ

end MCP

/-! #### Smoothly Clipped Absolute Deviation (SCAD) -/

section SCAD

/-- Smoothly clipped absolute deviation (SCAD) regularizer `r_{λ,θ}` from Section 6.2. -/
noncomputable def scadFun (lam θ x : ℝ) : ℝ :=
  if |x| ≤ lam then lam * |x|
  else if |x| ≤ θ * lam then (-x ^ 2 + 2 * lam * θ * |x| - lam ^ 2) / (2 * (θ - 1))
  else (θ + 1) * lam ^ 2 / 2

theorem scadFun_def (lam θ : ℝ) :
    scadFun lam θ = fun x ↦
      if |x| ≤ lam then lam * |x|
      else if |x| ≤ θ * lam then (-x ^ 2 + 2 * lam * θ * |x| - lam ^ 2) / (2 * (θ - 1))
      else (θ + 1) * lam ^ 2 / 2 := by
  rfl

@[simp]
theorem scadFun_of_abs_le {lam θ x : ℝ} (hx : |x| ≤ lam) :
    scadFun lam θ x = lam * |x| := by
  rw [scadFun_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
theorem scadFun_of_abs_mem {lam θ x : ℝ} (hlo : lam < |x|) (hhi : |x| ≤ θ * lam) :
    scadFun lam θ x = (-x ^ 2 + 2 * lam * θ * |x| - lam ^ 2) / (2 * (θ - 1)) := by
  rw [scadFun_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.2 hlo),
    ite_eq_left_iff.mpr fun h ↦ absurd hhi h]

@[simp]
theorem scadFun_of_abs_gt {lam θ x : ℝ} (hlam : 0 < lam) (hθ : 1 < θ) (hx : θ * lam < |x|) :
    scadFun lam θ x = (θ + 1) * lam ^ 2 / 2 := by
  have h1 : ¬ |x| ≤ lam := not_le.2 (by nlinarith)
  rw [scadFun_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
    ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.2 h)]

private noncomputable def scadHuber (lam x : ℝ) : ℝ :=
  if |x| ≤ lam then x ^ 2 else 2 * lam * |x| - lam ^ 2

private lemma continuous_scadHuber (lam : ℝ) : Continuous (scadHuber lam) := by
  have heq : scadHuber lam = fun x ↦ x ^ 2 - (max (|x| - lam) 0) ^ 2 := by
    funext x
    unfold scadHuber
    split_ifs with hx
    · rw [max_eq_right (sub_nonpos.2 hx)]
      ring
    · rw [max_eq_left (sub_nonneg.2 (le_of_not_ge hx))]
      have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith
  rw [heq]
  exact (continuous_pow 2).sub (((continuous_abs.sub continuous_const).max continuous_const).pow 2)

private lemma scadHuber_support {lam : ℝ} (hlam : 0 < lam) (x y : ℝ) :
    scadHuber lam x + (2 * max (-lam) (min x lam)) * (y - x) ≤ scadHuber lam y := by
  unfold scadHuber
  rcases le_total x (-lam) with hx1 | hx1
  · have hax : |x| = -x := abs_of_nonpos (by linarith)
    have hslope : 2 * max (-lam) (min x lam) = -2 * lam := by
      rw [min_eq_left (by linarith), max_eq_left hx1]
      ring
    rw [hslope]
    have hxval : (if |x| ≤ lam then x ^ 2 else 2 * lam * |x| - lam ^ 2) =
        -2 * lam * x - lam ^ 2 := by
      split_ifs with h
      · have : x = -lam := by linarith
        subst this; ring
      · rw [hax]; ring
    rw [hxval]
    split_ifs with hy
    · have hy' : -lam ≤ y := neg_le_of_abs_le hy
      nlinarith
    · rcases le_total 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0]
        nlinarith
      · rw [abs_of_nonpos hy0]
        linarith
  · rcases le_total x lam with hx2 | hx2
    · have hxle : |x| ≤ lam := abs_le.2 ⟨hx1, hx2⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hxle h]
      have hslope : 2 * max (-lam) (min x lam) = 2 * x := by
        rw [min_eq_left hx2, max_eq_right hx1]
      rw [hslope]
      split_ifs with hy
      · nlinarith [sq_nonneg (y - x)]
      · rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
          have hygt : lam < y := by
            rw [abs_of_nonneg hy0] at hy
            exact lt_of_not_ge hy
          nlinarith
        · rw [abs_of_nonpos hy0]
          have hylt : y < -lam := by
            rw [abs_of_nonpos hy0] at hy
            linarith
          nlinarith
    · have hax : |x| = x := abs_of_nonneg (by linarith)
      have hslope : 2 * max (-lam) (min x lam) = 2 * lam := by
        rw [min_eq_right hx2, max_eq_right (by linarith)]
      rw [hslope]
      have hxval : (if |x| ≤ lam then x ^ 2 else 2 * lam * |x| - lam ^ 2) =
          2 * lam * x - lam ^ 2 := by
        split_ifs with h
        · have : x = lam := by linarith
          subst this; ring
        · rw [hax]
      rw [hxval]
      split_ifs with hy
      · have hy' : y ≤ lam := le_of_abs_le hy
        nlinarith
      · rcases le_total 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0]
          linarith
        · rw [abs_of_nonpos hy0]
          nlinarith

private lemma convexOn_scadHuber {lam : ℝ} (hlam : 0 < lam) :
    ConvexOn ℝ Set.univ (scadHuber lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a * x + b * y
  set g := 2 * max (-lam) (min z lam)
  have h1 := scadHuber_support hlam z x
  have h2 := scadHuber_support hlam z y
  have hcomb : a * (scadHuber lam z + g * (x - z)) + b * (scadHuber lam z + g * (y - z)) ≤
      a * scadHuber lam x + b * scadHuber lam y :=
    add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have hzero : a * (x - z) + b * (y - z) = 0 := by
    have hrew : a * (x - z) + b * (y - z) = (1 - (a + b)) * z := by
      dsimp only [z]; ring
    rw [hrew, hab]; ring
  have hlhs : a * (scadHuber lam z + g * (x - z)) + b * (scadHuber lam z + g * (y - z)) =
      scadHuber lam z := by
    have hrew : a * (scadHuber lam z + g * (x - z)) + b * (scadHuber lam z + g * (y - z)) =
        (a + b) * scadHuber lam z + g * (a * (x - z) + b * (y - z)) := by ring
    rw [hrew, hab, hzero]; ring
  linarith

private lemma scadFun_add_quad_eq {lam θ : ℝ} (hlam : 0 < lam) (hθ : 2 < θ) (x : ℝ) :
    scadFun lam θ x + ((θ - 1)⁻¹ / 2) * ‖x‖ ^ 2 =
      lam * |x| + (1 / (2 * (θ - 1))) * scadHuber lam x +
        (1 / (2 * (θ - 1))) * (max (|x| - θ * lam) 0) ^ 2 := by
  have hθ1 : θ - 1 ≠ 0 := by linarith
  rw [Real.norm_eq_abs, sq_abs, scadFun_def]
  dsimp only
  unfold scadHuber
  split_ifs with hx1 hx2
  · have hle : |x| ≤ θ * lam := by nlinarith
    rw [max_eq_right (sub_nonpos.2 hle)]
    field_simp [hθ1]
    ring
  · rw [max_eq_right (sub_nonpos.2 hx2)]
    field_simp [hθ1]
    ring
  · have hlt : θ * lam < |x| := lt_of_not_ge hx2
    rw [max_eq_left (sub_nonneg.2 hlt.le)]
    have hsq : |x| ^ 2 = x ^ 2 := sq_abs x
    field_simp [hθ1]
    nlinarith [hsq]

theorem continuous_scadFun {lam θ : ℝ} (hlam : 0 < lam) (hθ : 2 < θ) :
    Continuous (scadFun lam θ) := by
  have heq : scadFun lam θ = fun x : ℝ ↦
      lam * |x| + (1 / (2 * (θ - 1))) * scadHuber lam x +
        (1 / (2 * (θ - 1))) * (max (|x| - θ * lam) 0) ^ 2 -
        ((θ - 1)⁻¹ / 2) * ‖x‖ ^ 2 := by
    funext x
    linarith [scadFun_add_quad_eq hlam hθ x]
  rw [heq]
  have hc1 : Continuous (fun x : ℝ ↦ lam * |x|) := continuous_const.mul continuous_abs
  have hc2 : Continuous (fun x : ℝ ↦ (1 / (2 * (θ - 1))) * scadHuber lam x) :=
    continuous_const.mul (continuous_scadHuber lam)
  have hc3 : Continuous (fun x : ℝ ↦ (1 / (2 * (θ - 1))) * (max (|x| - θ * lam) 0) ^ 2) :=
    continuous_const.mul (((continuous_abs.sub continuous_const).max continuous_const).pow 2)
  have hc4 : Continuous (fun x : ℝ ↦ ((θ - 1)⁻¹ / 2) * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  exact ((hc1.add hc2).add hc3).sub hc4

/-- Section 6.2: for `λ > 0` and `θ > 2`, the SCAD regularizer `r_{λ,θ}` is
`(θ - 1)⁻¹`-weakly convex. -/
theorem isWeaklyConvex_scadFun {lam θ : ℝ} (hlam : 0 < lam) (hθ : 2 < θ) :
    NonsmoothOptimization.IsWeaklyConvex (θ - 1)⁻¹ (scadFun lam θ) := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have heq : (fun x : ℝ ↦ scadFun lam θ x + ((θ - 1)⁻¹ / 2) * ‖x‖ ^ 2) =
      fun x : ℝ ↦ lam * |x| + (1 / (2 * (θ - 1))) * scadHuber lam x +
        (1 / (2 * (θ - 1))) * (max (|x| - θ * lam) 0) ^ 2 :=
    funext (scadFun_add_quad_eq hlam hθ)
  rw [heq]
  have hθ1 : 0 < θ - 1 := by linarith
  have hc : 0 ≤ 1 / (2 * (θ - 1)) := by positivity
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ lam * |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
      calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
        _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    nlinarith
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / (2 * (θ - 1))) * scadHuber lam x) :=
    (convexOn_scadHuber hlam).smul hc
  have h3 : ConvexOn ℝ Set.univ
      (fun x : ℝ ↦ (1 / (2 * (θ - 1))) * (max (|x| - θ * lam) 0) ^ 2) :=
    (convexOn_sq_max_sub (θ * lam)).smul hc
  exact (h1.add h2).add h3

end SCAD

/-! #### Tukey Biweight Function -/

section Tukey

/-- Scalar Tukey biweight loss `φ(t) = t² / (1 + t²)` from Section 6.2. -/
noncomputable def tukeyPhi (t : ℝ) : ℝ :=
  t ^ 2 / (1 + t ^ 2)

theorem tukeyPhi_def : tukeyPhi = fun t ↦ t ^ 2 / (1 + t ^ 2) := by
  rfl

@[simp]
theorem tukeyPhi_apply (t : ℝ) : tukeyPhi t = t ^ 2 / (1 + t ^ 2) := by
  rfl

theorem continuous_tukeyPhi : Continuous tukeyPhi := by
  rw [tukeyPhi_def]
  exact (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) fun t ↦ by positivity

/-- Multivariate Tukey biweight objective `g(y) = ∑ i, φ(y_i - b_i)` from Section 6.2. -/
noncomputable def tukeyFun {m : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ i : Fin m, tukeyPhi (y i - b i)

theorem tukeyFun_def {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    tukeyFun b = fun y ↦ ∑ i : Fin m, tukeyPhi (y i - b i) := by
  rfl

@[simp]
theorem tukeyFun_apply {m : ℕ} (b : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) :
    tukeyFun b y = ∑ i : Fin m, tukeyPhi (y i - b i) := by
  rfl

theorem continuous_tukeyFun {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    Continuous (tukeyFun b) := by
  rw [tukeyFun_def]
  have hcomp : ∀ i : Fin m, Continuous (fun y : EuclideanSpace ℝ (Fin m) ↦ tukeyPhi (y i - b i)) :=
    fun i ↦ continuous_tukeyPhi.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)
  fun_prop

private lemma hasDerivAt_tukeyPhi_add_three_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ tukeyPhi s + 3 * s ^ 2)
      (2 * t / (1 + t ^ 2) ^ 2 + 6 * t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t)
  have h2 : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using h1.const_add (1 : ℝ)
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hdiv : HasDerivAt tukeyPhi ((2 * t * (1 + t ^ 2) - t ^ 2 * (2 * t)) / (1 + t ^ 2) ^ 2) t :=
    h1.div h2 hden
  have hdiv' : HasDerivAt tukeyPhi (2 * t / (1 + t ^ 2) ^ 2) t := by
    convert hdiv using 1
    ring
  have hquad : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2) (6 * t) t := by
    convert h1.const_mul (3 : ℝ) using 1
    ring
  exact hdiv'.add hquad

private lemma hasDerivAt_tukeyDeriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2 + 6 * s)
      ((2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3 + 6) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hbase : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).const_add (1 : ℝ)
  have hden_d : HasDerivAt (fun s : ℝ ↦ (1 + s ^ 2) ^ 2) (2 * (1 + t ^ 2) * (2 * t)) t := by
    convert hbase.pow 2 using 1
    ring
  have hden_ne : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
  have hdiv := hnum.div hden_d hden_ne
  have hdiv' : HasDerivAt (fun s : ℝ ↦ 2 * s / (1 + s ^ 2) ^ 2)
      ((2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3) t := by
    convert hdiv using 1
    field_simp [show (1 + t ^ 2 : ℝ) ≠ 0 by positivity]
    ring
  have hlin : HasDerivAt (fun s : ℝ ↦ 6 * s) 6 t := by
    simpa using (hasDerivAt_id t).const_mul (6 : ℝ)
  exact hdiv'.add hlin

/-- Section 6.2: the scalar Tukey biweight function `φ(t) = t² / (1 + t²)` is `6`-weakly convex. -/
theorem isWeaklyConvex_tukeyPhi : NonsmoothOptimization.IsWeaklyConvex 6 tukeyPhi := by
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  have heq : (fun t : ℝ ↦ tukeyPhi t + (6 / 2 : ℝ) * ‖t‖ ^ 2) =
      fun t : ℝ ↦ tukeyPhi t + 3 * t ^ 2 := by
    funext t
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  set G : ℝ → ℝ := fun t ↦ 2 * t / (1 + t ^ 2) ^ 2 + 6 * t
  have hG_mono : Monotone G := by
    apply monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_tukeyDeriv t).differentiableAt)
    intro t
    rw [(hasDerivAt_tukeyDeriv t).deriv]
    have hpos : 0 < (1 + t ^ 2) ^ 3 := by positivity
    have hnum : (2 - 6 * t ^ 2) / (1 + t ^ 2) ^ 3 + 6 =
        (8 + 12 * t ^ 2 + 18 * t ^ 4 + 6 * t ^ 6) / (1 + t ^ 2) ^ 3 := by
      field_simp [hpos.ne']
      ring
    rw [hnum]
    positivity
  refine NonsmoothOptimization.convexOn_of_monotone_gradient (G := G) convex_univ (fun t _ ↦ ?_) ?_
  · rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_hasDerivAt]
    convert hasDerivAt_tukeyPhi_add_three_sq t using 1
    simp [InnerProductSpace.toDual_apply_apply, G]
  · intro x _ y _
    simp only [RCLike.inner_apply, conj_trivial]
    rcases le_total x y with hxy | hyx
    · have hG := hG_mono hxy
      nlinarith
    · have hG := hG_mono hyx
      nlinarith

/-- Section 6.2: the multivariate Tukey biweight objective `g(y) = ∑ i, φ(y_i - b_i)` is
`6`-weakly convex on `EuclideanSpace ℝ (Fin m)`. -/
theorem isWeaklyConvex_tukeyFun {m : ℕ} (b : EuclideanSpace ℝ (Fin m)) :
    NonsmoothOptimization.IsWeaklyConvex 6 (tukeyFun b) := by
  have hphi : ConvexOn ℝ Set.univ (fun t : ℝ ↦ tukeyPhi t + 3 * t ^ 2) := by
    have h := (NonsmoothOptimization.isWeaklyConvex_iff).1 isWeaklyConvex_tukeyPhi
    have heq : (fun t : ℝ ↦ tukeyPhi t + (6 / 2 : ℝ) * ‖t‖ ^ 2) =
        fun t : ℝ ↦ tukeyPhi t + 3 * t ^ 2 := by
      funext t
      rw [Real.norm_eq_abs, sq_abs]
      ring
    rwa [heq] at h
  rw [NonsmoothOptimization.isWeaklyConvex_iff]
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [tukeyFun_apply, EuclideanSpace.real_norm_sq_eq, smul_eq_mul]
  have hrew : ∀ z : EuclideanSpace ℝ (Fin m),
      (∑ i : Fin m, tukeyPhi (z i - b i)) + (6 / 2 : ℝ) * ∑ i : Fin m, (z i) ^ 2 =
        ∑ i : Fin m, ((tukeyPhi (z i - b i) + 3 * (z i - b i) ^ 2) +
          (6 * b i * z i - 3 * (b i) ^ 2)) := by
    intro z
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrew (a • x + b' • y), hrew x, hrew y, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : (a • x + b' • y) i - b i = a * (x i - b i) + b' * (y i - b i) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show a * x i + b' * y i - b i =
      a * (x i - b i) + b' * (y i - b i) + (a + b' - 1) * b i by ring, hab]
    ring
  have hcvx := hphi.2 (mem_univ (x i - b i)) (mem_univ (y i - b i)) ha hb' hab
  simp only [smul_eq_mul] at hcvx
  rw [hcomb]
  have hlin : 6 * b i * ((a • x + b' • y) i) - 3 * (b i) ^ 2 =
      a * (6 * b i * x i - 3 * (b i) ^ 2) + b' * (6 * b i * y i - 3 * (b i) ^ 2) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show 6 * b i * (a * x i + b' * y i) - 3 * b i ^ 2 =
      a * (6 * b i * x i - 3 * b i ^ 2) + b' * (6 * b i * y i - 3 * b i ^ 2) +
        3 * (a + b' - 1) * b i ^ 2 by ring, hab]
    ring
  linarith

end Tukey

end

end Papers.arxiv_2502_00525
