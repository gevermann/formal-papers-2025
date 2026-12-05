module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Pascal Schröter, "Learning
   and Leveraging Anisotropy Parameters in ANOVA Approximation", arXiv:2511.00251,
   https://arxiv.org/abs/2511.00251, DOI: https://doi.org/10.1007/s00041-026-10256-0. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00251.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Anisotropic Bandwidth Allocation and Benchmark Models (`arXiv:2511.00251`)

This module formalizes Section 4 and the analytical benchmark constructions
of Section 5 of Felix Bartel and Pascal Schröter, *Learning and
Leveraging Anisotropy Parameters in ANOVA Approximation* (`arXiv:2511.00251`):

* Strict monotonicity, continuity, asymptotic boundary behavior, and unique solvability of the
  Lagrange multiplier budget equation `\eqref{eq:optimallambda}` for any frequency budget
  `m > 1`.
* Lemma `optimalbandwidth`: feasibility, equalized directional error
  bounds, and global convexity-based optimality of `optBandwidthValue` for the constrained
  minimization problem `\eqref{eq:opti}`, together with the `d = 2`, `(s₁, s₂) = (1, 3)` box vs.
  cube convergence rate comparison (`m^{-3/2}` vs. `m^{-1}`).
* Analytical properties of the Bernoulli polynomial benchmark (Section 5.1, `p₂` and `p₄`), the
  algebraic inverse benchmark `a(x) f(x) = 1` (Section 5.2), the decibel signal-to-noise ratio
  `snrDb`, and a joint non-vacuity witness exercising the full pipeline on a concrete
  non-degenerate `d = 2` domain instance.

## Main declarations

* `Papers.arxiv_2511_00251.existsUnique_optBandwidthLambda`
* `Papers.arxiv_2511_00251.optimalBandwidth_feasible_and_global_min`
* `Papers.arxiv_2511_00251.anisotropic_box_vs_cube_d2_example`
* `Papers.arxiv_2511_00251.snrDb`, `Papers.arxiv_2511_00251.bernoulliPoly2`,
  `Papers.arxiv_2511_00251.bernoulliPoly4`, `Papers.arxiv_2511_00251.algInvCoeff`,
  `Papers.arxiv_2511_00251.algInvFun`
* `Papers.arxiv_2511_00251.joint_pipeline_nonvacuity_witness`

## Source correspondence

* `main.tex`, Section 2.2 (`main.tex:1530-1540`):
  `anisotropic_box_vs_cube_d2_example`.
* `main.tex`, Section 4:
  - Equation `\eqref{eq:optimallambda}`: `existsUnique_optBandwidthLambda`.
  - Equation `\eqref{eq:opti}` and Lemma `\label{optimalbandwidth}`:
    `optimalBandwidth_feasible_and_global_min`.
* `main.tex`, Section 5:
  - Equation (lines 1971–1973): `snrDb`.
  - Section 5.1 (lines 1989–2002): `bernoulliPoly2`, `bernoulliPoly4`, `bernoulliPoly_integrals`.
  - Section 5.2 (lines 2101–2108): `algInvCoeff`, `algInvFun`,
    `algInvCoeff_pos_and_mul_eq_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped Interval

namespace Papers.arxiv_2511_00251

/-! ### 1. Positivity and Monotonicity of the Lagrange Budget Function (Section 4) -/

/-- `optBandwidthA J s` is strictly positive whenever `J` is nonempty and `s > 0` on `J`. -/
lemma optBandwidthA_pos {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty) {s : Fin d → ℝ}
    (hs : ∀ j ∈ J, 0 < s j) : 0 < optBandwidthA J s := by
  rw [optBandwidthA_def]
  have hsum : 0 < ∑ j ∈ J, (s j)⁻¹ :=
    Finset.sum_pos (fun j hj => inv_pos.mpr (hs j hj)) hJ
  linarith

/-- `optBandwidthB u J C s mFixed` is strictly positive under positive weights `C > 0` and
fixed bandwidths `mFixed > 1` outside `J`. -/
lemma optBandwidthB_pos {d : ℕ} {u J : Finset (Fin d)} {C : Fin d → ℝ} (s : Fin d → ℝ)
    {mFixed : Fin d → ℝ} (hC : ∀ j ∈ J, 0 < C j) (hm : ∀ j ∈ u \ J, 1 < mFixed j) :
    0 < optBandwidthB u J C s mFixed := by
  rw [optBandwidthB_def]
  refine mul_pos ?_ ?_
  · exact Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hC j hj) _
  · exact Finset.prod_pos fun j hj => sub_pos.mpr (hm j hj)

/-- Each summand `lam ↦ B_u^{1/(1+A_u)} (lam * A_u)^{-A_u/(1+A_u)}` is strictly decreasing on
`(0, ∞)` when `A_u > 0` and `B_u > 0`. -/
private lemma optBandwidthTerm_strictAntiOn {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    StrictAntiOn (fun lam : ℝ => B ^ ((1 + A)⁻¹) * (lam * A) ^ (-(A / (1 + A)))) (Ioi 0) := by
  intro x hx y hy hxy
  have hBpow : 0 < B ^ ((1 + A)⁻¹) := Real.rpow_pos_of_pos hB _
  refine mul_lt_mul_of_pos_left ?_ hBpow
  have hexp : -(A / (1 + A)) < 0 := neg_lt_zero.mpr (div_pos hA (by linarith))
  exact Real.rpow_lt_rpow_of_neg (mul_pos hx hA) (mul_lt_mul_of_pos_right hxy hA) hexp

/-- Each summand of `optBandwidthLambdaEq` is continuous on `(0, ∞)`. -/
private lemma optBandwidthTerm_continuousOn {A B : ℝ} (hA : 0 < A) :
    ContinuousOn (fun lam : ℝ => B ^ ((1 + A)⁻¹) * (lam * A) ^ (-(A / (1 + A)))) (Ioi 0) := by
  refine continuousOn_const.mul ?_
  refine ContinuousOn.rpow_const (continuousOn_id.mul continuousOn_const) ?_
  intro x hx
  exact Or.inl (mul_pos hx hA).ne'

/-- `optBandwidthLambdaEq` is strictly antitone on `(0, ∞)`. -/
theorem optBandwidthLambdaEq_strictAntiOn {d : ℕ} {U : Finset (Finset (Fin d))}
    (hU : U.Nonempty) {J : Finset (Fin d) → Finset (Fin d)}
    (hJ : ∀ u ∈ U, (J u).Nonempty) {C s mFixed : Finset (Fin d) → Fin d → ℝ}
    (hC : ∀ u ∈ U, ∀ j ∈ J u, 0 < C u j) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j)
    (hm : ∀ u ∈ U, ∀ j ∈ u \ J u, 1 < mFixed u j) :
    StrictAntiOn (optBandwidthLambdaEq U J C s mFixed) (Ioi 0) := by
  intro x hx y hy hxy
  rw [optBandwidthLambdaEq_def, optBandwidthLambdaEq_def]
  refine Finset.sum_lt_sum_of_nonempty hU fun u hu => ?_
  exact optBandwidthTerm_strictAntiOn (optBandwidthA_pos (hJ u hu) (hs u hu))
    (optBandwidthB_pos (s u) (hC u hu) (hm u hu)) hx hy hxy

/-- `optBandwidthLambdaEq` is continuous on `(0, ∞)`. -/
theorem optBandwidthLambdaEq_continuousOn {d : ℕ} {U : Finset (Finset (Fin d))}
    {J : Finset (Fin d) → Finset (Fin d)} (hJ : ∀ u ∈ U, (J u).Nonempty)
    (C : Finset (Fin d) → Fin d → ℝ) {s : Finset (Fin d) → Fin d → ℝ}
    (mFixed : Finset (Fin d) → Fin d → ℝ) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j) :
    ContinuousOn (optBandwidthLambdaEq U J C s mFixed) (Ioi 0) := by
  induction U using Finset.induction_on with
  | empty =>
    have hempty : optBandwidthLambdaEq ∅ J C s mFixed = fun _ => 0 := by
      ext lam; rw [optBandwidthLambdaEq_def, Finset.sum_empty]
    rw [hempty]
    exact continuousOn_const
  | @insert u U' hu ih =>
    have hfun : optBandwidthLambdaEq (insert u U') J C s mFixed = fun lam =>
        optBandwidthB u (J u) (C u) (s u) (mFixed u) ^ ((1 + optBandwidthA (J u) (s u))⁻¹) *
          (lam * optBandwidthA (J u) (s u)) ^
            (-(optBandwidthA (J u) (s u) / (1 + optBandwidthA (J u) (s u)))) +
        optBandwidthLambdaEq U' J C s mFixed lam := by
      ext lam
      rw [optBandwidthLambdaEq_def, optBandwidthLambdaEq_def, Finset.sum_insert hu]
    rw [hfun]
    exact (optBandwidthTerm_continuousOn (optBandwidthA_pos (hJ u (mem_insert_self u U'))
      (hs u (mem_insert_self u U')))).add
      (ih (fun v hv => hJ v (mem_insert_of_mem hv)) (fun v hv => hs v (mem_insert_of_mem hv)))

/-- As `lam → ∞`, `optBandwidthLambdaEq` tends to `0`. -/
theorem tendsto_optBandwidthLambdaEq_atTop {d : ℕ} {U : Finset (Finset (Fin d))}
    {J : Finset (Fin d) → Finset (Fin d)} (hJ : ∀ u ∈ U, (J u).Nonempty)
    (C : Finset (Fin d) → Fin d → ℝ) {s : Finset (Fin d) → Fin d → ℝ}
    (mFixed : Finset (Fin d) → Fin d → ℝ) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j) :
    Tendsto (optBandwidthLambdaEq U J C s mFixed) atTop (𝓝 0) := by
  induction U using Finset.induction_on with
  | empty =>
    have hempty : optBandwidthLambdaEq ∅ J C s mFixed = fun _ => 0 := by
      ext lam; rw [optBandwidthLambdaEq_def, Finset.sum_empty]
    rw [hempty]
    exact tendsto_const_nhds
  | @insert u U' hu ih =>
    have hfun : optBandwidthLambdaEq (insert u U') J C s mFixed = fun lam =>
        optBandwidthB u (J u) (C u) (s u) (mFixed u) ^ ((1 + optBandwidthA (J u) (s u))⁻¹) *
          (lam * optBandwidthA (J u) (s u)) ^
            (-(optBandwidthA (J u) (s u) / (1 + optBandwidthA (J u) (s u)))) +
        optBandwidthLambdaEq U' J C s mFixed lam := by
      ext lam
      rw [optBandwidthLambdaEq_def, optBandwidthLambdaEq_def, Finset.sum_insert hu]
    rw [hfun, ← add_zero (0 : ℝ)]
    refine Tendsto.add ?_
      (ih (fun v hv => hJ v (mem_insert_of_mem hv)) (fun v hv => hs v (mem_insert_of_mem hv)))
    set Au := optBandwidthA (J u) (s u)
    have hA : 0 < Au := optBandwidthA_pos (hJ u (mem_insert_self u U'))
      (hs u (mem_insert_self u U'))
    have hexp : 0 < Au / (1 + Au) := div_pos hA (by linarith)
    have hmul : Tendsto (fun lam : ℝ => lam * Au) atTop atTop :=
      Tendsto.atTop_mul_const hA tendsto_id
    simpa only [Function.comp_apply, mul_zero] using
      tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hexp).comp hmul)

/-- As `lam → 0⁺`, `optBandwidthLambdaEq` tends to `+∞` whenever `U` is nonempty. -/
theorem tendsto_optBandwidthLambdaEq_nhdsGT_zero {d : ℕ} {U : Finset (Finset (Fin d))}
    (hU : U.Nonempty) {J : Finset (Fin d) → Finset (Fin d)}
    (hJ : ∀ u ∈ U, (J u).Nonempty) {C s mFixed : Finset (Fin d) → Fin d → ℝ}
    (hC : ∀ u ∈ U, ∀ j ∈ J u, 0 < C u j) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j)
    (hm : ∀ u ∈ U, ∀ j ∈ u \ J u, 1 < mFixed u j) :
    Tendsto (optBandwidthLambdaEq U J C s mFixed) (𝓝[>] 0) atTop := by
  obtain ⟨u₀, hu₀⟩ := hU
  have hnonneg : ∀ u ∈ U, ∀ lam ∈ Ioi (0 : ℝ),
      0 ≤ optBandwidthB u (J u) (C u) (s u) (mFixed u) ^
          ((1 + optBandwidthA (J u) (s u))⁻¹) *
        (lam * optBandwidthA (J u) (s u)) ^
          (-(optBandwidthA (J u) (s u) / (1 + optBandwidthA (J u) (s u)))) := by
    intro u hu lam hlam
    have hA := optBandwidthA_pos (hJ u hu) (hs u hu)
    have hB := optBandwidthB_pos (s u) (hC u hu) (hm u hu)
    exact mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg (mul_pos hlam hA).le _)
  have hge : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
      optBandwidthB u₀ (J u₀) (C u₀) (s u₀) (mFixed u₀) ^
          ((1 + optBandwidthA (J u₀) (s u₀))⁻¹) *
        (lam * optBandwidthA (J u₀) (s u₀)) ^
          (-(optBandwidthA (J u₀) (s u₀) / (1 + optBandwidthA (J u₀) (s u₀)))) ≤
      optBandwidthLambdaEq U J C s mFixed lam := by
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    rw [optBandwidthLambdaEq_def]
    exact Finset.single_le_sum (fun u hu => hnonneg u hu lam hlam) hu₀
  refine tendsto_atTop_mono' _ hge ?_
  set A₀ := optBandwidthA (J u₀) (s u₀)
  set B₀ := optBandwidthB u₀ (J u₀) (C u₀) (s u₀) (mFixed u₀)
  have hA₀ : 0 < A₀ := optBandwidthA_pos (hJ u₀ hu₀) (hs u₀ hu₀)
  have hB₀ : 0 < B₀ := optBandwidthB_pos (s u₀) (hC u₀ hu₀) (hm u₀ hu₀)
  have hBpow : 0 < B₀ ^ ((1 + A₀)⁻¹) := Real.rpow_pos_of_pos hB₀ _
  have hexp : 0 < A₀ / (1 + A₀) := div_pos hA₀ (by linarith)
  have hinv_tendsto : Tendsto (fun lam : ℝ => (lam * A₀)⁻¹) (𝓝[>] 0) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero ?_
    have h0 : Tendsto (fun lam : ℝ => lam * A₀) (𝓝[>] 0) (𝓝 (0 * A₀)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).mul tendsto_const_nhds
    rw [zero_mul] at h0
    refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact mul_pos hlam hA₀
  have hrpow : Tendsto (fun lam : ℝ => (lam * A₀) ^ (-(A₀ / (1 + A₀)))) (𝓝[>] 0) atTop := by
    have heq : (fun lam : ℝ => (lam * A₀) ^ (-(A₀ / (1 + A₀)))) =ᶠ[𝓝[>] 0]
        fun lam : ℝ => ((lam * A₀)⁻¹) ^ (A₀ / (1 + A₀)) := by
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [Real.rpow_neg_eq_inv_rpow, Real.inv_rpow (mul_pos hlam hA₀).le]
    rw [tendsto_congr' heq]
    exact (tendsto_rpow_atTop hexp).comp hinv_tendsto
  exact Tendsto.const_mul_atTop hBpow hrpow

/-- **Existence and uniqueness of the Lagrange multiplier `λ > 0`** in Equation
`\eqref{eq:optimallambda}` of Lemma `optimalbandwidth` for any frequency budget `m > 1`. -/
theorem existsUnique_optBandwidthLambda {d : ℕ} {U : Finset (Finset (Fin d))}
    (hU : U.Nonempty) {J : Finset (Fin d) → Finset (Fin d)}
    (hJ : ∀ u ∈ U, (J u).Nonempty) {C s mFixed : Finset (Fin d) → Fin d → ℝ}
    (hC : ∀ u ∈ U, ∀ j ∈ J u, 0 < C u j) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j)
    (hm : ∀ u ∈ U, ∀ j ∈ u \ J u, 1 < mFixed u j) {m : ℝ} (hm1 : 1 < m) :
    ∃! lam : ℝ, 0 < lam ∧ optBandwidthLambdaEq U J C s mFixed lam = m - 1 := by
  have hm_pos : 0 < m - 1 := sub_pos.mpr hm1
  have h_top := tendsto_optBandwidthLambdaEq_atTop hJ C mFixed hs
  have h_zero := tendsto_optBandwidthLambdaEq_nhdsGT_zero hU hJ hC hs hm
  obtain ⟨b₀, hb₀⟩ := eventually_atTop.mp ((tendsto_order.mp h_top).2 (m - 1) hm_pos)
  set b : ℝ := max b₀ 1
  have hb_gt : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb_lt : optBandwidthLambdaEq U J C s mFixed b < m - 1 := hb₀ b (le_max_left _ _)
  have h_ev := (tendsto_atTop.mp h_zero) m
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.mem_nhdsWithin_iff.mp h_ev
  set a : ℝ := min (b / 2) (δ / 2)
  have ha_pos : 0 < a := lt_min (half_pos hb_gt) (half_pos hδ_pos)
  have ha_lt_b : a < b := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb_gt)
  have ha_gt : m - 1 < optBandwidthLambdaEq U J C s mFixed a := by
    have hge_m : m ≤ optBandwidthLambdaEq U J C s mFixed a := by
      refine hδ_mem ⟨?_, ha_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
    linarith
  have hcont : ContinuousOn (optBandwidthLambdaEq U J C s mFixed) (Icc a b) :=
    (optBandwidthLambdaEq_continuousOn hJ C mFixed hs).mono fun x hx =>
      lt_of_lt_of_le ha_pos hx.1
  have hivt := intermediate_value_Icc' ha_lt_b.le hcont
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := hivt ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨lam, ⟨lt_of_lt_of_le ha_pos hlam_mem.1, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  exact (optBandwidthLambdaEq_strictAntiOn hU hJ hC hs hm).injOn hlam'_pos
    (lt_of_lt_of_le ha_pos hlam_mem.1) (hlam'_eq.trans hlam_eq.symm)

/-! ### 2. Lemma `optimalbandwidth`: Feasibility and Global Optimality -/

/-- Power-law algebraic identity for the optimal bandwidths in Lemma `optimalbandwidth`. -/
private lemma optBandwidthValue_sub_one_rpow {d : ℕ} {u J : Finset (Fin d)}
    {C s mFixed : Fin d → ℝ} (hC : ∀ j ∈ J, 0 < C j) (hs : ∀ j ∈ J, 0 < s j)
    (hm : ∀ j ∈ u \ J, 1 < mFixed j) {lam : ℝ} (hlam : 0 < lam) {j : Fin d} (hj : j ∈ J) :
    C j * (optBandwidthValue u J C s mFixed lam j - 1) ^ (-2 * s j) =
      (lam * optBandwidthB u J C s mFixed * optBandwidthA J s) ^
        ((1 + optBandwidthA J s)⁻¹) := by
  have hJ_ne : J.Nonempty := ⟨j, hj⟩
  set Au := optBandwidthA J s
  set Bu := optBandwidthB u J C s mFixed
  have hA : 0 < Au := optBandwidthA_pos hJ_ne hs
  have hB : 0 < Bu := optBandwidthB_pos s hC hm
  have hCj : 0 < C j := hC j hj
  have hsj : 0 < s j := hs j hj
  set Z : ℝ := (lam * Bu * Au) ^ ((1 + Au)⁻¹)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (mul_pos (mul_pos hlam hB) hA) _
  rw [optBandwidthValue_def]
  split_ifs
  rw [add_sub_cancel_right, ← Real.rpow_mul (div_pos hCj hZ).le]
  have hexp : (2 * s j)⁻¹ * (-2 * s j) = -1 := by
    field_simp [hsj.ne']
  rw [hexp, Real.rpow_neg_one, inv_div, mul_div_cancel₀ _ hCj.ne']

/-- Product of `(optBandwidthValue - 1)` over `u` simplifies to the summand in
`optBandwidthLambdaEq`. -/
private lemma prod_optBandwidthValue_sub_one {d : ℕ} {u J : Finset (Fin d)} (hJu : J ⊆ u)
    (hJ : J.Nonempty) {C s mFixed : Fin d → ℝ} (hC : ∀ j ∈ J, 0 < C j)
    (hs : ∀ j ∈ J, 0 < s j) (hm : ∀ j ∈ u \ J, 1 < mFixed j) {lam : ℝ} (hlam : 0 < lam) :
    ∏ j ∈ u, (optBandwidthValue u J C s mFixed lam j - 1) =
      optBandwidthB u J C s mFixed ^ ((1 + optBandwidthA J s)⁻¹) *
        (lam * optBandwidthA J s) ^ (-(optBandwidthA J s / (1 + optBandwidthA J s))) := by
  set Au := optBandwidthA J s
  set Bu := optBandwidthB u J C s mFixed
  have hA : 0 < Au := optBandwidthA_pos hJ hs
  have hB : 0 < Bu := optBandwidthB_pos s hC hm
  have hA1 : 0 < 1 + Au := by linarith
  set Z : ℝ := (lam * Bu * Au) ^ ((1 + Au)⁻¹)
  have hZ : 0 < Z := Real.rpow_pos_of_pos (mul_pos (mul_pos hlam hB) hA) _
  rw [← Finset.prod_sdiff hJu]
  have h_outside : ∏ j ∈ u \ J, (optBandwidthValue u J C s mFixed lam j - 1) =
      ∏ j ∈ u \ J, (mFixed j - 1) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [optBandwidthValue_def]
    split_ifs with h
    · exact absurd h (Finset.mem_sdiff.mp hj).2
    · rfl
  have h_inside : ∏ j ∈ J, (optBandwidthValue u J C s mFixed lam j - 1) =
      (∏ j ∈ J, (C j) ^ ((2 * s j)⁻¹)) * Z ^ (-Au) := by
    have hterm : ∀ j ∈ J, optBandwidthValue u J C s mFixed lam j - 1 =
        (C j) ^ ((2 * s j)⁻¹) * Z ^ (-(2 * s j)⁻¹) := by
      intro j hj
      rw [optBandwidthValue_def]
      split_ifs
      rw [add_sub_cancel_right, Real.div_rpow (hC j hj).le hZ.le, div_eq_mul_inv,
        ← Real.rpow_neg hZ.le]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hZ]
    congr 2
    dsimp only [Au]
    rw [optBandwidthA_def]
    have hsum_eq : ∑ j ∈ J, -(2 * s j)⁻¹ = -(1 / 2 * ∑ j ∈ J, (s j)⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    exact hsum_eq
  rw [h_outside, h_inside]
  have hB_eq : (∏ j ∈ J, (C j) ^ ((2 * s j)⁻¹)) * (∏ j ∈ u \ J, (mFixed j - 1)) = Bu :=
    (optBandwidthB_def u J C s mFixed).symm
  calc (∏ j ∈ u \ J, (mFixed j - 1)) * ((∏ j ∈ J, (C j) ^ ((2 * s j)⁻¹)) * Z ^ (-Au))
      = Bu * Z ^ (-Au) := by rw [← hB_eq]; ring
    _ = Bu * ((lam * Bu * Au) ^ ((1 + Au)⁻¹)) ^ (-Au) := rfl
    _ = Bu * (lam * Bu * Au) ^ ((1 + Au)⁻¹ * (-Au)) := by
          rw [← Real.rpow_mul (mul_pos (mul_pos hlam hB) hA).le]
    _ = Bu * (Bu * (lam * Au)) ^ (-(Au / (1 + Au))) := by
          have : lam * Bu * Au = Bu * (lam * Au) := by ring
          have hexp : (1 + Au)⁻¹ * (-Au) = -(Au / (1 + Au)) := by ring
          rw [this, hexp]
    _ = Bu * (Bu ^ (-(Au / (1 + Au))) * (lam * Au) ^ (-(Au / (1 + Au)))) := by
          rw [Real.mul_rpow hB.le (mul_pos hlam hA).le]
    _ = (Bu ^ (1 : ℝ) * Bu ^ (-(Au / (1 + Au)))) * (lam * Au) ^ (-(Au / (1 + Au))) := by
          rw [Real.rpow_one]; ring
    _ = Bu ^ ((1 + Au)⁻¹) * (lam * Au) ^ (-(Au / (1 + Au))) := by
          rw [← Real.rpow_add hB]
          congr 2
          field_simp [hA1.ne']
          ring

/-- Tangent-line convexity inequality `B * w^{-A} ≥ B * z^{-A} - A * B * z^{-A - 1} * (w - z)`
for `A, B, w, z > 0`. -/
private lemma rpow_neg_tangent_ineq {A B w z : ℝ} (hA : 0 < A) (hB : 0 < B) (hw : 0 < w)
    (hz : 0 < z) :
    B * z ^ (-A) - A * B * z ^ (-A - 1) * (w - z) ≤ B * w ^ (-A) := by
  have hunit : z ^ (-A) - A * z ^ (-A - 1) * (w - z) ≤ w ^ (-A) := by
    rcases lt_trichotomy z w with hlt | rfl | hgt
    · have hcont : ContinuousOn (fun x : ℝ => x ^ (-A)) (Icc z w) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (lt_of_lt_of_le hz hx.1).ne'
      have hderiv : ∀ x ∈ Ioo z w, HasDerivAt (fun t : ℝ => t ^ (-A)) ((-A) * x ^ (-A - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hz hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-A))
        (fun x : ℝ => (-A) * x ^ (-A - 1)) hlt hcont hderiv
      have hc_le : c ^ (-A - 1) ≤ z ^ (-A - 1) :=
        Real.rpow_le_rpow_of_nonpos hz hc.1.le (by linarith)
      have hmvt : w ^ (-A) - z ^ (-A) = (-A) * c ^ (-A - 1) * (w - z) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      have h1 : (-A) * z ^ (-A - 1) ≤ (-A) * c ^ (-A - 1) := by nlinarith
      have h2 : (-A) * z ^ (-A - 1) * (w - z) ≤ w ^ (-A) - z ^ (-A) := by
        rw [hmvt]
        exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hlt.le)
      linarith
    · simp
    · have hcont : ContinuousOn (fun x : ℝ => x ^ (-A)) (Icc w z) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx =>
          Or.inl (lt_of_lt_of_le hw hx.1).ne'
      have hderiv : ∀ x ∈ Ioo w z, HasDerivAt (fun t : ℝ => t ^ (-A)) ((-A) * x ^ (-A - 1)) x :=
        fun x hx => Real.hasDerivAt_rpow_const (Or.inl (lt_trans hw hx.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ => x ^ (-A))
        (fun x : ℝ => (-A) * x ^ (-A - 1)) hgt hcont hderiv
      have hz_le : z ^ (-A - 1) ≤ c ^ (-A - 1) :=
        Real.rpow_le_rpow_of_nonpos (lt_trans hw hc.1) hc.2.le (by linarith)
      have hmvt : z ^ (-A) - w ^ (-A) = (-A) * c ^ (-A - 1) * (z - w) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hgt.ne')]
      have h1 : (-A) * c ^ (-A - 1) ≤ (-A) * z ^ (-A - 1) := by nlinarith
      have h2 : z ^ (-A) - w ^ (-A) ≤ (-A) * z ^ (-A - 1) * (z - w) := by
        rw [hmvt]
        exact mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hgt.le)
      linarith
  have hmul := mul_le_mul_of_nonneg_left hunit hB.le
  linarith

/-- **Lemma `optimalbandwidth`** (Section 4):
For `lam > 0` solving `\eqref{eq:optimallambda}`, the closed-form bandwidth assignment
`mOpt u j = optBandwidthValue u (J u) (C u) (s u) (mFixed u) lam j`:
1. Satisfies `1 < mOpt u j` for all `j ∈ u` and preserves fixed bandwidths `mFixed u j` outside
   `J u`;
2. Equalizes the directional Sobolev error terms across all `j ∈ J u` to
   `z_u = (lam * B_u * A_u)^{1/(1 + A_u)}`;
3. Satisfies the exact frequency budget constraint `optBandwidthConstraint U mOpt = m - 1`; and
4. Globally minimizes the anisotropic truncation objective `optBandwidthObjective` over **all**
   feasible bandwidth assignments `m'` satisfying `1 < m' u j`, `m' u j = mFixed u j` outside
   `J u`, and `optBandwidthConstraint U m' = m - 1`. -/
theorem optimalBandwidth_feasible_and_global_min {d : ℕ} {U : Finset (Finset (Fin d))}
    {J : Finset (Fin d) → Finset (Fin d)} (hJu : ∀ u ∈ U, J u ⊆ u)
    (hJ : ∀ u ∈ U, (J u).Nonempty) {C s mFixed : Finset (Fin d) → Fin d → ℝ}
    (hC : ∀ u ∈ U, ∀ j ∈ J u, 0 < C u j) (hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j)
    (hm : ∀ u ∈ U, ∀ j ∈ u \ J u, 1 < mFixed u j) {m lam : ℝ} (hlam : 0 < lam)
    (hlam_eq : optBandwidthLambdaEq U J C s mFixed lam = m - 1) :
    let mOpt : Finset (Fin d) → Fin d → ℝ :=
      fun u j => optBandwidthValue u (J u) (C u) (s u) (mFixed u) lam j
    (∀ u ∈ U, ∀ j ∈ u, 1 < mOpt u j) ∧
    (∀ u ∈ U, ∀ j ∈ u \ J u, mOpt u j = mFixed u j) ∧
    optBandwidthConstraint U mOpt = m - 1 ∧
    ∀ m' : Finset (Fin d) → Fin d → ℝ,
      (∀ u ∈ U, ∀ j ∈ u, 1 < m' u j) →
      (∀ u ∈ U, ∀ j ∈ u \ J u, m' u j = mFixed u j) →
      optBandwidthConstraint U m' = m - 1 →
      optBandwidthObjective U J C s hJ mOpt ≤ optBandwidthObjective U J C s hJ m' := by
  intro mOpt
  have hmOpt_gt : ∀ u ∈ U, ∀ j ∈ u, 1 < mOpt u j := by
    intro u hu j hj
    dsimp only [mOpt]
    rw [optBandwidthValue_def]
    split_ifs with hjJ
    · have hA := optBandwidthA_pos (hJ u hu) (hs u hu)
      have hB := optBandwidthB_pos (s u) (hC u hu) (hm u hu)
      have hZ := Real.rpow_pos_of_pos (mul_pos (mul_pos hlam hB) hA)
        ((1 + optBandwidthA (J u) (s u))⁻¹)
      have hpos := Real.rpow_pos_of_pos (div_pos (hC u hu j hjJ) hZ) ((2 * s u j)⁻¹)
      linarith
    · exact hm u hu j (Finset.mem_sdiff.mpr ⟨hj, hjJ⟩)
  have hmOpt_fixed : ∀ u ∈ U, ∀ j ∈ u \ J u, mOpt u j = mFixed u j := by
    intro u _ j hj
    dsimp only [mOpt]
    rw [optBandwidthValue_def]
    split_ifs with h
    · exact absurd h (Finset.mem_sdiff.mp hj).2
    · rfl
  have hmOpt_budget : optBandwidthConstraint U mOpt = m - 1 := by
    rw [optBandwidthConstraint_def, ← hlam_eq, optBandwidthLambdaEq_def]
    refine Finset.sum_congr rfl fun u hu => ?_
    exact prod_optBandwidthValue_sub_one (hJu u hu) (hJ u hu) (hC u hu) (hs u hu) (hm u hu) hlam
  refine ⟨hmOpt_gt, hmOpt_fixed, hmOpt_budget, ?_⟩
  intro m' hm'_gt hm'_fixed hm'_budget
  rw [optBandwidthObjective_def, optBandwidthObjective_def]
  set zStar : Finset (Fin d) → ℝ := fun u =>
    let Au := optBandwidthA (J u) (s u)
    let Bu := optBandwidthB u (J u) (C u) (s u) (mFixed u)
    (lam * Bu * Au) ^ ((1 + Au)⁻¹)
  set wObj : Finset (Fin d) → ℝ := fun u =>
    if hu : u ∈ U then
      (J u).sup' (hJ u hu) fun j => C u j * (m' u j - 1) ^ (-2 * s u j)
    else
      0
  have hobj_opt : ∀ (u : Finset (Fin d)) (hu : u ∈ U),
      (J u).sup' (hJ u hu) (fun j => C u j * (mOpt u j - 1) ^ (-2 * s u j)) = zStar u := by
    intro u hu
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le (hJ u hu) _ fun j hj => ?_
      exact (optBandwidthValue_sub_one_rpow (hC u hu) (hs u hu) (hm u hu) hlam hj).le
    · obtain ⟨j₀, hj₀⟩ := hJ u hu
      exact (optBandwidthValue_sub_one_rpow (hC u hu) (hs u hu) (hm u hu) hlam hj₀).symm.trans_le
        (Finset.le_sup' (fun j => C u j * (mOpt u j - 1) ^ (-2 * s u j)) hj₀)
  have hwObj_pos : ∀ u ∈ U, 0 < wObj u := by
    intro u hu
    obtain ⟨j₀, hj₀⟩ := hJ u hu
    dsimp only [wObj]
    split_ifs
    refine lt_of_lt_of_le ?_
      (Finset.le_sup' (fun j => C u j * (m' u j - 1) ^ (-2 * s u j)) hj₀)
    exact mul_pos (hC u hu j₀ hj₀)
      (Real.rpow_pos_of_pos (sub_pos.mpr (hm'_gt u hu j₀ (hJu u hu hj₀))) _)
  have hprod_ge : ∀ u ∈ U,
      optBandwidthB u (J u) (C u) (s u) (mFixed u) * (wObj u) ^ (-optBandwidthA (J u) (s u)) ≤
        ∏ j ∈ u, (m' u j - 1) := by
    intro u hu
    set Au := optBandwidthA (J u) (s u)
    set Bu := optBandwidthB u (J u) (C u) (s u) (mFixed u)
    have hw_u : 0 < wObj u := hwObj_pos u hu
    rw [← Finset.prod_sdiff (hJu u hu)]
    have h_out : ∏ j ∈ u \ J u, (m' u j - 1) = ∏ j ∈ u \ J u, (mFixed u j - 1) :=
      Finset.prod_congr rfl fun j hj => by rw [hm'_fixed u hu j hj]
    have h_in : (∏ j ∈ J u, (C u j) ^ ((2 * s u j)⁻¹)) * (wObj u) ^ (-Au) ≤
        ∏ j ∈ J u, (m' u j - 1) := by
      have hterm : ∀ j ∈ J u,
          (C u j) ^ ((2 * s u j)⁻¹) * (wObj u) ^ (-(2 * s u j)⁻¹) ≤ m' u j - 1 := by
        intro j hj
        have hCj : 0 < C u j := hC u hu j hj
        have hsj : 0 < s u j := hs u hu j hj
        have hmj : 0 < m' u j - 1 := sub_pos.mpr (hm'_gt u hu j (hJu u hu hj))
        have hle_w : C u j * (m' u j - 1) ^ (-2 * s u j) ≤ wObj u := by
          dsimp only [wObj]
          split_ifs
          exact Finset.le_sup' (fun i => C u i * (m' u i - 1) ^ (-2 * s u i)) hj
        have hdiv : C u j / wObj u ≤ (m' u j - 1) ^ (2 * s u j) := by
          rw [div_le_iff₀ hw_u]
          have hmul := mul_le_mul_of_nonneg_right hle_w (Real.rpow_nonneg hmj.le (2 * s u j))
          have hzero : -2 * s u j + 2 * s u j = 0 := by ring
          rw [mul_assoc, ← Real.rpow_add hmj, hzero, Real.rpow_zero, mul_one] at hmul
          exact hmul.trans_eq (mul_comm _ _)
        have hexp_nonneg : 0 ≤ (2 * s u j)⁻¹ := inv_nonneg.mpr (by positivity)
        have hrpow := Real.rpow_le_rpow (div_pos hCj hw_u).le hdiv hexp_nonneg
        rw [← Real.rpow_mul hmj.le, mul_inv_cancel₀ (mul_ne_zero two_ne_zero hsj.ne'),
          Real.rpow_one, Real.div_rpow hCj.le hw_u.le, div_eq_mul_inv, ← Real.rpow_neg hw_u.le]
          at hrpow
        exact hrpow
      have hprod_le : ∏ j ∈ J u, (C u j) ^ ((2 * s u j)⁻¹) * (wObj u) ^ (-(2 * s u j)⁻¹) ≤
          ∏ j ∈ J u, (m' u j - 1) := by
        have hnonneg : ∀ j ∈ J u,
            0 ≤ (C u j) ^ ((2 * s u j)⁻¹) * (wObj u) ^ (-(2 * s u j)⁻¹) := fun j hj =>
          mul_nonneg (Real.rpow_nonneg (hC u hu j hj).le _) (Real.rpow_nonneg hw_u.le _)
        suffices hsub : ∀ S : Finset (Fin d), S ⊆ J u →
            ∏ j ∈ S, (C u j) ^ ((2 * s u j)⁻¹) * (wObj u) ^ (-(2 * s u j)⁻¹) ≤
              ∏ j ∈ S, (m' u j - 1) from hsub (J u) Finset.Subset.rfl
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; simp
        | @insert a S' ha ih =>
          intro hSub
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have haJ : a ∈ J u := hSub (mem_insert_self a S')
          have hS'J : S' ⊆ J u := fun j hj => hSub (mem_insert_of_mem hj)
          exact mul_le_mul (hterm a haJ) (ih hS'J)
            (Finset.prod_nonneg fun j hj => hnonneg j (hS'J hj))
            (le_trans (hnonneg a haJ) (hterm a haJ))
      refine le_trans ?_ hprod_le
      have hexp_eq : -Au = ∑ j ∈ J u, -(2 * s u j)⁻¹ := by
        dsimp only [Au]
        rw [optBandwidthA_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hw_u, hexp_eq]
    rw [h_out]
    have hB_def : Bu = (∏ j ∈ J u, (C u j) ^ ((2 * s u j)⁻¹)) * ∏ j ∈ u \ J u, (mFixed u j - 1) :=
      optBandwidthB_def u (J u) (C u) (s u) (mFixed u)
    calc Bu * (wObj u) ^ (-Au)
        = ((∏ j ∈ J u, (C u j) ^ ((2 * s u j)⁻¹)) * (wObj u) ^ (-Au)) *
            ∏ j ∈ u \ J u, (mFixed u j - 1) := by rw [hB_def]; ring
      _ ≤ (∏ j ∈ J u, (m' u j - 1)) * ∏ j ∈ u \ J u, (mFixed u j - 1) :=
            mul_le_mul_of_nonneg_right h_in
              (Finset.prod_nonneg fun j hj => sub_nonneg.mpr (hm u hu j hj).le)
      _ = (∏ j ∈ u \ J u, (mFixed u j - 1)) * ∏ j ∈ J u, (m' u j - 1) := mul_comm _ _
  have htang : ∀ u ∈ U,
      ∏ j ∈ u, (mOpt u j - 1) - (1 / lam) * (wObj u - zStar u) ≤ ∏ j ∈ u, (m' u j - 1) := by
    intro u hu
    set Au := optBandwidthA (J u) (s u)
    set Bu := optBandwidthB u (J u) (C u) (s u) (mFixed u)
    have hA : 0 < Au := optBandwidthA_pos (hJ u hu) (hs u hu)
    have hB : 0 < Bu := optBandwidthB_pos (s u) (hC u hu) (hm u hu)
    have hz : 0 < zStar u := Real.rpow_pos_of_pos (mul_pos (mul_pos hlam hB) hA) _
    have hA1 : 0 < 1 + Au := by linarith
    have hopt_prod : ∏ j ∈ u, (mOpt u j - 1) = Bu * (zStar u) ^ (-Au) := by
      rw [prod_optBandwidthValue_sub_one (hJu u hu) (hJ u hu) (hC u hu) (hs u hu) (hm u hu) hlam]
      dsimp only [zStar]
      rw [← Real.rpow_mul (mul_pos (mul_pos hlam hB) hA).le]
      have : lam * Bu * Au = Bu * (lam * Au) := by ring
      have hexp : (1 + Au)⁻¹ * (-Au) = -(Au / (1 + Au)) := by ring
      have hexp1 : 1 + -(Au / (1 + Au)) = (1 + Au)⁻¹ := by
        rw [inv_eq_one_div]
        field_simp [hA1.ne']
        ring
      rw [this, hexp, Real.mul_rpow hB.le (mul_pos hlam hA).le, ← mul_assoc,
        ← Real.rpow_one_add' hB.le (by rw [hexp1]; exact inv_ne_zero hA1.ne'), hexp1]
    have hderiv_id : Au * Bu * (zStar u) ^ (-Au - 1) = 1 / lam := by
      dsimp only [zStar]
      rw [← Real.rpow_mul (mul_pos (mul_pos hlam hB) hA).le]
      have hexp : (1 + Au)⁻¹ * (-Au - 1) = -1 := by
        rw [inv_eq_one_div]
        field_simp [hA1.ne']
        ring
      rw [hexp, Real.rpow_neg_one]
      field_simp [hlam.ne', hB.ne', hA.ne']
    have ht := rpow_neg_tangent_ineq hA hB (hwObj_pos u hu) hz
    rw [hopt_prod, ← hderiv_id]
    exact ht.trans (hprod_ge u hu)
  have hsum_tang := Finset.sum_le_sum htang
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_tang
  have hsum_opt : ∑ u ∈ U, ∏ j ∈ u, (mOpt u j - 1) = m - 1 := by
    rw [← optBandwidthConstraint_def]; exact hmOpt_budget
  have hsum_m' : ∑ u ∈ U, ∏ j ∈ u, (m' u j - 1) = m - 1 := by
    rw [← optBandwidthConstraint_def]; exact hm'_budget
  rw [hsum_opt, hsum_m'] at hsum_tang
  have hdiff_nonneg : 0 ≤ (1 / lam) * ∑ u ∈ U, (wObj u - zStar u) := by linarith
  have hsum_diff : 0 ≤ ∑ u ∈ U, (wObj u - zStar u) :=
    nonneg_of_mul_nonneg_right hdiff_nonneg (one_div_pos.mpr hlam)
  rw [Finset.sum_sub_distrib] at hsum_diff
  have hz_le_w : ∑ u ∈ U, zStar u ≤ ∑ u ∈ U, wObj u := by linarith
  have hlhs : ∑ u ∈ U.attach,
      (J u.1).sup' (hJ u.1 u.2) (fun j => C u.1 j * (mOpt u.1 j - 1) ^ (-2 * s u.1 j)) =
      ∑ u ∈ U, zStar u := by
    rw [← Finset.sum_attach U zStar]
    exact Finset.sum_congr rfl fun u _ => hobj_opt u.1 u.2
  have hrhs : ∑ u ∈ U.attach,
      (J u.1).sup' (hJ u.1 u.2) (fun j => C u.1 j * (m' u.1 j - 1) ^ (-2 * s u.1 j)) =
      ∑ u ∈ U, wObj u := by
    rw [← Finset.sum_attach U wObj]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [wObj]
    split_ifs with h
    · rfl
    · exact absurd u.2 h
  rw [hlhs, hrhs]
  exact hz_le_w

/-! ### 3. Motivating Rate Comparison and Benchmark Constructions (Sections 2.2 & 5) -/

/-- Motivating `d = 2`, `(s₁, s₂) = (1, 3)` convergence rate comparison from Section 2.2
(`main.tex:1530-1540`): isotropic cubes `m₁ = m₂ = m^{1/2}` achieve `m^{-1}`, whereas optimal
anisotropic boxes `m₁ = m^{3/4}`, `m₂ = m^{1/4}` satisfy `m₁ * m₂ = m` and achieve `m^{-3/2}`. -/
theorem anisotropic_box_vs_cube_d2_example {m : ℝ} (hm : 1 ≤ m) :
    let mCube1 : ℝ := m ^ ((1 / 2 : ℝ))
    let mCube2 : ℝ := m ^ ((1 / 2 : ℝ))
    let mBox1 : ℝ := m ^ ((3 / 4 : ℝ))
    let mBox2 : ℝ := m ^ ((1 / 4 : ℝ))
    mCube1 * mCube2 = m ∧
    max (mCube1 ^ (-2 * (1 : ℝ))) (mCube2 ^ (-2 * (3 : ℝ))) = m ^ (-1 : ℝ) ∧
    mBox1 * mBox2 = m ∧
    max (mBox1 ^ (-2 * (1 : ℝ))) (mBox2 ^ (-2 * (3 : ℝ))) = m ^ (-3 / 2 : ℝ) ∧
    m ^ (-3 / 2 : ℝ) ≤ m ^ (-1 : ℝ) := by
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← Real.rpow_add hm0]; norm_num
  · rw [← Real.rpow_mul hm0.le, ← Real.rpow_mul hm0.le]
    have h1 : (1 / 2 : ℝ) * (-2 * 1) = -1 := by norm_num
    have h2 : (1 / 2 : ℝ) * (-2 * 3) = -3 := by norm_num
    rw [h1, h2]
    exact max_eq_left (Real.rpow_le_rpow_of_exponent_le hm (by norm_num))
  · rw [← Real.rpow_add hm0]; norm_num
  · rw [← Real.rpow_mul hm0.le, ← Real.rpow_mul hm0.le]
    have h1 : (3 / 4 : ℝ) * (-2 * 1) = -3 / 2 := by norm_num
    have h2 : (1 / 4 : ℝ) * (-2 * 3) = -3 / 2 := by norm_num
    rw [h1, h2]
    exact max_self _
  · exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)

/-- Signal-to-noise ratio in decibels `SNR_{dB} = 10 log_{10}(∑ |f(x^i)|^2 / ∑ |ε_i|^2)`
from Section 5 (`main.tex:1971-1973`). -/
def snrDb {n : ℕ} (fVals epsVals : Fin n → ℂ) : ℝ :=
  10 * Real.logb 10 ((∑ i : Fin n, ‖fVals i‖ ^ 2) / ∑ i : Fin n, ‖epsVals i‖ ^ 2)

/-- Second-degree Bernoulli polynomial `p₂(x) = x² - x + 1/6` from Section 5.1 (`main.tex:1994`). -/
def bernoulliPoly2 (x : ℝ) : ℝ :=
  x ^ 2 - x + 1 / 6

/-- Fourth-degree Bernoulli polynomial `p₄(x) = x⁴ - 2x³ + x² - 1/30` from Section 5.1
(`main.tex:1995`). -/
def bernoulliPoly4 (x : ℝ) : ℝ :=
  x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30

/-- Exact zero-mean, squared `L²([0, 1])` norms `∫₀¹ p₂(x)² dx = 1/180` and
`∫₀¹ p₄(x)² dx = 1/2100`, and the `L²([0, 1]²)` normalization constant `378000 / 2281` from
Equation `\eqref{eq:2}` of Section 5.1. -/
theorem bernoulliPoly_integrals :
    (∫ x in (0 : ℝ)..1, bernoulliPoly2 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, bernoulliPoly4 x) = 0 ∧
    (∫ x in (0 : ℝ)..1, bernoulliPoly2 x ^ 2) = 1 / 180 ∧
    (∫ x in (0 : ℝ)..1, bernoulliPoly4 x ^ 2) = 1 / 2100 ∧
    (378000 / 2281 : ℝ) *
      ((∫ x in (0 : ℝ)..1, bernoulliPoly2 x ^ 2) +
       (∫ x in (0 : ℝ)..1, bernoulliPoly4 x ^ 2) +
       (∫ x in (0 : ℝ)..1, bernoulliPoly4 x ^ 2) *
         (∫ x in (0 : ℝ)..1, bernoulliPoly2 x ^ 2)) = 1 := by
  have hp2_mean : (∫ x in (0 : ℝ)..1, bernoulliPoly2 x) = 0 := by
    have hd : ∀ x ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ => t ^ 3 / 3 - t ^ 2 / 2 + t / 6) (bernoulliPoly2 x) x := by
      intro x _
      unfold bernoulliPoly2
      convert (((hasDerivAt_pow 3 x).div_const 3).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_id x).div_const 6) using 1
      · ext t; dsimp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      unfold bernoulliPoly2
      exact (by fun_prop : Continuous fun x : ℝ => x ^ 2 - x + 1 / 6).intervalIntegrable 0 1)]
    norm_num
  have hp4_mean : (∫ x in (0 : ℝ)..1, bernoulliPoly4 x) = 0 := by
    have hd : ∀ x ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ => t ^ 5 / 5 - t ^ 4 / 2 + t ^ 3 / 3 - t / 30)
          (bernoulliPoly4 x) x := by
      intro x _
      unfold bernoulliPoly4
      convert ((((hasDerivAt_pow 5 x).div_const 5).sub ((hasDerivAt_pow 4 x).div_const 2)).add
        ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_id x).div_const 30) using 1
      · ext t; dsimp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      unfold bernoulliPoly4
      exact (by fun_prop :
        Continuous fun x : ℝ => x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30).intervalIntegrable 0 1)]
    norm_num
  have hp2_sq : (∫ x in (0 : ℝ)..1, bernoulliPoly2 x ^ 2) = 1 / 180 := by
    have hd : ∀ x ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ => t ^ 5 / 5 - t ^ 4 / 2 + 4 * t ^ 3 / 9 - t ^ 2 / 6 + t / 36)
          (bernoulliPoly2 x ^ 2) x := by
      intro x _
      unfold bernoulliPoly2
      convert (((((hasDerivAt_pow 5 x).div_const 5).sub ((hasDerivAt_pow 4 x).div_const 2)).add
        (((hasDerivAt_pow 3 x).const_mul 4).div_const 9)).sub
        ((hasDerivAt_pow 2 x).div_const 6)).add ((hasDerivAt_id x).div_const 36) using 1
      · ext t; dsimp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      unfold bernoulliPoly2
      exact (by fun_prop :
        Continuous fun x : ℝ => (x ^ 2 - x + 1 / 6) ^ 2).intervalIntegrable 0 1)]
    norm_num
  have hp4_sq : (∫ x in (0 : ℝ)..1, bernoulliPoly4 x ^ 2) = 1 / 2100 := by
    have hd : ∀ x ∈ ([[0, 1]] : Set ℝ),
        HasDerivAt (fun t : ℝ =>
          t ^ 9 / 9 - t ^ 8 / 2 + 6 * t ^ 7 / 7 - 2 * t ^ 6 / 3 +
          14 * t ^ 5 / 75 + t ^ 4 / 30 - t ^ 3 / 45 + t / 900)
          (bernoulliPoly4 x ^ 2) x := by
      intro x _
      unfold bernoulliPoly4
      convert (((((((hasDerivAt_pow 9 x).div_const 9).sub ((hasDerivAt_pow 8 x).div_const 2)).add
        (((hasDerivAt_pow 7 x).const_mul 6).div_const 7)).sub
        (((hasDerivAt_pow 6 x).const_mul 2).div_const 3)).add
        (((hasDerivAt_pow 5 x).const_mul 14).div_const 75)).add
        ((hasDerivAt_pow 4 x).div_const 30)).sub
        ((hasDerivAt_pow 3 x).div_const 45) |>.add ((hasDerivAt_id x).div_const 900) using 1
      · ext t; dsimp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
      unfold bernoulliPoly4
      exact (by fun_prop :
        Continuous fun x : ℝ => (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) ^ 2).intervalIntegrable 0 1)]
    norm_num
  refine ⟨hp2_mean, hp4_mean, hp2_sq, hp4_sq, ?_⟩
  rw [hp2_sq, hp4_sq]
  norm_num

/-- Coefficient function `a(x) = 1 + (1/2) ∑_{j=1}^d j^{-q} sin(2π x_j)` from Section 5.2
(`main.tex:2103`). -/
def algInvCoeff (d : ℕ) (q : ℝ) (x : Torus d) : ℝ :=
  1 + (1 / 2 : ℝ) * ∑ j : Fin d, ((j.1 + 1 : ℝ)) ^ (-q) *
    Real.sin (2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1)

/-- Algebraic inverse benchmark function `f(x) = 1 / a(x)` solving `a(x) f(x) = 1`
from Section 5.2 (`main.tex:2101`). -/
def algInvFun (d : ℕ) (q : ℝ) (x : Torus d) : ℝ :=
  (algInvCoeff d q x)⁻¹

/-- Strict positivity `1 / 4 ≤ a(x)` and exact algebraic identity `a(x) * f(x) = 1` for `q ≥ 3`
(in particular for `q = 6` in Section 5.2). -/
theorem algInvCoeff_pos_and_mul_eq_one {d : ℕ} {q : ℝ} (hq : 3 ≤ q) (x : Torus d) :
    (1 / 4 : ℝ) ≤ algInvCoeff d q x ∧ algInvCoeff d q x * algInvFun d q x = 1 := by
  have htele : ∀ n : ℕ,
      ∑ i : Fin n, (((i.1 : ℝ) + 1)⁻¹ - ((i.1 : ℝ) + 1 + 1)⁻¹) = 1 - ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring
  have habs : |∑ j : Fin d, ((j.1 + 1 : ℝ)) ^ (-q) *
      Real.sin (2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1)| ≤ 3 / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j : Fin d, |((j.1 + 1 : ℝ)) ^ (-q) *
        Real.sin (2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1)| ≤
        if j.1 = 0 then (1 : ℝ) else
          (1 / 2 : ℝ) * ((j.1 : ℝ)⁻¹ - ((j.1 + 1 : ℝ))⁻¹) := by
      intro j
      have hj1 : (1 : ℝ) ≤ (j.1 + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ j.1 by positivity]
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (by linarith) _)]
      have hsin : |Real.sin (2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1)| ≤ 1 :=
        Real.abs_sin_le_one _
      refine (mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg (by linarith) _)).trans ?_
      rw [mul_one]
      split_ifs with hj0
      · simp [hj0]
      · have hjpos : (1 : ℝ) ≤ (j.1 : ℝ) := by
          have : 1 ≤ j.1 := Nat.one_le_iff_ne_zero.mpr hj0
          exact_mod_cast this
        have hpow_ge : (j.1 + 1 : ℝ) ^ (3 : ℝ) ≤ (j.1 + 1 : ℝ) ^ q :=
          Real.rpow_le_rpow_of_exponent_le hj1 hq
        have hcube : 2 * (j.1 : ℝ) * (j.1 + 1 : ℝ) ≤ (j.1 + 1 : ℝ) ^ (3 : ℝ) := by
          have h3 : ((j.1 + 1 : ℝ)) ^ (3 : ℝ) = ((j.1 + 1 : ℝ)) ^ (3 : ℕ) :=
            Real.rpow_natCast ((j.1 + 1 : ℝ)) 3
          rw [h3, pow_three]
          nlinarith
        have hinv : ((j.1 + 1 : ℝ)) ^ (-q) ≤ (2 * (j.1 : ℝ) * (j.1 + 1 : ℝ))⁻¹ := by
          rw [Real.rpow_neg (by linarith)]
          exact inv_anti₀ (by positivity) (hcube.trans hpow_ge)
        refine hinv.trans_eq ?_
        field_simp [show (j.1 : ℝ) ≠ 0 by linarith, show (j.1 + 1 : ℝ) ≠ 0 by linarith]
        ring
    refine (Finset.sum_le_sum fun j _ => hterm j).trans ?_
    cases d with
    | zero => simp; norm_num
    | succ d' =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.cast_add, Nat.cast_one]
      rw [← Finset.mul_sum, htele d']
      have hnonneg : 0 ≤ ((d' : ℝ) + 1)⁻¹ := by positivity
      linarith
  have hge : -(3 / 2 : ℝ) ≤ ∑ j : Fin d, ((j.1 + 1 : ℝ)) ^ (-q) *
      Real.sin (2 * Real.pi * (AddCircle.equivIoc 1 0 (x j)).1) :=
    neg_le_of_abs_le habs
  have ha_ge : (1 / 4 : ℝ) ≤ algInvCoeff d q x := by
    unfold algInvCoeff
    linarith
  refine ⟨ha_ge, ?_⟩
  unfold algInvFun
  exact mul_inv_cancel₀ (by linarith)

/-! ### 4. Joint Non-Vacuity Witness -/

/-- **Joint non-vacuity witness**: a concrete non-degenerate `d = 2` domain instance with two
active ANOVA terms `U = {{0}, {0, 1}}`, anisotropic smoothness `(1.5, 3.5)`, and frequency
budget `m = 100`, simultaneously satisfying all hypotheses of `existsUnique_optBandwidthLambda`
and `optimalBandwidth_feasible_and_global_min`. -/
theorem joint_pipeline_nonvacuity_witness :
    let d : ℕ := 2
    let u₁ : Finset (Fin d) := {0}
    let u₂ : Finset (Fin d) := {0, 1}
    let U : Finset (Finset (Fin d)) := {u₁, u₂}
    let J : Finset (Fin d) → Finset (Fin d) := fun u => u
    let C : Finset (Fin d) → Fin d → ℝ := fun _ _ => 1
    let s : Finset (Fin d) → Fin d → ℝ := fun u j =>
      if u = u₁ then 3 / 2 else if j = 0 then 7 / 2 else 3 / 2
    let mFixed : Finset (Fin d) → Fin d → ℝ := fun _ _ => 2
    ∃ lam : ℝ,
      0 < lam ∧
      optBandwidthLambdaEq U J C s mFixed lam = (100 : ℝ) - 1 ∧
      let mOpt := fun u j => optBandwidthValue u (J u) (C u) (s u) (mFixed u) lam j
      (∀ u ∈ U, ∀ j ∈ u, 1 < mOpt u j) ∧
      optBandwidthConstraint U mOpt = (100 : ℝ) - 1 := by
  intro d u₁ u₂ U J C s mFixed
  have hU : U.Nonempty := ⟨u₁, Finset.mem_insert_self u₁ _⟩
  have hJu : ∀ u ∈ U, J u ⊆ u := fun _ _ => Finset.Subset.rfl
  have hJ : ∀ u ∈ U, (J u).Nonempty := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | h2
    · exact ⟨0, Finset.mem_singleton_self 0⟩
    · rw [Finset.mem_singleton.mp h2]
      exact ⟨0, Finset.mem_insert_self 0 _⟩
  have hC : ∀ u ∈ U, ∀ j ∈ J u, 0 < C u j := fun _ _ _ _ => zero_lt_one
  have hs : ∀ u ∈ U, ∀ j ∈ J u, 0 < s u j := by
    intro u _ j _
    dsimp only [s]
    split_ifs <;> norm_num
  have hm : ∀ u ∈ U, ∀ j ∈ u \ J u, 1 < mFixed u j := by
    intro u _ j hj
    simp [J] at hj
  obtain ⟨lam, ⟨hlam_pos, hlam_eq⟩, _⟩ :=
    existsUnique_optBandwidthLambda hU hJ hC hs hm (by norm_num : (1 : ℝ) < 100)
  obtain ⟨hmOpt_gt, _, hmOpt_budget, _⟩ :=
    optimalBandwidth_feasible_and_global_min hJu hJ hC hs hm hlam_pos hlam_eq
  exact ⟨lam, hlam_pos, hlam_eq, hmOpt_gt, hmOpt_budget⟩

end Papers.arxiv_2511_00251
