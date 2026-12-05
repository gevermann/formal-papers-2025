module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2506_15315.ScalarExamples
public import Papers.arxiv_2506_15315.WeaklyConvexPAV

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Concrete Weakly Convex Sorted Penalty Examples (Sorted MCP and Sorted Log-Sum)

Formalization of the concrete weakly convex sorted penalty examples and the difference-of-convex
(DC) decomposition from Section III-A and Section III-B of `arXiv:2506.15315v1`:

1. **Sorted MCP (`mcpKernel`)**: verification of `IsSortedPenaltyKernel` and
   `IsWeaklyConvexPenalty` with modulus `1 / γ`, global convexity of the quadratically shifted
   sorted MCP penalty `x ↦ sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2`
   (yielding the Section III-B DC decomposition), continuity and strict monotonicity of the block
   optimality function `mcpBlockDeriv`, zero-threshold and interior KKT characterizations of
   `weakChi (mcpKernel γ)`, the active-prefix breakpoint sequence `mcpBreakpoint` and closed-form
   piecewise expression for `weakChi (mcpKernel γ)`, and a concrete `p = 2` counterexample
   witnessing the misplaced `|B|` factor in the source breakpoint inequality.
2. **Sorted Log-Sum (`sortedLogSumKernel`)**: verification of `IsSortedPenaltyKernel` and
   `IsWeaklyConvexPenalty`, and the closed-form quadratic-root expression for
   `weakChi (sortedLogSumKernel ε)` and its 1D `proxMapReal` counterpart.

## Main declarations

* `Papers.arxiv_2506_15315.mcpKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_mcpKernel`,
  `Papers.arxiv_2506_15315.isWeaklyConvexPenalty_mcpKernel`
* `Papers.arxiv_2506_15315.convexOn_sortedPenalty_mcpKernel_add_quad`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_dc_decomp`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_mm_majorizes`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_mm_descent`
* `Papers.arxiv_2506_15315.mcpBlockDeriv`,
  `Papers.arxiv_2506_15315.continuous_mcpBlockDeriv`,
  `Papers.arxiv_2506_15315.strictMonoOn_mcpBlockDeriv`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_zero_iff`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_pos_and_mcpBlockDeriv_eq_zero`
* `Papers.arxiv_2506_15315.mcpActivePrefix`,
  `Papers.arxiv_2506_15315.mcpBreakpoint`,
  `Papers.arxiv_2506_15315.mcpBlockDeriv_eq_zero_iff_on_interval`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_of_breakpoint_interval`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_of_lt_last_breakpoint`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_blockAvg_of_first_breakpoint_le`,
  `Papers.arxiv_2506_15315.mcp_breakpoint_errata_counterexample`
* `Papers.arxiv_2506_15315.sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.isWeaklyConvexPenalty_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.isWeaklyConvexPenalty_sortedLogSumKernel_antitone`,
  `Papers.arxiv_2506_15315.weakChi_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedLogSumKernel_blockAvg`

## Source correspondence

Read against `TSP_clean.tex` (`arXiv:2506.15315v1`, Section III):

* `\label{ex:smcp}`: `Papers.arxiv_2506_15315.mcpKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_mcpKernel`,
  `Papers.arxiv_2506_15315.isWeaklyConvexPenalty_mcpKernel`,
  `Papers.arxiv_2506_15315.mcpBlockDeriv`,
  `Papers.arxiv_2506_15315.mcpBreakpoint`,
  `Papers.arxiv_2506_15315.mcpBlockDeriv_eq_zero_iff_on_interval`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_of_breakpoint_interval`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_of_lt_last_breakpoint`,
  `Papers.arxiv_2506_15315.weakChi_mcpKernel_eq_blockAvg_of_first_breakpoint_le`.
* `\label{ex:sort_log_sum}`: `Papers.arxiv_2506_15315.sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.isSortedPenaltyKernel_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.isWeaklyConvexPenalty_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.weakChi_sortedLogSumKernel`,
  `Papers.arxiv_2506_15315.proxMapReal_sortedLogSumKernel_blockAvg`.
* `\label{sub:mm}` (`\label{eqn:mm_iter}` DC decomposition and MM majorization/descent):
  `Papers.arxiv_2506_15315.convexOn_sortedPenalty_mcpKernel_add_quad`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_dc_decomp`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_mm_majorizes`,
  `Papers.arxiv_2506_15315.sortedPenalty_mcpKernel_mm_descent`.

## Formalization Notes

In `\label{ex:smcp}` (`TSP_clean.tex`, lines 863–867), the piecewise breakpoint formula for
`χ(B)` writes `\sum_{j=q}^i \lambda_i` in the numerator (index typo for `\sum_{j=q}^i \lambda_j`),
writes the active-interval condition as `|B| v_{i+1} ≤ ȳ_B < |B| v_i` instead of
`v_{i+1} ≤ |B| ȳ_B < v_i` (since `η f_B(γ λ_i) = v_i - |B| ȳ_B`), and sets the terminal
convention `v_{r+1} = 0` rather than `η \sum_{j=q}^r \lambda_j` (where the constrained nonnegative
minimizer transitions to `0`). Both the sharp active-interval characterization and a concrete
counterexample (`mcp_breakpoint_errata_counterexample`) are proved below.
-/

public section

open Filter Finset Function Set Topology

namespace Papers.arxiv_2506_15315

/-! ### 1. Sorted MCP kernel, weak convexity, and Section III-B DC decomposition -/

section SortedMCP

/-- The Minimax Concave Penalty (MCP) scalar kernel `ψ(z; λ)` with concavity parameter `γ`:
for `λ > 0`, `λ z - z² / (2 γ)` when `z ≤ γ λ` and `λ² γ / 2` otherwise; `0` when `λ ≤ 0`. -/
noncomputable def mcpKernel (γ z lam : ℝ) : ℝ :=
  if 0 < lam then
    (if z ≤ γ * lam then lam * z - z ^ 2 / (2 * γ) else lam ^ 2 * γ / 2)
  else 0

theorem mcpKernel_def (γ z lam : ℝ) :
    mcpKernel γ z lam =
      if 0 < lam then
        (if z ≤ γ * lam then lam * z - z ^ 2 / (2 * γ) else lam ^ 2 * γ / 2)
      else 0 := by
  rw [mcpKernel]

@[simp]
theorem mcpKernel_of_nonpos (γ z : ℝ) {lam : ℝ} (hlam : lam ≤ 0) :
    mcpKernel γ z lam = 0 := by
  rw [mcpKernel_def, ite_eq_right (not_lt.mpr hlam)]

private lemma mcpKernel_eq_ite_of_nonneg {γ z lam : ℝ} (hz : 0 ≤ z) (hlam : 0 ≤ lam) :
    mcpKernel γ z lam =
      if z ≤ γ * lam then lam * z - z ^ 2 / (2 * γ) else lam ^ 2 * γ / 2 := by
  rcases hlam.eq_or_lt with rfl | hpos
  · rw [mcpKernel_of_nonpos γ z le_rfl]
    split_ifs with hle
    · have hz0 : z = 0 := le_antisymm (by simpa using hle) hz
      simp [hz0]
    · ring
  · rw [mcpKernel_def, ite_eq_left hpos]

private lemma mcpKernel_eq_max_sq {γ : ℝ} (hγ : 0 < γ) (z : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    mcpKernel γ z lam = lam ^ 2 * γ / 2 - (max (γ * lam - z) 0) ^ 2 / (2 * γ) := by
  rw [mcpKernel_def, ite_eq_left hlam]
  split_ifs with hle
  · rw [max_eq_left (sub_nonneg.mpr hle)]
    field_simp [hγ.ne']; ring
  · rw [max_eq_right (by linarith)]
    ring

private lemma hasDerivAt_sq (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
  convert hasDerivAt_pow 2 x using 1; ring

private lemma hasDerivAt_const_mul_sq (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * t ^ 2) (2 * c * x) x := by
  convert (hasDerivAt_sq x).const_mul c using 1; ring

private lemma hasDerivAt_const_sub_id (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c - t) (-1) x := by
  have h : HasDerivAt (fun t : ℝ ↦ c - t) (0 - 1) x :=
    (hasDerivAt_const x c).sub (hasDerivAt_id x)
  rwa [zero_sub] at h

private lemma hasDerivAt_max_zero_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with t ht; simp [max_eq_right (le_of_lt ht)])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht0 : Tendsto (fun t : ℝ ↦ |t|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun t ↦ ?_) ht0
    simp only [zero_add, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    rcases le_or_gt t 0 with ht | ht
    · simp [max_eq_right ht]
    · rw [max_eq_left ht.le, max_self, sq (0 : ℝ), mul_zero, sub_zero, abs_of_pos ht,
        abs_of_pos (pow_pos ht 2), sq]
      exact le_of_eq (inv_mul_cancel_left₀ ht.ne' t)
  · rw [max_eq_left hx.le]
    exact (hasDerivAt_sq x).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; rw [max_eq_left (le_of_lt ht)])

private lemma hasDerivAt_mcpKernel {γ : ℝ} (hγ : 0 < γ) (z : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (fun t ↦ mcpKernel γ t lam) (max (lam - z / γ) 0) z := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ (max (γ * lam - t) 0) ^ 2)
      (2 * max (γ * lam - z) 0 * (-1)) z :=
    (hasDerivAt_max_zero_sq (γ * lam - z)).comp z (hasDerivAt_const_sub_id (γ * lam) z)
  have hdiv : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * γ / 2 - (max (γ * lam - t) 0) ^ 2 / (2 * γ))
      (max (lam - z / γ) 0) z := by
    have h1 : HasDerivAt (fun t : ℝ ↦ lam ^ 2 * γ / 2 - (max (γ * lam - t) 0) ^ 2 / (2 * γ))
        (0 - (2 * max (γ * lam - z) 0 * (-1)) / (2 * γ)) z :=
      (hasDerivAt_const z (lam ^ 2 * γ / 2)).sub (hcomp.div_const (2 * γ))
    convert h1 using 1
    have hmax : max (γ * lam - z) 0 = γ * max (lam - z / γ) 0 := by
      rcases le_or_gt (lam - z / γ) 0 with h | h
      · have hle : γ * lam - z ≤ 0 := by
          have := (sub_nonpos.mp h); rw [le_div_iff₀ hγ] at this; linarith
        rw [max_eq_right h, max_eq_right hle, mul_zero]
      · have hge : 0 ≤ γ * lam - z := by
          have := (sub_pos.mp h).le; rw [div_le_iff₀ hγ] at this; linarith
        rw [max_eq_left h.le, max_eq_left hge]; field_simp [hγ.ne']
    rw [hmax]; field_simp [hγ.ne']; ring
  exact hdiv.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ mcpKernel_eq_max_sq hγ t hlam)

private lemma deriv_mcpKernel_of_nonneg {γ : ℝ} (hγ : 0 < γ) {z : ℝ} (hz : 0 < z)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    deriv (fun t ↦ mcpKernel γ t lam) z = max (lam - z / γ) 0 := by
  rcases hlam.eq_or_lt with rfl | hpos
  · have hneg : (0 : ℝ) - z / γ ≤ 0 := by linarith [div_pos hz hγ]
    rw [max_eq_right hneg]; simp
  · exact (hasDerivAt_mcpKernel hγ z hpos).deriv

private lemma contDiff_one_of_hasDerivAt {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f') :
    ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hd x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ f =
      fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (f' x) :=
    funext fun x ↦ (hd x).hasFDerivAt.fderiv
  rw [hfderiv]
  exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hf'

/-- For any `γ > 0`, `mcpKernel γ` satisfies `IsSortedPenaltyKernel`. -/
theorem isSortedPenaltyKernel_mcpKernel {γ : ℝ} (hγ : 0 < γ) :
    IsSortedPenaltyKernel (mcpKernel γ) where
  zero_right z _ := mcpKernel_of_nonpos γ z le_rfl
  continuousOn lam hlam :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_mcpKernel hγ z hlam).continuousAt).continuousOn
  monotoneOn lam hlam := by
    have hdiff : Differentiable ℝ (fun z ↦ mcpKernel γ z lam) :=
      fun z ↦ (hasDerivAt_mcpKernel hγ z hlam).differentiableAt
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn fun z _ ↦ ?_
    rw [(hasDerivAt_mcpKernel hγ z hlam).deriv]
    exact le_max_right _ _
  concaveOn lam hlam := by
    have hdiff : Differentiable ℝ (fun z ↦ mcpKernel γ z lam) :=
      fun z ↦ (hasDerivAt_mcpKernel hγ z hlam).differentiableAt
    have hanti : AntitoneOn (deriv (fun z ↦ mcpKernel γ z lam)) (interior (Set.Ici 0)) := by
      intro a _ b _ hab
      rw [(hasDerivAt_mcpKernel hγ a hlam).deriv, (hasDerivAt_mcpKernel hγ b hlam).deriv]
      exact max_le_max_right 0 (sub_le_sub_left (div_le_div_of_nonneg_right hab hγ.le) lam)
    exact hanti.concaveOn_of_deriv (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
  map_zero lam hlam := by
    rw [mcpKernel_def, ite_eq_left hlam, ite_eq_left (mul_nonneg hγ.le hlam.le)]; ring
  contDiffOn_Ioi lam hlam :=
    (contDiff_one_of_hasDerivAt (fun z ↦ hasDerivAt_mcpKernel hγ z hlam)
      ((continuous_const.sub (continuous_id.div_const γ)).max continuous_const)).contDiffOn
  exists_deriv_limit_zero lam hlam := by
    refine ⟨(lam : EReal), EReal.coe_nonneg.mpr hlam.le, ?_⟩
    have hc : ContinuousAt (fun z : ℝ ↦ max (lam - z / γ) 0) 0 :=
      ((continuous_const.sub (continuous_id.div_const γ)).max continuous_const).continuousAt
    have htend : Tendsto (fun z : ℝ ↦ max (lam - z / γ) 0) (𝓝[>] 0) (𝓝 lam) := by
      simpa [max_eq_left hlam.le] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine (EReal.tendsto_coe.mpr htend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z _
    rw [(hasDerivAt_mcpKernel hγ z hlam).deriv]
  deriv_mono_lam z hz l₁ hl₁ l₂ hl₂ hle := by
    change deriv (fun t ↦ mcpKernel γ t l₁) z ≤ deriv (fun t ↦ mcpKernel γ t l₂) z
    rw [(hasDerivAt_mcpKernel hγ z hl₁).deriv, (hasDerivAt_mcpKernel hγ z hl₂).deriv]
    exact max_le_max_right 0 (sub_le_sub_right hle _)

/-- For `γ > 0` and nonnegative weights `lam`, `mcpKernel γ` satisfies `IsWeaklyConvexPenalty`
with weak-convexity modulus `1 / γ`. -/
theorem isWeaklyConvexPenalty_mcpKernel {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) :
    IsWeaklyConvexPenalty (mcpKernel γ) lam (1 / γ) := by
  refine ⟨div_pos one_pos hγ, fun i ↦ ?_⟩
  let g : ℝ → ℝ := fun z ↦ mcpKernel γ z (lam i) + ((1 / γ) / 2) * z ^ 2
  have hg_cont : ContinuousOn g (Set.Ici 0) :=
    ((isSortedPenaltyKernel_mcpKernel hγ).continuousOn_of_nonneg (hlam i)).add
      (continuous_const.mul (continuous_id.pow 2)).continuousOn
  have hg_deriv : ∀ z > 0, HasDerivAt g (max (lam i) (z / γ)) z := by
    intro z hz
    have hq : HasDerivAt (fun t : ℝ ↦ ((1 / γ) / 2) * t ^ 2) (z / γ) z := by
      convert hasDerivAt_const_mul_sq ((1 / γ) / 2) z using 1; ring
    have hp : HasDerivAt (fun t ↦ mcpKernel γ t (lam i)) (max (lam i - z / γ) 0) z := by
      rcases (hlam i).eq_or_lt with h0 | hpos
      · rw [← h0, max_eq_right (by linarith [div_pos hz hγ])]
        exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ mcpKernel_of_nonpos γ t le_rfl)
      · exact hasDerivAt_mcpKernel hγ z hpos
    convert hp.add hq using 1
    rcases le_or_gt (z / γ) (lam i) with hle | hgt
    · rw [max_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · rw [max_eq_right hgt.le, max_eq_right (by linarith)]; ring
  have hmono : MonotoneOn (deriv g) (interior (Set.Ici 0)) := by
    rw [interior_Ici]
    intro a (ha : 0 < a) b (hb : 0 < b) hab
    rw [(hg_deriv a ha).deriv, (hg_deriv b hb).deriv]
    exact max_le_max_left (lam i) (div_le_div_of_nonneg_right hab hγ.le)
  refine hmono.convexOn_of_deriv (convex_Ici 0) hg_cont ?_
  rw [interior_Ici]
  exact fun z hz ↦ (hg_deriv z hz).differentiableAt.differentiableWithinAt

/-! #### DC Convexity Decomposition (Section III-B) -/

private noncomputable def mcpShiftedScalar (γ l t : ℝ) : ℝ :=
  l * |t| + (max (|t| - γ * l) 0) ^ 2 / (2 * γ)

private lemma mcpKernel_abs_add_sq_eq {γ : ℝ} (hγ : 0 < γ) {l : ℝ} (hl : 0 ≤ l) (t : ℝ) :
    mcpKernel γ |t| l + t ^ 2 / (2 * γ) = mcpShiftedScalar γ l t := by
  rw [mcpKernel_eq_ite_of_nonneg (abs_nonneg t) hl, mcpShiftedScalar, ← sq_abs t]
  split_ifs with hle
  · rw [max_eq_right (sub_nonpos.mpr hle)]; ring
  · rw [max_eq_left (by linarith)]
    field_simp [hγ.ne']; ring

private lemma convexOn_mcpShiftedScalar {γ : ℝ} (hγ : 0 < γ) {l : ℝ} (hl : 0 ≤ l) :
    ConvexOn ℝ Set.univ (mcpShiftedScalar γ l) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, mcpShiftedScalar]
  let u := max (|x| - γ * l) 0
  let v := max (|y| - γ * l) 0
  let w := max (|a * x + b * y| - γ * l) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  have hv0 : 0 ≤ v := le_max_right _ _
  have hw0 : 0 ≤ w := le_max_right _ _
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hw_le : w ≤ a * u + b * v := by
    refine max_le ?_ (by positivity)
    have h1 : |x| - γ * l ≤ u := le_max_left _ _
    have h2 : |y| - γ * l ≤ v := le_max_left _ _
    have hgl : γ * l = a * (γ * l) + b * (γ * l) := by rw [← add_mul, hab, one_mul]
    nlinarith
  have hsq_le : w ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have h1 : w ^ 2 ≤ (a * u + b * v) ^ 2 := pow_le_pow_left₀ hw0 hw_le 2
    have h2 : (a * u + b * v) ^ 2 =
        (a + b) * (a * u ^ 2 + b * v ^ 2) - a * b * (u - v) ^ 2 := by ring
    rw [hab, one_mul] at h2
    nlinarith [sq_nonneg (u - v), mul_nonneg ha hb]
  have hdiv : w ^ 2 / (2 * γ) ≤ a * (u ^ 2 / (2 * γ)) + b * (v ^ 2 / (2 * γ)) := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    exact div_le_div_of_nonneg_right hsq_le (by positivity)
  have hlin : l * |a * x + b * y| ≤ a * (l * |x|) + b * (l * |y|) := by nlinarith
  change l * |a * x + b * y| + w ^ 2 / (2 * γ) ≤
    a * (l * |x| + u ^ 2 / (2 * γ)) + b * (l * |y| + v ^ 2 / (2 * γ))
  linarith

private lemma mcpShiftedScalar_supermodular {γ : ℝ} (hγ : 0 < γ) {l₁ l₂ : ℝ}
    (hle : l₂ ≤ l₁) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (htt : t₁ ≤ t₂) :
    mcpShiftedScalar γ l₂ t₂ - mcpShiftedScalar γ l₂ t₁ ≤
      mcpShiftedScalar γ l₁ t₂ - mcpShiftedScalar γ l₁ t₁ := by
  have ht₂ : 0 ≤ t₂ := ht₁.trans htt
  simp only [mcpShiftedScalar, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
  let x := t₁ - γ * l₁
  let δ := γ * (l₁ - l₂)
  let Δ := t₂ - t₁
  have hδ : 0 ≤ δ := mul_nonneg hγ.le (sub_nonneg.mpr hle)
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr htt
  have hx1 : t₁ - γ * l₂ = x + δ := by dsimp [x, δ]; ring
  have hx2 : t₂ - γ * l₁ = x + Δ := by dsimp [x, Δ]; ring
  have hx3 : t₂ - γ * l₂ = x + δ + Δ := by dsimp [x, δ, Δ]; ring
  rw [show t₁ - γ * l₁ = x from rfl, hx1, hx2, hx3]
  have hsq : (max (x + δ + Δ) 0) ^ 2 - (max (x + δ) 0) ^ 2 -
      ((max (x + Δ) 0) ^ 2 - (max x 0) ^ 2) ≤ 2 * δ * Δ := by
    rcases le_or_gt x 0 with h1 | h1 <;>
      rcases le_or_gt (x + δ) 0 with h2 | h2 <;>
      rcases le_or_gt (x + Δ) 0 with h3 | h3 <;>
      rcases le_or_gt (x + δ + Δ) 0 with h4 | h4 <;>
      simp only [max_eq_right, max_eq_left, h1, h2, h3, h4, le_of_lt] <;>
      nlinarith
  have hdiv : ((max (x + δ + Δ) 0) ^ 2 - (max (x + δ) 0) ^ 2 -
      ((max (x + Δ) 0) ^ 2 - (max x 0) ^ 2)) / (2 * γ) ≤ δ * Δ / γ := by
    have := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * γ by positivity)
    rwa [show 2 * δ * Δ / (2 * γ) = δ * Δ / γ by field_simp] at this
  have hδΔ : δ * Δ / γ = (l₁ - l₂) * (t₂ - t₁) := by
    dsimp [δ, Δ]; field_simp [hγ.ne']
  rw [hδΔ] at hdiv
  linarith [show (max (x + δ + Δ) 0 ^ 2 - max (x + δ) 0 ^ 2 -
      (max (x + Δ) 0 ^ 2 - max x 0 ^ 2)) / (2 * γ) =
      max (x + δ + Δ) 0 ^ 2 / (2 * γ) - max (x + δ) 0 ^ 2 / (2 * γ) -
      (max (x + Δ) 0 ^ 2 / (2 * γ) - max x 0 ^ 2 / (2 * γ)) by ring]

private def permInvCount {p : ℕ} (τ : Equiv.Perm (Fin p)) : ℕ :=
  ((Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2 ∧ τ q.2 < τ q.1)).card

private lemma sum_mcpShiftedScalar_perm_le_of_antitone {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam w : Fin p → ℝ} (hlam_anti : Antitone lam) (hw_anti : Antitone w)
    (hw_nn : ∀ i, 0 ≤ w i) (τ : Equiv.Perm (Fin p)) :
    ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (τ i)) ≤
      ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w i) := by
  suffices ∀ n : ℕ, ∀ σ : Equiv.Perm (Fin p), permInvCount σ = n →
      ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (σ i)) ≤
        ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w i) from this (permInvCount τ) τ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hn
    by_cases hadj : ∀ m : ℕ, (hm : m + 1 < p) →
        σ ⟨m, Nat.lt_of_succ_lt hm⟩ ≤ σ ⟨m + 1, hm⟩
    · have hmono_σ : Monotone σ := by
        intro a b hab
        have hstep : ∀ k : ℕ, a.val ≤ k → (hk : k < p) → σ a ≤ σ ⟨k, hk⟩ := by
          intro k hak hk
          induction k, hak using Nat.le_induction with
          | base => rfl
          | succ m hm ihk =>
            exact (ihk (Nat.lt_of_succ_lt hk)).trans (hadj m hk)
        exact hstep b.val hab b.isLt
      have hanti_wσ : Antitone (fun i ↦ w (σ i)) := fun a b hab ↦ hw_anti (hmono_σ hab)
      have hwσ_eq : (fun i ↦ w (σ i)) = w := by
        calc (fun i ↦ w (σ i)) = TauCeti.decSort (fun i ↦ w (σ i)) :=
              (TauCeti.decSort_eq_self_of_antitone hanti_wσ).symm
          _ = TauCeti.decSort w := TauCeti.decSort_comp_perm w σ
          _ = w := TauCeti.decSort_eq_self_of_antitone hw_anti
      have hpt : ∀ i, w (σ i) = w i := congrFun hwσ_eq
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by rw [hpt i])
    · push Not at hadj
      obtain ⟨m, hm, hinv_m⟩ := hadj
      let k₁ : Fin p := ⟨m, Nat.lt_of_succ_lt hm⟩
      let k₂ : Fin p := ⟨m + 1, hm⟩
      have hk₁k₂ : k₁ < k₂ := Fin.lt_def.mpr (Nat.lt_succ_self m)
      let σ' : Equiv.Perm (Fin p) := (Equiv.swap k₁ k₂).trans σ
      have hsum_step : ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (σ i)) ≤
          ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (σ' i)) := by
        have hrest : ∀ i ∈ (Finset.univ : Finset (Fin p)), i ∉ ({k₁, k₂} : Finset (Fin p)) →
            mcpShiftedScalar γ (lam i) (w (σ' i)) -
              mcpShiftedScalar γ (lam i) (w (σ i)) = 0 := by
          intro i _ hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [σ', Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
        have hdiff : ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (σ' i)) -
            ∑ i : Fin p, mcpShiftedScalar γ (lam i) (w (σ i)) =
              (mcpShiftedScalar γ (lam k₁) (w (σ k₂)) - mcpShiftedScalar γ (lam k₁) (w (σ k₁))) -
                (mcpShiftedScalar γ (lam k₂) (w (σ k₂)) -
                  mcpShiftedScalar γ (lam k₂) (w (σ k₁))) := by
          rw [← Finset.sum_sub_distrib,
            ← Finset.sum_subset (Finset.subset_univ {k₁, k₂}) hrest,
            Finset.sum_pair hk₁k₂.ne]
          simp only [σ', Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          ring
        have hsup := mcpShiftedScalar_supermodular hγ (hlam_anti hk₁k₂.le)
          (hw_nn (σ k₁)) (hw_anti hinv_m.le)
        linarith
      have hcard_lt : permInvCount σ' < n := by
        rw [← hn]
        let S := (Finset.univ : Finset (Fin p × Fin p)).filter (fun q ↦ q.1 < q.2 ∧ σ q.2 < σ q.1)
        let S' := (Finset.univ : Finset (Fin p × Fin p)).filter
          (fun q ↦ q.1 < q.2 ∧ σ' q.2 < σ' q.1)
        let e : Fin p × Fin p → Fin p × Fin p :=
          fun q ↦ (Equiv.swap k₁ k₂ q.1, Equiv.swap k₁ k₂ q.2)
        have he_inj : Function.Injective e := fun p₁ p₂ hp ↦
          Prod.ext ((Equiv.swap k₁ k₂).injective (congrArg Prod.fst hp))
            ((Equiv.swap k₁ k₂).injective (congrArg Prod.snd hp))
        have hssub : S'.image e ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun r hr ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hr
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and] at hab
            simp only [S, e, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, hab.2⟩
            by_cases ha1 : a = k₁
            · subst ha1
              by_cases hb2 : b = k₂
              · subst hb2
                simp only [σ', Equiv.trans_apply, Equiv.swap_apply_left,
                  Equiv.swap_apply_right] at hab
                exact absurd (lt_trans hab.2 hinv_m) (lt_irrefl _)
              · have hbk₁ : b ≠ k₁ := hab.1.ne'
                rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbk₁ hb2, Fin.lt_def]
                have : k₁.val < b.val := hab.1
                have : b.val ≠ k₂.val := fun h ↦ hb2 (Fin.ext h)
                dsimp only [k₁, k₂] at *; omega
            · by_cases ha2 : a = k₂
              · subst ha2
                have hbk₁ : b ≠ k₁ := by
                  intro h; subst h; exact absurd (lt_trans hab.1 hk₁k₂) (lt_irrefl _)
                have hbk₂ : b ≠ k₂ := hab.1.ne'
                rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbk₁ hbk₂]
                exact lt_trans hk₁k₂ hab.1
              · rw [Equiv.swap_apply_of_ne_of_ne ha1 ha2]
                by_cases hb1 : b = k₁
                · subst hb1; rw [Equiv.swap_apply_left]; exact lt_trans hab.1 hk₁k₂
                · by_cases hb2 : b = k₂
                  · subst hb2
                    rw [Equiv.swap_apply_right, Fin.lt_def]
                    have : a.val < k₂.val := hab.1
                    have : a.val ≠ k₁.val := fun h ↦ ha1 (Fin.ext h)
                    dsimp only [k₁, k₂] at *; omega
                  · rw [Equiv.swap_apply_of_ne_of_ne hb1 hb2]; exact hab.1
          · have hmem_S : (k₁, k₂) ∈ S :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁k₂, hinv_m⟩
            rw [← heq, Finset.mem_image] at hmem_S
            obtain ⟨⟨a, b⟩, hab, hab_eq⟩ := hmem_S
            have ha : a = k₂ := by
              have := congrArg (fun q ↦ Equiv.swap k₁ k₂ q.1) hab_eq
              simpa [e] using this
            have hb : b = k₁ := by
              have := congrArg (fun q ↦ Equiv.swap k₁ k₂ q.2) hab_eq
              simpa [e] using this
            simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, ha, hb] at hab
            exact absurd (lt_trans hk₁k₂ hab.1) (lt_irrefl _)
        calc permInvCount σ' = S'.card := rfl
          _ = (S'.image e).card := (Finset.card_image_of_injective S' he_inj).symm
          _ < S.card := Finset.card_lt_card hssub
          _ = permInvCount σ := rfl
      exact hsum_step.trans (ih (permInvCount σ') hcard_lt σ' rfl)

private lemma sortedPenalty_mcpKernel_add_quad_eq_sum {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (x : EuclideanSpace ℝ (Fin p)) :
    sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2 =
      ∑ i : Fin p, mcpShiftedScalar γ (lam i) (sortedAbs x i) := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_decSort (fun i ↦ |x i|)
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin p, (sortedAbs x i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∑ i : Fin p, ‖x i‖ ^ 2 = ∑ i : Fin p, |x i| ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs]
    have h2 : ∑ i : Fin p, |x i| ^ 2 = ∑ i : Fin p, |x (σ i)| ^ 2 :=
      (Equiv.sum_comp σ (fun i ↦ |x i| ^ 2)).symm
    have h3 : ∑ i : Fin p, |x (σ i)| ^ 2 = ∑ i : Fin p, (sortedAbs x i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [sortedAbs_def, congrFun hσ i]; rfl
    exact h1.trans (h2.trans h3)
  rw [sortedPenalty_def, hnorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnn := sortedAbs_nonneg x i
  have heq := mcpKernel_abs_add_sq_eq hγ (hlam i) (sortedAbs x i)
  rw [abs_of_nonneg hnn] at heq
  rw [← heq]; ring

/-- Section III-B DC convexity theorem: for `γ > 0` and non-increasing nonnegative weights `lam`,
the quadratically shifted sorted MCP penalty
`x ↦ sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2` is convex on all of
`EuclideanSpace ℝ (Fin p)`. -/
theorem convexOn_sortedPenalty_mcpKernel_add_quad {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i) :
    ConvexOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ (Fin p) ↦
        sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2) := by
  have hperm_le : ∀ (z : EuclideanSpace ℝ (Fin p)) (σ : Equiv.Perm (Fin p)),
      ∑ i : Fin p, mcpShiftedScalar γ (lam i) (z (σ i)) ≤
        sortedPenalty (mcpKernel γ) lam z + (1 / (2 * γ)) * ‖z‖ ^ 2 := by
    intro z σ
    obtain ⟨σ_sort, hσ_sort⟩ := TauCeti.exists_perm_decSort (fun i ↦ |z i|)
    let τ : Equiv.Perm (Fin p) := σ.trans σ_sort.symm
    have hcomp : ∀ i, |z (σ i)| = sortedAbs z (τ i) := fun i ↦ by
      rw [sortedAbs_def, congrFun hσ_sort (τ i)]
      simp [τ]
    have habs_inv : ∀ i, mcpShiftedScalar γ (lam i) (z (σ i)) =
        mcpShiftedScalar γ (lam i) (sortedAbs z (τ i)) := fun i ↦ by
      simp only [mcpShiftedScalar, hcomp i, abs_of_nonneg (sortedAbs_nonneg z (τ i))]
    rw [sortedPenalty_mcpKernel_add_quad_eq_sum hγ hlam_nn z]
    calc ∑ i : Fin p, mcpShiftedScalar γ (lam i) (z (σ i))
        = ∑ i : Fin p, mcpShiftedScalar γ (lam i) (sortedAbs z (τ i)) :=
          Finset.sum_congr rfl fun i _ ↦ habs_inv i
      _ ≤ ∑ i : Fin p, mcpShiftedScalar γ (lam i) (sortedAbs z i) :=
          sum_mcpShiftedScalar_perm_le_of_antitone hγ hlam_anti (sortedAbs_antitone z)
            (sortedAbs_nonneg z) τ
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  let z : EuclideanSpace ℝ (Fin p) := a • x + b • y
  obtain ⟨σstar, hσstar⟩ := TauCeti.exists_perm_decSort (fun i ↦ |z i|)
  have hz_eq : sortedPenalty (mcpKernel γ) lam z + (1 / (2 * γ)) * ‖z‖ ^ 2 =
      ∑ i : Fin p, mcpShiftedScalar γ (lam i) (z (σstar i)) := by
    rw [sortedPenalty_mcpKernel_add_quad_eq_sum hγ hlam_nn z]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : sortedAbs z i = |z (σstar i)| := by rw [sortedAbs_def, congrFun hσstar i]; rfl
    simp [mcpShiftedScalar, hi]
  have hconv_sum : ∑ i : Fin p, mcpShiftedScalar γ (lam i) (z (σstar i)) ≤
      a * ∑ i : Fin p, mcpShiftedScalar γ (lam i) (x (σstar i)) +
        b * ∑ i : Fin p, mcpShiftedScalar γ (lam i) (y (σstar i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hc := (convexOn_mcpShiftedScalar hγ (hlam_nn i)).2 (Set.mem_univ (x (σstar i)))
      (Set.mem_univ (y (σstar i))) ha hb hab
    simpa [z, smul_eq_mul] using hc
  change sortedPenalty (mcpKernel γ) lam z + (1 / (2 * γ)) * ‖z‖ ^ 2 ≤ _
  rw [hz_eq]
  linarith [mul_le_mul_of_nonneg_left (hperm_le x σstar) ha,
    mul_le_mul_of_nonneg_left (hperm_le y σstar) hb]

/-- Difference-of-convex (DC) decomposition of sorted MCP: for `γ > 0`, `Antitone lam`, and
`∀ i, 0 ≤ lam i`, `sortedPenalty (mcpKernel γ) lam` is the difference of the convex shifted sorted
MCP penalty and the convex quadratic `(1 / (2 * γ)) * ‖x‖ ^ 2`. -/
theorem sortedPenalty_mcpKernel_dc_decomp {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ i, 0 ≤ lam i) :
    ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin p) ↦
          sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2) ∧
      ConvexOn ℝ Set.univ
        (fun x : EuclideanSpace ℝ (Fin p) ↦ (1 / (2 * γ)) * ‖x‖ ^ 2) ∧
      ∀ x : EuclideanSpace ℝ (Fin p),
        sortedPenalty (mcpKernel γ) lam x =
          (sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2) -
            (1 / (2 * γ)) * ‖x‖ ^ 2 := by
  refine ⟨convexOn_sortedPenalty_mcpKernel_add_quad hγ hlam_anti hlam_nn, ?_, fun _ ↦ by ring⟩
  have hnorm_conv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin p) ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 : (a * ‖x‖ + b * ‖y‖) ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, one_mul] at hsq2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  exact hnorm_conv.smul (by positivity)

/-- Majorization identity for the Section III-B MM iteration: for any
datafit `g`, base point `xk`, and `γ > 0`, the convexified surrogate
`x ↦ g x - ⟪x, (1/γ)•xk⟫ + (Ψ(x) + (1/(2γ))‖x‖²) + (1/(2γ))‖xk‖²` (with `Ψ = sortedPenalty
(mcpKernel γ) lam`) equals `g x + Ψ(x) + (1 / (2 * γ)) * ‖x - xk‖ ^ 2`, so it globally majorizes
`g + Ψ` with exact tangency at `x = xk`. -/
theorem sortedPenalty_mcpKernel_mm_majorizes {p : ℕ} {γ : ℝ} (hγ : 0 < γ) (lam : Fin p → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → ℝ) (xk x : EuclideanSpace ℝ (Fin p)) :
    g x + sortedPenalty (mcpKernel γ) lam x ≤
      g x - inner ℝ x ((1 / γ) • xk) +
        (sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2) +
        (1 / (2 * γ)) * ‖xk‖ ^ 2 ∧
    g xk - inner ℝ xk ((1 / γ) • xk) +
      (sortedPenalty (mcpKernel γ) lam xk + (1 / (2 * γ)) * ‖xk‖ ^ 2) +
      (1 / (2 * γ)) * ‖xk‖ ^ 2 =
      g xk + sortedPenalty (mcpKernel γ) lam xk := by
  have hid (z : EuclideanSpace ℝ (Fin p)) :
      (1 / (2 * γ)) * ‖z - xk‖ ^ 2 =
        (1 / (2 * γ)) * ‖z‖ ^ 2 - inner ℝ z ((1 / γ) • xk) + (1 / (2 * γ)) * ‖xk‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right]
    ring
  have heq : g x - inner ℝ x ((1 / γ) • xk) +
      (sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2) + (1 / (2 * γ)) * ‖xk‖ ^ 2 =
      g x + sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x - xk‖ ^ 2 := by
    rw [hid x]; ring
  have heq_xk : g xk - inner ℝ xk ((1 / γ) • xk) +
      (sortedPenalty (mcpKernel γ) lam xk + (1 / (2 * γ)) * ‖xk‖ ^ 2) + (1 / (2 * γ)) * ‖xk‖ ^ 2 =
      g xk + sortedPenalty (mcpKernel γ) lam xk + (1 / (2 * γ)) * ‖xk - xk‖ ^ 2 := by
    rw [hid xk]; ring
  rw [heq, heq_xk, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)), rfl⟩

/-- Monotone descent of the MM update: any minimizer `xnext` of the MM
subproblem `x ↦ g x - inner ℝ x ((1 / γ) • xk) + (sortedPenalty (mcpKernel γ) lam x +
(1 / (2 * γ)) * ‖x‖ ^ 2)` decreases `g + sortedPenalty (mcpKernel γ) lam` relative to `xk`. -/
theorem sortedPenalty_mcpKernel_mm_descent {p : ℕ} {γ : ℝ} (hγ : 0 < γ) (lam : Fin p → ℝ)
    (g : EuclideanSpace ℝ (Fin p) → ℝ) {xk xnext : EuclideanSpace ℝ (Fin p)}
    (hmin : IsMinOn (fun x ↦ g x - inner ℝ x ((1 / γ) • xk) +
        (sortedPenalty (mcpKernel γ) lam x + (1 / (2 * γ)) * ‖x‖ ^ 2)) Set.univ xnext) :
    g xnext + sortedPenalty (mcpKernel γ) lam xnext ≤
      g xk + sortedPenalty (mcpKernel γ) lam xk := by
  have hmaj := sortedPenalty_mcpKernel_mm_majorizes hγ lam g xk xnext
  have hle := hmin (Set.mem_univ xk)
  change g xnext - inner ℝ xnext ((1 / γ) • xk) +
      (sortedPenalty (mcpKernel γ) lam xnext + (1 / (2 * γ)) * ‖xnext‖ ^ 2) ≤
    g xk - inner ℝ xk ((1 / γ) • xk) +
      (sortedPenalty (mcpKernel γ) lam xk + (1 / (2 * γ)) * ‖xk‖ ^ 2) at hle
  linarith [hmaj.1, hmaj.2]

/-! ### 2. Block optimality function `mcpBlockDeriv` and active-prefix breakpoint formula -/

/-- Block optimality function `f_B(z) = (|B| / η) * (z - ȳ_B) + ∑ i ∈ B, max (λ_i - z / γ) 0`
for sorted MCP. -/
noncomputable def mcpBlockDeriv {p : ℕ} (γ : ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) : ℝ :=
  (B.finset.card : ℝ) / η * (z - blockAvg (fun i ↦ y i) B) +
    ∑ i ∈ B.finset, max (lam i - z / γ) 0

theorem mcpBlockDeriv_def {p : ℕ} (γ : ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) (z : ℝ) :
    mcpBlockDeriv γ lam η y B z =
      (B.finset.card : ℝ) / η * (z - blockAvg (fun i ↦ y i) B) +
        ∑ i ∈ B.finset, max (lam i - z / γ) 0 := by
  rw [mcpBlockDeriv]

private lemma deriv_blockProxObj_mcpKernel_eq {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) {z : ℝ} (hz : 0 < z) :
    deriv (blockProxObj (mcpKernel γ) lam η y B) z = mcpBlockDeriv γ lam η y B z := by
  rw [deriv_blockProxObj_eq (isSortedPenaltyKernel_mcpKernel hγ) hlam η y B hz, mcpBlockDeriv_def]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ deriv_mcpKernel_of_nonneg hγ hz (hlam i)

/-- `mcpBlockDeriv γ lam η y B` is continuous on `ℝ` (hence on `[0, ∞)`). -/
theorem continuous_mcpBlockDeriv {p : ℕ} (γ : ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    Continuous (mcpBlockDeriv γ lam η y B) := by
  rw [funext (mcpBlockDeriv_def γ lam η y B)]
  refine (continuous_const.mul (continuous_id.sub continuous_const)).add ?_
  exact continuous_finsetSum B.finset fun i _ ↦
    (continuous_const.sub (continuous_id.div_const γ)).max continuous_const

/-- For `0 < η < γ`, `mcpBlockDeriv γ lam η y B` is strictly increasing on `[0, ∞)` (in fact on
all of `ℝ`). -/
theorem strictMonoOn_mcpBlockDeriv {p : ℕ} {γ η : ℝ} (hγ : 0 < γ) (hη0 : 0 < η) (hηγ : η < γ)
    (lam : Fin p → ℝ) (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    StrictMonoOn (mcpBlockDeriv γ lam η y B) (Set.Ici 0) := by
  intro z₁ _ z₂ _ hz
  rw [mcpBlockDeriv_def, mcpBlockDeriv_def]
  have hd_pos : 0 < (z₂ - z₁) / γ := div_pos (sub_pos.mpr hz) hγ
  have hsum_lip : -(B.finset.card : ℝ) * ((z₂ - z₁) / γ) ≤
      ∑ i ∈ B.finset, max (lam i - z₂ / γ) 0 - ∑ i ∈ B.finset, max (lam i - z₁ / γ) 0 := by
    have hconst : -(B.finset.card : ℝ) * ((z₂ - z₁) / γ) =
        ∑ _i ∈ B.finset, -((z₂ - z₁) / γ) := by
      rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : max (lam i - z₁ / γ) 0 ≤ max (lam i - z₂ / γ) 0 + (z₂ - z₁) / γ := by
      refine max_le ?_ (by positivity)
      have h1 : lam i - z₂ / γ ≤ max (lam i - z₂ / γ) 0 := le_max_left _ _
      have hid : lam i - z₁ / γ = (lam i - z₂ / γ) + (z₂ - z₁) / γ := by ring
      linarith
    linarith
  have hc : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hdiff_lin : (B.finset.card : ℝ) / η * (z₂ - blockAvg (fun i ↦ y i) B) -
      (B.finset.card : ℝ) / η * (z₁ - blockAvg (fun i ↦ y i) B) =
        (B.finset.card : ℝ) * ((z₂ - z₁) / η) := by ring
  have hgap : (z₂ - z₁) / γ < (z₂ - z₁) / η :=
    div_lt_div_of_pos_left (sub_pos.mpr hz) hη0 hηγ
  nlinarith

private lemma mcpBlockDeriv_zero {p : ℕ} (γ : ℝ) {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (η : ℝ) (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    mcpBlockDeriv γ lam η y B 0 =
      -(B.finset.card : ℝ) / η * blockAvg (fun i ↦ y i) B +
        (B.finset.card : ℝ) * blockAvg lam B := by
  rw [mcpBlockDeriv_def, zero_div, zero_sub, ← sum_eq_card_mul_blockAvg lam B]
  have hsum : ∑ i ∈ B.finset, max (lam i - 0) 0 = ∑ i ∈ B.finset, lam i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [sub_zero, max_eq_left (hlam i)]
  rw [hsum]; ring

/-- Zero-threshold characterization for sorted MCP (`0 < γ`, `∀ i, 0 ≤ lam i`, `0 < η < γ`):
`weakChi (mcpKernel γ) lam η y B = 0 ↔ blockAvg (fun i ↦ y i) B ≤ η * blockAvg lam B`. -/
theorem weakChi_mcpKernel_eq_zero_iff {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hη0 : 0 < η) (hηγ : η < γ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    weakChi (mcpKernel γ) lam η y B = 0 ↔
      blockAvg (fun i ↦ y i) B ≤ η * blockAvg lam B := by
  have hημ : η < 1 / (1 / γ) := by rwa [one_div_one_div]
  rw [weakChi_eq_zero_iff (isSortedPenaltyKernel_mcpKernel hγ) hlam
    (isWeaklyConvexPenalty_mcpKernel hγ hlam) hη0 hημ y B]
  have hcard : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hf0_iff : 0 ≤ mcpBlockDeriv γ lam η y B 0 ↔
      blockAvg (fun i ↦ y i) B ≤ η * blockAvg lam B := by
    rw [mcpBlockDeriv_zero γ hlam η y B]
    have hmul : 0 ≤ -(B.finset.card : ℝ) / η * blockAvg (fun i ↦ y i) B +
          (B.finset.card : ℝ) * blockAvg lam B ↔
        0 ≤ η * (-(B.finset.card : ℝ) / η * blockAvg (fun i ↦ y i) B +
          (B.finset.card : ℝ) * blockAvg lam B) :=
      ⟨fun h ↦ mul_nonneg hη0.le h, fun h ↦ nonneg_of_mul_nonneg_right h hη0⟩
    rw [hmul, show η * (-(B.finset.card : ℝ) / η * blockAvg (fun i ↦ y i) B +
        (B.finset.card : ℝ) * blockAvg lam B) =
      (B.finset.card : ℝ) * (η * blockAvg lam B - blockAvg (fun i ↦ y i) B) by
        field_simp [hη0.ne']; ring]
    exact ⟨fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_right h hcard),
      fun h ↦ mul_nonneg hcard.le (sub_nonneg.mpr h)⟩
  rw [← hf0_iff]
  constructor
  · intro hpos
    have htend : Tendsto (mcpBlockDeriv γ lam η y B) (𝓝[>] 0) (𝓝 (mcpBlockDeriv γ lam η y B 0)) :=
      (continuous_mcpBlockDeriv γ lam η y B).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [← deriv_blockProxObj_mcpKernel_eq hγ hlam η y B hz]
    exact hpos z hz
  · intro hf0 z hz
    rw [deriv_blockProxObj_mcpKernel_eq hγ hlam η y B hz]
    exact hf0.trans (strictMonoOn_mcpBlockDeriv hγ hη0 hηγ lam y B self_mem_Ici hz.le hz).le

/-- Interior optimality characterization for sorted MCP: when `η * blockAvg lam B < blockAvg y B`,
`0 < weakChi (mcpKernel γ) lam η y B` and `weakChi` is the unique zero of `mcpBlockDeriv`. -/
theorem weakChi_mcpKernel_pos_and_mcpBlockDeriv_eq_zero {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i) (hη0 : 0 < η) (hηγ : η < γ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p}
    (hgt : η * blockAvg lam B < blockAvg (fun i ↦ y i) B) :
    0 < weakChi (mcpKernel γ) lam η y B ∧
      mcpBlockDeriv γ lam η y B (weakChi (mcpKernel γ) lam η y B) = 0 := by
  have hημ : η < 1 / (1 / γ) := by rwa [one_div_one_div]
  have hne0 : weakChi (mcpKernel γ) lam η y B ≠ 0 := by
    rw [ne_eq, weakChi_mcpKernel_eq_zero_iff hγ hlam hη0 hηγ y B]
    linarith
  have hpos : 0 < weakChi (mcpKernel γ) lam η y B :=
    lt_of_le_of_ne (weakChi_nonneg _ _ _ _ _) hne0.symm
  refine ⟨hpos, ?_⟩
  rw [← deriv_blockProxObj_mcpKernel_eq hγ hlam η y B hpos]
  exact weakChi_deriv_eq_zero_of_pos (isSortedPenaltyKernel_mcpKernel hγ) hlam
    (isWeaklyConvexPenalty_mcpKernel hγ hlam) hη0 hημ hpos

/-- Active prefix `B.finset.filter (fun j ↦ j ≤ i)` of block `B` up to index `i`. -/
def mcpActivePrefix {p : ℕ} (B : Block p) (i : Fin p) : Finset (Fin p) :=
  B.finset.filter (fun j ↦ j ≤ i)

theorem mcpActivePrefix_def {p : ℕ} (B : Block p) (i : Fin p) :
    mcpActivePrefix B i = B.finset.filter (fun j ↦ j ≤ i) := by
  rw [mcpActivePrefix]

private lemma card_mcpActivePrefix {p : ℕ} (B : Block p) {i : Fin p} (hi : i ∈ B.finset) :
    (mcpActivePrefix B i).card = i.val - B.lo + 1 := by
  have hi_bounds := (Block.mem_finset_iff B i).mp hi
  let B' : Block p := ⟨B.lo, i.val, hi_bounds.1, i.isLt⟩
  have heq : mcpActivePrefix B i = B'.finset := by
    ext j
    simp only [mcpActivePrefix_def, Finset.mem_filter, Block.mem_finset_iff, Fin.le_def, B']
    have := hi_bounds.2; omega
  rw [heq, B'.card_finset]

/-- Breakpoint `v_i = (|B| * γ - η * (i - B.lo + 1)) * lam i + η * ∑ j ∈ mcpActivePrefix B i, lam j`
for sorted MCP on block `B` at index `i`. -/
noncomputable def mcpBreakpoint {p : ℕ} (γ : ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (B : Block p) (i : Fin p) : ℝ :=
  ((B.finset.card : ℝ) * γ - η * ((i.val - B.lo + 1 : ℕ) : ℝ)) * lam i +
    η * ∑ j ∈ mcpActivePrefix B i, lam j

theorem mcpBreakpoint_def {p : ℕ} (γ : ℝ) (lam : Fin p → ℝ) (η : ℝ)
    (B : Block p) (i : Fin p) :
    mcpBreakpoint γ lam η B i =
      ((B.finset.card : ℝ) * γ - η * ((i.val - B.lo + 1 : ℕ) : ℝ)) * lam i +
        η * ∑ j ∈ mcpActivePrefix B i, lam j := by
  rw [mcpBreakpoint]

private lemma eta_mul_mcpBlockDeriv_at_gamma_lam {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) {η : ℝ} (hη0 : 0 < η)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) {i : Fin p} (hi : i ∈ B.finset) :
    η * mcpBlockDeriv γ lam η y B (γ * lam i) =
      mcpBreakpoint γ lam η B i - (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B := by
  rw [mcpBlockDeriv_def, mcpBreakpoint_def]
  have hdiv : γ * lam i / γ = lam i := mul_div_cancel_left₀ (lam i) hγ.ne'
  rw [hdiv]
  have hsum : ∑ j ∈ B.finset, max (lam j - lam i) 0 =
      (∑ j ∈ mcpActivePrefix B i, lam j) - ((i.val - B.lo + 1 : ℕ) : ℝ) * lam i := by
    have hsplit : ∑ j ∈ B.finset, max (lam j - lam i) 0 =
        ∑ j ∈ mcpActivePrefix B i, max (lam j - lam i) 0 +
          ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), max (lam j - lam i) 0 := by
      rw [mcpActivePrefix_def, Finset.sum_filter_add_sum_filter_not]
    have h2 : ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), max (lam j - lam i) 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : i ≤ j := le_of_not_ge (Finset.mem_filter.mp hj).2
      exact max_eq_right (sub_nonpos.mpr (hlam_anti hij))
    have h1 : ∑ j ∈ mcpActivePrefix B i, max (lam j - lam i) 0 =
        (∑ j ∈ mcpActivePrefix B i, lam j) - ((mcpActivePrefix B i).card : ℝ) * lam i := by
      have hpos_sub : ∑ j ∈ mcpActivePrefix B i, max (lam j - lam i) 0 =
          ∑ j ∈ mcpActivePrefix B i, (lam j - lam i) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mcpActivePrefix_def, Finset.mem_filter] at hj
        exact max_eq_left (sub_nonneg.mpr (hlam_anti hj.2))
      rw [hpos_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, h2, add_zero, h1, card_mcpActivePrefix B hi]
  rw [hsum]
  field_simp [hη0.ne']; ring

private lemma mcpBlockDeriv_eq_affine_on_interval {p : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) {η : ℝ} (hη0 : 0 < η)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) {i : Fin p} (hi : i ∈ B.finset)
    {z : ℝ} (hz_hi : z ≤ γ * lam i)
    (hz_lo : ∀ j ∈ B.finset, i < j → γ * lam j ≤ z) :
    mcpBlockDeriv γ lam η y B z =
      (B.finset.card : ℝ) / η *
        ((1 - (((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ)) * (η / γ)) * z -
          (blockAvg (fun j ↦ y j) B -
            (η / (B.finset.card : ℝ)) * ∑ j ∈ mcpActivePrefix B i, lam j)) := by
  have hcard : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  rw [mcpBlockDeriv_def]
  have hsum : ∑ j ∈ B.finset, max (lam j - z / γ) 0 =
      (∑ j ∈ mcpActivePrefix B i, lam j) - ((i.val - B.lo + 1 : ℕ) : ℝ) * (z / γ) := by
    have hsplit : ∑ j ∈ B.finset, max (lam j - z / γ) 0 =
        ∑ j ∈ mcpActivePrefix B i, max (lam j - z / γ) 0 +
          ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), max (lam j - z / γ) 0 := by
      rw [mcpActivePrefix_def, Finset.sum_filter_add_sum_filter_not]
    have h2 : ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), max (lam j - z / γ) 0 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_filter] at hj
      have hij : i < j := lt_of_not_ge hj.2
      have hle : lam j ≤ z / γ := (le_div_iff₀ hγ).mpr (by linarith [hz_lo j hj.1 hij])
      exact max_eq_right (sub_nonpos.mpr hle)
    have h1 : ∑ j ∈ mcpActivePrefix B i, max (lam j - z / γ) 0 =
        (∑ j ∈ mcpActivePrefix B i, lam j) - ((mcpActivePrefix B i).card : ℝ) * (z / γ) := by
      have hpos_sub : ∑ j ∈ mcpActivePrefix B i, max (lam j - z / γ) 0 =
          ∑ j ∈ mcpActivePrefix B i, (lam j - z / γ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [mcpActivePrefix_def, Finset.mem_filter] at hj
        have hge : z / γ ≤ lam j :=
          ((div_le_iff₀ hγ).mpr (by linarith)).trans (hlam_anti hj.2)
        exact max_eq_left (sub_nonneg.mpr hge)
      rw [hpos_sub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit, h2, add_zero, h1, card_mcpActivePrefix B hi]
  rw [hsum]
  field_simp [hcard, hγ.ne', hη0.ne']; ring

private lemma mcp_denom_pos {p : ℕ} {γ η : ℝ} (hγ : 0 < γ) (hηγ : η < γ)
    (B : Block p) {i : Fin p} (hi : i ∈ B.finset) (hη_nn : 0 ≤ η) :
    0 < 1 - (((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ)) * (η / γ) := by
  have hcard_pos : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hm_le : ((i.val - B.lo + 1 : ℕ) : ℝ) ≤ B.finset.card := by
    rw [← card_mcpActivePrefix B hi]
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hfrac1 : ((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ) ≤ 1 :=
    (div_le_one hcard_pos).mpr hm_le
  have hfrac2 : η / γ < 1 := (div_lt_one hγ).mpr hηγ
  have hprod : (((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ)) * (η / γ) < 1 * 1 := by
    have hm_pos : (0 : ℝ) < ((i.val - B.lo + 1 : ℕ) : ℝ) := by positivity
    have hdiv_pos : 0 < ((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ) :=
      div_pos hm_pos hcard_pos
    nlinarith [div_nonneg hη_nn hγ.le]
  linarith

/-- Corrected active-interval root equivalence for `\label{ex:smcp}`: for `Antitone lam`,
`0 < γ`, `0 < η < γ`, and `i ∈ B.finset`, whenever `z ≤ γ * lam i` and `z ≥ γ * lam j` for all
`j ∈ B.finset` with `i < j`, `mcpBlockDeriv γ lam η y B z = 0` iff `z` equals the affine formula
`(ȳ_B - (η / |B|) * ∑ j ∈ mcpActivePrefix B i, lam j) / (1 - ((i - B.lo + 1) / |B|) * (η / γ))`. -/
theorem mcpBlockDeriv_eq_zero_iff_on_interval {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hη0 : 0 < η) (hηγ : η < γ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) {i : Fin p} (hi : i ∈ B.finset)
    {z : ℝ} (hz_hi : z ≤ γ * lam i) (hz_lo : ∀ j ∈ B.finset, i < j → γ * lam j ≤ z) :
    mcpBlockDeriv γ lam η y B z = 0 ↔
      z = (blockAvg (fun j ↦ y j) B -
            (η / (B.finset.card : ℝ)) * ∑ j ∈ mcpActivePrefix B i, lam j) /
          (1 - (((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ)) * (η / γ)) := by
  rw [mcpBlockDeriv_eq_affine_on_interval hγ hlam_anti hη0 y B hi hz_hi hz_lo]
  have hcard_pos : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hcoef_ne : ((B.finset.card : ℝ) / η) ≠ 0 := (div_pos hcard_pos hη0).ne'
  have hden_pos := mcp_denom_pos hγ hηγ B hi hη0.le
  rw [mul_eq_zero, or_iff_right hcoef_ne, sub_eq_zero, eq_div_iff hden_pos.ne', mul_comm]

private lemma eta_sum_lam_add_le_mcpBreakpoint {p : ℕ} (γ : ℝ) {η : ℝ} (hη0 : 0 ≤ η)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (B : Block p) {i : Fin p} (hi : i ∈ B.finset) :
    η * ∑ j ∈ B.finset, lam j + (B.finset.card : ℝ) * (γ - η) * lam i ≤
      mcpBreakpoint γ lam η B i := by
  rw [mcpBreakpoint_def]
  have hsplit : ∑ j ∈ B.finset, lam j =
      ∑ j ∈ mcpActivePrefix B i, lam j +
        ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam j := by
    rw [mcpActivePrefix_def, Finset.sum_filter_add_sum_filter_not]
  have hcard_split : B.finset.card =
      (mcpActivePrefix B i).card + (B.finset.filter (fun j ↦ ¬ j ≤ i)).card := by
    rw [mcpActivePrefix_def, Finset.card_filter_add_card_filter_not]
  have hrem_le : ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam j ≤
      ((B.finset.filter (fun j ↦ ¬ j ≤ i)).card : ℝ) * lam i := by
    calc ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam j
        ≤ ∑ _j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam i :=
          Finset.sum_le_sum fun j hj ↦ hlam_anti (le_of_not_ge (Finset.mem_filter.mp hj).2)
      _ = ((B.finset.filter (fun j ↦ ¬ j ≤ i)).card : ℝ) * lam i := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hc_eq : (B.finset.card : ℝ) =
      ((i.val - B.lo + 1 : ℕ) : ℝ) + ((B.finset.filter (fun j ↦ ¬ j ≤ i)).card : ℝ) := by
    rw [← card_mcpActivePrefix B hi]; exact_mod_cast hcard_split
  have hc_mul : η * (B.finset.card : ℝ) * lam i =
      η * ((i.val - B.lo + 1 : ℕ) : ℝ) * lam i +
        η * ((B.finset.filter (fun j ↦ ¬ j ≤ i)).card : ℝ) * lam i := by
    rw [hc_eq]; ring
  rw [hsplit, mul_add]
  linarith [hc_mul, mul_le_mul_of_nonneg_left hrem_le hη0]

/-- Closed-form breakpoint formula for `weakChi (mcpKernel γ)` on an interior active prefix:
when `i ∈ B.finset` satisfies `hnext : i.val + 1 ≤ B.hi` and the corrected breakpoint condition
`v_{i+1} ≤ |B| * blockAvg y B < v_i` holds, `weakChi (mcpKernel γ) lam η y B` equals
`(blockAvg y B - (η / |B|) * ∑ j ∈ mcpActivePrefix B i, lam j) /
  (1 - ((i - B.lo + 1) / |B|) * (η / γ))`. -/
theorem weakChi_mcpKernel_eq_of_breakpoint_interval {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hη0 : 0 < η) (hηγ : η < γ) (y : EuclideanSpace ℝ (Fin p)) (B : Block p)
    {i : Fin p} (hi : i ∈ B.finset) (hnext : i.val + 1 ≤ B.hi)
    (hlo : mcpBreakpoint γ lam η B ⟨i.val + 1, lt_of_le_of_lt hnext B.hi_lt⟩ ≤
      (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B)
    (hhi : (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B < mcpBreakpoint γ lam η B i) :
    weakChi (mcpKernel γ) lam η y B =
      (blockAvg (fun j ↦ y j) B -
          (η / (B.finset.card : ℝ)) * ∑ j ∈ mcpActivePrefix B i, lam j) /
        (1 - (((i.val - B.lo + 1 : ℕ) : ℝ) / (B.finset.card : ℝ)) * (η / γ)) := by
  let inext : Fin p := ⟨i.val + 1, lt_of_le_of_lt hnext B.hi_lt⟩
  have hinext : inext ∈ B.finset := by
    rw [Block.mem_finset_iff] at hi ⊢; exact ⟨by dsimp [inext]; omega, hnext⟩
  have hcard_pos : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hbp_ge := eta_sum_lam_add_le_mcpBreakpoint γ hη0.le hlam_anti B hinext
  rw [sum_eq_card_mul_blockAvg lam B] at hbp_ge
  have h1_pos : (0 : ℝ) < (B.finset.card : ℝ) * (γ - η) := mul_pos hcard_pos (by linarith)
  by_cases hgt : η * blockAvg lam B < blockAvg (fun j ↦ y j) B
  · obtain ⟨hchi_pos, hchi_zero⟩ :=
      weakChi_mcpKernel_pos_and_mcpBlockDeriv_eq_zero hγ hlam_nn hη0 hηγ hgt
    have hsmono := strictMonoOn_mcpBlockDeriv hγ hη0 hηγ lam y B
    have hf_hi : 0 < mcpBlockDeriv γ lam η y B (γ * lam i) := by
      have hid := eta_mul_mcpBlockDeriv_at_gamma_lam hγ hlam_anti hη0 y B hi
      by_contra hle; push Not at hle; nlinarith
    have hf_lo : mcpBlockDeriv γ lam η y B (γ * lam inext) ≤ 0 := by
      have hid := eta_mul_mcpBlockDeriv_at_gamma_lam hγ hlam_anti hη0 y B hinext
      by_contra hpos; push Not at hpos; nlinarith
    have hz_hi : weakChi (mcpKernel γ) lam η y B ≤ γ * lam i := by
      by_contra hnot; push Not at hnot
      have hlt := hsmono (mul_nonneg hγ.le (hlam_nn i)) hchi_pos.le hnot
      linarith
    have hz_lo_inext : γ * lam inext ≤ weakChi (mcpKernel γ) lam η y B := by
      by_contra hnot; push Not at hnot
      have hlt := hsmono hchi_pos.le (mul_nonneg hγ.le (hlam_nn inext)) hnot
      linarith
    have hz_lo : ∀ j ∈ B.finset, i < j → γ * lam j ≤ weakChi (mcpKernel γ) lam η y B := by
      intro j _ hij
      have h1 : inext ≤ j := Fin.le_def.mpr (by dsimp [inext]; exact hij)
      exact (mul_le_mul_of_nonneg_left (hlam_anti h1) hγ.le).trans hz_lo_inext
    exact (mcpBlockDeriv_eq_zero_iff_on_interval hγ hlam_anti hη0 hηγ y B hi hz_hi hz_lo).mp
      hchi_zero
  · push Not at hgt
    have heq_y : (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B ≤
        η * ((B.finset.card : ℝ) * blockAvg lam B) := by nlinarith
    have hlam_inext0 : lam inext = 0 := by
      by_contra hne
      have hpos_l : 0 < lam inext := lt_of_le_of_ne (hlam_nn inext) (Ne.symm hne)
      nlinarith [mul_pos h1_pos hpos_l]
    have hrest0 : ∀ j ∈ B.finset, ¬ j ≤ i → lam j = 0 := by
      intro j _ hnot
      have hij : inext ≤ j := Fin.le_def.mpr (by dsimp [inext]; omega)
      exact le_antisymm ((hlam_anti hij).trans hlam_inext0.le) (hlam_nn j)
    have hsum_eq : ∑ j ∈ mcpActivePrefix B i, lam j = ∑ j ∈ B.finset, lam j := by
      have hsplit : ∑ j ∈ B.finset, lam j =
          ∑ j ∈ mcpActivePrefix B i, lam j +
            ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam j := by
        rw [mcpActivePrefix_def, Finset.sum_filter_add_sum_filter_not]
      have h0 : ∑ j ∈ B.finset.filter (fun j ↦ ¬ j ≤ i), lam j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ hrest0 j (Finset.mem_filter.mp hj).1
          (Finset.mem_filter.mp hj).2
      linarith
    rw [(weakChi_mcpKernel_eq_zero_iff hγ hlam_nn hη0 hηγ y B).mpr hgt, hsum_eq,
      sum_eq_card_mul_blockAvg lam B]
    have hnum0 : blockAvg (fun j ↦ y j) B -
        (η / (B.finset.card : ℝ)) * ((B.finset.card : ℝ) * blockAvg lam B) = 0 := by
      have hy_ge : η * ((B.finset.card : ℝ) * blockAvg lam B) ≤
          (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B := by
        nlinarith [mul_nonneg h1_pos.le (hlam_nn inext)]
      have hy_eq : blockAvg (fun j ↦ y j) B = η * blockAvg lam B := by nlinarith
      rw [hy_eq]; field_simp [hcard_pos.ne']; ring
    rw [hnum0, zero_div]

/-- Full-block active formula (`i = B.hiFin`, `m = |B|`): when
`η * ∑ j ∈ B.finset, lam j < |B| * blockAvg y B ≤ mcpBreakpoint γ lam η B B.hiFin`,
`weakChi (mcpKernel γ) lam η y B = (blockAvg y B - η * blockAvg lam B) / (1 - η / γ)`. -/
theorem weakChi_mcpKernel_eq_of_lt_last_breakpoint {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hη0 : 0 < η) (hηγ : η < γ) (y : EuclideanSpace ℝ (Fin p)) (B : Block p)
    (hgt : η * blockAvg lam B < blockAvg (fun j ↦ y j) B)
    (hle : (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B ≤ mcpBreakpoint γ lam η B B.hiFin) :
    weakChi (mcpKernel γ) lam η y B =
      (blockAvg (fun j ↦ y j) B - η * blockAvg lam B) / (1 - η / γ) := by
  obtain ⟨hchi_pos, hchi_zero⟩ :=
    weakChi_mcpKernel_pos_and_mcpBlockDeriv_eq_zero hγ hlam_nn hη0 hηγ hgt
  have hi := B.hiFin_mem_finset
  have hsmono := strictMonoOn_mcpBlockDeriv hγ hη0 hηγ lam y B
  have hf_hi : 0 ≤ mcpBlockDeriv γ lam η y B (γ * lam B.hiFin) := by
    have hid := eta_mul_mcpBlockDeriv_at_gamma_lam hγ hlam_anti hη0 y B hi
    exact nonneg_of_mul_nonneg_right (by linarith) hη0
  have hz_hi : weakChi (mcpKernel γ) lam η y B ≤ γ * lam B.hiFin := by
    by_contra hnot; push Not at hnot
    have hlt := hsmono (mul_nonneg hγ.le (hlam_nn B.hiFin)) hchi_pos.le hnot
    linarith
  have hz_lo : ∀ j ∈ B.finset, B.hiFin < j → γ * lam j ≤ weakChi (mcpKernel γ) lam η y B := by
    intro j hj hlt
    rw [Block.mem_finset_iff] at hj
    rw [Fin.lt_def, B.hiFin_val] at hlt
    omega
  have heq := (mcpBlockDeriv_eq_zero_iff_on_interval hγ hlam_anti hη0 hηγ y B hi hz_hi hz_lo).mp
    hchi_zero
  have hpref : mcpActivePrefix B B.hiFin = B.finset := by
    ext j
    simp only [mcpActivePrefix_def, Finset.mem_filter, and_iff_left_iff_imp]
    intro hj; rw [Block.mem_finset_iff] at hj
    exact Fin.le_def.mpr (by rw [B.hiFin_val]; exact hj.2)
  have hm_eq : ((B.hiFin.val - B.lo + 1 : ℕ) : ℝ) = B.finset.card := by
    rw [B.hiFin_val, ← B.card_finset]
  have hcard : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  rw [heq, hpref, hm_eq, div_self hcard, one_mul, sum_eq_card_mul_blockAvg lam B]
  congr 1
  field_simp [hcard]

/-- Saturated branch (`m = 0`): when `mcpBreakpoint γ lam η B B.loFin ≤ |B| * blockAvg y B` and
`0 ≤ blockAvg y B`, `weakChi (mcpKernel γ) lam η y B = blockAvg y B`. -/
theorem weakChi_mcpKernel_eq_blockAvg_of_first_breakpoint_le {p : ℕ} {γ η : ℝ} (hγ : 0 < γ)
    {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam_nn : ∀ j, 0 ≤ lam j)
    (hη0 : 0 < η) (hηγ : η < γ) (y : EuclideanSpace ℝ (Fin p)) (B : Block p)
    (hybar : 0 ≤ blockAvg (fun j ↦ y j) B)
    (hle : mcpBreakpoint γ lam η B B.loFin ≤ (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B) :
    weakChi (mcpKernel γ) lam η y B = blockAvg (fun j ↦ y j) B := by
  have hημ : η < 1 / (1 / γ) := by rwa [one_div_one_div]
  have hbp_lo : mcpBreakpoint γ lam η B B.loFin = (B.finset.card : ℝ) * γ * lam B.loFin := by
    have hpref : mcpActivePrefix B B.loFin = {B.loFin} := by
      ext j
      simp only [mcpActivePrefix_def, Finset.mem_filter, Block.mem_finset_iff,
        Finset.mem_singleton, Fin.le_def]
      refine ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ Fin.ext ?_, fun h ↦ ?_⟩
      · rw [B.loFin_val] at h2 ⊢; omega
      · subst h; rw [B.loFin_val]; exact ⟨⟨le_rfl, B.lo_le_hi⟩, le_rfl⟩
    rw [mcpBreakpoint_def, hpref, Finset.sum_singleton, B.loFin_val, Nat.sub_self, zero_add,
      Nat.cast_one]
    ring
  have hy_ge : γ * lam B.loFin ≤ blockAvg (fun j ↦ y j) B := by
    have hc : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
    rw [hbp_lo, mul_assoc] at hle
    exact le_of_mul_le_mul_left hle hc
  rcases hybar.eq_or_lt with hy0 | hypos
  · have hlam0 : ∀ j ∈ B.finset, lam j = 0 := fun j hj ↦ by
      have h1 : B.loFin ≤ j := Fin.le_def.mpr
        (by rw [B.loFin_val]; exact ((Block.mem_finset_iff B j).mp hj).1)
      have h2 : lam j ≤ lam B.loFin := hlam_anti h1
      have h3 : γ * lam B.loFin ≤ 0 := hy_ge.trans hy0.symm.le
      nlinarith [hlam_nn j, hlam_nn B.loFin]
    have havg0 : blockAvg lam B = 0 :=
      (blockAvg_eq_zero_iff_of_nonneg B fun j _ ↦ hlam_nn j).mpr hlam0
    rw [← hy0]
    exact (weakChi_mcpKernel_eq_zero_iff hγ hlam_nn hη0 hηγ y B).mpr
      (by rw [← hy0, havg0, mul_zero])
  · refine (eq_weakChi_of_deriv_eq_zero (isSortedPenaltyKernel_mcpKernel hγ) hlam_nn
      (isWeaklyConvexPenalty_mcpKernel hγ hlam_nn) hη0 hημ hypos ?_).symm
    rw [deriv_blockProxObj_mcpKernel_eq hγ hlam_nn η y B hypos, mcpBlockDeriv_def, sub_self,
      mul_zero, zero_add]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have h1 : B.loFin ≤ j := Fin.le_def.mpr
      (by rw [B.loFin_val]; exact ((Block.mem_finset_iff B j).mp hj).1)
    have h2 : lam j ≤ blockAvg (fun k ↦ y k) B / γ :=
      (hlam_anti h1).trans ((le_div_iff₀ hγ).mpr (by linarith))
    exact max_eq_right (sub_nonpos.mpr h2)

/-- Concrete `p = 2` counterexample to the literal breakpoint inequality
`|B| * v_{i+1} ≤ blockAvg y B < |B| * v_i` in `\label{ex:smcp}` (`TSP_clean.tex`, line 867):
on `B = ⟨0, 1, ...⟩` (`|B| = 2`), `γ = 2`, `η = 1`, `lam = ![2, 1]` (satisfying `IsSortedWeights`),
and `y = WithLp.toLp 2 ![3, 2]` (lying in `nonnegAntitoneCone 2`, with `blockAvg y B = 5 / 2`),
the true active-region condition `v_1 ≤ |B| * blockAvg y B < v_0` (`5 ≤ 5 < 8`) holds and
`weakChi (mcpKernel 2) lam 1 y B = 2`, whereas the paper's literal inequality
`|B| * v_1 ≤ blockAvg y B` (`10 ≤ 5 / 2`) fails. -/
theorem mcp_breakpoint_errata_counterexample :
    let B : Block 2 := ⟨0, 1, by decide, by decide⟩
    let lam : Fin 2 → ℝ := ![2, 1]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
    IsSortedWeights lam ∧
      y ∈ nonnegAntitoneCone 2 ∧
      mcpBreakpoint 2 lam 1 B 1 ≤ (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B ∧
      (B.finset.card : ℝ) * blockAvg (fun j ↦ y j) B < mcpBreakpoint 2 lam 1 B 0 ∧
      ¬ ((B.finset.card : ℝ) * mcpBreakpoint 2 lam 1 B 1 ≤ blockAvg (fun j ↦ y j) B) ∧
      weakChi (mcpKernel 2) lam 1 y B = 2 := by
  dsimp only
  let B : Block 2 := ⟨0, 1, by decide, by decide⟩
  let lam : Fin 2 → ℝ := ![2, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 2]
  have hB_finset : B.finset = Finset.univ := by
    ext j; fin_cases j <;> simp [B, Block.mem_finset_iff]
  have hB_card : B.finset.card = 2 := by rw [hB_finset]; decide
  have hy_avg : blockAvg (fun j ↦ y j) B = 5 / 2 := by
    rw [blockAvg_def, hB_card, hB_finset, Fin.sum_univ_two]
    dsimp [y]; norm_num
  have hpref0 : mcpActivePrefix B 0 = {0} := by
    ext j; fin_cases j <;> simp [mcpActivePrefix_def, B, Block.mem_finset_iff]
  have hpref1 : mcpActivePrefix B 1 = Finset.univ := by
    ext j; fin_cases j <;> simp [mcpActivePrefix_def, B, Block.mem_finset_iff]
  have hv0 : mcpBreakpoint 2 lam 1 B 0 = 8 := by
    rw [mcpBreakpoint_def, hB_card, hpref0, Finset.sum_singleton]
    dsimp [B, lam]; norm_num
  have hv1 : mcpBreakpoint 2 lam 1 B 1 = 5 := by
    rw [mcpBreakpoint_def, hB_card, hpref1, Fin.sum_univ_two]
    dsimp [B, lam]; norm_num
  have hlam_anti : Antitone lam := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [lam] <;> simp at hij <;> norm_num
  have hlam_nn : ∀ i, 0 ≤ lam i := fun i ↦ by fin_cases i <;> dsimp [lam] <;> norm_num
  refine ⟨⟨hlam_anti, hlam_nn, ⟨0, 1, by dsimp [lam]; norm_num⟩⟩,
    mem_nonnegAntitoneCone_iff.mpr ⟨fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [y] <;> simp at hij <;> norm_num,
      fun i ↦ by fin_cases i <;> dsimp [y] <;> norm_num⟩,
    ?_, ?_, ?_, ?_⟩
  · rw [hv1, hB_card, hy_avg]; norm_num
  · rw [hv0, hB_card, hy_avg]; norm_num
  · rw [hv1, hB_card, hy_avg]; norm_num
  · have h0_mem : (0 : Fin 2) ∈ B.finset := by rw [hB_finset]; exact Finset.mem_univ 0
    have heq := weakChi_mcpKernel_eq_of_breakpoint_interval (by norm_num : (0 : ℝ) < 2)
      hlam_anti hlam_nn zero_lt_one (by norm_num : (1 : ℝ) < 2) y B h0_mem (by decide)
      (by change mcpBreakpoint 2 lam 1 B 1 ≤ _; rw [hv1, hB_card, hy_avg]; norm_num)
      (by rw [hv0, hB_card, hy_avg]; norm_num)
    rw [heq, hy_avg, hB_card, hpref0, Finset.sum_singleton]
    dsimp [B, lam]; norm_num

end SortedMCP

/-! ### 3. Sorted Log-Sum kernel and closed-form pooling formula -/

section SortedLogSum

/-- The sorted log-sum scalar penalty kernel `ψ(z; λ)`: `λ * logSumKernel ε z` when `λ > 0`, and
`0` otherwise (coinciding with `λ * Real.log (1 + z / ε)` for all `λ ≥ 0` and `z ≥ 0`). -/
noncomputable def sortedLogSumKernel (ε z lam : ℝ) : ℝ :=
  if 0 < lam then lam * logSumKernel ε z else 0

theorem sortedLogSumKernel_def (ε z lam : ℝ) :
    sortedLogSumKernel ε z lam = if 0 < lam then lam * logSumKernel ε z else 0 := by
  rw [sortedLogSumKernel]

/-- For `λ ≥ 0`, `sortedLogSumKernel ε z lam = lam * logSumKernel ε z`
(`= lam * Real.log (1 + z / ε)`). -/
theorem sortedLogSumKernel_eq_mul_of_nonneg (ε z : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    sortedLogSumKernel ε z lam = lam * logSumKernel ε z := by
  rw [sortedLogSumKernel_def]
  rcases hlam.eq_or_lt with rfl | hpos
  · simp
  · rw [ite_eq_left hpos]

private lemma hasDerivAt_logSumKernel_pos {ε z : ℝ} (hε : 0 < ε) (hz : 0 < z) :
    HasDerivAt (logSumKernel ε) ((z + ε)⁻¹) z := by
  have hze : 0 < z + ε := by linarith
  have heq : 1 + z / ε = (z + ε) / ε := by field_simp [hε.ne']; ring
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x / ε) (1 / ε) z :=
    ((hasDerivAt_id z).div_const ε : HasDerivAt (fun x : ℝ ↦ x / ε) (1 / ε) z).const_add 1
  have h2 : HasDerivAt (logSumKernel ε) ((1 + z / ε)⁻¹ * (1 / ε)) z :=
    (Real.hasDerivAt_log (heq ▸ div_pos hze hε).ne').comp z h1
  have hval : (1 + z / ε)⁻¹ * (1 / ε) = (z + ε)⁻¹ := by
    rw [heq, inv_div, inv_eq_one_div]; field_simp [hε.ne', hze.ne']
  rwa [hval] at h2

private lemma deriv_sortedLogSumKernel_of_nonneg {ε : ℝ} (hε : 0 < ε) {z : ℝ} (hz : 0 < z)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    deriv (fun t ↦ sortedLogSumKernel ε t lam) z = lam * (z + ε)⁻¹ := by
  have hfun : (fun t ↦ sortedLogSumKernel ε t lam) = fun t ↦ lam * logSumKernel ε t :=
    funext fun t ↦ sortedLogSumKernel_eq_mul_of_nonneg ε t hlam
  rw [hfun]
  exact ((hasDerivAt_logSumKernel_pos hε hz).const_mul lam).deriv

/-- For any `ε > 0`, `sortedLogSumKernel ε` satisfies `IsSortedPenaltyKernel`. -/
theorem isSortedPenaltyKernel_sortedLogSumKernel {ε : ℝ} (hε : 0 < ε) :
    IsSortedPenaltyKernel (sortedLogSumKernel ε) := by
  have hψ₀ := isNonconvexScalarPenalty_logSumKernel hε
  refine
    { zero_right := fun _ _ ↦ by simp [sortedLogSumKernel_def]
      continuousOn := fun lam hlam ↦ by
        simp_rw [sortedLogSumKernel_def, ite_eq_left hlam]
        exact continuousOn_const.mul hψ₀.continuousOn
      monotoneOn := fun lam hlam a ha b hb hab ↦ by
        simp only [sortedLogSumKernel_def, ite_eq_left hlam]
        exact mul_le_mul_of_nonneg_left (hψ₀.monotoneOn ha hb hab) hlam.le
      concaveOn := fun lam hlam ↦ by
        simp_rw [sortedLogSumKernel_def, ite_eq_left hlam]
        exact hψ₀.concaveOn.smul hlam.le
      map_zero := fun lam hlam ↦ by simp [sortedLogSumKernel_def, hlam, hψ₀.map_zero]
      contDiffOn_Ioi := fun lam hlam ↦ by
        simp_rw [sortedLogSumKernel_def, ite_eq_left hlam]
        exact contDiffOn_const.mul hψ₀.contDiffOn_Ioi
      exists_deriv_limit_zero := fun lam hlam ↦ ?_
      deriv_mono_lam := fun z hz l₁ hl₁ l₂ hl₂ hle ↦ ?_ }
  · refine ⟨((lam / ε : ℝ) : EReal), EReal.coe_nonneg.mpr (by positivity), ?_⟩
    have hc : ContinuousAt (fun z : ℝ ↦ lam * (z + ε)⁻¹) 0 :=
      continuousAt_const.mul
        ((continuous_id.add continuous_const).continuousAt.inv₀ (by simp [hε.ne']))
    have htend : Tendsto (fun z : ℝ ↦ lam * (z + ε)⁻¹) (𝓝[>] 0) (𝓝 (lam / ε)) := by
      simpa [div_eq_mul_inv] using hc.tendsto.mono_left nhdsWithin_le_nhds
    refine (EReal.tendsto_coe.mpr htend).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    rw [deriv_sortedLogSumKernel_of_nonneg hε hz hlam.le]
  · change deriv (fun t ↦ sortedLogSumKernel ε t l₁) z ≤
      deriv (fun t ↦ sortedLogSumKernel ε t l₂) z
    rw [deriv_sortedLogSumKernel_of_nonneg hε hz hl₁.le,
      deriv_sortedLogSumKernel_of_nonneg hε hz hl₂.le]
    exact mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr (by linarith))

/-- For `ε > 0` and `μ > 0`, `sortedLogSumKernel ε` satisfies `IsWeaklyConvexPenalty` with modulus
`μ` whenever `lam i / ε ^ 2 ≤ μ` for every `i`. -/
theorem isWeaklyConvexPenalty_sortedLogSumKernel {p : ℕ} {ε μ : ℝ} (hε : 0 < ε) (hμ : 0 < μ)
    {lam : Fin p → ℝ} (hbound : ∀ i, lam i / ε ^ 2 ≤ μ) :
    IsWeaklyConvexPenalty (sortedLogSumKernel ε) lam μ := by
  refine ⟨hμ, fun i ↦ ?_⟩
  rcases le_or_gt (lam i) 0 with hle0 | hpos
  · have hzero : ∀ z : ℝ, sortedLogSumKernel ε z (lam i) = 0 := fun z ↦ by
      rw [sortedLogSumKernel_def, ite_eq_right (not_lt.mpr hle0)]
    simp_rw [hzero, zero_add]
    have hsq : ConvexOn ℝ (Set.Ici 0) (fun z : ℝ ↦ z ^ 2) := convexOn_pow 2
    exact hsq.smul (by positivity)
  · let g : ℝ → ℝ := fun z ↦ sortedLogSumKernel ε z (lam i) + (μ / 2) * z ^ 2
    have hg_cont : ContinuousOn g (Set.Ici 0) :=
      ((isSortedPenaltyKernel_sortedLogSumKernel hε).continuousOn (lam i) hpos).add
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
    have hg_deriv : ∀ z > 0, HasDerivAt g (lam i * (z + ε)⁻¹ + μ * z) z := fun z hz ↦ by
      have h1 : HasDerivAt (fun t ↦ sortedLogSumKernel ε t (lam i)) (lam i * (z + ε)⁻¹) z := by
        have hfun : (fun t ↦ sortedLogSumKernel ε t (lam i)) = fun t ↦ lam i * logSumKernel ε t :=
          funext fun t ↦ sortedLogSumKernel_eq_mul_of_nonneg ε t hpos.le
        rw [hfun]
        exact (hasDerivAt_logSumKernel_pos hε hz).const_mul (lam i)
      have h2 : HasDerivAt (fun t : ℝ ↦ (μ / 2) * t ^ 2) (μ * z) z := by
        convert hasDerivAt_const_mul_sq (μ / 2) z using 1; ring
      exact h1.add h2
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) hg_cont
      (f' := fun z ↦ lam i * (z + ε)⁻¹ + μ * z)
      (f'' := fun z ↦ lam i * (-((z + ε) ^ 2)⁻¹) + μ) ?_ ?_ ?_
    · rw [interior_Ici]
      exact fun z hz ↦ (hg_deriv z hz).hasDerivWithinAt
    · rw [interior_Ici]
      intro z (hz : 0 < z)
      have hd_inv : HasDerivAt (fun t : ℝ ↦ (t + ε)⁻¹) (-((z + ε) ^ 2)⁻¹) z := by
        convert HasDerivAt.inv (c := fun t : ℝ ↦ t + ε)
          ((hasDerivAt_id z).add_const ε) (by linarith) using 1
        field_simp [(show z + ε ≠ 0 by linarith)]
      have hd_all : HasDerivAt (fun t : ℝ ↦ lam i * (t + ε)⁻¹ + μ * t)
          (lam i * (-((z + ε) ^ 2)⁻¹) + μ) z := by
        have hm : HasDerivAt (fun t : ℝ ↦ μ * t) (μ * 1) z := (hasDerivAt_id z).const_mul μ
        convert (hd_inv.const_mul (lam i)).add hm using 1; ring
      exact hd_all.hasDerivWithinAt
    · rw [interior_Ici]
      intro z (hz : 0 < z)
      have hsq_gt : ε ^ 2 < (z + ε) ^ 2 := by nlinarith
      have hdiv_le : lam i / (z + ε) ^ 2 ≤ lam i / ε ^ 2 :=
        (div_le_div_iff_of_pos_left hpos (pow_pos (by linarith) 2) (pow_pos hε 2)).mpr hsq_gt.le
      have h1 : lam i * (-((z + ε) ^ 2)⁻¹) + μ = μ - lam i / (z + ε) ^ 2 := by ring
      linarith [hbound i]

/-- Antitone weight specialization: when `Antitone lam` and `0 < lam ⟨0, hp⟩`,
`sortedLogSumKernel ε` is `(lam ⟨0, hp⟩ / ε ^ 2)`-weakly convex. -/
theorem isWeaklyConvexPenalty_sortedLogSumKernel_antitone {p : ℕ} (hp : 0 < p) {ε : ℝ}
    (hε : 0 < ε) {lam : Fin p → ℝ} (hlam_anti : Antitone lam) (hlam0 : 0 < lam ⟨0, hp⟩) :
    IsWeaklyConvexPenalty (sortedLogSumKernel ε) lam (lam ⟨0, hp⟩ / ε ^ 2) :=
  isWeaklyConvexPenalty_sortedLogSumKernel hε (div_pos hlam0 (pow_pos hε 2)) fun i ↦
    div_le_div_of_nonneg_right (hlam_anti (Fin.le_def.mpr (Nat.zero_le i.val))) (sq_nonneg ε)

private lemma lam_le_mu_mul_eps_sq_of_weaklyConvex {p : ℕ} {ε μ : ℝ} (hε : 0 < ε)
    {lam : Fin p → ℝ} (hlam : ∀ i, 0 ≤ lam i)
    (hwc : IsWeaklyConvexPenalty (sortedLogSumKernel ε) lam μ) (i : Fin p) :
    lam i ≤ μ * ε ^ 2 := by
  let g : ℝ → ℝ := fun z ↦ sortedLogSumKernel ε z (lam i) + (μ / 2) * z ^ 2
  have hg_conv : ConvexOn ℝ (Set.Ioi 0) g :=
    (hwc.convexOn i).subset Ioi_subset_Ici_self (convex_Ioi 0)
  have hg_deriv : ∀ z > 0, HasDerivAt g (lam i * (z + ε)⁻¹ + μ * z) z := fun z hz ↦ by
    have h1 : HasDerivAt (fun t ↦ sortedLogSumKernel ε t (lam i)) (lam i * (z + ε)⁻¹) z := by
      have hfun : (fun t ↦ sortedLogSumKernel ε t (lam i)) = fun t ↦ lam i * logSumKernel ε t :=
        funext fun t ↦ sortedLogSumKernel_eq_mul_of_nonneg ε t (hlam i)
      rw [hfun]
      exact (hasDerivAt_logSumKernel_pos hε hz).const_mul (lam i)
    have h2 : HasDerivAt (fun t : ℝ ↦ (μ / 2) * t ^ 2) (μ * z) z := by
      convert hasDerivAt_const_mul_sq (μ / 2) z using 1; ring
    exact h1.add h2
  have hmono_d : MonotoneOn (deriv g) (Set.Ioi 0) :=
    hg_conv.monotoneOn_deriv fun z hz ↦ (hg_deriv z hz).differentiableAt
  have hsec_pos : ∀ z > 0, lam i ≤ μ * (z + ε) * (2 * z + ε) := by
    intro z hz
    have h2z : 0 < 2 * z := by linarith
    have hle := hmono_d hz h2z (by linarith)
    rw [(hg_deriv z hz).deriv, (hg_deriv (2 * z) h2z).deriv] at hle
    have hze1 : 0 < z + ε := by linarith
    have hze2 : 0 < 2 * z + ε := by linarith
    have hdiff : 0 ≤ μ * z - lam i * ((z + ε)⁻¹ - (2 * z + ε)⁻¹) := by linarith
    have hinv_diff : (z + ε)⁻¹ - (2 * z + ε)⁻¹ = z / ((z + ε) * (2 * z + ε)) := by
      field_simp [hze1.ne', hze2.ne']; ring
    rw [hinv_diff] at hdiff
    have hmul := mul_nonneg hdiff ((mul_pos hze1 hze2).le)
    have hsimp : (μ * z - lam i * (z / ((z + ε) * (2 * z + ε)))) * ((z + ε) * (2 * z + ε)) =
        z * (μ * (z + ε) * (2 * z + ε) - lam i) := by
      field_simp [hze1.ne', hze2.ne']
    rw [hsimp] at hmul
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul hz)
  have htend : Tendsto (fun z : ℝ ↦ μ * (z + ε) * (2 * z + ε)) (𝓝[>] 0) (𝓝 (μ * ε ^ 2)) := by
    have hc : ContinuousAt (fun z : ℝ ↦ μ * (z + ε) * (2 * z + ε)) 0 :=
      ((continuous_const.mul (continuous_id.add continuous_const)).mul
        ((continuous_const.mul continuous_id).add continuous_const)).continuousAt
    simpa [sq, mul_assoc] using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by filter_upwards [self_mem_nhdsWithin] with z hz; exact hsec_pos z hz)

/-- Exact closed-form formula for the block-pooling operator
`weakChi (sortedLogSumKernel ε) lam η y B` in the weakly convex regime (`0 < η < 1 / μ`). -/
theorem weakChi_sortedLogSumKernel {p : ℕ} {ε μ η : ℝ} {lam : Fin p → ℝ}
    (hε : 0 < ε) (hlam : ∀ i, 0 ≤ lam i)
    (hwc : IsWeaklyConvexPenalty (sortedLogSumKernel ε) lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ)
    (y : EuclideanSpace ℝ (Fin p)) (B : Block p) :
    weakChi (sortedLogSumKernel ε) lam η y B =
      if blockAvg (fun i ↦ y i) B ≤ η * blockAvg lam B / ε then 0
      else (blockAvg (fun i ↦ y i) B - ε) / 2 +
        Real.sqrt (((blockAvg (fun i ↦ y i) B + ε) / 2) ^ 2 - η * blockAvg lam B) := by
  let ybar := blockAvg (fun i ↦ y i) B
  let lbar := blockAvg lam B
  have hcard_pos : (0 : ℝ) < B.finset.card := Nat.cast_pos.mpr B.card_pos
  have hlbar_nn : 0 ≤ lbar := blockAvg_nonneg B fun i _ ↦ hlam i
  have hlbar_le : lbar ≤ μ * ε ^ 2 := by
    dsimp only [lbar]
    rw [blockAvg_def, div_le_iff₀ hcard_pos]
    calc ∑ i ∈ B.finset, lam i ≤ ∑ _i ∈ B.finset, μ * ε ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ lam_le_mu_mul_eps_sq_of_weaklyConvex hε hlam hwc i
      _ = (μ * ε ^ 2) * B.finset.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hηlbar_lt : η * lbar < ε ^ 2 := by
    have hημ' : η * μ < 1 := (lt_div_iff₀ hwc.pos).mp hημ
    nlinarith [pow_pos hε 2, mul_le_mul_of_nonneg_left hlbar_le hη0.le]
  have hderiv_eq : ∀ z > 0, deriv (blockProxObj (sortedLogSumKernel ε) lam η y B) z =
      ((B.finset.card : ℝ) / (η * (z + ε))) * ((z - ybar) * (z + ε) + η * lbar) := by
    intro z hz
    have hze : 0 < z + ε := by linarith
    rw [deriv_blockProxObj_eq (isSortedPenaltyKernel_sortedLogSumKernel hε) hlam η y B hz]
    have hsum : ∑ i ∈ B.finset, deriv (fun t ↦ sortedLogSumKernel ε t (lam i)) z =
        (B.finset.card : ℝ) * lbar * (z + ε)⁻¹ := by
      have hpt : ∑ i ∈ B.finset, deriv (fun t ↦ sortedLogSumKernel ε t (lam i)) z =
          (∑ i ∈ B.finset, lam i) * (z + ε)⁻¹ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ deriv_sortedLogSumKernel_of_nonneg hε hz (hlam i)
      rw [hpt, sum_eq_card_mul_blockAvg lam B]
    rw [hsum]
    dsimp only [ybar, lbar]
    field_simp [hη0.ne', hze.ne']
  split_ifs with hle
  · rw [weakChi_eq_zero_iff (isSortedPenaltyKernel_sortedLogSumKernel hε) hlam hwc hη0 hημ y B]
    intro z hz
    rw [hderiv_eq z hz]
    have hybar_le_eps : ybar ≤ ε := by
      have h1 : η * lbar / ε < ε := (div_lt_iff₀ hε).mpr (by nlinarith)
      exact hle.trans h1.le
    have hconst_nn : 0 ≤ η * lbar - ε * ybar := by
      have hm := (le_div_iff₀ hε).mp hle
      linarith
    have hquad_pos : 0 < (z - ybar) * (z + ε) + η * lbar := by
      have hid : (z - ybar) * (z + ε) + η * lbar =
          z ^ 2 + (ε - ybar) * z + (η * lbar - ε * ybar) := by ring
      rw [hid]; nlinarith
    exact mul_nonneg (div_nonneg hcard_pos.le (mul_pos hη0 (by linarith)).le) hquad_pos.le
  · push Not at hle
    have hηl_lt_ey : η * lbar < ybar * ε := (div_lt_iff₀ hε).mp hle
    have hdisc_gt : ((ybar - ε) / 2) ^ 2 < ((ybar + ε) / 2) ^ 2 - η * lbar := by nlinarith
    have hdisc_nn : 0 ≤ ((ybar + ε) / 2) ^ 2 - η * lbar :=
      le_trans (sq_nonneg _) hdisc_gt.le
    let s := Real.sqrt (((ybar + ε) / 2) ^ 2 - η * lbar)
    let zstar := (ybar - ε) / 2 + s
    have hs_sq : s ^ 2 = ((ybar + ε) / 2) ^ 2 - η * lbar := Real.sq_sqrt hdisc_nn
    have hs_gt : |(ybar - ε) / 2| < s := by
      have h1 : |(ybar - ε) / 2| ^ 2 < s ^ 2 := by rw [sq_abs, hs_sq]; exact hdisc_gt
      by_contra hnot; push Not at hnot
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnot 2
      linarith
    have hzstar_pos : 0 < zstar := by
      have hneg : -(s) < (ybar - ε) / 2 := (abs_lt.mp hs_gt).1
      dsimp only [zstar]; linarith
    refine (eq_weakChi_of_deriv_eq_zero (isSortedPenaltyKernel_sortedLogSumKernel hε) hlam
      hwc hη0 hημ hzstar_pos ?_).symm
    rw [hderiv_eq zstar hzstar_pos]
    have hquad0 : (zstar - ybar) * (zstar + ε) + η * lbar = 0 := by
      have h1 : zstar - ybar = s - (ybar + ε) / 2 := by dsimp only [zstar]; ring
      have h2 : zstar + ε = s + (ybar + ε) / 2 := by dsimp only [zstar]; ring
      rw [h1, h2]
      linear_combination hs_sq
    rw [hquad0, mul_zero]

/-- 1D `proxMapReal` closed-form formula for the block-averaged log-sum penalty when
`0 ≤ blockAvg (fun i ↦ y i) B`. -/
theorem proxMapReal_sortedLogSumKernel_blockAvg {p : ℕ} {ε μ η : ℝ} {lam : Fin p → ℝ}
    (hε : 0 < ε) (hlam : ∀ i, 0 ≤ lam i)
    (hwc : IsWeaklyConvexPenalty (sortedLogSumKernel ε) lam μ)
    (hη0 : 0 < η) (hημ : η < 1 / μ)
    {y : EuclideanSpace ℝ (Fin p)} {B : Block p}
    (hybar : 0 ≤ blockAvg (fun i ↦ y i) B) :
    proxMapReal
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ blockAvg lam B * logSumKernel ε |x 0|)
        η (WithLp.toLp 2 (fun _ ↦ blockAvg (fun i ↦ y i) B)) =
      {WithLp.toLp 2 (fun _ ↦
        if blockAvg (fun i ↦ y i) B ≤ η * blockAvg lam B / ε then 0
        else (blockAvg (fun i ↦ y i) B - ε) / 2 +
          Real.sqrt (((blockAvg (fun i ↦ y i) B + ε) / 2) ^ 2 - η * blockAvg lam B))} := by
  rw [proxMapReal_separable_blockAvg_eq_singleton
      (isSortedPenaltyKernel_sortedLogSumKernel hε) hlam hwc hη0 hημ
      (fun i _ z _ ↦ sortedLogSumKernel_eq_mul_of_nonneg ε z (hlam i)) hybar,
    weakChi_sortedLogSumKernel hε hlam hwc hη0 hημ y B]

end SortedLogSum

end Papers.arxiv_2506_15315
