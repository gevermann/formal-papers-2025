module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Felzenszwalb, Heon Lee, "Projected
   Subgradient Ascent for Convex Maximization", arXiv:2511.00741,
   https://arxiv.org/abs/2511.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_00741.SubgradientAscent

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Accumulation Set Connectedness, Stationarity, and Counterexamples

Formalization under standard Lean axioms of the accumulation-set and stationarity theorems
for projected subgradient ascent over compact convex subsets of real Hilbert spaces, together with
the infinite-dimensional counterexample to bounded-domain objective convergence and non-vacuity
witnesses:

1. **Infinite-dimensional unboundedness counterexample**: `lpTwoDivergentObj` on the closed unit
   ball of $\ell^2(\mathbb{N}, \mathbb{R})$ with $f(x_k) \to +\infty$ under unit step sizes.
2. **Connectedness of the accumulation set**: nonemptiness and compactness of the $\omega$-limit set
   on compact $S$, asymptotic vanishing $\|x_{k+1} - x_k\| \to 0$ when
   $\limsup_{k \to \infty} \eta_k < \infty$, Ašić–Adamović's discrete continuum theorem, and
   connectedness of `TauCeti.omegaLimitSet x`.
3. **First-order stationarity of accumulation points**: `IsFirstOrderStationaryPt`, its normal
   cone equivalence $\exists g \in \partial f(x),\; g \in N_S(x)$, local boundedness and Rockafellar
   maximal monotonicity of `Optimization.hilbertSubdiff`, and first-order stationarity of every
   accumulation point when $0 < \liminf_{k \to \infty} \eta_k$ and
   $\limsup_{k \to \infty} \eta_k < \infty$.
4. **Intended-domain non-vacuity witnesses**: nonsmooth planar $\ell_1$-maximization on
   $[-1, 1]^2 \subseteq \mathbb{R}^2$, linear weak convergence on the closed unit ball of
   $\ell^2(\mathbb{N}, \mathbb{R})$, and Hilbert-cube maximization on
   $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2511_00741.lpTwoDivergentObj`,
  `Papers.arxiv_2511_00741.continuous_lpTwoDivergentObj`,
  `Papers.arxiv_2511_00741.convexOn_lpTwoDivergentObj`,
  `Papers.arxiv_2511_00741.exists_lpTwo_closedBall_pga_tendsto_atTop`
- `Papers.arxiv_2511_00741.omegaLimitSet_subset_of_isPGASeq`,
  `Papers.arxiv_2511_00741.isCompact_omegaLimitSet_of_isPGASeq`,
  `Papers.arxiv_2511_00741.nonempty_omegaLimitSet_of_isPGASeq`,
  `Papers.arxiv_2511_00741.limsup_coe_lt_top_iff_eventually_le`,
  `Papers.arxiv_2511_00741.zero_lt_liminf_coe_iff_eventually_ge`,
  `Papers.arxiv_2511_00741.norm_succ_sub_sq_le_mul_eval_sub_of_isPGASeq`,
  `Papers.arxiv_2511_00741.tendsto_norm_succ_sub_of_isPGASeq`,
  `Papers.arxiv_2511_00741.isConnected_omegaLimitSet_of_tendsto_dist_zero`,
  `Papers.arxiv_2511_00741.isConnected_omegaLimitSet_of_isPGASeq`
- `Papers.arxiv_2511_00741.IsFirstOrderStationaryPt`,
  `Papers.arxiv_2511_00741.isFirstOrderStationaryPt_iff_exists_mem_convexNormalCone`,
  `Papers.arxiv_2511_00741.isFirstOrderStationaryPt_of_isLocalMaxOn`,
  `Papers.arxiv_2511_00741.tendsto_inv_smul_succ_sub_of_isPGASeq`,
  `Papers.arxiv_2511_00741.exists_ball_hilbertSubdiff_norm_le`,
  `Papers.arxiv_2511_00741.isBounded_biUnion_hilbertSubdiff_of_isCompact`,
  `Papers.arxiv_2511_00741.isMaximalMonotone_hilbertSubdiff`,
  `Papers.arxiv_2511_00741.isFirstOrderStationaryPt_of_mem_omegaLimitSet`,
  `Papers.arxiv_2511_00741.isFirstOrderStationaryPt_of_eventually_bounds`
- `Papers.arxiv_2511_00741.exists_planarUnitSquare_nonsmooth_pga_stationary`,
  `Papers.arxiv_2511_00741.exists_lpTwo_closedBall_linear_pga_weak_converges`,
  `Papers.arxiv_2511_00741.hilbertCube`,
  `Papers.arxiv_2511_00741.isCompact_hilbertCube`,
  `Papers.arxiv_2511_00741.exists_lpTwo_hilbertCube_nonsmooth_pga_stationary`

## Source correspondence

Anchored to `projection.tex` (`\label{sec:PGA}`, lines 592–712):
- `\label{cor:bounded domain convex value converges}` (Corollary 3.10, lines 592–599):
  `exists_lpTwo_closedBall_pga_tendsto_atTop`.
- `\label{rem:accumulation}` (Observation 3.11, lines 601–603):
  `omegaLimitSet_subset_of_isPGASeq`, `isCompact_omegaLimitSet_of_isPGASeq`,
  `nonempty_omegaLimitSet_of_isPGASeq`.
- `\label{thm:pga-accumulation-connected}` (Theorem 3.12, lines 605–642):
  `limsup_coe_lt_top_iff_eventually_le`, `norm_succ_sub_sq_le_mul_eval_sub_of_isPGASeq`,
  `tendsto_norm_succ_sub_of_isPGASeq`, `isConnected_omegaLimitSet_of_tendsto_dist_zero`,
  `isConnected_omegaLimitSet_of_isPGASeq`.
- Definition 3.13 & `\label{thm:pga-first-order-stationarity}` (Theorem 3.14, lines 644–711):
  `IsFirstOrderStationaryPt`, `isFirstOrderStationaryPt_iff_exists_mem_convexNormalCone`,
  `isFirstOrderStationaryPt_of_isLocalMaxOn`, `zero_lt_liminf_coe_iff_eventually_ge`,
  `tendsto_inv_smul_succ_sub_of_isPGASeq`, `exists_ball_hilbertSubdiff_norm_le`,
  `isBounded_biUnion_hilbertSubdiff_of_isCompact`, `isMaximalMonotone_hilbertSubdiff`,
  `isFirstOrderStationaryPt_of_mem_omegaLimitSet`,
  `isFirstOrderStationaryPt_of_eventually_bounds`.

## Formalization Notes

In `arXiv:2511.00741` (`projection.tex`, Corollary 3.10, lines 592–599), the statement asserts
that if $S \subseteq \mathcal{H}$ is bounded then $\{f(x_k)\}_{k \in \mathbb{N}}$ converges,
arguing in the proof that boundedness of $S$ implies boundedness of $\{f(x_k)\}$. In
infinite-dimensional Hilbert spaces, a continuous convex function $f : \mathcal{H} \to \mathbb{R}$
need not be bounded above on closed bounded convex sets: Theorem
`exists_lpTwo_closedBall_pga_tendsto_atTop` constructs a continuous convex function
$f : \ell^2(\mathbb{N}, \mathbb{R}) \to \mathbb{R}$ and a projected subgradient ascent trajectory
on the closed unit ball $S = \overline{B}(0, 1)$ with constant step size $\eta_k = 1$ satisfying
$f(x_k) \to +\infty$. Convergence of $\{f(x_k)\}$ holds whenever $f(S)$ is bounded above
(`exists_tendsto_eval_of_isPGASeq_bddAbove`), in particular when $S$ is norm-compact and $f$ is
continuous on $S$ (`exists_tendsto_eval_of_isPGASeq_isCompact`) or when $\mathcal{H}$ is
finite-dimensional (`exists_tendsto_eval_of_isPGASeq_isBounded_finiteDimensional`). Because
Theorems 3.12 and 3.14 explicitly assume that $S$ is compact and $f$ is continuous, both main
theorems hold unconditionally as stated.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2511_00741

/-! ### Infinite-Dimensional Counterexample on the Closed Unit Ball of $\ell^2$ -/

section LpTwoCounterexample

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2

private noncomputable def lpBasis (n : ℕ) : LpTwo :=
  lp.single 2 n (1 : ℝ)

private lemma lpBasis_norm (n : ℕ) : ‖lpBasis n‖ = 1 := by
  simp [lpBasis]

private lemma inner_lpBasis_left (n : ℕ) (u : LpTwo) : ⟪lpBasis n, u⟫_ℝ = u n := by
  dsimp [lpBasis]
  rw [lp.inner_single_left]
  simp

private lemma abs_coord_le_norm (u : LpTwo) (n : ℕ) : |u n| ≤ ‖u‖ := by
  rw [← inner_lpBasis_left n u]
  calc |⟪lpBasis n, u⟫_ℝ| ≤ ‖lpBasis n‖ * ‖u‖ := abs_real_inner_le_norm _ _
    _ = ‖u‖ := by rw [lpBasis_norm, one_mul]

private lemma tendsto_coord_zero (u : LpTwo) : Tendsto (fun n : ℕ ↦ u n) atTop (𝓝 0) := by
  have hsum : Summable (fun n : ℕ ↦ ‖u n‖ ^ (2 : ℝ)) :=
    (lp.memℓp u).summable (by norm_num)
  have hsum_sq : Summable (fun n : ℕ ↦ (u n) ^ 2) := by
    refine hsum.congr fun n ↦ ?_
    rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  have hzero_sq := hsum_sq.tendsto_atTop_zero
  have hcont := (Real.continuous_sqrt.tendsto 0).comp hzero_sq
  rw [Real.sqrt_zero] at hcont
  have habs : Tendsto (fun n : ℕ ↦ |u n|) atTop (𝓝 0) :=
    hcont.congr fun n ↦ Real.sqrt_sq_eq_abs (u n)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs)

private def divScale (k : ℕ) : ℝ := 100 * (100 : ℝ) ^ k

private lemma divScale_pos (k : ℕ) : 0 < divScale k := by
  unfold divScale
  positivity

private noncomputable def divSlope (k : ℕ) : LpTwo :=
  divScale k • (lpBasis k + (3 : ℝ) • lpBasis (k + 1))

private lemma inner_divSlope (k : ℕ) (u : LpTwo) :
    ⟪divSlope k, u⟫_ℝ = divScale k * (u k + 3 * u (k + 1)) := by
  dsimp [divSlope]
  rw [real_inner_smul_left, inner_add_left, real_inner_smul_left,
    inner_lpBasis_left, inner_lpBasis_left]

private lemma norm_divSlope_le (k : ℕ) : ‖divSlope k‖ ≤ 4 * divScale k := by
  dsimp [divSlope]
  rw [norm_smul, Real.norm_of_nonneg (divScale_pos k).le]
  have htri : ‖lpBasis k + (3 : ℝ) • lpBasis (k + 1)‖ ≤ 4 := by
    calc ‖lpBasis k + (3 : ℝ) • lpBasis (k + 1)‖
        ≤ ‖lpBasis k‖ + ‖(3 : ℝ) • lpBasis (k + 1)‖ := norm_add_le _ _
      _ = 1 + 3 * 1 := by rw [lpBasis_norm, norm_smul, Real.norm_of_nonneg (by norm_num),
          lpBasis_norm]
      _ = 4 := by norm_num
  nlinarith [divScale_pos k]

private noncomputable def divPiece (k : ℕ) (u : LpTwo) : ℝ :=
  max 0 (⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k)

private lemma divPiece_nonneg (k : ℕ) (u : LpTwo) : 0 ≤ divPiece k u :=
  le_max_left 0 _

private lemma exists_ball_divPiece_zero (u₀ : LpTwo) :
    ∃ N : ℕ, ∀ u ∈ Metric.ball u₀ (1 / 16), ∀ k ≥ N,
      ⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k < 0 := by
  have hev := (Metric.tendsto_nhds.mp (tendsto_coord_zero u₀)) (1 / 16) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun u hu k hk ↦ ?_⟩
  have hnorm_diff : ‖u - u₀‖ < 1 / 16 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hu₀_k : |u₀ k| < 1 / 16 := by simpa [Real.dist_eq] using hN k hk
  have hu₀_k1 : |u₀ (k + 1)| < 1 / 16 := by
    simpa [Real.dist_eq] using hN (k + 1) (Nat.le_succ_of_le hk)
  have huk : |u k| < 1 / 8 := by
    have hdiff : |u k - u₀ k| ≤ ‖u - u₀‖ := abs_coord_le_norm (u - u₀) k
    linarith [abs_sub_abs_le_abs_sub (u k) (u₀ k)]
  have huk1 : |u (k + 1)| < 1 / 8 := by
    have hdiff : |u (k + 1) - u₀ (k + 1)| ≤ ‖u - u₀‖ := abs_coord_le_norm (u - u₀) (k + 1)
    linarith [abs_sub_abs_le_abs_sub (u (k + 1)) (u₀ (k + 1))]
  rw [inner_divSlope]
  have hlin : u k + 3 * u (k + 1) - 1 / 2 < 0 := by
    linarith [le_abs_self (u k), le_abs_self (u (k + 1))]
  have hprod : divScale k * (u k + 3 * u (k + 1) - 1 / 2) < 0 :=
    mul_neg_of_pos_of_neg (divScale_pos k) hlin
  linarith

private lemma tsum_eq_sum_range_of_cutoff {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [T2Space E] {f : ℕ → E} {N : ℕ} (h : ∀ k ≥ N, f k = 0) :
    ∑' k : ℕ, f k = ∑ k ∈ Finset.range N, f k := by
  have has_s : HasSum f (∑ k ∈ Finset.range N, f k) := by
    refine hasSum_sum_of_ne_finset_zero (s := Finset.range N) fun k hk ↦ ?_
    exact h k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk))
  exact has_s.tsum_eq

/-- Continuous convex objective on `lp (fun _ : ℕ ↦ ℝ) 2` that is unbounded above on the closed
unit ball and drives unit-step projected subgradient ascent to `+∞`. -/
noncomputable def lpTwoDivergentObj (u : lp (fun _ : ℕ ↦ ℝ) 2) : ℝ :=
  ∑' k : ℕ, max 0 (⟪(100 * (100 : ℝ) ^ k) •
    (lp.single 2 k (1 : ℝ) + (3 : ℝ) • lp.single 2 (k + 1) (1 : ℝ)), u⟫_ℝ -
    (1 / 2) * (100 * (100 : ℝ) ^ k))

private lemma lpTwoDivergentObj_eq_tsum_divPiece (u : LpTwo) :
    lpTwoDivergentObj u = ∑' k : ℕ, divPiece k u := rfl

private lemma lpTwoDivergentObj_eq_sum_of_cutoff {u : LpTwo} {N : ℕ}
    (hcut : ∀ k ≥ N, ⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k < 0) :
    lpTwoDivergentObj u = ∑ k ∈ Finset.range N, divPiece k u := by
  rw [lpTwoDivergentObj_eq_tsum_divPiece]
  exact tsum_eq_sum_range_of_cutoff fun k hk ↦ max_eq_left (hcut k hk).le

/-- `lpTwoDivergentObj` is globally continuous on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem continuous_lpTwoDivergentObj : Continuous lpTwoDivergentObj := by
  rw [continuous_iff_continuousAt]
  intro u₀
  obtain ⟨N, hN⟩ := exists_ball_divPiece_zero u₀
  have hcont_sum : Continuous (fun u : LpTwo ↦ ∑ k ∈ Finset.range N, divPiece k u) :=
    continuous_finsetSum _ fun k _ ↦
      continuous_const.max ((continuous_const.inner continuous_id).sub continuous_const)
  have heq : (fun u : LpTwo ↦ ∑ k ∈ Finset.range N, divPiece k u) =ᶠ[𝓝 u₀] lpTwoDivergentObj := by
    filter_upwards [Metric.ball_mem_nhds u₀ (by positivity : (0 : ℝ) < 1 / 16)] with u hu
    exact (lpTwoDivergentObj_eq_sum_of_cutoff (hN u hu)).symm
  exact hcont_sum.continuousAt.congr heq

/-- `lpTwoDivergentObj` is globally convex on `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convexOn_lpTwoDivergentObj : ConvexOn ℝ Set.univ lpTwoDivergentObj := by
  have hpiece_conv : ∀ k : ℕ, ConvexOn ℝ Set.univ (divPiece k) := fun k ↦ by
    refine (convexOn_const 0 convex_univ).sup ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [inner_add_right, real_inner_smul_right, smul_eq_mul]
    linarith [show (a + b) * ((1 / 2) * divScale k) = (1 / 2) * divScale k by rw [hab, one_mul]]
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_ball_divPiece_zero u₁
  obtain ⟨N₂, hN₂⟩ := exists_ball_divPiece_zero u₂
  obtain ⟨N₃, hN₃⟩ := exists_ball_divPiece_zero (a • u₁ + b • u₂)
  let N : ℕ := max N₁ (max N₂ N₃)
  have hu₁ : u₁ ∈ Metric.ball u₁ (1 / 16) := Metric.mem_ball_self (by positivity)
  have hu₂ : u₂ ∈ Metric.ball u₂ (1 / 16) := Metric.mem_ball_self (by positivity)
  have hu₃ : a • u₁ + b • u₂ ∈ Metric.ball (a • u₁ + b • u₂) (1 / 16) :=
    Metric.mem_ball_self (by positivity)
  rw [lpTwoDivergentObj_eq_sum_of_cutoff fun k hk ↦
      hN₃ _ hu₃ k ((le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hk)),
    lpTwoDivergentObj_eq_sum_of_cutoff fun k hk ↦
      hN₁ _ hu₁ k ((le_max_left N₁ _).trans hk),
    lpTwoDivergentObj_eq_sum_of_cutoff fun k hk ↦
      hN₂ _ hu₂ k ((le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hk)),
    smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simpa [smul_eq_mul] using (hpiece_conv k).2 (Set.mem_univ u₁) (Set.mem_univ u₂) ha hb hab

private noncomputable def divSubgradPiece (k : ℕ) (u : LpTwo) : LpTwo :=
  if 0 < ⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k then divSlope k else 0

private lemma divSubgradPiece_mem (k : ℕ) (u : LpTwo) :
    divSubgradPiece k u ∈ Optimization.hilbertSubdiff (divPiece k) u := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  dsimp only [divSubgradPiece, divPiece]
  split_ifs with hpos
  · rw [max_eq_right hpos.le, inner_sub_right]
    have hle : ⟪divSlope k, y⟫_ℝ - (1 / 2) * divScale k ≤
        max 0 (⟪divSlope k, y⟫_ℝ - (1 / 2) * divScale k) := le_max_right 0 _
    linarith
  · rw [max_eq_left (not_lt.mp hpos), inner_zero_left, add_zero]
    exact le_max_left 0 _

private noncomputable def divSubgrad (u : LpTwo) : LpTwo :=
  ∑' k : ℕ, divSubgradPiece k u

private lemma divSubgrad_eq_sum_of_cutoff {u : LpTwo} {N : ℕ}
    (hcut : ∀ k ≥ N, ⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k < 0) :
    divSubgrad u = ∑ k ∈ Finset.range N, divSubgradPiece k u := by
  unfold divSubgrad
  refine tsum_eq_sum_range_of_cutoff fun k hk ↦ ?_
  dsimp only [divSubgradPiece]
  exact ite_eq_right_iff.mpr fun hpos ↦ False.elim ((lt_irrefl (0 : ℝ)) (hpos.trans (hcut k hk)))

private lemma divSubgrad_mem_hilbertSubdiff (u : LpTwo) :
    divSubgrad u ∈ Optimization.hilbertSubdiff lpTwoDivergentObj u := by
  rw [Optimization.mem_hilbertSubdiff_iff]
  intro y
  obtain ⟨N₁, hN₁⟩ := exists_ball_divPiece_zero u
  obtain ⟨N₂, hN₂⟩ := exists_ball_divPiece_zero y
  let N : ℕ := max N₁ N₂
  have hu : u ∈ Metric.ball u (1 / 16) := Metric.mem_ball_self (by positivity)
  have hy : y ∈ Metric.ball y (1 / 16) := Metric.mem_ball_self (by positivity)
  have hcut_u : ∀ k ≥ N, ⟪divSlope k, u⟫_ℝ - (1 / 2) * divScale k < 0 :=
    fun k hk ↦ hN₁ u hu k ((le_max_left N₁ N₂).trans hk)
  have hcut_y : ∀ k ≥ N, ⟪divSlope k, y⟫_ℝ - (1 / 2) * divScale k < 0 :=
    fun k hk ↦ hN₂ y hy k ((le_max_right N₁ N₂).trans hk)
  rw [lpTwoDivergentObj_eq_sum_of_cutoff hcut_u, lpTwoDivergentObj_eq_sum_of_cutoff hcut_y,
    divSubgrad_eq_sum_of_cutoff hcut_u, sum_inner, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦
    Optimization.mem_hilbertSubdiff_iff.mp (divSubgradPiece_mem k u) y

private lemma nearestPointProj_closedBall_zero_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {y : E} (hy : 1 ≤ ‖y‖) :
    Metric.nearestPointProj (Metric.closedBall (0 : E) 1) y = ‖y‖⁻¹ • y := by
  have hy_pos : 0 < ‖y‖ := zero_lt_one.trans_le hy
  have hmem : ‖y‖⁻¹ • y ∈ Metric.closedBall (0 : E) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
      hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  symm
  rw [eq_nearestPointProj_iff_sub_mem_convexNormalCone ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall (convex_closedBall 0 1) y hmem,
    VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨hmem, fun z hz ↦ ?_⟩
  have hz_norm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hrew : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
  have h1_nonneg : 0 ≤ 1 - ‖y‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hy)
  rw [hrew, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hinv_sq : ‖y‖⁻¹ * ‖y‖ ^ 2 = ‖y‖ := by
    rw [sq, ← mul_assoc, inv_mul_cancel₀ hy_pos.ne', one_mul]
  rw [hinv_sq]
  have hcs : ⟪y, z⟫_ℝ ≤ ‖y‖ := by
    calc ⟪y, z⟫_ℝ ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
      _ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hz_norm hy_pos.le
      _ = ‖y‖ := mul_one _
  exact mul_nonpos_of_nonneg_of_nonpos h1_nonneg (sub_nonpos.mpr hcs)

private lemma sum_four_mul_divScale_le (k : ℕ) :
    1 + ∑ j ∈ Finset.range k, 4 * divScale j ≤ (1 / 10) * divScale k := by
  induction k with
  | zero =>
    unfold divScale
    norm_num
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsucc : divScale (k + 1) = 100 * divScale k := by
      unfold divScale
      ring
    rw [hsucc]
    linarith [divScale_pos k]

/-- Explicit infinite-dimensional counterexample on the closed unit ball
`S = Metric.closedBall 0 1` of `lp (fun _ : ℕ ↦ ℝ) 2`: `lpTwoDivergentObj` is continuous and
convex, `S` is nonempty, closed, convex, and bounded, and there exists a unit-step projected
subgradient ascent trajectory `(x, g)` on `S` along which `lpTwoDivergentObj (x k) → +∞` (so
`lpTwoDivergentObj (x k)` does not converge in `ℝ`). -/
theorem exists_lpTwo_closedBall_pga_tendsto_atTop :
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
    S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ IsBounded S ∧
      Continuous lpTwoDivergentObj ∧ ConvexOn ℝ Set.univ lpTwoDivergentObj ∧
      ∃ x g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        IsPGASeq S lpTwoDivergentObj (fun _ ↦ 1) x g ∧
        Tendsto (fun k ↦ lpTwoDivergentObj (x k)) atTop atTop ∧
        ¬ ∃ l : ℝ, Tendsto (fun k ↦ lpTwoDivergentObj (x k)) atTop (𝓝 l) := by
  dsimp only
  set S : Set LpTwo := Metric.closedBall 0 1
  have hx₀_mem : lpBasis 0 ∈ S := by
    simp [S, Metric.mem_closedBall, dist_zero_right, lpBasis_norm]
  let x : ℕ → LpTwo := Nat.rec (lpBasis 0) fun _ xk ↦
    Metric.nearestPointProj S (xk + (1 : ℝ) • divSubgrad xk)
  let g : ℕ → LpTwo := fun k ↦ divSubgrad (x k)
  have hpga : IsPGASeq S lpTwoDivergentObj (fun _ ↦ 1) x g :=
    ⟨hx₀_mem, fun _ ↦ zero_le_one, fun k ↦ divSubgrad_mem_hilbertSubdiff (x k), fun _ ↦ rfl⟩
  have hinv : ∀ k : ℕ, (3 / 4 : ℝ) ≤ (x k) k ∧ ∀ m > k, (x k) m = 0 := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, fun m hm ↦ ?_⟩
      · have h0 : (lpBasis 0) 0 = 1 := by simp [lpBasis]
        change (3 / 4 : ℝ) ≤ (lpBasis 0) 0
        linarith
      · change lpBasis 0 m = 0
        simp [lpBasis, Pi.single_eq_of_ne hm.ne']
    | succ k ih =>
      obtain ⟨hk_ge, hk_zero⟩ := ih
      have hxk_norm : ‖x k‖ ≤ 1 := by
        simpa [S, Metric.mem_closedBall, dist_zero_right] using
          hpga.mem Metric.isClosed_closedBall (convex_closedBall 0 1) k
      have hcut : ∀ j ≥ k + 1, ⟪divSlope j, x k⟫_ℝ - (1 / 2) * divScale j < 0 := fun j hj ↦ by
        rw [inner_divSlope, hk_zero j hj, hk_zero (j + 1) (Nat.lt_succ_of_lt hj)]
        linarith [divScale_pos j]
      have hact : 0 < ⟪divSlope k, x k⟫_ℝ - (1 / 2) * divScale k := by
        rw [inner_divSlope, hk_zero (k + 1) (Nat.lt_succ_self k)]
        have hlin : 0 < (x k) k + 3 * 0 - 1 / 2 := by linarith
        have hprod := mul_pos (divScale_pos k) hlin
        linarith
      have hgk_eq : divSubgrad (x k) =
          (∑ j ∈ Finset.range k, divSubgradPiece j (x k)) + divSlope k := by
        rw [divSubgrad_eq_sum_of_cutoff hcut, Finset.sum_range_succ]
        dsimp only [divSubgradPiece]
        split_ifs with hnot
        · rfl
        · exact False.elim (hnot hact)
      let w : LpTwo := x k + ∑ j ∈ Finset.range k, divSubgradPiece j (x k)
      have hw_zero : ∀ m > k, w m = 0 := by
        intro m hm
        have hsum_m : (∑ j ∈ Finset.range k, divSubgradPiece j (x k)) m =
            ∑ j ∈ Finset.range k, (divSubgradPiece j (x k)) m := by
          simp_rw [← inner_lpBasis_left m]
          rw [inner_sum]
        change (x k) m + (∑ j ∈ Finset.range k, divSubgradPiece j (x k)) m = 0
        rw [hk_zero m hm, zero_add, hsum_m]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj_lt : j < k := Finset.mem_range.mp hj
        dsimp only [divSubgradPiece]
        split_ifs
        · have hmj : m ≠ j := (hj_lt.trans hm).ne'
          have hmj1 : m ≠ j + 1 := ((Nat.succ_le_of_lt hj_lt).trans_lt hm).ne'
          have hum : (lpBasis m) j = 0 := by simp [lpBasis, hmj.symm]
          have hum1 : (lpBasis m) (j + 1) = 0 := by simp [lpBasis, hmj1.symm]
          have hdiv_mj : (divSlope j) m = ⟪divSlope j, lpBasis m⟫_ℝ := by
            rw [real_inner_comm, inner_lpBasis_left]
          rw [hdiv_mj, inner_divSlope, hum, hum1]
          ring
        · rfl
      have hw_norm : ‖w‖ ≤ (1 / 10) * divScale k := by
        have htri1 : ‖w‖ ≤ ‖x k‖ + ‖∑ j ∈ Finset.range k, divSubgradPiece j (x k)‖ :=
          norm_add_le _ _
        have htri2 : ‖∑ j ∈ Finset.range k, divSubgradPiece j (x k)‖ ≤
            ∑ j ∈ Finset.range k, 4 * divScale j := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          dsimp only [divSubgradPiece]
          split_ifs
          · exact norm_divSlope_le j
          · simp [(divScale_pos j).le]
        linarith [sum_four_mul_divScale_le k]
      let u : LpTwo := w + divScale k • lpBasis k
      let y : LpTwo := x k + (1 : ℝ) • divSubgrad (x k)
      have hy_eq : y = u + (3 * divScale k) • lpBasis (k + 1) := by
        dsimp only [y, u, w]
        rw [one_smul, hgk_eq]
        dsimp only [divSlope]
        rw [smul_add, smul_smul, mul_comm (divScale k) 3]
        abel
      have hu_norm : ‖u‖ ≤ (11 / 10) * divScale k := by
        calc ‖u‖ ≤ ‖w‖ + ‖divScale k • lpBasis k‖ := norm_add_le _ _
          _ = ‖w‖ + divScale k := by
            rw [norm_smul, Real.norm_of_nonneg (divScale_pos k).le, lpBasis_norm, mul_one]
          _ ≤ (1 / 10) * divScale k + divScale k := add_le_add_left hw_norm _
          _ = (11 / 10) * divScale k := by ring
      have hu_k1 : u (k + 1) = 0 := by
        change w (k + 1) + divScale k * (lpBasis k (k + 1)) = 0
        rw [hw_zero (k + 1) (Nat.lt_succ_self k)]
        have hk_ne : k ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_self k)
        change 0 + divScale k * (Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) (k + 1)) = 0
        rw [Pi.single_eq_of_ne hk_ne.symm]
        ring
      have horth : ⟪u, (3 * divScale k) • lpBasis (k + 1)⟫_ℝ = 0 := by
        rw [real_inner_smul_right, real_inner_comm, inner_lpBasis_left, hu_k1, mul_zero]
      have h3ds_nn : 0 ≤ 3 * divScale k := mul_nonneg (by norm_num) (divScale_pos k).le
      have hy_norm_sq : ‖y‖ ^ 2 ≤ (4 * divScale k) ^ 2 := by
        rw [hy_eq, norm_add_sq_real, horth, norm_smul, Real.norm_of_nonneg h3ds_nn, lpBasis_norm,
          mul_one]
        nlinarith [norm_nonneg u, divScale_pos k]
      have hy_norm_le : ‖y‖ ≤ 4 * divScale k := by
        nlinarith [norm_nonneg y, divScale_pos k]
      have hy_k1 : y (k + 1) = 3 * divScale k := by
        rw [hy_eq]
        change u (k + 1) + (3 * divScale k) * (lpBasis (k + 1) (k + 1)) = 3 * divScale k
        rw [hu_k1]
        simp [lpBasis]
      have hy_norm_ge_one : 1 ≤ ‖y‖ := by
        have hge : 3 * divScale k ≤ ‖y‖ := by
          have habs := abs_coord_le_norm y (k + 1)
          rw [hy_k1, abs_of_pos (mul_pos (by norm_num) (divScale_pos k))] at habs
          exact habs
        have h100 : 100 ≤ divScale k := by
          unfold divScale
          have hp : (1 : ℝ) ≤ (100 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
        linarith
      have hx_succ : x (k + 1) = ‖y‖⁻¹ • y :=
        nearestPointProj_closedBall_zero_one hy_norm_ge_one
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [hx_succ]
        change (3 / 4 : ℝ) ≤ ‖y‖⁻¹ * y (k + 1)
        rw [hy_k1, inv_mul_eq_div, le_div_iff₀ (zero_lt_one.trans_le hy_norm_ge_one)]
        linarith
      · rw [hx_succ]
        change ‖y‖⁻¹ * y m = 0
        have hym : y m = 0 := by
          rw [hy_eq]
          change w m + divScale k * lpBasis k m + (3 * divScale k) * lpBasis (k + 1) m = 0
          rw [hw_zero m (Nat.lt_of_succ_lt hm)]
          have hmk : m ≠ k := (Nat.lt_of_succ_lt hm).ne'
          have hmk1 : m ≠ k + 1 := hm.ne'
          change 0 + divScale k * Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) m +
            (3 * divScale k) * Pi.single (M := fun _ ↦ ℝ) (k + 1) (1 : ℝ) m = 0
          rw [Pi.single_eq_of_ne hmk, Pi.single_eq_of_ne hmk1]
          ring
        rw [hym, mul_zero]
  have hval_ge : ∀ k : ℕ, 25 * (100 : ℝ) ^ k ≤ lpTwoDivergentObj (x k) := fun k ↦ by
    obtain ⟨hk_ge, hk_zero⟩ := hinv k
    have hcut : ∀ j ≥ k + 1, ⟪divSlope j, x k⟫_ℝ - (1 / 2) * divScale j < 0 := fun j hj ↦ by
      rw [inner_divSlope, hk_zero j hj, hk_zero (j + 1) (Nat.lt_succ_of_lt hj)]
      linarith [divScale_pos j]
    rw [lpTwoDivergentObj_eq_sum_of_cutoff hcut, Finset.sum_range_succ]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range k, divPiece j (x k) :=
      Finset.sum_nonneg fun j _ ↦ divPiece_nonneg j (x k)
    have hpk : 25 * (100 : ℝ) ^ k ≤ divPiece k (x k) := by
      dsimp only [divPiece]
      refine le_trans ?_ (le_max_right 0 _)
      rw [inner_divSlope, hk_zero (k + 1) (Nat.lt_succ_self k)]
      unfold divScale
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 100) k]
    linarith
  have htend : Tendsto (fun k ↦ lpTwoDivergentObj (x k)) atTop atTop := by
    refine tendsto_atTop_mono hval_ge ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 100)).const_mul_atTop
      (by norm_num : (0 : ℝ) < 25)
  refine ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩, Metric.isClosed_closedBall,
    convex_closedBall 0 1, Metric.isBounded_closedBall, continuous_lpTwoDivergentObj,
    convexOn_lpTwoDivergentObj, x, g, hpga, htend, ?_⟩
  rintro ⟨l, hl⟩
  exact not_tendsto_nhds_of_tendsto_atTop htend l hl

end LpTwoCounterexample

/-! ### Accumulation Set Nonemptiness, Step-Norm Vanishing, and Connectedness -/

section AccumulationSetConnectedness

/-- Compatibility alias for `PaperLib.Optimization.omegaLimitSet`. -/
abbrev TauCeti.omegaLimitSet {X : Type*} [TopologicalSpace X] (z : ℕ → X) : Set X :=
  PaperLib.Optimization.omegaLimitSet z

/-- On a compact convex set `S`, the accumulation set `TauCeti.omegaLimitSet x` of any projected
subgradient ascent trajectory is contained in `S`. -/
theorem omegaLimitSet_subset_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) :
    TauCeti.omegaLimitSet x ⊆ S := by
  intro z hz
  obtain ⟨σ, -, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hz
  exact hS_comp.isClosed.mem_of_tendsto hlim
    (Eventually.of_forall fun j ↦ hpga.mem hS_comp.isClosed hS_conv (σ j))

/-- On a compact convex set `S`, the accumulation set `TauCeti.omegaLimitSet x` of any projected
subgradient ascent trajectory is compact. -/
theorem isCompact_omegaLimitSet_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) :
    IsCompact (TauCeti.omegaLimitSet x) :=
  hS_comp.of_isClosed_subset (PaperLib.Optimization.isClosed_omegaLimitSet x)
    (omegaLimitSet_subset_of_isPGASeq hS_comp hS_conv hpga)

/-- If `S ⊆ H` is compact and convex, then every projected subgradient ascent trajectory `{x k}` on
`S` has at least one accumulation point. -/
theorem nonempty_omegaLimitSet_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) :
    (TauCeti.omegaLimitSet x).Nonempty := by
  obtain ⟨z, -, σ, hσ, hlim⟩ :=
    hS_comp.tendsto_subseq fun k ↦ hpga.mem hS_comp.isClosed hS_conv k
  exact ⟨z, PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mpr ⟨σ, hσ, hlim⟩⟩

/-- Equivalence between `limsup_{k → ∞} (η k : EReal) < ⊤` and eventual upper boundedness
`∃ M : ℝ, ∀ᶠ k in atTop, η k ≤ M`. -/
theorem limsup_coe_lt_top_iff_eventually_le {η : ℕ → ℝ} :
    limsup (fun k ↦ (η k : EReal)) atTop < ⊤ ↔ ∃ M : ℝ, ∀ᶠ k in atTop, η k ≤ M := by
  rw [Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨a, ha_ev, ha_lt⟩
    induction a using EReal.rec with
    | bot =>
      refine ⟨0, ha_ev.mono fun k hk ↦ ?_⟩
      exact EReal.coe_le_coe_iff.mp (hk.trans bot_le)
    | coe M =>
      exact ⟨M, ha_ev.mono fun k hk ↦ EReal.coe_le_coe_iff.mp hk⟩
    | top => exact False.elim ((lt_irrefl (⊤ : EReal)) ha_lt)
  · rintro ⟨M, hM⟩
    exact ⟨(M : EReal), hM.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk, EReal.coe_lt_top M⟩

/-- Equivalence between `(0 : EReal) < liminf_{k → ∞} (η k : EReal)` and eventual positive lower
boundedness `∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ η k`. -/
theorem zero_lt_liminf_coe_iff_eventually_ge {η : ℕ → ℝ} :
    (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, c ≤ η k := by
  rw [Filter.liminf_eq, lt_sSup_iff]
  constructor
  · rintro ⟨a, ha_ev, ha_pos⟩
    induction a using EReal.rec with
    | bot => exact False.elim (not_lt_bot ha_pos)
    | coe c =>
      exact ⟨c, EReal.coe_pos.mp ha_pos, ha_ev.mono fun k hk ↦ EReal.coe_le_coe_iff.mp hk⟩
    | top =>
      refine ⟨1, zero_lt_one, ha_ev.mono fun k hk ↦ ?_⟩
      exact False.elim (EReal.coe_ne_top (η k) (top_le_iff.mp hk))
  · rintro ⟨c, hc_pos, hc_ev⟩
    exact ⟨(c : EReal), hc_ev.mono fun k hk ↦ EReal.coe_le_coe_iff.mpr hk,
      EReal.coe_pos.mpr hc_pos⟩

/-- Per-step squared displacement bound along projected subgradient ascent:
`‖x (k + 1) - x k‖ ^ 2 ≤ η k * (f (x (k + 1)) - f (x k))`. -/
theorem norm_succ_sub_sq_le_mul_eval_sub_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_closed : IsClosed S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) (k : ℕ) :
    ‖x (k + 1) - x k‖ ^ 2 ≤ η k * (f (x (k + 1)) - f (x k)) := by
  set v : H := x (k + 1) - x k
  have hS_ne : S.Nonempty := ⟨x 0, hpga.1⟩
  have hx_mem : x k ∈ S := hpga.mem hS_closed hS_conv k
  have hproj : ⟪(x k + η k • g k) - x (k + 1), x k - x (k + 1)⟫_ℝ ≤ 0 := by
    have hmem := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hS_ne hS_closed hS_conv (x k + η k • g k)
    rw [← hpga.2.2.2 k] at hmem
    exact (VariationalAnalysis.mem_convexNormalCone_iff.mp hmem).2 (x k) hx_mem
  have h1 : ‖v‖ ^ 2 ≤ η k * ⟪g k, v⟫_ℝ := by
    have hrew1 : (x k + η k • g k) - x (k + 1) = η k • g k - v := by dsimp [v]; abel
    have hrew2 : x k - x (k + 1) = -v := by dsimp [v]; abel
    rw [hrew1, hrew2, inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at hproj
    linarith
  have h2 : ⟪g k, v⟫_ℝ ≤ f (x (k + 1)) - f (x k) := by
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp (hpga.2.2.1 k) (x (k + 1))
    linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (hpga.2.1 k))

/-- Step-norm vanishing for projected subgradient ascent on compact convex `S`: if `f` is
continuous on `S` and `limsup_{k → ∞} η k < ⊤`, then `‖x (k + 1) - x k‖ → 0`. -/
theorem tendsto_norm_succ_sub_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {S : Set H} (hS_comp : IsCompact S)
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : ContinuousOn f S) {η : ℕ → ℝ}
    {x g : ℕ → H} (hpga : IsPGASeq S f η x g)
    (h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  obtain ⟨l, hl⟩ := exists_tendsto_eval_of_isPGASeq_isCompact hS_comp hS_conv hf_cont hpga
  obtain ⟨M, hM⟩ := limsup_coe_lt_top_iff_eventually_le.mp h_limsup
  let M' : ℝ := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  have hΔ_lim : Tendsto (fun k ↦ f (x (k + 1)) - f (x k)) atTop (𝓝 0) := by
    have hshift : Tendsto (fun k ↦ f (x (k + 1))) atTop (𝓝 l) :=
      hl.comp (tendsto_add_atTop_nat 1)
    simpa [sub_self] using hshift.sub hl
  have hsq_lim : Tendsto (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun k ↦ sq_nonneg _) ?_
      (by simpa using hΔ_lim.const_mul M')
    filter_upwards [hM] with k hk
    have hΔ_nonneg : 0 ≤ f (x (k + 1)) - f (x k) :=
      sub_nonneg.mpr (le_eval_succ_of_isPGASeq hS_comp.isClosed hS_conv hpga k)
    calc ‖x (k + 1) - x k‖ ^ 2
        ≤ η k * (f (x (k + 1)) - f (x k)) :=
          norm_succ_sub_sq_le_mul_eval_sub_of_isPGASeq hS_comp.isClosed hS_conv hpga k
      _ ≤ M' * (f (x (k + 1)) - f (x k)) :=
          mul_le_mul_of_nonneg_right (hk.trans (le_max_left M 0)) hΔ_nonneg
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- **Ašić–Adamović discrete continuum theorem**: if `{x k}` lies in a compact subset `S` of a
metric space `X` and `dist (x (k + 1)) (x k) → 0` as `k → ∞`, then the accumulation set
`TauCeti.omegaLimitSet x` is nonempty and connected. -/
theorem isConnected_omegaLimitSet_of_tendsto_dist_zero {X : Type*} [MetricSpace X]
    {S : Set X} (hS_comp : IsCompact S) {x : ℕ → X} (hx_mem : ∀ k, x k ∈ S)
    (hstep : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0)) :
    IsConnected (TauCeti.omegaLimitSet x) := by
  set Ω : Set X := TauCeti.omegaLimitSet x
  have hΩ_sub : Ω ⊆ S := by
    intro z hz
    obtain ⟨σ, -, hlim⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hz
    exact hS_comp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hx_mem (σ j))
  have hΩ_comp : IsCompact Ω :=
    hS_comp.of_isClosed_subset (PaperLib.Optimization.isClosed_omegaLimitSet x) hΩ_sub
  have hΩ_ne : Ω.Nonempty := by
    obtain ⟨z, -, σ, hσ, hlim⟩ := hS_comp.tendsto_subseq hx_mem
    exact ⟨z, PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mpr ⟨σ, hσ, hlim⟩⟩
  refine ⟨hΩ_ne, ?_⟩
  intro U V hU_open hV_open hUV_cov hU_ne hV_ne
  by_contra hdisj
  have hUV_empty : Ω ∩ (U ∩ V) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdisj
  let A : Set X := Ω \ V
  let B : Set X := Ω \ U
  have hA_eq : A = Ω ∩ U := by
    ext z
    simp only [A, Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzΩ, hzV⟩ ↦ ⟨hzΩ, (hUV_cov hzΩ).resolve_right hzV⟩, fun ⟨hzΩ, hzU⟩ ↦ ⟨hzΩ, ?_⟩⟩
    intro hzV
    have hmem : z ∈ Ω ∩ (U ∩ V) := ⟨hzΩ, hzU, hzV⟩
    rw [hUV_empty] at hmem
    exact hmem
  have hB_eq : B = Ω ∩ V := by
    ext z
    simp only [B, Set.mem_sdiff, mem_inter_iff]
    refine ⟨fun ⟨hzΩ, hzU⟩ ↦ ⟨hzΩ, (hUV_cov hzΩ).resolve_left hzU⟩, fun ⟨hzΩ, hzV⟩ ↦ ⟨hzΩ, ?_⟩⟩
    intro hzU
    have hmem : z ∈ Ω ∩ (U ∩ V) := ⟨hzΩ, hzU, hzV⟩
    rw [hUV_empty] at hmem
    exact hmem
  have hA_ne : A.Nonempty := hA_eq.symm ▸ hU_ne
  have hB_ne : B.Nonempty := hB_eq.symm ▸ hV_ne
  have hA_comp : IsCompact A := hΩ_comp.diff hV_open
  have hB_comp : IsCompact B := hΩ_comp.diff hU_open
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro z hzA hzB
    exact (hUV_cov hzA.1).elim hzB.2 hzA.2
  obtain ⟨⟨a₀, b₀⟩, hab₀_mem, hab₀_min⟩ :=
    (hA_comp.prod hB_comp).exists_isMinOn (hA_ne.prod hB_ne) continuous_dist.continuousOn
  set δ : ℝ := dist a₀ b₀
  have hδ_pos : 0 < δ := dist_pos.mpr fun heq ↦
    Set.disjoint_left.mp hAB_disj hab₀_mem.1 (heq ▸ hab₀_mem.2)
  have hδ_le : ∀ a ∈ A, ∀ b ∈ B, δ ≤ dist a b := fun a ha b hb ↦ hab₀_min (Set.mk_mem_prod ha hb)
  let U' : Set X := ⋃ a ∈ A, Metric.ball a (δ / 3)
  let V' : Set X := ⋃ b ∈ B, Metric.ball b (δ / 3)
  have hU'_open : IsOpen U' := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hV'_open : IsOpen V' := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hΩ_cov' : Ω ⊆ U' ∪ V' := by
    intro z hz
    rcases hUV_cov hz with hzU | hzV
    · left
      have hzA : z ∈ A := hA_eq ▸ ⟨hz, hzU⟩
      exact mem_biUnion hzA (Metric.mem_ball_self (by positivity))
    · right
      have hzB : z ∈ B := hB_eq ▸ ⟨hz, hzV⟩
      exact mem_biUnion hzB (Metric.mem_ball_self (by positivity))
  have hgap : ∀ p ∈ U', ∀ q ∈ V', δ / 3 < dist p q := by
    intro p hp q hq
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.mp hp
    obtain ⟨b, hb, hqb⟩ := mem_iUnion₂.mp hq
    rw [Metric.mem_ball] at hpa hqb
    have hab : δ ≤ dist a b := hδ_le a ha b hb
    have htri1 : dist a b ≤ dist a p + dist p b := dist_triangle a p b
    have htri2 : dist p b ≤ dist p q + dist q b := dist_triangle p q b
    rw [dist_comm a p] at htri1
    linarith
  have hev_cov : ∀ᶠ k in atTop, x k ∈ U' ∪ V' := by
    by_contra hnot
    have hex : ∀ n : ℕ, ∃ k ≥ n, x k ∉ U' ∪ V' := by
      intro n
      rw [Filter.eventually_atTop] at hnot
      push Not at hnot
      exact hnot n
    choose idx hidx_ge hidx_notMem using hex
    let σ : ℕ → ℕ := Nat.rec (idx 0) fun _ prev ↦ idx (prev + 1)
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun n ↦
      Nat.lt_of_succ_le (hidx_ge (σ n + 1))
    have hσ_notMem : ∀ n : ℕ, x (σ n) ∉ U' ∪ V' := fun n ↦ by
      cases n with
      | zero => exact hidx_notMem 0
      | succ n => exact hidx_notMem (σ n + 1)
    obtain ⟨z, -, τ, hτ, hlim⟩ := hS_comp.tendsto_subseq fun n ↦ hx_mem (σ n)
    have hzΩ : z ∈ Ω :=
      PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mpr ⟨σ ∘ τ, hσ_mono.comp hτ, hlim⟩
    have hz_compl : z ∈ (U' ∪ V')ᶜ :=
      (hU'_open.union hV'_open).isClosed_compl.mem_of_tendsto hlim
        (Eventually.of_forall fun n ↦ hσ_notMem (τ n))
    exact hz_compl (hΩ_cov' hzΩ)
  have hev_step : ∀ᶠ k in atTop, dist (x (k + 1)) (x k) < δ / 3 := by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using
      (Metric.tendsto_nhds.mp hstep) (δ / 3) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev_cov.and hev_step)
  obtain ⟨a₁, ha₁⟩ := hA_ne
  have ha₁_U' : a₁ ∈ U' := mem_biUnion ha₁ (Metric.mem_ball_self (by positivity))
  obtain ⟨σA, hσA_mono, hσA_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp ha₁.1
  obtain ⟨jA, hjA⟩ := eventually_atTop.mp
    ((hσA_lim.eventually (hU'_open.mem_nhds ha₁_U')).and
      (hσA_mono.tendsto_atTop.eventually_ge_atTop N))
  set m : ℕ := σA jA
  have hm_U' : x m ∈ U' := (hjA jA le_rfl).1
  have hm_ge : N ≤ m := (hjA jA le_rfl).2
  obtain ⟨b₁, hb₁⟩ := hB_ne
  have hb₁_V' : b₁ ∈ V' := mem_biUnion hb₁ (Metric.mem_ball_self (by positivity))
  obtain ⟨σB, hσB_mono, hσB_lim⟩ :=
    PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hb₁.1
  obtain ⟨jB, hjB⟩ := eventually_atTop.mp
    ((hσB_lim.eventually (hV'_open.mem_nhds hb₁_V')).and
      (hσB_mono.tendsto_atTop.eventually_ge_atTop m))
  set n : ℕ := σB jB
  have hn_V' : x n ∈ V' := (hjB jB le_rfl).1
  have hn_ge : m ≤ n := (hjB jB le_rfl).2
  have hstay : ∀ d : ℕ, x (m + d) ∈ U' := by
    intro d
    induction d with
    | zero => simpa using hm_U'
    | succ d ih =>
      have hmd_ge : N ≤ m + d := hm_ge.trans (Nat.le_add_right m d)
      have hmd1_ge : N ≤ m + (d + 1) := hmd_ge.trans (Nat.le_add_right (m + d) 1)
      have hmem_uv : x (m + (d + 1)) ∈ U' ∪ V' := (hN (m + (d + 1)) hmd1_ge).1
      have hdist_lt : dist (x (m + d + 1)) (x (m + d)) < δ / 3 := (hN (m + d) hmd_ge).2
      rcases hmem_uv with hU_next | hV_next
      · exact hU_next
      · exfalso
        have hgt := hgap (x (m + d)) ih (x (m + (d + 1))) hV_next
        rw [dist_comm, ← Nat.add_assoc] at hgt
        linarith
  have hxn_U' : x n ∈ U' := by simpa [Nat.add_sub_of_le hn_ge] using hstay (n - m)
  have hlt := hgap (x n) hxn_U' (x n) hn_V'
  rw [dist_self] at hlt
  linarith

/-- Connectedness of the accumulation set for projected subgradient ascent: if `f : H → ℝ` is
continuous, `S ⊆ H` is compact and convex, and `limsup_{k → ∞} η k < ⊤`, then
`TauCeti.omegaLimitSet x` is nonempty and connected. -/
theorem isConnected_omegaLimitSet_of_isPGASeq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} (hf_cont : Continuous f)
    {S : Set H} (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) (h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤) :
    IsConnected (TauCeti.omegaLimitSet x) := by
  have hnorm := tendsto_norm_succ_sub_of_isPGASeq hS_comp hS_conv hf_cont.continuousOn hpga
    h_limsup
  have hdist : Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hnorm
  exact isConnected_omegaLimitSet_of_tendsto_dist_zero hS_comp
    (hpga.mem hS_comp.isClosed hS_conv) hdist

end AccumulationSetConnectedness

/-! ### First-Order Stationarity of Accumulation Points -/

section FirstOrderStationarity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A feasible point `x ∈ S` is a first-order stationary point for maximizing `f : H → ℝ` over `S`
if there exists a subgradient `g ∈ Optimization.hilbertSubdiff f x` satisfying `⟪g, z - x⟫_ℝ ≤ 0`
for all `z ∈ S`. -/
def IsFirstOrderStationaryPt (S : Set H) (f : H → ℝ) (x : H) : Prop :=
  x ∈ S ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ∀ z ∈ S, ⟪g, z - x⟫_ℝ ≤ 0

/-- Definitional unfolding of `IsFirstOrderStationaryPt`. -/
theorem isFirstOrderStationaryPt_def (S : Set H) (f : H → ℝ) (x : H) :
    IsFirstOrderStationaryPt S f x ↔
      x ∈ S ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ∀ z ∈ S, ⟪g, z - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Logical characterization of `IsFirstOrderStationaryPt`. -/
@[simp, grind =]
theorem isFirstOrderStationaryPt_iff {S : Set H} {f : H → ℝ} {x : H} :
    IsFirstOrderStationaryPt S f x ↔
      x ∈ S ∧ ∃ g ∈ Optimization.hilbertSubdiff f x, ∀ z ∈ S, ⟪g, z - x⟫_ℝ ≤ 0 := Iff.rfl

/-- Normal-cone characterization of `IsFirstOrderStationaryPt`: `x` is first-order stationary for
maximizing `f` over `S` if and only if `Optimization.hilbertSubdiff f x` intersects
`VariationalAnalysis.convexNormalCone S x`. -/
theorem isFirstOrderStationaryPt_iff_exists_mem_convexNormalCone {S : Set H} {f : H → ℝ} {x : H} :
    IsFirstOrderStationaryPt S f x ↔
      ∃ g ∈ Optimization.hilbertSubdiff f x, g ∈ VariationalAnalysis.convexNormalCone S x := by
  rw [isFirstOrderStationaryPt_iff]
  constructor
  · rintro ⟨hx, g, hg_sub, hg_le⟩
    exact ⟨g, hg_sub, VariationalAnalysis.mem_convexNormalCone_iff.mpr ⟨hx, hg_le⟩⟩
  · rintro ⟨g, hg_sub, hg_nc⟩
    obtain ⟨hx, hg_le⟩ := VariationalAnalysis.mem_convexNormalCone_iff.mp hg_nc
    exact ⟨hx, g, hg_sub, hg_le⟩

/-- Every local maximizer `x ∈ S` of a continuous convex function `f : H → ℝ` on a convex set
`S ⊆ H` is a first-order stationary point of `f` over `S`. -/
theorem isFirstOrderStationaryPt_of_isLocalMaxOn [CompleteSpace H] {S : Set H}
    (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f)
    {x : H} (hx : x ∈ S) (hmax : IsLocalMaxOn f S x) :
    IsFirstOrderStationaryPt S f x := by
  obtain ⟨g, hg⟩ := nonempty_hilbertSubdiff_of_convexOn_continuous hf_cont hf_conv x
  refine ⟨hx, g, hg, fun z hz ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmax
  by_cases hzx : z = x
  · subst hzx; simp
  · have hnorm_pos : 0 < ‖z - x‖ := norm_sub_pos_iff.mpr hzx
    let t : ℝ := min 1 (δ / (2 * ‖z - x‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ_pos (by positivity))
    have ht_le_one : t ≤ 1 := min_le_left _ _
    have ht_le_div : t ≤ δ / (2 * ‖z - x‖) := min_le_right _ _
    let y : H := (1 - t) • x + t • z
    have hy_memS : y ∈ S := hS_conv hx hz (sub_nonneg.mpr ht_le_one) ht_pos.le (sub_add_cancel 1 t)
    have hy_sub : y - x = t • (z - x) := by
      dsimp only [y]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, hy_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖z - x‖ ≤ (δ / (2 * ‖z - x‖)) * ‖z - x‖ :=
        mul_le_mul_of_nonneg_right ht_le_div hnorm_pos.le
      have hsimp : (δ / (2 * ‖z - x‖)) * ‖z - x‖ = δ / 2 := by
        field_simp [hnorm_pos.ne']
      linarith
    have hfy_le : f y ≤ f x := hball ⟨hy_ball, hy_memS⟩
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hg y
    rw [hy_sub, real_inner_smul_right] at hsub
    have hprod_nonpos : t * ⟪g, z - x⟫_ℝ ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hprod_nonpos ht_pos

/-- Vanishing of the step-scaled displacement `(η k)⁻¹ • (x (k + 1) - x k)` when `f` is continuous
on compact convex `S`, `limsup_{k → ∞} η k < ⊤`, and `0 < liminf_{k → ∞} η k`. -/
theorem tendsto_inv_smul_succ_sub_of_isPGASeq [CompleteSpace H] {S : Set H}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {f : H → ℝ} (hf_cont : ContinuousOn f S)
    {η : ℕ → ℝ} {x g : ℕ → H} (hpga : IsPGASeq S f η x g)
    (h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤)
    (h_liminf : (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop) :
    Tendsto (fun k ↦ (η k)⁻¹ • (x (k + 1) - x k)) atTop (𝓝 0) := by
  obtain ⟨c, hc_pos, hc_ev⟩ := zero_lt_liminf_coe_iff_eventually_ge.mp h_liminf
  have hnorm_v := tendsto_norm_succ_sub_of_isPGASeq hS_comp hS_conv hf_cont hpga h_limsup
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hnorm_v.const_mul c⁻¹)
  filter_upwards [hc_ev] with k hk
  have hη_pos : 0 < η k := hc_pos.trans_le hk
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hη_pos.le)]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hk) (norm_nonneg _)

/-- Local boundedness of `Optimization.hilbertSubdiff`: if `f : H → ℝ` is continuous at `x`, then
there exist `r > 0` and `L ≥ 0` such that `‖p‖ ≤ L` for every `z ∈ Metric.ball x r` and
`p ∈ Optimization.hilbertSubdiff f z`. -/
theorem exists_ball_hilbertSubdiff_norm_le {f : H → ℝ} {x : H} (hf_cont : ContinuousAt f x) :
    ∃ r > 0, ∃ L ≥ 0, ∀ z ∈ Metric.ball x r, ∀ p ∈ Optimization.hilbertSubdiff f z, ‖p‖ ≤ L := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont 1 zero_lt_one
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  refine ⟨r, hr_pos, 2 / r, by positivity, fun z hz p hp ↦ ?_⟩
  by_cases hp0 : p = 0
  · subst hp0; rw [norm_zero]; positivity
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp0
    let y : H := z + (r * ‖p‖⁻¹) • p
    have hy_sub : y - z = (r * ‖p‖⁻¹) • p := add_sub_cancel_left z _
    have hnorm_yz : ‖y - z‖ = r := by
      rw [hy_sub, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        inv_mul_cancel₀ hp_pos.ne', mul_one]
    have hz_δ : dist z x < δ := (Metric.mem_ball.mp hz).trans (by dsimp [r]; linarith)
    have hy_δ : dist y x < δ := by
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ = r + dist z x := by rw [dist_eq_norm, hnorm_yz]
        _ < r + r := add_lt_add_right (Metric.mem_ball.mp hz) r
        _ = δ := add_halves δ
    have hfz : |f z - f x| < 1 := by simpa [Real.dist_eq] using hδ hz_δ
    have hfy : |f y - f x| < 1 := by simpa [Real.dist_eq] using hδ hy_δ
    have hdiff_le : f y - f z ≤ 2 := by
      have h1 : f y - f x ≤ |f y - f x| := le_abs_self _
      have h2 : -(f z - f x) ≤ |f z - f x| := neg_le_abs _
      linarith
    have hsub := Optimization.mem_hilbertSubdiff_iff.mp hp y
    have hinner : ⟪p, y - z⟫_ℝ = r * ‖p‖ := by
      rw [hy_sub, real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        mul_assoc r, inv_mul_cancel₀ hp_pos.ne', mul_one]
    rw [hinner] at hsub
    exact (le_div_iff₀' hr_pos).mpr (by linarith)

/-- Uniform boundedness of `⋃ z ∈ S, Optimization.hilbertSubdiff f z` on any compact subset
`S ⊆ H` when `f : H → ℝ` is continuous. -/
theorem isBounded_biUnion_hilbertSubdiff_of_isCompact {S : Set H} (hS_comp : IsCompact S)
    {f : H → ℝ} (hf_cont : Continuous f) :
    IsBounded (⋃ z ∈ S, Optimization.hilbertSubdiff f z) := by
  choose r hr_pos L hL_nonneg hL_bound using
    fun w : H ↦ exists_ball_hilbertSubdiff_norm_le (hf_cont.continuousAt (x := w))
  have hcov : S ⊆ ⋃ w ∈ S, Metric.ball w (r w) := fun w hw ↦
    mem_biUnion hw (Metric.mem_ball_self (hr_pos w))
  obtain ⟨F, -, hF_fin, hF_cov⟩ := hS_comp.elim_finite_subcover_image
    (fun w _ ↦ Metric.isOpen_ball (x := w) (ε := r w)) hcov
  refine isBounded_iff_forall_norm_le.mpr ⟨∑ w ∈ hF_fin.toFinset, L w, ?_⟩
  intro p hp
  obtain ⟨z, hzS, hpz⟩ := mem_iUnion₂.mp hp
  obtain ⟨w₀, hw₀F, hz_ball⟩ := mem_iUnion₂.mp (hF_cov hzS)
  exact (hL_bound w₀ z hz_ball p hpz).trans
    (Finset.single_le_sum (fun w _ ↦ hL_nonneg w) (hF_fin.mem_toFinset.mpr hw₀F))

/-- **Rockafellar's theorem for finite continuous convex functions**: on a real Hilbert space,
`Optimization.hilbertSubdiff f` is maximally monotone whenever `f : H → ℝ` is continuous and
convex. -/
theorem isMaximalMonotone_hilbertSubdiff [CompleteSpace H] {f : H → ℝ} (hf_cont : Continuous f)
    (hf_conv : ConvexOn ℝ Set.univ f) :
    MonotoneOperator.IsMaximalMonotone (Optimization.hilbertSubdiff f) := by
  let φ : H → EReal := fun z ↦ (f z : EReal)
  have hproper : VariationalAnalysis.IsProperPotential φ :=
    VariationalAnalysis.isProperPotential_iff.mpr
      ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hepi : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change (f (a • q₁.1 + b • q₂.1) : EReal) ≤ ((a * q₁.2 + b * q₂.2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    have hq₁' : f q₁.1 ≤ q₁.2 := EReal.coe_le_coe_iff.mp hq₁
    have hq₂' : f q₂.1 ≤ q₂.2 := EReal.coe_le_coe_iff.mp hq₂
    have hcvx := hf_conv.2 (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) ha hb hab
    simp only [smul_eq_mul] at hcvx
    linarith [mul_le_mul_of_nonneg_left hq₁' ha, mul_le_mul_of_nonneg_left hq₂' hb]
  have hlsc : LowerSemicontinuous φ :=
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
  have heq : Optimization.hilbertSubdiff f = TauCeti.subdifferential (innerₗ H) φ :=
    funext fun x ↦ Optimization.hilbertSubdiff_def f x
  rw [heq]
  exact MonotoneOperator.isMaximalMonotone_subdifferential hproper hepi hlsc

/-- First-order stationarity of accumulation points for projected subgradient ascent: if
`f : H → ℝ` is continuous and convex on a real Hilbert space `H`, `S ⊆ H` is compact and convex,
`limsup_{k → ∞} η k < ⊤`, and `0 < liminf_{k → ∞} η k`, then every accumulation point
`xTilde ∈ TauCeti.omegaLimitSet x` is a first-order stationary point of `f` over `S`. -/
theorem isFirstOrderStationaryPt_of_mem_omegaLimitSet [CompleteSpace H] {f : H → ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) {S : Set H}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g)
    (h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤)
    (h_liminf : (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop)
    {xTilde : H} (hx : xTilde ∈ TauCeti.omegaLimitSet x) :
    IsFirstOrderStationaryPt S f xTilde := by
  have hS_ne : S.Nonempty := ⟨x 0, hpga.1⟩
  have hv_norm := tendsto_norm_succ_sub_of_isPGASeq hS_comp hS_conv hf_cont.continuousOn hpga
    h_limsup
  have hv_zero : Tendsto (fun k ↦ x (k + 1) - x k) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hv_norm
  have hscaled_zero :=
    tendsto_inv_smul_succ_sub_of_isPGASeq hS_comp hS_conv hf_cont.continuousOn hpga h_limsup
      h_liminf
  obtain ⟨φ, hφ_mono, hx_φ⟩ := PaperLib.Optimization.mem_omegaLimitSet_iff_exists_subseq.mp hx
  have hx_succ_φ : Tendsto (fun j ↦ x (φ j + 1)) atTop (𝓝 xTilde) := by
    have hadd := hx_φ.add (hv_zero.comp hφ_mono.tendsto_atTop)
    rw [add_zero] at hadd
    exact hadd.congr fun j ↦ by simp [Function.comp_apply]
  have hbdd_all := isBounded_biUnion_hilbertSubdiff_of_isCompact hS_comp hf_cont
  have hbdd_gφ : IsBounded (range fun j ↦ g (φ j)) := by
    refine hbdd_all.subset ?_
    rintro _ ⟨j, rfl⟩
    exact mem_biUnion (hpga.mem hS_comp.isClosed hS_conv (φ j)) (hpga.2.2.1 (φ j))
  have hcomp_wk : IsCompact (closure (toWeakSpace ℝ H '' range fun j ↦ g (φ j))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd_gφ
  obtain ⟨gStar, ψ, hψ_mono, hg_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp_wk fun j ↦ mem_range_self j
  let θ : ℕ → ℕ := φ ∘ ψ
  have hθ_mono : StrictMono θ := hφ_mono.comp hψ_mono
  have hx_θ : Tendsto (fun l ↦ x (θ l)) atTop (𝓝 xTilde) := hx_φ.comp hψ_mono.tendsto_atTop
  have hgStar_sub : gStar ∈ Optimization.hilbertSubdiff f xTilde :=
    (isMaximalMonotone_hilbertSubdiff hf_cont hf_conv).mem_of_tendsto_of_tendsto_toWeakSpace
      hx_θ hg_lim fun l ↦ hpga.2.2.1 (θ l)
  obtain ⟨c, hc_pos, hc_ev⟩ := zero_lt_liminf_coe_iff_eventually_ge.mp h_liminf
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (hθ_mono.tendsto_atTop.eventually hc_ev)
  let κ : ℕ → ℕ := fun m ↦ θ (L₀ + m)
  have hshift_top : Tendsto (fun m : ℕ ↦ L₀ + m) atTop atTop := by
    simpa [add_comm] using tendsto_add_atTop_nat L₀
  have hκ_top : Tendsto κ atTop atTop := hθ_mono.tendsto_atTop.comp hshift_top
  have hx_succ_κ : Tendsto (fun m ↦ x (κ m + 1)) atTop (𝓝 xTilde) :=
    (hx_succ_φ.comp hψ_mono.tendsto_atTop).comp hshift_top
  let nSeq : ℕ → H := fun m ↦ g (κ m) - (η (κ m))⁻¹ • (x (κ m + 1) - x (κ m))
  have hnSeq_wk : Tendsto (fun m ↦ toWeakSpace ℝ H (nSeq m)) atTop
      (𝓝 (toWeakSpace ℝ H gStar)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro L
    have hg_L : Tendsto (fun m ↦ L (g (κ m))) atTop (𝓝 (L gStar)) :=
      ((TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hg_lim) L).comp hshift_top
    have hv_L : Tendsto (fun m ↦ L ((η (κ m))⁻¹ • (x (κ m + 1) - x (κ m)))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ L ((η (κ m))⁻¹ • (x (κ m + 1) - x (κ m)))) atTop (𝓝 (L 0)) :=
        (L.continuous.tendsto 0).comp (hscaled_zero.comp hκ_top)
      rwa [map_zero] at h0
    have hsub := hg_L.sub hv_L
    rw [sub_zero] at hsub
    exact hsub.congr fun m ↦ (map_sub L _ _).symm
  have hnSeq_mem : ∀ m : ℕ, nSeq m ∈ VariationalAnalysis.convexNormalCone S (x (κ m + 1)) := by
    intro m
    have hη_pos : 0 < η (κ m) := hc_pos.trans_le (hL₀ (L₀ + m) (Nat.le_add_right L₀ m))
    have hraw := VariationalAnalysis.sub_mem_convexNormalCone_of_nearestPointProj
      hS_ne hS_comp.isClosed hS_conv (x (κ m) + η (κ m) • g (κ m))
    rw [← hpga.2.2.2 (κ m)] at hraw
    have hsmul := VariationalAnalysis.smul_mem_convexNormalCone (inv_nonneg.mpr hη_pos.le) hraw
    have hrew : (η (κ m))⁻¹ • ((x (κ m) + η (κ m) • g (κ m)) - x (κ m + 1)) = nSeq m := by
      dsimp only [nSeq]
      rw [show (x (κ m) + η (κ m) • g (κ m)) - x (κ m + 1) =
          η (κ m) • g (κ m) - (x (κ m + 1) - x (κ m)) by abel,
        smul_sub, inv_smul_smul₀ hη_pos.ne']
    rwa [hrew] at hsmul
  have hgStar_nc : gStar ∈ VariationalAnalysis.convexNormalCone S xTilde :=
    (MonotoneOperator.isMaximalMonotone_convexNormalCone hS_ne hS_comp.isClosed
      hS_conv).mem_of_tendsto_of_tendsto_toWeakSpace hx_succ_κ hnSeq_wk hnSeq_mem
  exact isFirstOrderStationaryPt_iff_exists_mem_convexNormalCone.mpr
    ⟨gStar, hgStar_sub, hgStar_nc⟩

/-- Eventual-bounds corollary for `isFirstOrderStationaryPt_of_mem_omegaLimitSet` when
`0 < c`, `∀ᶠ k in atTop, c ≤ η k`, and `∀ᶠ k in atTop, η k ≤ M`. -/
theorem isFirstOrderStationaryPt_of_eventually_bounds [CompleteSpace H] {f : H → ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) {S : Set H}
    (hS_comp : IsCompact S) (hS_conv : Convex ℝ S) {η : ℕ → ℝ} {x g : ℕ → H}
    (hpga : IsPGASeq S f η x g) {c M : ℝ} (hc : 0 < c)
    (h_low : ∀ᶠ k in atTop, c ≤ η k) (h_high : ∀ᶠ k in atTop, η k ≤ M)
    {xTilde : H} (hx : xTilde ∈ TauCeti.omegaLimitSet x) :
    IsFirstOrderStationaryPt S f xTilde :=
  isFirstOrderStationaryPt_of_mem_omegaLimitSet hf_cont hf_conv hS_comp hS_conv hpga
    (limsup_coe_lt_top_iff_eventually_le.mpr ⟨M, h_high⟩)
    (zero_lt_liminf_coe_iff_eventually_ge.mpr ⟨c, hc, h_low⟩) hx

end FirstOrderStationarity

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section IntendedDomainWitnesses

/-- The planar unit square `planarUnitSquare` ($[-1, 1]^2 \subseteq \mathbb{R}^2$) is compact. -/
theorem isCompact_planarUnitSquare : IsCompact planarUnitSquare :=
  Metric.isCompact_of_isClosed_isBounded isClosed_planarUnitSquare isBounded_planarUnitSquare

/-- Nonsmooth $\ell_1$-objective $f(p) = |p_0| + |p_1|$ on `EuclideanSpace ℝ (Fin 2)`. -/
def planarL1Obj (p : EuclideanSpace ℝ (Fin 2)) : ℝ := |p 0| + |p 1|

/-- `planarL1Obj` is globally continuous on `EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_planarL1Obj : Continuous planarL1Obj := by
  have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 0).continuous
  have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 2 ↦ ℝ) 1).continuous
  exact hc0.abs.add hc1.abs

/-- `planarL1Obj` is globally convex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_planarL1Obj : ConvexOn ℝ Set.univ planarL1Obj := by
  refine ⟨convex_univ, fun p _ q _ a b ha hb _ ↦ ?_⟩
  dsimp only [planarL1Obj]
  have h0 : |(a • p + b • q) 0| ≤ a * |p 0| + b * |q 0| := by
    change |a * p 0 + b * q 0| ≤ a * |p 0| + b * |q 0|
    calc |a * p 0 + b * q 0| ≤ |a * p 0| + |b * q 0| := abs_add_le _ _
      _ = a * |p 0| + b * |q 0| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h1 : |(a • p + b • q) 1| ≤ a * |p 1| + b * |q 1| := by
    change |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1|
    calc |a * p 1 + b * q 1| ≤ |a * p 1| + |b * q 1| := abs_add_le _ _
      _ = a * |p 1| + b * |q 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  simp only [smul_eq_mul]
  linarith

/-- `planarL1Obj` is genuinely nonsmooth (not Fréchet differentiable at the origin `0`). -/
theorem not_differentiableAt_planarL1Obj_zero :
    ¬ DifferentiableAt ℝ planarL1Obj 0 := by
  intro hdiff
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  have hline : DifferentiableAt ℝ (fun t : ℝ ↦ planarL1Obj (t • e₀)) 0 := by
    have hsmul : DifferentiableAt ℝ (fun t : ℝ ↦ t • e₀) 0 := differentiableAt_id.smul_const e₀
    have hdiff0 : DifferentiableAt ℝ planarL1Obj ((0 : ℝ) • e₀) := by
      simpa [zero_smul] using hdiff
    exact hdiff0.comp (0 : ℝ) hsmul
  have heq : (fun t : ℝ ↦ planarL1Obj (t • e₀)) = abs := by
    funext t
    change |t * 1| + |t * 0| = |t|
    simp
  rw [heq] at hline
  exact not_differentiableAt_abs_zero hline

/-- Non-degenerate nonsmooth witness on `planarUnitSquare` exercising trajectory existence,
connected accumulation set, and first-order stationarity with non-constant step sizes
`η k = 1 + (k + 1)⁻¹` starting from the nonsmooth origin `0`. -/
theorem exists_planarUnitSquare_nonsmooth_pga_stationary :
    let η : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
    Continuous planarL1Obj ∧
      ConvexOn ℝ Set.univ planarL1Obj ∧
      ¬ DifferentiableAt ℝ planarL1Obj 0 ∧
      IsCompact planarUnitSquare ∧
      Convex ℝ planarUnitSquare ∧
      limsup (fun k ↦ (η k : EReal)) atTop < ⊤ ∧
      (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop ∧
      ∃ x g : ℕ → EuclideanSpace ℝ (Fin 2),
        x 0 = 0 ∧
        IsPGASeq planarUnitSquare planarL1Obj η x g ∧
        (TauCeti.omegaLimitSet x).Nonempty ∧
        IsConnected (TauCeti.omegaLimitSet x) ∧
        ∀ xTilde ∈ TauCeti.omegaLimitSet x,
          IsFirstOrderStationaryPt planarUnitSquare planarL1Obj xTilde := by
  dsimp only
  let η : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact add_nonneg zero_le_one (inv_nonneg.mpr hpos.le)
  have h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤ := by
    refine limsup_coe_lt_top_iff_eventually_le.mpr ⟨2, Eventually.of_forall fun k ↦ ?_⟩
    dsimp [η]
    have hge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    linarith
  have h_liminf : (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop := by
    refine zero_lt_liminf_coe_iff_eventually_ge.mpr ⟨1, zero_lt_one,
      Eventually.of_forall fun k ↦ ?_⟩
    dsimp [η]
    have hk_nn : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    linarith
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ planarUnitSquare :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨x, g, hx0, -, hpga⟩ := exists_isPGASeq isClosed_planarUnitSquare
    convex_planarUnitSquare continuous_planarL1Obj convexOn_planarL1Obj h0_mem hη_nonneg
  have hconn := isConnected_omegaLimitSet_of_isPGASeq continuous_planarL1Obj
    isCompact_planarUnitSquare convex_planarUnitSquare hpga h_limsup
  refine ⟨continuous_planarL1Obj, convexOn_planarL1Obj, not_differentiableAt_planarL1Obj_zero,
    isCompact_planarUnitSquare, convex_planarUnitSquare, h_limsup, h_liminf, x, g, hx0, hpga,
    hconn.nonempty, hconn, fun xTilde hx ↦
      isFirstOrderStationaryPt_of_mem_omegaLimitSet continuous_planarL1Obj convexOn_planarL1Obj
        isCompact_planarUnitSquare convex_planarUnitSquare hpga h_limsup h_liminf hx⟩

/-- Infinite-dimensional witness for linear projected gradient ascent weak convergence on the
closed unit ball of `lp (fun _ : ℕ ↦ ℝ) 2` starting at `e₁` (orthogonal to `c = e₀`) with unit
step sizes `η k = 1`, converging weakly to the unique maximizer `e₀`. -/
theorem exists_lpTwo_closedBall_linear_pga_weak_converges :
    let S : Set (lp (fun _ : ℕ ↦ ℝ) 2) := Metric.closedBall 0 1
    let c : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 1
    let e₁ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 1 1
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ x g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        x 0 = e₁ ∧
        IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) (fun _ ↦ 1) x g ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) (x k)) atTop
          (𝓝 (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2) c)) := by
  dsimp only
  set S : Set LpTwo := Metric.closedBall 0 1
  set c : LpTwo := lp.single 2 0 1
  set e₁ : LpTwo := lp.single 2 1 1
  have he₁_mem : e₁ ∈ S := by
    have hnorm : ‖e₁‖ = 1 := by simp [e₁]
    simp [S, Metric.mem_closedBall, dist_zero_right, hnorm]
  let x : ℕ → LpTwo := Nat.rec e₁ fun _ xk ↦ Metric.nearestPointProj S (xk + (1 : ℝ) • c)
  let g : ℕ → LpTwo := fun _ ↦ c
  have hpga : IsPGASeq S (fun z ↦ ⟪c, z⟫_ℝ) (fun _ ↦ 1) x g :=
    isPGASeq_inner_iff.mpr ⟨he₁_mem, fun _ ↦ zero_le_one, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : Tendsto (fun n : ℕ ↦ ∑ _k ∈ Finset.range n, (1 : ℝ)) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop (R := ℝ)
  have hMc_eq : linearMaximizerSet S c = {c} := linearMaximizerSet_lpTwo_closedBall_single_zero
  have hMc_ne : (linearMaximizerSet S c).Nonempty := hMc_eq ▸ Set.singleton_nonempty c
  obtain ⟨xStar, hxStar_mem, hlim⟩ :=
    tendsto_toWeakSpace_pga_linear Metric.isClosed_closedBall (convex_closedBall 0 1)
      hMc_ne hsum hpga
  rw [hMc_eq, Set.mem_singleton_iff] at hxStar_mem
  subst hxStar_mem
  exact ⟨not_finiteDimensional_lpTwo, x, g, rfl, hpga, hlim⟩

/-- Infinite-dimensional geometric Hilbert cube
`{u ∈ ℓ²(ℕ, ℝ) | ∀ n, |u n| ≤ (1 / 2) ^ n}` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
def hilbertCube : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {u | ∀ n : ℕ, |u n| ≤ (1 / 2 : ℝ) ^ n}

/-- Definitional unfolding of `hilbertCube`. -/
theorem hilbertCube_def :
    hilbertCube = {u : lp (fun _ : ℕ ↦ ℝ) 2 | ∀ n : ℕ, |u n| ≤ (1 / 2 : ℝ) ^ n} := rfl

/-- Membership characterization for `hilbertCube`. -/
@[simp, grind =]
theorem mem_hilbertCube_iff {u : lp (fun _ : ℕ ↦ ℝ) 2} :
    u ∈ hilbertCube ↔ ∀ n : ℕ, |u n| ≤ (1 / 2 : ℝ) ^ n := Iff.rfl

/-- `hilbertCube` contains `(1 / 2) ^ n • lp.single 2 n 1` along every coordinate axis `n : ℕ`. -/
theorem smul_single_mem_hilbertCube (n : ℕ) :
    ((1 / 2 : ℝ) ^ n) • lp.single 2 n (1 : ℝ) ∈ hilbertCube := by
  intro m
  by_cases hmn : m = n
  · subst hmn
    simp
  · simp [Pi.single_eq_of_ne hmn]

/-- `hilbertCube` is norm-closed in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isClosed_hilbertCube : IsClosed hilbertCube := by
  have heq : hilbertCube = ⋂ n : ℕ, {u : LpTwo | |⟪lpBasis n, u⟫_ℝ| ≤ (1 / 2 : ℝ) ^ n} := by
    ext u
    simp [hilbertCube_def, inner_lpBasis_left]
  rw [heq]
  exact isClosed_iInter fun n ↦
    isClosed_le (continuous_const.inner continuous_id).abs continuous_const

/-- `hilbertCube` is convex in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem convex_hilbertCube : Convex ℝ hilbertCube := by
  intro u hu v hv a b ha hb hab n
  change |a * u n + b * v n| ≤ (1 / 2 : ℝ) ^ n
  calc |a * u n + b * v n| ≤ |a * u n| + |b * v n| := abs_add_le _ _
    _ = a * |u n| + b * |v n| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 / 2 : ℝ) ^ n + b * (1 / 2 : ℝ) ^ n :=
      add_le_add (mul_le_mul_of_nonneg_left (hu n) ha) (mul_le_mul_of_nonneg_left (hv n) hb)
    _ = (1 / 2 : ℝ) ^ n := by rw [← add_mul, hab, one_mul]

/-- `hilbertCube` is norm-compact in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isCompact_hilbertCube : IsCompact hilbertCube := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_, isClosed_hilbertCube.isComplete⟩
  have hpow_zero : Tendsto (fun N : ℕ ↦ (2 : ℝ) * (1 / 4 : ℝ) ^ N) atTop (𝓝 0) := by
    have h0 : Tendsto (fun N : ℕ ↦ (1 / 4 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)
    simpa using h0.const_mul (2 : ℝ)
  have hev := (Metric.tendsto_nhds.mp hpow_zero) ((ε / 2) ^ 2) (by positivity)
  obtain ⟨N, hN_raw⟩ := eventually_atTop.mp hev
  have htail_lt : (2 : ℝ) * (1 / 4 : ℝ) ^ N < (ε / 2) ^ 2 := by
    simpa [Real.dist_eq, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 / 4) ^ N)] using
      hN_raw N le_rfl
  let emb : (Fin N → ℝ) → LpTwo := fun w ↦ ∑ i : Fin N, w i • lpBasis i.1
  have hemb_cont : Continuous emb :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  let box : Set (Fin N → ℝ) :=
    Set.pi Set.univ fun i ↦ Set.Icc (-((1 / 2 : ℝ) ^ i.1)) ((1 / 2) ^ i.1)
  have hbox_comp : IsCompact (emb '' box) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hemb_cont
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hbox_comp.totallyBounded
    (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, fun u hu ↦ ?_⟩
  let uTrunc : LpTwo := emb (fun i : Fin N ↦ u i.1)
  have huTrunc_mem : uTrunc ∈ emb '' box := by
    refine ⟨fun i ↦ u i.1, fun i _ ↦ abs_le.mp (hu i.1), rfl⟩
  have hdiff_coord : ∀ n : ℕ, (u - uTrunc) n = if n < N then 0 else u n := by
    intro n
    have hsum_n : uTrunc n = ∑ i : Fin N, u i.1 * lpBasis i.1 n := by
      simp_rw [← inner_lpBasis_left n]
      dsimp only [uTrunc, emb]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, inner_lpBasis_left]
    change u n - uTrunc n = if n < N then 0 else u n
    rw [hsum_n]
    split_ifs with hn
    · have hsingle : ∑ i : Fin N, u i.1 * lpBasis i.1 n = u n := by
        rw [Finset.sum_eq_single ⟨n, hn⟩]
        · simp [lpBasis]
        · intro b _ hb
          have hbn : b.1 ≠ n := fun heq ↦ hb (Fin.ext heq)
          simp [lpBasis, Pi.single_eq_of_ne hbn.symm]
        · intro hnotMem
          exact False.elim (hnotMem (Finset.mem_univ _))
      rw [hsingle, sub_self]
    · have hzero_sum : ∑ i : Fin N, u i.1 * lpBasis i.1 n = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hin : n ≠ i.1 := fun heq ↦ hn (heq ▸ i.2)
        simp [lpBasis, Pi.single_eq_of_ne hin]
      rw [hzero_sum, sub_zero]
  have hnorm_diff : ‖u - uTrunc‖ < ε / 2 := by
    have hnorm_sq : ‖u - uTrunc‖ ^ 2 = ∑' n : ℕ, ((u - uTrunc) n) ^ 2 := by
      have h1 : ‖u - uTrunc‖ ^ (2 : ℝ≥0∞).toReal =
          ∑' n : ℕ, ‖(u - uTrunc) n‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by norm_num) (u - uTrunc)
      have h2 : ‖u - uTrunc‖ ^ (2 : ℝ≥0∞).toReal = ‖u - uTrunc‖ ^ 2 := by norm_cast
      rw [h2] at h1
      refine h1.trans (tsum_congr fun n ↦ ?_)
      have h4 : ‖(u - uTrunc) n‖ ^ (2 : ℝ≥0∞).toReal = ‖(u - uTrunc) n‖ ^ (2 : ℕ) := by norm_cast
      rw [h4, Real.norm_eq_abs, sq_abs]
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ (N + k)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).comp_injective
        (add_right_injective N)
    have hsum_tail : ∑' n : ℕ, ((u - uTrunc) n) ^ 2 ≤ (2 : ℝ) * (1 / 4 : ℝ) ^ N := by
      have hsum_diff : Summable (fun n : ℕ ↦ ((u - uTrunc) n) ^ 2) := by
        have hs := (lp.memℓp (u - uTrunc)).summable (by norm_num)
        refine hs.congr fun n ↦ ?_
        have h4 : ‖(u - uTrunc) n‖ ^ (2 : ℝ≥0∞).toReal = ‖(u - uTrunc) n‖ ^ (2 : ℕ) := by
          norm_cast
        rw [h4, Real.norm_eq_abs, sq_abs]
      rw [← hsum_diff.sum_add_tsum_nat_add N]
      have hhead : ∑ i ∈ Finset.range N, ((u - uTrunc) i) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt : i < N := Finset.mem_range.mp hi
        have hzero : (u - uTrunc) i = 0 := by
          simp [hdiff_coord i, hi_lt]
        rw [hzero, zero_pow (by decide)]
      rw [hhead, zero_add]
      have hle_geom : ∀ k : ℕ, ((u - uTrunc) (k + N)) ^ 2 ≤ (1 / 4 : ℝ) ^ (N + k) := fun k ↦ by
        have hnot_lt : ¬ N + k < N := by omega
        have hval : (u - uTrunc) (k + N) = u (N + k) := by
          rw [Nat.add_comm k N]
          simp [hdiff_coord (N + k), hnot_lt]
        rw [hval]
        have habs : |u (N + k)| ≤ (1 / 2 : ℝ) ^ (N + k) := hu (N + k)
        calc (u (N + k)) ^ 2 = |u (N + k)| ^ 2 := (sq_abs _).symm
          _ ≤ ((1 / 2 : ℝ) ^ (N + k)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = (1 / 4 : ℝ) ^ (N + k) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have htsum_le : ∑' k : ℕ, ((u - uTrunc) (k + N)) ^ 2 ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ (N + k) :=
        ((summable_nat_add_iff N).mpr hsum_diff).tsum_le_tsum hle_geom hgeom
      have htsum_eq : ∑' k : ℕ, (1 / 4 : ℝ) ^ (N + k) = (1 / 4 : ℝ) ^ N * (4 / 3 : ℝ) := by
        simp_rw [pow_add]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      rw [htsum_eq] at htsum_le
      have hbound : (1 / 4 : ℝ) ^ N * (4 / 3 : ℝ) ≤ (2 : ℝ) * (1 / 4 : ℝ) ^ N := by
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 4) N]
      exact htsum_le.trans hbound
    have hsq_lt : ‖u - uTrunc‖ ^ 2 < (ε / 2) ^ 2 := by linarith
    nlinarith [norm_nonneg (u - uTrunc)]
  obtain ⟨c, hc_t, hc_ball⟩ := mem_iUnion₂.mp (ht_cov huTrunc_mem)
  refine mem_biUnion hc_t ?_
  rw [Metric.mem_ball] at hc_ball ⊢
  calc dist u c ≤ dist u uTrunc + dist uTrunc c := dist_triangle u uTrunc c
    _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) hc_ball
    _ = ε := add_halves ε

/-- Infinite-dimensional intended-domain witness on `hilbertCube` in `lp (fun _ : ℕ ↦ ℝ) 2`
maximizing the nonsmooth continuous convex Hilbert norm `u ↦ ‖u‖` with non-constant step sizes
`η k = 1 + (k + 1)⁻¹`, verifying joint hypothesis consistency and conclusions of accumulation-set
connectedness and first-order stationarity. -/
theorem exists_lpTwo_hilbertCube_nonsmooth_pga_stationary :
    let η : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
    let f : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ := fun u ↦ ‖u‖
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      (∀ n : ℕ, ((1 / 2 : ℝ) ^ n) • lp.single 2 n (1 : ℝ) ∈ hilbertCube) ∧
      IsCompact hilbertCube ∧
      Convex ℝ hilbertCube ∧
      Continuous f ∧
      ConvexOn ℝ Set.univ f ∧
      limsup (fun k ↦ (η k : EReal)) atTop < ⊤ ∧
      (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop ∧
      ∃ x g : ℕ → lp (fun _ : ℕ ↦ ℝ) 2,
        x 0 = 0 ∧
        IsPGASeq hilbertCube f η x g ∧
        (TauCeti.omegaLimitSet x).Nonempty ∧
        IsConnected (TauCeti.omegaLimitSet x) ∧
        ∀ xTilde ∈ TauCeti.omegaLimitSet x,
          IsFirstOrderStationaryPt hilbertCube f xTilde := by
  dsimp only
  let η : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
  let f : LpTwo → ℝ := fun u ↦ ‖u‖
  have hf_cont : Continuous f := continuous_norm
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_univ_norm
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ by
    dsimp [η]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    exact add_nonneg zero_le_one (inv_nonneg.mpr hpos.le)
  have h_limsup : limsup (fun k ↦ (η k : EReal)) atTop < ⊤ := by
    refine limsup_coe_lt_top_iff_eventually_le.mpr ⟨2, Eventually.of_forall fun k ↦ ?_⟩
    dsimp [η]
    have hge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : ((k : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
    linarith
  have h_liminf : (0 : EReal) < liminf (fun k ↦ (η k : EReal)) atTop := by
    refine zero_lt_liminf_coe_iff_eventually_ge.mpr ⟨1, zero_lt_one,
      Eventually.of_forall fun k ↦ ?_⟩
    dsimp [η]
    have hk_nn : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := inv_nonneg.mpr (by positivity)
    linarith
  have h0_mem : (0 : LpTwo) ∈ hilbertCube := fun n ↦ by simp
  obtain ⟨x, g, hx0, -, hpga⟩ := exists_isPGASeq isClosed_hilbertCube convex_hilbertCube
    hf_cont hf_conv h0_mem hη_nonneg
  have hconn := isConnected_omegaLimitSet_of_isPGASeq hf_cont isCompact_hilbertCube
    convex_hilbertCube hpga h_limsup
  refine ⟨not_finiteDimensional_lpTwo, smul_single_mem_hilbertCube, isCompact_hilbertCube,
    convex_hilbertCube, hf_cont, hf_conv, h_limsup, h_liminf, x, g, hx0, hpga,
    hconn.nonempty, hconn, fun xTilde hx ↦
      isFirstOrderStationaryPt_of_mem_omegaLimitSet hf_cont hf_conv isCompact_hilbertCube
        convex_hilbertCube hpga h_limsup h_liminf hx⟩

end IntendedDomainWitnesses

end Papers.arxiv_2511_00741
