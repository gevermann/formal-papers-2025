module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Qi, Yousuf Baker, Bolun Xu, "Online
   Convex Optimization for Coordinated Long-Term and Short-Term Isolated Microgrid Dispatch",
   arXiv:2507.02636 (v2), https://arxiv.org/abs/2507.02636, DOI:
   https://doi.org/10.1016/j.apenergy.2026.127725. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.SecantError
public import PaperLib.Optimization.OnlineConvex.DynamicRegret
public import PaperLib.Statistics.Nonparametric.KernelRegressionError
public import Papers.arxiv_2507_02636.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Regret Decomposition and Component Bounds for Coordinated Microgrid Dispatch

Formalization of the four-term dynamic regret decomposition, Appendix B (`\label{appendix2}`,
`OCO.tex:581-738`) Components (1)–(4), and uniform OCO scaling bounds of Ning Qi, Yousuf Baker,
and Bolun Xu, *"Online Convex Optimization for Coordinated Long-Term and Short-Term Isolated
Microgrid Dispatch"* (`arXiv:2507.02636v2`), using standard Lean axioms. Overall regret bounds,
formal refutations of Theorem 1 (`\label{tm}`, `OCO.tex:315-332`), and stepsize-rescaled
sublinear recovery live in `Papers.arxiv_2507_02636.Theorem1Refutation`,
`Papers.arxiv_2507_02636.Theorem1Bounds`, and `Papers.arxiv_2507_02636.Theorem1`.

## Source Mapping (`OCO.tex`)

- **Decomposition** (`\eqref{regret_def}`–`\eqref{regret_decomposition}`): `dynamicRegret`,
  `approxErrorRegret`, `ocoRegret`, `trackingPenaltyRegret`, `optimalityGapRegret`,
  `dynamicRegret_decomposition`.
- **Component (1)** (`OCO.tex:596-600`, wired to `SecantError`):
  `approxError_per_period_le_of_c2_secant`, `approxError_hausdorff_le_of_c2_secant`,
  `approxErrorRegret_le`, `approxErrorRegret_schedule_le`.
- **Component (2)** (`\eqref{reg1}`–`\eqref{OCObound}`, wired to `DynamicRegret`):
  `ocoRegret_explicit_le`, `ocoRegret_uniform_le`, `erratum_reg9_expert_index_counterexample`,
  `erratum_reg13_log_floor_counterexample`.
- **Component (3)** (`\eqref{KKT}`–`\eqref{penalty_error}`): `tracking_gap_le_of_kkt`,
  `tracking_gap_le_of_variational`, `trackingPenaltyRegret_le`, `trackingPenaltyRegret_le_of_kkt`.
- **Component (4)** (`\eqref{L_f}`–`\eqref{optimality_gap}`, `\eqref{eq:mse_kernel}`,
  `\eqref{sigmaoptimal}`, wired to `KernelRegressionError`): `reformStageCost_lipschitz_bound`,
  `soc_gap_triangle`, `optimalityGap_deterministic_le`, `optimalityGap_expected_le`.
- **Uniform OCO Scaling Bounds**: `ocoRegret_uniform_g_factor_le`,
  `ocoRegret_rescaled_uniform_le`.
-/

public section

namespace Papers.arxiv_2507_02636

open scoped BigOperators

private theorem div_rpow_eq_rpow_one_sub {x a : ℝ} (hx : 0 < x) : x / x ^ a = x ^ (1 - a) := by
  calc
    x / x ^ a = x ^ (1 : ℝ) / x ^ a := by rw [Real.rpow_one]
    _ = x ^ (1 - a) := (Real.rpow_sub hx 1 a).symm

private theorem div_rpow_sq_eq_rpow_one_sub_two_mul {x c : ℝ} (hx : 0 < x) :
    x / (x ^ c) ^ 2 = x ^ (1 - 2 * c) := by
  have hsq : (x ^ c) ^ 2 = x ^ (2 * c) := by
    rw [← Real.rpow_natCast (x ^ c) 2, ← Real.rpow_mul hx.le]
    congr 1; norm_num; ring
  rw [hsq, div_rpow_eq_rpow_one_sub hx]

private theorem integral_range_sum {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (f : ℕ → Ω → ℝ) (T : ℕ) (hInt : ∀ t < T, MeasureTheory.Integrable (f t) μ) :
    ∫ ω, (∑ t ∈ Finset.range T, f t ω) ∂μ = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hInt_n : ∀ t < n, MeasureTheory.Integrable (f t) μ :=
      fun t ht ↦ hInt t (Nat.lt_succ_of_lt ht)
    have hInt_sum : MeasureTheory.Integrable (fun ω ↦ ∑ t ∈ Finset.range n, f t ω) μ := by
      clear ih hInt
      induction n with
      | zero => simp
      | succ k ihk =>
        simp only [Finset.sum_range_succ]
        exact (ihk fun t ht ↦ hInt_n t (Nat.lt_succ_of_lt ht)).add
          (hInt_n k (Nat.lt_succ_self k))
    simp only [Finset.sum_range_succ]
    rw [MeasureTheory.integral_add hInt_sum (hInt n (Nat.lt_succ_self n)), ih hInt_n]

/-! ### Regret Definitions and Four-Term Decomposition -/

/-- Cumulative dynamic regret of an online decision trajectory `z` against an oracle benchmark
trajectory `zStar` with respect to the exact stage cost `fOED` over `T` periods. -/
def dynamicRegret {α : Type*} (fOED : ℕ → α → ℝ) (z zStar : ℕ → α) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (fOED t (z t) - fOED t (zStar t))
/-- Unfolding lemma for `dynamicRegret`. -/
theorem dynamicRegret_def {α : Type*} (fOED : ℕ → α → ℝ) (z zStar : ℕ → α) :
    dynamicRegret fOED z zStar =
      fun T ↦ ∑ t ∈ Finset.range T, (fOED t (z t) - fOED t (zStar t)) := by rfl
/-- Pointwise evaluation of `dynamicRegret`. -/
@[grind =] theorem dynamicRegret_apply {α : Type*} (fOED : ℕ → α → ℝ) (z zStar : ℕ → α)
    (T : ℕ) :
    dynamicRegret fOED z zStar T =
      ∑ t ∈ Finset.range T, (fOED t (z t) - fOED t (zStar t)) := by rfl

/-- Cumulative convex-hull approximation error component of dynamic regret comparing the exact
stage cost `fOED` with the convex-hull reformulated stage cost `fReform`. -/
def approxErrorRegret {α : Type*} (fOED fReform : ℕ → α → ℝ) (z zStar : ℕ → α) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T,
    (fOED t (z t) - fReform t (z t) + fReform t (zStar t) - fOED t (zStar t))
/-- Unfolding lemma for `approxErrorRegret`. -/
theorem approxErrorRegret_def {α : Type*} (fOED fReform : ℕ → α → ℝ) (z zStar : ℕ → α) :
    approxErrorRegret fOED fReform z zStar = fun T ↦
      ∑ t ∈ Finset.range T,
        (fOED t (z t) - fReform t (z t) + fReform t (zStar t) - fOED t (zStar t)) := by rfl
/-- Pointwise evaluation of `approxErrorRegret`. -/
@[grind =] theorem approxErrorRegret_apply {α : Type*} (fOED fReform : ℕ → α → ℝ)
    (z zStar : ℕ → α) (T : ℕ) :
    approxErrorRegret fOED fReform z zStar T =
      ∑ t ∈ Finset.range T,
        (fOED t (z t) - fReform t (z t) + fReform t (zStar t) - fOED t (zStar t)) := by rfl

/-- Cumulative online convex optimization regret comparing the online trajectory `z` against the
trajectory-guided benchmark `zDag` under the penalized stage cost `fTED`. -/
def ocoRegret {α : Type*} (fTED : ℕ → α → ℝ) (z zDag : ℕ → α) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (fTED t (z t) - fTED t (zDag t))
/-- Unfolding lemma for `ocoRegret`. -/
theorem ocoRegret_def {α : Type*} (fTED : ℕ → α → ℝ) (z zDag : ℕ → α) :
    ocoRegret fTED z zDag = fun T ↦ ∑ t ∈ Finset.range T, (fTED t (z t) - fTED t (zDag t)) := by
  rfl
/-- Pointwise evaluation of `ocoRegret`. -/
@[grind =] theorem ocoRegret_apply {α : Type*} (fTED : ℕ → α → ℝ) (z zDag : ℕ → α)
    (T : ℕ) :
    ocoRegret fTED z zDag T = ∑ t ∈ Finset.range T, (fTED t (z t) - fTED t (zDag t)) := by rfl

/-- Cumulative reference-tracking penalty difference between the trajectory-guided SoC trajectory
`hDag` and the online SoC trajectory `h` relative to the learned reference `hRef`. -/
def trackingPenaltyRegret (θ : ℝ) (h hDag hRef : ℕ → ℝ) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2)
/-- Unfolding lemma for `trackingPenaltyRegret`. -/
theorem trackingPenaltyRegret_def (θ : ℝ) (h hDag hRef : ℕ → ℝ) :
    trackingPenaltyRegret θ h hDag hRef = fun T ↦
      ∑ t ∈ Finset.range T, θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2) := by rfl
/-- Pointwise evaluation of `trackingPenaltyRegret`. -/
@[grind =] theorem trackingPenaltyRegret_apply (θ : ℝ) (h hDag hRef : ℕ → ℝ) (T : ℕ) :
    trackingPenaltyRegret θ h hDag hRef T =
      ∑ t ∈ Finset.range T, θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2) := by rfl

/-- Cumulative optimality gap between the trajectory-guided benchmark `zDag` and the oracle
optimum `zStar` evaluated under the convex-hull reformulated stage cost `fReform`. -/
def optimalityGapRegret {α : Type*} (fReform : ℕ → α → ℝ) (zDag zStar : ℕ → α) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, (fReform t (zDag t) - fReform t (zStar t))
/-- Unfolding lemma for `optimalityGapRegret`. -/
theorem optimalityGapRegret_def {α : Type*} (fReform : ℕ → α → ℝ) (zDag zStar : ℕ → α) :
    optimalityGapRegret fReform zDag zStar = fun T ↦
      ∑ t ∈ Finset.range T, (fReform t (zDag t) - fReform t (zStar t)) := by rfl
/-- Pointwise evaluation of `optimalityGapRegret`. -/
@[grind =] theorem optimalityGapRegret_apply {α : Type*} (fReform : ℕ → α → ℝ)
    (zDag zStar : ℕ → α) (T : ℕ) :
    optimalityGapRegret fReform zDag zStar T =
      ∑ t ∈ Finset.range T, (fReform t (zDag t) - fReform t (zStar t)) := by rfl

/-- Exact algebraic four-term decomposition of dynamic regret into convex-hull approximation error,
online convex optimization regret, tracking penalty error, and optimality gap when the penalized
stage cost `fTED` equals `fReform` plus the quadratic SoC tracking penalty. -/
theorem dynamicRegret_decomposition {α : Type*} (fOED fReform fTED : ℕ → α → ℝ)
    (z zDag zStar : ℕ → α) (h : α → ℝ) (hRef : ℕ → ℝ) (θ : ℝ) (T : ℕ)
    (hTED : ∀ t < T, ∀ u : α, fTED t u = fReform t u + θ * (h u - hRef t) ^ 2) :
    dynamicRegret fOED z zStar T =
      approxErrorRegret fOED fReform z zStar T +
        ocoRegret fTED z zDag T +
        trackingPenaltyRegret θ (fun t ↦ h (z t)) (fun t ↦ h (zDag t)) hRef T +
        optimalityGapRegret fReform zDag zStar T := by
  simp only [dynamicRegret_apply, approxErrorRegret_apply, ocoRegret_apply,
    trackingPenaltyRegret_apply, optimalityGapRegret_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' : t < T := Finset.mem_range.mp ht
  rw [hTED t ht' (z t), hTED t ht' (zDag t)]
  ring

/-! ### Component (1): Convex Hull Approximation Error -/

/-- Pointwise secant interpolation error bound for a twice differentiable power-hydrogen curve
with second derivative bounded by `Z` on `[pMin, pMax]` using `M ≥ 2` uniform grid samples. -/
theorem approxError_per_period_le_of_c2_secant {pMin pMax : ℝ} (hp : pMin ≤ pMax) {M : ℕ}
    (hM : 2 ≤ M) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc pMin pMax))
    (hf' : ∀ x ∈ Set.Ioo pMin pMax, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo pMin pMax, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Set.Ioo pMin pMax, |f'' x| ≤ Z) {p : ℝ}
    (hp_mem : p ∈ Set.Icc pMin pMax) :
    |f p - (IntervalSubdivision.uniform hp (M - 1) (Nat.sub_pos_of_lt hM)).piecewiseLinear f p| ≤
      (Z / 8) * ((pMax - pMin) / ((M : ℝ) - 1)) ^ 2 :=
  NumericalAnalysis.abs_sub_uniform_piecewiseLinear_le_of_bdd_secondDeriv hp hM hf hf' hf'' hZ
    hp_mem

/-- Euclidean Hausdorff distance bound between the convex hull of a twice differentiable
power-hydrogen curve on `[pMin, pMax]` and the convex hull of its uniform `M`-sample vertex set. -/
theorem approxError_hausdorff_le_of_c2_secant {pMin pMax : ℝ} (hp : pMin ≤ pMax) {M : ℕ}
    (hM : 2 ≤ M) {f f' f'' : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc pMin pMax))
    (hf' : ∀ x ∈ Set.Ioo pMin pMax, HasDerivAt f (f' x) x)
    (hf'' : ∀ x ∈ Set.Ioo pMin pMax, HasDerivAt f' (f'' x) x)
    {Z : ℝ} (hZ : ∀ x ∈ Set.Ioo pMin pMax, |f'' x| ≤ Z) :
    Metric.hausdorffDist
        (convexHull ℝ (NumericalAnalysis.euclidGraphSet f (Set.Icc pMin pMax)))
        (convexHull ℝ (NumericalAnalysis.euclidSampledGraphSet f
          (IntervalSubdivision.uniform hp (M - 1) (Nat.sub_pos_of_lt hM)))) ≤
      (Z / 8) * ((pMax - pMin) / ((M : ℝ) - 1)) ^ 2 :=
  NumericalAnalysis.hausdorffDist_convexHull_euclidGraph_uniform_sampled_le hp hM hf hf' hf'' hZ

/-- Cumulative convex-hull approximation regret bound proportional to
$2 c^{\mathrm{h}} Z (\overline{P} - \underline{P})^2 T / (M - 1)^2$. -/
theorem approxErrorRegret_le {α : Type*} {fOED fReform : ℕ → α → ℝ} {z zStar : ℕ → α}
    {cLDES Z pMin pMax : ℝ} {M T : ℕ}
    (hErrZ : ∀ t < T,
      |fOED t (z t) - fReform t (z t)| ≤
        cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2)
    (hErrStar : ∀ t < T,
      |fOED t (zStar t) - fReform t (zStar t)| ≤
        cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) :
    approxErrorRegret fOED fReform z zStar T ≤
      2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ) / ((M : ℝ) - 1) ^ 2 := by
  rw [approxErrorRegret_apply]
  let ε : ℝ := cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2
  have hterm : ∀ t ∈ Finset.range T,
      fOED t (z t) - fReform t (z t) + fReform t (zStar t) - fOED t (zStar t) ≤ 2 * ε := by
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    have h1 := (le_abs_self _).trans (hErrZ t ht')
    have h2 := (neg_le_abs _).trans (hErrStar t ht')
    linarith
  calc
    ∑ t ∈ Finset.range T,
        (fOED t (z t) - fReform t (z t) + fReform t (zStar t) - fOED t (zStar t))
      ≤ ∑ _t ∈ Finset.range T, (2 * ε) := Finset.sum_le_sum hterm
    _ = (T : ℝ) * (2 * ε) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ) / ((M : ℝ) - 1) ^ 2 := by dsimp [ε]; ring

/-- Scheduled convex-hull approximation regret bound when the effective sample count satisfies
$M - 1 \ge M_0 T^c$, yielding $O(T^{1 - 2 c})$ growth. -/
theorem approxErrorRegret_schedule_le {α : Type*} {fOED fReform : ℕ → α → ℝ} {z zStar : ℕ → α}
    {cLDES Z pMin pMax M₀ c : ℝ} {M T : ℕ}
    (hcLDES : 0 ≤ cLDES) (hZ : 0 ≤ Z) (hM₀ : 0 < M₀) (hT : 1 ≤ T)
    (hM_sched : M₀ * (T : ℝ) ^ c ≤ (M : ℝ) - 1)
    (hErrZ : ∀ t < T,
      |fOED t (z t) - fReform t (z t)| ≤
        cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2)
    (hErrStar : ∀ t < T,
      |fOED t (zStar t) - fReform t (zStar t)| ≤
        cLDES * Z * (pMax - pMin) ^ 2 / ((M : ℝ) - 1) ^ 2) :
    approxErrorRegret fOED fReform z zStar T ≤
      (2 * cLDES * Z * (pMax - pMin) ^ 2 / M₀ ^ 2) * (T : ℝ) ^ (1 - 2 * c) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hbase_pos : 0 < M₀ * (T : ℝ) ^ c := mul_pos hM₀ (Real.rpow_pos_of_pos hT_pos c)
  have hsq : (M₀ * (T : ℝ) ^ c) ^ 2 ≤ ((M : ℝ) - 1) ^ 2 := sq_le_sq' (by linarith) hM_sched
  have hinv : 1 / ((M : ℝ) - 1) ^ 2 ≤ 1 / (M₀ * (T : ℝ) ^ c) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hbase_pos) hsq
  have hnum_nn : 0 ≤ 2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ) := by positivity
  calc
    approxErrorRegret fOED fReform z zStar T
      ≤ (2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ)) * (1 / ((M : ℝ) - 1) ^ 2) := by
        linarith [approxErrorRegret_le hErrZ hErrStar,
          show 2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ) / ((M : ℝ) - 1) ^ 2 =
            (2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ)) * (1 / ((M : ℝ) - 1) ^ 2) by ring]
    _ ≤ (2 * cLDES * Z * (pMax - pMin) ^ 2 * (T : ℝ)) * (1 / (M₀ * (T : ℝ) ^ c) ^ 2) :=
        mul_le_mul_of_nonneg_left hinv hnum_nn
    _ = (2 * cLDES * Z * (pMax - pMin) ^ 2 / M₀ ^ 2) * ((T : ℝ) / ((T : ℝ) ^ c) ^ 2) := by
        rw [mul_pow]; ring
    _ = (2 * cLDES * Z * (pMax - pMin) ^ 2 / M₀ ^ 2) * (T : ℝ) ^ (1 - 2 * c) := by
        rw [div_rpow_sq_eq_rpow_one_sub_two_mul hT_pos]

/-! ### Component (2): Virtual-Queue-Based OCO Regret and Index Counterexamples -/

/-- Explicit four-term dynamic regret bound for the coordinated dispatch online algorithm
`coordinatedDispatchDecision`, preserving the repaired `+ 2` shift inside the logarithmic
expert-prior penalty. -/
theorem ocoRegret_explicit_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    {d G : ℝ} (hd : 0 < d) (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) (hG : 0 ≤ G)
    (dp : DispatchParams) (hα₀ : 0 < dp.α₀) (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀)
    (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ)
    {m T : ℕ} (hT : 1 ≤ T)
    (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hg_cont : ∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X)
    (hsub_mem : ∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hsub_bd : ∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G)
    (xInit : Fin (scheduleNumExperts dp T) → E) (hx₀ : ∀ i, xInit i ∈ X)
    (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X) (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) :
    let P_x := Optimization.pathLength y T
    ocoRegret f (coordinatedDispatchDecision X dp T subgrad g xInit) y T ≤
      4 * d ^ 2 / dp.α₀ * (T : ℝ) ^ dp.c * (1 + P_x / d) ^ (1 - dp.κ) +
        G ^ 2 * dp.α₀ / (2 * (1 - dp.c)) * (T : ℝ) ^ (1 - dp.c) * (1 + P_x / d) ^ dp.κ +
        dp.γ₀ * (G * d) ^ 2 / 2 * (T : ℝ) ^ (1 - dp.c) +
        2 / dp.γ₀ * (T : ℝ) ^ dp.c *
          Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
  have hx₀' : ∀ i : Fin (scheduleNumExperts dp T),
      (coordinatedDispatchInitState m dp T xInit).expert i ∈ X := fun i ↦ by
    rw [coordinatedDispatchInitState_expert]; exact hx₀ i
  have hq₀' : ∀ (i : Fin (scheduleNumExperts dp T)) (k : Fin m),
      0 ≤ (coordinatedDispatchInitState m dp T xInit).queue i k := fun i k ↦ by
    rw [coordinatedDispatchInitState_queue]
  have hres := Optimization.vqbOcoRollout_dynamicRegret_explicit_le hX_comp hX_ne hX_conv
    hd hdiam hG hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hT f subgrad g hg_conv hg_cont hsub_mem hsub_bd
    (coordinatedDispatchInitState m dp T xInit) hx₀' hq₀'
    (coordinatedDispatchInitState_cumLoss m dp T xInit) y hy_mem hy_feas
  rw [ocoRegret_apply]
  simp only [coordinatedDispatchDecision_apply, coordinatedDispatchRollout_apply,
    scheduleGamma_apply]
  exact hres

/-- Uniform-constant adaptive OCO dynamic regret bound for `coordinatedDispatchDecision`:
there exists `C > 0` independent of horizon `T`, comparator `y`, and path length `P_x` such that
the OCO regret is at most $C (T^c (1 + P_x)^{1 - \kappa} + T^{1 - c} (1 + P_x)^\kappa)$. -/
theorem ocoRegret_uniform_le {d G : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (dp : DispatchParams) (hα₀ : 0 < dp.α₀) (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀)
    (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ) (hκc : dp.κ ≤ dp.c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T : ℕ}, 1 ≤ T →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          ∀ (xInit : Fin (scheduleNumExperts dp T) → E), (∀ i, xInit i ∈ X) →
          ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
            ocoRegret f (coordinatedDispatchDecision X dp T subgrad g xInit) y T ≤
              C * ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength y T) ^ (1 - dp.κ) +
                (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength y T) ^ dp.κ) := by
  obtain ⟨C, hC_pos, hbound⟩ :=
    Optimization.vqbOcoRollout_dynamicRegret_le (d := d) (G := G) (α₀ := dp.α₀) (γ₀ := dp.γ₀)
      (c := dp.c) (κ := dp.κ) hd hG hα₀ hγ₀ hc0 hc1 hκ0 hκc
  refine ⟨C, hC_pos, ?_⟩
  intro E _ _ X hX_comp hX_ne hX_conv hdiam m T hT f subgrad g hg_conv hg_cont hsub_mem hsub_bd
    xInit hx₀ y hy_mem hy_feas
  have hx₀' : ∀ i : Fin (scheduleNumExperts dp T),
      (coordinatedDispatchInitState m dp T xInit).expert i ∈ X := fun i ↦ by
    rw [coordinatedDispatchInitState_expert]; exact hx₀ i
  have hq₀' : ∀ (i : Fin (scheduleNumExperts dp T)) (k : Fin m),
      0 ≤ (coordinatedDispatchInitState m dp T xInit).queue i k := fun i k ↦ by
    rw [coordinatedDispatchInitState_queue]
  have hres := hbound hX_comp hX_ne hX_conv hdiam hβ₀ hT f subgrad g hg_conv hg_cont hsub_mem
    hsub_bd (coordinatedDispatchInitState m dp T xInit) hx₀' hq₀'
    (coordinatedDispatchInitState_cumLoss m dp T xInit) y hy_mem hy_feas
  rw [ocoRegret_apply]
  simp only [coordinatedDispatchDecision_apply, coordinatedDispatchRollout_apply,
    scheduleGamma_apply]
  exact hres

/-- Counterexample showing that using the fixed coefficient `1 / 2` in the target expert index
$\lfloor (1 / 2) \log_2(1 + P_x / d) \rfloor$ can exceed the expert ensemble size
$N = \lfloor \kappa \log_2(1 + T) \rfloor + 1$ when $\kappa < 1 / 2$ (witnessed at
$\kappa = 1 / 4$, $T = 64$, $d = 2$, $P_x = 126$). -/
theorem erratum_reg9_expert_index_counterexample :
    let κ : ℝ := 1 / 4
    let T : ℕ := 64
    let d : ℝ := 2
    let P_x : ℝ := 126
    Optimization.vqbNumExperts κ T = 2 ∧
      Optimization.vqbNumExperts κ T ≤
        Nat.floor ((1 / 2 : ℝ) * Real.logb 2 (1 + P_x / d)) :=
  Optimization.exists_targetExpertIndex_ge_vqbNumExperts_of_half

/-- Counterexample showing that omitting the additive constant `+ 2` inside the logarithm of the
inverse telescoping prior fails even when the floor argument is strictly positive (witnessed at
$P_x = 14$, $d = 2$, $\kappa = 1 / 2$, $N = 2$). -/
theorem erratum_reg13_log_floor_counterexample :
    let hM : 0 < (2 : ℕ) := by norm_num
    let P_x : ℝ := 14
    let d : ℝ := 2
    let κ : ℝ := 1 / 2
    0 < Nat.floor (κ * Real.logb 2 (1 + P_x / d)) ∧
      2 * Real.log (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) <
        Real.log (1 / (Optimization.telescopingPriorPMF 2 hM 1).toReal) :=
  Optimization.exists_log_inv_prior_gt_two_log_floor

/-! ### Component (3): Tracking Penalty Error -/

/-- Per-period tracking gap and quadratic penalty bounds derived from KKT stationarity
$\nabla_{h_t} \tilde{f}_t + 2 \theta (h_t^\dagger - \hat{h}_t) + \varphi^\dagger = 0$ with
$|\nabla_{h_t} \tilde{f}_t + \varphi^\dagger| \le B$. -/
theorem tracking_gap_le_of_kkt {gradH θ hDag hRef phiDag B : ℝ}
    (hθ : 0 < θ) (hkkt : gradH + 2 * θ * (hDag - hRef) + phiDag = 0)
    (hB : |gradH + phiDag| ≤ B) :
    |hDag - hRef| ≤ B / (2 * θ) ∧ θ * (hDag - hRef) ^ 2 ≤ B ^ 2 / (4 * θ) := by
  have h2θ : 0 < 2 * θ := by linarith
  have heq : 2 * θ * (hDag - hRef) = -(gradH + phiDag) := by linarith
  have habs : (2 * θ) * |hDag - hRef| ≤ B := by
    calc
      (2 * θ) * |hDag - hRef| = |2 * θ| * |hDag - hRef| := by rw [abs_of_pos h2θ]
      _ = |2 * θ * (hDag - hRef)| := (abs_mul _ _).symm
      _ = |gradH + phiDag| := by rw [heq, abs_neg]
      _ ≤ B := hB
  have hgap : |hDag - hRef| ≤ B / (2 * θ) := (le_div_iff₀' h2θ).mpr habs
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans hB
  have hsq : (hDag - hRef) ^ 2 ≤ (B / (2 * θ)) ^ 2 := by
    rw [← sq_abs (hDag - hRef)]
    exact sq_le_sq' (by linarith [abs_nonneg (hDag - hRef), div_nonneg hB_nn h2θ.le]) hgap
  have hcalc : θ * (B / (2 * θ)) ^ 2 = B ^ 2 / (4 * θ) := by field_simp [hθ.ne']; ring
  exact ⟨hgap, (mul_le_mul_of_nonneg_left hsq hθ.le).trans_eq hcalc⟩

/-- Variational tracking gap and quadratic penalty bounds obtained directly from optimality of
the penalized objective and Lipschitz sensitivity `L ≥ 0`, without invoking Lagrange multipliers. -/
theorem tracking_gap_le_of_variational {fReformDag fReformRef θ hDag hRef L : ℝ}
    (hθ : 0 < θ) (hL : 0 ≤ L)
    (hopt : fReformDag + θ * (hDag - hRef) ^ 2 ≤ fReformRef + θ * (hRef - hRef) ^ 2)
    (hlip : fReformRef - fReformDag ≤ L * |hDag - hRef|) :
    |hDag - hRef| ≤ L / θ ∧ θ * (hDag - hRef) ^ 2 ≤ L ^ 2 / θ := by
  have hquad : θ * |hDag - hRef| ^ 2 ≤ L * |hDag - hRef| := by
    rw [sq_abs]
    linarith [show θ * (hRef - hRef) ^ 2 = 0 by ring]
  have hgap : |hDag - hRef| ≤ L / θ := by
    by_cases h0 : |hDag - hRef| = 0
    · rw [h0]; exact div_nonneg hL hθ.le
    · have hpos : 0 < |hDag - hRef| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
      have hmul : (θ * |hDag - hRef|) * |hDag - hRef| ≤ L * |hDag - hRef| := by
        linarith [show (θ * |hDag - hRef|) * |hDag - hRef| = θ * |hDag - hRef| ^ 2 by ring]
      exact (le_div_iff₀' hθ).mpr (le_of_mul_le_mul_right hmul hpos)
  have hsq : (hDag - hRef) ^ 2 ≤ (L / θ) ^ 2 := by
    rw [← sq_abs (hDag - hRef)]
    exact sq_le_sq' (by linarith [abs_nonneg (hDag - hRef), div_nonneg hL hθ.le]) hgap
  have hcalc : θ * (L / θ) ^ 2 = L ^ 2 / θ := by field_simp [hθ.ne']
  exact ⟨hgap, (mul_le_mul_of_nonneg_left hsq hθ.le).trans_eq hcalc⟩

/-- Cumulative tracking penalty regret bound: dropping the nonpositive term
$-\theta (h_t - \hat{h}_t)^2$ and summing the per-period tracking gap bound
$|h_t^\dagger - \hat{h}_t| \le B / (2 \theta)$ yields at most $(B^2 / (4 \theta)) T$. -/
theorem trackingPenaltyRegret_le {θ B : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B)
    {h hDag hRef : ℕ → ℝ} {T : ℕ}
    (hgap : ∀ t < T, |hDag t - hRef t| ≤ B / (2 * θ)) :
    trackingPenaltyRegret θ h hDag hRef T ≤ (B ^ 2 / (4 * θ)) * (T : ℝ) := by
  rw [trackingPenaltyRegret_apply]
  have h2θ : 0 < 2 * θ := by linarith
  have hcalc : θ * (B / (2 * θ)) ^ 2 = B ^ 2 / (4 * θ) := by field_simp [hθ.ne']; ring
  have hterm : ∀ t ∈ Finset.range T,
      θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2) ≤ B ^ 2 / (4 * θ) := by
    intro t ht
    have hnonpos : -(θ * (h t - hRef t) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg hθ.le (sq_nonneg _))
    have hsq : (hDag t - hRef t) ^ 2 ≤ (B / (2 * θ)) ^ 2 := by
      rw [← sq_abs (hDag t - hRef t)]
      exact sq_le_sq' (by linarith [abs_nonneg (hDag t - hRef t), div_nonneg hB h2θ.le])
        (hgap t (Finset.mem_range.mp ht))
    have hpen : θ * (hDag t - hRef t) ^ 2 ≤ B ^ 2 / (4 * θ) :=
      (mul_le_mul_of_nonneg_left hsq hθ.le).trans_eq hcalc
    linarith [show θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2) =
      θ * (hDag t - hRef t) ^ 2 + -(θ * (h t - hRef t) ^ 2) by ring]
  calc
    ∑ t ∈ Finset.range T, θ * ((hDag t - hRef t) ^ 2 - (h t - hRef t) ^ 2)
      ≤ ∑ _t ∈ Finset.range T, (B ^ 2 / (4 * θ)) := Finset.sum_le_sum hterm
    _ = (B ^ 2 / (4 * θ)) * (T : ℝ) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- Cumulative tracking penalty regret bound directly from per-period KKT stationarity. -/
theorem trackingPenaltyRegret_le_of_kkt {θ B : ℝ} (hθ : 0 < θ) (hB : 0 ≤ B)
    {gradH phiDag h hDag hRef : ℕ → ℝ} {T : ℕ}
    (hkkt : ∀ t < T, gradH t + 2 * θ * (hDag t - hRef t) + phiDag t = 0)
    (hgrad : ∀ t < T, |gradH t + phiDag t| ≤ B) :
    trackingPenaltyRegret θ h hDag hRef T ≤ (B ^ 2 / (4 * θ)) * (T : ℝ) :=
  trackingPenaltyRegret_le hθ hB fun t ht ↦
    (tracking_gap_le_of_kkt hθ (hkkt t ht) (hgrad t ht)).1

/-! ### Component (4): Optimality Gap -/

/-- Explicit Lipschitz continuity bound for the convex-hull reformulated stage cost
`reformStageCost` in terms of load shedding, diesel output, BES discharge, and LDES convex-hull
discharge weights. -/
theorem reformStageCost_lipschitz_bound (p : MicrogridParams) {M : ℕ} (s : ConvexHullSamples M)
    (x₁ x₂ : SinglePeriodDecision) (y₁ y₂ : CoupledDecision M) :
    |reformStageCost p s x₁ y₁ - reformStageCost p s x₂ y₂| ≤
      |p.cLoad| * |x₁.loadShed - x₂.loadShed| +
        |p.cDG| * |x₁.dgPower - x₂.dgPower| +
        |p.cBES| * |y₁.besDis - y₂.besDis| +
        |p.cLDES| * (∑ m, |s.pDis m|) * (∑ m, |y₁.lamDis m - y₂.lamDis m|) := by
  have hldes :
      ∑ m : Fin M, y₁.lamDis m * s.pDis m - ∑ m : Fin M, y₂.lamDis m * s.pDis m =
        ∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ (sub_mul _ _ _).symm
  have hdiff :
      reformStageCost p s x₁ y₁ - reformStageCost p s x₂ y₂ =
        p.cLoad * (x₁.loadShed - x₂.loadShed) +
          p.cDG * (x₁.dgPower - x₂.dgPower) +
          p.cBES * (y₁.besDis - y₂.besDis) +
          p.cLDES * (∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m) := by
    simp only [reformStageCost_apply, CoupledDecision.ldesDisPower_apply]
    linear_combination p.cLDES * hldes
  have hsum_ldes :
      |∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m| ≤
        (∑ m : Fin M, |s.pDis m|) * (∑ m : Fin M, |y₁.lamDis m - y₂.lamDis m|) := by
    calc
      |∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m|
        ≤ ∑ m : Fin M, |(y₁.lamDis m - y₂.lamDis m) * s.pDis m| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin M, |y₁.lamDis m - y₂.lamDis m| * |s.pDis m| :=
        Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
      _ ≤ ∑ m : Fin M, |y₁.lamDis m - y₂.lamDis m| * (∑ m' : Fin M, |s.pDis m'|) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun m' _ ↦ abs_nonneg (s.pDis m')) (Finset.mem_univ m))
          (abs_nonneg _)
      _ = (∑ m : Fin M, |s.pDis m|) * (∑ m : Fin M, |y₁.lamDis m - y₂.lamDis m|) := by
        rw [← Finset.sum_mul, mul_comm]
  rw [hdiff]
  have htri :
      |p.cLoad * (x₁.loadShed - x₂.loadShed) + p.cDG * (x₁.dgPower - x₂.dgPower) +
          p.cBES * (y₁.besDis - y₂.besDis) +
          p.cLDES * ∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m| ≤
        |p.cLoad| * |x₁.loadShed - x₂.loadShed| + |p.cDG| * |x₁.dgPower - x₂.dgPower| +
          |p.cBES| * |y₁.besDis - y₂.besDis| +
          |p.cLDES| * |∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m| := by
    have h1 := abs_add_le
      (p.cLoad * (x₁.loadShed - x₂.loadShed) + p.cDG * (x₁.dgPower - x₂.dgPower) +
        p.cBES * (y₁.besDis - y₂.besDis))
      (p.cLDES * ∑ m : Fin M, (y₁.lamDis m - y₂.lamDis m) * s.pDis m)
    have h2 := abs_add_le
      (p.cLoad * (x₁.loadShed - x₂.loadShed) + p.cDG * (x₁.dgPower - x₂.dgPower))
      (p.cBES * (y₁.besDis - y₂.besDis))
    have h3 := abs_add_le (p.cLoad * (x₁.loadShed - x₂.loadShed))
      (p.cDG * (x₁.dgPower - x₂.dgPower))
    simp only [abs_mul] at h1 h2 h3 ⊢
    linarith
  have h4 := mul_le_mul_of_nonneg_left hsum_ldes (abs_nonneg p.cLDES)
  linarith

/-- Three-term triangle inequality splitting the LDES SoC gap. -/
theorem soc_gap_triangle (hDag hRef hTilde hStar : ℝ) :
    |hDag - hStar| ≤ |hDag - hRef| + |hRef - hTilde| + |hTilde - hStar| := by
  rw [show hDag - hStar = (hDag - hRef) + (hRef - hTilde) + (hTilde - hStar) by ring]
  exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)

/-- Deterministic optimality gap bound from Lipschitz stage cost, SoC sensitivity, and RMSE. -/
theorem optimalityGap_deterministic_le {E : Type*} [NormedAddCommGroup E] {fReform : ℕ → E → ℝ}
    {zDag zStar : ℕ → E} {hDag hRef hTilde hStar : ℕ → ℝ}
    {Λf Λh B θ CApprox μ₂ Λ νsq RK π₀ S ι : ℝ} {M T : ℕ}
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq)
    (hRK : 0 < RK) (hπ : 0 < π₀) (hS : 0 < S) (hι : 0 < ι)
    (hLf : ∀ t < T, fReform t (zDag t) - fReform t (zStar t) ≤ Λf * ‖zDag t - zStar t‖)
    (hLh : ∀ t < T, ‖zDag t - zStar t‖ ≤ Λh * |hDag t - hStar t|)
    (hTrack : ∀ t < T, |hDag t - hRef t| ≤ B / (2 * θ))
    (hKern : ∀ t < T,
      |hRef t - hTilde t| ≤ Real.sqrt (ProbabilityTheory.kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
        (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι)))
    (hHull : ∀ t < T, |hTilde t - hStar t| ≤ CApprox / ((M : ℝ) - 1) ^ 2) :
    let cRmse := Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)))
    optimalityGapRegret fReform zDag zStar T ≤
      (Λf * Λh * cRmse) * ((T : ℝ) / S ^ (2 / (4 + ι))) +
        (Λf * Λh * B / 2) * ((T : ℝ) / θ) +
        (Λf * Λh * CApprox) * ((T : ℝ) / ((M : ℝ) - 1) ^ 2) := by
  intro cRmse
  rw [optimalityGapRegret_apply]
  have hrmse :=
    ProbabilityTheory.sqrt_kernelRegressionMSE_at_optimalBandwidth hμ₂ hΛ hν hRK hπ hS hι
  refine (Finset.sum_le_sum (g := fun _ ↦
      (Λf * Λh * cRmse) / S ^ (2 / (4 + ι)) + (Λf * Λh * B / 2) / θ +
        (Λf * Λh * CApprox) / ((M : ℝ) - 1) ^ 2) fun t ht ↦ ?_).trans_eq ?_
  · have ht' : t < T := Finset.mem_range.mp ht
    have hk := hKern t ht'
    rw [hrmse, Real.rpow_neg hS.le, ← div_eq_mul_inv] at hk
    change |hRef t - hTilde t| ≤ cRmse / S ^ (2 / (4 + ι)) at hk
    have hgap : |hDag t - hStar t| ≤
        cRmse / S ^ (2 / (4 + ι)) + B / (2 * θ) + CApprox / ((M : ℝ) - 1) ^ 2 := by
      linarith [soc_gap_triangle (hDag t) (hRef t) (hTilde t) (hStar t),
        hTrack t ht', hk, hHull t ht']
    have h1 : fReform t (zDag t) - fReform t (zStar t) ≤ Λf * (Λh * |hDag t - hStar t|) :=
      (hLf t ht').trans (mul_le_mul_of_nonneg_left (hLh t ht') hΛf)
    have h2 : Λf * (Λh * |hDag t - hStar t|) ≤
        (Λf * Λh) * (cRmse / S ^ (2 / (4 + ι)) + B / (2 * θ) + CApprox / ((M : ℝ) - 1) ^ 2) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hgap (mul_nonneg hΛf hΛh)
    exact (h1.trans h2).trans_eq (by ring)
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- Expected optimality gap bound on `(Ω, μ)` via $L^1$--$L^2$ RMSE and kernel bandwidth
scaling. -/
theorem optimalityGap_expected_le {Ω E : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] [NormedAddCommGroup E] {fReform : ℕ → E → ℝ}
    {zDag : ℕ → Ω → E} {zStar : ℕ → E} {hDag hRef : ℕ → Ω → ℝ} {hTilde hStar : ℕ → ℝ}
    {Λf Λh B θ CApprox μ₂ Λ νsq RK π₀ S ι : ℝ} {M T : ℕ}
    (hΛf : 0 ≤ Λf) (hΛh : 0 ≤ Λh) (hμ₂ : μ₂ ≠ 0) (hΛ : Λ ≠ 0) (hν : 0 < νsq)
    (hRK : 0 < RK) (hπ : 0 < π₀) (hS : 0 < S) (hι : 0 < ι)
    (hInt : ∀ t < T,
      MeasureTheory.Integrable (fun ω ↦ fReform t (zDag t ω) - fReform t (zStar t)) μ)
    (hRef_memLp : ∀ t < T, MeasureTheory.MemLp (hRef t) 2 μ)
    (hLf : ∀ t < T, ∀ ω,
      fReform t (zDag t ω) - fReform t (zStar t) ≤ Λf * ‖zDag t ω - zStar t‖)
    (hLh : ∀ t < T, ∀ ω, ‖zDag t ω - zStar t‖ ≤ Λh * |hDag t ω - hStar t|)
    (hTrack : ∀ t < T, ∀ ω, |hDag t ω - hRef t ω| ≤ B / (2 * θ))
    (hMSE : ∀ t < T,
      ∫ ω, (hRef t ω - hTilde t) ^ 2 ∂μ ≤
        ProbabilityTheory.kernelRegressionMSE μ₂ Λ νsq RK π₀ S ι
          (ProbabilityTheory.optimalKernelBandwidth μ₂ Λ νsq RK π₀ S ι))
    (hHull : ∀ t < T, |hTilde t - hStar t| ≤ CApprox / ((M : ℝ) - 1) ^ 2) :
    let cRmse := Real.sqrt (((ι + 4) / (4 * ι)) * μ₂ ^ 2 * Λ ^ 2 *
      (ι * νsq * RK / (Λ ^ 2 * μ₂ ^ 2 * π₀)) ^ (4 / (4 + ι)))
    ∫ ω, optimalityGapRegret fReform (fun t ↦ zDag t ω) zStar T ∂μ ≤
      (Λf * Λh * cRmse) * ((T : ℝ) / S ^ (2 / (4 + ι))) +
        (Λf * Λh * B / 2) * ((T : ℝ) / θ) +
        (Λf * Λh * CApprox) * ((T : ℝ) / ((M : ℝ) - 1) ^ 2) := by
  intro cRmse
  simp_rw [optimalityGapRegret_apply]
  rw [integral_range_sum (fun t ω ↦ fReform t (zDag t ω) - fReform t (zStar t)) T hInt]
  have hrmse :=
    ProbabilityTheory.sqrt_kernelRegressionMSE_at_optimalBandwidth hμ₂ hΛ hν hRK hπ hS hι
  refine (Finset.sum_le_sum (g := fun _ ↦
      (Λf * Λh * cRmse) / S ^ (2 / (4 + ι)) + (Λf * Λh * B / 2) / θ +
        (Λf * Λh * CApprox) / ((M : ℝ) - 1) ^ 2) fun t ht ↦ ?_).trans_eq ?_
  · have ht' : t < T := Finset.mem_range.mp ht
    let c₀ := B / (2 * θ) + CApprox / ((M : ℝ) - 1) ^ 2
    have habs :=
      ((hRef_memLp t ht').sub (MeasureTheory.memLp_const (hTilde t))).abs.integrable one_le_two
    have hl1 : ∫ ω, |hRef t ω - hTilde t| ∂μ ≤ cRmse / S ^ (2 / (4 + ι)) :=
      (ProbabilityTheory.integral_abs_sub_le_sqrt_mse (hRef_memLp t ht') (hTilde t)).trans
        ((Real.sqrt_le_sqrt (hMSE t ht')).trans_eq
          (by rw [hrmse, Real.rpow_neg hS.le, ← div_eq_mul_inv]))
    have hrhs_int :
        MeasureTheory.Integrable (fun ω ↦ Λf * Λh * (|hRef t ω - hTilde t| + c₀)) μ :=
      (habs.add (MeasureTheory.integrable_const c₀)).const_mul (Λf * Λh)
    have hmono := MeasureTheory.integral_mono (hInt t ht') hrhs_int fun ω ↦ by
        have hgap : |hDag t ω - hStar t| ≤ |hRef t ω - hTilde t| + c₀ := by
          dsimp [c₀]
          linarith [soc_gap_triangle (hDag t ω) (hRef t ω) (hTilde t) (hStar t),
            hTrack t ht' ω, hHull t ht']
        have h1 : fReform t (zDag t ω) - fReform t (zStar t) ≤ Λf * (Λh * |hDag t ω - hStar t|) :=
          (hLf t ht' ω).trans (mul_le_mul_of_nonneg_left (hLh t ht' ω) hΛf)
        refine h1.trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hgap (mul_nonneg hΛf hΛh)
    have heval :
        ∫ ω, Λf * Λh * (|hRef t ω - hTilde t| + c₀) ∂μ =
          Λf * Λh * ((∫ ω, |hRef t ω - hTilde t| ∂μ) + c₀) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (f := fun ω ↦ |hRef t ω - hTilde t|)
          habs (MeasureTheory.integrable_const c₀),
        MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    refine ((hmono.trans_eq heval).trans
      (mul_le_mul_of_nonneg_left (add_le_add hl1 le_rfl) (mul_nonneg hΛf hΛh))).trans_eq ?_
    dsimp only [c₀]; ring
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-! ### Uniform OCO Scaling Bounds -/

private theorem one_add_div_rpow_le {d x q : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hq : 0 ≤ q) :
    (1 + x / d) ^ q ≤ max 1 d⁻¹ ^ q * (1 + x) ^ q := by
  have hbase : 1 + x / d ≤ max (1 : ℝ) d⁻¹ * (1 + x) := by
    have hadd := add_le_add (le_max_left (1 : ℝ) d⁻¹)
      (mul_le_mul_of_nonneg_right (le_max_right 1 d⁻¹) hx)
    linarith [show (1 : ℝ) + x / d = 1 + d⁻¹ * x by ring,
      show max (1 : ℝ) d⁻¹ * (1 + x) = max 1 d⁻¹ + max 1 d⁻¹ * x by ring]
  exact (Real.rpow_le_rpow (by positivity) hbase hq).trans_eq
    (Real.mul_rpow (by positivity) (by linarith))

private theorem log_floor_add_two_le {d κ c P_x : ℝ} (hd : 0 < d) (hc1 : c < 1) (hκ0 : 0 ≤ κ)
    (hκc : κ ≤ c) (hPx : 0 ≤ P_x) :
    let kScale := max 1 d⁻¹
    Real.log ((Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) ≤
      (1 - κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - κ) * kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ) := by
  intro kScale
  have h1k : 0 < 1 - κ := sub_pos.mpr (hκc.trans_lt hc1)
  have hu_ge : 1 ≤ 1 + P_x / d := by linarith [div_nonneg hPx hd.le]
  let z := (Nat.floor (κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2
  have hz_pos : 0 < z := lt_of_lt_of_le two_pos (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hlogb_le : Real.logb 2 (1 + P_x / d) ≤ (Real.log 2)⁻¹ * (1 + P_x / d) := by
    rw [Real.logb, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
      (inv_pos.mpr (Real.log_pos one_lt_two)).le
  have hz_le : z ≤ (2 + (Real.log 2)⁻¹) * (1 + P_x / d) := by
    have hfl := Nat.floor_le (mul_nonneg hκ0 (Real.logb_nonneg one_lt_two hu_ge))
    have hκ1 : κ ≤ 1 := hκc.trans hc1.le
    have hlb0 : 0 ≤ Real.logb 2 (1 + P_x / d) := Real.logb_nonneg one_lt_two hu_ge
    have hk_le : κ * Real.logb 2 (1 + P_x / d) ≤ 1 * ((Real.log 2)⁻¹ * (1 + P_x / d)) :=
      mul_le_mul hκ1 hlogb_le hlb0 zero_le_one
    dsimp only [z]
    linarith
  have hlog_le : Real.log z ≤ (1 - κ)⁻¹ * z ^ (1 - κ) := by
    refine ((le_div_iff₀' h1k).mpr ?_).trans_eq (div_eq_inv_mul _ _)
    rw [← Real.log_rpow hz_pos]
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (1 - κ))]
  have hz_pow : z ^ (1 - κ) ≤
      (2 + (Real.log 2)⁻¹) ^ (1 - κ) * kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ) := by
    calc
      z ^ (1 - κ) ≤ ((2 + (Real.log 2)⁻¹) * (1 + P_x / d)) ^ (1 - κ) :=
        Real.rpow_le_rpow hz_pos.le hz_le h1k.le
      _ = (2 + (Real.log 2)⁻¹) ^ (1 - κ) * (1 + P_x / d) ^ (1 - κ) :=
        Real.mul_rpow (by positivity) (by linarith)
      _ ≤ (2 + (Real.log 2)⁻¹) ^ (1 - κ) * (kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ)) :=
        mul_le_mul_of_nonneg_left (one_add_div_rpow_le hd hPx h1k.le) (by positivity)
      _ = (2 + (Real.log 2)⁻¹) ^ (1 - κ) * kScale ^ (1 - κ) * (1 + P_x) ^ (1 - κ) := by ring
  exact hlog_le.trans ((mul_le_mul_of_nonneg_left hz_pow (inv_pos.mpr h1k).le).trans_eq (by
    dsimp [kScale]; ring))

private noncomputable def ocoScaleConst (d : ℝ) (dp : DispatchParams) : ℝ :=
  let kScale := max 1 d⁻¹
  let C_log := (1 - dp.κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - dp.κ) * kScale ^ (1 - dp.κ)
  max 1 (max (4 * d ^ 2 / dp.α₀ * kScale ^ (1 - dp.κ) + 2 / dp.γ₀ * C_log)
    (dp.α₀ / (2 * (1 - dp.c)) * kScale ^ dp.κ + dp.γ₀ * d ^ 2 / 2))

private theorem ocoRegret_scaled_core {d : ℝ} (hd : 0 < d) (dp : DispatchParams) (hα₀ : 0 < dp.α₀)
    (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀) (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ)
    (hκc : dp.κ ≤ dp.c) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hX_conv : Convex ℝ X)
    (hdiam : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) {m T : ℕ} (hT : 1 ≤ T)
    {G αScale scale : ℝ} (hG : 0 ≤ G) (hαS : 0 < αScale) (hsc : 0 < scale)
    (hα_le : αScale ≤ scale) (hG_le : G ^ 2 ≤ αScale * scale)
    (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ)
    (hg_conv : ∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k))
    (hg_cont : ∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X)
    (hsub_mem : ∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (f t) x)
    (hsub_bd : ∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G)
    (xInit : Fin (scheduleNumExperts { dp with α₀ := dp.α₀ / αScale, γ₀ := dp.γ₀ / αScale } T) →
      E)
    (hx₀ : ∀ i, xInit i ∈ X) (y : ℕ → E) (hy_mem : ∀ t < T, y t ∈ X)
    (hy_feas : ∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) :
    let dp' := { dp with α₀ := dp.α₀ / αScale, γ₀ := dp.γ₀ / αScale }
    ocoRegret f (coordinatedDispatchDecision X dp' T subgrad g xInit) y T ≤
      ocoScaleConst d dp * scale *
        ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength y T) ^ (1 - dp.κ) +
          (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength y T) ^ dp.κ) := by
  intro dp'
  have hexp := ocoRegret_explicit_le hX_comp hX_ne hX_conv hd hdiam hG dp'
    (div_pos hα₀ hαS) hβ₀ (div_pos hγ₀ hαS) hc0 hc1 hκ0 hT f subgrad g hg_conv hg_cont
    hsub_mem hsub_bd xInit hx₀ y hy_mem hy_feas
  dsimp only [dp'] at hexp
  set P_x := Optimization.pathLength y T
  have hPx0 := Optimization.pathLength_nonneg y T
  have h1c : 0 < 1 - dp.c := sub_pos.mpr hc1
  have h1k : 0 < 1 - dp.κ := sub_pos.mpr (hκc.trans_lt hc1)
  have hGdiv : G ^ 2 / αScale ≤ scale := (div_le_iff₀ hαS).mpr (by linarith)
  let Tc := (T : ℝ) ^ dp.c
  let T1c := (T : ℝ) ^ (1 - dp.c)
  let P1k := (1 + P_x) ^ (1 - dp.κ)
  let Pk := (1 + P_x) ^ dp.κ
  have hA :
      4 * d ^ 2 / (dp.α₀ / αScale) * Tc * (1 + P_x / d) ^ (1 - dp.κ) ≤
        (4 * d ^ 2 / dp.α₀ * max 1 d⁻¹ ^ (1 - dp.κ)) * scale * (Tc * P1k) := by
    calc
      4 * d ^ 2 / (dp.α₀ / αScale) * Tc * (1 + P_x / d) ^ (1 - dp.κ)
        = (4 * d ^ 2 / dp.α₀ * Tc * αScale) * (1 + P_x / d) ^ (1 - dp.κ) := by
          field_simp [hα₀.ne', hαS.ne']
      _ ≤ (4 * d ^ 2 / dp.α₀ * Tc * scale) * (max 1 d⁻¹ ^ (1 - dp.κ) * P1k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by positivity))
            (one_add_div_rpow_le hd hPx0 h1k.le) (by positivity) (by positivity)
      _ = (4 * d ^ 2 / dp.α₀ * max 1 d⁻¹ ^ (1 - dp.κ)) * scale * (Tc * P1k) := by
          ring
  have hD :
      2 / (dp.γ₀ / αScale) * Tc *
          Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) ≤
        (2 / dp.γ₀ *
          ((1 - dp.κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - dp.κ) * max 1 d⁻¹ ^ (1 - dp.κ))) *
          scale * (Tc * P1k) := by
    have hlog_nn :
        0 ≤ Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) :=
      Real.log_nonneg (one_le_two.trans (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    calc
      2 / (dp.γ₀ / αScale) * Tc *
          Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2)
        = (2 / dp.γ₀ * Tc * αScale) *
            Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) := by
          field_simp [hγ₀.ne', hαS.ne']
      _ ≤ (2 / dp.γ₀ * Tc * scale) *
            ((1 - dp.κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - dp.κ) * max 1 d⁻¹ ^ (1 - dp.κ) * P1k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα_le (by positivity))
            (log_floor_add_two_le hd hc1 hκ0 hκc hPx0) hlog_nn (by positivity)
      _ = (2 / dp.γ₀ *
            ((1 - dp.κ)⁻¹ * (2 + (Real.log 2)⁻¹) ^ (1 - dp.κ) * max 1 d⁻¹ ^ (1 - dp.κ))) *
            scale * (Tc * P1k) := by
          ring
  have hAD :
      4 * d ^ 2 / (dp.α₀ / αScale) * Tc * (1 + P_x / d) ^ (1 - dp.κ) +
          2 / (dp.γ₀ / αScale) * Tc *
            Real.log ((Nat.floor (dp.κ * Real.logb 2 (1 + P_x / d)) : ℝ) + 2) ≤
        ocoScaleConst d dp * scale * (Tc * P1k) := by
    refine (add_le_add hA hD).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right (1 : ℝ) _)) hsc.le)
      (by positivity)
  have hB :
      G ^ 2 * (dp.α₀ / αScale) / (2 * (1 - dp.c)) * T1c * (1 + P_x / d) ^ dp.κ ≤
        (dp.α₀ / (2 * (1 - dp.c)) * max 1 d⁻¹ ^ dp.κ) * scale * (T1c * Pk) := by
    calc
      G ^ 2 * (dp.α₀ / αScale) / (2 * (1 - dp.c)) * T1c * (1 + P_x / d) ^ dp.κ
        = (G ^ 2 / αScale * (dp.α₀ / (2 * (1 - dp.c)) * T1c)) * (1 + P_x / d) ^ dp.κ := by
          field_simp [hαS.ne', h1c.ne']
      _ ≤ (scale * (dp.α₀ / (2 * (1 - dp.c)) * T1c)) * (max 1 d⁻¹ ^ dp.κ * Pk) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hGdiv (by positivity))
            (one_add_div_rpow_le hd hPx0 hκ0) (by positivity) (by positivity)
      _ = (dp.α₀ / (2 * (1 - dp.c)) * max 1 d⁻¹ ^ dp.κ) * scale * (T1c * Pk) := by
          ring
  have hC :
      (dp.γ₀ / αScale) * (G * d) ^ 2 / 2 * T1c ≤ (dp.γ₀ * d ^ 2 / 2) * scale * (T1c * Pk) := by
    calc
      (dp.γ₀ / αScale) * (G * d) ^ 2 / 2 * T1c
        = (G ^ 2 / αScale * (dp.γ₀ * d ^ 2 / 2 * T1c)) * 1 := by
          field_simp [hαS.ne']
      _ ≤ (scale * (dp.γ₀ * d ^ 2 / 2 * T1c)) * Pk :=
          mul_le_mul (mul_le_mul_of_nonneg_right hGdiv (by positivity))
            (Real.one_le_rpow (by linarith : 1 ≤ 1 + P_x) hκ0) zero_le_one (by positivity)
      _ = (dp.γ₀ * d ^ 2 / 2) * scale * (T1c * Pk) := by
          ring
  have hBC :
      G ^ 2 * (dp.α₀ / αScale) / (2 * (1 - dp.c)) * T1c * (1 + P_x / d) ^ dp.κ +
          (dp.γ₀ / αScale) * (G * d) ^ 2 / 2 * T1c ≤
        ocoScaleConst d dp * scale * (T1c * Pk) := by
    refine (add_le_add hB hC).trans ?_
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right (1 : ℝ) _)) hsc.le)
      (by positivity)
  linarith [show ocoScaleConst d dp * scale * (Tc * P1k + T1c * Pk) =
    ocoScaleConst d dp * scale * (Tc * P1k) + ocoScaleConst d dp * scale * (T1c * Pk) by ring]

/-- Uniform-constant adaptive OCO dynamic regret bound with explicit `(1 + G ^ 2)` factor. -/
theorem ocoRegret_uniform_g_factor_le {d : ℝ} (hd : 0 < d) (dp : DispatchParams) (hα₀ : 0 < dp.α₀)
    (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀) (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ)
    (hκc : dp.κ ≤ dp.c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T : ℕ}, 1 ≤ T → ∀ {G : ℝ}, 0 ≤ G →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          ∀ (xInit : Fin (scheduleNumExperts dp T) → E), (∀ i, xInit i ∈ X) →
          ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
            ocoRegret f (coordinatedDispatchDecision X dp T subgrad g xInit) y T ≤
              C * (1 + G ^ 2) * ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength y T) ^ (1 - dp.κ) +
                (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength y T) ^ dp.κ) := by
  refine ⟨ocoScaleConst d dp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E _ _ X hXc hXn hXcv hdX m T hT G hG f sg g hgc hgct hsm hsb xInit hx₀ y hym hyf
  have hdp : ({ dp with α₀ := dp.α₀ / 1, γ₀ := dp.γ₀ / 1 } : DispatchParams) = dp := by
    ext <;> simp
  have hcore := ocoRegret_scaled_core (αScale := 1) (scale := 1 + G ^ 2) hd dp hα₀ hβ₀ hγ₀ hc0
    hc1 hκ0 hκc hXc hXn hXcv hdX hT hG zero_lt_one (by positivity) (by linarith [sq_nonneg G])
    (by linarith) f sg g hgc hgct hsm hsb
    (xInit ∘ Fin.cast (congrArg (fun d' ↦ scheduleNumExperts d' T) hdp))
    (fun i ↦ hx₀ _) y hym hyf
  have heq : ∀ (dp' : DispatchParams) (h : dp' = dp) (xi : Fin (scheduleNumExperts dp T) → E),
      coordinatedDispatchDecision X dp' T sg g (xi ∘ Fin.cast (by rw [h])) =
        coordinatedDispatchDecision X dp T sg g xi := by
    rintro dp' rfl xi; rfl
  dsimp only at hcore
  rwa [heq _ hdp xInit] at hcore

/-- Uniform-constant adaptive OCO dynamic regret bound under stepsize rescaling `1 / s`. -/
theorem ocoRegret_rescaled_uniform_le {d : ℝ} (hd : 0 < d) (dp : DispatchParams) (hα₀ : 0 < dp.α₀)
    (hβ₀ : 0 ≤ dp.β₀) (hγ₀ : 0 < dp.γ₀) (hc0 : 0 < dp.c) (hc1 : dp.c < 1) (hκ0 : 0 ≤ dp.κ)
    (hκc : dp.κ ≤ dp.c) :
    ∃ C > 0,
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E},
        IsCompact X → X.Nonempty → Convex ℝ X → (∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ d) →
        ∀ {m T : ℕ}, 1 ≤ T → ∀ {G s : ℝ}, 0 ≤ G → 0 < s → G ≤ s →
        ∀ (f : ℕ → E → ℝ) (subgrad : ℕ → E → E) (g : ℕ → E → Fin m → ℝ),
          (∀ t < T, ∀ k : Fin m, ConvexOn ℝ X (fun x ↦ g t x k)) →
          (∀ t < T, ∀ k : Fin m, ContinuousOn (fun x ↦ g t x k) X) →
          (∀ t < T, ∀ x ∈ X, subgrad t x ∈ Optimization.hilbertSubdiff (f t) x) →
          (∀ t < T, ∀ x ∈ X, ‖subgrad t x‖ ≤ G) →
          let dp' : DispatchParams := { dp with α₀ := dp.α₀ / s, γ₀ := dp.γ₀ / s }
          ∀ (xInit : Fin (scheduleNumExperts dp' T) → E), (∀ i, xInit i ∈ X) →
          ∀ (y : ℕ → E), (∀ t < T, y t ∈ X) → (∀ t < T, ∀ k : Fin m, g t (y t) k ≤ 0) →
            ocoRegret f (coordinatedDispatchDecision X dp' T subgrad g xInit) y T ≤
              C * s * ((T : ℝ) ^ dp.c * (1 + Optimization.pathLength y T) ^ (1 - dp.κ) +
                (T : ℝ) ^ (1 - dp.c) * (1 + Optimization.pathLength y T) ^ dp.κ) := by
  refine ⟨ocoScaleConst d dp, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro E _ _ X hXc hXn hXcv hdX m T hT G s hG hs hGs f sg g hgc hgct hsm hsb dp'
    xInit hx₀ y hym hyf
  exact ocoRegret_scaled_core hd dp hα₀ hβ₀ hγ₀ hc0 hc1 hκ0 hκc
    hXc hXn hXcv hdX hT hG hs hs le_rfl (by nlinarith) f sg g hgc hgct hsm hsb xInit hx₀ y hym hyf

end Papers.arxiv_2507_02636

end
