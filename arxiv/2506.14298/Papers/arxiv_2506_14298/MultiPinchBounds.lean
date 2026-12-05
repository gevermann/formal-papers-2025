module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.MultiPinchInnerBound
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Multiple-Pinch Uplink Capacity Inner and Outer Bounds (`arXiv:2506.14298`)

Inner and outer capacity bounds for the two-user uplink multiple-access channel (MAC) in a
multiple-pinch pinching-antenna system (PASS) with $N$ activated pinching antennas, covering
Section III-D-1:

1. **Element-wise alternating optimization and capacity inner bound** (re-exported from
   `MultiPinchInnerBound`): coordinate-update subproblem, uniform 1D grid search, exact and
   grid-search Algorithm 1 sweeps with monotone convergence and finite-step stabilization, and
   $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}$.
2. **Cauchy–Schwarz relaxation and capacity outer bound**: per-user channel gain maximizers
   $\mathbf{q}_k^\diamond$, Cauchy–Schwarz bound
   $\lvert h_k(\mathbf{q}) \rvert^2 \le \sum_{n=1}^N \frac{\eta}{d_k^2 + (x_k - q_n)^2}$,
   single-variable relaxation $f_\diamond(x)$ on $[x_1, x_2]$, repaired quintic stationary
   equation (with a compiling counterexample on the 28 GHz benchmark `asymBenchConfig` to the
   misprinted second denominator in Eq. (43)), critical-point attainment on
   $\mathcal{X}_\diamond \cup \{x_1, x_2\}$, outer bound
   $\mathcal{C}_{\mathrm{M}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$,
   and the bundled sandwich
   $\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}} \subseteq
   \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}
   \subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$.

All proofs use standard Lean axioms.

## Main declarations

- `maxGainBeamformer`, `maxGainBeamformer_def`, `normSq_effectiveChannel_le_maxGainBeamformer`,
  `perUserRate_le_maxGainBeamformer`, `normSq_effectiveChannel_le_sum_inv_sq`,
  `sumRateRelaxObj`, `sumRateRelaxObj_def`, `sumRateRelaxObj_le_clamp_Icc`,
  `sSup_sumRateRelaxObj_Icc_eq`, `sumRateRelaxDeriv`, `sumRateRelaxDeriv_def`,
  `hasDerivAt_sumRateRelaxObj`, `quinticStationaryPoly`, `quinticStationaryPoly_def`,
  `deriv_sumRateRelaxObj_eq_zero_iff`, `quintic_eq43_misprint_counterexample`,
  `criticalPointSet`, `criticalPointSet_def`, `relaxEvalSet`, `relaxEvalSet_def`,
  `sSup_sumRateRelaxObj_relaxEvalSet_eq_Icc`, `outerBoundSumRate`,
  `sumRateBound_le_outerBoundSumRate`, `uplinkOuterBound`, `uplinkOuterBound_def`,
  `mem_uplinkOuterBound_iff`, `uplinkCapacityRegion_subset_uplinkOuterBound`,
  `uplinkInnerBound_subset_capacity_subset_outerBound` (in `Papers.arxiv_2506_14298`).

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-D-1 (`\label{Per_User_Channel_Gain_Maximization}`, and line 497 sandwich):
  per-user gain
  maximizers, Cauchy–Schwarz relaxation, repaired quintic stationary equation, outer bound,
  and inner/outer capacity sandwich.

## Formalization notes

- Section III-D-1 (`Manuscript.tex` lines 478–483, Eq. (43)): in the cleared-denominator quintic
  equation for $\mathrm{d}f_\diamond(x)/\mathrm{d}x = 0$, the second term repeats
  $(d_2^2 + (x - x_2)^2)^2$ instead of $(d_1^2 + (x - x_1)^2)^2$. See
  `quintic_eq43_misprint_counterexample` and `deriv_sumRateRelaxObj_eq_zero_iff`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology
open Filter

/-! ### Capacity region outer bound and quintic relaxation (Section III-D-1) -/

/-- Existence of a feasible beamformer maximizing the effective channel gain
$\lvert h_k(\mathbf{q}) \rvert^2$ for user `k : Fin 2`. -/
theorem exists_max_normSq_effectiveChannel (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (k : Fin 2) :
    ∃ qOpt : Fin N → ℝ, IsFeasibleBeamformer c qOpt ∧
      IsMaxOn (fun q : Fin N → ℝ ↦ ‖effectiveChannel c q k‖ ^ 2)
        {q : Fin N → ℝ | IsFeasibleBeamformer c q} qOpt :=
  (isCompact_isFeasibleBeamformer c).exists_isMaxOn hne
    (continuous_normSq_effectiveChannel c hc.d_pos k).continuousOn

/-- Per-user effective channel gain maximizer
$\mathbf{q}_k^\diamond = \argmax_{\mathbf{q} \in \mathcal{P}} \lvert h_k(\mathbf{q}) \rvert^2$. -/
noncomputable def maxGainBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (k : Fin 2) : Fin N → ℝ :=
  (exists_max_normSq_effectiveChannel c hc hne k).choose

/-- Definitional unfolding of `maxGainBeamformer`. -/
lemma maxGainBeamformer_def (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (k : Fin 2) :
    maxGainBeamformer c hc hne k =
      (exists_max_normSq_effectiveChannel c hc hne k).choose := rfl

/-- `maxGainBeamformer` is feasible. -/
theorem isFeasibleBeamformer_maxGainBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (k : Fin 2) :
    IsFeasibleBeamformer c (maxGainBeamformer c hc hne k) :=
  (exists_max_normSq_effectiveChannel c hc hne k).choose_spec.1

/-- `maxGainBeamformer` maximizes $\lvert h_k(\mathbf{q}) \rvert^2$ over all feasible
beamformers. -/
theorem normSq_effectiveChannel_le_maxGainBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (k : Fin 2) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) :
    ‖effectiveChannel c q k‖ ^ 2 ≤
      ‖effectiveChannel c (maxGainBeamformer c hc hne k) k‖ ^ 2 :=
  (exists_max_normSq_effectiveChannel c hc hne k).choose_spec.2 hq

/-- `maxGainBeamformer` maximizes the per-user rate bound $r_k^{\mathrm{U}}(\mathbf{q})$ over
all feasible beamformers when $0 \le P_k$. -/
theorem perUserRate_le_maxGainBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {Pₖ : ℝ} (hPₖ : 0 ≤ Pₖ) (k : Fin 2) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) :
    perUserRate c Pₖ q k ≤ perUserRate c Pₖ (maxGainBeamformer c hc hne k) k := by
  rw [perUserRate_def, perUserRate_def]
  have hpos : 0 < 1 + Pₖ * ‖effectiveChannel c q k‖ ^ 2 / c.σSq := by
    have hnum : 0 ≤ Pₖ * ‖effectiveChannel c q k‖ ^ 2 := mul_nonneg hPₖ (sq_nonneg _)
    linarith [div_nonneg hnum hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  have hgain := normSq_effectiveChannel_le_maxGainBeamformer c hc hne k hq
  gcongr
  exact hc.σSq_pos.le

/-- Cauchy–Schwarz array gain inequality:
$\lvert h_k(\mathbf{q}) \rvert^2 \le \sum_{n=1}^N \frac{\eta}{d_k^2 + (x_k - q_n)^2}$. -/
theorem normSq_effectiveChannel_le_sum_inv_sq (c : WaveguideConfig) {N : ℕ}
    (hη : 0 ≤ c.η) (hd : 0 < c.d) (q : Fin N → ℝ) (k : Fin 2) :
    ‖effectiveChannel c q k‖ ^ 2 ≤
      ∑ n : Fin N, c.η / (c.lateralDistSq k + (c.userX k - q n) ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [effectiveChannel_def]
  · refine (normSq_effectiveChannel_le_arrayGainObjective c hη q k).trans ?_
    rw [arrayGainObjective_def]
    let f : Fin N → ℝ := fun n ↦ 1 / √(c.lateralDistSq k + (q n - c.userX k) ^ 2)
    have hcs : (∑ n : Fin N, f n) ^ 2 ≤ (N : ℝ) * ∑ n : Fin N, (f n) ^ 2 := by
      simpa using _root_.sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)
    have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
    have hlat : 0 < c.lateralDistSq k := c.lateralDistSq_pos_of_pos hd k
    calc
      (c.η / (N : ℝ)) * (∑ n : Fin N, f n) ^ 2
        ≤ (c.η / (N : ℝ)) * ((N : ℝ) * ∑ n : Fin N, (f n) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (div_nonneg hη (Nat.cast_nonneg N))
      _ = c.η * ∑ n : Fin N, (f n) ^ 2 := by
          field_simp [hN_ne]
      _ = ∑ n : Fin N, c.η / (c.lateralDistSq k + (c.userX k - q n) ^ 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          have hden : 0 < c.lateralDistSq k + (q n - c.userX k) ^ 2 := by positivity
          dsimp only [f]
          rw [div_pow, one_pow, Real.sq_sqrt hden.le, mul_one_div,
            show (q n - c.userX k) ^ 2 = (c.userX k - q n) ^ 2 by ring]

/-- Single-variable sum-rate relaxation objective
$f_\diamond(x) \triangleq \frac{P_1 \eta / \sigma^2}{d_1^2 + (x - x_1)^2} +
\frac{P_2 \eta / \sigma^2}{d_2^2 + (x - x_2)^2}$. -/
def sumRateRelaxObj (c : WaveguideConfig) (P₁ P₂ x : ℝ) : ℝ :=
  (P₁ * c.η / c.σSq) / (c.lateralDistSq 0 + (x - c.x₁) ^ 2) +
    (P₂ * c.η / c.σSq) / (c.lateralDistSq 1 + (x - c.x₂) ^ 2)

/-- Definitional unfolding of `sumRateRelaxObj`. -/
lemma sumRateRelaxObj_def (c : WaveguideConfig) (P₁ P₂ x : ℝ) :
    sumRateRelaxObj c P₁ P₂ x =
      (P₁ * c.η / c.σSq) / (c.lateralDistSq 0 + (x - c.x₁) ^ 2) +
        (P₂ * c.η / c.σSq) / (c.lateralDistSq 1 + (x - c.x₂) ^ 2) := rfl

/-- Nonnegativity of `sumRateRelaxObj` for nonnegative powers and admissible parameters. -/
lemma sumRateRelaxObj_nonneg (c : WaveguideConfig) (hc : c.IsAdmissible) {P₁ P₂ : ℝ}
    (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (x : ℝ) :
    0 ≤ sumRateRelaxObj c P₁ P₂ x := by
  have hd0 := c.lateralDistSq_pos_of_pos hc.d_pos 0
  have hd1 := c.lateralDistSq_pos_of_pos hc.d_pos 1
  rw [sumRateRelaxObj_def]
  exact add_nonneg
    (div_nonneg (div_nonneg (mul_nonneg hP₁ hc.η_pos.le) hc.σSq_pos.le) (by positivity))
    (div_nonneg (div_nonneg (mul_nonneg hP₂ hc.η_pos.le) hc.σSq_pos.le) (by positivity))

/-- Continuity of `sumRateRelaxObj` when $d > 0$. -/
lemma continuous_sumRateRelaxObj (c : WaveguideConfig) (hd : 0 < c.d) (P₁ P₂ : ℝ) :
    Continuous (sumRateRelaxObj c P₁ P₂) := by
  have hd0 := c.lateralDistSq_pos_of_pos hd 0
  have hd1 := c.lateralDistSq_pos_of_pos hd 1
  unfold sumRateRelaxObj
  refine Continuous.add ?_ ?_
  · refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun x ↦ (by positivity : 0 < c.lateralDistSq 0 + (x - c.x₁) ^ 2).ne'
  · refine continuous_const.div (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      fun x ↦ (by positivity : 0 < c.lateralDistSq 1 + (x - c.x₂) ^ 2).ne'

/-- Clamping any $x \in \mathbb{R}$ onto $[x_1, x_2]$ never decreases `sumRateRelaxObj`. -/
theorem sumRateRelaxObj_le_clamp_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (x : ℝ) :
    sumRateRelaxObj c P₁ P₂ x ≤ sumRateRelaxObj c P₁ P₂ (max c.x₁ (min c.x₂ x)) := by
  have hd0 := c.lateralDistSq_pos_of_pos hc.d_pos 0
  have hd1 := c.lateralDistSq_pos_of_pos hc.d_pos 1
  have hc1_nn : 0 ≤ P₁ * c.η / c.σSq := div_nonneg (mul_nonneg hP₁ hc.η_pos.le) hc.σSq_pos.le
  have hc2_nn : 0 ≤ P₂ * c.η / c.σSq := div_nonneg (mul_nonneg hP₂ hc.η_pos.le) hc.σSq_pos.le
  rcases lt_trichotomy x c.x₁ with hx_lt | rfl | hx_gt
  · have hclamp : max c.x₁ (min c.x₂ x) = c.x₁ := by
      rw [min_eq_right (hx_lt.le.trans hc.x₁_le_x₂), max_eq_left hx_lt.le]
    rw [hclamp, sumRateRelaxObj_def, sumRateRelaxObj_def]
    have hsq1 : (c.x₁ - c.x₁) ^ 2 ≤ (x - c.x₁) ^ 2 := by simp [sq_nonneg]
    have hsq2 : (c.x₁ - c.x₂) ^ 2 ≤ (x - c.x₂) ^ 2 := by
      nlinarith [hc.x₁_le_x₂]
    exact add_le_add
      (div_le_div_of_nonneg_left hc1_nn (by positivity) (by linarith))
      (div_le_div_of_nonneg_left hc2_nn (by positivity) (by linarith))
  · have hclamp : max c.x₁ (min c.x₂ c.x₁) = c.x₁ := by
      rw [min_eq_right hc.x₁_le_x₂, max_eq_left le_rfl]
    rw [hclamp]
  · rcases le_or_gt x c.x₂ with hx_le | hx_gt2
    · have hclamp : max c.x₁ (min c.x₂ x) = x := by
        rw [min_eq_right hx_le, max_eq_right hx_gt.le]
      rw [hclamp]
    · have hclamp : max c.x₁ (min c.x₂ x) = c.x₂ := by
        rw [min_eq_left hx_gt2.le, max_eq_right hc.x₁_le_x₂]
      rw [hclamp, sumRateRelaxObj_def, sumRateRelaxObj_def]
      have hsq1 : (c.x₂ - c.x₁) ^ 2 ≤ (x - c.x₁) ^ 2 := by
        nlinarith [hc.x₁_le_x₂]
      have hsq2 : (c.x₂ - c.x₂) ^ 2 ≤ (x - c.x₂) ^ 2 := by simp [sq_nonneg]
      exact add_le_add
        (div_le_div_of_nonneg_left hc1_nn (by positivity) (by linarith))
        (div_le_div_of_nonneg_left hc2_nn (by positivity) (by linarith))

/-- Interval reduction $\max_{x \in [q_0, q_{\max}]} f_\diamond(x) =
\max_{x \in [x_1, x_2]} f_\diamond(x)$. -/
theorem sSup_sumRateRelaxObj_Icc_eq (c : WaveguideConfig) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.q₀ c.qₘₐₓ) =
      sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) := by
  have hsub : Set.Icc c.x₁ c.x₂ ⊆ Set.Icc c.q₀ c.qₘₐₓ :=
    Set.Icc_subset_Icc hc.q₀_le_x₁ hc.x₂_le_qₘₐₓ
  have hne_x : (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂).Nonempty :=
    ⟨sumRateRelaxObj c P₁ P₂ c.x₁, c.x₁, ⟨le_rfl, hc.x₁_le_x₂⟩, rfl⟩
  have hbdd_q : BddAbove (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.q₀ c.qₘₐₓ) :=
    ((isCompact_Icc.image_of_continuousOn
      (continuous_sumRateRelaxObj c hc.d_pos P₁ P₂).continuousOn)).bddAbove
  have hbdd_x : BddAbove (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) :=
    hbdd_q.mono (Set.image_mono hsub)
  refine le_antisymm ?_ (csSup_le_csSup hbdd_q hne_x (Set.image_mono hsub))
  have hne_q : (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.q₀ c.qₘₐₓ).Nonempty :=
    hne_x.mono (Set.image_mono hsub)
  refine csSup_le hne_q ?_
  rintro _ ⟨x, _, rfl⟩
  have hclamp_mem : max c.x₁ (min c.x₂ x) ∈ Set.Icc c.x₁ c.x₂ := by
    rw [Set.mem_Icc]
    refine ⟨le_max_left _ _, max_le hc.x₁_le_x₂ (min_le_left _ _)⟩
  exact (sumRateRelaxObj_le_clamp_Icc c hc hP₁ hP₂ x).trans
    (le_csSup hbdd_x ⟨_, hclamp_mem, rfl⟩)

/-- Analytic derivative of `sumRateRelaxObj`:
$\frac{\mathrm{d} f_\diamond(x)}{\mathrm{d} x} =
\frac{(-2 P_1 \eta / \sigma^2)(x - x_1)}{(d_1^2 + (x - x_1)^2)^2} +
\frac{(-2 P_2 \eta / \sigma^2)(x - x_2)}{(d_2^2 + (x - x_2)^2)^2}$. -/
def sumRateRelaxDeriv (c : WaveguideConfig) (P₁ P₂ x : ℝ) : ℝ :=
  ((-2 * P₁ * c.η / c.σSq) * (x - c.x₁)) / (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 +
    ((-2 * P₂ * c.η / c.σSq) * (x - c.x₂)) / (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2

/-- Definitional unfolding of `sumRateRelaxDeriv`. -/
lemma sumRateRelaxDeriv_def (c : WaveguideConfig) (P₁ P₂ x : ℝ) :
    sumRateRelaxDeriv c P₁ P₂ x =
      ((-2 * P₁ * c.η / c.σSq) * (x - c.x₁)) / (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 +
        ((-2 * P₂ * c.η / c.σSq) * (x - c.x₂)) / (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 := rfl

private lemma hasDerivAt_inv_quad (A D x₀ x : ℝ) (hD : 0 < D) :
    HasDerivAt (fun t : ℝ ↦ A / (D + (t - x₀) ^ 2))
      ((-2 * A * (x - x₀)) / (D + (x - x₀) ^ 2) ^ 2) x := by
  have hg : HasDerivAt (fun t : ℝ ↦ D + (t - x₀) ^ 2) (0 + 2 * (x - x₀) ^ 1 * 1) x :=
    (hasDerivAt_const x D).add (((hasDerivAt_id x).sub_const x₀).pow 2)
  have hne : D + (x - x₀) ^ 2 ≠ 0 := (by positivity : 0 < D + (x - x₀) ^ 2).ne'
  refine ((hasDerivAt_const x A).div hg hne).congr_deriv ?_
  ring

/-- `sumRateRelaxObj` has derivative `sumRateRelaxDeriv` at every $x \in \mathbb{R}$. -/
theorem hasDerivAt_sumRateRelaxObj (c : WaveguideConfig) (hd : 0 < c.d) (P₁ P₂ x : ℝ) :
    HasDerivAt (sumRateRelaxObj c P₁ P₂) (sumRateRelaxDeriv c P₁ P₂ x) x := by
  unfold sumRateRelaxObj sumRateRelaxDeriv
  refine ((hasDerivAt_inv_quad (P₁ * c.η / c.σSq) (c.lateralDistSq 0) c.x₁ x
      (c.lateralDistSq_pos_of_pos hd 0)).add
    (hasDerivAt_inv_quad (P₂ * c.η / c.σSq) (c.lateralDistSq 1) c.x₂ x
      (c.lateralDistSq_pos_of_pos hd 1))).congr_deriv ?_
  ring

/-- Exact `deriv` formula for `sumRateRelaxObj`. -/
theorem deriv_sumRateRelaxObj (c : WaveguideConfig) (hd : 0 < c.d) (P₁ P₂ x : ℝ) :
    deriv (sumRateRelaxObj c P₁ P₂) x = sumRateRelaxDeriv c P₁ P₂ x :=
  (hasDerivAt_sumRateRelaxObj c hd P₁ P₂ x).deriv

/-- Repaired quintic stationary polynomial for $\mathrm{d}f_\diamond(x)/\mathrm{d}x = 0$:
$P_1 (x - x_1)(d_2^2 + (x - x_2)^2)^2 + P_2 (x - x_2)(d_1^2 + (x - x_1)^2)^2$. -/
def quinticStationaryPoly (c : WaveguideConfig) (P₁ P₂ x : ℝ) : ℝ :=
  P₁ * (x - c.x₁) * (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 +
    P₂ * (x - c.x₂) * (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2

/-- Definitional unfolding of `quinticStationaryPoly`. -/
lemma quinticStationaryPoly_def (c : WaveguideConfig) (P₁ P₂ x : ℝ) :
    quinticStationaryPoly c P₁ P₂ x =
      P₁ * (x - c.x₁) * (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 +
        P₂ * (x - c.x₂) * (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 := rfl

/-- For every admissible configuration, `deriv (sumRateRelaxObj c P₁ P₂) x = 0` holds if and
only if the repaired quintic stationary polynomial `quinticStationaryPoly c P₁ P₂ x` vanishes. -/
theorem deriv_sumRateRelaxObj_eq_zero_iff (c : WaveguideConfig) (hc : c.IsAdmissible)
    (P₁ P₂ x : ℝ) :
    deriv (sumRateRelaxObj c P₁ P₂) x = 0 ↔ quinticStationaryPoly c P₁ P₂ x = 0 := by
  rw [deriv_sumRateRelaxObj c hc.d_pos P₁ P₂ x, sumRateRelaxDeriv_def]
  have hd0 := c.lateralDistSq_pos_of_pos hc.d_pos 0
  have hd1 := c.lateralDistSq_pos_of_pos hc.d_pos 1
  have hden0 : (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 ≠ 0 := by positivity
  have hden1 : (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 ≠ 0 := by positivity
  have hσ : c.σSq ≠ 0 := hc.σSq_pos.ne'
  have hfac : -2 * c.η / c.σSq ≠ 0 := by
    apply div_ne_zero _ hσ
    linarith [hc.η_pos]
  have hid :
      ((-2 * P₁ * c.η / c.σSq) * (x - c.x₁)) / (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 +
        ((-2 * P₂ * c.η / c.σSq) * (x - c.x₂)) / (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 =
      (-2 * c.η / c.σSq) * quinticStationaryPoly c P₁ P₂ x /
        ((c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 *
          (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2) := by
    rw [quinticStationaryPoly_def]
    field_simp [hden0, hden1, hσ]
    ring
  rw [hid, div_eq_zero_iff, mul_eq_zero]
  have hprod : (c.lateralDistSq 0 + (x - c.x₁) ^ 2) ^ 2 *
      (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 ≠ 0 := mul_ne_zero hden0 hden1
  tauto

/-- Compiling counterexample on the physically exact 28 GHz configuration `asymBenchConfig`
($4 \eta k_0^2 = 1$, $\lambda_{\mathrm{g}} < 2\pi / k_0$) showing that repeating
$(d_2^2 + (x - x_2)^2)^2$ in both terms of Eq. (43) causes the polynomial to vanish at
$x = 5 \in [x_1, x_2] = [4, 6]$ even though $\mathrm{d}f_\diamond(5)/\mathrm{d}x \ne 0$ and the
repaired quintic polynomial `quinticStationaryPoly` equals $75 \ne 0$. -/
theorem quintic_eq43_misprint_counterexample :
    ∃ (c : WaveguideConfig) (P₁ P₂ x : ℝ),
      c.IsAdmissible ∧ 4 * c.η * c.k₀ ^ 2 = 1 ∧ c.lamG < 2 * Real.pi / c.k₀ ∧
      0 < P₁ ∧ 0 < P₂ ∧ x ∈ Set.Icc c.x₁ c.x₂ ∧
      P₁ * (x - c.x₁) * (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 +
        P₂ * (x - c.x₂) * (c.lateralDistSq 1 + (x - c.x₂) ^ 2) ^ 2 = 0 ∧
      deriv (sumRateRelaxObj c P₁ P₂) x ≠ 0 ∧
      quinticStationaryPoly c P₁ P₂ x ≠ 0 := by
  have hc := asymBenchConfig_isAdmissible
  have hx₁ : asymBenchConfig.x₁ = 4 := by rw [asymBenchConfig_def]
  have hx₂ : asymBenchConfig.x₂ = 6 := by rw [asymBenchConfig_def]
  have hlat0 : asymBenchConfig.lateralDistSq 0 = 10 := by
    rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_zero, asymBenchConfig_def]
    norm_num
  have hlat1 : asymBenchConfig.lateralDistSq 1 = 13 := by
    rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_one, asymBenchConfig_def]
    norm_num
  have hpoly : quinticStationaryPoly asymBenchConfig 1 1 5 ≠ 0 := by
    rw [quinticStationaryPoly_def, hlat0, hlat1, hx₁, hx₂]
    norm_num
  refine ⟨asymBenchConfig, 1, 1, 5, hc, ?_, ?_, zero_lt_one, zero_lt_one,
    ⟨by rw [hx₁]; norm_num, by rw [hx₂]; norm_num⟩, ?_,
    mt (deriv_sumRateRelaxObj_eq_zero_iff asymBenchConfig hc 1 1 5).mp hpoly, hpoly⟩
  · rw [asymBenchConfig_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    ring
  · rw [asymBenchConfig_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlam : 2 * Real.pi / (2 * Real.pi / (3 / 280 : ℝ)) = 3 / 280 := by field_simp [hpi]
    rw [hlam]
    norm_num
  · rw [hlat1, hx₁, hx₂]
    norm_num

/-- Set $\mathcal{X}_\diamond$ of critical points of $f_\diamond(x)$ inside $[x_1, x_2]$. -/
def criticalPointSet (c : WaveguideConfig) (P₁ P₂ : ℝ) : Set ℝ :=
  {x ∈ Set.Icc c.x₁ c.x₂ | deriv (sumRateRelaxObj c P₁ P₂) x = 0}

/-- Definitional unfolding of `criticalPointSet`. -/
lemma criticalPointSet_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    criticalPointSet c P₁ P₂ =
      {x ∈ Set.Icc c.x₁ c.x₂ | deriv (sumRateRelaxObj c P₁ P₂) x = 0} := rfl

/-- Candidate set $\mathcal{X}_\diamond \cup \{x_1, x_2\}$ for maximizing $f_\diamond(x)$
on $[x_1, x_2]$. -/
def relaxEvalSet (c : WaveguideConfig) (P₁ P₂ : ℝ) : Set ℝ :=
  criticalPointSet c P₁ P₂ ∪ {c.x₁, c.x₂}

/-- Definitional unfolding of `relaxEvalSet`. -/
lemma relaxEvalSet_def (c : WaveguideConfig) (P₁ P₂ : ℝ) :
    relaxEvalSet c P₁ P₂ = criticalPointSet c P₁ P₂ ∪ {c.x₁, c.x₂} := rfl

/-- By continuity of $f_\diamond$ on $[x_1, x_2]$ and Fermat's theorem on interior local
extrema, $\max_{x \in \mathcal{X}_\diamond \cup \{x_1, x_2\}} f_\diamond(x) =
\max_{x \in [x_1, x_2]} f_\diamond(x)$. -/
theorem sSup_sumRateRelaxObj_relaxEvalSet_eq_Icc (c : WaveguideConfig) (hc : c.IsAdmissible)
    (P₁ P₂ : ℝ) :
    sSup (sumRateRelaxObj c P₁ P₂ '' relaxEvalSet c P₁ P₂) =
      sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) := by
  have hsub : relaxEvalSet c P₁ P₂ ⊆ Set.Icc c.x₁ c.x₂ := by
    intro x hx
    rcases hx with ⟨hxIcc, _⟩ | rfl | rfl
    · exact hxIcc
    · exact ⟨le_rfl, hc.x₁_le_x₂⟩
    · exact ⟨hc.x₁_le_x₂, le_rfl⟩
  have hne_Icc : (Set.Icc c.x₁ c.x₂).Nonempty := ⟨c.x₁, le_rfl, hc.x₁_le_x₂⟩
  have hcont : ContinuousOn (sumRateRelaxObj c P₁ P₂) (Set.Icc c.x₁ c.x₂) :=
    (continuous_sumRateRelaxObj c hc.d_pos P₁ P₂).continuousOn
  have hbdd_Icc : BddAbove (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hbdd_eval : BddAbove (sumRateRelaxObj c P₁ P₂ '' relaxEvalSet c P₁ P₂) :=
    hbdd_Icc.mono (Set.image_mono hsub)
  have hne_eval : (sumRateRelaxObj c P₁ P₂ '' relaxEvalSet c P₁ P₂).Nonempty :=
    ⟨sumRateRelaxObj c P₁ P₂ c.x₁, c.x₁, Or.inr (Or.inl rfl), rfl⟩
  refine le_antisymm (csSup_le_csSup hbdd_Icc hne_eval (Set.image_mono hsub)) ?_
  obtain ⟨xOpt, hxOpt, hmax⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont
  have hxOpt_eval : xOpt ∈ relaxEvalSet c P₁ P₂ := by
    rcases hxOpt.1.eq_or_lt with h1 | h1
    · exact Or.inr (Or.inl h1.symm)
    · rcases hxOpt.2.eq_or_lt with h2 | h2
      · exact Or.inr (Or.inr h2)
      · have hlocal : IsLocalMax (sumRateRelaxObj c P₁ P₂) xOpt :=
          Filter.eventually_of_mem (Icc_mem_nhds h1 h2) fun y hy ↦ hmax hy
        have hderiv : deriv (sumRateRelaxObj c P₁ P₂) xOpt = 0 := by
          rw [deriv_sumRateRelaxObj c hc.d_pos]
          exact hlocal.hasDerivAt_eq_zero (hasDerivAt_sumRateRelaxObj c hc.d_pos P₁ P₂ xOpt)
        exact Or.inl ⟨hxOpt, hderiv⟩
  refine csSup_le ⟨sumRateRelaxObj c P₁ P₂ xOpt, xOpt, hxOpt, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (hmax hx).trans (le_csSup hbdd_eval ⟨xOpt, hxOpt_eval, rfl⟩)

/-- Sum-rate upper bound $r_\diamond^{\mathrm{U}} \triangleq \log_2(1 + N \max_{x \in
\mathcal{X}_\diamond \cup \{x_1, x_2\}} f_\diamond(x))$. -/
def outerBoundSumRate (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) : ℝ :=
  Real.logb 2 (1 + (N : ℝ) * sSup (sumRateRelaxObj c P₁ P₂ '' relaxEvalSet c P₁ P₂))

/-- Definitional unfolding of `outerBoundSumRate`. -/
lemma outerBoundSumRate_def (c : WaveguideConfig) (N : ℕ) (P₁ P₂ : ℝ) :
    outerBoundSumRate c N P₁ P₂ =
      Real.logb 2 (1 + (N : ℝ) * sSup (sumRateRelaxObj c P₁ P₂ '' relaxEvalSet c P₁ P₂)) := rfl

/-- Sum-rate upper bound $r_{1,2}^{\mathrm{U}}(\mathbf{q}) \le r_\diamond^{\mathrm{U}}$
for every beamformer `q : Fin N → ℝ`. -/
theorem sumRateBound_le_outerBoundSumRate (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (q : Fin N → ℝ) :
    sumRateBound c P₁ P₂ q ≤ outerBoundSumRate c N P₁ P₂ := by
  rw [sumRateBound_def, outerBoundSumRate_def, sSup_sumRateRelaxObj_relaxEvalSet_eq_Icc c hc]
  have hpos : 0 < 1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 +
      P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
    have hnum : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
      add_nonneg (mul_nonneg hP₁ (sq_nonneg _)) (mul_nonneg hP₂ (sq_nonneg _))
    linarith [div_nonneg hnum hc.σSq_pos.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  have hbdd_Icc : BddAbove (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) :=
    (isCompact_Icc.image_of_continuousOn
      (continuous_sumRateRelaxObj c hc.d_pos P₁ P₂).continuousOn).bddAbove
  have hch0 := normSq_effectiveChannel_le_sum_inv_sq c hc.η_pos.le hc.d_pos q 0
  have hch1 := normSq_effectiveChannel_le_sum_inv_sq c hc.η_pos.le hc.d_pos q 1
  have hsum_le : (P₁ * ‖effectiveChannel c q 0‖ ^ 2 +
      P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq ≤ ∑ n : Fin N, sumRateRelaxObj c P₁ P₂ (q n) := by
    calc
      (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq
        ≤ (P₁ * (∑ n : Fin N, c.η / (c.lateralDistSq 0 + (c.userX 0 - q n) ^ 2)) +
            P₂ * (∑ n : Fin N, c.η / (c.lateralDistSq 1 + (c.userX 1 - q n) ^ 2))) / c.σSq := by
          gcongr
          exact hc.σSq_pos.le
      _ = ∑ n : Fin N, sumRateRelaxObj c P₁ P₂ (q n) := by
          rw [add_div, Finset.mul_sum, Finset.mul_sum,
            Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [sumRateRelaxObj_def, WaveguideConfig.userX_zero, WaveguideConfig.userX_one]
          have hsq0 : (c.x₁ - q n) ^ 2 = (q n - c.x₁) ^ 2 := by ring
          have hsq1 : (c.x₂ - q n) ^ 2 = (q n - c.x₂) ^ 2 := by ring
          rw [hsq0, hsq1]
          ring
  have hterm_le : ∀ n : Fin N, sumRateRelaxObj c P₁ P₂ (q n) ≤
      sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) := by
    intro n
    have hclamp_mem : max c.x₁ (min c.x₂ (q n)) ∈ Set.Icc c.x₁ c.x₂ :=
      ⟨le_max_left _ _, max_le hc.x₁_le_x₂ (min_le_left _ _)⟩
    exact (sumRateRelaxObj_le_clamp_Icc c hc hP₁ hP₂ (q n)).trans
      (le_csSup hbdd_Icc ⟨_, hclamp_mem, rfl⟩)
  have hcard_le : ∑ n : Fin N, sumRateRelaxObj c P₁ P₂ (q n) ≤
      (N : ℝ) * sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) := by
    calc
      ∑ n : Fin N, sumRateRelaxObj c P₁ P₂ (q n)
        ≤ ∑ _n : Fin N, sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
      _ = (N : ℝ) * sSup (sumRateRelaxObj c P₁ P₂ '' Set.Icc c.x₁ c.x₂) := by simp
  linarith

/-- Multiple-pinch uplink capacity region outer bound
$\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$ constructed from per-user maximum-gain
rates and the Cauchy–Schwarz sum-rate upper bound $r_\diamond^{\mathrm{U}}$. -/
def uplinkOuterBound (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) : Set (ℝ × ℝ) :=
  {r : ℝ × ℝ | 0 ≤ r.1 ∧ r.1 ≤ perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0 ∧
    0 ≤ r.2 ∧ r.2 ≤ perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1 ∧
    r.1 + r.2 ≤ outerBoundSumRate c N P₁ P₂}

/-- Definitional unfolding of `uplinkOuterBound`. -/
lemma uplinkOuterBound_def (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) :
    uplinkOuterBound c N hc hne P₁ P₂ =
      {r : ℝ × ℝ | 0 ≤ r.1 ∧ r.1 ≤ perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0 ∧
        0 ≤ r.2 ∧ r.2 ≤ perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1 ∧
        r.1 + r.2 ≤ outerBoundSumRate c N P₁ P₂} := rfl

/-- Membership characterization for `uplinkOuterBound`. -/
@[simp, grind =] theorem mem_uplinkOuterBound_iff (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ)
    (r : ℝ × ℝ) :
    r ∈ uplinkOuterBound c N hc hne P₁ P₂ ↔
      0 ≤ r.1 ∧ r.1 ≤ perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0 ∧
        0 ≤ r.2 ∧ r.2 ≤ perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1 ∧
        r.1 + r.2 ≤ outerBoundSumRate c N P₁ P₂ := Iff.rfl

/-- Convexity of the uplink capacity outer bound
$\mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$. -/
theorem convex_uplinkOuterBound (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) (P₁ P₂ : ℝ) :
    Convex ℝ (uplinkOuterBound c N hc hne P₁ P₂) := by
  intro x hx y hy a b ha hb hab
  simp only [mem_uplinkOuterBound_iff, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy ⊢
  refine ⟨by nlinarith, ?_, by nlinarith, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hx.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.1 hb
    have hsum : (a + b) * perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0 =
        perUserRate c P₁ (maxGainBeamformer c hc hne 0) 0 := by rw [hab, one_mul]
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hx.2.2.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.1 hb
    have hsum : (a + b) * perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1 =
        perUserRate c P₂ (maxGainBeamformer c hc hne 1) 1 := by rw [hab, one_mul]
    nlinarith
  · have h1 := mul_le_mul_of_nonneg_left hx.2.2.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hy.2.2.2.2 hb
    have hsum : (a + b) * outerBoundSumRate c N P₁ P₂ =
        outerBoundSumRate c N P₁ P₂ := by rw [hab, one_mul]
    nlinarith

/-- Capacity region outer bound theorem:
$\mathcal{C}_{\mathrm{M}}^{\mathrm{U}} \subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$
(valid for any $N \ge 1$ with nonempty feasible beamformer set, including $N = 1$). -/
theorem uplinkCapacityRegion_subset_uplinkOuterBound (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    uplinkCapacityRegion c N P₁ P₂ ⊆ uplinkOuterBound c N hc hne P₁ P₂ := by
  rw [uplinkCapacityRegion_def]
  refine convexHull_min ?_ (convex_uplinkOuterBound c N hc hne P₁ P₂)
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
  rcases hr with ⟨q, hq, hrq⟩
  rw [mem_uplinkSpecificCapacityRegion_iff] at hrq
  exact ⟨hrq.1, hrq.2.2.1.trans (perUserRate_le_maxGainBeamformer c hc hne hP₁ 0 hq),
    hrq.2.1, hrq.2.2.2.1.trans (perUserRate_le_maxGainBeamformer c hc hne hP₂ 1 hq),
    hrq.2.2.2.2.trans (sumRateBound_le_outerBoundSumRate c hc hP₁ hP₂ q)⟩

/-- Bundled capacity region inner-and-outer bound sandwich:
$\mathcal{C}_{\mathrm{M},\mathrm{IB}}^{\mathrm{U}} \subseteq \mathcal{C}_{\mathrm{M}}^{\mathrm{U}}
\subseteq \mathcal{C}_{\mathrm{M},\mathrm{OB}}^{\mathrm{U}}$. -/
theorem uplinkInnerBound_subset_capacity_subset_outerBound (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (qIB : DecodingOrder → ℝ → (Fin N → ℝ))
    (hqIB : ∀ ord : DecodingOrder, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsFeasibleBeamformer c (qIB ord α)) :
    uplinkInnerBoundOfBeamformers c P₁ P₂ qIB ⊆ uplinkCapacityRegion c N P₁ P₂ ∧
      uplinkCapacityRegion c N P₁ P₂ ⊆ uplinkOuterBound c N hc hne P₁ P₂ :=
  ⟨uplinkInnerBoundOfBeamformers_subset_uplinkCapacityRegion c hP₁ hP₂ hc.σSq_pos qIB hqIB,
    uplinkCapacityRegion_subset_uplinkOuterBound c N hc hne hP₁ hP₂⟩

end Papers.arxiv_2506_14298

end
