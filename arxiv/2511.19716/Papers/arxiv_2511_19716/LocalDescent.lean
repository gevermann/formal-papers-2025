module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19716.LocalStochasticAssumptions

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Optimization.Convex.WeightedInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Local Basin Survival-Probability and Conditional One-Step Contraction Engines

This module establishes the two core stochastic analysis engines underlying the finite-horizon
local basin convergence and stability theorems for preconditioned stochastic gradient descent
(PSGD) on `EuclideanSpace ℝ ι`:

1. **Finite-horizon basin-stability engine (`psgd_local_basin_survival_prob_ge`)**: lower bound on
   `P.real (survivalEvent M U r F w T)` for general stepsize sequences via adapted sub-barrier
   prefix stopping indicators and `quadratic_upper_nonneg_of_lt_barrier`, avoiding conditioning
   non-adapted full-horizon overshoot events on `sampleFiltration` and requiring zero extra
   measurability or integrability assumptions on `F` outside the local basin.
2. **Conditional survival-event one-step contraction (`psgd_local_cond_survival_gap_step_le`)**:
   one-step expected optimality-gap contraction under
   `ProbabilityTheory.cond P (survivalEvent M U r F w T)` using `metricBasin`-indicator
   measurability and boundedness.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».psgd_local_basin_survival_prob_ge`
- `Papers.«arxiv-2511.19716».psgd_local_cond_survival_gap_step_le`

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{thm:3rdmainthm}`, `\label{thm:4thmainthm}` basin-stability and conditional one-step
  contraction proofs (lines 1454–1604, 1616–1743): `psgd_local_basin_survival_prob_ge`,
  `psgd_local_cond_survival_gap_step_le`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### Section 1: Local Measurability, Gradient Continuity, and Conditional Expectation Helpers -/

section Helpers

private lemma measurable_indicator_of_continuousOn {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [Zero β]
    {s V : Set α} {f : α → β}
    (hsV : s ⊆ V) (hs : MeasurableSet s) (hV : IsOpen V) (hf : ContinuousOn f V) :
    Measurable (s.indicator f) := by
  rw [BorelSpace.measurable_eq (α := β)]
  refine measurable_generateFrom fun W hW ↦ ?_
  have hsW : MeasurableSet (s ∩ f ⁻¹' W) := by
    have heq : s ∩ f ⁻¹' W = s ∩ (V ∩ f ⁻¹' W) :=
      Set.ext fun x ↦ ⟨fun ⟨hxs, hfx⟩ ↦ ⟨hxs, hsV hxs, hfx⟩, fun ⟨hxs, _, hfx⟩ ↦ ⟨hxs, hfx⟩⟩
    exact heq ▸ hs.inter (hf.isOpen_inter_preimage hV hW).measurableSet
  by_cases h0 : (0 : β) ∈ W
  · have hpre : s.indicator f ⁻¹' W = (s ∩ f ⁻¹' W) ∪ sᶜ := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    exact hpre ▸ hsW.union hs.compl
  · have hpre : s.indicator f ⁻¹' W = s ∩ f ⁻¹' W := by
      ext x; by_cases hx : x ∈ s <;> simp [hx, h0]
    exact hpre ▸ hsW

private lemma continuousOn_gradient_of_hasLocalMLipschitzGradOn {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hL : HasLocalMLipschitzGradOn M V L F) :
    ContinuousOn (gradient F) V := by
  let C : ℝ≥0 := Real.toNNReal (Real.sqrt (‖(M⁻¹)⁻¹‖ * L ^ 2 * ‖M‖))
  refine (LipschitzOnWith.of_dist_le_mul (K := C) fun x hx y hy ↦ ?_).continuousOn
  rw [dist_eq_norm, dist_eq_norm]
  have h1 := Matrix.norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq hM.inv
    (gradient F x - gradient F y)
  have h2_sq : Matrix.weightedNorm M⁻¹ (gradient F x - gradient F y) ^ 2 ≤
      L ^ 2 * Matrix.weightedNorm M (x - y) ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hL.weightedNorm_sub_le hx hy) 2
  have h3 := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hM.posSemidef (x - y)
  have hsq : ‖gradient F x - gradient F y‖ ^ 2 ≤ (‖(M⁻¹)⁻¹‖ * L ^ 2 * ‖M‖) * ‖x - y‖ ^ 2 :=
    (h1.trans (mul_le_mul_of_nonneg_left
      (h2_sq.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg L))) (norm_nonneg _))).trans_eq
      (by ring)
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at hsqrt
  simpa only [C, Real.coe_toNNReal _ (Real.sqrt_nonneg _)] using hsqrt

private lemma measurable_indicator_metricBasin_sub_localMinVal {ι : Type*} [Fintype ι]
    [DecidableEq ι] {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hS : (localMinSet U F).Nonempty)
    (hNr_V : metricBasin M (localMinSet U F) r ⊆ V) (hL : HasLocalMLipschitzGradOn M V L F) :
    Measurable ((metricBasin M (localMinSet U F) r).indicator (fun x ↦ F x - localMinVal U F)) :=
  measurable_indicator_of_continuousOn hNr_V (measurableSet_metricBasin hS hM.posSemidef r)
    hL.isOpen (hL.continuousOn_F.sub continuousOn_const)

private lemma measurable_indicator_metricBasin_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty)
    (hNr_V : metricBasin M (localMinSet U F) r ⊆ V) (hL : HasLocalMLipschitzGradOn M V L F) :
    Measurable ((metricBasin M (localMinSet U F) r).indicator (gradient F)) :=
  measurable_indicator_of_continuousOn hNr_V (measurableSet_metricBasin hS hM.posSemidef r)
    hL.isOpen (continuousOn_gradient_of_hasLocalMLipschitzGradOn hM hL)

private lemma norm_indicator_metricBasin_gradient_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r L : ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    (hM : M.PosDef) (hS : (localMinSet U F).Nonempty) (hr : 0 ≤ r)
    (hNr_V : metricBasin M (localMinSet U F) r ⊆ V) (hVU : V ⊆ U)
    (hL : HasLocalMLipschitzGradOn M V L F) (x : EuclideanSpace ℝ ι) :
    ‖(metricBasin M (localMinSet U F) r).indicator (gradient F) x‖ ≤
      Real.sqrt ‖(M⁻¹)⁻¹‖ * (L * r) := by
  have hL_nn : 0 ≤ L * r := mul_nonneg hL.pos.le hr
  by_cases hx : x ∈ metricBasin M (localMinSet U F) r
  · rw [Set.indicator_of_mem hx]
    have h1 := Matrix.norm_sq_le_l2_opNorm_inv_mul_weightedNorm_sq hM.inv (gradient F x)
    have h2 := (hL.weightedNorm_inv_grad_le_of_mem_metricBasin hS hr hNr_V hVU hx).2
    have hsq : ‖gradient F x‖ ^ 2 ≤ ‖(M⁻¹)⁻¹‖ * (L * r) ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) h2 2) (norm_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq hL_nn] at hsqrt
  · rw [Set.indicator_of_notMem hx, norm_zero]; positivity

private lemma integrable_sum_finset {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
        ext1 ω; simp [Finset.sum_insert ha]
      exact hfn ▸ (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma condExp_sum_finset {ι Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, μ[f i | m] ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Filter.EventuallyEq.of_eq condExp_zero
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have hf_s : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hfn : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
        ext1 ω; simp [Finset.sum_insert ha]
      rw [hfn]
      filter_upwards [condExp_add h1 (integrable_sum_finset s hf_s) m, ih hf_s] with ω hadd hsum
      simp [Finset.sum_insert ha, hadd, hsum]

private lemma integrable_and_condExp_weightedInner_of_measurable_bdd
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι] {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (hm : m ≤ mΩ)
    (W : Matrix ι ι ℝ) {U Z : Ω → EuclideanSpace ℝ ι} {C : ℝ}
    (hU_meas : Measurable[m] U) (hU_bdd : ∀ ω, ‖U ω‖ ≤ C) (hZ_int : Integrable Z μ) :
    Integrable (fun ω ↦ Matrix.weightedInner W (U ω) (Z ω)) μ ∧
      μ[fun ω ↦ Matrix.weightedInner W (U ω) (Z ω) | m] =ᵐ[μ]
        fun ω ↦ Matrix.weightedInner W (U ω) (μ[Z | m] ω) := by
  let T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) W
  let V : Ω → EuclideanSpace ℝ ι := fun ω ↦ T (Z ω)
  have hV_int : Integrable V μ := T.integrable_comp hZ_int
  have hT_ce : (fun ω ↦ T (μ[Z | m] ω)) =ᵐ[μ] μ[V | m] := T.comp_condExp_comm hZ_int
  let π (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
  have hpt_sum (u v : EuclideanSpace ℝ ι) : ⟪u, v⟫_ℝ = ∑ i : ι, π i u * π i v := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [π, mul_comm]
  have hfn_eq : (fun ω ↦ Matrix.weightedInner W (U ω) (Z ω)) =
      fun ω ↦ ∑ i ∈ Finset.univ, π i (U ω) * π i (V ω) := by
    ext1 ω; rw [Matrix.weightedInner_def, ← Matrix.toEuclideanCLM_apply, hpt_sum]
  have hu_sm (i : ι) : StronglyMeasurable[m] (fun ω ↦ π i (U ω)) :=
    ((π i).continuous.measurable.comp hU_meas).stronglyMeasurable
  have hv_int (i : ι) : Integrable (fun ω ↦ π i (V ω)) μ := (π i).integrable_comp hV_int
  have huv_int (i : ι) : Integrable (fun ω ↦ π i (U ω) * π i (V ω)) μ := by
    refine ((hv_int i).norm.const_mul (‖π i‖ * max C 0)).mono'
      (((hu_sm i).mono hm).aestronglyMeasurable.mul (hv_int i).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul]
    have h1 : ‖π i (U ω)‖ ≤ ‖π i‖ * max C 0 :=
      ((π i).le_opNorm (U ω)).trans
        (mul_le_mul_of_nonneg_left ((hU_bdd ω).trans (le_max_left C 0)) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (π i (V ω)))
  refine ⟨hfn_eq ▸ integrable_sum_finset Finset.univ (fun i _ ↦ huv_int i), ?_⟩
  have hce_coord (i : ι) :
      μ[fun ω ↦ π i (U ω) * π i (V ω) | m] =ᵐ[μ] fun ω ↦ π i (U ω) * π i (μ[V | m] ω) := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hu_sm i) (huv_int i) (hv_int i),
      (π i).comp_condExp_comm hV_int (m := m)] with ω h1 h2
    change μ[((fun ω' ↦ π i (U ω')) * fun ω' ↦ π i (V ω')) | m] ω = _
    have h2' : μ[fun ω' ↦ π i (V ω') | m] ω = π i (μ[V | m] ω) := h2.symm
    rw [h1, Pi.mul_apply, h2']
  have hall_coord : ∀ᵐ ω ∂μ, ∀ i ∈ (Finset.univ : Finset ι),
      μ[fun ω' ↦ π i (U ω') * π i (V ω') | m] ω = π i (U ω) * π i (μ[V | m] ω) :=
    (ae_ball_iff (Finset.countable_toSet Finset.univ)).mpr fun i _ ↦ hce_coord i
  rw [hfn_eq]
  filter_upwards [condExp_sum_finset Finset.univ (fun i _ ↦ huv_int i), hall_coord, hT_ce] with
    ω hsum hcoord hTω
  rw [hsum, Finset.sum_congr rfl (fun i hi ↦ hcoord i hi), ← hpt_sum (U ω) (μ[V | m] ω), ← hTω]
  simp only [T, Matrix.toEuclideanCLM_apply, Matrix.weightedInner_def]

private lemma local_quadratic_step_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} {V : Set (EuclideanSpace ℝ ι)} {L α F_star : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} (hM : M.PosDef) (hL : HasLocalMLipschitzGradOn M V L F)
    {w g : EuclideanSpace ℝ ι} (hw : w ∈ V) (hw_next : psgdStep M α w g ∈ V) :
    F (psgdStep M α w g) - F_star ≤
      F w - F_star - α * Matrix.weightedInner M⁻¹ (gradient F w) g +
        (L / 2) * α ^ 2 * Matrix.weightedNorm M⁻¹ g ^ 2 := by
  have hupp := hL.apply_le_quadratic_upper hM hw hw_next
  have hinner : ⟪gradient F w, psgdStep M α w g - w⟫_ℝ =
      -α * Matrix.weightedInner M⁻¹ (gradient F w) g := by
    rw [psgdStep_sub_self, inner_neg_right, inner_smul_right, ← Matrix.weightedInner_def]; ring
  have hwn : Matrix.weightedNorm M (psgdStep M α w g - w) ^ 2 =
      α ^ 2 * Matrix.weightedNorm M⁻¹ g ^ 2 := by
    rw [weightedNorm_psgdStep_sub hM α w g, mul_pow, sq_abs]
  rw [hinner, hwn] at hupp; linarith

private lemma step_half_drift_le {α μ L KG : ℝ} (hα : 0 ≤ α) (hμ : 0 < μ) (hL : 0 < L)
    (hKG : 0 ≤ KG) (hcap : 0 < KG → α ≤ μ / (L * KG)) :
    -α * μ + (L / 2) * α ^ 2 * KG ≤ -(μ / 2) * α := by
  rcases eq_or_lt_of_le hKG with rfl | hKG_pos
  · nlinarith
  · have hmul : (L / 2) * α * KG ≤ μ / 2 := by
      have h1 := mul_le_mul_of_nonneg_right (hcap hKG_pos) (mul_pos (half_pos hL) hKG_pos).le
      have h2 : (μ / (L * KG)) * ((L / 2) * KG) = μ / 2 := by
        have := hL.ne'; have := hKG_pos.ne'; field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hmul hα]

private lemma sum_Icc_sub_succ (y : ℕ → ℝ) :
    ∀ {T : ℕ}, 1 ≤ T → ∑ k ∈ Finset.Icc 1 (T - 1), (y (k + 1) - y k) = y T - y 1
  | 0, hT => by omega
  | 1, _ => by simp
  | m + 2, _ => by
      have ih := sum_Icc_sub_succ y (T := m + 1) (by omega)
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
      change ∑ k ∈ Finset.Icc 1 (m + 1), (y (k + 1) - y k) = y (m + 2) - y 1
      rw [hIcc, Finset.sum_insert hnot]
      change y (m + 2) - y (m + 1) + ∑ k ∈ Finset.Icc 1 ((m + 1) - 1), (y (k + 1) - y k) = _
      rw [ih]; ring

private lemma exists_exit_transition {Ω : Type*} {G : ℕ → Set Ω} {ω : Ω} (h1 : ω ∈ G 1) :
    ∀ {n : ℕ}, 1 ≤ n → ω ∉ G n → ∃ m ∈ Finset.Icc 1 (n - 1), ω ∈ G m ∧ ω ∉ G (m + 1)
  | 0, hn, _ => by omega
  | 1, _, hnot1 => absurd h1 hnot1
  | k + 2, _, hnot_succ => by
      by_cases hmem : ω ∈ G (k + 1)
      · exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hmem, hnot_succ⟩
      · obtain ⟨m, hm, hm_in, hm_out⟩ := exists_exit_transition h1 (n := k + 1) (by omega) hmem
        have hm_b := Finset.mem_Icc.mp hm
        exact ⟨m, Finset.mem_Icc.mpr ⟨hm_b.1, by omega⟩, hm_in, hm_out⟩

end Helpers

/-! ### Section 2: Finite-Horizon Basin-Stability Bound -/

section BasinStability

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

/-- Finite-horizon basin-stability lower bound for general stepsizes: under local `M`-Lipschitz
gradient smoothness on `V ⊇ N_{r_+}`, local quadratic growth on `N_{r_+}`, local stochastic
gradient moment bounds on `N_r`, controlled one-step overshoot probabilities `δ`, and
`0 ≤ α k ≤ μ / (L * KG)` (when `0 < KG`) for `1 ≤ k ≤ T - 1`, the probability of remaining inside
`metricBasin M (localMinSet U F) r` through horizon `T` is bounded below by the truncated barrier
ratio minus accumulated overshoot risk. -/
theorem psgd_local_basin_survival_prob_ge
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r r_plus L αQG μ KG K : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α δ : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ} {T : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hT : 1 ≤ T) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hL : HasLocalMLipschitzGradOn M V L F) (hQG : HasLocalQuadraticGrowth M U r_plus αQG F)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas (psgdIterates M α w₁ g ξ) μ KG K)
    (hov : HasControlledOneStepOvershoot P M U r r_plus F α g hξ_meas
      (psgdIterates M α w₁ g ξ) T δ)
    (hw₁ : w₁ ∈ metricBasin M (localMinSet U F) r)
    (hα : ∀ k : ℕ, 1 ≤ k → k ≤ T - 1 → 0 ≤ α k ∧ (0 < KG → α k ≤ μ / (L * KG))) :
    let w := psgdIterates M α w₁ g ξ
    max 0 (1 - (F w₁ - localMinVal U F +
        (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2) / ((αQG / 2) * r ^ 2) -
        ∑ k ∈ Finset.Icc 1 (T - 1), δ k) ≤
      P.real (survivalEvent M U r F w T) := by
  dsimp only
  let w := psgdIterates M α w₁ g ξ
  let ℱ := sampleFiltration ξ hξ_meas
  let S := localMinSet U F
  let F_star := localMinVal U F
  let N_r := metricBasin M S r
  let N_plus := metricBasin M S r_plus
  let B := (αQG / 2) * r ^ 2
  have hL_pos : 0 < L := hL.pos
  have hαQG_pos : 0 < αQG := hQG.pos
  have hB_pos : 0 < B := mul_pos (half_pos hαQG_pos) (sq_pos_of_pos hr)
  rcases hasLocalMMomentBounds_iff.mp hmom with
    ⟨hμ_pos, _, hKG_nn, hK_nn, hg_meas, hmom_int, hmom_bd⟩
  have hδ_nn : ∀ k ∈ Finset.Icc 1 (T - 1), 0 ≤ δ k := fun k hk ↦
    ((hasControlledOneStepOvershoot_iff.mp hov).1 k
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2).1
  have hNr_V : N_r ⊆ V := (metricBasin_mono M S hrr.le).trans hsub
  by_cases hB_init : B ≤ F w₁ - F_star
  · refine max_le measureReal_nonneg ?_
    have hsum_α_nn : 0 ≤ (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2 :=
      mul_nonneg (mul_nonneg (half_pos hL_pos).le hK_nn)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiv_ge : 1 ≤ (F w₁ - F_star +
        (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2) / B :=
      (one_le_div hB_pos).mpr (by linarith)
    linarith [Finset.sum_nonneg hδ_nn,
      measureReal_nonneg (μ := P) (s := survivalEvent M U r F w T)]
  push Not at hB_init
  let φ : EuclideanSpace ℝ ι → ℝ := N_r.indicator (fun x ↦ F x - F_star)
  let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := N_r.indicator (gradient F)
  have hNr_meas : MeasurableSet N_r := measurableSet_metricBasin hS hM.posSemidef r
  have hNplus_meas : MeasurableSet N_plus := measurableSet_metricBasin hS hM.posSemidef r_plus
  have hφ_meas : Measurable φ := measurable_indicator_metricBasin_sub_localMinVal hM hS hNr_V hL
  have hψ_meas : Measurable ψ := measurable_indicator_metricBasin_gradient hM hS hNr_V hL
  let S_sub : Set (EuclideanSpace ℝ ι) := {x ∈ N_r | F x - F_star < B}
  have hS_sub_meas : MeasurableSet S_sub := by
    have heq : S_sub = N_r ∩ φ ⁻¹' Set.Iio B := by
      ext x; by_cases hx : x ∈ N_r <;> simp [S_sub, φ, hx]
    exact heq ▸ hNr_meas.inter (hφ_meas measurableSet_Iio)
  let G : ℕ → Set Ω := fun k ↦ ⋂ j ∈ Finset.Icc 1 k, {ω | w j ω ∈ S_sub}
  have hG_filt (k : ℕ) : MeasurableSet[ℱ k] (G k) :=
    Finset.measurableSet_biInter _ fun j hj ↦
      ((adapted_psgdIterates M α w₁ hg_meas hξ_meas j).mono
        (ℱ.mono (Finset.mem_Icc.mp hj).2) le_rfl) hS_sub_meas
  have hG_meas (k : ℕ) : MeasurableSet (G k) := (ℱ.le k) _ (hG_filt k)
  have hG_one : G 1 = Set.univ := Set.eq_univ_of_forall fun ω ↦ by
    simp only [G, Finset.Icc_self, Finset.mem_singleton, Set.iInter_iInter_eq_left]
    change psgdIterates M α w₁ g ξ 1 ω ∈ S_sub
    rw [psgdIterates_one]; exact ⟨hw₁, hB_init⟩
  have hG_anti (k : ℕ) : G (k + 1) ⊆ G k := fun ω hω ↦ by
    simp only [G, Set.mem_iInter, Finset.mem_Icc] at hω ⊢
    exact fun j hj ↦ hω j ⟨hj.1, by omega⟩
  have hG_mem {k : ℕ} (hk : 1 ≤ k) {ω : Ω} (hω : ω ∈ G k) : w k ω ∈ S_sub := by
    simp only [G, Set.mem_iInter, Finset.mem_Icc] at hω; exact hω k ⟨hk, le_rfl⟩
  let Y : ℕ → Ω → ℝ := fun k ↦ (G k).indicator (fun ω ↦ F (w k ω) - F_star)
  have hY_eq_φ {k : ℕ} (hk : 1 ≤ k) : Y k = (G k).indicator (fun ω ↦ φ (w k ω)) := by
    ext1 ω; by_cases hω : ω ∈ G k
    · simp [Y, φ, hω, (hG_mem hk hω).1]
    · simp [Y, hω]
  have hY_nn {k : ℕ} (hk : 1 ≤ k) (ω : Ω) : 0 ≤ Y k ω := by
    dsimp only [Y]; by_cases hω : ω ∈ G k
    · rw [Set.indicator_of_mem hω]
      exact sub_nonneg.mpr (localMinVal_le hS (hVU (hNr_V (hG_mem hk hω).1)))
    · simp [hω]
  have hY_le_B {k : ℕ} (hk : 1 ≤ k) (ω : Ω) : Y k ω ≤ B := by
    dsimp only [Y]; by_cases hω : ω ∈ G k
    · rw [Set.indicator_of_mem hω]; exact (hG_mem hk hω).2.le
    · simp [hω, hB_pos.le]
  have hY_int {k : ℕ} (hk : 1 ≤ k) : Integrable (Y k) P := by
    have hmeas : Measurable (Y k) :=
      (hY_eq_φ hk) ▸ (hφ_meas.comp (measurable_psgdIterates M α w₁ hg_meas hξ_meas k)).indicator
        (hG_meas k)
    refine Integrable.of_bound hmeas.aestronglyMeasurable B (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hY_nn hk ω)]; exact hY_le_B hk ω
  let D : ℕ → Set Ω := fun k ↦ (G k \ G (k + 1)) \ overshootEvent M U r r_plus F w k
  have hD_meas (k : ℕ) : MeasurableSet (D k) := by
    have hov_meas : MeasurableSet (overshootEvent M U r r_plus F w k) := by
      rw [overshootEvent_def]
      exact (measurable_psgdIterates M α w₁ hg_meas hξ_meas k hNr_meas).inter
        (measurable_psgdIterates M α w₁ hg_meas hξ_meas (k + 1) hNplus_meas.compl)
    exact ((hG_meas k).diff (hG_meas (k + 1))).diff hov_meas
  have hstep_bound : ∀ k ∈ Finset.Icc 1 (T - 1),
      (∫ ω, Y (k + 1) ω ∂P - ∫ ω, Y k ω ∂P) + B * P.real (D k) ≤ (L / 2) * (α k) ^ 2 * K := by
    intro k hk_mem
    obtain ⟨hk1, hkT1⟩ := Finset.mem_Icc.mp hk_mem
    obtain ⟨hα_nn, hα_cap⟩ := hα k hk1 hkT1
    let Q : Ω → ℝ := fun ω ↦ F (w k ω) - F_star -
      α k * Matrix.weightedInner M⁻¹ (gradient F (w k ω)) (g (w k ω) (ξ k ω)) +
      (L / 2) * (α k) ^ 2 * Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2
    have hpt_Q (ω : Ω) :
        Y (k + 1) ω + B * (D k).indicator (1 : Ω → ℝ) ω ≤ (G k).indicator Q ω := by
      by_cases hωG : ω ∈ G k
      · rw [Set.indicator_of_mem hωG]
        obtain ⟨hwk_Nr, hwk_B⟩ := hG_mem hk1 hωG
        have hw_succ : w (k + 1) ω = psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω)) :=
          psgdIterates_succ M α w₁ g ξ hk1 ω
        by_cases hωG_next : ω ∈ G (k + 1)
        · have hnotD : ω ∉ D k := fun hd ↦ hd.1.2 hωG_next
          have hquad := local_quadratic_step_le (F_star := F_star) hM hL (hNr_V hwk_Nr)
            (hw_succ ▸ hNr_V (hG_mem (by omega) hωG_next).1)
          rw [← hw_succ] at hquad
          simp only [Y, Set.indicator_of_mem hωG_next, Set.indicator_of_notMem hnotD,
            mul_zero, add_zero]
          exact hquad
        · by_cases hω_ov : ω ∈ overshootEvent M U r r_plus F w k
          · have hnotD : ω ∉ D k := fun hd ↦ hd.2 hω_ov
            simp only [Y, Set.indicator_of_notMem hωG_next, Set.indicator_of_notMem hnotD,
              mul_zero, add_zero]
            simpa only [← Matrix.weightedInner_def] using
              quadratic_upper_nonneg_of_lt_barrier hM hS hr hrr hsub hVU hL hQG hwk_Nr hwk_B
                (g (w k ω) (ξ k ω)) (α k)
          · have hmemD : ω ∈ D k := ⟨⟨hωG, hωG_next⟩, hω_ov⟩
            have hw_next_plus : w (k + 1) ω ∈ N_plus := by
              rw [mem_overshootEvent_iff] at hω_ov; push Not at hω_ov; exact hω_ov hwk_Nr
            have hquad := local_quadratic_step_le (F_star := F_star) hM hL (hNr_V hwk_Nr)
              (hw_succ ▸ hsub hw_next_plus)
            rw [← hw_succ] at hquad
            have hw_not_sub : w (k + 1) ω ∉ S_sub := fun hmem_sub ↦ hωG_next <| by
              simp only [G, Set.mem_iInter, Finset.mem_Icc] at hωG ⊢
              rintro j ⟨hj1, hj_le⟩
              rcases eq_or_lt_of_le hj_le with rfl | hj_lt
              · exact hmem_sub
              · exact hωG j ⟨hj1, by omega⟩
            have hB_le_next : B ≤ F (w (k + 1) ω) - F_star := by
              by_cases hw_next_Nr : w (k + 1) ω ∈ N_r
              · exact le_of_not_gt fun hlt ↦ hw_not_sub ⟨hw_next_Nr, hlt⟩
              · have hdist_gt : r < weightedSetDist M (w (k + 1) ω) S :=
                  lt_of_not_ge (mt mem_metricBasin_iff.mpr hw_next_Nr)
                exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hdist_gt.le 2)
                  (half_pos hαQG_pos).le).trans (hQG.le_sub_localMinVal hw_next_plus)
            simp only [Y, Set.indicator_of_notMem hωG_next, Set.indicator_of_mem hmemD,
              Pi.one_apply, mul_one, zero_add]
            exact hB_le_next.trans hquad
      · simp [Y, hωG, show ω ∉ G (k + 1) from fun h ↦ hωG (hG_anti k h),
          show ω ∉ D k from fun hd ↦ hωG hd.1.1]
    let Bk : Set Ω := {ω | w k ω ∈ N_r}
    let g_ind : Ω → EuclideanSpace ℝ ι := Bk.indicator (fun ω ↦ g (w k ω) (ξ k ω))
    let g_sq_ind : Ω → ℝ :=
      Bk.indicator (fun ω ↦ Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2)
    obtain ⟨hg_int, hgsq_int⟩ := hmom_int k hk1
    let U_vec : Ω → EuclideanSpace ℝ ι := (G k).indicator (fun ω ↦ ψ (w k ω))
    have hU_filt : Measurable[ℱ k] U_vec :=
      (hψ_meas.comp (adapted_psgdIterates M α w₁ hg_meas hξ_meas k)).indicator (hG_filt k)
    have hU_bdd (ω : Ω) : ‖U_vec ω‖ ≤ Real.sqrt ‖(M⁻¹)⁻¹‖ * (L * r) := by
      dsimp only [U_vec]; by_cases hω : ω ∈ G k
      · rw [Set.indicator_of_mem hω]
        exact norm_indicator_metricBasin_gradient_le hM hS hr.le hNr_V hVU hL (w k ω)
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg hL_pos.le hr.le)
    obtain ⟨hinner_int, hinner_ce⟩ :=
      integrable_and_condExp_weightedInner_of_measurable_bdd (ℱ.le k) M⁻¹ hU_filt hU_bdd hg_int
    let R : Ω → ℝ := fun ω ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω) (g_ind ω) +
      (L / 2) * (α k) ^ 2 * (G k).indicator g_sq_ind ω
    have hGQ_eq : (G k).indicator Q = fun ω ↦ Y k ω + R ω := by
      ext1 ω; by_cases hω : ω ∈ G k
      · have hwk_Nr : w k ω ∈ N_r := (hG_mem hk1 hω).1
        have hωB : ω ∈ Bk := hwk_Nr
        simp only [Q, Y, R, U_vec, ψ, g_ind, g_sq_ind, Set.indicator_of_mem hω,
          Set.indicator_of_mem hwk_Nr, Set.indicator_of_mem hωB]; ring
      · simp [Y, R, U_vec, hω]
    have hR_int : Integrable R P :=
      (hinner_int.const_mul (-(α k))).add ((hgsq_int.indicator (hG_meas k)).const_mul _)
    have hD_int : Integrable (fun ω ↦ B * (D k).indicator (1 : Ω → ℝ) ω) P :=
      ((integrable_const (1 : ℝ)).indicator (hD_meas k)).const_mul B
    have hint_le : ∫ ω, Y (k + 1) ω ∂P + B * P.real (D k) ≤ ∫ ω, Y k ω ∂P + ∫ ω, R ω ∂P := by
      have hmono : ∫ ω, (Y (k + 1) ω + B * (D k).indicator (1 : Ω → ℝ) ω) ∂P ≤
          ∫ ω, (Y k ω + R ω) ∂P := by
        simpa only [Pi.add_apply, hGQ_eq] using
          integral_mono ((hY_int (by omega)).add hD_int) (hGQ_eq ▸ (hY_int hk1).add hR_int) hpt_Q
      rwa [integral_add (hY_int (by omega)) hD_int, integral_const_mul,
        integral_indicator_one (hD_meas k), integral_add (hY_int hk1) hR_int] at hmono
    have hR_le : ∫ ω, R ω ∂P ≤ (L / 2) * (α k) ^ 2 * K := by
      have hce_add := condExp_add (hinner_int.const_mul (-(α k)))
        ((hgsq_int.indicator (hG_meas k)).const_mul ((L / 2) * (α k) ^ 2)) (ℱ k)
      have hce_m1 : P[fun ω ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω) (g_ind ω) | ℱ k] =ᵐ[P]
          fun ω ↦ -(α k) * P[fun ω' ↦ Matrix.weightedInner M⁻¹ (U_vec ω') (g_ind ω') | ℱ k] ω :=
        condExp_smul (-(α k)) _ (ℱ k)
      have hce_m2 : P[fun ω ↦ (L / 2) * (α k) ^ 2 * (G k).indicator g_sq_ind ω | ℱ k] =ᵐ[P]
          fun ω ↦ (L / 2) * (α k) ^ 2 * P[(G k).indicator g_sq_ind | ℱ k] ω :=
        condExp_smul ((L / 2) * (α k) ^ 2) _ (ℱ k)
      have hce_R_le : P[R | ℱ k] ≤ᵐ[P] fun _ ↦ (L / 2) * (α k) ^ 2 * K := by
        filter_upwards [hce_add, hce_m1, hce_m2, hinner_ce,
          MeasureTheory.condExp_indicator hgsq_int (hG_filt k), hmom_bd k hk1] with
          ω h_add h_m1 h_m2 h_in h_ind h_mom
        have hR_eval : P[R | ℱ k] ω =
            -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω) (P[g_ind | ℱ k] ω) +
              (L / 2) * (α k) ^ 2 * (G k).indicator (P[g_sq_ind | ℱ k]) ω := by
          change P[(fun ω' ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω') (g_ind ω')) +
            (fun ω' ↦ (L / 2) * (α k) ^ 2 * (G k).indicator g_sq_ind ω') | ℱ k] ω = _
          rw [h_add, Pi.add_apply, h_m1, h_m2, h_in, h_ind]
        rw [hR_eval]
        by_cases hωG : ω ∈ G k
        · have hwk_Nr : w k ω ∈ N_r := (hG_mem hk1 hωG).1
          obtain ⟨h1, h2⟩ := h_mom hwk_Nr
          dsimp only [U_vec, ψ]
          rw [Set.indicator_of_mem hωG, Set.indicator_of_mem hwk_Nr, Set.indicator_of_mem hωG]
          have hcoef := step_half_drift_le hα_nn hμ_pos hL_pos hKG_nn hα_cap
          have hgn_nn : 0 ≤ Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := sq_nonneg _
          have h_in_le := mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr hα_nn)
          have h_sq_le := mul_le_mul_of_nonneg_left h2
            (mul_nonneg (half_pos hL_pos).le (sq_nonneg (α k)))
          have h_comb := (mul_le_mul_of_nonneg_right hcoef hgn_nn).trans
            (mul_nonpos_of_nonpos_of_nonneg (by nlinarith : -(μ / 2) * α k ≤ 0) hgn_nn)
          linarith
        · have hU0 : U_vec ω = 0 := Set.indicator_of_notMem hωG _
          have hI0 : (G k).indicator (P[g_sq_ind | ℱ k]) ω = 0 := Set.indicator_of_notMem hωG _
          rw [hU0, hI0, Matrix.weightedInner_def, inner_zero_left, mul_zero, mul_zero, add_zero]
          exact mul_nonneg (mul_nonneg (half_pos hL_pos).le (sq_nonneg _)) hK_nn
      rw [← integral_condExp (ℱ.le k)]
      exact (integral_mono_ae integrable_condExp (integrable_const _) hce_R_le).trans_eq (by simp)
    linarith
  have hsum_steps := Finset.sum_le_sum hstep_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_Icc_sub_succ (fun k ↦ ∫ ω, Y k ω ∂P) hT] at hsum_steps
  have hY1_int : ∫ ω, Y 1 ω ∂P = F w₁ - F_star := by
    have hY1_eq : Y 1 = fun _ ↦ F w₁ - F_star := by ext1 ω; simp [Y, hG_one, w]
    rw [hY1_eq, integral_const, probReal_univ, one_smul]
  have hYT_nn : 0 ≤ ∫ ω, Y T ω ∂P := integral_nonneg (hY_nn hT)
  have hsum_rhs_eq : ∑ k ∈ Finset.Icc 1 (T - 1), (L / 2) * (α k) ^ 2 * K =
      (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB_sum_D : B * ∑ k ∈ Finset.Icc 1 (T - 1), P.real (D k) ≤
      F w₁ - F_star + (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2 := by
    rw [hY1_int, hsum_rhs_eq] at hsum_steps; linarith
  have hexit_sub : noOvershootPrefix M U r r_plus F w T ∩ (survivalEvent M U r F w T)ᶜ ⊆
      ⋃ k ∈ Finset.Icc 1 (T - 1), D k := by
    rintro ω ⟨hno, hnot_surv⟩
    rw [Set.mem_compl_iff, mem_survivalEvent_iff] at hnot_surv; push Not at hnot_surv
    obtain ⟨j, hj1, hjT, hj_out⟩ := hnot_surv
    have hnot_GT : ω ∉ G T := fun hGT ↦ by
      simp only [G, Set.mem_iInter, Finset.mem_Icc] at hGT; exact hj_out (hGT j ⟨hj1, hjT⟩).1
    obtain ⟨m, hm_Icc, hm_in, hm_out⟩ :=
      exists_exit_transition (by simp [hG_one] : ω ∈ G 1) hT hnot_GT
    have hnot_ov : ω ∉ overshootEvent M U r r_plus F w m := by
      rw [noOvershootPrefix_def] at hno
      simp only [Set.mem_iInter, Set.mem_compl_iff] at hno; exact hno m hm_Icc
    exact Set.mem_biUnion hm_Icc ⟨⟨hm_in, hm_out⟩, hnot_ov⟩
  have hP_exit_no :
      P.real (noOvershootPrefix M U r r_plus F w T ∩ (survivalEvent M U r F w T)ᶜ) ≤
        (F w₁ - F_star + (L / 2) * K * ∑ k ∈ Finset.Icc 1 (T - 1), (α k) ^ 2) / B :=
    ((measureReal_mono hexit_sub (measure_ne_top P _)).trans
      (measureReal_biUnion_Icc_le_sum D (T - 1))).trans ((le_div_iff₀' hB_pos).mpr hB_sum_D)
  have hP_no_compl := measureReal_compl_noOvershootPrefix_le hM hS hrr hg_meas hov
  have hsurv_meas : MeasurableSet (survivalEvent M U r F w T) :=
    measurableSet_survivalEvent (measurable_psgdIterates M α w₁ hg_meas hξ_meas)
      hS hM.posSemidef T
  have hcompl_sub : (survivalEvent M U r F w T)ᶜ ⊆
      (noOvershootPrefix M U r r_plus F w T ∩ (survivalEvent M U r F w T)ᶜ) ∪
        (noOvershootPrefix M U r r_plus F w T)ᶜ := by
    intro ω hω
    by_cases hno : ω ∈ noOvershootPrefix M U r r_plus F w T
    · exact Or.inl ⟨hno, hω⟩
    · exact Or.inr hno
  have hP_compl_le := ((measureReal_mono hcompl_sub (measure_ne_top P _)).trans
    (measureReal_union_le _ _)).trans (add_le_add hP_exit_no hP_no_compl)
  have hsum_one : P.real (survivalEvent M U r F w T) + P.real (survivalEvent M U r F w T)ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hsurv_meas, probReal_univ]
  exact max_le measureReal_nonneg (by linarith)

end BasinStability

/-! ### Section 3: Conditional Survival-Event One-Step Contraction -/

section ConditionalContraction

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

/-- One-step expected optimality-gap contraction on `survivalEvent M U r F w T` under the
conditional probability measure `ProbabilityTheory.cond P (survivalEvent M U r F w T)`. -/
theorem psgd_local_cond_survival_gap_step_le
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ] {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Matrix ι ι ℝ} {U V : Set (EuclideanSpace ℝ ι)} {r r_plus μPL L μ KG K : ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {α : ℕ → ℝ} {w₁ : EuclideanSpace ℝ ι}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ} {T k : ℕ}
    (hM : M.PosDef) (hr : 0 < r) (hrr : r < r_plus) (hS : (localMinSet U F).Nonempty)
    (hsub : metricBasin M (localMinSet U F) r_plus ⊆ V) (hVU : V ⊆ U)
    (hPL : HasLocalMPL M U r μPL F) (hL : HasLocalMLipschitzGradOn M V L F)
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hmom : HasLocalMMomentBounds P M U r F g hξ_meas (psgdIterates M α w₁ g ξ) μ KG K)
    (hcond : HasCondLocalMMomentBounds P M U r F g hξ_meas (psgdIterates M α w₁ g ξ) T μ KG K)
    (hP_T : P (survivalEvent M U r F (psgdIterates M α w₁ g ξ) T) ≠ 0)
    (hk1 : 1 ≤ k) (hkT1 : k ≤ T - 1) (hα_nn : 0 ≤ α k) (hα_cap : 0 < KG → α k ≤ μ / (L * KG)) :
    let w := psgdIterates M α w₁ g ξ
    let P_T := ProbabilityTheory.cond P (survivalEvent M U r F w T)
    ∫ ω, (F (w (k + 1) ω) - localMinVal U F) ∂P_T ≤
      (1 - α k * μPL * μ) * ∫ ω, (F (w k ω) - localMinVal U F) ∂P_T +
        (L / 2) * (α k) ^ 2 * K := by
  dsimp only
  let w := psgdIterates M α w₁ g ξ
  let ℱ := sampleFiltration ξ hξ_meas
  let Ω_T := survivalEvent M U r F w T
  let P_T := ProbabilityTheory.cond P Ω_T
  let S := localMinSet U F
  let F_star := localMinVal U F
  let N_r := metricBasin M S r
  have hprob_PT : IsProbabilityMeasure P_T := ProbabilityTheory.cond_isProbabilityMeasure hP_T
  rcases hasLocalMMomentBounds_iff.mp hmom with ⟨hμ_pos, _, hKG_nn, _, hg_meas, _, _⟩
  obtain ⟨hg_PT, hgsq_PT, hcond_ae⟩ := (hasCondLocalMMomentBounds_iff.mp hcond) hP_T k hk1 hkT1
  have hL_pos : 0 < L := hL.pos
  have hNr_V : N_r ⊆ V := (metricBasin_mono M S hrr.le).trans hsub
  have hae_ΩT : ∀ᵐ ω ∂P_T, ω ∈ Ω_T := ProbabilityTheory.ae_cond_mem
    (measurableSet_survivalEvent (measurable_psgdIterates M α w₁ hg_meas hξ_meas)
      hS hM.posSemidef T)
  let φ : EuclideanSpace ℝ ι → ℝ := N_r.indicator (fun x ↦ F x - F_star)
  let ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := N_r.indicator (gradient F)
  have hφ_meas := measurable_indicator_metricBasin_sub_localMinVal hM hS hNr_V hL
  have hψ_meas := measurable_indicator_metricBasin_gradient hM hS hNr_V hL
  have hφ_int (j : ℕ) : Integrable (fun ω ↦ φ (w j ω)) P_T := by
    refine Integrable.of_bound
      (hφ_meas.comp (measurable_psgdIterates M α w₁ hg_meas hξ_meas j)).aestronglyMeasurable
      ((L / 2) * r ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    by_cases hw_Nr : w j ω ∈ N_r
    · have hnn : 0 ≤ F (w j ω) - F_star :=
        sub_nonneg.mpr (localMinVal_le hS (hVU (hNr_V hw_Nr)))
      simp only [φ, Set.indicator_of_mem hw_Nr, Real.norm_of_nonneg hnn]
      exact (hL.sub_localMinVal_le_of_mem_metricBasin hM hS hr.le hNr_V hVU hw_Nr).2
    · simp only [φ, Set.indicator_of_notMem hw_Nr, norm_zero]; positivity
  have hφ_ae_eq {j : ℕ} (hj1 : 1 ≤ j) (hjT : j ≤ T) :
      (fun ω ↦ φ (w j ω)) =ᵐ[P_T] fun ω ↦ F (w j ω) - F_star := by
    filter_upwards [hae_ΩT] with ω hω
    exact Set.indicator_of_mem (mem_survivalEvent_iff.mp hω j hj1 hjT) _
  have hgap_int_k : Integrable (fun ω ↦ F (w k ω) - F_star) P_T :=
    (hφ_int k).congr (hφ_ae_eq hk1 (by omega))
  have hgap_int_succ : Integrable (fun ω ↦ F (w (k + 1) ω) - F_star) P_T :=
    (hφ_int (k + 1)).congr (hφ_ae_eq (by omega) (by omega))
  let U_vec : Ω → EuclideanSpace ℝ ι := fun ω ↦ ψ (w k ω)
  have hU_filt : Measurable[ℱ k] U_vec :=
    hψ_meas.comp (adapted_psgdIterates M α w₁ hg_meas hξ_meas k)
  obtain ⟨hinner_int, hinner_ce⟩ :=
    integrable_and_condExp_weightedInner_of_measurable_bdd (μ := P_T) (ℱ.le k) M⁻¹ hU_filt
      (fun ω ↦ norm_indicator_metricBasin_gradient_le hM hS hr.le hNr_V hVU hL (w k ω)) hg_PT
  let R : Ω → ℝ := fun ω ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω) (g (w k ω) (ξ k ω)) +
    (L / 2) * (α k) ^ 2 * Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2
  have hR_int : Integrable R P_T :=
    (hinner_int.const_mul (-(α k))).add (hgsq_PT.const_mul ((L / 2) * (α k) ^ 2))
  have hae_step :
      (fun ω ↦ F (w (k + 1) ω) - F_star) ≤ᵐ[P_T] fun ω ↦ (F (w k ω) - F_star) + R ω := by
    filter_upwards [hae_ΩT] with ω hω
    have hwk_Nr : w k ω ∈ N_r := mem_survivalEvent_iff.mp hω k hk1 (by omega)
    have hw_next_Nr : w (k + 1) ω ∈ N_r := mem_survivalEvent_iff.mp hω (k + 1) (by omega) (by omega)
    have hw_succ : w (k + 1) ω = psgdStep M (α k) (w k ω) (g (w k ω) (ξ k ω)) :=
      psgdIterates_succ M α w₁ g ξ hk1 ω
    have hquad := local_quadratic_step_le (F_star := F_star) hM hL (hNr_V hwk_Nr)
      (hw_succ ▸ hNr_V hw_next_Nr)
    rw [← hw_succ] at hquad
    dsimp only [R, U_vec, ψ]; rw [Set.indicator_of_mem hwk_Nr]; linarith
  have hint_step : ∫ ω, (F (w (k + 1) ω) - F_star) ∂P_T ≤
      ∫ ω, (F (w k ω) - F_star) ∂P_T + ∫ ω, R ω ∂P_T :=
    (integral_mono_ae hgap_int_succ (hgap_int_k.add hR_int) hae_step).trans_eq
      (integral_add hgap_int_k hR_int)
  have hce_add := condExp_add (μ := P_T) (hinner_int.const_mul (-(α k)))
    (hgsq_PT.const_mul ((L / 2) * (α k) ^ 2)) (ℱ k)
  have hce_m1 :
      P_T[fun ω ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω) (g (w k ω) (ξ k ω)) | ℱ k] =ᵐ[P_T]
        fun ω ↦ -(α k) *
          P_T[fun ω' ↦ Matrix.weightedInner M⁻¹ (U_vec ω') (g (w k ω') (ξ k ω')) | ℱ k] ω :=
    condExp_smul (-(α k)) _ (ℱ k)
  have hce_m2 :
      P_T[fun ω ↦ (L / 2) * (α k) ^ 2 *
          Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω)) ^ 2 | ℱ k] =ᵐ[P_T]
        fun ω ↦ (L / 2) * (α k) ^ 2 *
          P_T[fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2 | ℱ k] ω :=
    condExp_smul ((L / 2) * (α k) ^ 2) _ (ℱ k)
  have hce_R_le : P_T[R | ℱ k] ≤ᵐ[P_T]
      fun ω ↦ -(α k * μPL * μ) * (F (w k ω) - F_star) + (L / 2) * (α k) ^ 2 * K := by
    filter_upwards [hae_ΩT, hce_add, hce_m1, hce_m2, hinner_ce, hcond_ae] with
      ω hω h_add h_m1 h_m2 h_in ⟨h1, h2⟩
    have hwk_Nr : w k ω ∈ N_r := mem_survivalEvent_iff.mp hω k hk1 (by omega)
    have hR_eval : P_T[R | ℱ k] ω =
        -(α k) * Matrix.weightedInner M⁻¹ (gradient F (w k ω))
          (P_T[fun ω' ↦ g (w k ω') (ξ k ω') | ℱ k] ω) +
        (L / 2) * (α k) ^ 2 *
          P_T[fun ω' ↦ Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2 | ℱ k] ω := by
      change P_T[(fun ω' ↦ -(α k) * Matrix.weightedInner M⁻¹ (U_vec ω') (g (w k ω') (ξ k ω'))) +
        (fun ω' ↦ (L / 2) * (α k) ^ 2 *
          Matrix.weightedNorm M⁻¹ (g (w k ω') (ξ k ω')) ^ 2) | ℱ k] ω = _
      rw [h_add, Pi.add_apply, h_m1, h_m2, h_in]
      simp only [U_vec, ψ, Set.indicator_of_mem hwk_Nr]; rfl
    rw [hR_eval]
    have hcoef := step_half_drift_le hα_nn hμ_pos hL_pos hKG_nn hα_cap
    have hgn_nn : 0 ≤ Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := sq_nonneg _
    have h_in_le := mul_le_mul_of_nonpos_left h1 (neg_nonpos.mpr hα_nn)
    have h_sq_le := mul_le_mul_of_nonneg_left h2
      (mul_nonneg (half_pos hL_pos).le (sq_nonneg (α k)))
    have hpl_step := mul_le_mul_of_nonpos_left (hPL.two_mul_sub_le hwk_Nr)
      (by nlinarith : -(μ / 2) * α k ≤ 0)
    have hdrift_step := mul_le_mul_of_nonneg_right hcoef hgn_nn
    change _ ≤ -(α k * μPL * μ) * (F (w k ω) - F_star) + (L / 2) * (α k) ^ 2 * K
    linarith
  have hR_bound : ∫ ω, R ω ∂P_T ≤
      -(α k * μPL * μ) * ∫ ω, (F (w k ω) - F_star) ∂P_T + (L / 2) * (α k) ^ 2 * K := by
    rw [← integral_condExp (ℱ.le k)]
    refine (integral_mono_ae integrable_condExp
      ((hgap_int_k.const_mul _).add (integrable_const _)) hce_R_le).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_add (hgap_int_k.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

end ConditionalContraction

end Papers.arxiv_2511_19716
