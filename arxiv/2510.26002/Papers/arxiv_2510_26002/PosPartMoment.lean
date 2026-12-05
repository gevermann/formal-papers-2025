module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Devraj Duggal, "Weighted
   CKP Inequalities Involving Rényi Divergence Powers", arXiv:2510.26002 (v1),
   https://arxiv.org/abs/2510.26002. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2510_26002.ERealIntegral

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shifted-Truncated Power Moments and Threshold Uniqueness

Integrability of shifted positive parts $(g - c)_+^{\beta - 1}$ and $(g - c)_+^\beta$, the
moment map $\varphi(c) = \int (g - c)_+^{\beta - 1}\,d\mu$, continuity, antitonicity, strict
monotonicity where positive, limits as $c \to \pm\infty$, unique solvability of
$\varphi(c) = b$ for $b > 0$, and the maximizer threshold `holderMaximizerThreshold`.

## Main declarations

* `Papers.arxiv_2510_26002.posPartMoment`: shifted-truncated power moment
  $\varphi(c) = \int (g - c)_+^{\beta - 1}\,d\mu$.
* `Papers.arxiv_2510_26002.existsUnique_posPartMoment_eq`: existence and uniqueness of a
  solution $c \in \mathbb{R}$ to $\varphi(c) = b$ for every $b > 0$ on a probability space.
* `Papers.arxiv_2510_26002.holderMaximizerThreshold`: canonical threshold solving
  $\varphi(c) = 1$, with `_spec` and `_unique`.

## Source correspondence

* `Weighted_CKP_inequalities.tex` (`arXiv:2510.26002v1`),
  Sections 5 and 6 (threshold function $\varphi(c) = \int (g - c)_+^{\beta - 1}\,d\mu$ in
  Lemma 5.1 and Lemma 6.3).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_26002

section PosPartMoment

variable {E : Type*} [MeasurableSpace E]

/-- If $\mu$ is finite, $g$ is $\mu$-measurable, and $g_+ \in L^\beta(\mu)$, then
$(g - c)_+ \in L^\beta(\mu)$ for every $c \in \mathbb{R}$. -/
theorem memLp_posPart_sub {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ}
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    MemLp (fun x ↦ max (g x - c) 0) (ENNReal.ofReal (renyiConj α)) μ := by
  refine (hg.add (memLp_const |c|)).mono
    ((hg_meas.sub_const c).max aemeasurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnn2 : 0 ≤ max (g x) 0 + |c| := add_nonneg (le_max_right _ _) (abs_nonneg c)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hnn2]
  exact max_le ((by linarith [neg_abs_le c] : g x - c ≤ g x + |c|).trans
    (add_le_add_left (le_max_left _ _) |c|)) hnn2

/-- Under $1 < \alpha$ and $g_+ \in L^\beta(\mu)$ on a finite measure space, $(g - c)_+^\beta$ is
$\mu$-integrable. -/
theorem integrable_posPart_sub_rpow {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    Integrable (fun x ↦ max (g x - c) 0 ^ renyiConj α) μ := by
  have hβ : 0 < renyiConj α := renyiConj_pos hα
  have hint := (memLp_posPart_sub hg_meas hg c).integrable_norm_rpow
    (ENNReal.ofReal_pos.mpr hβ).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hβ.le] at hint
  exact hint.congr (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [Real.norm_of_nonneg (le_max_right _ _)])

/-- Under $1 < \alpha$ and $g_+ \in L^\beta(\mu)$ on a finite measure space,
$(g - c)_+^{\beta - 1} \in L^\alpha(\mu)$. -/
theorem memLp_posPart_sub_rpow_sub_one {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    MemLp (fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)) (ENNReal.ofReal α) μ := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hmeas : AEStronglyMeasurable (fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)) μ :=
    (((hg_meas.sub_const c).max aemeasurable_const).pow_const _).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr hα0).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hα0.le]
  refine (integrable_posPart_sub_rpow hα hg_meas hg c).congr
    (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _),
    ← Real.rpow_mul (le_max_right _ _), mul_comm, mul_renyiConj_sub_one hα]

/-- Under $1 < \alpha$ and $g_+ \in L^\beta(\mu)$ on a finite measure space,
$(g - c)_+^{\beta - 1}$ is $\mu$-integrable. -/
theorem integrable_posPart_sub_rpow_sub_one {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    Integrable (fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1)) μ :=
  (memLp_posPart_sub_rpow_sub_one hα hg_meas hg c).integrable
    (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hα.le)

/-- Under $1 < \alpha$ and $g_+ \in L^\beta(\mu)$ on a finite measure space,
$(g - c)_+^{\beta - 1} |g|$ is $\mu$-integrable. -/
theorem integrable_posPart_sub_rpow_sub_one_mul_abs {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) (c : ℝ) :
    Integrable (fun x ↦ max (g x - c) 0 ^ (renyiConj α - 1) * |g x|) μ := by
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hint1 := integrable_mul_posPart_of_memLp hα hg
    (memLp_posPart_sub_rpow_sub_one hα hg_meas hg c)
  have hint2 := (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c).mul_const |c|
  refine (hint1.add hint2).mono
    ((((hg_meas.sub_const c).max aemeasurable_const).pow_const _).mul
      (continuous_abs.measurable.comp_aemeasurable hg_meas)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h0 : 0 ≤ max (g x - c) 0 ^ (renyiConj α - 1) := Real.rpow_nonneg (le_max_right _ _) _
  have h2 : 0 ≤ max (g x - c) 0 ^ (renyiConj α - 1) * max (g x) 0 +
      max (g x - c) 0 ^ (renyiConj α - 1) * |c| :=
    add_nonneg (mul_nonneg h0 (le_max_right _ _)) (mul_nonneg h0 (abs_nonneg _))
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg h0 (abs_nonneg _)), Real.norm_of_nonneg h2, ← mul_add]
  rcases le_or_gt (g x) c with hgc | hgc
  · rw [max_eq_right (sub_nonpos.mpr hgc), Real.zero_rpow hβ1.ne', zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ h0
    rcases le_total 0 (g x) with hgx | hgx
    · rw [abs_of_nonneg hgx, max_eq_left hgx]; exact le_add_of_nonneg_right (abs_nonneg c)
    · rw [abs_of_nonpos hgx, max_eq_right hgx, zero_add, abs_of_neg (hgc.trans_le hgx)]
      linarith

/-- Shifted-truncated power moment $\varphi(c) = \int (g(x) - c)_+^{\beta - 1}\,d\mu(x)$. -/
noncomputable def posPartMoment (α : ℝ) (μ : Measure E) (g : E → ℝ) (c : ℝ) : ℝ :=
  ∫ x, max (g x - c) 0 ^ (renyiConj α - 1) ∂μ

/-- Definitional unfolding of `posPartMoment`. -/
theorem posPartMoment_def (α : ℝ) (μ : Measure E) (g : E → ℝ) (c : ℝ) :
    posPartMoment α μ g c = ∫ x, max (g x - c) 0 ^ (renyiConj α - 1) ∂μ := by rfl

/-- `posPartMoment α μ g` is antitone in $c$ when $1 < \alpha$ and $g_+ \in L^\beta(\mu)$. -/
theorem antitone_posPartMoment {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Antitone (posPartMoment α μ g) := fun c₁ c₂ hc ↦ by
  rw [posPartMoment_def, posPartMoment_def]
  exact integral_mono (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c₂)
    (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c₁) fun x ↦
    Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (sub_le_sub_left hc (g x)))
      (sub_pos.mpr (one_lt_renyiConj hα)).le

/-- Continuity of $c \mapsto \int (g - c)_+^{\beta - 1}\,d\mu$ under $1 < \alpha$ and
$g_+ \in L^\beta(\mu)$. -/
theorem continuous_posPartMoment {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Continuous (posPartMoment α μ g) := by
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  rw [continuous_iff_continuousAt]; intro c₀; rw [funext (posPartMoment_def α μ g)]
  refine MeasureTheory.continuousAt_of_dominated
    (bound := fun x ↦ max (g x - (c₀ - 1)) 0 ^ (renyiConj α - 1))
    (Filter.Eventually.of_forall fun c ↦
      (((hg_meas.sub_const c).max aemeasurable_const).pow_const _).aestronglyMeasurable) ?_
    (integrable_posPart_sub_rpow_sub_one hα hg_meas hg (c₀ - 1))
    (Filter.Eventually.of_forall fun x ↦
      (((continuous_const.sub continuous_id).max continuous_const).rpow_const
        fun _ ↦ Or.inr hβ1.le).continuousAt)
  filter_upwards [Icc_mem_nhds (by linarith : c₀ - 1 < c₀) (by linarith : c₀ < c₀ + 1)] with c hc
  exact Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
    exact Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max_right 0 (sub_le_sub_left hc.1 (g x))) hβ1.le

/-- **Strict decrease where positive**: if $c_1 < c_2$ and $\varphi(c_1) > 0$, then
$\varphi(c_2) < \varphi(c_1)$. -/
theorem posPartMoment_lt_of_lt_of_pos {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ)
    {c₁ c₂ : ℝ} (hc : c₁ < c₂) (hpos : 0 < posPartMoment α μ g c₁) :
    posPartMoment α μ g c₂ < posPartMoment α μ g c₁ := by
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  refine lt_of_le_of_ne (antitone_posPartMoment hα hg_meas hg hc.le) fun heq ↦ ?_
  rw [posPartMoment_def, posPartMoment_def] at heq
  have hae_eq := (integral_eq_iff_of_ae_le
    (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c₂)
    (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c₁)
    (Filter.Eventually.of_forall fun x ↦ Real.rpow_le_rpow (le_max_right _ _)
      (max_le_max_right 0 (sub_le_sub_left hc.le (g x))) hβ1.le)).mp heq
  have hae_zero : (fun x ↦ max (g x - c₁) 0 ^ (renyiConj α - 1)) =ᵐ[μ] 0 :=
    hae_eq.mono fun x hx ↦ by
      dsimp only [Pi.zero_apply] at hx ⊢; by_contra hne
      have hgt := lt_of_le_of_ne (Real.rpow_nonneg (le_max_right _ _) _) (Ne.symm hne)
      have hgc1 : c₁ < g x := by
        by_contra hle1; push Not at hle1
        rw [max_eq_right (sub_nonpos.mpr hle1), Real.zero_rpow hβ1.ne'] at hgt
        exact lt_irrefl 0 hgt
      have hstrict : max (g x - c₂) 0 < max (g x - c₁) 0 := by
        rw [max_eq_left (sub_pos.mpr hgc1).le]
        exact max_lt (sub_lt_sub_left hc (g x)) (sub_pos.mpr hgc1)
      exact (Real.rpow_lt_rpow (le_max_right _ _) hstrict hβ1).ne hx
  rw [posPartMoment_def, integral_congr_ae hae_zero, Pi.zero_def, integral_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Upper asymptotic limit: $\lim_{c \to +\infty} \varphi(c) = 0$. -/
theorem tendsto_posPartMoment_atTop {μ : Measure E} [IsFiniteMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Tendsto (posPartMoment α μ g) atTop (𝓝 0) := by
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  rw [funext (posPartMoment_def α μ g)]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (f := fun _ : E ↦ (0 : ℝ)) (fun x ↦ max (g x) 0 ^ (renyiConj α - 1))
    (Filter.Eventually.of_forall fun c ↦
      (((hg_meas.sub_const c).max aemeasurable_const).pow_const _).aestronglyMeasurable)
    ((eventually_ge_atTop (0 : ℝ)).mono fun c hc ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right _ _) _)]
      exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (by linarith)) hβ1.le)
    (by simpa [sub_zero] using integrable_posPart_sub_rpow_sub_one hα hg_meas hg 0)
    (Filter.Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' <|
      (eventually_ge_atTop (g x)).mono fun c hc ↦ by
        dsimp only; rw [max_eq_right (sub_nonpos.mpr hc), Real.zero_rpow hβ1.ne'])

/-- Lower asymptotic limit on a probability space: $\lim_{c \to -\infty} \varphi(c) = +\infty$. -/
theorem tendsto_posPartMoment_atBot {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ} (hα : 1 < α)
    {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    Tendsto (posPartMoment α μ g) atBot atTop := by
  have hβ1 : 0 < renyiConj α - 1 := sub_pos.mpr (one_lt_renyiConj hα)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rw [tendsto_atTop]; intro M
  obtain ⟨R, _, hRmeas⟩ : ∃ R : ℝ, 0 < R ∧ (1 / 2 : ℝ≥0∞) ≤ μ {x | -R ≤ g x} := by
    have htend : Tendsto (fun n : ℕ ↦ μ {x | -(n : ℝ) ≤ g x}) atTop (𝓝 (μ Set.univ)) := by
      have hunion : (⋃ n : ℕ, {x : E | -(n : ℝ) ≤ g x}) = Set.univ := by
        ext x; simp only [mem_iUnion, Set.mem_ofPred_eq, mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge (-g x); exact ⟨n, by linarith⟩
      rw [← hunion]
      exact tendsto_measure_iUnion_atTop fun m n hmn x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn]
    rw [measure_univ] at htend
    obtain ⟨n, hn⟩ :=
      ((htend.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ≥0∞) < 1))).and
        (eventually_gt_atTop 0)).exists
    exact ⟨(n : ℝ), Nat.cast_pos.mpr hn.2, hn.1.le⟩
  let c₀ : ℝ := -R - (2 * max M 0) ^ (α - 1)
  refine (eventually_le_atBot c₀).mono fun c hc ↦ le_trans ?_
    (antitone_posPartMoment hα hg_meas hg hc)
  let S : Set E := {x | -R ≤ g x}
  have hS_null : NullMeasurableSet S μ := nullMeasurableSet_le aemeasurable_const hg_meas
  have h_ind_le : ∀ x : E,
      S.indicator (fun _ ↦ 2 * max M 0) x ≤ max (g x - c₀) 0 ^ (renyiConj α - 1) := fun x ↦ by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; have hgx : -R ≤ g x := hx
      rw [show 2 * max M 0 = ((2 * max M 0) ^ (α - 1)) ^ (renyiConj α - 1) by
        rw [← Real.rpow_mul (by positivity), renyiConj_sub_one hα, mul_inv_cancel₀ hα1.ne',
          Real.rpow_one]]
      exact Real.rpow_le_rpow (by positivity)
        (le_trans (by dsimp only [c₀]; linarith) (le_max_left _ _)) hβ1.le
    · rw [Set.indicator_of_notMem hx]; exact Real.rpow_nonneg (le_max_right _ _) _
  have hint_le : ∫ x, S.indicator (fun _ ↦ 2 * max M 0) x ∂μ ≤ posPartMoment α μ g c₀ := by
    rw [posPartMoment_def]
    exact integral_mono ((integrable_const _).indicator₀ hS_null)
      (integrable_posPart_sub_rpow_sub_one hα hg_meas hg c₀) h_ind_le
  rw [integral_indicator₀ hS_null, setIntegral_const, smul_eq_mul] at hint_le
  have h_half : (1 / 2 : ℝ) ≤ μ.real S := by
    rw [measureReal_def]; simpa using ENNReal.toReal_mono (measure_ne_top μ S) hRmeas
  linarith [le_max_left M 0,
    mul_le_mul_of_nonneg_right h_half (by positivity : 0 ≤ 2 * max M 0)]

/-- **Existence and uniqueness of the shifted-truncated power threshold**: on a probability space,
if $1 < \alpha$, $g$ is $\mu$-measurable, and $g_+ \in L^\beta(\mu)$, then for every $b > 0$ there
exists a unique $c \in \mathbb{R}$ solving $\int (g - c)_+^{\beta - 1}\,d\mu = b$. -/
theorem existsUnique_posPartMoment_eq {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {b : ℝ} (hb : 0 < b) :
    ∃! c : ℝ, posPartMoment α μ g c = b := by
  obtain ⟨c_hi, hc_hi⟩ := (((tendsto_posPartMoment_atTop hα hg_meas hg).eventually
    (gt_mem_nhds hb)).and (eventually_ge_atTop 0)).exists
  obtain ⟨c_lo, hc_lo⟩ := ((tendsto_atTop.mp (tendsto_posPartMoment_atBot hα hg_meas hg) b).and
    (eventually_le_atBot c_hi)).exists
  obtain ⟨c, _, hc_eq⟩ := intermediate_value_Icc' hc_lo.2
    (continuous_posPartMoment hα hg_meas hg).continuousOn ⟨hc_hi.1.le, hc_lo.1⟩
  refine ⟨c, hc_eq, fun c' hc'_eq ↦ ?_⟩
  rcases lt_trichotomy c' c with hlt | rfl | hgt
  · linarith [posPartMoment_lt_of_lt_of_pos hα hg_meas hg hlt (hc'_eq.symm ▸ hb)]
  · rfl
  · linarith [posPartMoment_lt_of_lt_of_pos hα hg_meas hg hgt (hc_eq.symm ▸ hb)]

/-- Optimal threshold $c \in \mathbb{R}$ solving $\int (g - c)_+^{\beta - 1}\,d\mu = 1$. -/
noncomputable def holderMaximizerThreshold {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) : ℝ :=
  (existsUnique_posPartMoment_eq hα hg_meas hg zero_lt_one).choose

/-- Specification of `holderMaximizerThreshold`: the moment equals `1`. -/
theorem holderMaximizerThreshold_spec {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) :
    posPartMoment α μ g (holderMaximizerThreshold hα hg_meas hg) = 1 :=
  (existsUnique_posPartMoment_eq hα hg_meas hg zero_lt_one).choose_spec.1

/-- Uniqueness of `holderMaximizerThreshold` among real thresholds with unit moment. -/
theorem holderMaximizerThreshold_unique {μ : Measure E} [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 1 < α) {g : E → ℝ} (hg_meas : AEMeasurable g μ)
    (hg : MemLp (fun x ↦ max (g x) 0) (ENNReal.ofReal (renyiConj α)) μ) {c : ℝ}
    (hc : posPartMoment α μ g c = 1) : c = holderMaximizerThreshold hα hg_meas hg :=
  (existsUnique_posPartMoment_eq hα hg_meas hg zero_lt_one).choose_spec.2 c hc

end PosPartMoment

end Papers.arxiv_2510_26002
