module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angha Agarwal, Antti V. Vähäkangas,
   "Limits at infinity for Hajłasz-Sobolev functions in metric spaces", arXiv:2506.05037v1,
   https://arxiv.org/abs/2506.05037v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05037.Quasicontinuous.ContinuousDensity
public import Papers.arxiv_2506_05037.Quasicontinuous.Localization
public import Papers.arxiv_2506_05037.Quasicontinuous.MedianMaximal

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Quasicontinuous Representatives of Hajłasz–Sobolev Functions

This module formalizes the existence and median-limit formula for $M^{s,p}$-quasicontinuous
representatives of functions in $\dot{M}^{s,p}(X)$ ($0 < s \le 1$, $0 < p < \infty$) under the
standing metric measure assumptions, under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2506.05037».medianLimsup`,
  `Papers.«arxiv-2506.05037».medianLimsup_def`:
  the pointwise upper limit of centered ball medians $u^*(x) = \limsup_{r \to 0^+} m_u(B(x, r))$.
* `Papers.«arxiv-2506.05037».exists_quasicontinuous_medianLimsup_of_memHajlasz`:
  quasicontinuous representative theorem for functions $w \in M^{s,p}(X)$.
* `Papers.«arxiv-2506.05037».exists_quasicontinuous_medianLimsup`:
  existence of the $M^{s,p}$-quasicontinuous representative
  $u^* = \limsup_{r \to 0^+} m_u(B(\cdot, r))$ with
  $\mathrm{Cap}_{M^{s,p}}(\{x \mid \lim_{r \to 0^+} m_u(B(x, r)) \neq u^*(x)\}) = 0$ for every
  $u \in \dot{M}^{s,p}(X)$.
* `Papers.«arxiv-2506.05037».hajlaszCapacity_eq_zero_ne_medianLimsup`:
  $M^{s,p}$-quasieverywhere coincidence of any $M^{s,p}$-quasicontinuous representative of
  $u \in \dot{M}^{s,p}(X)$ with `medianLimsup μ u`.

## Source correspondence

* `AV_Limit_at_infinity.tex`, Section 4 (`s.function_spaces`,
  `thm:quasicont repesent`, equation `(represent)`).
-/

@[expose] public section

namespace Papers.arxiv_2506_05037

open MeasureTheory Set Filter ENNReal
open scoped NNReal Topology

noncomputable section

section QuasicontinuousRepresentative

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Pointwise upper limit of centered ball medians `u*(x) = limsup_{r → 0⁺} m_u(B(x, r))`. -/
def medianLimsup (μ : Measure X) (u : X → EReal) (x : X) : EReal :=
  Filter.limsup (fun r : ℝ ↦ (median μ u (Metric.ball x r) : EReal)) (𝓝[>] 0)

lemma medianLimsup_def (μ : Measure X) (u : X → EReal) (x : X) :
    medianLimsup μ u x =
      Filter.limsup (fun r : ℝ ↦ (median μ u (Metric.ball x r) : EReal)) (𝓝[>] 0) :=
  rfl

private lemma ereal_sub_sub_le_add {w : EReal} {a b δ : ℝ} (hba : |b - a| ≤ δ) :
    (w - (a : EReal)) - (δ : EReal) ≤ w - (b : EReal) ∧
      w - (b : EReal) ≤ (w - (a : EReal)) + (δ : EReal) := by
  have h1 : a - δ ≤ b := by linarith [(abs_sub_le_iff.mp hba).2]
  have h2 : b ≤ a + δ := by linarith [(abs_sub_le_iff.mp hba).1]
  cases w with
  | bot => simp
  | top => simp
  | coe r =>
    simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact ⟨by linarith, by linarith⟩

private lemma abs_median_ball_sub_le_of_medianMaximal [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {w : X → EReal} (hw : InL0 μ w) {v : X → ℝ} (hv : Continuous v)
    {x : X} {M : ℝ} (hM : 0 ≤ M)
    (hmax : medianMaximal μ (fun z ↦ w z - (v z : EReal)) x ≤ ENNReal.ofReal M)
    {r δ : ℝ} (hr : 0 < r)
    (hosc : ∀ z ∈ Metric.ball x r, |v z - v x| ≤ δ) :
    |median μ w (Metric.ball x r) - v x| ≤ M + δ := by
  let B : Set X := Metric.ball x r
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < μ B := hstand.measure_ball_pos x hr
  have hB_top : μ B < ⊤ := hstand.measure_ball_lt_top x hr
  have hvL0 : InL0 μ (fun z ↦ (v z : EReal)) := InL0.of_continuous μ hv
  have hwvL0 : InL0 μ (fun z ↦ w z - (v z : EReal)) := hw.sub hvL0
  have hlow : median μ w B - v x - δ ≤ median μ (fun z ↦ w z - (v z : EReal)) B := by
    rw [median_sub_const hw hB_meas hB_pos hB_top (v x),
      median_sub_const (hw.sub_const (v x)) hB_meas hB_pos hB_top δ]
    exact median_mono ((hw.sub_const (v x)).sub_const δ) hwvL0 hB_meas hB_pos hB_top
      fun z hz ↦ (ereal_sub_sub_le_add (hosc z hz)).1
  have hhigh : median μ (fun z ↦ w z - (v z : EReal)) B ≤ median μ w B - v x + δ := by
    rw [median_sub_const hw hB_meas hB_pos hB_top (v x),
      median_add_const (hw.sub_const (v x)) hB_meas hB_pos hB_top δ]
    exact median_mono hwvL0 ((hw.sub_const (v x)).add_const δ) hB_meas hB_pos hB_top
      fun z hz ↦ (ereal_sub_sub_le_add (hosc z hz)).2
  have hmed_bd : |median μ (fun z ↦ w z - (v z : EReal)) B| ≤ M := by
    have h1 : ENNReal.ofReal |median μ (fun z ↦ w z - (v z : EReal)) B| ≤
        medianMaximal μ (fun z ↦ w z - (v z : EReal)) x := by
      rw [medianMaximal_def]
      exact le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
        ENNReal.ofReal |median μ (fun z ↦ w z - (v z : EReal)) (Metric.ball x r)|) r hr
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp (h1.trans hmax)
  rcases abs_le.mp hmed_bd with ⟨hml, hmr⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Existence of the quasicontinuous median-limsup representative for `w ∈ M^{s,p}(X)`. -/
theorem exists_quasicontinuous_medianLimsup_of_memHajlasz [OpensMeasurableSpace X]
    {c_μ c_R κ : ℝ} {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ)
    {s p : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hp : 0 < p)
    {w : X → EReal} (hw : MemHajlasz s p μ w) :
    ∃ E : Set X, hajlaszCapacity s p μ E = 0 ∧
      (∀ x ∉ E,
        medianLimsup μ w x ≠ ⊥ ∧ medianLimsup μ w x ≠ ⊤ ∧
        Tendsto (fun r : ℝ ↦ median μ w (Metric.ball x r)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ w x).toReal) ∧
        Tendsto (fun r : ℝ ↦ (median μ w (Metric.ball x r) : EReal)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ w x))) ∧
      IsMSpQuasicontinuous s p μ (medianLimsup μ w) ∧
      medianLimsup μ w =ᵐ[μ] w := by
  classical
  have : μ.IsComplete := hstand.isComplete
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨C_M, -, hCM_top, hmax_le⟩ := hajlaszCapacity_median_maximal_le hstand hs0 hs1 hp
  obtain ⟨c_sub, -, hc_sub_top, hcap_iUnion⟩ := hajlaszCapacity_iUnion_le s hp μ
  let t : ℕ → ℝ≥0∞ := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ k
  have ht_pos : ∀ k, 0 < t k := fun k ↦
    pos_iff_ne_zero.mpr (pow_ne_zero k (ENNReal.inv_ne_zero.mpr ofNat_ne_top))
  have ht_top : ∀ k, t k ≠ ⊤ := fun k ↦ pow_ne_top (ENNReal.inv_lt_top.mpr two_pos).ne
  have ht_le1 : ∀ k, t k ≤ 1 := fun k ↦ pow_le_one₀ (by positivity) (by norm_num)
  have ht_ofReal : ∀ k, t k = ENNReal.ofReal ((2⁻¹ : ℝ) ^ k) := fun k ↦ by
    dsimp only [t]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos zero_lt_two,
      ENNReal.ofReal_ofNat]
  let q : ℝ≥0∞ := (4⁻¹ : ℝ≥0∞)
  have hq_pos : 0 < q := ENNReal.inv_pos.mpr ofNat_ne_top
  have hq_top : q ≠ ⊤ := (ENNReal.inv_lt_top.mpr (by norm_num : (0 : ℝ≥0∞) < 4)).ne
  have hq_lt1 : q < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  let ε : ℕ → ℝ≥0∞ := fun k ↦ t k * (q ^ k) ^ (1 / p)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦
    ENNReal.mul_pos (ht_pos k).ne'
      (ENNReal.rpow_pos (pos_iff_ne_zero.mpr (pow_ne_zero k hq_pos.ne')) (pow_ne_top hq_top)).ne'
  have hv_pick : ∀ k : ℕ, ∃ v : X → ℝ, Continuous v ∧ MemHajlasz s p μ (fun x ↦ (v x : EReal)) ∧
      hajlaszNorm s p μ (fun x ↦ w x - (v x : EReal)) < ε k :=
    fun k ↦ exists_continuous_memHajlasz_tendsto hs0 hs1 hp hw (ε k) (hε_pos k)
  let v : ℕ → X → ℝ := fun k ↦ (hv_pick k).choose
  have hv_cont : ∀ k, Continuous (v k) := fun k ↦ (hv_pick k).choose_spec.1
  have hv_mem : ∀ k, MemHajlasz s p μ (fun x ↦ w x - (v k x : EReal)) := fun k ↦
    hw.sub hp (hv_pick k).choose_spec.2.1
  have hv_norm : ∀ k, hajlaszNorm s p μ (fun x ↦ w x - (v k x : EReal)) < ε k :=
    fun k ↦ (hv_pick k).choose_spec.2.2
  let A : ℕ → Set X := fun k ↦ {x | t k < medianMaximal μ (fun z ↦ w z - (v k z : EReal)) x}
  have hA_cap : ∀ k, hajlaszCapacity s p μ (A k) ≤ C_M * q ^ k := fun k ↦ by
    refine (hmax_le (hv_mem k) (ht_pos k) (ht_top k)).trans (mul_le_mul_right ?_ _)
    have hdiv : hajlaszNorm s p μ (fun z ↦ w z - (v k z : EReal)) / t k ≤ (q ^ k) ^ (1 / p) := by
      refine (ENNReal.div_le_div_right (hv_norm k).le _).trans_eq ?_
      dsimp only [ε]
      rw [mul_comm (t k), ENNReal.mul_div_cancel_right (ht_pos k).ne' (ht_top k)]
    refine (ENNReal.rpow_le_rpow hdiv hp.le).trans_eq ?_
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  let E_tail : ℕ → Set X := fun m ↦ ⋃ j : ℕ, A (m + j)
  have hE_tail_cap : ∀ m, hajlaszCapacity s p μ (E_tail m) ≤ c_sub * C_M * (q ^ m * (1 - q)⁻¹) :=
    fun m ↦ by
      have h1 := (hcap_iUnion (fun j ↦ A (m + j))).trans
        (mul_le_mul_right (tsum_le_tsum fun j ↦ hA_cap (m + j)) c_sub)
      refine h1.trans_eq ?_
      simp_rw [ENNReal.tsum_mul_left, pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric q]
      ring
  have h1q_pos : 0 < 1 - q := tsub_pos_of_lt hq_lt1
  have htail_tend :
      Tendsto (fun m : ℕ ↦ c_sub * C_M * (q ^ m * (1 - q)⁻¹)) atTop (𝓝 0) := by
    have hq_tend := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt1
    have hmul1 : Tendsto (fun m : ℕ ↦ q ^ m * (1 - q)⁻¹) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hq_tend (Or.inr (ENNReal.inv_ne_top.mpr h1q_pos.ne'))
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hmul1
      (Or.inr (ENNReal.mul_ne_top hc_sub_top.ne hCM_top))
  let E_lim : Set X := ⋂ m : ℕ, E_tail m
  have hE_lim_cap : hajlaszCapacity s p μ E_lim = 0 := by
    refine le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds htail_tend (Eventually.of_forall fun m ↦ ?_))
      bot_le
    exact (hajlaszCapacity_mono (iInter_subset E_tail m)).trans (hE_tail_cap m)
  have hE_lim_null : μ E_lim = 0 := measure_eq_zero_of_hajlaszCapacity_eq_zero hp hE_lim_cap
  have hx_not_tail_le : ∀ {m : ℕ} {x : X}, x ∉ E_tail m → ∀ j ≥ m,
      medianMaximal μ (fun z ↦ w z - (v j z : EReal)) x ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ j) := by
    intro m x hx j hj
    rw [← ht_ofReal j]
    refine not_lt.mp fun hlt ↦ hx (mem_iUnion.mpr ⟨j - m, ?_⟩)
    rw [Nat.add_sub_of_le hj]
    exact hlt
  have hv_cauchy_tail : ∀ m : ℕ, ∀ x ∉ E_tail m, ∀ k ≥ m, ∀ l ≥ m,
      |v k x - v l x| ≤ (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ l := by
    intro m x hx k hk l hl
    have h_delta : ∀ δ : ℝ, 0 < δ → |v k x - v l x| ≤ (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ l + 2 * δ := by
      intro δ hδ
      obtain ⟨r₁, hr₁, hosc₁⟩ := Metric.continuous_iff.mp (hv_cont k) x δ hδ
      obtain ⟨r₂, hr₂, hosc₂⟩ := Metric.continuous_iff.mp (hv_cont l) x δ hδ
      let r : ℝ := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have h1 := abs_median_ball_sub_le_of_medianMaximal hstand hw.inL0 (hv_cont k)
        (by positivity) (hx_not_tail_le hx k hk) hr
        fun z hz ↦ (hosc₁ z (hz.trans_le (min_le_left _ _))).le
      have h2 := abs_median_ball_sub_le_of_medianMaximal hstand hw.inL0 (hv_cont l)
        (by positivity) (hx_not_tail_le hx l hl) hr
        fun z hz ↦ (hosc₂ z (hz.trans_le (min_le_right _ _))).le
      have htri : |v k x - v l x| ≤
          |median μ w (Metric.ball x r) - v k x| + |median μ w (Metric.ball x r) - v l x| := by
        rw [abs_sub_comm (median μ w (Metric.ball x r)) (v k x)]
        exact abs_sub_le (v k x) (median μ w (Metric.ball x r)) (v l x)
      linarith
    by_contra! hgt
    let δ : ℝ := (|v k x - v l x| - ((2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ l)) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have := h_delta δ hδ
    dsimp only [δ] at this
    linarith
  let v_lim : X → ℝ := fun x ↦ limUnder atTop (fun k ↦ v k x)
  have hv_lim_tendsto : ∀ x ∉ E_lim, Tendsto (fun k ↦ v k x) atTop (𝓝 (v_lim x)) := by
    intro x hx
    have hex_m : ∃ m : ℕ, x ∉ E_tail m := by
      by_contra! hall
      exact hx (mem_iInter.mpr hall)
    obtain ⟨m, hm⟩ := hex_m
    have hcauchy : CauchySeq (fun k ↦ v k x) := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      have ht2 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      obtain ⟨N, hN⟩ := (ht2.eventually (gt_mem_nhds (half_pos hδ))).exists_forall_of_atTop
      refine ⟨max m N, fun k hk l hl ↦ ?_⟩
      rw [Real.dist_eq]
      have hk' := hv_cauchy_tail m x hm k (le_trans (le_max_left _ _) hk) l
        (le_trans (le_max_left _ _) hl)
      linarith [hN k (le_trans (le_max_right _ _) hk), hN l (le_trans (le_max_right _ _) hl)]
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hcauchy)
  have hv_diff_tail : ∀ m : ℕ, ∀ x ∉ E_tail m, ∀ k ≥ m, |v k x - v_lim x| ≤ (2⁻¹ : ℝ) ^ k := by
    intro m x hx k hk
    have hx_lim : x ∉ E_lim := fun h ↦ hx (mem_iInter.mp h m)
    have htend : Tendsto (fun l : ℕ ↦ |v k x - v l x|) atTop (𝓝 |v k x - v_lim x|) :=
      (tendsto_const_nhds.sub (hv_lim_tendsto x hx_lim)).abs
    have h2 : Tendsto (fun l : ℕ ↦ (2⁻¹ : ℝ) ^ k + (2⁻¹ : ℝ) ^ l) atTop (𝓝 ((2⁻¹ : ℝ) ^ k + 0)) :=
      tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num))
    rw [add_zero] at h2
    exact le_of_tendsto_of_tendsto htend h2
      (eventually_atTop.mpr ⟨m, fun l hl ↦ hv_cauchy_tail m x hx k hk l hl⟩)
  have hlim_real : ∀ x ∉ E_lim,
      Tendsto (fun r : ℝ ↦ median μ w (Metric.ball x r)) (𝓝[>] 0) (𝓝 (v_lim x)) := by
    intro x hx
    have hex_m : ∃ m : ℕ, x ∉ E_tail m := by
      by_contra! hall
      exact hx (mem_iInter.mpr hall)
    obtain ⟨m, hm⟩ := hex_m
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    have ht2 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
    obtain ⟨k, hk_m, hk_lt⟩ := ((eventually_ge_atTop m).and
      (ht2.eventually (gt_mem_nhds (by positivity : 0 < δ / 3)))).exists
    obtain ⟨r₀, hr₀, hosc⟩ := Metric.continuous_iff.mp (hv_cont k) x (δ / 3) (by positivity)
    refine ⟨r₀, hr₀, fun {r} hr_pos hr_lt ↦ ?_⟩
    rw [mem_Ioi] at hr_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_lt
    have hosc_r : ∀ z ∈ Metric.ball x r, |v k z - v k x| ≤ δ / 3 := fun z hz ↦
      (hosc z (hz.trans hr_lt)).le
    have h1 := abs_median_ball_sub_le_of_medianMaximal hstand hw.inL0 (hv_cont k) (by positivity)
      (hx_not_tail_le hm k hk_m) hr_pos hosc_r
    have h2 := hv_diff_tail m x hm k hk_m
    rw [Real.dist_eq]
    have htri : |median μ w (Metric.ball x r) - v_lim x| ≤
        |median μ w (Metric.ball x r) - v k x| + |v k x - v_lim x| :=
      abs_sub_le _ _ _
    linarith
  have hlim_all : ∀ x ∉ E_lim,
      medianLimsup μ w x = (v_lim x : EReal) ∧
      medianLimsup μ w x ≠ ⊥ ∧ medianLimsup μ w x ≠ ⊤ ∧
      Tendsto (fun r : ℝ ↦ median μ w (Metric.ball x r)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ w x).toReal) ∧
      Tendsto (fun r : ℝ ↦ (median μ w (Metric.ball x r) : EReal)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ w x)) := by
    intro x hx
    have hr := hlim_real x hx
    have he : Tendsto (fun r : ℝ ↦ (median μ w (Metric.ball x r) : EReal)) (𝓝[>] 0)
        (𝓝 (v_lim x : EReal)) := EReal.tendsto_coe.mpr hr
    have hls : medianLimsup μ w x = (v_lim x : EReal) := by
      rw [medianLimsup_def]; exact he.limsup_eq
    refine ⟨hls, ?_, ?_, ?_, ?_⟩
    · rw [hls]; exact EReal.coe_ne_bot _
    · rw [hls]; exact EReal.coe_ne_top _
    · rw [hls, EReal.toReal_coe]; exact hr
    · rw [hls]; exact he
  have hae_eq : medianLimsup μ w =ᵐ[μ] w := by
    let f : ℕ → X → ℝ≥0∞ := fun k x ↦ (w x - (v k x : EReal)).abs ^ p
    have hf_meas : ∀ k, Measurable (f k) := fun k ↦
      (measurable_ereal_abs.comp (hw.inL0.measurable.sub
        (hv_cont k).measurable.coe_real_ereal)).pow_const p
    have hf_int : ∀ k, ∫⁻ x, f k x ∂μ ≤ q ^ k := fun k ↦ by
      have hlp : lpQuasiNorm p μ (fun x ↦ (w x - (v k x : EReal)).abs) ≤ ε k :=
        (le_self_add.trans_eq (hajlaszNorm_def s p μ _).symm).trans (hv_norm k).le
      have hpow := (lpQuasiNorm_rpow hp μ _).symm ▸ ENNReal.rpow_le_rpow hlp hp.le
      refine hpow.trans ?_
      dsimp only [ε]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hp.ne', ENNReal.rpow_one]
      have htp : t k ^ p ≤ 1 := ENNReal.rpow_le_one (ht_le1 k) hp.le
      simpa only [one_mul] using mul_le_mul_left htp (q ^ k)
    have htsum_int : ∫⁻ x, ∑' k, f k x ∂μ < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hf_meas k).aemeasurable]
      refine (tsum_le_tsum hf_int).trans_lt ?_
      rw [ENNReal.tsum_geometric q]
      exact ENNReal.inv_lt_top.mpr h1q_pos
    have hae_tsum : ∀ᵐ x ∂μ, (∑' k, f k x) ≠ ⊤ :=
      (ae_lt_top (Measurable.tsum hf_meas) htsum_int.ne).mono fun _ h ↦ h.ne
    have hae_notE : ∀ᵐ x ∂μ, x ∉ E_lim := by
      rw [ae_iff, show {a : X | ¬ a ∉ E_lim} = E_lim by ext a; simp]
      exact hE_lim_null
    filter_upwards [hae_tsum, hae_notE, hw.inL0.ae_finite] with x hx_sum hxE ⟨hxb, hxt⟩
    have hfp_tend : Tendsto (fun k ↦ f k x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx_sum
    have habs_tend : Tendsto (fun k ↦ (w x - (v k x : EReal)).abs) atTop (𝓝 0) := by
      have hpow := (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp hfp_tend
      simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] at hpow
      refine hpow.congr fun k ↦ ?_
      dsimp only [f]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    have habs_tend2 : Tendsto (fun k ↦ (w x - (v k x : EReal)).abs) atTop
        (𝓝 (ENNReal.ofReal |(w x).toReal - v_lim x|)) := by
      have h1 : Tendsto (fun k ↦ ENNReal.ofReal |(w x).toReal - v k x|) atTop
          (𝓝 (ENNReal.ofReal |(w x).toReal - v_lim x|)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (hv_lim_tendsto x hxE)).abs
      refine h1.congr fun k ↦ ?_
      conv_rhs => rw [← EReal.coe_toReal hxt hxb, abs_sub_coe]
    have heq0 : ENNReal.ofReal |(w x).toReal - v_lim x| = 0 :=
      tendsto_nhds_unique habs_tend2 habs_tend
    have hdiff0 : (w x).toReal - v_lim x = 0 :=
      abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp heq0) (abs_nonneg _))
    rw [(hlim_all x hxE).1, show v_lim x = (w x).toReal by linarith, EReal.coe_toReal hxt hxb]
  have hqc : IsMSpQuasicontinuous s p μ (medianLimsup μ w) := by
    refine ⟨hw.inL0.congr_ae hae_eq.symm, fun δ hδ ↦ ?_⟩
    obtain ⟨m, hm⟩ := (htail_tend.eventually (gt_mem_nhds hδ)).exists
    refine ⟨E_tail m, (hE_tail_cap m).trans_lt hm, ?_, ?_⟩
    · intro x hx
      have hx_lim : x ∉ E_lim := fun h ↦ hx (mem_iInter.mp h m)
      exact ⟨(hlim_all x hx_lim).2.1, (hlim_all x hx_lim).2.2.1⟩
    · have hunif : TendstoUniformlyOn v v_lim atTop (E_tail m)ᶜ := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro η hη
        have ht2 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
        obtain ⟨K, hKm, hK_lt⟩ :=
          ((eventually_ge_atTop m).and (ht2.eventually (gt_mem_nhds hη))).exists
        refine eventually_atTop.mpr ⟨K, fun k hk x hx ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact (hv_diff_tail m x hx k (hKm.trans hk)).trans_lt
          ((pow_le_pow_of_le_one (by positivity) (by norm_num) hk).trans_lt hK_lt)
      have hcont_v : ContinuousOn v_lim (E_tail m)ᶜ :=
        hunif.continuousOn (Eventually.of_forall fun k ↦ (hv_cont k).continuousOn).frequently
      refine hcont_v.congr fun x hx ↦ ?_
      have hx_lim : x ∉ E_lim := fun h ↦ hx (mem_iInter.mp h m)
      rw [(hlim_all x hx_lim).1, EReal.toReal_coe]
  exact ⟨E_lim, hE_lim_cap, fun x hx ↦ (hlim_all x hx).2, hqc, hae_eq⟩

/-- **Existence of quasicontinuous representative (`thm:quasicont repesent`)**: for every
`u ∈ \dot{M}^{s,p}(X)` (`0 < s ≤ 1`, `0 < p < ∞`), `u*(x) = limsup_{r → 0⁺} m_u(B(x, r))`
is finite and equals `lim_{r → 0⁺} m_u(B(x, r))` outside a set `E` with `Cap_{M^{s,p}}(E) = 0`,
and `u*` is an `M^{s,p}`-quasicontinuous representative of `u`. -/
theorem exists_quasicontinuous_medianLimsup [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) {u : X → EReal} (hu : MemDotHajlasz s p μ u) :
    ∃ E : Set X, hajlaszCapacity s p μ E = 0 ∧
      (∀ x ∉ E,
        medianLimsup μ u x ≠ ⊥ ∧ medianLimsup μ u x ≠ ⊤ ∧
        Tendsto (fun r : ℝ ↦ median μ u (Metric.ball x r)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ u x).toReal) ∧
        Tendsto (fun r : ℝ ↦ (median μ u (Metric.ball x r) : EReal)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ u x))) ∧
      IsMSpQuasicontinuous s p μ (medianLimsup μ u) ∧
      medianLimsup μ u =ᵐ[μ] u := by
  classical
  have : μ.IsComplete := hstand.isComplete
  obtain ⟨O⟩ := hstand.nonempty
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hR_pos : ∀ n, 0 < R n := fun n ↦ by positivity
  let w : ℕ → X → EReal := fun n x ↦ ((plateauCutoff O (R n) x : ℝ) : EReal) * u x
  have hw_cut : ∀ n, MemHajlasz s p μ (w n) ∧ ∀ x ∈ Metric.ball O (R n), w n x = u x :=
    fun n ↦ cutoff_memHajlasz_of_memDotHajlasz hstand hs0 hs1 hp hu O (hR_pos n)
  have hw_mem : ∀ n, MemHajlasz s p μ (w n) := fun n ↦ (hw_cut n).1
  have hw_eq : ∀ n, ∀ x ∈ Metric.ball O (R n), w n x = u x := fun n ↦ (hw_cut n).2
  have hrep : ∀ n : ℕ, ∃ E_n : Set X, hajlaszCapacity s p μ E_n = 0 ∧
      (∀ x ∉ E_n,
        medianLimsup μ (w n) x ≠ ⊥ ∧ medianLimsup μ (w n) x ≠ ⊤ ∧
        Tendsto (fun r : ℝ ↦ median μ (w n) (Metric.ball x r)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ (w n) x).toReal) ∧
        Tendsto (fun r : ℝ ↦ (median μ (w n) (Metric.ball x r) : EReal)) (𝓝[>] 0)
          (𝓝 (medianLimsup μ (w n) x))) ∧
      IsMSpQuasicontinuous s p μ (medianLimsup μ (w n)) ∧
      medianLimsup μ (w n) =ᵐ[μ] w n :=
    fun n ↦ exists_quasicontinuous_medianLimsup_of_memHajlasz hstand hs0 hs1 hp (hw_mem n)
  let E_n : ℕ → Set X := fun n ↦ (hrep n).choose
  have hEn_cap : ∀ n, hajlaszCapacity s p μ (E_n n) = 0 := fun n ↦ (hrep n).choose_spec.1
  have hEn_lim : ∀ n, ∀ x ∉ E_n n,
      medianLimsup μ (w n) x ≠ ⊥ ∧ medianLimsup μ (w n) x ≠ ⊤ ∧
      Tendsto (fun r : ℝ ↦ median μ (w n) (Metric.ball x r)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ (w n) x).toReal) ∧
      Tendsto (fun r : ℝ ↦ (median μ (w n) (Metric.ball x r) : EReal)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ (w n) x)) := fun n ↦ (hrep n).choose_spec.2.1
  have hwn_qc : ∀ n, IsMSpQuasicontinuous s p μ (medianLimsup μ (w n)) :=
    fun n ↦ (hrep n).choose_spec.2.2.1
  have hwn_ae : ∀ n, medianLimsup μ (w n) =ᵐ[μ] w n := fun n ↦ (hrep n).choose_spec.2.2.2
  have hmed_ev_eq : ∀ {n : ℕ} {x : X}, x ∈ Metric.ball O (R n) →
      (fun r : ℝ ↦ median μ u (Metric.ball x r)) =ᶠ[𝓝[>] 0]
        fun r : ℝ ↦ median μ (w n) (Metric.ball x r) := by
    intro n x hx
    rw [Metric.mem_ball] at hx
    let r₀ : ℝ := R n - dist x O
    have hr₀ : 0 < r₀ := sub_pos.mpr hx
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r ⟨_, hr⟩
    refine median_congr_ae_restrict Metric.isOpen_ball.measurableSet
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet fun z hz ↦ ?_)
    have hz_ball : z ∈ Metric.ball O (R n) := by
      rw [Metric.mem_ball] at hz ⊢
      linarith [dist_triangle z x O]
    exact (hw_eq n z hz_ball).symm
  have hls_eq : ∀ {n : ℕ} {x : X}, x ∈ Metric.ball O (R n) →
      medianLimsup μ u x = medianLimsup μ (w n) x := fun {n} {x} hx ↦ by
    rw [medianLimsup_def, medianLimsup_def]
    exact limsup_congr ((hmed_ev_eq hx).mono fun r hr ↦ congrArg Real.toEReal hr)
  let E : Set X := ⋃ n : ℕ, E_n n
  obtain ⟨c_sub, hc_sub_ge1, hc_sub_top, hcap_iUnion⟩ := hajlaszCapacity_iUnion_le s hp μ
  have hE_cap : hajlaszCapacity s p μ E = 0 := by
    refine le_antisymm ((hcap_iUnion E_n).trans_eq ?_) bot_le
    simp only [hEn_cap, tsum_zero, mul_zero]
  have hE_lim : ∀ x ∉ E,
      medianLimsup μ u x ≠ ⊥ ∧ medianLimsup μ u x ≠ ⊤ ∧
      Tendsto (fun r : ℝ ↦ median μ u (Metric.ball x r)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ u x).toReal) ∧
      Tendsto (fun r : ℝ ↦ (median μ u (Metric.ball x r) : EReal)) (𝓝[>] 0)
        (𝓝 (medianLimsup μ u x)) := by
    intro x hx
    let n : ℕ := Nat.floor (dist x O) + 1
    have hx_ball : x ∈ Metric.ball O (R n) := by
      rw [Metric.mem_ball]; dsimp only [R, n]; push_cast
      exact (Nat.lt_floor_add_one (dist x O)).trans (by linarith)
    have hxn : x ∉ E_n n := fun h ↦ hx (mem_iUnion.mpr ⟨n, h⟩)
    obtain ⟨hb, ht, htr, hte⟩ := hEn_lim n x hxn
    rw [hls_eq hx_ball]
    exact ⟨hb, ht, htr.congr' (hmed_ev_eq hx_ball).symm,
      hte.congr' ((hmed_ev_eq hx_ball).symm.mono fun r hr ↦ congrArg Real.toEReal hr)⟩
  have hae : medianLimsup μ u =ᵐ[μ] u := by
    have hnull_n : ∀ n : ℕ, μ {x | medianLimsup μ (w n) x ≠ w n x} = 0 := fun n ↦
      ae_iff.mp (hwn_ae n)
    have hsub : {x | medianLimsup μ u x ≠ u x} ⊆
        ⋃ n : ℕ, {x | medianLimsup μ (w n) x ≠ w n x} := by
      intro x hx
      let n : ℕ := Nat.floor (dist x O) + 1
      have hx_ball : x ∈ Metric.ball O (R n) := by
        rw [Metric.mem_ball]; dsimp only [R, n]; push_cast
        exact (Nat.lt_floor_add_one (dist x O)).trans (by linarith)
      refine mem_iUnion.mpr ⟨n, ?_⟩
      simpa only [mem_ofPred_eq, hls_eq hx_ball, hw_eq n x hx_ball] using hx
    exact ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull_n))
  have hqc : IsMSpQuasicontinuous s p μ (medianLimsup μ u) := by
    refine ⟨hu.inL0.congr_ae hae.symm, fun ε hε ↦ ?_⟩
    let δ : ℝ≥0∞ := min ε 1
    have hδ_pos : 0 < δ := lt_min hε zero_lt_one
    have hδ_top : δ ≠ ⊤ := (min_le_right ε 1 |>.trans_lt one_lt_top).ne
    have hc_ne0 : c_sub ≠ 0 := (zero_lt_one.trans_le hc_sub_ge1).ne'
    let η : ℕ → ℝ≥0∞ := fun n ↦ (δ / (2 * c_sub)) * (2⁻¹ : ℝ≥0∞) ^ (n + 1)
    have hη_pos : ∀ n, 0 < η n := fun n ↦
      ENNReal.mul_pos (ENNReal.div_pos hδ_pos.ne'
        (ENNReal.mul_ne_top ofNat_ne_top hc_sub_top.ne)).ne'
        (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr ofNat_ne_top))
    have hG_pick : ∀ n : ℕ, ∃ G : Set X, IsOpen G ∧ hajlaszCapacity s p μ G < η n ∧
        (∀ x ∈ Gᶜ, medianLimsup μ (w n) x ≠ ⊥ ∧ medianLimsup μ (w n) x ≠ ⊤) ∧
        ContinuousOn (fun x ↦ (medianLimsup μ (w n) x).toReal) Gᶜ :=
      fun n ↦ isMSpQuasicontinuous_open (hwn_qc n) (hη_pos n)
    let G_n : ℕ → Set X := fun n ↦ (hG_pick n).choose
    let G : Set X := ⋃ n : ℕ, G_n n
    have hG_cap : hajlaszCapacity s p μ G < ε := by
      have hsum_le : ∑' n, hajlaszCapacity s p μ (G_n n) ≤ δ / (2 * c_sub) := by
        refine (tsum_le_tsum fun n ↦ (hG_pick n).choose_spec.2.1.le).trans_eq ?_
        dsimp only [η]
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, one_sub_inv_two, inv_inv,
          ENNReal.inv_mul_cancel two_ne_zero ofNat_ne_top, mul_one]
      have hmul_le : c_sub * ∑' n, hajlaszCapacity s p μ (G_n n) ≤ δ / 2 := by
        refine (mul_le_mul_right hsum_le c_sub).trans_eq ?_
        rw [ENNReal.div_eq_inv_mul, mul_comm 2 c_sub, ENNReal.mul_inv (Or.inl hc_ne0)
          (Or.inl hc_sub_top.ne), ← mul_assoc, ← mul_assoc,
          ENNReal.mul_inv_cancel hc_ne0 hc_sub_top.ne, one_mul, ← ENNReal.div_eq_inv_mul]
      exact ((hcap_iUnion G_n).trans hmul_le).trans_lt
        ((ENNReal.half_lt_self hδ_pos.ne' hδ_top).trans_le (min_le_left ε 1))
    refine ⟨G, hG_cap, ?_, ?_⟩
    · intro x hx
      let n : ℕ := Nat.floor (dist x O) + 1
      have hx_ball : x ∈ Metric.ball O (R n) := by
        rw [Metric.mem_ball]; dsimp only [R, n]; push_cast
        exact (Nat.lt_floor_add_one (dist x O)).trans (by linarith)
      have hxGn : x ∈ (G_n n)ᶜ := fun h ↦ hx (mem_iUnion.mpr ⟨n, h⟩)
      rw [hls_eq hx_ball]
      exact (hG_pick n).choose_spec.2.2.1 x hxGn
    · intro x hx
      let n : ℕ := Nat.floor (dist x O) + 1
      have hx_ball : x ∈ Metric.ball O (R n) := by
        rw [Metric.mem_ball]; dsimp only [R, n]; push_cast
        exact (Nat.lt_floor_add_one (dist x O)).trans (by linarith)
      have hxGn : x ∈ (G_n n)ᶜ := fun h ↦ hx (mem_iUnion.mpr ⟨n, h⟩)
      have hG_sub : Gᶜ ⊆ (G_n n)ᶜ := compl_subset_compl.mpr (subset_iUnion G_n n)
      have hcont_at : ContinuousWithinAt (fun y ↦ (medianLimsup μ (w n) y).toReal) Gᶜ x :=
        ((hG_pick n).choose_spec.2.2.2 x hxGn).mono hG_sub
      refine hcont_at.congr_of_eventuallyEq ?_ (by rw [hls_eq hx_ball])
      have hmem : Metric.ball O (R n) ∈ 𝓝[Gᶜ] x :=
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hx_ball)
      filter_upwards [hmem] with y hy
      rw [hls_eq hy]
  exact ⟨E, hE_cap, hE_lim, hqc, hae⟩

/-- Any `M^{s,p}`-quasicontinuous function `v` agreeing `μ`-a.e. with `u ∈ \dot{M}^{s,p}(X)`
agrees `M^{s,p}`-quasieverywhere with `medianLimsup μ u`. -/
theorem hajlaszCapacity_eq_zero_ne_medianLimsup [OpensMeasurableSpace X] {c_μ c_R κ : ℝ}
    {μ : Measure X} (hstand : IsStandingMetricMeasure c_μ c_R κ μ) {s p : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hp : 0 < p) {u v : X → EReal} (hu : MemDotHajlasz s p μ u)
    (hv_qc : IsMSpQuasicontinuous s p μ v) (hvu : v =ᵐ[μ] u) :
    hajlaszCapacity s p μ {x | v x ≠ medianLimsup μ u x} = 0 := by
  have : μ.IsComplete := hstand.isComplete
  obtain ⟨_, _, _, hu_qc, hu_ae⟩ := exists_quasicontinuous_medianLimsup hstand hs0 hs1 hp hu
  exact hajlaszCapacity_ne_eq_zero_of_ae_eq hp hv_qc hu_qc (hvu.trans hu_ae.symm)

end QuasicontinuousRepresentative

section NonVacuity

/-- Non-vacuity witness on `(NullMeasurableSpace ℝ volume, volume.completion)` for
`exists_quasicontinuous_medianLimsup`: a spike-modified function `u = {0}.indicator 1` in
`\dot{M}^{1,2}(ℝ)` whose `medianLimsup` representative equals `0` everywhere. -/
theorem exists_quasicontinuous_medianLimsup_witness_real :
    ∃ (u : NullMeasurableSpace ℝ volume → EReal) (E : Set (NullMeasurableSpace ℝ volume)),
      MemDotHajlasz 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u ∧
      hajlaszCapacity 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume)) E = 0 ∧
      IsMSpQuasicontinuous 1 2 (volume.completion : Measure (NullMeasurableSpace ℝ volume))
        (medianLimsup (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u) ∧
      medianLimsup (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u =ᵐ[
        (volume.completion : Measure (NullMeasurableSpace ℝ volume))] u ∧
      medianLimsup (volume.completion : Measure (NullMeasurableSpace ℝ volume)) u
        ((0 : ℝ) : NullMeasurableSpace ℝ volume) ≠
        u ((0 : ℝ) : NullMeasurableSpace ℝ volume) := by
  let μ : Measure (NullMeasurableSpace ℝ volume) := volume.completion
  let O : NullMeasurableSpace ℝ volume := (0 : ℝ)
  have hstand := isStandingMetricMeasure_real_completion
  let u : NullMeasurableSpace ℝ volume → EReal :=
    ({O} : Set (NullMeasurableSpace ℝ volume)).indicator 1
  have hu_ae0 : u =ᵐ[μ] (0 : NullMeasurableSpace ℝ volume → EReal) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx ↦ ?_) (hstand.measure_singleton_eq_zero O)
    by_contra hxO
    simp [u, hxO] at hx
  have hu_dot : MemDotHajlasz 1 2 μ u :=
    (MemDotHajlasz.const (s := 1) (p := 2) (by norm_num) μ 0).congr_ae hu_ae0.symm
  obtain ⟨E, hE_cap, -, hu_qc, hu_ae⟩ :=
    exists_quasicontinuous_medianLimsup hstand zero_lt_one le_rfl (by norm_num : (0 : ℝ) < 2) hu_dot
  have hmed0 : medianLimsup μ u O = 0 := by
    have hcongr : ∀ r : ℝ, median μ u (Metric.ball O r) = 0 := fun r ↦ by
      rw [median_congr_ae hu_ae0]
      change median μ (fun _ ↦ ((0 : ℝ) : EReal)) (Metric.ball O r) = 0
      rcases le_or_gt r 0 with hr | hr
      · simp [Metric.ball_eq_empty.mpr hr, median_def]
      · exact median_const (hstand.measure_ball_pos O hr) (hstand.measure_ball_lt_top O hr) 0
    simp only [medianLimsup_def, hcongr, EReal.coe_zero]
    exact tendsto_const_nhds.limsup_eq
  refine ⟨u, E, hu_dot, hE_cap, hu_qc, hu_ae, ?_⟩
  rw [hmed0]
  dsimp only [u]
  rw [Set.indicator_of_mem (Set.mem_singleton O), Pi.one_apply]
  exact zero_ne_one

end NonVacuity

end

end Papers.arxiv_2506_05037

