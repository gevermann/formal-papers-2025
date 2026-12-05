module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Cylinders
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.GeometricPressure

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Legendre–Fenchel Upper Bound for the Classical Lyapunov Spectrum

Formalization of the geometric pressure lower bound `P(t) + t α ≥ 0`, the Legendre–Fenchel upper
bound for the classical Lyapunov spectrum `L(α) = dim_H J(α)` at `α > 0`, and the `α = 0` upper
bounds for a Markov–Rényi map with tempered distortion (`arXiv:2506.16291v1`, Theorem 1.5 /
Iommi 2010, Theorem 4.1).

## Main declarations

* `MarkovRenyiMap.geometricPressure_add_mul_nonneg_of_mem_domain`:
  for `α ∈ lyapunovSpectrumDomain`, `0 ≤ P(t) + t α`.
* `MarkovRenyiMap.lyapunovSpectrum_le_legendre_of_pos`:
  for `α > 0` in `lyapunovSpectrumDomain` under tempered distortion,
  `L(α) ≤ α⁻¹ inf_{t ∈ ℝ} (P(t) + t α)`.
* `MarkovRenyiMap.lyapunovSpectrum_zero_le_sInf_lt`: `L(0) ≤ inf {t | P(t) < 0}`.
* `MarkovRenyiMap.lyapunovSpectrum_zero_le_sInf_of_isUniformlyExpanding`:
  under uniform expansion and tempered distortion, `L(0) ≤ inf {t | P(t) ≤ 0}`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291.MarkovRenyiMap

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Geometric pressure lower bound and Legendre–Fenchel upper bound -/

private lemma ereal_top_div_coe {c : ℝ} (hc : 0 < c) : (⊤ : EReal) / (c : EReal) = ⊤ := by
  rw [div_eq_mul_inv, ← EReal.coe_inv]
  exact EReal.top_mul_coe_of_pos (inv_pos.mpr hc)

private lemma ereal_coe_div_le_of_coe_le {a c : ℝ} {Z : EReal} (hc : 0 < c)
    (h : (a : EReal) ≤ Z) : ((a / c : ℝ) : EReal) ≤ Z / (c : EReal) := by
  cases Z with
  | bot => exact absurd h (EReal.bot_lt_coe a).not_ge
  | top => rw [ereal_top_div_coe hc]; exact le_top
  | coe z =>
    rw [← EReal.coe_div, EReal.coe_le_coe_iff]
    exact div_le_div_of_nonneg_right (EReal.coe_le_coe_iff.mp h) hc.le

private lemma ereal_lt_mul_of_div_lt {Z : EReal} {n : ℕ} (hn : 1 ≤ n) {B : ℝ}
    (h : Z / ((n : ℝ) : EReal) < (B : EReal)) : Z < ((B * (n : ℝ) : ℝ) : EReal) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  cases Z with
  | bot => exact EReal.bot_lt_coe _
  | top => rw [ereal_top_div_coe hn_pos] at h; exact absurd h (EReal.coe_lt_top B).not_gt
  | coe z =>
    rw [← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ hn_pos] at h
    exact EReal.coe_lt_coe_iff.mpr h

private lemma ereal_liminf_add_le_of_tendsto_coe {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto f atTop (𝓝 L)) (g : ℕ → EReal) :
    liminf (fun n : ℕ ↦ (f n : EReal) + g n) atTop ≤ (L : EReal) + liminf g atTop := by
  have hcoe : ∀ v : ℝ, (L : EReal) + liminf g atTop < (v : EReal) →
      liminf (fun n : ℕ ↦ (f n : EReal) + g n) atTop ≤ (v : EReal) := by
    intro v hv
    have hlt : liminf g atTop < ((v - L : ℝ) : EReal) := by
      cases hg : liminf g atTop with
      | bot => exact EReal.bot_lt_coe _
      | top => simp [hg] at hv
      | coe b =>
        rw [hg, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hv
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    have hr_lt' : r < v - L := EReal.coe_lt_coe_iff.mp hr_lt
    set ε : ℝ := (v - L - r) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hf_ev : ∀ᶠ n : ℕ in atTop, f n < L + ε := (tendsto_order.1 hf).2 (L + ε) (by linarith)
    have hg_freq : ∃ᶠ n : ℕ in atTop, g n < (r : EReal) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hr_gt
    refine liminf_le_of_frequently_le ((hg_freq.and_eventually hf_ev).mono fun n ⟨hgn, hfn⟩ ↦ ?_)
      (by isBoundedDefault)
    calc (f n : EReal) + g n
      _ ≤ ((L + ε : ℝ) : EReal) + (r : EReal) :=
          add_le_add (EReal.coe_le_coe_iff.mpr hfn.le) hgn.le
      _ = ((L + ε + r : ℝ) : EReal) := (EReal.coe_add _ _).symm
      _ ≤ (v : EReal) := EReal.coe_le_coe_iff.mpr (by dsimp [ε]; linarith)
  cases hsum : (L : EReal) + liminf g atTop with
  | top => exact le_top
  | bot =>
    by_contra hnot; push Not at hnot
    obtain ⟨w, _, hw_lt⟩ := EReal.exists_between_coe_real hnot
    exact hw_lt.not_ge (hcoe w (hsum ▸ EReal.bot_lt_coe w))
  | coe s =>
    by_contra hnot; push Not at hnot
    obtain ⟨w, hsw, hw_lt⟩ := EReal.exists_between_coe_real hnot
    exact hw_lt.not_ge (hcoe w (hsum ▸ hsw))

/-- For every `α ∈ M.lyapunovSpectrumDomain` and `t : ℝ`, `0 ≤ P(t) + t α`. -/
theorem geometricPressure_add_mul_nonneg_of_mem_domain (M : MarkovRenyiMap) {α : ℝ}
    (hα : α ∈ M.lyapunovSpectrumDomain) (t : ℝ) :
    0 ≤ M.geometricPressure t + ((t * α : ℝ) : EReal) := by
  obtain ⟨hα_nn, x, hx_rep, hx_tend⟩ := hα
  rw [EReal.coe_ennreal_ofReal, max_eq_left hα_nn] at hx_tend
  have hx_real : Tendsto (fun n : ℕ ↦ Real.log |deriv (M.toFun^[n]) x| / (n : ℝ))
      atTop (𝓝 α) := EReal.tendsto_coe.mp hx_tend
  have htend_lhs : Tendsto (fun n : ℕ ↦
      ((-t * (Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) : ℝ) : EReal))
      atTop (𝓝 ((-t * α : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hx_real.const_mul (-t))
  have hle : ∀ᶠ n : ℕ in atTop,
      ((-t * (Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) : ℝ) : EReal) ≤
        ENNReal.log (M.geometricPartitionSum t n) / ((n : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    let w : Fin n → ℕ+ := fun j ↦ M.coding x j.1
    have hx_cyl : x ∈ M.cylinder w := M.mem_cylinder_coding hx_rep n
    have hd_pos : 0 < |deriv (M.toFun^[n]) x| :=
      abs_pos.mpr (M.deriv_iterate_ne_zero_of_mem_repeller hx_rep n)
    have hrpow_pos : 0 < |deriv (M.toFun^[n]) x| ^ (-t) := Real.rpow_pos_of_pos hd_pos (-t)
    have hle_part : ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) ≤
        M.geometricPartitionSum t n := by
      rw [geometricPartitionSum_def]
      calc ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t))
        _ ≤ ⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t)) :=
            le_biSup (fun y ↦ ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t))) hx_cyl
        _ ≤ ∑' w' : Fin n → ℕ+,
              ⨆ y ∈ M.cylinder w', ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t)) :=
            le_tsum
              (fun w' ↦ ⨆ y ∈ M.cylinder w', ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t))) w
    have hlog_le := ENNReal.log_le_log hle_part
    rw [ENNReal.log_ofReal_of_pos hrpow_pos, Real.log_rpow hd_pos] at hlog_le
    have hdiv := ereal_coe_div_le_of_coe_le hn_pos hlog_le
    rwa [show (-t * Real.log |deriv (M.toFun^[n]) x|) / (n : ℝ) =
      -t * (Real.log |deriv (M.toFun^[n]) x| / (n : ℝ)) by ring] at hdiv
  have hP_ge : ((-t * α : ℝ) : EReal) ≤ M.geometricPressure t := by
    rw [← htend_lhs.liminf_eq, geometricPressure_def]
    exact liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
  have hadd := add_le_add_left hP_ge ((t * α : ℝ) : EReal)
  rw [← EReal.coe_add] at hadd
  have hzero : -t * α + t * α = 0 := by ring
  rwa [hzero, EReal.coe_zero] at hadd

private lemma diam_cylinder_eq_inv_deriv (M : MarkovRenyiMap) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin n → ℕ+) :
    ∃ c ∈ M.cylinder w, Metric.diam (M.cylinder w) = |deriv (M.toFun^[n]) c|⁻¹ := by
  set a := M.cylLeft w
  set b := M.cylRight w
  have hab : a < b := M.cylLeft_lt_cylRight hn w
  obtain ⟨U, _, hIcc_sub, hc1⟩ := M.exists_isOpen_contDiffOn_branchComp hn w
  have hcont : ContinuousOn (M.branchComp w) (Icc a b) := hc1.continuousOn.mono hIcc_sub
  have hdiff : DifferentiableOn ℝ (M.branchComp w) (Ioo a b) :=
    (hc1.differentiableOn one_ne_zero).mono (Ioo_subset_Icc_self.trans hIcc_sub)
  obtain ⟨c, hc_ioo, hslope⟩ := exists_deriv_eq_slope (M.branchComp w) hab hcont hdiff
  have hc_cyl : c ∈ M.cylinder w := by rwa [M.cylinder_eq_Ioo hn w]
  have habs_end : |M.branchComp w b - M.branchComp w a| = 1 := by
    have h0 : (0 : ℝ) ∈ M.branchComp w '' Icc a b :=
      (M.image_branchComp_Icc hn w).symm ▸ left_mem_Icc.mpr zero_le_one
    have h1 : (1 : ℝ) ∈ M.branchComp w '' Icc a b :=
      (M.image_branchComp_Icc hn w).symm ▸ right_mem_Icc.mpr zero_le_one
    rcases M.branchComp_strictMonoOn_or_strictAntiOn hn w with hinc | hdec
    · have hle_all : ∀ x ∈ Icc a b, M.branchComp w a ≤ M.branchComp w x ∧
          M.branchComp w x ≤ M.branchComp w b := fun x hx ↦
        ⟨hinc.monotoneOn (left_mem_Icc.mpr hab.le) hx hx.1,
         hinc.monotoneOn hx (right_mem_Icc.mpr hab.le) hx.2⟩
      obtain ⟨u, hu, hu0⟩ := h0; obtain ⟨v, hv, hv1⟩ := h1
      have ha0 : M.branchComp w a = 0 :=
        le_antisymm ((hle_all u hu).1.trans_eq hu0)
          ((M.image_branchComp_Icc hn w ▸ mem_image_of_mem _ (left_mem_Icc.mpr hab.le)).1)
      have hb1 : M.branchComp w b = 1 :=
        le_antisymm
          ((M.image_branchComp_Icc hn w ▸ mem_image_of_mem _ (right_mem_Icc.mpr hab.le)).2)
          (hv1 ▸ (hle_all v hv).2)
      rw [ha0, hb1]; norm_num
    · have hle_all : ∀ x ∈ Icc a b, M.branchComp w b ≤ M.branchComp w x ∧
          M.branchComp w x ≤ M.branchComp w a := fun x hx ↦
        ⟨hdec.antitoneOn hx (right_mem_Icc.mpr hab.le) hx.2,
         hdec.antitoneOn (left_mem_Icc.mpr hab.le) hx hx.1⟩
      obtain ⟨u, hu, hu0⟩ := h0; obtain ⟨v, hv, hv1⟩ := h1
      have hb0 : M.branchComp w b = 0 :=
        le_antisymm ((hle_all u hu).1.trans_eq hu0)
          ((M.image_branchComp_Icc hn w ▸ mem_image_of_mem _ (right_mem_Icc.mpr hab.le)).1)
      have ha1 : M.branchComp w a = 1 :=
        le_antisymm
          ((M.image_branchComp_Icc hn w ▸ mem_image_of_mem _ (left_mem_Icc.mpr hab.le)).2)
          (hv1 ▸ (hle_all v hv).2)
      rw [hb0, ha1]; norm_num
  have hderiv_eq : deriv (M.toFun^[n]) c = deriv (M.branchComp w) c :=
    (Filter.eventuallyEq_of_mem ((M.isOpen_cylinder w).mem_nhds hc_cyl)
      (M.iterate_eqOn_branchComp w)).deriv_eq
  refine ⟨c, hc_cyl, ?_⟩
  rw [M.diam_cylinder_eq hn w, hderiv_eq, hslope, abs_div, habs_end,
    abs_of_pos (sub_pos.mpr hab), one_div, inv_inv]

private lemma geometricPressure_one_le_zero (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) :
    M.geometricPressure 1 ≤ 0 := by
  obtain ⟨ρ, hρ_pos, _, hρ_tend, hρ_dist⟩ := htemp
  have hle : ∀ᶠ n : ℕ in atTop,
      ENNReal.log (M.geometricPartitionSum 1 n) / ((n : ℝ) : EReal) ≤ (ρ n : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsum_le : M.geometricPartitionSum 1 n ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) := by
      have hterm : ∀ w : Fin n → ℕ+,
          (⨆ x ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-1 : ℝ))) ≤
            ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) * volume (M.cylinder w) := by
        intro w
        obtain ⟨c, hc, hdiam⟩ := M.diam_cylinder_eq_inv_deriv hn w
        have hdc_pos : 0 < |deriv (M.toFun^[n]) c| := by
          rw [← inv_pos, ← hdiam]; exact M.diam_cylinder_pos hn w
        rw [M.volume_cylinder_eq hn w, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine iSup₂_le fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
        have hinv_eq : |deriv (M.toFun^[n]) x|⁻¹ =
            (|deriv (M.toFun^[n]) c| / |deriv (M.toFun^[n]) x|) * |deriv (M.toFun^[n]) c|⁻¹ := by
          rw [div_eq_mul_inv, mul_comm |deriv (M.toFun^[n]) c|, mul_assoc,
            mul_inv_cancel₀ hdc_pos.ne', mul_one]
        rw [Real.rpow_neg_one, hinv_eq, hdiam]
        exact mul_le_mul_of_nonneg_right (hρ_dist n w c x hc hx) (inv_nonneg.mpr (abs_nonneg _))
      have hvol_le : (∑' w : Fin n → ℕ+, volume (M.cylinder w)) ≤ 1 := by
        rw [← measure_iUnion (M.pairwise_disjoint_cylinder n)
          (fun w ↦ (M.isOpen_cylinder w).measurableSet)]
        have hsub : (⋃ w : Fin n → ℕ+, M.cylinder w) ⊆ Ioo (0 : ℝ) 1 :=
          iUnion_subset fun w x hx ↦
            M.interval_subset_Ioo_zero_one (w ⟨0, hn⟩)
              (by simpa using (mem_cylinder_iff M).mp hx ⟨0, hn⟩)
        exact (measure_mono hsub).trans_eq (by simp [Real.volume_Ioo])
      rw [geometricPartitionSum_def]
      calc (∑' w : Fin n → ℕ+,
              ⨆ x ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-1 : ℝ)))
        _ ≤ ∑' w : Fin n → ℕ+,
              ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) * volume (M.cylinder w) :=
            tsum_le_tsum hterm
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) *
              ∑' w : Fin n → ℕ+, volume (M.cylinder w) := ENNReal.tsum_mul_left
        _ ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) * 1 :=
            mul_le_mul_of_nonneg_left hvol_le zero_le
        _ = ENNReal.ofReal (Real.exp ((n : ℝ) * ρ n)) := mul_one _
    have hlog := ENNReal.log_le_log hsum_le
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
    have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hlog
    rwa [← EReal.coe_div, mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
  have hlim_le := liminf_le_liminf hle (by isBoundedDefault) (by isBoundedDefault)
  rwa [(EReal.tendsto_coe.mpr hρ_tend).liminf_eq, EReal.coe_zero] at hlim_le

/-- Legendre–Fenchel upper bound for the classical Lyapunov spectrum `L(α)` at `α > 0`. -/
theorem lyapunovSpectrum_le_legendre_of_pos (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) {α : ℝ} (hα : α ∈ M.lyapunovSpectrumDomain)
    (hα_pos : 0 < α) :
    M.lyapunovSpectrum (ENNReal.ofReal α) ≤
      ENNReal.ofReal
        (α⁻¹ * (⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))).toReal) := by
  classical
  let P_inf : EReal := ⨅ t : ℝ, (M.geometricPressure t + ((t * α : ℝ) : EReal))
  have hP_nonneg : (0 : EReal) ≤ P_inf :=
    le_iInf fun t ↦ M.geometricPressure_add_mul_nonneg_of_mem_domain hα t
  have hP_le_alpha : P_inf ≤ (α : EReal) := by
    calc P_inf ≤ M.geometricPressure 1 + ((1 * α : ℝ) : EReal) := iInf_le _ 1
      _ = M.geometricPressure 1 + (α : EReal) := by rw [one_mul]
      _ ≤ 0 + (α : EReal) := add_le_add_left (M.geometricPressure_one_le_zero htemp) (α : EReal)
      _ = (α : EReal) := zero_add _
  have hP_ne_bot : P_inf ≠ ⊥ := (lt_of_lt_of_le (EReal.bot_lt_coe 0) hP_nonneg).ne'
  have hP_ne_top : P_inf ≠ ⊤ := (lt_of_le_of_lt hP_le_alpha (EReal.coe_lt_top α)).ne
  have hP_coe : ((P_inf.toReal : ℝ) : EReal) = P_inf := EReal.coe_toReal hP_ne_top hP_ne_bot
  set s₀ : ℝ := α⁻¹ * P_inf.toReal
  have hs_upper : ∀ s : ℝ, s₀ < s → M.lyapunovSpectrum (ENNReal.ofReal α) ≤ ENNReal.ofReal s := by
    intro s hs_gt
    have hs_pos : 0 < s := by
      have h0 : (0 : ℝ) ≤ P_inf.toReal := EReal.coe_le_coe_iff.mp (hP_coe ▸ hP_nonneg)
      have hs₀_nn : 0 ≤ s₀ := mul_nonneg (inv_pos.mpr hα_pos).le h0
      linarith
    have hP_lt : P_inf < ((s * α : ℝ) : EReal) := by
      rw [← hP_coe, EReal.coe_lt_coe_iff]
      have h1 := mul_lt_mul_of_pos_left hs_gt hα_pos
      dsimp [s₀] at h1
      rwa [mul_inv_cancel_left₀ hα_pos.ne', mul_comm] at h1
    obtain ⟨t, ht_lt⟩ := iInf_lt_iff.mp hP_lt
    obtain ⟨η, hη_pos, hP_t_lt⟩ :
        ∃ η : ℝ, 0 < η ∧ M.geometricPressure t < (((s - t) * α - 4 * η : ℝ) : EReal) := by
      cases hPt : M.geometricPressure t with
      | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
      | top =>
        rw [hPt, EReal.top_add_coe] at ht_lt
        exact absurd ht_lt (EReal.coe_lt_top _).not_gt
      | coe p =>
        rw [hPt, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ht_lt
        exact ⟨((s - t) * α - p) / 8, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    set ε : ℝ := min (η / (|t - s| + 1)) (α / 4)
    have hε_pos : 0 < ε := lt_min (div_pos hη_pos (by positivity)) (by linarith)
    let J : ℕ → Set ℝ := fun M₀ ↦
      {x ∈ M.lyapunovLevelSet (ENNReal.ofReal α) |
        ∀ n ≥ M₀, |Real.log |deriv (M.toFun^[n]) x| / (n : ℝ) - α| ≤ ε}
    have hJ_cov : M.lyapunovLevelSet (ENNReal.ofReal α) ⊆ ⋃ M₀ : ℕ, J M₀ := by
      intro x hx
      have hx_tend := hx.2
      rw [EReal.coe_ennreal_ofReal, max_eq_left hα_pos.le] at hx_tend
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp (EReal.tendsto_coe.mp hx_tend) ε hε_pos
      exact mem_iUnion.mpr ⟨M₀, ⟨hx, fun n hn ↦ by
        simpa only [Real.dist_eq] using (hM₀ n hn).le⟩⟩
    have hJ_le : ∀ M₀ : ℕ, dimH (J M₀) ≤ ENNReal.ofReal s := by
      intro M₀
      obtain ⟨ρ, hρ_pos, _, hρ_tend, hρ_dist⟩ := htemp
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hρ_tend (min (η / s) (α / 4))
        (lt_min (div_pos hη_pos hs_pos) (by linarith))
      let N₂ := max (max M₀ 1) N₁
      have hfreq := frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) hP_t_lt)
      choose n hn_ge hn_lt using fun k : ℕ ↦ hfreq (max N₂ k)
      let U : ∀ k : ℕ, (Fin (n k) → ℕ+) → Set ℝ := fun k w ↦
        if (M.cylinder w ∩ J M₀).Nonempty then M.cylinder w else ∅
      let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.exp (-(α / 4) * (n k : ℝ)))
      have hr_tend : Tendsto r atTop (𝓝 0) := by
        have hlin : Tendsto (fun k : ℕ ↦ -(α / 4) * (n k : ℝ)) atTop atBot := by
          have hnk : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun B ↦
              ⟨B, fun k hk ↦ hk.trans ((le_max_right N₂ k).trans (hn_ge k))⟩)
          simpa only [Function.comp_def, neg_mul] using
            tendsto_neg_atTop_atBot.comp (hnk.const_mul_atTop (by linarith))
        simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
          (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlin)
      have hcov : ∀ k : ℕ, J M₀ ⊆ ⋃ w : Fin (n k) → ℕ+, U k w := fun k x hx ↦ by
        let w : Fin (n k) → ℕ+ := fun j ↦ M.coding x j.1
        have hxw : x ∈ M.cylinder w := M.mem_cylinder_coding hx.1.1 (n k)
        have hne : (M.cylinder w ∩ J M₀).Nonempty := ⟨x, hxw, hx⟩
        refine mem_iUnion.mpr ⟨w, ?_⟩
        dsimp [U]; split_ifs; exact hxw
      have hdiam : ∀ k : ℕ, ∀ w : Fin (n k) → ℕ+, Metric.ediam (U k w) ≤ r k := by
        intro k w
        dsimp [U]
        split_ifs with hne
        · obtain ⟨x, hxw, hxJ⟩ := hne
          have hn1 : 1 ≤ n k := (le_max_right M₀ 1).trans
            ((le_max_left _ N₁).trans ((le_max_left N₂ k).trans (hn_ge k)))
          have hnM : M₀ ≤ n k := (le_max_left M₀ 1).trans
            ((le_max_left _ N₁).trans ((le_max_left N₂ k).trans (hn_ge k)))
          have hnN : N₁ ≤ n k := (le_max_right _ N₁).trans
            ((le_max_left N₂ k).trans (hn_ge k))
          obtain ⟨c, hcw, hdiam_c⟩ := M.diam_cylinder_eq_inv_deriv hn1 w
          have hdx_pos : 0 < |deriv (M.toFun^[n k]) x| :=
            abs_pos.mpr (M.deriv_iterate_ne_zero_of_mem_repeller hxJ.1.1 (n k))
          have hdc_pos : 0 < |deriv (M.toFun^[n k]) c| := by
            rw [← inv_pos, ← hdiam_c]; exact M.diam_cylinder_pos hn1 w
          have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
          have hlog_x : (α - ε) * (n k : ℝ) ≤ Real.log |deriv (M.toFun^[n k]) x| := by
            have h1 : α - ε ≤ Real.log |deriv (M.toFun^[n k]) x| / (n k : ℝ) := by
              linarith [(abs_le.mp (hxJ.2 (n k) hnM)).1]
            rwa [le_div_iff₀ hn_pos] at h1
          have hdx_inv : |deriv (M.toFun^[n k]) x|⁻¹ ≤ Real.exp (-(α - ε) * (n k : ℝ)) := by
            rw [← Real.exp_log hdx_pos, ← Real.exp_neg]
            exact Real.exp_le_exp.mpr (by linarith)
          have hρ_le : ρ (n k) ≤ α / 4 := by
            have h := hN₁ (n k) hnN
            rw [Real.dist_eq, sub_zero, abs_of_pos (hρ_pos (n k))] at h
            exact h.le.trans (min_le_right _ _)
          have hε_le : ε ≤ α / 4 := min_le_right _ _
          have hinv_eq : |deriv (M.toFun^[n k]) c|⁻¹ =
              (|deriv (M.toFun^[n k]) x| / |deriv (M.toFun^[n k]) c|) *
                |deriv (M.toFun^[n k]) x|⁻¹ := by
            rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hdx_pos.ne', one_mul]
          rw [M.ediam_cylinder_eq hn1 w]
          refine ENNReal.ofReal_le_ofReal ?_
          calc Metric.diam (M.cylinder w)
            _ = |deriv (M.toFun^[n k]) c|⁻¹ := hdiam_c
            _ = (|deriv (M.toFun^[n k]) x| / |deriv (M.toFun^[n k]) c|) *
                  |deriv (M.toFun^[n k]) x|⁻¹ := hinv_eq
            _ ≤ Real.exp ((n k : ℝ) * ρ (n k)) * Real.exp (-(α - ε) * (n k : ℝ)) :=
                mul_le_mul (hρ_dist (n k) w x c hxw hcw) hdx_inv (inv_nonneg.mpr hdx_pos.le)
                  (Real.exp_pos _).le
            _ = Real.exp ((ρ (n k) - α + ε) * (n k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-(α / 4) * (n k : ℝ)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
        · simp
      have hsum_le : ∀ k : ℕ, ∑' w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s ≤ 1 := by
        intro k
        have hn1 : 1 ≤ n k := (le_max_right M₀ 1).trans
          ((le_max_left _ N₁).trans ((le_max_left N₂ k).trans (hn_ge k)))
        have hnM : M₀ ≤ n k := (le_max_left M₀ 1).trans
          ((le_max_left _ N₁).trans ((le_max_left N₂ k).trans (hn_ge k)))
        have hnN : N₁ ≤ n k := (le_max_right _ N₁).trans
          ((le_max_left N₂ k).trans (hn_ge k))
        have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hn1
        have hρ_le : ρ (n k) ≤ η / s := by
          have h := hN₁ (n k) hnN
          rw [Real.dist_eq, sub_zero, abs_of_pos (hρ_pos (n k))] at h
          exact h.le.trans (min_le_left _ _)
        have hsρ : s * ρ (n k) ≤ η := (le_div_iff₀' hs_pos).mp hρ_le
        have htsε : |t - s| * ε ≤ η := by
          have h2 : |t - s| * ε ≤ |t - s| * (η / (|t - s| + 1)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _)
          have h3 : |t - s| / (|t - s| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          calc |t - s| * ε ≤ (|t - s| / (|t - s| + 1)) * η := by
                linarith [show |t - s| * (η / (|t - s| + 1)) = (|t - s| / (|t - s| + 1)) * η by
                  ring]
            _ ≤ 1 * η := mul_le_mul_of_nonneg_right h3 hη_pos.le
            _ = η := one_mul η
        have hterm : ∀ w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s ≤
            ENNReal.ofReal (Real.exp (((t - s) * α + 2 * η) * (n k : ℝ))) *
              (⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-t))) := by
          intro w
          dsimp [U]
          split_ifs with hne
          · obtain ⟨x, hxw, hxJ⟩ := hne
            obtain ⟨c, hcw, hdiam_c⟩ := M.diam_cylinder_eq_inv_deriv hn1 w
            have hdx_pos : 0 < |deriv (M.toFun^[n k]) x| :=
              abs_pos.mpr (M.deriv_iterate_ne_zero_of_mem_repeller hxJ.1.1 (n k))
            have hdc_pos : 0 < |deriv (M.toFun^[n k]) c| := by
              rw [← inv_pos, ← hdiam_c]; exact M.diam_cylinder_pos hn1 w
            rw [M.ediam_cylinder_eq hn1 w, ENNReal.ofReal_rpow_of_pos (M.diam_cylinder_pos hn1 w)]
            refine le_trans ?_ (mul_le_mul_of_nonneg_left
              (le_biSup (fun y ↦ ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-t))) hxw)
              zero_le)
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hinv_eq : |deriv (M.toFun^[n k]) c|⁻¹ =
                (|deriv (M.toFun^[n k]) x| / |deriv (M.toFun^[n k]) c|) *
                  |deriv (M.toFun^[n k]) x|⁻¹ := by
              rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hdx_pos.ne', one_mul]
            have hdiam_le : Metric.diam (M.cylinder w) ≤
                Real.exp ((n k : ℝ) * ρ (n k)) * |deriv (M.toFun^[n k]) x|⁻¹ := by
              calc Metric.diam (M.cylinder w)
                _ = |deriv (M.toFun^[n k]) c|⁻¹ := hdiam_c
                _ = (|deriv (M.toFun^[n k]) x| / |deriv (M.toFun^[n k]) c|) *
                      |deriv (M.toFun^[n k]) x|⁻¹ := hinv_eq
                _ ≤ Real.exp ((n k : ℝ) * ρ (n k)) * |deriv (M.toFun^[n k]) x|⁻¹ :=
                    mul_le_mul_of_nonneg_right (hρ_dist (n k) w x c hxw hcw)
                      (inv_nonneg.mpr (abs_nonneg _))
            have hrpow_s : Metric.diam (M.cylinder w) ^ s ≤
                Real.exp (s * ρ (n k) * (n k : ℝ)) * |deriv (M.toFun^[n k]) x| ^ (-s) := by
              calc Metric.diam (M.cylinder w) ^ s
                _ ≤ (Real.exp ((n k : ℝ) * ρ (n k)) * |deriv (M.toFun^[n k]) x|⁻¹) ^ s :=
                    Real.rpow_le_rpow Metric.diam_nonneg hdiam_le hs_pos.le
                _ = Real.exp ((n k : ℝ) * ρ (n k)) ^ s * (|deriv (M.toFun^[n k]) x|⁻¹) ^ s :=
                    Real.mul_rpow (Real.exp_pos _).le (inv_nonneg.mpr (abs_nonneg _))
                _ = Real.exp (s * ρ (n k) * (n k : ℝ)) * |deriv (M.toFun^[n k]) x| ^ (-s) := by
                    rw [← Real.exp_mul, Real.inv_rpow hdx_pos.le, ← Real.rpow_neg hdx_pos.le]
                    congr 2; ring
            have hts_le : |deriv (M.toFun^[n k]) x| ^ (t - s) ≤
                Real.exp (((t - s) * α + |t - s| * ε) * (n k : ℝ)) := by
              rw [Real.rpow_def_of_pos hdx_pos, mul_comm (Real.log _)]
              refine Real.exp_le_exp.mpr ?_
              have habs_x := hxJ.2 (n k) hnM
              rw [show Real.log |deriv (M.toFun^[n k]) x| / (n k : ℝ) - α =
                  (Real.log |deriv (M.toFun^[n k]) x| - α * (n k : ℝ)) / (n k : ℝ) by
                  field_simp [hn_pos.ne'],
                abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos] at habs_x
              have h1 : (t - s) * (Real.log |deriv (M.toFun^[n k]) x| - α * (n k : ℝ)) ≤
                  |t - s| * (ε * (n k : ℝ)) :=
                (le_abs_self _).trans
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_x (abs_nonneg _))
              linarith
            have hexp_mono : Real.exp ((s * ρ (n k) + (t - s) * α + |t - s| * ε) * (n k : ℝ)) ≤
                Real.exp (((t - s) * α + 2 * η) * (n k : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le)
            calc Metric.diam (M.cylinder w) ^ s
              _ ≤ Real.exp (s * ρ (n k) * (n k : ℝ)) *
                    (|deriv (M.toFun^[n k]) x| ^ (t - s) * |deriv (M.toFun^[n k]) x| ^ (-t)) := by
                  rw [← Real.rpow_add hdx_pos, show (t - s) + -t = -s by ring]; exact hrpow_s
              _ ≤ Real.exp (s * ρ (n k) * (n k : ℝ)) *
                    (Real.exp (((t - s) * α + |t - s| * ε) * (n k : ℝ)) *
                      |deriv (M.toFun^[n k]) x| ^ (-t)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hts_le (Real.rpow_pos_of_pos hdx_pos _).le)
                    (Real.exp_pos _).le
              _ = Real.exp ((s * ρ (n k) + (t - s) * α + |t - s| * ε) * (n k : ℝ)) *
                    |deriv (M.toFun^[n k]) x| ^ (-t) := by
                  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
              _ ≤ Real.exp (((t - s) * α + 2 * η) * (n k : ℝ)) *
                    |deriv (M.toFun^[n k]) x| ^ (-t) :=
                  mul_le_mul_of_nonneg_right hexp_mono (Real.rpow_pos_of_pos hdx_pos _).le
          · simp [ENNReal.zero_rpow_of_pos hs_pos]
        have hpart_le : M.geometricPartitionSum t (n k) ≤
            ENNReal.ofReal (Real.exp (((s - t) * α - 4 * η) * (n k : ℝ))) := by
          have hlt' := ereal_lt_mul_of_div_lt hn1 (hn_lt k)
          rw [← Real.log_exp (((s - t) * α - 4 * η) * (n k : ℝ)),
            ← ENNReal.log_ofReal_of_pos (Real.exp_pos _), ENNReal.log_lt_log_iff] at hlt'
          exact hlt'.le
        rw [geometricPartitionSum_def] at hpart_le
        calc ∑' w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s
          _ ≤ ∑' w : Fin (n k) → ℕ+,
                ENNReal.ofReal (Real.exp (((t - s) * α + 2 * η) * (n k : ℝ))) *
                  (⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-t))) :=
              tsum_le_tsum hterm
          _ = ENNReal.ofReal (Real.exp (((t - s) * α + 2 * η) * (n k : ℝ))) *
                ∑' w : Fin (n k) → ℕ+,
                  (⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-t))) :=
              ENNReal.tsum_mul_left
          _ ≤ ENNReal.ofReal (Real.exp (((t - s) * α + 2 * η) * (n k : ℝ))) *
                ENNReal.ofReal (Real.exp (((s - t) * α - 4 * η) * (n k : ℝ))) :=
              mul_le_mul_of_nonneg_left hpart_le zero_le
          _ = ENNReal.ofReal (Real.exp (-2 * η * (n k : ℝ))) := by
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
          _ ≤ 1 := by
              rw [← ENNReal.ofReal_one, ← Real.exp_zero]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
      have hmeas_le := Measure.hausdorffMeasure_le_liminf_tsum s (J M₀) r hr_tend U
        (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
      have hne_top : μH[s] (J M₀) ≠ ∞ :=
        ((hmeas_le.trans (liminf_le_of_frequently_le (Eventually.of_forall hsum_le).frequently
          (by isBoundedDefault))).trans_lt ENNReal.one_lt_top).ne
      let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
      have hdim_le : dimH (J M₀) ≤ (s_nn : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hne_top
      rwa [← ENNReal.ofReal_coe_nnreal] at hdim_le
    exact (dimH_mono hJ_cov).trans ((dimH_iUnion J).symm ▸ iSup_le hJ_le)
  have htend_s : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (s₀ + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal s₀)) := by
    have h1 : Tendsto (fun k : ℕ ↦ s₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (s₀ + 0)) := by
      have hdiv0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
      exact hdiv0.const_add s₀
    rw [add_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto s₀).comp h1
  exact ge_of_tendsto htend_s (Eventually.of_forall fun k : ℕ ↦
    hs_upper _ (lt_add_of_pos_right s₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))

private lemma dimH_repeller_le_of_geometricPressure_lt_zero (M : MarkovRenyiMap) {s : ℝ}
    (hs_pos : 0 < s) (hs_lt : M.geometricPressure s < 0) :
    dimH M.repeller ≤ ENNReal.ofReal s := by
  obtain ⟨η, hη_pos, hP_lt⟩ : ∃ η : ℝ, 0 < η ∧ M.geometricPressure s < ((-2 * η : ℝ) : EReal) := by
    cases hPs : M.geometricPressure s with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | top => exact absurd (hPs ▸ hs_lt) (EReal.coe_lt_top 0).not_gt
    | coe p =>
      rw [hPs, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hs_lt
      exact ⟨-p / 4, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  have hfreq := frequently_atTop.mp (frequently_lt_of_liminf_lt (by isBoundedDefault) hP_lt)
  choose n hn_ge hn_lt using fun k : ℕ ↦ hfreq (max 1 k)
  let U : ∀ k : ℕ, (Fin (n k) → ℕ+) → Set ℝ := fun k w ↦ M.cylinder w
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (Real.exp (-(2 * η / s) * (n k : ℝ)))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hlin : Tendsto (fun k : ℕ ↦ -(2 * η / s) * (n k : ℝ)) atTop atBot := by
      have hnk : Tendsto (fun k : ℕ ↦ (n k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun B ↦
          ⟨B, fun k hk ↦ hk.trans ((le_max_right 1 k).trans (hn_ge k))⟩)
      simpa only [Function.comp_def, neg_mul] using
        tendsto_neg_atTop_atBot.comp (hnk.const_mul_atTop (div_pos (by linarith) hs_pos))
    simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hlin)
  have hcov : ∀ k : ℕ, M.repeller ⊆ ⋃ w : Fin (n k) → ℕ+, U k w := fun k x hx ↦
    mem_iUnion.mpr ⟨fun j ↦ M.coding x j.1, M.mem_cylinder_coding hx (n k)⟩
  have hpart_le : ∀ k : ℕ,
      (∑' w : Fin (n k) → ℕ+,
        ⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-s))) ≤
        ENNReal.ofReal (Real.exp (-2 * η * (n k : ℝ))) := fun k ↦ by
    have hn1 : 1 ≤ n k := (le_max_left 1 k).trans (hn_ge k)
    have hlt' := ereal_lt_mul_of_div_lt hn1 (hn_lt k)
    rw [geometricPartitionSum_def, ← Real.log_exp (-2 * η * (n k : ℝ)),
      ← ENNReal.log_ofReal_of_pos (Real.exp_pos _), ENNReal.log_lt_log_iff] at hlt'
    exact hlt'.le
  have hterm_le : ∀ k : ℕ, ∀ w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s ≤
      ⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-s)) := fun k w ↦ by
    have hn1 : 1 ≤ n k := (le_max_left 1 k).trans (hn_ge k)
    obtain ⟨c, hc, hdiam_c⟩ := M.diam_cylinder_eq_inv_deriv hn1 w
    have hdc_pos : 0 < |deriv (M.toFun^[n k]) c| := by
      rw [M.deriv_iterate_eq_prod_of_mem_cylinder hc, abs_pos]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦
        M.hext_deriv_ne (w j) _
          (M.hnbhd_sub (w j) (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hc j)))
    rw [M.ediam_cylinder_eq hn1 w, ENNReal.ofReal_rpow_of_pos (M.diam_cylinder_pos hn1 w),
      hdiam_c, Real.inv_rpow hdc_pos.le, ← Real.rpow_neg hdc_pos.le]
    exact le_biSup (fun y ↦ ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-s))) hc
  have hdiam : ∀ k : ℕ, ∀ w : Fin (n k) → ℕ+, Metric.ediam (U k w) ≤ r k := fun k w ↦ by
    have h1 : Metric.ediam (U k w) ^ s ≤ ENNReal.ofReal (Real.exp (-2 * η * (n k : ℝ))) :=
      (hterm_le k w).trans ((le_tsum (fun w' ↦
        ⨆ y ∈ M.cylinder w', ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-s))) w).trans
        (hpart_le k))
    have h2 := ENNReal.rpow_le_rpow h1 (inv_pos.mpr hs_pos).le
    rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hs_pos.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul] at h2
    refine h2.trans_eq ?_; congr 2; ring
  have hsum_le : ∀ k : ℕ, ∑' w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s ≤ 1 := fun k ↦ by
    calc ∑' w : Fin (n k) → ℕ+, Metric.ediam (U k w) ^ s
      _ ≤ ∑' w : Fin (n k) → ℕ+,
            ⨆ y ∈ M.cylinder w, ENNReal.ofReal (|deriv (M.toFun^[n k]) y| ^ (-s)) :=
          tsum_le_tsum (hterm_le k)
      _ ≤ ENNReal.ofReal (Real.exp (-2 * η * (n k : ℝ))) := hpart_le k
      _ ≤ 1 := by
          rw [← ENNReal.ofReal_one, ← Real.exp_zero]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)))
  have hmeas_le := Measure.hausdorffMeasure_le_liminf_tsum s M.repeller r hr_tend U
    (Eventually.of_forall hdiam) (Eventually.of_forall hcov)
  have hne_top : μH[s] M.repeller ≠ ∞ :=
    ((hmeas_le.trans (liminf_le_of_frequently_le (Eventually.of_forall hsum_le).frequently
      (by isBoundedDefault))).trans_lt ENNReal.one_lt_top).ne
  let s_nn : ℝ≥0 := ⟨s, hs_pos.le⟩
  have hdim_le : dimH M.repeller ≤ (s_nn : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top hne_top
  rwa [← ENNReal.ofReal_coe_nnreal] at hdim_le

private lemma nonneg_of_geometricPressure_le_zero (M : MarkovRenyiMap) {t : ℝ}
    (ht : M.geometricPressure t ≤ 0) : 0 ≤ t := by
  by_contra hlt; push Not at hlt
  have hneg : 0 < -t := neg_pos.mpr hlt
  have htop : ∀ n : ℕ, 1 ≤ n → M.geometricPartitionSum t n = ∞ := fun n hn ↦ by
    rw [geometricPartitionSum_def]; by_contra hne
    obtain ⟨B, hB⟩ := exists_nat_ge
      (∑' w : Fin n → ℕ+, ⨆ x ∈ M.cylinder w,
        ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t))).toReal
    have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
    have hγ_pos : 0 < M.γ := zero_lt_one.trans M.hγ
    have hex_k : ∃ k : ℕ+, (B : ℝ) + 1 < (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) ^ (-t * (n : ℝ)) := by
      have h1 : Tendsto (fun k : ℕ ↦ (M.C⁻¹ * (k : ℝ) ^ M.γ) ^ (-t * (n : ℝ))) atTop atTop :=
        (tendsto_rpow_atTop (mul_pos hneg (Nat.cast_pos.mpr hn))).comp
          (((tendsto_rpow_atTop hγ_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop
            (inv_pos.mpr hC_pos))
      obtain ⟨k₀, hk₀⟩ := tendsto_atTop_atTop.mp h1 ((B : ℝ) + 2)
      exact ⟨⟨max k₀ 1, by positivity⟩, lt_of_lt_of_le (by linarith) (hk₀ _ (le_max_left k₀ 1))⟩
    obtain ⟨k, hk⟩ := hex_k
    let w : Fin n → ℕ+ := fun _ ↦ k
    obtain ⟨x, hx_cyl⟩ := M.cylinder_nonempty w
    have hderiv_lo : (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) ^ n ≤ |deriv (M.toFun^[n]) x| := by
      rw [M.deriv_iterate_eq_prod_of_mem_cylinder hx_cyl, Finset.abs_prod]
      calc (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) ^ n
        _ = ∏ _j : Fin n, (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) := by
            rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ j : Fin n, |deriv (M.branchExt (w j)) ((M.toFun^[j.1]) x)| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦
              (M.hderiv (w j) ((M.toFun^[j.1]) x)
                (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hx_cyl j))).1
    have hdx_pos : 0 < |deriv (M.toFun^[n]) x| := lt_of_lt_of_le (by positivity) hderiv_lo
    have hrpow_gt : (B : ℝ) + 1 < |deriv (M.toFun^[n]) x| ^ (-t) := by
      calc (B : ℝ) + 1 < (M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) ^ (-t * (n : ℝ)) := hk
        _ = ((M.C⁻¹ * ((k : ℕ) : ℝ) ^ M.γ) ^ n) ^ (-t) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm (-t) (n : ℝ)]
        _ ≤ |deriv (M.toFun^[n]) x| ^ (-t) :=
            Real.rpow_le_rpow (by positivity) hderiv_lo hneg.le
    have hlt_b :
        (∑' w' : Fin n → ℕ+, ⨆ y ∈ M.cylinder w', ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t))) <
          ENNReal.ofReal (|deriv (M.toFun^[n]) x| ^ (-t)) := by
      rw [← ENNReal.ofReal_toReal hne,
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hdx_pos _)]
      linarith
    exact hlt_b.not_ge ((le_biSup (fun y ↦ ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t)))
      hx_cyl).trans (le_tsum (fun w' ↦
        ⨆ y ∈ M.cylinder w', ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t))) w))
  have hP_top : M.geometricPressure t = ⊤ := by
    rw [geometricPressure_def, eq_top_iff]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [htop n hn, ENNReal.log_top, ereal_top_div_coe (Nat.cast_pos.mpr hn)]
  rw [hP_top] at ht
  exact absurd ht (EReal.coe_lt_top 0).not_ge

private lemma abs_deriv_iterate_cylinder_ge (M : MarkovRenyiMap) {m : ℕ} (hm : 1 ≤ m) {c : ℝ}
    (hc1 : 1 ≤ c)
    (hstep : ∀ y : ℝ, (∀ k < m, (M.toFun^[k]) y ∈ M.openUnion) → c ≤ |deriv (M.toFun^[m]) y|) :
    ∀ (n : ℕ) (w : Fin n → ℕ+) {x : ℝ}, x ∈ M.cylinder w →
      c ^ (n / m) * M.C⁻¹ ^ m ≤ |deriv (M.toFun^[n]) x| := by
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  have hCinv_le1 : M.C⁻¹ ≤ 1 := inv_le_one_of_one_le₀ M.hC.le
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w x hx
    by_cases hnm : n < m
    · rw [Nat.div_eq_of_lt hnm, pow_zero, one_mul, M.deriv_iterate_eq_prod_of_mem_cylinder hx,
        Finset.abs_prod]
      calc M.C⁻¹ ^ m ≤ M.C⁻¹ ^ n := pow_le_pow_of_le_one (inv_pos.mpr hC_pos).le hCinv_le1 hnm.le
        _ = ∏ _j : Fin n, M.C⁻¹ := by rw [Finset.prod_const, Finset.card_fin]
        _ ≤ ∏ j : Fin n, |deriv (M.branchExt (w j)) ((M.toFun^[j.1]) x)| :=
            Finset.prod_le_prod₀ (fun _ _ ↦ (inv_pos.mpr hC_pos).le) fun j _ ↦ by
              have h1 := (M.hderiv (w j) ((M.toFun^[j.1]) x)
                (Ioo_subset_Icc_self ((mem_cylinder_iff M).mp hx j))).1
              have h2 : (1 : ℝ) ≤ ((w j : ℕ) : ℝ) ^ M.γ :=
                Real.one_le_rpow (Nat.one_le_cast.mpr (w j).pos) (zero_lt_one.trans M.hγ).le
              calc M.C⁻¹ = M.C⁻¹ * 1 := (mul_one _).symm
                _ ≤ M.C⁻¹ * ((w j : ℕ) : ℝ) ^ M.γ :=
                    mul_le_mul_of_nonneg_left h2 (inv_pos.mpr hC_pos).le
                _ ≤ _ := h1
    · push Not at hnm
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hnm
      let w₁ : Fin m → ℕ+ := fun j ↦ w ⟨j.1, by omega⟩
      let w₂ : Fin r → ℕ+ := fun j ↦ w ⟨m + j.1, by omega⟩
      have hx₁ : x ∈ M.cylinder w₁ := (mem_cylinder_iff M).mpr fun j ↦
        (mem_cylinder_iff M).mp hx ⟨j.1, by omega⟩
      have hx₂ : (M.toFun^[m]) x ∈ M.cylinder w₂ := (mem_cylinder_iff M).mpr fun j ↦ by
        rw [← Function.iterate_add_apply, add_comm j.1 m]
        exact (mem_cylinder_iff M).mp hx ⟨m + j.1, by omega⟩
      have hd₁ := M.hasDerivAt_iterate_of_mem_cylinder hx₁
      have hd₂ := M.hasDerivAt_iterate_of_mem_cylinder hx₂
      have hc_le : c ≤ |deriv (M.toFun^[m]) x| :=
        hstep x fun k hk ↦ (mem_openUnion_iff M).mpr
          ⟨w₁ ⟨k, hk⟩, (mem_cylinder_iff M).mp hx₁ ⟨k, hk⟩⟩
      have ih_le : c ^ (r / m) * M.C⁻¹ ^ m ≤ |deriv (M.toFun^[r]) ((M.toFun^[m]) x)| :=
        ih r (by omega) w₂ hx₂
      rw [Nat.add_div_left r hm, pow_add, pow_one, Nat.add_comm m r, Function.iterate_add,
        deriv_comp x hd₂.differentiableAt hd₁.differentiableAt, abs_mul,
        mul_assoc, mul_comm c (M.C⁻¹ ^ m), ← mul_assoc]
      exact mul_le_mul ih_le hc_le hc_pos.le (by positivity)

/-- Upper bound on `M.lyapunovSpectrum 0` via the strict-negativity pressure threshold
`sInf {t : ℝ | M.geometricPressure t < 0}`. -/
theorem lyapunovSpectrum_zero_le_sInf_lt (M : MarkovRenyiMap)
    (hne : {t : ℝ | M.geometricPressure t < 0}.Nonempty) :
    M.lyapunovSpectrum 0 ≤ ENNReal.ofReal (sInf {t : ℝ | M.geometricPressure t < 0}) := by
  set t₀ := sInf {t : ℝ | M.geometricPressure t < 0}
  have hbdd : BddBelow {t : ℝ | M.geometricPressure t < 0} :=
    ⟨0, fun t ht ↦ M.nonneg_of_geometricPressure_le_zero ht.le⟩
  have hs_upper : ∀ s : ℝ, t₀ < s → M.lyapunovSpectrum 0 ≤ ENNReal.ofReal s := by
    intro s hs
    obtain ⟨t₁, ht₁_mem, ht₁_lt⟩ := (csInf_lt_iff hbdd hne).mp hs
    have hs_pos : 0 < s := (M.nonneg_of_geometricPressure_le_zero ht₁_mem.le).trans_lt ht₁_lt
    have hs_lt : M.geometricPressure s < 0 :=
      (M.geometricPressure_antitone ht₁_lt.le).trans_lt ht₁_mem
    exact (dimH_mono fun x (hx : x ∈ M.lyapunovLevelSet 0) ↦ hx.1).trans
      (M.dimH_repeller_le_of_geometricPressure_lt_zero hs_pos hs_lt)
  have htend_s : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (t₀ + 1 / ((k : ℝ) + 1)))
      atTop (𝓝 (ENNReal.ofReal t₀)) := by
    have h1 : Tendsto (fun k : ℕ ↦ t₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (t₀ + 0)) := by
      have hdiv0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
          (tendsto_const_div_atTop_nhds_zero_nat 1).comp (tendsto_add_atTop_nat 1)
      exact hdiv0.const_add t₀
    rw [add_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto t₀).comp h1
  exact ge_of_tendsto htend_s (Eventually.of_forall fun k : ℕ ↦
    hs_upper _ (lt_add_of_pos_right t₀ (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))))

/-- Under `IsUniformlyExpanding` and `HasTemperedDistortion`, `M.lyapunovSpectrum 0` is bounded
above by `ENNReal.ofReal (sInf {t : ℝ | M.geometricPressure t ≤ 0})`. -/
theorem lyapunovSpectrum_zero_le_sInf_of_isUniformlyExpanding (M : MarkovRenyiMap)
    (htemp : M.HasTemperedDistortion) (hUE : M.IsUniformlyExpanding) :
    M.lyapunovSpectrum 0 ≤ ENNReal.ofReal (sInf {t : ℝ | M.geometricPressure t ≤ 0}) := by
  obtain ⟨m, c, hm, hc1, hstep⟩ := hUE
  have hC_pos : 0 < M.C := zero_lt_one.trans M.hC
  have hc_pos : 0 < c := zero_lt_one.trans hc1
  have hlt_of_le : ∀ t₁ s : ℝ, M.geometricPressure t₁ ≤ 0 → t₁ < s →
      M.geometricPressure s < 0 := by
    intro t₁ s ht₁ hts
    have hts_pos : 0 < s - t₁ := sub_pos.mpr hts
    have hle_sum : ∀ n : ℕ, M.geometricPartitionSum s n ≤
        ENNReal.ofReal (M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁))) *
          M.geometricPartitionSum t₁ n := fun n ↦ by
      rw [geometricPartitionSum_def, geometricPartitionSum_def]
      simp_rw [← ENNReal.tsum_mul_left, ENNReal.mul_iSup]
      refine tsum_le_tsum fun w ↦ iSup_le fun x ↦ ?_
      by_cases hx : x ∈ M.cylinder w
      · simp only [hx, iSup_pos]
        refine le_trans ?_ (le_biSup (fun y ↦
          ENNReal.ofReal (M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁))) *
            ENNReal.ofReal (|deriv (M.toFun^[n]) y| ^ (-t₁))) hx)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hdy := M.abs_deriv_iterate_cylinder_ge hm hc1.le hstep n w hx
        have hdy_pos : 0 < |deriv (M.toFun^[n]) x| := lt_of_lt_of_le (by positivity) hdy
        have hinv : |deriv (M.toFun^[n]) x|⁻¹ ≤ M.C ^ m * c ^ (-((n / m : ℕ) : ℝ)) := by
          calc |deriv (M.toFun^[n]) x|⁻¹ ≤ (c ^ (n / m) * M.C⁻¹ ^ m)⁻¹ :=
                inv_anti₀ (by positivity) hdy
            _ = M.C ^ m * c ^ (-((n / m : ℕ) : ℝ)) := by
                rw [mul_inv, inv_pow, inv_inv, ← Real.rpow_natCast c, ← Real.rpow_neg hc_pos.le]
                ring
        have hrpow_sub : |deriv (M.toFun^[n]) x| ^ (-(s - t₁)) ≤
            M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁)) := by
          calc |deriv (M.toFun^[n]) x| ^ (-(s - t₁))
            _ = (|deriv (M.toFun^[n]) x|⁻¹) ^ (s - t₁) := by
                rw [Real.inv_rpow hdy_pos.le, Real.rpow_neg hdy_pos.le]
            _ ≤ (M.C ^ m * c ^ (-((n / m : ℕ) : ℝ))) ^ (s - t₁) :=
                Real.rpow_le_rpow (inv_nonneg.mpr hdy_pos.le) hinv hts_pos.le
            _ = M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁)) := by
                rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M.C m,
                  ← Real.rpow_mul hC_pos.le, ← Real.rpow_mul hc_pos.le]
        calc |deriv (M.toFun^[n]) x| ^ (-s)
          _ = |deriv (M.toFun^[n]) x| ^ (-(s - t₁)) * |deriv (M.toFun^[n]) x| ^ (-t₁) := by
              rw [← Real.rpow_add hdy_pos]; congr 1; ring
          _ ≤ M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁)) *
                |deriv (M.toFun^[n]) x| ^ (-t₁) :=
              mul_le_mul_of_nonneg_right hrpow_sub (Real.rpow_pos_of_pos hdy_pos _).le
      · simp [hx]
    let f : ℕ → ℝ := fun n ↦
      ((m : ℝ) * (s - t₁) * Real.log M.C - ((n / m : ℕ) : ℝ) * (s - t₁) * Real.log c) / (n : ℝ)
    have hf_tend : Tendsto f atTop (𝓝 (-(s - t₁) / (m : ℝ) * Real.log c)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      have hdiv_tend : Tendsto (fun n : ℕ ↦ ((n / m : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (m : ℝ)))
        := by
        have hlo : Tendsto (fun n : ℕ ↦ 1 / (m : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 / (m : ℝ) - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat 1)
        rw [sub_zero] at hlo
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          have hmod : (n : ℝ) - (m : ℝ) < ((n / m : ℕ) : ℝ) * (m : ℝ) := by
            have h1 : n < (n / m) * m + m := by
              have := Nat.div_add_mod' n m; have := Nat.mod_lt n hm; omega
            have h2 : (n : ℝ) < ((n / m : ℕ) : ℝ) * (m : ℝ) + (m : ℝ) := by exact_mod_cast h1
            linarith
          have hsub_eq : 1 / (m : ℝ) - 1 / (n : ℝ) =
              ((n : ℝ) - (m : ℝ)) / ((m : ℝ) * (n : ℝ)) := by
            field_simp [hm_pos.ne', hn_pos.ne']
          rw [hsub_eq, div_le_div_iff₀ (mul_pos hm_pos hn_pos) hn_pos]
          nlinarith
        · filter_upwards [eventually_ge_atTop 1] with n hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
          rw [div_le_div_iff₀ hn_pos hm_pos]
          exact_mod_cast (Nat.div_mul_le_self n m).trans (by omega : n ≤ 1 * n)
      have heq : f = fun n : ℕ ↦ ((m : ℝ) * (s - t₁) * Real.log M.C) / (n : ℝ) -
          (s - t₁) * Real.log c * (((n / m : ℕ) : ℝ) / (n : ℝ)) := by ext n; dsimp [f]; ring
      rw [heq]
      have hlim := (tendsto_const_div_atTop_nhds_zero_nat
        ((m : ℝ) * (s - t₁) * Real.log M.C)).sub
        (hdiv_tend.const_mul ((s - t₁) * Real.log c))
      simpa only [show 0 - (s - t₁) * Real.log c * (1 / (m : ℝ)) =
        -(s - t₁) / (m : ℝ) * Real.log c by ring] using hlim
    have hle_div : ∀ᶠ n : ℕ in atTop,
        ENNReal.log (M.geometricPartitionSum s n) / ((n : ℝ) : EReal) ≤
          (f n : EReal) + ENNReal.log (M.geometricPartitionSum t₁ n) / ((n : ℝ) : EReal) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hlog := (ENNReal.log_le_log (hle_sum n)).trans_eq ENNReal.log_mul_add
      have hC_eq : ENNReal.log (ENNReal.ofReal
          (M.C ^ (m * (s - t₁)) * c ^ (-((n / m : ℕ) : ℝ) * (s - t₁)))) =
          (((m : ℝ) * (s - t₁) * Real.log M.C -
            ((n / m : ℕ) : ℝ) * (s - t₁) * Real.log c : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos (by positivity),
          Real.log_mul (Real.rpow_pos_of_pos hC_pos _).ne' (Real.rpow_pos_of_pos hc_pos _).ne',
          Real.log_rpow hC_pos, Real.log_rpow hc_pos]
        congr 1; ring
      rw [hC_eq] at hlog
      have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hn_pos.le) hlog
      rwa [EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hn_pos.le), ← EReal.coe_div] at hdiv
    have hlim := liminf_le_liminf hle_div (by isBoundedDefault) (by isBoundedDefault)
    have hadd_lim := ereal_liminf_add_le_of_tendsto_coe hf_tend
      (fun n : ℕ ↦ ENNReal.log (M.geometricPartitionSum t₁ n) / ((n : ℝ) : EReal))
    have hneg_val : ((-(s - t₁) / (m : ℝ) * Real.log c : ℝ) : EReal) < 0 := by
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
      simpa only [neg_div, neg_mul, neg_lt_zero] using
        mul_pos (div_pos hts_pos (Nat.cast_pos.mpr hm)) (Real.log_pos hc1)
    calc M.geometricPressure s
      _ ≤ ((-(s - t₁) / (m : ℝ) * Real.log c : ℝ) : EReal) + M.geometricPressure t₁ :=
          hlim.trans hadd_lim
      _ ≤ ((-(s - t₁) / (m : ℝ) * Real.log c : ℝ) : EReal) + 0 := add_le_add_right ht₁ _
      _ < 0 := by rwa [add_zero]
  have hlt_mem : 2 ∈ {t : ℝ | M.geometricPressure t < 0} :=
    hlt_of_le 1 2 (M.geometricPressure_one_le_zero htemp) (by norm_num)
  have hle_mem : 2 ∈ {t : ℝ | M.geometricPressure t ≤ 0} := le_of_lt (mem_ofPred_eq.mp hlt_mem)
  refine (M.lyapunovSpectrum_zero_le_sInf_lt ⟨2, hlt_mem⟩).trans (ENNReal.ofReal_le_ofReal ?_)
  refine le_csInf ⟨2, hle_mem⟩ fun s hs ↦ ?_
  by_contra hnot; push Not at hnot
  have hbdd : BddBelow {t : ℝ | M.geometricPressure t < 0} :=
    ⟨0, fun t ht ↦ M.nonneg_of_geometricPressure_le_zero ht.le⟩
  set t₁ := (s + sInf {t : ℝ | M.geometricPressure t < 0}) / 2
  have ht₁_mem : t₁ ∈ {t : ℝ | M.geometricPressure t < 0} :=
    hlt_of_le s t₁ hs (by dsimp [t₁]; linarith)
  exact absurd (csInf_le hbdd ht₁_mem) (by dsimp [t₁]; linarith)

end Papers.arxiv_2506_16291.MarkovRenyiMap
