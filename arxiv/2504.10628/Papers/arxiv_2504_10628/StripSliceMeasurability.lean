module

public import Papers.arxiv_2504_10628.AssumptionsAndNemytskii
public import Papers.arxiv_2504_10628.FourierEstimates
public import Papers.arxiv_2504_10628.FunctionSpaces
public import Papers.arxiv_2504_10628.StripLifting

import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bochner Measurability of Time Slices of $L^2(\mathbb{R} \times [0, T])$ Functions

This module proves that for any $f \in L^2(\mathbb{R} \times [0, T])$, the time-slice map
$t \mapsto f(\cdot, t) \in L^2(\mathbb{R})$ (`stripSliceLp T f`) is `AEStronglyMeasurable` on
$(0, T]$ via $\pi$-$\lambda$ induction on measurable rectangles, simple-function decomposition,
and $L^2$ subsequence convergence.

## Main declarations

* `aestronglyMeasurable_stripSliceLp` — `AEStronglyMeasurable (stripSliceLp T f)` with respect to
  `(volume : Measure ℝ).restrict (Set.Ioc 0 T)`.

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`), Section 2:
  * Measurability of time slices $s \mapsto v(\cdot, s)$ in Bochner integrals.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

private lemma ae_slice_of_ae_strip {T : ℝ} {P : ℝ × ℝ → Prop}
    (h : ∀ᵐ p : ℝ × ℝ ∂(μStrip T), P p) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)), ∀ᵐ x : ℝ, P (x, t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ).restrict (Set.Ioc 0 T))
      (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h)

lemma stripSliceLp_add (T : ℝ) (f₁ f₂ : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T (f₁ + f₂) t = stripSliceLp T f₁ t + stripSliceLp T f₂ t := by
  filter_upwards [ae_coeFn_stripSliceLp T (f₁ + f₂), ae_coeFn_stripSliceLp T f₁,
    ae_coeFn_stripSliceLp T f₂,
    ae_slice_of_ae_strip (Lp.coeFn_add f₁ f₂)] with t h1 h2 h3 h4
  apply Lp.ext
  filter_upwards [h1, Lp.coeFn_add (stripSliceLp T f₁ t) (stripSliceLp T f₂ t),
    h2, h3, h4] with x hx1 hx2 hx3 hx4 hx5
  rw [hx1, hx2, Pi.add_apply, hx3, hx4]
  exact hx5

lemma stripSliceLp_smul (T : ℝ) (c : ℝ) (f : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T (c • f) t = c • stripSliceLp T f t := by
  filter_upwards [ae_coeFn_stripSliceLp T (c • f), ae_coeFn_stripSliceLp T f,
    ae_slice_of_ae_strip (Lp.coeFn_smul c f)] with t h1 h2 h3
  apply Lp.ext
  filter_upwards [h1, Lp.coeFn_smul c (stripSliceLp T f t), h2, h3] with x hx1 hx2 hx3 hx4
  rw [hx1, hx2, Pi.smul_apply, hx3]
  exact hx4

lemma stripSliceLp_sub (T : ℝ) (f₁ f₂ : Lp ℝ 2 (μStrip T)) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc 0 T)),
      stripSliceLp T (f₁ - f₂) t = stripSliceLp T f₁ t - stripSliceLp T f₂ t := by
  have hsub : f₁ - f₂ = f₁ + (-1 : ℝ) • f₂ := by simp [sub_eq_add_neg]
  filter_upwards [stripSliceLp_add T f₁ ((-1 : ℝ) • f₂), stripSliceLp_smul T (-1) f₂] with t h1 h2
  rw [hsub, h1, h2]
  simp [sub_eq_add_neg]

lemma tendsto_toLp_of_dominated_ae {μ : Measure (ℝ × ℝ)}
    {fn : ℕ → ℝ × ℝ → ℝ} {f bound : ℝ × ℝ → ℝ}
    (hfn : ∀ n : ℕ, MemLp (fn n) 2 μ) (hf : MemLp f 2 μ)
    (hbound_mem : MemLp bound 2 μ)
    (hbound : ∀ n : ℕ, ∀ᵐ p ∂μ, ‖fn n p‖ ≤ bound p)
    (htend_ae : ∀ᵐ p ∂μ, Tendsto (fun n : ℕ ↦ fn n p) atTop (𝓝 (f p))) :
    Tendsto (fun n : ℕ ↦ (hfn n).toLp (fn n)) atTop (𝓝 (hf.toLp f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun n : ℕ ↦ ‖(hfn n).toLp (fn n) - hf.toLp f‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ‖(hfn n).toLp (fn n) - hf.toLp f‖ ^ 2) =
        fun n : ℕ ↦ ∫ p : ℝ × ℝ, ‖fn n p - f p‖ ^ 2 ∂μ := by
      ext n
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hfn n).toLp (fn n)) (hf.toLp f),
        (hfn n).coeFn_toLp, hf.coeFn_toLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    rw [heq]
    have hdom_int : Integrable (fun p : ℝ × ℝ ↦ (bound p + ‖f p‖) ^ 2) μ :=
      (hbound_mem.add hf.norm).integrable_sq
    have hlim0 : ∫ p : ℝ × ℝ, (0 : ℝ) ∂μ = 0 := integral_zero _ _
    rw [← hlim0]
    refine tendsto_integral_of_dominated_convergence
      (fun p : ℝ × ℝ ↦ (bound p + ‖f p‖) ^ 2)
      (fun n ↦ ((hfn n).sub hf).norm.integrable_sq.aestronglyMeasurable)
      hdom_int
      (fun n ↦ ?_)
      (?_)
    · filter_upwards [hbound n] with p hp
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖fn n p - f p‖ ≤ bound p + ‖f p‖ :=
        (norm_sub_le _ _).trans (by linarith)
      have h2 : 0 ≤ bound p + ‖f p‖ :=
        le_trans (norm_nonneg _) h1
      nlinarith [norm_nonneg (fn n p - f p)]
    · filter_upwards [htend_ae] with p hp
      have hsub : Tendsto (fun n : ℕ ↦ ‖fn n p - f p‖ ^ 2) atTop (𝓝 (‖f p - f p‖ ^ 2)) :=
        ((hp.sub_const (f p)).norm).pow 2
      simpa using hsub
  rw [Metric.tendsto_atTop] at hsq_tend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  nlinarith [norm_nonneg ((hfn n).toLp (fn n) - hf.toLp f)]

lemma aestronglyMeasurable_stripSliceLp_of_tendsto (T : ℝ)
    (fn : ℕ → Lp ℝ 2 (μStrip T)) (f : Lp ℝ 2 (μStrip T))
    (hfn : ∀ n : ℕ, AEStronglyMeasurable (stripSliceLp T (fn n))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)))
    (htend : Tendsto fn atTop (𝓝 f)) :
    AEStronglyMeasurable (stripSliceLp T f) ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  by_cases hT : T ≤ 0
  · have hzero : (volume : Measure ℝ).restrict (Set.Ioc 0 T) = 0 := by
      simp [Set.Ioc_eq_empty_of_le hT]
    rw [hzero]
    exact aestronglyMeasurable_zero_measure _
  push Not at hT
  let μ_t : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  have hsubseq : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, ‖fn (φ k) - f‖ < (1 / 2 : ℝ) ^ k := by
    rw [Metric.tendsto_atTop] at htend
    have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, dist (fn n) f < (1 / 2 : ℝ) ^ k :=
      fun k ↦ htend ((1 / 2 : ℝ) ^ k) (by positivity)
    choose N hN using hex
    let φ : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
    refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [φ]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · rw [← dist_eq_norm]
      cases k with
      | zero => exact hN 0 (N 0) le_rfl
      | succ k => exact hN (k + 1) (φ (k + 1)) (Nat.le_max_right _ _)
  obtain ⟨φ, _, hφ_bound⟩ := hsubseq
  have hterm_ae : ∀ k : ℕ,
      (fun t : ℝ ↦ ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2)) =ᵐ[μ_t]
        fun t : ℝ ↦ ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) := by
    intro k
    filter_upwards [ae_coeFn_stripSliceLp T (fn (φ k)), ae_coeFn_stripSliceLp T f] with t h1 h2
    congr 1
    rw [← Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (stripSliceLp T (fn (φ k)) t) (stripSliceLp T f t),
      h1, h2] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3]
    simp [stripSlice_def, Real.norm_eq_abs]
  have hterm_meas : ∀ k : ℕ, Measurable
      (fun t : ℝ ↦ ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2)) := by
    intro k
    have hsm : StronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) :=
      (((Lp.stronglyMeasurable (fn (φ k))).sub (Lp.stronglyMeasurable f)).pow 2).integral_prod_left'
    exact ENNReal.measurable_ofReal.comp hsm.measurable
  have hlint_le : ∀ k : ℕ,
      ∫⁻ t : ℝ, ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) ∂μ_t ≤
        ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
    intro k
    have hint_prod : Integrable (fun p : ℝ × ℝ ↦ (fn (φ k) p - f p) ^ 2)
        ((volume : Measure ℝ).prod μ_t) := by
      have hmem := (Lp.memLp (fn (φ k) - f)).integrable_sq
      refine hmem.congr ?_
      filter_upwards [Lp.coeFn_sub (fn (φ k)) f] with p hp
      rw [hp, Pi.sub_apply]
    have hint_t : Integrable (fun t : ℝ ↦ ∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) μ_t :=
      hint_prod.integral_prod_right
    have heq_lint :
        ∫⁻ t : ℝ, ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) ∂μ_t =
        ENNReal.ofReal (∫ t : ℝ, (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) ∂μ_t) := by
      rw [lintegral_congr_ae (hterm_ae k)]
      exact (ofReal_integral_eq_lintegral_ofReal hint_t
        (.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).symm
    rw [heq_lint]
    refine ENNReal.ofReal_le_ofReal ?_
    have hint_eq : ∫ t : ℝ, (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) ∂μ_t =
        ‖fn (φ k) - f‖ ^ 2 := by
      rw [← integral_prod_symm (fun p : ℝ × ℝ ↦ (fn (φ k) p - f p) ^ 2) hint_prod,
        ← Lp.integral_norm_sq_eq_norm_sq (fn (φ k) - f)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fn (φ k)) f] with p hp
      rw [hp, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hint_eq]
    have hb := hφ_bound k
    have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]
      norm_num
    nlinarith [norm_nonneg (fn (φ k) - f)]
  have htsum_lt :
      ∫⁻ t : ℝ, ∑' k : ℕ,
        ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) ∂μ_t < ⊤ := by
    have hcongr_tsum :
        (fun t : ℝ ↦ ∑' k : ℕ,
          ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2)) =ᵐ[μ_t]
        fun t : ℝ ↦ ∑' k : ℕ,
          ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) := by
      have hall := ae_all_iff.mpr hterm_ae
      filter_upwards [hall] with t ht
      simp [ht]
    rw [lintegral_congr_ae hcongr_tsum, lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable]
    have hsum_le :
        (∑' k : ℕ, ∫⁻ t : ℝ,
          ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) ∂μ_t) ≤
        ∑' k : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ k) := by
      refine tsum_le_tsum fun k ↦ ?_
      rw [← lintegral_congr_ae (hterm_ae k)]
      exact hlint_le k
    refine lt_of_le_of_lt hsum_le ?_
    have hgeom : Summable (fun k : ℕ ↦ (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  have htsum_aem : AEMeasurable
      (fun t : ℝ ↦ ∑' k : ℕ,
        ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2)) μ_t := by
    have hmeas_sum : Measurable (fun t : ℝ ↦ ∑' k : ℕ,
        ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2)) := by
      have heq : (fun t : ℝ ↦ ∑' k : ℕ,
          ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2)) =
          fun t : ℝ ↦ ⨆ N : ℕ, ∑ k ∈ Finset.range N,
            ENNReal.ofReal (∫ x : ℝ, (fn (φ k) (x, t) - f (x, t)) ^ 2) := by
        ext t; exact ENNReal.tsum_eq_iSup_nat
      rw [heq]
      exact Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun k _ ↦ hterm_meas k
    refine AEMeasurable.congr hmeas_sum.aemeasurable ?_
    have hall := ae_all_iff.mpr hterm_ae
    filter_upwards [hall] with t ht
    simp [ht]
  have hae_fin : ∀ᵐ t ∂μ_t,
      ∑' k : ℕ, ENNReal.ofReal (‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) < ⊤ :=
    ae_lt_top' htsum_aem htsum_lt.ne
  have hae_tend : ∀ᵐ t ∂μ_t,
      Tendsto (fun k : ℕ ↦ stripSliceLp T (fn (φ k)) t) atTop (𝓝 (stripSliceLp T f t)) := by
    filter_upwards [hae_fin] with t ht
    have hsumm : Summable (fun k : ℕ ↦ ‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) :=
      ENNReal.summable_toReal ht.ne |>.congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    have hlim0 : Tendsto
        (fun k : ℕ ↦ ‖stripSliceLp T (fn (φ k)) t - stripSliceLp T f t‖ ^ 2) atTop (𝓝 0) :=
      hsumm.tendsto_atTop_zero
    rw [tendsto_iff_norm_sub_tendsto_zero]
    rw [Metric.tendsto_atTop] at hlim0 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hlim0 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (stripSliceLp T (fn (φ k)) t - stripSliceLp T f t)]
  exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ hfn (φ k)) hae_tend

lemma aestronglyMeasurable_stripSliceLp_zero (T : ℝ) :
    AEStronglyMeasurable (stripSliceLp T (0 : Lp ℝ 2 (μStrip T)))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have hae0 : stripSliceLp T (0 : Lp ℝ 2 (μStrip T)) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioc 0 T)] 0 := by
    filter_upwards [ae_coeFn_stripSliceLp T 0,
      ae_slice_of_ae_strip (Lp.coeFn_zero ℝ 2 (μStrip T))] with t ht h0t
    apply Lp.ext
    filter_upwards [ht, h0t, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hx3
    rw [hx1, stripSlice_def, hx2]
    exact hx3.symm
  exact aestronglyMeasurable_const.congr hae0.symm

lemma aestronglyMeasurable_stripSliceLp_indicator_box (T : ℝ) {A B : Set ℝ}
    (hA : MeasurableSet A) (hA_fin : volume A < ⊤) (hB : MeasurableSet B) :
    ∃ hE : MemLp ((A ×ˢ B).indicator (1 : ℝ × ℝ → ℝ)) 2 (μStrip T),
      AEStronglyMeasurable (stripSliceLp T (hE.toLp ((A ×ˢ B).indicator 1)))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have hAB : MeasurableSet (A ×ˢ B) := hA.prod hB
  have hAB_fin : μStrip T (A ×ˢ B) < ⊤ := by
    rw [μStrip_def, Measure.prod_prod]
    exact ENNReal.mul_lt_top hA_fin
      (lt_of_le_of_lt (measure_mono (Set.subset_univ B)) (by simp))
  have hE : MemLp ((A ×ˢ B).indicator (1 : ℝ × ℝ → ℝ)) 2 (μStrip T) :=
    memLp_indicator_const 2 hAB.nullMeasurableSet 1 (Or.inr hAB_fin.ne)
  refine ⟨hE, ?_⟩
  have hA_mem : MemLp (A.indicator (1 : ℝ → ℝ)) 2 volume :=
    memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr hA_fin.ne)
  let gA : Lp ℝ 2 (volume : Measure ℝ) := hA_mem.toLp (A.indicator 1)
  have hae : stripSliceLp T (hE.toLp ((A ×ˢ B).indicator 1)) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioc 0 T)] B.indicator (fun _ ↦ gA) := by
    filter_upwards [ae_coeFn_stripSliceLp T (hE.toLp ((A ×ˢ B).indicator 1)),
      ae_slice_of_ae_strip hE.coeFn_toLp] with t ht hEt
    apply Lp.ext
    by_cases htB : t ∈ B
    · rw [Set.indicator_of_mem htB]
      filter_upwards [ht, hEt, hA_mem.coeFn_toLp] with x hx1 hx2 hx3
      rw [hx1, stripSlice_def, hx2, hx3]
      by_cases hxA : x ∈ A <;> simp [hxA, htB]
    · rw [Set.indicator_of_notMem htB]
      filter_upwards [ht, hEt, Lp.coeFn_zero ℝ 2 volume] with x hx1 hx2 hx3
      rw [hx1, stripSlice_def, hx2, hx3]
      simp [htB]
  exact (stronglyMeasurable_const.indicator hB).aestronglyMeasurable.congr hae.symm

lemma aestronglyMeasurable_stripSliceLp_indicator_inter_box (T : ℝ) (m : ℕ)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    ∃ hE' : MemLp ((E ∩ (Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T)).indicator (1 : ℝ × ℝ → ℝ)) 2
      (μStrip T),
      AEStronglyMeasurable
        (stripSliceLp T (hE'.toLp ((E ∩ (Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T)).indicator 1)))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  let K : Set (ℝ × ℝ) := Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T
  have hK_meas : MeasurableSet K := measurableSet_Icc.prod measurableSet_Ioc
  have hK_fin : μStrip T K < ⊤ := by
    dsimp only [K]
    rw [μStrip_def, Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (by simp)
  have hmem_of : ∀ {S : Set (ℝ × ℝ)}, MeasurableSet S →
      MemLp ((S ∩ K).indicator (1 : ℝ × ℝ → ℝ)) 2 (μStrip T) := fun {S} hS ↦
    memLp_indicator_const 2 (hS.inter hK_meas).nullMeasurableSet 1
      (Or.inr (lt_of_le_of_lt (measure_mono Set.inter_subset_right) hK_fin).ne)
  let D : MeasurableSpace.DynkinSystem (ℝ × ℝ) :=
    { Has := fun S ↦ ∃ hS : MeasurableSet S,
        AEStronglyMeasurable
          (stripSliceLp T ((hmem_of hS).toLp ((S ∩ K).indicator 1)))
          ((volume : Measure ℝ).restrict (Set.Ioc 0 T))
      has_empty := by
        refine ⟨MeasurableSet.empty, ?_⟩
        have h0 : (hmem_of MeasurableSet.empty).toLp ((∅ ∩ K).indicator 1) = 0 := by
          apply Lp.ext
          filter_upwards [(hmem_of MeasurableSet.empty).coeFn_toLp,
            Lp.coeFn_zero ℝ 2 (μStrip T)] with p h1 h2
          rw [h1, h2]
          simp
        rw [h0]
        exact aestronglyMeasurable_stripSliceLp_zero T
      has_compl := by
        rintro S ⟨hS, hS_meas⟩
        refine ⟨hS.compl, ?_⟩
        obtain ⟨hK_box, hK_box_meas⟩ := aestronglyMeasurable_stripSliceLp_indicator_box T
          measurableSet_Icc (by simp) measurableSet_Ioc
        let fK : Lp ℝ 2 (μStrip T) := hK_box.toLp (K.indicator 1)
        let fS : Lp ℝ 2 (μStrip T) := (hmem_of hS).toLp ((S ∩ K).indicator 1)
        have hfK_meas : AEStronglyMeasurable (stripSliceLp T fK)
            ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := hK_box_meas
        have hdiff_lp :
            (hmem_of hS.compl).toLp ((Sᶜ ∩ K).indicator 1) = fK - fS := by
          apply Lp.ext
          filter_upwards [(hmem_of hS.compl).coeFn_toLp, Lp.coeFn_sub fK fS,
            hK_box.coeFn_toLp, (hmem_of hS).coeFn_toLp] with p h1 h2 h3 h4
          rw [h1, h2, Pi.sub_apply]
          change _ = hK_box.toLp ((Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T).indicator 1) p -
            (hmem_of hS).toLp ((S ∩ K).indicator 1) p
          rw [h3, h4]
          by_cases hpK : p ∈ K <;> by_cases hpS : p ∈ S <;> simp [K, hpK, hpS]
        rw [hdiff_lp]
        exact (hfK_meas.sub hS_meas).congr (Filter.EventuallyEq.symm (stripSliceLp_sub T fK fS))
      has_iUnion_nat := by
        intro f hd hf
        have hf_meas : ∀ n : ℕ, MeasurableSet (f n) := fun n ↦ (hf n).1
        refine ⟨MeasurableSet.iUnion hf_meas, ?_⟩
        let S : ℕ → Set (ℝ × ℝ) := fun N ↦ ⋃ n < N, f n
        have hS_meas : ∀ N : ℕ, MeasurableSet (S N) := fun N ↦
          MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦ hf_meas n
        have hS_asm : ∀ N : ℕ, AEStronglyMeasurable
            (stripSliceLp T ((hmem_of (hS_meas N)).toLp ((S N ∩ K).indicator 1)))
            ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
          intro N
          induction N with
          | zero =>
              have h0 : (hmem_of (hS_meas 0)).toLp ((S 0 ∩ K).indicator 1) = 0 := by
                apply Lp.ext
                filter_upwards [(hmem_of (hS_meas 0)).coeFn_toLp,
                  Lp.coeFn_zero ℝ 2 (μStrip T)] with p h1 h2
                rw [h1, h2]
                simp [S]
              rw [h0]
              exact aestronglyMeasurable_stripSliceLp_zero T
          | succ N ih =>
              let gN : Lp ℝ 2 (μStrip T) :=
                (hmem_of (hS_meas N)).toLp ((S N ∩ K).indicator 1)
              let gfN : Lp ℝ 2 (μStrip T) :=
                (hmem_of (hf_meas N)).toLp ((f N ∩ K).indicator 1)
              have hadd_lp :
                  (hmem_of (hS_meas (N + 1))).toLp ((S (N + 1) ∩ K).indicator 1) =
                    gN + gfN := by
                apply Lp.ext
                filter_upwards [(hmem_of (hS_meas (N + 1))).coeFn_toLp, Lp.coeFn_add gN gfN,
                  (hmem_of (hS_meas N)).coeFn_toLp, (hmem_of (hf_meas N)).coeFn_toLp]
                  with p h1 h2 h3 h4
                rw [h1, h2, Pi.add_apply]
                change _ = (hmem_of (hS_meas N)).toLp ((S N ∩ K).indicator 1) p +
                  (hmem_of (hf_meas N)).toLp ((f N ∩ K).indicator 1) p
                rw [h3, h4]
                by_cases hpK : p ∈ K
                · by_cases hpSN : p ∈ S N
                  · have hp_not_f : p ∉ f N := by
                      simp only [S, Set.mem_iUnion, exists_prop] at hpSN
                      obtain ⟨k, hkN, hpk⟩ := hpSN
                      intro hpf
                      exact Set.disjoint_left.mp (hd hkN.ne) hpk hpf
                    have hp_in : p ∈ S (N + 1) := by
                      simp only [S, Set.mem_iUnion, exists_prop] at hpSN ⊢
                      obtain ⟨k, hkN, hpk⟩ := hpSN
                      exact ⟨k, Nat.lt_succ_of_lt hkN, hpk⟩
                    simp [hpK, hpSN, hp_not_f, hp_in]
                  · by_cases hpf : p ∈ f N
                    · have hp_in : p ∈ S (N + 1) := by
                        simp only [S, Set.mem_iUnion, exists_prop]
                        exact ⟨N, Nat.lt_succ_self N, hpf⟩
                      simp [hpK, hpSN, hpf, hp_in]
                    · have hp_not_in : p ∉ S (N + 1) := by
                        simp only [S, Set.mem_iUnion, exists_prop, not_exists, not_and]
                        intro k hk hpk
                        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
                        · exact hpSN (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hlt, hpk⟩⟩)
                        · exact hpf hpk
                      simp [hpK, hpSN, hpf, hp_not_in]
                · simp [hpK]
              rw [hadd_lp]
              exact (ih.add (hf N).2).congr (Filter.EventuallyEq.symm (stripSliceLp_add T gN gfN))
        have htend : Tendsto
            (fun N : ℕ ↦ (hmem_of (hS_meas N)).toLp ((S N ∩ K).indicator 1))
            atTop (𝓝 ((hmem_of (MeasurableSet.iUnion hf_meas)).toLp
              (((⋃ n, f n) ∩ K).indicator 1))) := by
          refine tendsto_toLp_of_dominated_ae
            (fun N ↦ hmem_of (hS_meas N))
            (hmem_of (MeasurableSet.iUnion hf_meas))
            (memLp_indicator_const 2 hK_meas.nullMeasurableSet 1 (Or.inr hK_fin.ne))
            (fun N ↦ .of_forall fun p ↦ by
              by_cases hpK : p ∈ K <;> by_cases hpS : p ∈ S N <;> simp [hpK, hpS])
            (.of_forall fun p ↦ ?_)
          by_cases hpK : p ∈ K
          · by_cases hpU : p ∈ ⋃ n, f n
            · obtain ⟨n₀, hpn₀⟩ := Set.mem_iUnion.mp hpU
              have hev : (fun N : ℕ ↦ (S N ∩ K).indicator (1 : ℝ × ℝ → ℝ) p) =ᶠ[atTop]
                  fun _ : ℕ ↦ (1 : ℝ) := by
                filter_upwards [eventually_ge_atTop (n₀ + 1)] with N hN
                have hpSN : p ∈ S N := Set.mem_iUnion.mpr
                  ⟨n₀, Set.mem_iUnion.mpr ⟨lt_of_lt_of_le (Nat.lt_succ_self n₀) hN, hpn₀⟩⟩
                simp [hpK, hpSN]
              simpa [hpK, hpU] using tendsto_const_nhds.congr' hev.symm
            · have hev : (fun N : ℕ ↦ (S N ∩ K).indicator (1 : ℝ × ℝ → ℝ) p) =ᶠ[atTop]
                  fun _ : ℕ ↦ (0 : ℝ) := by
                refine .of_forall fun N ↦ ?_
                have hpSN : p ∉ S N := by
                  intro hmem
                  obtain ⟨k, _, hpk⟩ := Set.mem_iUnion₂.mp hmem
                  exact hpU (Set.mem_iUnion.mpr ⟨k, hpk⟩)
                simp [hpK, hpSN]
              simpa [hpK, hpU] using tendsto_const_nhds.congr' hev.symm
          · simp [hpK]
        exact aestronglyMeasurable_stripSliceLp_of_tendsto T _ _ hS_asm htend }
  have h_gen : D.Has E := by
    refine @MeasurableSpace.induction_on_inter (ℝ × ℝ) Prod.instMeasurableSpace
      (fun S _ ↦ D.Has S)
      (Set.image2 (· ×ˢ ·) {s : Set ℝ | MeasurableSet s} {t : Set ℝ | MeasurableSet t})
      (@generateFrom_prod ℝ ℝ _ _).symm (@isPiSystem_prod ℝ ℝ _ _)
      D.has_empty (fun S hS ↦ ?_) (fun S _ hS ↦ D.has_compl hS)
      (fun f hd _ hf ↦ D.has_iUnion_nat hd hf) E hE
    rcases hS with ⟨A, hA, B, hB, rfl⟩
    refine ⟨hA.prod hB, ?_⟩
    have hA_fin : volume (A ∩ Set.Icc (-(m : ℝ)) m) < ⊤ :=
      lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by simp)
    obtain ⟨hBox, hBox_asm⟩ := aestronglyMeasurable_stripSliceLp_indicator_box T
      (hA.inter measurableSet_Icc) hA_fin (hB.inter measurableSet_Ioc)
    have heq_lp :
        (hmem_of (hA.prod hB)).toLp (((A ×ˢ B) ∩ K).indicator 1) =
          hBox.toLp (((A ∩ Set.Icc (-(m : ℝ)) m) ×ˢ (B ∩ Set.Ioc 0 T)).indicator 1) := by
      apply Lp.ext
      filter_upwards [(hmem_of (hA.prod hB)).coeFn_toLp, hBox.coeFn_toLp] with p h1 h2
      rw [h1, h2]
      have hset : (A ×ˢ B) ∩ K = (A ∩ Set.Icc (-(m : ℝ)) m) ×ˢ (B ∩ Set.Ioc 0 T) :=
        Set.prod_inter_prod
      rw [hset]
    rw [heq_lp]
    exact hBox_asm
  exact ⟨hmem_of hE, h_gen.2⟩

lemma aestronglyMeasurable_stripSliceLp_indicator (T : ℝ) {E : Set (ℝ × ℝ)}
    (hE : MeasurableSet E) (hE_fin : μStrip T E < ⊤) (c : ℝ) :
    ∃ hEc : MemLp (E.indicator (fun _ : ℝ × ℝ ↦ c)) 2 (μStrip T),
      AEStronglyMeasurable (stripSliceLp T (hEc.toLp (E.indicator (fun _ ↦ c))))
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have hEc : MemLp (E.indicator (fun _ : ℝ × ℝ ↦ c)) 2 (μStrip T) :=
    memLp_indicator_const 2 hE.nullMeasurableSet c (Or.inr hE_fin.ne)
  refine ⟨hEc, ?_⟩
  let K : ℕ → Set (ℝ × ℝ) := fun m ↦ Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T
  have hmem_m : ∀ m : ℕ, MemLp ((E ∩ K m).indicator (fun _ : ℝ × ℝ ↦ c)) 2 (μStrip T) :=
    fun m ↦ memLp_indicator_const 2
      (hE.inter (measurableSet_Icc.prod measurableSet_Ioc)).nullMeasurableSet c
      (Or.inr (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hE_fin).ne)
  have hasm_m : ∀ m : ℕ, AEStronglyMeasurable
      (stripSliceLp T ((hmem_m m).toLp ((E ∩ K m).indicator (fun _ ↦ c))))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
    intro m
    obtain ⟨hE1, hE1_asm⟩ := aestronglyMeasurable_stripSliceLp_indicator_inter_box T m hE
    let g1 : Lp ℝ 2 (μStrip T) :=
      hE1.toLp ((E ∩ (Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T)).indicator 1)
    have hg1_asm : AEStronglyMeasurable (stripSliceLp T g1)
        ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := hE1_asm
    have hsmul_lp :
        (hmem_m m).toLp ((E ∩ K m).indicator (fun _ ↦ c)) = c • g1 := by
      apply Lp.ext
      filter_upwards [(hmem_m m).coeFn_toLp, Lp.coeFn_smul c g1, hE1.coeFn_toLp] with p h1 h2 h3
      rw [h1, h2, Pi.smul_apply]
      change _ = c * hE1.toLp ((E ∩ (Set.Icc (-(m : ℝ)) m ×ˢ Set.Ioc 0 T)).indicator 1) p
      rw [h3]
      by_cases hp : p ∈ E ∩ K m <;> simp [K, hp]
    rw [hsmul_lp]
    exact (hg1_asm.const_smul c).congr (Filter.EventuallyEq.symm (stripSliceLp_smul T c g1))
  have htend : Tendsto
      (fun m : ℕ ↦ (hmem_m m).toLp ((E ∩ K m).indicator (fun _ ↦ c)))
      atTop (𝓝 (hEc.toLp (E.indicator (fun _ ↦ c)))) := by
    refine tendsto_toLp_of_dominated_ae
      (fun m ↦ hmem_m m)
      hEc
      (memLp_indicator_const 2 hE.nullMeasurableSet |c| (Or.inr hE_fin.ne))
      (fun m ↦ .of_forall fun p ↦ by
        by_cases hpE : p ∈ E <;> by_cases hpK : p ∈ K m <;> simp [hpE, hpK, Real.norm_eq_abs])
      ? _
    have hae_ioc : ∀ᵐ p : ℝ × ℝ ∂(μStrip T), p.2 ∈ Set.Ioc 0 T := by
      rw [ae_iff]
      have hsub : {p : ℝ × ℝ | ¬p.2 ∈ Set.Ioc 0 T} ⊆ Set.univ ×ˢ (Set.Ioc 0 T)ᶜ :=
        fun p hp ↦ ⟨trivial, hp⟩
      refine measure_mono_null hsub ?_
      rw [μStrip_def, Measure.prod_prod]
      simp
    filter_upwards [hae_ioc] with p hpt
    by_cases hpE : p ∈ E
    · obtain ⟨N, hN⟩ := exists_nat_ge |p.1|
      have hev : (fun m : ℕ ↦ (E ∩ K m).indicator (fun _ : ℝ × ℝ ↦ c) p) =ᶠ[atTop]
          fun _ : ℕ ↦ c := by
        filter_upwards [eventually_ge_atTop N] with m hm
        have hm' : |p.1| ≤ (m : ℝ) := hN.trans (Nat.cast_le.mpr hm)
        have hpK : p ∈ K m :=
          ⟨⟨by linarith [neg_abs_le p.1], by linarith [le_abs_self p.1]⟩, hpt⟩
        simp [hpE, hpK]
      simpa [hpE] using tendsto_const_nhds.congr' hev.symm
    · simp [hpE]
  exact aestronglyMeasurable_stripSliceLp_of_tendsto T _ _ hasm_m htend

lemma aestronglyMeasurable_stripSliceLp_simpleFunc (T : ℝ)
    (s : SimpleFunc (ℝ × ℝ) ℝ) (hs : MemLp s 2 (μStrip T)) :
    AEStronglyMeasurable (stripSliceLp T (hs.toLp s))
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  induction s using SimpleFunc.induction with
  | @const c E hE =>
      have hpw_eq : (⇑(SimpleFunc.piecewise E hE (SimpleFunc.const (ℝ × ℝ) c)
          (SimpleFunc.const (ℝ × ℝ) 0)) : ℝ × ℝ → ℝ) =
          E.indicator (fun _ : ℝ × ℝ ↦ c) := by
        ext p
        by_cases hp : p ∈ E <;> simp [hp]
      by_cases hc : c = 0
      · subst hc
        have h0 : hs.toLp (⇑(SimpleFunc.piecewise E hE (SimpleFunc.const (ℝ × ℝ) 0)
            (SimpleFunc.const (ℝ × ℝ) 0))) = 0 := by
          apply Lp.ext
          filter_upwards [hs.coeFn_toLp, Lp.coeFn_zero ℝ 2 (μStrip T)] with p h1 h2
          rw [h1, h2, hpw_eq]
          simp
        rw [h0]
        exact aestronglyMeasurable_stripSliceLp_zero T
      · have hs_ind : MemLp (E.indicator (fun _ : ℝ × ℝ ↦ c)) 2 (μStrip T) :=
          hs.ae_eq (.of_forall fun p ↦ congrFun hpw_eq p)
        have hE_fin : μStrip T E < ⊤ := by
          have hsq_int : Integrable (fun p : ℝ × ℝ ↦ ‖E.indicator (fun _ : ℝ × ℝ ↦ c) p‖ ^ 2)
              (μStrip T) := hs_ind.norm.integrable_sq
          have hcongr : (fun p : ℝ × ℝ ↦ ‖E.indicator (fun _ : ℝ × ℝ ↦ c) p‖ ^ 2) =
              E.indicator (fun _ : ℝ × ℝ ↦ c ^ 2) := by
            ext p
            by_cases hp : p ∈ E <;> simp [hp]
          rw [hcongr, integrable_indicator_iff hE] at hsq_int
          have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
          rcases hasFiniteIntegral_const_iff.mp hsq_int.2 with hc0 | hfin
          · exact False.elim (hc2.ne' hc0)
          · simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
        obtain ⟨hEc, hEc_asm⟩ := aestronglyMeasurable_stripSliceLp_indicator T hE hE_fin c
        have heq_lp : hs.toLp (⇑(SimpleFunc.piecewise E hE (SimpleFunc.const (ℝ × ℝ) c)
            (SimpleFunc.const (ℝ × ℝ) 0))) = hEc.toLp (E.indicator (fun _ ↦ c)) := by
          apply Lp.ext
          filter_upwards [hs.coeFn_toLp, hEc.coeFn_toLp] with p h1 h2
          rw [h1, h2, hpw_eq]
        rw [heq_lp]
        exact hEc_asm
  | @add s₁ s₂ hdisj ih₁ ih₂ =>
      have h1 : MemLp s₁ 2 (μStrip T) := by
        refine hs.norm.mono' s₁.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        change ‖s₁ p‖ ≤ ‖(s₁ + s₂) p‖
        simp only [add_apply, Real.norm_eq_abs]
        by_cases hp1 : s₁ p = 0
        · simp [hp1]
        · have hp2 : s₂ p = 0 := by
            by_contra hp2'
            exact Set.disjoint_left.mp hdisj hp1 hp2'
          simp [hp2]
      have h2 : MemLp s₂ 2 (μStrip T) := by
        refine hs.norm.mono' s₂.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        change ‖s₂ p‖ ≤ ‖(s₁ + s₂) p‖
        simp only [add_apply, Real.norm_eq_abs]
        by_cases hp2 : s₂ p = 0
        · simp [hp2]
        · have hp1 : s₁ p = 0 := by
            by_contra hp1'
            exact Set.disjoint_left.mp hdisj hp1' hp2
          simp [hp1]
      let g1 : Lp ℝ 2 (μStrip T) := h1.toLp s₁
      let g2 : Lp ℝ 2 (μStrip T) := h2.toLp s₂
      have hadd_lp : hs.toLp (⇑(s₁ + s₂)) = g1 + g2 := by
        apply Lp.ext
        filter_upwards [hs.coeFn_toLp, Lp.coeFn_add g1 g2,
          h1.coeFn_toLp, h2.coeFn_toLp] with p hp hadd hp1 hp2
        rw [hp, hadd, Pi.add_apply]
        change (s₁ + s₂) p = h1.toLp s₁ p + h2.toLp s₂ p
        rw [hp1, hp2]
        rfl
      rw [hadd_lp]
      exact ((ih₁ h1).add (ih₂ h2)).congr (Filter.EventuallyEq.symm (stripSliceLp_add T g1 g2))

/-- For every $f \in L^2(\mathbb{R} \times [0, T])$, the spatial-slice map
$t \mapsto f(\cdot, t) \in L^2(\mathbb{R})$ is `AEStronglyMeasurable` on $(0, T]$. -/
theorem aestronglyMeasurable_stripSliceLp (T : ℝ) (f : Lp ℝ 2 (μStrip T)) :
    AEStronglyMeasurable (stripSliceLp T f)
      ((volume : Measure ℝ).restrict (Set.Ioc 0 T)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hdense := Lp.simpleFunc.denseRange (E := ℝ) (p := 2) (μ := μStrip T) ENNReal.ofNat_ne_top
  have hex : ∀ n : ℕ, ∃ sf : Lp.simpleFunc ℝ 2 (μStrip T),
      dist (sf : Lp ℝ 2 (μStrip T)) f < (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨_, ⟨sf, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hdense f) ((1 / 2 : ℝ) ^ n) (by positivity)
    exact ⟨sf, by simpa [dist_comm] using hdist⟩
  choose sf hsf_dist using hex
  have hsf_tend : Tendsto (fun n : ℕ ↦ (sf n : Lp ℝ 2 (μStrip T))) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ (hsf_dist n).trans_le ?_⟩
    exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans hN.le
  refine aestronglyMeasurable_stripSliceLp_of_tendsto T
    (fun n ↦ (sf n : Lp ℝ 2 (μStrip T))) f (fun n ↦ ?_) hsf_tend
  obtain ⟨s, hs⟩ := (sf n).2
  have hae_s : (⇑(sf n : Lp ℝ 2 (μStrip T)) : ℝ × ℝ → ℝ) =ᵐ[μStrip T] s := by
    change (⇑((sf n : Lp ℝ 2 (μStrip T)).1) : ℝ × ℝ → ℝ) =ᵐ[μStrip T] s
    rw [← hs]
    exact AEEqFun.coeFn_mk _ _
  have hm : MemLp s 2 (μStrip T) := (Lp.memLp (sf n : Lp ℝ 2 (μStrip T))).ae_eq hae_s
  have heq_lp : (sf n : Lp ℝ 2 (μStrip T)) = hm.toLp s :=
    Lp.ext (hae_s.trans hm.coeFn_toLp.symm)
  rw [heq_lp]
  exact aestronglyMeasurable_stripSliceLp_simpleFunc T s hm

end Papers.arxiv_2504_10628

end
