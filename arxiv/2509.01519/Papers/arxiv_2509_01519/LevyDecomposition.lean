module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yang, Jian Wang, "Weak irreducibility
   of stochastic delay differential equation driven by pure jump noise", arXiv:2509.01519,
   https://arxiv.org/abs/2509.01519. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01519.PhaseSpace
public import Papers.arxiv_2509_01519.JumpNoise
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Canonical Pure-Jump Lévy Process and Jump-Size Decomposition

This module constructs the canonical càdlàg compensated small-jump Lévy process $L^\epsilon$ and
full pure-jump Lévy process $L$ on $\mathbb{R}^n$ (`Euc n`) used in Section 2 of Hao Yang and
Jian Wang, *Weak irreducibility of stochastic delay differential equation driven by pure jump
noise* (`arXiv:2509.01519`).

## Main declarations

* `dyadicScale`: adaptive decreasing sequence of truncation radii $\delta_k \downarrow 0$ with
  $\int_{0 < \|z\| \le \delta_k} \|z\|^2 \, d\nu(z) \le 2^{-4k}$.
* `smallJumpLevy`: canonical càdlàg compensated small-jump Lévy process
  $L^\epsilon(t) = \int_0^t \int_{0 < \|z\| \le \epsilon} z \, \tilde{N}(dz, ds)$, with
  almost-sure uniform-on-compacts approximation (`ae_tendstoUniformlyOn_smallJumpLevy`),
  radius splitting (`smallJumpLevy_ae_eq_trunc_add`), and $L^2$ moments (`smallJumpLevy_moments`).
* `levyProcess`: canonical càdlàg pure-jump Lévy process
  $L(t) = \int_0^t \int_{0 < \|z\| \le 1} z \, \tilde{N}(dz, ds) +
  \int_0^t \int_{\|z\| > 1} z \, N(dz, ds)$ and its symmetric jump-size decomposition
  (`levyProcess_ae_eq_split`).

## Source correspondence

* `8-31.tex`, Section 2: Lévy process $L(t)$ and the small/large
  jump decomposition $L(t) = L^{\tilde{\epsilon}}(t) + \int_0^t \int_{\|z\| > \tilde{\epsilon}}
  z \, N(dz, ds)$ under `(A0)`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_01519

/-! ### Dyadic truncation scales and canonical càdlàg small-jump Lévy process -/

section SmallJumpLevy

variable {Ω : Type*} {n : ℕ}

private lemma integrable_norm_sq_Ioc_any {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
  rcases le_total ε 1 with hε1 | h1ε
  · exact hν.integrable_norm_sq_Ioc hε hε1
  · have hsub : {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} ⊆
        {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ 1} ∪ {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} := by
      intro z hz
      exact (le_or_gt ‖z‖ 1).imp (fun h ↦ ⟨hz.1, h⟩) (fun h ↦ ⟨h, hz.2⟩)
    have hfin : IsFiniteMeasure (ν.restrict {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε}) :=
      isFiniteMeasure_restrict.mpr
        ((measure_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.1)).trans_lt
          (hν.measure_norm_gt_lt_top zero_lt_one)).ne
    have hm2 : MeasurableSet {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} :=
      (measurableSet_lt measurable_const continuous_norm.measurable).inter
        (measurableSet_le continuous_norm.measurable measurable_const)
    have htail : IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) {z : Euc n | 1 < ‖z‖ ∧ ‖z‖ ≤ ε} ν := by
      refine Integrable.of_bound (by fun_prop) (ε ^ 2) ?_
      filter_upwards [ae_restrict_mem hm2] with z hz
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2 2
    exact ((hν.integrable_norm_sq_Ioc zero_le_one le_rfl).union htail).mono_set hsub

private lemma tendsto_integral_norm_sq_Ioc_zero {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun δ : ℝ ↦ ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ}, ‖z‖ ^ 2 ∂ν)
      (𝓝[>] 0) (𝓝 0) := by
  let S₀ : Set (Euc n) := {z | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}
  have hS₀ : MeasurableSet S₀ :=
    (measurableSet_lt measurable_const continuous_norm.measurable).inter
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hint : IntegrableOn (fun z : Euc n ↦ ‖z‖ ^ 2) S₀ ν :=
    integrable_norm_sq_Ioc_any hν hε.le
  have hrew : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ}, ‖z‖ ^ 2 ∂ν) =
        ∫ z in S₀, ({z : Euc n | ‖z‖ ≤ δ}.indicator fun z ↦ ‖z‖ ^ 2) z ∂ν := by
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
    symm
    rw [setIntegral_indicator (measurableSet_le continuous_norm.measurable measurable_const)]
    congr 2; ext z; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hδ.2.le⟩, h.2⟩⟩
  rw [tendsto_congr' hrew]
  have h0 : (∫ z in S₀, (0 : Euc n → ℝ) z ∂ν) = 0 := by simp
  nth_rw 3 [← h0]
  refine tendsto_integral_filter_of_dominated_convergence (G := ℝ) (l := 𝓝[>] (0 : ℝ))
    (fun z : Euc n ↦ ‖z‖ ^ 2) ?_ ?_ hint ?_
  · filter_upwards [self_mem_nhdsWithin] with δ _
    exact (Measurable.indicator (by fun_prop)
      (measurableSet_le continuous_norm.measurable measurable_const)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with δ _
    refine ae_of_all _ fun z ↦ ?_
    by_cases hz : ‖z‖ ≤ δ <;> simp [hz]
  · refine ae_restrict_of_forall_mem hS₀ fun z hz ↦ ?_
    have hz0 : 0 < ‖z‖ := hz.1
    have hev : (fun δ : ℝ ↦ ({z : Euc n | ‖z‖ ≤ δ}.indicator fun w ↦ ‖w‖ ^ 2) z) =ᶠ[𝓝[>] (0 : ℝ)]
        fun _ ↦ 0 := by
      filter_upwards [Ioo_mem_nhdsGT hz0] with δ hδ
      simp [not_le.mpr hδ.2]
    exact tendsto_const_nhds.congr' hev.symm

private lemma exists_small_delta_norm_sq {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε : ℝ} (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ}, ‖z‖ ^ 2 ∂ν ≤ η := by
  have hlim := tendsto_integral_norm_sq_Ioc_zero hν hε
  have hev := (hlim.eventually (Iic_mem_nhds hη)).and (Ioo_mem_nhdsGT hε)
  obtain ⟨δ, h1, h2⟩ := hev.exists
  exact ⟨δ, h2.1, h2.2.le, h1⟩

/-- Adaptive decreasing sequence of truncation radii $\delta_k \downarrow 0$ for `ν` and `ε > 0`
satisfying $\int_{0 < \|z\| \le \delta_k} \|z\|^2 \, d\nu(z) \le 2^{-4k}$. -/
noncomputable def dyadicScale (ν : Measure (Euc n)) (ε : ℝ) : ℕ → ℝ
  | 0 => max ε 0
  | k + 1 =>
    let prev := dyadicScale ν ε k
    by
      classical
      exact if h : ∃ δ : ℝ, 0 < δ ∧ δ ≤ prev / 2 ∧
          ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ}, ‖z‖ ^ 2 ∂ν ≤ (1 / 2 : ℝ) ^ (4 * (k + 1)) then
        Classical.choose h
      else
        prev / 2

lemma dyadicScale_zero_of_pos (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    dyadicScale ν ε 0 = ε := max_eq_left hε.le

lemma dyadicScale_pos (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, 0 < dyadicScale ν ε k
  | 0 => by rw [dyadicScale_zero_of_pos ν hε]; exact hε
  | k + 1 => by
    dsimp only [dyadicScale]; split_ifs with h
    · exact (Classical.choose_spec h).1
    · exact half_pos (dyadicScale_pos ν hε k)

lemma dyadicScale_succ_le_half (ν : Measure (Euc n)) {ε : ℝ} (_hε : 0 < ε) (k : ℕ) :
    dyadicScale ν ε (k + 1) ≤ dyadicScale ν ε k / 2 := by
  dsimp only [dyadicScale]; split_ifs with h
  · exact (Classical.choose_spec h).2.1
  · exact le_rfl

lemma dyadicScale_le_eps (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    ∀ k : ℕ, dyadicScale ν ε k ≤ ε
  | 0 => by rw [dyadicScale_zero_of_pos ν hε]
  | k + 1 => (dyadicScale_succ_le_half ν hε k).trans
      ((half_le_self (dyadicScale_pos ν hε k).le).trans (dyadicScale_le_eps ν hε k))

lemma dyadicScale_antitone (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    Antitone (dyadicScale ν ε) :=
  antitone_nat_of_succ_le fun k ↦
    (dyadicScale_succ_le_half ν hε k).trans (half_le_self (dyadicScale_pos ν hε k).le)

lemma dyadicScale_tendsto_zero (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (dyadicScale ν ε) atTop (𝓝 0) := by
  have hle : ∀ k : ℕ, dyadicScale ν ε k ≤ ε * (1 / 2 : ℝ) ^ k := by
    intro k; induction k with
    | zero => simp [dyadicScale_zero_of_pos ν hε]
    | succ k ih =>
      calc dyadicScale ν ε (k + 1) ≤ dyadicScale ν ε k / 2 := dyadicScale_succ_le_half ν hε k
        _ ≤ (ε * (1 / 2 : ℝ) ^ k) / 2 := div_le_div_of_nonneg_right ih zero_le_two
        _ = ε * (1 / 2 : ℝ) ^ (k + 1) := by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul ε |>.trans
      (by simp))
    (fun k ↦ (dyadicScale_pos ν hε k).le) hle

lemma dyadicScale_integral_le {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε (k + 1)}, ‖z‖ ^ 2 ∂ν ≤
      (1 / 2 : ℝ) ^ (4 * (k + 1)) := by
  have hprev := dyadicScale_pos ν hε k
  have hex := exists_small_delta_norm_sq hν (half_pos hprev) ((1 / 2 : ℝ) ^ (4 * (k + 1)))
    (by positivity)
  dsimp only [dyadicScale]; rw [dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2.2

/-- Predicate asserting that the dyadic small-jump approximations converge uniformly on every
compact interval $[0, m]$ along sample path `ω`. -/
def SmallJumpUniformLimit (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ε : ℝ) (ω : Ω) : Prop :=
  ∃ f : ℝ≥0 → Euc n, ∀ m : ℕ,
    TendstoUniformlyOn
      (fun (k : ℕ) (t : ℝ≥0) ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω)
      f atTop (Set.Iic (m : ℝ≥0))

/-- Canonical càdlàg compensated small-jump Lévy process
$L^\epsilon(t) = \int_0^t \int_{0 < \|z\| \le \epsilon} z \, \tilde{N}(dz, ds)$.
Defined pathwise as the uniform-on-compacts limit of `truncSmallJumpLevy` along `dyadicScale`
when that limit exists, and `0` otherwise. -/
noncomputable def smallJumpLevy (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ε : ℝ) (t : ℝ≥0) (ω : Ω) : Euc n := by
  classical
  exact if h : SmallJumpUniformLimit N ν ε ω then Classical.choose h t else 0

private lemma isCadlag_of_tendstoUniformlyOn_Iic {ψ : ℕ → ℝ≥0 → Euc n} {f : ℝ≥0 → Euc n}
    (hcad : ∀ k, IsCadlag (ψ k))
    (hunif : ∀ m : ℕ, TendstoUniformlyOn ψ f atTop (Set.Iic (m : ℝ≥0))) :
    IsCadlag f := by
  refine ⟨fun t ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt t
    have htm : t < (m : ℝ≥0) := by exact_mod_cast hm
    obtain ⟨K, hK⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (hunif m) (ε / 3) (by positivity))
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      ((hcad K).isRightContinuous t) (ε / 3) (by positivity)
    refine ⟨min δ ((m : ℝ) - (t : ℝ)), lt_min hδ (sub_pos.mpr (NNReal.coe_lt_coe.mpr htm)),
      fun {s} hs hds ↦ ?_⟩
    have hsm : s ∈ Set.Iic (m : ℝ≥0) := by
      rw [NNReal.dist_eq, abs_of_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))] at hds
      have h1 := lt_of_lt_of_le hds (min_le_right _ _)
      exact le_of_lt (NNReal.coe_lt_coe.mp (by rw [NNReal.coe_natCast]; linarith))
    have hds' : dist s t < δ := lt_of_lt_of_le hds (min_le_left _ _)
    have h1 : dist (f s) (ψ K s) < ε / 3 := hK K le_rfl s hsm
    have h3 : dist (ψ K t) (f t) < ε / 3 := by rw [dist_comm]; exact hK K le_rfl t htm.le
    linarith [dist_triangle4 (f s) (ψ K s) (ψ K t) (f t), hδ_lt hs hds']
  · rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨0, by rw [show Set.Iio (0 : ℝ≥0) = ∅ from
        Set.eq_empty_of_forall_notMem fun x hx ↦ not_le_of_gt hx x.coe_nonneg,
        nhdsWithin_empty]; exact tendsto_bot⟩
    · have : (𝓝[<] t).NeBot := by
        let s : ℕ → ℝ≥0 := fun k ↦ Real.toNNReal ((t : ℝ) * (1 - 1 / ((k : ℝ) + 2)))
        have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0)
        have hlt_s (k : ℕ) : s k < t := by
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (mul_nonneg ht_pos.le
            (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))))]
          nlinarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
        have htend_s : Tendsto s atTop (𝓝 t) := by
          rw [← NNReal.tendsto_coe]
          have hcoe : (fun k : ℕ ↦ ((s k : ℝ≥0) : ℝ)) =
              fun k : ℕ ↦ (t : ℝ) * (1 - 1 / ((k : ℝ) + 2)) := funext fun k ↦
            Real.coe_toNNReal _ (mul_nonneg ht_pos.le
              (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))))
          rw [hcoe]
          simpa using (tendsto_const_nhds (x := (t : ℝ))).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))))
        exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s htend_s
          (Eventually.of_forall hlt_s)).neBot
      obtain ⟨m, hm⟩ := exists_nat_gt t
      have htm : t < (m : ℝ≥0) := by exact_mod_cast hm
      have hunif' (ε : ℝ) (hε : 0 < ε) : ∃ N, ∀ k ≥ N, ∀ s ≤ t, dist (f s) (ψ k s) < ε := by
        obtain ⟨N, hN⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp (hunif m) ε hε)
        exact ⟨N, fun k hk s hs ↦ hN k hk s (hs.trans htm.le)⟩
      choose L hL using fun k ↦ (hcad k).tendsto_nhdsLT t
      have hL_cauchy : CauchySeq L := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := hunif' (ε / 3) (by positivity)
        refine ⟨N, fun k hk j hj ↦ ?_⟩
        have hdist : ∀ s < t, dist (ψ k s) (ψ j s) ≤ 2 * (ε / 3) := fun s hs ↦ by
          have hk' : dist (ψ k s) (f s) < ε / 3 := by rw [dist_comm]; exact hN k hk s hs.le
          have hj' : dist (f s) (ψ j s) < ε / 3 := hN j hj s hs.le
          linarith [dist_triangle (ψ k s) (f s) (ψ j s)]
        linarith [le_of_tendsto ((hL k).dist (hL j))
          (eventually_nhdsWithin_of_forall hdist)]
      obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hL_cauchy
      refine ⟨L₀, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := hunif' (ε / 3) (by positivity)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hL₀ (ε / 3) (by positivity)
      let k := max N₁ N₂
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp (hL k) (ε / 3) (by positivity)
      exact ⟨δ, hδ, fun {s} hs hds ↦ by
        have hst : s ≤ t := le_of_lt (show s < t from hs)
        linarith [dist_triangle4 (f s) (ψ k s) (L k) L₀, hN₁ k (le_max_left _ _) s hst,
          hδ_lt hs hds, hN₂ k (le_max_right _ _)]⟩

/-- Every sample path $t \mapsto L^\epsilon(t, \omega)$ is càdlàg. -/
theorem isCadlag_smallJumpLevy (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ε : ℝ) (ω : Ω) :
    IsCadlag fun t : ℝ≥0 ↦ smallJumpLevy N ν ε t ω := by
  by_cases h : SmallJumpUniformLimit N ν ε ω
  · have heq : (fun t : ℝ≥0 ↦ smallJumpLevy N ν ε t ω) = Classical.choose h :=
      funext fun t ↦ by simp only [smallJumpLevy, h, ↓reduceDIte]
    rw [heq]
    exact isCadlag_of_tendstoUniformlyOn_Iic
      (fun k ↦ isCadlag_truncSmallJumpLevy N ν (dyadicScale ν ε k) ε ω)
      (Classical.choose_spec h)
  · have heq : (fun t : ℝ≥0 ↦ smallJumpLevy N ν ε t ω) = 0 :=
      funext fun t ↦ by simp only [smallJumpLevy, h, ↓reduceDIte]; rfl
    rw [heq]; exact IsCadlag.const

@[simp]
theorem smallJumpLevy_zero (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (ε : ℝ) (ω : Ω) :
    smallJumpLevy N ν ε 0 ω = 0 := by
  by_cases h : SmallJumpUniformLimit N ν ε ω
  · simp only [smallJumpLevy, h, ↓reduceDIte]
    have hf0 := (Classical.choose_spec h 0).tendsto_at (Set.mem_Iic.mpr le_rfl)
    simp only [Nat.cast_zero, truncSmallJumpLevy_zero] at hf0
    exact tendsto_nhds_unique hf0 tendsto_const_nhds
  · simp only [smallJumpLevy, h, ↓reduceDIte]

private lemma measurableSet_smallJumpUniformLimit
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) :
    MeasurableSet[smallJumpSigma N ε] {ω | SmallJumpUniformLimit N ν ε ω} := by
  let u (k : ℕ) (t : ℝ≥0) (ω : Ω) : Euc n :=
    truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω
  have hu_m (k : ℕ) (t : ℝ≥0) : Measurable[smallJumpSigma N ε] (u k t) :=
    measurable_truncSmallJumpLevy N ν (dyadicScale_pos ν hε k).le t
  let CauchyCond (ω : Ω) : Prop :=
    ∀ (m r : ℕ), ∃ K : ℕ, ∀ p q : ℕ, K ≤ p → K ≤ q →
      (∀ q_rat : ℚ, 0 ≤ q_rat → (q_rat : ℝ) ≤ m →
        ‖u p (Real.toNNReal q_rat) ω - u q (Real.toNNReal q_rat) ω‖ ≤ (1 / 2 : ℝ) ^ (r + 1)) ∧
      ‖u p m ω - u q m ω‖ ≤ (1 / 2 : ℝ) ^ (r + 1)
  have heq : {ω | SmallJumpUniformLimit N ν ε ω} = {ω | CauchyCond ω} := by
    ext ω; simp only [mem_ofPred_eq]; constructor
    · rintro ⟨f, hf⟩ m r
      obtain ⟨K, hK⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp (hf m) ((1 / 2 : ℝ) ^ (r + 2)) (by positivity))
      refine ⟨K, fun p q hp hq ↦ ⟨fun q_rat hq0 hqm ↦ ?_, ?_⟩⟩
      · have ht : Real.toNNReal q_rat ∈ Set.Iic (m : ℝ≥0) := by
          simp only [mem_Iic, ← NNReal.coe_le_coe, Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq0),
            NNReal.coe_natCast]
          exact hqm
        have d1 : dist (u p (Real.toNNReal q_rat) ω) (f (Real.toNNReal q_rat)) <
            (1 / 2 : ℝ) ^ (r + 2) := by
          rw [dist_comm]; exact hK p hp _ ht
        have d2 : dist (f (Real.toNNReal q_rat)) (u q (Real.toNNReal q_rat) ω) <
            (1 / 2 : ℝ) ^ (r + 2) :=
          hK q hq _ ht
        calc ‖u p (Real.toNNReal q_rat) ω - u q (Real.toNNReal q_rat) ω‖
            = dist (u p (Real.toNNReal q_rat) ω) (u q (Real.toNNReal q_rat) ω) :=
              (dist_eq_norm _ _).symm
          _ ≤ dist (u p (Real.toNNReal q_rat) ω) (f (Real.toNNReal q_rat)) +
              dist (f (Real.toNNReal q_rat)) (u q (Real.toNNReal q_rat) ω) := dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (r + 2) + (1 / 2 : ℝ) ^ (r + 2) := add_le_add d1.le d2.le
          _ = (1 / 2 : ℝ) ^ (r + 1) := by ring
      · have d1 : dist (u p (m : ℝ≥0) ω) (f (m : ℝ≥0)) < (1 / 2 : ℝ) ^ (r + 2) := by
          rw [dist_comm]; exact hK p hp (m : ℝ≥0) le_rfl
        have d2 : dist (f (m : ℝ≥0)) (u q (m : ℝ≥0) ω) < (1 / 2 : ℝ) ^ (r + 2) :=
          hK q hq (m : ℝ≥0) le_rfl
        calc ‖u p m ω - u q m ω‖ = dist (u p m ω) (u q m ω) := (dist_eq_norm _ _).symm
          _ ≤ dist (u p m ω) (f m) + dist (f m) (u q m ω) := dist_triangle _ _ _
          _ ≤ (1 / 2 : ℝ) ^ (r + 2) + (1 / 2 : ℝ) ^ (r + 2) := add_le_add d1.le d2.le
          _ = (1 / 2 : ℝ) ^ (r + 1) := by ring
    · intro hc
      have hc_unif : ∀ m : ℕ,
          UniformCauchySeqOn (fun (k : ℕ) (t : ℝ≥0) ↦ u k t ω) atTop (Set.Iic (m : ℝ≥0)) := by
        intro m; rw [Metric.uniformCauchySeqOn_iff]
        intro η hη
        obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hη (by norm_num : (1 / 2 : ℝ) < 1)
        obtain ⟨K, hK⟩ := hc m r
        refine ⟨K, fun p hp q hq t ht ↦ ?_⟩
        rw [dist_eq_norm]
        have hpow : (1 / 2 : ℝ) ^ (r + 1) < η := lt_of_le_of_lt
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ r)) hr
        rcases eq_or_lt_of_le (show t ≤ (m : ℝ≥0) from ht) with rfl | hlt
        · exact (hK p q hp hq).2.trans_lt hpow
        · have hrc : ContinuousWithinAt (fun s ↦ ‖u p s ω - u q s ω‖) (Set.Ioi t) t :=
            (((isCadlag_truncSmallJumpLevy N ν _ ε ω).sub
              (isCadlag_truncSmallJumpLevy N ν _ ε ω)).isRightContinuous t).norm
          have hfreq : ∃ᶠ s in 𝓝[>] t, ‖u p s ω - u q s ω‖ ≤ (1 / 2 : ℝ) ^ (r + 1) := by
            rw [Metric.nhdsWithin_basis_ball.frequently_iff]
            intro δ hδ
            obtain ⟨q_rat, hq1, hq2⟩ := exists_rat_btwn
              (lt_min (lt_add_of_pos_right (t : ℝ) hδ) (NNReal.coe_lt_coe.mpr hlt))
            have hq0 : (0 : ℝ) ≤ q_rat := le_trans t.2 hq1.le
            have hqm : (q_rat : ℝ) ≤ m := le_of_lt ((lt_min_iff.mp hq2).2)
            refine ⟨Real.toNNReal q_rat, ⟨?_, ?_⟩,
              (hK p q hp hq).1 q_rat (Rat.cast_nonneg.mp hq0) hqm⟩
            · rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.mpr _)]
              · have : ((Real.toNNReal q_rat : ℝ≥0) : ℝ) < (t : ℝ) + δ := by
                  rw [Real.coe_toNNReal _ hq0]; exact (lt_min_iff.mp hq2).1
                linarith
              · rw [Real.coe_toNNReal _ hq0]; exact hq1
            · rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
          exact (isClosed_Iic.mem_of_frequently_of_tendsto hfreq hrc).trans_lt hpow
      refine ⟨fun t ↦ limUnder atTop (fun k ↦ u k t ω), fun m ↦ ?_⟩
      refine (hc_unif m).tendstoUniformlyOn_of_tendsto fun t ht ↦ ?_
      have hcauchy : CauchySeq (fun k : ℕ ↦ u k t ω) := by
        rw [Metric.cauchySeq_iff]
        intro η hη
        obtain ⟨K, hK⟩ := Metric.uniformCauchySeqOn_iff.mp (hc_unif m) η hη
        exact ⟨K, fun p hp q hq ↦ hK p hp q hq t ht⟩
      exact hcauchy.tendsto_limUnder
  rw [heq]
  have h_all : {ω | CauchyCond ω} =
      ⋂ (m : ℕ) (r : ℕ), ⋃ (K : ℕ), ⋂ (p ≥ K) (q ≥ K),
        ((⋂ (q_rat : ℚ) (_ : 0 ≤ q_rat) (_ : (q_rat : ℝ) ≤ m),
          {ω | ‖u p (Real.toNNReal q_rat) ω - u q (Real.toNNReal q_rat) ω‖ ≤
            (1 / 2 : ℝ) ^ (r + 1)}) ∩
         {ω | ‖u p m ω - u q m ω‖ ≤ (1 / 2 : ℝ) ^ (r + 1)}) := by
    ext ω; dsimp only [CauchyCond]
    simp only [mem_iInter, mem_iUnion, mem_inter_iff, mem_ofPred_eq, ge_iff_le]
    refine ⟨fun h m r ↦ ?_, fun h m r ↦ ?_⟩
    · obtain ⟨K, hK⟩ := h m r
      exact ⟨K, fun p hp q hq ↦ ⟨fun q_rat h0 hm ↦ (hK p q hp hq).1 q_rat h0 hm,
        (hK p q hp hq).2⟩⟩
    · obtain ⟨K, hK⟩ := h m r
      exact ⟨K, fun p hp q hq ↦ ⟨fun q_rat h0 hm ↦ (hK p q hp hq).1 q_rat h0 hm,
        (hK p q hp hq).2⟩⟩
  rw [h_all]
  let _ : MeasurableSpace Ω := smallJumpSigma N ε
  refine MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun r ↦
    MeasurableSet.iUnion fun K ↦ MeasurableSet.biInter (to_countable _) fun p _ ↦
      MeasurableSet.biInter (to_countable _) fun q _ ↦ MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.iInter fun q_rat ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iInter fun _ ↦ ?_
    exact ((hu_m p _).sub (hu_m q _)).norm measurableSet_Iic
  · exact ((hu_m p _).sub (hu_m q _)).norm measurableSet_Iic

/-- For `0 < ε`, $L^\epsilon_t$ is measurable with respect to `smallJumpSigma N ε`. -/
theorem measurable_smallJumpLevy_smallJumpSigma
    (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Measurable[smallJumpSigma N ε] (smallJumpLevy N ν ε t) := by
  have hmSet := measurableSet_smallJumpUniformLimit N ν hε
  have heq : smallJumpLevy N ν ε t = {ω | SmallJumpUniformLimit N ν ε ω}.indicator
      (fun ω ↦ limUnder atTop (fun k ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω)) := by
    funext ω; simp only [indicator, mem_ofPred_eq]
    by_cases h : SmallJumpUniformLimit N ν ε ω
    · simp only [smallJumpLevy, h, ↓reduceDIte, ↓reduceIte]
      have hlim := ((Classical.choose_spec h ⌈(t : ℝ)⌉₊).tendsto_at
        (by exact_mod_cast Nat.le_ceil (t : ℝ))).limUnder_eq.symm
      exact hlim
    · simp only [smallJumpLevy, h, ↓reduceDIte, ↓reduceIte]
  rw [heq]
  let _ : MeasurableSpace Ω := smallJumpSigma N ε
  have hlim_m : Measurable
      (fun ω ↦ limUnder atTop (fun k ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω)) :=
    (StronglyMeasurable.limUnder fun k ↦
      (measurable_truncSmallJumpLevy N ν
        (dyadicScale_pos ν hε k).le t).stronglyMeasurable).measurable
  exact Measurable.indicator hlim_m hmSet

/-- For `0 < ε`, $L^\epsilon_t$ is measurable with respect to the ambient $\sigma$-algebra when `N`
is measurable. -/
theorem measurable_smallJumpLevy [MeasurableSpace Ω]
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ν : Measure (Euc n))
    {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Measurable (smallJumpLevy N ν ε t) :=
  (measurable_smallJumpLevy_smallJumpSigma N ν hε t).mono (smallJumpSigma_le hN ε) le_rfl

/-- Almost surely, the truncated processes $L^{\delta_k, \epsilon}$ converge uniformly on every
compact interval $[0, m]$ to $L^\epsilon$. -/
theorem ae_tendstoUniformlyOn_smallJumpLevy [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ m : ℕ,
      TendstoUniformlyOn (fun (k : ℕ) (t : ℝ≥0) ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω)
        (fun t : ℝ≥0 ↦ smallJumpLevy N ν ε t ω) atTop (Set.Iic (m : ℝ≥0)) := by
  have := hprm.isProbabilityMeasure
  let C₀ : ℝ := (∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν) + 1
  have hC₀ : 0 < C₀ := by
    have hnn : 0 ≤ ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν :=
      setIntegral_nonneg (measurableSet_lt measurable_const continuous_norm.measurable |>.inter
        (measurableSet_le continuous_norm.measurable measurable_const)) fun _ _ ↦ sq_nonneg _
    linarith
  have hae_step : ∀ m : ℕ, ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      ∀ t ≤ (m : ℝ≥0),
        ‖truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) (dyadicScale ν ε k) t ω‖ ≤
          (1 / 2 : ℝ) ^ k := by
    intro m
    let E (k : ℕ) : Set Ω := {ω | ∃ t ≤ (m : ℝ≥0), ((1 / 2 : ℝ) ^ k : ℝ) <
      ‖truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) (dyadicScale ν ε k) t ω‖}
    have hsum : ∑' k : ℕ, P (E k) ≠ ∞ := by
      have hbd : ∀ k : ℕ,
          P (E k) ≤ ENNReal.ofReal (Real.sqrt ((m : ℝ) * C₀) * (1 / 2 : ℝ) ^ k) := by
        intro k
        let ηk : ℝ≥0 := ⟨(1 / 2 : ℝ) ^ k, by positivity⟩
        have hmax := measure_exists_truncSmallJumpLevy_gt_le hν hprm
          (dyadicScale_pos ν hε (k + 1)) (dyadicScale_antitone ν hε (Nat.le_succ k))
          (m : ℝ≥0) ηk
        have hint_le : ∫ z in {z : Euc n | dyadicScale ν ε (k + 1) < ‖z‖ ∧
            ‖z‖ ≤ dyadicScale ν ε k}, ‖z‖ ^ 2 ∂ν ≤ C₀ * (1 / 2 : ℝ) ^ (4 * k) := by
          refine (setIntegral_mono_set (integrable_norm_sq_Ioc_any hν (dyadicScale_pos ν hε k).le)
            (ae_of_all _ fun _ ↦ sq_nonneg _)
            (Eventually.of_forall fun z
              (hz : dyadicScale ν ε (k + 1) < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε k) ↦
              ⟨(dyadicScale_pos ν hε (k + 1)).trans hz.1, hz.2⟩)).trans ?_
          cases k with
          | zero =>
            rw [dyadicScale_zero_of_pos ν hε]; simp only [mul_zero, pow_zero, mul_one, C₀]
            linarith
          | succ k =>
            refine (dyadicScale_integral_le hν hε k).trans ?_
            have h1C : (1 : ℝ) ≤ C₀ := by
              have hnn : 0 ≤ ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν :=
                setIntegral_nonneg
                  (measurableSet_lt measurable_const continuous_norm.measurable |>.inter
                    (measurableSet_le continuous_norm.measurable measurable_const))
                  fun _ _ ↦ sq_nonneg _
              dsimp only [C₀]; linarith
            calc (1 / 2 : ℝ) ^ (4 * (k + 1))
                = 1 * (1 / 2 : ℝ) ^ (4 * (k + 1)) := (one_mul _).symm
              _ ≤ C₀ * (1 / 2 : ℝ) ^ (4 * (k + 1)) :=
                  mul_le_mul_of_nonneg_right h1C (by positivity)
        have hη_pos : (0 : ℝ≥0∞) < ηk :=
          ENNReal.coe_pos.mpr (by change 0 < (1 / 2 : ℝ) ^ k; positivity)
        have hη_ne : (ηk : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
        rw [mul_comm (ηk : ℝ≥0∞)] at hmax
        refine (ENNReal.mul_le_mul_iff_left hη_pos.ne' hη_ne).mp (hmax.trans ?_)
        have hη_ofReal : (ηk : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) :=
          (ENNReal.ofReal_coe_nnreal).symm
        rw [hη_ofReal, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc Real.sqrt ((m : ℝ) * ∫ z in {z | dyadicScale ν ε (k + 1) < ‖z‖ ∧
              ‖z‖ ≤ dyadicScale ν ε k}, ‖z‖ ^ 2 ∂ν)
            ≤ Real.sqrt ((m : ℝ) * (C₀ * (1 / 2 : ℝ) ^ (4 * k))) :=
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hint_le m.cast_nonneg)
          _ = Real.sqrt ((m : ℝ) * C₀) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
              rw [← mul_assoc, Real.sqrt_mul (by positivity),
                show (1 / 2 : ℝ) ^ (4 * k) = (((1 / 2 : ℝ) ^ k) ^ 2) ^ 2 by ring,
                Real.sqrt_sq (by positivity)]
          _ = Real.sqrt ((m : ℝ) * C₀) * (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by ring
      have htsum_real : Summable fun k : ℕ ↦ Real.sqrt ((m : ℝ) * C₀) * (1 / 2 : ℝ) ^ k :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have htsum_ne :
          (∑' k : ℕ, ENNReal.ofReal (Real.sqrt ((m : ℝ) * C₀) * (1 / 2 : ℝ) ^ k)) ≠ ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) htsum_real]
        exact ENNReal.ofReal_ne_top
      exact ne_top_of_le_ne_top htsum_ne (tsum_le_tsum hbd)
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    refine hω.mono fun k hk t ht ↦ ?_
    have hnot : ¬∃ s ≤ (m : ℝ≥0), ((1 / 2 : ℝ) ^ k : ℝ) <
        ‖truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) (dyadicScale ν ε k) s ω‖ := hk
    push Not at hnot
    exact hnot t ht
  have hae_add : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ t : ℝ≥0,
      truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) ε t ω =
        truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) (dyadicScale ν ε k) t ω +
          truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω := by
    rw [ae_all_iff]; intro k
    exact truncSmallJumpLevy_add hν hprm (dyadicScale_pos ν hε (k + 1))
      (dyadicScale_antitone ν hε (Nat.le_succ k)) (dyadicScale_le_eps ν hε k)
  have hae_all_m : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ᶠ k in atTop,
      ∀ t ≤ (m : ℝ≥0),
        ‖truncSmallJumpLevy N ν (dyadicScale ν ε (k + 1)) (dyadicScale ν ε k) t ω‖ ≤
          (1 / 2 : ℝ) ^ k := ae_all_iff.mpr hae_step
  filter_upwards [hae_all_m, hae_add] with ω hm hadd
  have hlim : SmallJumpUniformLimit N ν ε ω := by
    refine ⟨fun t ↦ limUnder atTop
      (fun k ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω), fun m ↦ ?_⟩
    have huc : ∀ η > 0, ∃ K : ℕ, ∀ p ≥ K, ∀ q ≥ K, ∀ t ∈ Set.Iic (m : ℝ≥0),
        ‖truncSmallJumpLevy N ν (dyadicScale ν ε p) ε t ω -
          truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω‖ < η := by
      intro η hη
      obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hm m)
      obtain ⟨K₁, hK₁⟩ := exists_pow_lt_of_lt_one (half_pos (half_pos hη))
        (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max K₀ K₁, fun p hp q hq t ht ↦ ?_⟩
      have htel : ∀ a b : ℕ, a ≤ b →
          ‖truncSmallJumpLevy N ν (dyadicScale ν ε b) ε t ω -
            truncSmallJumpLevy N ν (dyadicScale ν ε a) ε t ω‖ ≤
              ∑ i ∈ Finset.Ico a b,
                ‖truncSmallJumpLevy N ν (dyadicScale ν ε (i + 1)) (dyadicScale ν ε i) t ω‖ := by
        intro a b hab; induction hab with
        | refl => simp
        | @step b hab ih =>
          rw [Finset.sum_Ico_succ_top hab, hadd b t, add_sub_assoc]
          exact (norm_add_le _ _).trans ((add_le_add_right ih _).trans_eq (add_comm _ _))
      have hbound : ∀ a : ℕ, max K₀ K₁ ≤ a →
          ‖truncSmallJumpLevy N ν (dyadicScale ν ε a) ε t ω -
            truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω‖ < η / 2 := by
        intro a ha
        calc ‖truncSmallJumpLevy N ν (dyadicScale ν ε a) ε t ω -
              truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω‖
            ≤ ∑ i ∈ Finset.Ico (max K₀ K₁) a,
                ‖truncSmallJumpLevy N ν (dyadicScale ν ε (i + 1)) (dyadicScale ν ε i) t ω‖ :=
              htel _ _ ha
          _ ≤ ∑ i ∈ Finset.Ico (max K₀ K₁) a, (1 / 2 : ℝ) ^ i := by
              refine Finset.sum_le_sum fun i hi ↦ hK₀ i
                ((le_max_left K₀ K₁).trans (Finset.mem_Ico.mp hi).1) t ht
          _ ≤ 2 * (1 / 2 : ℝ) ^ (max K₀ K₁) := by
              have hshift : ∑ i ∈ Finset.Ico (max K₀ K₁) a, (1 / 2 : ℝ) ^ i =
                  (1 / 2 : ℝ) ^ (max K₀ K₁) *
                    ∑ j ∈ Finset.range (a - max K₀ K₁), (1 / 2 : ℝ) ^ j := by
                rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
                simp [pow_add]
              rw [hshift]
              have hrng := sum_le_hasSum (Finset.range (a - max K₀ K₁))
                (fun _ _ ↦ by positivity)
                (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
                  (by norm_num : (1 / 2 : ℝ) < 1))
              norm_num at hrng
              nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (max K₀ K₁) by positivity]
          _ ≤ 2 * (1 / 2 : ℝ) ^ K₁ := mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right K₀ K₁)) zero_le_two
          _ < η / 2 := by linarith
      calc ‖truncSmallJumpLevy N ν (dyadicScale ν ε p) ε t ω -
            truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω‖
          ≤ ‖truncSmallJumpLevy N ν (dyadicScale ν ε p) ε t ω -
              truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω‖ +
            ‖truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω -
              truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖truncSmallJumpLevy N ν (dyadicScale ν ε p) ε t ω -
              truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω‖ +
            ‖truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω -
              truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω‖ := by
            rw [norm_sub_rev (truncSmallJumpLevy N ν (dyadicScale ν ε (max K₀ K₁)) ε t ω)]
        _ < η / 2 + η / 2 := add_lt_add (hbound p hp) (hbound q hq)
        _ = η := add_halves η
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨K, hK⟩ := huc (η / 2) (half_pos hη)
    refine eventually_atTop.mpr ⟨K, fun p hp t ht ↦ ?_⟩
    have hcauchy : CauchySeq fun q : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω :=
      Metric.cauchySeq_iff.mpr fun δ hδ ↦
        let ⟨K', hK'⟩ := huc δ hδ
        ⟨K', fun a ha b hb ↦ by rw [dist_eq_norm]; exact hK' a ha b hb t ht⟩
    have htend : Tendsto (fun q : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω)
        atTop (𝓝 (limUnder atTop fun q : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω)) :=
      hcauchy.tendsto_limUnder
    have hle_half :
        dist (limUnder atTop fun q : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε q) ε t ω)
          (truncSmallJumpLevy N ν (dyadicScale ν ε p) ε t ω) ≤ η / 2 :=
      le_of_tendsto_of_tendsto (htend.dist tendsto_const_nhds) tendsto_const_nhds
        (eventually_atTop.mpr ⟨K, fun q hq ↦ by
          dsimp only; rw [dist_comm, dist_eq_norm]; exact (hK p hp q hq t ht).le⟩)
    exact lt_of_le_of_lt hle_half (half_lt_self hη)
  intro m
  have heq_f : EqOn (fun t ↦ smallJumpLevy N ν ε t ω) (Classical.choose hlim) (Set.Iic (m : ℝ≥0)) :=
    fun t _ ↦ by simp only [smallJumpLevy, hlim, ↓reduceDIte]
  exact (Classical.choose_spec hlim m).congr_right heq_f.symm

private lemma tendstoInMeasure_add_fun [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ : ℕ → Ω → Euc n} {g₁ g₂ : Ω → Euc n}
    (h1 : TendstoInMeasure P f₁ atTop g₁) (h2 : TendstoInMeasure P f₂ atTop g₂) :
    TendstoInMeasure P (fun k ↦ f₁ k + f₂ k) atTop (g₁ + g₂) := by
  rw [tendstoInMeasure_iff_norm] at h1 h2 ⊢
  intro η hη
  have h1' := h1 (η / 2) (half_pos hη)
  have h2' := h2 (η / 2) (half_pos hη)
  have hsub (k : ℕ) :
      {ω | η ≤ ‖(f₁ k + f₂ k) ω - (g₁ + g₂) ω‖} ⊆
        {ω | η / 2 ≤ ‖f₁ k ω - g₁ ω‖} ∪ {ω | η / 2 ≤ ‖f₂ k ω - g₂ ω‖} := by
    intro ω hω
    simp only [mem_union, mem_ofPred_eq, Pi.add_apply] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri : ‖f₁ k ω + f₂ k ω - (g₁ ω + g₂ ω)‖ ≤ ‖f₁ k ω - g₁ ω‖ + ‖f₂ k ω - g₂ ω‖ := by
      simpa [add_sub_add_comm] using norm_add_le (f₁ k ω - g₁ ω) (f₂ k ω - g₂ ω)
    linarith
  have hsum_lim : Tendsto (fun k ↦
      P {ω | η / 2 ≤ ‖f₁ k ω - g₁ ω‖} + P {ω | η / 2 ≤ ‖f₂ k ω - g₂ ω‖}) atTop (𝓝 0) := by
    simpa using h1'.add h2'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun _ ↦ bot_le) fun k ↦ (measure_mono (hsub k)).trans (measure_union_le _ _)

private lemma tendstoInMeasure_const_fun [MeasurableSpace Ω] {P : Measure Ω} (g : Ω → Euc n) :
    TendstoInMeasure P (fun _ : ℕ ↦ g) atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro η hη
  simp [hη.not_ge]

private lemma tendstoInMeasure_ae_eq_fun [MeasurableSpace Ω] {P : Measure Ω}
    {f : ℕ → Ω → Euc n} {g₁ g₂ : Ω → Euc n}
    (h1 : TendstoInMeasure P f atTop g₁) (h2 : TendstoInMeasure P f atTop g₂) :
    g₁ =ᵐ[P] g₂ := by
  rw [tendstoInMeasure_iff_norm] at h1 h2
  have hzero (m : ℕ) : P {ω | (1 / ((m : ℝ) + 1)) ≤ ‖g₁ ω - g₂ ω‖} = 0 := by
    let η : ℝ := 1 / ((m : ℝ) + 1)
    have hη : 0 < η := by positivity
    have hsub (k : ℕ) : {ω | η ≤ ‖g₁ ω - g₂ ω‖} ⊆
        {ω | η / 2 ≤ ‖f k ω - g₁ ω‖} ∪ {ω | η / 2 ≤ ‖f k ω - g₂ ω‖} := by
      intro ω hω
      simp only [mem_union, mem_ofPred_eq] at hω ⊢
      by_contra hnot
      push Not at hnot
      have htri : ‖g₁ ω - g₂ ω‖ ≤ ‖f k ω - g₁ ω‖ + ‖f k ω - g₂ ω‖ := by
        calc ‖g₁ ω - g₂ ω‖ ≤ ‖g₁ ω - f k ω‖ + ‖f k ω - g₂ ω‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖f k ω - g₁ ω‖ + ‖f k ω - g₂ ω‖ := by rw [norm_sub_rev]
      linarith
    have hlim : Tendsto (fun k ↦
        P {ω | η / 2 ≤ ‖f k ω - g₁ ω‖} + P {ω | η / 2 ≤ ‖f k ω - g₂ ω‖}) atTop (𝓝 0) := by
      simpa using (h1 (η / 2) (half_pos hη)).add (h2 (η / 2) (half_pos hη))
    have hle : P {ω | η ≤ ‖g₁ ω - g₂ ω‖} ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim
        (Eventually.of_forall fun k ↦ (measure_mono (hsub k)).trans (measure_union_le _ _))
    exact nonpos_iff_eq_zero.mp hle
  have hnull : P {ω | g₁ ω ≠ g₂ ω} = 0 := by
    have hunion : {ω | g₁ ω ≠ g₂ ω} ⊆ ⋃ m : ℕ, {ω | (1 / ((m : ℝ) + 1)) ≤ ‖g₁ ω - g₂ ω‖} := by
      intro ω hω
      simp only [mem_iUnion, mem_ofPred_eq, ne_eq] at hω ⊢
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr (sub_ne_zero.mpr hω))
      exact ⟨m, hm.le⟩
    exact measure_mono_null hunion (measure_iUnion_null hzero)
  exact ae_iff.mpr hnull

/-- Splitting the compensated small-jump Lévy process at any intermediate radius `0 < δ ≤ ε`:
$L^\epsilon_t = L^{\delta, \epsilon}_t + L^\delta_t$ for all $t \ge 0$ almost surely. -/
theorem smallJumpLevy_ae_eq_trunc_add [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      smallJumpLevy N ν ε t ω = truncSmallJumpLevy N ν δ ε t ω + smallJumpLevy N ν δ t ω := by
  have := hprm.isProbabilityMeasure
  have hε : 0 < ε := lt_of_lt_of_le hδ hδε
  have hpoint (t : ℝ≥0) :
      smallJumpLevy N ν ε t =ᵐ[P] fun ω ↦
        truncSmallJumpLevy N ν δ ε t ω + smallJumpLevy N ν δ t ω := by
    have hlim_eps : TendstoInMeasure P
        (fun k : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t) atTop
        (smallJumpLevy N ν ε t) :=
      tendstoInMeasure_of_tendsto_ae
        (fun k ↦ ((measurable_truncSmallJumpLevy N ν (dyadicScale_pos ν hε k).le t).mono
          (smallJumpSigma_le hprm.measurable ε) le_rfl).aestronglyMeasurable)
        ((ae_tendstoUniformlyOn_smallJumpLevy hν hprm hε).mono fun ω hω ↦
          (hω ⌈(t : ℝ)⌉₊).tendsto_at (by exact_mod_cast Nat.le_ceil (t : ℝ)))
    have hlim_del : TendstoInMeasure P
        (fun k : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν δ k) δ t) atTop
        (smallJumpLevy N ν δ t) :=
      tendstoInMeasure_of_tendsto_ae
        (fun k ↦ ((measurable_truncSmallJumpLevy N ν (dyadicScale_pos ν hδ k).le t).mono
          (smallJumpSigma_le hprm.measurable δ) le_rfl).aestronglyMeasurable)
        ((ae_tendstoUniformlyOn_smallJumpLevy hν hprm hδ).mono fun ω hω ↦
          (hω ⌈(t : ℝ)⌉₊).tendsto_at (by exact_mod_cast Nat.le_ceil (t : ℝ)))
    have hlim_rhs : TendstoInMeasure P
        (fun k : ℕ ↦ truncSmallJumpLevy N ν δ ε t +
          truncSmallJumpLevy N ν (dyadicScale ν δ k) δ t) atTop
        (truncSmallJumpLevy N ν δ ε t + smallJumpLevy N ν δ t) :=
      tendstoInMeasure_add_fun (tendstoInMeasure_const_fun _) hlim_del
    have hdiff_zero : TendstoInMeasure P
        (fun k : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t -
          (truncSmallJumpLevy N ν δ ε t + truncSmallJumpLevy N ν (dyadicScale ν δ k) δ t))
        atTop 0 := by
      rw [tendstoInMeasure_iff_norm]
      intro η hη
      have hev_k : ∀ᶠ k in atTop, dyadicScale ν ε k ≤ δ ∧ dyadicScale ν δ k ≤ δ :=
        ((dyadicScale_tendsto_zero ν hε).eventually (Iic_mem_nhds hδ)).and
          ((dyadicScale_tendsto_zero ν hδ).eventually (Iic_mem_nhds hδ))
      have hint_lim : Tendsto (fun k : ℕ ↦
          (t : ℝ) * ∫ z in {z : Euc n | min (dyadicScale ν ε k) (dyadicScale ν δ k) < ‖z‖ ∧
            ‖z‖ ≤ max (dyadicScale ν ε k) (dyadicScale ν δ k)}, ‖z‖ ^ 2 ∂ν)
          atTop (𝓝 0) := by
        have hmax0 : Tendsto (fun k : ℕ ↦ max (dyadicScale ν ε k) (dyadicScale ν δ k))
            atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((dyadicScale_tendsto_zero ν hε).max (dyadicScale_tendsto_zero ν hδ) |>.trans
              (by simp))
            (Eventually.of_forall fun k ↦ lt_max_of_lt_left (dyadicScale_pos ν hε k))
        have hcomp := (tendsto_integral_norm_sq_Ioc_zero hν hδ).comp hmax0
        have hle_seq : ∀ k : ℕ,
            (t : ℝ) * ∫ z in {z : Euc n | min (dyadicScale ν ε k) (dyadicScale ν δ k) < ‖z‖ ∧
              ‖z‖ ≤ max (dyadicScale ν ε k) (dyadicScale ν δ k)}, ‖z‖ ^ 2 ∂ν ≤
            (t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧
              ‖z‖ ≤ max (dyadicScale ν ε k) (dyadicScale ν δ k)}, ‖z‖ ^ 2 ∂ν := fun k ↦
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set
              (integrable_norm_sq_Ioc_any hν (le_max_of_le_left (dyadicScale_pos ν hε k).le))
              (ae_of_all _ fun _ ↦ sq_nonneg _)
              (Eventually.of_forall fun z hz ↦
                ⟨(lt_min (dyadicScale_pos ν hε k) (dyadicScale_pos ν hδ k)).trans hz.1, hz.2⟩))
            t.2
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          ((hcomp.const_mul (t : ℝ)).trans (by simp))
          (fun k ↦ mul_nonneg t.2 (setIntegral_nonneg
            (measurableSet_lt measurable_const continuous_norm.measurable |>.inter
              (measurableSet_le continuous_norm.measurable measurable_const))
            fun _ _ ↦ sq_nonneg _)) hle_seq
      rw [ENNReal.tendsto_atTop_zero]
      intro γ hγ
      by_cases htop : γ = ⊤
      · subst htop; exact ⟨0, fun _ _ ↦ le_top⟩
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hev_k.and
        (hint_lim.eventually (Iio_mem_nhds (mul_pos (sq_pos_of_pos hη)
          (ENNReal.toReal_pos hγ.ne' htop)))))
      refine ⟨K, fun k hk_ge ↦ ?_⟩
      obtain ⟨hk, hsmall⟩ := hK k hk_ge
      let a := dyadicScale ν ε k
      let b := dyadicScale ν δ k
      have ha : 0 < a := dyadicScale_pos ν hε k
      have hb : 0 < b := dyadicScale_pos ν hδ k
      have hae1 := truncSmallJumpLevy_add hν hprm ha hk.1 hδε
      have hdiff_eq : ∀ᵐ ω ∂P,
          ‖(truncSmallJumpLevy N ν a ε t -
            (truncSmallJumpLevy N ν δ ε t + truncSmallJumpLevy N ν b δ t)) ω - (0 : Ω → Euc n) ω‖ =
          ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖ := by
        rcases le_total a b with hab | hba
        · have hae3 := truncSmallJumpLevy_add hν hprm ha hab hk.2
          filter_upwards [hae1, hae3] with ω h1 h3
          dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
          rw [sub_zero, h1 t, h3 t, min_eq_left hab, max_eq_right hab]
          have : truncSmallJumpLevy N ν a b t ω + truncSmallJumpLevy N ν b δ t ω +
              truncSmallJumpLevy N ν δ ε t ω -
              (truncSmallJumpLevy N ν δ ε t ω + truncSmallJumpLevy N ν b δ t ω) =
              truncSmallJumpLevy N ν a b t ω := by abel
          rw [this]
        · have hae3 := truncSmallJumpLevy_add hν hprm hb hba hk.1
          filter_upwards [hae1, hae3] with ω h1 h3
          dsimp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
          rw [sub_zero, h1 t, h3 t, min_eq_right hba, max_eq_left hba]
          have : truncSmallJumpLevy N ν a δ t ω + truncSmallJumpLevy N ν δ ε t ω -
              (truncSmallJumpLevy N ν δ ε t ω +
                (truncSmallJumpLevy N ν b a t ω + truncSmallJumpLevy N ν a δ t ω)) =
              -truncSmallJumpLevy N ν b a t ω := by abel
          rw [this, norm_neg]
      have hm_ab := truncSmallJumpLevy_moments hν hprm (lt_min ha hb) min_le_max t
      have hmeas_eq : P {ω | η ≤ ‖(truncSmallJumpLevy N ν a ε t -
          (truncSmallJumpLevy N ν δ ε t + truncSmallJumpLevy N ν b δ t)) ω - (0 : Ω → Euc n) ω‖} =
          P {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖} :=
        measure_congr (hdiff_eq.mono fun ω hω ↦ by dsimp only [mem_ofPred_eq]; rw [hω])
      rw [hmeas_eq]
      have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun ω ↦ sq_nonneg ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖)
        hm_ab.2.1 (η ^ 2)
      have hsub_sq : {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖} ⊆
          {ω | η ^ 2 ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖ ^ 2} :=
        fun ω hω ↦ pow_le_pow_left₀ hη.le hω 2
      have hreal_le : P.real {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖} ≤
          γ.toReal := by
        have hmono : P.real {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖} ≤
            P.real {ω | η ^ 2 ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖ ^ 2} :=
          ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub_sq)
        have hprod : η ^ 2 * P.real {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖} ≤
            η ^ 2 * γ.toReal := by
          calc η ^ 2 * P.real {ω | η ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖}
              ≤ η ^ 2 * P.real {ω | η ^ 2 ≤ ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖ ^ 2} :=
                mul_le_mul_of_nonneg_left hmono (sq_nonneg η)
            _ ≤ ∫ ω, ‖truncSmallJumpLevy N ν (min a b) (max a b) t ω‖ ^ 2 ∂P := hmarkov
            _ = (t : ℝ) * ∫ z in {z | min a b < ‖z‖ ∧ ‖z‖ ≤ max a b}, ‖z‖ ^ 2 ∂ν := hm_ab.2.2.2
            _ ≤ η ^ 2 * γ.toReal := hsmall.le
        exact le_of_mul_le_mul_left hprod (sq_pos_of_pos hη)
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← ENNReal.ofReal_toReal htop]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hlim_eps' := tendstoInMeasure_add_fun hlim_rhs hdiff_zero
    have heq_seq : (fun k : ℕ ↦ (truncSmallJumpLevy N ν δ ε t +
        truncSmallJumpLevy N ν (dyadicScale ν δ k) δ t) +
        (truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t -
          (truncSmallJumpLevy N ν δ ε t + truncSmallJumpLevy N ν (dyadicScale ν δ k) δ t))) =
        (fun k : ℕ ↦ truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t) := by
      ext k ω; simp
    rw [heq_seq, add_zero] at hlim_eps'
    exact tendstoInMeasure_ae_eq_fun hlim_eps hlim_eps'
  have hae_rat : ∀ᵐ ω ∂P, ∀ q : ℚ, 0 ≤ q →
      smallJumpLevy N ν ε (Real.toNNReal q) ω =
        truncSmallJumpLevy N ν δ ε (Real.toNNReal q) ω +
          smallJumpLevy N ν δ (Real.toNNReal q) ω := by
    rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ q
    · exact (hpoint (Real.toNNReal q)).mono fun ω hω _ ↦ hω
    · exact ae_of_all _ fun _ h ↦ absurd h hq
  filter_upwards [hae_rat] with ω hω t
  have hrc1 := (isCadlag_smallJumpLevy N ν ε ω).isRightContinuous t
  have hrc2 := ((isCadlag_truncSmallJumpLevy N ν δ ε ω).add
    (isCadlag_smallJumpLevy N ν δ ω)).isRightContinuous t
  have hfreq : ∃ᶠ s in 𝓝[>] t,
      smallJumpLevy N ν ε s ω = truncSmallJumpLevy N ν δ ε s ω + smallJumpLevy N ν δ s ω := by
    rw [Metric.nhdsWithin_basis_ball.frequently_iff]
    intro η hη
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hη)
    have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
    refine ⟨Real.toNNReal q, ⟨?_, ?_⟩, hω q (Rat.cast_nonneg.mp hq0)⟩
    · rw [Metric.mem_ball, NNReal.dist_eq, abs_of_pos (sub_pos.mpr _)]
      · have : ((Real.toNNReal q : ℝ≥0) : ℝ) < (t : ℝ) + η := by
          rw [Real.coe_toNNReal _ hq0]; exact hq2
        linarith
      · rw [Real.coe_toNNReal _ hq0]; exact hq1
    · rw [mem_Ioi, ← NNReal.coe_lt_coe, Real.coe_toNNReal _ hq0]; exact hq1
  exact tendsto_nhds_unique_of_frequently_eq hrc1 hrc2 hfreq

/-- Moments of the compensated small-jump Lévy process $L^\epsilon_t$: for `0 < ε`, $L^\epsilon_t$
is integrable and square-integrable with mean zero and
$\mathbb{E}\|L^\epsilon_t\|^2 = t \int_{0 < \|z\| \le \epsilon} \|z\|^2 \, d\nu(z)$. -/
theorem smallJumpLevy_moments [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume)) {ε : ℝ} (hε : 0 < ε) (t : ℝ≥0) :
    Integrable (smallJumpLevy N ν ε t) P ∧
      Integrable (fun ω ↦ ‖smallJumpLevy N ν ε t ω‖ ^ 2) P ∧
      ∫ ω, smallJumpLevy N ν ε t ω ∂P = 0 ∧
      ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P =
        (t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν := by
  have := hprm.isProbabilityMeasure
  let δ₁ := dyadicScale ν ε 0
  have hδ₁ : 0 < δ₁ := dyadicScale_pos ν hε 0
  have hδ₁ε : δ₁ ≤ ε := dyadicScale_le_eps ν hε 0
  have hae_split := smallJumpLevy_ae_eq_trunc_add hν hprm hδ₁ hδ₁ε
  have hm₁ := truncSmallJumpLevy_moments hν hprm hδ₁ hδ₁ε t
  let v (k : ℕ) (ω : Ω) : Euc n := truncSmallJumpLevy N ν (dyadicScale ν δ₁ k) δ₁ t ω
  have hvm (k : ℕ) : Measurable (v k) :=
    (measurable_truncSmallJumpLevy N ν (dyadicScale_pos ν hδ₁ k).le t).mono
      (smallJumpSigma_le hprm.measurable δ₁) le_rfl
  have hv_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ v k ω) atTop (𝓝 (smallJumpLevy N ν δ₁ t ω)) :=
    (ae_tendstoUniformlyOn_smallJumpLevy hν hprm hδ₁).mono fun ω hω ↦
      (hω ⌈(t : ℝ)⌉₊).tendsto_at (by exact_mod_cast Nat.le_ceil (t : ℝ))
  have hv_sq_int (k : ℕ) := truncSmallJumpLevy_moments hν hprm (dyadicScale_pos ν hδ₁ k)
    (dyadicScale_le_eps ν hδ₁ k) t
  have hfatou : ∫⁻ ω, ENNReal.ofReal (‖smallJumpLevy N ν δ₁ t ω‖ ^ 2) ∂P ≤
      ENNReal.ofReal ((t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ δ₁}, ‖z‖ ^ 2 ∂ν) := by
    have hliminf : (fun ω ↦ ENNReal.ofReal (‖smallJumpLevy N ν δ₁ t ω‖ ^ 2)) =ᵐ[P]
        fun ω ↦ liminf (fun k ↦ ENNReal.ofReal (‖v k ω‖ ^ 2)) atTop := by
      filter_upwards [hv_ae] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hω.norm).pow 2)).liminf_eq.symm
    rw [lintegral_congr_ae hliminf]
    refine (lintegral_liminf_le fun k ↦
      (ENNReal.measurable_ofReal.comp ((hvm k).norm.pow_const 2))).trans ?_
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
    simp only [Function.comp_apply]
    rw [← ofReal_integral_eq_lintegral_ofReal (hv_sq_int k).2.1 (ae_of_all _ fun _ ↦ sq_nonneg _),
      (hv_sq_int k).2.2.2]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ t.2)
    exact setIntegral_mono_set (integrable_norm_sq_Ioc_any hν hδ₁.le)
      (ae_of_all _ fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun z hz ↦ ⟨(dyadicScale_pos ν hδ₁ k).trans hz.1, hz.2⟩)
  have h_del_m : Measurable (smallJumpLevy N ν δ₁ t) :=
    measurable_smallJumpLevy hprm.measurable ν hδ₁ t
  have h_del_sq : Integrable (fun ω ↦ ‖smallJumpLevy N ν δ₁ t ω‖ ^ 2) P := by
    refine ⟨(h_del_m.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    have hen : ∀ ω, ‖‖smallJumpLevy N ν δ₁ t ω‖ ^ 2‖ₑ =
        ENNReal.ofReal (‖smallJumpLevy N ν δ₁ t ω‖ ^ 2) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    simp_rw [HasFiniteIntegral, hen]
    exact lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfatou)
  have h_eps_m : Measurable (smallJumpLevy N ν ε t) :=
    measurable_smallJumpLevy hprm.measurable ν hε t
  have h_eps_sq : Integrable (fun ω ↦ ‖smallJumpLevy N ν ε t ω‖ ^ 2) P := by
    refine Integrable.mono' ((hm₁.2.1.add h_del_sq).const_mul 2)
      (h_eps_m.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_split] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), hω t]
    have htri := norm_add_le (truncSmallJumpLevy N ν δ₁ ε t ω) (smallJumpLevy N ν δ₁ t ω)
    have hsq : (‖truncSmallJumpLevy N ν δ₁ ε t ω‖ + ‖smallJumpLevy N ν δ₁ t ω‖) ^ 2 ≤
        2 * (‖truncSmallJumpLevy N ν δ₁ ε t ω‖ ^ 2 + ‖smallJumpLevy N ν δ₁ t ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖truncSmallJumpLevy N ν δ₁ ε t ω‖ - ‖smallJumpLevy N ν δ₁ t ω‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have h_eps_int : Integrable (smallJumpLevy N ν ε t) P :=
    ((memLp_norm_iff h_eps_m.aestronglyMeasurable).mp
      ((memLp_two_iff_integrable_sq h_eps_m.norm.aestronglyMeasurable).mpr
        (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using h_eps_sq))).integrable
      one_le_two
  let u (k : ℕ) (ω : Ω) : Euc n := truncSmallJumpLevy N ν (dyadicScale ν ε k) ε t ω
  have hu_m (k : ℕ) : Measurable (u k) :=
    (measurable_truncSmallJumpLevy N ν (dyadicScale_pos ν hε k).le t).mono
      (smallJumpSigma_le hprm.measurable ε) le_rfl
  have hu_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ u k ω) atTop (𝓝 (smallJumpLevy N ν ε t ω)) :=
    (ae_tendstoUniformlyOn_smallJumpLevy hν hprm hε).mono fun ω hω ↦
      (hω ⌈(t : ℝ)⌉₊).tendsto_at (by exact_mod_cast Nat.le_ceil (t : ℝ))
  have hu_mom (k : ℕ) := truncSmallJumpLevy_moments hν hprm (dyadicScale_pos ν hε k)
    (dyadicScale_le_eps ν hε k) t
  have hint_sq_sub (k : ℕ) : Integrable (fun ω ↦ ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2) P := by
    refine Integrable.mono' (((hu_mom k).2.1.add h_eps_sq).const_mul 2)
      (((hu_m k).sub h_eps_m).norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have htri := norm_sub_le (u k ω) (smallJumpLevy N ν ε t ω)
    have hsq : (‖u k ω‖ + ‖smallJumpLevy N ν ε t ω‖) ^ 2 ≤
        2 * (‖u k ω‖ ^ 2 + ‖smallJumpLevy N ν ε t ω‖ ^ 2) := by
      nlinarith [sq_nonneg (‖u k ω‖ - ‖smallJumpLevy N ν ε t ω‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
  have hL2_tail : Tendsto (fun k : ℕ ↦ ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P)
      atTop (𝓝 0) := by
    have hbd_k : ∀ k : ℕ, ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P ≤
        (t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε k}, ‖z‖ ^ 2 ∂ν := by
      intro k
      have hk_ae : (fun ω ↦ ENNReal.ofReal (‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2)) =ᵐ[P]
          fun ω ↦ liminf (fun j ↦ ENNReal.ofReal (‖u k ω - u (k + j) ω‖ ^ 2)) atTop := by
        filter_upwards [hu_ae] with ω hω
        have hlim_j : Tendsto (fun j ↦ u (k + j) ω) atTop (𝓝 (smallJumpLevy N ν ε t ω)) := by
          have heq_f : (fun j ↦ u (k + j) ω) = (fun m ↦ u m ω) ∘ (fun j ↦ j + k) := by
            ext j; simp [Nat.add_comm]
          rw [heq_f]
          exact hω.comp (tendsto_add_atTop_nat k)
        exact ((ENNReal.continuous_ofReal.tendsto _).comp
          (((tendsto_const_nhds.sub hlim_j).norm).pow 2)).liminf_eq.symm
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg t.2
        (setIntegral_nonneg (measurableSet_lt measurable_const continuous_norm.measurable |>.inter
          (measurableSet_le continuous_norm.measurable measurable_const))
          fun _ _ ↦ sq_nonneg _))).mp ?_
      rw [ofReal_integral_eq_lintegral_ofReal (hint_sq_sub k) (ae_of_all _ fun _ ↦ sq_nonneg _),
        lintegral_congr_ae hk_ae]
      refine (lintegral_liminf_le fun j ↦
        ENNReal.measurable_ofReal.comp (((hu_m k).sub (hu_m (k + j))).norm.pow_const 2)).trans ?_
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun j ↦ ?_)
      simp only [Function.comp_apply, Pi.sub_apply]
      have hsub_ae := truncSmallJumpLevy_add hν hprm (dyadicScale_pos ν hε (k + j))
        (dyadicScale_antitone ν hε (Nat.le_add_right k j)) (dyadicScale_le_eps ν hε k)
      have hm_kj := truncSmallJumpLevy_moments hν hprm (dyadicScale_pos ν hε (k + j))
        (dyadicScale_antitone ν hε (Nat.le_add_right k j)) t
      have heq_j : (fun ω ↦ ‖u k ω - u (k + j) ω‖ ^ 2) =ᵐ[P]
          fun ω ↦ ‖truncSmallJumpLevy N ν (dyadicScale ν ε (k + j))
            (dyadicScale ν ε k) t ω‖ ^ 2 := by
        filter_upwards [hsub_ae] with ω hω
        dsimp only [u]; rw [hω t, sub_add_cancel_right, norm_neg]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hm_kj.2.1.congr (heq_j.mono fun _ h ↦ h.symm)) (ae_of_all _ fun _ ↦ sq_nonneg _),
        integral_congr_ae heq_j, hm_kj.2.2.2]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ t.2)
      exact setIntegral_mono_set (integrable_norm_sq_Ioc_any hν (dyadicScale_pos ν hε k).le)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Eventually.of_forall fun z hz ↦ ⟨(dyadicScale_pos ν hε (k + j)).trans hz.1, hz.2⟩)
    have hcomp := ((tendsto_integral_norm_sq_Ioc_zero hν hε).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (dyadicScale_tendsto_zero ν hε)
        (Eventually.of_forall fun k ↦ dyadicScale_pos ν hε k))).const_mul (t : ℝ)
    rw [mul_zero] at hcomp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hcomp
      (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _) hbd_k
  refine ⟨h_eps_int, h_eps_sq, ?_, ?_⟩
  · have hmean_lim : Tendsto (fun k : ℕ ↦ ∫ ω, u k ω ∂P) atTop
        (𝓝 (∫ ω, smallJumpLevy N ν ε t ω ∂P)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (Real.continuous_sqrt.tendsto 0 |>.comp hL2_tail |>.trans (by simp))
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hint_sub : Integrable (fun ω ↦ u k ω - smallJumpLevy N ν ε t ω) P :=
        (hu_mom k).1.sub h_eps_int
      have hv := variance_eq_sub
        ((memLp_two_iff_integrable_sq hint_sub.norm.aestronglyMeasurable).mpr
          (by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hint_sq_sub k))
      simp only [Pi.pow_apply] at hv
      have h0 := variance_nonneg (fun ω ↦ ‖u k ω - smallJumpLevy N ν ε t ω‖) P
      rw [← integral_sub (hu_mom k).1 h_eps_int]
      refine (norm_integral_le_integral_norm _).trans (Real.le_sqrt_of_sq_le ?_)
      linarith
    have h0_seq : (fun k : ℕ ↦ ∫ ω, u k ω ∂P) = fun _ ↦ 0 := funext fun k ↦ (hu_mom k).2.2.1
    rw [h0_seq] at hmean_lim
    exact tendsto_nhds_unique hmean_lim tendsto_const_nhds
  · have hsq_lim1 : Tendsto (fun k : ℕ ↦ ∫ ω, ‖u k ω‖ ^ 2 ∂P) atTop
        (𝓝 (∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P)) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      let M := (∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P) + 1
      have hM : 0 < M := by
        linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg ‖smallJumpLevy N ν ε t ω‖]
      let α := η / (4 * M)
      have hα : 0 < α := div_pos hη (by positivity)
      let Cα := 4 + 2 / α
      have hCα : 0 < Cα := by positivity
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hL2_tail (η / (2 * Cα)) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      have htail_k : ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P < η / (2 * Cα) := by
        have := hK k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at this
        exact this
      have h_young (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
          2 * x * y ≤ (1 / α) * x ^ 2 + α * y ^ 2 := by
        have hsq : 0 ≤ (x - α * y) ^ 2 := sq_nonneg _
        have hmul : α * (2 * x * y) ≤ x ^ 2 + α ^ 2 * y ^ 2 := by nlinarith
        calc 2 * x * y ≤ (x ^ 2 + α ^ 2 * y ^ 2) / α := (le_div_iff₀' hα).mpr hmul
          _ = (1 / α) * x ^ 2 + α * y ^ 2 := by field_simp
      have hup : ∫ ω, ‖u k ω‖ ^ 2 ∂P - ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P ≤
          Cα * ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P +
            (2 * α) * ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P := by
        rw [← integral_sub (hu_mom k).2.1 h_eps_sq, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hint_sq_sub k).const_mul Cα) (h_eps_sq.const_mul (2 * α))]
        refine integral_mono ((hu_mom k).2.1.sub h_eps_sq)
          (((hint_sq_sub k).const_mul Cα).add (h_eps_sq.const_mul (2 * α))) fun ω ↦ ?_
        dsimp only [Pi.sub_apply, Pi.add_apply, Cα]
        let a := ‖u k ω‖
        let b := ‖smallJumpLevy N ν ε t ω‖
        let c := ‖u k ω - smallJumpLevy N ν ε t ω‖
        change a ^ 2 - b ^ 2 ≤ (4 + 2 / α) * c ^ 2 + 2 * α * b ^ 2
        have ha_le : a ≤ c + b := by
          simpa [a, b, c, sub_add_cancel] using
            norm_add_le (u k ω - smallJumpLevy N ν ε t ω) (smallJumpLevy N ν ε t ω)
        have ha_sq : a ^ 2 ≤ (c + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha_le 2
        have hy := h_young c b (norm_nonneg _) (norm_nonneg _)
        have h1 : (c + b) ^ 2 = c ^ 2 + 2 * c * b + b ^ 2 := by ring
        have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
        have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
        generalize hC2 : c ^ 2 = C2, hB2 : b ^ 2 = B2, hA2 : a ^ 2 = A2 at *
        have h4 : (4 + 2 / α) * C2 = 4 * C2 + 2 * ((1 / α) * C2) := by ring
        have h5 : 2 * α * B2 = 2 * (α * B2) := by ring
        have haB : 0 ≤ α * B2 := mul_nonneg hα.le hb2
        have hcC : 0 ≤ (1 / α) * C2 := mul_nonneg (one_div_nonneg.mpr hα.le) hc2
        linarith
      have hdn : ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P - ∫ ω, ‖u k ω‖ ^ 2 ∂P ≤
          Cα * ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P +
            (2 * α) * ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P := by
        rw [← integral_sub h_eps_sq (hu_mom k).2.1, ← integral_const_mul, ← integral_const_mul,
          ← integral_add ((hint_sq_sub k).const_mul Cα) (h_eps_sq.const_mul (2 * α))]
        refine integral_mono (h_eps_sq.sub (hu_mom k).2.1)
          (((hint_sq_sub k).const_mul Cα).add (h_eps_sq.const_mul (2 * α))) fun ω ↦ ?_
        dsimp only [Pi.sub_apply, Pi.add_apply, Cα]
        let a := ‖u k ω‖
        let b := ‖smallJumpLevy N ν ε t ω‖
        let c := ‖u k ω - smallJumpLevy N ν ε t ω‖
        change b ^ 2 - a ^ 2 ≤ (4 + 2 / α) * c ^ 2 + 2 * α * b ^ 2
        have ha_le : a ≤ c + b := by
          simpa [a, b, c, sub_add_cancel] using
            norm_add_le (u k ω - smallJumpLevy N ν ε t ω) (smallJumpLevy N ν ε t ω)
        have hb_le : b ≤ c + a := by
          have h1 := norm_sub_norm_le (smallJumpLevy N ν ε t ω) (u k ω)
          rw [norm_sub_rev] at h1
          change b - a ≤ c at h1
          linarith
        have hb_sq : b ^ 2 ≤ (c + a) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hb_le 2
        have hy := h_young c b (norm_nonneg _) (norm_nonneg _)
        have h1 : (c + a) ^ 2 = c ^ 2 + 2 * c * a + a ^ 2 := by ring
        have hca : 2 * c * a ≤ 2 * c ^ 2 + 2 * c * b := by
          nlinarith [show 0 ≤ c from norm_nonneg _]
        have hc2 : 0 ≤ (1 / α) * c ^ 2 := mul_nonneg (one_div_nonneg.mpr hα.le) (sq_nonneg c)
        have hc_sq : 0 ≤ c ^ 2 := sq_nonneg c
        have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
        generalize hC2 : c ^ 2 = C2, hB2 : b ^ 2 = B2, hA2 : a ^ 2 = A2 at *
        have h4 : (4 + 2 / α) * C2 = 4 * C2 + 2 * ((1 / α) * C2) := by ring
        have h5 : 2 * α * B2 = 2 * (α * B2) := by ring
        have haB : 0 ≤ α * B2 := mul_nonneg hα.le hb2
        linarith
      have hterm1 : Cα * ∫ ω, ‖u k ω - smallJumpLevy N ν ε t ω‖ ^ 2 ∂P < η / 2 := by
        rw [div_mul_eq_div_div] at htail_k
        have := (lt_div_iff₀' hCα).mp htail_k
        linarith
      have hterm2 : (2 * α) * ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P < η / 2 := by
        have hltM : ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P < M := by simp [M]
        calc (2 * α) * ∫ ω, ‖smallJumpLevy N ν ε t ω‖ ^ 2 ∂P < (2 * α) * M :=
              mul_lt_mul_of_pos_left hltM (by positivity)
          _ = η / 2 := by dsimp only [α]; field_simp; norm_num
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have hsq_lim2 : Tendsto (fun k : ℕ ↦ ∫ ω, ‖u k ω‖ ^ 2 ∂P) atTop
        (𝓝 ((t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν)) := by
      have heq_k : (fun k : ℕ ↦ ∫ ω, ‖u k ω‖ ^ 2 ∂P) = fun k : ℕ ↦
          (t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε}, ‖z‖ ^ 2 ∂ν -
            (t : ℝ) * ∫ z in {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε k}, ‖z‖ ^ 2 ∂ν := by
        ext k; dsimp only [u]; rw [(hu_mom k).2.2.2, ← mul_sub]; congr 1
        have hS_eq : {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ ε} =
            {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε k} ∪
              {z : Euc n | dyadicScale ν ε k < ‖z‖ ∧ ‖z‖ ≤ ε} := by
          ext z; simp only [mem_union, mem_ofPred_eq]
          exact ⟨fun ⟨h1, h2⟩ ↦ (le_or_gt ‖z‖ (dyadicScale ν ε k)).imp (fun h ↦ ⟨h1, h⟩)
            (fun h ↦ ⟨h, h2⟩),
            fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (dyadicScale_le_eps ν hε k)⟩)
              fun ⟨h1, h2⟩ ↦ ⟨(dyadicScale_pos ν hε k).trans h1, h2⟩⟩
        have hdisj : Disjoint {z : Euc n | 0 < ‖z‖ ∧ ‖z‖ ≤ dyadicScale ν ε k}
            {z : Euc n | dyadicScale ν ε k < ‖z‖ ∧ ‖z‖ ≤ ε} :=
          disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1.2
        have hm2 : MeasurableSet {z : Euc n | dyadicScale ν ε k < ‖z‖ ∧ ‖z‖ ≤ ε} :=
          (measurableSet_lt measurable_const continuous_norm.measurable).inter
            (measurableSet_le continuous_norm.measurable measurable_const)
        rw [hS_eq, setIntegral_union hdisj hm2
          (integrable_norm_sq_Ioc_any hν (dyadicScale_pos ν hε k).le)
          ((integrable_norm_sq_Ioc_any hν hε.le).mono_set
            (Set.ofPred_subset_ofPred.mpr fun _ h ↦ ⟨(dyadicScale_pos ν hε k).trans h.1, h.2⟩))]
        ring
      rw [heq_k]
      have h0 := ((tendsto_integral_norm_sq_Ioc_zero hν hε).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (dyadicScale_tendsto_zero ν hε)
          (Eventually.of_forall fun k ↦ dyadicScale_pos ν hε k))).const_mul (t : ℝ)
      rw [mul_zero] at h0
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique hsq_lim1 hsq_lim2

end SmallJumpLevy

/-! ### Full pure-jump Lévy process $L(t)$ and jump-size decomposition -/

section LevyProcess

variable {Ω : Type*} {n : ℕ}

/-- Canonical càdlàg pure-jump Lévy process
$L(t) = \int_0^t \int_{0 < \|z\| \le 1} z \, \tilde{N}(dz, ds) +
\int_0^t \int_{\|z\| > 1} z \, N(dz, ds)$ (Section 2, display before `(2.1)`). -/
noncomputable def levyProcess (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n))
    (t : ℝ≥0) (ω : Ω) : Euc n :=
  smallJumpLevy N ν 1 t ω + finJumpSum N {z : Euc n | 1 < ‖z‖} t ω

/-- Every sample path $t \mapsto L(t, \omega)$ is càdlàg. -/
theorem isCadlag_levyProcess (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (ω : Ω) :
    IsCadlag fun t : ℝ≥0 ↦ levyProcess N ν t ω :=
  (isCadlag_smallJumpLevy N ν 1 ω).add (isCadlag_finJumpSum N {z : Euc n | 1 < ‖z‖} ω)

@[simp]
theorem levyProcess_zero (N : Ω → Measure (Euc n × ℝ≥0)) (ν : Measure (Euc n)) (ω : Ω) :
    levyProcess N ν 0 ω = 0 := by
  simp [levyProcess]

/-- For every $t \ge 0$, $L(t)$ is measurable when $N$ is measurable. -/
theorem measurable_levyProcess [MeasurableSpace Ω]
    {N : Ω → Measure (Euc n × ℝ≥0)} (hN : Measurable N) (ν : Measure (Euc n)) (t : ℝ≥0) :
    Measurable (levyProcess N ν t) :=
  (measurable_smallJumpLevy hN ν zero_lt_one t).add
    (measurable_finJumpSum hN (measurableSet_lt measurable_const continuous_norm.measurable) t)

/-- Under symmetry `(A0)` of `ν`, for any `0 < ε`, the Lévy process decomposes pathwise as
$L(t) = L^\epsilon(t) + \int_0^t \int_{\|z\| > \epsilon} z \, N(dz, ds)$ for all $t \ge 0$
almost surely (Section 2, display after `(2.4)`). -/
theorem levyProcess_ae_eq_split [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure (Euc n × ℝ≥0)} {ν : Measure (Euc n)} (hν : IsLevyMeasure ν)
    (hsym : IsSymmetricMeasure ν) (hprm : IsPoissonRandomMeasure P N (ν.prod nnvolume))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      levyProcess N ν t ω = smallJumpLevy N ν ε t ω + finJumpSum N {z : Euc n | ε < ‖z‖} t ω := by
  rcases le_total ε 1 with hε1 | h1ε
  · filter_upwards [smallJumpLevy_ae_eq_trunc_add hν hprm hε hε1,
      finJumpSum_ae_eq_add_trunc hν hsym hprm hε hε1] with ω h1 h2 t
    dsimp only [levyProcess]; rw [h1 t, h2 t]; abel
  · filter_upwards [smallJumpLevy_ae_eq_trunc_add hν hprm zero_lt_one h1ε,
      finJumpSum_ae_eq_add_trunc hν hsym hprm zero_lt_one h1ε] with ω h1 h2 t
    dsimp only [levyProcess]; rw [h1 t, h2 t]; abel

end LevyProcess

end Papers.arxiv_2509_01519
