module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Morales, "A measure-theoretic
   expansion exponent", arXiv:2504.16456, https://arxiv.org/abs/2504.16456. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.NonStrictKatok
public import PaperLib.MeasureTheory.Measure.UpperCapacity
public import Papers.arxiv_2504_16456.ExpansionExponent

/-!
# Entropy–Capacity Inequality for Measure-Theoretic Expansion Exponents

This module proves the entropy–capacity lower bound relating Kolmogorov–Sinai entropy, upper
capacity, and the measure-theoretic expansion exponent for continuous maps on compact metric spaces
with ergodic invariant Borel probability measures, together with its positivity corollary and the
strict-invariance characterization of ergodicity used in `arXiv:2504.16456`.

## Main declarations

- `Papers.arxiv_2504_16456.ergodic_iff_measurePreserving_and_strictInvariant`: equivalence
  between `Ergodic T μ` on a probability space and measure preservation together with the
  $\{0, 1\}$-measure property for strictly invariant measurable sets.
- `Papers.arxiv_2504_16456.theorem_C`: for a continuous map $T : X \to X$ of a compact metric
  space and an ergodic Borel probability measure $\mu$,
  $\overline{\mathrm{Cap}}(\mu) \cdot E_\mu(T) \le h_\mu(T)$ in `EReal`.
- `Papers.arxiv_2504_16456.corollary_3`: if $T : X \to X$ is continuous on a compact metric
  space and $\mu$ is an ergodic Borel probability measure with $0 < E_\mu(T)$ and
  $0 < \overline{\mathrm{Cap}}(\mu)$, then $0 < h_\mu(T)$.

## Source correspondence

- `main.tex` (`arXiv:2504.16456`):
  - Section 1 (lines 291–292): `ergodic_iff_measurePreserving_and_strictInvariant`.
  - Theorem C (`\label{ermantraut}`, lines 296–303) and Section 2 (lines 500–637): `theorem_C`.
  - Corollary 3 (lines 312–315): `corollary_3`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MeasureTheory
export PaperLib.MeasureTheory (upperCapacity)
end MeasureTheory

namespace Papers.arxiv_2504_16456

open Dynamics Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Ergodicity characterization -/

/-- A self-map $T : X \to X$ on a probability space $(X, \mu)$ is ergodic if and only if it is
measure-preserving and every measurable strictly $T$-invariant set has $\mu$-measure $0$ or $1$. -/
theorem ergodic_iff_measurePreserving_and_strictInvariant {X : Type*} [MeasurableSpace X]
    {T : X → X} {μ : Measure X} [IsProbabilityMeasure μ] :
    Ergodic T μ ↔
      MeasurePreserving T μ μ ∧ ∀ A : Set X, MeasurableSet A → T ⁻¹' A = A → μ A = 0 ∨ μ A = 1 := by
  refine ⟨fun h ↦ ⟨h.toMeasurePreserving, fun A hA hpre ↦
    h.toPreErgodic.prob_eq_zero_or_one hA.nullMeasurableSet (by rw [hpre])⟩,
    fun ⟨hmp, hinv⟩ ↦ Ergodic.of_preimage_eq hmp fun A hA hpre ↦ ?_⟩
  rcases hinv A hA hpre with h0 | h1
  · exact eventuallyEmptyOrUniv_iff'.mpr (Or.inl (ae_eq_empty.mpr h0))
  · exact eventuallyEmptyOrUniv_iff'.mpr
      (Or.inr (ae_eq_univ.mpr ((prob_compl_eq_zero_iff hA).mpr h1)))

/-! ### Entropy–capacity inequality and positivity corollary -/

private lemma ereal_mul_le_of_forall_lt {a b c : EReal} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → (s : EReal) < b → a * (s : EReal) ≤ c) : a * b ≤ c := by
  induction a with
  | bot => exact absurd ha (not_le_of_gt EReal.bot_lt_zero)
  | top =>
    have hex : ∃ s : ℝ, 0 < s ∧ (s : EReal) < b := by
      induction b with
      | bot => exact absurd hb (not_lt_of_ge bot_le)
      | top => exact ⟨1, one_pos, EReal.coe_lt_top 1⟩
      | coe t =>
        have ht : 0 < t := EReal.coe_pos.mp hb
        exact ⟨t / 2, half_pos ht, EReal.coe_lt_coe_iff.mpr (half_lt_self ht)⟩
    obtain ⟨s, hs0, hsb⟩ := hex
    have htop : (⊤ : EReal) ≤ c := by
      calc
        (⊤ : EReal) = ⊤ * (s : EReal) := (EReal.top_mul_of_pos (EReal.coe_pos.mpr hs0)).symm
        _ ≤ c := h s hs0 hsb
    exact le_top.trans htop
  | coe r =>
    have hr0 : 0 ≤ r := EReal.coe_nonneg.mp ha
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simpa only [EReal.coe_zero, zero_mul] using hc
    · induction b with
      | bot => exact absurd hb (not_lt_of_ge bot_le)
      | top =>
        have hc_top : c = ⊤ := (EReal.eq_top_iff_forall_lt c).mpr fun y ↦ by
          let s : ℝ := max 1 ((y + 1) / r)
          have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
          have hys : y < r * s := by
            have hle : (y + 1) / r ≤ s := le_max_right _ _
            linarith [(div_le_iff₀ hr_pos).mp hle]
          calc
            (y : EReal) < ((r * s : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr hys
            _ = (r : EReal) * (s : EReal) := (EReal.coe_mul r s).symm
            _ ≤ c := h s hs0 (EReal.coe_lt_top s)
        rw [hc_top]
        exact le_top
      | coe t =>
        have ht0 : 0 < t := EReal.coe_pos.mp hb
        refine le_of_not_gt fun hlt ↦ ?_
        induction c with
        | bot => exact absurd hc (not_le_of_gt EReal.bot_lt_zero)
        | top => exact not_lt_of_ge le_top hlt
        | coe u =>
          have hu0 : 0 ≤ u := EReal.coe_nonneg.mp hc
          have hurt : u < r * t := by
            rw [← EReal.coe_mul] at hlt
            exact EReal.coe_lt_coe_iff.mp hlt
          have huv_lt : u / r < t := (div_lt_iff₀' hr_pos).mpr hurt
          let s : ℝ := (u / r + t) / 2
          have hs0 : 0 < s := by
            have hdiv0 : 0 ≤ u / r := div_nonneg hu0 hr_pos.le
            dsimp only [s]
            linarith
          have hst : s < t := by
            dsimp only [s]
            linarith
          have hus : u < r * s := by
            have hlt_s : u / r < s := by
              dsimp only [s]
              linarith
            exact (div_lt_iff₀' hr_pos).mp hlt_s
          have hle := h s hs0 (EReal.coe_lt_coe_iff.mpr hst)
          rw [← EReal.coe_mul, EReal.coe_le_coe_iff] at hle
          exact not_le_of_gt hus hle

private lemma bowenBall_diff_iUnion_subset_ball {X : Type*} [PseudoMetricSpace X]
    {T : X → X} {k : ℝ} (hk : 1 < k) {C : X → Set X}
    (hC : ∀ z y : X, y ∈ C z → k * dist z y ≤ dist (T z) (T y))
    {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (x : X) :
    bowenBall T n x γ \
      (⋃ i ∈ Finset.range n, (T^[i]) ⁻¹' (Metric.ball (T^[i] x) γ \ C (T^[i] x))) ⊆
      Metric.ball x (k ^ (-((n : ℝ) - 1)) * γ) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  intro y ⟨hy_bowen, hy_not⟩
  have hy_iter : ∀ i < n, dist (T^[i] y) (T^[i] x) < γ :=
    mem_bowenBall_iff.mp hy_bowen
  have hmemC : ∀ i < n, T^[i] y ∈ C (T^[i] x) := by
    intro i hi
    by_contra hnotC
    apply hy_not
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    exact ⟨Metric.mem_ball.mpr (hy_iter i hi), hnotC⟩
  have hgrow : ∀ m : ℕ, m < n → k ^ m * dist x y ≤ dist (T^[m] x) (T^[m] y) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hm_lt : m < n := Nat.lt_of_succ_lt hm
      have hstep : k * dist (T^[m] x) (T^[m] y) ≤ dist (T^[m + 1] x) (T^[m + 1] y) := by
        simpa only [Function.iterate_succ_apply'] using hC (T^[m] x) (T^[m] y) (hmemC m hm_lt)
      calc
        k ^ (m + 1) * dist x y = k * (k ^ m * dist x y) := by ring
        _ ≤ k * dist (T^[m] x) (T^[m] y) := mul_le_mul_of_nonneg_left (ih hm_lt) hk_pos.le
        _ ≤ dist (T^[m + 1] x) (T^[m + 1] y) := hstep
  have hlast : k ^ (n - 1) * dist y x < γ := by
    rw [dist_comm]
    calc
      k ^ (n - 1) * dist x y ≤ dist (T^[n - 1] x) (T^[n - 1] y) :=
        hgrow (n - 1) (Nat.sub_lt hn one_pos)
      _ = dist (T^[n - 1] y) (T^[n - 1] x) := dist_comm _ _
      _ < γ := hy_iter (n - 1) (Nat.sub_lt hn one_pos)
  have hdist_lt : dist y x < (k ^ (n - 1))⁻¹ * γ :=
    (lt_inv_mul_iff₀ (pow_pos hk_pos (n - 1))).mpr hlast
  refine Metric.mem_ball.mpr ?_
  simpa only [← Real.rpow_natCast k (n - 1), Nat.cast_sub hn, Nat.cast_one,
    ← Real.rpow_neg hk_pos.le] using hdist_lt

private lemma measureBallCovCard_inv_pow_le_katokNonStrictBallMincard
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hmp : MeasurePreserving T μ μ)
    {k ε γ : ℝ} (hk : 1 < k) (hγε : γ ≤ ε)
    (hexp : ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0)
    {n : ℕ} (hn : 1 ≤ n) (δ : ℝ≥0∞) :
    PaperLib.MeasureTheory.measureBallCovCard μ (k ^ (-((n : ℝ) - 1)) * γ) δ ≤
      MeasureTheory.katokNonStrictBallMincard μ T n γ δ := by
  let C : X → Set X := fun z ↦ {y ∈ Metric.ball z ε | k * dist z y ≤ dist (T z) (T y)}
  have hC_null : ∀ z : X, μ (Metric.ball z γ \ C z) = 0 := by
    intro z
    refine measure_mono_null (fun y ⟨hyγ, hyC⟩ ↦ ?_) (hexp z)
    have hyε : y ∈ Metric.ball z ε := Metric.ball_subset_ball hγε hyγ
    exact ⟨hyε, lt_of_not_ge fun hle ↦ hyC ⟨hyε, hle⟩⟩
  rw [MeasureTheory.katokNonStrictBallMincard_def]
  refine le_iInf₂ fun S hS ↦ PaperLib.MeasureTheory.measureBallCovCard_le_card ?_
  let N : Set X := ⋃ x ∈ S, ⋃ i ∈ Finset.range n,
    (T^[i]) ⁻¹' (Metric.ball (T^[i] x) γ \ C (T^[i] x))
  have hN : μ N = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ N ≤ ∑ x ∈ S, μ (⋃ i ∈ Finset.range n,
          (T^[i]) ⁻¹' (Metric.ball (T^[i] x) γ \ C (T^[i] x))) :=
        measure_biUnion_finset_le _ _
      _ ≤ ∑ x ∈ S, ∑ i ∈ Finset.range n,
          μ ((T^[i]) ⁻¹' (Metric.ball (T^[i] x) γ \ C (T^[i] x))) :=
        Finset.sum_le_sum fun x _ ↦ measure_biUnion_finset_le _ _
      _ = 0 := by
        simp only [Finset.sum_eq_zero_iff]
        intro x _ i _
        exact (hmp.iterate i).preimage_null (hC_null (T^[i] x))
  have hsub : (⋃ x ∈ S, bowenBall T n x γ) \ N ⊆
      ⋃ x ∈ S, Metric.ball x (k ^ (-((n : ℝ) - 1)) * γ) := by
    intro y ⟨hy_cov, hy_notN⟩
    obtain ⟨x, hxS, hyx⟩ := Set.mem_iUnion₂.mp hy_cov
    refine Set.mem_iUnion₂.mpr ⟨x, hxS, bowenBall_diff_iUnion_subset_ball hk (C := C)
      (fun _ _ hyC ↦ hyC.2) hn x ⟨hyx, fun hyNx ↦ hy_notN ?_⟩⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxS, hyNx⟩
  calc
    1 - δ ≤ μ (⋃ x ∈ S, bowenBall T n x γ) := hS
    _ = μ ((⋃ x ∈ S, bowenBall T n x γ) \ N) := (measure_sdiff_null hN).symm
    _ ≤ μ (⋃ x ∈ S, Metric.ball x (k ^ (-((n : ℝ) - 1)) * γ)) := measure_mono hsub

private lemma tendsto_inv_pow_sub_one_mul_zero {k : ℝ} (hk : 1 < k) (γ : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ k ^ (-((n : ℝ) - 1)) * γ) Filter.atTop (𝓝 0) := by
  have hk_pos : 0 < k := zero_lt_one.trans hk
  have hpow : Filter.Tendsto (fun n : ℕ ↦ k ^ (-(n : ℝ))) Filter.atTop (𝓝 0) := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (inv_nonneg.mpr hk_pos.le) (inv_lt_one_of_one_lt₀ hk)
    refine ht.congr fun n ↦ ?_
    rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg hk_pos.le]
  have hmul : Filter.Tendsto (fun n : ℕ ↦ k ^ (-(n : ℝ)) * (k * γ)) Filter.atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow.mul_const (k * γ)
  refine hmul.congr fun n ↦ ?_
  rw [show -((n : ℝ) - 1) = -(n : ℝ) + 1 by ring, Real.rpow_add hk_pos, Real.rpow_one, mul_assoc]

private lemma scaleUpperCapacity_mul_log_le_katokNonStrictUpperScaleEntropy
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {T : X → X} {μ : Measure X} (hmp : MeasurePreserving T μ μ)
    {k ε γ : ℝ} (hk : 1 < k) (hγ : 0 < γ) (hγε : γ ≤ ε)
    (hexp : ∀ x : X, μ {y ∈ Metric.ball x ε | dist (T x) (T y) < k * dist x y} = 0)
    (δ : ℝ≥0∞) :
    PaperLib.MeasureTheory.scaleUpperCapacity μ δ * ENNReal.ofReal (Real.log k) ≤
      MeasureTheory.katokNonStrictUpperScaleEntropy μ T γ δ := by
  let H : ℝ≥0∞ := MeasureTheory.katokNonStrictUpperScaleEntropy μ T γ δ
  change PaperLib.MeasureTheory.scaleUpperCapacity μ δ * ENNReal.ofReal (Real.log k) ≤ H
  by_cases hH : H = ⊤
  · rw [hH]
    exact le_top
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  by_cases hb_top : b = ⊤
  · rw [hb_top]
    exact le_top
  let r : ℝ := b.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos (lt_of_le_of_lt zero_le hb).ne' hb_top
  have hbr : ENNReal.ofReal r = b := ENNReal.ofReal_toReal hb_top
  let u : ℕ → ℝ≥0∞ := fun n ↦ (MeasureTheory.katokNonStrictBallMincard μ T n γ δ : ℝ≥0∞)
  have hexp_lt : ExpGrowth.expGrowthSup u < (r : EReal) := by
    refine lt_of_not_ge fun hge ↦ ?_
    have hle : ENNReal.ofReal r ≤ H := by
      simpa only [EReal.real_coe_toENNReal, H,
        MeasureTheory.katokNonStrictUpperScaleEntropy_def] using
        EReal.toENNReal_le_toENNReal hge
    exact not_lt_of_ge hle (hbr ▸ hb)
  have hev_u : ∀ᶠ n : ℕ in Filter.atTop, u n ≤ EReal.exp ((r : EReal) * (n : EReal)) :=
    ExpGrowth.eventually_le_exp hexp_lt
  let β : ℕ → ℝ := fun n ↦ k ^ (-((n : ℝ) - 1)) * γ
  have hβ_pos : ∀ n : ℕ, 0 < β n :=
    fun n ↦ mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans hk) _) hγ
  have hev_lt_one : ∀ᶠ n : ℕ in Filter.atTop, β n < 1 :=
    (tendsto_inv_pow_sub_one_mul_zero hk γ).eventually (Iio_mem_nhds zero_lt_one)
  have hbound :
      (fun n : ℕ ↦
        (ENNReal.log (PaperLib.MeasureTheory.measureBallCovCard μ (β n) δ : ℝ≥0∞)).toENNReal /
          ENNReal.ofReal (-Real.log (β n)))
        ≤ᶠ[Filter.atTop]
      (fun n : ℕ ↦ ENNReal.ofReal ((r * (n : ℝ)) / (-Real.log (β n)))) := by
    filter_upwards [eventually_ge_atTop 1, hev_u, hev_lt_one] with n hn hle_u hlt1
    have hnlog_pos : 0 < -Real.log (β n) := neg_pos.mpr (Real.log_neg (hβ_pos n) hlt1)
    have hcard1 : (PaperLib.MeasureTheory.measureBallCovCard μ (β n) δ : ℝ≥0∞) ≤ u n :=
      ENat.toENNReal_mono (measureBallCovCard_inv_pow_le_katokNonStrictBallMincard
        hmp hk hγε hexp hn δ)
    have hcard2 : u n ≤ ENNReal.ofReal (Real.exp (r * (n : ℝ))) := by
      simpa only [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] using hle_u
    have hlog : ENNReal.log (PaperLib.MeasureTheory.measureBallCovCard μ (β n) δ : ℝ≥0∞) ≤
        ((r * (n : ℝ) : ℝ) : EReal) := by
      refine (ENNReal.log_le_log (hcard1.trans hcard2)).trans_eq ?_
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    have hlog_enn :
        (ENNReal.log (PaperLib.MeasureTheory.measureBallCovCard μ (β n) δ : ℝ≥0∞)).toENNReal ≤
          ENNReal.ofReal (r * (n : ℝ)) := by
      simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hlog
    exact (ENNReal.div_le_div_right hlog_enn _).trans_eq
      (ENNReal.ofReal_div_of_pos hnlog_pos).symm
  have hdiv_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (-Real.log (β n)) / (n : ℝ)) Filter.atTop (𝓝 (Real.log k)) := by
    have hsub_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ Real.log k - (Real.log k + Real.log γ) / (n : ℝ))
          Filter.atTop (𝓝 (Real.log k)) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine hsub_tendsto.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk_pos : 0 < k := zero_lt_one.trans hk
    dsimp only [β]
    rw [Real.log_mul (Real.rpow_pos_of_pos hk_pos _).ne' hγ.ne', Real.log_rpow hk_pos]
    field_simp
    ring
  have hr_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((r * (n : ℝ)) / (-Real.log (β n))))
        Filter.atTop (𝓝 (ENNReal.ofReal (r / Real.log k))) := by
    have hreal :
        Filter.Tendsto (fun n : ℕ ↦ r / ((-Real.log (β n)) / (n : ℝ))) Filter.atTop
          (𝓝 (r / Real.log k)) :=
      tendsto_const_nhds.div hdiv_tendsto (Real.log_pos hk).ne'
    have hreal' :
        Filter.Tendsto (fun n : ℕ ↦ (r * (n : ℝ)) / (-Real.log (β n))) Filter.atTop
          (𝓝 (r / Real.log k)) :=
      hreal.congr fun n ↦ div_div_eq_mul_div r (-Real.log (β n)) (n : ℝ)
    exact (ENNReal.continuous_ofReal.tendsto _).comp hreal'
  have hcap_le :
      PaperLib.MeasureTheory.scaleUpperCapacity μ δ ≤ ENNReal.ofReal (r / Real.log k) := by
    have hdisc := PaperLib.MeasureTheory.limsup_log_div_negLog_comp_inv_pow_sub_one_eq
      (fun _ _ _ hab ↦ ENat.toENNReal_mono
        (PaperLib.MeasureTheory.measureBallCovCard_anti_radius μ hab δ))
      hk hγ
    rw [PaperLib.MeasureTheory.scaleUpperCapacity_def, ← hdisc]
    exact (Filter.limsup_le_limsup hbound).trans_eq hr_tendsto.limsup_eq
  calc
    PaperLib.MeasureTheory.scaleUpperCapacity μ δ * ENNReal.ofReal (Real.log k)
      ≤ ENNReal.ofReal (r / Real.log k) * ENNReal.ofReal (Real.log k) :=
        mul_le_mul_of_nonneg_right hcap_le zero_le
    _ = ENNReal.ofReal ((r / Real.log k) * Real.log k) :=
        (ENNReal.ofReal_mul (div_nonneg hr_pos.le (Real.log_pos hk).le)).symm
    _ = b := by rw [div_mul_cancel₀ _ (Real.log_pos hk).ne', hbr]

/-- For any continuous self-map $T : X \to X$ on a compact metric space and any ergodic invariant
Borel probability measure $\mu$, the product of the upper capacity of $\mu$ and the
measure-theoretic expansion exponent of $T$ is bounded above by the Kolmogorov–Sinai entropy of
$(T, \mu)$. -/
theorem theorem_C {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) :
    ((MeasureTheory.upperCapacity μ : ℝ≥0∞) : EReal) * expansionExponentMeasure T μ ≤
      (MeasureTheory.kolmogorovSinaiEntropy T μ : EReal) := by
  rcases le_or_gt (expansionExponentMeasure T μ) 0 with hE | hE_pos
  · exact (mul_nonpos_of_nonneg_of_nonpos (EReal.coe_ennreal_nonneg _) hE).trans
      (EReal.coe_ennreal_nonneg _)
  · refine ereal_mul_le_of_forall_lt (EReal.coe_ennreal_nonneg _) hE_pos
      (EReal.coe_ennreal_nonneg _) fun s hs0 hs_lt ↦ ?_
    obtain ⟨k, hk, hsk, ε, hε, hexp⟩ :=
      exists_one_lt_of_coe_lt_expansionExponentMeasure hs0.le hs_lt
    have hmp : MeasurePreserving T μ μ := ⟨hT.measurable, hErg.toMeasurePreserving.map_eq⟩
    have hscale : ∀ δ : ℝ≥0∞, 0 < δ → δ < 1 →
        PaperLib.MeasureTheory.scaleUpperCapacity μ δ * ENNReal.ofReal (Real.log k) ≤
          MeasureTheory.kolmogorovSinaiEntropy T μ := by
      intro δ hδ0 hδ1
      have hev : (fun _ : ℝ ↦
          PaperLib.MeasureTheory.scaleUpperCapacity μ δ * ENNReal.ofReal (Real.log k))
            ≤ᶠ[𝓝[>] 0]
          (fun γ : ℝ ↦ MeasureTheory.katokNonStrictUpperScaleEntropy μ T γ δ) := by
        filter_upwards [Ioo_mem_nhdsGT hε] with γ hγ
        exact scaleUpperCapacity_mul_log_le_katokNonStrictUpperScaleEntropy hmp hk hγ.1 hγ.2.le
          hexp δ
      exact ge_of_tendsto
        (MeasureTheory.tendsto_katokNonStrictUpperScaleEntropy_eq_kolmogorovSinaiEntropy
          hErg hδ0 hδ1)
        hev
    have hcap_log :
        MeasureTheory.upperCapacity μ * ENNReal.ofReal (Real.log k) ≤
          MeasureTheory.kolmogorovSinaiEntropy T μ := by
      rw [PaperLib.MeasureTheory.upperCapacity_eq_iSup_Ioo]
      simp_rw [ENNReal.iSup_mul]
      exact iSup₂_le fun δ ⟨hδ0, hδ1⟩ ↦ hscale δ hδ0 hδ1
    have hcap_s :
        MeasureTheory.upperCapacity μ * ENNReal.ofReal s ≤
          MeasureTheory.kolmogorovSinaiEntropy T μ :=
      (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hsk.le) zero_le).trans hcap_log
    have hs_coe : (s : EReal) = (ENNReal.ofReal s : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hs0.le]
    rw [hs_coe, ← EReal.coe_ennreal_mul, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact hcap_s

/-- For any continuous self-map $T : X \to X$ on a compact metric space, any ergodic invariant
Borel probability measure $\mu$ having both positive expansion exponent and positive upper capacity
has positive Kolmogorov–Sinai entropy. -/
theorem corollary_3 {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {T : X → X} (hT : Continuous T) {μ : Measure X} [IsProbabilityMeasure μ]
    (hErg : Ergodic T μ) (hexp : 0 < expansionExponentMeasure T μ)
    (hcap : 0 < MeasureTheory.upperCapacity μ) :
    0 < MeasureTheory.kolmogorovSinaiEntropy T μ := by
  have hpos : (0 : EReal) <
      ((MeasureTheory.upperCapacity μ : ℝ≥0∞) : EReal) * expansionExponentMeasure T μ :=
    EReal.mul_pos (EReal.coe_ennreal_pos.mpr hcap) hexp
  exact EReal.coe_ennreal_pos.mp (hpos.trans_le (theorem_C hT hErg))

end Papers.arxiv_2504_16456
