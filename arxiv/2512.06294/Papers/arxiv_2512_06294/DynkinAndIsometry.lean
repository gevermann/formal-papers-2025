module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin Badolle, Arthur Theuer, Zhou Fang,
   Ankit Gupta, Mustafa Khammash, "Interpretable Neural Approximation of Stochastic Reaction
   Dynamics with Guaranteed Reliability", arXiv:2512.06294 (v1),
   https://arxiv.org/abs/2512.06294. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_06294.DynkinAndCME

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stochastic Integral Isometry, Variance, and Covariance

Joint `AEStronglyMeasurable` criteria for time-integrated state functionals, `L²` regularity, and
the Brémaud–Watanabe covariance, variance, and `L²` isometry identities for compensated stochastic
reaction integrals under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_06294.aesm_intervalIntegral_state`: joint `AEStronglyMeasurable` property
  of continuous state-time integrals `(s, ω) ↦ ∫_a^s ψ(X(u, ω), u) du`.
* `Papers.arxiv_2512_06294.IsReactionProcess.memLp_compensatedIntegral_sum`: `L²` regularity of
  finite sums of compensated stochastic jump integrals.
* `Papers.arxiv_2512_06294.IsReactionProcess.integral_compensated_sum_mul_eq`,
  `IsReactionProcess.integral_compensated_sum_sq_eq`: Brémaud–Watanabe covariance and `L²`
  isometry of compensated jump integrals (`eq:var_z`, `eq:covar_x_z`, `eq:variance_cv`).
* `Papers.arxiv_2512_06294.IsReactionProcess.variance_compensatedIntegral_sum`,
  `IsReactionProcess.covariance_compensatedIntegral_sum`: variance and covariance formulas for
  compensated jump integrals.

## Source correspondence

* `main_out.tex` (`arXiv:2512.06294v1`):
  Equations (`eq:var_z`), (`eq:covar_x_z`), and (`eq:variance_cv`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_06294

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

section StochasticIntegralIsometry

/-- Joint `AEStronglyMeasurable` property of `s ↦ ∫ u in a..s, ψ (X u ω) u` (truncated to
`a ≤ s ≤ b`) on `(Ioc 0 b) × Ω` when `∀ y, ContinuousOn (ψ y) (Set.Icc a b)`. -/
theorem aesm_intervalIntegral_state {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {T : ℝ} {q : Fin M → (Fin N → ℕ) → ℝ → ℝ}
    {P : (Fin N → ℕ) → Measure Ω} {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsInhomogeneousReactionProcess net T q P X R)
    (_x : Fin N → ℕ) {a b : ℝ} (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ T)
    (ψ : (Fin N → ℕ) → ℝ → ℝ) (hψ_cont : ∀ y, ContinuousOn (ψ y) (Set.Icc a b)) :
    AEStronglyMeasurable
      (fun p : ℝ × Ω ↦ if a ≤ p.1 ∧ p.1 ≤ b then ∫ u in a..p.1, ψ (X u p.2) u else 0)
      ((volume.restrict (Set.Ioc 0 b)).prod (P _x)) := by
  let ψ' (y : Fin N → ℕ) : ℝ → ℝ := (Set.Icc a b).piecewise (ψ y) (fun _ ↦ 0)
  let F_raw (q_pt : ℝ × (ℝ × Ω)) : ℝ :=
    if q_pt.1 ≤ q_pt.2.1 then ψ' (X q_pt.1 q_pt.2.2) q_pt.1 else 0
  have hF_meas : Measurable F_raw := Measurable.ite
    (measurableSet_le measurable_fst (measurable_fst.comp measurable_snd))
    ((measurable_uncurry_discrete ψ' fun y ↦ ContinuousOn.measurable_piecewise (hψ_cont y)
      continuousOn_const measurableSet_Icc).comp
      ((hproc.measurable_state.comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).prodMk measurable_fst))
    measurable_const
  let μ_u : Measure ℝ := volume.restrict (Set.Ioc a b)
  have h_sm_ite : StronglyMeasurable
      (fun p : ℝ × Ω ↦ if a ≤ p.1 ∧ p.1 ≤ b then ∫ u, F_raw (u, p) ∂μ_u else 0) :=
    StronglyMeasurable.ite ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le measurable_fst measurable_const))
      hF_meas.stronglyMeasurable.integral_prod_left' stronglyMeasurable_const
  refine h_sm_ite.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  by_cases hp : a ≤ p.1 ∧ p.1 ≤ b
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
      intervalIntegral.integral_of_le hp.1]
    have h_ae : (fun u ↦ F_raw (u, p)) =ᵐ[μ_u]
        (Set.Ioc a p.1).indicator (fun u ↦ ψ' (X u p.2) u) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      dsimp only [F_raw]
      by_cases hup : u ≤ p.1
      · have hu' : u ∈ Set.Ioc a p.1 := ⟨hu.1, hup⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hup).elim, Set.indicator_of_mem hu']
      · have hu' : u ∉ Set.Ioc a p.1 := fun h ↦ hup h.2
        rw [ite_eq_right_iff.mpr fun h ↦ (hup h).elim, Set.indicator_of_notMem hu']
    have h_ind : (∫ u in Set.Ioc a p.1, ψ (X u p.2) u) =
        ∫ u, (Set.Ioc a p.1).indicator (fun u ↦ ψ' (X u p.2) u) u ∂μ_u := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_self_of_subset_left (Set.Ioc_subset_Ioc le_rfl hp.2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hu' : u ∈ Set.Icc a b := ⟨hu.1.le, hu.2.trans hp.2⟩
      dsimp only [ψ']; rw [Set.piecewise_eq_of_mem _ _ _ hu']
    rw [integral_congr_ae h_ae, ← h_ind]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim]

private lemma memLp_compensatedIntegral_single {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) (k : Fin M) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (Φ : (Fin N → ℕ) → ℝ → ℝ) (hΦ_meas : ∀ y, Measurable (Φ y))
    (hΦ_bdd : ∃ B : ℝ, ∀ y, ∀ s ∈ Set.Icc a b, |Φ y s| ≤ B) :
    MemLp (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) 2 (P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hΦ_bdd
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB x a ⟨le_rfl, hab⟩)
  let Φ' (y : Fin N → ℕ) (s : ℝ) : ℝ := if s ∈ Set.Icc a b then Φ y s else 0
  have hΦ'_meas : ∀ y, Measurable (Φ' y) := fun y ↦
    Measurable.ite measurableSet_Icc (hΦ_meas y) measurable_const
  have hΦ'_bdd : ∀ y s, |Φ' y s| ≤ B := fun y s ↦ by
    by_cases hs : s ∈ Set.Icc a b
    · simp only [Φ', ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hB y s hs
    · simp only [Φ', ite_eq_right_iff.mpr fun h ↦ (hs h).elim, abs_zero]; exact hB0
  have hproc_b := hproc.toInhomogeneous (ha.trans hab)
  have hc_aesm := aesm_countingIntegral_state hproc_b x k ha hab le_rfl Φ' hΦ'_meas
  have hi_aesm := aesm_intervalIntegral_propensity_rtc hproc x k ha hab Φ' hΦ'_meas
  have hcomp_aesm : AEStronglyMeasurable (fun ω ↦ compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) := by
    refine (hc_aesm.sub hi_aesm).congr ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [← compensatedIntegral_apply, compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab]
  have hmaj : MemLp (fun ω ↦ B * ((R k b ω : ℝ) + (R k a ω : ℝ)) +
      B * ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) 2 (P x) :=
    (((hproc.memLp_count x k b (ha.trans hab)).add
      (hproc.memLp_count x k a ha)).const_mul B).add
      ((hproc.memLp_integratedPropensity x k b (ha.trans hab)).const_mul B)
  refine hmaj.mono' hcomp_aesm ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
  rw [Real.norm_eq_abs, compensatedIntegral_apply]
  have hc_le := countingIntegral_abs_le_const_mul (htraj.count_mono k)
    (htraj.count_right_continuous k) hab hB0
    (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) fun s hs ↦ hB _ s ⟨hs.1.le, hs.2⟩
  have h1_ii : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) *
      Φ (rtcPreJumpState net x (R · · ω) s) s) volume a b := by
    have hbase : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) * Φ' (X s ω) s)
        volume a b := by
      refine (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y s ↦ net.propensity k y * Φ' y s) fun y ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
        ((hΦ'_meas y).const_mul (net.propensity k y) |>.aestronglyMeasurable)
        (|net.propensity k y| * B) (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (hΦ'_bdd y s) (abs_nonneg _))
    refine hbase.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
      ((htraj.toOn b).rtcPreJumpState_ae_eq ha le_rfl)] with s hs hsI
    rw [Set.uIoc_of_le hab] at hsI; rw [hs hsI]
    dsimp only [Φ']; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hsI.1.le, hsI.2⟩).elim]
  have hi_le := intervalIntegral_propensity_mul_abs_le htraj k ha hab hB0
    (fun s ↦ Φ (rtcPreJumpState net x (R · · ω) s) s) h1_ii fun s hs ↦ hB _ s ⟨hs.1.le, hs.2⟩
  exact (abs_sub _ _).trans (add_le_add hc_le hi_le)

/-- `L²` regularity of finite sums of compensated counting integrals for bounded time-continuous
integrands `H_k(X(s⁻), s)`. -/
theorem IsReactionProcess.memLp_compensatedIntegral_sum {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B) :
    MemLp (fun ω ↦ ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) 2 (P x) := by
  obtain ⟨B, hB⟩ := hH_bdd
  refine MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦ ?_
  have hmeas : ∀ y, Measurable (fun s ↦ if s ∈ Set.Icc a b then H k y s else 0) := fun y ↦
    ContinuousOn.measurable_piecewise (hH_cont k y) continuousOn_const measurableSet_Icc
  have hcongr : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ if s ∈ Set.Icc a b then H k (rtcPreJumpState net x (R · · ω) s) s else 0) a b)
      =ᵐ[P x]
      fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b :=
    (hproc.ae_trajectory x).mono fun ω htraj ↦
      compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab _ _
  refine (memLp_compensatedIntegral_single hproc x k ha hab
    (fun y s ↦ if s ∈ Set.Icc a b then H k y s else 0) hmeas ⟨B, fun y s hs ↦ ?_⟩).ae_eq hcongr
  rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hB k y s hs

private lemma compensatedIntegralLeft_sum_tendsto_left {N M : ℕ}
    {net : StochasticReactionNetwork N M} {x : Fin N → ℕ} {X : ℝ → (Fin N → ℕ)}
    {R : Fin M → ℝ → ℕ} (htraj : IsReactionTrajectory net x X R) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) (F : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hF_cont : ∀ k y, ContinuousOn (F k y) (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Ioc a b) :
    Tendsto (fun t ↦ ∑ k : Fin M, compensatedIntegralLeft (R k) (fun u ↦ net.propensity k (X u))
      (fun u ↦ F k (rtcPreJumpState net x R u) u) a t)
      (nhdsWithin s (Set.Iio s))
      (𝓝 (∑ k : Fin M, compensatedIntegralLeft (R k) (fun u ↦ net.propensity k (X u))
        (fun u ↦ F k (rtcPreJumpState net x R u) u) a s)) := by
  classical
  refine tendsto_finsetSum Finset.univ fun k _ ↦ ?_
  have hc_ev : (fun t ↦ countingIntegralLeft (R k)
      (fun u ↦ F k (rtcPreJumpState net x R u) u) a t) =ᶠ[nhdsWithin s (Set.Iio s)]
      fun _ ↦ countingIntegralLeft (R k) (fun u ↦ F k (rtcPreJumpState net x R u) u) a s := by
    let J_s := (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset
    let uL : ℝ := if hJ : J_s.Nonempty then (J_s.max' hJ + s) / 2 else (a + s) / 2
    have huL_lt : uL < s := by
      by_cases hJ : J_s.Nonempty
      · simp only [uL, dite_eq_left hJ]
        linarith [((Set.Finite.mem_toFinset _).mp (Finset.max'_mem J_s hJ)).1.2]
      · simp only [uL, dite_eq_right hJ]; linarith [hs.1]
    filter_upwards [Ioo_mem_nhdsLT huL_lt] with t ht
    rw [countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k),
      countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k)]
    congr 1; ext u; simp only [Set.Finite.mem_toFinset]
    change (u ∈ Set.Ioo a t ∧ 0 < countingJump (R k) u) ↔
      (u ∈ Set.Ioo a s ∧ 0 < countingJump (R k) u)
    refine ⟨fun ⟨⟨hau, hut⟩, hju⟩ ↦ ⟨⟨hau, hut.trans ht.2⟩, hju⟩,
      fun ⟨⟨hau, hus⟩, hju⟩ ↦ ⟨⟨hau, ?_⟩, hju⟩⟩
    have hu_mem : u ∈ J_s := (Set.Finite.mem_toFinset _).mpr ⟨⟨hau, hus⟩, hju⟩
    have hJ : J_s.Nonempty := ⟨u, hu_mem⟩
    have hle_max := Finset.le_max' J_s u hu_mem
    have huL_eq : uL = (J_s.max' hJ + s) / 2 := by simp only [uL, dite_eq_left hJ]
    have hmax_lt := ((Set.Finite.mem_toFinset _).mp (Finset.max'_mem J_s hJ)).1.2
    linarith [ht.1]
  have hi_t : Tendsto (fun t ↦ ∫ u in a..t, net.propensity k (X u) *
      F k (rtcPreJumpState net x R u) u) (nhdsWithin s (Set.Iio s))
      (𝓝 (∫ u in a..s, net.propensity k (X u) * F k (rtcPreJumpState net x R u) u)) := by
    have h_ii : IntervalIntegrable (fun u ↦ net.propensity k (X u) *
        F k (rtcPreJumpState net x R u) u) volume a b := by
      have hbase : IntervalIntegrable (fun u ↦ net.propensity k (X u) * F k (X u) u) volume a b :=
        (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
          (φ := fun y u ↦ net.propensity k y * F k y u) fun y ↦ by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
            exact (continuousOn_const.mul (hF_cont k y)).integrableOn_Icc
      refine hbase.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((htraj.toOn b).rtcPreJumpState_ae_eq ha le_rfl)] with u hu huI
      rw [Set.uIoc_of_le hab] at huI; rw [hu huI]
    have h_intOn : IntegrableOn (fun u ↦ net.propensity k (X u) *
        F k (rtcPreJumpState net x R u) u) (Set.uIcc a b) volume := by
      rw [Set.uIcc_of_le hab]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp h_ii
    have hcont_prim : ContinuousOn (fun t ↦ ∫ u in a..t, net.propensity k (X u) *
        F k (rtcPreJumpState net x R u) u) (Set.Icc a b) := by
      have hc := intervalIntegral.continuousOn_primitive_interval h_intOn
      rwa [Set.uIcc_of_le hab] at hc
    exact (hcont_prim.continuousWithinAt ⟨hs.1.le, hs.2⟩).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.1) fun t ht ↦
        ⟨ht.1.le, ht.2.le.trans hs.2⟩))
  simpa only [← compensatedIntegralLeft_apply] using hc_ev.tendsto.sub hi_t

private lemma continuousOn_comp_rtcPreJumpState_tendsto_left {N M : ℕ}
    (net : StochasticReactionNetwork N M) (x : Fin N → ℕ) {R : Fin M → ℝ → ℕ}
    (hmono : ∀ k : Fin M, Monotone (R k)) {a b : ℝ} (F : (Fin N → ℕ) → ℝ → ℝ)
    (hF_cont : ∀ y, ContinuousOn (F y) (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Ioc a b) :
    Tendsto (fun t ↦ F (rtcPreJumpState net x R t) t) (nhdsWithin s (Set.Iio s))
      (𝓝 (F (rtcPreJumpState net x R s) s)) := by
  have hcwa : ContinuousWithinAt (fun t ↦ F (rtcPreJumpState net x R s) t) (Set.Icc a b) s :=
    (hF_cont _).continuousWithinAt ⟨hs.1.le, hs.2⟩
  refine (hcwa.tendsto.mono_left (nhdsWithin_le_iff.mpr
    (Filter.mem_of_superset (Ioo_mem_nhdsLT hs.1) fun t ht ↦
      ⟨ht.1.le, ht.2.le.trans hs.2⟩))).congr' (eventually_nhdsWithin_iff.mpr ?_)
  filter_upwards [eventually_nhdsWithin_iff.mp (rtcPreJumpState_eventuallyEq_left net x hmono s)]
    with t ht hts
  rw [ht hts]

/-- Brémaud–Watanabe covariance identity for sums of compensated stochastic jump integrals
(`Brémaud 1981`, Ch. 3; `eq:var_z`, `eq:covar_x_z`, `eq:variance_cv`). -/
theorem IsReactionProcess.integral_compensated_sum_mul_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H G : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hG_cont : ∀ k y, ContinuousOn (G k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B)
    (hG_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |G k y s| ≤ B) :
    let M_val (ω : Ω) : ℝ := ∑ k : Fin M, compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω)) (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b
    let N_val (ω : Ω) : ℝ := ∑ k : Fin M, compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω)) (fun s ↦ G k (rtcPreJumpState net x (R · · ω) s) s) a b
    ∫ ω, M_val ω * N_val ω ∂(P x) =
      ∫ ω, (∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s)
        ∂(P x) := by
  intro M_val N_val
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨BH_raw, hBH_raw⟩ := hH_bdd
  obtain ⟨BG_raw, hBG_raw⟩ := hG_bdd
  let BH : ℝ := max BH_raw 0
  let BG : ℝ := max BG_raw 0
  have hBH : ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ BH := fun k y s hs ↦
    (hBH_raw k y s hs).trans (le_max_left _ _)
  have hBG : ∀ k y, ∀ s ∈ Set.Icc a b, |G k y s| ≤ BG := fun k y s hs ↦
    (hBG_raw k y s hs).trans (le_max_left _ _)
  have hBH0 : 0 ≤ BH := le_max_right _ _
  have hBG0 : 0 ≤ BG := le_max_right _ _
  have hproc_b := hproc.toInhomogeneous (ha.trans hab)
  let M_left (s : ℝ) (ω : Ω) : ℝ := ∑ k : Fin M, compensatedIntegralLeft (R k · ω)
    (fun u ↦ net.propensity k (X u ω))
    (fun u ↦ H k (rtcPreJumpState net x (R · · ω) u) u) a s
  let N_left (s : ℝ) (ω : Ω) : ℝ := ∑ k : Fin M, compensatedIntegralLeft (R k · ω)
    (fun u ↦ net.propensity k (X u ω))
    (fun u ↦ G k (rtcPreJumpState net x (R · · ω) u) u) a s
  let Φ (k : Fin M) (s : ℝ) (ω : Ω) : ℝ :=
    if a ≤ s ∧ s ≤ b then
      M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s +
      N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s +
      H k (rtcPreJumpState net x (R · · ω) s) s * G k (rtcPreJumpState net x (R · · ω) s) s
    else 0
  have h_drift_int : Integrable (fun ω ↦
      ∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s)
      (P x) := by
    have haesm_prod : AEStronglyMeasurable (fun p : ℝ × Ω ↦
        ∑ k : Fin M, net.propensity k (X p.1 p.2) * H k (X p.1 p.2) p.1 * G k (X p.1 p.2) p.1)
        ((volume.restrict (Set.Ioc a b)).prod (P x)) := by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦ ?_
      have h1 := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k y)
        (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
      have h2 := aesm_state_comp hproc.measurable_state
        (fun y s ↦ if s ∈ Set.Icc a b then H k y s else 0)
        (fun y ↦ ContinuousOn.measurable_piecewise (hH_cont k y) continuousOn_const
          measurableSet_Icc) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
      have h3 := aesm_state_comp hproc.measurable_state
        (fun y s ↦ if s ∈ Set.Icc a b then G k y s else 0)
        (fun y ↦ ContinuousOn.measurable_piecewise (hG_cont k y) continuousOn_const
          measurableSet_Icc) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
      refine ((h1.mul h2).mul h3).congr ((Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioc)).mono fun p hp ↦ ?_)
      have hpI : p.1 ∈ Set.Icc a b := ⟨hp.1.le, hp.2⟩
      dsimp only [Pi.mul_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpI).elim, ite_eq_left_iff.mpr fun h ↦ (h hpI).elim]
    have haesm_drift : AEStronglyMeasurable (fun ω ↦
        ∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s)
        (P x) := by
      have heq : (fun ω ↦ ∫ s in a..b, ∑ k : Fin M,
            net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s) =
          fun ω ↦ ∫ s, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s
            ∂(volume.restrict (Set.Ioc a b)) := by
        ext ω; exact intervalIntegral.integral_of_le hab
      rw [heq]; exact haesm_prod.prod_swap.integral_prod_right'
    have h_drift_maj : Integrable (fun ω ↦ (BH * BG) * ∑ k : Fin M,
        ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
      ((MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦
        hproc.memLp_integratedPropensity x k b (ha.trans hab)).const_mul (BH * BG)).integrable
        (by norm_num)
    refine h_drift_maj.mono' haesm_drift ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    have h_ii : IntervalIntegrable (fun s ↦
        ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s) volume a b := by
      have heq_sum : (fun s ↦ ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s *
          G k (X s ω) s) =
          ∑ k : Fin M, fun s ↦ net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s := by
        ext s; simp only [Finset.sum_apply]
      rw [heq_sum]
      refine IntervalIntegrable.sum Finset.univ fun k _ ↦
        (htraj.toOn b).intervalIntegrable_comp_state
          ha hab le_rfl (φ := fun y s ↦ net.propensity k y * H k y s * G k y s) fun y ↦ ?_
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
      exact ((continuousOn_const.mul (hH_cont k y)).mul (hG_cont k y)).integrableOn_Icc
    have hsum_ii : IntervalIntegrable (fun s ↦ (BH * BG) * ∑ k : Fin M, net.propensity k (X s ω))
        volume a b :=
      (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ (BH * BG) * ∑ k : Fin M, net.propensity k y)
        fun _ ↦ continuousOn_const.intervalIntegrable
    have hterm_ii : ∀ k : Fin M, IntervalIntegrable (fun s ↦ net.propensity k (X s ω)) volume a b :=
      fun k ↦ (htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
        (φ := fun y _ ↦ net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable
    calc ‖∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s‖
        ≤ ∫ s in a..b, ‖∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ s in a..b, (BH * BG) * ∑ k : Fin M, net.propensity k (X s ω) := by
          refine intervalIntegral.integral_mono_on hab h_ii.norm hsum_ii fun s hs ↦ ?_
          rw [Real.norm_eq_abs, Finset.mul_sum]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_mul, abs_of_nonneg (net.propensity_nonneg k _)]
          calc net.propensity k (X s ω) * |H k (X s ω) s| * |G k (X s ω) s|
              ≤ net.propensity k (X s ω) * BH * BG :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hBH k _ s hs) (net.propensity_nonneg k _))
                  (hBG k _ s hs) (abs_nonneg _) (mul_nonneg (net.propensity_nonneg k _) hBH0)
            _ = BH * BG * net.propensity k (X s ω) := by ring
      _ = (BH * BG) * ∑ k : Fin M, ∫ s in a..b, net.propensity k (X s ω) := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_finsetSum (fun k _ ↦ hterm_ii k)]
      _ ≤ (BH * BG) * ∑ k : Fin M, ∫ s in (0 : ℝ)..b, net.propensity k (X s ω) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            intervalIntegral_propensity_le_zero htraj k ha hab le_rfl) (mul_nonneg hBH0 hBG0)
  have h_left_aesm : ∀ (F : Fin M → (Fin N → ℕ) → ℝ → ℝ),
      (∀ k y, ContinuousOn (F k y) (Set.Icc a b)) →
      AEStronglyMeasurable (fun p : ℝ × Ω ↦
        if a ≤ p.1 ∧ p.1 ≤ b then
          ∑ k : Fin M, compensatedIntegralLeft (R k · p.2) (fun u ↦ net.propensity k (X u p.2))
            (fun u ↦ F k (rtcPreJumpState net x (R · · p.2) u) u) a p.1 else 0)
        ((volume.restrict (Set.Ioc 0 b)).prod (P x)) := fun F hF_cont ↦ by
    have hsum : AEStronglyMeasurable (fun p : ℝ × Ω ↦
        ∑ k : Fin M,
          ((if a ≤ p.1 ∧ p.1 ≤ b then countingIntegralLeft (R k · p.2)
              (fun u ↦ F k (rtcPreJumpState net x (R · · p.2) u) u) a p.1 else 0) -
          (if a ≤ p.1 ∧ p.1 ≤ b then
              ∫ u in a..p.1, net.propensity k (X u p.2) * F k (X u p.2) u else 0)))
        ((volume.restrict (Set.Ioc 0 b)).prod (P x)) :=
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (aesm_countingIntegralLeft_state hproc_b x k ha hab le_rfl (F k) (hF_cont k)).sub
          (aesm_intervalIntegral_state hproc_b x ha hab le_rfl
            (fun y s ↦ net.propensity k y * F k y s) fun y ↦ continuousOn_const.mul (hF_cont k y))
    refine hsum.congr (((Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Set.Ioc 0 b))
      (ν := P x)).ae (hproc.ae_trajectory x)).mono fun p htraj ↦ ?_)
    dsimp only
    by_cases hp : a ≤ p.1 ∧ p.1 ≤ b
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ (h hp).elim, ite_eq_left_iff.mpr fun h ↦ (h hp).elim,
        compensatedIntegralLeft_apply]
      have h_st_eq : (∫ s in a..p.1, net.propensity k (X s p.2) * F k (X s p.2) s) =
          ∫ s in a..p.1, net.propensity k (X s p.2) *
            F k (rtcPreJumpState net x (R · · p.2) s) s := by
        refine intervalIntegral.integral_congr_ae ?_
        have hae := (ae_restrict_iff' measurableSet_Ioc).mp
          ((htraj.toOn b).rtcPreJumpState_ae_eq ha hp.2)
        filter_upwards [hae] with s hs hsI
        rw [Set.uIoc_of_le hp.1] at hsI
        rw [hs hsI]
      change countingIntegralLeft (R k · p.2) _ a p.1 -
        ∫ s in a..p.1, net.propensity k (X s p.2) * F k (X s p.2) s = _
      rw [h_st_eq]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ (hp h).elim, ite_eq_right_iff.mpr fun h ↦ (hp h).elim,
        sub_self]
  let M_left_tr (s : ℝ) (ω : Ω) : ℝ := if a ≤ s ∧ s ≤ b then M_left s ω else 0
  let N_left_tr (s : ℝ) (ω : Ω) : ℝ := if a ≤ s ∧ s ≤ b then N_left s ω else 0
  have hMl_aesm := h_left_aesm H hH_cont
  have hNl_aesm := h_left_aesm G hG_cont
  have h_left_spd : ∀ (F : Fin M → (Fin N → ℕ) → ℝ → ℝ),
      IsStrictlyPastDependent X R (fun s ω ↦ if a ≤ s ∧ s ≤ b then
        ∑ k : Fin M, compensatedIntegralLeft (R k · ω) (fun u ↦ net.propensity k (X u ω))
          (fun u ↦ F k (rtcPreJumpState net x (R · · ω) u) u) a s else 0) := fun F ↦ by
    rw [isStrictlyPastDependent_def]
    intro s ω₁ ω₂ _ hpast
    by_cases hsb : a ≤ s ∧ s ≤ b
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hsb).elim]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc := countingIntegralLeft_isStrictlyPastDependent X R k ha
        (fun u ω ↦ F k (rtcPreJumpState net x (R · · ω) u) u)
        (rtcPreJumpState_isStrictlyPastDependent net x X R (F k))
      rw [isStrictlyPastDependent_def] at hc
      have hc_eq : countingIntegralLeft (R k · ω₁)
            (fun u ↦ F k (rtcPreJumpState net x (R · · ω₁) u) u) a s =
          countingIntegralLeft (R k · ω₂)
            (fun u ↦ F k (rtcPreJumpState net x (R · · ω₂) u) u) a s := by
        by_cases has : a < s
        · exact hc (lt_of_le_of_lt ha has) hpast
        · have hsa : s ≤ a := not_lt.mp has
          rw [countingIntegralLeft_eq_zero_of_ge hsa, countingIntegralLeft_eq_zero_of_ge hsa]
      have hi_eq : (∫ u in a..s, net.propensity k (X u ω₁) *
              F k (rtcPreJumpState net x (R · · ω₁) u) u) =
          ∫ u in a..s, net.propensity k (X u ω₂) *
            F k (rtcPreJumpState net x (R · · ω₂) u) u := by
        refine intervalIntegral.integral_congr_ae ?_
        have hnull : ∀ᵐ u ∂volume, u ≠ s := by
          have hset : {u : ℝ | ¬ u ≠ s} = {s} := by ext u; simp
          rw [ae_iff, hset]; exact measure_singleton s
        filter_upwards [hnull] with u hus huI
        rw [Set.uIoc_of_le hsb.1] at huI
        have hpre_spd := rtcPreJumpState_isStrictlyPastDependent net x X R (F k)
        rw [isStrictlyPastDependent_def] at hpre_spd
        rw [(hpast u (huI.2.lt_of_ne hus)).1,
          hpre_spd (lt_of_le_of_lt ha huI.1) fun v hv ↦ hpast v (hv.trans (huI.2.lt_of_ne hus))]
      simp only [compensatedIntegralLeft_apply, hc_eq, hi_eq]
    · simp only [ite_eq_right_iff.mpr fun h ↦ (hsb h).elim]
  have hMl_spd : IsStrictlyPastDependent X R M_left_tr := h_left_spd H
  have hNl_spd : IsStrictlyPastDependent X R N_left_tr := h_left_spd G
  have h_sup_bound : ∀ (F : Fin M → (Fin N → ℕ) → ℝ → ℝ) (B : ℝ), 0 ≤ B →
      (∀ k y, ∀ s ∈ Set.Icc a b, |F k y s| ≤ B) → (∀ k y, ContinuousOn (F k y) (Set.Icc a b)) →
      ∀ᵐ ω ∂(P x), ∀ s ∈ Set.Ioc a b,
        |∑ k : Fin M, compensatedIntegralLeft (R k · ω) (fun u ↦ net.propensity k (X u ω))
          (fun u ↦ F k (rtcPreJumpState net x (R · · ω) u) u) a s| ≤
          B * ∑ k : Fin M, ((R k b ω : ℝ) + ∫ u in (0 : ℝ)..b, net.propensity k (X u ω)) := by
    intro F B hB0 hFB hF_cont
    refine (hproc.ae_trajectory x).mono fun ω htraj s hs ↦ ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [compensatedIntegralLeft_apply]
    have hcs_le : |countingIntegralLeft (R k · ω)
        (fun u ↦ F k (rtcPreJumpState net x (R · · ω) u) u) a s| ≤ B * (R k b ω : ℝ) := by
      rw [countingIntegralLeft_eq_sum_toFinset (htraj.count_mono k)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ u ∈ (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset,
          |(countingJump (R k · ω) u : ℝ) * F k (rtcPreJumpState net x (R · · ω) u) u|) ≤
          ∑ u ∈ (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset,
            (countingJump (R k · ω) u : ℝ) * B := Finset.sum_le_sum fun u hu ↦ by
        rw [Set.Finite.mem_toFinset] at hu; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hFB k _ u ⟨hu.1.1.le, hu.1.2.le.trans hs.2⟩)
          (Nat.cast_nonneg _)
      have h2 : (∑ u ∈ (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset,
            (countingJump (R k · ω) u : ℝ) * B) ≤
          B * countingIntegral (R k · ω) (fun _ ↦ 1) 0 b := by
        rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k), Finset.mul_sum]
        have hsub : (finite_jumpSet_Ioo (htraj.count_mono k) a s).toFinset ⊆
            (finite_jumpSet_Ioc (htraj.count_mono k) 0 b).toFinset := fun u hu ↦ by
          rw [Set.Finite.mem_toFinset] at hu ⊢
          exact ⟨⟨lt_of_le_of_lt ha hu.1.1, hu.1.2.le.trans hs.2⟩, hu.2⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by ring)
      have h3 : countingIntegral (R k · ω) (fun _ ↦ 1) 0 b = (R k b ω : ℝ) := by
        rw [countingIntegral_one (htraj.count_mono k) (htraj.count_right_continuous k)
          (ha.trans hab), htraj.count_nonpos k 0 le_rfl, Nat.cast_zero, sub_zero]
      exact h1.trans (h2.trans (by rw [h3]))
    have h_ii : IntervalIntegrable (fun u ↦ net.propensity k (X u ω) *
        F k (rtcPreJumpState net x (R · · ω) u) u) volume a s := by
      have hbase : IntervalIntegrable (fun u ↦ net.propensity k (X u ω) * F k (X u ω) u)
          volume a s :=
        (htraj.toOn b).intervalIntegrable_comp_state ha hs.1.le hs.2
          (φ := fun y u ↦ net.propensity k y * F k y u) fun y ↦ by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le]
            exact (continuousOn_const.mul ((hF_cont k y).mono
              (Set.Icc_subset_Icc le_rfl hs.2))).integrableOn_Icc
      refine hbase.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp
        ((htraj.toOn b).rtcPreJumpState_ae_eq ha hs.2)] with u hu huI
      rw [Set.uIoc_of_le hs.1.le] at huI; rw [hu huI]
    have h2_ii : IntervalIntegrable (fun u ↦ B * net.propensity k (X u ω)) volume a s :=
      (htraj.toOn b).intervalIntegrable_comp_state ha hs.1.le hs.2
        (φ := fun y _ ↦ B * net.propensity k y) fun _ ↦ continuousOn_const.intervalIntegrable
    have his_le : |∫ u in a..s, net.propensity k (X u ω) *
        F k (rtcPreJumpState net x (R · · ω) u) u| ≤
        B * ∫ u in (0 : ℝ)..b, net.propensity k (X u ω) := by
      calc |∫ u in a..s, net.propensity k (X u ω) * F k (rtcPreJumpState net x (R · · ω) u) u|
          ≤ ∫ u in a..s,
              |net.propensity k (X u ω) * F k (rtcPreJumpState net x (R · · ω) u) u| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hs.1.le
        _ ≤ ∫ u in a..s, B * net.propensity k (X u ω) := by
            refine intervalIntegral.integral_mono_on hs.1.le h_ii.norm h2_ii fun u hu ↦ ?_
            rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _), mul_comm]
            exact mul_le_mul_of_nonneg_right (hFB k _ u ⟨hu.1, hu.2.trans hs.2⟩)
              (net.propensity_nonneg k _)
        _ = B * ∫ u in a..s, net.propensity k (X u ω) := intervalIntegral.integral_const_mul B _
        _ ≤ B * ∫ u in (0 : ℝ)..b, net.propensity k (X u ω) :=
            mul_le_mul_of_nonneg_left (intervalIntegral_propensity_le_zero htraj k ha hs.1.le hs.2)
              hB0
    calc |countingIntegralLeft (R k · ω) (fun u ↦ F k (rtcPreJumpState net x (R · · ω) u) u) a s -
          ∫ u in a..s, net.propensity k (X u ω) * F k (rtcPreJumpState net x (R · · ω) u) u|
        ≤ B * (R k b ω : ℝ) + B * ∫ u in (0 : ℝ)..b, net.propensity k (X u ω) :=
          (abs_sub _ _).trans (add_le_add hcs_le his_le)
      _ = B * ((R k b ω : ℝ) + ∫ u in (0 : ℝ)..b, net.propensity k (X u ω)) := by ring
  let Y_M (ω : Ω) : ℝ :=
    BH * ∑ k : Fin M, ((R k b ω : ℝ) + ∫ u in (0 : ℝ)..b, net.propensity k (X u ω))
  let Y_N (ω : Ω) : ℝ :=
    BG * ∑ k : Fin M, ((R k b ω : ℝ) + ∫ u in (0 : ℝ)..b, net.propensity k (X u ω))
  have hYM_memLp : MemLp Y_M 2 (P x) := (MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦
    (hproc.memLp_count x k b (ha.trans hab)).add
      (hproc.memLp_integratedPropensity x k b (ha.trans hab))).const_mul BH
  have hYN_memLp : MemLp Y_N 2 (P x) := (MeasureTheory.memLp_finsetSum Finset.univ fun k _ ↦
    (hproc.memLp_count x k b (ha.trans hab)).add
      (hproc.memLp_integratedPropensity x k b (ha.trans hab))).const_mul BG
  have hYM_bound : ∀ᵐ ω ∂(P x), ∀ s ∈ Set.Ioc a b, |M_left_tr s ω| ≤ Y_M ω :=
    (h_sup_bound H BH hBH0 hBH hH_cont).mono fun ω hbd s hs ↦ by
      have hsI : a ≤ s ∧ s ≤ b := ⟨hs.1.le, hs.2⟩
      dsimp only [M_left_tr]; rw [ite_eq_left_iff.mpr fun h ↦ (h hsI).elim]; exact hbd s hs
  have hYN_bound : ∀ᵐ ω ∂(P x), ∀ s ∈ Set.Ioc a b, |N_left_tr s ω| ≤ Y_N ω :=
    (h_sup_bound G BG hBG0 hBG hG_cont).mono fun ω hbd s hs ↦ by
      have hsI : a ≤ s ∧ s ≤ b := ⟨hs.1.le, hs.2⟩
      dsimp only [N_left_tr]; rw [ite_eq_left_iff.mpr fun h ↦ (h hsI).elim]; exact hbd s hs
  have h_left_eval_aesm : ∀ (F : Fin M → (Fin N → ℕ) → ℝ → ℝ),
      (∀ k' y, ContinuousOn (F k' y) (Set.Icc a b)) →
      ∀ s ∈ Set.Ioc a b, AEStronglyMeasurable (fun ω ↦
        ∑ k' : Fin M, compensatedIntegralLeft (R k' · ω) (fun u ↦ net.propensity k' (X u ω))
          (fun u ↦ F k' (rtcPreJumpState net x (R · · ω) u) u) a s) (P x) := by
    intro F hF_cont s hs
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun k' _ ↦ ?_
    have hF'_meas : ∀ y, Measurable (fun u ↦ if u ∈ Set.Icc a b then F k' y u else 0) := fun y ↦
      ContinuousOn.measurable_piecewise (hF_cont k' y) continuousOn_const measurableSet_Icc
    have hc_full : AEStronglyMeasurable (fun ω ↦ countingIntegral (R k' · ω)
        (fun u ↦ F k' (rtcPreJumpState net x (R · · ω) u) u) a s) (P x) := by
      refine (aesm_countingIntegral_state hproc_b x k' ha hs.1.le hs.2
        (fun y u ↦ if u ∈ Set.Icc a b then F k' y u else 0) hF'_meas).congr ?_
      refine (hproc.ae_trajectory x).mono fun ω htraj ↦
        countingIntegral_ite_Icc_eq (htraj.count_mono k') hs.2 _
    have h_jump_at : AEStronglyMeasurable (fun ω ↦ (countingJump (R k' · ω) s : ℝ) *
        F k' (rtcPreJumpState net x (R · · ω) s) s) (P x) := by
      have hRs : Measurable (fun ω ↦ (R k' s ω : ℝ)) :=
        (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
          ((hproc.measurable_count k').comp (measurable_const.prodMk measurable_id))
      have hLs : AEStronglyMeasurable (fun ω ↦ (leftCount (R k' · ω) s : ℝ)) (P x) :=
        ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
          (aesm_leftCount_at hproc_b x k' s).1).aestronglyMeasurable.congr
          ((aesm_leftCount_at hproc_b x k' s).2.mono fun ω h ↦ congrArg Nat.cast h)
      have hcj : AEStronglyMeasurable (fun ω ↦ (countingJump (R k' · ω) s : ℝ)) (P x) :=
        (hRs.aestronglyMeasurable.sub hLs).congr ((hproc.ae_trajectory x).mono fun ω htraj ↦ by
          change (R k' s ω : ℝ) - (leftCount (R k' · ω) s : ℝ) =
            (countingJump (R k' · ω) s : ℝ)
          have hc := countingJump_apply (R k' · ω) s
          rw [hc, Nat.cast_sub (leftCount_le (htraj.count_mono k') s)])
      exact hcj.mul (aesm_rtcPreJumpState_at hproc_b x s fun y ↦ F k' y s)
    have hc_left : AEStronglyMeasurable (fun ω ↦ countingIntegralLeft (R k' · ω)
        (fun u ↦ F k' (rtcPreJumpState net x (R · · ω) u) u) a s) (P x) :=
      (hc_full.sub h_jump_at).congr ((hproc.ae_trajectory x).mono fun ω htraj ↦ by
        change countingIntegral (R k' · ω) _ a s - (countingJump (R k' · ω) s : ℝ) * _ = _
        rw [countingIntegral_eq_left_add_jump (htraj.count_mono k') _ hs.1, add_sub_cancel_right])
    have hi_s : AEStronglyMeasurable (fun ω ↦ ∫ u in a..s, net.propensity k' (X u ω) *
        F k' (rtcPreJumpState net x (R · · ω) u) u) (P x) := by
      have h1 := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k' y)
        (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a s)) (ν := P x)
      have h2 := aesm_rtcPreJumpState_comp hproc_b x x (μ := volume.restrict (Set.Ioc a s))
        (fun y u ↦ if u ∈ Set.Icc a b then F k' y u else 0) hF'_meas
      refine (h1.mul h2).prod_swap.integral_prod_right'.congr
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only; rw [intervalIntegral.integral_of_le hs.1.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      change net.propensity k' (X u ω) *
        (if u ∈ Set.Icc a b then F k' (rtcPreJumpState net x (R · · ω) u) u else 0) = _
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hu.1.le, hu.2.trans hs.2⟩).elim]
    have heq_comp : (fun ω ↦ compensatedIntegralLeft (R k' · ω) (fun u ↦ net.propensity k' (X u ω))
        (fun u ↦ F k' (rtcPreJumpState net x (R · · ω) u) u) a s) =
        (fun ω ↦ countingIntegralLeft (R k' · ω)
          (fun u ↦ F k' (rtcPreJumpState net x (R · · ω) u) u) a s) -
        (fun ω ↦ ∫ u in a..s, net.propensity k' (X u ω) *
          F k' (rtcPreJumpState net x (R · · ω) u) u) := by
      ext ω; exact compensatedIntegralLeft_apply _ _ _ _ _
    rw [heq_comp]; exact hc_left.sub hi_s
  have hΦ_meas : ∀ k : Fin M,
      AEStronglyMeasurable (Function.uncurry (Φ k))
        ((volume.restrict (Set.Ioc 0 b)).prod (P x)) := by
    intro k
    have h_pre_tr (F : Fin M → (Fin N → ℕ) → ℝ → ℝ)
        (hF : ∀ k' y, ContinuousOn (F k' y) (Set.Icc a b)) :
        AEStronglyMeasurable (fun p : ℝ × Ω ↦
          if a ≤ p.1 ∧ p.1 ≤ b then F k (rtcPreJumpState net x (R · · p.2) p.1) p.1 else 0)
          ((volume.restrict (Set.Ioc 0 b)).prod (P x)) :=
      aesm_rtcPreJumpState_comp hproc_b x x (μ := volume.restrict (Set.Ioc 0 b))
        (fun y s ↦ if a ≤ s ∧ s ≤ b then F k y s else 0) fun y ↦
          ContinuousOn.measurable_piecewise (hF k y) continuousOn_const measurableSet_Icc
    have hGk := h_pre_tr G hG_cont; have hHk := h_pre_tr H hH_cont
    refine (((hMl_aesm.mul hGk).add (hNl_aesm.mul hHk)).add (hHk.mul hGk)).congr
      (Filter.Eventually.of_forall fun ⟨s, ω⟩ ↦ ?_)
    dsimp only [Function.uncurry_apply_pair, Pi.add_apply, Pi.mul_apply, Φ, M_left, N_left]
    by_cases hs : a ≤ s ∧ s ≤ b
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]
    · simp only [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, zero_mul, add_zero]
  have hΦ_spd : ∀ k : Fin M, IsStrictlyPastDependent X R (Φ k) := fun k ↦ by
    rw [isStrictlyPastDependent_def]
    intro s ω₁ ω₂ hs hpast
    dsimp only [Φ]
    by_cases hsb : a ≤ s ∧ s ≤ b
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h hsb).elim]
      have hMl_s : M_left s ω₁ = M_left s ω₂ := by
        rw [isStrictlyPastDependent_def] at hMl_spd
        have h1 := hMl_spd hs hpast; dsimp only [M_left_tr] at h1
        simpa only [ite_eq_left_iff.mpr fun h ↦ (h hsb).elim] using h1
      have hNl_s : N_left s ω₁ = N_left s ω₂ := by
        rw [isStrictlyPastDependent_def] at hNl_spd
        have h1 := hNl_spd hs hpast; dsimp only [N_left_tr] at h1
        simpa only [ite_eq_left_iff.mpr fun h ↦ (h hsb).elim] using h1
      have hG_s : G k (rtcPreJumpState net x (R · · ω₁) s) s =
          G k (rtcPreJumpState net x (R · · ω₂) s) s := by
        have hsp := rtcPreJumpState_isStrictlyPastDependent net x X R (G k)
        rw [isStrictlyPastDependent_def] at hsp; exact hsp hs hpast
      have hH_s : H k (rtcPreJumpState net x (R · · ω₁) s) s =
          H k (rtcPreJumpState net x (R · · ω₂) s) s := by
        have hsp := rtcPreJumpState_isStrictlyPastDependent net x X R (H k)
        rw [isStrictlyPastDependent_def] at hsp; exact hsp hs hpast
      rw [hMl_s, hNl_s, hG_s, hH_s]
    · simp only [ite_eq_right_iff.mpr fun h ↦ (hsb h).elim]
  have hΦ_bd : ∀ (k : Fin M) (ω : Ω) (hYM : ∀ s ∈ Set.Ioc a b, |M_left_tr s ω| ≤ Y_M ω)
      (hYN : ∀ s ∈ Set.Ioc a b, |N_left_tr s ω| ≤ Y_N ω),
      ∀ s ∈ Set.Ioc a b, |Φ k s ω| ≤ Y_M ω * BG + Y_N ω * BH + BH * BG := fun k ω hYM hYN s hs ↦ by
    have hsI : a ≤ s ∧ s ≤ b := ⟨hs.1.le, hs.2⟩
    dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h hsI).elim]
    have hM_s : |M_left s ω| ≤ Y_M ω := by
      simpa only [M_left_tr, ite_eq_left_iff.mpr fun h ↦ (h hsI).elim] using hYM s hs
    have hN_s : |N_left s ω| ≤ Y_N ω := by
      simpa only [N_left_tr, ite_eq_left_iff.mpr fun h ↦ (h hsI).elim] using hYN s hs
    calc |M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s +
            N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s +
            H k (rtcPreJumpState net x (R · · ω) s) s *
              G k (rtcPreJumpState net x (R · · ω) s) s|
        ≤ |M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s| +
            |N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s| +
            |H k (rtcPreJumpState net x (R · · ω) s) s *
              G k (rtcPreJumpState net x (R · · ω) s) s| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |M_left s ω| * |G k (rtcPreJumpState net x (R · · ω) s) s| +
            |N_left s ω| * |H k (rtcPreJumpState net x (R · · ω) s) s| +
            |H k (rtcPreJumpState net x (R · · ω) s) s| *
              |G k (rtcPreJumpState net x (R · · ω) s) s| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ Y_M ω * BG + Y_N ω * BH + BH * BG :=
          add_le_add (add_le_add
            (mul_le_mul hM_s (hBG k _ s hsI) (abs_nonneg _) ((abs_nonneg _).trans hM_s))
            (mul_le_mul hN_s (hBH k _ s hsI) (abs_nonneg _) ((abs_nonneg _).trans hN_s)))
            (mul_le_mul (hBH k _ s hsI) (hBG k _ s hsI) (abs_nonneg _) hBH0)
  have hY_nn : ∀ ω, 0 ≤ Y_M ω * BG + Y_N ω * BH + BH * BG := fun ω ↦ by
    have hYM0 : 0 ≤ Y_M ω := mul_nonneg hBH0 (Finset.sum_nonneg fun k' _ ↦
      add_nonneg (Nat.cast_nonneg _)
        (intervalIntegral.integral_nonneg (ha.trans hab) fun _ _ ↦ net.propensity_nonneg k' _))
    have hYN0 : 0 ≤ Y_N ω := mul_nonneg hBG0 (Finset.sum_nonneg fun k' _ ↦
      add_nonneg (Nat.cast_nonneg _)
        (intervalIntegral.integral_nonneg (ha.trans hab) fun _ _ ↦ net.propensity_nonneg k' _))
    positivity
  have hY_memLp : MemLp (fun ω ↦ Y_M ω * BG + Y_N ω * BH + BH * BG) 2 (P x) :=
    ((hYM_memLp.mul_const BG).add (hYN_memLp.mul_const BH)).add (memLp_const _)
  have hΦ_left_ae : ∀ k : Fin M, ∀ᵐ ω ∂(P x), ∀ s ∈ Set.Ioc a b,
      Tendsto (Φ k · ω) (nhdsWithin s (Set.Iio s)) (𝓝 (Φ k s ω)) := fun k ↦
    (hproc.ae_trajectory x).mono fun ω htraj s hs ↦ by
      have htend := (((compensatedIntegralLeft_sum_tendsto_left htraj ha hab H hH_cont hs).mul
        (continuousOn_comp_rtcPreJumpState_tendsto_left net x htraj.count_mono
          (G k) (hG_cont k) hs)).add
        ((compensatedIntegralLeft_sum_tendsto_left htraj ha hab G hG_cont hs).mul
          (continuousOn_comp_rtcPreJumpState_tendsto_left net x htraj.count_mono (H k)
            (hH_cont k) hs))).add
        ((continuousOn_comp_rtcPreJumpState_tendsto_left net x htraj.count_mono (H k)
          (hH_cont k) hs).mul
          (continuousOn_comp_rtcPreJumpState_tendsto_left net x htraj.count_mono (G k)
            (hG_cont k) hs))
      have hev_eq : (fun t ↦ Φ k t ω) =ᶠ[nhdsWithin s (Set.Iio s)]
          fun t ↦ M_left t ω * G k (rtcPreJumpState net x (R · · ω) t) t +
            N_left t ω * H k (rtcPreJumpState net x (R · · ω) t) t +
            H k (rtcPreJumpState net x (R · · ω) t) t *
              G k (rtcPreJumpState net x (R · · ω) t) t := by
        filter_upwards [Ioo_mem_nhdsLT hs.1] with t ht
        dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨ht.1.le, ht.2.le.trans hs.2⟩).elim]
      have h_eq_s : Φ k s ω = M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s +
          N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s +
          H k (rtcPreJumpState net x (R · · ω) s) s *
            G k (rtcPreJumpState net x (R · · ω) s) s := by
        dsimp only [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hs.1.le, hs.2⟩).elim]
      rw [h_eq_s]; exact htend.congr' hev_eq.symm
  have hΦ_eval_aesm : ∀ k : Fin M, ∀ s ∈ Set.Ioc a b,
      AEStronglyMeasurable (fun ω ↦ Φ k s ω) (P x) := fun k s hs ↦ by
    have hMs := h_left_eval_aesm H hH_cont s hs
    have hNs := h_left_eval_aesm G hG_cont s hs
    have hGs := aesm_rtcPreJumpState_at hproc_b x s fun y ↦ G k y s
    have hHs := aesm_rtcPreJumpState_at hproc_b x s fun y ↦ H k y s
    refine (((hMs.mul hGs).add (hNs.mul hHs)).add (hHs.mul hGs)).congr
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply, Pi.mul_apply, Φ]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hs.1.le, hs.2⟩).elim]
  have hΦ_count : ∀ k : Fin M,
      Integrable (fun ω ↦ countingIntegral (R k · ω) (fun s ↦ |Φ k s ω|) a b) (P x) := fun k ↦ by
    have h_aesm := aesm_countingIntegral_of_tendsto_left hproc_b x k hab (fun s ω ↦ |Φ k s ω|)
      (fun s hs ↦ (hΦ_eval_aesm k s hs).norm)
      ((hΦ_left_ae k).mono fun ω hleft s hs ↦ (hleft s hs).abs)
    have hmaj : Integrable (fun ω ↦ (Y_M ω * BG + Y_N ω * BH + BH * BG) *
        ((R k b ω : ℝ) + (R k a ω : ℝ))) (P x) :=
      hY_memLp.integrable_mul ((hproc.memLp_count x k b (ha.trans hab)).add
        (hproc.memLp_count x k a ha))
    refine hmaj.mono' h_aesm (((hproc.ae_trajectory x).and (hYM_bound.and hYN_bound)).mono
      fun ω ⟨htraj, hYM, hYN⟩ ↦ ?_)
    have hnn := (countingIntegral_abs_le_nonneg (htraj.count_mono k) (Φ k · ω) a b).2
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact le_trans (le_abs_self _) (countingIntegral_abs_le_const_mul (htraj.count_mono k)
      (htraj.count_right_continuous k) hab (hY_nn ω) (fun s ↦ |Φ k s ω|) fun s hs ↦ by
        rw [abs_abs]; exact hΦ_bd k ω hYM hYN s hs)
  have hΦ_int : ∀ k : Fin M,
      Integrable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω|) (P x) := fun k ↦ by
    have hswap_k := (hΦ_meas k).prod_swap
    let g_k := hswap_k.mk
    have hg_sm : StronglyMeasurable g_k := hswap_k.stronglyMeasurable_mk
    have hae_swap : ∀ᵐ ω ∂(P x), (fun s ↦ Φ k s ω) =ᵐ[volume.restrict (Set.Ioc 0 b)]
        fun s ↦ g_k (ω, s) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hswap_k.ae_eq_mk] with ω hω
      exact hω.mono fun s hs ↦ hs
    have haesm : AEStronglyMeasurable
        (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω|) (P x) := by
      have h1 := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k y)
        (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
      have hle_m : ((volume.restrict (Set.Ioc a b)).prod (P x)) ≤
          ((volume.restrict (Set.Ioc 0 b)).prod (P x)) :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc ha le_rfl) le_rfl) le_rfl
      have heq : (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω|) =
          fun ω ↦ ∫ s, net.propensity k (X s ω) * |Φ k s ω| ∂(volume.restrict (Set.Ioc a b)) := by
        ext ω; exact intervalIntegral.integral_of_le hab
      rw [heq]; exact (h1.mul ((hΦ_meas k).norm.mono_measure hle_m)).prod_swap.integral_prod_right'
    have hmaj : Integrable (fun ω ↦ (Y_M ω * BG + Y_N ω * BH + BH * BG) *
        ∫ s in (0 : ℝ)..b, net.propensity k (X s ω)) (P x) :=
      hY_memLp.integrable_mul (hproc.memLp_integratedPropensity x k b (ha.trans hab))
    refine hmaj.mono' haesm
      (((hproc.ae_trajectory x).and (hae_swap.and (hYM_bound.and hYN_bound))).mono
        fun ω ⟨htraj, hΦ_eq, hYM, hYN⟩ ↦ ?_)
    have hnn : 0 ≤ ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω| :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦
        mul_nonneg (net.propensity_nonneg k _) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have h1_ii : IntervalIntegrable (fun s ↦ net.propensity k (X s ω) * |Φ k s ω|) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hX_s : Measurable (fun s ↦ net.propensity k (X s ω)) :=
        (measurable_of_countable (net.propensity k)).comp
          (hproc.measurable_state.comp (measurable_id.prodMk measurable_const))
      have hg_meas_s : StronglyMeasurable (fun s ↦ |g_k (ω, s)|) :=
        (continuous_abs.stronglyMeasurable.comp_measurable
          (hg_sm.measurable.comp (measurable_const.prodMk measurable_id)))
      have h_eq_Ioc : (fun s ↦ net.propensity k (X s ω) * |Φ k s ω|)
          =ᵐ[volume.restrict (Set.Ioc a b)]
          fun s ↦ net.propensity k (X s ω) * |g_k (ω, s)| := by
        have hle_r : Measure.restrict volume (Set.Ioc a b) ≤
            Measure.restrict volume (Set.Ioc 0 b) :=
          Measure.restrict_mono_set volume (Set.Ioc_subset_Ioc ha le_rfl)
        exact (Filter.Eventually.filter_mono (ae_mono hle_r) hΦ_eq).mono
          fun s hs ↦ by dsimp only at hs ⊢; rw [hs]
      have hbase_on : IntegrableOn (fun s ↦ (Y_M ω * BG + Y_N ω * BH + BH * BG) *
          net.propensity k (X s ω)) (Set.Ioc a b) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
          ((htraj.toOn b).intervalIntegrable_comp_state ha hab le_rfl
            (φ := fun y _ ↦ (Y_M ω * BG + Y_N ω * BH + BH * BG) * net.propensity k y)
            fun _ ↦ continuousOn_const.intervalIntegrable)
      refine hbase_on.mono'
        ((hX_s.stronglyMeasurable.mul hg_meas_s).aestronglyMeasurable.congr h_eq_Ioc.symm)
        ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun s hs ↦ ?_))
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (net.propensity_nonneg k _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hΦ_bd k ω hYM hYN s hs) (net.propensity_nonneg k _)
    exact le_trans (le_abs_self _) (intervalIntegral_propensity_mul_abs_le htraj k ha hab
      (hY_nn ω) (fun s ↦ |Φ k s ω|) h1_ii fun s hs ↦ by
        rw [abs_abs]; exact hΦ_bd k ω hYM hYN s hs)
  have hcomp_zero : ∀ k : Fin M, ∫ ω, compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω)) (Φ k · ω) a b ∂(P x) = 0 := fun k ↦
    hproc.integral_compensated_Ioc_eq_zero x k ha hab le_rfl (Φ k)
      (hΦ_spd k) (hΦ_meas k) (hΦ_count k) (hΦ_int k)
  have hcomp_int : ∀ k : Fin M, Integrable (fun ω ↦ compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω)) (Φ k · ω) a b) (P x) := fun k ↦ by
    have hc_aesm := aesm_countingIntegral_of_tendsto_left hproc_b x k hab (fun s ω ↦ Φ k s ω)
      (hΦ_eval_aesm k) (hΦ_left_ae k)
    have hi_aesm : AEStronglyMeasurable (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) *
        Φ k s ω) (P x) := by
      have h1 := aesm_state_comp hproc.measurable_state (fun y _ ↦ net.propensity k y)
        (fun _ ↦ measurable_const) (μ := volume.restrict (Set.Ioc a b)) (ν := P x)
      have hle_m : ((volume.restrict (Set.Ioc a b)).prod (P x)) ≤
          ((volume.restrict (Set.Ioc 0 b)).prod (P x)) :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc ha le_rfl) le_rfl) le_rfl
      have heq_int : (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * Φ k s ω) =
          fun ω ↦ ∫ s, net.propensity k (X s ω) * Φ k s ω ∂(volume.restrict (Set.Ioc a b)) := by
        ext ω; exact intervalIntegral.integral_of_le hab
      rw [heq_int]; exact (h1.mul ((hΦ_meas k).mono_measure hle_m)).prod_swap.integral_prod_right'
    have h_aesm : AEStronglyMeasurable (fun ω ↦ compensatedIntegral (R k · ω)
        (fun s ↦ net.propensity k (X s ω)) (Φ k · ω) a b) (P x) := by
      have heq_sub : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
            (Φ k · ω) a b) =
          (fun ω ↦ countingIntegral (R k · ω) (Φ k · ω) a b) -
          (fun ω ↦ ∫ s in a..b, net.propensity k (X s ω) * Φ k s ω) := by
        ext ω; exact compensatedIntegral_apply _ _ _ _ _
      rw [heq_sub]; exact hc_aesm.sub hi_aesm
    refine ((hΦ_count k).add (hΦ_int k)).mono' h_aesm
      ((hproc.ae_trajectory x).mono fun ω htraj ↦ ?_)
    rw [Real.norm_eq_abs, compensatedIntegral_apply]
    have hc_le := (countingIntegral_abs_le_nonneg (htraj.count_mono k) (Φ k · ω) a b).1
    have hi_le : |∫ s in a..b, net.propensity k (X s ω) * Φ k s ω| ≤
        ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω| := by
      calc |∫ s in a..b, net.propensity k (X s ω) * Φ k s ω|
          ≤ ∫ s in a..b, |net.propensity k (X s ω) * Φ k s ω| := by
            rw [← Real.norm_eq_abs]; exact intervalIntegral.norm_integral_le_integral_norm hab
        _ = ∫ s in a..b, net.propensity k (X s ω) * |Φ k s ω| := by
            refine intervalIntegral.integral_congr fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (net.propensity_nonneg k _)]
    exact (abs_sub _ _).trans (add_le_add hc_le hi_le)
  have hpath : (fun ω ↦ M_val ω * N_val ω) =ᵐ[P x]
      fun ω ↦ (∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s) +
        ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (Φ k · ω) a b := by
    refine (hproc.ae_trajectory x).mono fun ω htraj ↦ ?_
    have hpm := pathwise_compensated_mul_eq (htraj.toOn b) ha hab le_rfl
      (fun _ _ ↦ continuousOn_const.integrableOn_Icc) H G hH_cont hG_cont
    dsimp only at hpm; change M_val ω * N_val ω = _; rw [hpm]; congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [compensatedIntegral_apply]
    have hc : countingIntegral (R k · ω) (fun s ↦
          (M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s +
            N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s +
            H k (rtcPreJumpState net x (R · · ω) s) s *
              G k (rtcPreJumpState net x (R · · ω) s) s)) a b =
        countingIntegral (R k · ω) (Φ k · ω) a b := by
      rw [countingIntegral_eq_sum_toFinset (htraj.count_mono k),
        countingIntegral_eq_sum_toFinset (htraj.count_mono k)]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Set.Finite.mem_toFinset] at hs; dsimp only [Φ]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hs.1.1.le, hs.1.2⟩).elim]
    have hi : (∫ s in a..b, net.propensity k (X s ω) *
          (M_left s ω * G k (rtcPreJumpState net x (R · · ω) s) s +
            N_left s ω * H k (rtcPreJumpState net x (R · · ω) s) s +
            H k (rtcPreJumpState net x (R · · ω) s) s *
              G k (rtcPreJumpState net x (R · · ω) s) s)) =
        ∫ s in a..b, net.propensity k (X s ω) * Φ k s ω := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hsI ↦ ?_)
      rw [Set.uIoc_of_le hab] at hsI; dsimp only [Φ]
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨hsI.1.le, hsI.2⟩).elim]
    rw [hc, hi]
  rw [integral_congr_ae hpath, integral_add h_drift_int
    (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hcomp_int k),
    integral_finsetSum Finset.univ fun k _ ↦ hcomp_int k]
  simp_rw [hcomp_zero, Finset.sum_const_zero, add_zero]

/-- `L²` isometry for sums of compensated stochastic jump integrals (`Brémaud 1981`, Ch. 3;
`eq:var_z`). -/
theorem IsReactionProcess.integral_compensated_sum_sq_eq {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B) :
    ∫ ω, (∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) ^ 2 ∂(P x) =
      ∫ ω, (∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * (H k (X s ω) s) ^ 2) ∂(P x) := by
  have hmul := hproc.integral_compensated_sum_mul_eq x ha hab H H hH_cont hH_cont hH_bdd hH_bdd
  dsimp only at hmul
  have hlhs : (fun ω ↦ (∑ k : Fin M, compensatedIntegral (R k · ω)
      (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) ^ 2) =
      fun ω ↦ (∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) *
      ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b := by
    ext ω; ring
  have hrhs : (fun ω ↦ ∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * (H k (X s ω) s) ^ 2) =
      fun ω ↦ ∫ s in a..b, ∑ k : Fin M,
        net.propensity k (X s ω) * H k (X s ω) s * H k (X s ω) s := by
    ext ω; congr 1; ext s; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hlhs, hrhs, hmul]

private lemma integral_compensated_sum_eq_zero {N M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B) :
    ∫ ω, (∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
      (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) ∂(P x) = 0 := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  obtain ⟨B, hB⟩ := hH_bdd
  have hterm : ∀ k : Fin M,
      Integrable (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) ∧
      ∫ ω, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b ∂(P x) = 0 := fun k ↦ by
    have hmeas : ∀ y, Measurable (fun s ↦ if s ∈ Set.Icc a b then H k y s else 0) := fun y ↦
      ContinuousOn.measurable_piecewise (hH_cont k y) continuousOn_const measurableSet_Icc
    have hB_trunc : ∀ y, ∀ s ∈ Set.Icc a b, |if s ∈ Set.Icc a b then H k y s else 0| ≤ B :=
      fun y s hs ↦ by rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim]; exact hB k y s hs
    have hcongr : (fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ if s ∈ Set.Icc a b then H k (rtcPreJumpState net x (R · · ω) s) s else 0) a b)
        =ᵐ[P x]
        fun ω ↦ compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
          (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b :=
      (hproc.ae_trajectory x).mono fun ω htraj ↦
        compensatedIntegral_ite_Icc_eq (htraj.count_mono k) hab _ _
    refine ⟨((memLp_compensatedIntegral_single hproc x k ha hab
      (fun y s ↦ if s ∈ Set.Icc a b then H k y s else 0) hmeas ⟨B, hB_trunc⟩).ae_eq
      hcongr).integrable (by norm_num), ?_⟩
    rw [← integral_congr_ae hcongr]
    exact hproc.integral_compensated_state_eq_zero x k ha hab
      (fun y s ↦ if s ∈ Set.Icc a b then H k y s else 0) hmeas ⟨B, hB_trunc⟩
  rw [integral_finsetSum Finset.univ fun k _ ↦ (hterm k).1]
  simp_rw [fun k ↦ (hterm k).2, Finset.sum_const_zero]

/-- Variance of a finite sum of compensated stochastic jump integrals equals the expected
integrated squared quadratic variation (`eq:var_z`, `eq:variance_cv`). -/
theorem IsReactionProcess.variance_compensatedIntegral_sum {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B) :
    ProbabilityTheory.variance (fun ω ↦ ∑ k : Fin M,
      compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) =
      ∫ ω, (∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * (H k (X s ω) s) ^ 2) ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hmem := hproc.memLp_compensatedIntegral_sum x ha hab H hH_cont hH_bdd
  have hmean := integral_compensated_sum_eq_zero hproc x ha hab H hH_cont hH_bdd
  rw [ProbabilityTheory.variance_eq_sub hmem]
  simp only [Pi.pow_apply, hmean, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  exact hproc.integral_compensated_sum_sq_eq x ha hab H hH_cont hH_bdd

/-- Covariance of two finite sums of compensated stochastic jump integrals equals the expected
integrated cross-quadratic variation (`eq:covar_x_z`, `eq:variance_cv`). -/
theorem IsReactionProcess.covariance_compensatedIntegral_sum {N M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {net : StochasticReactionNetwork N M} {P : (Fin N → ℕ) → Measure Ω}
    {X : ℝ → Ω → (Fin N → ℕ)} {R : Fin M → ℝ → Ω → ℕ}
    (hproc : IsReactionProcess net P X R) (x : Fin N → ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (H G : Fin M → (Fin N → ℕ) → ℝ → ℝ)
    (hH_cont : ∀ k y, ContinuousOn (H k y) (Set.Icc a b))
    (hG_cont : ∀ k y, ContinuousOn (G k y) (Set.Icc a b))
    (hH_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |H k y s| ≤ B)
    (hG_bdd : ∃ B : ℝ, ∀ k y, ∀ s ∈ Set.Icc a b, |G k y s| ≤ B) :
    ProbabilityTheory.covariance
      (fun ω ↦ ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ H k (rtcPreJumpState net x (R · · ω) s) s) a b)
      (fun ω ↦ ∑ k : Fin M, compensatedIntegral (R k · ω) (fun s ↦ net.propensity k (X s ω))
        (fun s ↦ G k (rtcPreJumpState net x (R · · ω) s) s) a b) (P x) =
      ∫ ω, (∫ s in a..b, ∑ k : Fin M, net.propensity k (X s ω) * H k (X s ω) s * G k (X s ω) s)
        ∂(P x) := by
  have : IsProbabilityMeasure (P x) := hproc.isProbabilityMeasure x
  have hmemH := hproc.memLp_compensatedIntegral_sum x ha hab H hH_cont hH_bdd
  have hmemG := hproc.memLp_compensatedIntegral_sum x ha hab G hG_cont hG_bdd
  have hmeanH := integral_compensated_sum_eq_zero hproc x ha hab H hH_cont hH_bdd
  have hmeanG := integral_compensated_sum_eq_zero hproc x ha hab G hG_cont hG_bdd
  rw [ProbabilityTheory.covariance_eq_sub hmemH hmemG]
  simp only [Pi.mul_apply, hmeanH, hmeanG, mul_zero, sub_zero]
  exact hproc.integral_compensated_sum_mul_eq x ha hab H G hH_cont hG_cont hH_bdd hG_bdd

end StochasticIntegralIsometry

end Papers.arxiv_2512_06294
