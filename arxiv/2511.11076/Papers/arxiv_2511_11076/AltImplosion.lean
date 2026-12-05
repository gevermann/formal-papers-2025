module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Pilipenko, Vadym Tkachenko,
   "Explosion and implosion of birth-and-death continuous-time random walks", arXiv:2511.11076,
   https://arxiv.org/abs/2511.11076. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11076.ScaleAndRecurrence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Alternative Implosion Definition, Kolmogorov 0–1 Law, and Trajectory Stabilization

Formalization of Definition `\ref{alt def of implosion}` (`AltImplodesFromInfty`), Kolmogorov's
zero-one law (`altImplosionTime_lt_top_zero_or_one`), non-implosion under transience
(`altImplosionTime_eq_top_of_summable`), equivalence with Definition 2.3 (`ImplodesFromInfty`),
and pointwise stabilization / compactified convergence `Z_n(t) → Z_∞(t)` (Remarks L479–486)
from Section 5.1 of Pilipenko and Tkachenko (`arXiv:2511.11076`).

## Main declarations

* `AltImplodesFromInfty`, `altImplodesFromInfty_def`.
* `altImplosionTime_eq_top_of_summable`, `altImplosionTime_lt_top_zero_or_one`,
  `implodesFromInfty_iff_altImplodesFromInfty`.
* `compactNatEmbed`, `compactNatDist`, `altLimitCtrwPath`,
  `joinedCtrwPath_stabilize_of_altImplosionTime_lt_top`,
  `tendsto_compactNatDist_joinedCtrwPath`, `ae_tendsto_compactNatDist_joinedCtrwPath`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Definition `\ref{alt def of implosion}` (lines 475–478).
* Remarks L479–486: Kolmogorov 0–1 law for `ρ_∞ = ∑_{k=1}^∞ θ_k < ∞` and path stabilization /
  convergence `Z_n → Z_∞` in `ℕ_0 ∪ {∞}`.

-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2511_11076

private lemma ennreal_tsum_eq_sum_add_tsum_add (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' k : ℕ, f k = (∑ k ∈ Finset.range N, f k) + ∑' k : ℕ, f (N + k) := by
  let e : ℕ ≃ ↥((Finset.range N : Set ℕ)ᶜ) :=
    { toFun := fun k ↦ ⟨N + k, by simp⟩
      invFun := fun k ↦ k.1 - N
      left_inv := fun k ↦ Nat.add_sub_cancel_left N k
      right_inv := fun k ↦ Subtype.ext (Nat.add_sub_cancel' (not_lt.mp (by simpa using k.2))) }
  have h := Equiv.tsum_eq e (fun x : ↥((Finset.range N : Set ℕ)ᶜ) ↦ f x.1)
  rw [← sum_add_tsum_compl (Finset.range N) f, ← h]; rfl

/-! ### 1. Alternative Definition of Implosion, Zero-One Law, and Equivalence -/

/-- Definition `\ref{alt def of implosion}`: the process implodes from infinity if
`ρ_∞ = ∑_{k=1}^∞ θ_k < ∞` almost surely under `altCtrwFamilyMeasure`. -/
def AltImplodesFromInfty (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) : Prop :=
  altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 1

lemma altImplodesFromInfty_def (p : ℕ → ℝ) (μPlus μMinus : ℕ → Measure ℝ) :
    AltImplodesFromInfty p μPlus μMinus =
      (altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 1) := (rfl)

/-- When `∑_{k=0}^∞ δ_k < ∞` (`Summable (scaleStep p)`), the process is transient and
`ρ_∞ = ∑_{k=1}^∞ θ_k = ∞` almost surely (`altCtrwFamilyMeasure {altImplosionTime < ⊤} = 0`). -/
theorem altImplosionTime_lt_top_measure_zero_of_summable
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : Summable (scaleStep p)) :
    altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 0 := by
  have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
  have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let θm (k : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ := canonicalCtrwHitTimeMeas k (ω (k + 1))
  have hmeas_θ (k : ℕ) : Measurable (θm k) :=
    (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1))
  have hcongr_set : μ {ω | altImplosionTime ω < ⊤} = μ {ω | ∑' k : ℕ, θm k ω < ⊤} :=
    measure_congr ((ae_altImplosionTime_eq_tsum_meas hp hμ).mono
      fun _ hω ↦ by simp [θm, hω])
  rw [hcongr_set]
  let u_inf : ℝ := ∑' j : ℕ, birthDeathScaleStep p j
  have hsum' : Summable (birthDeathScaleStep p) := (funext (scaleStep_def p)) ▸ hsum
  have hu_pos : ∀ k : ℕ, 0 < u_inf - birthDeathScale p k := fun k ↦ by
    rw [birthDeathScale_def]
    have hsp := Summable.sum_add_tsum_nat_add k hsum'
    have hpos_tail : 0 < ∑' i : ℕ, birthDeathScaleStep p (i + k) :=
      (hsum'.comp_injective (add_left_injective k)).tsum_pos
        (fun j ↦ (birthDeathScaleStep_pos hp.2 (j + k)).le) 0
        (by simpa using birthDeathScaleStep_pos hp.2 k)
    dsimp only [u_inf]; linarith
  have hu_inf_pos : 0 < u_inf := by simpa using hu_pos 0
  have hpk : ∀ k : ℕ, μ {ω | θm k ω < ⊤} ≤
      ENNReal.ofReal
        ((u_inf - birthDeathScale p (k + 1)) / (u_inf - birthDeathScale p k)) := by
    intro k
    change μ (θm k ⁻¹' Iio ⊤) ≤ _
    rw [← Measure.map_apply (hmeas_θ k) measurableSet_Iio,
      map_eval_infinitePi_hitTimeMeas p μPlus μMinus (k + 1) k,
      Measure.map_apply (measurable_canonicalCtrwHitTimeMeas k) measurableSet_Iio]
    change canonicalCtrwMeasure (Measure.dirac (k + 1)) p μPlus μMinus
      {w | canonicalCtrwHitTimeMeas k w < ⊤} ≤ _
    rw [canonicalCtrwMeasure_hitTimeMeas_lt_top]
    let PX_k := markovChainLaw (Measure.dirac (k + 1)) (birthDeathKernel p)
    have hae_nn : ∀ᵐ u ∂PX_k, IsNearestNeighborPath u := by
      rw [ae_iff]
      refine measure_mono_null (fun u hu ↦ ?_)
        (measure_iUnion_null (s := fun j : ℕ ↦
          {u : ℕ → ℕ | ¬(u (j + 1) = u j + 1 ∨ u (j + 1) + 1 = u j)}) fun j ↦ ?_)
      · rw [mem_ofPred_eq, isNearestNeighborPath_def] at hu
        simp only [not_forall, mem_iUnion, mem_ofPred_eq] at hu ⊢; exact hu
      · let B : Set (ℕ × ℕ) := {ab | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}
        have hstep : PX_k ((fun x : ℕ → ℕ ↦ (x j, x (j + 1))) ⁻¹' B) = 0 := by
          rw [← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
          dsimp only [PX_k]
          rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
            Measure.compProd_apply MeasurableSet.of_discrete]
          have hker : ∀ a : ℕ, birthDeathKernel p a (Prod.mk a ⁻¹' B) = 0 := fun a ↦ by
            rcases a with _ | m
            · rw [birthDeathKernel_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]
              simp [B]
            · obtain ⟨h0, h1⟩ := hp.2 (m + 1) (by omega)
              rw [birthDeathKernel_succ_of_nonneg_of_le_one h0.le h1.le,
                add_apply, smul_apply, smul_apply,
                Measure.dirac_apply' _ MeasurableSet.of_discrete,
                Measure.dirac_apply' _ MeasurableSet.of_discrete]
              simp [B]
          simp_rw [hker, lintegral_zero]
        exact hstep
    have hae_sub : {u : ℕ → ℕ | hittingAfter (fun j w ↦ w j) {k} 0 u ≠ ⊤} ≤ᵐ[PX_k]
        ⋃ m : ℕ, hitBeforeEvent ({k} : Set ℕ) {k + 2 + m} := by
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
          (κ := birthDeathKernel p) (k + 1), hae_nn] with u hu0 hnn hne
      simp only [mem_iUnion, mem_hitBeforeEvent_iff]
      cases hk : hittingAfter (fun j w ↦ w j) {k} 0 u with
      | top => exact absurd hk hne
      | coe n =>
        refine ⟨n, ?_⟩
        by_contra! hle
        obtain ⟨j, ⟨_, hjn⟩, hjR⟩ :=
          (hittingAfter_le_iff (u := fun j w ↦ w j) (ω := u) (s := {k + 2 + n})
            (n := 0) (i := n)).mp hle
        have hup := (isNearestNeighborPath_dist_le hnn (Nat.zero_le j)).1
        change u j ≤ u 0 + j at hup
        rw [hu0] at hup; simp at hjR; omega
    have hle_sup : PX_k {u | hittingAfter (fun j w ↦ w j) {k} 0 u ≠ ⊤} ≤
        ⨆ m : ℕ, PX_k (accumulate (fun m ↦ hitBeforeEvent ({k} : Set ℕ) {k + 2 + m}) m) := by
      rw [← measure_iUnion_eq_iSup_accumulate]; exact measure_mono_ae hae_sub
    have hacc_le : ∀ m : ℕ,
        PX_k (accumulate (fun r ↦ hitBeforeEvent ({k} : Set ℕ) {k + 2 + r}) m) ≤
          ENNReal.ofReal
            ((u_inf - birthDeathScale p (k + 1)) / (u_inf - birthDeathScale p k)) := by
      intro m
      have hsub_acc : accumulate (fun r ↦ hitBeforeEvent ({k} : Set ℕ) {k + 2 + r}) m ≤ᵐ[PX_k]
          hitBeforeEvent ({k} : Set ℕ) {k + 2 + m} := by
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
            (κ := birthDeathKernel p) (k + 1), hae_nn] with u hu0 hnn hu_acc
        rw [mem_accumulate] at hu_acc; obtain ⟨r, hrm, hr⟩ := hu_acc
        rw [mem_hitBeforeEvent_iff] at hr ⊢
        refine lt_of_lt_of_le hr ?_
        cases hR : hittingAfter (fun j w ↦ w j) {k + 2 + m} 0 u with
        | top => exact le_top
        | coe t =>
          obtain ⟨j₀, ⟨_, hj₀t⟩, hj₀R⟩ :=
            (hittingAfter_le_iff (u := fun j w ↦ w j) (ω := u) (s := {k + 2 + m})
              (n := 0) (i := t)).mp (by rw [hR])
          simp only [mem_singleton_iff] at hj₀R
          have hmid' : (k + 2 + m ≤ k + 2 + r ∧ k + 2 + r ≤ u 0) ∨
              (u 0 ≤ k + 2 + r ∧ k + 2 + r ≤ k + 2 + m) := by
            rw [hu0]; exact Or.inr ⟨by omega, by omega⟩
          obtain ⟨j, hjt, hj⟩ := nearestNeighbor_intermediate hnn hmid' hj₀R
          exact (hittingAfter_le_iff (u := fun j w ↦ w j) (ω := u) (s := {k + 2 + r})
            (n := 0) (i := t)).mpr ⟨j, ⟨Nat.zero_le _, hjt.trans hj₀t⟩, hj⟩
      refine (measure_mono_ae hsub_acc).trans ?_
      have hprob := birthDeathKernel_hitBeforeProb_left hp.1 hp.2 (by omega : k ≤ k + 1)
        (by omega : k + 1 ≤ k + 2 + m) (by omega : k < k + 2 + m)
      rw [Kernel.hitBeforeProb_def] at hprob
      have heq_enn : PX_k (hitBeforeEvent {k} {k + 2 + m}) =
          ENNReal.ofReal ((birthDeathScale p (k + 2 + m) - birthDeathScale p (k + 1)) /
            (birthDeathScale p (k + 2 + m) - birthDeathScale p k)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top PX_k _), ← hprob]; rfl
      rw [heq_enn, ENNReal.ofReal_le_ofReal_iff (div_nonneg (hu_pos (k + 1)).le (hu_pos k).le)]
      have hu_le : birthDeathScale p (k + 2 + m) ≤ u_inf := by
        rw [birthDeathScale_def]
        exact hsum.sum_le_tsum _ (fun j _ ↦ (birthDeathScaleStep_pos hp.2 j).le)
      have hd1 : 0 < birthDeathScale p (k + 2 + m) - birthDeathScale p k :=
        sub_pos.mpr (birthDeathScale_strictMono hp.2 (by omega))
      rw [div_le_div_iff₀ hd1 (hu_pos k)]
      have hstep_pos : 0 ≤ birthDeathScale p (k + 1) - birthDeathScale p k :=
        sub_nonneg.mpr ((birthDeathScale_strictMono hp.2).monotone (by omega))
      nlinarith
    exact hle_sup.trans (iSup_le hacc_le)
  have hind_seq : iIndepFun (fun k ω ↦ θm k ω) μ :=
    ((iIndepFun_altCtrwFamily p μPlus μMinus).comp
      (fun m w ↦ canonicalCtrwHitTimeMeas (m - 1) w)
      (fun m ↦ measurable_canonicalCtrwHitTimeMeas (m - 1))).precomp
      (g := fun k : ℕ ↦ k + 1) (fun a b hab ↦ by dsimp only at hab; omega)
  have hbound : ∀ M : ℕ, μ {ω | ∑' k : ℕ, θm k ω < ⊤} ≤
      ENNReal.ofReal ((u_inf - birthDeathScale p M) / u_inf) := by
    intro M
    have htel : (∏ k ∈ Finset.range M,
        ((u_inf - birthDeathScale p (k + 1)) / (u_inf - birthDeathScale p k))) =
        (u_inf - birthDeathScale p M) / u_inf := by
      induction M with
      | zero => simp [birthDeathScale_zero, hu_inf_pos.ne']
      | succ R ihR =>
        rw [Finset.prod_range_succ, ihR]
        have h1 := (hu_pos R).ne'
        have h2 := hu_inf_pos.ne'
        field_simp
    have hsub : {ω : AltCtrwFamilySpace | ∑' k : ℕ, θm k ω < ⊤} ⊆
        ⋂ k ∈ Finset.range M, {ω | θm k ω < ⊤} := by
      intro ω hω; simp only [mem_iInter, mem_ofPred_eq] at hω ⊢; intro k hk
      rw [ennreal_tsum_eq_sum_add_tsum_add (fun j ↦ θm j ω) M, ENNReal.add_lt_top] at hω
      exact ENNReal.sum_lt_top.mp hω.1 k hk
    refine (measure_mono hsub).trans ?_
    change μ (⋂ i ∈ Finset.range M, (fun ω ↦ θm i ω) ⁻¹' Iio ⊤) ≤ _
    rw [hind_seq.measure_inter_preimage_eq_mul _ (fun k _ ↦ measurableSet_Iio)]
    refine (Finset.prod_le_prod fun k _ ↦ hpk k).trans ?_
    have hprod_ofReal : (∏ k ∈ Finset.range M,
        ENNReal.ofReal ((u_inf - birthDeathScale p (k + 1)) / (u_inf - birthDeathScale p k))) =
        ENNReal.ofReal (∏ k ∈ Finset.range M,
          ((u_inf - birthDeathScale p (k + 1)) / (u_inf - birthDeathScale p k))) :=
      (ENNReal.ofReal_prod_of_nonneg fun k _ ↦
        div_nonneg (hu_pos (k + 1)).le (hu_pos k).le).symm
    rw [hprod_ofReal, htel]
  have htend : Tendsto (fun M : ℕ ↦ ENNReal.ofReal ((u_inf - birthDeathScale p M) / u_inf))
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    rw [← ENNReal.ofReal_zero]; refine ENNReal.tendsto_ofReal ?_
    have hlim : Tendsto (fun M : ℕ ↦ (u_inf - birthDeathScale p M) / u_inf)
        atTop (𝓝 ((u_inf - u_inf) / u_inf)) := by
      simp_rw [birthDeathScale_def]
      exact (tendsto_const_nhds.sub hsum.tendsto_sum_tsum_nat).div_const u_inf
    simpa using hlim
  exact le_antisymm (ge_of_tendsto' htend hbound) bot_le

/-- Kolmogorov's zero-one law for `ρ_∞ = ∑_{k=1}^∞ θ_k < ∞` (Remark L479–481). -/
theorem altImplosionTime_lt_top_zero_or_one
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 0 ∨
      altCtrwFamilyMeasure p μPlus μMinus {ω | altImplosionTime ω < ⊤} = 1 := by
  by_cases hsum : Summable (scaleStep p)
  · exact Or.inl (altImplosionTime_lt_top_measure_zero_of_summable hp hμ hsum)
  · have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
    have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
    let μ := altCtrwFamilyMeasure p μPlus μMinus
    let θm (k : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ := canonicalCtrwHitTimeMeas k (ω (k + 1))
    have hmeas_θ (k : ℕ) : Measurable (θm k) :=
      (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1))
    have hcongr_set : μ {ω | altImplosionTime ω < ⊤} = μ {ω | ∑' k : ℕ, θm k ω < ⊤} :=
      measure_congr ((ae_altImplosionTime_eq_tsum_meas hp hμ).mono
        fun _ hω ↦ by simp [θm, hω])
    rw [hcongr_set]
    refine measure_tsum_iIndep_lt_top_zero_or_one (fun k ↦ measurable_pi_apply (k + 1))
      ((iIndepFun_altCtrwFamily p μPlus μMinus).precomp (g := fun k : ℕ ↦ k + 1)
        (fun a b hab ↦ by dsimp only at hab; omega))
      measurable_canonicalCtrwHitTimeMeas (fun N ↦ ?_)
    have hrec :=
      birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable hp.1 hp.2 hsum N (N + 1)
    change μ (θm N ⁻¹' {⊤}) = 0
    rw [← Measure.map_apply (hmeas_θ N) (measurableSet_singleton ⊤),
      map_eval_infinitePi_hitTimeMeas p μPlus μMinus (N + 1) N,
      Measure.map_apply (measurable_canonicalCtrwHitTimeMeas N) (measurableSet_singleton ⊤)]
    change canonicalCtrwMeasure (Measure.dirac (N + 1)) p μPlus μMinus
      {w | canonicalCtrwHitTimeMeas N w = ⊤} = 0
    have hc : {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {N} 0 u = ⊤} =
        {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {N} 0 u ≠ ⊤}ᶜ := by ext u; simp
    rw [canonicalCtrwMeasure_hitTimeMeas_eq_top, hc,
      prob_compl_eq_zero_iff
        (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
    exact hrec

/-- Equivalence between Definition 2.3 (`ImplodesFromInfty`) and Definition
`\ref{alt def of implosion}` (`AltImplodesFromInfty`). -/
theorem implodesFromInfty_iff_altImplodesFromInfty
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    ImplodesFromInfty p μPlus μMinus ↔ AltImplodesFromInfty p μPlus μMinus := by
  have : ∀ i, IsProbabilityMeasure (μPlus i) := hμ.1
  have : ∀ i, IsProbabilityMeasure (μMinus i) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let S (n : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ := ∑ k ∈ Finset.range n, downwardHitTime (k + 1) ω
  have hlaw_real (C : ℝ) (i : ℕ) :
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} =
      μ.real {ω | ENNReal.ofReal C < S i ω} := by
    have hmeas_sum : AEMeasurable (S i) μ := by
      induction i with
      | zero => exact aemeasurable_const
      | succ r ih =>
        have hstep : (fun ω ↦ S (r + 1) ω) = fun ω ↦ S r ω + downwardHitTime (r + 1) ω :=
          funext fun ω ↦ Finset.sum_range_succ _ r
        change AEMeasurable (fun ω ↦ S (r + 1) ω) μ; rw [hstep]
        exact ih.add (((measurable_canonicalCtrwHitTimeMeas r).comp
          (measurable_pi_apply (r + 1))).aemeasurable.congr
          ((ae_eval_infinitePi_hitTime_eq_meas hp hμ (r + 1) r).symm.trans
            (Eventually.of_forall fun _ ↦ (downwardHitTime_def _ _).symm)))
    have hm := map_sum_downwardHitTime_eq hp hμ i
    have hae_i : AEMeasurable (canonicalCtrwHitTime 0)
        (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus) :=
      (measurable_canonicalCtrwHitTimeMeas 0).aemeasurable.congr
        ((ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac i)).mono fun _ hw ↦ (hw 0).symm)
    have hset_eq : (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω} = μ {ω | ENNReal.ofReal C < S i ω} := by
      change (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus)
        (canonicalCtrwHitTime 0 ⁻¹' Ioi (ENNReal.ofReal C)) = μ (S i ⁻¹' Ioi (ENNReal.ofReal C))
      rw [← Measure.map_apply_of_aemeasurable hae_i measurableSet_Ioi, ← hm,
        Measure.map_apply_of_aemeasurable hmeas_sum measurableSet_Ioi]
    simp [Measure.real, hset_eq]
  have hsup_eq (C : ℝ) :
      (⨆ i : ℕ, (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).real
        {ω | ENNReal.ofReal C < canonicalCtrwHitTime 0 ω}) =
      μ.real {ω | ENNReal.ofReal C < altImplosionTime ω} := by
    simp_rw [hlaw_real C]
    have hmono : Monotone fun i : ℕ ↦ {ω : AltCtrwFamilySpace | ENNReal.ofReal C < S i ω} :=
      fun a b hab ω hω ↦
        lt_of_lt_of_le (show ENNReal.ofReal C < S a ω from hω)
          (Finset.sum_le_sum_of_subset (Finset.range_mono hab))
    have hunion : (⋃ i : ℕ, {ω : AltCtrwFamilySpace | ENNReal.ofReal C < S i ω}) =
        {ω | ENNReal.ofReal C < altImplosionTime ω} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, altImplosionTime_def, ENNReal.tsum_eq_iSup_nat,
        lt_iSup_iff]; rfl
    have hmeas_union : μ {ω | ENNReal.ofReal C < altImplosionTime ω} =
        ⨆ i : ℕ, μ {ω | ENNReal.ofReal C < S i ω} := by rw [← hunion, hmono.measure_iUnion]
    simp only [Measure.real, hmeas_union]
    rw [← ENNReal.toReal_iSup fun i ↦ measure_ne_top μ _]
  have hae_tsum := ae_altImplosionTime_eq_tsum_meas hp hμ
  have hmeas_tsum : Measurable fun ω : AltCtrwFamilySpace ↦
      ∑' k : ℕ, canonicalCtrwHitTimeMeas k (ω (k + 1)) :=
    Measurable.tsum fun k ↦
      (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1))
  have htend_lim : Tendsto (fun C : ℝ ↦ μ.real {ω | ENNReal.ofReal C < altImplosionTime ω})
      atTop (𝓝 (μ.real {ω | altImplosionTime ω = ⊤})) := by
    have hanti : Antitone fun n : ℕ ↦
        {ω : AltCtrwFamilySpace | ENNReal.ofReal (n : ℝ) < altImplosionTime ω} := fun a b hab ω hω ↦
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (Nat.cast_le.mpr hab)) hω
    have hinter :
        (⋂ n : ℕ, {ω : AltCtrwFamilySpace | ENNReal.ofReal (n : ℝ) < altImplosionTime ω}) =
        {ω | altImplosionTime ω = ⊤} := by
      ext ω; simp only [mem_iInter, mem_ofPred_eq]
      refine ⟨fun hall ↦ ?_, fun htop n ↦ htop ▸ ENNReal.ofReal_lt_top⟩
      by_contra hne
      obtain ⟨n, hn⟩ := exists_nat_gt (altImplosionTime ω).toReal
      have hle : altImplosionTime ω ≤ ENNReal.ofReal (n : ℝ) := by
        rw [← ENNReal.ofReal_toReal hne]; exact ENNReal.ofReal_le_ofReal hn.le
      exact not_lt_of_ge hle (hall n)
    have hnull : ∀ n : ℕ,
        NullMeasurableSet
          {ω : AltCtrwFamilySpace | ENNReal.ofReal (n : ℝ) < altImplosionTime ω} μ :=
      fun n ↦ (hmeas_tsum measurableSet_Ioi).nullMeasurableSet.congr
        (hae_tsum.mono fun ω hω ↦ by
          change ENNReal.ofReal (n : ℝ) < ∑' k, canonicalCtrwHitTimeMeas k (ω (k + 1)) ↔
            ENNReal.ofReal (n : ℝ) < altImplosionTime ω
          rw [hω])
    have hinf_eq : μ {ω | altImplosionTime ω = ⊤} =
        ⨅ n : ℕ, μ {ω | ENNReal.ofReal (n : ℝ) < altImplosionTime ω} := by
      rw [← hinter, hanti.measure_iInter hnull ⟨0, by simp⟩]
    have htend_nat : Tendsto (fun n : ℕ ↦ μ.real {ω | ENNReal.ofReal (n : ℝ) < altImplosionTime ω})
        atTop (𝓝 (μ.real {ω | altImplosionTime ω = ⊤})) := by
      simp only [Measure.real, hinf_eq]
      exact (ENNReal.continuousAt_toReal
        (ne_top_of_le_ne_top (measure_ne_top μ _)
          (iInf_le (fun n : ℕ ↦
            μ {ω | ENNReal.ofReal (n : ℝ) < altImplosionTime ω}) 0))).tendsto.comp
        (tendsto_atTop_iInf fun _ _ (hab : _ ≤ _) ↦ measure_mono (hanti hab))
    have hanti_real : Antitone fun C : ℝ ↦ μ.real {ω | ENNReal.ofReal C < altImplosionTime ω} :=
      fun C₁ C₂ hC ↦ ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono fun ω hω ↦ lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hC) hω)
    rw [Metric.tendsto_atTop] at htend_nat ⊢; intro ε hε
    obtain ⟨N, hN⟩ := htend_nat ε hε
    refine ⟨(N : ℝ), fun C hCN ↦ ?_⟩
    obtain ⟨M, hCM⟩ := exists_nat_ge C
    have hle1 : μ.real {ω | ENNReal.ofReal (M : ℝ) < altImplosionTime ω} ≤
        μ.real {ω | ENNReal.ofReal C < altImplosionTime ω} := hanti_real hCM
    have hle2 : μ.real {ω | ENNReal.ofReal C < altImplosionTime ω} ≤
        μ.real {ω | ENNReal.ofReal (N : ℝ) < altImplosionTime ω} := hanti_real hCN
    have hNM : N ≤ M := Nat.cast_le.mp (hCN.trans hCM)
    have hdN := hN N le_rfl
    have hdM := hN M hNM
    rw [Real.dist_eq, abs_lt] at hdN hdM ⊢
    exact ⟨by linarith, by linarith⟩
  rw [implodesFromInfty_iff, altImplodesFromInfty_def]
  simp_rw [hsup_eq]
  have hnull_meas : NullMeasurableSet {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤} μ :=
    (hmeas_tsum measurableSet_Iio).nullMeasurableSet.congr
      (hae_tsum.mono fun ω hω ↦ by
        change ∑' k, canonicalCtrwHitTimeMeas k (ω (k + 1)) < ⊤ ↔ altImplosionTime ω < ⊤
        rw [hω])
  have hiff_top : μ.real {ω | altImplosionTime ω = ⊤} = 0 ↔
      μ {ω | altImplosionTime ω < ⊤} = 1 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top μ _)]
    refine ⟨fun h0 ↦ (mem_ae_iff_prob_eq_one₀ hnull_meas).mp (ae_iff.mpr ?_), fun h1 ↦ ?_⟩
    · have hc : {a : AltCtrwFamilySpace | ¬altImplosionTime a < ⊤} =
          {ω | altImplosionTime ω = ⊤} := by ext ω; simp
      rwa [hc]
    · obtain ⟨T, hT, hST⟩ := hnull_meas
      rw [measure_congr hST] at h1
      have hc : {ω : AltCtrwFamilySpace | altImplosionTime ω = ⊤} =ᵐ[μ] Tᶜ :=
        hST.mono fun ω hω ↦ by simp [← hω]
      rw [measure_congr hc, prob_compl_eq_zero_iff hT]; exact h1
  exact ⟨fun h0 ↦ hiff_top.mp (tendsto_nhds_unique htend_lim h0),
    fun h1 ↦ by rw [← hiff_top.mpr h1]; exact htend_lim⟩

/-! ### 2. Compactification Metric and Path Stabilization (Remarks L483–486) -/

/-- Embedding `ℕ_0 ∪ {∞} → ℝ` sending `n ↦ arctan n` and `∞ ↦ π / 2`. -/
noncomputable def compactNatEmbed : WithTop ℕ → ℝ
  | ⊤ => Real.pi / 2
  | (n : ℕ) => Real.arctan (n : ℝ)

/-- Compactification metric `d(i, j) = |arctan i - arctan j|` on `WithTop ℕ` (Remark L483–486). -/
noncomputable def compactNatDist (i j : WithTop ℕ) : ℝ :=
  |compactNatEmbed i - compactNatEmbed j|

lemma compactNatDist_def (i j : WithTop ℕ) :
    compactNatDist i j = |compactNatEmbed i - compactNatEmbed j| := (rfl)

lemma compactNatDist_nonneg (i j : WithTop ℕ) : 0 ≤ compactNatDist i j := abs_nonneg _

@[simp]
lemma compactNatDist_self (i : WithTop ℕ) : compactNatDist i i = 0 := by simp [compactNatDist_def]

lemma compactNatDist_symm (i j : WithTop ℕ) : compactNatDist i j = compactNatDist j i :=
  abs_sub_comm _ _

lemma compactNatDist_triangle (i j k : WithTop ℕ) :
    compactNatDist i k ≤ compactNatDist i j + compactNatDist j k := abs_sub_le _ _ _

@[simp]
lemma compactNatDist_eq_zero_iff (i j : WithTop ℕ) : compactNatDist i j = 0 ↔ i = j := by
  rw [compactNatDist_def, abs_eq_zero, sub_eq_zero]
  cases i with
  | top =>
    cases j with
    | top => simp
    | coe n =>
      simp only [compactNatEmbed, WithTop.top_ne_coe, iff_false]
      exact (Real.arctan_lt_pi_div_two (n : ℝ)).ne'
  | coe m =>
    cases j with
    | top =>
      simp only [compactNatEmbed, WithTop.coe_ne_top, iff_false]
      exact (Real.arctan_lt_pi_div_two (m : ℝ)).ne
    | coe n =>
      simp only [compactNatEmbed, WithTop.coe_inj]
      exact ⟨fun h ↦ Nat.cast_injective (Real.arctan_injective h), fun h ↦ by rw [h]⟩

lemma compactNatDist_coe_top (n : ℕ) :
    compactNatDist (n : WithTop ℕ) ⊤ = Real.pi / 2 - Real.arctan (n : ℝ) := by
  rw [compactNatDist_def]
  change |Real.arctan (n : ℝ) - Real.pi / 2| = _
  exact (abs_sub_comm _ _).trans (abs_of_pos (sub_pos.mpr (Real.arctan_lt_pi_div_two (n : ℝ))))

private lemma ctrwPath_eventually_const_right {Ω : Type*} {X : ℕ → Ω → ℕ}
    {τPlus τMinus : ℕ → ℕ → Ω → ℝ} {ω : Ω}
    (hpos : ∀ i k : ℕ, 0 < τPlus i k ω ∧ 0 < τMinus i k ω) {s : ℝ} (hs : 0 ≤ s) :
    ∃ ε > 0, ∀ u ∈ Set.Ico s (s + ε),
      ctrwPath X τPlus τMinus u ω = ctrwPath X τPlus τMinus s ω := by
  by_cases hex : ∃ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ s ∧
      s < ctrwJumpTime X τPlus τMinus (k + 1) ω
  · obtain ⟨k, hk1, hk2⟩ := hex
    refine ⟨ctrwJumpTime X τPlus τMinus (k + 1) ω - s, sub_pos.mpr hk2, fun u hu ↦ ?_⟩
    rw [ctrwPath_of_mem_Ico hpos (hk1.trans hu.1) (by linarith [hu.2]),
      ctrwPath_of_mem_Ico hpos hk1 hk2]
  · push Not at hex
    have hall : ∀ k : ℕ, ctrwJumpTime X τPlus τMinus k ω ≤ s := fun k ↦ by
      induction k with
      | zero => simpa using hs
      | succ k ih => exact hex k ih
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    rw [ctrwPath_eq_top_of_forall_ge fun k ↦ (hall k).trans hu.1,
      ctrwPath_eq_top_of_forall_ge hall]

private lemma joinedCtrwPath_eventually_const_right (ω : AltCtrwFamilySpace)
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m)) :
    ∀ (N : ℕ) {s : ℝ}, 0 ≤ s →
      ∃ ε > 0, ∀ u ∈ Set.Ico s (s + ε), joinedCtrwPath N u ω = joinedCtrwPath N s ω
  | 0, s, hs => by
    simp_rw [joinedCtrwPath_zero, canonicalCtrwPath_def]
    exact ctrwPath_eventually_const_right (hpos 0) hs
  | N + 1, s, hs => by
    by_cases hlt : ENNReal.ofReal s < downwardHitTime (N + 1) ω
    · obtain ⟨ε₁, hε₁, hconst⟩ := ctrwPath_eventually_const_right (hpos (N + 1)) hs
      cases hθ : downwardHitTime (N + 1) ω with
      | top =>
        refine ⟨ε₁, hε₁, fun u hu ↦ ?_⟩
        rw [joinedCtrwPath_succ_of_lt (by rw [hθ]; exact ENNReal.ofReal_lt_top),
          joinedCtrwPath_succ_of_lt (by rw [hθ]; exact ENNReal.ofReal_lt_top)]
        exact hconst u hu
      | coe θ =>
        rw [hθ] at hlt
        have hlt_real : s < (θ : ℝ) := (ENNReal.ofReal_lt_coe_iff hs).mp hlt
        refine ⟨min ε₁ ((θ : ℝ) - s), lt_min hε₁ (sub_pos.mpr hlt_real), fun u hu ↦ ?_⟩
        have hu_lt : ENNReal.ofReal u < downwardHitTime (N + 1) ω := by
          rw [hθ]; exact (ENNReal.ofReal_lt_coe_iff (le_trans hs hu.1)).mpr
            (by linarith [hu.2, min_le_right ε₁ ((θ : ℝ) - s)])
        rw [joinedCtrwPath_succ_of_lt hu_lt, joinedCtrwPath_succ_of_lt (hθ ▸ hlt)]
        exact hconst u ⟨hu.1, hu.2.trans_le (add_le_add_right (min_le_left _ _) s)⟩
    · push Not at hlt
      have hθ_ne : downwardHitTime (N + 1) ω ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlt
      have hθ_real : (downwardHitTime (N + 1) ω).toReal ≤ s :=
        (ENNReal.toReal_le_toReal hθ_ne ENNReal.ofReal_ne_top).mpr hlt |>.trans_eq
          (ENNReal.toReal_ofReal hs)
      obtain ⟨ε, hε, hconst⟩ := joinedCtrwPath_eventually_const_right ω hpos N
        (sub_nonneg.mpr hθ_real)
      refine ⟨ε, hε, fun u hu ↦ ?_⟩
      have hu_ge : downwardHitTime (N + 1) ω ≤ ENNReal.ofReal u :=
        hlt.trans (ENNReal.ofReal_le_ofReal hu.1)
      rw [joinedCtrwPath_succ_of_le hu_ge, joinedCtrwPath_succ_of_le hlt]
      exact hconst (u - (downwardHitTime (N + 1) ω).toReal)
        ⟨sub_le_sub_right hu.1 _, by linarith [hu.2]⟩

/-- Limiting trajectory `Z_∞(t)` on `[0, ∞)` when `ρ_∞ < ∞` (Remark L483–486). -/
noncomputable def altLimitCtrwPath (t : ℝ) (ω : AltCtrwFamilySpace) : WithTop ℕ :=
  liminf (fun n : ℕ ↦ joinedCtrwPath n t ω) atTop

lemma altLimitCtrwPath_def (t : ℝ) (ω : AltCtrwFamilySpace) :
    altLimitCtrwPath t ω = liminf (fun n : ℕ ↦ joinedCtrwPath n t ω) atTop := (rfl)

/-- When `ρ_∞ < ∞` and jump durations are positive, `Z_n(t)` stabilizes in finite index for every
`t > 0` and converges pointwise to `altLimitCtrwPath t ω` in `compactNatDist` for all `t ≥ 0`. -/
theorem joinedCtrwPath_stabilize_of_altImplosionTime_lt_top {ω : AltCtrwFamilySpace}
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hfin : altImplosionTime ω < ⊤) {t : ℝ} (ht : 0 < t) :
    ∃ (N : ℕ) (v : WithTop ℕ), ∀ n ≥ N, joinedCtrwPath n t ω = v := by
  have htend_tail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (N + k + 1) ω) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (N + k + 1) ω) =
        fun N : ℕ ↦ ∑' k : ℕ, downwardHitTime (k + N + 1) ω :=
      funext fun N ↦ tsum_congr fun k ↦ by ring_nf
    rw [heq]; exact ENNReal.tendsto_sum_nat_add (fun k : ℕ ↦ downwardHitTime (k + 1) ω)
      (by rw [← altImplosionTime_def]; exact hfin.ne)
  obtain ⟨N, hN⟩ := (htend_tail.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr ht))).exists
  let tailN : ℝ≥0∞ := ∑' k : ℕ, downwardHitTime (N + k + 1) ω
  have htailN_ne : tailN ≠ ⊤ := ne_top_of_lt hN
  have htailN_real : tailN.toReal < t :=
    (ENNReal.toReal_lt_toReal htailN_ne ENNReal.ofReal_ne_top).mpr hN |>.trans_eq
      (ENNReal.toReal_ofReal ht.le)
  obtain ⟨ε, hε, hconst⟩ := joinedCtrwPath_eventually_const_right ω hpos N
    (sub_nonneg.mpr htailN_real.le)
  have hpart_eq : ∀ m : ℕ, downwardPartialSum (N + m) m ω =
      ∑ k ∈ Finset.range m, downwardHitTime (N + k + 1) ω := fun m ↦ by
    rw [downwardPartialSum_def,
      ← Finset.sum_range_reflect (fun k ↦ downwardHitTime (N + k + 1) ω) m]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (fun r ↦ downwardHitTime r ω)
      (by have := Finset.mem_range.mp hj; omega)
  have htend_part : Tendsto (fun m : ℕ ↦ (downwardPartialSum (N + m) m ω).toReal)
      atTop (𝓝 tailN.toReal) := by
    simp_rw [hpart_eq]
    exact (ENNReal.tendsto_toReal htailN_ne).comp
      (ENNReal.tendsto_nat_tsum (fun k ↦ downwardHitTime (N + k + 1) ω))
  obtain ⟨M, hM⟩ := (htend_part.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨N + M, joinedCtrwPath N (t - tailN.toReal) ω, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hpart_le_tail : downwardPartialSum (N + (M + m)) (M + m) ω ≤ tailN := by
    rw [hpart_eq]; exact sum_le_tsum _
  rw [Nat.add_assoc, joinedCtrwPath_add_eq_shift N (M + m) ht.le (hpart_le_tail.trans hN.le)]
  refine hconst _ ⟨?_, ?_⟩
  · have hreal_le : (downwardPartialSum (N + (M + m)) (M + m) ω).toReal ≤ tailN.toReal :=
      (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top htailN_ne hpart_le_tail) htailN_ne).mpr
        hpart_le_tail
    linarith
  · have hmono_part : (downwardPartialSum (N + M) M ω).toReal ≤
        (downwardPartialSum (N + (M + m)) (M + m) ω).toReal := by
      have hle_enn : downwardPartialSum (N + M) M ω ≤
          downwardPartialSum (N + (M + m)) (M + m) ω := by
        rw [hpart_eq, hpart_eq]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_right M m))
      exact (ENNReal.toReal_le_toReal
        (ne_top_of_le_ne_top htailN_ne (hle_enn.trans hpart_le_tail))
        (ne_top_of_le_ne_top htailN_ne hpart_le_tail)).mpr hle_enn
    have := hM; linarith

/-- Pointwise convergence `Z_n(t) → Z_∞(t)` in `compactNatDist` for all `t ≥ 0` when `ρ_∞ < ∞`
(Remark L483–486). -/
theorem tendsto_compactNatDist_joinedCtrwPath {ω : AltCtrwFamilySpace}
    (hinit : ∀ n : ℕ, (ω n).1 0 = n)
    (hpos : ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m))
    (hfin : altImplosionTime ω < ⊤) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ compactNatDist (joinedCtrwPath n t ω) (altLimitCtrwPath t ω))
      atTop (𝓝 0) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hzero : ∀ n : ℕ, joinedCtrwPath n 0 ω = (n : WithTop ℕ) := fun n ↦ by
      cases n with
      | zero =>
        rw [joinedCtrwPath_zero, canonicalCtrwPath_def]
        rw [ctrwPath_zero (hpos 0)]; exact congrArg Nat.cast (hinit 0)
      | succ n =>
        have hθ_pos : (0 : ℝ≥0∞) < downwardHitTime (n + 1) ω := by
          rw [downwardHitTime_def, canonicalCtrwHitTime_def]; simp only [Nat.add_sub_cancel]
          rw [ctrwHitTime_eq_jumpTime_chainHitStep (hpos (n + 1)) n]
          cases hcs : chainHitStep canonicalChain n (ω (n + 1)) with
          | top => exact ENNReal.zero_lt_top
          | coe m =>
            rw [ENNReal.ofReal_pos]
            rcases eq_or_ne m 0 with rfl | hm0
            · exfalso
              have hle : chainHitStep canonicalChain n (ω (n + 1)) ≤ (0 : WithTop ℕ) := hcs ▸ le_rfl
              rw [chainHitStep_canonicalChain_eq_hittingAfter] at hle
              obtain ⟨j, ⟨_, hj0⟩, hjn⟩ :=
                (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := (ω (n + 1)).1)
                  (s := {n}) (n := 0) (i := 0)).mp hle
              have : j = 0 := by omega
              subst this; simp [hinit (n + 1)] at hjn
            · exact (ctrwJumpTime_strictMono (hpos (n + 1))).lt_iff_lt.mpr (Nat.pos_of_ne_zero hm0)
        rw [joinedCtrwPath_succ_of_lt (by simpa using hθ_pos), canonicalCtrwPath_def]
        rw [ctrwPath_zero (hpos (n + 1))]
        exact congrArg Nat.cast (hinit (n + 1))
    have hlim0 : altLimitCtrwPath 0 ω = ⊤ := by
      rw [altLimitCtrwPath_def]; simp_rw [hzero]
      rw [liminf_eq_iSup_iInf_of_nat]
      refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
      cases a with
      | top => exact absurd ha (lt_irrefl _)
      | coe k =>
        refine lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)) ?_
        refine (le_iInf fun n : ℕ ↦ le_iInf fun (hkn : k + 1 ≤ n) ↦ Nat.cast_le.mpr hkn).trans ?_
        exact le_iSup (fun N : ℕ ↦ ⨅ n : ℕ, ⨅ (_ : N ≤ n), (n : WithTop ℕ)) (k + 1)
    rw [hlim0]; simp_rw [hzero, compactNatDist_coe_top]
    have harctan : Tendsto (fun n : ℕ ↦ Real.pi / 2 - Real.arctan (n : ℝ)) atTop
        (𝓝 (Real.pi / 2 - Real.pi / 2)) :=
      tendsto_const_nhds.sub
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          tendsto_natCast_atTop_atTop)
    simpa using harctan
  · obtain ⟨N, v, hstab⟩ := joinedCtrwPath_stabilize_of_altImplosionTime_lt_top hpos hfin ht_pos
    have hev : (fun n : ℕ ↦ joinedCtrwPath n t ω) =ᶠ[atTop] fun _ ↦ v :=
      eventually_atTop.mpr ⟨N, hstab⟩
    rw [altLimitCtrwPath_def, (liminf_congr hev).trans (liminf_const (f := atTop) v)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn; rw [hn, compactNatDist_self]

private lemma ae_altCtrwFamily_init
    (p : ℕ → ℝ) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus, ∀ n : ℕ, (ω n).1 0 = n := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro n
  have hmp := (measurePreserving_eval_infinitePi
    (fun m : ℕ ↦ canonicalCtrwMeasure (Measure.dirac m) p μPlus μMinus) n).quasiMeasurePreserving
  exact hmp.ae (ae_canonicalCtrw_eval_zero p μPlus μMinus n)

private lemma ae_altCtrwFamily_pos
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) :
    ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus,
      ∀ m i k : ℕ, 0 < canonicalTauPlus i k (ω m) ∧ 0 < canonicalTauMinus i k (ω m) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  rw [altCtrwFamilyMeasure_def, ae_all_iff]; intro m
  have hmp := (measurePreserving_eval_infinitePi
    (fun k : ℕ ↦ canonicalCtrwMeasure (Measure.dirac k) p μPlus μMinus)
      m).quasiMeasurePreserving
  exact hmp.ae
    ((ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac m)).mono fun _ h ↦ h.2)

/-- Almost-sure convergence `Z_n(t) → Z_∞(t)` for all `t ≥ 0` under `AltImplodesFromInfty`
(Remark L483–486). -/
theorem ae_tendsto_compactNatDist_joinedCtrwPath
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (himpl : AltImplodesFromInfty p μPlus μMinus) :
    ∀ᵐ ω ∂altCtrwFamilyMeasure p μPlus μMinus,
      ∀ t : ℝ, 0 ≤ t →
        Tendsto (fun n : ℕ ↦ compactNatDist (joinedCtrwPath n t ω) (altLimitCtrwPath t ω))
          atTop (𝓝 0) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  have hae_fin : ∀ᵐ ω ∂μ, altImplosionTime ω < ⊤ := by
    have hcompl : {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤}ᶜ =
        {ω | ¬altImplosionTime ω < ⊤} := rfl
    rw [ae_iff, ← hcompl]
    have hnull : NullMeasurableSet {ω : AltCtrwFamilySpace | altImplosionTime ω < ⊤} μ :=
      ((Measurable.tsum fun k : ℕ ↦
        (measurable_canonicalCtrwHitTimeMeas k).comp (measurable_pi_apply (k + 1)))
        measurableSet_Iio).nullMeasurableSet.congr
        ((ae_altImplosionTime_eq_tsum_meas hp hμ).mono fun ω hω ↦ by
          change ∑' k, canonicalCtrwHitTimeMeas k (ω (k + 1)) < ⊤ ↔ altImplosionTime ω < ⊤
          rw [hω])
    rw [prob_compl_eq_zero_iff₀ hnull]; exact himpl
  filter_upwards [ae_altCtrwFamily_init p hμ, ae_altCtrwFamily_pos hp hμ, hae_fin] with
    ω hinit hpos hfin t ht
  exact tendsto_compactNatDist_joinedCtrwPath hinit hpos hfin ht

end Papers.arxiv_2511_11076
