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

public import Papers.arxiv_2511_11076.HitTimeDecomposition
public import Papers.arxiv_2511_11076.SeriesCriteria

import TauCeti.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.ZeroOne
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Upward Hitting Decomposition, Canonical Scale, and Recurrence/Transience

Formalization of the upward hitting decomposition (`\ref{alt construction for mom of exp}`),
zero-one law for explosion, canonical scale function `u_i` (`\eqref{eqn: scale}`), two-barrier
exit probabilities (`\eqref{eqn: exit probabilities}`), recurrence/transience dichotomy, and
non-explosion under recurrence (`∑_{k=1}^∞ δ_k = ∞`) from Sections 5.1 and 5.2 of Pilipenko and
Tkachenko (`arXiv:2511.11076`).

## Main declarations

* `map_sum_upwardHitTime_eq`, `map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime`,
  `canonicalCtrwExplosionTime_lt_top_zero_or_one`.
* `canonicalScale`, `canonicalScale_strictMono`,
  `birthDeathKernel_hitBeforeProb_right_canonicalScale`,
  `birthDeathKernel_hitBeforeProb_left_canonicalScale`.
* `birthDeathKernel_recurrent_of_not_summable`, `canonicalCtrwHitTime_lt_top_of_not_summable`,
  `canonicalCtrwExplosionTime_eq_top_of_not_summable`,
  `birthDeathKernel_transient_of_summable`.

## Source correspondence

`Pilipenko-Tkachenko-arXiv.tex`:
* Remark `\ref{alt construction for mom of exp}` (lines 488–497): upward hitting decomposition
  `σ_∞ =^d ∑_{k=i}^∞ η_k` (correcting the printed `k = i + 1` lower index; see
  `README.md#formalization-notes`).
* Section 5.1–5.2 (`\eqref{eqn: scale}`–`\eqref{eqn: exit probabilities}`, lines 498–517):
  canonical scale `u_i`, two-barrier exit probabilities, recurrence iff `∑_{k=1}^∞ δ_k = ∞`,
  and non-explosion `σ_∞ = ∞` a.s. under recurrence.

## Formalization notes

See `README.md#formalization-notes` (Item 1): in Remark 5.4,
the printed lower index `k = i + 1` omits the first upward step `η_i = inf{t ≥ 0 | Y_i(t) = i + 1}`;
the exact identity `map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime` sums from `k = i`.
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

/-! ### 1. Upward Decomposition and Zero-One Law for Explosion -/

/-- Distributional identity for partial sums of upward hitting times `η_i + ... + η_{i+m-1}`
(Remark `\ref{alt construction for mom of exp}`). -/
theorem map_sum_upwardHitTime_eq
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i m : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map
        (fun ω ↦ ∑ k ∈ Finset.range m, upwardHitTime (i + k) ω) =
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).map
        (canonicalCtrwHitTime (i + m)) := by
  have h := map_sum_coord_hitTime_eq hp hμ (fun k ↦ i + k) m
    (fun a _ b _ hab ↦ by dsimp only at hab; omega)
    (Or.inr fun _ _ ↦ by omega)
  simpa [upwardHitTime_def, Nat.add_assoc] using h

private lemma ae_canonicalCtrwExplosionTime_eq_iSup
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    (∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus,
      Monotone fun m : ℕ ↦ canonicalCtrwHitTimeMeas (i + m) ω) ∧
    (canonicalCtrwExplosionTime =ᵐ[canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus]
      fun ω ↦ ⨆ m : ℕ, canonicalCtrwHitTimeMeas (i + m) ω) := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  have hmono : ∀ᵐ ω ∂canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus,
      Monotone fun m : ℕ ↦ canonicalCtrwHitTimeMeas (i + m) ω := by
    filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i),
      ae_canonicalCtrw_eval_zero p μPlus μMinus i,
      ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac i)] with ω ⟨hnn, hpos⟩ hx0 hhit_eq
    intro a b hab; dsimp only; rw [← hhit_eq (i + a), ← hhit_eq (i + b)]
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k hak ih =>
      refine ih.trans ?_; rw [canonicalCtrwHitTime_def, canonicalCtrwHitTime_def]
      rw [← Nat.add_assoc, ctrwHitTime_eq_jumpTime_chainHitStep hpos (i + k),
        ctrwHitTime_eq_jumpTime_chainHitStep hpos (i + k + 1)]
      have hstep := chainHitStep_mono_of_ge_zero (X := canonicalChain) (ω := ω) hnn
        (by change ω.1 0 ≤ i + k; omega)
      cases hk1 : chainHitStep canonicalChain (i + k + 1) ω with
      | top => simp
      | coe m1 =>
        rw [hk1] at hstep
        cases hk0 : chainHitStep canonicalChain (i + k) ω with
        | top => rw [hk0] at hstep; exact absurd hstep (not_le_of_gt (WithTop.coe_lt_top m1))
        | coe m0 =>
          rw [hk0] at hstep
          exact ENNReal.ofReal_le_ofReal
            ((ctrwJumpTime_strictMono hpos).monotone (Nat.cast_le.mp hstep))
  refine ⟨hmono, ?_⟩
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i),
    ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac i), hmono] with
    ω ⟨hnn, hpos⟩ hhit_eq hm
  have hadd : Tendsto (fun m : ℕ ↦ i + m) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat i
  have htend_shift : Tendsto (fun m : ℕ ↦ canonicalCtrwHitTime (i + m) ω) atTop
      (𝓝 (canonicalCtrwExplosionTime ω)) :=
    (tendsto_ctrwHitTime_ctrwExplosionTime hnn hpos (ω := ω)).comp hadd
  exact tendsto_nhds_unique (htend_shift.congr fun m ↦ hhit_eq (i + m)) (tendsto_atTop_iSup hm)

private lemma ae_tsum_upwardHitTime_eq_meas
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    (fun ω : AltCtrwFamilySpace ↦ ∑' k : ℕ, upwardHitTime (i + k) ω) =ᵐ[
      altCtrwFamilyMeasure p μPlus μMinus]
      fun ω ↦ ∑' k : ℕ, canonicalCtrwHitTimeMeas (i + k + 1) (ω (i + k)) := by
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun ω (hω : _ ≠ _) ↦ ?_) (measure_iUnion_null fun k ↦
    ae_iff.mp (ae_eval_infinitePi_hitTime_eq_meas hp hμ (i + k) (i + k + 1)))
  by_contra hall
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hall
  simp_rw [upwardHitTime_def] at hω
  exact hω (tsum_congr hall)

/-- Upward decomposition of the moment of explosion
(Remark `\ref{alt construction for mom of exp}`): `σ_∞` under `P_i` has the same law as
`∑_{k=0}^∞ η_{i+k}` under `altCtrwFamilyMeasure`. -/
theorem map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    (altCtrwFamilyMeasure p μPlus μMinus).map (fun ω ↦ ∑' k : ℕ, upwardHitTime (i + k) ω) =
      (canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus).map canonicalCtrwExplosionTime := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  let ηm (k : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ := canonicalCtrwHitTimeMeas (k + 1) (ω k)
  have hmeas_η (k : ℕ) : Measurable (ηm k) :=
    (measurable_canonicalCtrwHitTimeMeas (k + 1)).comp (measurable_pi_apply k)
  let expMeas (ω : CanonicalCtrwSpace) : ℝ≥0∞ := ⨆ m : ℕ, canonicalCtrwHitTimeMeas (i + m) ω
  have hmeas_exp : Measurable expMeas :=
    Measurable.iSup fun m ↦ measurable_canonicalCtrwHitTimeMeas (i + m)
  obtain ⟨hae_mono, hae_exp⟩ := ae_canonicalCtrwExplosionTime_eq_iSup hp hμ i
  rw [Measure.map_congr (ae_tsum_upwardHitTime_eq_meas hp hμ i), Measure.map_congr hae_exp]
  have hmeas_tsum : Measurable fun ω : AltCtrwFamilySpace ↦ ∑' k : ℕ, ηm (i + k) ω :=
    Measurable.tsum fun k : ℕ ↦ hmeas_η (i + k)
  have : IsProbabilityMeasure (μ.map fun ω ↦ ∑' k : ℕ, ηm (i + k) ω) :=
    ⟨by rw [Measure.map_apply hmeas_tsum MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (Pi.map expMeas) :=
    ⟨by rw [Measure.map_apply hmeas_exp MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine ext_of_generate_finite (Set.range Set.Ioi)
    (borel_eq_generateFrom_Ioi ℝ≥0∞) isPiSystem_Ioi (fun s hs ↦ ?_) (by simp)
  obtain ⟨c, rfl⟩ := hs
  rw [Measure.map_apply hmeas_tsum measurableSet_Ioi, Measure.map_apply hmeas_exp measurableSet_Ioi]
  have hunion1 : (⋃ m : ℕ, {ω : AltCtrwFamilySpace | c < ∑ k ∈ Finset.range m, ηm (i + k) ω}) =
      {ω | c < ∑' k : ℕ, ηm (i + k) ω} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq, ENNReal.tsum_eq_iSup_nat, lt_iSup_iff]
  have hunion2 : (⋃ m : ℕ, {ω : CanonicalCtrwSpace | c < canonicalCtrwHitTimeMeas (i + m) ω}) =
      {ω | c < expMeas ω} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq, expMeas, lt_iSup_iff]
  change μ {ω | c < ∑' k : ℕ, ηm (i + k) ω} = Pi {ω | c < expMeas ω}
  rw [← hunion1, ← hunion2, measure_iUnion_eq_iSup_accumulate, measure_iUnion_eq_iSup_accumulate]
  have hae_sum_all : ∀ r : ℕ, (fun ω ↦ ∑ k ∈ Finset.range r, upwardHitTime (i + k) ω) =ᵐ[μ]
      fun ω ↦ ∑ k ∈ Finset.range r, ηm (i + k) ω := fun r ↦ by
    induction r with
    | zero => exact Filter.Eventually.of_forall fun _ ↦ rfl
    | succ r ih =>
      filter_upwards [ih, ae_eval_infinitePi_hitTime_eq_meas hp hμ (i + r) (i + r + 1)] with ω h1 h2
      rw [Finset.sum_range_succ, Finset.sum_range_succ, h1]
      exact congrArg _ (by rw [upwardHitTime_def]; exact h2)
  refine iSup_congr fun m ↦ ?_
  have hacc1 :
      accumulate (fun r ↦ {ω : AltCtrwFamilySpace | c < ∑ k ∈ Finset.range r, ηm (i + k) ω}) m =
      {ω | c < ∑ k ∈ Finset.range m, ηm (i + k) ω} := by
    ext ω; simp only [mem_accumulate, mem_ofPred_eq]
    exact ⟨fun ⟨r, hrm, hr⟩ ↦
        lt_of_lt_of_le hr (Finset.sum_le_sum_of_subset (Finset.range_mono hrm)),
      fun hm ↦ ⟨m, le_rfl, hm⟩⟩
  have hacc2 :
      accumulate (fun r ↦ {ω : CanonicalCtrwSpace | c < canonicalCtrwHitTimeMeas (i + r) ω}) m
      =ᵐ[Pi] {ω | c < canonicalCtrwHitTimeMeas (i + m) ω} := by
    filter_upwards [hae_mono] with ω hmono
    simp only [mem_accumulate, mem_ofPred_eq]
    exact ⟨fun ⟨r, hrm, hr⟩ ↦ lt_of_lt_of_le hr (hmono hrm), fun hm ↦ ⟨m, le_rfl, hm⟩⟩
  rw [hacc1, measure_congr hacc2]
  have hstep_m := map_sum_upwardHitTime_eq hp hμ i m
  rw [Measure.map_congr (hae_sum_all m)] at hstep_m
  have hae_im : canonicalCtrwHitTime (i + m) =ᵐ[Pi] canonicalCtrwHitTimeMeas (i + m) :=
    (ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac i)).mono fun _ hω ↦ hω (i + m)
  rw [Measure.map_congr hae_im] at hstep_m
  have hmeas_sum_m : Measurable fun ω : AltCtrwFamilySpace ↦ ∑ k ∈ Finset.range m, ηm (i + k) ω :=
    Finset.measurable_sum _ fun k _ ↦ hmeas_η (i + k)
  change μ ((fun ω ↦ ∑ k ∈ Finset.range m, ηm (i + k) ω) ⁻¹' Ioi c) =
    Pi (canonicalCtrwHitTimeMeas (i + m) ⁻¹' Ioi c)
  rw [← Measure.map_apply hmeas_sum_m measurableSet_Ioi, hstep_m,
    Measure.map_apply (measurable_canonicalCtrwHitTimeMeas (i + m)) measurableSet_Ioi]

private lemma birthDeathKernel_hittingAfter_singleton_ne_top_of_le
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {r : ℕ} :
    ∀ x ≤ r, markovChainLaw (Measure.dirac x) (birthDeathKernel p)
      {u | hittingAfter (fun j w ↦ w j) {r} 0 u ≠ ⊤} = 1 := by
  let κ := birthDeathKernel p
  let τ : (ℕ → ℕ) → WithTop ℕ := hittingAfter (fun j w ↦ w j) {r} 0
  have hτ_meas : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  have htop_meas : MeasurableSet {u : ℕ → ℕ | τ u = ⊤} :=
    (measurableSet_singleton ⊤).preimage hτ_meas
  let f (x : ℕ) : ℝ := (markovChainLaw (Measure.dirac x) κ).real {u | τ u = ⊤}
  have hf_nonneg (x : ℕ) : 0 ≤ f x := ENNReal.toReal_nonneg
  have hf_r : f r = 0 := by
    have h0 : markovChainLaw (Measure.dirac r) κ {u | τ u = ⊤} = 0 := by
      have hcompl : {u : ℕ → ℕ | τ u = ⊤} = {a | ¬τ a ≠ ⊤} := by ext u; simp
      rw [hcompl, ← ae_iff]
      filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (κ := κ) r] with u hu0
      have hle : τ u ≤ (0 : WithTop ℕ) := hittingAfter_le_of_mem le_rfl (by simp [hu0])
      intro htop; rw [htop] at hle; exact not_le_of_gt (WithTop.coe_lt_top 0) hle
    simp [f, Measure.real, h0]
  have hf_harm : ∀ x < r, f x = ∫ y, f y ∂(κ x) := fun x hxr ↦ by
    have hstep : markovChainLaw (Measure.dirac x) κ {u | τ u = ⊤} =
        ∫⁻ y, markovChainLaw (Measure.dirac y) κ {u | τ u = ⊤} ∂(κ x) := by
      have hae : ∀ᵐ u ∂markovChainLaw (Measure.dirac x) κ,
          (τ u = ⊤) ↔ ((shift ℕ)^[1] u ∈ {u | τ u = ⊤}) := by
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
          (κ := κ) x] with u hu0
        simp only [τ, hittingAfter_def, Function.iterate_one]; simp_rw [shift_apply]
        by_cases h1 : ∃ j, 0 ≤ j ∧ u j ∈ ({r} : Set ℕ)
        · have ⟨j, _, hj⟩ := h1
          have hj_pos : 1 ≤ j := by
            rcases eq_or_ne j 0 with rfl | hj0
            · simp [hu0] at hj; omega
            · omega
          have h2 : ∃ j', 0 ≤ j' ∧ u (j' + 1) ∈ ({r} : Set ℕ) :=
            ⟨j - 1, Nat.zero_le _, by rwa [Nat.sub_add_cancel hj_pos]⟩
          simp only [h1, h2, ↓reduceIte, WithTop.coe_ne_top]
        · have h2 : ¬∃ j', 0 ≤ j' ∧ u (j' + 1) ∈ ({r} : Set ℕ) :=
            fun ⟨j', _, hj⟩ ↦ h1 ⟨j' + 1, Nat.zero_le _, hj⟩
          simp only [h1, h2, ↓reduceIte]
      have hpre : markovChainLaw (Measure.dirac x) κ {u | τ u = ⊤} =
          ((markovChainLaw (Measure.dirac x) κ).map ((shift ℕ)^[1])) {u | τ u = ⊤} := by
        rw [Measure.map_apply (measurable_shift_iterate 1) htop_meas]
        exact measure_congr (hae.mono fun _ h ↦ h)
      rw [hpre, Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.markovChainLaw_eq_comp,
        Measure.dirac_bind (Kernel.measurable κ),
        Measure.bind_apply htop_meas (Kernel.aemeasurable _)]
      simp_rw [Kernel.markovChainKernel_apply]
    have hker_eq : (fun y : ℕ ↦ markovChainLaw (Measure.dirac y) κ {u | τ u = ⊤}) =
        fun y ↦ κ.markovChainKernel y {u | τ u = ⊤} :=
      funext fun y ↦ by
        simp only [Measure.markovChainLaw_eq_comp, Kernel.markovChainKernel_apply]
    dsimp only [f, Measure.real]; rw [hstep, hker_eq]
    refine (integral_toReal (μ := κ x) (f := fun y : ℕ ↦ κ.markovChainKernel y {u | τ u = ⊤})
      (Kernel.measurable_coe κ.markovChainKernel htop_meas).aemeasurable
      (Filter.Eventually.of_forall fun _ ↦
        lt_of_le_of_lt prob_le_one ENNReal.one_lt_top)).symm.trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦
      congrArg ENNReal.toReal (congrFun hker_eq.symm y))
  let M : ℝ := (Finset.range (r + 1)).sup' Finset.nonempty_range_add_one f
  have hf_le_M : ∀ x ≤ r, f x ≤ M := fun x hxr ↦
    Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le hxr))
  have hM_zero : M = 0 := by
    obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one f
    have hx₀_le : x₀ ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx₀_mem)
    have hall_M : ∀ k, x₀ ≤ k → k ≤ r → f k = M := fun k hx₀k hkr ↦ by
      induction k, hx₀k using Nat.le_induction with
      | base => exact hx₀_max.symm
      | succ m hx₀m ih =>
        have hfm : f m = M := ih (Nat.le_of_succ_le hkr)
        have hm_lt : m < r := Nat.lt_of_succ_le hkr
        have hm_eq := hf_harm m hm_lt
        rw [hfm] at hm_eq
        cases m with
        | zero =>
          rw [birthDeathKernel_zero, integral_dirac] at hm_eq; exact hm_eq.symm
        | succ d =>
          obtain ⟨h0, h1⟩ := hp.2 (d + 1) (by omega)
          rw [integral_birthDeathKernel_succ_of_nonneg_of_le_one h0.le h1.le] at hm_eq
          have hle1 : f (d + 2) ≤ M := hf_le_M (d + 2) hkr
          have hle2 : f d ≤ M := hf_le_M d (by omega)
          nlinarith
    rw [← hall_M r hx₀_le le_rfl, hf_r]
  intro x hxr
  have hfx0 : f x = 0 := le_antisymm ((hf_le_M x hxr).trans_eq hM_zero) (hf_nonneg x)
  have hmeas0 : markovChainLaw (Measure.dirac x) κ {u | τ u = ⊤} = 0 := by
    dsimp only [f, Measure.real] at hfx0
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at hfx0
    exact hfx0
  have hc : {u : ℕ → ℕ | τ u ≠ ⊤} = {u : ℕ → ℕ | τ u = ⊤}ᶜ := by ext u; simp
  rw [hc, prob_compl_eq_one_iff htop_meas]; exact hmeas0

/-- Kolmogorov's zero-one law for finiteness of a countable sum of independent nonnegative
extended-real random variables. -/
lemma measure_tsum_iIndep_lt_top_zero_or_one
    {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {μ : Measure Ω}
    {X : ℕ → Ω → α} (hX : ∀ n, Measurable (X n)) (hind : iIndepFun X μ)
    {f : ℕ → α → ℝ≥0∞} (hf : ∀ k, Measurable (f k))
    (hall : ∀ k : ℕ, μ {ω | f k (X k ω) = ⊤} = 0) :
    μ {ω | ∑' k : ℕ, f k (X k ω) < ⊤} = 0 ∨
      μ {ω | ∑' k : ℕ, f k (X k ω) < ⊤} = 1 := by
  let Ω₀ : Set Ω := ⋂ k : ℕ, {ω | f k (X k ω) < ⊤}
  have hΩ₀_compl : μ Ω₀ᶜ = 0 := by
    rw [compl_iInter]; refine measure_iUnion_null fun k ↦ ?_
    have heq : ({ω : Ω | f k (X k ω) < ⊤})ᶜ = {ω | f k (X k ω) = ⊤} := by ext ω; simp
    rw [heq]; exact hall k
  let T_tail : Set Ω := ⋃ N : ℕ, {ω | ∑' k : ℕ, f (N + k) (X (N + k) ω) < ⊤}
  have hae_eq : ∀ᵐ ω ∂μ, (∑' k : ℕ, f k (X k ω) < ⊤) ↔ ω ∈ T_tail := by
    filter_upwards [ae_iff.mpr hΩ₀_compl] with ω hω
    simp only [Ω₀, mem_iInter, mem_ofPred_eq] at hω
    simp only [T_tail, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h ↦ ⟨0, by simpa using h⟩, fun ⟨N, hN⟩ ↦ ?_⟩
    rw [ennreal_tsum_eq_sum_add_tsum_add (fun k ↦ f k (X k ω)) N, ENNReal.add_lt_top]
    exact ⟨ENNReal.sum_lt_top.mpr fun k _ ↦ hω k, hN⟩
  rw [measure_congr (hae_eq.mono fun _ hω ↦ hω)]
  have hT_tail_meas :
      MeasurableSet[limsup (fun n ↦ MeasurableSpace.comap (X n) inferInstance) atTop] T_tail := by
    rw [Filter.limsup_eq_iInf_iSup_of_nat]
    change MeasurableSet[sInf (Set.range _)] T_tail
    rw [MeasurableSpace.measurableSet_sInf]
    rintro _ ⟨M, rfl⟩
    have hTailM : T_tail = ⋃ N ≥ M, {ω | ∑' k : ℕ, f (N + k) (X (N + k) ω) < ⊤} := by
      ext ω; simp only [T_tail, mem_iUnion, mem_ofPred_eq]
      refine ⟨fun ⟨N, hN⟩ ↦ ?_, fun ⟨N, _, hN⟩ ↦ ⟨N, hN⟩⟩
      by_cases hNM : M ≤ N
      · exact ⟨N, hNM, hN⟩
      · refine ⟨M, le_rfl, lt_of_le_of_lt ?_ hN⟩
        have hsplit := ennreal_tsum_eq_sum_add_tsum_add
          (fun k ↦ f (N + k) (X (N + k) ω)) (M - N)
        have hshift : (∑' k : ℕ, f (N + (M - N + k)) (X (N + (M - N + k)) ω)) =
            ∑' k : ℕ, f (M + k) (X (M + k) ω) :=
          tsum_congr fun k ↦ by
            have : N + (M - N + k) = M + k := by omega
            rw [this]
        rw [hsplit, hshift]; exact le_add_self
    rw [hTailM]
    let mM : MeasurableSpace Ω :=
      ⨆ (n : ℕ) (_ : M ≤ n), MeasurableSpace.comap (X n) inferInstance
    refine @MeasurableSet.iUnion Ω ℕ mM _ _ fun N ↦
      @MeasurableSet.iUnion Ω (M ≤ N) mM _ _ fun _ ↦ ?_
    have hmeasN : Measurable[mM] fun ω ↦ ∑' k : ℕ, f (N + k) (X (N + k) ω) :=
      Measurable.tsum fun k ↦ (hf (N + k)).comp (Measurable.of_comap_le
        (le_iSup₂
          (f := fun (n : ℕ) (_ : M ≤ n) ↦ MeasurableSpace.comap (X n) inferInstance)
          (N + k) (by omega)))
    exact hmeasN measurableSet_Iio
  exact ProbabilityTheory.measure_zero_or_one_of_measurableSet_limsup_atTop
    (fun n ↦ Measurable.comap_le (hX n)) hind.iIndep hT_tail_meas

/-- Zero-one law for explosion `σ_∞ < ∞` (Remark `\ref{alt construction for mom of exp}`). -/
theorem canonicalCtrwExplosionTime_lt_top_zero_or_one
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (i : ℕ) :
    canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
        {ω | canonicalCtrwExplosionTime ω < ⊤} = 0 ∨
      canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
        {ω | canonicalCtrwExplosionTime ω < ⊤} = 1 := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let μ := altCtrwFamilyMeasure p μPlus μMinus
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  let ηm (k : ℕ) (ω : AltCtrwFamilySpace) : ℝ≥0∞ := canonicalCtrwHitTimeMeas (k + 1) (ω k)
  have hmeas_η (k : ℕ) : Measurable (ηm k) :=
    (measurable_canonicalCtrwHitTimeMeas (k + 1)).comp (measurable_pi_apply k)
  have hmeas_exp : AEMeasurable canonicalCtrwExplosionTime Pi :=
    (Measurable.iSup fun m ↦ measurable_canonicalCtrwHitTimeMeas (i + m)).aemeasurable.congr
      (ae_canonicalCtrwExplosionTime_eq_iSup hp hμ i).2.symm
  have hrel : Pi {ω | canonicalCtrwExplosionTime ω < ⊤} = μ {ω | ∑' k : ℕ, ηm (i + k) ω < ⊤} := by
    have hmap := map_tsum_upwardHitTime_eq_map_canonicalCtrwExplosionTime hp hμ i
    rw [Measure.map_congr (ae_tsum_upwardHitTime_eq_meas hp hμ i)] at hmap
    change Pi (canonicalCtrwExplosionTime ⁻¹' Iio ⊤) =
      μ ((fun ω ↦ ∑' k : ℕ, ηm (i + k) ω) ⁻¹' Iio ⊤)
    rw [← Measure.map_apply_of_aemeasurable hmeas_exp measurableSet_Iio, ← hmap,
      Measure.map_apply (Measurable.tsum fun k : ℕ ↦ hmeas_η (i + k)) measurableSet_Iio]
  rw [hrel]
  refine measure_tsum_iIndep_lt_top_zero_or_one (fun k ↦ measurable_pi_apply (i + k))
    ((iIndepFun_altCtrwFamily p μPlus μMinus).precomp (g := fun k : ℕ ↦ i + k)
      (fun a b hab ↦ by dsimp only at hab; omega))
    (fun k ↦ measurable_canonicalCtrwHitTimeMeas (i + k + 1)) (fun k ↦ ?_)
  change μ (ηm (i + k) ⁻¹' {⊤}) = 0
  rw [← Measure.map_apply (hmeas_η (i + k)) (measurableSet_singleton ⊤),
    map_eval_infinitePi_hitTimeMeas p μPlus μMinus (i + k) (i + k + 1),
    Measure.map_apply (measurable_canonicalCtrwHitTimeMeas (i + k + 1)) (measurableSet_singleton ⊤)]
  change canonicalCtrwMeasure (Measure.dirac (i + k)) p μPlus μMinus
    {w | canonicalCtrwHitTimeMeas (i + k + 1) w = ⊤} = 0
  have hc : {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {i + k + 1} 0 u = ⊤} =
      {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {i + k + 1} 0 u ≠ ⊤}ᶜ := by ext u; simp
  rw [canonicalCtrwMeasure_hitTimeMeas_eq_top, hc,
    prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)]
  exact birthDeathKernel_hittingAfter_singleton_ne_top_of_le hp (i + k) (Nat.le_succ (i + k))

/-! ### 2. Canonical Scale Function and Recurrence/Transience Dichotomy -/

/-- Canonical scale `u_i = birthDeathScale p i` (`\eqref{eqn: scale}`): `u_0 = 0`, `u_1 = 1`, and
`u_i = 1 + δ_1 + ... + δ_{i-1}` for `i ≥ 2`. -/
noncomputable def canonicalScale (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  birthDeathScale p i

lemma canonicalScale_def (p : ℕ → ℝ) (i : ℕ) : canonicalScale p i = birthDeathScale p i := (rfl)

@[simp]
lemma canonicalScale_zero (p : ℕ → ℝ) : canonicalScale p 0 = 0 := birthDeathScale_zero p

@[simp]
lemma canonicalScale_one (p : ℕ → ℝ) : canonicalScale p 1 = 1 := birthDeathScale_one p

lemma canonicalScale_succ (p : ℕ → ℝ) (i : ℕ) :
    canonicalScale p (i + 1) = canonicalScale p i + scaleStep p i := birthDeathScale_succ p i

theorem canonicalScale_strictMono {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) :
    StrictMono (canonicalScale p) := birthDeathScale_strictMono hp.2

/-- Two-barrier upper exit probability `\eqref{eqn: exit probabilities}`:
`P_i(σ_l > σ_r) = (u_i - u_l) / (u_r - u_l)` for `l ≤ i ≤ r` with `l < r`. -/
theorem birthDeathKernel_hitBeforeProb_right_canonicalScale {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (birthDeathKernel p).hitBeforeProb {r} {l} i =
      (canonicalScale p i - canonicalScale p l) /
        (canonicalScale p r - canonicalScale p l) :=
  birthDeathKernel_hitBeforeProb_right hp.1 hp.2 hli hir hlr

/-- Two-barrier lower exit probability `\eqref{eqn: exit probabilities}`:
`P_i(σ_l < σ_r) = (u_r - u_i) / (u_r - u_l)` for `l ≤ i ≤ r` with `l < r`. -/
theorem birthDeathKernel_hitBeforeProb_left_canonicalScale {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) {l i r : ℕ} (hli : l ≤ i) (hir : i ≤ r) (hlr : l < r) :
    (birthDeathKernel p).hitBeforeProb {l} {r} i =
      (canonicalScale p r - canonicalScale p i) /
        (canonicalScale p r - canonicalScale p l) :=
  birthDeathKernel_hitBeforeProb_left hp.1 hp.2 hli hir hlr

/-- Recurrence criterion (Section 5.2): if `r = 1 + ∑_{k=1}^∞ δ_k = ∞` (`¬ Summable (scaleStep p)`),
then starting from every state `i`, the embedded chain hits every state `l` in finite time a.s. -/
theorem birthDeathKernel_recurrent_of_not_summable {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) (hsum : ¬Summable (scaleStep p)) (l i : ℕ) :
    markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {ω | hittingAfter (fun k u ↦ u k) {l} 0 ω ≠ ⊤} = 1 :=
  birthDeathKernel_hittingAfter_singleton_ne_top_of_not_summable hp.1 hp.2 hsum l i

/-- Under recurrence (`¬ Summable (scaleStep p)`), every continuous hitting time `σ_l` is finite
almost surely under `canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus`. -/
theorem canonicalCtrwHitTime_lt_top_of_not_summable
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : ¬Summable (scaleStep p)) (l i : ℕ) :
    canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
      {ω | canonicalCtrwHitTime l ω < ⊤} = 1 := by
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  have hcongr : Pi {ω | canonicalCtrwHitTime l ω < ⊤} =
      Pi {ω | canonicalCtrwHitTimeMeas l ω < ⊤} :=
    measure_congr ((ae_canonicalCtrwHitTime_eq_meas hp hμ (Measure.dirac i)).mono
      fun _ hω ↦ by simp [hω l])
  rw [hcongr, canonicalCtrwMeasure_hitTimeMeas_lt_top]
  exact birthDeathKernel_recurrent_of_not_summable hp hsum l i

private noncomputable def visitZeroStep : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, x => (hittingAfter (fun k u ↦ u k) {0} (visitZeroStep m x + 1) x).untopD 0

private lemma measurable_visitZeroStep : ∀ m : ℕ, Measurable (visitZeroStep m)
  | 0 => measurable_const
  | m + 1 => by
    have hhit_prod : Measurable fun q : ℕ × (ℕ → ℕ) ↦
        hittingAfter (fun k u ↦ u k) {0} q.1 q.2 :=
      measurable_from_prod_countable_right (α := ℕ) (β := ℕ → ℕ) fun n ↦
        (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := n)
          MeasurableSet.of_discrete).measurable'
    exact Measurable.of_discrete.comp
      (hhit_prod.comp (((measurable_visitZeroStep m).add_const 1).prodMk measurable_id))

private lemma visitZeroStep_strictMono (x : ℕ → ℕ)
    (hvis : ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤) :
    StrictMono fun m : ℕ ↦ visitZeroStep (m + 1) x := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hdef : visitZeroStep (m + 1 + 1) x =
      (hittingAfter (fun k u ↦ u k) {0} (visitZeroStep (m + 1) x + 1) x).untopD 0 := rfl
  rw [hdef]
  cases h : hittingAfter (fun k u ↦ u k) {0} (visitZeroStep (m + 1) x + 1) x with
  | top => exact absurd h (hvis _)
  | coe k =>
    obtain ⟨j, ⟨hj1, hjk⟩, _⟩ :=
      (hittingAfter_le_iff (u := fun k (u : ℕ → ℕ) ↦ u k) (ω := x) (s := {0})
        (n := visitZeroStep (m + 1) x + 1) (i := k)).mp (by rw [h])
    simp only [WithTop.untopD_coe]; omega

/-- Under recurrence (`¬ Summable (scaleStep p)`), the process never explodes:
`canonicalCtrwExplosionTime = ⊤` almost surely (Section 5.2, line 500). -/
theorem canonicalCtrwExplosionTime_eq_top_of_not_summable
    {p : ℕ → ℝ} (hp : BirthDeathRatesValid p) {μPlus μMinus : ℕ → Measure ℝ}
    (hμ : WaitingLawsValid μPlus μMinus) (hsum : ¬Summable (scaleStep p)) (i : ℕ) :
    canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
      {ω | canonicalCtrwExplosionTime ω = ⊤} = 1 := by
  classical
  have : ∀ j, IsProbabilityMeasure (μPlus j) := hμ.1
  have : ∀ j, IsProbabilityMeasure (μMinus j) := hμ.2.1
  let κ := birthDeathKernel p
  let PX := markovChainLaw (Measure.dirac i) κ
  let Pplus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μPlus ik.1
  let Pminus : Measure ((ℕ × ℕ) → ℝ) := Measure.infinitePi fun ik : ℕ × ℕ ↦ μMinus ik.1
  let Pi := canonicalCtrwMeasure (Measure.dirac i) p μPlus μMinus
  have hae_visit0 : ∀ᵐ x ∂PX, ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤ := by
    rw [ae_all_iff]; intro k
    have hshift : PX {x | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤} = 1 := by
      have heq : {x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤} =
          ((shift ℕ)^[k]) ⁻¹' {u : ℕ → ℕ | hittingAfter (fun j w ↦ w j) {0} 0 u ≠ ⊤} := by
        ext x; simp only [mem_ofPred_eq, mem_preimage, ne_eq]
        refine not_iff_not.mpr ?_
        simp only [hittingAfter_def]; simp_rw [shift_iterate_apply]
        by_cases h1 : ∃ j, k ≤ j ∧ x j ∈ ({0} : Set ℕ)
        · have ⟨j, hkj, hj⟩ := h1
          have h2 : ∃ j, 0 ≤ j ∧ x (j + k) ∈ ({0} : Set ℕ) :=
            ⟨j - k, Nat.zero_le _, by rwa [Nat.sub_add_cancel hkj]⟩
          simp only [h1, h2, ↓reduceIte, WithTop.coe_ne_top]
        · have h2 : ¬∃ j, 0 ≤ j ∧ x (j + k) ∈ ({0} : Set ℕ) :=
            fun ⟨j, _, hj⟩ ↦ h1 ⟨j + k, Nat.le_add_left k j, hj⟩
          simp only [h1, h2, ↓reduceIte]
      rw [heq, ← Measure.map_apply (measurable_shift_iterate k)
        (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0),
        Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
        Measure.bind_apply (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete 0)
          (Kernel.aemeasurable _)]
      have hone : ∀ y : ℕ, κ.markovChainKernel y
          {u | hittingAfter (fun j w ↦ w j) {0} 0 u ≠ ⊤} = 1 := fun y ↦ by
        rw [Kernel.markovChainKernel_apply]
        exact birthDeathKernel_recurrent_of_not_summable hp hsum 0 y
      simp_rw [hone, lintegral_const, measure_univ, one_mul]
    have hcompl : ({x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤})ᶜ =
        {a | ¬hittingAfter (fun j u ↦ u j) {0} k a ≠ ⊤} := rfl
    rw [ae_iff, ← hcompl,
      prob_compl_eq_zero_iff (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete k)]
    exact hshift
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ 0 < μPlus 0 (Ioi ε) := by
    have hpos1 : (0 : ℝ≥0∞) < μPlus 0 (Ioi 0) := by rw [hμ.2.2.1 0]; exact zero_lt_one
    have hunion : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / (n + 1 : ℝ)) := by
      ext r; simp only [mem_Ioi, mem_iUnion]
      refine ⟨fun hr ↦ ?_, fun ⟨n, hn⟩ ↦ lt_trans (by positivity) hn⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
      refine ⟨n, ?_⟩; rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn; nlinarith
    rw [hunion] at hpos1; by_contra hall
    exact hpos1.ne' (measure_iUnion_null fun n ↦
      by_contra fun hn ↦ hall ⟨1 / (n + 1 : ℝ), by positivity, pos_iff_ne_zero.mpr hn⟩)
  obtain ⟨ε, hε_pos, hε_meas⟩ := hex_eps
  have hbc : ∀ x : ℕ → ℕ, (∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤) →
      Pplus (limsup
        (fun m : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, visitZeroStep (m + 1) x)}) atTop) = 1 := by
    intro x hvis
    let E (m : ℕ) : Set ((ℕ × ℕ) → ℝ) := {τp | ε < τp (0, visitZeroStep (m + 1) x)}
    have hE_meas (m : ℕ) : MeasurableSet (E m) := measurableSet_Ioi.preimage (measurable_pi_apply _)
    have hE_ind : iIndepSet E Pplus :=
      (iIndepSet_iff_meas_biInter hE_meas).mpr fun s ↦
        ((TauCeti.Probability.iIndepFun_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1)).precomp
          (g := fun m : ℕ ↦ (0, visitZeroStep (m + 1) x))
          (fun a b hab ↦
            (visitZeroStep_strictMono x hvis).injective
              (Prod.mk.inj hab).2)).measure_inter_preimage_eq_mul
          s (fun _ _ ↦ measurableSet_Ioi)
    have hE_prob (m : ℕ) : Pplus (E m) = μPlus 0 (Ioi ε) := by
      have hm := (measurePreserving_eval_infinitePi (fun ik : ℕ × ℕ ↦ μPlus ik.1)
        (0, visitZeroStep (m + 1) x)).map_eq
      change Pplus ((fun τp : (ℕ × ℕ) → ℝ ↦ τp (0, visitZeroStep (m + 1) x)) ⁻¹' Ioi ε) = _
      rw [← Measure.map_apply (measurable_pi_apply _) measurableSet_Ioi, hm]
    change Pplus (limsup E atTop) = 1
    refine ProbabilityTheory.measure_limsup_eq_one hE_meas hE_ind ?_
    rw [funext hE_prob]; exact ENNReal.tsum_const_eq_top_of_ne_zero hε_meas.ne'
  let Good2 : Set CanonicalCtrwSpace :=
    {ω | (∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k ω.1 ≠ ⊤) ∧
      ω.2.1 ∈ limsup
        (fun m : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, visitZeroStep (m + 1) ω.1)}) atTop}
  have hGood2_meas : MeasurableSet Good2 := by
    let fst1 : CanonicalCtrwSpace → (ℕ → ℕ) := Prod.fst
    have hfst1 : Measurable fst1 := measurable_fst
    have h4 : MeasurableSet
        {ω : CanonicalCtrwSpace | ∀ k : ℕ, hittingAfter (fun j u ↦ u j) {0} k ω.1 ≠ ⊤} := by
      have h4' : MeasurableSet
          (⋂ k : ℕ, fst1 ⁻¹' {x : ℕ → ℕ | hittingAfter (fun j u ↦ u j) {0} k x ≠ ⊤}) :=
        MeasurableSet.iInter fun k ↦
          (measurableSet_hittingAfter_coord_ne_top MeasurableSet.of_discrete k).preimage hfst1
      convert h4' using 1; ext ω; simp [fst1]
    have h5 : MeasurableSet {ω : CanonicalCtrwSpace |
        ω.2.1 ∈ limsup
          (fun m : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, visitZeroStep (m + 1) ω.1)}) atTop} := by
      have h5_eq : {ω : CanonicalCtrwSpace |
          ω.2.1 ∈ limsup
            (fun m : ℕ ↦ {τp : (ℕ × ℕ) → ℝ | ε < τp (0, visitZeroStep (m + 1) ω.1)}) atTop} =
          ⋂ N : ℕ, ⋃ m : ℕ, ⋃ (_ : N ≤ m),
            {ω : CanonicalCtrwSpace | ε < ω.2.1 (0, visitZeroStep (m + 1) ω.1)} := by
        ext ω; simp only [mem_ofPred_eq, Filter.limsup_eq_iInf_iSup_of_nat,
          iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop]
      rw [h5_eq]
      refine MeasurableSet.iInter fun N ↦
        MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ ?_
      have h1' : Measurable fun p : ℕ × ((ℕ × ℕ) → ℝ) ↦ p.2 (0, p.1) :=
        measurable_from_prod_countable_right (α := ℕ) (β := (ℕ × ℕ) → ℝ) fun n ↦
          measurable_pi_apply (0, n)
      have hmeas_eval : Measurable fun ω : CanonicalCtrwSpace ↦
          ω.2.1 (0, visitZeroStep (m + 1) ω.1) :=
        h1'.comp (((measurable_visitZeroStep (m + 1)).comp measurable_fst).prodMk
          (measurable_fst.comp measurable_snd))
      exact measurableSet_Ioi.preimage hmeas_eval
    exact h4.inter h5
  have hGood2_one : Pi Good2 = 1 := by
    dsimp only [Pi]; rw [canonicalCtrwMeasure_def, Measure.prod_apply hGood2_meas]
    have hae_int : (fun x : ℕ → ℕ ↦ ((Pplus.prod Pminus) (Prod.mk x ⁻¹' Good2))) =ᵐ[PX]
        fun _ ↦ (1 : ℝ≥0∞) := by
      filter_upwards [hae_visit0] with x hx0
      have hslice : Prod.mk x ⁻¹' Good2 =
          (limsup (fun m : ℕ ↦
            {τp : (ℕ × ℕ) → ℝ | ε < τp (0, visitZeroStep (m + 1) x)}) atTop) ×ˢ univ := by
        ext v; simp [Good2, hx0]
      rw [hslice, Measure.prod_prod, measure_univ, mul_one]; exact hbc x hx0
    rw [lintegral_congr_ae hae_int, lintegral_const, measure_univ, one_mul]
  have hae_g2 : ∀ᵐ ω ∂Pi, ω ∈ Good2 := by
    have hcompl : Good2ᶜ = {a | ¬a ∈ Good2} := rfl
    rw [ae_iff, ← hcompl, prob_compl_eq_zero_iff hGood2_meas]; exact hGood2_one
  have hnull_top :
      NullMeasurableSet {ω : CanonicalCtrwSpace | canonicalCtrwExplosionTime ω = ⊤} Pi :=
    ((Measurable.iSup fun m ↦ measurable_canonicalCtrwHitTimeMeas (i + m))
      (measurableSet_singleton ⊤)).nullMeasurableSet.congr
      ((ae_canonicalCtrwExplosionTime_eq_iSup hp hμ i).2.mono fun ω hω ↦ by
        change (⨆ m, canonicalCtrwHitTimeMeas (i + m) ω) = ⊤ ↔ canonicalCtrwExplosionTime ω = ⊤
        rw [hω])
  refine (mem_ae_iff_prob_eq_one₀ hnull_top).mp ?_
  filter_upwards [ae_canonicalCtrw_pos_and_nearestNeighbor hp hμ (Measure.dirac i),
    ae_canonicalCtrw_eval_zero p μPlus μMinus i, hae_g2] with ω ⟨hnn, hpos⟩ hx0 hg2
  dsimp only [Good2] at hg2
  obtain ⟨hvis, hio⟩ := hg2
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hio
  simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, mem_ofPred_eq,
    exists_prop] at hio
  have hat0 : ∀ m : ℕ, ω.1 (visitZeroStep (m + 1) ω.1) = 0 := fun m ↦ by
    have hne := hvis (visitZeroStep m ω.1 + 1)
    unfold visitZeroStep
    cases h : hittingAfter (fun k u ↦ u k) {0} (visitZeroStep m ω.1 + 1) ω.1 with
    | top => exact absurd h hne
    | coe k =>
      obtain ⟨j, ⟨hj1, hjk⟩, hj0⟩ :=
        (hittingAfter_le_iff (u := fun k u ↦ u k) (ω := ω.1) (s := {0})
          (n := visitZeroStep m ω.1 + 1) (i := k)).mp (by rw [h])
      have hle :=
        (hittingAfter_le_iff (u := fun j' u ↦ u j') (ω := ω.1) (s := {0})
          (n := visitZeroStep m ω.1 + 1) (i := j)).mpr ⟨j, ⟨hj1, le_rfl⟩, hj0⟩
      rw [h] at hle
      have hkj : k ≤ j := Nat.cast_le.mp hle
      have : j = k := by omega
      subst this; rw [WithTop.untopD_coe]; exact hj0
  have hstep_eps : ∀ m : ℕ, ε < ω.2.1 (0, visitZeroStep (m + 1) ω.1) →
      ε ≤ ctrwStepDuration canonicalChain canonicalTauPlus canonicalTauMinus
        (visitZeroStep (m + 1) ω.1) ω := fun m hm ↦ by
    have h0 := hat0 m
    have h1 : ω.1 (visitZeroStep (m + 1) ω.1 + 1) = 1 := by
      have := hnn (visitZeroStep (m + 1) ω.1)
      change ω.1 (visitZeroStep (m + 1) ω.1 + 1) = ω.1 (visitZeroStep (m + 1) ω.1) + 1 ∨
        ω.1 (visitZeroStep (m + 1) ω.1 + 1) + 1 = ω.1 (visitZeroStep (m + 1) ω.1) at this
      omega
    rw [ctrwStepDuration_def]
    rw [ite_eq_left_iff.mpr (by simp only [canonicalChain_def]; omega)]
    simp only [canonicalChain_def, canonicalTauPlus_def, h0]; exact hm.le
  have hjump_unbdd : ∀ M : ℕ, ∃ K : ℕ, (M : ℝ) * ε ≤
      ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K ω := by
    intro M; induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨K₀, hK₀⟩ := ih
      obtain ⟨m, hm_ge, hm_eps⟩ := hio K₀
      have hvisit_gt : K₀ ≤ visitZeroStep (m + 1) ω.1 := by
        have hmono : ∀ r : ℕ, r ≤ visitZeroStep (r + 1) ω.1 := fun r ↦ by
          induction r with
          | zero => exact Nat.zero_le _
          | succ r ihr =>
            have hlt := (visitZeroStep_strictMono ω.1 hvis) (Nat.lt_succ_self r)
            change visitZeroStep (r + 1) ω.1 < visitZeroStep (r + 1 + 1) ω.1 at hlt
            omega
        exact hm_ge.trans (hmono m)
      refine ⟨visitZeroStep (m + 1) ω.1 + 1, ?_⟩
      have h1 : ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus K₀ ω ≤
          ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus
            (visitZeroStep (m + 1) ω.1) ω :=
        (ctrwJumpTime_strictMono (X := canonicalChain) hpos).monotone hvisit_gt
      have h2 := hstep_eps m hm_eps
      have h3 := ctrwJumpTime_succ canonicalChain canonicalTauPlus canonicalTauMinus
        (visitZeroStep (m + 1) ω.1) ω
      have h4 : ((M + 1 : ℕ) : ℝ) * ε = (M : ℝ) * ε + ε := by push_cast; ring
      linarith
  have htend_exp := tendsto_ctrwHitTime_ctrwExplosionTime hnn hpos (ω := ω)
  have hadd : Tendsto (fun M : ℕ ↦ i + M) atTop atTop := by
    simpa [Nat.add_comm] using tendsto_add_atTop_nat i
  have htend_shift : Tendsto (fun M : ℕ ↦ canonicalCtrwHitTime (i + M) ω) atTop
      (𝓝 (canonicalCtrwExplosionTime ω)) := htend_exp.comp hadd
  have htend_top : Tendsto (fun M : ℕ ↦ canonicalCtrwHitTime (i + M) ω) atTop (𝓝 ⊤) := by
    rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro B
    obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) / ε)
    obtain ⟨K, hK⟩ := hjump_unbdd N
    filter_upwards [eventually_ge_atTop (max N K)] with M hM
    have hMK : K ≤ M := le_of_max_le_right hM
    have hB_lt : (B : ℝ) < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hN
    rw [canonicalCtrwHitTime_def, ctrwHitTime_eq_jumpTime_chainHitStep hpos (i + M)]
    cases hcs : chainHitStep canonicalChain (i + M) ω with
    | top => exact ENNReal.coe_lt_top
    | coe s =>
      have hs_ge : M ≤ s := by
        have hle : chainHitStep canonicalChain (i + M) ω ≤ (s : WithTop ℕ) := hcs ▸ le_rfl
        rw [chainHitStep_canonicalChain_eq_hittingAfter] at hle
        obtain ⟨j, ⟨_, hjs⟩, hjiM⟩ :=
          (hittingAfter_le_iff (u := fun k u ↦ u k) (ω := ω.1) (s := {i + M})
            (n := 0) (i := s)).mp hle
        have hup := (isNearestNeighborPath_dist_le hnn (Nat.zero_le j)).1
        change ω.1 j ≤ ω.1 0 + j at hup
        rw [hx0] at hup; simp at hjiM; omega
      have hjump_le := (ctrwJumpTime_strictMono (X := canonicalChain) hpos).monotone
        (hMK.trans hs_ge)
      have hlt_real : (B : ℝ) <
          ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus s ω :=
        lt_of_lt_of_le hB_lt (hK.trans hjump_le)
      have hpos_jump : 0 < ctrwJumpTime canonicalChain canonicalTauPlus canonicalTauMinus s ω :=
        lt_of_le_of_lt (NNReal.coe_nonneg B) hlt_real
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos_jump]
      exact hlt_real
  exact tendsto_nhds_unique htend_shift htend_top

/-- Transience criterion (Section 5.2): if `r = 1 + ∑_{k=1}^∞ δ_k < ∞` (`Summable (scaleStep p)`),
then starting from any state `i ≥ 1`, the embedded birth-and-death chain has strictly positive
probability of never hitting `0`:
`P_i(τ_0 = ∞) ≥ u_i / (∑_{k=0}^∞ δ_k) > 0`. -/
theorem birthDeathKernel_transient_of_summable {p : ℕ → ℝ}
    (hp : BirthDeathRatesValid p) (hsum : Summable (scaleStep p)) {i : ℕ} (hi : 1 ≤ i) :
    0 < markovChainLaw (Measure.dirac i) (birthDeathKernel p)
      {u | hittingAfter (fun k w ↦ w k) {0} 0 u = ⊤} := by
  let κ := birthDeathKernel p
  let PX := markovChainLaw (Measure.dirac i) κ
  let u_inf : ℝ := ∑' j : ℕ, scaleStep p j
  have hu_pos : 0 < canonicalScale p i := by
    rw [← canonicalScale_zero p]; exact canonicalScale_strictMono hp hi
  have hu_le_inf : ∀ r : ℕ, canonicalScale p r ≤ u_inf := fun r ↦ by
    rw [canonicalScale_def, birthDeathScale_def]
    exact hsum.sum_le_tsum _ fun j _ ↦ (scaleStep_pos hp j).le
  have hu_inf_pos : 0 < u_inf := lt_of_lt_of_le hu_pos (hu_le_inf i)
  have hmeas_tau : Measurable (hittingAfter (fun k (w : ℕ → ℕ) ↦ w k) {0} 0) :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
      MeasurableSet.of_discrete).measurable'
  have htop_eq : {u : ℕ → ℕ | hittingAfter (fun k w ↦ w k) {0} 0 u = ⊤} =
      ⋂ r : ℕ, {u : ℕ → ℕ | ((i + r : ℕ) : WithTop ℕ) ≤
        hittingAfter (fun k w ↦ w k) {0} 0 u} := by
    ext u; simp only [mem_ofPred_eq, mem_iInter]
    refine ⟨fun h r ↦ h ▸ le_top, fun hall ↦ ?_⟩
    cases h0 : hittingAfter (fun k w ↦ w k) {0} 0 u with
    | top => rfl
    | coe m =>
      have := hall m; rw [h0] at this; exfalso
      have hle : i + m ≤ m := Nat.cast_le.mp this
      omega
  have hanti : Antitone fun r : ℕ ↦
      {u : ℕ → ℕ | ((i + r : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k w ↦ w k) {0} 0 u} :=
    fun a b hab u (hu : ((i + b : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k w ↦ w k) {0} 0 u) ↦
      le_trans (Nat.cast_le.mpr (Nat.add_le_add_left hab i)) hu
  have hmeas_r : ∀ r : ℕ, NullMeasurableSet
      {u : ℕ → ℕ | ((i + r : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k w ↦ w k) {0} 0 u} PX :=
    fun r ↦ (measurableSet_Ici.preimage hmeas_tau).nullMeasurableSet
  have hae_nn : ∀ᵐ u ∂PX, IsNearestNeighborPath u := by
    rw [ae_iff]
    refine measure_mono_null (fun u hu ↦ ?_)
      (measure_iUnion_null (s := fun j : ℕ ↦
        {u : ℕ → ℕ | ¬(u (j + 1) = u j + 1 ∨ u (j + 1) + 1 = u j)}) fun j ↦ ?_)
    · rw [mem_ofPred_eq, isNearestNeighborPath_def] at hu
      simp only [not_forall, mem_iUnion, mem_ofPred_eq] at hu ⊢; exact hu
    · have hstep : PX ((fun x : ℕ → ℕ ↦ (x j, x (j + 1))) ⁻¹'
          {ab | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}) = 0 := by
        rw [← Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
        dsimp only [PX]
        rw [TauCeti.Probability.markovChainLaw_map_pair_succ,
          Measure.compProd_apply MeasurableSet.of_discrete]
        have hker : ∀ a : ℕ, birthDeathKernel p a
            (Prod.mk a ⁻¹' {ab | ¬(ab.2 = ab.1 + 1 ∨ ab.2 + 1 = ab.1)}) = 0 := fun a ↦ by
          rcases a with _ | m
          · rw [birthDeathKernel_zero, Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
          · obtain ⟨h0, h1⟩ := hp.2 (m + 1) (by omega)
            rw [birthDeathKernel_succ_of_nonneg_of_le_one h0.le h1.le, add_apply, smul_apply,
              smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
              Measure.dirac_apply' _ MeasurableSet.of_discrete]; simp
        rw [lintegral_congr hker, lintegral_zero]
      exact hstep
  have hlower_r : ∀ r : ℕ, 1 ≤ r →
      ENNReal.ofReal (canonicalScale p i / u_inf) ≤
        PX {u | ((i + r : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k w ↦ w k) {0} 0 u} := by
    intro r hr
    have hae_sub : hitBeforeEvent ({i + r} : Set ℕ) {0} ≤ᵐ[PX]
        {u | ((i + r : ℕ) : WithTop ℕ) ≤ hittingAfter (fun k w ↦ w k) {0} 0 u} := by
      filter_upwards [hae_nn] with u hnn hu
      rw [mem_hitBeforeEvent_iff] at hu
      cases h0 : hittingAfter (fun k w ↦ w k) {0} 0 u with
      | top => exact le_top
      | coe m =>
        rw [h0] at hu
        cases hr_hit : hittingAfter (fun k w ↦ w k) {i + r} 0 u with
        | top => rw [hr_hit] at hu; exact absurd hu (not_lt_of_ge le_top)
        | coe t =>
          rw [hr_hit, WithTop.coe_lt_coe] at hu
          obtain ⟨j, ⟨_, hjt⟩, hjr⟩ :=
            (hittingAfter_le_iff (u := fun k w ↦ w k) (ω := u) (s := {i + r})
              (n := 0) (i := t)).mp (by rw [hr_hit])
          simp only [mem_singleton_iff] at hjr
          obtain ⟨k₀, ⟨_, hk₀m⟩, hk₀0⟩ :=
            (hittingAfter_le_iff (u := fun k w ↦ w k) (ω := u) (s := {0})
              (n := 0) (i := m)).mp (by rw [h0])
          have hk₀_le : m ≤ k₀ := Nat.cast_le.mp (h0 ▸
            (hittingAfter_le_iff (u := fun k (w : ℕ → ℕ) ↦ w k) (ω := u) (s := {0})
              (n := 0) (i := k₀)).mpr ⟨k₀, ⟨Nat.zero_le _, le_rfl⟩, hk₀0⟩)
          have hm0 : u m = 0 := by
            have : k₀ = m := by omega
            subst this; simpa using hk₀0
          have hdist := (isNearestNeighborPath_dist_le hnn (by omega : j ≤ m)).2
          change ((i + r : ℕ) : WithTop ℕ) ≤ ((m : ℕ) : WithTop ℕ)
          rw [Nat.cast_le]; omega
    have hprob := birthDeathKernel_hitBeforeProb_right_canonicalScale hp
      (Nat.zero_le i) (Nat.le_add_right i r) (by omega : 0 < i + r)
    rw [Kernel.hitBeforeProb_def, Measure.real_def, canonicalScale_zero, sub_zero,
      sub_zero] at hprob
    have heq_enn : PX (hitBeforeEvent {i + r} {0}) =
        ENNReal.ofReal (canonicalScale p i / canonicalScale p (i + r)) := by
      dsimp only [PX, κ]
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), hprob]
    refine (ENNReal.ofReal_le_ofReal ?_).trans (heq_enn ▸ measure_mono_ae hae_sub)
    exact div_le_div_of_nonneg_left hu_pos.le
      (by rw [← canonicalScale_zero p]; exact canonicalScale_strictMono hp (by omega))
      (hu_le_inf (i + r))
  rw [htop_eq, hanti.measure_iInter hmeas_r ⟨0, by simp⟩]
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos hu_pos hu_inf_pos)) (le_iInf fun r ↦ ?_)
  rcases eq_or_ne r 0 with rfl | hr0
  · exact (hlower_r 1 le_rfl).trans (measure_mono (hanti (Nat.zero_le 1)))
  · exact hlower_r r (Nat.one_le_iff_ne_zero.mpr hr0)

end Papers.arxiv_2511_11076
