module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Huimin Hu, Ruihong Jiang, Yanqing Xu,
Jiarui Ma, Fang Fang, "Average AoI in Pinching Antenna-assisted WPCNs with Probabilistic
LoS Blockage", arXiv:2511.05947 (v1), https://arxiv.org/abs/2511.05947.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2511_05947.ChannelModel
public import Papers.arxiv_2511_05947.RenewalMoments

/-!
# Stopping-Time Laws for Charging Duration and Transmission Attempts

This module bridges the per-slot energy-harvesting and packet-transmission dynamics in
`Papers.arxiv_2511_05947.ChannelModel` (§II.C, Eqs. (5)–(9)) to the negative-binomial charging
duration law and geometric transmission-attempt law in `Papers.arxiv_2511_05947.RenewalMoments`
(Appendix A, Eqs. (A.1) and (A.5)) for `arXiv:2511.05947v1`.

## Main declarations

* `Papers.arxiv_2511_05947.isFullChargeSlot_pos` and
  `Papers.arxiv_2511_05947.isFullChargeSlot_unique`: positivity and uniqueness of the full-charge
  slot predicate `IsFullChargeSlot` for non-negative per-slot harvested energies.
* `Papers.arxiv_2511_05947.firstFullChargeSlot`,
  `Papers.arxiv_2511_05947.firstFullChargeSlot_eq_iff`, and
  `Papers.arxiv_2511_05947.measurable_firstFullChargeSlot`: the measurable first-passage stopping
  time $T = \inf\{k \in \mathbb{N} \mid \sum_{i=1}^{k-1} E(i) < B_{\max} \le \sum_{i=1}^k E(i)\}$.
* `Papers.arxiv_2511_05947.measure_isFullChargeSlot_eq_chargingSlotsMeasure_singleton`,
  `Papers.arxiv_2511_05947.hasLaw_firstFullChargeSlot_chargingSlotsMeasure`, and
  `Papers.arxiv_2511_05947.hasLaw_firstFullChargeSlot_pa`: exact derivation showing that under
  i.i.d. Bernoulli($p$) LoS blockage indicators $\gamma(i)$, the charging stopping time $T$ follows
  `chargingSlotsMeasure ⌈B_max / E_los⌉₊ p`, specialized to the pinching-antenna WPCN parameters
  $K(x_p)$ and $p(x_p) = e^{-\beta d(x_p)^2}$.
* `Papers.arxiv_2511_05947.firstTxSuccessSlot`,
  `Papers.arxiv_2511_05947.isFullChargeSlot_one_bernoulli_iff`,
  `Papers.arxiv_2511_05947.firstTxSuccessSlot_eq_iff`,
  `Papers.arxiv_2511_05947.hasLaw_firstTxSuccessSlot_txAttemptsMeasure`, and
  `Papers.arxiv_2511_05947.hasLaw_firstTxSuccessSlot_pa`: exact derivation showing that the first
  successful transmission attempt $M$ follows `txAttemptsMeasure p_s`, specialized to the
  pinching-antenna WPCN packet-success indicator inside the effective transmission region
  $d(x_p) \le d_{\max}$.

## Source correspondence

* §II.C, Eq. (6) (`AoI_PA_WPCN.tex:188-191`) → Appendix A, Eq. (A.1) (`AoI_PA_WPCN.tex:450-460`):
  `isFullChargeSlot_unique`, `firstFullChargeSlot`, `firstFullChargeSlot_eq_iff`,
  `measure_isFullChargeSlot_eq_chargingSlotsMeasure_singleton`,
  `hasLaw_firstFullChargeSlot_chargingSlotsMeasure`, `hasLaw_firstFullChargeSlot_pa`.
* §II.C, Eqs. (8)–(9) (`AoI_PA_WPCN.tex:214-248`) → Appendix A, Eq. (A.5)
  (`AoI_PA_WPCN.tex:498-503`): `firstTxSuccessSlot`, `firstTxSuccessSlot_eq_iff`,
  `hasLaw_firstTxSuccessSlot_txAttemptsMeasure`, `hasLaw_firstTxSuccessSlot_pa`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_05947

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### 1. Uniqueness of `IsFullChargeSlot` and the First Full-Charge Stopping Time -/

/-- For a strictly positive battery threshold $B_{\max} > 0$, any slot satisfying
`IsFullChargeSlot E B_max k` must have index $k \ge 1$. -/
theorem isFullChargeSlot_pos {E : ℕ → ℝ} {B_max : ℝ} (hB : 0 < B_max) {k : ℕ}
    (hk : IsFullChargeSlot E B_max k) :
    1 ≤ k := by
  by_contra h
  have hk0 : k = 0 := by omega
  rw [hk0, isFullChargeSlot_iff] at hk
  have hzero : ∑ i ∈ Finset.Icc 1 0, E i = 0 := by simp
  linarith [hk.2]

private lemma isFullChargeSlot_not_lt {E : ℕ → ℝ} (hE : ∀ i, 0 ≤ E i) {B_max : ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsFullChargeSlot E B_max k₁) (h₂ : IsFullChargeSlot E B_max k₂) :
    ¬ k₁ < k₂ := by
  intro hlt
  have hsub : Finset.Icc 1 k₁ ⊆ Finset.Ico 1 k₂ := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
    omega
  have hsum : ∑ i ∈ Finset.Icc 1 k₁, E i ≤ ∑ i ∈ Finset.Ico 1 k₂, E i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hE i
  rw [isFullChargeSlot_iff] at h₁ h₂
  linarith [h₁.2, h₂.1]

/-- If per-slot harvested energies are non-negative, at most one time slot can satisfy
`IsFullChargeSlot E B_max`. -/
theorem isFullChargeSlot_unique {E : ℕ → ℝ} (hE : ∀ i, 0 ≤ E i) {B_max : ℝ} {k₁ k₂ : ℕ}
    (h₁ : IsFullChargeSlot E B_max k₁) (h₂ : IsFullChargeSlot E B_max k₂) :
    k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact absurd hlt (isFullChargeSlot_not_lt hE h₁ h₂)
  · rfl
  · exact absurd hgt (isFullChargeSlot_not_lt hE h₂ h₁)

/-- First time slot at which the cumulative harvested energy reaches capacitor capacity $B_{\max}$,
returning `0` on sample paths that never reach full charge. -/
@[nolint defsWithUnderscore]
def firstFullChargeSlot {Ω : Type*} (E : ℕ → Ω → ℝ) (B_max : ℝ) (ω : Ω) : ℕ := by
  classical exact if h : ∃ k : ℕ, IsFullChargeSlot (fun i ↦ E i ω) B_max k then Nat.find h else 0

/-- Unfolding definition of `firstFullChargeSlot`. -/
theorem firstFullChargeSlot_def {Ω : Type*} (E : ℕ → Ω → ℝ) (B_max : ℝ) (ω : Ω) :
    firstFullChargeSlot E B_max ω =
      by classical exact
        if h : ∃ k : ℕ, IsFullChargeSlot (fun i ↦ E i ω) B_max k then Nat.find h else 0 := by
  rfl

/-- For non-negative per-slot energies and any slot index $k \ge 1$, `firstFullChargeSlot E B_max ω`
equals $k$ if and only if slot $k$ satisfies `IsFullChargeSlot`. -/
theorem firstFullChargeSlot_eq_iff {Ω : Type*} {E : ℕ → Ω → ℝ} {B_max : ℝ} {ω : Ω}
    (hE : ∀ i, 0 ≤ E i ω) {k : ℕ} (hk : 1 ≤ k) :
    firstFullChargeSlot E B_max ω = k ↔ IsFullChargeSlot (fun i ↦ E i ω) B_max k := by
  classical
  rw [firstFullChargeSlot_def]
  constructor
  · intro heq
    split_ifs at heq with h
    · rw [← heq]
      exact Nat.find_spec h
    · omega
  · intro hfc
    split_ifs with h
    · exact isFullChargeSlot_unique hE (Nat.find_spec h) hfc
    · exact absurd ⟨k, hfc⟩ h

private lemma measurableSet_isFullChargeSlot {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ} (hE : ∀ i, Measurable (E i)) (B_max : ℝ) (k : ℕ) :
    MeasurableSet {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max k} := by
  have h1 : Measurable (fun ω ↦ ∑ i ∈ Finset.Ico 1 k, E i ω) :=
    Finset.measurable_sum (Finset.Ico 1 k) fun i _ ↦ hE i
  have h2 : Measurable (fun ω ↦ ∑ i ∈ Finset.Icc 1 k, E i ω) :=
    Finset.measurable_sum (Finset.Icc 1 k) fun i _ ↦ hE i
  have hset : {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max k} =
      {ω | (∑ i ∈ Finset.Ico 1 k, E i ω) < B_max} ∩
        {ω | B_max ≤ ∑ i ∈ Finset.Icc 1 k, E i ω} := by
    ext ω
    simp [isFullChargeSlot_iff]
  rw [hset]
  exact (measurableSet_lt h1 measurable_const).inter (measurableSet_le measurable_const h2)

/-- If every per-slot harvested energy $E_i$ is measurable, then the first full-charge stopping time
`firstFullChargeSlot E B_max` is measurable. -/
theorem measurable_firstFullChargeSlot {Ω : Type*} [MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ} (hE : ∀ i, Measurable (E i)) (B_max : ℝ) :
    Measurable (firstFullChargeSlot E B_max) := by
  classical
  refine measurable_to_countable' fun k ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0
    have hset : firstFullChargeSlot E B_max ⁻¹' {0} =
        {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max 0} ∪
          (⋃ m : ℕ, {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max m})ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion,
        mem_ofPred_eq, firstFullChargeSlot_def]
      split_ifs with h
      · constructor
        · intro h0
          left
          rw [← h0]
          exact Nat.find_spec h
        · rintro (h0 | hno)
          · exact Nat.eq_zero_of_le_zero (Nat.find_min' h h0)
          · exact absurd h hno
      · exact ⟨fun _ ↦ Or.inr h, fun _ ↦ rfl⟩
    rw [hset]
    exact (measurableSet_isFullChargeSlot hE B_max 0).union
      (MeasurableSet.iUnion fun m ↦ measurableSet_isFullChargeSlot hE B_max m).compl
  · have hset : firstFullChargeSlot E B_max ⁻¹' {k} =
        {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max k} ∩
          ⋂ m : {m : ℕ // m < k}, {ω | IsFullChargeSlot (fun i ↦ E i ω) B_max m.1}ᶜ := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_ofPred_eq, Subtype.forall, firstFullChargeSlot_def]
      split_ifs with h
      · exact Nat.find_eq_iff h
      · exact ⟨fun h0 ↦ absurd h0.symm hk0, fun hfc ↦ absurd ⟨k, hfc.1⟩ h⟩
    rw [hset]
    exact (measurableSet_isFullChargeSlot hE B_max k).inter
      (MeasurableSet.iInter fun m ↦ (measurableSet_isFullChargeSlot hE B_max m.1).compl)

/-! ### 2. Exact Negative-Binomial Charging Duration Law -/

private lemma ring_multichoose_natCast (n k : ℕ) :
    Ring.multichoose (n : ℝ) k = (Nat.multichoose n k : ℝ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Ring.multichoose_zero_succ, Nat.multichoose_zero_succ]
  | succ n ih =>
    induction k with
    | zero => simp
    | succ k ihk =>
      rw [Nat.cast_succ, Ring.multichoose_succ_succ, Nat.multichoose_succ_succ, Nat.cast_add,
        ih (k + 1), ← Nat.cast_succ, ihk]

private lemma chargingSlotsMeasure_singleton_of_lt {K k : ℕ} (hk : k < K) (p : ℝ) :
    chargingSlotsMeasure K p {k} = 0 := by
  rw [chargingSlotsMeasure_def, Measure.map_apply (by fun_prop) (MeasurableSet.singleton k)]
  have hempty : (fun m : ℕ ↦ m + K) ⁻¹' {k} = ∅ := by
    ext m
    simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    omega
  rw [hempty, measure_empty]

private lemma chargingSlotsMeasure_singleton_add {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) (j : ℕ) :
    chargingSlotsMeasure K p {j + K} =
      ENNReal.ofReal ((((j + K - 1).choose (K - 1) : ℕ) : ℝ) * p ^ K * (1 - p) ^ j) := by
  have : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (K : ℝ) p) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure (Nat.cast_nonneg K) hp hp1
  rw [chargingSlotsMeasure_def, Measure.map_apply (by fun_prop) (MeasurableSet.singleton (j + K))]
  have hpre : (fun m : ℕ ↦ m + K) ⁻¹' {j + K} = {j} := by
    ext m
    simp only [mem_preimage, mem_singleton_iff]
    omega
  rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
    TauCeti.Probability.negativeBinomialMeasure_real_singleton (Nat.cast_nonneg K) hp hp1 j,
    TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg K) j,
    show Real.rpow p (K : ℝ) = p ^ K from Real.rpow_natCast p K,
    ring_multichoose_natCast, Nat.multichoose_eq]
  have hchoose : (K + j - 1).choose j = (j + K - 1).choose (K - 1) := by
    have h1 : K + j - 1 = j + K - 1 := by omega
    have h2 : j + K - 1 - (K - 1) = j := by omega
    have h3 : K - 1 ≤ j + K - 1 := by omega
    rw [h1, ← Nat.choose_symm h3, h2]
  rw [hchoose]

private lemma sum_bernoulli_eq_card_filter {γ : ℕ → ℝ} (hγ : ∀ i, γ i = 0 ∨ γ i = 1)
    (s : Finset ℕ) :
    (∑ i ∈ s, γ i) = ((s.filter (fun i ↦ γ i = 1)).card : ℝ) := by
  have hite : ∑ i ∈ s, γ i = ∑ i ∈ s, if γ i = 1 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases hγ i with h0 | h1
    · rw [h0]
      split_ifs with h
      · norm_num at h
      · rfl
    · rw [h1]
      split_ifs with h
      · rfl
      · exact absurd rfl h
  rw [hite, Finset.sum_boole]

private lemma cylinder_subset_eq {Ω : Type*} {γ : ℕ → Ω → ℝ} {j K : ℕ} {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁ ⊆ Finset.Ico 1 (j + K)) {ω : Ω}
    (hω₁ : ∀ i ∈ Finset.Icc 1 (j + K), γ i ω = if i ∈ insert (j + K) S₁ then (1 : ℝ) else 0)
    (hω₂ : ∀ i ∈ Finset.Icc 1 (j + K), γ i ω = if i ∈ insert (j + K) S₂ then (1 : ℝ) else 0) :
    S₁ ⊆ S₂ := by
  intro i hi
  have hiIco : i ∈ Finset.Ico 1 (j + K) := hS₁ hi
  have hiIcc : i ∈ Finset.Icc 1 (j + K) := by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hiIco ⊢
    omega
  have hine : i ≠ j + K := by
    simp only [Finset.mem_Ico] at hiIco
    omega
  have h1 := hω₁ i hiIcc
  have h2 := hω₂ i hiIcc
  split_ifs at h1 with hm1
  · split_ifs at h2 with hm2
    · exact (Finset.mem_insert.mp hm2).resolve_left hine
    · linarith
  · exact absurd (Finset.mem_insert_of_mem hi) hm1

/-- For an i.i.d. Bernoulli($p$) LoS process $\gamma : \mathbb{N} \to \Omega \to \{0, 1\}$, the
probability that slot $k$ is the exact full-charge slot under threshold $B_{\max} > 0$ and per-LoS
harvested energy $E_{\mathrm{LoS}} > 0$ equals the singleton mass of
`chargingSlotsMeasure ⌈B_max / E_los⌉₊ p` at $k$. -/
theorem measure_isFullChargeSlot_eq_chargingSlotsMeasure_singleton
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {p B_max E_los : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal p)
    (hB : 0 < B_max) (hE : 0 < E_los) (k : ℕ) :
    P {ω | IsFullChargeSlot (fun i ↦ γ i ω * E_los) B_max k} =
      chargingSlotsMeasure ⌈B_max / E_los⌉₊ p {k} := by
  set K := ⌈B_max / E_los⌉₊ with hK_def
  have hKpos : 1 ≤ K := Nat.ceil_pos.mpr (div_pos hB hE)
  by_cases hlt : k < K
  · rw [chargingSlotsMeasure_singleton_of_lt hlt p]
    have hempty : {ω | IsFullChargeSlot (fun i ↦ γ i ω * E_los) B_max k} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hfc
      have hk1 : 1 ≤ k := isFullChargeSlot_pos hB hfc
      rw [isFullChargeSlot_bernoulli_iff (fun i ↦ h_val i ω) hB hE hk1, ← hK_def,
        sum_bernoulli_eq_card_filter (fun i ↦ h_val i ω)] at hfc
      have hcard_eq : ((Finset.Ico 1 k).filter (fun i ↦ γ i ω = 1)).card = K - 1 :=
        Nat.cast_injective hfc.1
      have hcard_le : ((Finset.Ico 1 k).filter (fun i ↦ γ i ω = 1)).card ≤ k - 1 := by
        calc
          ((Finset.Ico 1 k).filter (fun i ↦ γ i ω = 1)).card ≤ (Finset.Ico 1 k).card :=
            Finset.card_filter_le _ _
          _ = k - 1 := Nat.card_Ico 1 k
      omega
    rw [hempty, measure_empty]
  · push Not at hlt
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + K := ⟨k - K, by omega⟩
    have hk1 : 1 ≤ j + K := by omega
    rw [chargingSlotsMeasure_singleton_add hKpos hp hp1 j]
    let cyl : Finset ℕ → Set Ω := fun S ↦
      ⋂ i ∈ Finset.Icc 1 (j + K), {ω | γ i ω = if i ∈ insert (j + K) S then (1 : ℝ) else 0}
    have hdecomp : {ω | IsFullChargeSlot (fun i ↦ γ i ω * E_los) B_max (j + K)} =
        ⋃ S ∈ (Finset.Ico 1 (j + K)).powersetCard (K - 1), cyl S := by
      ext ω
      rw [mem_ofPred_eq, isFullChargeSlot_bernoulli_iff (fun i ↦ h_val i ω) hB hE hk1, ← hK_def,
        sum_bernoulli_eq_card_filter (fun i ↦ h_val i ω)]
      simp only [mem_iUnion, cyl, mem_iInter, mem_ofPred_eq, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hcard, hlast⟩
        refine ⟨(Finset.Ico 1 (j + K)).filter (fun i ↦ γ i ω = 1),
          ⟨Finset.filter_subset _ _, Nat.cast_injective hcard⟩, ?_⟩
        intro i hi
        simp only [Finset.mem_Icc] at hi
        by_cases hilast : i = j + K
        · subst hilast
          have hmem :
              j + K ∈ insert (j + K) ((Finset.Ico 1 (j + K)).filter (fun i ↦ γ i ω = 1)) :=
            Finset.mem_insert_self _ _
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
          exact hlast
        · have hiIco : i ∈ Finset.Ico 1 (j + K) := by
            simp only [Finset.mem_Ico]
            omega
          split_ifs with hmem
          · simp only [Finset.mem_insert, hilast, false_or, Finset.mem_filter] at hmem
            exact hmem.2
          · simp only [Finset.mem_insert, hilast, false_or, Finset.mem_filter, hiIco,
              true_and] at hmem
            exact (h_val i ω).resolve_right hmem
      · rintro ⟨S, ⟨hSsub, hScard⟩, hcyl⟩
        have hlast : γ (j + K) ω = 1 := by
          have h := hcyl (j + K) (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)
          split_ifs at h with hmem
          · exact h
          · exact absurd (Finset.mem_insert_self _ _) hmem
        have hfilt : (Finset.Ico 1 (j + K)).filter (fun i ↦ γ i ω = 1) = S := by
          ext i
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hiIco, hi1⟩
            have hiIcc : i ∈ Finset.Icc 1 (j + K) := by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hiIco ⊢
              omega
            have hine : i ≠ j + K := by
              simp only [Finset.mem_Ico] at hiIco
              omega
            have h := hcyl i hiIcc
            split_ifs at h with hmem
            · exact (Finset.mem_insert.mp hmem).resolve_left hine
            · linarith
          · intro hiS
            have hiIco : i ∈ Finset.Ico 1 (j + K) := hSsub hiS
            have hiIcc : i ∈ Finset.Icc 1 (j + K) := by
              simp only [Finset.mem_Ico, Finset.mem_Icc] at hiIco ⊢
              omega
            have h := hcyl i hiIcc
            refine ⟨hiIco, ?_⟩
            split_ifs at h with hmem
            · exact h
            · exact absurd (Finset.mem_insert_of_mem hiS) hmem
        rw [hfilt, hScard]
        exact ⟨rfl, hlast⟩
    have hdisj : Set.PairwiseDisjoint (↑((Finset.Ico 1 (j + K)).powersetCard (K - 1)) :
        Set (Finset ℕ)) cyl := by
      intro S₁ hS₁ S₂ hS₂ hne
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS₁ hS₂
      rw [Function.onFun, Set.disjoint_left]
      intro ω hω₁ hω₂
      have h1 : ∀ i ∈ Finset.Icc 1 (j + K),
          γ i ω = if i ∈ insert (j + K) S₁ then (1 : ℝ) else 0 :=
        fun i hi ↦ mem_iInter₂.mp hω₁ i hi
      have h2 : ∀ i ∈ Finset.Icc 1 (j + K),
          γ i ω = if i ∈ insert (j + K) S₂ then (1 : ℝ) else 0 :=
        fun i hi ↦ mem_iInter₂.mp hω₂ i hi
      exact hne (Finset.Subset.antisymm
        (cylinder_subset_eq hS₁.1 h1 h2) (cylinder_subset_eq hS₂.1 h2 h1))
    have hcyl_meas : ∀ S ∈ (Finset.Ico 1 (j + K)).powersetCard (K - 1), MeasurableSet (cyl S) :=
      fun S _ ↦ Finset.measurableSet_biInter _ fun i _ ↦ (h_meas i) (MeasurableSet.singleton _)
    have hprob0 : ∀ i, P {ω | γ i ω = 0} = ENNReal.ofReal (1 - p) := by
      intro i
      have hcompl : {ω | γ i ω = 0} = {ω | γ i ω = 1}ᶜ := by
        ext ω
        simp only [mem_ofPred_eq, mem_compl_iff]
        rcases h_val i ω with h0 | h1
        · rw [h0]; exact ⟨fun _ ↦ by norm_num, fun _ ↦ rfl⟩
        · rw [h1]; exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd rfl h⟩
      have hmeas1 : MeasurableSet {ω | γ i ω = 1} := (h_meas i) (MeasurableSet.singleton 1)
      rw [hcompl, prob_compl_eq_one_sub hmeas1, h_prob i,
        ← ENNReal.ofReal_one, ENNReal.ofReal_sub 1 hp.le]
    have hcyl_prob : ∀ S ∈ (Finset.Ico 1 (j + K)).powersetCard (K - 1),
        P (cyl S) = ENNReal.ofReal (p ^ K * (1 - p) ^ j) := by
      intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hbi : P (cyl S) =
          ∏ i ∈ Finset.Icc 1 (j + K),
            P {ω | γ i ω = if i ∈ insert (j + K) S then (1 : ℝ) else 0} :=
        h_indep.meas_biInter fun i _ ↦
          ⟨{if i ∈ insert (j + K) S then (1 : ℝ) else 0}, MeasurableSet.singleton _, rfl⟩
      rw [hbi]
      have hfactor : ∀ i ∈ Finset.Icc 1 (j + K),
          P {ω | γ i ω = if i ∈ insert (j + K) S then (1 : ℝ) else 0} =
            if i ∈ insert (j + K) S then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
        intro i _
        split_ifs
        · exact h_prob i
        · exact hprob0 i
      rw [Finset.prod_congr rfl hfactor, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have hsub_ins : insert (j + K) S ⊆ Finset.Icc 1 (j + K) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩
        · have hiIco := hS.1 hiS
          simp only [Finset.mem_Ico, Finset.mem_Icc] at hiIco ⊢
          omega
      have hnotmem : j + K ∉ S := fun hmem ↦ by
        have hiIco := hS.1 hmem
        simp only [Finset.mem_Ico] at hiIco
        omega
      have hfilt1 : (Finset.Icc 1 (j + K)).filter (fun i ↦ i ∈ insert (j + K) S) =
          insert (j + K) S := by
        ext i
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub_ins h, h⟩⟩
      have hfilt2 : (Finset.Icc 1 (j + K)).filter (fun i ↦ i ∉ insert (j + K) S) =
          Finset.Icc 1 (j + K) \ insert (j + K) S := by
        ext i
        simp [Finset.mem_sdiff]
      have hcard1 : (insert (j + K) S).card = K := by
        rw [Finset.card_insert_of_notMem hnotmem, hS.2]
        omega
      have hcard2 : (Finset.Icc 1 (j + K) \ insert (j + K) S).card = j := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ins, Nat.card_Icc, hcard1]
        omega
      rw [hfilt1, hfilt2, hcard1, hcard2, ← ENNReal.ofReal_pow hp.le,
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hp1), ← ENNReal.ofReal_mul (pow_nonneg hp.le K)]
    rw [hdecomp, measure_biUnion_finset hdisj hcyl_meas,
      Finset.sum_congr rfl hcyl_prob, Finset.sum_const, Finset.card_powersetCard, Nat.card_Ico,
      nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- Under an i.i.d. Bernoulli($p$) LoS process $\gamma : \mathbb{N} \to \Omega \to \{0, 1\}$, the
first full-charge stopping time `firstFullChargeSlot (fun i ω ↦ γ i ω * E_los) B_max` has exact law
`chargingSlotsMeasure ⌈B_max / E_los⌉₊ p`. -/
theorem hasLaw_firstFullChargeSlot_chargingSlotsMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {p B_max E_los : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal p)
    (hB : 0 < B_max) (hE : 0 < E_los) :
    HasLaw (firstFullChargeSlot (fun i ω ↦ γ i ω * E_los) B_max)
      (chargingSlotsMeasure ⌈B_max / E_los⌉₊ p) P := by
  have hX_meas : Measurable (firstFullChargeSlot (fun i ω ↦ γ i ω * E_los) B_max) :=
    measurable_firstFullChargeSlot (fun i ↦ (h_meas i).mul_const E_los) B_max
  refine ⟨hX_meas.aemeasurable, ?_⟩
  let X := firstFullChargeSlot (fun i ω ↦ γ i ω * E_los) B_max
  let μ := chargingSlotsMeasure ⌈B_max / E_los⌉₊ p
  have : IsProbabilityMeasure (P.map X) :=
    ⟨by rw [Measure.map_apply hX_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure μ := isProbabilityMeasure_chargingSlotsMeasure _ hp hp1
  have hpos_eq : ∀ k : ℕ, 1 ≤ k → (P.map X) {k} = μ {k} := by
    intro k hk
    rw [Measure.map_apply hX_meas (MeasurableSet.singleton k)]
    have hpre : X ⁻¹' {k} = {ω | IsFullChargeSlot (fun i ↦ γ i ω * E_los) B_max k} := by
      ext ω
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      exact firstFullChargeSlot_eq_iff (fun i ↦ by
        rcases h_val i ω with h0 | h1
        · rw [h0, zero_mul]
        · rw [h1, one_mul]; exact hE.le) hk
    rw [hpre]
    exact measure_isFullChargeSlot_eq_chargingSlotsMeasure_singleton
      h_meas h_val h_indep hp hp1 h_prob hB hE k
  have htsum_univ : ∀ ν : Measure ℕ, [IsProbabilityMeasure ν] → ∑' k : ℕ, ν {k} = 1 := by
    intro ν _
    have huniv : (⋃ k : ℕ, ({k} : Set ℕ)) = Set.univ := by
      ext k
      simp
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ MeasurableSet.singleton _), huniv, measure_univ]
  have hμ0 : μ {0} = 0 :=
    chargingSlotsMeasure_singleton_of_lt (Nat.ceil_pos.mpr (div_pos hB hE)) p
  have hsum_pos : ∑' k : ℕ, (P.map X) {k + 1} = 1 := by
    calc
      ∑' k : ℕ, (P.map X) {k + 1} = ∑' k : ℕ, μ {k + 1} :=
        tsum_congr fun k ↦ hpos_eq (k + 1) (Nat.succ_pos k)
      _ = μ {0} + ∑' k : ℕ, μ {k + 1} := by rw [hμ0, zero_add]
      _ = ∑' k : ℕ, μ {k} :=
        (tsum_eq_zero_add' (f := fun k : ℕ ↦ μ {k}) CompleteLattice.summable).symm
      _ = 1 := htsum_univ μ
  have hmap0 : (P.map X) {0} = 0 := by
    have htot : (P.map X) {0} + 1 = 0 + 1 := by
      calc
        (P.map X) {0} + 1 = (P.map X) {0} + ∑' k : ℕ, (P.map X) {k + 1} := by rw [hsum_pos]
        _ = ∑' k : ℕ, (P.map X) {k} :=
          (tsum_eq_zero_add' (f := fun k : ℕ ↦ (P.map X) {k}) CompleteLattice.summable).symm
        _ = 0 + 1 := by rw [zero_add, htsum_univ (P.map X)]
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp htot
  refine Measure.ext_of_singleton fun k ↦ ?_
  cases k with
  | zero => rw [hmap0, hμ0]
  | succ k => exact hpos_eq (k + 1) (Nat.succ_pos k)

/-- Specialization of `hasLaw_firstFullChargeSlot_chargingSlotsMeasure` to the pinching-antenna
WPCN harvested-energy process: under i.i.d. Bernoulli($p(x_p)$) LoS blockage indicators, the first
full-charge slot follows `chargingSlotsMeasure (requiredLosSlots ...) (losProb ...)`. -/
theorem hasLaw_firstFullChargeSlot_pa
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {β B_max η_eh P_w η Δ_T h_w : ℝ} (hβ : 0 ≤ β) (hB : 0 < B_max) (hη_eh : 0 < η_eh)
    (hP : 0 < P_w) (hη : 0 < η) (hΔ : 0 < Δ_T) (hh : h_w ≠ 0) (x_p x_u y_u : ℝ)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal (losProb β x_p x_u y_u h_w)) :
    HasLaw
      (firstFullChargeSlot
        (fun i ω ↦ harvestedEnergy η_eh P_w Δ_T (γ i ω) η x_p x_u y_u h_w) B_max)
      (chargingSlotsMeasure
        (requiredLosSlots B_max η_eh P_w η Δ_T x_p x_u y_u h_w)
        (losProb β x_p x_u y_u h_w))
      P := by
  have hE_eq :
      (fun i ω ↦ harvestedEnergy η_eh P_w Δ_T (γ i ω) η x_p x_u y_u h_w) =
        fun i ω ↦ γ i ω * losHarvestedEnergy η_eh P_w Δ_T η x_p x_u y_u h_w := by
    funext i ω
    rcases h_val i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [hE_eq, requiredLosSlots_eq_ceil_div_losHarvestedEnergy hh]
  exact hasLaw_firstFullChargeSlot_chargingSlotsMeasure h_meas h_val h_indep
    (losProb_pos β x_p x_u y_u h_w) (losProb_le_one hβ x_p x_u y_u h_w) h_prob hB
    (losHarvestedEnergy_pos hη_eh hP hΔ hη hh x_p x_u y_u)

/-! ### 3. Exact Geometric Transmission-Attempt Law -/

/-- First transmission attempt index $M \ge 1$ at which a Bernoulli packet-success indicator
$\xi(i, \omega) \in \{0, 1\}$ equals $1$, defined as the unit-threshold specialization
`firstFullChargeSlot ξ 1`. -/
@[nolint defsWithUnderscore]
def firstTxSuccessSlot {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  firstFullChargeSlot ξ 1 ω

/-- Unfolding definition of `firstTxSuccessSlot`. -/
theorem firstTxSuccessSlot_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    firstTxSuccessSlot ξ ω = firstFullChargeSlot ξ 1 ω := by
  rfl

/-- If every per-attempt indicator $\xi_i$ is measurable, then `firstTxSuccessSlot ξ` is
measurable. -/
theorem measurable_firstTxSuccessSlot {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i)) :
    Measurable (firstTxSuccessSlot ξ) :=
  measurable_firstFullChargeSlot hξ 1

/-- For a $\{0, 1\}$-valued sequence $\xi$ and slot index $k \ge 1$, `IsFullChargeSlot ξ 1 k` holds
if and only if all prior slots $1 \le i < k$ failed ($\xi(i) = 0$) and slot $k$ succeeded
($\xi(k) = 1$). -/
theorem isFullChargeSlot_one_bernoulli_iff {ξ : ℕ → ℝ} (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    IsFullChargeSlot ξ 1 k ↔ (∀ i ∈ Finset.Ico 1 k, ξ i = 0) ∧ ξ k = 1 := by
  have hmul : ξ = fun i ↦ ξ i * 1 := by
    funext i
    rw [mul_one]
  conv_lhs => rw [hmul]
  rw [isFullChargeSlot_bernoulli_iff hξ zero_lt_one zero_lt_one hk]
  have hceil : ⌈(1 : ℝ) / 1⌉₊ = 1 := by norm_num
  rw [hceil]
  simp only [tsub_self, Nat.cast_zero]
  have hnonneg : ∀ i ∈ Finset.Ico 1 k, 0 ≤ ξ i := fun i _ ↦ by
    rcases hξ i with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  rw [Finset.sum_eq_zero_iff_of_nonneg hnonneg]

/-- For a $\{0, 1\}$-valued indicator process $\xi$ and attempt index $k \ge 1$,
`firstTxSuccessSlot ξ ω = k` if and only if attempts $1, \dots, k - 1$ all failed and attempt $k$
succeeded. -/
theorem firstTxSuccessSlot_eq_iff {Ω : Type*} {ξ : ℕ → Ω → ℝ} {ω : Ω}
    (hξ : ∀ i, ξ i ω = 0 ∨ ξ i ω = 1) {k : ℕ} (hk : 1 ≤ k) :
    firstTxSuccessSlot ξ ω = k ↔ (∀ i ∈ Finset.Ico 1 k, ξ i ω = 0) ∧ ξ k ω = 1 := by
  have hnonneg : ∀ i, 0 ≤ ξ i ω := fun i ↦ by
    rcases hξ i with h0 | h1
    · rw [h0]
    · rw [h1]; exact zero_le_one
  rw [firstTxSuccessSlot_def, firstFullChargeSlot_eq_iff hnonneg hk,
    isFullChargeSlot_one_bernoulli_iff hξ hk]

/-- For an i.i.d. Bernoulli($p_{\mathrm{s}}$) packet-success process $\xi$ with nonzero success
probability $p_{\mathrm{s}} \in (0, 1]$, the first successful attempt index `firstTxSuccessSlot ξ`
follows `txAttemptsMeasure p_s`. -/
theorem hasLaw_firstTxSuccessSlot_txAttemptsMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (ξ i))
    (h_val : ∀ i ω, ξ i ω = 0 ∨ ξ i ω = 1) (h_indep : iIndepFun ξ P)
    {p_s : unitInterval} (hp_s : p_s ≠ 0)
    (h_prob : ∀ i, P {ω | ξ i ω = 1} = ENNReal.ofReal (p_s : ℝ)) :
    HasLaw (firstTxSuccessSlot ξ) (txAttemptsMeasure p_s) P := by
  have hp0 : 0 < (p_s : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_s)
  have hceil : ⌈(1 : ℝ) / 1⌉₊ = 1 := by norm_num
  have hfun : firstTxSuccessSlot ξ = firstFullChargeSlot (fun i ω ↦ ξ i ω * 1) 1 := by
    funext ω
    simp only [mul_one]
    rfl
  rw [hfun, txAttemptsMeasure_eq_chargingSlotsMeasure_one hp_s, ← hceil]
  exact hasLaw_firstFullChargeSlot_chargingSlotsMeasure h_meas h_val h_indep
    hp0 p_s.2.2 h_prob zero_lt_one zero_lt_one

/-- Specialization of `hasLaw_firstTxSuccessSlot_txAttemptsMeasure` to the pinching-antenna WPCN
packet-success indicator $\mathbb{I}(R(i, x_p) \ge D)$ inside the effective transmission region
$d(x_p) \le d_{\max}$: under i.i.d. Bernoulli($p(x_p)$) LoS indicators across transmission attempts,
the number of attempts $M$ until the first successful packet reception follows
`txAttemptsMeasure` with success probability $p_{\mathrm{s}}(x_p)$. -/
theorem hasLaw_firstTxSuccessSlot_pa
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : ℕ → Ω → ℝ} (h_meas : ∀ i, Measurable (γ i))
    (h_val : ∀ i ω, γ i ω = 0 ∨ γ i ω = 1) (h_indep : iIndepFun γ P)
    {β B Δ_T D B_max η σ_sq h_w : ℝ} (hβ : 0 ≤ β) (hB : 0 < B) (hΔ : 0 < Δ_T)
    (hD : 0 < D) (hBmax : 0 < B_max) (hη : 0 < η) (hσ : 0 < σ_sq) (hh : h_w ≠ 0)
    (x_p x_u y_u : ℝ)
    (hdist : paIotDist x_p x_u y_u h_w ≤ maxEffectiveDist B_max η D B Δ_T σ_sq)
    (h_prob : ∀ i, P {ω | γ i ω = 1} = ENNReal.ofReal (losProb β x_p x_u y_u h_w)) :
    HasLaw
      (firstTxSuccessSlot (fun i ω ↦
        if D ≤ achievableThroughput B Δ_T B_max σ_sq (γ i ω) η x_p x_u y_u h_w
        then (1 : ℝ) else 0))
      (txAttemptsMeasure
        ⟨txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
          ⟨txSuccessProb_nonneg β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
           txSuccessProb_le_one hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w⟩⟩)
      P := by
  have hξ_eq :
      (fun i ω ↦
        if D ≤ achievableThroughput B Δ_T B_max σ_sq (γ i ω) η x_p x_u y_u h_w
        then (1 : ℝ) else 0) = γ := by
    funext i ω
    rcases h_val i ω with h0 | h1
    · rw [h0, achievableThroughput_zero]
      split_ifs with h
      · exact absurd h (not_le.mpr hD)
      · rfl
    · rw [h1]
      split_ifs with h
      · rfl
      · exact absurd
          ((achievableThroughput_one_ge_iff_paIotDist_le
            hB hΔ hD hBmax hη hσ hh x_p x_u y_u).mpr hdist) h
  have hps_eq : txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w =
      losProb β x_p x_u y_u h_w := by
    rw [txSuccessProb_def]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hdist h
  have hps_ne :
      (⟨txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
        ⟨txSuccessProb_nonneg β B_max η D B Δ_T σ_sq x_p x_u y_u h_w,
         txSuccessProb_le_one hβ B_max η D B Δ_T σ_sq x_p x_u y_u h_w⟩⟩ : unitInterval) ≠ 0 := by
    intro h0
    have hval0 : txSuccessProb β B_max η D B Δ_T σ_sq x_p x_u y_u h_w = 0 :=
      congrArg Subtype.val h0
    rw [hps_eq] at hval0
    exact (losProb_pos β x_p x_u y_u h_w).ne' hval0
  rw [hξ_eq]
  refine hasLaw_firstTxSuccessSlot_txAttemptsMeasure h_meas h_val h_indep hps_ne fun i ↦ ?_
  simpa [hps_eq] using h_prob i

end Papers.arxiv_2511_05947

end
