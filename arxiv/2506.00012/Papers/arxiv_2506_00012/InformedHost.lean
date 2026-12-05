module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mo Li, "Understanding the Monty Hall
   Problem Through a Quantum Measurement Analogy", arXiv:2506.00012 (v1),
   https://arxiv.org/abs/2506.00012v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2506_00012.Combinatorics

/-!
# Bayesian and Expectation-Conservation Analysis for an Informed Host

This module formalizes the informed-host model of the `(N, m, k, r)` generalized Monty Hall
problem on a finite uniform probability space (`MeasureTheory.Measure.uniformOfFinset`), proving
the Bayesian posterior win probabilities for staying and switching, conservation of expected
prizes across measurement, and the exact threshold for when switching outperforms staying.

## Main declarations

- `Papers.arxiv_2506_00012.IsInformedPolicy`: predicate that a host selection rule always opens
  `k` unchosen doors revealing `r` prizes.
- `Papers.arxiv_2506_00012.exists_informedPolicy`: existence of an informed policy whenever
  `r ≤ k`, `r + 1 ≤ m`, and `k - r + 1 ≤ N - m`.
- `Papers.arxiv_2506_00012.informedMeasure`: uniform probability measure over prize
  configurations and remaining unopened switch doors induced by an informed host policy.
- `Papers.arxiv_2506_00012.informed_host_stay`: `P(S₁ | E) = m / N`.
- `Papers.arxiv_2506_00012.informed_switch_given_stay_win` and
  `Papers.arxiv_2506_00012.informed_switch_given_stay_lose`: conditional switching win
  probabilities given `S₁` and `S₀`.
- `Papers.arxiv_2506_00012.informed_host_switch`:
  `P(win by switching | E) = ((m / N) * (N - 1) - r) / (N - k - 1)`.
- `Papers.arxiv_2506_00012.informed_expectation_conservation`:
  `P(S₁ | E) + r + (N - k - 1) * P(win by switching | E) = m`.
- `Papers.arxiv_2506_00012.informed_switch_advantage_iff`:
  `P(S₁ | E) < P(win by switching | E) ↔ r * N < m * k`.

## Source correspondence

- `main.tex` (`arXiv:2506.00012v1`), Section 3.2.1 (lines 96–139,
  Equations `eq:informed_host_stay` and `eq:informed_host_switch`) and Section 4.3.2 (lines
  319–352).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_00012

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

/-- An informed host policy selects, for every `m`-prize configuration `P`, a `k`-element subset
of unchosen doors revealing `r` prizes. -/
def IsInformedPolicy (N m k r : ℕ) (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N)) : Prop :=
  ∀ P ∈ prizeConfigs N m, policy P ∈ revealChoices N k r c P

@[simp]
lemma isInformedPolicy_iff {N m k r : ℕ} {c : Fin N}
    {policy : Finset (Fin N) → Finset (Fin N)} :
    IsInformedPolicy N m k r c policy ↔
      ∀ P ∈ prizeConfigs N m, policy P ∈ revealChoices N k r c P := by
  rfl

/-- Existence of an informed host policy whenever `r ≤ k`, `r + 1 ≤ m`, and
`k - r + 1 ≤ N - m`. -/
theorem exists_informedPolicy {N m k r : ℕ} (c : Fin N) (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) :
    ∃ policy, IsInformedPolicy N m k r c policy := by
  classical
  refine ⟨fun P ↦ if hP : P ∈ prizeConfigs N m then
    (revealChoices_nonempty hrk hrm hkNm c hP).choose else ∅, ?_⟩
  intro P hP
  dsimp only
  split_ifs
  exact (revealChoices_nonempty hrk hrm hkNm c hP).choose_spec

/-- Sample space of `(prize set, switch door)` pairs induced by an informed host policy. -/
def informedSampleFinset (N m : ℕ) (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N)) : Finset (Finset (Fin N) × Fin N) :=
  (prizeConfigs N m).biUnion fun P ↦ (switchDoors N c (policy P)).image (P, ·)

/-- Uniform probability measure on `informedSampleFinset N m c policy`. -/
noncomputable def informedMeasure (N m : ℕ) (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N)) : Measure (Finset (Fin N) × Fin N) :=
  Measure.uniformOfFinset (informedSampleFinset N m c policy)

/-- Event `S₁`: the contestant's initially selected door `c` contains a prize. -/
def informedStayWin {N : ℕ} (c : Fin N) : Set (Finset (Fin N) × Fin N) :=
  {ω | c ∈ ω.1}

/-- Event `S₀`: the contestant's initially selected door `c` does not contain a prize. -/
def informedStayLose {N : ℕ} (c : Fin N) : Set (Finset (Fin N) × Fin N) :=
  {ω | c ∉ ω.1}

lemma informedStayLose_eq_compl {N : ℕ} (c : Fin N) :
    informedStayLose c = (informedStayWin c)ᶜ := by
  rfl

/-- Event `E`: the host opens `k` unchosen doors revealing exactly `r` prizes. -/
def informedReveal (N k r : ℕ) (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N)) : Set (Finset (Fin N) × Fin N) :=
  {ω | policy ω.1 ∈ revealChoices N k r c ω.1}

/-- Event `W`: switching to the chosen unopened door `ω.2` wins a prize. -/
def informedSwitchWin {N : ℕ} : Set (Finset (Fin N) × Fin N) :=
  {ω | ω.2 ∈ ω.1}

private lemma uniformOfFinset_apply_filter {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (s : Set α) (p : α → Prop)
    [DecidablePred p] (hp : ∀ x ∈ S, x ∈ s ↔ p x) :
    Measure.uniformOfFinset S s = ((S.filter p).card : ℝ≥0∞) / S.card := by
  classical
  rw [Measure.uniformOfFinset_apply]
  congr 3
  exact filter_congr hp

private lemma isFiniteMeasure_uniformOfFinset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) :
    IsFiniteMeasure (Measure.uniformOfFinset S) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  by_cases h0 : S.card = 0
  · simp [h0]
  · exact ENNReal.div_lt_top (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr h0)

private lemma card_informedSampleFinset_filter {N m : ℕ} (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N))
    (p : Finset (Fin N) × Fin N → Prop) [DecidablePred p] :
    ((informedSampleFinset N m c policy).filter p).card =
      ∑ P ∈ prizeConfigs N m, ((switchDoors N c (policy P)).filter (fun d ↦ p (P, d))).card := by
  rw [informedSampleFinset, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun P _ ↦ ?_
    rw [filter_image, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  · intro P₁ _ P₂ _ hne
    exact disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [mem_filter, mem_image] at h1 h2
      rcases h1.1 with ⟨d₁, _, rfl⟩
      rcases h2.1 with ⟨d₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

private lemma card_informedSampleFinset {N m k r : ℕ} (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    (informedSampleFinset N m c policy).card = N.choose m * (N - k - 1) := by
  have h1 : (informedSampleFinset N m c policy).card =
      ((informedSampleFinset N m c policy).filter (fun _ ↦ True)).card := by
    simp
  rw [h1, card_informedSampleFinset_filter]
  have hsum : ∑ P ∈ prizeConfigs N m, ((switchDoors N c (policy P)).filter (fun _ ↦ True)).card =
      ∑ P ∈ prizeConfigs N m, (N - k - 1) := by
    refine sum_congr rfl fun P hP ↦ ?_
    simp only [filter_true]
    exact card_switchDoors (mem_revealChoices_iff.mp (hpol P hP)).1
  rw [hsum, sum_const, card_prizeConfigs, smul_eq_mul]

private lemma card_informedSample_stayWin {N m k r : ℕ} (hm : 1 ≤ m) (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∈ ω.1)).card =
      (N - 1).choose (m - 1) * (N - k - 1) := by
  rw [card_informedSampleFinset_filter]
  have hsplit : ∑ P ∈ prizeConfigs N m,
      ((switchDoors N c (policy P)).filter (fun _ ↦ c ∈ P)).card =
      ∑ P ∈ (prizeConfigs N m).filter (fun P ↦ c ∈ P), (N - k - 1) := by
    rw [sum_filter]
    refine sum_congr rfl fun P hP ↦ ?_
    by_cases hcP : c ∈ P
    · have hcard := card_switchDoors (mem_revealChoices_iff.mp (hpol P hP)).1
      simp [hcP, hcard]
    · simp [hcP]
  rw [hsplit, sum_const, card_prizeConfigs_mem hm c, smul_eq_mul]

private lemma card_informedSample_stayLose {N m k r : ℕ} (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∉ ω.1)).card =
      (N - 1).choose m * (N - k - 1) := by
  rw [card_informedSampleFinset_filter]
  have hsplit : ∑ P ∈ prizeConfigs N m,
      ((switchDoors N c (policy P)).filter (fun _ ↦ c ∉ P)).card =
      ∑ P ∈ (prizeConfigs N m).filter (fun P ↦ c ∉ P), (N - k - 1) := by
    rw [sum_filter]
    refine sum_congr rfl fun P hP ↦ ?_
    by_cases hcP : c ∈ P
    · simp [hcP]
    · have hcard := card_switchDoors (mem_revealChoices_iff.mp (hpol P hP)).1
      simp [hcP, hcard]
  rw [hsplit, sum_const, card_prizeConfigs_notMem c, smul_eq_mul]

private lemma card_informedSample_switchWin_filter {N m k r : ℕ} (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy)
    (q : Finset (Fin N) → Prop) [DecidablePred q] :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ q ω.1 ∧ ω.2 ∈ ω.1)).card =
      ∑ P ∈ (prizeConfigs N m).filter q, if c ∈ P then m - 1 - r else m - r := by
  rw [card_informedSampleFinset_filter, sum_filter]
  refine sum_congr rfl fun P hP ↦ ?_
  by_cases hq : q P
  · have heq : (switchDoors N c (policy P)).filter (fun d ↦ q P ∧ d ∈ P) =
        switchDoors N c (policy P) ∩ P := by
      ext d
      simp [hq]
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hq)), heq]
    exact card_switchDoors_inter_prize hP (hpol P hP)
  · simp [hq]

private lemma card_informedSample_switchWin_inter_stayWin {N m k r : ℕ} (hm : 1 ≤ m) (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∈ ω.1 ∧ ω.2 ∈ ω.1)).card =
      (N - 1).choose (m - 1) * (m - 1 - r) := by
  rw [card_informedSample_switchWin_filter c hpol (fun P ↦ c ∈ P)]
  have hconst : ∑ P ∈ (prizeConfigs N m).filter (fun P ↦ c ∈ P),
      (if c ∈ P then m - 1 - r else m - r) =
      ∑ _P ∈ (prizeConfigs N m).filter (fun P ↦ c ∈ P), (m - 1 - r) :=
    sum_congr rfl fun P hP ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (mem_filter.mp hP).2))
  rw [hconst, sum_const, card_prizeConfigs_mem hm c, smul_eq_mul]

private lemma card_informedSample_switchWin_inter_stayLose {N m k r : ℕ} (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∉ ω.1 ∧ ω.2 ∈ ω.1)).card =
      (N - 1).choose m * (m - r) := by
  rw [card_informedSample_switchWin_filter c hpol (fun P ↦ c ∉ P)]
  have hconst : ∑ P ∈ (prizeConfigs N m).filter (fun P ↦ c ∉ P),
      (if c ∈ P then m - 1 - r else m - r) =
      ∑ _P ∈ (prizeConfigs N m).filter (fun P ↦ c ∉ P), (m - r) :=
    sum_congr rfl fun P hP ↦ ite_eq_right_iff.mpr (fun h ↦ False.elim ((mem_filter.mp hP).2 h))
  rw [hconst, sum_const, card_prizeConfigs_notMem c, smul_eq_mul]

private lemma card_informedSample_switchWin {N m k r : ℕ} (hm : 1 ≤ m) (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    ((informedSampleFinset N m c policy).filter (fun ω ↦ ω.2 ∈ ω.1)).card =
      (N - 1).choose (m - 1) * (m - 1 - r) + (N - 1).choose m * (m - r) := by
  have heq : (informedSampleFinset N m c policy).filter (fun ω ↦ ω.2 ∈ ω.1) =
      ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∈ ω.1 ∧ ω.2 ∈ ω.1)) ∪
      ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∉ ω.1 ∧ ω.2 ∈ ω.1)) := by
    ext ω
    simp only [mem_filter, mem_union]
    tauto
  have hdisj : Disjoint
      ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∈ ω.1 ∧ ω.2 ∈ ω.1))
      ((informedSampleFinset N m c policy).filter (fun ω ↦ c ∉ ω.1 ∧ ω.2 ∈ ω.1)) :=
    disjoint_left.mpr fun ω h1 h2 ↦ (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  rw [heq, card_union_of_disjoint hdisj,
    card_informedSample_switchWin_inter_stayWin hm c hpol,
    card_informedSample_switchWin_inter_stayLose c hpol]

private lemma informedSampleFinset_subset_reveal {N m k r : ℕ} (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    (informedSampleFinset N m c policy : Set (Finset (Fin N) × Fin N)) ⊆
      informedReveal N k r c policy := by
  intro ω hω
  simp only [mem_coe, informedSampleFinset, mem_biUnion, mem_image] at hω
  rcases hω with ⟨P, hP, _, _, rfl⟩
  exact hpol P hP

private lemma informedSampleFinset_card_ne_zero {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedSampleFinset N m c policy).card ≠ 0 := by
  rw [card_informedSampleFinset c hpol]
  exact Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos hmN)) (by omega)

private lemma choose_absorption_stayWin_real {N m : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (N.choose m : ℝ) * (m : ℝ) = (N : ℝ) * ((N - 1).choose (m - 1) : ℝ) := by
  have h := choose_absorption_prize (m := N) (r := N - m) (by omega)
  have hsym1 : N.choose (N - m) = N.choose m := Nat.choose_symm hmN
  have hsym2 : (N - 1).choose (N - m) = (N - 1).choose (m - 1) := by
    have h1 : N - 1 - (N - m) = m - 1 := by omega
    rw [← h1]
    exact (Nat.choose_symm (by omega : N - m ≤ N - 1)).symm
  have hsub : N - (N - m) = m := by omega
  rw [hsym1, hsym2, hsub] at h
  exact_mod_cast h

private lemma choose_absorption_stayLose_real {N m : ℕ} (hmN : m ≤ N) :
    (N.choose m : ℝ) * ((N : ℝ) - m) = (N : ℝ) * ((N - 1).choose m : ℝ) := by
  have h := choose_absorption_prize hmN
  have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - m := Nat.cast_sub hmN
  rw [← hsub]
  exact_mod_cast h

/-- Under valid parameter bounds, `informedMeasure` is a probability measure. -/
theorem isProbabilityMeasure_informedMeasure {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    IsProbabilityMeasure (informedMeasure N m c policy) := by
  refine ⟨?_⟩
  have hne0 := informedSampleFinset_card_ne_zero hmN hkN c hpol
  rw [informedMeasure, uniformOfFinset_apply_filter (informedSampleFinset N m c policy)
    Set.univ (fun _ ↦ True) (fun _ _ ↦ by simp), filter_true,
    ENNReal.div_self (Nat.cast_ne_zero.mpr hne0) (ENNReal.natCast_ne_top _)]

/-- Under an informed host policy, the conditioning event `E` holds across the entire sample
space (`P(E) = 1`), so conditioning on `E` leaves `informedMeasure` unchanged. -/
theorem informedMeasure_cond_reveal {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N) (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)} (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy)[|informedReveal N k r c policy] =
      informedMeasure N m c policy := by
  classical
  have hne0 := informedSampleFinset_card_ne_zero hmN hkN c hpol
  have hsub := informedSampleFinset_subset_reveal c hpol
  refine Measure.ext fun s _ ↦ ?_
  rw [cond_apply MeasurableSet.of_discrete _ s]
  have hE1 : informedMeasure N m c policy (informedReveal N k r c policy) = 1 := by
    rw [informedMeasure, uniformOfFinset_apply_filter (informedSampleFinset N m c policy)
      (informedReveal N k r c policy) (fun _ ↦ True)
      (fun ω hω ↦ ⟨fun _ ↦ trivial, fun _ ↦ hsub (mem_coe.mpr hω)⟩), filter_true,
      ENNReal.div_self (Nat.cast_ne_zero.mpr hne0) (ENNReal.natCast_ne_top _)]
  have hinter : informedMeasure N m c policy (informedReveal N k r c policy ∩ s) =
      informedMeasure N m c policy s := by
    rw [informedMeasure, uniformOfFinset_apply_filter (informedSampleFinset N m c policy)
        (informedReveal N k r c policy ∩ s) (· ∈ s)
        (fun ω hω ↦ ⟨fun ⟨_, hs⟩ ↦ hs, fun hs ↦ ⟨hsub (mem_coe.mpr hω), hs⟩⟩),
      uniformOfFinset_apply_filter (informedSampleFinset N m c policy) s (· ∈ s)
        (fun _ _ ↦ Iff.rfl)]
  rw [hE1, inv_one, one_mul, hinter]

/-- Prior probability of winning by staying under an informed host: `P(S₁) = m / N`. -/
theorem informed_prior_stay_win {N m k r : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy).real (informedStayWin c) = (m : ℝ) / N := by
  rw [Measure.real, informedMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_informedSample_stayWin hm c hpol, card_informedSampleFinset c hpol,
    Nat.cast_mul, Nat.cast_mul]
  have hk0 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : ((N.choose m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmN))
  have habs := choose_absorption_stayWin_real hm hmN
  field_simp [hk0, hN0, hch0]
  linarith

/-- Prior probability of losing by staying under an informed host: `P(S₀) = (N - m) / N`. -/
theorem informed_prior_stay_lose {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy).real (informedStayLose c) = ((N : ℝ) - m) / N := by
  rw [Measure.real, informedMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1) (fun _ _ ↦ Iff.rfl),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_informedSample_stayLose c hpol, card_informedSampleFinset c hpol,
    Nat.cast_mul, Nat.cast_mul]
  have hk0 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : ((N.choose m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmN))
  have habs := choose_absorption_stayLose_real hmN
  field_simp [hk0, hN0, hch0]
  linarith

/-- Complement identity `P(S₀) = 1 - P(S₁)` under an informed host (`main.tex` line 102). -/
theorem informed_prior_stay_lose_eq_one_sub {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy).real (informedStayLose c) =
      1 - (informedMeasure N m c policy).real (informedStayWin c) := by
  have hprob : IsProbabilityMeasure (informedMeasure N m c policy) :=
    isProbabilityMeasure_informedMeasure hmN hkN c hpol
  rw [informedStayLose_eq_compl, Measure.real,
    prob_compl_eq_one_sub (μ := informedMeasure N m c policy) MeasurableSet.of_discrete,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

private lemma informed_likelihood_eq_one {N m k r : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy)
    (s : Set (Finset (Fin N) × Fin N)) (p : Finset (Fin N) × Fin N → Prop) [DecidablePred p]
    (hps : ∀ ω, ω ∈ s ↔ p ω)
    (hpos_card : ((informedSampleFinset N m c policy).filter p).card ≠ 0) :
    (informedMeasure N m c policy)[informedReveal N k r c policy | s] = 1 := by
  rw [cond_apply MeasurableSet.of_discrete]
  have hsub := informedSampleFinset_subset_reveal c hpol
  have hs_eq : informedMeasure N m c policy s =
      (((informedSampleFinset N m c policy).filter p).card : ℝ≥0∞) /
        (informedSampleFinset N m c policy).card :=
    uniformOfFinset_apply_filter (informedSampleFinset N m c policy) s p
      (fun ω _ ↦ hps ω)
  have heq_meas : informedMeasure N m c policy (s ∩ informedReveal N k r c policy) =
      informedMeasure N m c policy s := by
    rw [informedMeasure, uniformOfFinset_apply_filter (informedSampleFinset N m c policy)
      (s ∩ informedReveal N k r c policy) p
      (fun ω hω ↦ ⟨fun ⟨h1, _⟩ ↦ (hps ω).mp h1,
        fun h1 ↦ ⟨(hps ω).mpr h1, hsub (mem_coe.mpr hω)⟩⟩)]
    exact hs_eq.symm
  rw [heq_meas, hs_eq]
  have hpos : (((informedSampleFinset N m c policy).filter p).card : ℝ≥0∞) /
      (informedSampleFinset N m c policy).card ≠ 0 := by
    rw [div_eq_mul_inv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos_card)
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have htop : (((informedSampleFinset N m c policy).filter p).card : ℝ≥0∞) /
      (informedSampleFinset N m c policy).card ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
      (Nat.cast_ne_zero.mpr (informedSampleFinset_card_ne_zero hmN hkN c hpol))
  exact ENNReal.inv_mul_cancel hpos htop

/-- Likelihood `P(E | S₁) = 1` for a fully-informed host (`main.tex` line 108). -/
theorem informed_likelihood_stay_win {N m k r : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy)[informedReveal N k r c policy | informedStayWin c] = 1 := by
  refine informed_likelihood_eq_one hmN hkN c hpol (informedStayWin c) (fun ω ↦ c ∈ ω.1)
    (fun _ ↦ Iff.rfl) ?_
  rw [card_informedSample_stayWin hm c hpol]
  exact Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos (by omega))) (by omega)

/-- Likelihood `P(E | S₀) = 1` for a fully-informed host (`main.tex` line 109). -/
theorem informed_likelihood_stay_lose {N m k r : ℕ} (hmN : m + 1 ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    (informedMeasure N m c policy)[informedReveal N k r c policy | informedStayLose c] = 1 := by
  refine informed_likelihood_eq_one (by omega) hkN c hpol (informedStayLose c)
    (fun ω ↦ c ∉ ω.1) (fun _ ↦ Iff.rfl) ?_
  rw [card_informedSample_stayLose c hpol]
  exact Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos (by omega))) (by omega)

/-- Bayes' theorem decomposition for `P(S₁ | E)` under an informed host (`eq:informed_host_stay`,
line 116). -/
theorem informed_host_stay_bayes {N m k r : ℕ} (c : Fin N)
    (policy : Finset (Fin N) → Finset (Fin N)) :
    (informedMeasure N m c policy)[informedStayWin c | informedReveal N k r c policy] =
      ((informedMeasure N m c policy)[informedReveal N k r c policy | informedStayWin c] *
          informedMeasure N m c policy (informedStayWin c)) /
        ((informedMeasure N m c policy)[informedReveal N k r c policy | informedStayWin c] *
            informedMeasure N m c policy (informedStayWin c) +
          (informedMeasure N m c policy)[informedReveal N k r c policy | informedStayLose c] *
            informedMeasure N m c policy (informedStayLose c)) := by
  have hfin : IsFiniteMeasure (informedMeasure N m c policy) := by
    rw [informedMeasure]
    exact isFiniteMeasure_uniformOfFinset _
  rw [informedStayLose_eq_compl,
    cond_add_cond_compl_eq MeasurableSet.of_discrete (informedMeasure N m c policy),
    cond_eq_inv_mul_cond_mul MeasurableSet.of_discrete MeasurableSet.of_discrete
      (informedMeasure N m c policy),
    ENNReal.div_eq_inv_mul, mul_assoc]

/-- Posterior probability of winning by staying under an informed host (`eq:informed_host_stay`):
`P(S₁ | E) = m / N`. -/
theorem informed_host_stay {N m k r : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
      (informedStayWin c) = (m : ℝ) / N := by
  rw [informedMeasure_cond_reveal hmN hkN c hpol, informed_prior_stay_win hm hmN hkN c hpol]

/-- Conditional probability of winning by switching given `S₁` under an informed host
(`main.tex` line 128): `P(win by switching | S₁) = (m - 1 - r) / (N - k - 1)`. -/
theorem informed_switch_given_stay_win {N m k r : ℕ} (hrm : r + 1 ≤ m) (hmN : m ≤ N)
    (hkN : k + 1 < N) (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedStayWin c]).real informedSwitchWin =
      ((m : ℝ) - 1 - r) / ((N : ℝ) - k - 1) := by
  have hm : 1 ≤ m := by omega
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, informedMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1 ∧ ω.2 ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_informedSample_stayWin hm c hpol, card_informedSample_switchWin_inter_stayWin hm c hpol,
    Nat.cast_mul, Nat.cast_mul]
  have hS : ((informedSampleFinset N m c policy).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (informedSampleFinset_card_ne_zero hmN hkN c hpol)
  have hch : (((N - 1).choose (m - 1) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hk0 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub1 : ((m - 1 - r : ℕ) : ℝ) = (m : ℝ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one]
  have hsub2 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub1, ← hsub2]
  field_simp [hS, hch, hk0]

/-- Conditional probability of winning by switching given `S₀` under an informed host
(`main.tex` line 128): `P(win by switching | S₀) = (m - r) / (N - k - 1)`. -/
theorem informed_switch_given_stay_lose {N m k r : ℕ} (hrm : r ≤ m) (hmN : m + 1 ≤ N)
    (hkN : k + 1 < N) (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedStayLose c]).real informedSwitchWin =
      ((m : ℝ) - r) / ((N : ℝ) - k - 1) := by
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, informedMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1) (fun _ _ ↦ Iff.rfl),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1 ∧ ω.2 ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_informedSample_stayLose c hpol, card_informedSample_switchWin_inter_stayLose c hpol,
    Nat.cast_mul, Nat.cast_mul]
  have hS : ((informedSampleFinset N m c policy).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (informedSampleFinset_card_ne_zero (by omega) hkN c hpol)
  have hch : (((N - 1).choose m : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hk0 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub1 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub hrm
  have hsub2 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub1, ← hsub2]
  field_simp [hS, hch, hk0]

/-- Posterior probability of winning by switching under an informed host
(`eq:informed_host_switch`):
`P(win by switching | E) = ((m / N) * (N - 1) - r) / (N - k - 1)`. -/
theorem informed_host_switch {N m k r : ℕ} (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N)
    {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
      informedSwitchWin =
      (((m : ℝ) / N) * ((N : ℝ) - 1) - (r : ℝ)) / ((N : ℝ) - k - 1) := by
  have hm : 1 ≤ m := by omega
  have hmN : m ≤ N := by omega
  have hkN : k + 1 < N := by omega
  rw [informedMeasure_cond_reveal hmN hkN c hpol, Measure.real, informedMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ ω.2 ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    card_informedSample_switchWin hm c hpol, card_informedSampleFinset c hpol,
    Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hk0 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch0 : ((N.choose m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hmN))
  have habs1 := choose_absorption_stayWin_real hm hmN
  have habs2 := choose_absorption_stayLose_real hmN
  have hsub1 : ((m - 1 - r : ℕ) : ℝ) = (m : ℝ) - 1 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one]
  have hsub2 : ((m - r : ℕ) : ℝ) = (m : ℝ) - (r : ℝ) := Nat.cast_sub (by omega)
  have hsub3 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [hsub3] at hk0
  rw [hsub1, hsub2, hsub3]
  field_simp [hk0, hN0, hch0]
  nlinarith

/-- Single-fraction form of `informed_host_switch` (`main.tex` line 134):
`P(win by switching | E) = (m * (N - 1) - r * N) / (N * (N - k - 1))`. -/
theorem informed_host_switch_eq_ratio {N m k r : ℕ} (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
      informedSwitchWin =
      ((m : ℝ) * ((N : ℝ) - 1) - (r : ℝ) * N) / ((N : ℝ) * ((N : ℝ) - k - 1)) := by
  rw [informed_host_switch hrm hkNm c hpol]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (N : ℝ) - k - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast (by omega : k + 1 < N)
    linarith
  field_simp [hN0, hk0]

/-- Conservation of expected prizes across measurement (`main.tex` Section 4.3.2, lines 335–352):
`P(S₁ | E) + r + (N - k - 1) * P(win by switching | E) = m`. -/
theorem informed_expectation_conservation {N m k r : ℕ} (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
        (informedStayWin c) + (r : ℝ) +
      ((N : ℝ) - k - 1) *
        ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
          informedSwitchWin = (m : ℝ) := by
  have hm : 1 ≤ m := by omega
  have hmN : m ≤ N := by omega
  have hkN : k + 1 < N := by omega
  rw [informed_host_stay hm hmN hkN c hpol, informed_host_switch hrm hkNm c hpol]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (N : ℝ) - k - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hkN
    linarith
  field_simp [hN0, hk0]
  ring

/-- Switching strictly increases the winning probability under an informed host if and only if
`r * N < m * k`. -/
theorem informed_switch_advantage_iff {N m k r : ℕ} (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) {policy : Finset (Fin N) → Finset (Fin N)}
    (hpol : IsInformedPolicy N m k r c policy) :
    ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
        (informedStayWin c) <
      ((informedMeasure N m c policy)[|informedReveal N k r c policy]).real
        informedSwitchWin ↔ r * N < m * k := by
  have hm : 1 ≤ m := by omega
  have hmN : m ≤ N := by omega
  have hkN : k + 1 < N := by omega
  rw [informed_host_stay hm hmN hkN c hpol, informed_host_switch hrm hkNm c hpol]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < (N : ℝ) - k - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hkN
    linarith
  rw [div_lt_div_iff₀ hNpos hkpos]
  have hdiff : ((m : ℝ) / N * ((N : ℝ) - 1) - r) * N - (m : ℝ) * ((N : ℝ) - k - 1) =
      (m : ℝ) * k - (r : ℝ) * N := by
    field_simp [ne_of_gt hNpos]
    ring
  constructor
  · intro hlt
    have hpos : (0 : ℝ) < (m : ℝ) * k - (r : ℝ) * N := by linarith
    have hcast : ((r * N : ℕ) : ℝ) < ((m * k : ℕ) : ℝ) := by
      push_cast
      linarith
    exact Nat.cast_lt.mp hcast
  · intro hlt
    have hcast : ((r * N : ℕ) : ℝ) < ((m * k : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
    push_cast at hcast
    linarith

end

end Papers.arxiv_2506_00012
