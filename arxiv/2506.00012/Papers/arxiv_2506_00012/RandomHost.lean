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
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

/-!
# Bayesian and Hypergeometric Analysis for a Random Host

This module formalizes the random-host model of the `(N, m, k, r)` generalized Monty Hall
problem on a finite uniform probability space (`MeasureTheory.Measure.uniformOfFinset`), proving
the hypergeometric conditional likelihoods `P(E | S₁)` and `P(E | S₀)`, the conditioned
partition law of total probability, Bayes' theorem derivation of `P(S₁ | E) = (m - r) / (N - k)`,
the invariance of winning probability when switching
(`P(win by switching | E) = (m - r) / (N - k)`), and the symmetry of all unopened doors.

## Main declarations

- `Papers.arxiv_2506_00012.randomMeasure`: uniform probability measure over triples `(P, O, d)`
  of `m`-prize configurations, `k`-subsets of unchosen doors opened randomly by the host, and
  unopened switch doors.
- `Papers.arxiv_2506_00012.cond_total_probability_partition`: conditioned law of total
  probability `μ[W | E] = μ[W | E ∩ S₁] * μ[S₁ | E] + μ[W | E ∩ S₁ᶜ] * μ[S₁ᶜ | E]`.
- `Papers.arxiv_2506_00012.cond_bayes_partition`: Bayes' theorem over a binary partition
  `{S₁, S₁ᶜ}`.
- `Papers.arxiv_2506_00012.random_likelihood_stay_win` and
  `Papers.arxiv_2506_00012.random_likelihood_stay_lose`: hypergeometric conditional
  likelihoods `P(E | S₁)` and `P(E | S₀)`.
- `Papers.arxiv_2506_00012.random_host_stay`: `P(S₁ | E) = (m - r) / (N - k)`.
- `Papers.arxiv_2506_00012.random_host_stay_lose`: `P(S₀ | E) = (N - m - k + r) / (N - k)`.
- `Papers.arxiv_2506_00012.random_switch_given_stay_win_reveal` and
  `Papers.arxiv_2506_00012.random_switch_given_stay_lose_reveal`: conditional switching win
  probabilities given `E ∩ S₁` and `E ∩ S₀`.
- `Papers.arxiv_2506_00012.random_host_switch`: `P(win by switching | E) = (m - r) / (N - k)`.
- `Papers.arxiv_2506_00012.random_switch_eq_stay`: switching offers no advantage over staying
  under a random host.
- `Papers.arxiv_2506_00012.random_unopened_door_prize_prob`: every unopened door has conditional
  prize probability `(m - r) / (N - k)`.

## Source correspondence

- `main.tex` (`arXiv:2506.00012v1`), Section 3.2.2 (lines
  144–249, Equations `eq:random_host_stay`, `eq:random_host_switch`, and
  `eq:random_host_switch_bayes_noinformation`) and Section 4.3.1 (lines 284–317).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_00012

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

/-- Sample space of triples `(P, O, d)` for a random host: `P` is an `m`-prize configuration,
`O` is a `k`-subset of unchosen doors, and `d` is one of the `N - k - 1` remaining unopened
doors. -/
def randomSampleFinset (N m k : ℕ) (c : Fin N) :
    Finset (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  (prizeConfigs N m).biUnion fun P ↦
    (hostChoices N k c).biUnion fun O ↦
      (switchDoors N c O).image fun d ↦ (P, O, d)

/-- Uniform probability measure over `randomSampleFinset N m k c`. -/
noncomputable def randomMeasure (N m k : ℕ) (c : Fin N) :
    Measure (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  Measure.uniformOfFinset (randomSampleFinset N m k c)

/-- Event `S₁`: the contestant's initially selected door `c` contains a prize. -/
def randomStayWin {N : ℕ} (c : Fin N) : Set (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  {ω | c ∈ ω.1}

/-- Event `S₀`: the contestant's initially selected door `c` does not contain a prize. -/
def randomStayLose {N : ℕ} (c : Fin N) : Set (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  {ω | c ∉ ω.1}

lemma randomStayLose_eq_compl {N : ℕ} (c : Fin N) :
    randomStayLose c = (randomStayWin c)ᶜ := by
  rfl

/-- Event `E`: the host opens `k` doors revealing exactly `r` prizes. -/
def randomReveal {N : ℕ} (r : ℕ) : Set (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  {ω | (ω.2.1 ∩ ω.1).card = r}

/-- Event `W`: switching to the chosen unopened door `ω.2.2` wins a prize. -/
def randomSwitchWin {N : ℕ} : Set (Finset (Fin N) × Finset (Fin N) × Fin N) :=
  {ω | ω.2.2 ∈ ω.1}

/-- Law of total probability under conditioning (`main.tex` lines 182–214):
for any finite measure `μ` and measurable events `S₁, E`,
`μ[W | E] = μ[W | E ∩ S₁] * μ[S₁ | E] + μ[W | E ∩ S₁ᶜ] * μ[S₁ᶜ | E]`. -/
theorem cond_total_probability_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S₁ E W : Set Ω} (hS₁ : MeasurableSet S₁) (hE : MeasurableSet E) :
    μ[W | E] = μ[W | E ∩ S₁] * μ[S₁ | E] + μ[W | E ∩ S₁ᶜ] * μ[S₁ᶜ | E] := by
  simpa [cond_cond_eq_cond_inter hE hS₁ μ, cond_cond_eq_cond_inter hE hS₁.compl μ] using
    (cond_add_cond_compl_eq hS₁ (μ[|E]) (t := W)).symm

/-- Bayes' theorem on a binary partition `{S₁, S₁ᶜ}` (`main.tex` lines 116 and 160):
`μ[S₁ | E] = (μ[E | S₁] * μ S₁) / (μ[E | S₁] * μ S₁ + μ[E | S₁ᶜ] * μ S₁ᶜ)`. -/
theorem cond_bayes_partition {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {S₁ E : Set Ω} (hS₁ : MeasurableSet S₁) (hE : MeasurableSet E) :
    μ[S₁ | E] = (μ[E | S₁] * μ S₁) / (μ[E | S₁] * μ S₁ + μ[E | S₁ᶜ] * μ S₁ᶜ) := by
  rw [cond_add_cond_compl_eq hS₁ μ, cond_eq_inv_mul_cond_mul hE hS₁ μ,
    ENNReal.div_eq_inv_mul, mul_assoc]

private lemma uniformOfFinset_apply_filter {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (s : Set α) (p : α → Prop) [DecidablePred p]
    (hp : ∀ x ∈ S, x ∈ s ↔ p x) :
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

private lemma card_randomSampleFinset_filter {N m k : ℕ} (c : Fin N)
    (p : Finset (Fin N) × Finset (Fin N) × Fin N → Prop) [DecidablePred p] :
    ((randomSampleFinset N m k c).filter p).card =
      ∑ P ∈ prizeConfigs N m, ∑ O ∈ hostChoices N k c,
        ((switchDoors N c O).filter (fun d ↦ p (P, O, d))).card := by
  rw [randomSampleFinset, filter_biUnion, card_biUnion]
  · refine sum_congr rfl fun P _ ↦ ?_
    rw [filter_biUnion, card_biUnion]
    · refine sum_congr rfl fun O _ ↦ ?_
      rw [filter_image, card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2)]
    · intro O₁ _ O₂ _ hne
      exact disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [mem_filter, mem_image] at h1 h2
        rcases h1.1 with ⟨d₁, _, rfl⟩
        rcases h2.1 with ⟨d₂, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro P₁ _ P₂ _ hne
    exact disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [mem_filter, mem_biUnion, mem_image] at h1 h2
      rcases h1.1 with ⟨O₁, _, d₁, _, rfl⟩
      rcases h2.1 with ⟨O₂, _, d₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm

private lemma card_randomSampleFinset {N m k : ℕ} (c : Fin N) :
    (randomSampleFinset N m k c).card =
      N.choose m * ((N - 1).choose k * (N - k - 1)) := by
  have h1 : (randomSampleFinset N m k c).card =
      ((randomSampleFinset N m k c).filter (fun _ ↦ True)).card := by simp
  rw [h1, card_randomSampleFinset_filter]
  have hinner : ∀ P ∈ prizeConfigs N m,
      ∑ O ∈ hostChoices N k c, ((switchDoors N c O).filter (fun _ ↦ True)).card =
        (N - 1).choose k * (N - k - 1) := by
    intro P _
    have hsum : ∑ O ∈ hostChoices N k c, ((switchDoors N c O).filter (fun _ ↦ True)).card =
        ∑ O ∈ hostChoices N k c, (N - k - 1) := by
      refine sum_congr rfl fun O hO ↦ ?_
      simp only [filter_true]
      exact card_switchDoors hO
    rw [hsum, sum_const, card_hostChoices, smul_eq_mul]
  rw [sum_congr rfl hinner, sum_const, card_prizeConfigs, smul_eq_mul]

private lemma card_randomSample_stay_aux {N m k : ℕ} (c : Fin N)
    (pP : Finset (Fin N) → Prop) [DecidablePred pP] {a : ℕ}
    (hP_count : ((prizeConfigs N m).filter pP).card = a) :
    ((randomSampleFinset N m k c).filter (fun ω ↦ pP ω.1)).card =
      a * ((N - 1).choose k * (N - k - 1)) := by
  rw [card_randomSampleFinset_filter]
  have houter : ∑ P ∈ prizeConfigs N m, ∑ O ∈ hostChoices N k c,
      ((switchDoors N c O).filter (fun _ ↦ pP P)).card =
      ∑ _P ∈ (prizeConfigs N m).filter pP, ((N - 1).choose k * (N - k - 1)) := by
    rw [sum_filter]
    refine sum_congr rfl fun P _ ↦ ?_
    by_cases hp : pP P
    · have hsum : ∑ O ∈ hostChoices N k c, ((switchDoors N c O).filter (fun _ ↦ True)).card =
          ∑ _O ∈ hostChoices N k c, (N - k - 1) := by
        refine sum_congr rfl fun O hO ↦ ?_
        simp only [filter_true]
        exact card_switchDoors hO
      simpa [hp] using hsum.trans (by rw [sum_const, card_hostChoices, smul_eq_mul])
    · simp [hp]
  rw [houter, sum_const, hP_count, smul_eq_mul]

private lemma card_randomSample_stayWin {N m k : ℕ} (hm : 1 ≤ m) (c : Fin N) :
    ((randomSampleFinset N m k c).filter (fun ω ↦ c ∈ ω.1)).card =
      (N - 1).choose (m - 1) * ((N - 1).choose k * (N - k - 1)) :=
  card_randomSample_stay_aux c (fun P ↦ c ∈ P) (card_prizeConfigs_mem hm c)

private lemma card_randomSample_stayLose {N m k : ℕ} (c : Fin N) :
    ((randomSampleFinset N m k c).filter (fun ω ↦ c ∉ ω.1)).card =
      (N - 1).choose m * ((N - 1).choose k * (N - k - 1)) :=
  card_randomSample_stay_aux c (fun P ↦ c ∉ P) (card_prizeConfigs_notMem c)

private lemma card_randomSample_stay_reveal_aux {N m k r : ℕ} (c : Fin N)
    (pP : Finset (Fin N) → Prop) [DecidablePred pP]
    (qD : Finset (Fin N) → Fin N → Prop) [DecidableRel qD]
    {a b g : ℕ} (hP_count : ((prizeConfigs N m).filter pP).card = a)
    (hb : ∀ P ∈ prizeConfigs N m, pP P → (revealChoices N k r c P).card = b)
    (hg : ∀ P ∈ prizeConfigs N m, pP P → ∀ O ∈ revealChoices N k r c P,
      ((switchDoors N c O).filter (qD P)).card = g) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ pP ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ qD ω.1 ω.2.2)).card =
      a * (b * g) := by
  rw [card_randomSampleFinset_filter]
  have houter : ∑ P ∈ prizeConfigs N m, ∑ O ∈ hostChoices N k c,
      ((switchDoors N c O).filter (fun d ↦ pP P ∧ (O ∩ P).card = r ∧ qD P d)).card =
      ∑ _P ∈ (prizeConfigs N m).filter pP, (b * g) := by
    rw [sum_filter]
    refine sum_congr rfl fun P hP ↦ ?_
    by_cases hp : pP P
    · have hfilt : (hostChoices N k c).filter (fun O ↦ (O ∩ P).card = r) =
          revealChoices N k r c P := by
        ext O; simp
      have hinner : ∑ O ∈ hostChoices N k c,
          ((switchDoors N c O).filter (fun d ↦ pP P ∧ (O ∩ P).card = r ∧ qD P d)).card =
          ∑ O ∈ revealChoices N k r c P, ((switchDoors N c O).filter (qD P)).card := by
        rw [← hfilt, sum_filter]
        refine sum_congr rfl fun O _ ↦ ?_
        by_cases hOP : (O ∩ P).card = r <;> simp [hp, hOP]
      have hconst : ∑ O ∈ revealChoices N k r c P, ((switchDoors N c O).filter (qD P)).card =
          ∑ _O ∈ revealChoices N k r c P, g :=
        sum_congr rfl fun O hO ↦ hg P hP hp O hO
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hp)), hinner, hconst, sum_const,
        hb P hP hp, smul_eq_mul]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp h))]
      exact Finset.sum_eq_zero fun O _ ↦ by simp [hp]
  rw [houter, sum_const, hP_count, smul_eq_mul]

private lemma card_randomSample_stayWin_inter_reveal {N m k r : ℕ} (hrk : r ≤ k) (hm : 1 ≤ m)
    (c : Fin N) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)).card =
      (N - 1).choose (m - 1) * (((m - 1).choose r * (N - m).choose (k - r)) * (N - k - 1)) := by
  have heq : (randomSampleFinset N m k c).filter (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r) =
      (randomSampleFinset N m k c).filter
        (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ True) := by
    ext ω; simp
  rw [heq]
  exact card_randomSample_stay_reveal_aux c (fun P ↦ c ∈ P) (fun _ _ ↦ True)
    (card_prizeConfigs_mem hm c)
    (fun P hP hcP ↦ by simpa [hcP] using card_revealChoices hrk c hP)
    (fun _ _ _ O hO ↦ by simpa using card_switchDoors (mem_revealChoices_iff.mp hO).1)

private lemma card_randomSample_stayLose_inter_reveal {N m k r : ℕ} (hrk : r ≤ k) (c : Fin N) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)).card =
      (N - 1).choose m * ((m.choose r * (N - m - 1).choose (k - r)) * (N - k - 1)) := by
  have heq : (randomSampleFinset N m k c).filter (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r) =
      (randomSampleFinset N m k c).filter
        (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ True) := by
    ext ω; simp
  rw [heq]
  exact card_randomSample_stay_reveal_aux c (fun P ↦ c ∉ P) (fun _ _ ↦ True)
    (card_prizeConfigs_notMem c)
    (fun P hP hcP ↦ by simpa [hcP] using card_revealChoices hrk c hP)
    (fun _ _ _ O hO ↦ by simpa using card_switchDoors (mem_revealChoices_iff.mp hO).1)

private lemma card_randomSample_reveal {N m k r : ℕ} (hrk : r ≤ k) (hm : 1 ≤ m) (c : Fin N) :
    ((randomSampleFinset N m k c).filter (fun ω ↦ (ω.2.1 ∩ ω.1).card = r)).card =
      (N - 1).choose (m - 1) * (((m - 1).choose r * (N - m).choose (k - r)) * (N - k - 1)) +
      (N - 1).choose m * ((m.choose r * (N - m - 1).choose (k - r)) * (N - k - 1)) := by
  have hsplit : (randomSampleFinset N m k c).filter (fun ω ↦ (ω.2.1 ∩ ω.1).card = r) =
      ((randomSampleFinset N m k c).filter (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)) ∪
      ((randomSampleFinset N m k c).filter (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)) := by
    ext ω
    simp only [mem_filter, mem_union]
    tauto
  have hdisj : Disjoint
      ((randomSampleFinset N m k c).filter (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r))
      ((randomSampleFinset N m k c).filter (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)) :=
    disjoint_left.mpr fun ω h1 h2 ↦ (mem_filter.mp h2).2.1 (mem_filter.mp h1).2.1
  rw [hsplit, card_union_of_disjoint hdisj, card_randomSample_stayWin_inter_reveal hrk hm c,
    card_randomSample_stayLose_inter_reveal hrk c]

private lemma card_randomSample_stayWin_reveal_switchWin {N m k r : ℕ} (hrk : r ≤ k) (hm : 1 ≤ m)
    (c : Fin N) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ ω.2.2 ∈ ω.1)).card =
      (N - 1).choose (m - 1) * (((m - 1).choose r * (N - m).choose (k - r)) * (m - 1 - r)) := by
  refine card_randomSample_stay_reveal_aux c (fun P ↦ c ∈ P) (fun P d ↦ d ∈ P)
    (card_prizeConfigs_mem hm c)
    (fun P hP hcP ↦ by simpa [hcP] using card_revealChoices hrk c hP)
    (fun P hP hcP O hO ↦ ?_)
  have heq : (switchDoors N c O).filter (fun d ↦ d ∈ P) = switchDoors N c O ∩ P := by
    ext d; simp [mem_filter, mem_inter]
  rw [heq]
  simpa [hcP] using card_switchDoors_inter_prize hP hO

private lemma card_randomSample_stayLose_reveal_switchWin {N m k r : ℕ} (hrk : r ≤ k) (c : Fin N) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ ω.2.2 ∈ ω.1)).card =
      (N - 1).choose m * ((m.choose r * (N - m - 1).choose (k - r)) * (m - r)) := by
  refine card_randomSample_stay_reveal_aux c (fun P ↦ c ∉ P) (fun P d ↦ d ∈ P)
    (card_prizeConfigs_notMem c)
    (fun P hP hcP ↦ by simpa [hcP] using card_revealChoices hrk c hP)
    (fun P hP hcP O hO ↦ ?_)
  have heq : (switchDoors N c O).filter (fun d ↦ d ∈ P) = switchDoors N c O ∩ P := by
    ext d; simp [mem_filter, mem_inter]
  rw [heq]
  simpa [hcP] using card_switchDoors_inter_prize hP hO

private lemma card_randomSampleFinset_ne_zero {N m k : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) :
    (randomSampleFinset N m k c).card ≠ 0 := by
  rw [card_randomSampleFinset]
  exact Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos hmN))
    (Nat.mul_ne_zero (Nat.ne_of_gt (Nat.choose_pos (by omega))) (by omega))

/-- Under valid parameter bounds, `randomMeasure` is a probability measure. -/
theorem isProbabilityMeasure_randomMeasure {N m k : ℕ} (hmN : m ≤ N) (hkN : k + 1 < N)
    (c : Fin N) :
    IsProbabilityMeasure (randomMeasure N m k c) := by
  refine ⟨?_⟩
  have hS := card_randomSampleFinset_ne_zero hmN hkN c
  rw [randomMeasure, uniformOfFinset_apply_filter (randomSampleFinset N m k c) Set.univ
    (fun _ ↦ True) (fun _ _ ↦ by simp), filter_true,
    ENNReal.div_self (Nat.cast_ne_zero.mpr hS) (ENNReal.natCast_ne_top _)]

private lemma ennreal_cond_ratio_cancel {a b c d e S : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hS : S ≠ 0) :
    ((a : ℝ≥0∞) * ((b : ℝ≥0∞) * (c : ℝ≥0∞)) / (S : ℝ≥0∞))⁻¹ *
        ((a : ℝ≥0∞) * ((d : ℝ≥0∞) * (e : ℝ≥0∞) * (c : ℝ≥0∞)) / (S : ℝ≥0∞)) =
      (d : ℝ≥0∞) * (e : ℝ≥0∞) / (b : ℝ≥0∞) := by
  have haE : (a : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr ha
  have hbE : (b : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hcE : (c : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have hSE : (S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hprod : (a : ℝ≥0∞) * ((b : ℝ≥0∞) * (c : ℝ≥0∞)) ≠ 0 :=
    mul_ne_zero haE (mul_ne_zero hbE hcE)
  rw [div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl hprod) (Or.inr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))),
    inv_inv, ENNReal.mul_inv (Or.inl haE) (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.mul_inv (Or.inl hbE) (Or.inl (ENNReal.natCast_ne_top _))]
  calc ((a : ℝ≥0∞)⁻¹ * ((b : ℝ≥0∞)⁻¹ * (c : ℝ≥0∞)⁻¹)) * (S : ℝ≥0∞) *
        ((a : ℝ≥0∞) * ((d : ℝ≥0∞) * (e : ℝ≥0∞) * (c : ℝ≥0∞)) * (S : ℝ≥0∞)⁻¹)
    _ = ((a : ℝ≥0∞) * (a : ℝ≥0∞)⁻¹) * ((c : ℝ≥0∞) * (c : ℝ≥0∞)⁻¹) *
        ((S : ℝ≥0∞) * (S : ℝ≥0∞)⁻¹) * ((d : ℝ≥0∞) * (e : ℝ≥0∞) * (b : ℝ≥0∞)⁻¹) := by ring
    _ = (d : ℝ≥0∞) * (e : ℝ≥0∞) / (b : ℝ≥0∞) := by
      rw [ENNReal.mul_inv_cancel haE (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel hcE (ENNReal.natCast_ne_top _),
        ENNReal.mul_inv_cancel hSE (ENNReal.natCast_ne_top _), div_eq_mul_inv]
      ring

/-- Hypergeometric conditional likelihood `P(E | S₁)` for a random host (`main.tex` line 150),
expressed via `TauCeti.Probability.hypergeometricWeight`. -/
theorem random_likelihood_stay_win {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    (randomMeasure N m k c)[randomReveal r | randomStayWin c] =
      TauCeti.Probability.hypergeometricWeight (N - 1) (m - 1) k r := by
  have hm : 1 ≤ m := by omega
  have hkN : k + 1 < N := by omega
  have ha : (N - 1).choose (m - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hb : (N - 1).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hS : (randomSampleFinset N m k c).card ≠ 0 :=
    card_randomSampleFinset_ne_zero (by omega) hkN c
  rw [cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1) (fun _ _ ↦ Iff.rfl),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)
      (fun _ _ ↦ Iff.rfl),
    TauCeti.Probability.hypergeometricWeight_of_le hrk,
    card_randomSample_stayWin hm c, card_randomSample_stayWin_inter_reveal hrk hm c,
    show N - 1 - (m - 1) = N - m by omega,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  exact ennreal_cond_ratio_cancel ha hb (by omega) hS

/-- Hypergeometric conditional likelihood `P(E | S₀)` for a random host (`main.tex` line 155),
expressed via `TauCeti.Probability.hypergeometricWeight`. -/
theorem random_likelihood_stay_lose {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    (randomMeasure N m k c)[randomReveal r | randomStayLose c] =
      TauCeti.Probability.hypergeometricWeight (N - 1) m k r := by
  have hkN : k + 1 < N := by omega
  have ha : (N - 1).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hb : (N - 1).choose k ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hS : (randomSampleFinset N m k c).card ≠ 0 :=
    card_randomSampleFinset_ne_zero (by omega) hkN c
  rw [cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1) (fun _ _ ↦ Iff.rfl),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)
      (fun _ _ ↦ Iff.rfl),
    TauCeti.Probability.hypergeometricWeight_of_le hrk,
    card_randomSample_stayLose c, card_randomSample_stayLose_inter_reveal hrk c,
    show N - 1 - m = N - m - 1 by omega,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  exact ennreal_cond_ratio_cancel ha hb (by omega) hS

private lemma choose_ratio_nat_identity {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) :
    let A₁ := (N - 1).choose (m - 1) * ((m - 1).choose r * (N - m).choose (k - r))
    let A₀ := (N - 1).choose m * (m.choose r * (N - m - 1).choose (k - r))
    A₁ * (N - k) = (m - r) * (A₁ + A₀) := by
  intro A₁ A₀
  have hm : 1 ≤ m := by omega
  have hmN : m ≤ N := by omega
  have h1 : N * (N - 1).choose (m - 1) = m * N.choose m := by
    have h := choose_absorption_prize (m := N) (r := N - m) (by omega)
    have hsym1 : N.choose (N - m) = N.choose m := Nat.choose_symm hmN
    have hsym2 : (N - 1).choose (N - m) = (N - 1).choose (m - 1) := by
      have heq : N - 1 - (N - m) = m - 1 := by omega
      rw [← heq]
      exact (Nat.choose_symm (by omega : N - m ≤ N - 1)).symm
    have hsub : N - (N - m) = m := by omega
    rw [hsym1, hsym2, hsub, Nat.mul_comm] at h
    exact h.symm
  have h2 : N * (N - 1).choose m = (N - m) * N.choose m := by
    have h := choose_absorption_prize hmN
    rw [Nat.mul_comm] at h
    exact h.symm
  have h3 : m * (m - 1).choose r = m.choose r * (m - r) :=
    (choose_absorption_prize (by omega)).symm
  have h4 : (N - m - 1).choose (k - r) * (N - m) = (N - m - (k - r)) * (N - m).choose (k - r) :=
    choose_absorption_nonprize (by omega)
  let C := N.choose m * m.choose r * (N - m).choose (k - r) * (m - r) * (N - m)
  have hA₁ : N * (m - r) * (N - m) * A₁ = (m - r) * C := by
    calc N * (m - r) * (N - m) * A₁
      _ = (N * (N - 1).choose (m - 1)) * (m - r) * (m - 1).choose r * (N - m) *
            (N - m).choose (k - r) := by dsimp [A₁]; ring
      _ = (m * N.choose m) * (m - r) * (m - 1).choose r * (N - m) * (N - m).choose (k - r) := by
            rw [h1]
      _ = N.choose m * (m * (m - 1).choose r) * (m - r) * (N - m) * (N - m).choose (k - r) := by
            ring
      _ = N.choose m * (m.choose r * (m - r)) * (m - r) * (N - m) * (N - m).choose (k - r) := by
            rw [h3]
      _ = (m - r) * C := by dsimp [C]; ring
  have hA₀ : N * (m - r) * (N - m) * A₀ = (N - m - (k - r)) * C := by
    calc N * (m - r) * (N - m) * A₀
      _ = (N * (N - 1).choose m) * m.choose r * ((N - m - 1).choose (k - r) * (N - m)) *
            (m - r) := by dsimp [A₀]; ring
      _ = ((N - m) * N.choose m) * m.choose r * ((N - m - (k - r)) * (N - m).choose (k - r)) *
            (m - r) := by rw [h2, h4]
      _ = (N - m - (k - r)) * C := by dsimp [C]; ring
  have hsum : N * (m - r) * (N - m) * (A₁ + A₀) = (N - k) * C := by
    rw [Nat.mul_add, hA₁, hA₀, ← Nat.add_mul]
    congr 1
    omega
  have hpos : 0 < N * (m - r) * (N - m) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc N * (m - r) * (N - m) * (A₁ * (N - k))
    _ = (N * (m - r) * (N - m) * A₁) * (N - k) := by ring
    _ = ((m - r) * C) * (N - k) := by rw [hA₁]
    _ = (m - r) * ((N - k) * C) := by ring
    _ = (m - r) * (N * (m - r) * (N - m) * (A₁ + A₀)) := by rw [← hsum]
    _ = N * (m - r) * (N - m) * ((m - r) * (A₁ + A₀)) := by ring

/-- Bayes' theorem decomposition for `P(S₁ | E)` under a random host (`main.tex` line 160). -/
theorem random_host_stay_bayes {N m k r : ℕ} (c : Fin N) :
    (randomMeasure N m k c)[randomStayWin c | randomReveal r] =
      ((randomMeasure N m k c)[randomReveal r | randomStayWin c] *
          randomMeasure N m k c (randomStayWin c)) /
        ((randomMeasure N m k c)[randomReveal r | randomStayWin c] *
            randomMeasure N m k c (randomStayWin c) +
          (randomMeasure N m k c)[randomReveal r | randomStayLose c] *
            randomMeasure N m k c (randomStayLose c)) := by
  have hfin : IsFiniteMeasure (randomMeasure N m k c) := by
    rw [randomMeasure]
    exact isFiniteMeasure_uniformOfFinset _
  rw [randomStayLose_eq_compl]
  exact cond_bayes_partition (randomMeasure N m k c) MeasurableSet.of_discrete
    MeasurableSet.of_discrete

/-- Posterior probability of winning by staying under a random host (`eq:random_host_stay`):
`P(S₁ | E) = (m - r) / (N - k)`. -/
theorem random_host_stay {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r]).real (randomStayWin c) =
      ((m : ℝ) - r) / ((N : ℝ) - k) := by
  have hm : 1 ≤ m := by omega
  have hkN : k + 1 < N := by omega
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ (ω.2.1 ∩ ω.1).card = r) (fun _ _ ↦ Iff.rfl),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, randomStayWin, Set.mem_ofPred_eq]
        exact and_comm)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [card_randomSample_reveal hrk hm c, card_randomSample_stayWin_inter_reveal hrk hm c]
  have hS : ((randomSampleFinset N m k c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_randomSampleFinset_ne_zero (by omega) hkN c)
  have hk1 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden' : (((N - 1).choose (m - 1) * ((m - 1).choose r * (N - m).choose (k - r)) +
      (N - 1).choose m * (m.choose r * (N - m - 1).choose (k - r)) : ℕ) : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_left ?_ _))
    exact Nat.mul_pos (Nat.choose_pos (by omega))
      (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
  have hden : (((N - 1).choose (m - 1) * (((m - 1).choose r * (N - m).choose (k - r)) *
      (N - k - 1)) + (N - 1).choose m *
      ((m.choose r * (N - m - 1).choose (k - r)) * (N - k - 1)) : ℕ) : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.add_pos_left ?_ _))
    exact Nat.mul_pos (Nat.choose_pos (by omega))
      (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (by omega))
  have hratR : (((N - 1).choose (m - 1) * ((m - 1).choose r * (N - m).choose (k - r)) : ℕ) : ℝ) *
      ((N - k : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) *
      ((((N - 1).choose (m - 1) * ((m - 1).choose r * (N - m).choose (k - r)) +
        (N - 1).choose m * (m.choose r * (N - m - 1).choose (k - r))) : ℕ) : ℝ) :=
    mod_cast choose_ratio_nat_identity hrk hrm hkNm
  have hsub1 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
  have hsub2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub (by omega)
  rw [← hsub1, ← hsub2]
  push_cast at hden hden' hratR ⊢
  field_simp [hS, hk1, hNk, hden]
  rw [div_eq_iff (by convert hden' using 1; ring)]
  linarith

/-- Posterior probability that the initial door does not contain a prize under a random host
(`main.tex` line 222): `P(S₀ | E) = (N - m - k + r) / (N - k)`. -/
theorem random_host_stay_lose {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r]).real (randomStayLose c) =
      ((N : ℝ) - m - k + r) / ((N : ℝ) - k) := by
  have hm : 1 ≤ m := by omega
  have hkN : k + 1 < N := by omega
  have hfin : IsFiniteMeasure (randomMeasure N m k c) := by
    rw [randomMeasure]
    exact isFiniteMeasure_uniformOfFinset _
  have hposE : randomMeasure N m k c (randomReveal r) ≠ 0 := by
    rw [randomMeasure, uniformOfFinset_apply_filter _ _ (fun ω ↦ (ω.2.1 ∩ ω.1).card = r)
        (fun _ _ ↦ Iff.rfl), div_eq_mul_inv]
    refine mul_ne_zero ?_ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
    rw [Nat.cast_ne_zero, card_randomSample_reveal hrk hm c]
    exact ne_of_gt (Nat.add_pos_left (Nat.mul_pos (Nat.choose_pos (by omega))
      (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega)))
        (by omega))) _)
  have hprobCond : IsProbabilityMeasure ((randomMeasure N m k c)[|randomReveal r]) :=
    cond_isProbabilityMeasure hposE
  have hcompl : ((randomMeasure N m k c)[|randomReveal r]).real (randomStayLose c) =
      1 - ((randomMeasure N m k c)[|randomReveal r]).real (randomStayWin c) := by
    rw [randomStayLose_eq_compl, Measure.real,
      prob_compl_eq_one_sub (μ := (randomMeasure N m k c)[|randomReveal r])
        MeasurableSet.of_discrete,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
    rfl
  rw [hcompl, random_host_stay hrk hrm hkNm c]
  have hNk : (N : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  field_simp [hNk]
  ring

private lemma real_cond_ratio_cancel {a₁ a₂ a₃ b S : ℕ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (hb : b ≠ 0) (hS : S ≠ 0) (num : ℕ) :
    ((a₁ : ℝ) * ((a₂ : ℝ) * (a₃ : ℝ) * (b : ℝ)) / (S : ℝ))⁻¹ *
        ((a₁ : ℝ) * ((a₂ : ℝ) * (a₃ : ℝ) * (num : ℝ)) / (S : ℝ)) =
      (num : ℝ) / (b : ℝ) := by
  have ha₁R : (a₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₁
  have ha₂R : (a₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₂
  have ha₃R : (a₃ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha₃
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hSR : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  field_simp [ha₁R, ha₂R, ha₃R, hbR, hSR]

/-- Conditional probability of winning by switching given `E ∩ S₁` under a random host
(`main.tex` line 228): `P(win by switching | S₁, E) = (m - 1 - r) / (N - k - 1)`. -/
theorem random_switch_given_stay_win_reveal {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r ∩ randomStayWin c]).real randomSwitchWin =
      ((m : ℝ) - 1 - r) / ((N : ℝ) - k - 1) := by
  have hm : 1 ≤ m := by omega
  have hkN : k + 1 < N := by omega
  have ha₁ : (N - 1).choose (m - 1) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have ha₂ : (m - 1).choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have ha₃ : (N - m).choose (k - r) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hk1 : N - k - 1 ≠ 0 := by omega
  have hS : (randomSampleFinset N m k c).card ≠ 0 :=
    card_randomSampleFinset_ne_zero (by omega) hkN c
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, randomStayWin, Set.mem_ofPred_eq]
        exact and_comm),
    uniformOfFinset_apply_filter _ _
      (fun ω ↦ c ∈ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ ω.2.2 ∈ ω.1)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, randomStayWin, randomSwitchWin,
          Set.mem_ofPred_eq]
        tauto)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [card_randomSample_stayWin_inter_reveal hrk hm c,
    card_randomSample_stayWin_reveal_switchWin hrk hm c]
  have hsub1 : ((m - 1 - r : ℕ) : ℝ) = (m : ℝ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hm, Nat.cast_one]
  have hsub2 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub1, ← hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul]
  exact real_cond_ratio_cancel ha₁ ha₂ ha₃ hk1 hS (m - 1 - r)

/-- Conditional probability of winning by switching given `E ∩ S₀` under a random host
(`main.tex` line 230): `P(win by switching | S₀, E) = (m - r) / (N - k - 1)`. -/
theorem random_switch_given_stay_lose_reveal {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r ∩ randomStayLose c]).real randomSwitchWin =
      ((m : ℝ) - r) / ((N : ℝ) - k - 1) := by
  have hkN : k + 1 < N := by omega
  have ha₁ : (N - 1).choose m ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have ha₂ : m.choose r ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have ha₃ : (N - m - 1).choose (k - r) ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hk1 : N - k - 1 ≠ 0 := by omega
  have hS : (randomSampleFinset N m k c).card ≠ 0 :=
    card_randomSampleFinset_ne_zero (by omega) hkN c
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, randomStayLose, Set.mem_ofPred_eq]
        exact and_comm),
    uniformOfFinset_apply_filter _ _
      (fun ω ↦ c ∉ ω.1 ∧ (ω.2.1 ∩ ω.1).card = r ∧ ω.2.2 ∈ ω.1)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, randomStayLose, randomSwitchWin,
          Set.mem_ofPred_eq]
        tauto)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [card_randomSample_stayLose_inter_reveal hrk c,
    card_randomSample_stayLose_reveal_switchWin hrk c]
  have hsub1 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
  have hsub2 : ((N - k - 1 : ℕ) : ℝ) = (N : ℝ) - k - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  rw [← hsub1, ← hsub2, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul]
  exact real_cond_ratio_cancel ha₁ ha₂ ha₃ hk1 hS (m - r)

/-- Posterior probability of winning by switching under a random host
(`eq:random_host_switch_bayes_noinformation`):
`P(win by switching | E) = (m - r) / (N - k)`. -/
theorem random_host_switch {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r]).real randomSwitchWin =
      ((m : ℝ) - r) / ((N : ℝ) - k) := by
  have hkN : k + 1 < N := by omega
  have hfin : IsFiniteMeasure (randomMeasure N m k c) := by
    rw [randomMeasure]
    exact isFiniteMeasure_uniformOfFinset _
  have hpart := congrArg ENNReal.toReal (cond_total_probability_partition (randomMeasure N m k c)
    (S₁ := randomStayWin c) (E := randomReveal r) (W := randomSwitchWin)
    MeasurableSet.of_discrete MeasurableSet.of_discrete)
  rw [← randomStayLose_eq_compl] at hpart
  have hcond_part : ((randomMeasure N m k c)[|randomReveal r]).real randomSwitchWin =
      ((randomMeasure N m k c)[|randomReveal r ∩ randomStayWin c]).real randomSwitchWin *
        ((randomMeasure N m k c)[|randomReveal r]).real (randomStayWin c) +
      ((randomMeasure N m k c)[|randomReveal r ∩ randomStayLose c]).real randomSwitchWin *
        ((randomMeasure N m k c)[|randomReveal r]).real (randomStayLose c) := by
    rw [Measure.real, hpart, ENNReal.toReal_add (ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    rfl
  rw [hcond_part, random_host_stay hrk hrm hkNm c, random_host_stay_lose hrk hrm hkNm c,
    random_switch_given_stay_win_reveal hrk hrm hkNm c,
    random_switch_given_stay_lose_reveal hrk hrm hkNm c]
  have hNk : (N : ℝ) - k ≠ 0 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hkN
    linarith
  have hNk1 : (N : ℝ) - k - 1 ≠ 0 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hkN
    linarith
  field_simp [hNk, hNk1]
  ring

/-- Under a random host, switching yields the exact same winning probability as staying. -/
theorem random_switch_eq_stay {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r]).real randomSwitchWin =
      ((randomMeasure N m k c)[|randomReveal r]).real (randomStayWin c) := by
  rw [random_host_switch hrk hrm hkNm c, random_host_stay hrk hrm hkNm c]

private lemma card_randomSample_unopened_aux {N m k r : ℕ} (c d : Fin N)
    (qP : Finset (Fin N) → Prop) [DecidablePred qP] (b : ℕ)
    (hb : ∀ O ∈ hostChoices N k c, d ∉ O →
      ((prizeConfigs N m).filter (fun P ↦ (O ∩ P).card = r ∧ qP P)).card = b) :
    ((randomSampleFinset N m k c).filter
        (fun ω ↦ (ω.2.1 ∩ ω.1).card = r ∧ d ∉ ω.2.1 ∧ qP ω.1)).card =
      ((hostChoices N k c).filter (fun O ↦ d ∉ O)).card * (b * (N - k - 1)) := by
  rw [card_randomSampleFinset_filter, Finset.sum_comm]
  have houter : ∑ O ∈ hostChoices N k c, ∑ P ∈ prizeConfigs N m,
      ((switchDoors N c O).filter (fun _ ↦ (O ∩ P).card = r ∧ d ∉ O ∧ qP P)).card =
      ∑ _O ∈ (hostChoices N k c).filter (fun O ↦ d ∉ O), (b * (N - k - 1)) := by
    rw [sum_filter]
    refine sum_congr rfl fun O hO ↦ ?_
    by_cases hdO : d ∉ O
    · have hinner : ∑ P ∈ prizeConfigs N m,
          ((switchDoors N c O).filter (fun _ ↦ (O ∩ P).card = r ∧ d ∉ O ∧ qP P)).card =
          ∑ _P ∈ (prizeConfigs N m).filter (fun P ↦ (O ∩ P).card = r ∧ qP P),
            (N - k - 1) := by
        rw [sum_filter]
        refine sum_congr rfl fun P _ ↦ ?_
        by_cases hOP : (O ∩ P).card = r ∧ qP P
        · simp [hdO, hOP, card_switchDoors hO]
        · simp [hdO, hOP]
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hdO)), hinner, sum_const, hb O hO hdO,
        smul_eq_mul]
    · simp [hdO]
  rw [houter, sum_const, smul_eq_mul]

/-- Symmetry of all unopened doors under a random host (`main.tex` Section 4.3.1, line 309):
for every door `d : Fin N`, conditional on revealing `r` prizes among `k` opened doors and `d`
remaining unopened (`d ∉ ω.2.1`), the probability that `d` contains a prize is
`(m - r) / (N - k)`. -/
theorem random_unopened_door_prize_prob {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c d : Fin N) :
    ((randomMeasure N m k c)[|randomReveal r ∩ {ω | d ∉ ω.2.1}]).real {ω | d ∈ ω.1} =
      ((m : ℝ) - r) / ((N : ℝ) - k) := by
  have hrm' : r ≤ m := by omega
  have hkN : k + 1 < N := by omega
  have hH_ne : ((hostChoices N k c).filter (fun O ↦ d ∉ O)).card ≠ 0 := by
    have hUcard : k ≤ ((Finset.univ.erase c).erase d).card := by
      have hc : (Finset.univ.erase c : Finset (Fin N)).card = N - 1 := by simp
      have hd := Finset.pred_card_le_card_erase (a := d) (s := Finset.univ.erase c)
      omega
    obtain ⟨O, hOU, hOcard⟩ := Finset.exists_subset_card_eq hUcard
    refine card_ne_zero.mpr ⟨O, mem_filter.mpr ⟨mem_hostChoices_iff.mpr ⟨?_, hOcard⟩, ?_⟩⟩
    · exact fun hc ↦ notMem_erase c Finset.univ (erase_subset d _ (hOU hc))
    · exact fun hd ↦ notMem_erase d (Finset.univ.erase c) (hOU hd)
  have hnum_card := card_randomSample_unopened_aux (m := m) (r := r) c d (fun P ↦ d ∈ P)
    (k.choose r * (N - k - 1).choose (m - 1 - r)) (fun O hO hdO ↦
      card_prizeConfigs_filter_inter_mem hrm (mem_hostChoices_iff.mp hO).2 hdO)
  have hden_card := card_randomSample_unopened_aux (m := m) (r := r) c d (fun _ ↦ True)
    (k.choose r * (N - k).choose (m - r)) (fun O hO _ ↦ by
      simpa using card_prizeConfigs_filter_inter hrm' (mem_hostChoices_iff.mp hO).2)
  rw [Measure.real, cond_apply MeasurableSet.of_discrete, randomMeasure,
    uniformOfFinset_apply_filter _ _ (fun ω ↦ (ω.2.1 ∩ ω.1).card = r ∧ d ∉ ω.2.1 ∧ True)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, Set.mem_ofPred_eq, and_true]),
    uniformOfFinset_apply_filter _ _ (fun ω ↦ (ω.2.1 ∩ ω.1).card = r ∧ d ∉ ω.2.1 ∧ d ∈ ω.1)
      (fun _ _ ↦ by
        simp only [Set.mem_inter_iff, randomReveal, Set.mem_ofPred_eq]
        tauto)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_natCast]
  rw [hden_card, hnum_card, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, Nat.cast_mul]
  have habs : ((N - k).choose (m - r) : ℝ) * ((m : ℝ) - r) =
      ((N : ℝ) - k) * ((N - k - 1).choose (m - 1 - r) : ℝ) := by
    have h := choose_absorption_prize (m := N - k) (r := N - k - (m - r)) (by omega)
    have hsym1 : (N - k).choose (N - k - (m - r)) = (N - k).choose (m - r) :=
      Nat.choose_symm (by omega)
    have hsym2 : (N - k - 1).choose (N - k - (m - r)) = (N - k - 1).choose (m - 1 - r) := by
      have heq : N - k - 1 - (N - k - (m - r)) = m - 1 - r := by omega
      rw [← heq]
      exact (Nat.choose_symm (by omega : N - k - (m - r) ≤ N - k - 1)).symm
    have hsub : N - k - (N - k - (m - r)) = m - r := by omega
    rw [hsym1, hsym2, hsub] at h
    have h1 : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := Nat.cast_sub (by omega)
    have h2 : ((N - k : ℕ) : ℝ) = (N : ℝ) - k := Nat.cast_sub (by omega)
    rw [← h1, ← h2]
    exact_mod_cast h
  have hS : ((randomSampleFinset N m k c).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_randomSampleFinset_ne_zero (by omega) hkN c)
  have hH : (((hostChoices N k c).filter (fun O ↦ d ∉ O)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hH_ne
  have hkr : ((k.choose r : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hrk))
  have hNk_ch : (((N - k).choose (m - r) : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have hNk1 : ((N - k - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk : (N : ℝ) - k ≠ 0 := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  field_simp [hS, hH, hkr, hNk_ch, hNk1, hNk]
  linarith

end

end Papers.arxiv_2506_00012
