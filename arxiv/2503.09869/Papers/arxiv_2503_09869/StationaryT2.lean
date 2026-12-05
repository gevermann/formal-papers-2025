module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faezeh Dehghan Tarzjani, Bhaskar
   Krishnamachari, "Computing the Saturation Throughput for Heterogeneous p-CSMA in a General
   Wireless Network", arXiv:2503.09869 (v1), https://arxiv.org/abs/2503.09869, DOI:
   https://doi.org/10.1109/ICCCN65249.2025.11133870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09869.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closed-Form Stationary Distribution for Packet Duration $T = 2$

This module formalizes the exact closed-form stationary distribution for the heterogeneous
$p$-persistent CSMA Markov chain when packet duration $T = 2$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_09869.activeSet`, `Papers.arxiv_2503_09869.blockedSet`: the active node
  set $\mathcal{G}_1 = \{i \mid s_i = 1\}$ and blocked neighbor set
  $\mathcal{G}_2 = \{i \mid s_i = 0 \land \exists j \sim i,\, s_j = 1\}$.
* `Papers.arxiv_2503_09869.unnormWeight`, `Papers.arxiv_2503_09869.partitionFunction`,
  `Papers.arxiv_2503_09869.stationaryDistT2`: unnormalized product weight, normalizing partition
  function $Z$, and closed-form distribution $\pi(s) = Z^{-1} \prod_{i \in \mathcal{G}_1} p_i
  \prod_{i \in \mathcal{G}_2} (1 - p_i)$.
* `Papers.arxiv_2503_09869.transMatrix_T2_eq_zero_of_active_overlap`,
  `Papers.arxiv_2503_09869.transMatrix_T2_eq_zero_of_blocked_overlap`,
  `Papers.arxiv_2503_09869.transMatrix_T2_eq_prod_of_no_conflict`: exact three-case transition
  probability formula for $T = 2$.
* `Papers.arxiv_2503_09869.stationaryDistT2_detailed_balance`,
  `Papers.arxiv_2503_09869.stationaryDistT2_isStationary`: detailed balance and stationarity
  of `stationaryDistT2`.
* `Papers.arxiv_2503_09869.transMatrix_T2_sq_pos`,
  `Papers.arxiv_2503_09869.stationaryDistT2_unique`: two-step strict positivity and uniqueness
  of the stationary distribution for strictly interior probabilities $p_i \in (0, 1)$.

## Source correspondence

* `new_main.tex` Section V, Theorem 1 (`eqn:stat_dist`, lines 296–352): closed-form stationary
  distribution for $T = 2$ via detailed balance.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2503_09869

noncomputable section

section Fin2Aux

private lemma fin2_eq_zero_iff_ne_one (x : Fin 2) : x = 0 ↔ x ≠ 1 := by
  fin_cases x <;> decide

private lemma fin2_sub_one_eq_zero (x : Fin 2) :
    (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.2⟩ : Fin 2) = 0 := by
  fin_cases x <;> decide

private lemma step_T2_eq_iff {V : Type*} (G : SimpleGraph V) (s₁ s₂ : V → Fin 2)
    (tx : V → Bool) :
    step G s₁ tx = s₂ ↔ ∀ i : V, s₂ i = 1 ↔ transmits G s₁ tx i := by
  constructor
  · intro h i
    have hi : step G s₁ tx i = s₂ i := congr_fun h i
    by_cases ht : transmits G s₁ tx i
    · have h1 : step G s₁ tx i = 1 := by
        rw [step_apply_of_transmits G ht]
        rfl
      rw [← hi, h1]
      exact ⟨fun _ ↦ ht, fun _ ↦ rfl⟩
    · have h0 : step G s₁ tx i = 0 := by
        rw [step_apply_of_not_transmits G ht]
        exact fin2_sub_one_eq_zero (s₁ i)
      rw [← hi, h0]
      exact ⟨fun h01 ↦ absurd h01 (by decide), fun ht' ↦ absurd ht' ht⟩
  · intro h
    funext i
    by_cases ht : transmits G s₁ tx i
    · rw [step_apply_of_transmits G ht, (h i).mpr ht]
      rfl
    · rw [step_apply_of_not_transmits G ht, fin2_sub_one_eq_zero (s₁ i)]
      symm
      exact (fin2_eq_zero_iff_ne_one (s₂ i)).mpr (fun hs1 ↦ ht ((h i).mp hs1))

end Fin2Aux

section StationaryT2

variable {V : Type*} [Fintype V]

/-- Active node set $\mathcal{G}_1(s) = \{i \in V \mid s_i = 1\}$ for packet duration $T = 2$. -/
def activeSet (s : V → Fin 2) : Finset V :=
  Finset.univ.filter fun i ↦ s i = 1

@[simp]
lemma mem_activeSet (s : V → Fin 2) (i : V) :
    i ∈ activeSet s ↔ s i = 1 := by
  simp [activeSet]

@[simp]
lemma activeSet_zero :
    activeSet (0 : V → Fin 2) = ∅ := by
  ext i
  simp

/-- Blocked neighbor set $\mathcal{G}_2(s) = \{i \in V \mid s_i = 0 \land \exists j \sim i,\,
s_j = 1\}$ for packet duration $T = 2$. -/
def blockedSet (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Fin 2) : Finset V :=
  Finset.univ.filter fun i ↦ s i = 0 ∧ ∃ j : V, G.Adj i j ∧ s j = 1

@[simp]
lemma mem_blockedSet (G : SimpleGraph V) [DecidableRel G.Adj] (s : V → Fin 2) (i : V) :
    i ∈ blockedSet G s ↔ s i = 0 ∧ ∃ j : V, G.Adj i j ∧ s j = 1 := by
  simp [blockedSet]

@[simp]
lemma blockedSet_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    blockedSet G (0 : V → Fin 2) = ∅ := by
  ext i
  simp

private lemma disjoint_activeSet_blockedSet (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Fin 2) :
    Disjoint (activeSet s) (blockedSet G s) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  rw [mem_activeSet] at hi1
  rw [mem_blockedSet] at hi2
  rw [hi1] at hi2
  exact absurd hi2.1 (by decide)

private lemma eligible_T2_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V → Fin 2) (i : V) :
    eligible G s i ↔ i ∉ activeSet s ∧ i ∉ blockedSet G s := by
  rw [eligible_iff, mem_activeSet, mem_blockedSet]
  constructor
  · rintro ⟨hsi, hadj⟩
    refine ⟨?_, fun ⟨_, j, hij, hsj⟩ ↦ ?_⟩
    · rw [hsi]
      decide
    · rw [hadj j hij] at hsj
      exact absurd hsj (by decide)
  · rintro ⟨h1, h2⟩
    have hsi : s i = 0 := (fin2_eq_zero_iff_ne_one (s i)).mpr h1
    refine ⟨hsi, fun j hij ↦ (fin2_eq_zero_iff_ne_one (s j)).mpr fun hsj ↦ ?_⟩
    exact h2 ⟨hsi, j, hij, hsj⟩

private lemma blocked_conflict_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V → Fin 2} (h1 : ¬ ∃ i, s₁ i = 1 ∧ s₂ i = 1) :
    (∃ i, i ∈ blockedSet G s₁ ∧ s₂ i = 1) ↔ (∃ i, i ∈ blockedSet G s₂ ∧ s₁ i = 1) := by
  suffices h : ∀ a b : V → Fin 2, (¬ ∃ i, a i = 1 ∧ b i = 1) →
      (∃ i, i ∈ blockedSet G a ∧ b i = 1) → (∃ i, i ∈ blockedSet G b ∧ a i = 1) from
    ⟨h s₁ s₂ h1, h s₂ s₁ fun ⟨i, h2i, h1i⟩ ↦ h1 ⟨i, h1i, h2i⟩⟩
  intro a b hab ⟨i, hib, hbi⟩
  rw [mem_blockedSet] at hib
  obtain ⟨_, j, hadj, haj⟩ := hib
  refine ⟨j, ?_, haj⟩
  rw [mem_blockedSet]
  refine ⟨(fin2_eq_zero_iff_ne_one (b j)).mpr fun hbj ↦ hab ⟨j, haj, hbj⟩, i, hadj.symm, hbi⟩

/-- Unnormalized stationary weight $\prod_{i \in \mathcal{G}_1(s)} p_i
\prod_{i \in \mathcal{G}_2(s)} (1 - p_i)$ for packet duration $T = 2$. -/
def unnormWeight (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s : V → Fin 2) : ℝ :=
  (∏ i ∈ activeSet s, p i) * (∏ i ∈ blockedSet G s, (1 - p i))

lemma unnormWeight_apply (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s : V → Fin 2) :
    unnormWeight G p s =
      (∏ i ∈ activeSet s, p i) * (∏ i ∈ blockedSet G s, (1 - p i)) := by
  unfold unnormWeight; rfl

/-- At the all-zero state `0`, the unnormalized weight equals `1`. -/
@[simp]
lemma unnormWeight_zero_state (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) :
    unnormWeight G p 0 = 1 := by
  simp [unnormWeight_apply]

/-- Under valid access probabilities $p_i \in [0, 1]$, every state has nonnegative weight. -/
lemma unnormWeight_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ValidProb p) (s : V → Fin 2) :
    0 ≤ unnormWeight G p s := by
  rw [unnormWeight_apply]
  refine mul_nonneg (Finset.prod_nonneg fun i _ ↦ ?_) (Finset.prod_nonneg fun i _ ↦ ?_)
  · exact ((validProb_iff p).mp hp i).1
  · linarith [((validProb_iff p).mp hp i).2]

/-- Under strictly interior probabilities $p_i \in (0, 1)$, every state has strictly positive
weight. -/
lemma unnormWeight_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : StrictProb p) (s : V → Fin 2) :
    0 < unnormWeight G p s := by
  rw [unnormWeight_apply]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · exact ((strictProb_iff p).mp hp i).1
  · linarith [((strictProb_iff p).mp hp i).2]

section DecidableVert

variable [DecidableEq V]

private lemma blockedSet_union_sdiff (G : SimpleGraph V) [DecidableRel G.Adj]
    {s₁ s₂ : V → Fin 2} (h2 : ¬ ∃ i, i ∈ blockedSet G s₁ ∧ s₂ i = 1) :
    Disjoint (blockedSet G s₁)
        (Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂)) ∧
      blockedSet G s₁ ∪ (Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂)) =
        Finset.univ \ (activeSet s₁ ∪ activeSet s₂) := by
  have hsub : blockedSet G s₁ ⊆ Finset.univ \ (activeSet s₁ ∪ activeSet s₂) := by
    intro i hi
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
    refine ⟨?_, fun hi2 ↦ h2 ⟨i, hi, (mem_activeSet s₂ i).mp hi2⟩⟩
    exact Finset.disjoint_left.mp (disjoint_activeSet_blockedSet G s₁).symm hi
  have hrew : activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂ =
      blockedSet G s₁ ∪ (activeSet s₁ ∪ activeSet s₂) := by
    ext i
    simp [or_left_comm]
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [hrew, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hi2
    exact hi2.1 hi1
  · ext i
    simp only [hrew, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
    by_cases hib : i ∈ blockedSet G s₁
    · have h12 := hsub hib
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at h12
      simp [hib, h12]
    · simp [hib]

/-- Normalizing partition function $Z = \sum_{s \in \{0, 1\}^V} w(s)$ for packet duration
$T = 2$. -/
def partitionFunction (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) : ℝ :=
  ∑ s : V → Fin 2, unnormWeight G p s

lemma partitionFunction_apply (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) :
    partitionFunction G p = ∑ s : V → Fin 2, unnormWeight G p s := by
  unfold partitionFunction; rfl

/-- Since the all-zero state contributes weight `1` and all terms are nonnegative under
`ValidProb`, the partition function satisfies $1 \le Z$. -/
lemma one_le_partitionFunction (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ValidProb p) :
    1 ≤ partitionFunction G p := by
  rw [partitionFunction_apply, ← unnormWeight_zero_state G p]
  exact Finset.single_le_sum (fun s _ ↦ unnormWeight_nonneg G hp s)
    (Finset.mem_univ (0 : V → Fin 2))

/-- The partition function is strictly positive for every valid probability vector. -/
lemma partitionFunction_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ValidProb p) :
    0 < partitionFunction G p :=
  lt_of_lt_of_le zero_lt_one (one_le_partitionFunction G hp)

/-- Closed-form stationary probability distribution $\pi(s) = w(s) / Z$ for packet duration
$T = 2$. -/
def stationaryDistT2 (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → ℝ) (s : V → Fin 2) : ℝ :=
  unnormWeight G p s / partitionFunction G p

lemma stationaryDistT2_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (s : V → Fin 2) :
    stationaryDistT2 G p s = unnormWeight G p s / partitionFunction G p := by
  unfold stationaryDistT2; rfl

lemma stationaryDistT2_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ValidProb p) (s : V → Fin 2) :
    0 ≤ stationaryDistT2 G p s :=
  div_nonneg (unnormWeight_nonneg G hp s) (partitionFunction_pos G hp).le

lemma stationaryDistT2_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : StrictProb p) (s : V → Fin 2) :
    0 < stationaryDistT2 G p s :=
  div_pos (unnormWeight_pos G hp s) (partitionFunction_pos G hp.validProb)

/-- The closed-form weights normalize to total probability mass `1`. -/
lemma sum_stationaryDistT2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : ValidProb p) :
    ∑ s : V → Fin 2, stationaryDistT2 G p s = 1 := by
  simp only [stationaryDistT2_apply]
  rw [← Finset.sum_div, ← partitionFunction_apply]
  exact div_self (partitionFunction_pos G hp).ne'

/-- Active-overlap case: if some node is active in both $s_1$ and $s_2$, then the one-step
transition probability $P(s_1, s_2)$ vanishes. -/
lemma transMatrix_T2_eq_zero_of_active_overlap (G : SimpleGraph V) (p : V → ℝ)
    {s₁ s₂ : V → Fin 2} (h : ∃ i, s₁ i = 1 ∧ s₂ i = 1) :
    transMatrix G p 2 s₁ s₂ = 0 := by
  rw [transMatrix_apply]
  refine Finset.sum_eq_zero fun tx _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hstep
  obtain ⟨i, hs1, hs2⟩ := h
  have htr : transmits G s₁ tx i := ((step_T2_eq_iff G s₁ s₂ tx).mp hstep i).mp hs2
  have hsi0 : s₁ i = 0 := ((eligible_iff G s₁ i).mp ((transmits_iff G s₁ tx i).mp htr).1).1
  rw [hs1] at hsi0
  exact absurd hsi0 (by decide)

/-- Blocked-overlap case: if some node is blocked in $s_1$ yet active in $s_2$, then the one-step
transition probability $P(s_1, s_2)$ vanishes. -/
lemma transMatrix_T2_eq_zero_of_blocked_overlap (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) {s₁ s₂ : V → Fin 2} (h : ∃ i, i ∈ blockedSet G s₁ ∧ s₂ i = 1) :
    transMatrix G p 2 s₁ s₂ = 0 := by
  rw [transMatrix_apply]
  refine Finset.sum_eq_zero fun tx _ ↦ ?_
  rw [ite_eq_right_iff]
  intro hstep
  obtain ⟨i, hib, hs2⟩ := h
  have htr : transmits G s₁ tx i := ((step_T2_eq_iff G s₁ s₂ tx).mp hstep i).mp hs2
  have hel : eligible G s₁ i := ((transmits_iff G s₁ tx i).mp htr).1
  rw [mem_blockedSet] at hib
  obtain ⟨_, j, hadj, hsj⟩ := hib
  have hsj0 : s₁ j = 0 := ((eligible_iff G s₁ i).mp hel).2 j hadj
  rw [hsj] at hsj0
  exact absurd hsj0 (by decide)

/-- Conflict-free transition formula: when no node active in $s_2$ is active or blocked in $s_1$,
every node in $\mathcal{G}_1(s_2)$ is eligible at $s_1$ and the transition probability factors as
$\prod_{i \in \mathcal{G}_1(s_2)} p_i \prod_{i \notin \mathcal{G}_1(s_1) \cup
\mathcal{G}_2(s_1) \cup \mathcal{G}_1(s_2)} (1 - p_i)$. -/
lemma transMatrix_T2_eq_prod_of_no_conflict (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) {s₁ s₂ : V → Fin 2}
    (h1 : ¬ ∃ i, s₁ i = 1 ∧ s₂ i = 1)
    (h2 : ¬ ∃ i, i ∈ blockedSet G s₁ ∧ s₂ i = 1) :
    transMatrix G p 2 s₁ s₂ =
      (∏ i ∈ activeSet s₂, p i) *
        (∏ i ∈ Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂), (1 - p i)) := by
  let A := activeSet s₂
  let B := Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂)
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hiB
    exact hiB.2 hiA
  have hel_A : ∀ i ∈ A, eligible G s₁ i := by
    intro i hi
    rw [mem_activeSet] at hi
    rw [eligible_T2_iff, mem_activeSet]
    exact ⟨fun hs1 ↦ h1 ⟨i, hs1, hi⟩, fun hib ↦ h2 ⟨i, hib, hi⟩⟩
  have hel_B : ∀ i ∈ B, eligible G s₁ i := by
    intro i hi
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hi
    rw [eligible_T2_iff]
    exact ⟨hi.1.1, hi.1.2⟩
  let w : V → Bool → ℝ := fun i b ↦
    if i ∈ A then (if b then p i else 0)
    else if i ∈ B then (if b then 0 else 1 - p i)
    else (if b then p i else 1 - p i)
  have hterm : ∀ tx : V → Bool,
      (if step G s₁ tx = s₂ then txWeight p tx else 0) = ∏ i : V, w i (tx i) := by
    intro tx
    by_cases hstep : step G s₁ tx = s₂
    · simp only [hstep, ↓reduceIte, txWeight_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hiff := (step_T2_eq_iff G s₁ s₂ tx).mp hstep i
      by_cases hiA : i ∈ A
      · have hs2 : s₂ i = 1 := (mem_activeSet s₂ i).mp hiA
        have htx : tx i = true := ((transmits_iff G s₁ tx i).mp (hiff.mp hs2)).2
        simp [w, hiA, htx]
      · by_cases hiB : i ∈ B
        · rw [mem_activeSet] at hiA
          have hnt : ¬ transmits G s₁ tx i := mt hiff.mpr hiA
          have htx : tx i ≠ true := fun ht ↦ hnt ((transmits_iff G s₁ tx i).mpr ⟨hel_B i hiB, ht⟩)
          have htxf : tx i = false := Bool.eq_false_iff.mpr htx
          simp [w, hiB, htxf, show i ∉ A from by rw [mem_activeSet]; exact hiA]
        · simp [w, hiA, hiB]
    · simp only [hstep, ↓reduceIte]
      have hnotall : ¬ ∀ i : V, s₂ i = 1 ↔ transmits G s₁ tx i :=
        fun hall ↦ hstep ((step_T2_eq_iff G s₁ s₂ tx).mpr hall)
      push Not at hnotall
      obtain ⟨i, hi⟩ := hnotall
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases hi with ⟨hs2, hnt⟩ | ⟨hs2, ht⟩
      · have hiA : i ∈ A := (mem_activeSet s₂ i).mpr hs2
        have htx : tx i ≠ true := fun htx ↦ hnt ((transmits_iff G s₁ tx i).mpr ⟨hel_A i hiA, htx⟩)
        have htxf : tx i = false := Bool.eq_false_iff.mpr htx
        simp [w, hiA, htxf]
      · have hel : eligible G s₁ i := ((transmits_iff G s₁ tx i).mp ht).1
        have htx : tx i = true := ((transmits_iff G s₁ tx i).mp ht).2
        rw [eligible_T2_iff] at hel
        have hiB : i ∈ B := by
          simp [B, hel.1, hel.2, hs2]
        have hiA : i ∉ A := by
          rw [mem_activeSet]
          exact hs2
        simp [w, hiA, hiB, htx]
  rw [transMatrix_apply]
  simp_rw [hterm]
  rw [← Fintype.prod_sum]
  have hsum_i : ∀ i : V, (∑ b : Bool, w i b) =
      if i ∈ A then p i else if i ∈ B then 1 - p i else 1 := by
    intro i
    rw [Fintype.sum_bool]
    by_cases hiA : i ∈ A
    · simp [w, hiA]
    · by_cases hiB : i ∈ B
      · simp [w, hiA, hiB]
      · simp [w, hiA, hiB]
  simp_rw [hsum_i]
  have hsub : (∏ i : V, if i ∈ A then p i else if i ∈ B then 1 - p i else 1) =
      ∏ i ∈ A ∪ B, if i ∈ A then p i else if i ∈ B then 1 - p i else 1 := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hiAB ↦ ?_
    rw [Finset.mem_union, not_or] at hiAB
    simp [hiAB.1, hiAB.2]
  rw [hsub, Finset.prod_union hAB]
  congr 1
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiA : i ∈ A := hi
    simp only [hiA, ↓reduceIte]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hiA : i ∉ A := Finset.disjoint_left.mp hAB.symm hi
    have hiB : i ∈ B := hi
    simp only [hiA, hiB, ↓reduceIte]

/-- Detailed balance for packet duration $T = 2$: for any probability vector $p$,
$\pi(s_1) P(s_1, s_2) = \pi(s_2) P(s_2, s_1)$ holds for all states $s_1, s_2 \in \{0, 1\}^V$. -/
theorem stationaryDistT2_detailed_balance (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → ℝ) (s₁ s₂ : V → Fin 2) :
    stationaryDistT2 G p s₁ * transMatrix G p 2 s₁ s₂ =
      stationaryDistT2 G p s₂ * transMatrix G p 2 s₂ s₁ := by
  simp only [stationaryDistT2_apply, div_mul_eq_mul_div]
  congr 1
  by_cases h1 : ∃ i, s₁ i = 1 ∧ s₂ i = 1
  · have h1' : ∃ i, s₂ i = 1 ∧ s₁ i = 1 := let ⟨i, a, b⟩ := h1; ⟨i, b, a⟩
    rw [transMatrix_T2_eq_zero_of_active_overlap G p h1,
      transMatrix_T2_eq_zero_of_active_overlap G p h1', mul_zero, mul_zero]
  · by_cases h2 : ∃ i, i ∈ blockedSet G s₁ ∧ s₂ i = 1
    · have h2' : ∃ i, i ∈ blockedSet G s₂ ∧ s₁ i = 1 :=
        (blocked_conflict_symm G h1).mp h2
      rw [transMatrix_T2_eq_zero_of_blocked_overlap G p h2,
        transMatrix_T2_eq_zero_of_blocked_overlap G p h2', mul_zero, mul_zero]
    · have h1' : ¬ ∃ i, s₂ i = 1 ∧ s₁ i = 1 :=
        fun ⟨i, a, b⟩ ↦ h1 ⟨i, b, a⟩
      have h2' : ¬ ∃ i, i ∈ blockedSet G s₂ ∧ s₁ i = 1 :=
        fun h ↦ h2 ((blocked_conflict_symm G h1).mpr h)
      have hdisj12 : Disjoint (activeSet s₁) (activeSet s₂) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        exact h1 ⟨i, (mem_activeSet s₁ i).mp hi1, (mem_activeSet s₂ i).mp hi2⟩
      obtain ⟨hd1, hu1⟩ := blockedSet_union_sdiff G h2
      obtain ⟨hd2, hu2⟩ := blockedSet_union_sdiff G h2'
      rw [unnormWeight_apply, unnormWeight_apply,
        transMatrix_T2_eq_prod_of_no_conflict G p h1 h2,
        transMatrix_T2_eq_prod_of_no_conflict G p h1' h2']
      calc
        ((∏ i ∈ activeSet s₁, p i) * (∏ i ∈ blockedSet G s₁, (1 - p i))) *
            ((∏ i ∈ activeSet s₂, p i) *
              (∏ i ∈ Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂), (1 - p i)))
          = ((∏ i ∈ activeSet s₁, p i) * (∏ i ∈ activeSet s₂, p i)) *
              ((∏ i ∈ blockedSet G s₁, (1 - p i)) *
                (∏ i ∈ Finset.univ \ (activeSet s₁ ∪ blockedSet G s₁ ∪ activeSet s₂),
                  (1 - p i))) := by ring
        _ = (∏ i ∈ activeSet s₁ ∪ activeSet s₂, p i) *
              (∏ i ∈ Finset.univ \ (activeSet s₁ ∪ activeSet s₂), (1 - p i)) := by
            rw [← Finset.prod_union hdisj12, ← Finset.prod_union hd1, hu1]
        _ = (∏ i ∈ activeSet s₂ ∪ activeSet s₁, p i) *
              (∏ i ∈ Finset.univ \ (activeSet s₂ ∪ activeSet s₁), (1 - p i)) := by
            rw [Finset.union_comm]
        _ = ((∏ i ∈ activeSet s₂, p i) * (∏ i ∈ activeSet s₁, p i)) *
              ((∏ i ∈ blockedSet G s₂, (1 - p i)) *
                (∏ i ∈ Finset.univ \ (activeSet s₂ ∪ blockedSet G s₂ ∪ activeSet s₁),
                  (1 - p i))) := by
            rw [← Finset.prod_union hdisj12.symm, ← Finset.prod_union hd2, hu2]
        _ = ((∏ i ∈ activeSet s₂, p i) * (∏ i ∈ blockedSet G s₂, (1 - p i))) *
              ((∏ i ∈ activeSet s₁, p i) *
                (∏ i ∈ Finset.univ \ (activeSet s₂ ∪ blockedSet G s₂ ∪ activeSet s₁),
                  (1 - p i))) := by ring

/-- Every row of the transition matrix `transMatrix G p T` sums to `1`. -/
lemma sum_transMatrix_row (G : SimpleGraph V) (p : V → ℝ) (T : ℕ) [NeZero T]
    (s₁ : V → Fin T) :
    ∑ s₂ : V → Fin T, transMatrix G p T s₁ s₂ = 1 := by
  simp only [transMatrix_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, txWeight_apply]
  rw [← Fintype.prod_sum fun i (b : Bool) ↦ if b = true then p i else 1 - p i]
  simp

/-- Stationarity for packet duration $T = 2$: for any `ValidProb p`,
`stationaryDistT2 G p` satisfies the stationary balance equations $\pi P = \pi$. -/
theorem stationaryDistT2_isStationary (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (_hp : ValidProb p) (s₂ : V → Fin 2) :
    ∑ s₁ : V → Fin 2, stationaryDistT2 G p s₁ * transMatrix G p 2 s₁ s₂ =
      stationaryDistT2 G p s₂ := by
  simp_rw [stationaryDistT2_detailed_balance G p _ s₂]
  rw [← Finset.mul_sum, sum_transMatrix_row G p 2 s₂, mul_one]

private lemma transMatrix_nonneg (G : SimpleGraph V) {p : V → ℝ} (hp : ValidProb p)
    (T : ℕ) [NeZero T] (s₁ s₂ : V → Fin T) :
    0 ≤ transMatrix G p T s₁ s₂ := by
  rw [transMatrix_apply]
  refine Finset.sum_nonneg fun tx _ ↦ ?_
  split_ifs
  · exact txWeight_nonneg hp tx
  · exact le_rfl

/-- From any state $s_1$, transitioning to the all-zero state `0` in one step has strictly
positive probability when $p_i \in (0, 1)$. -/
lemma transMatrix_T2_to_zero_pos (G : SimpleGraph V)
    {p : V → ℝ} (hp : StrictProb p) (s₁ : V → Fin 2) :
    0 < transMatrix G p 2 s₁ 0 := by
  classical
  have h1 : ¬ ∃ i, s₁ i = 1 ∧ (0 : V → Fin 2) i = 1 := by
    rintro ⟨i, _, h0⟩
    simp at h0
  have h2 : ¬ ∃ i, i ∈ blockedSet G s₁ ∧ (0 : V → Fin 2) i = 1 := by
    rintro ⟨i, _, h0⟩
    simp at h0
  rw [transMatrix_T2_eq_prod_of_no_conflict G p h1 h2, activeSet_zero, Finset.prod_empty, one_mul]
  refine Finset.prod_pos fun i _ ↦ ?_
  linarith [((strictProb_iff p).mp hp i).2]

/-- From the all-zero state `0`, transitioning to any state $s_2$ in one step has strictly
positive probability when $p_i \in (0, 1)$. -/
lemma transMatrix_T2_from_zero_pos (G : SimpleGraph V)
    {p : V → ℝ} (hp : StrictProb p) (s₂ : V → Fin 2) :
    0 < transMatrix G p 2 0 s₂ := by
  classical
  have h1 : ¬ ∃ i, (0 : V → Fin 2) i = 1 ∧ s₂ i = 1 := by
    rintro ⟨i, h0, _⟩
    simp at h0
  have h2 : ¬ ∃ i, i ∈ blockedSet G (0 : V → Fin 2) ∧ s₂ i = 1 := by
    rw [blockedSet_zero]
    rintro ⟨i, hi, _⟩
    exact Finset.notMem_empty i hi
  rw [transMatrix_T2_eq_prod_of_no_conflict G p h1 h2]
  refine mul_pos (Finset.prod_pos fun i _ ↦ ?_) (Finset.prod_pos fun i _ ↦ ?_)
  · exact ((strictProb_iff p).mp hp i).1
  · linarith [((strictProb_iff p).mp hp i).2]

/-- Two-step strict positivity: when $p_i \in (0, 1)$ for all $i \in V$, every entry of the
two-step transition matrix $P^2$ is strictly positive (since every state can visit `0` and
proceed to any target state). -/
theorem transMatrix_T2_sq_pos (G : SimpleGraph V)
    {p : V → ℝ} (hp : StrictProb p) (s₁ s₂ : V → Fin 2) :
    0 < ((transMatrix G p 2) ^ 2) s₁ s₂ := by
  rw [sq, Matrix.mul_apply]
  refine lt_of_lt_of_le
    (mul_pos (transMatrix_T2_to_zero_pos G hp s₁) (transMatrix_T2_from_zero_pos G hp s₂))
    (Finset.single_le_sum
      (f := fun s : V → Fin 2 ↦ transMatrix G p 2 s₁ s * transMatrix G p 2 s s₂)
      (fun s _ ↦ mul_nonneg (transMatrix_nonneg G hp.validProb 2 s₁ s)
        (transMatrix_nonneg G hp.validProb 2 s s₂))
      (Finset.mem_univ (0 : V → Fin 2)))

/-- Uniqueness of the stationary distribution for $T = 2$: when $p_i \in (0, 1)$ for all
$i \in V$, `stationaryDistT2 G p` is the unique probability distribution satisfying
$\pi P = \pi$. -/
theorem stationaryDistT2_unique (G : SimpleGraph V) [DecidableRel G.Adj]
    {p : V → ℝ} (hp : StrictProb p) {π : (V → Fin 2) → ℝ}
    (_hπ_nonneg : ∀ s, 0 ≤ π s) (hπ_sum : ∑ s : V → Fin 2, π s = 1)
    (hπ_stat : ∀ s₂, ∑ s₁ : V → Fin 2, π s₁ * transMatrix G p 2 s₁ s₂ = π s₂) :
    π = stationaryDistT2 G p := by
  let μ := stationaryDistT2 G p
  have hμ_pos : ∀ s, 0 < μ s := stationaryDistT2_pos G hp
  have hμ_sum : ∑ s : V → Fin 2, μ s = 1 := sum_stationaryDistT2 G hp.validProb
  have hμ_stat : ∀ s₂, ∑ s₁ : V → Fin 2, μ s₁ * transMatrix G p 2 s₁ s₂ = μ s₂ :=
    stationaryDistT2_isStationary G hp.validProb
  have hπ_sq : ∀ s₂, ∑ s₁ : V → Fin 2, π s₁ * ((transMatrix G p 2) ^ 2) s₁ s₂ = π s₂ := by
    intro s₂
    simp only [sq, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hπ_stat]
  have hμ_sq : ∀ s₂, ∑ s₁ : V → Fin 2, μ s₁ * ((transMatrix G p 2) ^ 2) s₁ s₂ = μ s₂ := by
    intro s₂
    simp only [sq, Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hμ_stat]
  have hne : (Finset.univ : Finset (V → Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_min_image Finset.univ (fun s ↦ π s / μ s) hne
  let m := π s_min / μ s_min
  have hge : ∀ s : V → Fin 2, 0 ≤ π s - m * μ s := by
    intro s
    have hle : m ≤ π s / μ s := hs_min s (Finset.mem_univ s)
    have hmul : m * μ s ≤ π s := (le_div_iff₀ (hμ_pos s)).mp hle
    linarith
  have hsum_zero :
      ∑ s₁ : V → Fin 2, (π s₁ - m * μ s₁) * ((transMatrix G p 2) ^ 2) s₁ s_min = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hπ_sq s_min, hμ_sq s_min]
    have hm : m * μ s_min = π s_min := div_mul_cancel₀ _ (hμ_pos s_min).ne'
    linarith
  have hall_eq : ∀ s₁ : V → Fin 2, π s₁ = m * μ s₁ := by
    intro s₁
    have hterm_zero : (π s₁ - m * μ s₁) * ((transMatrix G p 2) ^ 2) s₁ s_min = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦
        mul_nonneg (hge s) (transMatrix_T2_sq_pos G hp s s_min).le).mp hsum_zero s₁
        (Finset.mem_univ s₁)
    rcases mul_eq_zero.mp hterm_zero with hdiff | hp2
    · linarith
    · exact absurd hp2 (transMatrix_T2_sq_pos G hp s₁ s_min).ne'
  have hm_one : m = 1 := by
    have h1 : (1 : ℝ) = m * 1 := by
      calc
        (1 : ℝ) = ∑ s₁ : V → Fin 2, π s₁ := hπ_sum.symm
        _ = ∑ s₁ : V → Fin 2, m * μ s₁ := Finset.sum_congr rfl fun s₁ _ ↦ hall_eq s₁
        _ = m * ∑ s₁ : V → Fin 2, μ s₁ := by rw [← Finset.mul_sum]
        _ = m * 1 := by rw [hμ_sum]
    linarith
  funext s
  rw [hall_eq s, hm_one, one_mul]

end DecidableVert

end StationaryT2

end

end Papers.arxiv_2503_09869
