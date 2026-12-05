module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Juan de Dios
   Jaime-Alcántara, "Stable formulations for the Capacitated Facility Location Problem with
   Customer Preferences", arXiv:2507.21944 (arXiv:2507.21944v1),
   https://arxiv.org/abs/2507.21944. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21944.Defs
public import PaperLib.Combinatorics.Digraph.Acyclic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cyclic-Coalition Stability and Lemmas 1–2

Formalization of Section 6 (greedy sequential allocation, Lemma 1 and its converse, and repaired
Lemma 2 with counterexamples) of Domínguez and Jaime-Alcántara, *Stable formulations for the
Capacitated Facility Location Problem with Customer Preferences* (`arXiv:2507.21944v1`).

## Main declarations

- `greedyOrderPrefix`, `greedyOrderAlloc`: greedy sequential allocation along customer order `σ`.
- `isCyclicCoalitionStable_greedyOrderAlloc`,
  `isCyclicCoalitionStable_greedyOrderAlloc_of_card_le`,
  `isCyclicCoalitionStable_greedyOrderAlloc_perm`,
  `exists_equiv_greedyOrderAlloc_of_isCyclicCoalitionStable`: Lemma 1
  and its exact converse via preference-digraph acyclicity.
- `exists_distinctPlant_subset_or_pair_of_isBlockingSet`,
  `isCyclicCoalitionStable_iff_distinctPlant`,
  `isCyclicCoalitionStable_iff_setBijection`,
  `lemma2_literal_counterexample`,
  `lemma2_proof_case2_counterexample`: repaired Lemma 2, set-bijection characterization, and
  counterexamples.

## Source correspondence

Corresponds to `CFLP_with_preferences-FINAL.tex`, Section 6
(`\label{sec:cycliccoalitionstablemodels}`, `L484`):

- Greedy sequential allocation and Lemma 1:
  `greedyOrderPrefix`, `greedyOrderAlloc`, `isCyclicCoalitionStable_greedyOrderAlloc`,
  `exists_equiv_greedyOrderAlloc_of_isCyclicCoalitionStable`.
- Lemma 2 (L497–519, unlabelled):
  `exists_distinctPlant_subset_or_pair_of_isBlockingSet`,
  `isCyclicCoalitionStable_iff_distinctPlant`, `isCyclicCoalitionStable_iff_setBijection`,
  `lemma2_literal_counterexample`, `lemma2_proof_case2_counterexample`.

## Formalization notes

Literal Lemma 2 (`CFLP_with_preferences-FINAL.tex`, L497–519) fails for `|J| = 3`, `|I| = 4` when a
blocking set of size `4` only yields a blocking pair (`2 < 3`), and Case 2 yields size `2` with a
reversed preference arc (`lemma2_literal_counterexample`, `lemma2_proof_case2_counterexample`;
repaired in `exists_distinctPlant_subset_or_pair_of_isBlockingSet`).
-/

public section

namespace Papers.arxiv_2507_21944

/-! ### Greedy sequential allocation -/

section GreedyAllocation

variable {I J : Type*} [Fintype I] [DecidableEq J]

private lemma availablePlants_nonempty {n : ℕ} (c : J → ℕ) (openSet : Finset J)
    (hcap_n : n < ∑ j ∈ openSet, c j) (prev : Fin n → J) :
    (openSet.filter fun j ↦
      (Finset.univ.filter fun r : Fin n ↦ prev r = j).card < c j).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hempty
  have hle : ∑ j ∈ openSet, c j ≤
      ∑ j ∈ openSet, (Finset.univ.filter fun r : Fin n ↦ prev r = j).card :=
    Finset.sum_le_sum fun j hj ↦ Nat.le_of_not_lt (hempty hj)
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := Finset.univ.filter fun r : Fin n ↦ prev r ∈ openSet)
    (f := prev) (t := openSet) fun _ hr ↦ (Finset.mem_filter.mp hr).2
  have hcong : ∑ j ∈ openSet, ((Finset.univ.filter fun r : Fin n ↦ prev r ∈ openSet).filter
        fun r ↦ prev r = j).card =
      ∑ j ∈ openSet, (Finset.univ.filter fun r : Fin n ↦ prev r = j).card :=
    Finset.sum_congr rfl fun j hj ↦ congrArg Finset.card <| by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      exact fun hr ↦ hr ▸ hj
  have hle_n : (Finset.univ.filter fun r : Fin n ↦ prev r ∈ openSet).card ≤ n :=
    (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
  omega

/-- Greedy sequential allocation prefix assigning the first `n ≤ |I|` customers (in order `σ`)
to their `(pref (σ k))`-most-preferred available plant in `openSet`. -/
def greedyOrderPrefix (c : J → ℕ) (pref : I → LinearOrder J) (openSet : Finset J)
    (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    (n : ℕ) → n ≤ Fintype.card I → Fin n → J
  | 0, _ => Fin.elim0
  | n + 1, hn =>
    let prev := greedyOrderPrefix c pref openSet σ hcap n (Nat.le_of_succ_le hn)
    let avail := openSet.filter fun j ↦
      (Finset.univ.filter fun r : Fin n ↦ prev r = j).card < c j
    have havail : avail.Nonempty :=
      availablePlants_nonempty c openSet (lt_of_lt_of_le hn hcap) prev
    Fin.snoc prev (@Finset.min' J (pref (σ ⟨n, hn⟩)) avail havail)

private lemma greedyOrderPrefix_castSucc (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) {n : ℕ} (hn : n + 1 ≤ Fintype.card I)
    (r : Fin n) :
    greedyOrderPrefix c pref openSet σ hcap (n + 1) hn r.castSucc =
      greedyOrderPrefix c pref openSet σ hcap n (Nat.le_of_succ_le hn) r := by
  simp [greedyOrderPrefix]

private lemma greedyOrderPrefix_cohere (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    ∀ {m n : ℕ} (hm : m ≤ Fintype.card I) (hn : n ≤ Fintype.card I) (hnm : n ≤ m)
      {k : ℕ} (hk : k < n),
      greedyOrderPrefix c pref openSet σ hcap n hn ⟨k, hk⟩ =
        greedyOrderPrefix c pref openSet σ hcap m hm ⟨k, lt_of_lt_of_le hk hnm⟩
  | 0, _, _, _, hnm, k, hk => by omega
  | m + 1, n, hm, hn, hnm, k, hk => by
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · rfl
    · have hcs : (⟨k, lt_of_lt_of_le hk hnm⟩ : Fin (m + 1)) =
          (⟨k, lt_of_lt_of_le hk (Nat.lt_succ_iff.mp hlt)⟩ : Fin m).castSucc := rfl
      rw [hcs, greedyOrderPrefix_castSucc]
      exact greedyOrderPrefix_cohere c pref openSet σ hcap
        (Nat.le_of_succ_le hm) hn (Nat.lt_succ_iff.mp hlt) hk

private lemma greedyOrderPrefix_mem_openSet (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    ∀ (n : ℕ) (hn : n ≤ Fintype.card I) (r : Fin n),
      greedyOrderPrefix c pref openSet σ hcap n hn r ∈ openSet
  | 0, _, r => Fin.elim0 r
  | n + 1, hn, r => by
    induction r using Fin.lastCases with
    | last =>
      dsimp only [greedyOrderPrefix]; rw [Fin.snoc_last]
      exact (Finset.mem_filter.mp (@Finset.min'_mem J (pref (σ ⟨n, hn⟩)) _ _)).1
    | cast r =>
      rw [greedyOrderPrefix_castSucc]
      exact greedyOrderPrefix_mem_openSet c pref openSet σ hcap n (Nat.le_of_succ_le hn) r

private lemma greedyOrderPrefix_card_le (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    ∀ (n : ℕ) (hn : n ≤ Fintype.card I) (j : J),
      (Finset.univ.filter fun r : Fin n ↦
        greedyOrderPrefix c pref openSet σ hcap n hn r = j).card ≤ c j
  | 0, _, _ => by simp
  | n + 1, hn, j => by
    rw [Finset.card_filter, Fin.sum_univ_castSucc]
    simp only [greedyOrderPrefix, Fin.snoc_castSucc, Fin.snoc_last]
    set prev := greedyOrderPrefix c pref openSet σ hcap n (Nat.le_of_succ_le hn)
    set avail := openSet.filter fun j' ↦
      (Finset.univ.filter fun r : Fin n ↦ prev r = j').card < c j'
    set havail := availablePlants_nonempty c openSet (lt_of_lt_of_le hn hcap) prev
    set jNext := @Finset.min' J (pref (σ ⟨n, hn⟩)) avail havail
    have ih := greedyOrderPrefix_card_le c pref openSet σ hcap n (Nat.le_of_succ_le hn) j
    rw [Finset.card_filter] at ih
    by_cases hj : jNext = j
    · subst hj
      have hlt : (Finset.univ.filter fun r : Fin n ↦ prev r = jNext).card < c jNext :=
        (Finset.mem_filter.mp (@Finset.min'_mem J (pref (σ ⟨n, hn⟩)) avail havail)).2
      rw [Finset.card_filter] at hlt
      dsimp only [prev] at hlt
      simp only [↓reduceIte]; omega
    · simp only [hj, ↓reduceIte, add_zero]; exact ih

/-- Total greedy sequential allocation `I → J` obtained after assigning all `|I|` customers in
the ordering `σ`. -/
def greedyOrderAlloc (c : J → ℕ) (pref : I → LinearOrder J) (openSet : Finset J)
    (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) : I → J :=
  fun i ↦ greedyOrderPrefix c pref openSet σ hcap (Fintype.card I) le_rfl (σ.symm i)

lemma greedyOrderAlloc_def (c : J → ℕ) (pref : I → LinearOrder J) (openSet : Finset J)
    (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    greedyOrderAlloc c pref openSet σ hcap =
      fun i ↦ greedyOrderPrefix c pref openSet σ hcap (Fintype.card I) le_rfl (σ.symm i) := by
  rfl

@[simp, grind =]
lemma greedyOrderAlloc_apply (c : J → ℕ) (pref : I → LinearOrder J) (openSet : Finset J)
    (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) (i : I) :
    greedyOrderAlloc c pref openSet σ hcap i =
      greedyOrderPrefix c pref openSet σ hcap (Fintype.card I) le_rfl (σ.symm i) := by
  rfl

private lemma greedyOrderAlloc_eq_prefix (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) {n : ℕ} (hn : n ≤ Fintype.card I)
    (k : Fin n) :
    greedyOrderAlloc c pref openSet σ hcap (σ ⟨k.1, lt_of_lt_of_le k.2 hn⟩) =
      greedyOrderPrefix c pref openSet σ hcap n hn k := by
  rw [greedyOrderAlloc_apply, σ.symm_apply_apply]
  exact (greedyOrderPrefix_cohere c pref openSet σ hcap le_rfl hn hn k.2).symm

/-- Every customer in `greedyOrderAlloc` is assigned to a facility in `openSet`. -/
theorem greedyOrderAlloc_mem_openSet (c : J → ℕ) (pref : I → LinearOrder J) (openSet : Finset J)
    (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) (i : I) :
    greedyOrderAlloc c pref openSet σ hcap i ∈ openSet :=
  greedyOrderPrefix_mem_openSet c pref openSet σ hcap (Fintype.card I) le_rfl (σ.symm i)

/-- The greedy sequential allocation `greedyOrderAlloc` is feasible for `openSet` and `c`. -/
theorem isFeasibleAlloc_greedyOrderAlloc (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    IsFeasibleAlloc c (· ∈ openSet) (greedyOrderAlloc c pref openSet σ hcap) := by
  rw [isFeasibleAlloc_iff]
  refine ⟨greedyOrderAlloc_mem_openSet c pref openSet σ hcap, fun j ↦ ?_⟩
  have hcard : (Finset.univ.filter fun i : I ↦
      greedyOrderAlloc c pref openSet σ hcap i = j).card =
      (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
        greedyOrderPrefix c pref openSet σ hcap (Fintype.card I) le_rfl r = j).card :=
    Finset.card_bij (fun i _ ↦ σ.symm i) (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ σ.symm.injective h) fun r hr ↦ ⟨σ r, by simpa using hr, σ.symm_apply_apply r⟩
  exact hcard ▸ greedyOrderPrefix_card_le c pref openSet σ hcap (Fintype.card I) le_rfl j

/-- At step `k`, customer `σ k` receives their most preferred plant in `openSet` among all
facilities whose load prior to step `k` is strictly below capacity. -/
theorem greedyOrderAlloc_min_available (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) (k : Fin (Fintype.card I)) {j : J}
    (hj : j ∈ openSet)
    (hload : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
      r < k ∧ greedyOrderAlloc c pref openSet σ hcap (σ r) = j).card < c j) :
    (pref (σ k)).le (greedyOrderAlloc c pref openSet σ hcap (σ k)) j := by
  have hcard : (Finset.univ.filter fun r : Fin k.1 ↦
      greedyOrderPrefix c pref openSet σ hcap k.1 (Nat.le_of_lt k.2) r = j).card =
      (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
        r < k ∧ greedyOrderAlloc c pref openSet σ hcap (σ r) = j).card :=
    Finset.card_bij (fun r _ ↦ ⟨r.1, lt_trans r.2 k.2⟩)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨r.2, (greedyOrderAlloc_eq_prefix c pref openSet σ hcap _ r).trans hr⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨⟨r.1, hr.1⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← greedyOrderAlloc_eq_prefix c pref openSet σ hcap (Nat.le_of_lt k.2) ⟨r.1, hr.1⟩]
        exact hr.2)
  have heq : greedyOrderAlloc c pref openSet σ hcap (σ k) =
      greedyOrderPrefix c pref openSet σ hcap (k.1 + 1) k.2 (Fin.last k.1) := by
    simpa [Fin.last] using greedyOrderAlloc_eq_prefix c pref openSet σ hcap k.2 (Fin.last k.1)
  rw [heq]; dsimp only [greedyOrderPrefix]; rw [Fin.snoc_last]
  exact @Finset.min'_le J (pref (σ k)) _ j (Finset.mem_filter.mpr ⟨hj, hcard ▸ hload⟩)

private lemma card_before_lt_of_le {assign : I → J} {c : J → ℕ} {openPlants : J → Prop}
    (hfeas : IsFeasibleAlloc c openPlants assign) (σ : Fin (Fintype.card I) ≃ I)
    {k₁ k₂ : Fin (Fintype.card I)} (hle : k₁ ≤ k₂) :
    (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
      r < k₁ ∧ assign (σ r) = assign (σ k₂)).card < c (assign (σ k₂)) := by
  let j := assign (σ k₂)
  have hsub : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦ r < k₁ ∧ assign (σ r) = j) ⊂
      Finset.univ.filter fun r : Fin (Fintype.card I) ↦ assign (σ r) = j := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨k₂, by simp [j], by simp [not_lt.mpr hle]⟩
    · intro r hr; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2
  have hcard : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦ assign (σ r) = j).card =
      (Finset.univ.filter fun i : I ↦ assign i = j).card :=
    Finset.card_bij (fun r _ ↦ σ r) (fun _ hr ↦ by simpa using hr)
      (fun _ _ _ _ h ↦ σ.injective h) fun i hi ↦ ⟨σ.symm i, by simpa using hi, σ.apply_symm_apply i⟩
  exact lt_of_lt_of_le (hcard ▸ Finset.card_lt_card hsub) ((isFeasibleAlloc_iff.mp hfeas).2 j)

/-- Uniqueness of the greedy sequential allocation: any feasible allocation satisfying the greedy
choice property along `σ` coincides with `greedyOrderAlloc`. -/
theorem greedyOrderAlloc_unique_of_greedy (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) {assign : I → J}
    (hfeas : IsFeasibleAlloc c (· ∈ openSet) assign)
    (hgreedy : ∀ (k : Fin (Fintype.card I)) {j : J}, j ∈ openSet →
      (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
        r < k ∧ assign (σ r) = j).card < c j → (pref (σ k)).le (assign (σ k)) j) :
    assign = greedyOrderAlloc c pref openSet σ hcap := by
  have hstep : ∀ (n : ℕ) (hn : n < Fintype.card I),
      assign (σ ⟨n, hn⟩) = greedyOrderAlloc c pref openSet σ hcap (σ ⟨n, hn⟩) := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      let k : Fin (Fintype.card I) := ⟨n, hn⟩
      let g := greedyOrderAlloc c pref openSet σ hcap
      have hload_eq : ∀ j : J,
          (Finset.univ.filter fun r : Fin (Fintype.card I) ↦ r < k ∧ assign (σ r) = j).card =
          (Finset.univ.filter fun r : Fin (Fintype.card I) ↦ r < k ∧ g (σ r) = j).card :=
        fun j ↦ congrArg Finset.card <| by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_congr_right_iff]
          intro hr
          have heq : assign (σ r) = g (σ r) := ih r.1 hr r.2
          rw [heq]
      have ha_lt : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
          r < k ∧ g (σ r) = assign (σ k)).card < c (assign (σ k)) :=
        (hload_eq _).symm ▸ card_before_lt_of_le hfeas σ le_rfl
      have hg_lt : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
          r < k ∧ assign (σ r) = g (σ k)).card < c (g (σ k)) :=
        hload_eq _ ▸ card_before_lt_of_le
          (isFeasibleAlloc_greedyOrderAlloc c pref openSet σ hcap) σ le_rfl
      exact @le_antisymm J (pref (σ k)).toPartialOrder _ _
        (hgreedy k (greedyOrderAlloc_mem_openSet c pref openSet σ hcap (σ k)) hg_lt)
        (greedyOrderAlloc_min_available c pref openSet σ hcap k
          ((isFeasibleAlloc_iff.mp hfeas).1 (σ k)) ha_lt)
  funext i; simpa using hstep (σ.symm i).1 (σ.symm i).2

end GreedyAllocation

/-! ### Cycle extraction helpers and Lemma 1 -/

section Lemma1AndConverse

variable {I J : Type*} [Fintype I] [DecidableEq J]

/-- **Lemma 1:** Any allocation generated sequentially by
`greedyOrderAlloc` along an arbitrary customer ordering `σ` is cyclic-coalition stable. -/
theorem isCyclicCoalitionStable_greedyOrderAlloc (c : J → ℕ) (pref : I → LinearOrder J)
    (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j) :
    IsCyclicCoalitionStable c pref (· ∈ openSet) (greedyOrderAlloc c pref openSet σ hcap) := by
  let g := greedyOrderAlloc c pref openSet σ hcap
  have hfeas : IsFeasibleAlloc c (· ∈ openSet) g :=
    isFeasibleAlloc_greedyOrderAlloc c pref openSet σ hcap
  have hlt_step : ∀ {k₀ k₁ : Fin (Fintype.card I)}, k₀ < k₁ →
      ¬ (pref (σ k₀)).lt (g (σ k₁)) (g (σ k₀)) := by
    intro k₀ k₁ hlt hbad
    have hle := greedyOrderAlloc_min_available c pref openSet σ hcap k₀
      (greedyOrderAlloc_mem_openSet c pref openSet σ hcap (σ k₁))
      (card_before_lt_of_le hfeas σ (le_of_lt hlt))
    exact @not_le_of_gt J (pref (σ k₀)).toPreorder _ _ hbad hle
  rw [isCyclicCoalitionStable_iff, isPairwiseStable_iff, isCustomerStable_iff]
  refine ⟨⟨⟨hfeas, fun i hbc ↦ ?_⟩, fun i₁ i₂ hpair ↦ ?_⟩, fun S hS ↦ ?_⟩
  · rw [isBlockingCustomer_iff] at hbc
    obtain ⟨j', hj'lt, hj'open, hj'card⟩ := hbc
    have hle_card : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
        r < σ.symm i ∧ g (σ r) = j').card ≤
        (Finset.univ.filter fun i' : I ↦ g i' = j').card :=
      Finset.card_le_card_of_injOn σ
        (fun r hr ↦ by simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2)
        (fun _ _ _ _ h ↦ σ.injective h)
    have hle := greedyOrderAlloc_min_available c pref openSet σ hcap (σ.symm i) hj'open
      (lt_of_le_of_lt hle_card hj'card)
    rw [σ.apply_symm_apply] at hle
    exact @not_le_of_gt J (pref i).toPreorder _ _ hj'lt hle
  · rw [isBlockingPair_iff] at hpair
    obtain ⟨hne, hlt₁, hlt₂⟩ := hpair
    rcases lt_trichotomy (σ.symm i₁) (σ.symm i₂) with hlt | heq | hgt
    · have h := hlt_step hlt; rw [σ.apply_symm_apply, σ.apply_symm_apply] at h; exact h hlt₁
    · exact hne (congrArg g (σ.symm.injective heq))
    · have h := hlt_step hgt; rw [σ.apply_symm_apply, σ.apply_symm_apply] at h; exact h hlt₂
  · rw [isBlockingSet_iff] at hS
    obtain ⟨hcard, γ, hγ⟩ := hS
    let T : Finset (Fin (Fintype.card I)) := S.image σ.symm
    have hT_ne : T.Nonempty := (Finset.card_pos.mp (by omega)).image σ.symm
    let k₀ := T.min' hT_ne
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem T hT_ne)
    let k₁ := σ.symm (γ ⟨i₀, hi₀⟩).1
    have hle : k₀ ≤ k₁ := Finset.min'_le T k₁ (Finset.mem_image_of_mem σ.symm (γ ⟨i₀, hi₀⟩).2)
    have hlt_k : k₀ < k₁ := by
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hi_eq : i₀ = (γ ⟨i₀, hi₀⟩).1 := σ.symm.injective (hi₀_eq.trans heq)
      have hbad := hγ ⟨i₀, hi₀⟩
      change (pref i₀).lt (g (γ ⟨i₀, hi₀⟩).1) (g i₀) at hbad
      rw [← hi_eq] at hbad
      exact @lt_irrefl J (pref i₀).toPreorder _ hbad
    have h := hlt_step hlt_k
    have hσk₀ : σ k₀ = i₀ := by dsimp only [k₀]; rw [← hi₀_eq, σ.apply_symm_apply]
    have hσk₁ : σ k₁ = (γ ⟨i₀, hi₀⟩).1 := σ.apply_symm_apply _
    rw [hσk₀, hσk₁] at h
    exact h (hγ ⟨i₀, hi₀⟩)

/-- **Lemma 1 (unit-lower-bounded capacity specialization):** If `|I| ≤ |openSet|` and every open
plant has capacity at least `1`, then `greedyOrderAlloc` is cyclic-coalition stable. -/
theorem isCyclicCoalitionStable_greedyOrderAlloc_of_card_le (c : J → ℕ)
    (pref : I → LinearOrder J) (openSet : Finset J) (σ : Fin (Fintype.card I) ≃ I)
    (hcard : Fintype.card I ≤ openSet.card) (hc : ∀ j ∈ openSet, 1 ≤ c j) :
    IsCyclicCoalitionStable c pref (· ∈ openSet)
      (greedyOrderAlloc c pref openSet σ (by
        calc Fintype.card I ≤ openSet.card := hcard
          _ = ∑ _j ∈ openSet, 1 := by simp
          _ ≤ ∑ j ∈ openSet, c j := Finset.sum_le_sum hc)) :=
  isCyclicCoalitionStable_greedyOrderAlloc c pref openSet σ _

/-- **Lemma 1 (`Equiv.Perm (Fin n)` wrapper):** For `I = Fin n` and a customer permutation
`σ : Equiv.Perm (Fin n)`, greedy allocation into `openSet` with `n ≤ |openSet|` and positive
capacities is cyclic-coalition stable. -/
theorem isCyclicCoalitionStable_greedyOrderAlloc_perm {n : ℕ} (c : J → ℕ)
    (pref : Fin n → LinearOrder J) (openSet : Finset J) (σ : Equiv.Perm (Fin n))
    (hcard : n ≤ openSet.card) (hc : ∀ j ∈ openSet, 1 ≤ c j) :
    IsCyclicCoalitionStable c pref (· ∈ openSet)
      (greedyOrderAlloc c pref openSet ((finCongr (Fintype.card_fin n)).trans σ) (by
        calc Fintype.card (Fin n) = n := Fintype.card_fin n
          _ ≤ openSet.card := hcard
          _ = ∑ _j ∈ openSet, 1 := by simp
          _ ≤ ∑ j ∈ openSet, c j := Finset.sum_le_sum hc)) :=
  isCyclicCoalitionStable_greedyOrderAlloc c pref openSet _ _

private lemma arrowWalk_cons_decomp {V : Type*} {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) (hp : 0 < p.length) :
    ∃ (z : V) (q : TauCeti.ArrowWalk Q u z) (e : Q z v), p = q.cons e := by
  cases p with | nil => simp at hp | cons q e => exact ⟨_, q, e, rfl⟩

private lemma arrowWalk_split {V : Type*} {Q : V → V → Type*} {a b c : V}
    (p : TauCeti.ArrowWalk Q a c) (hb : b ∈ p.vertices) :
    ∃ (p₁ : TauCeti.ArrowWalk Q a b) (p₂ : TauCeti.ArrowWalk Q b c),
      p = p₁.comp p₂ ∧ p₁.length + p₂.length = p.length := by
  obtain ⟨p₁, p₂, h⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ a c p b hb
  exact ⟨p₁, p₂, h, h ▸ (@Quiver.Path.length_comp V ⟨Q⟩ a b p₁ c p₂).symm⟩

private lemma exists_perm_of_cycleList {V : Type*} [DecidableEq V] {D : Digraph V} {L : List V}
    (hL_nodup : L.Nodup) (hL_pos : 0 < L.length)
    (hL_wrap : D.Adj (L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos)) (L[0]'hL_pos))
    (hL_step : ∀ (t : ℕ) (ht : t + 1 < L.length), D.Adj L[t] L[t + 1]) :
    ∃ γ : Equiv.Perm L.toFinset,
      (∀ x : L.toFinset, D.Adj x.1 (γ x).1) ∧ (∀ x : L.toFinset, D.Adj (γ.symm x).1 x.1) := by
  let e : Fin L.length ≃ L.toFinset := Equiv.ofBijective
    (fun t ↦ ⟨L[t.1], List.mem_toFinset.mpr (List.getElem_mem t.2)⟩)
    ⟨fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp (congrArg Subtype.val h)),
      fun ⟨_, hx⟩ ↦ by
        obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
        exact ⟨⟨t, ht⟩, rfl⟩⟩
  let next : Equiv.Perm (Fin L.length) :=
    { toFun := fun t ↦ ⟨if t.1 + 1 < L.length then t.1 + 1 else 0, by split_ifs <;> omega⟩
      invFun := fun t ↦ ⟨if t.1 = 0 then L.length - 1 else t.1 - 1, by split_ifs <;> omega⟩
      left_inv := fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega)
      right_inv := fun t ↦ Fin.ext (by dsimp; split_ifs at * <;> omega) }
  let γ : Equiv.Perm L.toFinset := e.symm.trans (next.trans e)
  have hnext : ∀ x : L.toFinset, D.Adj x.1 (γ x).1 := fun x ↦ by
    obtain ⟨t, rfl⟩ := e.surjective x
    dsimp [γ]; rw [e.symm_apply_apply]
    change D.Adj L[t.1] L[(next t).1]
    by_cases hlt : t.1 + 1 < L.length
    · have hidx : (next t).1 = t.1 + 1 := by
        change (if t.1 + 1 < L.length then t.1 + 1 else 0) = t.1 + 1
        exact ite_eq_left_iff.mpr (fun h' ↦ absurd hlt h')
      exact (congrArg (fun k : Fin L.length ↦ D.Adj L[t.1] L[k.1])
        (Fin.ext hidx : next t = ⟨t.1 + 1, hlt⟩)).mpr (hL_step t.1 hlt)
    · have ht_eq : t = ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
      subst ht_eq
      have hidx : (next ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩).1 = 0 := by
        change (if L.length - 1 + 1 < L.length then L.length - 1 + 1 else 0) = 0
        exact ite_eq_right_iff.mpr (fun h' ↦ absurd h' (by omega))
      exact (congrArg (fun k : Fin L.length ↦ D.Adj L[L.length - 1] L[k.1])
        (Fin.ext hidx :
          next ⟨L.length - 1, Nat.sub_lt hL_pos Nat.one_pos⟩ = ⟨0, hL_pos⟩)).mpr hL_wrap
  exact ⟨γ, hnext, fun x ↦ by simpa only [Equiv.apply_symm_apply] using hnext (γ.symm x)⟩

private lemma exists_pair_or_perm_of_isCycle {V : Type*} {D : Digraph V}
    (hloop : ∀ v, ¬ D.Adj v v) {v₀ : V} (c : TauCeti.ArrowWalk D.AdjHom v₀ v₀)
    (hc : c.IsCycle) :
    (∃ u v : V, u ≠ v ∧ D.Adj u v ∧ D.Adj v u) ∨
      ∃ (S : Finset V) (γ : Equiv.Perm S), 3 ≤ S.card ∧ (∀ x ∈ S, x ∈ c.vertices) ∧
        (∀ x : S, D.Adj x.1 (γ x).1) ∧ (∀ x : S, D.Adj (γ.symm x).1 x.1) := by
  classical
  have hc_pos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
  by_cases hlen3 : c.length < 3
  · left
    obtain ⟨z, p, e₂, hcp⟩ := arrowWalk_cons_decomp c hc_pos
    rcases Nat.eq_zero_or_pos p.length with hp0 | hp_pos
    · have heq := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v₀ z p hp0
      exact absurd (heq ▸ e₂.down) (hloop v₀)
    · obtain ⟨u, q, e₁, hpq⟩ := arrowWalk_cons_decomp p hp_pos
      have hq0 : q.length = 0 := by
        have hlen : c.length = q.length + 2 := by rw [hcp, hpq]; rfl
        omega
      have hu : v₀ = u := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v₀ u q hq0
      have hadj₁ : D.Adj v₀ z := hu ▸ e₁.down
      exact ⟨v₀, z, fun h ↦ hloop v₀ (h ▸ hadj₁), hadj₁, e₂.down⟩
  · right
    let L : List V := c.vertices.tail
    have hL_nodup : L.Nodup := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.2
    have hveq : c.vertices = v₀ :: L := by
      have hv := c.vertices_eq_cons_map_target_arrows; rwa [c.map_target_arrows] at hv
    have hL_len : L.length = c.length := by
      rw [← c.length_arrows]; change c.vertices.tail.length = _
      rw [c.vertices_eq_cons_map_target_arrows, List.tail_cons, List.length_map]
    have hL_pos : 0 < L.length := hL_len.symm ▸ hc_pos
    have hchain : (v₀ :: L).IsChain D.Adj := hveq ▸ Digraph.isChain_vertices c
    rw [List.isChain_iff_getElem] at hchain
    have hL_last : L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos) = v₀ := by
      have hg := c.vertices_getLast?; rw [hveq] at hg
      have hne : L ≠ [] := List.ne_nil_of_length_pos hL_pos
      rw [List.getLast?_cons_of_ne_nil hne, List.getLast?_eq_some_getLast hne,
        Option.some.injEq] at hg
      rw [← List.getLast_eq_getElem]; exact hg
    have hL_wrap : D.Adj (L[L.length - 1]'(Nat.sub_lt hL_pos Nat.one_pos)) (L[0]'hL_pos) := by
      rw [hL_last]; exact hchain 0 (by simp [hL_pos])
    obtain ⟨γ, hγ, hγs⟩ := exists_perm_of_cycleList hL_nodup hL_pos hL_wrap
      fun t ht ↦ hchain (t + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ ht)
    exact ⟨L.toFinset, γ, by rw [List.toFinset_card_of_nodup hL_nodup, hL_len]; omega,
      fun x hx ↦ by rw [hveq]; exact List.mem_cons_of_mem v₀ (List.mem_toFinset.mp hx), hγ, hγs⟩

private lemma exists_blocking_of_cycle_forward {I J : Type*} (pref : I → LinearOrder J)
    (assign : I → J) {v : I}
    (cwalk : TauCeti.ArrowWalk
      (Digraph.AdjHom (D := ⟨fun i₁ i₂ ↦ (pref i₂).lt (assign i₁) (assign i₂)⟩)) v v)
    (hc : cwalk.IsCycle) :
    (∃ i₁ i₂ : I, IsBlockingPair pref assign i₁ i₂) ∨
      ∃ S : Finset I, IsBlockingSet pref assign S := by
  let D : Digraph I := ⟨fun i₁ i₂ ↦ (pref i₂).lt (assign i₁) (assign i₂)⟩
  have hloop : ∀ w : I, ¬ D.Adj w w := fun w h ↦ @lt_irrefl J (pref w).toPreorder _ h
  rcases exists_pair_or_perm_of_isCycle hloop cwalk hc with
    ⟨u, v, -, huv, hvu⟩ | ⟨S, γ, hcard, -, -, hγs⟩
  · exact Or.inl ⟨u, v, isBlockingPair_iff.mpr
      ⟨(@ne_of_lt J (pref v).toPreorder _ _ huv), hvu, huv⟩⟩
  · exact Or.inr ⟨S, isBlockingSet_iff.mpr ⟨hcard, γ.symm, hγs⟩⟩

/-- **Converse to Lemma 1:** Every cyclic-coalition stable allocation `assign` for `openSet`
arises as `greedyOrderAlloc` for some customer ordering `σ : Fin (Fintype.card I) ≃ I`. -/
theorem exists_equiv_greedyOrderAlloc_of_isCyclicCoalitionStable (c : J → ℕ)
    (pref : I → LinearOrder J) (openSet : Finset J) (assign : I → J)
    (hstab : IsCyclicCoalitionStable c pref (· ∈ openSet) assign) :
    ∃ (σ : Fin (Fintype.card I) ≃ I) (hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j),
      greedyOrderAlloc c pref openSet σ hcap = assign := by
  have hfeas : IsFeasibleAlloc c (· ∈ openSet) assign :=
    (isCustomerStable_iff.mp
      (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hstab).1).1).1
  have hcap : Fintype.card I ≤ ∑ j ∈ openSet, c j := by
    calc Fintype.card I = (Finset.univ : Finset I).card := rfl
      _ = ∑ j ∈ (Finset.univ : Finset I).image assign,
            (Finset.univ.filter fun i : I ↦ assign i = j).card :=
        Finset.card_eq_sum_card_fiberwise fun _ _ ↦
          Finset.mem_image_of_mem assign (Finset.mem_univ _)
      _ ≤ ∑ j ∈ openSet, (Finset.univ.filter fun i : I ↦ assign i = j).card :=
        Finset.sum_le_sum_of_subset fun j hj ↦
          let ⟨i, _, hi⟩ := Finset.mem_image.mp hj; hi ▸ (isFeasibleAlloc_iff.mp hfeas).1 i
      _ ≤ ∑ j ∈ openSet, c j := Finset.sum_le_sum fun j _ ↦ (isFeasibleAlloc_iff.mp hfeas).2 j
  let D : Digraph I := ⟨fun i₁ i₂ ↦ (pref i₂).lt (assign i₁) (assign i₂)⟩
  have hD_acyc : D.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]
    rintro ⟨v, cwalk, hc⟩
    rcases exists_blocking_of_cycle_forward pref assign cwalk hc with
      ⟨i₁, i₂, hpair⟩ | ⟨S, hS⟩
    · exact (isPairwiseStable_iff.mp (isCyclicCoalitionStable_iff.mp hstab).1).2 i₁ i₂ hpair
    · exact (isCyclicCoalitionStable_iff.mp hstab).2 S hS
  obtain ⟨e, he⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD_acyc
  let σ : Fin (Fintype.card I) ≃ I := e.symm
  refine ⟨σ, hcap, ?_⟩
  symm
  refine greedyOrderAlloc_unique_of_greedy c pref openSet σ hcap hfeas fun k j hj _ ↦ ?_
  by_contra hnot
  have hlt : (pref (σ k)).lt j (assign (σ k)) := @lt_of_not_ge J (pref (σ k)) _ _ hnot
  have hnot_bc := (isCustomerStable_iff.mp (isPairwiseStable_iff.mp
    (isCyclicCoalitionStable_iff.mp hstab).1).1).2 (σ k)
  rw [isBlockingCustomer_iff] at hnot_bc; push Not at hnot_bc
  have hc_le := hnot_bc j hlt hj
  have hcard_eq : (Finset.univ.filter fun r : Fin (Fintype.card I) ↦
      r < k ∧ assign (σ r) = j).card =
      (Finset.univ.filter fun i' : I ↦ assign i' = j).card := by
    refine Finset.card_bij (fun r _ ↦ σ r)
      (fun _ hr ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr.2)
      (fun _ _ _ _ h ↦ σ.injective h) fun i' hi' ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi'
    have hrlt : σ.symm i' < k := by
      have hlt' : e i' < e (σ k) :=
        he (by change (pref (σ k)).lt (assign i') (assign (σ k)); rwa [hi'])
      simpa [σ] using hlt'
    exact ⟨σ.symm i', by simp [hrlt, hi'], σ.apply_symm_apply i'⟩
  omega

end Lemma1AndConverse

/-! ### Repaired Lemma 2 and counterexample -/

section Lemma2AndCounterexample

private def arrowWalk_iterate {V : Type*} (D : Digraph V) (f : V → V)
    (hf : ∀ v, D.Adj v (f v)) (u : V) :
    ∀ m : ℕ, TauCeti.ArrowWalk D.AdjHom u (f^[m] u)
  | 0 => TauCeti.ArrowWalk.nil u
  | m + 1 =>
    (arrowWalk_iterate D f hf u m).cons ⟨by rw [Function.iterate_succ_apply']; exact hf (f^[m] u)⟩

private lemma arrowWalk_iterate_length {V : Type*} (D : Digraph V) (f : V → V)
    (hf : ∀ v, D.Adj v (f v)) (u : V) :
    ∀ m : ℕ, (arrowWalk_iterate D f hf u m).length = m
  | 0 => rfl | m + 1 => congrArg (· + 1) (arrowWalk_iterate_length D f hf u m)

private def walkTargetCast {V : Type*} {D : Digraph V} {u v w : V} (h : v = w)
    (p : TauCeti.ArrowWalk D.AdjHom u v) : TauCeti.ArrowWalk D.AdjHom u w := h ▸ p

private lemma walkTargetCast_length {V : Type*} {D : Digraph V} {u v w : V} (h : v = w)
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (walkTargetCast h p).length = p.length := by
  cases h; rfl

private lemma exists_distinctPlant_cycle_or_pair {I J : Type*} (pref : I → LinearOrder J)
    (assign : I → J) (S : Finset I) (hS : IsBlockingSet pref assign S) :
    (∃ S' ⊆ S, IsDistinctPlantBlockingSet pref assign S') ∨
      ∃ i₁ ∈ S, ∃ i₂ ∈ S, IsBlockingPair pref assign i₁ i₂ := by
  classical
  rw [isBlockingSet_iff] at hS
  obtain ⟨hScard, γ, hγ⟩ := hS
  let D : Digraph S := ⟨fun u v ↦ (pref u.1).lt (assign v.1) (assign u.1)⟩
  have hD_adj : ∀ u : S, D.Adj u (γ u) := fun u ↦ hγ u
  have hS_ne : Nonempty S := Finset.Nonempty.coe_sort (Finset.card_pos.mp (by omega))
  let uInit : S := Classical.arbitrary S
  obtain ⟨a, b, hab, heq_ab⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card S + 1) ↦ γ^[k.1] uInit) (by simp)
  obtain ⟨p₁, p₂, hp_lt, hp_eq⟩ : ∃ p₁ p₂ : ℕ, p₁ < p₂ ∧ γ^[p₁] uInit = γ^[p₂] uInit :=
    (Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab)).elim
      (fun h ↦ ⟨a.1, b.1, h, heq_ab⟩) fun h ↦ ⟨b.1, a.1, h, heq_ab.symm⟩
  let uBase : S := γ^[p₁] uInit
  have hiter_eq : γ^[p₂ - p₁] uBase = uBase := by
    dsimp only [uBase]
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hp_lt), hp_eq]
  let wBase : TauCeti.ArrowWalk D.AdjHom uBase uBase :=
    walkTargetCast hiter_eq (arrowWalk_iterate D γ hD_adj uBase (p₂ - p₁))
  obtain ⟨c0, hc0, -⟩ := wBase.exists_isCycle_arrows_subset
    (by rw [walkTargetCast_length, arrowWalk_iterate_length]; omega)
  let P : ℕ → Prop := fun n ↦
    0 < n ∧ ∃ (u : S) (c : TauCeti.ArrowWalk D.AdjHom u u), c.IsCycle ∧ c.length = n
  have hexP : ∃ n, P n :=
    ⟨c0.length, (TauCeti.ArrowWalk.isCycle_def c0).mp hc0 |>.1, uBase, c0, hc0, rfl⟩
  obtain ⟨hnMin_pos, u₀, c, hc, hc_len⟩ := Nat.find_spec hexP
  have hc_min : ∀ (u : S) (c' : TauCeti.ArrowWalk D.AdjHom u u),
      c'.IsCycle → c.length ≤ c'.length :=
    fun u c' hc' ↦ hc_len ▸ Nat.find_min' hexP
      ⟨(TauCeti.ArrowWalk.isCycle_def c').mp hc' |>.1, u, c', hc', rfl⟩
  obtain ⟨z, p_init, e_last, rfl⟩ := arrowWalk_cons_decomp c (hc_len ▸ hnMin_pos)
  have hinj : ∀ x ∈ (p_init.cons e_last).vertices, ∀ y ∈ (p_init.cons e_last).vertices,
      assign x.1 = assign y.1 → x = y := by
    intro x hx y hy hxy; by_contra hne
    have hmem_p : ∀ w : S, w ∈ (p_init.cons e_last).vertices → w ∈ p_init.vertices := fun w hw ↦ by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hw
      exact hw.elim id fun h ↦ h ▸ @Quiver.Path.start_mem_vertices S ⟨D.AdjHom⟩ _ _ p_init
    obtain ⟨q₁, q₂, hq_eq, hq_len⟩ := arrowWalk_split p_init (hmem_p x hx)
    have hy_comp : y ∈ q₁.vertices.dropLast ++ q₂.vertices := by
      rw [← TauCeti.ArrowWalk.vertices_comp, ← hq_eq]; exact hmem_p y hy
    obtain ⟨a, b, hab_ne, hab_eq, r, hr_len⟩ :
        ∃ a b : S, a ≠ b ∧ assign a.1 = assign b.1 ∧
          ∃ r : TauCeti.ArrowWalk D.AdjHom a b, r.length ≤ p_init.length := by
      rcases List.mem_append.mp hy_comp with hy₁ | hy₂
      · obtain ⟨_, r₂, -, hr_len⟩ := arrowWalk_split q₁ ((List.dropLast_sublist _).mem hy₁)
        exact ⟨y, x, Ne.symm hne, hxy.symm, r₂, by omega⟩
      · obtain ⟨r₁, _, -, hr_len⟩ := arrowWalk_split q₂ hy₂
        exact ⟨x, y, hne, hxy, r₁, by omega⟩
    have hr_pos : 0 < r.length := by
      cases r with | nil => exact absurd rfl hab_ne | cons _ _ => exact Nat.succ_pos _
    obtain ⟨b_prev, r', e_b, rfl⟩ := arrowWalk_cons_decomp r hr_pos
    let w' : TauCeti.ArrowWalk D.AdjHom a a := r'.cons
      ⟨by change (pref b_prev.1).lt (assign a.1) (assign b_prev.1); rw [hab_eq]; exact e_b.down⟩
    obtain ⟨c', hc', hc'_sub⟩ := w'.exists_isCycle_arrows_subset (Nat.succ_pos _)
    have hc'_le : c'.length ≤ w'.length := by
      simpa using hc'.nodup_arrows.length_le_of_subset hc'_sub
    have hmin := hc_min a c' hc'
    have hw'_len : w'.length = r'.length + 1 := rfl
    have hr_cons_len : (r'.cons e_b).length = r'.length + 1 := rfl
    have hc_full_len : (p_init.cons e_last).length = p_init.length + 1 := rfl
    omega
  have hloop : ∀ w : S, ¬ D.Adj w w := fun w h ↦ @lt_irrefl J (pref w.1).toPreorder _ h
  rcases exists_pair_or_perm_of_isCycle hloop (p_init.cons e_last) hc with
    ⟨u, v, -, huv, hvu⟩ | ⟨T, γ', hcard, hmem, hγ', -⟩
  · exact Or.inr ⟨u.1, u.2, v.1, v.2,
      isBlockingPair_iff.mpr ⟨(@ne_of_lt J (pref u.1).toPreorder _ _ huv).symm, huv, hvu⟩⟩
  · let S' : Finset I := T.image Subtype.val
    have hS'_sub : S' ⊆ S := fun x hx ↦
      let ⟨u, _, hu⟩ := Finset.mem_image.mp hx; hu ▸ u.2
    let f : T ≃ S' :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image_of_mem Subtype.val x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hS'_sub y.2⟩, by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp y.2
          exact (show u = ⟨y.1, hS'_sub y.2⟩ from Subtype.ext heq) ▸ hu⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    refine Or.inl ⟨S', hS'_sub, isDistinctPlantBlockingSet_iff.mpr ⟨?_, ?_⟩⟩
    · refine isBlockingSet_iff.mpr
        ⟨by rwa [Finset.card_image_of_injective T Subtype.val_injective],
          f.symm.trans (γ'.trans f), fun x ↦ ?_⟩
      obtain ⟨u, rfl⟩ := f.surjective x; exact hγ' u
    · intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
      exact congrArg Subtype.val (hinj u (hmem u hu) v (hmem v hv) hxy)

/-- **Repaired Lemma 2:** Every blocking set `S` either contains a distinct-plant blocking subset
`S' ⊆ S` (`|S'| ≥ 3`) or contains a blocking pair `(i₁, i₂)` in `S`. -/
theorem exists_distinctPlant_subset_or_pair_of_isBlockingSet {I J : Type*}
    (pref : I → LinearOrder J) (assign : I → J) (S : Finset I)
    (hS : IsBlockingSet pref assign S) :
    (∃ S' ⊆ S, IsDistinctPlantBlockingSet pref assign S') ∨
      ∃ i₁ ∈ S, ∃ i₂ ∈ S, IsBlockingPair pref assign i₁ i₂ :=
  exists_distinctPlant_cycle_or_pair pref assign S hS

/-- **Corollary to Repaired Lemma 2:** An allocation is cyclic-coalition stable if and only if it
is pairwise stable and admits no distinct-plant blocking set. -/
theorem isCyclicCoalitionStable_iff_distinctPlant {I J : Type*} [Fintype I] [DecidableEq J]
    (c : J → ℕ) (pref : I → LinearOrder J) (openPlants : J → Prop) (assign : I → J) :
    IsCyclicCoalitionStable c pref openPlants assign ↔
      IsPairwiseStable c pref openPlants assign ∧
        ∀ S : Finset I, ¬ IsDistinctPlantBlockingSet pref assign S := by
  rw [isCyclicCoalitionStable_iff]
  refine ⟨fun ⟨hpw, hno⟩ ↦ ⟨hpw, fun S hdp ↦ hno S (isDistinctPlantBlockingSet_iff.mp hdp).1⟩,
    fun ⟨hpw, hnodp⟩ ↦ ⟨hpw, fun S hS ↦ ?_⟩⟩
  rcases exists_distinctPlant_subset_or_pair_of_isBlockingSet pref assign S hS with
    ⟨S', -, hS'⟩ | ⟨i₁, -, i₂, -, hpair⟩
  · exact hnodp S' hS'
  · exact (isPairwiseStable_iff.mp hpw).2 i₁ i₂ hpair

/-- **Corollary to Repaired Lemma 2 (set-bijection reading):** An allocation is cyclic-coalition
stable if and only if it is pairwise stable and admits no set-bijection blocking set onto
`S.image assign` (`IsSetBijectionBlockingSet`). -/
theorem isCyclicCoalitionStable_iff_setBijection {I J : Type*} [Fintype I] [DecidableEq J]
    (c : J → ℕ) (pref : I → LinearOrder J) (openPlants : J → Prop) (assign : I → J) :
    IsCyclicCoalitionStable c pref openPlants assign ↔
      IsPairwiseStable c pref openPlants assign ∧
        ∀ S : Finset I, ¬ IsSetBijectionBlockingSet pref assign S := by
  rw [isCyclicCoalitionStable_iff_distinctPlant]
  simp only [isSetBijectionBlockingSet_iff_isDistinctPlantBlockingSet]

/-- Assignment for the 4-customer, 3-plant counterexample to literal Lemma 2. -/
def exLemma2Assign : Fin 4 → Fin 3 := ![0, 0, 1, 2]
lemma exLemma2Assign_def : exLemma2Assign = ![0, 0, 1, 2] := by rfl
@[simp, grind =]
lemma exLemma2Assign_apply (i : Fin 4) : exLemma2Assign i = ![0, 0, 1, 2] i := by rfl

/-- Preference rank table for the Lemma 2 counterexample (`0: 1<0<2`, `1: 2<0<1`, `2: 0<1<2`,
`3: 0<2<1`). -/
def exLemma2Rank : Fin 4 → Fin 3 → Fin 3 :=
  ![![1, 0, 2], ![1, 2, 0], ![0, 1, 2], ![0, 2, 1]]

lemma exLemma2Rank_def :
    exLemma2Rank = ![![1, 0, 2], ![1, 2, 0], ![0, 1, 2], ![0, 2, 1]] := by rfl

@[simp, grind =]
lemma exLemma2Rank_apply (i : Fin 4) (j : Fin 3) :
    exLemma2Rank i j = (![![1, 0, 2], ![1, 2, 0], ![0, 1, 2], ![0, 2, 1]] :
      Fin 4 → Fin 3 → Fin 3) i j := by rfl

private lemma exLemma2Rank_injective (i : Fin 4) : Function.Injective (exLemma2Rank i) := by
  intro a b h
  fin_cases i <;> fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- Strict customer preferences for the Lemma 2 counterexample. -/
@[instance_reducible]
def exLemma2Pref (i : Fin 4) : LinearOrder (Fin 3) :=
  LinearOrder.lift' (exLemma2Rank i) (exLemma2Rank_injective i)

lemma exLemma2Pref_lt_iff (i : Fin 4) (j₁ j₂ : Fin 3) :
    (exLemma2Pref i).lt j₁ j₂ ↔ exLemma2Rank i j₁ < exLemma2Rank i j₂ := by
  change (exLemma2Rank i j₁ < exLemma2Rank i j₂) ↔ _; rfl

private def exLemma2CyclePerm : Equiv.Perm (Finset.univ : Finset (Fin 4)) where
  toFun := fun x ↦ ⟨![2, 3, 1, 0] x.1, Finset.mem_univ _⟩
  invFun := fun x ↦ ⟨![3, 2, 0, 1] x.1, Finset.mem_univ _⟩
  left_inv := fun ⟨x, _⟩ ↦ by fin_cases x <;> rfl
  right_inv := fun ⟨x, _⟩ ↦ by fin_cases x <;> rfl

/-- **Counterexample to literal Lemma 2:** On `I = Fin 4`, `J = Fin 3`, `Finset.univ` is a
blocking set (`0 → 2 → 1 → 3 → 0`), yet no subset `S'` is a distinct-plant blocking set. -/
theorem lemma2_literal_counterexample :
    IsBlockingSet exLemma2Pref exLemma2Assign Finset.univ ∧
      ∀ S' : Finset (Fin 4), ¬ IsDistinctPlantBlockingSet exLemma2Pref exLemma2Assign S' := by
  refine ⟨?_, ?_⟩
  · rw [isBlockingSet_iff]
    refine ⟨by decide, exLemma2CyclePerm, fun ⟨i, _⟩ ↦ ?_⟩
    rw [exLemma2Pref_lt_iff]
    change exLemma2Rank i (exLemma2Assign (![2, 3, 1, 0] i)) < exLemma2Rank i (exLemma2Assign i)
    fin_cases i <;> decide
  · intro S' hdp
    rw [isDistinctPlantBlockingSet_iff, isBlockingSet_iff] at hdp
    obtain ⟨⟨hcard, γ, hγ⟩, hinj⟩ := hdp
    have h01 : ¬ ((0 : Fin 4) ∈ S' ∧ (1 : Fin 4) ∈ S') := fun ⟨h0, h1⟩ ↦
      absurd (hinj h0 h1 (by decide)) (by decide)
    have hmem : ∀ v ∈ ({2, 3} : Finset (Fin 4)), v ∈ S' := by
      intro v hv; by_contra hvS
      have hsub : S' ⊆ Finset.univ.erase v := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hvS (h ▸ hx), Finset.mem_univ x⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by fin_cases v <;> simp at hv ⊢ <;> omega)
      exact h01 (by fin_cases v <;> simp at hv <;> subst heq <;> decide)
    have h2 : (2 : Fin 4) ∈ S' := hmem 2 (by decide)
    have h3 : (3 : Fin 4) ∈ S' := hmem 3 (by decide)
    have h0_2 : exLemma2Assign (γ ⟨2, h2⟩).1 = 0 :=
      (by decide : ∀ j : Fin 3, exLemma2Rank 2 j < exLemma2Rank 2 1 → j = 0) _
        ((exLemma2Pref_lt_iff _ _ _).mp (hγ ⟨2, h2⟩))
    have h0_3 : exLemma2Assign (γ ⟨3, h3⟩).1 = 0 :=
      (by decide : ∀ j : Fin 3, exLemma2Rank 3 j < exLemma2Rank 3 2 → j = 0) _
        ((exLemma2Pref_lt_iff _ _ _).mp (hγ ⟨3, h3⟩))
    have heq := congrArg Subtype.val
      (γ.injective (Subtype.ext (hinj (γ ⟨2, h2⟩).2 (γ ⟨3, h3⟩).2 (h0_2.trans h0_3.symm))))
    simp at heq

/-- **Counterexample to Case 2 of the literal Lemma 2 proof:** With `γ = (0 ↦ 2 ↦ 1 ↦ 3 ↦ 0)`,
`a = 0`, `b = 1`, `r★ = 2`, `{2, 1}` has cardinality `2 < 3` and violates customer `1`'s
preference. -/
theorem lemma2_proof_case2_counterexample :
    ∃ γ : Equiv.Perm (Finset.univ : Finset (Fin 4)),
      (∀ i : (Finset.univ : Finset (Fin 4)),
        (exLemma2Pref i.1).lt (exLemma2Assign (γ i).1) (exLemma2Assign i.1)) ∧
      (γ ⟨0, Finset.mem_univ 0⟩).1 = 2 ∧ ((γ^[2]) ⟨0, Finset.mem_univ 0⟩).1 = 1 ∧
      (({((γ ⟨0, Finset.mem_univ 0⟩).1),
          ((γ^[2]) ⟨0, Finset.mem_univ 0⟩).1} : Finset (Fin 4)) \ {0}).card < 3 ∧
      ¬ (exLemma2Pref 1).lt (exLemma2Assign (γ ⟨0, Finset.mem_univ 0⟩).1)
          (exLemma2Assign 1) := by
  refine ⟨exLemma2CyclePerm, fun ⟨i, _⟩ ↦ ?_, rfl, rfl, by decide, ?_⟩
  · rw [exLemma2Pref_lt_iff]
    change exLemma2Rank i (exLemma2Assign (![2, 3, 1, 0] i)) < exLemma2Rank i (exLemma2Assign i)
    fin_cases i <;> decide
  · change ¬ (exLemma2Pref 1).lt (exLemma2Assign 2) (exLemma2Assign 1)
    rw [exLemma2Pref_lt_iff]; decide

end Lemma2AndCounterexample

end Papers.arxiv_2507_21944
