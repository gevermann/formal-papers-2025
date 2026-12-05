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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Combinatorial Foundations for the Generalized Monty Hall Problem

This module defines the finite configuration sets and proves the subset-counting and binomial
absorption identities used in the Bayesian analysis of the `(N, m, k, r)` generalized Monty Hall
problem.

## Main declarations

- `Papers.arxiv_2506_00012.prizeConfigs`: the `m`-element prize subsets of `Fin N`.
- `Papers.arxiv_2506_00012.unchosenDoors`: the `N - 1` doors other than the contestant's choice.
- `Papers.arxiv_2506_00012.hostChoices`: the `k`-element subsets of unchosen doors.
- `Papers.arxiv_2506_00012.revealChoices`: the `k`-element unchosen door subsets revealing `r`
  prizes.
- `Papers.arxiv_2506_00012.switchDoors`: the `N - k - 1` unopened doors available for switching.
- `Papers.arxiv_2506_00012.card_revealChoices`: hypergeometric fiber cardinality for `O ∩ P`.
- `Papers.arxiv_2506_00012.card_prizeConfigs_filter_inter` and
  `Papers.arxiv_2506_00012.card_prizeConfigs_filter_inter_mem`: prize-configuration fiber
  counts given a fixed opened door set `O`.
- `Papers.arxiv_2506_00012.choose_absorption_prize` and
  `Papers.arxiv_2506_00012.choose_absorption_nonprize`: binomial coefficient absorption
  identities for Bayes' theorem under a random host.

## Source correspondence

- `main.tex` (`arXiv:2506.00012v1`), Section 3.1 (lines 75–92),
  Section 3.2.2 (lines 148–176), and Section 4.3.1 (lines 284–317).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2506_00012

open Finset

public section

/-- All `m`-element prize configurations among `N` doors. -/
def prizeConfigs (N m : ℕ) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powersetCard m

/-- The `N - 1` doors excluding the contestant's initially chosen door `c`. -/
def unchosenDoors (N : ℕ) (c : Fin N) : Finset (Fin N) :=
  Finset.univ.erase c

/-- All `k`-element subsets of the unchosen doors that the host may open. -/
def hostChoices (N k : ℕ) (c : Fin N) : Finset (Finset (Fin N)) :=
  (unchosenDoors N c).powersetCard k

/-- The `k`-element subsets of unchosen doors that intersect the prize set `P` in `r` doors. -/
def revealChoices (N k r : ℕ) (c : Fin N) (P : Finset (Fin N)) : Finset (Finset (Fin N)) :=
  (hostChoices N k c).filter fun O ↦ (O ∩ P).card = r

/-- The remaining unopened doors after excluding the contestant's choice `c` and the host's
opened doors `O`. -/
def switchDoors (N : ℕ) (c : Fin N) (O : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ \ insert c O

@[simp]
lemma mem_prizeConfigs_iff {N m : ℕ} {P : Finset (Fin N)} :
    P ∈ prizeConfigs N m ↔ P.card = m := by
  simp [prizeConfigs]

@[simp]
lemma mem_unchosenDoors_iff {N : ℕ} {c d : Fin N} :
    d ∈ unchosenDoors N c ↔ d ≠ c := by
  simp [unchosenDoors]

@[simp]
lemma mem_hostChoices_iff {N k : ℕ} {c : Fin N} {O : Finset (Fin N)} :
    O ∈ hostChoices N k c ↔ c ∉ O ∧ O.card = k := by
  simp only [hostChoices, unchosenDoors, mem_powersetCard, subset_iff, mem_erase, mem_univ,
    and_true]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun hc ↦ h1 hc rfl, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun x hx hxc ↦ h1 (hxc ▸ hx), h2⟩⟩

@[simp]
lemma mem_revealChoices_iff {N k r : ℕ} {c : Fin N} {P O : Finset (Fin N)} :
    O ∈ revealChoices N k r c P ↔ O ∈ hostChoices N k c ∧ (O ∩ P).card = r := by
  simp [revealChoices]

@[simp]
lemma mem_switchDoors_iff {N : ℕ} {c d : Fin N} {O : Finset (Fin N)} :
    d ∈ switchDoors N c O ↔ d ≠ c ∧ d ∉ O := by
  simp [switchDoors, not_or]

/-- Total number of `m`-prize configurations among `N` doors is `Nat.choose N m`. -/
theorem card_prizeConfigs (N m : ℕ) : (prizeConfigs N m).card = N.choose m := by
  simp [prizeConfigs]

/-- Number of unchosen doors is `N - 1`. -/
theorem card_unchosenDoors {N : ℕ} (c : Fin N) : (unchosenDoors N c).card = N - 1 := by
  simp [unchosenDoors]

/-- Number of `k`-door subsets the host can open is `Nat.choose (N - 1) k`. -/
theorem card_hostChoices {N k : ℕ} (c : Fin N) :
    (hostChoices N k c).card = (N - 1).choose k := by
  simp [hostChoices, card_unchosenDoors]

/-- Number of remaining unopened doors available to switch to is `N - k - 1`. -/
theorem card_switchDoors {N k : ℕ} {c : Fin N} {O : Finset (Fin N)}
    (hO : O ∈ hostChoices N k c) : (switchDoors N c O).card = N - k - 1 := by
  rcases mem_hostChoices_iff.mp hO with ⟨hcO, hOcard⟩
  have hsub : insert c O ⊆ (Finset.univ : Finset (Fin N)) := subset_univ _
  rw [switchDoors, card_sdiff_of_subset hsub, card_univ, Fintype.card_fin,
    card_insert_of_notMem hcO, hOcard]
  omega

/-- Number of prize configurations where the contestant's chosen door `c` has a prize. -/
theorem card_prizeConfigs_mem {N m : ℕ} (hm : 1 ≤ m) (c : Fin N) :
    ((prizeConfigs N m).filter (fun P ↦ c ∈ P)).card = (N - 1).choose (m - 1) := by
  have hbij : ((prizeConfigs N m).filter (fun P ↦ c ∈ P)).card =
      ((unchosenDoors N c).powersetCard (m - 1)).card := by
    refine Finset.card_bij (fun P _ ↦ P.erase c) ?_ ?_ ?_
    · intro P hP
      simp only [mem_filter, mem_prizeConfigs_iff] at hP
      simp only [unchosenDoors, mem_powersetCard, erase_subset_erase, subset_univ, true_and]
      rw [card_erase_of_mem hP.2, hP.1]
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [mem_filter] at hP₁ hP₂
      rw [← insert_erase hP₁.2, ← insert_erase hP₂.2, heq]
    · intro Q hQ
      simp only [unchosenDoors, mem_powersetCard, subset_iff, mem_erase, mem_univ,
        and_true] at hQ
      have hcQ : c ∉ Q := fun hc ↦ hQ.1 hc rfl
      refine ⟨insert c Q, ?_, erase_insert hcQ⟩
      simp only [mem_filter, mem_prizeConfigs_iff, mem_insert, true_or, and_true]
      rw [card_insert_of_notMem hcQ, hQ.2]
      omega
  rw [hbij, card_powersetCard, card_unchosenDoors]

/-- Number of prize configurations where the contestant's chosen door `c` does not have a prize. -/
theorem card_prizeConfigs_notMem {N m : ℕ} (c : Fin N) :
    ((prizeConfigs N m).filter (fun P ↦ c ∉ P)).card = (N - 1).choose m := by
  have heq : (prizeConfigs N m).filter (fun P ↦ c ∉ P) =
      (unchosenDoors N c).powersetCard m := by
    ext P
    simp only [mem_filter, mem_prizeConfigs_iff, unchosenDoors, mem_powersetCard, subset_iff,
      mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hcard, hc⟩
      exact ⟨fun x hx hxc ↦ hc (hxc ▸ hx), hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨hcard, fun hc ↦ hsub hc rfl⟩
  rw [heq, card_powersetCard, card_unchosenDoors]

/-- Number of prizes among the `N - k - 1` remaining unopened doors after opening `O`. -/
theorem card_switchDoors_inter_prize {N m k r : ℕ} {c : Fin N} {P O : Finset (Fin N)}
    (hP : P ∈ prizeConfigs N m) (hO : O ∈ revealChoices N k r c P) :
    (switchDoors N c O ∩ P).card = if c ∈ P then m - 1 - r else m - r := by
  rcases mem_revealChoices_iff.mp hO with ⟨hOhost, hOP⟩
  rcases mem_hostChoices_iff.mp hOhost with ⟨hcO, _⟩
  have hPcard : P.card = m := mem_prizeConfigs_iff.mp hP
  have hsub : insert c O ∩ P ⊆ P := inter_subset_right
  have heq : switchDoors N c O ∩ P = P \ (insert c O ∩ P) := by
    ext x
    simp [switchDoors]
    tauto
  rw [heq, card_sdiff_of_subset hsub, hPcard]
  have hinter : insert c O ∩ P = if c ∈ P then insert c (O ∩ P) else O ∩ P := by
    ext x
    split_ifs with hcP <;> simp [hcP]
  rw [hinter]
  split_ifs with hcP
  · have hcOP : c ∉ O ∩ P := fun h ↦ hcO (mem_of_mem_inter_left h)
    rw [card_insert_of_notMem hcOP, hOP]
    omega
  · rw [hOP]

/-- General finite-set intersection fiber count: the number of `t`-element subsets `X ⊆ U`
satisfying `(X ∩ S).card = s` equals `(S ∩ U).card.choose s * (U \ S).card.choose (t - s)`
whenever `s ≤ t`. -/
theorem card_powersetCard_filter_inter_card {α : Type*} [DecidableEq α]
    (U S : Finset α) {t s : ℕ} (hst : s ≤ t) :
    ((U.powersetCard t).filter fun X ↦ (X ∩ S).card = s).card =
      (S ∩ U).card.choose s * (U \ S).card.choose (t - s) := by
  let A := S ∩ U
  let B := U \ S
  have hdisjAB : Disjoint A B := disjoint_left.mpr fun x hxA hxB ↦
    (mem_sdiff.mp hxB).2 (mem_inter.mp hxA).1
  have hunionAB : A ∪ B = U := by
    ext x
    simp only [A, B, mem_union, mem_inter, mem_sdiff]
    tauto
  have hbij : ((U.powersetCard t).filter fun X ↦ (X ∩ S).card = s).card =
      ((A.powersetCard s) ×ˢ (B.powersetCard (t - s))).card := by
    refine Finset.card_bij (fun X _ ↦ (X ∩ A, X ∩ B)) ?_ ?_ ?_
    · intro X hX
      simp only [mem_filter, mem_powersetCard] at hX
      rcases hX with ⟨⟨hXU, hXcard⟩, hXS⟩
      have hXA : X ∩ A = X ∩ S := by
        ext x
        simp only [A, mem_inter]
        exact ⟨fun ⟨hxX, hxS, _⟩ ↦ ⟨hxX, hxS⟩, fun ⟨hxX, hxS⟩ ↦ ⟨hxX, hxS, hXU hxX⟩⟩
      have hdisjX : Disjoint (X ∩ A) (X ∩ B) := hdisjAB.mono inter_subset_right inter_subset_right
      have hunionX : (X ∩ A) ∪ (X ∩ B) = X := by
        rw [← inter_union_distrib_left, hunionAB, inter_eq_left.mpr hXU]
      have hsum : (X ∩ A).card + (X ∩ B).card = X.card := by
        rw [← card_union_of_disjoint hdisjX, hunionX]
      rw [hXA, hXS] at hsum
      simp only [mem_product, mem_powersetCard, inter_subset_right, true_and]
      exact ⟨(congrArg Finset.card hXA).trans hXS, by omega⟩
    · intro X₁ hX₁ X₂ hX₂ heq
      simp only [mem_filter, mem_powersetCard] at hX₁ hX₂
      have h1 : (X₁ ∩ A) ∪ (X₁ ∩ B) = X₁ := by
        rw [← inter_union_distrib_left, hunionAB, inter_eq_left.mpr hX₁.1.1]
      have h2 : (X₂ ∩ A) ∪ (X₂ ∩ B) = X₂ := by
        rw [← inter_union_distrib_left, hunionAB, inter_eq_left.mpr hX₂.1.1]
      rw [Prod.mk.injEq] at heq
      rw [← h1, ← h2, heq.1, heq.2]
    · intro ⟨X₁, X₂⟩ hpair
      simp only [mem_product, mem_powersetCard] at hpair
      rcases hpair with ⟨⟨hX₁A, hX₁card⟩, ⟨hX₂B, hX₂card⟩⟩
      have hdisj12 : Disjoint X₁ X₂ := hdisjAB.mono hX₁A hX₂B
      refine ⟨X₁ ∪ X₂, ?_, ?_⟩
      · simp only [mem_filter, mem_powersetCard]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [← hunionAB]
          exact union_subset_union hX₁A hX₂B
        · rw [card_union_of_disjoint hdisj12, hX₁card, hX₂card]
          omega
        · have hinterS : (X₁ ∪ X₂) ∩ S = X₁ := by
            ext x
            simp only [mem_inter, mem_union]
            constructor
            · rintro ⟨hx1 | hx2, hxS⟩
              · exact hx1
              · exact False.elim ((mem_sdiff.mp (hX₂B hx2)).2 hxS)
            · intro hx1
              exact ⟨Or.inl hx1, (mem_inter.mp (hX₁A hx1)).1⟩
          rw [hinterS, hX₁card]
      · ext x <;> simp only [mem_inter, mem_union]
        · constructor
          · rintro ⟨hx1 | hx2, _⟩
            · exact hx1
            · exact False.elim (disjoint_left.mp hdisjAB (by assumption) (hX₂B hx2))
          · intro hx1
            exact ⟨Or.inl hx1, hX₁A hx1⟩
        · constructor
          · rintro ⟨hx1 | hx2, _⟩
            · exact False.elim (disjoint_left.mp hdisjAB (hX₁A hx1) (by assumption))
            · exact hx2
          · intro hx2
            exact ⟨Or.inr hx2, hX₂B hx2⟩
  rw [hbij, card_product, card_powersetCard, card_powersetCard]

/-- General fiber count: the number of `k`-subsets of `unchosenDoors N c` intersecting `P` in `r`
elements equals `Nat.choose (P ∩ unchosenDoors N c).card r *
Nat.choose (unchosenDoors N c \ P).card (k - r)` whenever `r ≤ k`. -/
theorem card_revealChoices_general {N k r : ℕ} (hrk : r ≤ k) (c : Fin N) (P : Finset (Fin N)) :
    (revealChoices N k r c P).card =
      (P ∩ unchosenDoors N c).card.choose r * (unchosenDoors N c \ P).card.choose (k - r) := by
  exact card_powersetCard_filter_inter_card (unchosenDoors N c) P hrk

/-- Hypergeometric fiber count for `O ∩ P` depending on whether `c ∈ P` (`S₁`) or `c ∉ P`
(`S₀`). -/
theorem card_revealChoices {N m k r : ℕ} (hrk : r ≤ k) (c : Fin N) {P : Finset (Fin N)}
    (hP : P ∈ prizeConfigs N m) :
    (revealChoices N k r c P).card =
      if c ∈ P then (m - 1).choose r * (N - m).choose (k - r)
      else m.choose r * (N - m - 1).choose (k - r) := by
  have hPcard : P.card = m := mem_prizeConfigs_iff.mp hP
  rw [card_revealChoices_general hrk c P]
  split_ifs with hcP
  · have hA : P ∩ unchosenDoors N c = P.erase c := by
      ext x
      simp [unchosenDoors, and_comm]
    have hB : unchosenDoors N c \ P = Finset.univ \ P := by
      ext x
      simp only [unchosenDoors, mem_sdiff, mem_erase, mem_univ, and_true]
      exact ⟨fun ⟨_, hxP⟩ ↦ ⟨trivial, hxP⟩, fun ⟨_, hxP⟩ ↦ ⟨fun hxc ↦ hxP (hxc ▸ hcP), hxP⟩⟩
    rw [hA, hB, card_erase_of_mem hcP, card_sdiff_of_subset (subset_univ P), card_univ,
      Fintype.card_fin, hPcard]
  · have hA : P ∩ unchosenDoors N c = P := by
      ext x
      simp only [unchosenDoors, mem_inter, mem_erase, mem_univ, and_true]
      exact ⟨fun ⟨hxP, _⟩ ↦ hxP, fun hxP ↦ ⟨hxP, fun hxc ↦ hcP (hxc ▸ hxP)⟩⟩
    have hB : unchosenDoors N c \ P = (Finset.univ \ P).erase c := by
      ext x
      simp only [unchosenDoors, mem_sdiff, mem_erase, mem_univ, and_true]
      tauto
    have hc_notP : c ∈ (Finset.univ : Finset (Fin N)) \ P := by simp [hcP]
    rw [hA, hB, card_erase_of_mem hc_notP, card_sdiff_of_subset (subset_univ P), card_univ,
      Fintype.card_fin, hPcard]

/-- Given a fixed `k`-door subset `O`, the number of `m`-prize configurations `P` with
`(O ∩ P).card = r` equals `k.choose r * (N - k).choose (m - r)` whenever `r ≤ m`. -/
theorem card_prizeConfigs_filter_inter {N m k r : ℕ} (hrm : r ≤ m) {O : Finset (Fin N)}
    (hO : O.card = k) :
    ((prizeConfigs N m).filter fun P ↦ (O ∩ P).card = r).card =
      k.choose r * (N - k).choose (m - r) := by
  have heq : (prizeConfigs N m).filter (fun P ↦ (O ∩ P).card = r) =
      ((Finset.univ : Finset (Fin N)).powersetCard m).filter fun P ↦ (P ∩ O).card = r := by
    ext P
    simp [inter_comm]
  rw [heq, card_powersetCard_filter_inter_card Finset.univ O hrm, inter_univ, hO,
    sdiff_eq_inter_compl, univ_inter, card_compl, Fintype.card_fin, hO]

/-- Given a fixed `k`-door subset `O` and an unopened door `d ∉ O`, the number of `m`-prize
configurations `P` with `(O ∩ P).card = r` and `d ∈ P` equals
`k.choose r * (N - k - 1).choose (m - 1 - r)` whenever `r + 1 ≤ m`. -/
theorem card_prizeConfigs_filter_inter_mem {N m k r : ℕ} (hrm : r + 1 ≤ m)
    {O : Finset (Fin N)} (hO : O.card = k) {d : Fin N} (hdO : d ∉ O) :
    ((prizeConfigs N m).filter fun P ↦ (O ∩ P).card = r ∧ d ∈ P).card =
      k.choose r * (N - k - 1).choose (m - 1 - r) := by
  have hbij : ((prizeConfigs N m).filter fun P ↦ (O ∩ P).card = r ∧ d ∈ P).card =
      (((Finset.univ.erase d : Finset (Fin N)).powersetCard (m - 1)).filter
        fun Q ↦ (Q ∩ O).card = r).card := by
    refine Finset.card_bij (fun P _ ↦ P.erase d) ?_ ?_ ?_
    · intro P hP
      simp only [mem_filter, mem_prizeConfigs_iff] at hP
      have hcard : (P.erase d).card = m - 1 := by rw [card_erase_of_mem hP.2.2, hP.1]
      have hinter : P.erase d ∩ O = O ∩ P := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun ⟨⟨_, hxP⟩, hxO⟩ ↦ ⟨hxO, hxP⟩,
          fun ⟨hxO, hxP⟩ ↦ ⟨⟨fun hxd ↦ hdO (hxd ▸ hxO), hxP⟩, hxO⟩⟩
      simp only [mem_filter, mem_powersetCard, subset_iff, mem_erase, mem_univ, and_true]
      refine ⟨⟨fun _ hx hxd ↦ hx.1 hxd, hcard⟩, ?_⟩
      rw [hinter, hP.2.1]
    · intro P₁ hP₁ P₂ hP₂ heq
      simp only [mem_filter] at hP₁ hP₂
      rw [← insert_erase hP₁.2.2, ← insert_erase hP₂.2.2, heq]
    · intro Q hQ
      simp only [mem_filter, mem_powersetCard, subset_iff, mem_erase, mem_univ,
        and_true] at hQ
      have hdQ : d ∉ Q := fun hd ↦ hQ.1.1 hd rfl
      refine ⟨insert d Q, ?_, erase_insert hdQ⟩
      have hinter : O ∩ insert d Q = Q ∩ O := by
        ext x
        simp only [mem_inter, mem_insert]
        exact ⟨fun ⟨hxO, hx⟩ ↦ hx.elim (fun hxd ↦ (hdO (hxd ▸ hxO)).elim) fun hxQ ↦ ⟨hxQ, hxO⟩,
          fun ⟨hxQ, hxO⟩ ↦ ⟨hxO, Or.inr hxQ⟩⟩
      simp only [mem_filter, mem_prizeConfigs_iff, mem_insert, true_or, and_true]
      refine ⟨?_, ?_⟩
      · rw [card_insert_of_notMem hdQ, hQ.1.2]
        omega
      · rw [hinter, hQ.2]
  have hOsub : O ⊆ Finset.univ.erase d :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hdO (h ▸ hx), mem_univ x⟩
  have hd_notO : d ∈ (Finset.univ : Finset (Fin N)) \ O := mem_sdiff.mpr ⟨mem_univ d, hdO⟩
  have hsdiff : (Finset.univ.erase d : Finset (Fin N)) \ O =
      ((Finset.univ : Finset (Fin N)) \ O).erase d := by
    ext x
    simp only [mem_sdiff, mem_erase, mem_univ, true_and]
    tauto
  rw [hbij, card_powersetCard_filter_inter_card (Finset.univ.erase d) O (by omega),
    inter_eq_left.mpr hOsub, hO, hsdiff, card_erase_of_mem hd_notO,
    card_sdiff_of_subset (subset_univ O), card_univ, Fintype.card_fin, hO]

/-- Whenever `r ≤ k`, `r + 1 ≤ m`, and `k - r + 1 ≤ N - m`, the host can open `k` unchosen doors
revealing `r` prizes for every `m`-prize configuration `P`, regardless of whether `c ∈ P`. -/
theorem revealChoices_nonempty {N m k r : ℕ} (hrk : r ≤ k) (hrm : r + 1 ≤ m)
    (hkNm : k - r + 1 ≤ N - m) (c : Fin N) {P : Finset (Fin N)} (hP : P ∈ prizeConfigs N m) :
    (revealChoices N k r c P).Nonempty := by
  rw [← card_pos, card_revealChoices hrk c hP]
  split_ifs
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  · exact Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))

/-- Binomial absorption identity for the prize branch `S₁`:
`Nat.choose m r * (m - r) = m * Nat.choose (m - 1) r`. -/
theorem choose_absorption_prize {m r : ℕ} (hrm : r ≤ m) :
    m.choose r * (m - r) = m * (m - 1).choose r := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    have h := (Nat.choose_mul_succ_eq m' r).symm
    rw [Nat.mul_comm (m'.choose r)] at h
    simpa using h

/-- Binomial absorption identity for the non-prize branch `S₀`:
`Nat.choose (N - m - 1) (k - r) * (N - m) = (N - m - (k - r)) * Nat.choose (N - m) (k - r)`. -/
theorem choose_absorption_nonprize {N m k r : ℕ} (hkNm : k - r ≤ N - m) :
    (N - m - 1).choose (k - r) * (N - m) = (N - m - (k - r)) * (N - m).choose (k - r) := by
  rw [Nat.mul_comm, Nat.mul_comm (N - m - (k - r))]
  exact (choose_absorption_prize hkNm).symm

end

end Papers.arxiv_2506_00012
