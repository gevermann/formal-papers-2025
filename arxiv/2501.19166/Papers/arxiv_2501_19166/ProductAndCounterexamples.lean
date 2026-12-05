module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Rystsov, "Cerny type automata and rank
   conjecture", arXiv:2501.19166, https://arxiv.org/abs/2501.19166. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19166.RankThreshold

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Product Automaton Construction, Disproofs of Eq. (29) and Eq. (38), and Non-Vacuity Witnesses

This module formalizes the remaining constructions of Section 4 of Igor Rystsov, *"Černý type
automata and rank conjecture"* (`arXiv:2501.19166`, `paper.md`),
together with machine-checked disproofs of the two false intermediate/claimed equations in
Section 4 and joint non-vacuity witnesses on concrete finite state spaces:

1. **Disproof of Eq. (29)** (`disproof_eq29`, `paper.md:414`): On `Fin 6` (`q = 3, r = 2`,
   `G = ⟨+1⟩`, `f(0) = 2`, `X = {f, +1}`), every `w ∈ M` collapsing the base class `S₁ = {0, 2, 4}`
   to a singleton satisfies `6 ≤ genLength X w`, contradicting `l_X(w) ≤ (q - 1)^2 = 4`.
2. **Product automaton `productAutomaton q r`** (`paper.md:456–510`): Defined on `Fin q × Fin r`
   (`2 ≤ q, 1 ≤ r`) with generators `{productF q r, productY q r, productZ q r}`. We prove it is
   Černý type of rank `r` and satisfies **Eq. (35)** (`productAutomaton_resetThreshold_le`):
   `rt(A) ≤ r * (q - 1)^2 + (r - 1) = (q * r - r)^2 / r + (r - 1)`.
3. **Disproof of Eq. (38)** (`disproof_eq38`, `disproof_eq38_family`, `paper.md:509`): For every
   `q ≥ 3` and `r = 2`, `productAutomaton q 2` admits a rank-`2` word of length `q^2 - 1`, so
   `rt(productAutomaton q 2) ≤ q^2 - 1 < 2 * (q - 1)^2 + 1`. In particular, for `q = 3, r = 2`
   (`n = 6`), `rt(A) ≤ 8 < 9`.
4. **Joint non-vacuity witnesses**: Explicit non-degenerate witnesses on `Fin 3`, `Fin 4`, and
   `Fin 6`.

## Main definitions

- `productF`, `productY`, `productZ`, `productGroup`, `productAutomaton`: the product Černý type
  automaton on `Fin q × Fin r` (`paper.md:456–466`).

## Main results

- `disproof_eq29`: refutation of Eq. (29) (`paper.md:414`) on `Fin 6`.
- `productAutomaton_isCernyType`, `productAutomaton_rank_eq`, `productAutomaton_resetThreshold_le`
  (Eq. (35), `paper.md:484`).
- `disproof_eq38_family` and `disproof_eq38`: refutation of Eq. (38) (`paper.md:509`) for all
  `q ≥ 3, r = 2` and specifically on `Fin 3 × Fin 2`.
- `nonvacuity_witness_sync_fin3`, `nonvacuity_witness_rank2_fin4`,
  `nonvacuity_witness_rank2_fin6`.
-/

public section

namespace Papers.arxiv_2501_19166

section DisproofOfEq29

/-- Forward distance score on subsets of `Fin 6` under `{cyclicMerge 6 2, cyclicShift 6}`:
tracks the exact minimum number of steps to collapse a subset of `Fin 6` to a singleton. -/
private noncomputable def eq29Score (U : Set (Fin 6)) : ℕ :=
  if U = {0, 2, 4} then 6
  else if U = {1, 3, 5} then 7
  else if U = {2, 4} then 5
  else if U = {3, 5} then 4
  else if U = {4, 0} then 3
  else if U = {5, 1} then 2
  else if U = {0, 2} then 1
  else if U = {1, 3} then 6
  else 0

private lemma eq29_f_image (U : Set (Fin 6)) (hU : U ∈
    ({({0, 2, 4} : Set (Fin 6)), {1, 3, 5}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 2}, {1, 3}} :
      Set (Set (Fin 6)))) :
    eq29Score U ≤ eq29Score (cyclicMerge 6 2 (by omega) (by omega) '' U) + 1 ∧
      (cyclicMerge 6 2 (by omega) (by omega) '' U ∈
        ({({0, 2, 4} : Set (Fin 6)), {1, 3, 5}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 2}, {1, 3}} :
          Set (Set (Fin 6))) ∨ (cyclicMerge 6 2 (by omega) (by omega) '' U).ncard = 1) := by
  set f := cyclicMerge 6 2 (by omega) (by omega)
  have hf0 : f 0 = 2 := by dsimp [f]; rw [cyclicMerge_apply]; rfl
  have hf1 : f 1 = 1 := by dsimp [f]; rw [cyclicMerge_apply]; decide
  have hf2 : f 2 = 2 := by dsimp [f]; rw [cyclicMerge_apply]; decide
  have hf3 : f 3 = 3 := by dsimp [f]; rw [cyclicMerge_apply]; decide
  have hf4 : f 4 = 4 := by dsimp [f]; rw [cyclicMerge_apply]; decide
  have hf5 : f 5 = 5 := by dsimp [f]; rw [cyclicMerge_apply]; decide
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have him : f '' ({0, 2, 4} : Set (Fin 6)) = {2, 4} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl | rfl, rfl⟩ <;> [exact Or.inl hf0; exact Or.inl hf2; exact Or.inr hf4]
      · rintro (rfl | rfl)
        · exact ⟨2, Or.inr (Or.inl rfl), hf2⟩
        · exact ⟨4, Or.inr (Or.inr rfl), hf4⟩
    rw [him]
    refine ⟨?_, Or.inl (by simp)⟩
    have h1 : eq29Score ({0, 2, 4} : Set (Fin 6)) = 6 := by simp [eq29Score]
    have h2 : eq29Score ({2, 4} : Set (Fin 6)) = 5 := by
      unfold eq29Score
      have c1 : ({2, 4} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
        have : (0 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl
        simp at this
      have c2 : ({2, 4} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
        have : (1 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl
        simp at this
      simp [c1, c2]
    omega
  · have him : f '' ({1, 3, 5} : Set (Fin 6)) = {1, 3, 5} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl | rfl, rfl⟩ <;>
          [exact Or.inl hf1; exact Or.inr (Or.inl hf3); exact Or.inr (Or.inr hf5)]
      · rintro (rfl | rfl | rfl)
        · exact ⟨1, Or.inl rfl, hf1⟩
        · exact ⟨3, Or.inr (Or.inl rfl), hf3⟩
        · exact ⟨5, Or.inr (Or.inr rfl), hf5⟩
    rw [him]; exact ⟨by omega, Or.inl (by simp)⟩
  · have him : f '' ({2, 4} : Set (Fin 6)) = {2, 4} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hf2; exact Or.inr hf4]
      · rintro (rfl | rfl) <;> [exact ⟨2, Or.inl rfl, hf2⟩; exact ⟨4, Or.inr rfl, hf4⟩]
    rw [him]; exact ⟨by omega, Or.inl (by simp)⟩
  · have him : f '' ({3, 5} : Set (Fin 6)) = {3, 5} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hf3; exact Or.inr hf5]
      · rintro (rfl | rfl) <;> [exact ⟨3, Or.inl rfl, hf3⟩; exact ⟨5, Or.inr rfl, hf5⟩]
    rw [him]; exact ⟨by omega, Or.inl (by simp)⟩
  · have him : f '' ({4, 0} : Set (Fin 6)) = {2, 4} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inr hf4; exact Or.inl hf0]
      · rintro (rfl | rfl) <;> [exact ⟨0, Or.inr rfl, hf0⟩; exact ⟨4, Or.inl rfl, hf4⟩]
    rw [him]
    refine ⟨?_, Or.inl (by simp)⟩
    have h1 : eq29Score ({4, 0} : Set (Fin 6)) = 3 := by
      unfold eq29Score
      have c1 : ({4, 0} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
        have : (2 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inr (Or.inl rfl); simp at this
      have c2 : ({4, 0} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
        have : (1 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c3 : ({4, 0} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
        have : (2 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c4 : ({4, 0} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
        have : (3 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      simp [c1, c2, c3, c4]
    have h2 : eq29Score ({2, 4} : Set (Fin 6)) = 5 := by
      unfold eq29Score
      have c1 : ({2, 4} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
        have : (0 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c2 : ({2, 4} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
        have : (1 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      simp [c1, c2]
    omega
  · have him : f '' ({5, 1} : Set (Fin 6)) = {5, 1} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hf5; exact Or.inr hf1]
      · rintro (rfl | rfl) <;> [exact ⟨5, Or.inl rfl, hf5⟩; exact ⟨1, Or.inr rfl, hf1⟩]
    rw [him]; exact ⟨by omega, Or.inl (by simp)⟩
  · have him : f '' ({0, 2} : Set (Fin 6)) = {2} := by
      ext x; simp only [Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact hf0; exact hf2]
      · rintro rfl; exact ⟨2, Or.inr rfl, hf2⟩
    rw [him]
    refine ⟨?_, Or.inr (Set.ncard_singleton 2)⟩
    have h1 : eq29Score ({0, 2} : Set (Fin 6)) = 1 := by
      unfold eq29Score
      have c1 : ({0, 2} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
        have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inr (Or.inr rfl); simp at this
      have c2 : ({0, 2} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
        have : (1 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c3 : ({0, 2} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
        have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inr rfl; simp at this
      have c4 : ({0, 2} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
        have : (3 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c5 : ({0, 2} : Set (Fin 6)) ≠ {4, 0} := fun h ↦ by
        have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      have c6 : ({0, 2} : Set (Fin 6)) ≠ {5, 1} := fun h ↦ by
        have : (5 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
      simp [c1, c2, c3, c4, c5, c6]
    omega
  · have him : f '' ({1, 3} : Set (Fin 6)) = {1, 3} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hf1; exact Or.inr hf3]
      · rintro (rfl | rfl) <;> [exact ⟨1, Or.inl rfl, hf1⟩; exact ⟨3, Or.inr rfl, hf3⟩]
    rw [him]; exact ⟨by omega, Or.inl (by simp)⟩

private lemma eq29_g_image (U : Set (Fin 6)) (hU : U ∈
    ({({0, 2, 4} : Set (Fin 6)), {1, 3, 5}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 2}, {1, 3}} :
      Set (Set (Fin 6)))) :
    eq29Score U ≤ eq29Score (permToEndHom (cyclicShift 6 (by omega)) '' U) + 1 ∧
      permToEndHom (cyclicShift 6 (by omega)) '' U ∈
        ({({0, 2, 4} : Set (Fin 6)), {1, 3, 5}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 2}, {1, 3}} :
          Set (Set (Fin 6))) := by
  set g := permToEndHom (cyclicShift 6 (by omega))
  have hg0 : g 0 = 1 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hg1 : g 1 = 2 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hg2 : g 2 = 3 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hg3 : g 3 = 4 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hg4 : g 4 = 5 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hg5 : g 5 = 0 := by dsimp [g]; rw [permToEndHom_apply, cyclicShift_apply]; rfl
  have hs0 : eq29Score ({0, 2, 4} : Set (Fin 6)) = 6 := by simp [eq29Score]
  have hs1 : eq29Score ({1, 3, 5} : Set (Fin 6)) = 7 := by
    unfold eq29Score
    have c1 : ({1, 3, 5} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({1, 3, 5} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1]
  have hs2 : eq29Score ({2, 4} : Set (Fin 6)) = 5 := by
    unfold eq29Score
    have c1 : ({2, 4} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c2 : ({2, 4} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (1 : Fin 6) ∈ ({2, 4} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2]
  have hs3 : eq29Score ({3, 5} : Set (Fin 6)) = 4 := by
    unfold eq29Score
    have c1 : ({3, 5} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({3, 5} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c2 : ({3, 5} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (1 : Fin 6) ∈ ({3, 5} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c3 : ({3, 5} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
      have : (2 : Fin 6) ∈ ({3, 5} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2, c3]
  have hs4 : eq29Score ({4, 0} : Set (Fin 6)) = 3 := by
    unfold eq29Score
    have c1 : ({4, 0} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (2 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inr (Or.inl rfl); simp at this
    have c2 : ({4, 0} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (1 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c3 : ({4, 0} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
      have : (2 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c4 : ({4, 0} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
      have : (3 : Fin 6) ∈ ({4, 0} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2, c3, c4]
  have hs5 : eq29Score ({5, 1} : Set (Fin 6)) = 2 := by
    unfold eq29Score
    have c1 : ({5, 1} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({5, 1} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c2 : ({5, 1} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (3 : Fin 6) ∈ ({5, 1} : Set (Fin 6)) := h ▸ Or.inr (Or.inl rfl); simp at this
    have c3 : ({5, 1} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
      have : (2 : Fin 6) ∈ ({5, 1} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c4 : ({5, 1} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
      have : (3 : Fin 6) ∈ ({5, 1} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c5 : ({5, 1} : Set (Fin 6)) ≠ {4, 0} := fun h ↦ by
      have : (4 : Fin 6) ∈ ({5, 1} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2, c3, c4, c5]
  have hs6 : eq29Score ({0, 2} : Set (Fin 6)) = 1 := by
    unfold eq29Score
    have c1 : ({0, 2} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inr (Or.inr rfl); simp at this
    have c2 : ({0, 2} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (1 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c3 : ({0, 2} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
      have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inr rfl; simp at this
    have c4 : ({0, 2} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
      have : (3 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c5 : ({0, 2} : Set (Fin 6)) ≠ {4, 0} := fun h ↦ by
      have : (4 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c6 : ({0, 2} : Set (Fin 6)) ≠ {5, 1} := fun h ↦ by
      have : (5 : Fin 6) ∈ ({0, 2} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2, c3, c4, c5, c6]
  have hs7 : eq29Score ({1, 3} : Set (Fin 6)) = 6 := by
    unfold eq29Score
    have c1 : ({1, 3} : Set (Fin 6)) ≠ {0, 2, 4} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c2 : ({1, 3} : Set (Fin 6)) ≠ {1, 3, 5} := fun h ↦ by
      have : (5 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inr (Or.inr rfl); simp at this
    have c3 : ({1, 3} : Set (Fin 6)) ≠ {2, 4} := fun h ↦ by
      have : (2 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c4 : ({1, 3} : Set (Fin 6)) ≠ {3, 5} := fun h ↦ by
      have : (5 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inr rfl; simp at this
    have c5 : ({1, 3} : Set (Fin 6)) ≠ {4, 0} := fun h ↦ by
      have : (4 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c6 : ({1, 3} : Set (Fin 6)) ≠ {5, 1} := fun h ↦ by
      have : (5 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    have c7 : ({1, 3} : Set (Fin 6)) ≠ {0, 2} := fun h ↦ by
      have : (0 : Fin 6) ∈ ({1, 3} : Set (Fin 6)) := h ▸ Or.inl rfl; simp at this
    simp [c1, c2, c3, c4, c5, c6, c7]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
  rcases hU with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have him : g '' ({0, 2, 4} : Set (Fin 6)) = {1, 3, 5} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl | rfl, rfl⟩ <;>
          [exact Or.inl hg0; exact Or.inr (Or.inl hg2); exact Or.inr (Or.inr hg4)]
      · rintro (rfl | rfl | rfl) <;>
          [exact ⟨0, Or.inl rfl, hg0⟩; exact ⟨2, Or.inr (Or.inl rfl), hg2⟩;
            exact ⟨4, Or.inr (Or.inr rfl), hg4⟩]
    rw [him, hs0, hs1]; exact ⟨by omega, by simp⟩
  · have him : g '' ({1, 3, 5} : Set (Fin 6)) = {0, 2, 4} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl | rfl, rfl⟩ <;>
          [exact Or.inr (Or.inl hg1); exact Or.inr (Or.inr hg3); exact Or.inl hg5]
      · rintro (rfl | rfl | rfl) <;>
          [exact ⟨5, Or.inr (Or.inr rfl), hg5⟩; exact ⟨1, Or.inl rfl, hg1⟩;
            exact ⟨3, Or.inr (Or.inl rfl), hg3⟩]
    rw [him, hs1, hs0]; exact ⟨by omega, by simp⟩
  · have him : g '' ({2, 4} : Set (Fin 6)) = {3, 5} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg2; exact Or.inr hg4]
      · rintro (rfl | rfl) <;> [exact ⟨2, Or.inl rfl, hg2⟩; exact ⟨4, Or.inr rfl, hg4⟩]
    rw [him, hs2, hs3]; exact ⟨by omega, by simp⟩
  · have him : g '' ({3, 5} : Set (Fin 6)) = {4, 0} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg3; exact Or.inr hg5]
      · rintro (rfl | rfl) <;> [exact ⟨3, Or.inl rfl, hg3⟩; exact ⟨5, Or.inr rfl, hg5⟩]
    rw [him, hs3, hs4]; exact ⟨by omega, by simp⟩
  · have him : g '' ({4, 0} : Set (Fin 6)) = {5, 1} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg4; exact Or.inr hg0]
      · rintro (rfl | rfl) <;> [exact ⟨4, Or.inl rfl, hg4⟩; exact ⟨0, Or.inr rfl, hg0⟩]
    rw [him, hs4, hs5]; exact ⟨by omega, by simp⟩
  · have him : g '' ({5, 1} : Set (Fin 6)) = {0, 2} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg5; exact Or.inr hg1]
      · rintro (rfl | rfl) <;> [exact ⟨5, Or.inl rfl, hg5⟩; exact ⟨1, Or.inr rfl, hg1⟩]
    rw [him, hs5, hs6]; exact ⟨by omega, by simp⟩
  · have him : g '' ({0, 2} : Set (Fin 6)) = {1, 3} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg0; exact Or.inr hg2]
      · rintro (rfl | rfl) <;> [exact ⟨0, Or.inl rfl, hg0⟩; exact ⟨2, Or.inr rfl, hg2⟩]
    rw [him, hs6, hs7]; exact ⟨by omega, by simp⟩
  · have him : g '' ({1, 3} : Set (Fin 6)) = {2, 4} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, rfl | rfl, rfl⟩ <;> [exact Or.inl hg1; exact Or.inr hg3]
      · rintro (rfl | rfl) <;> [exact ⟨1, Or.inl rfl, hg1⟩; exact ⟨3, Or.inr rfl, hg3⟩]
    rw [him, hs7, hs2]; exact ⟨by omega, by simp⟩

/-- **Disproof of Eq. (29)** (`paper.md:414`, inside the proof of Theorem 4.11):
On `Fin 6` with `f = cyclicMerge 6 2`, `G = ⟨cyclicShift 6⟩`, `X = {f, cyclicShift 6}` (a Černý
type monoid with `n = 6`, `r = |G : ⟨y⟩| = 2`, `q = |⟨y⟩| = 3`), every `w ∈ M` collapsing the
base class `S₁ = cernyBaseClass hf hG = {0, 2, 4}` to a singleton satisfies `6 ≤ genLength X w`.
Consequently, there is NO `w ∈ M` (and in particular no `w ∈ ⟨{f, y}⟩`) satisfying Eq. (29),
`|(S₁) w| = 1 ∧ l_X(w) ≤ (q - 1)^2 = 4`. -/
theorem disproof_eq29 :
    let f : Function.End (Fin 6) := cyclicMerge 6 2 (by omega) (by omega)
    let G : Subgroup (Equiv.Perm (Fin 6)) := Subgroup.zpowers (cyclicShift 6 (by omega))
    let X : Set (Function.End (Fin 6)) := {f, permToEndHom (cyclicShift 6 (by omega))}
    let hf : IsSimpleIdempotent f := cyclicMerge_isSimpleIdempotent 6 2 (by omega) (by omega)
    let hG : IsRegularPermGroup G := cyclicShift_zpowers_isRegular 6 (by omega)
    Submonoid.closure X = cernyTypeMonoid f G ∧
      cernyIndex hf hG = 2 ∧
      orderOf (cernyGen hf hG) = 3 ∧
      (∀ w ∈ cernyTypeMonoid f G, (w '' cernyBaseClass hf hG).ncard = 1 →
        6 ≤ genLength X w) ∧
      ¬ ∃ w ∈ cernyTypeMonoid f G,
        (w '' cernyBaseClass hf hG).ncard = 1 ∧
          genLength X w ≤ (orderOf (cernyGen hf hG) - 1) ^ 2 := by
  intro f G X hf hG
  have hX : Submonoid.closure X = cernyTypeMonoid f G := by
    have h := cyclicRankAutomaton_transitionMonoid 6 2 (by omega) (by decide) (by omega)
    rw [Automaton.transitionMonoid_eq, cyclicRankAutomaton_gens] at h
    exact h
  have hidx : cernyIndex hf hG = 2 :=
    cyclicRankAutomaton_cernyIndex 6 2 (by omega) (by decide) (by omega)
  have hord : orderOf (cernyGen hf hG) = 3 := by
    have hmul := cernyOrder_mul_cernyIndex hf hG
    rw [hidx, Nat.card_fin] at hmul
    omega
  have hS1 : cernyBaseClass hf hG = ({0, 2, 4} : Set (Fin 6)) := by
    have hy : cernyGen hf hG = (cyclicShift 6 (by omega)) ^ 2 := by
      apply (cernyGen_unique hf hG (G.pow_mem (Subgroup.mem_zpowers _) 2) ?_).symm
      rw [cyclicMerge_excludedState, cyclicMerge_duplicateState, cyclicShift_pow_apply]
      rfl
    rw [cernyBaseClass_eq_orbit hf hG, hord, hy, cyclicMerge_duplicateState]
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [← pow_mul, cyclicShift_pow_apply]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> decide
    · rintro (rfl | rfl | rfl)
      · refine ⟨2, by omega, ?_⟩; rw [← pow_mul, cyclicShift_pow_apply]; decide
      · refine ⟨0, by omega, ?_⟩; rw [← pow_mul, cyclicShift_pow_apply]; decide
      · refine ⟨1, by omega, ?_⟩; rw [← pow_mul, cyclicShift_pow_apply]; decide
  let Orbit8 : Set (Set (Fin 6)) :=
    {({0, 2, 4} : Set (Fin 6)), {1, 3, 5}, {2, 4}, {3, 5}, {4, 0}, {5, 1}, {0, 2}, {1, 3}}
  have hind : ∀ (l : List (Function.End (Fin 6))), (∀ x ∈ l, x ∈ X) →
      ∀ U, (U ∈ Orbit8 ∨ U.ncard = 1) → (l.prod '' U).ncard = 1 →
      eq29Score U ≤ l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      intro _ U hU hsing
      rw [List.prod_nil] at hsing
      have hU1 : U.ncard = 1 := by
        have hid : (1 : Function.End (Fin 6)) '' U = U := by
          ext s
          change (∃ t ∈ U, t = s) ↔ s ∈ U
          simp
        rwa [hid] at hsing
      rcases hU with h8 | _
      · exfalso
        simp only [Orbit8, Set.mem_insert_iff, Set.mem_singleton_iff] at h8
        rcases h8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first
          | (have hlt : 2 ≤ ({0, 2, 4} : Set (Fin 6)).ncard := by
                have hsub : ({0, 2} : Set (Fin 6)) ⊆ {0, 2, 4} := by
                  rintro x (rfl | rfl) <;> simp
                have := Set.ncard_le_ncard hsub (Set.toFinite _)
                rw [Set.ncard_pair (by decide)] at this; exact this
             omega)
          | (have hlt : 2 ≤ ({1, 3, 5} : Set (Fin 6)).ncard := by
                have hsub : ({1, 3} : Set (Fin 6)) ⊆ {1, 3, 5} := by
                  rintro x (rfl | rfl) <;> simp
                have := Set.ncard_le_ncard hsub (Set.toFinite _)
                rw [Set.ncard_pair (by decide)] at this; exact this
             omega)
          | (rw [Set.ncard_pair (by decide)] at hU1; omega)
      · have h0 : eq29Score U = 0 := by
          unfold eq29Score
          have hne_pair : ∀ a b : Fin 6, a ≠ b → U ≠ {a, b} := fun a b hab heq ↦ by
            rw [heq, Set.ncard_pair hab] at hU1; omega
          have hne_triple : ∀ a b c : Fin 6, a ≠ b → U ≠ {a, b, c} := fun a b c hab heq ↦ by
            have hsub : ({a, b} : Set (Fin 6)) ⊆ {a, b, c} := by
              rintro x (rfl | rfl) <;> simp
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair hab, ← heq, hU1] at hle; omega
          simp [hne_triple 0 2 4 (by decide), hne_triple 1 3 5 (by decide),
            hne_pair 2 4 (by decide), hne_pair 3 5 (by decide),
            hne_pair 4 0 (by decide), hne_pair 5 1 (by decide),
            hne_pair 0 2 (by decide), hne_pair 1 3 (by decide)]
        omega
    | append_singleton l' x ih =>
      intro hl U hU hsing
      have hx : x ∈ X := hl x (by simp)
      have hl' : ∀ y ∈ l', y ∈ X := fun y hy ↦ hl y (by simp [hy])
      have hcomp : (l' ++ [x]).prod '' U = l'.prod '' (x '' U) := by
        rw [List.prod_append, List.prod_singleton, end_mul_image]
      rw [hcomp] at hsing
      rcases hU with h8 | h1
      · rcases hx with rfl | rfl
        · rcases eq29_f_image U h8 with ⟨hscore, hnext⟩
          have hih := ih hl' (f '' U) hnext hsing
          dsimp only [f] at hih
          simp only [List.length_append, List.length_singleton]
          omega
        · rcases eq29_g_image U h8 with ⟨hscore, hnext⟩
          have hih := ih hl' (permToEndHom (cyclicShift 6 (by omega)) '' U) (Or.inl hnext) hsing
          simp only [List.length_append, List.length_singleton]
          omega
      · have h0 : eq29Score U = 0 := by
          unfold eq29Score
          have hne_pair : ∀ a b : Fin 6, a ≠ b → U ≠ {a, b} := fun a b hab heq ↦ by
            rw [heq, Set.ncard_pair hab] at h1; omega
          have hne_triple : ∀ a b c : Fin 6, a ≠ b → U ≠ {a, b, c} := fun a b c hab heq ↦ by
            have hsub : ({a, b} : Set (Fin 6)) ⊆ {a, b, c} := by
              rintro x (rfl | rfl) <;> simp
            have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
            rw [Set.ncard_pair hab, ← heq, h1] at hle; omega
          simp [hne_triple 0 2 4 (by decide), hne_triple 1 3 5 (by decide),
            hne_pair 2 4 (by decide), hne_pair 3 5 (by decide),
            hne_pair 4 0 (by decide), hne_pair 5 1 (by decide),
            hne_pair 0 2 (by decide), hne_pair 1 3 (by decide)]
        omega
  have hge6 : ∀ w ∈ cernyTypeMonoid f G, (w '' cernyBaseClass hf hG).ncard = 1 →
      6 ≤ genLength X w := by
    intro w hw hcol
    rw [hS1] at hcol
    have hw_cl : w ∈ Submonoid.closure X := hX.symm ▸ hw
    rcases exists_list_prod_of_mem_closure hw_cl with ⟨l, hllen, hl, hprod⟩
    rw [← hllen]
    rw [← hprod] at hcol
    have hsc := hind l hl {0, 2, 4} (Or.inl (Or.inl rfl)) hcol
    have h6 : eq29Score ({0, 2, 4} : Set (Fin 6)) = 6 := by simp [eq29Score]
    omega
  refine ⟨hX, hidx, hord, hge6, ?_⟩
  rintro ⟨w, hw, hcol, hle⟩
  have h6 := hge6 w hw hcol
  rw [hord] at hle
  omega

end DisproofOfEq29

section ProductAutomatonAndDisproofOfEq38

/-- Simple idempotent `f` on `Fin q × Fin r` (`paper.md:456`): sends `(q - 1, 0) ↦ (0, 0)` and
fixes all other states. -/
def productF (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) : Function.End (Fin q × Fin r) :=
  fun p ↦ if p.1.1 = q - 1 ∧ p.2.1 = 0 then (⟨0, by omega⟩, ⟨0, hr⟩) else p

/-- First-coordinate cyclic shift `y : (i, j) ↦ ((i + 1) mod q, j)` (`paper.md:458`). -/
def productY (q r : ℕ) (hq : 0 < q) : Equiv.Perm (Fin q × Fin r) :=
  Equiv.prodCongr (cyclicShift q hq) (Equiv.refl (Fin r))

/-- Second-coordinate cyclic shift `z : (i, j) ↦ (i, (j + 1) mod r)` (`paper.md:458`). -/
def productZ (q r : ℕ) (hr : 0 < r) : Equiv.Perm (Fin q × Fin r) :=
  Equiv.prodCongr (Equiv.refl (Fin q)) (cyclicShift r hr)

/-- The abelian regular permutation group `G = ⟨{y, z}⟩` on `Fin q × Fin r` (`paper.md:461`). -/
def productGroup (q r : ℕ) (hq : 0 < q) (hr : 0 < r) : Subgroup (Equiv.Perm (Fin q × Fin r)) :=
  Subgroup.closure {productY q r hq, productZ q r hr}

/-- The product automaton `A = (Fin q × Fin r, {f, y, z})` of `paper.md:456–485`. -/
def productAutomaton (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) : Automaton (Fin q × Fin r) :=
  ⟨{productF q r hq hr, permToEndHom (productY q r (by omega)), permToEndHom (productZ q r hr)}⟩

theorem productF_apply (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) (p : Fin q × Fin r) :
    productF q r hq hr p =
      if p.1.1 = q - 1 ∧ p.2.1 = 0 then (⟨0, by omega⟩, ⟨0, hr⟩) else p := by rfl

theorem productY_apply (q r : ℕ) (hq : 0 < q) (p : Fin q × Fin r) :
    productY q r hq p = (cyclicShift q hq p.1, p.2) := by rfl

theorem productZ_apply (q r : ℕ) (hr : 0 < r) (p : Fin q × Fin r) :
    productZ q r hr p = (p.1, cyclicShift r hr p.2) := by rfl

theorem productAutomaton_gens (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (productAutomaton q r hq hr).gens =
      {productF q r hq hr, permToEndHom (productY q r (by omega)),
        permToEndHom (productZ q r hr)} := by rfl

theorem productY_pow_apply (q r : ℕ) (hq : 0 < q) (k : ℕ) (p : Fin q × Fin r) :
    ((productY q r hq) ^ k) p = (((cyclicShift q hq) ^ k) p.1, p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, productY_apply, pow_succ', Equiv.Perm.mul_apply]

theorem productZ_pow_apply (q r : ℕ) (hr : 0 < r) (k : ℕ) (p : Fin q × Fin r) :
    ((productZ q r hr) ^ k) p = (p.1, ((cyclicShift r hr) ^ k) p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, productZ_apply, pow_succ', Equiv.Perm.mul_apply]

/-- `y` and `z` commute (`paper.md:463`). -/
theorem productY_comm_productZ (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    productY q r hq * productZ q r hr = productZ q r hr * productY q r hq := by
  ext ⟨i, j⟩ <;> simp [productY_apply, productZ_apply]

/-- `productF q r` is a simple idempotent with excluded state `(q - 1, 0)` and duplicate state
`(0, 0)`. -/
theorem productF_isSimpleIdempotent (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    IsSimpleIdempotent (productF q r hq hr) := by
  rw [isSimpleIdempotent_iff_exists_excluded_duplicate]
  have hne : ((⟨q - 1, by omega⟩, ⟨0, hr⟩) : Fin q × Fin r) ≠ (⟨0, by omega⟩, ⟨0, hr⟩) := by
    intro h
    have := congrArg (fun p : Fin q × Fin r ↦ p.1.1) h
    dsimp at this
    omega
  refine ⟨(⟨q - 1, by omega⟩, ⟨0, hr⟩), (⟨0, by omega⟩, ⟨0, hr⟩), hne, ?_, ?_⟩
  · rw [productF_apply]; simp
  · intro s hs
    rw [productF_apply]
    split_ifs with hcond
    · exfalso
      exact hs (Prod.ext (Fin.ext hcond.1) (Fin.ext hcond.2))
    · rfl

theorem productF_excludedState (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    excludedState (productF_isSimpleIdempotent q r hq hr) = (⟨q - 1, by omega⟩, ⟨0, hr⟩) := by
  have hco := mapCoimage_simpleIdempotent (productF_isSimpleIdempotent q r hq hr)
  have hmem : ((⟨q - 1, by omega⟩, ⟨0, hr⟩) : Fin q × Fin r) ∈
      mapCoimage (productF q r hq hr) := by
    rw [mem_mapCoimage_iff]
    intro him
    rcases mem_mapImage_iff.1 him with ⟨t, ht⟩
    rw [productF_apply] at ht
    split_ifs at ht with hc
    · have := congrArg (fun p : Fin q × Fin r ↦ p.1.1) ht
      dsimp at this
      omega
    · exact hc ⟨congrArg (fun p : Fin q × Fin r ↦ p.1.1) ht,
        congrArg (fun p : Fin q × Fin r ↦ p.2.1) ht⟩
  rw [hco, Set.mem_singleton_iff] at hmem
  exact hmem.symm

theorem productF_duplicateState (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    duplicateState (productF_isSimpleIdempotent q r hq hr) = (⟨0, by omega⟩, ⟨0, hr⟩) := by
  have h := apply_excludedState (productF_isSimpleIdempotent q r hq hr)
  rw [productF_excludedState, productF_apply] at h
  simpa using h.symm

/-- The group `productGroup q r = ⟨{y, z}⟩` is regular on `Fin q × Fin r` (`paper.md:465`). -/
theorem productGroup_isRegular (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    IsRegularPermGroup (productGroup q r hq hr) := by
  set y := productY q r hq
  set z := productZ q r hr
  set G := productGroup q r hq hr
  have hhy : y ∈ G := Subgroup.subset_closure (Or.inl rfl)
  have hhz : z ∈ G := Subgroup.subset_closure (Or.inr rfl)
  have hcomm_y : ∀ g ∈ G, g * y = y * g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ g * y = y * g) ?_ ?_ ?_ ?_ hg
    · rintro x (rfl | rfl)
      · rfl
      · exact (productY_comm_productZ q r hq hr).symm
    · simp
    · intro a b _ _ iha ihb; rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
    · intro a _ iha
      calc
        a⁻¹ * y = a⁻¹ * (y * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
        _ = a⁻¹ * (a * y) * a⁻¹ := by rw [← iha]
        _ = y * a⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hcomm_z : ∀ g ∈ G, g * z = z * g := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ g * z = z * g) ?_ ?_ ?_ ?_ hg
    · rintro x (rfl | rfl)
      · exact productY_comm_productZ q r hq hr
      · rfl
    · simp
    · intro a b _ _ iha ihb; rw [mul_assoc, ihb, ← mul_assoc, iha, mul_assoc]
    · intro a _ iha
      calc
        a⁻¹ * z = a⁻¹ * (z * a) * a⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
        _ = a⁻¹ * (a * z) * a⁻¹ := by rw [← iha]
        _ = z * a⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hcomm : ∀ g ∈ G, ∀ h ∈ G, g * h = h * g := by
    intro g hg h hh
    refine Subgroup.closure_induction
      (p := fun h _ ↦ g * h = h * g) ?_ ?_ ?_ ?_ hh
    · rintro x (rfl | rfl)
      · exact hcomm_y g hg
      · exact hcomm_z g hg
    · simp
    · intro a b _ _ iha ihb; rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc]
    · intro a _ iha
      calc
        g * a⁻¹ = a⁻¹ * (a * g) * a⁻¹ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = a⁻¹ * (g * a) * a⁻¹ := by rw [← iha]
        _ = a⁻¹ * g := by rw [mul_assoc, mul_inv_cancel_right]
  have htrans : ∀ s t : Fin q × Fin r, ∃ g ∈ G, g s = t := by
    intro s t
    let a : ℕ := (t.1.1 + q - s.1.1) % q
    let b : ℕ := (t.2.1 + r - s.2.1) % r
    refine ⟨y ^ a * z ^ b, G.mul_mem (G.pow_mem hhy a) (G.pow_mem hhz b), ?_⟩
    rw [Equiv.Perm.mul_apply, productZ_pow_apply, productY_pow_apply,
      cyclicShift_pow_apply, cyclicShift_pow_apply]
    ext
    · change (s.1.1 + (t.1.1 + q - s.1.1) % q) % q = t.1.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show s.1.1 + (t.1.1 + q - s.1.1) = t.1.1 + q by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t.1.2]
    · change (s.2.1 + (t.2.1 + r - s.2.1) % r) % r = t.2.1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show s.2.1 + (t.2.1 + r - s.2.1) = t.2.1 + r by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt t.2.2]
  rw [isRegularPermGroup_iff]
  refine ⟨?_, htrans⟩
  intro s g hg hgs
  apply Equiv.ext
  intro t
  rcases htrans s t with ⟨h, hh, rfl⟩
  rw [Equiv.Perm.one_apply, ← Equiv.Perm.mul_apply, hcomm g hg h hh, Equiv.Perm.mul_apply, hgs]

/-- The transition monoid of `productAutomaton q r` is `cernyTypeMonoid (productF q r)
(productGroup q r)`. -/
theorem productAutomaton_transitionMonoid (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (productAutomaton q r hq hr).transitionMonoid =
      cernyTypeMonoid (productF q r hq hr) (productGroup q r (by omega) hr) := by
  set y := productY q r (by omega)
  set z := productZ q r hr
  set G := productGroup q r (by omega) hr
  have hy_ord : 0 < orderOf y := (isOfFinOrder_of_finite y).orderOf_pos
  have hz_ord : 0 < orderOf z := (isOfFinOrder_of_finite z).orderOf_pos
  rw [Automaton.transitionMonoid_eq, productAutomaton_gens, cernyTypeMonoid_eq]
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro w (rfl | rfl | rfl)
    · exact Submonoid.subset_closure (Or.inl rfl)
    · exact Submonoid.subset_closure (Or.inr
        (permToEndHom_mem_permGroupToSubmonoid (Subgroup.subset_closure (Or.inl rfl))))
    · exact Submonoid.subset_closure (Or.inr
        (permToEndHom_mem_permGroupToSubmonoid (Subgroup.subset_closure (Or.inr rfl))))
  · rw [Submonoid.closure_le]
    rintro w (rfl | hw)
    · exact Submonoid.subset_closure (Or.inl rfl)
    · rcases mem_permGroupToSubmonoid_iff.1 hw with ⟨g, hg, rfl⟩
      refine Subgroup.closure_induction
        (p := fun g _ ↦ permToEndHom g ∈ Submonoid.closure
          {productF q r hq hr, permToEndHom y, permToEndHom z}) ?_ ?_ ?_ ?_ hg
      · rintro x (rfl | rfl)
        · exact Submonoid.subset_closure (Or.inr (Or.inl rfl))
        · exact Submonoid.subset_closure (Or.inr (Or.inr rfl))
      · rw [map_one]; exact (Submonoid.closure _).one_mem
      · intro a b _ _ iha ihb
        rw [map_mul]; exact (Submonoid.closure _).mul_mem iha ihb
      · intro a _ iha
        have ha_ord : 0 < orderOf a := (isOfFinOrder_of_finite a).orderOf_pos
        have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
          apply mul_left_cancel (a := a)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel ha_ord, pow_orderOf_eq_one]
        rw [hinv, map_pow]
        exact (Submonoid.closure _).pow_mem iha _

theorem productAutomaton_isCernyType (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    IsCernyType (productAutomaton q r hq hr).transitionMonoid :=
  isCernyType_iff.2 ⟨productF q r hq hr, productGroup q r (by omega) hr,
    productF_isSimpleIdempotent q r hq hr, productGroup_isRegular q r (by omega) hr,
    productAutomaton_transitionMonoid q r hq hr⟩

/-- `productAutomaton q r` has canonical generator `y = productY q r` of order `q`, index `r`,
and rank `r` (`paper.md:475–482`). -/
theorem productAutomaton_rank_eq (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (productAutomaton q r hq hr).rank = r := by
  have hf := productF_isSimpleIdempotent q r hq hr
  have hG := productGroup_isRegular q r (by omega) hr
  have hy_eq : cernyGen hf hG = productY q r (by omega) := by
    apply (cernyGen_unique hf hG (Subgroup.subset_closure (Or.inl rfl)) ?_).symm
    rw [productF_excludedState, productF_duplicateState, productY_apply, cyclicShift_apply]
    ext
    · change (q - 1 + 1) % q = 0
      rw [show q - 1 + 1 = q by omega, Nat.mod_self]
    · rfl
  have hord_y : orderOf (cernyGen hf hG) = q := by
    rw [hy_eq, orderOf_eq_iff (by omega)]
    refine ⟨?_, ?_⟩
    · ext ⟨i, j⟩
      · rw [productY_pow_apply, cyclicShift_pow_apply, Equiv.Perm.one_apply]
        change (i.1 + q) % q = i.1
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      · rw [productY_pow_apply, Equiv.Perm.one_apply]
    · intro m hm_lt hm_pos hpow
      have h0 := congrArg (fun σ : Equiv.Perm (Fin q × Fin r) ↦
        (σ (⟨0, by omega⟩, ⟨0, hr⟩)).1.1) hpow
      rw [productY_pow_apply, cyclicShift_pow_apply, Equiv.Perm.one_apply] at h0
      dsimp at h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt hm_lt] at h0
      omega
  have hmul := cernyOrder_mul_cernyIndex hf hG
  rw [hord_y, Nat.card_prod, Nat.card_fin, Nat.card_fin] at hmul
  have hidx : cernyIndex hf hG = r := Nat.eq_of_mul_eq_mul_left (by omega) hmul
  rw [Automaton.rank_eq, productAutomaton_transitionMonoid, cernyType_monoidRank_eq_index hf hG,
    hidx]

/-- **Eq. (35)** (`paper.md:484`): The product automaton `A = (Fin q × Fin r, {f, y, z})` has
rank threshold `rt(A) ≤ r * (q - 1)^2 + (r - 1) = (q * r - r)^2 / r + (r - 1)`. -/
theorem productAutomaton_resetThreshold_le (q r : ℕ) (hq : 2 ≤ q) (hr : 1 ≤ r) :
    (productAutomaton q r hq hr).resetThreshold ≤ r * (q - 1) ^ 2 + (r - 1) := by
  set A := productAutomaton q r hq hr
  set f := productF q r hq hr
  set y := productY q r (by omega)
  set z := productZ q r hr
  set u : Function.End (Fin q × Fin r) := (f * permToEndHom (y ^ (q - 1))) ^ (q - 2) * f
  -- First, `u` sends every `(i, 0)` to `(0, 0)` and preserves the second coordinate everywhere.
  have hf_snd : ∀ p : Fin q × Fin r, (f p).2 = p.2 := by
    intro p; dsimp [f]; rw [productF_apply]; split_ifs with hc
    · exact (Fin.ext hc.2).symm
    · rfl
  have hy_snd : ∀ k (p : Fin q × Fin r), ((y ^ k) p).2 = p.2 := by
    intro k p; rw [productY_pow_apply]
  have hu_snd : ∀ p : Fin q × Fin r, (u p).2 = p.2 := by
    have hpow_snd : ∀ t (p : Fin q × Fin r),
        (((f * permToEndHom (y ^ (q - 1))) ^ t) p).2 = p.2 := by
      intro t
      induction t with
      | zero => intro p; rfl
      | succ t ih =>
        intro p
        rw [pow_succ', end_mul_apply, end_mul_apply, permToEndHom_apply, hf_snd, hy_snd, ih]
    intro p
    dsimp [u]
    rw [end_mul_apply, hpow_snd, hf_snd]
  have hu_zero : ∀ i : Fin q, u (i, ⟨0, hr⟩) = (⟨0, by omega⟩, ⟨0, hr⟩) := by
    have hstep : ∀ t ≤ q - 2, ∀ i : Fin q,
        (((f * permToEndHom (y ^ (q - 1))) ^ t * f) (i, ⟨0, hr⟩)).1.1 ≤ q - 2 - t := by
      intro t
      induction t with
      | zero =>
        intro _ i
        rw [pow_zero, one_mul]
        dsimp [f]; rw [productF_apply]
        split_ifs with hc
        · dsimp; omega
        · dsimp
          have hi : i.1 ≠ q - 1 := fun h ↦ hc ⟨h, rfl⟩
          have := i.2
          omega
      | succ t ih =>
        intro ht i
        have hih := ih (by omega) i
        set p := ((f * permToEndHom (y ^ (q - 1))) ^ t * f) (i, ⟨0, hr⟩)
        have hp_snd : p.2 = ⟨0, hr⟩ := by
          dsimp [p]
          have hpow_snd : ∀ m (v : Fin q × Fin r),
              (((f * permToEndHom (y ^ (q - 1))) ^ m) v).2 = v.2 := by
            intro m; induction m with
            | zero => intro v; rfl
            | succ m ihm =>
              intro v
              rw [pow_succ', end_mul_apply, end_mul_apply, permToEndHom_apply, hf_snd, hy_snd, ihm]
          rw [end_mul_apply, hpow_snd, hf_snd]
        rw [pow_succ', mul_assoc, end_mul_apply]
        change ((f * permToEndHom (y ^ (q - 1))) p).1.1 ≤ q - 2 - (t + 1)
        rw [end_mul_apply, permToEndHom_apply, productY_pow_apply, cyclicShift_pow_apply]
        dsimp [f]; rw [productF_apply]
        by_cases hp0 : p.1.1 = 0
        · have hmod : (p.1.1 + (q - 1)) % q = q - 1 := by
            rw [hp0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          have hp2 : p.2.1 = 0 := congrArg Fin.val hp_snd
          dsimp only
          simp only [hmod, hp2, and_self, ↓reduceIte]
          omega
        · have hmod : (p.1.1 + (q - 1)) % q = p.1.1 - 1 := by
            have : p.1.1 + (q - 1) = (p.1.1 - 1) + q := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          split_ifs with hc
          · dsimp; omega
          · dsimp; omega
    intro i
    have h1 := hstep (q - 2) le_rfl i
    have h1' : (u (i, ⟨0, hr⟩)).1.1 ≤ 0 := by
      change (((f * permToEndHom (y ^ (q - 1))) ^ (q - 2) * f) (i, ⟨0, hr⟩)).1.1 ≤ 0
      omega
    have h2 : (u (i, ⟨0, hr⟩)).2 = ⟨0, hr⟩ := hu_snd (i, ⟨0, hr⟩)
    exact Prod.ext (Fin.ext (by dsimp; omega)) h2
  set W : Function.End (Fin q × Fin r) := u * (permToEndHom z * u) ^ (r - 1)
  have hW_const_row : ∀ (i : Fin q) (j : Fin r), W (i, j) = W (⟨0, by omega⟩, j) := by
    have hpow_snd : ∀ m (p : Fin q × Fin r),
        (((permToEndHom z * u) ^ m) p).2 = ((cyclicShift r hr) ^ m) p.2 := by
      intro m
      induction m with
      | zero => intro p; rfl
      | succ m ihm =>
        intro p
        rw [pow_succ', end_mul_apply, end_mul_apply, permToEndHom_apply, productZ_apply,
          hu_snd, ihm, pow_succ', Equiv.Perm.mul_apply]
    intro i j
    let k : ℕ := (r - j.1) % r
    have hk_le : k ≤ r - 1 := by have := Nat.mod_lt (r - j.1) hr; omega
    have hkj : ((cyclicShift r hr) ^ k) j = ⟨0, hr⟩ := by
      rw [cyclicShift_pow_apply]
      ext
      change (j.1 + (r - j.1) % r) % r = 0
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_of_le (Nat.le_of_lt j.2),
        Nat.mod_self]
    have hconst_ge : ∀ t, k ≤ t →
        (u * (permToEndHom z * u) ^ t) (i, j) =
          (u * (permToEndHom z * u) ^ t) (⟨0, by omega⟩, j) := by
      intro t ht
      rcases Nat.exists_eq_add_of_le ht with ⟨d, rfl⟩
      induction d with
      | zero =>
        rw [Nat.add_zero, end_mul_apply, end_mul_apply]
        have hs1 : (((permToEndHom z * u) ^ k) (i, j)).2 = ⟨0, hr⟩ := by
          rw [hpow_snd]; exact hkj
        have hs2 : (((permToEndHom z * u) ^ k) (⟨0, by omega⟩, j)).2 = ⟨0, hr⟩ := by
          rw [hpow_snd]; exact hkj
        have hp1 : ((permToEndHom z * u) ^ k) (i, j) =
            ((((permToEndHom z * u) ^ k) (i, j)).1, ⟨0, hr⟩) := Prod.ext rfl hs1
        have hp2 : ((permToEndHom z * u) ^ k) (⟨0, by omega⟩, j) =
            ((((permToEndHom z * u) ^ k) (⟨0, by omega⟩, j)).1, ⟨0, hr⟩) := Prod.ext rfl hs2
        rw [hp1, hp2, hu_zero, hu_zero]
      | succ d ihd =>
        have hstep_eq : u * (permToEndHom z * u) ^ (k + (d + 1)) =
            (u * permToEndHom z) * (u * (permToEndHom z * u) ^ (k + d)) := by
          calc
            u * (permToEndHom z * u) ^ (k + (d + 1))
                = u * ((permToEndHom z * u) * (permToEndHom z * u) ^ (k + d)) := by
                  rw [← Nat.add_assoc, pow_succ']
            _ = (u * permToEndHom z) * (u * (permToEndHom z * u) ^ (k + d)) := by
              simp only [mul_assoc]
        rw [hstep_eq, end_mul_apply (u * permToEndHom z), end_mul_apply (u * permToEndHom z),
          ihd (Nat.le_add_right k d)]
    exact hconst_ge (r - 1) hk_le
  have hW_rk_le : mapRank W ≤ r := by
    have hsub : mapImage W ⊆ Set.range (fun j : Fin r ↦ W (⟨0, by omega⟩, j)) := by
      intro p hp
      rcases mem_mapImage_iff.1 hp with ⟨⟨i, j⟩, rfl⟩
      exact ⟨j, (hW_const_row i j).symm⟩
    rw [mapRank_eq_ncard_mapImage]
    calc
      (mapImage W).ncard ≤ (Set.range (fun j : Fin r ↦ W (⟨0, by omega⟩, j))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = ((fun j : Fin r ↦ W (⟨0, by omega⟩, j)) '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin r)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = r := by rw [Set.ncard_univ, Nat.card_fin]
  have hf_mem : f ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inl rfl
  have hy_mem : permToEndHom y ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inr (Or.inl rfl)
  have hz_mem : permToEndHom z ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inr (Or.inr rfl)
  have hf_cl : f ∈ Submonoid.closure A.gens := Submonoid.subset_closure hf_mem
  have hy_cl : permToEndHom y ∈ Submonoid.closure A.gens := Submonoid.subset_closure hy_mem
  have hz_cl : permToEndHom z ∈ Submonoid.closure A.gens := Submonoid.subset_closure hz_mem
  have hyp_cl : permToEndHom (y ^ (q - 1)) ∈ Submonoid.closure A.gens := by
    rw [map_pow]; exact (Submonoid.closure A.gens).pow_mem hy_cl _
  have hfyp_cl : f * permToEndHom (y ^ (q - 1)) ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hf_cl hyp_cl
  have hu_cl : u ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem ((Submonoid.closure A.gens).pow_mem hfyp_cl _) hf_cl
  have hzu_cl : permToEndHom z * u ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hz_cl hu_cl
  have hW_cl : W ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hu_cl ((Submonoid.closure A.gens).pow_mem hzu_cl _)
  have hW_mem : W ∈ A.transitionMonoid := Automaton.transitionMonoid_eq A ▸ hW_cl
  have hArk : A.rank = r := productAutomaton_rank_eq q r hq hr
  have hW_rk : mapRank W = monoidRank A.transitionMonoid := by
    have hge : monoidRank A.transitionMonoid ≤ mapRank W := monoidRank_le hW_mem
    have heq : monoidRank A.transitionMonoid = r := by rw [← Automaton.rank_eq, hArk]
    omega
  have hW_ideal : W ∈ minimalIdeal A.transitionMonoid := mem_minimalIdeal_iff.2 ⟨hW_mem, hW_rk⟩
  have hlen_f : genLength A.gens f ≤ 1 := genLength_le_one_of_mem hf_mem
  have hlen_y : genLength A.gens (permToEndHom y) ≤ 1 := genLength_le_one_of_mem hy_mem
  have hlen_z : genLength A.gens (permToEndHom z) ≤ 1 := genLength_le_one_of_mem hz_mem
  have hlen_yp : genLength A.gens (permToEndHom (y ^ (q - 1))) ≤ q - 1 := by
    rw [map_pow]
    have h1 := genLength_pow_le hy_cl (q - 1)
    have h2 : (q - 1) * genLength A.gens (permToEndHom y) ≤ (q - 1) * 1 :=
      Nat.mul_le_mul_left _ hlen_y
    omega
  have hlen_u : genLength A.gens u ≤ (q - 1) ^ 2 := by
    dsimp [u]
    have h1 := genLength_mul_le ((Submonoid.closure A.gens).pow_mem hfyp_cl (q - 2)) hf_cl
    have h2 := genLength_pow_le hfyp_cl (q - 2)
    have h3 := genLength_mul_le hf_cl hyp_cl
    have h4 : (q - 2) * genLength A.gens (f * permToEndHom (y ^ (q - 1))) ≤ (q - 2) * q :=
      Nat.mul_le_mul_left _ (by omega)
    have halg : (q - 2) * q + 1 = (q - 1) ^ 2 := by
      zify [hq, show 1 ≤ q by omega]; ring
    omega
  have hlen_W : genLength A.gens W ≤ r * (q - 1) ^ 2 + (r - 1) := by
    dsimp [W]
    have h1 := genLength_mul_le hu_cl ((Submonoid.closure A.gens).pow_mem hzu_cl (r - 1))
    have h2 := genLength_pow_le hzu_cl (r - 1)
    have h3 := genLength_mul_le hz_cl hu_cl
    have h4 : (r - 1) * genLength A.gens (permToEndHom z * u) ≤
        (r - 1) * ((q - 1) ^ 2 + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have halg : (q - 1) ^ 2 + (r - 1) * ((q - 1) ^ 2 + 1) = r * (q - 1) ^ 2 + (r - 1) := by
      zify [hr]; ring
    omega
  rw [Automaton.resetThreshold_eq]
  exact (rankThresholdOf_le hW_ideal).trans hlen_W

/-- **Disproof of Eq. (38) — infinite family (`q ≥ 3, r = 2`)** (`paper.md:509`):
For every `q ≥ 3`, the product automaton `A = productAutomaton q 2` of rank `2` admits a rank-`2`
word of length `q^2 - 1` (`w_q = (f * z * f * y^(q - 1))^(q - 2) * (f * z * f)`), proving
`rt(A) ≤ q^2 - 1 < 2 * (q - 1)^2 + 1 = (2q - 2)^2 / 2 + (2 - 1)`. -/
theorem disproof_eq38_family {q : ℕ} (hq : 3 ≤ q) :
    let A := productAutomaton q 2 (by omega) (by omega)
    IsCernyType A.transitionMonoid ∧
      A.rank = 2 ∧
      A.resetThreshold ≤ q ^ 2 - 1 ∧
      A.resetThreshold < 2 * (q - 1) ^ 2 + 1 := by
  intro A
  have hq2 : 2 ≤ q := by omega
  have hr1 : 1 ≤ (2 : ℕ) := by omega
  set f := productF q 2 hq2 hr1
  set y := productY q 2 (by omega)
  set z := productZ q 2 hr1
  set b : Function.End (Fin q × Fin 2) := f * permToEndHom z * f
  set step : Function.End (Fin q × Fin 2) := b * permToEndHom (y ^ (q - 1))
  set w : Function.End (Fin q × Fin 2) := step ^ (q - 2) * b
  -- Step 1: `b` sends every state into `{ p | p.1.1 ≤ q - 2 }`.
  have hb_bound : ∀ p : Fin q × Fin 2, (b p).1.1 ≤ q - 2 := by
    intro ⟨i, j⟩
    dsimp only [b]
    rw [end_mul_apply, end_mul_apply, permToEndHom_apply]
    dsimp only [f, z]
    rw [productF_apply]
    by_cases hi : i.1 = q - 1
    · by_cases hj : j.1 = 0
      · simp only [hi, hj, and_self, ↓reduceIte, productZ_apply, productF_apply]
        split_ifs <;> (dsimp; omega)
      · have hnc : ¬ (i.1 = q - 1 ∧ j.1 = 0) := fun h ↦ hj h.2
        simp only [hnc, ↓reduceIte, productZ_apply, cyclicShift_apply, productF_apply]
        have hj1 : j.1 = 1 := by have := j.2; omega
        have hc2 : (j.1 + 1) % 2 = 0 := by rw [hj1]
        simp only [hi, hc2, and_self, ↓reduceIte]
        omega
    · have hnc : ¬ (i.1 = q - 1 ∧ j.1 = 0) := fun h ↦ hi h.1
      simp only [hnc, ↓reduceIte, productZ_apply, productF_apply]
      have hnc2 : ¬ (i.1 = q - 1 ∧ (cyclicShift 2 hr1 j).1 = 0) := fun h ↦ hi h.1
      simp only [hnc2, ↓reduceIte]
      have := i.2
      omega
  -- Step 2: if `p.1.1 ≤ m` with `1 ≤ m ≤ q - 2`, then `(step p).1.1 ≤ m - 1`.
  have hstep_bound : ∀ m, 1 ≤ m → m ≤ q - 2 → ∀ p : Fin q × Fin 2,
      p.1.1 ≤ m → (step p).1.1 ≤ m - 1 := by
    intro m hm1 hm2 ⟨i, j⟩ hi
    dsimp only at hi
    dsimp only [step, b]
    rw [end_mul_apply, end_mul_apply, end_mul_apply, permToEndHom_apply, permToEndHom_apply]
    dsimp only [f, y, z]
    rw [productY_pow_apply, cyclicShift_pow_apply, productF_apply]
    dsimp only
    by_cases hi0 : i.1 = 0
    · have hmod : (i.1 + (q - 1)) % q = q - 1 := by
        rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
      by_cases hj : j.1 = 0
      · simp only [hmod, hj, and_self, ↓reduceIte, productZ_apply, productF_apply]
        split_ifs <;> (dsimp; omega)
      · have hnc : ¬ ((i.1 + (q - 1)) % q = q - 1 ∧ j.1 = 0) := fun h ↦ hj h.2
        simp only [hnc, ↓reduceIte, productZ_apply, cyclicShift_apply, productF_apply]
        have hj1 : j.1 = 1 := by have := j.2; omega
        have hc2 : (j.1 + 1) % 2 = 0 := by rw [hj1]
        simp only [hmod, hc2, and_self, ↓reduceIte]
        omega
    · have hmod : (i.1 + (q - 1)) % q = i.1 - 1 := by
        have : i.1 + (q - 1) = (i.1 - 1) + q := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnc1 : ¬ ((i.1 + (q - 1)) % q = q - 1 ∧ j.1 = 0) := fun h ↦ by omega
      simp only [hnc1, ↓reduceIte, productZ_apply, productF_apply]
      have hnc2 : ¬ ((i.1 + (q - 1)) % q = q - 1 ∧ (cyclicShift 2 hr1 j).1 = 0) := fun h ↦ by omega
      simp only [hnc2, ↓reduceIte]
      omega
  -- By induction on `t ≤ q - 2`, every `(step^t * b) p` has first coordinate `≤ q - 2 - t`.
  have hiter : ∀ t ≤ q - 2, ∀ p : Fin q × Fin 2, ((step ^ t * b) p).1.1 ≤ q - 2 - t := by
    intro t
    induction t with
    | zero =>
      intro _ p
      rw [pow_zero, one_mul, Nat.sub_zero]
      exact hb_bound p
    | succ t ih =>
      intro ht p
      rw [pow_succ', mul_assoc, end_mul_apply]
      have h := hstep_bound (q - 2 - t) (by omega) (by omega) ((step ^ t * b) p) (ih (by omega) p)
      have hsub : q - 2 - t - 1 = q - 2 - (t + 1) := by omega
      omega
  have hw_fst : ∀ p : Fin q × Fin 2, (w p).1 = ⟨0, by omega⟩ := by
    intro p
    have h : (w p).1.1 ≤ 0 := by
      have h' := hiter (q - 2) le_rfl p
      rw [Nat.sub_self] at h'
      exact h'
    exact Fin.ext (by dsimp; omega)
  have hw_rk_le : mapRank w ≤ 2 := by
    have hsub : mapImage w ⊆ Set.range (fun j : Fin 2 ↦ (⟨0, by omega⟩, j)) := by
      intro s hs
      rcases mem_mapImage_iff.1 hs with ⟨p, rfl⟩
      exact ⟨(w p).2, Prod.ext (hw_fst p).symm rfl⟩
    rw [mapRank_eq_ncard_mapImage]
    calc
      (mapImage w).ncard ≤ (Set.range (fun j : Fin 2 ↦ ((⟨0, by omega⟩ : Fin q), j))).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = ((fun j : Fin 2 ↦ ((⟨0, by omega⟩ : Fin q), j)) '' Set.univ).ncard := by
        rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin 2)).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = 2 := by rw [Set.ncard_univ, Nat.card_fin]
  have hf_mem : f ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inl rfl
  have hy_mem : permToEndHom y ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inr (Or.inl rfl)
  have hz_mem : permToEndHom z ∈ A.gens := by rw [productAutomaton_gens]; exact Or.inr (Or.inr rfl)
  have hf_cl : f ∈ Submonoid.closure A.gens := Submonoid.subset_closure hf_mem
  have hy_cl : permToEndHom y ∈ Submonoid.closure A.gens := Submonoid.subset_closure hy_mem
  have hz_cl : permToEndHom z ∈ Submonoid.closure A.gens := Submonoid.subset_closure hz_mem
  have hb_cl : b ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem ((Submonoid.closure A.gens).mul_mem hf_cl hz_cl) hf_cl
  have hyp_cl : permToEndHom (y ^ (q - 1)) ∈ Submonoid.closure A.gens := by
    rw [map_pow]; exact (Submonoid.closure A.gens).pow_mem hy_cl _
  have hstep_cl : step ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem hb_cl hyp_cl
  have hw_cl : w ∈ Submonoid.closure A.gens :=
    (Submonoid.closure A.gens).mul_mem ((Submonoid.closure A.gens).pow_mem hstep_cl _) hb_cl
  have hw_mem : w ∈ A.transitionMonoid := Automaton.transitionMonoid_eq A ▸ hw_cl
  have hArk : A.rank = 2 := productAutomaton_rank_eq q 2 hq2 hr1
  have hw_rk : mapRank w = monoidRank A.transitionMonoid := by
    have hge := monoidRank_le hw_mem
    have heq : monoidRank A.transitionMonoid = 2 := by rw [← Automaton.rank_eq, hArk]
    omega
  have hw_ideal : w ∈ minimalIdeal A.transitionMonoid := mem_minimalIdeal_iff.2 ⟨hw_mem, hw_rk⟩
  have hlen_f : genLength A.gens f ≤ 1 := genLength_le_one_of_mem hf_mem
  have hlen_y : genLength A.gens (permToEndHom y) ≤ 1 := genLength_le_one_of_mem hy_mem
  have hlen_z : genLength A.gens (permToEndHom z) ≤ 1 := genLength_le_one_of_mem hz_mem
  have hlen_b : genLength A.gens b ≤ 3 := by
    dsimp [b]
    have h1 := genLength_mul_le ((Submonoid.closure A.gens).mul_mem hf_cl hz_cl) hf_cl
    have h2 := genLength_mul_le hf_cl hz_cl
    omega
  have hlen_yp : genLength A.gens (permToEndHom (y ^ (q - 1))) ≤ q - 1 := by
    rw [map_pow]
    have h1 := genLength_pow_le hy_cl (q - 1)
    have h2 : (q - 1) * genLength A.gens (permToEndHom y) ≤ (q - 1) * 1 :=
      Nat.mul_le_mul_left _ hlen_y
    omega
  have hlen_step : genLength A.gens step ≤ q + 2 := by
    dsimp [step]
    have h1 := genLength_mul_le hb_cl hyp_cl
    omega
  have hlen_w : genLength A.gens w ≤ q ^ 2 - 1 := by
    dsimp [w]
    have h1 := genLength_mul_le ((Submonoid.closure A.gens).pow_mem hstep_cl (q - 2)) hb_cl
    have h2 := genLength_pow_le hstep_cl (q - 2)
    have h3 : (q - 2) * genLength A.gens step ≤ (q - 2) * (q + 2) :=
      Nat.mul_le_mul_left _ hlen_step
    have halg : (q - 2) * (q + 2) + 3 = q ^ 2 - 1 := by
      zify [hq, show 2 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    omega
  have hrt_le : A.resetThreshold ≤ q ^ 2 - 1 := by
    rw [Automaton.resetThreshold_eq]
    exact (rankThresholdOf_le hw_ideal).trans hlen_w
  have hstrict : q ^ 2 - 1 < 2 * (q - 1) ^ 2 + 1 := by
    zify [hq, show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]
    nlinarith
  exact ⟨productAutomaton_isCernyType q 2 hq2 hr1, hArk, hrt_le, lt_of_le_of_lt hrt_le hstrict⟩

/-- **Disproof of Eq. (38)** (`paper.md:509`): On the concrete 6-state product automaton
`A = productAutomaton 3 2` (`q = 3, r = 2, n = 6`), all standing hypotheses of `paper.md:456–510`
hold (`IsCernyType A.transitionMonoid`, `A.rank = 2`, `|Fin 3 × Fin 2| = 6`), yet
`A.resetThreshold ≤ 8 < 9 = 2 * (3 - 1)^2 + (2 - 1) = (6 - 2)^2 / 2 + (2 - 1)`, refuting
Eq. (38). -/
theorem disproof_eq38 :
    let A := productAutomaton 3 2 (by omega) (by omega)
    IsCernyType A.transitionMonoid ∧
      Nat.card (Fin 3 × Fin 2) = 6 ∧
      A.rank = 2 ∧
      A.resetThreshold ≤ 8 ∧
      A.resetThreshold ≠ 2 * (3 - 1) ^ 2 + (2 - 1) := by
  have h := disproof_eq38_family (q := 3) le_rfl
  refine ⟨h.1, by rw [Nat.card_prod, Nat.card_fin, Nat.card_fin], h.2.1, ?_, ?_⟩
  · simpa using h.2.2.1
  · have hlt := h.2.2.2
    omega

end ProductAutomatonAndDisproofOfEq38

section NonVacuityWitnesses

/-- Non-degenerate synchronizing Černý type witness on `Fin 3` (`n = 3, r = 1, rt = 4`),
simultaneously instantiating Definition 4.1, Theorems 4.4, 4.5, 4.9, Corollary 4.10, and
Corollary 4.12. -/
theorem nonvacuity_witness_sync_fin3 :
    ∃ A : Automaton (Fin 3),
      IsCernyType A.transitionMonoid ∧
      A.IsSynchronizing ∧
      A.resetThreshold = 4 ∧
      monoidRankThreshold A.transitionMonoid = 4 ∧
      cernyFunctionOne 3 = 4 := by
  refine ⟨cernyAutomaton 3 (by omega),
    cernyAutomaton_isCernyType 3 (by omega),
    (cernyAutomaton_sync_and_resetThreshold 3 (by omega)).1,
    by simpa using (cernyAutomaton_sync_and_resetThreshold 3 (by omega)).2, ?_,
    by simpa using cernyFunctionOne_eq (n := 3) (by omega)⟩
  have hge : 4 ≤ monoidRankThreshold (cernyAutomaton 3 (by omega)).transitionMonoid := by
    have h := automaton_resetThreshold_le_monoidRankThreshold (cernyAutomaton 3 (by omega))
    have heq := (cernyAutomaton_sync_and_resetThreshold 3 (by omega)).2
    omega
  have hle : monoidRankThreshold (cernyAutomaton 3 (by omega)).transitionMonoid ≤ 4 := by
    have h := cernyType_satisfies_rankConjecture (cernyAutomaton_isCernyType 3 (by omega))
    have hrk : monoidRank (cernyAutomaton 3 (by omega)).transitionMonoid = 1 :=
      isSynchronizing_iff.1 ((Automaton.isSynchronizing_iff _).1
        (cernyAutomaton_sync_and_resetThreshold 3 (by omega)).1)
    rw [hrk, Nat.card_fin] at h
    omega
  omega

/-- Non-degenerate non-synchronizing Černý type witness on `Fin 4` (`n = 4, r = 2, q = 2, rt = 3`),
simultaneously instantiating Definition 4.1, Lemma 4.1, Corollary 4.2, Theorem 4.11 (including the
unconditional `q = 2` exact bound), and Corollary 4.12. -/
theorem nonvacuity_witness_rank2_fin4 :
    ∃ A : Automaton (Fin 4),
      IsCernyType A.transitionMonoid ∧
      A.rank = 2 ∧
      A.resetThreshold = 3 ∧
      monoidRankThreshold A.transitionMonoid ≤ 3 := by
  let A := cyclicRankAutomaton 4 2 (by omega) (by decide) (by omega)
  have hA := cyclicRankAutomaton_rank_and_resetThreshold 4 2 (by omega) (by decide) (by omega)
  have hCT := cyclicRankAutomaton_isCernyType 4 2 (by omega) (by decide) (by omega)
  have hf := cyclicMerge_isSimpleIdempotent 4 2 (by omega) (by omega)
  have hG := cyclicShift_zpowers_isRegular 4 (by omega)
  have hidx : cernyIndex hf hG = 2 :=
    cyclicRankAutomaton_cernyIndex 4 2 (by omega) (by decide) (by omega)
  have hord : orderOf (cernyGen hf hG) = 2 := by
    have hmul := cernyOrder_mul_cernyIndex hf hG
    rw [hidx, Nat.card_fin] at hmul
    omega
  have hle := cernyType_monoidRankThreshold_le_of_order_two hf hG hord
  rw [← cyclicRankAutomaton_transitionMonoid 4 2 (by omega) (by decide) (by omega),
    hidx, Nat.card_fin] at hle
  refine ⟨A, hCT, hA.1, by simpa using hA.2, ?_⟩
  exact hle.trans (by decide)

/-- Non-degenerate non-synchronizing Černý type witness on `Fin 6` (`n = 6, r = 2, q = 3`):
exhibits `cyclicRankAutomaton 6 2` achieving exact `rt = 9 = (6 - 2)^2 / 2 + (2 - 1)` while
satisfying the Rank Conjecture `rt(M) ≤ 16 = (6 - 2)^2` and `9 ≤ C_2(6) ≤ 16`. -/
theorem nonvacuity_witness_rank2_fin6 :
    ∃ A : Automaton (Fin 6),
      IsCernyType A.transitionMonoid ∧
      A.rank = 2 ∧
      A.resetThreshold = 9 ∧
      9 ≤ cernyFunction 2 6 ∧
      cernyFunction 2 6 ≤ 16 := by
  let A := cyclicRankAutomaton 6 2 (by omega) (by decide) (by omega)
  have hA := cyclicRankAutomaton_rank_and_resetThreshold 6 2 (by omega) (by decide) (by omega)
  have hlo := cernyFunction_lower_bound (n := 6) (r := 2) (by omega) (by decide) (by omega)
  have hup := cernyFunction_le_rankConjecture 2 6
  refine ⟨A, cyclicRankAutomaton_isCernyType 6 2 (by omega) (by decide) (by omega),
    hA.1, by simpa using hA.2, ?_, ?_⟩
  · exact (by decide : 9 ≤ (6 - 2) ^ 2 / 2 + (2 - 1)).trans hlo
  · exact hup.trans (by decide)

end NonVacuityWitnesses

end Papers.arxiv_2501_19166
