module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Breuer, Caroline J Klivans, "The
   Arboricity Polynomial", arXiv:2505.02822, https://arxiv.org/abs/2505.02822. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02822.ArboricityPoly
public import Papers.arxiv_2505_02822.Defs
public import Papers.arxiv_2505_02822.Examples
public import Papers.arxiv_2505_02822.Subdivision

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Valuativity of the Arboricity Polynomial

This module completes the formalization of Section 4.3 of Felix Breuer and
Caroline J. Klivans, *The Arboricity Polynomial* (`arXiv:2505.02822`), under standard Lean axioms.

Using the base-polytope subdivision `P(U_{2,4}) = P(M_1) ∪ P(M_2)` with `P(M_1) ∩ P(M_2) = P(M')`
from `Subdivision`, we establish the exact counting formulas and exact `arboricityPoly` formulas for
`Matroid.unif 2 4`, `matroidM1`, `matroidM2`, and `matroidMPrime` (via direct-sum multiplicativity
`M' ≅ U_{1,2} ⊕ U_{1,2}`), and prove that the arboricity polynomial is not valuative with respect to
matroid base polytopes at both the counting level (`k ≥ 2`) and the `ℤ[X]` polynomial level.

## Main declarations

- **Counting formulas**: `arboricityCount_unif_two_four_nat`, `arboricityCount_unif_two_four`,
  `arboricityCount_matroidMPrime_nat`, `arboricityCount_matroidMPrime`,
  `arboricityCount_matroidMPrime_expanded`, `arboricityCount_matroidM1_nat`,
  `arboricityCount_matroidM1`, `arboricityCount_matroidM2`.
- **Counting-level non-valuativity**: `arboricityCount_valuation_combination`,
  `arboricityCount_two_mul_M1_sub_MPrime`, `arboricityCount_not_valuative`,
  `arboricityCount_non_valuative_two`, `arboricityCount_non_valuative_three`.
- **Polynomial formulas and non-valuativity**: `arboricityPoly_unif_one_two`,
  `arboricityPoly_matroidMPrime`, `arboricityPoly_matroidMPrime_expanded`,
  `arboricityPoly_matroidM1`, `arboricityPoly_matroidM2`, `arboricityPoly_valuation_combination`,
  `arboricityPoly_two_mul_M1_sub_MPrime`, `arboricityPoly_not_valuative`,
  `arboricityPoly_not_valuative_two_mul`.

## Source correspondence

Corresponds to Section 4.3 (`\label{value}`, lines 654–685) of
`Arborarxiv.tex` (`arXiv:2505.02822`):
- $\mathcal{A}_{U_{2,4}}(t) = t^4 - 4t^2 + 3t$: `arboricityCount_unif_two_four`,
  `arboricityPoly_unif_two_four`.
- $\mathcal{A}_{M'}(t) = \mathcal{A}_{U_{1,2}}(t)^2 = (t^2 - t)^2 = t^4 - 2t^3 + t^2$:
  `arboricityPoly_unif_one_two`, `arboricityPoly_matroidMPrime`,
  `arboricityPoly_matroidMPrime_expanded`, `arboricityCount_matroidMPrime`,
  `arboricityCount_matroidMPrime_expanded`.
- $\mathcal{A}_{M_1}(t) = \mathcal{A}_{M_2}(t) = t^4 - t^3 - 2t^2 + 2t$:
  `arboricityPoly_matroidM1`, `arboricityPoly_matroidM2`, `arboricityCount_matroidM1`,
  `arboricityCount_matroidM2`.
- $2\mathcal{A}_{M_1}(t) - \mathcal{A}_{M'}(t) = t^4 - 5t^2 + 4t \ne \mathcal{A}_{U_{2,4}}(t)$:
  `arboricityPoly_valuation_combination`, `arboricityPoly_two_mul_M1_sub_MPrime`,
  `arboricityPoly_not_valuative`, `arboricityPoly_not_valuative_two_mul`,
  `arboricityCount_not_valuative`, `arboricityCount_non_valuative_two`,
  `arboricityCount_non_valuative_three`.

## Formalization Notes

None for Section 4.3.
-/

@[expose] public section

namespace Papers.arxiv_2505_02822

private lemma ncard_le_two_of_subset_pair {α : Type*} {S : Set α} {a b : α}
    (hS : S ⊆ {a, b}) : S.ncard ≤ 2 := by
  calc S.ncard ≤ ({a, b} : Set α).ncard := Set.ncard_le_ncard hS (Set.toFinite _)
    _ ≤ ({b} : Set α).ncard + 1 := Set.ncard_insert_le a {b}
    _ = 2 := by rw [Set.ncard_singleton]

private lemma mem_fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp

private lemma arboricityCount_eq_card_fin {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (k : ℕ) (P : (Fin n → Fin k) → Prop) [DecidablePred P]
    (hP : ∀ g : Fin n → Fin k, (∀ t : Fin k, M.Indep (g ⁻¹' {t})) ↔ P g) :
    arboricityCount M k = Fintype.card {g : Fin n → Fin k // P g} := by
  classical
  have himg : ∀ (g : Fin n → Fin k) (t : Fin k),
      {e | ∃ he : e ∈ M.E, (fun x : M.E ↦ g x.1) ⟨e, he⟩ = t} = g ⁻¹' {t} := by
    intro g t
    ext e
    simp [hE]
  let eqv : {g : M.E → Fin k // IsIndepCover M k g} ≃ {g : Fin n → Fin k // P g} :=
    { toFun := fun g ↦
        ⟨fun i ↦ g.1 ⟨i, hE ▸ Set.mem_univ i⟩,
          (hP _).mp fun t ↦ by
            have hg := (isIndepCover_iff.mp g.2) t
            have hset : {e | ∃ he : e ∈ M.E, g.1 ⟨e, he⟩ = t} =
                (fun i ↦ g.1 ⟨i, hE ▸ Set.mem_univ i⟩) ⁻¹' {t} := by
              ext e
              simp [hE]
            rwa [← hset]⟩
      invFun := fun g ↦
        ⟨fun e ↦ g.1 e.1,
          isIndepCover_iff.mpr fun t ↦ by
            rw [himg g.1 t]
            exact (hP g.1).mpr g.2 t⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun ⟨e, he⟩ ↦ rfl
      right_inv := fun g ↦ Subtype.ext <| funext fun i ↦ rfl }
  rw [arboricityCount_def, Nat.card_congr eqv, Nat.card_eq_fintype_card]

private lemma card_pair_ne (k : ℕ) :
    Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) := by
  classical
  have hdiag : Fintype.card {p : Fin k × Fin k // p.1 = p.2} = k := by
    let e : {p : Fin k × Fin k // p.1 = p.2} ≃ Fin k :=
      { toFun := fun p ↦ p.1.1
        invFun := fun a ↦ ⟨(a, a), rfl⟩
        left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h)
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr e, Fintype.card_fin]
  rw [Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p.1 = p.2), Fintype.card_prod,
    Fintype.card_fin, hdiag]
  conv_lhs => rhs; rw [← mul_one k]
  rw [← Nat.mul_sub_left_distrib]

private lemma card_ne_elem {k : ℕ} (a : Fin k) :
    Fintype.card {x : Fin k // x ≠ a} = k - 1 := by
  classical
  rw [Fintype.card_subtype_compl (fun x : Fin k ↦ x = a), Fintype.card_fin, Fintype.card_unique]

private lemma card_ne_two_elems {k : ℕ} {a b : Fin k} (hab : a ≠ b) :
    Fintype.card {x : Fin k // x ≠ a ∧ x ≠ b} = k - 2 := by
  classical
  let eqv : {x : Fin k // x ≠ a ∧ x ≠ b} ≃ {x : Fin k // ¬ (x = a ∨ x = b)} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by tauto
  rw [Fintype.card_congr eqv, Fintype.card_subtype_compl (fun x : Fin k ↦ x = a ∨ x = b),
    Fintype.card_fin]
  have heqv : {x : Fin k // x = a ∨ x = b} ≃ ({a, b} : Finset (Fin k)) :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2]⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_insert.mp x.2).imp_right Finset.mem_singleton.mp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_pair hab]

private lemma card_triple_ne_first (k : ℕ) :
    Fintype.card {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} =
      k * (k - 1) * (k - 1) := by
  classical
  let e : {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} ≃
      (Σ a : Fin k, {x : Fin k // x ≠ a} × {y : Fin k // y ≠ a}) :=
    { toFun := fun t ↦ ⟨t.1.1, ⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1.1, s.2.2.1), s.2.1.2, s.2.2.2⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have h1 : ∀ a : Fin k, Fintype.card {x : Fin k // x ≠ a} = k - 1 := card_ne_elem
  simp_rw [Fintype.card_prod, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_assoc]

private lemma card_triple_distinct (k : ℕ) :
    Fintype.card {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.1 ≠ t.2.2} =
      k * (k - 1) * (k - 2) := by
  classical
  let e : {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.1 ≠ t.2.2} ≃
      (Σ a : Fin k, Σ b : {x : Fin k // x ≠ a}, {y : Fin k // y ≠ a ∧ y ≠ b.1}) :=
    { toFun := fun t ↦ ⟨t.1.1, ⟨t.1.2.1, t.2.1⟩, ⟨t.1.2.2, t.2.2.1, t.2.2.2.symm⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1.1, s.2.2.1), s.2.1.2, s.2.2.2.1, s.2.2.2.2.symm⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [Fintype.card_sigma]
  have hinner : ∀ a : Fin k,
      (∑ b : {x : Fin k // x ≠ a}, Fintype.card {y : Fin k // y ≠ a ∧ y ≠ b.1}) =
        (k - 1) * (k - 2) := fun a ↦ by
    have hcongr : ∀ b : {x : Fin k // x ≠ a},
        Fintype.card {y : Fin k // y ≠ a ∧ y ≠ b.1} = k - 2 := fun b ↦ card_ne_two_elems b.2.symm
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, card_ne_elem a, smul_eq_mul]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

private lemma card_pair_ne_diag (k : ℕ) {a b : Fin k} (hab : a ≠ b) :
    Fintype.card {p : Fin k × Fin k // p ≠ (a, a) ∧ p ≠ (b, b)} = k ^ 2 - 2 := by
  classical
  let eqv : {p : Fin k × Fin k // p ≠ (a, a) ∧ p ≠ (b, b)} ≃
      {p : Fin k × Fin k // ¬ (p = (a, a) ∨ p = (b, b))} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by tauto
  rw [Fintype.card_congr eqv,
    Fintype.card_subtype_compl (fun p : Fin k × Fin k ↦ p = (a, a) ∨ p = (b, b)),
    Fintype.card_prod, Fintype.card_fin, ← sq]
  have hpab : (a, a) ≠ (b, b) := fun h ↦ hab (Prod.mk.inj h).1
  have heqv : {p : Fin k × Fin k // p = (a, a) ∨ p = (b, b)} ≃
      ({(a, a), (b, b)} : Finset (Fin k × Fin k)) :=
    { toFun := fun p ↦ ⟨p.1, by simp [p.2]⟩
      invFun := fun p ↦ ⟨p.1, (Finset.mem_insert.mp p.2).imp_right Finset.mem_singleton.mp⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr heqv, Fintype.card_coe, Finset.card_pair hpab]

/-! ### 1. Exact Counting Formulas -/

/-- Exact natural-number count of `k`-part independent covers of `Matroid.unif 2 4`. -/
theorem arboricityCount_unif_two_four_nat (k : ℕ) :
    arboricityCount (Matroid.unif 2 4) k = k * (k - 1) * (k - 1) + k * (k - 1) * (k ^ 2 - 2) := by
  classical
  let P : (Fin 4 → Fin k) → Prop := fun g ↦
    (g 0 = g 1 → g 2 ≠ g 0 ∧ g 3 ≠ g 0) ∧
      (g 0 ≠ g 1 → ¬ (g 2 = g 0 ∧ g 3 = g 0) ∧ ¬ (g 2 = g 1 ∧ g 3 = g 1))
  have hP : ∀ g : Fin 4 → Fin k, (∀ t : Fin k, (Matroid.unif 2 4).Indep (g ⁻¹' {t})) ↔ P g := by
    intro g
    constructor
    · intro hg
      have hcard : ∀ t : Fin k, (g ⁻¹' {t}).ncard ≤ 2 := fun t ↦ by
        have hi := hg t
        rw [Matroid.unif_indep_iff, ← (Set.toFinite _).cast_ncard_eq] at hi
        exact Nat.cast_le.mp hi
      refine ⟨fun h01 ↦ ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩, fun _ ↦ ⟨fun ⟨h2, h3⟩ ↦ ?_, fun ⟨h2, h3⟩ ↦ ?_⟩⟩
      · have hsub : {0, 1, 2} ⊆ g ⁻¹' {g 0} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h01, h2]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcard (g 0))
        have h3c : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
      · have hsub : {0, 1, 3} ⊆ g ⁻¹' {g 0} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h01, h3]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcard (g 0))
        have h3c : ({0, 1, 3} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
      · have hsub : {0, 2, 3} ⊆ g ⁻¹' {g 0} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h2, h3]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcard (g 0))
        have h3c : ({0, 2, 3} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
      · have hsub : {1, 2, 3} ⊆ g ⁻¹' {g 1} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h2, h3]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (hcard (g 1))
        have h3c : ({1, 2, 3} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
    · intro ⟨h1, h2⟩ t
      apply unif_two_four_indep_of_ncard_le_two
      by_cases ht0 : g 0 = t <;> by_cases ht1 : g 1 = t
      · have h01 : g 0 = g 1 := ht0.trans ht1.symm
        obtain ⟨h20, h30⟩ := h1 h01
        refine ncard_le_two_of_subset_pair (a := 0) (b := 1) fun e he ↦ ?_
        rw [Set.mem_preimage, Set.mem_singleton_iff] at he
        rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact (h20 (he.trans ht0.symm)).elim
        · exact (h30 (he.trans ht0.symm)).elim
      · have h01 : g 0 ≠ g 1 := fun h ↦ ht1 (h ▸ ht0)
        have hnot := (h2 h01).1
        by_cases ht2 : g 2 = t
        · have ht3 : g 3 ≠ t := fun h3 ↦ hnot ⟨ht2.trans ht0.symm, h3.trans ht0.symm⟩
          refine ncard_le_two_of_subset_pair (a := 0) (b := 2) fun e he ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
          · simp
          · exact (ht1 he).elim
          · simp
          · exact (ht3 he).elim
        · refine ncard_le_two_of_subset_pair (a := 0) (b := 3) fun e he ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
          · simp
          · exact (ht1 he).elim
          · exact (ht2 he).elim
          · simp
      · have h01 : g 0 ≠ g 1 := fun h ↦ ht0 (h.trans ht1)
        have hnot := (h2 h01).2
        by_cases ht2 : g 2 = t
        · have ht3 : g 3 ≠ t := fun h3 ↦ hnot ⟨ht2.trans ht1.symm, h3.trans ht1.symm⟩
          refine ncard_le_two_of_subset_pair (a := 1) (b := 2) fun e he ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
          · exact (ht0 he).elim
          · simp
          · simp
          · exact (ht3 he).elim
        · refine ncard_le_two_of_subset_pair (a := 1) (b := 3) fun e he ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
          · exact (ht0 he).elim
          · simp
          · exact (ht2 he).elim
          · simp
      · refine ncard_le_two_of_subset_pair (a := 2) (b := 3) fun e he ↦ ?_
        rw [Set.mem_preimage, Set.mem_singleton_iff] at he
        rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
        · exact (ht0 he).elim
        · exact (ht1 he).elim
        · simp
        · simp
  rw [arboricityCount_eq_card_fin (Matroid.unif 2 4) (Matroid.unif_ground 2 4) k P hP]
  let eqv : {g : Fin 4 → Fin k // P g} ≃
      {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1} ⊕
        (Σ p : {p : Fin k × Fin k // p.1 ≠ p.2},
          {q : Fin k × Fin k // q ≠ (p.1.1, p.1.1) ∧ q ≠ (p.1.2, p.1.2)}) :=
    { toFun := fun g ↦
        if h : g.1 0 = g.1 1 then
          Sum.inl ⟨(g.1 0, g.1 2, g.1 3), g.2.1 h⟩
        else
          Sum.inr ⟨⟨(g.1 0, g.1 1), h⟩, ⟨(g.1 2, g.1 3),
            fun h0 ↦ (g.2.2 h).1 ⟨congr_arg Prod.fst h0, congr_arg Prod.snd h0⟩,
            fun h1 ↦ (g.2.2 h).2 ⟨congr_arg Prod.fst h1, congr_arg Prod.snd h1⟩⟩⟩
      invFun
        | Sum.inl t =>
          ⟨fun i ↦ match i with | 0 => t.1.1 | 1 => t.1.1 | 2 => t.1.2.1 | 3 => t.1.2.2,
            fun _ ↦ t.2, fun h ↦ absurd rfl h⟩
        | Sum.inr s =>
          ⟨fun i ↦ match i with | 0 => s.1.1.1 | 1 => s.1.1.2 | 2 => s.2.1.1 | 3 => s.2.1.2,
            fun h ↦ absurd h s.1.2,
            fun _ ↦ ⟨fun ⟨h0a, h0b⟩ ↦ s.2.2.1 (Prod.ext h0a h0b),
              fun ⟨h1a, h1b⟩ ↦ s.2.2.2 (Prod.ext h1a h1b)⟩⟩
      left_inv := fun g ↦ by
        by_cases h : g.1 0 = g.1 1
        · simp only [h, ↓reduceDIte]
          ext i
          fin_cases i <;> simp [h]
        · simp only [h, ↓reduceDIte]
          ext i
          fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with t | ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
        · simp
        · simp [hp] }
  rw [Fintype.card_congr eqv, Fintype.card_sum, card_triple_ne_first k, Fintype.card_sigma]
  congr 1
  have hsig : ∀ p : {p : Fin k × Fin k // p.1 ≠ p.2},
      Fintype.card {q : Fin k × Fin k // q ≠ (p.1.1, p.1.1) ∧ q ≠ (p.1.2, p.1.2)} = k ^ 2 - 2 :=
    fun p ↦ card_pair_ne_diag k p.2
  simp_rw [hsig, Finset.sum_const, Finset.card_univ, card_pair_ne k, smul_eq_mul]

/-- Exact polynomial-evaluation formula for `arboricityCount (Matroid.unif 2 4) k`:
`k ^ 4 - 4 * k ^ 2 + 3 * k`. -/
theorem arboricityCount_unif_two_four (k : ℕ) :
    (arboricityCount (Matroid.unif 2 4) k : ℤ) = (k : ℤ) ^ 4 - 4 * (k : ℤ) ^ 2 + 3 * (k : ℤ) := by
  rw [arboricityCount_unif_two_four_nat]
  rcases k with _ | _ | m
  · simp
  · simp
  · have h2 : 2 ≤ (m + 2) ^ 2 := by
      have : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring
      omega
    push_cast [Nat.cast_sub (by omega : 1 ≤ m + 2), Nat.cast_sub h2]
    ring

/-- Exact natural-number count of `k`-part independent covers of `matroidMPrime`. -/
theorem arboricityCount_matroidMPrime_nat (k : ℕ) :
    arboricityCount matroidMPrime k = (k * (k - 1)) ^ 2 := by
  classical
  let P : (Fin 4 → Fin k) → Prop := fun g ↦ g 0 ≠ g 1 ∧ g 2 ≠ g 3
  have hP : ∀ g : Fin 4 → Fin k, (∀ t : Fin k, matroidMPrime.Indep (g ⁻¹' {t})) ↔ P g := by
    intro g
    constructor
    · intro hg
      refine ⟨fun h01 ↦ ?_, fun h23 ↦ ?_⟩
      · have h1 := (matroidMPrime_indep_iff.mp (hg (g 0))).1
        have hsub : {0, 1} ⊆ g ⁻¹' {g 0} ∩ {0, 1} :=
          Set.pair_subset ⟨rfl, by simp⟩ ⟨h01.symm, by simp⟩
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h1
        rw [Set.ncard_pair (by decide : (0 : Fin 4) ≠ 1)] at hc
        omega
      · have h2 := (matroidMPrime_indep_iff.mp (hg (g 2))).2
        have hsub : {2, 3} ⊆ g ⁻¹' {g 2} ∩ {2, 3} :=
          Set.pair_subset ⟨rfl, by simp⟩ ⟨h23.symm, by simp⟩
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h2
        rw [Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)] at hc
        omega
    · rintro ⟨h01, h23⟩ t
      rw [matroidMPrime_indep_iff]
      refine ⟨?_, ?_⟩
      · have hsub : g ⁻¹' {t} ∩ {0, 1} ⊆ {if g 0 = t then 0 else 1} := fun e ⟨he, he01⟩ ↦ by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases Set.mem_insert_iff.mp he01 with rfl | he1
          · simp [he]
          · have he1' : e = 1 := Set.mem_singleton_iff.mp he1
            subst he1'
            split_ifs with h0
            · exact absurd (h0.trans he.symm) h01
            · rfl
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
      · have hsub : g ⁻¹' {t} ∩ {2, 3} ⊆ {if g 2 = t then 2 else 3} := fun e ⟨he, he23⟩ ↦ by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases Set.mem_insert_iff.mp he23 with rfl | he3
          · simp [he]
          · have he3' : e = 3 := Set.mem_singleton_iff.mp he3
            subst he3'
            split_ifs with h2
            · exact absurd (h2.trans he.symm) h23
            · rfl
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
  rw [arboricityCount_eq_card_fin matroidMPrime matroidMPrime_ground k P hP]
  let eqv : {g : Fin 4 → Fin k // P g} ≃
      {p : Fin k × Fin k // p.1 ≠ p.2} × {q : Fin k × Fin k // q.1 ≠ q.2} :=
    { toFun := fun g ↦ (⟨(g.1 0, g.1 1), g.2.1⟩, ⟨(g.1 2, g.1 3), g.2.2⟩)
      invFun := fun pq ↦
        ⟨fun i ↦ match i with | 0 => pq.1.1.1 | 1 => pq.1.1.2 | 2 => pq.2.1.1 | 3 => pq.2.1.2,
          pq.1.2, pq.2.2⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_prod, card_pair_ne k, sq]

/-- Exact polynomial-evaluation formula for `arboricityCount matroidMPrime k`:
`((k : ℤ) ^ 2 - k) ^ 2`. -/
theorem arboricityCount_matroidMPrime (k : ℕ) :
    (arboricityCount matroidMPrime k : ℤ) = ((k : ℤ) ^ 2 - (k : ℤ)) ^ 2 := by
  rw [arboricityCount_matroidMPrime_nat]
  cases k with
  | zero => simp
  | succ m =>
    push_cast
    ring

/-- Expanded polynomial form for `arboricityCount matroidMPrime k`:
`k ^ 4 - 2 * k ^ 3 + k ^ 2`. -/
theorem arboricityCount_matroidMPrime_expanded (k : ℕ) :
    (arboricityCount matroidMPrime k : ℤ) =
      (k : ℤ) ^ 4 - 2 * (k : ℤ) ^ 3 + (k : ℤ) ^ 2 := by
  rw [arboricityCount_matroidMPrime]
  ring

/-- Exact natural-number count of `k`-part independent covers of `matroidM1`. -/
theorem arboricityCount_matroidM1_nat (k : ℕ) :
    arboricityCount matroidM1 k = k * (k - 1) * (k - 2) + (k * (k - 1)) ^ 2 := by
  classical
  let P : (Fin 4 → Fin k) → Prop := fun g ↦ g 2 ≠ g 3 ∧ (g 0 = g 1 → g 2 ≠ g 0 ∧ g 3 ≠ g 0)
  have hP : ∀ g : Fin 4 → Fin k, (∀ t : Fin k, matroidM1.Indep (g ⁻¹' {t})) ↔ P g := by
    intro g
    constructor
    · intro hg
      refine ⟨fun h23 ↦ ?_, fun h01 ↦ ⟨fun h2 ↦ ?_, fun h3 ↦ ?_⟩⟩
      · have h := matroidM1_indep_iff.mp (hg (g 2))
        have hsub : {2, 3} ⊆ g ⁻¹' {g 2} := Set.pair_subset rfl h23.symm
        exact h.2 (Set.eq_of_subset_of_ncard_le hsub
          (by rw [Set.ncard_pair (by decide : (2 : Fin 4) ≠ 3)]; exact h.1) (Set.toFinite _)).symm
      · have h := (matroidM1_indep_iff.mp (hg (g 0))).1
        have hsub : {0, 1, 2} ⊆ g ⁻¹' {g 0} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h01, h2]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h
        have h3c : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
      · have h := (matroidM1_indep_iff.mp (hg (g 0))).1
        have hsub : {0, 1, 3} ⊆ g ⁻¹' {g 0} := by
          intro e he
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
          rcases he with rfl | rfl | rfl <;> simp [h01, h3]
        have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans h
        have h3c : ({0, 1, 3} : Set (Fin 4)).ncard = 3 := by
          rw [Set.ncard_insert_of_notMem (by decide), Set.ncard_pair (by decide)]
        omega
    · rintro ⟨h23, h01⟩ t
      rw [matroidM1_indep_iff]
      refine ⟨?_, fun heq ↦ ?_⟩
      · by_cases heq01 : g 0 = g 1
        · obtain ⟨h20, h30⟩ := h01 heq01
          by_cases ht0 : g 0 = t
          · refine ncard_le_two_of_subset_pair (a := 0) (b := 1) fun e he ↦ ?_
            rw [Set.mem_preimage, Set.mem_singleton_iff] at he
            rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact (h20 (he.trans ht0.symm)).elim
            · exact (h30 (he.trans ht0.symm)).elim
          · refine ncard_le_two_of_subset_pair (a := 2) (b := 3) fun e he ↦ ?_
            rw [Set.mem_preimage, Set.mem_singleton_iff] at he
            rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
            · exact (ht0 he).elim
            · exact (ht0 (heq01.trans he)).elim
            · simp
            · simp
        · refine ncard_le_two_of_subset_pair
            (a := if g 0 = t then 0 else 1) (b := if g 2 = t then 2 else 3) fun e he ↦ ?_
          rw [Set.mem_preimage, Set.mem_singleton_iff] at he
          rcases mem_fin4_cases e with rfl | rfl | rfl | rfl
          · simp [he]
          · by_cases h0 : g 0 = t
            · exact absurd (h0.trans he.symm) heq01
            · simp [h0]
          · simp [he]
          · by_cases h2 : g 2 = t
            · exact absurd (h2.trans he.symm) h23
            · simp [h2]
      · have h2mem : (2 : Fin 4) ∈ g ⁻¹' {t} := heq ▸ Set.mem_insert _ _
        have h3mem : (3 : Fin 4) ∈ g ⁻¹' {t} := heq ▸ Set.mem_insert_of_mem _ rfl
        exact h23 (h2mem.trans h3mem.symm)
  rw [arboricityCount_eq_card_fin matroidM1 matroidM1_ground k P hP]
  let eqv : {g : Fin 4 → Fin k // P g} ≃
      {t : Fin k × Fin k × Fin k // t.2.1 ≠ t.1 ∧ t.2.2 ≠ t.1 ∧ t.2.1 ≠ t.2.2} ⊕
        ({p : Fin k × Fin k // p.1 ≠ p.2} × {q : Fin k × Fin k // q.1 ≠ q.2}) :=
    { toFun := fun g ↦
        if h : g.1 0 = g.1 1 then
          Sum.inl ⟨(g.1 0, g.1 2, g.1 3), (g.2.2 h).1, (g.2.2 h).2, g.2.1⟩
        else
          Sum.inr (⟨(g.1 0, g.1 1), h⟩, ⟨(g.1 2, g.1 3), g.2.1⟩)
      invFun
        | Sum.inl t =>
          ⟨fun i ↦ match i with | 0 => t.1.1 | 1 => t.1.1 | 2 => t.1.2.1 | 3 => t.1.2.2,
            t.2.2.2, fun _ ↦ ⟨t.2.1, t.2.2.1⟩⟩
        | Sum.inr pq =>
          ⟨fun i ↦ match i with | 0 => pq.1.1.1 | 1 => pq.1.1.2 | 2 => pq.2.1.1 | 3 => pq.2.1.2,
            pq.2.2, fun h ↦ absurd h pq.1.2⟩
      left_inv := fun g ↦ by
        by_cases h : g.1 0 = g.1 1
        · simp only [h, ↓reduceDIte]
          ext i
          fin_cases i <;> simp [h]
        · simp only [h, ↓reduceDIte]
          ext i
          fin_cases i <;> rfl
      right_inv := fun s ↦ by
        rcases s with t | ⟨⟨p, hp⟩, q⟩
        · simp
        · simp [hp] }
  rw [Fintype.card_congr eqv, Fintype.card_sum, card_triple_distinct k, Fintype.card_prod,
    card_pair_ne k, sq]

/-- Exact polynomial-evaluation formula for `arboricityCount matroidM1 k`:
`k ^ 4 - k ^ 3 - 2 * k ^ 2 + 2 * k`. -/
theorem arboricityCount_matroidM1 (k : ℕ) :
    (arboricityCount matroidM1 k : ℤ) =
      (k : ℤ) ^ 4 - (k : ℤ) ^ 3 - 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
  rw [arboricityCount_matroidM1_nat]
  rcases k with _ | _ | m
  · simp
  · simp
  · push_cast [Nat.cast_sub (by omega : 1 ≤ m + 2), Nat.cast_sub (by omega : 2 ≤ m + 2)]
    ring

/-- Exact polynomial-evaluation formula for `arboricityCount matroidM2 k`, equal to that of
`matroidM1` by isomorphism invariance. -/
theorem arboricityCount_matroidM2 (k : ℕ) :
    (arboricityCount matroidM2 k : ℤ) =
      (k : ℤ) ^ 4 - (k : ℤ) ^ 3 - 2 * (k : ℤ) ^ 2 + 2 * (k : ℤ) := by
  rw [← IsIso.arboricityCount_eq matroidM1_isIso_matroidM2 k, arboricityCount_matroidM1]

/-! ### 2. Counting-Level Non-Valuativity -/

/-- Alternating sum of arboricity counts across the octahedron subdivision
`M_1 ∪ M_2` over `M' = M_1 ∩ M_2`. -/
theorem arboricityCount_valuation_combination (k : ℕ) :
    (arboricityCount matroidM1 k : ℤ) + (arboricityCount matroidM2 k : ℤ) -
        (arboricityCount matroidMPrime k : ℤ) =
      (k : ℤ) ^ 4 - 5 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
  rw [arboricityCount_matroidM1, arboricityCount_matroidM2, arboricityCount_matroidMPrime_expanded]
  ring

/-- Two-pyramid form of the alternating sum: `2 * A_{M_1}(k) - A_{M'}(k) = k^4 - 5k^2 + 4k`. -/
theorem arboricityCount_two_mul_M1_sub_MPrime (k : ℕ) :
    2 * (arboricityCount matroidM1 k : ℤ) - (arboricityCount matroidMPrime k : ℤ) =
      (k : ℤ) ^ 4 - 5 * (k : ℤ) ^ 2 + 4 * (k : ℤ) := by
  rw [arboricityCount_matroidM1, arboricityCount_matroidMPrime_expanded]
  ring

/-- **Counting-level non-valuativity**: for every `k ≥ 2`, the inclusion-exclusion alternating sum
across the base-polytope subdivision `P(U_{2,4}) = P(M_1) ∪ P(M_2)` with `P(M_1) ∩ P(M_2) = P(M')`
strictly differs from `arboricityCount (Matroid.unif 2 4) k` (by `k * (k - 1) ≥ 2`). -/
theorem arboricityCount_not_valuative {k : ℕ} (hk : 2 ≤ k) :
    (arboricityCount (Matroid.unif 2 4) k : ℤ) ≠
      (arboricityCount matroidM1 k : ℤ) + (arboricityCount matroidM2 k : ℤ) -
        (arboricityCount matroidMPrime k : ℤ) := by
  rw [arboricityCount_unif_two_four, arboricityCount_valuation_combination]
  intro h
  have hdiff : ((k : ℤ) ^ 2 - (k : ℤ)) = 0 := by linarith
  have hkZ : (2 : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hk
  nlinarith

/-- Explicit counting-level non-valuativity witness at `k = 2`: `6 ≠ 4 + 4 - 4`. -/
theorem arboricityCount_non_valuative_two :
    arboricityCount (Matroid.unif 2 4) 2 = 6 ∧
      arboricityCount matroidM1 2 = 4 ∧
      arboricityCount matroidM2 2 = 4 ∧
      arboricityCount matroidMPrime 2 = 4 ∧
      (arboricityCount (Matroid.unif 2 4) 2 : ℤ) ≠
        (arboricityCount matroidM1 2 : ℤ) + (arboricityCount matroidM2 2 : ℤ) -
          (arboricityCount matroidMPrime 2 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, arboricityCount_not_valuative (by omega)⟩
  · exact_mod_cast (by norm_num [arboricityCount_unif_two_four 2] :
      (arboricityCount (Matroid.unif 2 4) 2 : ℤ) = (6 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidM1 2] :
      (arboricityCount matroidM1 2 : ℤ) = (4 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidM2 2] :
      (arboricityCount matroidM2 2 : ℤ) = (4 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidMPrime 2] :
      (arboricityCount matroidMPrime 2 : ℤ) = (4 : ℕ))

/-- Explicit counting-level non-valuativity witness at `k = 3`: `54 ≠ 42 + 42 - 36 = 48`. -/
theorem arboricityCount_non_valuative_three :
    arboricityCount (Matroid.unif 2 4) 3 = 54 ∧
      arboricityCount matroidM1 3 = 42 ∧
      arboricityCount matroidM2 3 = 42 ∧
      arboricityCount matroidMPrime 3 = 36 ∧
      (arboricityCount (Matroid.unif 2 4) 3 : ℤ) ≠
        (arboricityCount matroidM1 3 : ℤ) + (arboricityCount matroidM2 3 : ℤ) -
          (arboricityCount matroidMPrime 3 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, arboricityCount_not_valuative (by omega)⟩
  · exact_mod_cast (by norm_num [arboricityCount_unif_two_four 3] :
      (arboricityCount (Matroid.unif 2 4) 3 : ℤ) = (54 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidM1 3] :
      (arboricityCount matroidM1 3 : ℤ) = (42 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidM2 3] :
      (arboricityCount matroidM2 3 : ℤ) = (42 : ℕ))
  · exact_mod_cast (by norm_num [arboricityCount_matroidMPrime 3] :
      (arboricityCount matroidMPrime 3 : ℤ) = (36 : ℕ))

/-! ### 3. Polynomial-Level Non-Valuativity -/

/-- Exact arboricity polynomial of `Matroid.unif 1 2`: `X ^ 2 - X`. -/
theorem arboricityPoly_unif_one_two :
    arboricityPoly (Matroid.unif 1 2) = Polynomial.X ^ 2 - Polynomial.X := by
  refine (eq_arboricityPoly_of_eval_natCast (Matroid.unif 1 2)
    (Polynomial.X ^ 2 - Polynomial.X) fun k ↦ ?_).symm
  classical
  let P : (Fin 2 → Fin k) → Prop := fun g ↦ g 0 ≠ g 1
  have hP : ∀ g : Fin 2 → Fin k,
      (∀ t : Fin k, (Matroid.unif 1 2).Indep (g ⁻¹' {t})) ↔ P g := by
    intro g
    constructor
    · intro hg h01
      have hi := hg (g 0)
      rw [Matroid.unif_indep_iff, ← (Set.toFinite _).cast_ncard_eq] at hi
      have hle : (g ⁻¹' {g 0}).ncard ≤ 1 := Nat.cast_le.mp hi
      have hsub : ({0, 1} : Set (Fin 2)) ⊆ g ⁻¹' {g 0} :=
        Set.pair_subset rfl h01.symm
      have hc := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle
      rw [Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)] at hc
      omega
    · intro h01 t
      rw [Matroid.unif_indep_iff, ← (Set.toFinite _).cast_ncard_eq]
      refine Nat.cast_le.mpr ?_
      have hsub : g ⁻¹' {t} ⊆ {if g 0 = t then 0 else 1} := fun e he ↦ by
        rw [Set.mem_preimage, Set.mem_singleton_iff] at he
        fin_cases e
        · change g 0 = t at he
          simp [he]
        · change g 1 = t at he
          simp only [Set.mem_singleton_iff]
          split_ifs with h0
          · exact absurd (h0.trans he.symm) h01
          · rfl
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_singleton _).le
  have hcount : arboricityCount (Matroid.unif 1 2) k = k * (k - 1) := by
    rw [arboricityCount_eq_card_fin (Matroid.unif 1 2) (Matroid.unif_ground 1 2) k P hP]
    let eqv : {g : Fin 2 → Fin k // P g} ≃ {p : Fin k × Fin k // p.1 ≠ p.2} :=
      { toFun := fun g ↦ ⟨(g.1 0, g.1 1), g.2⟩
        invFun := fun p ↦ ⟨fun i ↦ match i with | 0 => p.1.1 | 1 => p.1.2, p.2⟩
        left_inv := fun g ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Fintype.card_congr eqv, card_pair_ne]
  rw [hcount]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
  cases k with
  | zero => simp
  | succ m =>
    push_cast
    ring

/-- Exact arboricity polynomial of `matroidMPrime`, proved via isomorphism with
`U_{1,2} ⊕ U_{1,2}` and direct-sum multiplicativity: `(X ^ 2 - X) ^ 2`. -/
theorem arboricityPoly_matroidMPrime :
    arboricityPoly matroidMPrime = (Polynomial.X ^ 2 - Polynomial.X) ^ 2 := by
  rw [IsIso.arboricityPoly_eq matroidMPrime_isIso_unif_sum, arboricityPoly_sum,
    arboricityPoly_unif_one_two, ← sq]

/-- Expanded arboricity polynomial of `matroidMPrime`: `X ^ 4 - 2 * X ^ 3 + X ^ 2`. -/
theorem arboricityPoly_matroidMPrime_expanded :
    arboricityPoly matroidMPrime =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 + Polynomial.X ^ 2 := by
  rw [arboricityPoly_matroidMPrime]
  ring

/-- Exact arboricity polynomial of `matroidM1`: `X ^ 4 - X ^ 3 - 2 * X ^ 2 + 2 * X`. -/
theorem arboricityPoly_matroidM1 :
    arboricityPoly matroidM1 =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  refine (eq_arboricityPoly_of_eval_natCast matroidM1
    (Polynomial.X ^ 4 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X)
    fun k ↦ ?_).symm
  rw [arboricityCount_matroidM1]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]

/-- Exact arboricity polynomial of `matroidM2`: `X ^ 4 - X ^ 3 - 2 * X ^ 2 + 2 * X`. -/
theorem arboricityPoly_matroidM2 :
    arboricityPoly matroidM2 =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + 2 * Polynomial.X := by
  rw [← IsIso.arboricityPoly_eq matroidM1_isIso_matroidM2, arboricityPoly_matroidM1]

/-- Alternating sum of arboricity polynomials across the octahedron subdivision
`M_1 ∪ M_2` over `M' = M_1 ∩ M_2`: `X ^ 4 - 5 * X ^ 2 + 4 * X`. -/
theorem arboricityPoly_valuation_combination :
    arboricityPoly matroidM1 + arboricityPoly matroidM2 - arboricityPoly matroidMPrime =
      Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
  rw [arboricityPoly_matroidM1, arboricityPoly_matroidM2, arboricityPoly_matroidMPrime_expanded]
  ring

/-- Two-pyramid form of the alternating polynomial sum:
`2 * A_{M_1} - A_{M'} = X ^ 4 - 5 * X ^ 2 + 4 * X`. -/
theorem arboricityPoly_two_mul_M1_sub_MPrime :
    2 * arboricityPoly matroidM1 - arboricityPoly matroidMPrime =
      Polynomial.X ^ 4 - 5 * Polynomial.X ^ 2 + 4 * Polynomial.X := by
  rw [arboricityPoly_matroidM1, arboricityPoly_matroidMPrime_expanded]
  ring

/-- **Polynomial-level non-valuativity**: the arboricity polynomial is not valuative on the
matroid base polytope subdivision `P(U_{2,4}) = P(M_1) ∪ P(M_2)` with `P(M_1) ∩ P(M_2) = P(M')`. -/
theorem arboricityPoly_not_valuative :
    arboricityPoly (Matroid.unif 2 4) ≠
      arboricityPoly matroidM1 + arboricityPoly matroidM2 - arboricityPoly matroidMPrime := by
  rw [arboricityPoly_unif_two_four, arboricityPoly_valuation_combination]
  intro heq
  have heval := congrArg (fun p : Polynomial ℤ ↦ p.eval 2) heq
  norm_num at heval

/-- **Polynomial-level non-valuativity (symmetric pyramid form)**:
`A_{U_{2,4}} ≠ 2 * A_{M_1} - A_{M'}`. -/
theorem arboricityPoly_not_valuative_two_mul :
    arboricityPoly (Matroid.unif 2 4) ≠
      2 * arboricityPoly matroidM1 - arboricityPoly matroidMPrime := by
  rw [arboricityPoly_unif_two_four, arboricityPoly_two_mul_M1_sub_MPrime]
  intro heq
  have heval := congrArg (fun p : Polynomial ℤ ↦ p.eval 2) heq
  norm_num at heval

end Papers.arxiv_2505_02822

end
