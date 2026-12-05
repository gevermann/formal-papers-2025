module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark L. Lewis, Andrew Summers, "On the
   Number of Disconnected Character Degree Graphs Satisfying Pálfy's Inequality",
   arXiv:2504.01158, https://arxiv.org/abs/2504.01158. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Lattice.Nat
public import Papers.arxiv_2504_01158.CharacterDegreeGraph

import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Nat

/-!
# Counting Disconnected Two-Component Graphs Satisfying Pálfy's Inequality

This module formalizes the main theorems from Section 1 (, Main Result) and Section 2
(, Lemma 1, Lemma 2, and Main Result) of Lewis and Summers (`arXiv:2504.01158`).

We formalize:
1. The finite set of ordered component-size pairs `twoComponentSizePairs n` (`1 \le a \le b`,
   `a + b = n`) and the graph-realized set `realizedTwoComponentSizePairs n` of unordered component
   sizes of disconnected two-component graphs of order `n`, proving Lemma 1 (`n / 2 = \lfloor n /
   2 \rfloor`) via the odd/even parity proof and two-clique graph realization `twoCliqueGraph a b`.
2. The filtered set `palfyComponentSizePairs n` satisfying Pálfy's inequality (`b \ge 2^a - 1`),
   its threshold `palfyThreshold \alpha = 2^\alpha + \alpha - 1`, and the repaired counting
   function `palfyComponentCount n = \sup \{\alpha \in \mathbb{Z}^+ : n \ge 2^\alpha + \alpha - 1\}`
   (Lemma 2, repaired from the `+ 1` sign typo in the display of `MainPaper.tex` L79).
3. The main theorem (both in `c(n)` form and realized graph-order form): for every positive integer
   `\alpha \ge 1`, there are exactly `2^\alpha + 1` graph orders `n \ge 2` satisfying
   `c(n) = \alpha`.

## Main declarations

* `Papers.arxiv_2504_01158.twoComponentSizePairs`: ordered pairs `(a, b)` with `1 \le a \le b`
  and `a + b = n`.
* `Papers.arxiv_2504_01158.twoCliqueGraph`: the disjoint union `K_a \sqcup K_b` on `Fin (a + b)`.
* `Papers.arxiv_2504_01158.realizedTwoComponentSizePairs`: unordered component-size pairs
  `Sym2 ℕ` realized by two-component simple graphs on `Fin n`.
* `Papers.arxiv_2504_01158.card_twoComponentSizePairs_eq_floor`,
  `Papers.arxiv_2504_01158.ncard_realizedTwoComponentSizePairs`, and
  `Papers.arxiv_2504_01158.lemma_one_realizedTwoComponentSizePairs`: Lemma 1
  (`\lfloor n / 2 \rfloor`).
* `Papers.arxiv_2504_01158.palfyComponentSizePairs` and
  `Papers.arxiv_2504_01158.palfyComponentCount`: component pairs satisfying Pálfy's inequality
  and the counting function `c(n)`.
* `Papers.arxiv_2504_01158.card_palfyComponentSizePairs` and
  `Papers.arxiv_2504_01158.ncard_realizedPalfyComponentSizePairs`: Lemma 2 (repaired).
* `Papers.arxiv_2504_01158.ncard_setOf_palfyComponentCount_eq` and
  `Papers.arxiv_2504_01158.ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq`: Main Result
  (`2^\alpha + 1` orders).

## Source correspondence

* `MainPaper.tex`:
  - L52-L54 (`Main Result`, Introduction): `ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq`,
    `ncard_setOf_card_palfyComponentSizePairs_eq`.
  - L66-L74 (`Lemma 1`): `card_twoComponentSizePairs`, `card_twoComponentSizePairs_eq_floor`,
    `lemma_one_realizedTwoComponentSizePairs`.
  - L78-L84 (`Lemma 2`, repaired): `palfyComponentCount`, `card_palfyComponentSizePairs`,
    `ncard_realizedPalfyComponentSizePairs`.
  - L86: `palfyComponentSizePairs_image_swap_eq`.
  - L88-L106 (`Main Result`, Section 2): `isLeast_palfyComponentCount_eq`,
    `setOf_palfyComponentCount_eq_Ico`, `ncard_setOf_palfyComponentCount_eq`.

## Formalization Notes

* `MainPaper.tex` L79 (`Lemma 2` display) writes `2^\alpha + \alpha + 1` in place of
  `2^\alpha + \alpha - 1` (contradicting its own derivation at L82, the main proof at L98, Table 1,
  and Table 2). `palfyComponentCount` formalizes the repaired formula `2^\alpha + \alpha - 1`; see
  `CalculationsAndErrata.lean` for disproofs of the literal `+ 1` display at `n = 2` and `n = 5`.
* `MainPaper.tex` L93 repeats the typo `n = 2^\alpha + \alpha + 1` for minimal `n` with
  `c(n) = \alpha`; `isLeast_palfyComponentCount_eq` proves the true minimum is
  `2^\alpha + \alpha - 1`.
-/

public section

namespace Papers.arxiv_2504_01158

section TwoComponentPairs

/-- The finite set of ordered component-size pairs `(a, b)` with `1 ≤ a ≤ b` and `a + b = n` for
a two-component graph of order `n`. -/
def twoComponentSizePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p ↦ p.1 ≤ p.2 ∧ p.1 + p.2 = n)

/-- Definitional expansion of `twoComponentSizePairs`. -/
theorem twoComponentSizePairs_def (n : ℕ) :
    twoComponentSizePairs n =
      ((Finset.Icc 1 n) ×ˢ (Finset.Icc 1 n)).filter (fun p ↦ p.1 ≤ p.2 ∧ p.1 + p.2 = n) :=
  (rfl)

/-- Membership characterization of `twoComponentSizePairs`. -/
@[simp]
theorem mem_twoComponentSizePairs_iff {n a b : ℕ} :
    (a, b) ∈ twoComponentSizePairs n ↔ 1 ≤ a ∧ a ≤ b ∧ a + b = n := by
  rw [twoComponentSizePairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha, _⟩, _⟩, hle, hsum⟩
    exact ⟨ha, hle, hsum⟩
  · rintro ⟨ha, hle, hsum⟩
    exact ⟨⟨⟨ha, by omega⟩, ⟨by omega, by omega⟩⟩, hle, hsum⟩

/-- Explicit enumeration of `twoComponentSizePairs n` as `{(a, n - a) : 1 ≤ a ≤ n / 2}`. -/
theorem twoComponentSizePairs_eq_image_Icc (n : ℕ) :
    twoComponentSizePairs n = (Finset.Icc 1 (n / 2)).image (fun a ↦ (a, n - a)) := by
  ext ⟨a, b⟩
  simp only [mem_twoComponentSizePairs_iff, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · rintro ⟨ha, hle, rfl⟩
    exact ⟨a, ⟨ha, by omega⟩, rfl, by omega⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, rfl, rfl⟩
    exact ⟨hk1, by omega, by omega⟩

/-- For any natural number `n`, the number of ordered two-component size pairs `(a, b)` with
`1 ≤ a ≤ b` and `a + b = n` is `n / 2`, proved via the odd/even parity split (both sides vanish
when `n < 2`). -/
theorem card_twoComponentSizePairs (n : ℕ) :
    (twoComponentSizePairs n).card = n / 2 := by
  rw [twoComponentSizePairs_eq_image_Icc, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hdiv : n / 2 = m := by omega
      rw [hdiv]
      omega
    · have hdiv : n / 2 = m := by omega
      rw [hdiv]
      omega
  · intro x y hxy
    exact congrArg Prod.fst hxy

/-- Floor form of the ordered two-component pair count: for any natural number `n`,
`(twoComponentSizePairs n).card = ⌊(n : ℝ) / 2⌋₊`. -/
theorem card_twoComponentSizePairs_eq_floor (n : ℕ) :
    (twoComponentSizePairs n).card = ⌊(n : ℝ) / 2⌋₊ := by
  rw [card_twoComponentSizePairs n]
  have hdiv : ⌊(n : ℝ) / (2 : ℕ)⌋₊ = n / 2 := Nat.floor_div_eq_div n 2
  simpa using hdiv.symm

end TwoComponentPairs

section GraphRealization

/-- Disjoint union `K_a ⊔ K_b` on `Fin (a + b)`: vertices below `a` form one clique and vertices
at least `a` form the second clique. -/
def twoCliqueGraph (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj i j := i ≠ j ∧ ((i.1 < a ∧ j.1 < a) ∨ (a ≤ i.1 ∧ a ≤ j.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hi, hj⟩ ↦ Or.inl ⟨hj, hi⟩)
    (fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `twoCliqueGraph`. -/
theorem twoCliqueGraph_def (a b : ℕ) :
    twoCliqueGraph a b =
      { Adj := fun i j : Fin (a + b) ↦ i ≠ j ∧ ((i.1 < a ∧ j.1 < a) ∨ (a ≤ i.1 ∧ a ≤ j.1))
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨hi, hj⟩ ↦ Or.inl ⟨hj, hi⟩)
          (fun ⟨hi, hj⟩ ↦ Or.inr ⟨hj, hi⟩)⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :=
  (rfl)

/-- Adjacency characterization for `twoCliqueGraph`. -/
@[simp]
theorem twoCliqueGraph_adj_iff {a b : ℕ} {i j : Fin (a + b)} :
    (twoCliqueGraph a b).Adj i j ↔
      i ≠ j ∧ ((i.1 < a ∧ j.1 < a) ∨ (a ≤ i.1 ∧ a ≤ j.1)) :=
  (Iff.rfl)

private lemma twoCliqueGraph_reachable_iff {a b : ℕ} {i j : Fin (a + b)} :
    (twoCliqueGraph a b).Reachable i j ↔
      (i.1 < a ∧ j.1 < a) ∨ (a ≤ i.1 ∧ a ≤ j.1) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | @nil v =>
      by_cases hv : v.1 < a
      · exact Or.inl ⟨hv, hv⟩
      · exact Or.inr ⟨Nat.le_of_not_lt hv, Nat.le_of_not_lt hv⟩
    | @cons u v w hadj _ ih =>
      rw [twoCliqueGraph_adj_iff] at hadj
      rcases hadj.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases ih with ⟨hv', hw⟩ | ⟨hv', hw⟩
      · exact Or.inl ⟨hu, hw⟩
      · omega
      · omega
      · exact Or.inr ⟨hu, hw⟩
  · rintro (⟨hi, hj⟩ | ⟨hi, hj⟩)
    · by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable (by simp [hij, hi, hj])
    · by_cases hij : i = j
      · subst hij; exact SimpleGraph.Reachable.refl i
      · exact SimpleGraph.Adj.reachable (by simp [hij, hi, hj])

/-- When `1 ≤ a` and `1 ≤ b`, `twoCliqueGraph a b` is disconnected. -/
theorem twoCliqueGraph_not_connected {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ¬ (twoCliqueGraph a b).Connected := by
  intro hconn
  have hr := hconn.preconnected ⟨0, by omega⟩ ⟨a, by omega⟩
  rw [twoCliqueGraph_reachable_iff] at hr
  dsimp only at hr
  omega

/-- When `1 ≤ a` and `1 ≤ b`, `twoCliqueGraph a b` has exactly two connected components, with
support cardinalities `a` and `b`, and satisfies Pálfy's condition. -/
theorem twoCliqueGraph_structure {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    SatisfiesPalfyCondition (twoCliqueGraph a b) ∧
      ∃ e : (twoCliqueGraph a b).ConnectedComponent ≃ Fin 2,
        (e.symm 0).supp.ncard = a ∧ (e.symm 1).supp.ncard = b := by
  classical
  let Γ := twoCliqueGraph a b
  let u₀ : Fin (a + b) := ⟨0, by omega⟩
  let u₁ : Fin (a + b) := ⟨a, by omega⟩
  let C₀ : Γ.ConnectedComponent := Γ.connectedComponentMk u₀
  let C₁ : Γ.ConnectedComponent := Γ.connectedComponentMk u₁
  have hu0 : u₀.1 = 0 := rfl
  have hu1 : u₁.1 = a := rfl
  have hC01 : C₀ ≠ C₁ := by
    intro h
    have hr := SimpleGraph.ConnectedComponent.exact h
    rw [twoCliqueGraph_reachable_iff] at hr
    rw [hu0, hu1] at hr
    omega
  have hsupp0 : C₀.supp = {i : Fin (a + b) | i.1 < a} := by
    ext i
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    change Γ.connectedComponentMk i = Γ.connectedComponentMk u₀ ↔ i.1 < a
    rw [SimpleGraph.ConnectedComponent.eq, twoCliqueGraph_reachable_iff, hu0]
    constructor
    · rintro (⟨hi, _⟩ | ⟨_, h0⟩)
      · exact hi
      · omega
    · intro hi
      exact Or.inl ⟨hi, ha⟩
  have hsupp1 : C₁.supp = {i : Fin (a + b) | a ≤ i.1} := by
    ext i
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    change Γ.connectedComponentMk i = Γ.connectedComponentMk u₁ ↔ a ≤ i.1
    rw [SimpleGraph.ConnectedComponent.eq, twoCliqueGraph_reachable_iff, hu1]
    constructor
    · rintro (⟨_, hu⟩ | ⟨hi, _⟩)
      · exact (Nat.lt_irrefl a hu).elim
      · exact hi
    · intro hi
      exact Or.inr ⟨hi, le_rfl⟩
  have hcover : ∀ C : Γ.ConnectedComponent, C = C₀ ∨ C = C₁ := by
    intro C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h i =>
      by_cases hi : i.1 < a
      · left
        refine SimpleGraph.ConnectedComponent.sound (twoCliqueGraph_reachable_iff.mpr ?_)
        exact Or.inl ⟨hi, show u₀.1 < a from hu0 ▸ ha⟩
      · right
        refine SimpleGraph.ConnectedComponent.sound (twoCliqueGraph_reachable_iff.mpr ?_)
        exact Or.inr ⟨Nat.le_of_not_lt hi, show a ≤ u₁.1 by omega⟩
  let f : Γ.ConnectedComponent → Fin 2 := fun C ↦ if C = C₀ then 0 else 1
  let g : Fin 2 → Γ.ConnectedComponent := fun k ↦ if k = 0 then C₀ else C₁
  let e : Γ.ConnectedComponent ≃ Fin 2 :=
    { toFun := f
      invFun := g
      left_inv := fun C ↦ by
        rcases hcover C with rfl | rfl
        · simp [f, g]
        · simp [f, g, hC01.symm]
      right_inv := fun k ↦ by
        fin_cases k
        · simp [f, g]
        · change f C₁ = 1
          simp [f, hC01.symm] }
  have hncard0 : (e.symm 0).supp.ncard = a := by
    have he0 : e.symm 0 = C₀ := by simp [e, g]
    rw [he0, hsupp0]
    let eqv : {i : Fin (a + b) | i.1 < a} ≃ Fin a :=
      { toFun := fun i ↦ ⟨i.1.1, i.2⟩
        invFun := fun k ↦ ⟨⟨k.1, by omega⟩, k.2⟩
        left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun _ ↦ Fin.ext rfl }
    rw [← Nat.card_coe_set_eq, Nat.card_congr eqv, Nat.card_fin]
  have hncard1 : (e.symm 1).supp.ncard = b := by
    have he1 : e.symm 1 = C₁ := by simp [e, g]
    rw [he1, hsupp1]
    let eqv : {i : Fin (a + b) | a ≤ i.1} ≃ Fin b :=
      { toFun := fun i ↦ ⟨i.1.1 - a, by have := i.1.2; omega⟩
        invFun := fun k ↦ ⟨⟨a + k.1, by omega⟩, by simp⟩
        left_inv := fun i ↦ by
          apply Subtype.ext
          apply Fin.ext
          have hi : a ≤ i.1.1 := i.2
          dsimp
          omega
        right_inv := fun k ↦ Fin.ext (by simp) }
    rw [← Nat.card_coe_set_eq, Nat.card_congr eqv, Nat.card_fin]
  have hpalfy : SatisfiesPalfyCondition Γ := by
    refine satisfiesPalfyCondition_of_card_connectedComponent_le_two ?_ ?_
    · rw [Nat.card_congr e, Nat.card_fin]
    · intro C
      rcases hcover C with rfl | rfl
      · intro i hi j hj hij
        rw [hsupp0] at hi hj
        exact (twoCliqueGraph_adj_iff).mpr ⟨hij, Or.inl ⟨hi, hj⟩⟩
      · intro i hi j hj hij
        rw [hsupp1] at hi hj
        exact (twoCliqueGraph_adj_iff).mpr ⟨hij, Or.inr ⟨hi, hj⟩⟩
  exact ⟨hpalfy, e, hncard0, hncard1⟩

/-- Any graph `Γ` on a finite vertex type `V` having `Fintype.card Γ.ConnectedComponent = 2`
must have order `Fintype.card V ≥ 2`. -/
theorem two_le_card_of_card_connectedComponent_eq_two {V : Type*} [Fintype V]
    (Γ : SimpleGraph V) [Fintype Γ.ConnectedComponent]
    (h2 : Fintype.card Γ.ConnectedComponent = 2) : 2 ≤ Fintype.card V := by
  by_contra hlt
  have hle : Fintype.card V ≤ 1 := by omega
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hle
  have hsub : Subsingleton Γ.ConnectedComponent := inferInstance
  have hle_cc : Fintype.card Γ.ConnectedComponent ≤ 1 :=
    Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

/-- Any two-component graph `Γ` of finite order `n` produces an ordered component-size pair in
`twoComponentSizePairs (Fintype.card V)`. -/
theorem componentSizes_mem_twoComponentSizePairs {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    (e : Γ.ConnectedComponent ≃ Fin 2) :
    (min (e.symm 0).supp.ncard (e.symm 1).supp.ncard,
      max (e.symm 0).supp.ncard (e.symm 1).supp.ncard) ∈
      twoComponentSizePairs (Fintype.card V) := by
  classical
  let _ : Fintype Γ.ConnectedComponent := Fintype.ofEquiv (Fin 2) e.symm
  have hsum := SimpleGraph.sum_connectedComponent_ncard_supp Γ
  rw [Nat.card_eq_fintype_card, ← e.symm.sum_comp, Fin.sum_univ_two] at hsum
  have hpos0 : 1 ≤ (e.symm 0).supp.ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (e.symm 0).supp := (e.symm 0).nonempty_supp.to_subtype
    exact Nat.card_pos
  have hpos1 : 1 ≤ (e.symm 1).supp.ncard := by
    rw [← Nat.card_coe_set_eq]
    have : Nonempty (e.symm 1).supp := (e.symm 1).nonempty_supp.to_subtype
    exact Nat.card_pos
  rw [mem_twoComponentSizePairs_iff]
  omega

/-- The set of unordered component-size pairs `Sym2 ℕ` realized by two-component simple graphs on
`Fin n`. -/
def realizedTwoComponentSizePairs (n : ℕ) : Set (Sym2 ℕ) :=
  {p : Sym2 ℕ | ∃ (Γ : SimpleGraph (Fin n)) (e : Γ.ConnectedComponent ≃ Fin 2),
    p = s((e.symm 0).supp.ncard, (e.symm 1).supp.ncard)}

/-- Definitional expansion of `realizedTwoComponentSizePairs`. -/
theorem realizedTwoComponentSizePairs_def (n : ℕ) :
    realizedTwoComponentSizePairs n =
      {p : Sym2 ℕ | ∃ (Γ : SimpleGraph (Fin n)) (e : Γ.ConnectedComponent ≃ Fin 2),
        p = s((e.symm 0).supp.ncard, (e.symm 1).supp.ncard)} :=
  (rfl)

private lemma exists_twoClique_graph_of_add {a b n : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a + b = n) :
    ∃ (Γ : SimpleGraph (Fin n)) (e : Γ.ConnectedComponent ≃ Fin 2),
      SatisfiesPalfyCondition Γ ∧ (e.symm 0).supp.ncard = a ∧ (e.symm 1).supp.ncard = b := by
  obtain ⟨hpalfyG, e, h0, h1⟩ := twoCliqueGraph_structure ha hb
  let φ : twoCliqueGraph a b ≃g (twoCliqueGraph a b).map (finCongr hab).toEmbedding :=
    SimpleGraph.Iso.map (finCongr hab) (twoCliqueGraph a b)
  let Γ' : SimpleGraph (Fin n) := (twoCliqueGraph a b).map (finCongr hab).toEmbedding
  let eΓ : Γ'.ConnectedComponent ≃ Fin 2 := φ.connectedComponentEquiv.symm.trans e
  have h0' : (eΓ.symm 0).supp.ncard = a := by
    have heq : eΓ.symm 0 = φ.connectedComponentEquiv (e.symm 0) := rfl
    rw [heq, ← Nat.card_coe_set_eq, ← Nat.card_congr ((e.symm 0).isoEquivSupp φ),
      Nat.card_coe_set_eq, h0]
  have h1' : (eΓ.symm 1).supp.ncard = b := by
    have heq : eΓ.symm 1 = φ.connectedComponentEquiv (e.symm 1) := rfl
    rw [heq, ← Nat.card_coe_set_eq, ← Nat.card_congr ((e.symm 1).isoEquivSupp φ),
      Nat.card_coe_set_eq, h1]
  have hpalfyG' : SatisfiesPalfyCondition Γ' := by
    rw [satisfiesPalfyCondition_iff_three_vertices]
    intro u v w huv hvw huw
    have h3 := (satisfiesPalfyCondition_iff_three_vertices (twoCliqueGraph a b)).mp hpalfyG
      (φ.symm u) (φ.symm v) (φ.symm w) (φ.symm.injective.ne huv)
      (φ.symm.injective.ne hvw) (φ.symm.injective.ne huw)
    rcases h3 with h | h | h
    · exact Or.inl (φ.symm.map_adj_iff.mp h)
    · exact Or.inr (Or.inl (φ.symm.map_adj_iff.mp h))
    · exact Or.inr (Or.inr (φ.symm.map_adj_iff.mp h))
  exact ⟨Γ', eΓ, hpalfyG', h0', h1'⟩

/-- For any natural number `n`, `realizedTwoComponentSizePairs n` is precisely the
`Sym2.mk`-image of `twoComponentSizePairs n`. -/
theorem realizedTwoComponentSizePairs_eq_image (n : ℕ) :
    realizedTwoComponentSizePairs n =
      (fun p : ℕ × ℕ ↦ s(p.1, p.2)) '' (twoComponentSizePairs n : Set (ℕ × ℕ)) := by
  ext p
  simp only [realizedTwoComponentSizePairs_def, Set.mem_ofPred_eq, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨Γ, e, rfl⟩
    let s0 := (e.symm 0).supp.ncard
    let s1 := (e.symm 1).supp.ncard
    have hmem := componentSizes_mem_twoComponentSizePairs Γ e
    rw [Fintype.card_fin] at hmem
    refine ⟨(min s0 s1, max s0 s1), hmem, ?_⟩
    rcases le_total s0 s1 with hle | hle
    · change s(min s0 s1, max s0 s1) = s(s0, s1)
      rw [min_eq_left hle, max_eq_right hle]
    · change s(min s0 s1, max s0 s1) = s(s0, s1)
      rw [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩
    rw [mem_twoComponentSizePairs_iff] at hmem
    rcases hmem with ⟨ha, hle, hab⟩
    obtain ⟨Γ', eΓ, _, h0', h1'⟩ := exists_twoClique_graph_of_add ha (le_trans ha hle) hab
    exact ⟨Γ', eΓ, by rw [h0', h1']⟩

private lemma sym2_injOn_ordered_pairs (n : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ ↦ s(p.1, p.2)) (twoComponentSizePairs n : Set (ℕ × ℕ)) := by
  intro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
  simp only [Finset.mem_coe, mem_twoComponentSizePairs_iff] at h1 h2
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · have : a₁ = b₁ := le_antisymm h1.2.1 h2.2.1
    rw [this]

/-- For any natural number `n`, the number of unordered component-size pairs realized by
two-component simple graphs on `Fin n` equals `n / 2`. -/
theorem ncard_realizedTwoComponentSizePairs (n : ℕ) :
    (realizedTwoComponentSizePairs n).ncard = n / 2 := by
  rw [realizedTwoComponentSizePairs_eq_image,
    (sym2_injOn_ordered_pairs _).ncard_image, Set.ncard_coe_finset,
    card_twoComponentSizePairs]

/-- Graph-realization count of two-component partitions: given any graph `Γ` on a finite vertex
type `V` with `Fintype.card Γ.ConnectedComponent = 2`, the order `n = Fintype.card V` is at least
`2` and the number of distinct realized component-size pairs is `⌊n / 2⌋`. -/
theorem lemma_one_realizedTwoComponentSizePairs {V : Type*} [Fintype V] (Γ : SimpleGraph V)
    [Fintype Γ.ConnectedComponent] (h2 : Fintype.card Γ.ConnectedComponent = 2) :
    2 ≤ Fintype.card V ∧
      (realizedTwoComponentSizePairs (Fintype.card V)).ncard = ⌊(Fintype.card V : ℝ) / 2⌋₊ := by
  refine ⟨two_le_card_of_card_connectedComponent_eq_two Γ h2, ?_⟩
  rw [ncard_realizedTwoComponentSizePairs]
  have hdiv : ⌊(Fintype.card V : ℝ) / (2 : ℕ)⌋₊ = Fintype.card V / 2 :=
    Nat.floor_div_eq_div (Fintype.card V) 2
  simpa using hdiv.symm

end GraphRealization

section PalfyCounting

/-- The threshold `2^α + α - 1` at which component size pair `(α, n - α)` begins satisfying
Pálfy's inequality. -/
def palfyThreshold (α : ℕ) : ℕ :=
  2 ^ α + α - 1

/-- Definitional expansion of `palfyThreshold`. -/
theorem palfyThreshold_def (α : ℕ) :
    palfyThreshold α = 2 ^ α + α - 1 :=
  (rfl)

/-- Step identity for `palfyThreshold`: `(2^(α+1) + (α+1) - 1) = (2^α + α - 1) + 2^α + 1`. -/
theorem palfyThreshold_add_one (α : ℕ) :
    palfyThreshold (α + 1) = palfyThreshold α + 2 ^ α + 1 := by
  rw [palfyThreshold_def, palfyThreshold_def]
  have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have hpow : 2 ^ (α + 1) = 2 * 2 ^ α := by ring
  omega

/-- `palfyThreshold` is strictly increasing on `ℕ`. -/
theorem strictMono_palfyThreshold : StrictMono palfyThreshold := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base =>
    rw [palfyThreshold_add_one]
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  | succ k _ ih =>
    have hstep : palfyThreshold k < palfyThreshold (k + 1) := by
      rw [palfyThreshold_add_one]
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    exact lt_trans ih hstep

/-- For every `α : ℕ`, `α ≤ palfyThreshold α`. -/
theorem self_le_palfyThreshold (α : ℕ) : α ≤ palfyThreshold α := by
  rw [palfyThreshold_def]
  have : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  omega

/-- The finite set of ordered two-component size pairs `(a, b)` of order `n` satisfying Pálfy's
inequality `2^a - 1 ≤ b`. -/
def palfyComponentSizePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (twoComponentSizePairs n).filter (fun p ↦ 2 ^ p.1 - 1 ≤ p.2)

/-- Definitional expansion of `palfyComponentSizePairs`. -/
theorem palfyComponentSizePairs_def (n : ℕ) :
    palfyComponentSizePairs n = (twoComponentSizePairs n).filter (fun p ↦ 2 ^ p.1 - 1 ≤ p.2) :=
  (rfl)

/-- Membership characterization of `palfyComponentSizePairs`. -/
@[simp]
theorem mem_palfyComponentSizePairs_iff {n a b : ℕ} :
    (a, b) ∈ palfyComponentSizePairs n ↔ SatisfiesPalfyInequality a b ∧ a + b = n := by
  rw [palfyComponentSizePairs_def, Finset.mem_filter, mem_twoComponentSizePairs_iff,
    satisfiesPalfyInequality_def]
  tauto

/-- Order-threshold characterization for `(α, n - α) ∈ palfyComponentSizePairs n`. -/
theorem pair_mem_palfyComponentSizePairs_iff {n α : ℕ} :
    (α, n - α) ∈ palfyComponentSizePairs n ↔ 1 ≤ α ∧ 2 ^ α + α - 1 ≤ n := by
  rw [mem_palfyComponentSizePairs_iff, satisfiesPalfyInequality_iff]
  constructor
  · rintro ⟨⟨ha, hle⟩, hsum⟩
    have hpow : 1 ≤ 2 ^ α := Nat.one_le_two_pow
    omega
  · rintro ⟨ha, hn⟩
    have hpow : 1 ≤ 2 ^ α := Nat.one_le_two_pow
    have hle : α ≤ n := le_trans (by omega) hn
    exact ⟨⟨ha, by omega⟩, by omega⟩

/-- The set of unordered component-size pairs `Sym2 ℕ` realized by two-component simple graphs of
order `n` satisfying Pálfy's condition and Pálfy's inequality. -/
def realizedPalfyComponentSizePairs (n : ℕ) : Set (Sym2 ℕ) :=
  {p : Sym2 ℕ | ∃ (Γ : SimpleGraph (Fin n)) (e : Γ.ConnectedComponent ≃ Fin 2),
    SatisfiesPalfyCondition Γ ∧
    SatisfiesPalfyInequality
      (min (e.symm 0).supp.ncard (e.symm 1).supp.ncard)
      (max (e.symm 0).supp.ncard (e.symm 1).supp.ncard) ∧
    p = s((e.symm 0).supp.ncard, (e.symm 1).supp.ncard)}

/-- Definitional expansion of `realizedPalfyComponentSizePairs`. -/
theorem realizedPalfyComponentSizePairs_def (n : ℕ) :
    realizedPalfyComponentSizePairs n =
      {p : Sym2 ℕ | ∃ (Γ : SimpleGraph (Fin n)) (e : Γ.ConnectedComponent ≃ Fin 2),
        SatisfiesPalfyCondition Γ ∧
        SatisfiesPalfyInequality
          (min (e.symm 0).supp.ncard (e.symm 1).supp.ncard)
          (max (e.symm 0).supp.ncard (e.symm 1).supp.ncard) ∧
        p = s((e.symm 0).supp.ncard, (e.symm 1).supp.ncard)} :=
  (rfl)

/-- `realizedPalfyComponentSizePairs n` equals the `Sym2.mk`-image of
`palfyComponentSizePairs n`. -/
theorem realizedPalfyComponentSizePairs_eq_image (n : ℕ) :
    realizedPalfyComponentSizePairs n =
      (fun p : ℕ × ℕ ↦ s(p.1, p.2)) '' (palfyComponentSizePairs n : Set (ℕ × ℕ)) := by
  ext p
  simp only [realizedPalfyComponentSizePairs_def, Set.mem_ofPred_eq, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨Γ, e, _, hpalfy, rfl⟩
    let s0 := (e.symm 0).supp.ncard
    let s1 := (e.symm 1).supp.ncard
    have hmem := componentSizes_mem_twoComponentSizePairs Γ e
    rw [mem_twoComponentSizePairs_iff, Fintype.card_fin] at hmem
    refine ⟨(min s0 s1, max s0 s1), ?_, ?_⟩
    · rw [mem_palfyComponentSizePairs_iff]
      exact ⟨hpalfy, hmem.2.2⟩
    · rcases le_total s0 s1 with hle | hle
      · change s(min s0 s1, max s0 s1) = s(s0, s1)
        rw [min_eq_left hle, max_eq_right hle]
      · change s(min s0 s1, max s0 s1) = s(s0, s1)
        rw [min_eq_right hle, max_eq_left hle, Sym2.eq_swap]
  · rintro ⟨⟨a, b⟩, hmem, rfl⟩
    rw [mem_palfyComponentSizePairs_iff] at hmem
    rcases hmem with ⟨hpalfy, hab⟩
    rw [satisfiesPalfyInequality_def] at hpalfy
    rcases hpalfy with ⟨ha, hle, hpow⟩
    have hb : 1 ≤ b := le_trans ha hle
    obtain ⟨Γ', eΓ, hpalfyG', h0', h1'⟩ := exists_twoClique_graph_of_add ha hb hab
    refine ⟨Γ', eΓ, hpalfyG', ?_, by rw [h0', h1']⟩
    rw [h0', h1', min_eq_left hle, max_eq_right hle, satisfiesPalfyInequality_def]
    exact ⟨ha, hle, hpow⟩

/-- The counting function `c(n) = \sup\{\alpha \in \mathbb{Z}^+ : n \ge 2^\alpha + \alpha - 1\}`
giving the number of component-size pairs of order `n` satisfying Pálfy's inequality (`0` when
`n < 2`). -/
noncomputable def palfyComponentCount (n : ℕ) : ℕ :=
  sSup {α : ℕ | 1 ≤ α ∧ 2 ^ α + α - 1 ≤ n}

/-- Definitional expansion of `palfyComponentCount`. -/
theorem palfyComponentCount_def (n : ℕ) :
    palfyComponentCount n = sSup {α : ℕ | 1 ≤ α ∧ 2 ^ α + α - 1 ≤ n} :=
  (rfl)

private lemma bddAbove_palfyCountSet (n : ℕ) :
    BddAbove {α : ℕ | 1 ≤ α ∧ 2 ^ α + α - 1 ≤ n} := by
  refine ⟨n, fun α hα ↦ ?_⟩
  exact le_trans (self_le_palfyThreshold α) hα.2

/-- For `n < 2`, `palfyComponentCount n = 0`. -/
theorem palfyComponentCount_eq_zero_of_lt_two {n : ℕ} (hn : n < 2) :
    palfyComponentCount n = 0 := by
  rw [palfyComponentCount_def]
  have hempty : {α : ℕ | 1 ≤ α ∧ 2 ^ α + α - 1 ≤ n} = ∅ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hα hle
    have h2 : 2 ≤ 2 ^ α + α - 1 := by
      have : 2 ≤ 2 ^ α := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
      omega
    omega
  rw [hempty, csSup_empty, Nat.bot_eq_zero]

/-- Upper-bound characterization: for `α ≥ 1`, `α ≤ palfyComponentCount n ↔ 2 ^ α + α - 1 ≤ n`. -/
theorem le_palfyComponentCount_iff {n α : ℕ} (hα : 1 ≤ α) :
    α ≤ palfyComponentCount n ↔ 2 ^ α + α - 1 ≤ n := by
  rw [palfyComponentCount_def]
  constructor
  · intro hle
    have hpos : 1 ≤ sSup {β : ℕ | 1 ≤ β ∧ 2 ^ β + β - 1 ≤ n} := le_trans hα hle
    have hne : {β : ℕ | 1 ≤ β ∧ 2 ^ β + β - 1 ≤ n}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, csSup_empty, Nat.bot_eq_zero] at hpos
      omega
    have hmem := Nat.sSup_mem hne (bddAbove_palfyCountSet n)
    have hmono : palfyThreshold α ≤ palfyThreshold (sSup {β : ℕ | 1 ≤ β ∧ 2 ^ β + β - 1 ≤ n}) :=
      strictMono_palfyThreshold.monotone hle
    exact le_trans hmono hmem.2
  · intro hn
    exact le_csSup (bddAbove_palfyCountSet n) ⟨hα, hn⟩

/-- Exact characterization of `palfyComponentCount n = α` for `α ≥ 1`:
`2^α + α - 1 ≤ n < 2^(α + 1) + (α + 1) - 1`. -/
theorem palfyComponentCount_eq_iff {n α : ℕ} (hα : 1 ≤ α) :
    palfyComponentCount n = α ↔ 2 ^ α + α - 1 ≤ n ∧ n < 2 ^ (α + 1) + (α + 1) - 1 := by
  constructor
  · intro h
    subst h
    refine ⟨(le_palfyComponentCount_iff hα).mp le_rfl, ?_⟩
    by_contra hge
    push Not at hge
    have hsucc := (le_palfyComponentCount_iff (by omega : 1 ≤ palfyComponentCount n + 1)).mpr hge
    omega
  · rintro ⟨hlo, hhi⟩
    have hle : α ≤ palfyComponentCount n := (le_palfyComponentCount_iff hα).mpr hlo
    have hnot : ¬ (α + 1 ≤ palfyComponentCount n) := by
      rw [le_palfyComponentCount_iff (by omega)]
      omega
    omega

/-- `palfyComponentCount` is monotone in `n`. -/
theorem monotone_palfyComponentCount : Monotone palfyComponentCount := by
  intro m n hmn
  by_cases hm : palfyComponentCount m = 0
  · rw [hm]
    exact Nat.zero_le _
  · have hpos : 1 ≤ palfyComponentCount m := Nat.pos_of_ne_zero hm
    exact (le_palfyComponentCount_iff hpos).mpr
      (le_trans ((le_palfyComponentCount_iff hpos).mp le_rfl) hmn)

/-- Explicit enumeration of `palfyComponentSizePairs n` as
`{(α, n - α) : 1 ≤ α ≤ palfyComponentCount n}`. -/
theorem palfyComponentSizePairs_eq_image_Icc (n : ℕ) :
    palfyComponentSizePairs n =
      (Finset.Icc 1 (palfyComponentCount n)).image (fun α ↦ (α, n - α)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · intro hmem
    have hsum := (mem_palfyComponentSizePairs_iff.mp hmem).2
    have hb : b = n - a := by omega
    subst hb
    have hpair := pair_mem_palfyComponentSizePairs_iff.mp hmem
    exact ⟨a, ⟨hpair.1, (le_palfyComponentCount_iff hpair.1).mpr hpair.2⟩, rfl, rfl⟩
  · rintro ⟨α, ⟨h1, h2⟩, rfl, rfl⟩
    exact pair_mem_palfyComponentSizePairs_iff.mpr ⟨h1, (le_palfyComponentCount_iff h1).mp h2⟩

/-- Reversed-coordinate enumeration of `palfyComponentSizePairs n` as
`{(n - 1, 1), (n - 2, 2), ..., (n - c(n), c(n))}`. -/
theorem palfyComponentSizePairs_image_swap_eq (n : ℕ) :
    (palfyComponentSizePairs n).image Prod.swap =
      (Finset.Icc 1 (palfyComponentCount n)).image (fun α ↦ (n - α, α)) := by
  rw [palfyComponentSizePairs_eq_image_Icc, Finset.image_image]
  rfl

/-- For every natural number `n`, the number of ordered component-size partitions satisfying
Pálfy's inequality equals `palfyComponentCount n` (both sides vanish when `n < 2`). -/
theorem card_palfyComponentSizePairs (n : ℕ) :
    (palfyComponentSizePairs n).card = palfyComponentCount n := by
  rw [palfyComponentSizePairs_eq_image_Icc, Finset.card_image_of_injective]
  · rw [Nat.card_Icc]
    omega
  · intro x y hxy
    exact congrArg Prod.fst hxy

/-- Realized graph-theoretic pair count: for every natural number `n`, the number of unordered
component-size pairs realized by two-component graphs of order `n` satisfying Pálfy's inequality
equals `palfyComponentCount n`. -/
theorem ncard_realizedPalfyComponentSizePairs (n : ℕ) :
    (realizedPalfyComponentSizePairs n).ncard = palfyComponentCount n := by
  rw [realizedPalfyComponentSizePairs_eq_image]
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ s(p.1, p.2))
      (palfyComponentSizePairs n : Set (ℕ × ℕ)) := by
    intro p hp q hq heq
    apply sym2_injOn_ordered_pairs n
    · exact Finset.mem_coe.mpr (Finset.filter_subset _ _ hp)
    · exact Finset.mem_coe.mpr (Finset.filter_subset _ _ hq)
    · exact heq
  rw [hinj.ncard_image, Set.ncard_coe_finset, card_palfyComponentSizePairs n]

/-- Exact least order `n ≥ 2` achieving `palfyComponentCount n = α` for `α ≥ 1` is
`2^α + α - 1`. -/
theorem isLeast_palfyComponentCount_eq {α : ℕ} (hα : 1 ≤ α) :
    IsLeast {n : ℕ | 2 ≤ n ∧ palfyComponentCount n = α} (2 ^ α + α - 1) := by
  have h2 : 2 ≤ 2 ^ α + α - 1 := by
    have : 2 ≤ 2 ^ α := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ α := Nat.pow_le_pow_right (by norm_num) hα
    omega
  have hlt : 2 ^ α + α - 1 < 2 ^ (α + 1) + (α + 1) - 1 := by
    have hstep := palfyThreshold_add_one α
    have hpow : 1 ≤ 2 ^ α := Nat.one_le_two_pow
    rw [palfyThreshold_def, palfyThreshold_def] at hstep
    omega
  refine ⟨⟨h2, (palfyComponentCount_eq_iff hα).mpr ⟨le_rfl, hlt⟩⟩, ?_⟩
  rintro n ⟨_, hn⟩
  exact ((palfyComponentCount_eq_iff hα).mp hn).1

/-- Interval characterization of `{n : ℕ | 2 ≤ n ∧ palfyComponentCount n = α}` for `α ≥ 1`. -/
theorem setOf_palfyComponentCount_eq_Ico {α : ℕ} (hα : 1 ≤ α) :
    {n : ℕ | 2 ≤ n ∧ palfyComponentCount n = α} =
      Set.Ico (2 ^ α + α - 1) (2 ^ (α + 1) + (α + 1) - 1) := by
  ext n
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, palfyComponentCount_eq_iff hα]
  constructor
  · rintro ⟨_, hlo, hhi⟩
    exact ⟨hlo, hhi⟩
  · rintro ⟨hlo, hhi⟩
    have h2 : 2 ≤ 2 ^ α + α - 1 := (isLeast_palfyComponentCount_eq hα).1.1
    exact ⟨le_trans h2 hlo, hlo, hhi⟩

/-- For every positive integer `α ≥ 1`, there are finitely many and in fact exactly `2^α + 1`
integers `n ≥ 2` satisfying `palfyComponentCount n = α`. -/
theorem ncard_setOf_palfyComponentCount_eq (α : ℕ) (hα : 1 ≤ α) :
    {n : ℕ | 2 ≤ n ∧ palfyComponentCount n = α}.ncard = 2 ^ α + 1 := by
  rw [setOf_palfyComponentCount_eq_Ico hα, Set.ncard_Ico_nat]
  have hstep := palfyThreshold_add_one α
  have h1 : 1 ≤ 2 ^ α := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (α + 1) := Nat.one_le_two_pow
  rw [palfyThreshold_def, palfyThreshold_def] at hstep
  omega

/-- For every positive integer `α ≥ 1`, there are exactly `2^α + 1` graph orders `n ≥ 2` for
which exactly `α` ordered pairs of component sizes satisfy Pálfy's inequality. -/
theorem ncard_setOf_card_palfyComponentSizePairs_eq (α : ℕ) (hα : 1 ≤ α) :
    {n : ℕ | 2 ≤ n ∧ (palfyComponentSizePairs n).card = α}.ncard = 2 ^ α + 1 := by
  simp only [card_palfyComponentSizePairs]
  exact ncard_setOf_palfyComponentCount_eq α hα

/-- For every positive integer `α ≥ 1`, there are exactly `2^α + 1` graph orders `n ≥ 2` for
which exactly `α` unordered pairs of realized component sizes satisfy Pálfy's inequality. -/
theorem ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq (α : ℕ) (hα : 1 ≤ α) :
    {n : ℕ | 2 ≤ n ∧ (realizedPalfyComponentSizePairs n).ncard = α}.ncard = 2 ^ α + 1 := by
  simp only [ncard_realizedPalfyComponentSizePairs]
  exact ncard_setOf_palfyComponentCount_eq α hα

/-- Unrestricted graph-order count: for every positive integer `α ≥ 1`, there are exactly
`2^α + 1` natural numbers `n` satisfying `(realizedPalfyComponentSizePairs n).ncard = α`, since
`2 ≤ n` holds automatically whenever `α ≥ 1`. -/
theorem ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq_unrestricted
    (α : ℕ) (hα : 1 ≤ α) :
    {n : ℕ | (realizedPalfyComponentSizePairs n).ncard = α}.ncard = 2 ^ α + 1 := by
  have hset : {n : ℕ | (realizedPalfyComponentSizePairs n).ncard = α} =
      {n : ℕ | 2 ≤ n ∧ (realizedPalfyComponentSizePairs n).ncard = α} := by
    ext n
    simp only [Set.mem_ofPred_eq, ncard_realizedPalfyComponentSizePairs]
    refine ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.2⟩
    by_contra hlt
    have h0 := palfyComponentCount_eq_zero_of_lt_two (by omega : n < 2)
    omega
  rw [hset, ncard_setOf_ncard_realizedPalfyComponentSizePairs_eq α hα]

end PalfyCounting

end Papers.arxiv_2504_01158
