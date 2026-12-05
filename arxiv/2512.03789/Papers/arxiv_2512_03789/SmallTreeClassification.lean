module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, Gjergji Zaimi, "Extremal diameters of 3-coloring graphs of trees", arXiv:2512.03789,
   https://arxiv.org/abs/2512.03789. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_03789.SmallTrees

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Classification of Small Trees ($n \le 6$) and Extremal 3-Coloring Diameters

This module formalizes the complete isomorphism classification of finite trees on $1 \le n \le 6$
vertices and the extremal summary claims at the end of Appendix A (`sec:small-trees`) of
`arXiv:2512.03789`:

- Complete classification of finite trees on $1 \le n \le 6$ vertices
  (`isTree_iso_of_card_eq_one` through `isTree_iso_of_card_eq_six`).
- Constancy of $\mathrm{diam}(\mathcal{C}_3(T))$ for each $n \le 5$ ($1, 3, 4, 6, 7$ for
  $n = 1, 2, 3, 4, 5$).
- On 6-vertex trees, $P_6$ uniquely attains the maximum 3-coloring diameter $11$, while
  $K_{1, 5}$, $S(2, 2)$, $S(1, 3)$, and `spider6Graph` (sorted degree sequence $(3, 2, 2, 1, 1, 1)$)
  are the exact four isomorphism classes attaining the minimum 3-coloring diameter $9$.

## Source correspondence

- Appendix A (`3-coloring-diameter-v2.tex`, lines 807--810 and line 1170).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_03789

open SimpleGraph Finset

section TreeIsoHelpers

variable {V W : Type*}

private lemma nonempty_iso_of_tree_equiv [Finite V] [Finite W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (hG₁ : G₁.IsTree) (hG₂ : G₂.IsTree)
    (e : V ≃ W) (hmap : ∀ u v : V, G₁.Adj u v → G₂.Adj (e u) (e v)) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  have := Fintype.ofFinite V; have := Fintype.ofFinite W
  have hcardV : Fintype.card V = Fintype.card W := Fintype.card_congr e
  have he1 : G₁.edgeFinset.card + 1 = Fintype.card V := by
    have := (isTree_iff_connected_and_card.mp hG₁).2
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  have he2 : G₂.edgeFinset.card + 1 = Fintype.card W := by
    have := (isTree_iff_connected_and_card.mp hG₂).2
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  have hsub : G₁.edgeFinset.map emb ⊆ G₂.edgeFinset := by
    intro s hs; rcases Finset.mem_map.mp hs with ⟨x, hx, rfl⟩
    induction x using Sym2.ind with | _ u v => rw [mem_edgeFinset] at hx ⊢; exact hmap u v hx
  have heq_set : G₁.edgeFinset.map emb = G₂.edgeFinset :=
    Finset.eq_of_subset_of_card_le hsub (by simp; omega)
  refine ⟨⟨e, fun {u v} ↦ ⟨fun h ↦ ?_, fun h ↦ hmap u v h⟩⟩⟩
  have hmem : s(e u, e v) ∈ G₁.edgeFinset.map emb := by rw [heq_set, mem_edgeFinset]; exact h
  rcases Finset.mem_map.mp hmem with ⟨x, hx, hxeq⟩
  induction x using Sym2.ind with
  | _ a b =>
    rw [mem_edgeFinset] at hx
    rcases Sym2.eq_iff.mp hxeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have ha := e.injective h1; have hb := e.injective h2; subst ha; subst hb; exact hx
    · have ha := e.injective h1; have hb := e.injective h2; subst ha; subst hb; exact hx.symm

private lemma isTree_pathGraph_of_card {m : ℕ}
    (hcard : (SimpleGraph.pathGraph (m + 1)).edgeFinset.card = m) :
    (SimpleGraph.pathGraph (m + 1)).IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin, ← edgeFinset_card]
  exact ⟨connected_pathGraph_add_one m, by omega⟩

private def starGraphOptionIso (m : ℕ) :
    SimpleGraph.starGraph (none : Option (Fin m)) ≃g
      SimpleGraph.starGraph (0 : Fin (m + 1)) where
  toFun | none => 0 | some i => i.succ
  invFun := Fin.cases none some
  left_inv x := by cases x <;> rfl
  right_inv y := by refine Fin.cases ?_ ?_ y <;> simp
  map_rel_iff' {a b} := by cases a <;> cases b <;> simp [starGraph_adj, Fin.succ_ne_zero, eq_comm]

private def starGraphOptionCongr {m n : ℕ} (h : m = n) :
    SimpleGraph.starGraph (none : Option (Fin m)) ≃g
      SimpleGraph.starGraph (none : Option (Fin n)) := h ▸ Iso.refl

private def doubleStarCongr {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    SimpleGraph.doubleStar a₁ b₁ ≃g SimpleGraph.doubleStar a₂ b₂ := ha ▸ hb ▸ Iso.refl

private lemma nonempty_iso_starGraph_two_pathGraph_three :
    Nonempty (SimpleGraph.starGraph (none : Option (Fin 2)) ≃g SimpleGraph.pathGraph 3) := by
  let e : Option (Fin 2) ≃ Fin 3 :=
    { toFun | none => 1 | some 0 => 0 | some 1 => 2
      invFun | 0 => some 0 | 1 => none | 2 => some 1
      left_inv := fun | none => rfl | some i => by fin_cases i <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  refine nonempty_iso_of_tree_equiv (SimpleGraph.isTree_starGraph _)
    (isTree_pathGraph_of_card (by decide)) e fun a b hab ↦ ?_
  revert a b hab; decide

private lemma nonempty_iso_doubleStar_one_one_pathGraph_four :
    Nonempty (SimpleGraph.doubleStar 1 1 ≃g SimpleGraph.pathGraph 4) := by
  let e : Option (Fin 1) ⊕ Option (Fin 1) ≃ Fin 4 :=
    { toFun | .inl (some 0) => 0 | .inl none => 1 | .inr none => 2 | .inr (some 0) => 3
      invFun | 0 => .inl (some 0) | 1 => .inl none | 2 => .inr none | 3 => .inr (some 0)
      left_inv := fun
        | .inl none => rfl | .inl (some i) => by fin_cases i; rfl
        | .inr none => rfl | .inr (some j) => by fin_cases j; rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  refine nonempty_iso_of_tree_equiv (SimpleGraph.isTree_doubleStar 1 1)
    (isTree_pathGraph_of_card (by decide)) e fun a b hab ↦ ?_
  revert a b hab; decide

private lemma nonempty_iso_doubleStar_one_two_caterpillar5 :
    Nonempty (SimpleGraph.doubleStar 1 2 ≃g caterpillar5Graph) := by
  let e : Option (Fin 1) ⊕ Option (Fin 2) ≃ Fin 5 :=
    { toFun
        | .inl (some 0) => 4 | .inl none => 2 | .inr none => 1
        | .inr (some 0) => 0 | .inr (some 1) => 3
      invFun
        | 0 => .inr (some 0) | 1 => .inr none | 2 => .inl none
        | 3 => .inr (some 1) | 4 => .inl (some 0)
      left_inv := fun
        | .inl none => rfl | .inl (some i) => by fin_cases i; rfl
        | .inr none => rfl | .inr (some j) => by fin_cases j <;> rfl
      right_inv := fun y ↦ by fin_cases y <;> rfl }
  refine nonempty_iso_of_tree_equiv (SimpleGraph.isTree_doubleStar 1 2)
    isTree_caterpillar5Graph e fun a b hab ↦ ?_
  revert a b hab; decide

private def fin5Enum (v₀ v₁ v₂ v₃ v₄ : V) : Fin 5 → V
  | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄

private def fin6Enum (v₀ v₁ v₂ v₃ v₄ v₅ : V) : Fin 6 → V
  | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | 4 => v₄ | 5 => v₅

private lemma fin5Enum_injective {v₀ v₁ v₂ v₃ v₄ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄) :
    Function.Injective (fin5Enum v₀ v₁ v₂ v₃ v₄) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fin5Enum] at hij
  all_goals
    first
    | rfl | exact absurd hij h01 | exact absurd hij h01.symm | exact absurd hij h02
    | exact absurd hij h02.symm | exact absurd hij h03 | exact absurd hij h03.symm
    | exact absurd hij h04 | exact absurd hij h04.symm | exact absurd hij h12
    | exact absurd hij h12.symm | exact absurd hij h13 | exact absurd hij h13.symm
    | exact absurd hij h14 | exact absurd hij h14.symm | exact absurd hij h23
    | exact absurd hij h23.symm | exact absurd hij h24 | exact absurd hij h24.symm
    | exact absurd hij h34 | exact absurd hij h34.symm

private lemma fin6Enum_injective {v₀ v₁ v₂ v₃ v₄ v₅ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h04 : v₀ ≠ v₄) (h05 : v₀ ≠ v₅)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄) (h15 : v₁ ≠ v₅)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h25 : v₂ ≠ v₅)
    (h34 : v₃ ≠ v₄) (h35 : v₃ ≠ v₅) (h45 : v₄ ≠ v₅) :
    Function.Injective (fin6Enum v₀ v₁ v₂ v₃ v₄ v₅) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [fin6Enum] at hij
  all_goals
    first
    | rfl | exact absurd hij h01 | exact absurd hij h01.symm | exact absurd hij h02
    | exact absurd hij h02.symm | exact absurd hij h03 | exact absurd hij h03.symm
    | exact absurd hij h04 | exact absurd hij h04.symm | exact absurd hij h05
    | exact absurd hij h05.symm | exact absurd hij h12 | exact absurd hij h12.symm
    | exact absurd hij h13 | exact absurd hij h13.symm | exact absurd hij h14
    | exact absurd hij h14.symm | exact absurd hij h15 | exact absurd hij h15.symm
    | exact absurd hij h23 | exact absurd hij h23.symm | exact absurd hij h24
    | exact absurd hij h24.symm | exact absurd hij h25 | exact absurd hij h25.symm
    | exact absurd hij h34 | exact absurd hij h34.symm | exact absurd hij h35
    | exact absurd hij h35.symm | exact absurd hij h45 | exact absurd hij h45.symm

private lemma nonempty_iso_fin_of_adj [Fintype V] {n : ℕ}
    {G : SimpleGraph (Fin n)} (hG : G.IsTree)
    {T : SimpleGraph V} (hT : T.IsTree) (hcard : Fintype.card V = n)
    (f : Fin n → V) (hinj : Function.Injective f)
    (hmap : ∀ i j : Fin n, G.Adj i j → T.Adj (f i) (f j)) :
    Nonempty (T ≃g G) := by
  let eqv : Fin n ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
  obtain ⟨iso⟩ := nonempty_iso_of_tree_equiv hG hT eqv fun i j hij ↦ by
    simpa [eqv] using hmap i j hij
  exact ⟨iso.symm⟩

private lemma induce_symm_ne {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V}
    (eH : (G.induce S) ≃g H) {a b : W} (hab : a ≠ b) : (eH.symm a).1 ≠ (eH.symm b).1 :=
  fun heq ↦ hab (eH.symm.injective (Subtype.ext heq))

private lemma isLeaf_ne_of_isNonLeaf {G : SimpleGraph V} {w u : V}
    (hw : G.IsLeaf w) (hu : G.IsNonLeaf u) : w ≠ u :=
  fun h ↦ hu.not_isLeaf (h ▸ hw)

private lemma leafNeighbors_val_ne {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (x : G.leafNeighbors u) (y : G.leafNeighbors v) : x.1 ≠ y.1 :=
  fun h ↦ Set.disjoint_left.mp (disjoint_leafNeighbors_of_ne huv) x.2 (h ▸ y.2)

private lemma one_le_ncard_nonLeafSet [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card V) : 1 ≤ {u : V | T.IsNonLeaf u}.ncard := by
  obtain ⟨v, hv⟩ := hT.connected.exists_isNonLeaf (by rwa [Nat.card_eq_fintype_card])
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv⟩)

private lemma ncard_nonLeafSet_add_two_le_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card V) : {u : V | T.IsNonLeaf u}.ncard + 2 ≤ Fintype.card V := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg1 : ∀ v : V, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hT.connected v w
    exact Finset.card_pos.mpr
      ⟨p.snd, (mem_neighborFinset T v p.snd).mpr (p.adj_snd (Walk.not_nil_of_ne hw.symm))⟩
  have hterm : ∀ v ∈ (Finset.univ : Finset V),
      1 + (if T.IsNonLeaf v then 1 else 0) ≤ T.degree v := fun v _ ↦ by
    split_ifs with hv
    · have := isNonLeaf_iff_two_le_degree.mp hv; omega
    · have := hdeg1 v; omega
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id] at hsum
  have hedge : T.edgeFinset.card + 1 = Fintype.card V := by
    have := (isTree_iff_connected_and_card.mp hT).2
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← edgeFinset_card] at this
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hncard : (Finset.univ.filter (fun v ↦ T.IsNonLeaf v)).card =
      {u : V | T.IsNonLeaf u}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
  omega

private lemma ncard_leafSet_add_ncard_nonLeafSet [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card V) :
    T.leafSet.ncard + {u : V | T.IsNonLeaf u}.ncard = Fintype.card V := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  rw [← hcompl, Set.ncard_add_ncard_compl T.leafSet, Nat.card_eq_fintype_card]

private lemma isTree_induce_nonLeafSet_card [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card V) {k : ℕ} (hk : {u : V | T.IsNonLeaf u}.ncard = k)
    [Fintype {u : V | T.IsNonLeaf u}] :
    (T.induce {u : V | T.IsNonLeaf u}).IsTree ∧ Fintype.card {u : V | T.IsNonLeaf u} = k := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hcompl : T.leafSetᶜ = {u : V | T.IsNonLeaf u} :=
    Set.ext fun _ ↦ (isNonLeaf_iff_not_isLeaf hT.connected).symm
  refine ⟨?_, by rwa [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]⟩
  rw [← hcompl]; exact hT.isTree_induce_compl_leafSet (by rwa [Nat.card_eq_fintype_card])

private lemma one_le_ncard_leafNeighbors_of_unique_nonLeaf_adj [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (h3 : 3 ≤ Fintype.card V)
    {u : V} (hu : T.IsNonLeaf u)
    (huniq : ∀ w₁ w₂ : V, T.IsNonLeaf w₁ → T.Adj u w₁ → T.IsNonLeaf w₂ → T.Adj u w₂ → w₁ = w₂) :
    1 ≤ (T.leafNeighbors u).ncard := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := isNonLeaf_iff.mp hu
  rw [mem_neighborSet] at hw₁ hw₂
  have hex_leaf : ∃ w : V, w ∈ T.leafNeighbors u := by
    by_cases hnl1 : T.IsNonLeaf w₁
    · by_cases hnl2 : T.IsNonLeaf w₂
      · exact absurd (huniq w₁ w₂ hnl1 hw₁ hnl2 hw₂) hne
      · exact ⟨w₂, hw₂, (isNonLeaf_iff_not_isLeaf hT.connected).not_left.mp hnl2⟩
    · exact ⟨w₁, hw₁, (isNonLeaf_iff_not_isLeaf hT.connected).not_left.mp hnl1⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr hex_leaf)

private lemma one_le_ncard_leafNeighbors_of_induce_unique [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (h3 : 3 ≤ Fintype.card V)
    {H : SimpleGraph W} (eH : (T.induce {u : V | T.IsNonLeaf u}) ≃g H)
    (k y : W) (huniq : ∀ z : W, H.Adj k z → z = y) :
    1 ≤ (T.leafNeighbors (eH.symm k).1).ncard := by
  refine one_le_ncard_leafNeighbors_of_unique_nonLeaf_adj hT h3 (eH.symm k).2
    fun w₁ w₂ hw₁ h1 hw₂ h2 ↦ ?_
  have hi1 : eH ⟨w₁, hw₁⟩ = y := huniq _ (by
    simpa using (eH.map_rel_iff (a := eH.symm k) (b := ⟨w₁, hw₁⟩)).mpr h1)
  have hi2 : eH ⟨w₂, hw₂⟩ = y := huniq _ (by
    simpa using (eH.map_rel_iff (a := eH.symm k) (b := ⟨w₂, hw₂⟩)).mpr h2)
  exact congrArg Subtype.val (eH.injective (hi1.trans hi2.symm))

private lemma exists_doubleStar_of_ncard_isNonLeaf_eq_two [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (h3 : 3 ≤ Fintype.card V)
    (h2 : {u : V | T.IsNonLeaf u}.ncard = 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b + 2 = Fintype.card V ∧
      Nonempty (T ≃g SimpleGraph.doubleStar a b) := by
  obtain ⟨u₁, u₂, _, hu₁, hu₂, _, ⟨e1⟩⟩ :=
    hT.exists_iso_doubleStar_of_ncard_isNonLeaf_eq_two h2
  obtain ⟨a, b, _, hset⟩ := Set.ncard_eq_two.mp h2
  have hc_mem : ∀ u : V, u ∈ ({a, b} : Set V) → 1 ≤ (T.leafNeighbors u).ncard := by
    intro u hu
    have hu' : T.IsNonLeaf u := by change u ∈ {x : V | T.IsNonLeaf x}; rw [hset]; exact hu
    refine one_le_ncard_leafNeighbors_of_unique_nonLeaf_adj hT h3 hu'
      fun w₁ w₂ hw₁ hadj1 hw₂ hadj2 ↦ ?_
    have hm1 : w₁ ∈ ({a, b} : Set V) := hset ▸ hw₁
    have hm2 : w₂ ∈ ({a, b} : Set V) := hset ▸ hw₂
    rcases hu with rfl | rfl
    · exact (hm1.resolve_left fun h ↦ T.loopless.irrefl w₁ (h ▸ hadj1)).trans
        (hm2.resolve_left fun h ↦ T.loopless.irrefl w₂ (h ▸ hadj2)).symm
    · exact (hm1.resolve_right fun h ↦ T.loopless.irrefl w₁ (h ▸ hadj1)).trans
        (hm2.resolve_right fun h ↦ T.loopless.irrefl w₂ (h ▸ hadj2)).symm
  have htot := ncard_leafSet_add_ncard_nonLeafSet hT h3
  exact ⟨(T.leafNeighbors u₁).ncard, (T.leafNeighbors u₂).ncard,
    hc_mem u₁ (hset ▸ hu₁), hc_mem u₂ (hset ▸ hu₂), by omega, ⟨e1⟩⟩

private lemma caterpillar6_of_path3_leaves [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard6 : Fintype.card V = 6) {u₀ u₁ u₂ : V}
    (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hnl0 : T.IsNonLeaf u₀) (hnl1 : T.IsNonLeaf u₁) (hnl2 : T.IsNonLeaf u₂)
    (hadj01 : T.Adj u₀ u₁) (hadj12 : T.Adj u₁ u₂)
    (hc0 : 2 ≤ (T.leafNeighbors u₀).ncard) (hc2 : 1 ≤ (T.leafNeighbors u₂).ncard) :
    Nonempty (T ≃g caterpillar6Graph) := by
  let e₀ : (T.leafNeighbors u₀ : Set V) ≃ Fin (T.leafNeighbors u₀).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₂ : (T.leafNeighbors u₂ : Set V) ≃ Fin (T.leafNeighbors u₂).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let l₀ := e₀.symm ⟨0, by omega⟩; let l₀' := e₀.symm ⟨1, by omega⟩
  let l₂ := e₂.symm ⟨0, by omega⟩
  have hl0_0' : l₀.1 ≠ l₀'.1 := fun h ↦ by
    have := e₀.symm.injective (Subtype.ext h); simp at this
  refine nonempty_iso_fin_of_adj isTree_caterpillar6Graph hT hcard6
    (fin6Enum l₀.1 u₀ u₁ u₂ l₂.1 l₀'.1)
    (fin6Enum_injective (isLeaf_ne_of_isNonLeaf l₀.2.2 hnl0)
      (isLeaf_ne_of_isNonLeaf l₀.2.2 hnl1) (isLeaf_ne_of_isNonLeaf l₀.2.2 hnl2)
      (leafNeighbors_val_ne hu02 l₀ l₂) hl0_0'
      hu01 hu02 (isLeaf_ne_of_isNonLeaf l₂.2.2 hnl0).symm
      (isLeaf_ne_of_isNonLeaf l₀'.2.2 hnl0).symm
      hu12 (isLeaf_ne_of_isNonLeaf l₂.2.2 hnl1).symm
      (isLeaf_ne_of_isNonLeaf l₀'.2.2 hnl1).symm
      (isLeaf_ne_of_isNonLeaf l₂.2.2 hnl2).symm
      (isLeaf_ne_of_isNonLeaf l₀'.2.2 hnl2).symm
      (leafNeighbors_val_ne hu02 l₀' l₂).symm)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [fin6Enum, caterpillar6Graph_adj] at hij ⊢
      all_goals
        first
        | exact absurd hij (by decide) | exact l₀.2.1.symm | exact l₀.2.1
        | exact hadj01 | exact hadj01.symm | exact hadj12 | exact hadj12.symm
        | exact l₂.2.1 | exact l₂.2.1.symm | exact l₀'.2.1 | exact l₀'.2.1.symm

private lemma tree_iso_of_three_nonLeaf_path [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (h3 : 3 ≤ Fintype.card V)
    (eH : (T.induce {u : V | T.IsNonLeaf u}) ≃g SimpleGraph.pathGraph 3) :
    (Fintype.card V = 5 → Nonempty (T ≃g SimpleGraph.pathGraph 5)) ∧
      (Fintype.card V = 6 →
        Nonempty (T ≃g caterpillar6Graph) ∨ Nonempty (T ≃g spider6Graph)) := by
  classical
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let u₀ : V := (eH.symm 0).1; let u₁ : V := (eH.symm 1).1; let u₂ : V := (eH.symm 2).1
  have hu01 : u₀ ≠ u₁ := induce_symm_ne eH (by decide)
  have hu02 : u₀ ≠ u₂ := induce_symm_ne eH (by decide)
  have hu12 : u₁ ≠ u₂ := induce_symm_ne eH (by decide)
  have hadj01 : T.Adj u₀ u₁ :=
    (eH.symm.map_rel_iff (a := (0 : Fin 3)) (b := (1 : Fin 3))).mpr (by decide)
  have hadj12 : T.Adj u₁ u₂ :=
    (eH.symm.map_rel_iff (a := (1 : Fin 3)) (b := (2 : Fin 3))).mpr (by decide)
  have hnl_eq : {u : V | T.IsNonLeaf u} = {u₀, u₁, u₂} := by
    ext x; refine ⟨fun hx ↦ ?_, ?_⟩
    · generalize hidx : eH ⟨x, hx⟩ = idx
      fin_cases idx
      · left; exact congrArg Subtype.val ((eH.symm_apply_eq).mpr hidx.symm).symm
      · right; left; exact congrArg Subtype.val ((eH.symm_apply_eq).mpr hidx.symm).symm
      · right; right; exact congrArg Subtype.val ((eH.symm_apply_eq).mpr hidx.symm).symm
    · rintro (rfl | rfl | rfl) <;> exact (eH.symm _).2
  have hnl_ncard : {u : V | T.IsNonLeaf u}.ncard = 3 := by
    rw [← Nat.card_coe_set_eq]; simpa using Nat.card_congr eH.toEquiv
  have hleaf_part : T.leafSet = T.leafNeighbors u₀ ∪ T.leafNeighbors u₁ ∪ T.leafNeighbors u₂ := by
    ext w; simp only [mem_leafSet_iff, Set.mem_union, mem_leafNeighbors_iff]
    refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨u, hwu, huniq⟩ := hw; have hw' : T.IsLeaf w := ⟨u, hwu, huniq⟩
      have hu_nl : u ∈ ({u₀, u₁, u₂} : Set V) :=
        hnl_eq ▸ hT.connected.isNonLeaf_of_adj_isLeaf (by rwa [Nat.card_eq_fintype_card])
          hwu.symm hw'
      rcases hu_nl with rfl | rfl | rfl
      · exact Or.inl (Or.inl ⟨hwu.symm, hw'⟩)
      · exact Or.inl (Or.inr ⟨hwu.symm, hw'⟩)
      · exact Or.inr ⟨hwu.symm, hw'⟩
    · rintro ((⟨_, hw⟩ | ⟨_, hw⟩) | ⟨_, hw⟩) <;> exact hw
  have hleaf_sum : (T.leafNeighbors u₀).ncard + (T.leafNeighbors u₁).ncard +
      (T.leafNeighbors u₂).ncard = T.leafSet.ncard := by
    rw [hleaf_part, Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨disjoint_leafNeighbors_of_ne hu02, disjoint_leafNeighbors_of_ne hu12⟩)
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_union_eq (disjoint_leafNeighbors_of_ne hu01) (Set.toFinite _) (Set.toFinite _)]
  have hc0_ge : 1 ≤ (T.leafNeighbors u₀).ncard :=
    one_le_ncard_leafNeighbors_of_induce_unique hT h3 eH 0 1 fun z hz ↦ by
      fin_cases z <;> simp_all [pathGraph_adj]
  have hc2_ge : 1 ≤ (T.leafNeighbors u₂).ncard :=
    one_le_ncard_leafNeighbors_of_induce_unique hT h3 eH 2 1 fun z hz ↦ by
      fin_cases z <;> simp_all [pathGraph_adj]
  let e₀ : (T.leafNeighbors u₀ : Set V) ≃ Fin (T.leafNeighbors u₀).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₁ : (T.leafNeighbors u₁ : Set V) ≃ Fin (T.leafNeighbors u₁).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₂ : (T.leafNeighbors u₂ : Set V) ≃ Fin (T.leafNeighbors u₂).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  have hleaf_tot := ncard_leafSet_add_ncard_nonLeafSet hT h3
  refine ⟨fun hcard5 ↦ ?_, fun hcard6 ↦ ?_⟩
  · have hc0 : (T.leafNeighbors u₀).ncard = 1 := by omega
    have hc2 : (T.leafNeighbors u₂).ncard = 1 := by omega
    let l₀ := e₀.symm ⟨0, by omega⟩; let l₂ := e₂.symm ⟨0, by omega⟩
    refine nonempty_iso_fin_of_adj (isTree_pathGraph_of_card (by decide)) hT hcard5
      (fin5Enum l₀.1 u₀ u₁ u₂ l₂.1)
      (fin5Enum_injective (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 0).2)
        (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 1).2)
        (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 2).2) (leafNeighbors_val_ne hu02 l₀ l₂)
        hu01 hu02 (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 0).2).symm
        hu12 (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 1).2).symm
        (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 2).2).symm)
      fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [fin5Enum, pathGraph_adj] at hij ⊢
        all_goals
          first
          | exact absurd hij (by decide) | exact l₀.2.1.symm | exact l₀.2.1
          | exact hadj01 | exact hadj01.symm | exact hadj12 | exact hadj12.symm
          | exact l₂.2.1 | exact l₂.2.1.symm
  · have hcases : ((T.leafNeighbors u₀).ncard = 2 ∧ (T.leafNeighbors u₂).ncard = 1) ∨
        ((T.leafNeighbors u₀).ncard = 1 ∧ (T.leafNeighbors u₂).ncard = 2) ∨
        ((T.leafNeighbors u₀).ncard = 1 ∧ (T.leafNeighbors u₁).ncard = 1 ∧
          (T.leafNeighbors u₂).ncard = 1) := by omega
    rcases hcases with ⟨hc0, hc2⟩ | ⟨hc0, hc2⟩ | ⟨hc0, hc1, hc2⟩
    · exact Or.inl (caterpillar6_of_path3_leaves hT hcard6 hu01 hu02 hu12
        (eH.symm 0).2 (eH.symm 1).2 (eH.symm 2).2 hadj01 hadj12 (by omega) (by omega))
    · exact Or.inl (caterpillar6_of_path3_leaves hT hcard6 hu12.symm hu02.symm hu01.symm
        (eH.symm 2).2 (eH.symm 1).2 (eH.symm 0).2 hadj12.symm hadj01.symm (by omega) (by omega))
    · right
      let l₀ := e₀.symm ⟨0, by omega⟩; let l₁ := e₁.symm ⟨0, by omega⟩
      let l₂ := e₂.symm ⟨0, by omega⟩
      refine nonempty_iso_fin_of_adj isTree_spider6Graph hT hcard6
        (fin6Enum u₁ u₀ l₀.1 u₂ l₂.1 l₁.1)
        (fin6Enum_injective hu01.symm (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 1).2).symm
          hu12 (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 1).2).symm
          (isLeaf_ne_of_isNonLeaf l₁.2.2 (eH.symm 1).2).symm
          (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 0).2).symm hu02
          (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 0).2).symm
          (isLeaf_ne_of_isNonLeaf l₁.2.2 (eH.symm 0).2).symm
          (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 2).2)
          (leafNeighbors_val_ne hu02 l₀ l₂) (leafNeighbors_val_ne hu01 l₀ l₁)
          (isLeaf_ne_of_isNonLeaf l₂.2.2 (eH.symm 2).2).symm
          (isLeaf_ne_of_isNonLeaf l₁.2.2 (eH.symm 2).2).symm
          (leafNeighbors_val_ne hu12 l₁ l₂).symm)
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> simp only [fin6Enum, spider6Graph_adj] at hij ⊢
          all_goals
            first
            | exact absurd hij (by decide) | exact hadj01.symm | exact hadj01
            | exact l₀.2.1 | exact l₀.2.1.symm | exact hadj12 | exact hadj12.symm
            | exact l₂.2.1 | exact l₂.2.1.symm | exact l₁.2.1 | exact l₁.2.1.symm

private lemma tree_iso_pathGraph_six_of_four_nonLeaf_path [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard6 : Fintype.card V = 6)
    (eH : (T.induce {u : V | T.IsNonLeaf u}) ≃g SimpleGraph.pathGraph 4) :
    Nonempty (T ≃g SimpleGraph.pathGraph 6) := by
  classical
  have h3 : 3 ≤ Fintype.card V := by omega
  let u₀ : V := (eH.symm 0).1; let u₁ : V := (eH.symm 1).1
  let u₂ : V := (eH.symm 2).1; let u₃ : V := (eH.symm 3).1
  have hu01 : u₀ ≠ u₁ := induce_symm_ne eH (by decide)
  have hu02 : u₀ ≠ u₂ := induce_symm_ne eH (by decide)
  have hu03 : u₀ ≠ u₃ := induce_symm_ne eH (by decide)
  have hu12 : u₁ ≠ u₂ := induce_symm_ne eH (by decide)
  have hu13 : u₁ ≠ u₃ := induce_symm_ne eH (by decide)
  have hu23 : u₂ ≠ u₃ := induce_symm_ne eH (by decide)
  have hadj01 : T.Adj u₀ u₁ :=
    (eH.symm.map_rel_iff (a := (0 : Fin 4)) (b := (1 : Fin 4))).mpr (by decide)
  have hadj12 : T.Adj u₁ u₂ :=
    (eH.symm.map_rel_iff (a := (1 : Fin 4)) (b := (2 : Fin 4))).mpr (by decide)
  have hadj23 : T.Adj u₂ u₃ :=
    (eH.symm.map_rel_iff (a := (2 : Fin 4)) (b := (3 : Fin 4))).mpr (by decide)
  have hnl_ncard : {u : V | T.IsNonLeaf u}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; simpa using Nat.card_congr eH.toEquiv
  have hleaf_tot := ncard_leafSet_add_ncard_nonLeafSet hT h3
  have hc0_ge : 1 ≤ (T.leafNeighbors u₀).ncard :=
    one_le_ncard_leafNeighbors_of_induce_unique hT h3 eH 0 1 fun z hz ↦ by
      fin_cases z <;> simp_all [pathGraph_adj]
  have hc3_ge : 1 ≤ (T.leafNeighbors u₃).ncard :=
    one_le_ncard_leafNeighbors_of_induce_unique hT h3 eH 3 2 fun z hz ↦ by
      fin_cases z <;> simp_all [pathGraph_adj]
  let e₀ : (T.leafNeighbors u₀ : Set V) ≃ Fin (T.leafNeighbors u₀).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let e₃ : (T.leafNeighbors u₃ : Set V) ≃ Fin (T.leafNeighbors u₃).ncard :=
    Finite.equivFinOfCardEq (Nat.card_coe_set_eq _)
  let l₀ := e₀.symm ⟨0, by omega⟩; let l₃ := e₃.symm ⟨0, by omega⟩
  refine nonempty_iso_fin_of_adj (isTree_pathGraph_of_card (by decide)) hT hcard6
    (fin6Enum l₀.1 u₀ u₁ u₂ u₃ l₃.1)
    (fin6Enum_injective (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 0).2)
      (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 1).2)
      (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 2).2)
      (isLeaf_ne_of_isNonLeaf l₀.2.2 (eH.symm 3).2) (leafNeighbors_val_ne hu03 l₀ l₃)
      hu01 hu02 hu03 (isLeaf_ne_of_isNonLeaf l₃.2.2 (eH.symm 0).2).symm
      hu12 hu13 (isLeaf_ne_of_isNonLeaf l₃.2.2 (eH.symm 1).2).symm
      hu23 (isLeaf_ne_of_isNonLeaf l₃.2.2 (eH.symm 2).2).symm
      (isLeaf_ne_of_isNonLeaf l₃.2.2 (eH.symm 3).2).symm)
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [fin6Enum, pathGraph_adj] at hij ⊢
      all_goals
        first
        | exact absurd hij (by decide) | exact l₀.2.1.symm | exact l₀.2.1
        | exact hadj01 | exact hadj01.symm | exact hadj12 | exact hadj12.symm
        | exact hadj23 | exact hadj23.symm | exact l₃.2.1 | exact l₃.2.1.symm

private lemma not_iso_induce_starGraph_four_of_card_six [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard6 : Fintype.card V = 6)
    (eH : (T.induce {u : V | T.IsNonLeaf u}) ≃g SimpleGraph.starGraph (0 : Fin 4)) :
    False := by
  have h3 : 3 ≤ Fintype.card V := by omega
  have hw12 : (eH.symm 1).1 ≠ (eH.symm 2).1 := induce_symm_ne eH (by decide)
  have hw13 : (eH.symm 1).1 ≠ (eH.symm 3).1 := induce_symm_ne eH (by decide)
  have hw23 : (eH.symm 2).1 ≠ (eH.symm 3).1 := induce_symm_ne eH (by decide)
  have hnl_ncard : {u : V | T.IsNonLeaf u}.ncard = 4 := by
    rw [← Nat.card_coe_set_eq]; simpa using Nat.card_congr eH.toEquiv
  have hleaf_tot := ncard_leafSet_add_ncard_nonLeafSet hT h3
  have hc_ge : ∀ (k : Fin 4), k ≠ 0 → 1 ≤ (T.leafNeighbors (eH.symm k).1).ncard := fun k hk ↦
    one_le_ncard_leafNeighbors_of_induce_unique hT h3 eH k 0 fun z hz ↦ by
      rw [starGraph_adj] at hz; exact hz.2.resolve_left hk
  have hc1 := hc_ge 1 (by decide); have hc2 := hc_ge 2 (by decide); have hc3 := hc_ge 3 (by decide)
  have hsub : T.leafNeighbors (eH.symm 1).1 ∪ T.leafNeighbors (eH.symm 2).1 ∪
      T.leafNeighbors (eH.symm 3).1 ⊆ T.leafSet := by
    intro x hx; simp only [Set.mem_union, mem_leafNeighbors_iff, mem_leafSet_iff] at hx ⊢
    rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_union_eq (Set.disjoint_union_left.mpr
      ⟨disjoint_leafNeighbors_of_ne hw13, disjoint_leafNeighbors_of_ne hw23⟩)
      (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq (disjoint_leafNeighbors_of_ne hw12) (Set.toFinite _) (Set.toFinite _)] at hle
  omega

private lemma iso_starGraph_of_ncard_isNonLeaf_eq_one [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (h3 : 3 ≤ Fintype.card V) (h1 : {u : V | T.IsNonLeaf u}.ncard = 1)
    {m : ℕ} (hm : m + 1 = Fintype.card V) :
    Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin (m + 1))) := by
  obtain ⟨c, _, _, hleaves, ⟨e1⟩⟩ := hT.eq_starGraph_of_ncard_isNonLeaf_eq_one h1
  have htot := ncard_leafSet_add_ncard_nonLeafSet hT h3
  have hc_deg : (T.leafNeighbors c).ncard = m := by rw [← hleaves]; omega
  exact ⟨e1.trans ((starGraphOptionCongr hc_deg).trans (starGraphOptionIso m))⟩

end TreeIsoHelpers

section SmallTreeClassification

variable {V W : Type*}

/-- Every tree on `1` vertex is isomorphic to $P_1$. -/
theorem isTree_iso_of_card_eq_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 1) :
    Nonempty (T ≃g SimpleGraph.pathGraph 1) := by
  let e : V ≃ Fin 1 := Fintype.equivFinOfCardEq hcard
  exact nonempty_iso_of_tree_equiv hT (isTree_pathGraph_of_card (by decide)) e fun u v huv ↦
    absurd (e.injective (Subsingleton.elim (e u) (e v))) huv.ne

/-- Every tree on `2` vertices is isomorphic to $P_2$. -/
theorem isTree_iso_of_card_eq_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 2) :
    Nonempty (T ≃g SimpleGraph.pathGraph 2) := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀⟩ := hT.connected.nonempty; obtain ⟨v₁, hv₁⟩ := exists_ne v₀
  obtain ⟨p⟩ := hT.connected v₀ v₁
  have hadj : T.Adj v₀ p.snd := p.adj_snd (Walk.not_nil_of_ne hv₁.symm)
  let f : Fin 2 → V := ![v₀, p.snd]
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [f, hadj.ne, hadj.ne.symm]
  exact nonempty_iso_fin_of_adj (isTree_pathGraph_of_card (by decide)) hT hcard f hf_inj
    fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp only [f, pathGraph_adj] at hij ⊢
      all_goals first | exact absurd hij (by decide) | exact hadj | exact hadj.symm

/-- Every tree on `3` vertices is isomorphic to $P_3$. -/
theorem isTree_iso_of_card_eq_three [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 3) :
    Nonempty (T ≃g SimpleGraph.pathGraph 3) := by
  have hlo := one_le_ncard_nonLeafSet hT (by omega)
  have hhi := ncard_nonLeafSet_add_two_le_card hT (by omega)
  obtain ⟨e1⟩ := iso_starGraph_of_ncard_isNonLeaf_eq_one hT (by omega) (by omega) (m :=
    2) (by omega)
  obtain ⟨e3⟩ := nonempty_iso_starGraph_two_pathGraph_three
  exact ⟨(e1.trans (starGraphOptionIso 2).symm).trans e3⟩

/-- Every tree on `4` vertices is isomorphic to $P_4$ or $K_{1, 3}$. -/
theorem isTree_iso_of_card_eq_four [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 4) :
    Nonempty (T ≃g SimpleGraph.pathGraph 4) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 4)) := by
  have hlo := one_le_ncard_nonLeafSet hT (by omega)
  have hhi := ncard_nonLeafSet_add_two_le_card hT (by omega)
  have hk : {u : V | T.IsNonLeaf u}.ncard = 1 ∨ {u : V | T.IsNonLeaf u}.ncard = 2 := by omega
  rcases hk with h1 | h2
  · exact Or.inr (iso_starGraph_of_ncard_isNonLeaf_eq_one hT (by omega) h1 (by omega))
  · left
    obtain ⟨a, b, ha1, hb1, hab, ⟨e1⟩⟩ :=
      exists_doubleStar_of_ncard_isNonLeaf_eq_two hT (by omega) h2
    obtain ⟨e3⟩ := nonempty_iso_doubleStar_one_one_pathGraph_four
    exact ⟨(e1.trans (doubleStarCongr (by omega) (by omega))).trans e3⟩

/-- Every tree on `5` vertices is isomorphic to $P_5$, $K_{1, 4}$, or `caterpillar5Graph`. -/
theorem isTree_iso_of_card_eq_five [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 5) :
    Nonempty (T ≃g SimpleGraph.pathGraph 5) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 5)) ∨
      Nonempty (T ≃g caterpillar5Graph) := by
  classical
  have hlo := one_le_ncard_nonLeafSet hT (by omega)
  have hhi := ncard_nonLeafSet_add_two_le_card hT (by omega)
  have hk : {u : V | T.IsNonLeaf u}.ncard = 1 ∨ {u : V | T.IsNonLeaf u}.ncard = 2 ∨
      {u : V | T.IsNonLeaf u}.ncard = 3 := by omega
  rcases hk with h1 | h2 | h3'
  · exact Or.inr (Or.inl (iso_starGraph_of_ncard_isNonLeaf_eq_one hT (by omega) h1 (by omega)))
  · right; right
    obtain ⟨a, b, ha1, hb1, hab, ⟨e1⟩⟩ :=
      exists_doubleStar_of_ncard_isNonLeaf_eq_two hT (by omega) h2
    obtain ⟨e3⟩ := nonempty_iso_doubleStar_one_two_caterpillar5
    have hcases : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨(e1.trans (doubleStarCongr ha hb)).trans e3⟩
    · exact ⟨((e1.trans (doubleStarCongr ha hb)).trans
        (SimpleGraph.doubleStarCommIso 2 1)).trans e3⟩
  · left
    obtain ⟨hH, hH_card⟩ := isTree_induce_nonLeafSet_card hT (by omega) h3'
    obtain ⟨eH⟩ := isTree_iso_of_card_eq_three hH hH_card
    exact (tree_iso_of_three_nonLeaf_path hT (by omega) eH).1 hcard

/-- Every tree on `6` vertices is isomorphic to $P_6$, `caterpillar6Graph`, $S(2, 2)$,
$S(1, 3)$, $K_{1, 5}$, or `spider6Graph`. -/
theorem isTree_iso_of_card_eq_six [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 6) :
    Nonempty (T ≃g SimpleGraph.pathGraph 6) ∨
      Nonempty (T ≃g caterpillar6Graph) ∨
      Nonempty (T ≃g SimpleGraph.doubleStar 2 2) ∨
      Nonempty (T ≃g SimpleGraph.doubleStar 1 3) ∨
      Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 6)) ∨
      Nonempty (T ≃g spider6Graph) := by
  classical
  have hlo := one_le_ncard_nonLeafSet hT (by omega)
  have hhi := ncard_nonLeafSet_add_two_le_card hT (by omega)
  have hk : {u : V | T.IsNonLeaf u}.ncard = 1 ∨ {u : V | T.IsNonLeaf u}.ncard = 2 ∨
      {u : V | T.IsNonLeaf u}.ncard = 3 ∨ {u : V | T.IsNonLeaf u}.ncard = 4 := by omega
  rcases hk with h1 | h2 | h3' | h4
  · right; right; right; right; left
    exact iso_starGraph_of_ncard_isNonLeaf_eq_one hT (by omega) h1 (by omega)
  · right; right
    obtain ⟨a, b, ha1, hb1, hab, ⟨e1⟩⟩ :=
      exists_doubleStar_of_ncard_isNonLeaf_eq_two hT (by omega) h2
    have hcases : (a = 2 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨e1.trans (doubleStarCongr ha hb)⟩
    · right; left; exact ⟨e1.trans (doubleStarCongr ha hb)⟩
    · right; left
      exact ⟨(e1.trans (doubleStarCongr ha hb)).trans (SimpleGraph.doubleStarCommIso 3 1)⟩
  · obtain ⟨hH, hH_card⟩ := isTree_induce_nonLeafSet_card hT (by omega) h3'
    obtain ⟨eH⟩ := isTree_iso_of_card_eq_three hH hH_card
    rcases (tree_iso_of_three_nonLeaf_path hT (by omega) eH).2 hcard with hcat | hsp
    · right; left; exact hcat
    · right; right; right; right; right; exact hsp
  · left
    obtain ⟨hH, hH_card⟩ := isTree_induce_nonLeafSet_card hT (by omega) h4
    rcases isTree_iso_of_card_eq_four hH hH_card with hpath | hstar
    · obtain ⟨eH⟩ := hpath; exact tree_iso_pathGraph_six_of_four_nonLeaf_path hT hcard eH
    · obtain ⟨eH⟩ := hstar; exact False.elim (not_iso_induce_starGraph_four_of_card_six hT hcard eH)

end SmallTreeClassification

section AppendixASummary

variable {V W : Type*}

/-- Every tree on `1` vertex has 3-coloring diameter `1`. -/
theorem diam_threeColoringGraph_of_card_eq_one [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 1) : (threeColoringGraph T).diam = 1 := by
  obtain ⟨e⟩ := isTree_iso_of_card_eq_one hT hcard
  rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_pathGraph_one

/-- Every tree on `2` vertices has 3-coloring diameter `3`. -/
theorem diam_threeColoringGraph_of_card_eq_two [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 2) : (threeColoringGraph T).diam = 3 := by
  obtain ⟨e⟩ := isTree_iso_of_card_eq_two hT hcard
  rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_pathGraph_two

/-- Every tree on `3` vertices has 3-coloring diameter `4`. -/
theorem diam_threeColoringGraph_of_card_eq_three [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 3) : (threeColoringGraph T).diam = 4 := by
  obtain ⟨e⟩ := isTree_iso_of_card_eq_three hT hcard
  rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_pathGraph_three

/-- Every tree on `4` vertices has 3-coloring diameter `6`. -/
theorem diam_threeColoringGraph_of_card_eq_four [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 4) : (threeColoringGraph T).diam = 6 := by
  rcases isTree_iso_of_card_eq_four hT hcard with h1 | h2
  · obtain ⟨e⟩ := h1; rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_pathGraph_four
  · obtain ⟨e⟩ := h2; rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_starGraph_four

/-- Every tree on `5` vertices has 3-coloring diameter `7`. -/
theorem diam_threeColoringGraph_of_card_eq_five [Fintype V] {T : SimpleGraph V} (hT : T.IsTree)
    (hcard : Fintype.card V = 5) : (threeColoringGraph T).diam = 7 := by
  rcases isTree_iso_of_card_eq_five hT hcard with h1 | h2 | h3
  · obtain ⟨e⟩ := h1; rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_pathGraph_five
  · obtain ⟨e⟩ := h2; rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_starGraph_five
  · obtain ⟨e⟩ := h3; rw [diam_threeColoringGraph_congr e]
    exact diam_threeColoringGraph_caterpillar5Graph

/-- For each $n \le 5$, all trees on $n$ vertices have the same 3-coloring diameter. -/
theorem diam_threeColoringGraph_eq_of_card_le_five [Fintype V] [Fintype W]
    {T₁ : SimpleGraph V} {T₂ : SimpleGraph W} (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard₁ : Fintype.card V ≤ 5) (heq : Fintype.card V = Fintype.card W) :
    (threeColoringGraph T₁).diam = (threeColoringGraph T₂).diam := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT₁.connected.nonempty
  have hW : Fintype.card W = Fintype.card V := heq.symm
  interval_cases hn : Fintype.card V
  · rw [diam_threeColoringGraph_of_card_eq_one hT₁ hn,
    diam_threeColoringGraph_of_card_eq_one hT₂ hW]
  · rw [diam_threeColoringGraph_of_card_eq_two hT₁ hn,
    diam_threeColoringGraph_of_card_eq_two hT₂ hW]
  · rw [diam_threeColoringGraph_of_card_eq_three hT₁ hn,
      diam_threeColoringGraph_of_card_eq_three hT₂ hW]
  · rw [diam_threeColoringGraph_of_card_eq_four hT₁ hn,
      diam_threeColoringGraph_of_card_eq_four hT₂ hW]
  · rw [diam_threeColoringGraph_of_card_eq_five hT₁ hn,
      diam_threeColoringGraph_of_card_eq_five hT₂ hW]

private lemma diam_threeColoringGraph_card_six_cases [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 6) :
    ((threeColoringGraph T).diam = 11 ∧ Nonempty (T ≃g SimpleGraph.pathGraph 6)) ∨
      ((threeColoringGraph T).diam = 10 ∧ Nonempty (T ≃g caterpillar6Graph)) ∨
      ((threeColoringGraph T).diam = 9 ∧
        (Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 6)) ∨
          Nonempty (T ≃g SimpleGraph.doubleStar 2 2) ∨
          Nonempty (T ≃g SimpleGraph.doubleStar 1 3) ∨
          Nonempty (T ≃g spider6Graph))) := by
  rcases isTree_iso_of_card_eq_six hT hcard with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨e⟩ := h1; exact Or.inl ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_pathGraph_six, ⟨e⟩⟩
  · obtain ⟨e⟩ := h2; exact Or.inr (Or.inl ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_caterpillar6Graph, ⟨e⟩⟩)
  · obtain ⟨e⟩ := h3; exact Or.inr (Or.inr ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_doubleStar_two_two,
      Or.inr (Or.inl ⟨e⟩)⟩)
  · obtain ⟨e⟩ := h4; exact Or.inr (Or.inr ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_doubleStar_one_three,
      Or.inr (Or.inr (Or.inl ⟨e⟩))⟩)
  · obtain ⟨e⟩ := h5; exact Or.inr (Or.inr ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_starGraph_six,
      Or.inl ⟨e⟩⟩)
  · obtain ⟨e⟩ := h6; exact Or.inr (Or.inr ⟨by
      rw [diam_threeColoringGraph_congr e]; exact diam_threeColoringGraph_spider6Graph,
      Or.inr (Or.inr (Or.inr ⟨e⟩))⟩)

/-- Among all trees on `6` vertices, $P_6$ is the unique tree up to isomorphism attaining the
maximum 3-coloring diameter `11`. -/
theorem diam_threeColoringGraph_card_six_max_iff [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 6) :
    (threeColoringGraph T).diam ≤ 11 ∧
      ((threeColoringGraph T).diam = 11 ↔ Nonempty (T ≃g SimpleGraph.pathGraph 6)) := by
  rcases diam_threeColoringGraph_card_six_cases hT hcard with ⟨hd, he⟩ | hother
  · exact ⟨by omega, ⟨fun _ ↦ he, fun _ ↦ hd⟩⟩
  · have hle : (threeColoringGraph T).diam ≤ 10 := by
      rcases hother with ⟨hd, _⟩ | ⟨hd, _⟩ <;> omega
    exact ⟨by omega, ⟨fun h ↦ by omega, fun ⟨e⟩ ↦ by
      rw [diam_threeColoringGraph_congr e, diam_threeColoringGraph_pathGraph_six] at hle; omega⟩⟩

/-- Among all trees on `6` vertices, the minimum 3-coloring diameter is `9`, attained if and
only if the tree is isomorphic to $K_{1, 5}$, $S(2, 2)$, $S(1, 3)$, or `spider6Graph`. -/
theorem diam_threeColoringGraph_card_six_min_iff [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hcard : Fintype.card V = 6) :
    9 ≤ (threeColoringGraph T).diam ∧
      ((threeColoringGraph T).diam = 9 ↔
        Nonempty (T ≃g SimpleGraph.starGraph (0 : Fin 6)) ∨
          Nonempty (T ≃g SimpleGraph.doubleStar 2 2) ∨
          Nonempty (T ≃g SimpleGraph.doubleStar 1 3) ∨
          Nonempty (T ≃g spider6Graph)) := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · rcases diam_threeColoringGraph_card_six_cases hT hcard with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨hd,
    _⟩ <;> omega
  · intro hd9
    rcases diam_threeColoringGraph_card_six_cases hT hcard with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, he⟩
    · omega
    · omega
    · exact he
  · rintro (h1 | h2 | h3 | h4)
    · obtain ⟨e⟩ := h1; rw [diam_threeColoringGraph_congr e]
      exact diam_threeColoringGraph_starGraph_six
    · obtain ⟨e⟩ := h2; rw [diam_threeColoringGraph_congr e]
      exact diam_threeColoringGraph_doubleStar_two_two
    · obtain ⟨e⟩ := h3; rw [diam_threeColoringGraph_congr e]
      exact diam_threeColoringGraph_doubleStar_one_three
    · obtain ⟨e⟩ := h4; rw [diam_threeColoringGraph_congr e]
      exact diam_threeColoringGraph_spider6Graph

/-- The sorted degree sequence of `spider6Graph` is `(3, 2, 2, 1, 1, 1)`. -/
theorem spider6Graph_degree_list :
    (Finset.univ.val.map fun v : Fin 6 ↦ spider6Graph.degree v).sort (· ≥ ·) =
      [3, 2, 2, 1, 1, 1] := by
  have hperm : ((Finset.univ.val.map fun v : Fin 6 ↦ spider6Graph.degree v).sort (· ≥ ·)).Perm
      [3, 2, 2, 1, 1, 1] := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    decide
  exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (by decide)

/-- `spider6Graph` is not isomorphic to $K_{1, 5}$, $S(2, 2)$, or $S(1, 3)$. -/
theorem not_iso_spider6Graph_star_or_doubleStar :
    ¬ Nonempty (spider6Graph ≃g SimpleGraph.starGraph (0 : Fin 6)) ∧
      ¬ Nonempty (spider6Graph ≃g SimpleGraph.doubleStar 2 2) ∧
      ¬ Nonempty (spider6Graph ≃g SimpleGraph.doubleStar 1 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have hdeg := e.degree_eq 1
    have h1 : spider6Graph.degree 1 = 2 := by decide
    have h2 : (SimpleGraph.starGraph (0 : Fin 6)).degree (e 1) ≠ 2 := by
      generalize e 1 = w; fin_cases w <;> decide
    omega
  · rintro ⟨e⟩
    have hdeg := e.degree_eq 1
    have h1 : spider6Graph.degree 1 = 2 := by decide
    have h2 : (SimpleGraph.doubleStar 2 2).degree (e 1) ≠ 2 := by
      rcases e 1 with (none | i) | (none | j) <;>
        try { fin_cases i } <;> try { fin_cases j } <;> decide +revert
    omega
  · rintro ⟨e⟩
    have hdeg := e.symm.degree_eq (.inr none)
    have h1 : (SimpleGraph.doubleStar 1 3).degree (.inr none) = 4 := by decide
    have h2 : spider6Graph.degree (e.symm (.inr none)) ≠ 4 := by
      generalize e.symm (.inr none) = w; fin_cases w <;> decide
    omega

end AppendixASummary

end Papers.arxiv_2512_03789
