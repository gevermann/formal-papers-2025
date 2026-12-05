module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, T. Devini de Mel, "A
   Classification of Long-Refinement Graphs for Colour Refinement", arXiv:2510.20802,
   https://arxiv.org/abs/2510.20802. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20802.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Find

/-!
# Reverse-Engineering Long-Refinement Graphs: Tail Pairs and Canonical Template

This module formalizes the first half of Section 4 (`sec:rev-eng`, `main.tex:568-669`) of Sandra
Kiefer and T. Devini de Mel, *A Classification of Long-Refinement Graphs for Colour Refinement*
(`arXiv:2510.20802`), under standard Lean axioms:

* The threshold iteration `pairRound` (`p`), the pair/singleton decomposition `π^p = π_P ∪ π_S`,
  and the ordered sequence of splitting pairs `P_0, ..., P_{nP - 1}` (1-indexed `P_1, ..., P_{nP}`
  in `main.tex`).
* **Lemma 4.1** (`lem:successive-matching`): perfect matching between successive pairs `P_i` and
  `P_{i+1}`, and balance of `P_{i+1}` with respect to all classes outside `P_i`.
* **Proposition 4.2** (`prop:p1neqakbk`): `P_1 ∉ {A_p, B_p}`.
* **Lemma 4.3** (`lem:C_p-1`): `|A_p| = |B_p| = 2` (`A_p, B_p ∈ π_P`) and `|C_{p-1}| = 4`, with
  `{A_p, B_p} = {P_a, P_b}`, `2 ≤ a < b < nP` (0-indexed), `nP ≥ 4`, `p ≥ 3`.
* **Lemma 4.4** (`lem:P_1-P_aP_b`): exact adjacencies of `P_1` to `P_a`, `P_b`, `P_2`, and all
  other classes of `π^p`.
* **Lemma 4.5** (`lem:non-successive-pairs`): every singleton-pair bipartite graph is empty or
  `K_{1,2}`, and every non-successive pair bipartite graph outside `(P_1, P_a), (P_1, P_b)` is
  empty or `K_{2,2}`.
* **Lemma 4.6** (`lem:bdista`): `b ∈ {a + 1, a + 2}`.
* The canonical coordinate structure `LRTemplate` and isomorphism theorem `exists_lrTemplate_iso`.
-/

public section

namespace Papers.arxiv_2510_20802

open Finset Cslib.SetPartition PaperLib

/-! ### Canonical `LRTemplate` graph carrier -/

/-- Canonical combinatorial coordinate template of a long-refinement graph of order
`2 * nP + nS > 1`, induced by its pair-splitting tail `P_0, ..., P_{nP - 1}` and singletons
`S_0, ..., S_{nS - 1}` (Lemmas 4.1, 4.4, and 4.5). -/
@[ext]
structure LRTemplate where
  /-- Number of pairs `|π_P|` in `π^p`. -/
  nP : ℕ
  /-- Number of singletons `|π_S|` in `π^p`. -/
  nS : ℕ
  /-- Zero-indexed position `a` of `A_p = P_a` (`a + 1` in 1-indexed paper notation). -/
  a : ℕ
  /-- Zero-indexed position `b` of `B_p = P_b` (`b + 1` in 1-indexed paper notation). -/
  b : ℕ
  /-- Whether pair `P_i` contains an internal edge (`u_i ~ v_i`). -/
  internalEdge : Fin nP → Bool
  /-- Symmetric boolean matrix recording `K_{2,2}` joins between non-successive pairs. -/
  pairK22 : Fin nP → Fin nP → Bool
  /-- Boolean matrix recording `K_{1,2}` joins between singleton `s` and pair `P_i`. -/
  singPair : Fin nS → Fin nP → Bool
  /-- Symmetric irreflexive boolean matrix recording edges between singletons. -/
  singEdge : Fin nS → Fin nS → Bool
  /-- Symmetry of `pairK22`. -/
  pairK22_symm : ∀ i j, pairK22 i j = pairK22 j i
  /-- `pairK22` vanishes on self, consecutive pairs, `(0, a)`, and `(0, b)`. -/
  pairK22_clean : ∀ i j : Fin nP,
    (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∨ (i.1 = 0 ∧ (j.1 = a ∨ j.1 = b)) ∨
      (j.1 = 0 ∧ (i.1 = a ∨ i.1 = b)) → pairK22 i j = false
  /-- Symmetry of `singEdge`. -/
  singEdge_symm : ∀ s₁ s₂, singEdge s₁ s₂ = singEdge s₂ s₁
  /-- Irreflexivity of `singEdge`. -/
  singEdge_irrefl : ∀ s, singEdge s s = false

/-- Vertex type `(Fin T.nP × Bool) ⊕ Fin T.nS` of an `LRTemplate`: `Sum.inl (i, false)` is `u_i`,
`Sum.inl (i, true)` is `v_i`, and `Sum.inr s` is singleton `s`. -/
abbrev LRVertex (T : LRTemplate) : Type :=
  (Fin T.nP × Bool) ⊕ Fin T.nS

/-- Decidable adjacency boolean predicate of an `LRTemplate`. -/
@[expose] def LRTemplate.adjBool (T : LRTemplate) : LRVertex T → LRVertex T → Bool
  | .inl (i, β₁), .inl (j, β₂) =>
    if i.1 = j.1 then (β₁ != β₂) && T.internalEdge i
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then β₁ == β₂
    else if i.1 = 0 ∧ j.1 = T.a then !β₁
    else if j.1 = 0 ∧ i.1 = T.a then !β₂
    else if i.1 = 0 ∧ j.1 = T.b then β₁
    else if j.1 = 0 ∧ i.1 = T.b then β₂
    else T.pairK22 i j
  | .inl (i, _), .inr s => T.singPair s i
  | .inr s, .inl (i, _) => T.singPair s i
  | .inr s₁, .inr s₂ => T.singEdge s₁ s₂

theorem LRTemplate.adjBool_eq_match (T : LRTemplate) (x y : LRVertex T) :
    T.adjBool x y =
      match x, y with
      | .inl (i, β₁), .inl (j, β₂) =>
        if i.1 = j.1 then (β₁ != β₂) && T.internalEdge i
        else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then β₁ == β₂
        else if i.1 = 0 ∧ j.1 = T.a then !β₁ else if j.1 = 0 ∧ i.1 = T.a then !β₂
        else if i.1 = 0 ∧ j.1 = T.b then β₁ else if j.1 = 0 ∧ i.1 = T.b then β₂
        else T.pairK22 i j
      | .inl (i, _), .inr s => T.singPair s i
      | .inr s, .inl (i, _) => T.singPair s i
      | .inr s₁, .inr s₂ => T.singEdge s₁ s₂ := by
  cases x <;> cases y <;> rfl

private lemma LRTemplate.adjBool_symm (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b) :
    ∀ x y : LRVertex T, T.adjBool x y = T.adjBool y x
  | .inl (i, β₁), .inl (j, β₂) => by
    dsimp only [LRTemplate.adjBool]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    all_goals first
      | rfl
      | (have hij : i = j := Fin.ext h1; subst hij; cases β₁ <;> cases β₂ <;> rfl)
      | (cases β₁ <;> cases β₂ <;> rfl)
      | (exfalso; omega)
      | exact T.pairK22_symm i j
  | .inl _, .inr _ => rfl
  | .inr _, .inl _ => rfl
  | .inr s₁, .inr s₂ => T.singEdge_symm s₁ s₂

private lemma LRTemplate.adjBool_irrefl (T : LRTemplate) :
    ∀ x : LRVertex T, T.adjBool x x = false
  | .inl (_, _) => by simp [LRTemplate.adjBool]
  | .inr s => T.singEdge_irrefl s

/-- The canonical finite simple graph `SimpleGraph (LRVertex T)` generated by an `LRTemplate`. -/
@[expose] def LRTemplate.toGraph (T : LRTemplate) : SimpleGraph (LRVertex T) where
  Adj x y := T.adjBool x y = true ∧ T.adjBool y x = true
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rw [T.adjBool_irrefl x] at h; exact Bool.false_ne_true h.1⟩

/-- Computable decidable adjacency for `LRTemplate.toGraph`. -/
instance instDecidableRelLRTemplateToGraph (T : LRTemplate) :
    DecidableRel T.toGraph.Adj := fun x y ↦
  inferInstanceAs (Decidable (T.adjBool x y = true ∧ T.adjBool y x = true))

/-- Under `2 ≤ T.a < T.b`, `T.toGraph.Adj x y ↔ T.adjBool x y = true`. -/
theorem LRTemplate.toGraph_adj_iff (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (x y : LRVertex T) :
    T.toGraph.Adj x y ↔ T.adjBool x y = true := by
  change T.adjBool x y = true ∧ T.adjBool y x = true ↔ T.adjBool x y = true
  rw [T.adjBool_symm ha hab y x, and_self]

/-- The pair set `P_i = {(i, false), (i, true)}` in `LRVertex T`. -/
@[expose] def LRTemplate.pairSet (T : LRTemplate) (i : Fin T.nP) : Finset (LRVertex T) :=
  {.inl (i, false), .inl (i, true)}

theorem LRTemplate.pairSet_eq_pair (T : LRTemplate) (i : Fin T.nP) :
    T.pairSet i = {.inl (i, false), .inl (i, true)} := rfl

/-- The singleton set `S_s = {Sum.inr s}` in `LRVertex T`. -/
@[expose] def LRTemplate.singSet (T : LRTemplate) (s : Fin T.nS) : Finset (LRVertex T) :=
  {.inr s}

theorem LRTemplate.singSet_eq_singleton (T : LRTemplate) (s : Fin T.nS) :
    T.singSet s = {.inr s} := rfl

/-- Total order of `T.toGraph` is `2 * T.nP + T.nS`. -/
theorem LRTemplate.card_vertex (T : LRTemplate) :
    Fintype.card (LRVertex T) = 2 * T.nP + T.nS := by
  simp [LRVertex, Nat.mul_comm]

/-- Number of edges between vertex `(.inl (i, β))` and pair `P_j` in `T.toGraph`. -/
theorem LRTemplate.degInto_pair_pair (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (i j : Fin T.nP) (β : Bool) :
    degInto T.toGraph (T.pairSet j) (.inl (i, β)) =
      if i.1 = j.1 then (T.internalEdge i).toNat
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
      else if i.1 = 0 ∧ j.1 = T.a then (if β then 0 else 2)
      else if j.1 = 0 ∧ i.1 = T.a then 1
      else if i.1 = 0 ∧ j.1 = T.b then (if β then 2 else 0)
      else if j.1 = 0 ∧ i.1 = T.b then 1
      else 2 * (T.pairK22 i j).toNat := by
  have hne : (.inl (j, false) : LRVertex T) ≠ .inl (j, true) := fun h ↦
    Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj h))
  change degInto T.toGraph ({.inl (j, false)} ∪ {.inl (j, true)}) (.inl (i, β)) = _
  rw [degInto_union (disjoint_singleton.2 hne), degInto_singleton, degInto_singleton]
  simp only [T.toGraph_adj_iff ha hab, LRTemplate.adjBool]
  by_cases h0 : i.1 = j.1
  · simp only [h0, ↓reduceIte]; cases β <;> cases T.internalEdge i <;> rfl
  · by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · simp only [h0, h1, ↓reduceIte]; cases β <;> rfl
    · simp only [h0, h1, ↓reduceIte]
      by_cases h2 : i.1 = 0 ∧ j.1 = T.a
      · simp only [h2, and_self, ↓reduceIte]; cases β <;> rfl
      · simp only [h2, ↓reduceIte]
        by_cases h3 : j.1 = 0 ∧ i.1 = T.a
        · simp only [h3, and_self, ↓reduceIte]; rfl
        · simp only [h3, ↓reduceIte]
          by_cases h4 : i.1 = 0 ∧ j.1 = T.b
          · simp only [h4, and_self, ↓reduceIte]; cases β <;> rfl
          · simp only [h4, ↓reduceIte]
            by_cases h5 : j.1 = 0 ∧ i.1 = T.b
            · simp only [h5, and_self, ↓reduceIte]; rfl
            · simp only [h5, ↓reduceIte]; cases T.pairK22 i j <;> rfl

/-- Number of edges between vertex `(.inl (i, β))` and singleton `S_s` in `T.toGraph`. -/
theorem LRTemplate.degInto_pair_sing (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (i : Fin T.nP) (s : Fin T.nS) (β : Bool) :
    degInto T.toGraph (T.singSet s) (.inl (i, β)) = (T.singPair s i).toNat := by
  dsimp [LRTemplate.singSet]; rw [degInto_singleton]
  simp only [T.toGraph_adj_iff ha hab, LRTemplate.adjBool]; cases T.singPair s i <;> rfl

/-- Number of edges between singleton `S_s` and pair `P_j` in `T.toGraph`. -/
theorem LRTemplate.degInto_sing_pair (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (s : Fin T.nS) (j : Fin T.nP) :
    degInto T.toGraph (T.pairSet j) (.inr s) = 2 * (T.singPair s j).toNat := by
  have hne : (.inl (j, false) : LRVertex T) ≠ .inl (j, true) := fun h ↦
    Bool.false_ne_true (congrArg Prod.snd (Sum.inl.inj h))
  change degInto T.toGraph ({.inl (j, false)} ∪ {.inl (j, true)}) (.inr s) = _
  rw [degInto_union (disjoint_singleton.2 hne), degInto_singleton, degInto_singleton]
  simp only [T.toGraph_adj_iff ha hab, LRTemplate.adjBool]; cases T.singPair s j <;> rfl

/-- Number of edges between singleton `S_{s₁}` and singleton `S_{s₂}` in `T.toGraph`. -/
theorem LRTemplate.degInto_sing_sing (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (s₁ s₂ : Fin T.nS) :
    degInto T.toGraph (T.singSet s₂) (.inr s₁) = (T.singEdge s₁ s₂).toNat := by
  dsimp [LRTemplate.singSet]; rw [degInto_singleton]
  simp only [T.toGraph_adj_iff ha hab, LRTemplate.adjBool]; cases T.singEdge s₁ s₂ <;> rfl

private lemma lrVertex_univ_biUnion (T : LRTemplate) :
    (univ : Finset (LRVertex T)) = (univ : Finset (Fin T.nP)).biUnion T.pairSet ∪
      (univ : Finset (Fin T.nS)).biUnion T.singSet := by
  ext (⟨i, false | true⟩ | s) <;> simp [LRTemplate.pairSet, LRTemplate.singSet]

private lemma lrVertex_partition_disj (T : LRTemplate) :
    Disjoint ((univ : Finset (Fin T.nP)).biUnion T.pairSet)
      ((univ : Finset (Fin T.nS)).biUnion T.singSet) ∧
    ((univ : Finset (Fin T.nP)) : Set (Fin T.nP)).PairwiseDisjoint T.pairSet ∧
    ((univ : Finset (Fin T.nS)) : Set (Fin T.nS)).PairwiseDisjoint T.singSet := by
  refine ⟨Finset.disjoint_left.2 fun x h1 h2 ↦ ?_, fun i _ j _ hij ↦ Finset.disjoint_left.2 ?_,
    fun s₁ _ s₂ _ hs ↦ Finset.disjoint_left.2 ?_⟩
  · simp only [mem_biUnion, mem_univ, true_and, LRTemplate.pairSet, LRTemplate.singSet,
      mem_insert, mem_singleton] at h1 h2
    obtain ⟨_, h1'⟩ := h1; obtain ⟨_, rfl⟩ := h2; rcases h1' with h | h <;> cases h
  · intro x h1 h2; simp only [LRTemplate.pairSet, mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h | h <;>
      exact hij (congrArg Prod.fst (Sum.inl.inj h))
  · intro x h1 h2; simp only [LRTemplate.singSet, mem_singleton] at h1 h2
    exact hs (Sum.inr.inj (h1.symm.trans h2))

private lemma degInto_pair_pair_decomp (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (i j : Fin T.nP) (β : Bool) :
    degInto T.toGraph (T.pairSet j) (.inl (i, β)) =
      (if j.1 = i.1 then (T.internalEdge i).toNat else 0) +
      (if j.1 + 1 = i.1 then 1 else 0) +
      (if j.1 = i.1 + 1 then 1 else 0) +
      (if i.1 = 0 ∧ j.1 = T.a then (if β then 0 else 2) else 0) +
      (if i.1 = 0 ∧ j.1 = T.b then (if β then 2 else 0) else 0) +
      (if j.1 = 0 ∧ (i.1 = T.a ∨ i.1 = T.b) then 1 else 0) +
      2 * (T.pairK22 i j).toNat := by
  rw [T.degInto_pair_pair ha hab]
  by_cases hc : (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∨ (i.1 = 0 ∧ (j.1 = T.a ∨ j.1 = T.b)) ∨
      (j.1 = 0 ∧ (i.1 = T.a ∨ i.1 = T.b))
  · rw [T.pairK22_clean i j hc, Bool.toNat_false, mul_zero, add_zero]
    split_ifs <;> omega
  · split_ifs <;> omega

/-- Exact degree formula for a pair vertex `(.inl (i, β))` in `T.toGraph` (`2 ≤ a < b < nP`). -/
theorem LRTemplate.degree_pair (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b)
    (hb : T.b < T.nP) (i : Fin T.nP) (β : Bool) :
    T.toGraph.degree (.inl (i, β)) =
      (T.internalEdge i).toNat +
      (if 0 < i.1 then 1 else 0) +
      (if i.1 + 1 < T.nP then 1 else 0) +
      (if i.1 = 0 then 2 else if i.1 = T.a ∨ i.1 = T.b then 1 else 0) +
      2 * (univ.filter (fun j : Fin T.nP ↦ T.pairK22 i j = true)).card +
      (univ.filter (fun s : Fin T.nS ↦ T.singPair s i = true)).card := by
  obtain ⟨hdPS, hdP, hdS⟩ := lrVertex_partition_disj T
  rw [← degInto_univ, lrVertex_univ_biUnion T, degInto_union hdPS,
    degInto_biUnion _ _ hdP, degInto_biUnion _ _ hdS]
  have hsing : ∑ s : Fin T.nS, degInto T.toGraph (T.singSet s) (.inl (i, β)) =
      (univ.filter (fun s : Fin T.nS ↦ T.singPair s i = true)).card := by
    rw [Finset.card_filter]
    exact sum_congr rfl fun s _ ↦ by rw [T.degInto_pair_sing ha hab]; cases T.singPair s i <;> rfl
  rw [hsing]; congr 1
  have s_at : ∀ (m c : ℕ),
      (∑ j : Fin T.nP, if j.1 = m then c else 0) = if m < T.nP then c else 0 := by
    intro m c
    by_cases hm : m < T.nP
    · have he : ∀ j : Fin T.nP, (j.1 = m) ↔ (j = ⟨m, hm⟩) :=
        fun _ ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
      simp [hm, he]
    · simp only [hm, ↓reduceIte]; exact sum_eq_zero fun j _ ↦ by have := j.2; split_ifs <;> omega
  simp_rw [degInto_pair_pair_decomp T ha hab, sum_add_distrib]
  have e1 := s_at i.1 (T.internalEdge i).toNat
  have e2 : (∑ j : Fin T.nP, if j.1 + 1 = i.1 then 1 else 0) = if 0 < i.1 then 1 else 0 := by
    by_cases hi : 0 < i.1
    · have : ∀ j : Fin T.nP, (j.1 + 1 = i.1) ↔ (j.1 = i.1 - 1) := fun _ ↦ by omega
      simp_rw [this]; rw [s_at]; have := i.2; split_ifs <;> omega
    · simp only [hi, ↓reduceIte]; exact sum_eq_zero fun j _ ↦ by split_ifs <;> omega
  have e3 := s_at (i.1 + 1) 1
  have e456 : (∑ j : Fin T.nP, if i.1 = 0 ∧ j.1 = T.a then if β then 0 else 2 else 0) +
      (∑ j : Fin T.nP, if i.1 = 0 ∧ j.1 = T.b then if β then 2 else 0 else 0) +
      (∑ j : Fin T.nP, if j.1 = 0 ∧ (i.1 = T.a ∨ i.1 = T.b) then 1 else 0) =
      if i.1 = 0 then 2 else if i.1 = T.a ∨ i.1 = T.b then 1 else 0 := by
    by_cases hi0 : i.1 = 0
    · have hnab : ¬ (i.1 = T.a ∨ i.1 = T.b) := by omega
      have ha_lt : T.a < T.nP := by omega
      cases β <;> simp [hi0, s_at T.a, s_at T.b, ha_lt, hb, show ¬ (0 = T.a ∨ 0 = T.b) by omega]
    · have h0lt : 0 < T.nP := by omega
      simp only [hi0, false_and, ↓reduceIte, sum_const_zero, zero_add]
      by_cases hiab : i.1 = T.a ∨ i.1 = T.b <;> simp [hiab, s_at 0 1, h0lt]
  have e7 : (∑ j : Fin T.nP, 2 * (T.pairK22 i j).toNat) =
      2 * (univ.filter (fun j : Fin T.nP ↦ T.pairK22 i j = true)).card := by
    simp_rw [two_mul]; rw [sum_add_distrib, Finset.card_filter]; congr 1 <;>
      exact sum_congr rfl fun j _ ↦ by cases T.pairK22 i j <;> rfl
  simp only [i.2, ↓reduceIte] at e1; rw [e1, e2, e3, e7]; omega

/-- Exact degree formula for a singleton vertex `(.inr s)` in `T.toGraph`. -/
theorem LRTemplate.degree_sing (T : LRTemplate) (ha : 2 ≤ T.a) (hab : T.a < T.b) (s : Fin T.nS) :
    T.toGraph.degree (.inr s) =
      2 * (univ.filter (fun i : Fin T.nP ↦ T.singPair s i = true)).card +
      (univ.filter (fun s' : Fin T.nS ↦ T.singEdge s s' = true)).card := by
  obtain ⟨hdPS, hdP, hdS⟩ := lrVertex_partition_disj T
  rw [← degInto_univ, lrVertex_univ_biUnion T, degInto_union hdPS,
    degInto_biUnion _ _ hdP, degInto_biUnion _ _ hdS]
  congr 1
  · simp_rw [T.degInto_sing_pair ha hab, two_mul]; rw [sum_add_distrib, Finset.card_filter]
    congr 1 <;> exact sum_congr rfl fun j _ ↦ by cases T.singPair s j <;> rfl
  · rw [Finset.card_filter]
    exact sum_congr rfl fun s' _ ↦ by rw [T.degInto_sing_sing ha hab]; cases T.singEdge s s' <;> rfl

/-- Two `LRTemplate`s with propositionally equal data yield isomorphic graphs. -/
def LRTemplate.isoOfEq {T₁ T₂ : LRTemplate} (hP : T₁.nP = T₂.nP) (hS : T₁.nS = T₂.nS)
    (ha : T₁.a = T₂.a) (hb : T₁.b = T₂.b)
    (hint : ∀ i : Fin T₁.nP, T₁.internalEdge i = T₂.internalEdge (i.cast hP))
    (hk22 : ∀ i j : Fin T₁.nP, T₁.pairK22 i j = T₂.pairK22 (i.cast hP) (j.cast hP))
    (hsp : ∀ (s : Fin T₁.nS) (i : Fin T₁.nP),
      T₁.singPair s i = T₂.singPair (s.cast hS) (i.cast hP))
    (hse : ∀ s₁ s₂ : Fin T₁.nS, T₁.singEdge s₁ s₂ = T₂.singEdge (s₁.cast hS) (s₂.cast hS)) :
    T₁.toGraph ≃g T₂.toGraph := by
  have heq : T₁ = T₂ := by
    cases T₁; cases T₂
    dsimp at hP hS ha hb hint hk22 hsp hse
    subst hP; subst hS; subst ha; subst hb
    congr
    · exact funext hint
    · exact funext fun i ↦ funext fun j ↦ hk22 i j
    · exact funext fun s ↦ funext fun i ↦ hsp s i
    · exact funext fun s₁ ↦ funext fun s₂ ↦ hse s₁ s₂
  exact heq ▸ SimpleGraph.Iso.refl

/-! ### Section 4: Threshold iteration `p`, `π_P`, `π_S`, and Lemmas 4.1–4.6 -/

private lemma isBalancedWrt_of_some {U : Type*} [DecidableEq U] {K : SimpleGraph U}
    [K.LocallyFinite] {C C' : Finset U} {d : ℕ} (h : classDeg K C C' = some d) :
    IsBalancedWrt K C C' := by
  obtain ⟨hC, hd⟩ := classDeg_eq_some_iff.1 h
  exact isBalancedWrt_iff.2 ⟨hC, d, hd⟩

private lemma mem_pair_iff {U : Type*} [DecidableEq U] {x a b : U}
    (h : x ∈ ({a, b} : Finset U)) : x = a ∨ x = b := by
  simpa only [mem_insert, mem_singleton] using h

section ReverseEngineering

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [G.LocallyFinite]

/-- Every long-refinement graph of order `|V| > 1` has `|V| ≥ 4`. -/
theorem card_ge_four_of_isLongRefinement (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    4 ≤ Fintype.card V := by
  by_contra hlt
  by_cases h2 : Fintype.card V = 2
  · exact PaperLib.SimpleGraph.not_isLongRefinement_of_card_eq_two h2 hG
  · exact PaperLib.SimpleGraph.not_isLongRefinement_of_card_eq_three (by omega) hG

/-- At round `|V| - 1`, every color class of a long-refinement graph is a singleton. -/
theorem colorClass_pred_card_eq_singleton (hG : IsLongRefinement G) (v : V) :
    colorClass G (Fintype.card V - 1) v = {v} := by
  ext u
  rw [mem_colorClass, mem_singleton]
  exact ⟨fun h ↦ hG.refinementColoring_injective le_rfl h, fun h ↦ h ▸ rfl⟩

variable [DecidableEq V]

/-- For `i < |V|`, `(colorPartition G i).card = i + 1` in a long-refinement graph. -/
theorem card_colorPartition_eq (hG : IsLongRefinement G) {i : ℕ} (hi : i < Fintype.card V) :
    (colorPartition G i).card = i + 1 :=
  (card_colorPartition_eq_blocks (G := G) i).trans (hG.blocks_ker_eq hi)

private lemma exists_all_card_le_two (hG : IsLongRefinement G) :
    ∃ r : ℕ, ∀ C ∈ colorPartition G r, C.card ≤ 2 := by
  refine ⟨Fintype.card V - 1, fun C hC ↦ ?_⟩
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  rw [colorClass_pred_card_eq_singleton hG v, card_singleton]; decide

/-- The smallest iteration `p` in which every color class of `π^p_G` has size at most `2`
(`main.tex:569`). -/
noncomputable def pairRound (hG : IsLongRefinement G) : ℕ := by
  classical
  exact Nat.find (exists_all_card_le_two hG)

/-- The set `π_P` of `2`-element color classes (pairs) in `π^p_G` (`main.tex:569`). -/
noncomputable def pairClasses (hG : IsLongRefinement G) : Finset (Finset V) :=
  (colorPartition G (pairRound hG)).filter (fun C ↦ C.card = 2)

/-- The set `π_S` of `1`-element color classes (singletons) in `π^p_G` (`main.tex:569`). -/
@[expose] noncomputable def singletonClasses (hG : IsLongRefinement G) : Finset (Finset V) :=
  (colorPartition G (pairRound hG)).filter (fun C ↦ C.card = 1)

theorem singletonClasses_eq_filter (hG : IsLongRefinement G) :
    singletonClasses hG = (colorPartition G (pairRound hG)).filter (fun C ↦ C.card = 1) := rfl

/-- The number of pairs `|π_P| = |V| - 1 - p` in `π^p_G` (`main.tex:570-571`). -/
@[expose] noncomputable def numPairs (hG : IsLongRefinement G) : ℕ :=
  Fintype.card V - 1 - pairRound hG

theorem numPairs_eq_sub (hG : IsLongRefinement G) :
    numPairs hG = Fintype.card V - 1 - pairRound hG := rfl

/-- The `k`-th pair `P_{k+1} := C_{p + k}` (`k : Fin (numPairs hG)`) split after round `p`
(`main.tex:574-575`). -/
@[expose] noncomputable def tailPair (hG : IsLongRefinement G) (k : Fin (numPairs hG)) :
    Finset V :=
  splitClass hG (pairRound hG + k.1) (by have := k.2; dsimp [numPairs] at this; omega)

theorem tailPair_eq_splitClass (hG : IsLongRefinement G) (k : Fin (numPairs hG)) :
    tailPair hG k = splitClass hG (pairRound hG + k.1)
      (by have := k.2; dsimp [numPairs] at this; omega) := rfl

theorem pairRound_le_of (hG : IsLongRefinement G) {r : ℕ}
    (hr : ∀ C ∈ colorPartition G r, C.card ≤ 2) : pairRound hG ≤ r := by
  classical exact Nat.find_min' (exists_all_card_le_two hG) hr

theorem pairRound_le_pred_card (hG : IsLongRefinement G) :
    pairRound hG ≤ Fintype.card V - 1 := by
  classical
  refine Nat.find_min' (exists_all_card_le_two hG) fun C hC ↦ ?_
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  rw [colorClass_pred_card_eq_singleton hG v, card_singleton]; decide

theorem card_le_two_of_pairRound_le (hG : IsLongRefinement G) {r : ℕ} (hr : pairRound hG ≤ r)
    {C : Finset V} (hC : C ∈ colorPartition G r) : C.card ≤ 2 := by
  classical
  obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 hC
  exact (card_le_card (colorClass_subset_of_le hr v)).trans
    (Nat.find_spec (exists_all_card_le_two hG) _ (colorClass_mem_colorPartition _ v))

theorem pairRound_pos (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    0 < pairRound hG := by
  have hn4 := card_ge_four_of_isLongRefinement hG hcard
  have : Nonempty V := hG.nonempty
  by_contra h0
  have hp0 : pairRound hG = 0 := by omega
  have hm : (univ : Finset V) ∈ colorPartition G (pairRound hG) := by
    rw [hp0, colorPartition_zero]; exact mem_singleton_self univ
  have hle := card_le_two_of_pairRound_le hG le_rfl hm
  rw [card_univ] at hle; omega

theorem colorPartition_pairRound_eq (hG : IsLongRefinement G) :
    colorPartition G (pairRound hG) = pairClasses hG ∪ singletonClasses hG ∧
      Disjoint (pairClasses hG) (singletonClasses hG) ∧
      (pairClasses hG).card = numPairs hG ∧
      2 * numPairs hG + (singletonClasses hG).card = Fintype.card V ∧
      numPairs hG + (singletonClasses hG).card = pairRound hG + 1 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 hG.nonempty
  have hple := pairRound_le_pred_card hG
  have hun : colorPartition G (pairRound hG) = pairClasses hG ∪ singletonClasses hG := by
    ext C
    simp only [mem_union, pairClasses, singletonClasses, mem_filter]
    refine ⟨fun hC ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have h1 : 1 ≤ C.card := card_pos.2 (nonempty_of_mem_colorPartition hC)
    have h2 : C.card ≤ 2 := card_le_two_of_pairRound_le hG le_rfl hC
    rcases (by omega : C.card = 2 ∨ C.card = 1) with hc | hc
    · exact Or.inl ⟨hC, hc⟩
    · exact Or.inr ⟨hC, hc⟩
  have hdisj : Disjoint (pairClasses hG) (singletonClasses hG) := Finset.disjoint_left.2
    fun _ h1 h2 ↦ by have c1 := (mem_filter.1 h1).2; have c2 := (mem_filter.1 h2).2; omega
  have hcp : (pairClasses hG).card + (singletonClasses hG).card = pairRound hG + 1 := by
    rw [← card_union_of_disjoint hdisj, ← hun, card_colorPartition_eq hG (by omega)]
  have hsum : 2 * (pairClasses hG).card + (singletonClasses hG).card = Fintype.card V := by
    have hs := sum_card_colorPartition (G := G) (pairRound hG)
    rw [hun, sum_union hdisj] at hs
    have sp : ∑ C ∈ pairClasses hG, C.card = 2 * (pairClasses hG).card := by
      have : ∀ C ∈ pairClasses hG, C.card = 2 := fun C hC ↦ (mem_filter.1 hC).2
      rw [sum_congr rfl this, sum_const, smul_eq_mul, Nat.mul_comm]
    have ss : ∑ C ∈ singletonClasses hG, C.card = (singletonClasses hG).card := by
      have : ∀ C ∈ singletonClasses hG, C.card = 1 := fun C hC ↦ (mem_filter.1 hC).2
      rw [sum_congr rfl this, sum_const, smul_eq_mul, mul_one]
    rw [sp, ss] at hs; exact hs
  have hnp : (pairClasses hG).card = numPairs hG := by dsimp [numPairs]; omega
  exact ⟨hun, hdisj, hnp, hnp ▸ hsum, hnp ▸ hcp⟩

/-- In a long-refinement graph with `|V| > 1`, `pairRound hG < |V| - 1`, `numPairs hG ≥ 1`, and
`3 ≤ |C_{p - 1}| ≤ 4`. -/
theorem numPairs_pos_and_Cp_pred_bounds (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ hp : pairRound hG - 1 + 1 < Fintype.card V,
      1 ≤ numPairs hG ∧
      3 ≤ (splitClass hG (pairRound hG - 1) hp).card ∧
      (splitClass hG (pairRound hG - 1) hp).card ≤ 4 := by
  classical
  have hpos := pairRound_pos hG hcard
  have hple := pairRound_le_pred_card hG
  have hsub : pairRound hG - 1 + 1 = pairRound hG := by omega
  have hp : pairRound hG - 1 + 1 < Fintype.card V := by
    by_contra hge
    have hpeq : pairRound hG = Fintype.card V - 1 := by omega
    obtain ⟨C, hC, hgt⟩ : ∃ C ∈ colorPartition G (pairRound hG - 1), 2 < C.card := by
      have hn := Nat.find_min (exists_all_card_le_two hG) (by omega : pairRound hG -
        1 < pairRound hG)
      push Not at hn; exact hn
    have hlt_pm1 : pairRound hG - 1 + 1 < Fintype.card V := by omega
    exact hge hlt_pm1
  obtain ⟨_, _, A, B, _, hA, hB, hdisj, hCAB, hπ0, _⟩ := splitClass_spec hG hp
  rw [hsub] at hA hB hπ0
  have hAle : A.card ≤ 2 := card_le_two_of_pairRound_le hG le_rfl hA
  have hBle : B.card ≤ 2 := card_le_two_of_pairRound_le hG le_rfl hB
  have hCcard : (splitClass hG (pairRound hG - 1) hp).card = A.card + B.card := by
    rw [hCAB, card_union_of_disjoint hdisj]
  have hge3 : 3 ≤ (splitClass hG (pairRound hG - 1) hp).card := by
    by_contra hlt
    refine Nat.find_min (exists_all_card_le_two hG) (by omega : pairRound hG - 1 < pairRound hG)
      fun D hD ↦ ?_
    rw [hπ0, mem_insert] at hD
    rcases hD with rfl | hD'
    · rw [← hCAB]; omega
    · exact card_le_two_of_pairRound_le hG le_rfl (mem_of_mem_erase (mem_of_mem_erase hD'))
  have hnp1 : 1 ≤ numPairs hG := by
    by_contra h0
    have hpeq : pairRound hG = Fintype.card V - 1 := by dsimp [numPairs] at h0; omega
    obtain ⟨u, rfl⟩ := mem_colorPartition_iff.1 (hpeq ▸ hA)
    obtain ⟨v, rfl⟩ := mem_colorPartition_iff.1 (hpeq ▸ hB)
    rw [colorClass_pred_card_eq_singleton hG u, colorClass_pred_card_eq_singleton hG v,
      card_singleton, card_singleton] at hCcard
    omega
  exact ⟨hp, hnp1, hge3, by omega⟩

/-- Complete tail-splitting specification of `tailPair hG k` (`k : Fin (numPairs hG)`). -/
theorem tailPair_partition_spec (hG : IsLongRefinement G) :
    (∀ k : Fin (numPairs hG), (tailPair hG k).card = 2 ∧
      ∃ u v : V, u ≠ v ∧ tailPair hG k = {u, v} ∧
        IsSplitPair G (pairRound hG + k.1 + 1) {u} {v} ∧
        ({u} : Finset V) ∈ colorPartition G (pairRound hG + k.1 + 1) ∧
        ({v} : Finset V) ∈ colorPartition G (pairRound hG + k.1 + 1) ∧
        colorPartition G (pairRound hG + k.1 + 1) =
          insert {u} (insert {v}
            ((colorPartition G (pairRound hG + k.1)).erase (tailPair hG k)))) ∧
    (∀ k : Fin (numPairs hG), ∀ m ≤ k.1,
      tailPair hG k ∈ colorPartition G (pairRound hG + m)) ∧
    (∀ k : Fin (numPairs hG), tailPair hG k ∈ pairClasses hG) ∧
    Function.Injective (tailPair hG) ∧
    (∀ P ∈ pairClasses hG, ∃ k : Fin (numPairs hG), tailPair hG k = P) ∧
    (∀ k : Fin (numPairs hG), ∀ S ∈ singletonClasses hG,
      S ∈ colorPartition G (pairRound hG + k.1)) := by
  have hstep1 : ∀ k : Fin (numPairs hG), (tailPair hG k).card = 2 ∧
      ∃ u v : V, u ≠ v ∧ tailPair hG k = {u, v} ∧
        IsSplitPair G (pairRound hG + k.1 + 1) {u} {v} ∧
        ({u} : Finset V) ∈ colorPartition G (pairRound hG + k.1 + 1) ∧
        ({v} : Finset V) ∈ colorPartition G (pairRound hG + k.1 + 1) ∧
        colorPartition G (pairRound hG + k.1 + 1) =
          insert {u} (insert {v}
            ((colorPartition G (pairRound hG + k.1)).erase (tailPair hG k))) := by
    intro k
    have hk : pairRound hG + k.1 + 1 < Fintype.card V := by
      have := k.2; dsimp [numPairs] at this; omega
    obtain ⟨hCm, _, A, B, hsp, hA, hB, hdisj, hCAB, _, hπ1⟩ := splitClass_spec hG hk
    change tailPair hG k ∈ _ at hCm
    change tailPair hG k = A ∪ B at hCAB
    have hCle : (tailPair hG k).card ≤ 2 := card_le_two_of_pairRound_le hG (by omega) hCm
    have hApos : 1 ≤ A.card := card_pos.2 (nonempty_of_mem_colorPartition hA)
    have hBpos : 1 ≤ B.card := card_pos.2 (nonempty_of_mem_colorPartition hB)
    have hcab : (tailPair hG k).card = A.card + B.card := by
      rw [hCAB, card_union_of_disjoint hdisj]
    obtain ⟨u, rfl⟩ := card_eq_one.1 (by omega : A.card = 1)
    obtain ⟨v, rfl⟩ := card_eq_one.1 (by omega : B.card = 1)
    have huv : u ≠ v := disjoint_singleton.1 hdisj
    exact ⟨by omega, u, v, huv, hCAB, hsp, hA, hB, hπ1⟩
  have hmem_back : ∀ (k : Fin (numPairs hG)) (d : ℕ), d ≤ k.1 →
      tailPair hG k ∈ colorPartition G (pairRound hG + (k.1 - d)) := by
    intro k d hd
    induction d with
    | zero =>
      have hk : pairRound hG + k.1 + 1 < Fintype.card V := by
        have := k.2; dsimp [numPairs] at this; omega
      exact (splitClass_spec hG hk).1
    | succ d ih =>
      have hprev := ih (by omega)
      let j : Fin (numPairs hG) := ⟨k.1 - (d + 1), by omega⟩
      obtain ⟨_, u, v, _, _, _, _, _, hπ1⟩ := hstep1 j
      have heq_idx : pairRound hG + (k.1 - d) = pairRound hG + j.1 + 1 := by dsimp [j]; omega
      rw [heq_idx, hπ1, mem_insert, mem_insert, mem_erase] at hprev
      have hc2 : (tailPair hG k).card = 2 := (hstep1 k).1
      rcases hprev with h1 | h2 | ⟨_, hm⟩
      · rw [h1, card_singleton] at hc2; omega
      · rw [h2, card_singleton] at hc2; omega
      · exact hm
  have hmem_le : ∀ k : Fin (numPairs hG), ∀ m ≤ k.1,
      tailPair hG k ∈ colorPartition G (pairRound hG + m) := by
    intro k m hm
    have h := hmem_back k (k.1 - m) (by omega)
    have heq : k.1 - (k.1 - m) = m := by omega
    rwa [heq] at h
  have hmem_P : ∀ k : Fin (numPairs hG), tailPair hG k ∈ pairClasses hG := fun k ↦
    mem_filter.2 ⟨by simpa using hmem_le k 0 (Nat.zero_le _), (hstep1 k).1⟩
  have hinj : Function.Injective (tailPair hG) := by
    have hlt_ne : ∀ i j : Fin (numPairs hG), i.1 < j.1 → tailPair hG i ≠ tailPair hG j := by
      intro i j hlt hij
      have hjm := hmem_le j (i.1 + 1) hlt
      have hi_lt : pairRound hG + i.1 + 1 < Fintype.card V := by
        have := i.2; dsimp [numPairs] at this; omega
      have hsdiff := (splitClass_spec hG hi_lt).2.1
      have hin : tailPair hG i ∈ colorPartition G (pairRound hG + i.1) \
          colorPartition G (pairRound hG + i.1 + 1) := by
        rw [hsdiff]; exact mem_singleton_self _
      exact (mem_sdiff.1 hin).2 (by rwa [hij, Nat.add_assoc])
    intro i j hij
    by_contra hne
    have hv : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hv with h | h
    · exact hlt_ne i j h hij
    · exact hlt_ne j i h hij.symm
  have hsurj : ∀ P ∈ pairClasses hG, ∃ k : Fin (numPairs hG), tailPair hG k = P := by
    have himg_sub : univ.image (tailPair hG) ⊆ pairClasses hG := by
      intro P hP; obtain ⟨k, _, rfl⟩ := mem_image.1 hP; exact hmem_P k
    have himg_eq : univ.image (tailPair hG) = pairClasses hG :=
      eq_of_subset_of_card_le himg_sub
        (by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin,
          (colorPartition_pairRound_eq hG).2.2.1])
    intro P hP
    obtain ⟨k, _, rfl⟩ := mem_image.1 (himg_eq ▸ hP)
    exact ⟨k, rfl⟩
  have hsing_stay : ∀ (m : ℕ), m ≤ numPairs hG → ∀ S ∈ singletonClasses hG,
      S ∈ colorPartition G (pairRound hG + m) := by
    intro m hm S hS
    induction m with
    | zero => simpa using (mem_filter.1 hS).1
    | succ m ih =>
      let k : Fin (numPairs hG) := ⟨m, hm⟩
      obtain ⟨hc2, _, _, _, _, _, _, _, hπ1⟩ := hstep1 k
      have hne : S ≠ tailPair hG k := fun h ↦ by
        have hc1 : S.card = 1 := (mem_filter.1 hS).2
        rw [h, hc2] at hc1; omega
      have hidx : pairRound hG + (m + 1) = pairRound hG + k.1 + 1 := by dsimp [k]; omega
      rw [hidx, hπ1]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.2 ⟨hne, ih (by omega)⟩))
  exact ⟨hstep1, hmem_le, hmem_P, hinj, hsurj, fun k S hS ↦ hsing_stay k.1 (Nat.le_of_lt k.2) S hS⟩

/-- Once `{u}` is a singleton color class in `π^r_G`, it stays a singleton color class in `π^s_G`
for all `s ≥ r`. -/
theorem singleton_mem_colorPartition_of_le {r s : ℕ} (hrs : r ≤ s)
    {u : V} (hu : ({u} : Finset V) ∈ colorPartition G r) :
    ({u} : Finset V) ∈ colorPartition G s := by
  have heq : colorClass G s u = {u} :=
    eq_singleton_iff_unique_mem.2 ⟨self_mem_colorClass s u, fun x hx ↦
      mem_singleton.1 (eq_colorClass_of_mem hu (mem_singleton_self u) ▸
        colorClass_subset_of_le hrs u hx)⟩
  rw [← heq]
  exact colorClass_mem_colorPartition s u

theorem tailPair_disjoint (hG : IsLongRefinement G) {i j : Fin (numPairs hG)} (hij : i ≠ j) :
    Disjoint (tailPair hG i) (tailPair hG j) := by
  obtain ⟨_, _, hP, hinj, _, _⟩ := tailPair_partition_spec hG
  exact disjoint_of_mem_colorPartition (mem_filter.1 (hP i)).1 (mem_filter.1 (hP j)).1
    (fun h ↦ hij (hinj h))

theorem tailPair_disjoint_singleton (hG : IsLongRefinement G) (i : Fin (numPairs hG))
    {S : Finset V} (hS : S ∈ singletonClasses hG) :
    Disjoint (tailPair hG i) S := by
  have hPi := (tailPair_partition_spec hG).2.2.1 i
  have hne : tailPair hG i ≠ S := fun h ↦ by
    have c2 : (tailPair hG i).card = 2 := (mem_filter.1 hPi).2
    have c1 : S.card = 1 := (mem_filter.1 hS).2
    rw [h, c1] at c2; omega
  exact disjoint_of_mem_colorPartition (mem_filter.1 hPi).1 (mem_filter.1 hS).1 hne

/-- **Lemma 4.1** (`lem:successive-matching`, `main.tex:577-582`): Between any two successive
pairs `P_k` and `P_{k+1}`, the edges form a perfect matching, and `P_{k+1}` is balanced with
respect to every class `C' ∈ π^{p + k + 1}` not contained in `P_k`. -/
theorem lem_successive_matching (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    (k : ℕ) (hk : k + 1 < numPairs hG) :
    let i0 : Fin (numPairs hG) := ⟨k, by omega⟩
    let i1 : Fin (numPairs hG) := ⟨k + 1, hk⟩
    (∀ u₀ v₀ : V, u₀ ≠ v₀ → tailPair hG i0 = {u₀, v₀} →
      ∃ u₁ v₁ : V, u₁ ≠ v₁ ∧ tailPair hG i1 = {u₁, v₁} ∧
        G.Adj u₀ u₁ ∧ G.Adj v₀ v₁ ∧ ¬ G.Adj u₀ v₁ ∧ ¬ G.Adj v₀ u₁) ∧
    (∀ C' ∈ colorPartition G (pairRound hG + k + 1),
      ¬ C' ⊆ tailPair hG i0 → IsBalancedWrt G (tailPair hG i1) C') := by
  classical
  intro i0 i1
  have hp_pos := pairRound_pos hG hcard
  have hspec := tailPair_partition_spec hG
  obtain ⟨_, a₀, b₀, hab₀, hP0, hsp0, _, _, _⟩ := hspec.1 i0
  obtain ⟨_, a₁, b₁, hab₁, hP1, hsp1, _, _, _⟩ := hspec.1 i1
  have hr_pos : 0 < pairRound hG + k + 1 := by omega
  have hr_lt : (pairRound hG + k + 1) + 1 < Fintype.card V := by
    dsimp [numPairs] at hk; omega
  have hsp1' : IsSplitPair G ((pairRound hG + k + 1) + 1) {a₁} {b₁} := by
    simpa only [i1, Nat.add_assoc] using hsp1
  have hwb := (lem_work_backwards hG hcard hr_lt).2 hr_pos hsp0
  have hCi1_eq : splitClass hG (pairRound hG + k + 1) hr_lt = tailPair hG i1 := by
    simp only [tailPair, i1, Nat.add_assoc]
  have hCi0_eq : splitClass hG ((pairRound hG + k + 1) - 1) (by omega) = tailPair hG i0 := rfl
  obtain ⟨_, dA₁, dB₁, dA₂, dB₂, dC, g1, g2, g3, g4, _, hne_d, hs1, hs2, hdC1, hdC2⟩ :=
    hwb.2.2.1 hsp1'
  rw [hCi0_eq, hP0, card_pair hab₀] at hdC2
  have ha1_le : dA₁ ≤ 1 := by simpa using le_card_of_classDeg_eq_some g1
  have ha2_le : dA₂ ≤ 1 := by simpa using le_card_of_classDeg_eq_some g3
  have hite : ∀ x y d, classDeg G {x} {y} = some d → (if G.Adj x y then 1 else 0) = d :=
    fun x y d h ↦ Option.some.inj (by rw [← h, classDeg_singleton_left, degInto_singleton])
  have h1_iff : ∀ {x y : V}, (if G.Adj x y then 1 else 0) = 1 → G.Adj y x := fun {x y} h ↦ by
    by_cases ha : G.Adj x y <;> simp [ha] at h; exact ha.symm
  have h0_iff : ∀ {x y : V}, (if G.Adj x y then 1 else 0) = 0 → ¬ G.Adj y x :=
    fun {_ _} h ha ↦ by simp [ha.symm] at h
  have e1 := hite a₁ a₀ dA₁ g1; have e2 := hite a₁ b₀ dB₁ g2
  have e3 := hite b₁ a₀ dA₂ g3; have e4 := hite b₁ b₀ dB₂ g4
  have hmatch_ab : ∃ u₁ v₁ : V, u₁ ≠ v₁ ∧ tailPair hG i1 = {u₁, v₁} ∧
      G.Adj a₀ u₁ ∧ G.Adj b₀ v₁ ∧ ¬ G.Adj a₀ v₁ ∧ ¬ G.Adj b₀ u₁ := by
    rcases (by omega : (dA₁ = 1 ∧ dB₁ = 0 ∧ dA₂ = 0 ∧ dB₂ = 1) ∨
        (dA₁ = 0 ∧ dB₁ = 1 ∧ dA₂ = 1 ∧ dB₂ = 0)) with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨a₁, b₁, hab₁, hP1, h1_iff e1, h1_iff e4, h0_iff e3, h0_iff e2⟩
    · exact ⟨b₁, a₁, hab₁.symm, hP1.trans (pair_comm a₁ b₁),
        h1_iff e3, h1_iff e2, h0_iff e1, h0_iff e4⟩
  refine ⟨fun u₀ v₀ huv₀ hP0' ↦ ?_, fun C' hC' hnsub ↦ ?_⟩
  · obtain ⟨u₁, v₁, huv₁, hP1', m1, m2, m3, m4⟩ := hmatch_ab
    have heq : ({u₀, v₀} : Finset V) = {a₀, b₀} := hP0'.symm.trans hP0
    have hu := mem_pair_iff (heq ▸ mem_insert_self u₀ {v₀})
    have hv := mem_pair_iff (heq ▸ mem_insert_of_mem (mem_singleton_self v₀))
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv₀
    · exact ⟨u₁, v₁, huv₁, hP1', m1, m2, m3, m4⟩
    · exact ⟨v₁, u₁, huv₁.symm, hP1'.trans (pair_comm u₁ v₁), m2, m1, m4, m3⟩
    · exact absurd rfl huv₀
  · rw [← hCi1_eq]
    have hne_i1 : (splitClass hG (pairRound hG + k + 1) hr_lt).Nonempty := by
      rw [hCi1_eq, hP1]; exact insert_nonempty a₁ {b₁}
    rcases isBalancedWrt_or_isUnbalancedWrt (G := G) hne_i1 C' with hb | hu
    · exact hb
    · rcases (hwb.1 C' hC').1 hu with rfl | rfl
      · exact absurd (by rw [hP0]; intro x hx; rw [mem_singleton.1 hx]; simp) hnsub
      · exact absurd (by rw [hP0]; intro x hx; rw [mem_singleton.1 hx]; simp) hnsub

private lemma exists_coherent_pair_verts (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ f : Fin (numPairs hG) → Bool → V,
      (∀ k, f k false ≠ f k true ∧ tailPair hG k = {f k false, f k true}) ∧
      (∀ (k : ℕ) (hk : k + 1 < numPairs hG) (β₁ β₂ : Bool),
        G.Adj (f ⟨k, by omega⟩ β₁) (f ⟨k + 1, hk⟩ β₂) ↔ β₁ = β₂) := by
  obtain ⟨_, hnp_pos, _, _⟩ := numPairs_pos_and_Cp_pred_bounds hG hcard
  have hbuild : ∀ (m : ℕ) (hm : m < numPairs hG),
      ∃ g : (j : ℕ) → j ≤ m → Bool → V,
        (∀ j (hj : j ≤ m), g j hj false ≠ g j hj true ∧
          tailPair hG ⟨j, by omega⟩ = {g j hj false, g j hj true}) ∧
        (∀ j (hj : j + 1 ≤ m) (β₁ β₂ : Bool),
          G.Adj (g j (by omega) β₁) (g (j + 1) hj β₂) ↔ β₁ = β₂) := by
    intro m; induction m with
    | zero =>
      intro hm; obtain ⟨_, u₀, v₀, huv₀, hP0, _⟩ := (tailPair_partition_spec hG).1 ⟨0, hm⟩
      refine ⟨fun _ _ β ↦ if β then v₀ else u₀, fun j hj ↦ ?_, fun _ hj ↦ by omega⟩
      obtain rfl : j = 0 := by omega
      exact ⟨huv₀, hP0⟩
    | succ m ih =>
      intro hm; obtain ⟨g, hgp, hgm⟩ := ih (by omega)
      obtain ⟨u₁, v₁, huv₁, hP1, m1, m2, m3, m4⟩ :=
        (lem_successive_matching hG hcard m hm).1 _ _ (hgp m le_rfl).1 (hgp m le_rfl).2
      let g' (j : ℕ) (_ : j ≤ m + 1) (β : Bool) : V :=
        if hjm : j ≤ m then g j hjm β else if β then v₁ else u₁
      refine ⟨g', fun j hj ↦ ?_, fun j hj β₁ β₂ ↦ ?_⟩
      · by_cases hjm : j ≤ m
        · simpa [g', hjm] using hgp j hjm
        · obtain rfl : j = m + 1 := by omega
          simpa [g', show ¬ (m + 1 ≤ m) by omega] using And.intro huv₁ hP1
      · by_cases hjm : j + 1 ≤ m
        · simpa [g', hjm, show j ≤ m by omega] using hgm j hjm β₁ β₂
        · have hje : j = m := by omega
          subst hje; simp only [g', le_rfl, show ¬ (j + 1 ≤ j) by omega, ↓reduceDIte]
          cases β₁ <;> cases β₂ <;> simp [m1, m2, m3, m4]
  obtain ⟨g, hgp, hgm⟩ := hbuild (numPairs hG - 1) (by omega)
  exact ⟨fun k β ↦ g k.1 (by omega) β, fun k ↦ hgp k.1 (by omega),
    fun k hk β₁ β₂ ↦ hgm k (by omega) β₁ β₂⟩

/-- **Proposition 4.2** (`prop:p1neqakbk`, `main.tex:595-597`): For `{A_p, B_p} = π^p \ π^{p-1}`,
`P_1 ∉ {A_p, B_p}`. -/
theorem prop_p1_ne_Ap_Bp (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {Ap Bp : Finset V} (hAB : IsSplitPair G (pairRound hG) Ap Bp) :
    tailPair hG ⟨0, (numPairs_pos_and_Cp_pred_bounds hG hcard).choose_spec.1⟩ ≠ Ap ∧
      tailPair hG ⟨0, (numPairs_pos_and_Cp_pred_bounds hG hcard).choose_spec.1⟩ ≠ Bp := by
  have hnp : 0 < numPairs hG := (numPairs_pos_and_Cp_pred_bounds hG hcard).choose_spec.1
  have hp_pos := pairRound_pos hG hcard
  have hp_lt : pairRound hG + 1 < Fintype.card V := by dsimp [numPairs] at hnp; omega
  have hexact := ((lem_work_backwards hG hcard hp_lt).2 hp_pos hAB).1
  have hP0_eq : splitClass hG (pairRound hG) hp_lt = tailPair hG ⟨0, hnp⟩ := by simp [tailPair]
  have hP0_bal : IsBalancedWrt G (tailPair hG ⟨0, hnp⟩) (tailPair hG ⟨0, hnp⟩) :=
    (classDeg_pair_self (G := G) ((tailPair_partition_spec hG).1 ⟨0, hnp⟩).1).elim
      isBalancedWrt_of_some isBalancedWrt_of_some
  obtain ⟨hAp, hBp, _⟩ := splitClass_eq_union_of_isSplitPair hG (by omega) hAB
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu := (hexact Ap hAp).2 (Or.inl rfl)
    rw [hP0_eq, ← h] at hu; exact not_isBalancedWrt_of_isUnbalancedWrt hu hP0_bal
  · have hu := (hexact Bp hBp).2 (Or.inr rfl)
    rw [hP0_eq, ← h] at hu; exact not_isBalancedWrt_of_isUnbalancedWrt hu hP0_bal

private lemma pair_nonconsec_half_biclique (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {i j : Fin (numPairs hG)} (hij : i.1 + 1 < j.1) {ui vi : V} (_huvi : ui ≠ vi)
    (hPi : tailPair hG i = {ui, vi}) :
    ∃ α β : Bool,
      (∀ w ∈ tailPair hG j, (G.Adj ui w ↔ α = true) ∧ (G.Adj vi w ↔ β = true)) ∧
      degInto G (tailPair hG j) ui = 2 * α.toNat ∧
      degInto G (tailPair hG j) vi = 2 * β.toNat ∧
      (0 < i.1 → α = β) := by
  classical
  have hspec := tailPair_partition_spec hG
  obtain ⟨_, u', v', _, hPi', _, hu'm, hv'm, _⟩ := hspec.1 i
  have hpair_eq : ({ui, vi} : Finset V) = {u', v'} := hPi.symm.trans hPi'
  have hui_m : ({ui} : Finset V) ∈ colorPartition G (pairRound hG + i.1 + 1) := by
    rcases mem_pair_iff (hpair_eq ▸ mem_insert_self ui {vi}) with rfl | rfl <;> assumption
  have hvi_m : ({vi} : Finset V) ∈ colorPartition G (pairRound hG + i.1 + 1) := by
    rcases mem_pair_iff (hpair_eq ▸ mem_insert_of_mem (mem_singleton_self vi)) with rfl | rfl <;>
      assumption
  let jpred : ℕ := j.1 - 1
  have hjpred_lt : jpred + 1 < numPairs hG := by have := j.2; omega
  have hj_eq : (⟨jpred + 1, hjpred_lt⟩ : Fin (numPairs hG)) = j :=
    Fin.ext (show jpred + 1 = j.1 by omega)
  have hui_j : ({ui} : Finset V) ∈ colorPartition G (pairRound hG + jpred + 1) :=
    singleton_mem_colorPartition_of_le (by omega) hui_m
  have hvi_j : ({vi} : Finset V) ∈ colorPartition G (pairRound hG + jpred + 1) :=
    singleton_mem_colorPartition_of_le (by omega) hvi_m
  have hdisj_i_jp : Disjoint (tailPair hG i) (tailPair hG ⟨jpred, by omega⟩) :=
    tailPair_disjoint hG (fun h ↦ by have : i.1 = jpred := congrArg Fin.val h; omega)
  have hbal_part := (lem_successive_matching hG hcard jpred hjpred_lt).2
  have hb_u : IsBalancedWrt G (tailPair hG j) {ui} := hj_eq ▸ hbal_part {ui} hui_j fun hsub ↦
    disjoint_left.1 hdisj_i_jp (hPi ▸ mem_insert_self ui {vi}) (hsub (mem_singleton_self ui))
  have hb_v : IsBalancedWrt G (tailPair hG j) {vi} := hj_eq ▸ hbal_part {vi} hvi_j fun hsub ↦
    disjoint_left.1 hdisj_i_jp (hPi ▸ mem_insert_of_mem (mem_singleton_self vi))
      (hsub (mem_singleton_self vi))
  obtain ⟨_, du, hdu⟩ := isBalancedWrt_iff.1 hb_u
  obtain ⟨_, dv, hdv⟩ := isBalancedWrt_iff.1 hb_v
  obtain ⟨_, w₁, w₂, hw12, hPj, _⟩ := hspec.1 j
  have hw1m : w₁ ∈ tailPair hG j := hPj ▸ mem_insert_self w₁ {w₂}
  have hw2m : w₂ ∈ tailPair hG j := hPj ▸ mem_insert_of_mem (mem_singleton_self w₂)
  let α : Bool := decide (du = 1)
  let β : Bool := decide (dv = 1)
  have hα_iff : ∀ w ∈ tailPair hG j, G.Adj ui w ↔ α = true := fun w hw ↦ by
    have h := hdu w hw; rw [degInto_singleton, G.adj_comm] at h
    dsimp [α]; by_cases ha : G.Adj ui w <;> simp [ha] at h ⊢ <;> omega
  have hβ_iff : ∀ w ∈ tailPair hG j, G.Adj vi w ↔ β = true := fun w hw ↦ by
    have h := hdv w hw; rw [degInto_singleton, G.adj_comm] at h
    dsimp [β]; by_cases ha : G.Adj vi w <;> simp [ha] at h ⊢ <;> omega
  have hdeg_of : ∀ (x : V) (b : Bool), (∀ w ∈ tailPair hG j, G.Adj x w ↔ b = true) →
      degInto G (tailPair hG j) x = 2 * b.toNat := fun x b hiff ↦ by
    rw [hPj]; change degInto G ({w₁} ∪ {w₂}) x = _
    rw [degInto_union (disjoint_singleton.2 hw12), degInto_singleton, degInto_singleton]
    have e1 := hiff w₁ hw1m; have e2 := hiff w₂ hw2m
    cases hb' : b
    · have n1 : ¬ G.Adj x w₁ := fun h ↦ Bool.false_ne_true (hb' ▸ e1.1 h)
      have n2 : ¬ G.Adj x w₂ := fun h ↦ Bool.false_ne_true (hb' ▸ e2.1 h)
      simp [n1, n2]
    · simp [e1.2 hb', e2.2 hb']
  have hdeg_u := hdeg_of ui α hα_iff
  have hdeg_v := hdeg_of vi β hβ_iff
  refine ⟨α, β, fun w hw ↦ ⟨hα_iff w hw, hβ_iff w hw⟩, hdeg_u, hdeg_v, fun hi_pos ↦ ?_⟩
  let ipred : ℕ := i.1 - 1
  have hipred_lt : ipred + 1 < numPairs hG := by have := i.2; omega
  have hi_eq : (⟨ipred + 1, hipred_lt⟩ : Fin (numPairs hG)) = i :=
    Fin.ext (show ipred + 1 = i.1 by omega)
  have hPj_mem : tailPair hG j ∈ colorPartition G (pairRound hG + ipred + 1) := by
    simpa only [Nat.add_assoc] using hspec.2.1 j (ipred + 1) (by omega)
  have hPj_nsub : ¬ tailPair hG j ⊆ tailPair hG ⟨ipred, by omega⟩ := fun hsub ↦
    disjoint_left.1 (tailPair_disjoint hG (fun h ↦ by
      have : j.1 = ipred := congrArg Fin.val h; omega)) hw1m (hsub hw1m)
  have hb_Pi : IsBalancedWrt G (tailPair hG i) (tailPair hG j) :=
    hi_eq ▸ (lem_successive_matching hG hcard ipred hipred_lt).2 _ hPj_mem hPj_nsub
  obtain ⟨_, d, hd⟩ := isBalancedWrt_iff.1 hb_Pi
  have heq : 2 * α.toNat = 2 * β.toNat := by
    rw [← hdeg_u, ← hdeg_v, hd ui (hPi ▸ mem_insert_self ui {vi}),
      hd vi (hPi ▸ mem_insert_of_mem (mem_singleton_self vi))]
  cases hα : α <;> cases hβ : β <;> simp [hα, hβ] at heq ⊢

/-- **Lemma 4.3** (`lem:C_p-1`, `main.tex:603-605`) and **Lemma 4.4** (`lem:P_1-P_aP_b`,
`main.tex:625-629`): `{A_p, B_p} = {P_a, P_b}` for two pairs `2 ≤ a < b < numPairs hG`, with
`|C_{p-1}| = 4`, `numPairs hG ≥ 4`, `pairRound hG ≥ 3`, `u_0` complete to `P_a` and anti-complete
to `P_b`, `v_0` complete to `P_b` and anti-complete to `P_a`, and `P_1` complete or anti-complete
to every other `C' ∈ π^p \ {P_1, P_2, P_a, P_b}`. -/
theorem lem_P1_Pa_Pb (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ (a b : Fin (numPairs hG)) (hp : pairRound hG - 1 + 1 < Fintype.card V)
      (hnp4 : 4 ≤ numPairs hG),
      2 ≤ a.1 ∧ a.1 < b.1 ∧ 3 ≤ pairRound hG ∧
      IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b) ∧
      (splitClass hG (pairRound hG - 1) hp).card = 4 ∧
      splitClass hG (pairRound hG - 1) hp = tailPair hG a ∪ tailPair hG b ∧
      classDeg G (tailPair hG ⟨0, by omega⟩) (splitClass hG (pairRound hG - 1) hp) = some 2 ∧
      classDeg G (splitClass hG (pairRound hG - 1) hp) (tailPair hG ⟨0, by omega⟩) = some 1 ∧
      (∃ u₀ v₀ : V, u₀ ≠ v₀ ∧ tailPair hG ⟨0, by omega⟩ = {u₀, v₀} ∧
        (∀ w ∈ tailPair hG a, G.Adj u₀ w ∧ ¬ G.Adj v₀ w) ∧
        (∀ w ∈ tailPair hG b, G.Adj v₀ w ∧ ¬ G.Adj u₀ w)) ∧
      (∀ C' ∈ colorPartition G (pairRound hG),
        C' ≠ tailPair hG ⟨0, by omega⟩ → C' ≠ tailPair hG ⟨1, by omega⟩ →
        C' ≠ tailPair hG a → C' ≠ tailPair hG b →
        (classDeg G (tailPair hG ⟨0, by omega⟩) C' = some 0 ∧
          classDeg G C' (tailPair hG ⟨0, by omega⟩) = some 0) ∨
        (classDeg G (tailPair hG ⟨0, by omega⟩) C' = some C'.card ∧
          classDeg G C' (tailPair hG ⟨0, by omega⟩) = some 2)) := by
  classical
  have hspec := tailPair_partition_spec hG
  obtain ⟨hpm1_lt, hnp1, hge3, _⟩ := numPairs_pos_and_Cp_pred_bounds hG hcard
  have hp_pos := pairRound_pos hG hcard
  have hp_lt : pairRound hG + 1 < Fintype.card V := by dsimp [numPairs] at hnp1; omega
  have hsub : pairRound hG - 1 + 1 = pairRound hG := by omega
  obtain ⟨_, _, Ap, Bp, hAB', hAp', hBp', hdisjAB, hCAB, _, _⟩ := splitClass_spec hG hpm1_lt
  have hAB : IsSplitPair G (pairRound hG) Ap Bp := hsub ▸ hAB'
  have hAp : Ap ∈ colorPartition G (pairRound hG) := hsub ▸ hAp'
  have hBp : Bp ∈ colorPartition G (pairRound hG) := hsub ▸ hBp'
  have ⟨hneAp0, hneBp0⟩ := prop_p1_ne_Ap_Bp hG hcard hAB
  let i0 : Fin (numPairs hG) := ⟨0, hnp1⟩
  obtain ⟨_, u₀, v₀, huv₀, hP0, hsp0, _, _, _⟩ := hspec.1 i0
  have hwb := (lem_work_backwards hG hcard hp_lt).2 hp_pos hAB
  obtain ⟨_, dA₁, dB₁, dA₂, dB₂, _, g1, g2, g3, g4, _, hne_d, hs1, hs2, _⟩ := hwb.2.2.1 hsp0
  have euA : degInto G Ap u₀ = dA₁ :=
    Option.some.inj ((classDeg_singleton_left u₀ Ap).symm.trans g1)
  have euB : degInto G Bp u₀ = dB₁ :=
    Option.some.inj ((classDeg_singleton_left u₀ Bp).symm.trans g2)
  have evA : degInto G Ap v₀ = dA₂ :=
    Option.some.inj ((classDeg_singleton_left v₀ Ap).symm.trans g3)
  have evB : degInto G Bp v₀ = dB₂ :=
    Option.some.inj ((classDeg_singleton_left v₀ Bp).symm.trans g4)
  have hpair_diff : ∀ X ∈ pairClasses hG, X ≠ tailPair hG i0 →
      (degInto G X u₀ = 1 ∧ degInto G X v₀ = 1) ∨
      ∃ α β : Bool, degInto G X u₀ = 2 * α.toNat ∧ degInto G X v₀ = 2 * β.toNat := by
    intro X hX hX0
    obtain ⟨j, rfl⟩ := hspec.2.2.2.2.1 X hX
    have hj0 : j.1 ≠ 0 := fun h ↦ hX0 (congrArg (tailPair hG) (Fin.ext h))
    by_cases hj1 : j.1 = 1
    · left
      have h1lt : 0 + 1 < numPairs hG := by have := j.2; omega
      obtain ⟨u₁, v₁, huv₁, hP1, m1, m2, m3, m4⟩ :=
        (lem_successive_matching hG hcard 0 h1lt).1 u₀ v₀ huv₀ hP0
      have hje : j = ⟨1, h1lt⟩ := Fin.ext hj1
      rw [hje, hP1]; change degInto G ({u₁} ∪ {v₁}) u₀ = 1 ∧ degInto G ({u₁} ∪ {v₁}) v₀ = 1
      rw [degInto_union (disjoint_singleton.2 huv₁), degInto_union (disjoint_singleton.2 huv₁)]
      simp [degInto_singleton, m1, m2, m3, m4]
    · right
      obtain ⟨α, β, _, hu, hv, _⟩ := pair_nonconsec_half_biclique hG hcard (i := i0) (j := j)
        (by dsimp [i0]; omega) huv₀ hP0
      exact ⟨α, β, hu, hv⟩
  have hpart_eq := (colorPartition_pairRound_eq hG).1
  have hAp_cls := mem_union.1 (hpart_eq ▸ hAp)
  have hBp_cls := mem_union.1 (hpart_eq ▸ hBp)
  have hAp_pair : Ap ∈ pairClasses hG := by
    rcases hAp_cls with h | hA1
    · exact h
    · have hcA : Ap.card = 1 := (mem_filter.1 hA1).2
      have hlu := degInto_le_card (G := G) Ap u₀; have hlv := degInto_le_card (G := G) Ap v₀
      rcases hBp_cls with hB2 | hB1
      · rcases hpair_diff Bp hB2 hneBp0.symm with ⟨b1, b2⟩ | ⟨α, β, b1, b2⟩
        · omega
        · cases α <;> cases β <;> simp at b1 b2 <;> omega
      · have hcB : Bp.card = 1 := (mem_filter.1 hB1).2
        rw [hCAB, card_union_of_disjoint hdisjAB, hcA, hcB] at hge3; omega
  have hBp_pair : Bp ∈ pairClasses hG := by
    rcases hBp_cls with h | hB1
    · exact h
    · have hcB : Bp.card = 1 := (mem_filter.1 hB1).2
      have hlu := degInto_le_card (G := G) Bp u₀; have hlv := degInto_le_card (G := G) Bp v₀
      rcases hpair_diff Ap hAp_pair hneAp0.symm with ⟨a1, a2⟩ | ⟨α, β, a1, a2⟩
      · omega
      · cases α <;> cases β <;> simp at a1 a2 <;> omega
  obtain ⟨ja, hja⟩ := hspec.2.2.2.2.1 Ap hAp_pair
  obtain ⟨jb, hjb⟩ := hspec.2.2.2.2.1 Bp hBp_pair
  have hge2_of : ∀ (j : Fin (numPairs hG)), j.1 ≠ 0 →
      degInto G (tailPair hG j) u₀ ≠ degInto G (tailPair hG j) v₀ → 2 ≤ j.1 := by
    intro j hj0 hne_uv
    by_contra hlt
    have hj1 : j.1 = 1 := by omega
    have h1lt : 0 + 1 < numPairs hG := by have := j.2; omega
    obtain ⟨u₁, v₁, huv₁, hP1, m1, m2, m3, m4⟩ :=
      (lem_successive_matching hG hcard 0 h1lt).1 u₀ v₀ huv₀ hP0
    have hje : tailPair hG j = {u₁, v₁} := (congrArg (tailPair hG) (Fin.ext hj1)).trans hP1
    rw [hje] at hne_uv
    change degInto G ({u₁} ∪ {v₁}) u₀ ≠ degInto G ({u₁} ∪ {v₁}) v₀ at hne_uv
    rw [degInto_union (disjoint_singleton.2 huv₁),
      degInto_union (disjoint_singleton.2 huv₁)] at hne_uv
    simp [degInto_singleton, m1, m2, m3, m4] at hne_uv
  have hja2 : 2 ≤ ja.1 := hge2_of ja
    (fun h ↦ hneAp0 ((congrArg (tailPair hG) (Fin.ext h)).symm.trans hja))
    (by rw [hja, euA, evA]; exact hne_d)
  have hjb2 : 2 ≤ jb.1 := hge2_of jb
    (fun h ↦ hneBp0 ((congrArg (tailPair hG) (Fin.ext h)).symm.trans hjb))
    (by rw [hjb, euB, evB]; omega)
  have hjab_ne : ja.1 ≠ jb.1 := fun h ↦ hAB.2.1 (hja ▸ hjb ▸ congrArg (tailPair hG) (Fin.ext h))
  obtain ⟨a, b, ha2, hab_lt, hsp_ab⟩ : ∃ a b : Fin (numPairs hG),
      2 ≤ a.1 ∧ a.1 < b.1 ∧ IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b) := by
    rcases lt_or_gt_of_ne hjab_ne with hlt | hgt
    · exact ⟨ja, jb, hja2, hlt, hja ▸ hjb ▸ hAB⟩
    · exact ⟨jb, ja, hjb2, hgt, hjb ▸ hja ▸ hAB.symm⟩
  have hnp4 : 4 ≤ numPairs hG := by have := b.2; omega
  have hp3 : 3 ≤ pairRound hG := by have := (colorPartition_pairRound_eq hG).2.2.2.2; omega
  obtain ⟨αa, βa, hadja, hdua, hdva, _⟩ := pair_nonconsec_half_biclique hG hcard (i := i0) (j := a)
    (by dsimp [i0]; omega) huv₀ hP0
  obtain ⟨αb, βb, hadjb, hdub, hdvb, _⟩ := pair_nonconsec_half_biclique hG hcard (i := i0) (j := b)
    (by dsimp [i0]; omega) huv₀ hP0
  have heod := equal_opposite_deg_diff hG hp_pos hp_lt hsp_ab hsp0
    (by rw [classDeg_singleton_left, hdua]) (by rw [classDeg_singleton_left, hdub])
    (by rw [classDeg_singleton_left, hdva]) (by rw [classDeg_singleton_left, hdvb])
  have hcases : (αa = true ∧ βa = false ∧ αb = false ∧ βb = true) ∨
      (αa = false ∧ βa = true ∧ αb = true ∧ βb = false) := by
    cases αa <;> cases βa <;> cases αb <;> cases βb <;> simp at heod ⊢
  obtain ⟨_, _, hdisj_ab, hCpm1_eq, _⟩ :=
    splitClass_eq_union_of_isSplitPair hG (by omega) hsp_ab
  have hCpm1_card : (splitClass hG (pairRound hG - 1) hpm1_lt).card = 4 := by
    rw [hCpm1_eq, card_union_of_disjoint hdisj_ab, (hspec.1 a).1, (hspec.1 b).1]
  have hP0_ne : (tailPair hG i0).Nonempty := by rw [hP0]; exact insert_nonempty u₀ {v₀}
  have hdeg_P0_C : classDeg G (tailPair hG i0) (splitClass hG (pairRound hG - 1) hpm1_lt) =
      some 2 := by
    rw [hCpm1_eq]
    refine classDeg_eq_some_iff.2 ⟨hP0_ne, fun x hx ↦ ?_⟩
    rw [degInto_union hdisj_ab]
    rcases mem_pair_iff (hP0 ▸ hx) with rfl | rfl
    · rw [hdua, hdub]; rcases hcases with ⟨rfl, _, rfl, _⟩ | ⟨rfl, _, rfl, _⟩ <;> rfl
    · rw [hdva, hdvb]; rcases hcases with ⟨_, rfl, _, rfl⟩ | ⟨_, rfl, _, rfl⟩ <;> rfl
  have hdeg_C_P0 : classDeg G (splitClass hG (pairRound hG - 1) hpm1_lt) (tailPair hG i0) =
      some 1 := by
    rw [hCpm1_eq]
    refine classDeg_eq_some_iff.2 ⟨(nonempty_of_mem_colorPartition
      (mem_filter.1 (hspec.2.2.1 a)).1).mono subset_union_left, fun w hw ↦ ?_⟩
    rw [hP0]; change degInto G ({u₀} ∪ {v₀}) w = 1
    rw [degInto_union (disjoint_singleton.2 huv₀), degInto_singleton, degInto_singleton,
      G.adj_comm w u₀, G.adj_comm w v₀]
    rcases mem_union.1 hw with hwa | hwb
    · obtain ⟨e1, e2⟩ := hadja w hwa
      rcases hcases with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩
      · have n2 : ¬ G.Adj v₀ w := by simpa using e2
        simp [e1.2 rfl, n2]
      · have n1 : ¬ G.Adj u₀ w := by simpa using e1
        simp [n1, e2.2 rfl]
    · obtain ⟨e1, e2⟩ := hadjb w hwb
      rcases hcases with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · have n1 : ¬ G.Adj u₀ w := by simpa using e1
        simp [n1, e2.2 rfl]
      · have n2 : ¬ G.Adj v₀ w := by simpa using e2
        simp [e1.2 rfl, n2]
  refine ⟨a, b, hpm1_lt, hnp4, ha2, hab_lt, hp3, hsp_ab, hCpm1_card, hCpm1_eq,
    hdeg_P0_C, hdeg_C_P0, ?_, ?_⟩
  · rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨u₀, v₀, huv₀, hP0,
        fun w hw ↦ ⟨(hadja w hw).1.2 rfl, by simpa using (hadja w hw).2⟩,
        fun w hw ↦ ⟨(hadjb w hw).2.2 rfl, by simpa using (hadjb w hw).1⟩⟩
    · exact ⟨v₀, u₀, huv₀.symm, hP0.trans (pair_comm u₀ v₀),
        fun w hw ↦ ⟨(hadja w hw).2.2 rfl, by simpa using (hadja w hw).1⟩,
        fun w hw ↦ ⟨(hadjb w hw).1.2 rfl, by simpa using (hadjb w hw).2⟩⟩
  · intro C' hC' hn0 hn1 hna hnb
    have hbal_P0_C' : IsBalancedWrt G (tailPair hG i0) C' := by
      have hex := ((lem_work_backwards hG hcard hp_lt).2 hp_pos hsp_ab).1 C' hC'
      rcases isBalancedWrt_or_isUnbalancedWrt (G := G) hP0_ne C' with hb | hu
      · exact hb
      · exact False.elim ((hex.1 hu).elim hna hnb)
    obtain ⟨_, d0, hd0⟩ := isBalancedWrt_iff.1 hbal_P0_C'
    have hdu0 : degInto G C' u₀ = d0 := hd0 u₀ (hP0 ▸ mem_insert_self u₀ {v₀})
    have hdv0 : degInto G C' v₀ = d0 := hd0 v₀ (hP0 ▸ mem_insert_of_mem (mem_singleton_self v₀))
    rcases mem_union.1 (hpart_eq ▸ hC') with hCp | hCs
    · obtain ⟨j, rfl⟩ := hspec.2.2.2.2.1 C' hCp
      have hj2 : 0 + 1 < j.1 := by
        have h0 : j.1 ≠ 0 := fun h ↦ hn0 (congrArg (tailPair hG) (Fin.ext h))
        have h1 : j.1 ≠ 1 := fun h ↦ hn1 (congrArg (tailPair hG) (Fin.ext h))
        omega
      obtain ⟨α, β, hadj, hu, hv, _⟩ := pair_nonconsec_half_biclique hG hcard (i := i0) (j := j)
        hj2 huv₀ hP0
      have hαβ : α = β := by
        have : 2 * α.toNat = 2 * β.toNat := by omega
        cases α <;> cases β <;> simp at this ⊢
      subst hαβ
      have hc2 : (tailPair hG j).card = 2 := (hspec.1 j).1
      have hPj_ne : (tailPair hG j).Nonempty := card_pos.1 (by omega)
      cases hα : α
      · left
        refine ⟨classDeg_eq_some_iff.2 ⟨hP0_ne, fun x hx ↦ by
            rw [hd0 x hx, ← hdu0, hu, hα]; rfl⟩,
          classDeg_eq_some_iff.2 ⟨hPj_ne, fun w hw ↦ ?_⟩⟩
        rw [hP0]; change degInto G ({u₀} ∪ {v₀}) w = 0
        rw [degInto_union (disjoint_singleton.2 huv₀), degInto_singleton, degInto_singleton,
          G.adj_comm w u₀, G.adj_comm w v₀]
        obtain ⟨e1, e2⟩ := hadj w hw
        have n1 : ¬ G.Adj u₀ w := fun h ↦ Bool.false_ne_true (hα ▸ e1.1 h)
        have n2 : ¬ G.Adj v₀ w := fun h ↦ Bool.false_ne_true (hα ▸ e2.1 h)
        simp [n1, n2]
      · right
        refine ⟨classDeg_eq_some_iff.2 ⟨hP0_ne, fun x hx ↦ by
            rw [hd0 x hx, ← hdu0, hu, hα, hc2]; rfl⟩,
          classDeg_eq_some_iff.2 ⟨hPj_ne, fun w hw ↦ ?_⟩⟩
        rw [hP0]; change degInto G ({u₀} ∪ {v₀}) w = 2
        rw [degInto_union (disjoint_singleton.2 huv₀), degInto_singleton, degInto_singleton,
          G.adj_comm w u₀, G.adj_comm w v₀]
        obtain ⟨e1, e2⟩ := hadj w hw; simp [e1.2 hα, e2.2 hα]
    · obtain ⟨s, rfl⟩ := card_eq_one.1 (mem_filter.1 hCs).2
      rw [degInto_singleton] at hdu0 hdv0
      by_cases hus : G.Adj u₀ s
      · have hd1 : d0 = 1 := by simp [hus] at hdu0; exact hdu0.symm
        have hvs : G.Adj v₀ s := by by_cases h : G.Adj v₀ s <;> simp [h, hd1] at hdv0; exact h
        right; refine ⟨classDeg_eq_some_iff.2 ⟨hP0_ne, fun x hx ↦ by
          rw [hd0 x hx, hd1, card_singleton]⟩, ?_⟩
        rw [classDeg_singleton_left, hP0]; change some (degInto G ({u₀} ∪ {v₀}) s) = some 2
        rw [degInto_union (disjoint_singleton.2 huv₀)]; simp [degInto_singleton, G.adj_comm s, hus,
          hvs]
      · have hd0' : d0 = 0 := by simp [hus] at hdu0; exact hdu0.symm
        have hvs : ¬ G.Adj v₀ s := fun h ↦ by simp [h, hd0'] at hdv0
        left; refine ⟨classDeg_eq_some_iff.2 ⟨hP0_ne, fun x hx ↦ by rw [hd0 x hx, hd0']⟩, ?_⟩
        rw [classDeg_singleton_left, hP0]; change some (degInto G ({u₀} ∪ {v₀}) s) = some 0
        rw [degInto_union (disjoint_singleton.2 huv₀)]; simp [degInto_singleton, G.adj_comm s, hus,
          hvs]

/-- **Lemma 4.3** (`lem:C_p-1`, `main.tex:603-605`): For `{A_p, B_p} = π^p \ π^{p-1}`,
`|A_p| = |B_p| = 2` (`A_p, B_p ∈ π_P`) and `|C_{p-1}| = 4`. -/
theorem lem_Cp_pred (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {Ap Bp : Finset V} (hAB : IsSplitPair G (pairRound hG) Ap Bp) :
    Ap.card = 2 ∧ Bp.card = 2 ∧ Ap ∈ pairClasses hG ∧ Bp ∈ pairClasses hG ∧
      (splitClass hG (pairRound hG - 1)
        (numPairs_pos_and_Cp_pred_bounds hG hcard).choose).card = 4 := by
  obtain ⟨a, b, _, _, _, _, _, hsp_ab, hc4, _⟩ := lem_P1_Pa_Pb hG hcard
  have hpair : ({Ap, Bp} : Finset _) = {tailPair hG a, tailPair hG b} :=
    hAB.2.2.symm.trans hsp_ab.2.2
  have hAm := mem_pair_iff (hpair ▸ mem_insert_self Ap {Bp})
  have hBm := mem_pair_iff (hpair ▸ mem_insert_of_mem (mem_singleton_self Bp))
  have hspec := tailPair_partition_spec hG
  exact ⟨hAm.elim (fun h ↦ h ▸ (hspec.1 a).1) (fun h ↦ h ▸ (hspec.1 b).1),
    hBm.elim (fun h ↦ h ▸ (hspec.1 a).1) (fun h ↦ h ▸ (hspec.1 b).1),
    hAm.elim (fun h ↦ h.symm ▸ hspec.2.2.1 a) (fun h ↦ h.symm ▸ hspec.2.2.1 b),
    hBm.elim (fun h ↦ h.symm ▸ hspec.2.2.1 a) (fun h ↦ h.symm ▸ hspec.2.2.1 b), hc4⟩

/-- **Lemma 4.5** (`lem:non-successive-pairs`, `main.tex:640-645`): Singleton-pair adjacencies are
empty or `K_{1,2}`, and non-successive pair adjacencies outside `(P_1, A_p), (P_1, B_p)` are empty
or `K_{2,2}`. -/
theorem lem_non_successive_pairs (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    (∀ (i : Fin (numPairs hG)), ∀ S ∈ singletonClasses hG,
      (classDeg G (tailPair hG i) S = some 0 ∧ classDeg G S (tailPair hG i) = some 0) ∨
      (classDeg G (tailPair hG i) S = some 1 ∧ classDeg G S (tailPair hG i) = some 2)) ∧
    (∀ {Ap Bp : Finset V}, IsSplitPair G (pairRound hG) Ap Bp →
      ∀ (i j : Fin (numPairs hG)), i.1 + 1 < j.1 →
        ¬ (i.1 = 0 ∧ (tailPair hG j = Ap ∨ tailPair hG j = Bp)) →
        (classDeg G (tailPair hG i) (tailPair hG j) = some 0 ∧
          classDeg G (tailPair hG j) (tailPair hG i) = some 0) ∨
        (classDeg G (tailPair hG i) (tailPair hG j) = some 2 ∧
          classDeg G (tailPair hG j) (tailPair hG i) = some 2)) := by
  classical
  obtain ⟨a, b, _, hnp4, _, _, _, hsp_ab, _, _, _, _, _, hP0_other⟩ := lem_P1_Pa_Pb hG hcard
  have hspec := tailPair_partition_spec hG
  refine ⟨fun i S hS ↦ ?_, fun {Ap Bp} hAB i j hij hnot ↦ ?_⟩
  · by_cases hi0 : i.1 = 0
    · have hie : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hie]
      have hc1 : S.card = 1 := (mem_filter.1 hS).2
      have hne_pair : ∀ k : Fin (numPairs hG), S ≠ tailPair hG k := fun k h ↦ by
        rw [h, (hspec.1 k).1] at hc1; omega
      simpa [hc1] using hP0_other S (mem_filter.1 hS).1 (hne_pair _) (hne_pair _)
        (hne_pair _) (hne_pair _)
    · let ipred : ℕ := i.1 - 1
      have hip_lt : ipred + 1 < numPairs hG := by have := i.2; omega
      have hie : (⟨ipred + 1, hip_lt⟩ : Fin (numPairs hG)) = i :=
        Fin.ext (show ipred + 1 = i.1 by omega)
      have hSm : S ∈ colorPartition G (pairRound hG + ipred + 1) := by
        simpa only [Nat.add_assoc] using hspec.2.2.2.2.2 ⟨ipred + 1, hip_lt⟩ S hS
      obtain ⟨s, rfl⟩ := card_eq_one.1 (mem_filter.1 hS).2
      have hnsub : ¬ ({s} : Finset V) ⊆ tailPair hG ⟨ipred, by omega⟩ := fun hsub ↦
        disjoint_right.1 (tailPair_disjoint_singleton hG ⟨ipred, by omega⟩ hS)
          (mem_singleton_self s) (hsub (mem_singleton_self s))
      have hb : IsBalancedWrt G (tailPair hG i) {s} :=
        hie ▸ (lem_successive_matching hG hcard ipred hip_lt).2 {s} hSm hnsub
      obtain ⟨_, u, v, huv, hPi, _⟩ := hspec.1 i
      obtain ⟨hPi_ne, d, hd⟩ := isBalancedWrt_iff.1 hb
      have hdu := hd u (hPi ▸ mem_insert_self u {v})
      have hdv := hd v (hPi ▸ mem_insert_of_mem (mem_singleton_self v))
      rw [degInto_singleton] at hdu hdv
      by_cases hus : G.Adj u s
      · have hd1 : d = 1 := by simp [hus] at hdu; exact hdu.symm
        have hvs : G.Adj v s := by by_cases h : G.Adj v s <;> simp [h, hd1] at hdv; exact h
        right; refine ⟨hd1 ▸ classDeg_eq_some_iff.2 ⟨hPi_ne, hd⟩, ?_⟩
        rw [classDeg_singleton_left, hPi]; change some (degInto G ({u} ∪ {v}) s) = some 2
        rw [degInto_union (disjoint_singleton.2 huv)]; simp [degInto_singleton, G.adj_comm s, hus,
          hvs]
      · have hd0 : d = 0 := by simp [hus] at hdu; exact hdu.symm
        have hvs : ¬ G.Adj v s := fun h ↦ by simp [h, hd0] at hdv
        left; refine ⟨hd0 ▸ classDeg_eq_some_iff.2 ⟨hPi_ne, hd⟩, ?_⟩
        rw [classDeg_singleton_left, hPi]; change some (degInto G ({u} ∪ {v}) s) = some 0
        rw [degInto_union (disjoint_singleton.2 huv)]; simp [degInto_singleton, G.adj_comm s, hus,
          hvs]
  · have hpair : ({Ap, Bp} : Finset _) = {tailPair hG a, tailPair hG b} :=
      hAB.2.2.symm.trans hsp_ab.2.2
    by_cases hi0 : i.1 = 0
    · have hie : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hie]
      have hPj_mem : tailPair hG j ∈ colorPartition G (pairRound hG) :=
        (mem_filter.1 (hspec.2.2.1 j)).1
      have hn0 : tailPair hG j ≠ tailPair hG ⟨0, by omega⟩ := fun h ↦ by
        have : j.1 = 0 := congrArg Fin.val (hspec.2.2.2.1 h); omega
      have hn1 : tailPair hG j ≠ tailPair hG ⟨1, by omega⟩ := fun h ↦ by
        have : j.1 = 1 := congrArg Fin.val (hspec.2.2.2.1 h); omega
      have hna : tailPair hG j ≠ tailPair hG a := fun h ↦
        hnot ⟨hi0, mem_pair_iff (hpair.symm ▸ h.symm ▸ mem_insert_self _ _)⟩
      have hnb : tailPair hG j ≠ tailPair hG b := fun h ↦
        hnot ⟨hi0, mem_pair_iff (hpair.symm ▸ h.symm ▸ mem_insert_of_mem (mem_singleton_self _))⟩
      simpa [(hspec.1 j).1] using hP0_other _ hPj_mem hn0 hn1 hna hnb
    · obtain ⟨_, ui, vi, huvi, hPi, _⟩ := hspec.1 i
      obtain ⟨α, β, hadj, hdu, hdv, hαβ⟩ :=
        pair_nonconsec_half_biclique hG hcard hij huvi hPi
      rw [← hαβ (by omega)] at hadj hdv
      have hPi_ne : (tailPair hG i).Nonempty := by rw [hPi]; exact insert_nonempty ui {vi}
      have hPj_ne : (tailPair hG j).Nonempty := card_pos.1 (by rw [(hspec.1 j).1]; decide)
      cases hα : α
      · left
        refine ⟨classDeg_eq_some_iff.2 ⟨hPi_ne, fun x hx ↦ ?_⟩,
          classDeg_eq_some_iff.2 ⟨hPj_ne, fun w hw ↦ ?_⟩⟩
        · rcases mem_pair_iff (hPi ▸ hx) with rfl | rfl <;> simp [hdu, hdv, hα]
        · rw [hPi]; change degInto G ({ui} ∪ {vi}) w = 0
          rw [degInto_union (disjoint_singleton.2 huvi), degInto_singleton, degInto_singleton,
            G.adj_comm w ui, G.adj_comm w vi]
          obtain ⟨e1, e2⟩ := hadj w hw
          have n1 : ¬ G.Adj ui w := fun h ↦ Bool.false_ne_true (hα ▸ e1.1 h)
          have n2 : ¬ G.Adj vi w := fun h ↦ Bool.false_ne_true (hα ▸ e2.1 h)
          simp [n1, n2]
      · right
        refine ⟨classDeg_eq_some_iff.2 ⟨hPi_ne, fun x hx ↦ ?_⟩,
          classDeg_eq_some_iff.2 ⟨hPj_ne, fun w hw ↦ ?_⟩⟩
        · rcases mem_pair_iff (hPi ▸ hx) with rfl | rfl <;> simp [hdu, hdv, hα]
        · rw [hPi]; change degInto G ({ui} ∪ {vi}) w = 2
          rw [degInto_union (disjoint_singleton.2 huvi), degInto_singleton, degInto_singleton,
            G.adj_comm w ui, G.adj_comm w vi]
          obtain ⟨e1, e2⟩ := hadj w hw; simp [e1.2 hα, e2.2 hα]

/-- **Lemma 4.6** (`lem:bdista`, `main.tex:660-661`): The two pairs `{A_p, B_p} = {P_a, P_b}`
(`a < b`) satisfy `b = a + 1 ∨ b = a + 2`. -/
theorem lem_b_dist_a (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V)
    {a b : Fin (numPairs hG)} (hab : a.1 < b.1)
    (hsp : IsSplitPair G (pairRound hG) (tailPair hG a) (tailPair hG b)) :
    b.1 = a.1 + 1 ∨ b.1 = a.1 + 2 := by
  obtain ⟨a', b', hpm1_lt, _, ha'2, _, hp3, hsp', _⟩ := lem_P1_Pa_Pb hG hcard
  have hspec := tailPair_partition_spec hG
  have heq_ab : a = a' ∧ b = b' := by
    have hpair : ({tailPair hG a, tailPair hG b} : Finset _) = {tailPair hG a', tailPair hG b'} :=
      hsp.2.2.symm.trans hsp'.2.2
    have h1 := (mem_pair_iff (hpair ▸ mem_insert_self _ _)).imp
      (fun h ↦ hspec.2.2.2.1 h) (fun h ↦ hspec.2.2.2.1 h)
    have h2 := (mem_pair_iff (hpair ▸ mem_insert_of_mem (mem_singleton_self _))).imp
      (fun h ↦ hspec.2.2.2.1 h) (fun h ↦ hspec.2.2.2.1 h)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
  rcases heq_ab with ⟨rfl, rfl⟩
  by_contra hgt
  have hb3 : a.1 + 3 ≤ b.1 := by omega
  let i1 : Fin (numPairs hG) := ⟨a.1 - 1, by have := b.2; omega⟩
  let i2 : Fin (numPairs hG) := ⟨a.1 + 1, by have := b.2; omega⟩
  let i3 : Fin (numPairs hG) := ⟨b.1 - 1, by have := b.2; omega⟩
  obtain ⟨_, _, _, hC_eq, hπpm1⟩ := splitClass_eq_union_of_isSplitPair hG (by omega) hsp
  have hmem_pm1 : ∀ k : Fin (numPairs hG), k.1 ≠ a.1 → k.1 ≠ b.1 →
      tailPair hG k ∈ colorPartition G (pairRound hG - 1) := fun k hka hkb ↦ by
    rw [hπpm1]
    exact mem_insert_of_mem (mem_erase.2 ⟨fun h ↦ hkb (congrArg Fin.val (hspec.2.2.2.1 h)),
      mem_erase.2 ⟨fun h ↦ hka (congrArg Fin.val (hspec.2.2.2.1 h)),
        (mem_filter.1 (hspec.2.2.1 k)).1⟩⟩)
  have hconsec_deg : ∀ (m : ℕ) (hm : m + 1 < numPairs hG),
      classDeg G (tailPair hG ⟨m, by omega⟩) (tailPair hG ⟨m + 1, hm⟩) = some 1 ∧
      classDeg G (tailPair hG ⟨m + 1, hm⟩) (tailPair hG ⟨m, by omega⟩) = some 1 := by
    classical
    intro m hm
    obtain ⟨_, u₀, v₀, huv₀, hP0, _⟩ := hspec.1 ⟨m, by omega⟩
    obtain ⟨u₁, v₁, huv₁, hP1, m1, m2, m3, m4⟩ :=
      (lem_successive_matching hG hcard m hm).1 u₀ v₀ huv₀ hP0
    refine ⟨classDeg_eq_some_iff.2 ⟨by rw [hP0]; exact insert_nonempty u₀ {v₀}, fun x hx ↦ ?_⟩,
      classDeg_eq_some_iff.2 ⟨by rw [hP1]; exact insert_nonempty u₁ {v₁}, fun x hx ↦ ?_⟩⟩
    · rw [hP1]; change degInto G ({u₁} ∪ {v₁}) x = 1
      rw [degInto_union (disjoint_singleton.2 huv₁), degInto_singleton, degInto_singleton]
      rcases mem_pair_iff (hP0 ▸ hx) with rfl | rfl <;> simp [m1, m2, m3, m4]
    · rw [hP0]; change degInto G ({u₀} ∪ {v₀}) x = 1
      rw [degInto_union (disjoint_singleton.2 huv₀), degInto_singleton, degInto_singleton]
      rcases mem_pair_iff (hP1 ▸ hx) with rfl | rfl <;>
        simp [G.adj_comm _ u₀, G.adj_comm _ v₀, m1, m2, m3, m4]
  have hnsp := (lem_non_successive_pairs hG hcard).2 hsp
  have hunb_of : ∀ (k x y : Fin (numPairs hG)),
      tailPair hG x ⊆ splitClass hG (pairRound hG - 1) hpm1_lt →
      tailPair hG y ⊆ splitClass hG (pairRound hG - 1) hpm1_lt →
      classDeg G (tailPair hG x) (tailPair hG k) = some 1 →
      (classDeg G (tailPair hG y) (tailPair hG k) = some 0 ∨
        classDeg G (tailPair hG y) (tailPair hG k) = some 2) →
      IsUnbalancedWrt G (splitClass hG (pairRound hG - 1) hpm1_lt) (tailPair hG k) := by
    intro k x y hsx hsy h1 h02
    rw [isUnbalancedWrt_iff]
    obtain ⟨⟨ux, hux⟩, hdx⟩ := classDeg_eq_some_iff.1 h1
    rcases h02 with h0 | h2
    · obtain ⟨⟨uy, huy⟩, hdy⟩ := classDeg_eq_some_iff.1 h0
      exact ⟨ux, hsx hux, uy, hsy huy, by rw [hdx ux hux, hdy uy huy]; decide⟩
    · obtain ⟨⟨uy, huy⟩, hdy⟩ := classDeg_eq_some_iff.1 h2
      exact ⟨ux, hsx hux, uy, hsy huy, by rw [hdx ux hux, hdy uy huy]; decide⟩
  have hsa : tailPair hG a ⊆ splitClass hG (pairRound hG - 1) hpm1_lt := hC_eq ▸ subset_union_left
  have hsb : tailPair hG b ⊆ splitClass hG (pairRound hG - 1) hpm1_lt := hC_eq ▸ subset_union_right
  have ha_eq : (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (numPairs hG)) = a :=
    Fin.ext (show a.1 - 1 + 1 = a.1 by omega)
  have hb_eq : (⟨b.1 - 1 + 1, by have := b.2; omega⟩ : Fin (numPairs hG)) = b :=
    Fin.ext (show b.1 - 1 + 1 = b.1 by omega)
  have hu1 : IsUnbalancedWrt G (splitClass hG (pairRound hG - 1) hpm1_lt) (tailPair hG i1) :=
    hunb_of i1 a b hsa hsb (ha_eq ▸ (hconsec_deg (a.1 - 1) (by have := a.2; omega)).2)
      ((hnsp i1 b (by dsimp [i1]; omega) (by dsimp [i1]; omega)).imp And.right And.right)
  have hu2 : IsUnbalancedWrt G (splitClass hG (pairRound hG - 1) hpm1_lt) (tailPair hG i2) :=
    hunb_of i2 a b hsa hsb (hconsec_deg a.1 (by have := b.2; omega)).1
      ((hnsp i2 b (by dsimp [i2]; omega) (by dsimp [i2]; omega)).imp And.right And.right)
  have hu3 : IsUnbalancedWrt G (splitClass hG (pairRound hG - 1) hpm1_lt) (tailPair hG i3) :=
    hunb_of i3 b a hsb hsa (hb_eq ▸ (hconsec_deg (b.1 - 1) (by have := b.2; omega)).2)
      ((hnsp a i3 (by dsimp [i3]; omega) (by omega)).imp And.left And.left)
  have hne_p : ∀ x y : Fin (numPairs hG), x.1 ≠ y.1 → tailPair hG x ≠ tailPair hG y :=
    fun x y hxy h ↦ hxy (congrArg Fin.val (hspec.2.2.2.1 h))
  exact not_three_unbalanced hG (by omega) hpm1_lt
    (hmem_pm1 i1 (by dsimp [i1]; omega) (by dsimp [i1]; omega))
    (hmem_pm1 i2 (by dsimp [i2]; omega) (by dsimp [i2]; omega))
    (hmem_pm1 i3 (by dsimp [i3]; omega) (by dsimp [i3]; omega))
    (hne_p i1 i2 (by dsimp [i1, i2]; omega))
    (hne_p i1 i3 (by dsimp [i1, i3]; omega))
    (hne_p i2 i3 (by dsimp [i2, i3]; omega))
    hu1 hu2 hu3

/-- **Canonical `LRTemplate` Representation Theorem**: Every long-refinement graph `G` of order
`|V| > 1` admits a canonical `LRTemplate` `T` and a graph isomorphism `e : T.toGraph ≃g G` sending
`T.pairSet k` to `tailPair hG k` and `T.singSet s` bijectively to `singletonClasses hG`. -/
theorem exists_lrTemplate_iso (hG : IsLongRefinement G) (hcard : 1 < Fintype.card V) :
    ∃ (T : LRTemplate) (e : T.toGraph ≃g G) (hnp : T.nP = numPairs hG)
      (_ : 2 ≤ T.a) (hab : T.a < T.b) (hb : T.b < T.nP),
      (T.b = T.a + 1 ∨ T.b = T.a + 2) ∧
      4 ≤ T.nP ∧ 3 ≤ pairRound hG ∧
      T.nS = (singletonClasses hG).card ∧
      pairRound hG = T.nP + T.nS - 1 ∧
      IsSplitPair G (pairRound hG)
        (tailPair hG ⟨T.a, hnp ▸ lt_trans hab hb⟩) (tailPair hG ⟨T.b, hnp ▸ hb⟩) ∧
      (∀ i : Fin T.nP, (T.pairSet i).map e.toEquiv.toEmbedding = tailPair hG (i.cast hnp)) ∧
      (∀ s : Fin T.nS, (T.singSet s).map e.toEquiv.toEmbedding ∈ singletonClasses hG) ∧
      (∀ S ∈ singletonClasses hG, ∃ s : Fin T.nS,
        (T.singSet s).map e.toEquiv.toEmbedding = S) := by
  classical
  obtain ⟨a, b, _, hnp4, ha2, hab, hp3, hsp_ab, _, _, _, _,
    ⟨u₀', v₀', _, hP0', hadja', hadjb'⟩, _⟩ := lem_P1_Pa_Pb hG hcard
  have hbdist := lem_b_dist_a hG hcard hab hsp_ab
  obtain ⟨f0, hf0_pair, hf0_match⟩ := exists_coherent_pair_verts hG hcard
  have hspec := tailPair_partition_spec hG
  have hpart := colorPartition_pairRound_eq hG
  have hf0_0 : ({f0 ⟨0, by omega⟩ false, f0 ⟨0, by omega⟩ true} : Finset V) = {u₀', v₀'} :=
    (hf0_pair ⟨0, by omega⟩).2.symm.trans hP0'
  obtain ⟨f, hf_pair, hf_match, hf_0f, hf_0t⟩ :
      ∃ f : Fin (numPairs hG) → Bool → V,
        (∀ k, f k false ≠ f k true ∧ tailPair hG k = {f k false, f k true}) ∧
        (∀ (k : ℕ) (hk : k + 1 < numPairs hG) (β₁ β₂ : Bool),
          G.Adj (f ⟨k, by omega⟩ β₁) (f ⟨k + 1, hk⟩ β₂) ↔ β₁ = β₂) ∧
        f ⟨0, by omega⟩ false = u₀' ∧ f ⟨0, by omega⟩ true = v₀' := by
    have h0m := mem_pair_iff (hf0_0 ▸ mem_insert_self _ _)
    have h1m := mem_pair_iff (hf0_0 ▸ mem_insert_of_mem (mem_singleton_self _))
    have hne0 := (hf0_pair ⟨0, by omega⟩).1
    rcases h0m with h0u | h0v <;> rcases h1m with h1u | h1v
    · exact absurd (h0u.trans h1u.symm) hne0
    · exact ⟨f0, hf0_pair, hf0_match, h0u, h1v⟩
    · refine ⟨fun k β ↦ f0 k (!β), fun k ↦ ⟨(hf0_pair k).1.symm,
          (hf0_pair k).2.trans (pair_comm _ _)⟩,
        fun k hk β₁ β₂ ↦ by rw [hf0_match k hk]; cases β₁ <;> cases β₂ <;> simp, h1u, h0v⟩
    · exact absurd (h0v.trans h1v.symm) hne0
  let nP := numPairs hG; let nS := (singletonClasses hG).card
  obtain ⟨eSing⟩ := Fintype.truncEquivFinOfCardEq
    (Fintype.card_coe (singletonClasses hG) : Fintype.card {S // S ∈ singletonClasses hG} = nS)
  choose sf hsf using fun s : Fin nS ↦ card_eq_one.1 (mem_filter.1 (eSing.symm s).2).2
  have hsf_mem : ∀ s : Fin nS, ({sf s} : Finset V) ∈ singletonClasses hG := fun s ↦
    hsf s ▸ (eSing.symm s).2
  have hsf_inj : Function.Injective sf := fun s₁ s₂ h ↦
    eSing.symm.injective (Subtype.ext ((hsf s₁).trans (by rw [h, ← hsf s₂])))
  have hsf_surj : ∀ S ∈ singletonClasses hG, ∃ s : Fin nS, ({sf s} : Finset V) = S := fun S hS ↦
    ⟨eSing ⟨S, hS⟩, by simpa using (hsf (eSing ⟨S, hS⟩)).symm⟩
  let k22 (i j : Fin nP) : Bool :=
    if (i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∨ (i.1 = 0 ∧ (j.1 = a.1 ∨ j.1 = b.1)) ∨
        (j.1 = 0 ∧ (i.1 = a.1 ∨ i.1 = b.1)) then false
    else decide (G.Adj (f i false) (f j false))
  let T : LRTemplate :=
    { nP := nP, nS := nS, a := a.1, b := b.1
      internalEdge := fun i ↦ decide (G.Adj (f i false) (f i true))
      pairK22 := k22, singPair := fun s i ↦ decide (G.Adj (sf s) (f i false))
      singEdge := fun s₁ s₂ ↦ decide (G.Adj (sf s₁) (sf s₂))
      pairK22_symm := fun i j ↦ by
        dsimp only [k22]
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega) | simp [G.adj_comm]
      pairK22_clean := fun i j hc ↦ by dsimp only [k22]; simp [hc]
      singEdge_symm := fun s₁ s₂ ↦ by simp [G.adj_comm]
      singEdge_irrefl := fun s ↦ by simp }
  let φ : LRVertex T → V | .inl (i, β) => f i β | .inr s => sf s
  have hmem_f : ∀ (i : Fin nP) (β : Bool), f i β ∈ tailPair hG i := fun i β ↦ by
    rw [(hf_pair i).2]; cases β <;> simp
  have hφ_inj : Function.Injective φ := by
    rintro (⟨i, β₁⟩ | s₁) (⟨j, β₂⟩ | s₂) heq
    · dsimp [φ] at heq; by_cases hij : i = j
      · subst hij; cases β₁ <;> cases β₂ <;>
          first | rfl | exact absurd heq (hf_pair i).1 | exact absurd heq (hf_pair i).1.symm
      · exact absurd (heq ▸ hmem_f i β₁) (disjoint_right.1 (tailPair_disjoint hG hij) (hmem_f j β₂))
    · dsimp [φ] at heq; exact (disjoint_left.1 (tailPair_disjoint_singleton hG i (hsf_mem s₂))
        (heq ▸ hmem_f i β₁) (mem_singleton_self _)).elim
    · dsimp [φ] at heq; exact (disjoint_left.1 (tailPair_disjoint_singleton hG j (hsf_mem s₁))
        (heq.symm ▸ hmem_f j β₂) (mem_singleton_self _)).elim
    · exact congrArg Sum.inr (hsf_inj heq)
  have hcard_eq : Fintype.card (LRVertex T) = Fintype.card V := T.card_vertex.trans hpart.2.2.2.1
  have hnsp := lem_non_successive_pairs hG hcard
  have deg_pair_eq : ∀ (x : V) (j : Fin nP), degInto G (tailPair hG j) x =
      (if G.Adj x (f j false) then 1 else 0) + (if G.Adj x (f j true) then 1 else 0) := fun x j ↦ by
    rw [(hf_pair j).2]; change degInto G ({f j false} ∪ {f j true}) x = _
    rw [degInto_union (disjoint_singleton.2 (hf_pair j).1), degInto_singleton, degInto_singleton]
  have hk22_adj : ∀ (i j : Fin nP) (β₁ β₂ : Bool), i.1 + 1 < j.1 →
      ¬ (i.1 = 0 ∧ (j = a ∨ j = b)) →
        (G.Adj (f i β₁) (f j β₂) ↔ G.Adj (f i false) (f j false)) := by
    intro i j β₁ β₂ hij hnot
    have hnot' : ¬ (i.1 = 0 ∧ (tailPair hG j = tailPair hG a ∨ tailPair hG j = tailPair hG b)) :=
      fun ⟨hi0, hor⟩ ↦ hnot ⟨hi0, hor.imp (fun h ↦ hspec.2.2.2.1 h) (fun h ↦ hspec.2.2.2.1 h)⟩
    rcases hnsp.2 hsp_ab i j hij hnot' with ⟨h0, _⟩ | ⟨h2, _⟩
    · have hall0 : ∀ β β', ¬ G.Adj (f i β) (f j β') := fun β β' ha_adj ↦ by
        have hd := (classDeg_eq_some_iff.1 h0).2 (f i β) (hmem_f i β)
        rw [deg_pair_eq] at hd; cases β' <;> simp [ha_adj] at hd
      simp [hall0]
    · have hall1 : ∀ β β', G.Adj (f i β) (f j β') := fun β β' ↦ by
        have hd := (classDeg_eq_some_iff.1 h2).2 (f i β) (hmem_f i β)
        rw [deg_pair_eq] at hd; by_contra hna
        cases β'
        · by_cases h' : G.Adj (f i β) (f j true) <;> simp [hna, h'] at hd
        · by_cases h' : G.Adj (f i β) (f j false) <;> simp [hna, h'] at hd
      simp [hall1]
  have hsp_adj : ∀ (s : Fin nS) (i : Fin nP) (β : Bool),
      G.Adj (sf s) (f i β) ↔ G.Adj (sf s) (f i false) := by
    intro s i β; cases β; · rfl
    rcases hnsp.1 i {sf s} (hsf_mem s) with ⟨_, h0⟩ | ⟨_, h2⟩
    · have hd := Option.some.inj ((classDeg_singleton_left _ _).symm.trans h0)
      rw [deg_pair_eq] at hd
      have n1 : ¬ G.Adj (sf s) (f i false) := fun h ↦ by simp [h] at hd
      have n2 : ¬ G.Adj (sf s) (f i true) := fun h ↦ by simp [h] at hd
      simp [n1, n2]
    · have hd := Option.some.inj ((classDeg_singleton_left _ _).symm.trans h2)
      rw [deg_pair_eq] at hd
      have y1 : G.Adj (sf s) (f i false) := by
        by_contra h; by_cases h' : G.Adj (sf s) (f i true) <;> simp [h, h'] at hd
      have y2 : G.Adj (sf s) (f i true) := by by_contra h; simp [y1, h] at hd
      simp [y1, y2]
  let iso : T.toGraph ≃g G :=
    { toEquiv := Equiv.ofBijective φ
        ((Fintype.bijective_iff_injective_and_card φ).2 ⟨hφ_inj, hcard_eq⟩)
      map_rel_iff' := by
        rintro (⟨i, β₁⟩ | s₁) (⟨j, β₂⟩ | s₂)
        · change G.Adj (f i β₁) (f j β₂) ↔ _; rw [T.toGraph_adj_iff ha2 hab]
          dsimp only [LRTemplate.adjBool, T]
          by_cases h0 : i.1 = j.1
          · rw [show i = j from Fin.ext h0]; simp only [↓reduceIte]
            cases β₁ <;> cases β₂ <;> simp [G.adj_comm]
          · by_cases h1 : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
            · simp only [h0, h1, ↓reduceIte, beq_iff_eq]
              rcases h1 with h1a | h1b
              · rw [show j = ⟨i.1 + 1, h1a ▸ j.2⟩ from Fin.ext h1a.symm]
                exact hf_match i.1 (h1a ▸ j.2) β₁ β₂
              · rw [show i = ⟨j.1 + 1, h1b ▸ i.2⟩ from Fin.ext h1b.symm, G.adj_comm, eq_comm]
                exact hf_match j.1 (h1b ▸ i.2) β₂ β₁
            · simp only [h0, h1, ↓reduceIte]
              by_cases h2 : i.1 = 0 ∧ j.1 = a.1
              · simp only [h2, and_self, ↓reduceIte]
                obtain ⟨ha_u, ha_v⟩ := hadja' (f j β₂) (Fin.ext h2.2 ▸ hmem_f a β₂)
                rw [show i = ⟨0, by omega⟩ from Fin.ext h2.1]; cases β₁ <;> simp [hf_0f, hf_0t,
                  ha_u, ha_v]
              · simp only [h2, ↓reduceIte]; by_cases h3 : j.1 = 0 ∧ i.1 = a.1
                · simp only [h3, and_self, ↓reduceIte]
                  obtain ⟨ha_u, ha_v⟩ := hadja' (f i β₁) (Fin.ext h3.2 ▸ hmem_f a β₁)
                  rw [show j = ⟨0, by omega⟩ from Fin.ext h3.1]
                  cases β₂ <;> simp [hf_0f, hf_0t, G.adj_comm, ha_u, ha_v]
                · simp only [h3, ↓reduceIte]; by_cases h4 : i.1 = 0 ∧ j.1 = b.1
                  · simp only [h4, and_self, ↓reduceIte]
                    obtain ⟨hb_v, hb_u⟩ := hadjb' (f j β₂) (Fin.ext h4.2 ▸ hmem_f b β₂)
                    rw [show i = ⟨0, by omega⟩ from Fin.ext h4.1]
                    cases β₁ <;> simp [hf_0f, hf_0t, hb_u, hb_v]
                  · simp only [h4, ↓reduceIte]; by_cases h5 : j.1 = 0 ∧ i.1 = b.1
                    · simp only [h5, and_self, ↓reduceIte]
                      obtain ⟨hb_v, hb_u⟩ := hadjb' (f i β₁) (Fin.ext h5.2 ▸ hmem_f b β₁)
                      rw [show j = ⟨0, by omega⟩ from Fin.ext h5.1]
                      cases β₂ <;> simp [hf_0f, hf_0t, G.adj_comm, hb_u, hb_v]
                    · have hc : ¬ ((i.1 ≤ j.1 + 1 ∧ j.1 ≤ i.1 + 1) ∨
                        (i.1 = 0 ∧ (j.1 = a.1 ∨ j.1 = b.1)) ∨
                        (j.1 = 0 ∧ (i.1 = a.1 ∨ i.1 = b.1))) := by omega
                      simp only [h5, k22, hc, ↓reduceIte, decide_eq_true_eq]
                      rcases (by omega : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) with hlt | hgt
                      · exact hk22_adj i j β₁ β₂ hlt fun h' ↦ h'.2.elim
                          (fun h ↦ h2 ⟨h'.1, congrArg Fin.val h⟩)
                          (fun h ↦ h4 ⟨h'.1, congrArg Fin.val h⟩)
                      · rw [G.adj_comm, G.adj_comm (f i false)]
                        exact hk22_adj j i β₂ β₁ hgt fun h' ↦ h'.2.elim
                          (fun h ↦ h3 ⟨h'.1, congrArg Fin.val h⟩)
                          (fun h ↦ h5 ⟨h'.1, congrArg Fin.val h⟩)
        · change G.Adj (f i β₁) (sf s₂) ↔ _; rw [T.toGraph_adj_iff ha2 hab, G.adj_comm]
          simp [LRTemplate.adjBool, T, hsp_adj]
        · change G.Adj (sf s₁) (f j β₂) ↔ _; rw [T.toGraph_adj_iff ha2 hab]
          simp [LRTemplate.adjBool, T, hsp_adj]
        · change G.Adj (sf s₁) (sf s₂) ↔ _; rw [T.toGraph_adj_iff ha2 hab]
          simp [LRTemplate.adjBool, T] }
  refine ⟨T, iso, rfl, ha2, hab, b.2, hbdist, hnp4, hp3, rfl,
    by have := hpart.2.2.2.2; dsimp [T, nP, nS]; omega, hsp_ab,
    fun i ↦ by simp only [LRTemplate.pairSet, map_insert, map_singleton]; exact (hf_pair i).2.symm,
    fun s ↦ by simp only [LRTemplate.singSet, map_singleton]; exact hsf_mem s, fun S hS ↦
      let ⟨s, hs⟩ := hsf_surj S hS
      ⟨s, by simp only [LRTemplate.singSet, map_singleton]; exact hs⟩⟩

end ReverseEngineering

end Papers.arxiv_2510_20802
