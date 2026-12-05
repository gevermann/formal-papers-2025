module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.RootedDefs
public import PaperLib.Combinatorics.PhylogeneticTree.Enumeration

/-!
# Equivalence Between Rooted Binary Phylogenetic Trees and Canonical Tree Shapes

Constructs `rootedTreeEquivPhylogeneticTree : RootedTree m ≃ PhylogeneticTree (m - 1)` (`m ≥ 1`)
and proves `card_rootedTree : Fintype.card (RootedTree m) = (2 * m - 3)‼`, with `reticCount = 0`
structural lemmas. Main declarations: `ShapePos`, `shapeRawNetwork`, `toRawRootedTree`,
`toRootedTree`, `RawRootedNetwork.inDegree_le_one_of_reticCount_zero`, `inDegree_eq_one_of_ne_root`,
`rootedTree_reticCount_zero_le_one_inDegree`, `existsUnique_parent_of_ne_root`,
`reachable_from_root_of_reticCount_zero`, `outDegree_eq_two_of_reticCount_zero`,
`exists_twoChildren_of_reticCount_zero`, `not_reachable_both_children`, `ofRawRootedTree`,
`ofRootedTree`, `rootedTreeEquivPhylogeneticTree`, `card_rootedTree`.

Source: `main.tex` (`arXiv:2508.21749`), Section 2 (`359-429`)
and Section 3 (`520-540`). Errata: None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2508_21749

/-! ### 1. Positions in a Binary Tree Shape and Forward Embedding -/

section Forward

/-- Vertices (tree positions) of a binary tree shape `t : BinaryTreeShape ℕ`. -/
inductive ShapePos : BinaryTreeShape ℕ → Type where
  | root (t : BinaryTreeShape ℕ) : ShapePos t
  | left {l r : BinaryTreeShape ℕ} (p : ShapePos l) : ShapePos (.branch l r)
  | right {l r : BinaryTreeShape ℕ} (q : ShapePos r) : ShapePos (.branch l r)

/-- Decidable equality on tree positions `ShapePos t`. -/
instance instDecidableEqShapePos : (t : BinaryTreeShape ℕ) → DecidableEq (ShapePos t)
  | _, .root _, .root _ => isTrue rfl
  | .branch l _, .left p, .left q => match instDecidableEqShapePos l p q with
    | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse fun e ↦ by cases e; exact h rfl
  | .branch _ r, .right p, .right q => match instDecidableEqShapePos r p q with
    | isTrue h => isTrue (h ▸ rfl) | isFalse h => isFalse fun e ↦ by cases e; exact h rfl
  | _, .root _, .left _ | _, .root _, .right _ | _, .left _, .root _
  | _, .right _, .root _ | _, .left _, .right _ | _, .right _, .left _ => isFalse (by rintro ⟨⟩)

/-- Canonical `Fintype` instance on `ShapePos t`. -/
instance instFintypeShapePos : (t : BinaryTreeShape ℕ) → Fintype (ShapePos t)
  | .leaf a => Fintype.ofEquiv Unit
    ⟨fun _ ↦ .root (.leaf a), fun _ ↦ (), fun _ ↦ rfl, fun p ↦ by cases p; rfl⟩
  | .branch l r =>
    let _ := instFintypeShapePos l; let _ := instFintypeShapePos r
    Fintype.ofEquiv (Unit ⊕ ShapePos l ⊕ ShapePos r)
      ⟨fun | .inl () => .root _ | .inr (.inl p) => .left p | .inr (.inr q) => .right q,
       fun | .root _ => .inl () | .left p => .inr (.inl p) | .right q => .inr (.inr q),
       fun x ↦ by rcases x with ⟨⟩ | p | q <;> rfl, fun p ↦ by cases p <;> rfl⟩

private inductive shapeAdj : (t : BinaryTreeShape ℕ) → ShapePos t → ShapePos t → Prop
  | root_left {l r} : shapeAdj (.branch l r) (.root _) (.left (.root l))
  | root_right {l r} : shapeAdj (.branch l r) (.root _) (.right (.root r))
  | left {l r p₁ p₂} : shapeAdj l p₁ p₂ → shapeAdj (.branch l r) (.left p₁) (.left p₂)
  | right {l r q₁ q₂} : shapeAdj r q₁ q₂ → shapeAdj (.branch l r) (.right q₁) (.right q₂)

private def shapeDigraph (t : BinaryTreeShape ℕ) : Digraph (ShapePos t) := ⟨shapeAdj t⟩

private def shapeDepth : (t : BinaryTreeShape ℕ) → ShapePos t → ℕ
  | _, .root _ => 0 | .branch l _, .left p => shapeDepth l p + 1
  | .branch _ r, .right q => shapeDepth r q + 1

private lemma shapeDigraph_isAcyclic (t : BinaryTreeShape ℕ) : (shapeDigraph t).IsAcyclic := by
  have hlt : ∀ {p q}, shapeAdj t p q → shapeDepth t p < shapeDepth t q := fun h ↦ by
    induction h with | root_left | root_right => simp [shapeDepth] | _ _ ih => simp [shapeDepth, ih]
  have ht : ∀ {p q}, TransGen (shapeDigraph t).Adj p q → shapeDepth t p < shapeDepth t q :=
    fun h ↦ by induction h with | single h => exact hlt h | tail _ h ih => exact lt_trans ih (hlt h)
  exact fun p hpp ↦ Nat.lt_irrefl _ (ht hpp)

private lemma not_shapeAdj_root {t : BinaryTreeShape ℕ} {u : ShapePos t} :
    ¬ shapeAdj t u (.root t) := fun h ↦ by cases h

private lemma shapePos_left_inj {l r : BinaryTreeShape ℕ} :
    Injective (@ShapePos.left l r) := fun _ _ h ↦ by cases h; rfl

private lemma shapePos_right_inj {l r : BinaryTreeShape ℕ} :
    Injective (@ShapePos.right l r) := fun _ _ h ↦ by cases h; rfl

private lemma shapeAdj_parent : ∀ {t : BinaryTreeShape ℕ} {p : ShapePos t},
    p ≠ .root t → ∃ u, shapeAdj t u p ∧ ∀ u', shapeAdj t u' p → u' = u
  | .leaf _, .root _, h | .branch _ _, .root _, h => absurd rfl h
  | .branch l _, .left p, _ =>
    if hp : p = .root l then hp ▸ ⟨.root _, .root_left, fun _ h ↦ by
      cases h with | root_left => rfl | left h => exact absurd h not_shapeAdj_root⟩
    else let ⟨u, h1, h2⟩ := shapeAdj_parent hp; ⟨.left u, .left h1, fun _ h ↦ by
      cases h with
      | root_left => exact absurd rfl hp | left h => exact congrArg ShapePos.left (h2 _ h)⟩
  | .branch _ r, .right q, _ =>
    if hq : q = .root r then hq ▸ ⟨.root _, .root_right, fun _ h ↦ by
      cases h with | root_right => rfl | right h => exact absurd h not_shapeAdj_root⟩
    else let ⟨u, h1, h2⟩ := shapeAdj_parent hq; ⟨.right u, .right h1, fun _ h ↦ by
      cases h with
      | root_right => exact absurd rfl hq | right h => exact congrArg ShapePos.right (h2 _ h)⟩

private lemma shapeDigraph_inDegree_eq (t : BinaryTreeShape ℕ) (p : ShapePos t) :
    (shapeDigraph t).inDegree p = if p = .root t then 0 else 1 := by
  split_ifs with hp
  · subst hp; rw [Digraph.inDegree_eq_zero_iff]; exact fun _ ↦ not_shapeAdj_root
  · obtain ⟨u, hu, huniq⟩ := shapeAdj_parent hp
    rw [Digraph.inDegree_eq_ncard, show (shapeDigraph t).inNeighborSet p = {u}
      from Set.ext fun _ ↦ ⟨huniq _, (· ▸ hu)⟩, Set.ncard_singleton]

private lemma shapeDigraph_isSource_iff {t : BinaryTreeShape ℕ} {p : ShapePos t} :
    (shapeDigraph t).IsSource p ↔ p = .root t := by
  rw [Digraph.isSource_iff_inDegree_eq_zero, shapeDigraph_inDegree_eq]
  split_ifs with h <;> simp [h]

private def subtreeAt : (t : BinaryTreeShape ℕ) → ShapePos t → BinaryTreeShape ℕ
  | .leaf a, _ => .leaf a | .branch l r, .root _ => .branch l r
  | .branch l _, .left p => subtreeAt l p | .branch _ r, .right q => subtreeAt r q

private lemma subtreeAt_root : ∀ t, subtreeAt t (.root t) = t | .leaf _ | .branch _ _ => rfl

private def isLeafPos (t : BinaryTreeShape ℕ) (p : ShapePos t) : Bool :=
  match subtreeAt t p with | .leaf _ => true | .branch _ _ => false

private def shapeLeafLab (t : BinaryTreeShape ℕ) (p : ShapePos t) : ℕ :=
  match subtreeAt t p with | .leaf a => a | .branch _ _ => 0

private lemma shapeDigraph_outDegree_eq : ∀ (t : BinaryTreeShape ℕ) (p : ShapePos t),
    (shapeDigraph t).outDegree p = if isLeafPos t p then 0 else 2
  | .leaf _, p => by
    cases p; rw [ite_eq_left (rfl : isLeafPos (.leaf _) _ = true), Digraph.outDegree_eq_zero_iff]
    exact fun _ h ↦ by cases h
  | .branch l r, .root _ => by
    rw [ite_eq_right (by simp [isLeafPos, subtreeAt]), Digraph.outDegree_eq_ncard,
      show (shapeDigraph (.branch l r)).outNeighborSet (.root _) = {.left (.root l),
        .right (.root r)} from Set.ext fun _ ↦ ⟨fun h ↦ by cases h <;> simp,
        fun h ↦ by rcases h with rfl | rfl; exacts [.root_left, .root_right]⟩,
      Set.ncard_pair (fun h ↦ by cases h)]
  | .branch l r, .left p' => by
    rw [Digraph.outDegree_eq_ncard, show (shapeDigraph (.branch l r)).outNeighborSet (.left p') =
        ShapePos.left '' (shapeDigraph l).outNeighborSet p' from Set.ext fun _ ↦
      ⟨fun | .left h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ ↦ e ▸ .left h⟩,
      Set.ncard_image_of_injective _ shapePos_left_inj, ← Digraph.outDegree_eq_ncard,
      shapeDigraph_outDegree_eq l p']; rfl
  | .branch l r, .right q' => by
    rw [Digraph.outDegree_eq_ncard, show (shapeDigraph (.branch l r)).outNeighborSet (.right q') =
        ShapePos.right '' (shapeDigraph r).outNeighborSet q' from Set.ext fun _ ↦
      ⟨fun | .right h => ⟨_, h, rfl⟩, fun ⟨_, h, e⟩ ↦ e ▸ .right h⟩,
      Set.ncard_image_of_injective _ shapePos_right_inj, ← Digraph.outDegree_eq_ncard,
      shapeDigraph_outDegree_eq r q']; rfl

private lemma shapeLeafLab_mem : ∀ {t : BinaryTreeShape ℕ} {p : ShapePos t},
    isLeafPos t p = true → shapeLeafLab t p ∈ t.leafLabels
  | .leaf _, .root _, _ => by simp [shapeLeafLab, subtreeAt]
  | .branch _ _, .left _, hp => List.mem_append.mpr (.inl (shapeLeafLab_mem hp))
  | .branch _ _, .right _, hp => List.mem_append.mpr (.inr (shapeLeafLab_mem hp))

private lemma shapeLeafLab_eq_zero {t : BinaryTreeShape ℕ} {p : ShapePos t}
    (hp : isLeafPos t p = false) : shapeLeafLab t p = 0 := by
  dsimp only [isLeafPos, shapeLeafLab] at hp ⊢; cases h : subtreeAt t p <;> simp_all

private lemma exists_shapePos_of_mem : ∀ {t : BinaryTreeShape ℕ} {k : ℕ},
    k ∈ t.leafLabels → ∃ p : ShapePos t, isLeafPos t p = true ∧ shapeLeafLab t p = k
  | .leaf _, _, hk => ⟨.root _, rfl, (List.mem_singleton.mp hk).symm⟩
  | .branch _ _, _, hk => (List.mem_append.mp hk).elim
    (fun h ↦ let ⟨p, hp⟩ := exists_shapePos_of_mem h; ⟨.left p, hp⟩)
    (fun h ↦ let ⟨q, hq⟩ := exists_shapePos_of_mem h; ⟨.right q, hq⟩)

private lemma shapeLeafLab_inj : ∀ {t : BinaryTreeShape ℕ}, t.leafLabels.Nodup →
    ∀ {p₁ p₂ : ShapePos t}, isLeafPos t p₁ = true → isLeafPos t p₂ = true →
      shapeLeafLab t p₁ = shapeLeafLab t p₂ → p₁ = p₂
  | .leaf _, _, .root _, .root _, _, _, _ => rfl
  | .branch _ _, hnd, .left _, .left _, hp₁, hp₂, heq =>
    congrArg ShapePos.left (shapeLeafLab_inj (List.nodup_append.mp hnd).1 hp₁ hp₂ heq)
  | .branch _ _, hnd, .right _, .right _, hp₁, hp₂, heq =>
    congrArg ShapePos.right (shapeLeafLab_inj (List.nodup_append.mp hnd).2.1 hp₁ hp₂ heq)
  | .branch _ _, hnd, .left _, .right _, hp₁, hp₂, heq => absurd heq
    ((List.nodup_append.mp hnd).2.2 _ (shapeLeafLab_mem hp₁) _ (shapeLeafLab_mem hp₂))
  | .branch _ _, hnd, .right _, .left _, hp₁, hp₂, heq => absurd heq.symm
    ((List.nodup_append.mp hnd).2.2 _ (shapeLeafLab_mem hp₂) _ (shapeLeafLab_mem hp₁))

private lemma shapePos_leaf_card (a : ℕ) : Fintype.card (ShapePos (.leaf a)) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨.root (.leaf a), fun p ↦ by cases p; rfl⟩

/-- Realize a duplicate-free binary tree shape `t` with leaf labels `Finset.Icc 1 m` as a
concrete rooted binary phylogenetic network on `ShapePos t`. -/
noncomputable def shapeRawNetwork {m : ℕ} (t : BinaryTreeShape ℕ) (hnd : t.leafLabels.Nodup)
    (hfin : t.leafLabels.toFinset = Finset.Icc 1 m) : RawRootedNetwork m (ShapePos t) where
  adj := shapeDigraph t; leafLab := shapeLeafLab t; acyclic := shapeDigraph_isAcyclic t
  existsUnique_source :=
    ⟨.root t, shapeDigraph_isSource_iff.mpr rfl, fun _ ↦ shapeDigraph_isSource_iff.mp⟩
  source_outDegree ρ hρ hcard := by
    obtain rfl := shapeDigraph_isSource_iff.mp hρ; cases t with
    | leaf a => rw [shapePos_leaf_card a] at hcard; omega
    | branch _ _ => rw [shapeDigraph_outDegree_eq]; rfl
  leaf_iff_outDegree_zero p := by
    rw [shapeDigraph_outDegree_eq]; cases hp : isLeafPos t p
    · simp [shapeLeafLab_eq_zero hp]
    · have := (Finset.mem_Icc.mp (hfin ▸ List.mem_toFinset.mpr (shapeLeafLab_mem hp))).1
      simp; omega
  leaf_inDegree p ho hcard := by
    rw [shapeDigraph_outDegree_eq] at ho
    have hp : isLeafPos t p = true := by cases h : isLeafPos t p <;> simp_all
    have hne : p ≠ .root t := fun he ↦ by subst he; cases t with
      | leaf a => rw [shapePos_leaf_card a] at hcard; omega
      | branch _ _ => simp [isLeafPos, subtreeAt] at hp
    rw [shapeDigraph_inDegree_eq, ite_eq_right hne]
  leafLab_le p := by
    cases hp : isLeafPos t p
    · rw [shapeLeafLab_eq_zero hp]; exact Nat.zero_le m
    · exact (Finset.mem_Icc.mp (hfin ▸ List.mem_toFinset.mpr (shapeLeafLab_mem hp))).2
  existsUnique_leafLab k hk1 hkm := by
    obtain ⟨p, hp, hpk⟩ := exists_shapePos_of_mem
      (List.mem_toFinset.mp (hfin.symm ▸ Finset.mem_Icc.mpr ⟨hk1, hkm⟩))
    refine ⟨p, hpk, fun q (hqk : shapeLeafLab t q = k) ↦ ?_⟩; cases hq : isLeafPos t q
    · rw [shapeLeafLab_eq_zero hq] at hqk; omega
    · exact shapeLeafLab_inj hnd hq hp (hqk.trans hpk.symm)
  internal_deg p hns ho := Or.inl
    ⟨by rw [shapeDigraph_inDegree_eq, ite_eq_right (mt shapeDigraph_isSource_iff.mpr hns)],
     by rw [shapeDigraph_outDegree_eq] at ho ⊢; cases hp : isLeafPos t p <;> simp_all⟩
  binary_in p := by rw [shapeDigraph_inDegree_eq]; split_ifs <;> omega
  binary_out p := by rw [shapeDigraph_outDegree_eq]; split_ifs <;> omega

@[simp] theorem shapeRawNetwork_root {m : ℕ} (t : BinaryTreeShape ℕ) (hnd : t.leafLabels.Nodup)
    (hfin : t.leafLabels.toFinset = Finset.Icc 1 m) :
    (shapeRawNetwork t hnd hfin).root = .root t :=
  shapeDigraph_isSource_iff.mp (shapeRawNetwork t hnd hfin).root_isSource

/-- Every tree-position network `shapeRawNetwork` has `0` reticulations. -/
@[simp] theorem shapeRawNetwork_reticCount {m : ℕ} (t : BinaryTreeShape ℕ)
    (hnd : t.leafLabels.Nodup) (hfin : t.leafLabels.toFinset = Finset.Icc 1 m) :
    (shapeRawNetwork t hnd hfin).reticCount = 0 := by
  classical
  rw [RawRootedNetwork.reticCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ (hp : (shapeDigraph t).inDegree p = 2); rw [shapeDigraph_inDegree_eq] at hp
  split_ifs at hp; omega

/-- Realize a `PhylogeneticTree (m - 1)` (`m ≥ 1`) as a concrete `RawRootedNetwork m`. -/
noncomputable def toRawRootedTree {m : ℕ} (hm : 1 ≤ m) (T : PhylogeneticTree (m - 1)) :
    RawRootedNetwork m (ShapePos T.val) :=
  shapeRawNetwork T.val T.nodup_leafLabels (by rw [T.toFinset_leafLabels, Nat.sub_add_cancel hm])

/-- Forward map from canonical phylogenetic trees `PhylogeneticTree (m - 1)` (`m ≥ 1`) to
isomorphism classes `RootedTree m`. -/
noncomputable def toRootedTree {m : ℕ} (hm : 1 ≤ m) (T : PhylogeneticTree (m - 1)) : RootedTree m :=
  RootedNetwork.mk (toRawRootedTree hm T) (shapeRawNetwork_reticCount _ _ _)

end Forward

/-! ### 2. Structural Lemmas for Networks with `reticCount = 0` -/

section ReticZero

variable {m : ℕ} {V : Type*} [Fintype V]

private lemma dag_ind {D : Digraph V} (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v) (P : V → Prop)
    (hstep : ∀ v, (∀ w, D.Adj v w → P w) → P v) (v : V) : P v :=
  (Nat.strong_induction_on (motive := fun k ↦ ∀ w, Fintype.card V - (σ w).1 = k → P w) _ fun _ ih
    w _ ↦ hstep w fun u hwu ↦ ih _ (by have := hσ hwu; have := (σ u).isLt; omega) u rfl) v rfl

/-- Every vertex in a `reticCount = 0` rooted network has in-degree at most `1`. -/
theorem RawRootedNetwork.inDegree_le_one_of_reticCount_zero {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) (v : V) : T.adj.inDegree v ≤ 1 := by
  classical
  have : T.adj.inDegree v ≠ 2 := fun h ↦ Finset.notMem_empty v
    ((Finset.card_eq_zero.mp (T.reticCount_def.symm.trans hr)) ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
  have := T.binary_in v; omega

/-- Every non-root vertex in a `reticCount = 0` rooted network has in-degree `1`. -/
theorem RawRootedNetwork.inDegree_eq_one_of_ne_root {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) {v : V} (hv : v ≠ T.root) : T.adj.inDegree v = 1 := by
  have : T.adj.inDegree v ≠ 0 :=
    fun h0 ↦ hv ((T.isSource_iff_eq_root).mp ((T.isSource_iff_inDegree_zero).mpr h0))
  have := T.inDegree_le_one_of_reticCount_zero hr v; omega

/-- Every vertex in a `reticCount = 0` network has in-degree at most `1`. -/
theorem rootedTree_reticCount_zero_le_one_inDegree {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) (v : V) : T.adj.inDegree v ≤ 1 :=
  T.inDegree_le_one_of_reticCount_zero hr v

/-- Every non-root vertex in a `reticCount = 0` rooted network has a unique parent. -/
theorem RawRootedNetwork.existsUnique_parent_of_ne_root {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) {v : V} (hv : v ≠ T.root) : ∃! u : V, T.adj.Adj u v := by
  obtain ⟨u, hu⟩ := Set.ncard_eq_one.mp
    ((Digraph.inDegree_eq_ncard _ _).symm.trans (T.inDegree_eq_one_of_ne_root hr hv))
  exact ⟨u, show u ∈ T.adj.inNeighborSet v from hu ▸ Set.mem_singleton u,
    fun u' hu' ↦ Set.mem_singleton_iff.mp (hu ▸ (hu' : u' ∈ T.adj.inNeighborSet v))⟩

/-- Every vertex in a `reticCount = 0` rooted network is reachable from `T.root`. -/
theorem RawRootedNetwork.reachable_from_root_of_reticCount_zero {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) (v : V) : ReflTransGen T.adj.Adj T.root v := by
  classical
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp T.acyclic
  exact (Nat.strong_induction_on (motive := fun k ↦ ∀ w, (σ w).1 = k →
      ReflTransGen T.adj.Adj T.root w) (σ v).1 fun _ ih w hw ↦
    if hrw : w = T.root then hrw ▸ .refl else
      let ⟨u, hu, _⟩ := T.existsUnique_parent_of_ne_root hr hrw
      (ih (σ u).1 (by have := hσ hu; omega) u rfl).tail hu) v rfl

/-- Every non-leaf vertex in a `reticCount = 0` rooted network has out-degree `2`. -/
theorem RawRootedNetwork.outDegree_eq_two_of_reticCount_zero {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) {v : V} (ho : T.adj.outDegree v ≠ 0) : T.adj.outDegree v = 2 := by
  by_cases hroot : v = T.root
  · subst hroot; obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (Nat.pos_of_ne_zero ho)
    exact T.source_outDegree T.root T.root_isSource
      (Fintype.one_lt_card_iff.mpr ⟨T.root, w, T.acyclic.isLoopless.ne_of_adj hw⟩)
  · exact (T.degree_dichotomy_internal (fun hs ↦ hroot ((T.isSource_iff_eq_root).mp hs)) ho).elim
      And.right (fun _ ↦ by have := T.inDegree_le_one_of_reticCount_zero hr v; omega)

/-- Every non-leaf vertex in a `reticCount = 0` network has two distinct children. -/
theorem RawRootedNetwork.exists_twoChildren_of_reticCount_zero {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) {v : V} (ho : T.adj.outDegree v ≠ 0) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ ∀ w : V, T.adj.Adj v w ↔ w = c₁ ∨ w = c₂ := by
  classical
  have ho2 := T.outDegree_eq_two_of_reticCount_zero hr ho
  rw [Digraph.outDegree_eq_card_filter] at ho2
  obtain ⟨c₁, c₂, hne, hset⟩ := Finset.card_eq_two.mp ho2
  exact ⟨c₁, c₂, hne, fun w ↦ by simpa using Finset.ext_iff.mp hset w⟩

private lemma reflTransGen_comparable {T : RawRootedNetwork m V}
    (hle : ∀ z : V, T.adj.inDegree z ≤ 1) {a b w : V}
    (ha : ReflTransGen T.adj.Adj a w) (hb : ReflTransGen T.adj.Adj b w) :
    ReflTransGen T.adj.Adj a b ∨ ReflTransGen T.adj.Adj b a := by
  induction hb generalizing a with
  | refl => exact .inl ha
  | @tail u z hb' huz ih => cases ha with
    | refl => exact .inr (hb'.tail huz)
    | @tail x _ hax hxz =>
      have hux : u = x := by_contra fun hne ↦ by
        have h2 : 2 ≤ (T.adj.inNeighborSet z).ncard := (Set.ncard_pair hne).symm.trans_le <|
          Set.ncard_le_ncard (fun _ hy ↦ hy.elim (· ▸ huz) (· ▸ hxz)) (Set.toFinite _)
        rw [← Digraph.inDegree_eq_ncard] at h2; have := hle z; omega
      subst hux; exact ih hax

private lemma not_reachable_between_children {T : RawRootedNetwork m V} (hr : T.reticCount = 0)
    {v c₁ c₂ : V} (hc₁ : T.adj.Adj v c₁) (hc₂ : T.adj.Adj v c₂) (hne : c₁ ≠ c₂)
    (h12 : ReflTransGen T.adj.Adj c₁ c₂) : False := by
  obtain ⟨u, hc₁u, huc₂⟩ :=
    TransGen.tail'_iff.mp ((reflTransGen_iff_eq_or_transGen.mp h12).resolve_left hne.symm)
  obtain ⟨_, _, hpu⟩ := T.existsUnique_parent_of_ne_root hr
    (by rintro rfl; exact T.root_isSource v hc₂ : c₂ ≠ T.root)
  exact T.acyclic v (TransGen.head' hc₁ (((hpu u huc₂).trans (hpu v hc₂).symm) ▸ hc₁u))

/-- Distinct children of a `reticCount = 0` vertex have disjoint reachable subtrees. -/
theorem RawRootedNetwork.not_reachable_both_children {T : RawRootedNetwork m V}
    (hr : T.reticCount = 0) {v c₁ c₂ w : V} (hc₁ : T.adj.Adj v c₁) (hc₂ : T.adj.Adj v c₂)
    (hne : c₁ ≠ c₂) (hr₁ : ReflTransGen T.adj.Adj c₁ w) (hr₂ : ReflTransGen T.adj.Adj c₂ w) :
    False :=
  (reflTransGen_comparable (T.inDegree_le_one_of_reticCount_zero hr) hr₁ hr₂).elim
    (not_reachable_between_children hr hc₁ hc₂ hne)
    (not_reachable_between_children hr hc₂ hc₁ hne.symm)

end ReticZero

/-! ### 3. Extraction of Canonical Binary Tree Shapes (`ofRootedTree`) -/

section Backward

section ShapeAtHelpers

variable {m : ℕ} {V : Type*} [Fintype V] (T : RawRootedNetwork m V) (hr : T.reticCount = 0)

private noncomputable def twoChildren (v : V) (ho : T.adj.outDegree v ≠ 0) : V × V :=
  let h := T.exists_twoChildren_of_reticCount_zero hr ho
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private lemma twoChildren_spec {v : V} (ho : T.adj.outDegree v ≠ 0) :
    (twoChildren T hr v ho).1 ≠ (twoChildren T hr v ho).2 ∧ ∀ w : V,
      T.adj.Adj v w ↔ w = (twoChildren T hr v ho).1 ∨ w = (twoChildren T hr v ho).2 :=
  Classical.choose_spec (Classical.choose_spec (T.exists_twoChildren_of_reticCount_zero hr ho))

private noncomputable def shapeAt (σ : V ≃ Fin (Fintype.card V))
    (hσ : ∀ ⦃u v : V⦄, T.adj.Adj u v → σ u < σ v) (v : V) : BinaryTreeShape ℕ :=
  if hv : T.adj.outDegree v = 0 then .leaf (T.leafLab v)
  else let c := twoChildren T hr v hv
    BinaryTreeShape.symmBranch (shapeAt σ hσ c.1) (shapeAt σ hσ c.2)
termination_by Fintype.card V - (σ v).1
decreasing_by
  · exact Nat.sub_lt_sub_left (σ v).isLt (hσ ((twoChildren_spec T hr hv).2 _ |>.mpr (.inl rfl)))
  · exact Nat.sub_lt_sub_left (σ v).isLt (hσ ((twoChildren_spec T hr hv).2 _ |>.mpr (.inr rfl)))

variable (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, T.adj.Adj u v → σ u < σ v)

private lemma shapeAt_zero {v : V} (hv : T.adj.outDegree v = 0) :
    shapeAt T hr σ hσ v = .leaf (T.leafLab v) := by rw [shapeAt, dite_eq_left hv]

private lemma shapeAt_nz {v : V} (hv : T.adj.outDegree v ≠ 0) :
    shapeAt T hr σ hσ v = BinaryTreeShape.symmBranch (shapeAt T hr σ hσ (twoChildren T hr v hv).1)
      (shapeAt T hr σ hσ (twoChildren T hr v hv).2) := by rw [shapeAt, dite_eq_right hv]

private lemma mem_leafLabels_shapeAt_iff : ∀ v : V, ∀ x : ℕ, x ∈ (shapeAt T hr σ hσ v).leafLabels ↔
    ∃ w : V, ReflTransGen T.adj.Adj v w ∧ T.adj.outDegree w = 0 ∧ T.leafLab w = x := by
  refine dag_ind σ hσ _ fun v ih x ↦ ?_
  by_cases hv : T.adj.outDegree v = 0
  · rw [shapeAt_zero T hr σ hσ hv, BinaryTreeShape.leafLabels_leaf, List.mem_singleton]
    exact ⟨fun hx ↦ ⟨v, .refl, hv, hx.symm⟩, fun ⟨_, hvw, _, hwx⟩ ↦
      ((Digraph.isSink_iff_outDegree_eq_zero.mpr hv).eq_of_reflTransGen hvw ▸ hwx).symm⟩
  · rw [shapeAt_nz T hr σ hσ hv]
    let c := twoChildren T hr v hv; have hsp := twoChildren_spec T hr hv
    have hc₁ := (hsp.2 _).mpr (.inl rfl); have hc₂ := (hsp.2 _).mpr (.inr rfl)
    rw [(BinaryTreeShape.leafLabels_symmBranch_perm _ _).mem_iff, List.mem_append,
      ih c.1 hc₁ x, ih c.2 hc₂ x]
    exact ⟨fun h ↦ h.elim (fun ⟨w, hw, ho, hl⟩ ↦ ⟨w, hw.head hc₁, ho, hl⟩)
        (fun ⟨w, hw, ho, hl⟩ ↦ ⟨w, hw.head hc₂, ho, hl⟩), fun ⟨w, hvw, hwo, hwx⟩ ↦
      (ReflTransGen.cases_head hvw).elim (fun h ↦ absurd hwo (h ▸ hv))
        fun ⟨u, hvu, huw⟩ ↦ ((hsp.2 u).mp hvu).elim
          (fun h ↦ .inl ⟨w, h ▸ huw, hwo, hwx⟩) (fun h ↦ .inr ⟨w, h ▸ huw, hwo, hwx⟩)⟩

private lemma disjoint_leafLabels_shapeAt {v a b : V} (ha : T.adj.Adj v a) (hb : T.adj.Adj v b)
    (hne : a ≠ b) :
    List.Disjoint (shapeAt T hr σ hσ a).leafLabels (shapeAt T hr σ hσ b).leafLabels := by
  intro x hxa hxb; rw [mem_leafLabels_shapeAt_iff] at hxa hxb
  obtain ⟨w₁, hw₁, hw₁o, hw₁x⟩ := hxa; obtain ⟨w₂, hw₂, _, hw₂x⟩ := hxb
  exact T.not_reachable_both_children hr ha hb hne hw₁ <|
    T.leaf_eq_of_leafLab_eq ((T.leaf_iff_outDegree_zero w₁).mpr hw₁o) (hw₁x.trans hw₂x.symm) ▸ hw₂

private lemma minLabel_shapeAt_ne {v a b : V} (ha : T.adj.Adj v a) (hb : T.adj.Adj v b)
    (hne : a ≠ b) : (shapeAt T hr σ hσ a).minLabel ≠ (shapeAt T hr σ hσ b).minLabel :=
  fun heq ↦ disjoint_leafLabels_shapeAt T hr σ hσ ha hb hne
    (heq ▸ BinaryTreeShape.minLabel_mem_leafLabels _) (BinaryTreeShape.minLabel_mem_leafLabels _)

private lemma shapeAt_branch_eq {v a b : V} (hv : T.adj.outDegree v ≠ 0) (ha : T.adj.Adj v a)
    (hb : T.adj.Adj v b) (hne : a ≠ b) : shapeAt T hr σ hσ v =
      BinaryTreeShape.symmBranch (shapeAt T hr σ hσ a) (shapeAt T hr σ hσ b) := by
  rw [shapeAt_nz T hr σ hσ hv]; have hsp := twoChildren_spec T hr hv
  rcases (hsp.2 a).mp ha with rfl | rfl <;> rcases (hsp.2 b).mp hb with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact BinaryTreeShape.symmBranch_comm _ _ (minLabel_shapeAt_ne T hr σ hσ
      ((hsp.2 _).mpr (.inl rfl)) ((hsp.2 _).mpr (.inr rfl)) hsp.1)
  · exact absurd rfl hne

private lemma nodup_and_isCanonical_shapeAt :
    ∀ v : V, (shapeAt T hr σ hσ v).leafLabels.Nodup ∧ (shapeAt T hr σ hσ v).IsCanonical := by
  refine dag_ind σ hσ _ fun v ih ↦ ?_
  by_cases hv : T.adj.outDegree v = 0
  · rw [shapeAt_zero T hr σ hσ hv]; exact ⟨List.nodup_singleton _, trivial⟩
  · rw [shapeAt_nz T hr σ hσ hv]
    let c := twoChildren T hr v hv; have hsp := twoChildren_spec T hr hv
    have hc₁ := (hsp.2 _).mpr (.inl rfl); have hc₂ := (hsp.2 _).mpr (.inr rfl)
    obtain ⟨hd₁, hcan₁⟩ := ih c.1 hc₁; obtain ⟨hd₂, hcan₂⟩ := ih c.2 hc₂
    exact ⟨(BinaryTreeShape.leafLabels_symmBranch_perm _ _).nodup_iff.mpr <| List.nodup_append.mpr
        ⟨hd₁, hd₂, fun _ hx _ hy hxy ↦ disjoint_leafLabels_shapeAt T hr σ hσ hc₁ hc₂ hsp.1 hx
          (hxy ▸ hy)⟩,
      BinaryTreeShape.isCanonical_symmBranch (minLabel_shapeAt_ne T hr σ hσ hc₁ hc₂ hsp.1)
        hcan₁ hcan₂⟩

private lemma shapeAt_root_perm (hm : 1 ≤ m) :
    (shapeAt T hr σ hσ T.root).leafLabels.Perm (List.range' 1 ((m - 1) + 1)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_and_isCanonical_shapeAt T hr σ hσ T.root).1
    List.nodup_range').mpr fun x ↦ ?_
  rw [mem_leafLabels_shapeAt_iff, List.mem_range'_1]
  refine ⟨fun ⟨w, _, hwo, hwx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have := (T.leaf_iff_outDegree_zero w).mpr hwo; have := T.leafLab_le w; omega
  · obtain ⟨w, hw, -⟩ := T.existsUnique_leafLab x hx.1 (by omega)
    exact ⟨w, T.reachable_from_root_of_reticCount_zero hr w,
      (T.leaf_iff_outDegree_zero w).mp (by omega), hw⟩

end ShapeAtHelpers

private lemma shapeAt_iso {m : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : RawRootedNetwork m V} (hr₁ : T₁.reticCount = 0)
    (σ₁ : V ≃ Fin (Fintype.card V)) (hσ₁ : ∀ ⦃u v : V⦄, T₁.adj.Adj u v → σ₁ u < σ₁ v)
    {T₂ : RawRootedNetwork m W} (hr₂ : T₂.reticCount = 0)
    (σ₂ : W ≃ Fin (Fintype.card W)) (hσ₂ : ∀ ⦃u v : W⦄, T₂.adj.Adj u v → σ₂ u < σ₂ v)
    (iso : RawRootedNetwork.Iso T₁ T₂) :
    ∀ v : V, shapeAt T₁ hr₁ σ₁ hσ₁ v = shapeAt T₂ hr₂ σ₂ hσ₂ (iso.toDigraphIso v) := by
  refine dag_ind σ₁ hσ₁ _ fun v ih ↦ ?_
  by_cases hv : T₁.adj.outDegree v = 0
  · rw [shapeAt_zero T₁ hr₁ σ₁ hσ₁ hv,
      shapeAt_zero T₂ hr₂ σ₂ hσ₂ (by rw [iso.toDigraphIso.outDegree_eq, hv]), iso.leafLab_map]
  · let c := twoChildren T₁ hr₁ v hv; have hsp := twoChildren_spec T₁ hr₁ hv
    have hc₁ := (hsp.2 _).mpr (.inl rfl); have hc₂ := (hsp.2 _).mpr (.inr rfl)
    rw [shapeAt_nz T₁ hr₁ σ₁ hσ₁ hv,
      shapeAt_branch_eq T₂ hr₂ σ₂ hσ₂ (by rw [iso.toDigraphIso.outDegree_eq]; exact hv)
        (iso.toDigraphIso.map_rel_iff.mpr hc₁) (iso.toDigraphIso.map_rel_iff.mpr hc₂)
        (iso.toDigraphIso.injective.ne hsp.1), ih c.1 hc₁, ih c.2 hc₂]

/-- Extract the canonical `PhylogeneticTree (m - 1)` from a concrete `reticCount = 0` network. -/
noncomputable def ofRawRootedTree {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    (T : RawRootedNetwork m V) (hr : T.reticCount = 0) : PhylogeneticTree (m - 1) :=
  let h := Digraph.isAcyclic_iff_exists_equiv_fin.mp T.acyclic
  PhylogeneticTree.mk (shapeAt T hr h.choose h.choose_spec T.root)
    ((isPhylogeneticTree_iff (m - 1) _).mpr ⟨(nodup_and_isCanonical_shapeAt T hr h.choose
      h.choose_spec T.root).2, shapeAt_root_perm T hr h.choose h.choose_spec hm⟩)

/-- Isomorphic `reticCount = 0` rooted networks extract the same `PhylogeneticTree (m - 1)`. -/
theorem ofRawRootedTree_eq_of_iso {m : ℕ} (hm : 1 ≤ m) {V W : Type*} [Fintype V] [Fintype W]
    {T₁ : RawRootedNetwork m V} (hr₁ : T₁.reticCount = 0)
    {T₂ : RawRootedNetwork m W} (hr₂ : T₂.reticCount = 0) (iso : RawRootedNetwork.Iso T₁ T₂) :
    ofRawRootedTree hm T₁ hr₁ = ofRawRootedTree hm T₂ hr₂ := by
  apply PhylogeneticTree.ext; dsimp only [ofRawRootedTree, PhylogeneticTree.val_mk]
  have hroot : iso.toDigraphIso T₁.root = T₂.root :=
    T₂.isSource_iff_eq_root.mp (iso.toDigraphIso.isSource_iff.mpr T₁.root_isSource)
  exact hroot ▸ shapeAt_iso hr₁ _ _ hr₂ _ _ iso T₁.root

/-- Extract the canonical `PhylogeneticTree (m - 1)` from a `RootedTree m` isomorphism class. -/
noncomputable def ofRootedTree {m : ℕ} (hm : 1 ≤ m) (T : RootedTree m) : PhylogeneticTree (m - 1) :=
  ofRawRootedTree hm T.rep.1 T.rep.2

@[simp] theorem ofRootedTree_mk {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    (T : RawRootedNetwork m V) (hr : T.reticCount = 0) :
    ofRootedTree hm (RootedNetwork.mk T hr) = ofRawRootedTree hm T hr := by
  obtain ⟨iso⟩ := RootedNetwork.mk_rep_out hr; exact (ofRawRootedTree_eq_of_iso hm hr _ iso).symm

end Backward

/-! ### 4. Equivalence and Exact Enumeration -/

section EquivAndCard

private lemma subtreeAt_leaf {t : BinaryTreeShape ℕ} {p : ShapePos t}
    (hp : isLeafPos t p = true) : subtreeAt t p = .leaf (shapeLeafLab t p) := by
  dsimp only [isLeafPos, shapeLeafLab] at hp ⊢; cases h : subtreeAt t p <;> simp_all

private lemma isCanonical_subtreeAt : ∀ {t : BinaryTreeShape ℕ},
    t.IsCanonical → ∀ p : ShapePos t, (subtreeAt t p).IsCanonical
  | .leaf _, ht, .root _ | .branch _ _, ht, .root _ => ht
  | .branch l r, ht, .left p =>
    isCanonical_subtreeAt ((BinaryTreeShape.isCanonical_branch_iff l r).mp ht).2.1 p
  | .branch l r, ht, .right q =>
    isCanonical_subtreeAt ((BinaryTreeShape.isCanonical_branch_iff l r).mp ht).2.2 q

private lemma exists_childPos : ∀ {t : BinaryTreeShape ℕ} (p : ShapePos t),
    isLeafPos t p = false → ∃ c₁ c₂ : ShapePos t, c₁ ≠ c₂ ∧ shapeAdj t p c₁ ∧ shapeAdj t p c₂ ∧
      subtreeAt t p = .branch (subtreeAt t c₁) (subtreeAt t c₂)
  | .leaf _, .root _, hp => by simp [isLeafPos, subtreeAt] at hp
  | .branch l r, .root _, _ => ⟨.left (.root l), .right (.root r), (fun h ↦ by cases h),
      .root_left, .root_right, by
        change BinaryTreeShape.branch l r = .branch (subtreeAt l (.root l)) (subtreeAt r (.root r))
        rw [subtreeAt_root, subtreeAt_root]⟩
  | .branch _ _, .left p', hp => let ⟨c₁, c₂, hne, h1, h2, hsub⟩ := exists_childPos p' hp
      ⟨.left c₁, .left c₂, fun h ↦ hne (shapePos_left_inj h), .left h1, .left h2, hsub⟩
  | .branch _ _, .right q', hp => let ⟨c₁, c₂, hne, h1, h2, hsub⟩ := exists_childPos q' hp
      ⟨.right c₁, .right c₂, fun h ↦ hne (shapePos_right_inj h), .right h1, .right h2, hsub⟩

private lemma ofRawRootedTree_shapeRawNetwork {m : ℕ} (hm : 1 ≤ m) (t : BinaryTreeShape ℕ)
    (hnd : t.leafLabels.Nodup) (hfin : t.leafLabels.toFinset = Finset.Icc 1 m)
    (hcan : t.IsCanonical) : (ofRawRootedTree hm (shapeRawNetwork t hnd hfin)
      (shapeRawNetwork_reticCount _ _ _)).val = t := by
  dsimp only [ofRawRootedTree, PhylogeneticTree.val_mk]
  let N := shapeRawNetwork t hnd hfin; let h := Digraph.isAcyclic_iff_exists_equiv_fin.mp N.acyclic
  have hmain : ∀ p : ShapePos t, shapeAt N
      (shapeRawNetwork_reticCount t hnd hfin) h.choose h.choose_spec p = subtreeAt t p := by
    refine dag_ind h.choose h.choose_spec _ fun p ih ↦ ?_
    cases hp : isLeafPos t p
    · have ho : (shapeDigraph t).outDegree p ≠ 0 := by
        rw [shapeDigraph_outDegree_eq, ite_eq_right (by simp [hp])]; exact two_ne_zero
      obtain ⟨c₁, c₂, hne, hc₁, hc₂, hsub⟩ := exists_childPos p hp
      rw [shapeAt_branch_eq N _ h.choose h.choose_spec ho hc₁ hc₂ hne, ih c₁ hc₁, ih c₂ hc₂]
      have hsc := (BinaryTreeShape.isCanonical_branch_iff _ _).mp
        (hsub ▸ isCanonical_subtreeAt hcan p)
      rw [BinaryTreeShape.symmBranch_of_le (le_of_lt hsc.1), ← hsub]
    · exact (shapeAt_zero N _ h.choose h.choose_spec
        (by change (shapeDigraph t).outDegree p = 0
            rw [shapeDigraph_outDegree_eq, ite_eq_left hp])).trans (subtreeAt_leaf hp).symm
  change shapeAt N _ h.choose h.choose_spec N.root = t
  rw [shapeRawNetwork_root]; exact (hmain (.root t)).trans (subtreeAt_root t)

/-- Left inverse: extracting from `toRootedTree hm T` recovers `T`. -/
theorem ofRootedTree_toRootedTree {m : ℕ} (hm : 1 ≤ m) (T : PhylogeneticTree (m - 1)) :
    ofRootedTree hm (toRootedTree hm T) = T :=
  (ofRootedTree_mk hm (toRawRootedTree hm T) (shapeRawNetwork_reticCount _ _ _)).trans
    (PhylogeneticTree.ext (ofRawRootedTree_shapeRawNetwork hm T.val _ _ T.isCanonical))

private structure SubtreeIso {m : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork m V) (v : V) (t : BinaryTreeShape ℕ) where
  toFun : ShapePos t → V
  root_eq : toFun (.root t) = v
  inj : Injective toFun
  rng : ∀ w, (∃ p, toFun p = w) ↔ ReflTransGen R.adj.Adj v w
  adj : ∀ p₁ p₂, shapeAdj t p₁ p₂ ↔ R.adj.Adj (toFun p₁) (toFun p₂)
  lab : ∀ p, shapeLeafLab t p = R.leafLab (toFun p)

private noncomputable def subtreeIsoCombine {m : ℕ} {V : Type*} [Fintype V]
    {R : RawRootedNetwork m V} (hr : R.reticCount = 0)
    {v a b : V} (ha : R.adj.Adj v a) (hb : R.adj.Adj v b) (hne : a ≠ b)
    (hadj : ∀ w : V, R.adj.Adj v w ↔ w = a ∨ w = b) (ho : R.adj.outDegree v ≠ 0)
    {t₁ t₂ : BinaryTreeShape ℕ} (e₁ : SubtreeIso R a t₁) (e₂ : SubtreeIso R b t₂) :
    SubtreeIso R v (.branch t₁ t₂) :=
  let f : ShapePos (.branch t₁ t₂) → V
    | .root _ => v | .left p => e₁.toFun p | .right q => e₂.toFun q
  have hr₁ : ∀ p, ReflTransGen R.adj.Adj a (e₁.toFun p) := fun p ↦ (e₁.rng _).mp ⟨p, rfl⟩
  have hr₂ : ∀ q, ReflTransGen R.adj.Adj b (e₂.toFun q) := fun q ↦ (e₂.rng _).mp ⟨q, rfl⟩
  have hnl : ∀ p, e₁.toFun p ≠ v := fun p h ↦ R.acyclic v (TransGen.head' ha (h ▸ hr₁ p))
  have hnr : ∀ q, e₂.toFun q ≠ v := fun q h ↦ R.acyclic v (TransGen.head' hb (h ▸ hr₂ q))
  have hdisj : ∀ p q, e₁.toFun p ≠ e₂.toFun q := fun p q h ↦
    R.not_reachable_both_children hr ha hb hne (hr₁ p) (h ▸ hr₂ q)
  have hnb := fun {w} ↦ R.not_reachable_both_children hr ha hb hne (w := w)
  { toFun := f, root_eq := rfl
    inj := fun p₁ p₂ heq ↦ by cases p₁ <;> cases p₂ <;> first
      | rfl | exact absurd heq (hnl _) | exact absurd heq (hnr _)
      | exact absurd heq.symm (hnl _) | exact absurd heq.symm (hnr _)
      | exact absurd heq (hdisj _ _) | exact absurd heq.symm (hdisj _ _)
      | exact congrArg ShapePos.left (e₁.inj heq) | exact congrArg ShapePos.right (e₂.inj heq)
    rng := fun w ↦ by
      constructor
      · rintro ⟨_ | p' | q', rfl⟩ <;> first
          | exact .refl | exact (hr₁ _).head ha | exact (hr₂ _).head hb
      · intro hvw; rcases ReflTransGen.cases_head hvw with rfl | ⟨u, hvu, huw⟩
        · exact ⟨.root _, rfl⟩
        · exact ((hadj u).mp hvu).elim
            (fun h ↦ let ⟨p', hp'⟩ := (e₁.rng w).mpr (h ▸ huw); ⟨.left p', hp'⟩)
            (fun h ↦ let ⟨q', hq'⟩ := (e₂.rng w).mpr (h ▸ huw); ⟨.right q', hq'⟩)
    adj := fun p₁ p₂ ↦ by
      constructor
      · intro h; cases h with
        | root_left => change R.adj.Adj v (e₁.toFun (.root t₁)); rw [e₁.root_eq]; exact ha
        | root_right => change R.adj.Adj v (e₂.toFun (.root t₂)); rw [e₂.root_eq]; exact hb
        | left h => exact (e₁.adj _ _).mp h | right h => exact (e₂.adj _ _).mp h
      · intro h; rcases p₁ with _ | p₁' | q₁ <;> rcases p₂ with _ | p₂' | q₂
        · exact absurd h (R.acyclic.isLoopless.not_adj_self v)
        · exact ((hadj _).mp h).elim (fun e ↦ e₁.inj (e.trans e₁.root_eq.symm) ▸ .root_left)
            (fun e ↦ absurd (e.trans e₂.root_eq.symm) (hdisj _ _))
        · exact ((hadj _).mp h).elim (fun e ↦ absurd (e.trans e₁.root_eq.symm).symm (hdisj _ _))
            (fun e ↦ e₂.inj (e.trans e₂.root_eq.symm) ▸ .root_right)
        · exact absurd (TransGen.head' ha ((hr₁ p₁').tail h)) (R.acyclic v)
        · exact .left ((e₁.adj _ _).mpr h)
        · exact absurd (hr₂ q₂) (hnb ((hr₁ p₁').tail h))
        · exact absurd (TransGen.head' hb ((hr₂ q₁).tail h)) (R.acyclic v)
        · exact absurd ((hr₂ q₁).tail h) (hnb (hr₁ p₂'))
        · exact .right ((e₂.adj _ _).mpr h)
    lab := fun
      | .root _ => Eq.symm <| by_contra fun h ↦ ho ((R.leaf_iff_outDegree_zero v).mp h)
      | .left p' => e₁.lab p' | .right q' => e₂.lab q' }

private lemma exists_subtree_iso {m : ℕ} {V : Type*} [Fintype V]
    (R : RawRootedNetwork m V) (hr : R.reticCount = 0)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, R.adj.Adj u v → σ u < σ v) :
    ∀ v : V, Nonempty (SubtreeIso R v (shapeAt R hr σ hσ v)) := by
  refine dag_ind σ hσ _ fun v ih ↦ ?_
  by_cases hv : R.adj.outDegree v = 0
  · rw [shapeAt_zero R hr σ hσ hv]
    refine ⟨⟨fun _ ↦ v, rfl, fun p₁ p₂ _ ↦ by cases p₁; cases p₂; rfl,
      fun w ↦ ⟨fun ⟨_, h⟩ ↦ h ▸ .refl, fun h ↦ ⟨.root _,
        ((Digraph.isSink_iff_outDegree_eq_zero.mpr hv).eq_of_reflTransGen h).symm⟩⟩,
      fun p₁ p₂ ↦ by cases p₁; cases p₂; exact ⟨(fun h ↦ by cases h),
        fun h ↦ (R.acyclic.isLoopless.not_adj_self v h).elim⟩, fun p ↦ by cases p; rfl⟩⟩
  · let c := twoChildren R hr v hv; have hsp := twoChildren_spec R hr hv
    have hc₁ := (hsp.2 _).mpr (.inl rfl); have hc₂ := (hsp.2 _).mpr (.inr rfl)
    obtain ⟨e₁⟩ := ih c.1 hc₁; obtain ⟨e₂⟩ := ih c.2 hc₂
    rw [shapeAt_nz R hr σ hσ hv]
    by_cases hle : (shapeAt R hr σ hσ c.1).minLabel ≤ (shapeAt R hr σ hσ c.2).minLabel
    · rw [BinaryTreeShape.symmBranch_of_le hle]
      exact ⟨subtreeIsoCombine hr hc₁ hc₂ hsp.1 hsp.2 hv e₁ e₂⟩
    · rw [BinaryTreeShape.symmBranch_of_gt (lt_of_not_ge hle)]
      exact ⟨subtreeIsoCombine hr hc₂ hc₁ hsp.1.symm (fun w ↦ (hsp.2 w).trans or_comm) hv e₂ e₁⟩

/-- Right inverse: realizing `ofRootedTree hm T` back into `RootedTree m` recovers `T`. -/
theorem toRootedTree_ofRootedTree {m : ℕ} (hm : 1 ≤ m) (T : RootedTree m) :
    toRootedTree hm (ofRootedTree hm T) = T := by
  conv_rhs => rw [← RootedNetwork.mk_rep T]
  let R := T.rep.1; have hr : R.reticCount = 0 := T.rep.2
  refine (RootedNetwork.mk_eq_mk_iff (shapeRawNetwork_reticCount _ _ _) hr).mpr ?_
  let h := Digraph.isAcyclic_iff_exists_equiv_fin.mp R.acyclic
  obtain ⟨iso⟩ := exists_subtree_iso R hr h.choose h.choose_spec R.root
  exact ⟨⟨⟨Equiv.ofBijective iso.toFun ⟨iso.inj,
    fun w ↦ (iso.rng w).mpr (R.reachable_from_root_of_reticCount_zero hr w)⟩,
    fun {_ _} ↦ (iso.adj _ _).symm⟩, fun p ↦ (iso.lab p).symm⟩⟩

/-- Canonical equivalence between `RootedTree m` and `PhylogeneticTree (m - 1)` (`m ≥ 1`). -/
noncomputable def rootedTreeEquivPhylogeneticTree (m : ℕ) (hm : 1 ≤ m) :
    RootedTree m ≃ PhylogeneticTree (m - 1) :=
  ⟨ofRootedTree hm, toRootedTree hm, toRootedTree_ofRootedTree hm, ofRootedTree_toRootedTree hm⟩

@[simp] theorem rootedTreeEquivPhylogeneticTree_apply (m : ℕ) (hm : 1 ≤ m) (T : RootedTree m) :
    rootedTreeEquivPhylogeneticTree m hm T = ofRootedTree hm T := by
  dsimp [rootedTreeEquivPhylogeneticTree]

@[simp] theorem rootedTreeEquivPhylogeneticTree_symm_apply (m : ℕ) (hm : 1 ≤ m)
    (T : PhylogeneticTree (m - 1)) :
    (rootedTreeEquivPhylogeneticTree m hm).symm T = toRootedTree hm T := by
  dsimp [rootedTreeEquivPhylogeneticTree]

open scoped Nat in
/-- Exact enumeration of rooted binary phylogenetic trees on `m ≥ 1` leaves:
`Fintype.card (RootedTree m) = (2 * m - 3)‼`. -/
theorem card_rootedTree {m : ℕ} (hm : 1 ≤ m) : Fintype.card (RootedTree m) = (2 * m - 3)‼ := by
  rw [Fintype.card_congr (rootedTreeEquivPhylogeneticTree m hm),
    PhylogeneticTree.card_eq_doubleFactorial (m - 1)]; congr 1; omega

end EquivAndCard

end Papers.arxiv_2508_21749
