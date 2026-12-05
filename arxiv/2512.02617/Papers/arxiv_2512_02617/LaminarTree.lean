module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rutger Campbell, Noleen Köhler, "The role
   of counting quantifiers in laminar set systems", arXiv:2512.02617,
   https://arxiv.org/abs/2512.02617. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_02617.Transduction
public import TauCeti.Data.Finset.Laminar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Rooted Trees, Laminar Set Systems, and the Backwards Direction

This module defines the vocabularies `{SET}`, `{desc}`, and `{SET, desc}`, general finite rooted
trees modelled by their reflexive descendant relation (`main.tex:246-250, 264`), laminar set
systems (`main.tex:174-182`, reusing `Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`),
the laminar tree of a laminar set system, and proves:

- `obs_atLeastTwoChildren` (`\label{obs:atLeastTwoChildren}`, `main.tex:362-364`): every inner node
  of a laminar tree has at least two children.
- `lem_backwardsDirection` (`\label{lem:backwardsDirection}`, `main.tex:312-322`): there is an
  `MSO`-transduction (a single `MSO`-interpretation) taking the laminar tree of any laminar set
  system to its `{SET}`-structure.

## Main definitions

- `setVocab`, `descVocab`, `setDescVocab`: vocabularies `{SET}`, `{desc}`, and `{SET, desc}`.
- `RootedTree`: finite rooted tree given by its reflexive descendant relation, with `IsLeaf`,
  `IsInner`, `IsChild`, `depth`, `lvlParity`, `parent`, `children`, `downDegree`, `lca`, `IsTip`,
  `upTree`, and `IsStar`.
- `LaminarSystem`: finite laminar set system `(U, ℱ)`, with `toExtStructure` and `laminarTree`.
- `backwardsDirectionInterp`, `backwardsDirectionTransduction`: explicit `MSO`-interpretation
  from `{desc}` to `{SET}`.

## Main results

- `obs_atLeastTwoChildren`: every inner node of a laminar tree has at least two children.
- `lem_backwardsDirection`: the `MSO`-transduction `backwardsDirectionTransduction` produces the
  `{SET}`-structure of any laminar set system from its laminar tree.
-/

public section

namespace Papers.arxiv_2512_02617

universe u

/-! ### Vocabularies `{SET}`, `{desc}`, and `{SET, desc}` -/

/-- Set predicate symbol for `{SET}`-structures modelling set systems (`main.tex:174, 264`). -/
inductive SetPredSym : ℕ → Type
  | set : SetPredSym 1

/-- The vocabulary `{SET}` consisting of a single unary set predicate symbol. -/
@[expose] def setVocab : ExtVocab where
  Rel _ := Empty
  SetPred := SetPredSym

/-- Element relation symbol for `{desc}`-structures modelling rooted trees (`main.tex:264`). -/
inductive DescRelSym : ℕ → Type
  | desc : DescRelSym 2

/-- The vocabulary `{desc}` consisting of a single binary descendant relation symbol. -/
@[expose] def descVocab : ExtVocab where
  Rel := DescRelSym
  SetPred _ := Empty

/-- The overlay vocabulary `{SET, desc}` (`main.tex:527-529`). -/
@[expose] def setDescVocab : ExtVocab := setVocab.sum descVocab

/-! ### Finite Rooted Trees -/

/-- A finite rooted tree modelled by its reflexive descendant relation `desc x y`
("`x` is a descendant of `y`", `main.tex:246-250, 264`). -/
structure RootedTree (V : Type u) [Fintype V] where
  /-- Reflexive descendant relation: `desc x y` means `x` is a descendant of `y`. -/
  desc : V → V → Prop
  /-- The unique root node of the tree. -/
  root : V
  /-- Every node is a descendant of itself. -/
  desc_refl : ∀ x, desc x x
  /-- Antisymmetry of the descendant order. -/
  desc_antisymm : ∀ {x y}, desc x y → desc y x → x = y
  /-- Transitivity of the descendant order. -/
  desc_trans : ∀ {x y z}, desc x y → desc y z → desc x z
  /-- Every node is a descendant of the root. -/
  desc_root : ∀ x, desc x root
  /-- The ancestors of any node are linearly ordered. -/
  anc_total : ∀ {x y z}, desc x y → desc x z → desc y z ∨ desc z y

namespace RootedTree

variable {V : Type u} [Fintype V] (T : RootedTree V)

/-- `x` is a proper descendant of `y` (`main.tex:246`). -/
def ProperDesc (x y : V) : Prop := T.desc x y ∧ x ≠ y

/-- `x` is a leaf of `T` (has no proper descendants, `main.tex:319, 589`). -/
def IsLeaf (x : V) : Prop := ∀ y, T.desc y x → y = x

/-- `x` is an inner node of `T` (not a leaf, `main.tex:249`). -/
def IsInner (x : V) : Prop := ¬ T.IsLeaf x

/-- `c` is a child of `p` in `T` (`main.tex:246, 592`). -/
def IsChild (c p : V) : Prop :=
  c ≠ p ∧ T.desc c p ∧ ∀ z, T.desc c z → T.desc z p → z = c ∨ z = p

/-- Set of proper ancestors of `x`. -/
noncomputable def properAncestors (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ T.ProperDesc x y

/-- Depth of a node `x` in `T`, defined as its number of proper ancestors. -/
noncomputable def depth (x : V) : ℕ := (T.properAncestors x).card

/-- Level parity `δ_T : V(T) → Fin 4` assigning `depth x mod 4` (`main.tex:343`). -/
noncomputable def lvlParity (x : V) : Fin 4 := ⟨T.depth x % 4, Nat.mod_lt _ (by decide)⟩

/-- Finset of children of a node `p`. -/
noncomputable def children (p : V) : Finset V := by
  classical
  exact Finset.univ.filter fun c ↦ T.IsChild c p

/-- Down-degree (number of children) of a node `p` (`main.tex:202, 580`). -/
noncomputable def downDegree (p : V) : ℕ := (T.children p).card

/-- `T` has down-degree at most `k` (`main.tex:580`). -/
def HasBoundedDownDegree (k : ℕ) : Prop := ∀ p : V, T.downDegree p ≤ k

/-- `T` is a star: a root vertex whose children are all leaves (`main.tex:628`). -/
def IsStar : Prop := ∀ x : V, x ≠ T.root → T.IsLeaf x

/-- Convert `T` into its `{desc}`-structure (`main.tex:264`). -/
@[expose] def toExtStructure : ExtStructure.{u} descVocab where
  Univ := V
  fintypeUniv := inferInstance
  relMap
    | .desc, xs => T.desc (xs 0) (xs 1)
  setPredMap P := nomatch P

theorem mem_properAncestors {x y : V} : y ∈ T.properAncestors x ↔ T.ProperDesc x y := by
  classical
  simp [properAncestors]

theorem mem_children {c p : V} : c ∈ T.children p ↔ T.IsChild c p := by
  classical
  simp [children]

theorem ProperDesc.desc {T : RootedTree V} {x y : V} (h : T.ProperDesc x y) : T.desc x y := by
  exact h.1

theorem ProperDesc.ne {T : RootedTree V} {x y : V} (h : T.ProperDesc x y) : x ≠ y := by exact h.2

theorem properDesc_iff {x y : V} : T.ProperDesc x y ↔ T.desc x y ∧ x ≠ y := by rfl

theorem isLeaf_iff {x : V} : T.IsLeaf x ↔ ∀ y, T.desc y x → y = x := by rfl

theorem IsLeaf.eq_of_desc {T : RootedTree V} {x y : V} (hx : T.IsLeaf x) (h : T.desc y x) :
    y = x := by exact hx y h

theorem isInner_iff {x : V} : T.IsInner x ↔ ¬ T.IsLeaf x := by rfl

theorem IsInner.not_isLeaf {T : RootedTree V} {x : V} (h : T.IsInner x) : ¬ T.IsLeaf x := by
  exact h

theorem isChild_iff {c p : V} :
    T.IsChild c p ↔ c ≠ p ∧ T.desc c p ∧ ∀ z, T.desc c z → T.desc z p → z = c ∨ z = p := by rfl

theorem IsChild.ne {T : RootedTree V} {c p : V} (h : T.IsChild c p) : c ≠ p := by exact h.1

theorem IsChild.desc {T : RootedTree V} {c p : V} (h : T.IsChild c p) : T.desc c p := by exact h.2.1

theorem IsChild.between {T : RootedTree V} {c p z : V} (h : T.IsChild c p)
    (hcz : T.desc c z) (hzp : T.desc z p) : z = c ∨ z = p := by exact h.2.2 z hcz hzp

theorem lvlParity_val (x : V) : (T.lvlParity x).1 = T.depth x % 4 := by rfl

theorem downDegree_eq_card_children (p : V) : T.downDegree p = (T.children p).card := by rfl

theorem hasBoundedDownDegree_iff {k : ℕ} :
    T.HasBoundedDownDegree k ↔ ∀ p : V, T.downDegree p ≤ k := by rfl

theorem isStar_iff : T.IsStar ↔ ∀ x : V, x ≠ T.root → T.IsLeaf x := by rfl

theorem isInner_iff_exists_properDesc {x : V} : T.IsInner x ↔ ∃ y, T.ProperDesc y x := by
  unfold IsInner IsLeaf ProperDesc
  push Not
  rfl

theorem properDesc_trans {x y z : V} (h1 : T.ProperDesc x y) (h2 : T.ProperDesc y z) :
    T.ProperDesc x z := by
  refine ⟨T.desc_trans h1.1 h2.1, ?_⟩
  intro hxz
  subst hxz
  exact h1.2 (T.desc_antisymm h1.1 h2.1)

theorem properDesc_of_desc_of_properDesc {x y z : V} (h1 : T.desc x y) (h2 : T.ProperDesc y z) :
    T.ProperDesc x z := by
  refine ⟨T.desc_trans h1 h2.1, ?_⟩
  intro hxz
  subst hxz
  exact h2.2 (T.desc_antisymm h2.1 h1)

theorem properDesc_of_properDesc_of_desc {x y z : V} (h1 : T.ProperDesc x y) (h2 : T.desc y z) :
    T.ProperDesc x z := by
  refine ⟨T.desc_trans h1.1 h2, ?_⟩
  intro hxz
  subst hxz
  exact h1.2 (T.desc_antisymm h1.1 h2)

theorem isRoot_iff_forall_desc {x : V} : x = T.root ↔ ∀ y, T.desc x y → y = x := by
  constructor
  · rintro rfl y hy
    exact T.desc_antisymm (T.desc_root y) hy
  · intro h
    exact (h T.root (T.desc_root x)).symm

theorem depth_root : T.depth T.root = 0 := by
  rw [depth, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro y hy
  rw [T.mem_properAncestors] at hy
  exact hy.2 (T.desc_antisymm (T.desc_root y) hy.1).symm

theorem properAncestors_ssubset_of_properDesc {x y : V} (h : T.ProperDesc x y) :
    T.properAncestors y ⊂ T.properAncestors x := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro z hz
    rw [T.mem_properAncestors] at hz ⊢
    exact T.properDesc_trans h hz
  · intro heq
    have hy : y ∈ T.properAncestors x := T.mem_properAncestors.2 h
    rw [← heq, T.mem_properAncestors] at hy
    exact hy.2 rfl

theorem depth_lt_of_properDesc {x y : V} (h : T.ProperDesc x y) : T.depth y < T.depth x :=
  Finset.card_lt_card (T.properAncestors_ssubset_of_properDesc h)

theorem depth_le_of_desc {x y : V} (h : T.desc x y) : T.depth y ≤ T.depth x := by
  by_cases hxy : x = y
  · subst hxy; exact le_rfl
  · exact le_of_lt (T.depth_lt_of_properDesc ⟨h, hxy⟩)

theorem properAncestors_of_isChild [DecidableEq V] {c p : V} (h : T.IsChild c p) :
    T.properAncestors c = insert p (T.properAncestors p) := by
  ext z
  rw [T.mem_properAncestors, Finset.mem_insert, T.mem_properAncestors]
  constructor
  · intro hcz
    rcases T.anc_total h.2.1 hcz.1 with hpz | hzp
    · by_cases hpeq : z = p
      · exact Or.inl hpeq
      · exact Or.inr ⟨hpz, Ne.symm hpeq⟩
    · rcases h.2.2 z hcz.1 hzp with rfl | rfl
      · exact (hcz.2 rfl).elim
      · exact Or.inl rfl
  · rintro (rfl | hpz)
    · exact ⟨h.2.1, h.1⟩
    · exact T.properDesc_trans ⟨h.2.1, h.1⟩ hpz

theorem depth_of_isChild {c p : V} (h : T.IsChild c p) : T.depth c = T.depth p + 1 := by
  classical
  rw [depth, T.properAncestors_of_isChild h, Finset.card_insert_of_notMem]
  · rfl
  · rw [T.mem_properAncestors]
    exact fun hp ↦ hp.2 rfl

theorem isChild_unique_parent {c p₁ p₂ : V} (h₁ : T.IsChild c p₁) (h₂ : T.IsChild c p₂) :
    p₁ = p₂ := by
  rcases T.anc_total h₁.2.1 h₂.2.1 with h12 | h21
  · rcases h₂.2.2 p₁ h₁.2.1 h12 with rfl | rfl
    · exact (h₁.1 rfl).elim
    · rfl
  · rcases h₁.2.2 p₂ h₂.2.1 h21 with rfl | rfl
    · exact (h₂.1 rfl).elim
    · rfl

/-- Every proper descendant `x` of `y` descends from a unique child `c` of `y`. -/
theorem exists_unique_child_of_properDesc {x y : V} (h : T.ProperDesc x y) :
    ∃! c : V, T.IsChild c y ∧ T.desc x c := by
  classical
  let S : Finset V := Finset.univ.filter fun z ↦ T.desc x z ∧ T.ProperDesc z y
  have hS : S.Nonempty := ⟨x, by simp [S, T.desc_refl, h]⟩
  obtain ⟨c, hcS, hcmin⟩ := S.exists_min_image T.depth hS
  have hc' : T.desc x c ∧ T.ProperDesc c y := by simpa [S] using hcS
  have hchild : T.IsChild c y := by
    refine ⟨hc'.2.2, hc'.2.1, ?_⟩
    intro z hcz hzy
    by_cases hzy' : z = y
    · exact Or.inr hzy'
    · left
      by_contra hzc
      have hzS : z ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨T.desc_trans hc'.1 hcz, hzy, hzy'⟩
      have hlt : T.depth z < T.depth c := T.depth_lt_of_properDesc ⟨hcz, Ne.symm hzc⟩
      exact not_lt_of_ge (hcmin z hzS) hlt
  refine ⟨c, ⟨hchild, hc'.1⟩, ?_⟩
  rintro c' ⟨hc'child, hxc'⟩
  rcases T.anc_total hc'.1 hxc' with hcc' | hc'c
  · rcases hchild.2.2 c' hcc' hc'child.2.1 with rfl | rfl
    · rfl
    · exact (hc'child.1 rfl).elim
  · rcases hc'child.2.2 c hc'c hc'.2.1 with rfl | rfl
    · rfl
    · exact (hchild.1 rfl).elim

/-- Every non-root node has a unique parent. -/
theorem exists_unique_parent {x : V} (hx : x ≠ T.root) : ∃! p : V, T.IsChild x p := by
  classical
  have hne : (T.properAncestors x).Nonempty := ⟨T.root, T.mem_properAncestors.2 ⟨T.desc_root x, hx⟩⟩
  obtain ⟨p, hp, hpmax⟩ := (T.properAncestors x).exists_max_image T.depth hne
  have hp' : T.ProperDesc x p := T.mem_properAncestors.1 hp
  have hchild : T.IsChild x p := by
    refine ⟨hp'.2, hp'.1, ?_⟩
    intro z hxz hzp
    by_cases hzx : z = x
    · exact Or.inl hzx
    · right
      by_contra hzp'
      have hz : z ∈ T.properAncestors x := T.mem_properAncestors.2 ⟨hxz, Ne.symm hzx⟩
      have hlt : T.depth p < T.depth z := T.depth_lt_of_properDesc ⟨hzp, hzp'⟩
      exact not_lt_of_ge (hpmax z hz) hlt
  exact ⟨p, hchild, fun p' hp' ↦ T.isChild_unique_parent hp' hchild⟩

/-- Parent of a non-root node (totalized to `T.root` at `T.root`). -/
noncomputable def parent (x : V) : V := by
  classical
  exact if h : x = T.root then T.root else (T.exists_unique_parent h).choose

theorem isChild_parent {x : V} (hx : x ≠ T.root) : T.IsChild x (T.parent x) := by
  classical
  simp only [parent, hx, ↓reduceDIte]
  exact (T.exists_unique_parent hx).choose_spec.1

theorem parent_eq_of_isChild {c p : V} (h : T.IsChild c p) : T.parent c = p := by
  have hc : c ≠ T.root := by
    intro hroot
    subst hroot
    exact h.1 (T.desc_antisymm (T.desc_root p) h.2.1).symm
  exact T.isChild_unique_parent (T.isChild_parent hc) h

theorem isInner_of_isChild {c p : V} (h : T.IsChild c p) : T.IsInner p :=
  T.isInner_iff_exists_properDesc.2 ⟨c, h.2.1, h.1⟩

theorem isInner_iff_exists_child {p : V} : T.IsInner p ↔ ∃ c, T.IsChild c p := by
  constructor
  · intro hp
    rcases T.isInner_iff_exists_properDesc.1 hp with ⟨y, hy⟩
    rcases T.exists_unique_child_of_properDesc hy with ⟨c, ⟨hc, _⟩, _⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc⟩
    exact T.isInner_of_isChild hc

/-- Every node has at least one descendant that is a leaf. -/
theorem exists_leaf_desc (x : V) : ∃ l : V, T.IsLeaf l ∧ T.desc l x := by
  classical
  let S : Finset V := Finset.univ.filter fun y ↦ T.desc y x
  have hS : S.Nonempty := ⟨x, by simp [S, T.desc_refl]⟩
  obtain ⟨l, hlS, hlmax⟩ := S.exists_max_image T.depth hS
  have hlx : T.desc l x := by simpa [S] using hlS
  refine ⟨l, ?_, hlx⟩
  intro y hyl
  by_contra hne
  have hyS : y ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact T.desc_trans hyl hlx
  have hlt : T.depth l < T.depth y := T.depth_lt_of_properDesc ⟨hyl, hne⟩
  exact not_lt_of_ge (hlmax y hyS) hlt

/-- Distinct children of a node have disjoint subtrees. -/
theorem not_desc_of_isChild_ne {c₁ c₂ p x : V}
    (h₁ : T.IsChild c₁ p) (h₂ : T.IsChild c₂ p) (hne : c₁ ≠ c₂)
    (hx₁ : T.desc x c₁) : ¬ T.desc x c₂ := by
  intro hx₂
  rcases T.anc_total hx₁ hx₂ with h12 | h21
  · rcases h₁.2.2 c₂ h12 h₂.2.1 with rfl | rfl
    · exact hne rfl
    · exact h₂.1 rfl
  · rcases h₂.2.2 c₁ h21 h₁.2.1 with rfl | rfl
    · exact hne rfl
    · exact h₁.1 rfl

/-- Existence and uniqueness of the least common ancestor of a nonempty set `B`. -/
theorem exists_unique_lca {B : Set V} (hB : B.Nonempty) :
    ∃! a : V, (∀ b ∈ B, T.desc b a) ∧ ∀ y, (∀ b ∈ B, T.desc b y) → T.desc a y := by
  classical
  let A : Finset V := Finset.univ.filter fun y ↦ ∀ b ∈ B, T.desc b y
  have hA : A.Nonempty := ⟨T.root, by simp [A, T.desc_root]⟩
  obtain ⟨a, haA, hamax⟩ := A.exists_max_image T.depth hA
  have ha : ∀ b ∈ B, T.desc b a := by simpa [A] using haA
  obtain ⟨b₀, hb₀⟩ := hB
  refine ⟨a, ⟨ha, ?_⟩, ?_⟩
  · intro y hy
    rcases T.anc_total (ha b₀ hb₀) (hy b₀ hb₀) with hay | hya
    · exact hay
    · have hyA : y ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hy
      by_cases hyeq : y = a
      · subst hyeq; exact T.desc_refl _
      · exact (not_lt_of_ge (hamax y hyA) (T.depth_lt_of_properDesc ⟨hya, hyeq⟩)).elim
  · rintro a' ⟨ha', hmin⟩
    have haA' : a' ∈ A := by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ha'
    have haa' : T.desc a a' := by
      rcases T.anc_total (ha b₀ hb₀) (ha' b₀ hb₀) with h1 | h2
      · exact h1
      · by_cases heq : a' = a
        · subst heq; exact T.desc_refl _
        · exact (not_lt_of_ge (hamax a' haA') (T.depth_lt_of_properDesc ⟨h2, heq⟩)).elim
    exact T.desc_antisymm (hmin a ha) haa'

/-- The least common ancestor of a nonempty set `B`. -/
noncomputable def lca (B : Set V) (hB : B.Nonempty) : V :=
  (T.exists_unique_lca hB).choose

theorem desc_lca {B : Set V} (hB : B.Nonempty) {b : V} (hb : b ∈ B) :
    T.desc b (T.lca B hB) :=
  (T.exists_unique_lca hB).choose_spec.1.1 b hb

theorem lca_le {B : Set V} (hB : B.Nonempty) {y : V} (hy : ∀ b ∈ B, T.desc b y) :
    T.desc (T.lca B hB) y :=
  (T.exists_unique_lca hB).choose_spec.1.2 y hy

theorem lca_eq_of_spec {B : Set V} (hB : B.Nonempty) {a : V}
    (ha : ∀ b ∈ B, T.desc b a) (hmin : ∀ y, (∀ b ∈ B, T.desc b y) → T.desc a y) :
    T.lca B hB = a :=
  ((T.exists_unique_lca hB).choose_spec.2 a ⟨ha, hmin⟩).symm

/-- `s` is the *tip* of `B` (`main.tex:352`): `B` is a nonempty set of leaves and `s` is the
parent of the least common ancestor of `B`. -/
def IsTip (B : Set V) (s : V) : Prop :=
  (∀ b ∈ B, T.IsLeaf b) ∧ ∃ hB : B.Nonempty, T.IsChild (T.lca B hB) s

theorem isTip_unique {B : Set V} {s₁ s₂ : V} (h₁ : T.IsTip B s₁) (h₂ : T.IsTip B s₂) :
    s₁ = s₂ := by
  rcases h₁ with ⟨_, hB₁, hc₁⟩
  rcases h₂ with ⟨_, hB₂, hc₂⟩
  exact T.isChild_unique_parent hc₁ hc₂

/-- The *up-tree* `H_B^↑` of a set `B` with tip `s` (`main.tex:352`): the minimum subtree of `T`
containing both `B` and `s`, i.e., all nodes lying on paths from `s` down to elements of `B`. -/
def upTree (B : Set V) (s : V) : Set V :=
  {v : V | T.desc v s ∧ ∃ b ∈ B, T.desc b v}

theorem mem_upTree_iff {B : Set V} {s v : V} :
    v ∈ T.upTree B s ↔ T.desc v s ∧ ∃ b ∈ B, T.desc b v := by rfl

theorem IsTip.isLeaf {T : RootedTree V} {B : Set V} {s : V} (h : T.IsTip B s) {b : V}
    (hb : b ∈ B) : T.IsLeaf b := by
  exact h.1 b hb

theorem IsTip.nonempty {T : RootedTree V} {B : Set V} {s : V} (h : T.IsTip B s) : B.Nonempty := by
  exact h.2.1

theorem IsTip.isChild_lca {T : RootedTree V} {B : Set V} {s : V} (h : T.IsTip B s) :
    T.IsChild (T.lca B h.nonempty) s := by exact h.2.2

theorem isTip_iff {B : Set V} {s : V} :
    T.IsTip B s ↔ (∀ b ∈ B, T.IsLeaf b) ∧ ∃ hB : B.Nonempty, T.IsChild (T.lca B hB) s := by rfl

theorem desc_of_mem_upTree {B : Set V} {s v : V} (hv : v ∈ T.upTree B s) : T.desc v s := by
  exact hv.1

theorem exists_mem_of_mem_upTree {B : Set V} {s v : V} (hv : v ∈ T.upTree B s) :
    ∃ b ∈ B, T.desc b v := by exact hv.2

theorem root_mem_upTree {B : Set V} {s : V} (h : T.IsTip B s) : s ∈ T.upTree B s := by
  rcases h with ⟨_, hB, hchild⟩
  have ⟨b, hb⟩ := hB
  exact ⟨T.desc_refl s, b, hb, T.desc_trans (T.desc_lca hB hb) hchild.2.1⟩

theorem subset_upTree {B : Set V} {s : V} (h : T.IsTip B s) : B ⊆ T.upTree B s := by
  rcases h with ⟨_, hB, hchild⟩
  intro b hb
  exact ⟨T.desc_trans (T.desc_lca hB hb) hchild.2.1, b, hb, T.desc_refl b⟩

/-- Every leaf belonging to `upTree B s` (when `B` consists of leaves) belongs to `B`. -/
theorem mem_of_isLeaf_mem_upTree {B : Set V} {s l : V}
    (hl : T.IsLeaf l) (hv : l ∈ T.upTree B s) : l ∈ B := by
  rcases hv with ⟨_, b, hb, hbl⟩
  have hEq : b = l := hl b hbl
  rwa [← hEq]

/-- `upTree B s` is closed under ancestors below `s` (i.e., convex / a subtree rooted at `s`). -/
theorem upTree_closed_upwards {B : Set V} {s u v : V}
    (hu : u ∈ T.upTree B s) (huv : T.desc u v) (hvs : T.desc v s) : v ∈ T.upTree B s := by
  rcases hu with ⟨_, b, hb, hbu⟩
  exact ⟨hvs, b, hb, T.desc_trans hbu huv⟩

/-- Height (maximum depth of a descendant minus depth of `x`) for bottom-up tree induction. -/
noncomputable def subtreeHeight (x : V) : ℕ := Fintype.card V - T.depth x

theorem depth_lt_card (x : V) : T.depth x < Fintype.card V := by
  have hsub : T.properAncestors x ⊂ Finset.univ := by
    rw [Finset.ssubset_univ_iff]
    intro h
    have hx : x ∈ T.properAncestors x := h ▸ Finset.mem_univ x
    exact (T.mem_properAncestors.1 hx).2 rfl
  simpa [depth] using Finset.card_lt_card hsub

theorem subtreeHeight_lt_of_isChild {c p : V} (h : T.IsChild c p) :
    T.subtreeHeight c < T.subtreeHeight p := by
  have hdc : T.depth c = T.depth p + 1 := T.depth_of_isChild h
  have hlt : T.depth c < Fintype.card V := T.depth_lt_card c
  simp only [subtreeHeight]
  omega

/-- Bottom-up induction principle on a finite rooted tree: to prove `P x` for all `x`, it suffices
to prove `P x` assuming `P c` for every child `c` of `x`. -/
theorem induction_children {P : V → Prop}
    (ih : ∀ x : V, (∀ c, T.IsChild c x → P c) → P x) : ∀ x : V, P x := by
  have hstrong : ∀ h : ℕ, ∀ x : V, T.subtreeHeight x ≤ h → P x := by
    intro h
    induction h with
    | zero =>
      intro x hx
      have hlt := T.depth_lt_card x
      simp only [subtreeHeight] at hx
      omega
    | succ h ihh =>
      intro x hx
      apply ih x
      intro c hc
      have hclt := T.subtreeHeight_lt_of_isChild hc
      exact ihh c (by omega)
  intro x
  exact hstrong (T.subtreeHeight x) x le_rfl

/-- Top-down induction principle on a finite rooted tree: to prove `P x` for all `x`, it suffices
to prove `P T.root` and `P p → IsChild c p → P c`. -/
theorem induction_parent {P : V → Prop} (hroot : P T.root)
    (hstep : ∀ {c p : V}, T.IsChild c p → P p → P c) : ∀ x : V, P x := by
  have hstrong : ∀ d : ℕ, ∀ x : V, T.depth x = d → P x := by
    intro d
    induction d with
    | zero =>
      intro x hx
      by_cases hxr : x = T.root
      · rwa [hxr]
      · exfalso
        have hlt : T.depth T.root < T.depth x := T.depth_lt_of_properDesc ⟨T.desc_root x, hxr⟩
        rw [T.depth_root, hx] at hlt
        omega
    | succ d ihd =>
      intro x hx
      have hxr : x ≠ T.root := by
        intro h
        rw [h, T.depth_root] at hx
        omega
      have hc := T.isChild_parent hxr
      have hdp := T.depth_of_isChild hc
      exact hstep hc (ihd (T.parent x) (by omega))
  intro x
  exact hstrong (T.depth x) x rfl

end RootedTree

/-! ### Laminar Set Systems and Their Laminar Trees -/

/-- A finite laminar set system `(U, ℱ)` (`main.tex:174-182`): `U ∈ ℱ`, every set in `ℱ` is
nonempty (so leaves correspond to singletons), every singleton `{u} ∈ ℱ`, and any two sets in `ℱ`
do not cross (`Finset.NestedOrDisjoint` from `TauCeti.Data.Finset.Laminar`). -/
structure LaminarSystem (U : Type u) [Fintype U] [DecidableEq U] where
  /-- The family `ℱ` of subsets of `U`. -/
  family : Finset (Finset U)
  /-- `U ∈ ℱ`. -/
  univ_mem : Finset.univ ∈ family
  /-- Every set in `ℱ` is nonempty (`∅ ∉ ℱ`). -/
  nonempty_of_mem : ∀ F ∈ family, F.Nonempty
  /-- Every singleton `{u}` belongs to `ℱ`. -/
  singleton_mem : ∀ u : U, ({u} : Finset U) ∈ family
  /-- Non-crossing property: any `F₁, F₂ ∈ ℱ` satisfy `F₁ ⊆ F₂ ∨ F₂ ⊆ F₁ ∨ Disjoint F₁ F₂`. -/
  laminar : ∀ F₁ ∈ family, ∀ F₂ ∈ family, Finset.NestedOrDisjoint F₁ F₂

namespace LaminarSystem

variable {U : Type u} [Fintype U] [DecidableEq U] (L : LaminarSystem U)

/-- Equivalent non-crossing characterization `F₁ ∩ F₂ ∈ {∅, F₁, F₂}` (`main.tex:175`). -/
theorem inter_eq_empty_or_left_or_right {F₁ F₂ : Finset U}
    (h₁ : F₁ ∈ L.family) (h₂ : F₂ ∈ L.family) :
    F₁ ∩ F₂ = ∅ ∨ F₁ ∩ F₂ = F₁ ∨ F₁ ∩ F₂ = F₂ := by
  rcases Finset.nestedOrDisjoint_def.1 (L.laminar F₁ h₁ F₂ h₂) with hsub | hsup | hdisj
  · exact Or.inr (Or.inl (Finset.inter_eq_left.2 hsub))
  · exact Or.inr (Or.inr (Finset.inter_eq_right.2 hsup))
  · exact Or.inl (Finset.disjoint_iff_inter_eq_empty.1 hdisj)

/-- The `{SET}`-structure `𝔽` modelling a laminar set system `(U, ℱ)` (`main.tex:174, 264`). -/
@[expose] def toExtStructure : ExtStructure.{u} setVocab where
  Univ := U
  fintypeUniv := inferInstance
  relMap R := nomatch R
  setPredMap
    | .set, Xs => ∃ F ∈ L.family, (F : Set U) = Xs 0

/-- The node type of the laminar tree of `L`: sets `F ∈ ℱ`. -/
abbrev Node := {F : Finset U // F ∈ L.family}

/-- The laminar tree `T` of `(U, ℱ)` (`main.tex:178-181`), whose nodes are `F ∈ ℱ`, root is `U`,
and descendant relation is set inclusion `F ⊆ G`. -/
@[expose] def laminarTree : RootedTree L.Node where
  desc F G := F.1 ⊆ G.1
  root := ⟨Finset.univ, L.univ_mem⟩
  desc_refl _ := Finset.Subset.refl _
  desc_antisymm h1 h2 := Subtype.ext (Finset.Subset.antisymm h1 h2)
  desc_trans h1 h2 := Finset.Subset.trans h1 h2
  desc_root F := Finset.subset_univ F.1
  anc_total {F G H} hFG hFH := by
    obtain ⟨u, hu⟩ := L.nonempty_of_mem F.1 F.2
    rcases Finset.nestedOrDisjoint_def.1 (L.laminar G.1 G.2 H.1 H.2) with hGH | hHG | hdisj
    · exact Or.inl hGH
    · exact Or.inr hHG
    · exact (Finset.disjoint_left.1 hdisj (hFG hu) (hFH hu)).elim

/-- Embedding of elements `u ∈ U` as singleton leaves `{u}` of the laminar tree (`main.tex:180`). -/
@[expose] def leafEmb : U ↪ L.Node where
  toFun u := ⟨{u}, L.singleton_mem u⟩
  inj' u v huv := by
    have h : ({u} : Finset U) = {v} := congrArg Subtype.val huv
    simpa using h

theorem desc_leafEmb_iff (u : U) (F : L.Node) :
    L.laminarTree.desc (L.leafEmb u) F ↔ u ∈ F.1 := by
  change ({u} : Finset U) ⊆ F.1 ↔ u ∈ F.1
  exact Finset.singleton_subset_iff

/-- Leaves of the laminar tree are precisely the singleton sets `{u}` (`main.tex:180`). -/
theorem isLeaf_laminarTree_iff (F : L.Node) :
    L.laminarTree.IsLeaf F ↔ ∃ u : U, F = L.leafEmb u := by
  constructor
  · intro hF
    obtain ⟨u, hu⟩ := L.nonempty_of_mem F.1 F.2
    refine ⟨u, ?_⟩
    have hsub : L.laminarTree.desc (L.leafEmb u) F := (L.desc_leafEmb_iff u F).2 hu
    exact (hF (L.leafEmb u) hsub).symm
  · rintro ⟨u, rfl⟩ G hG
    obtain ⟨v, hv⟩ := L.nonempty_of_mem G.1 G.2
    have hvu : v = u := Finset.mem_singleton.1 (hG hv)
    ext x
    constructor
    · intro hx
      exact hG hx
    · intro hx
      have hxu : x = u := Finset.mem_singleton.1 hx
      rwa [hxu, ← hvu]

theorem isLeaf_leafEmb (u : U) : L.laminarTree.IsLeaf (L.leafEmb u) :=
  (L.isLeaf_laminarTree_iff _).2 ⟨u, rfl⟩

/-- Overlay `{SET, desc}`-structure `𝔽 ⊔ 𝕋` of a laminar set system (`main.tex:528-529`). -/
@[expose] def overlayStruct : ExtStructure.{u} setDescVocab :=
  L.toExtStructure.overlay L.laminarTree.toExtStructure L.leafEmb

/-- **Observation** (`\label{obs:atLeastTwoChildren}`, `main.tex:362-364`):
in the laminar tree `T` of any laminar set system `(U, ℱ)`, every inner node has at least two
children. -/
theorem obs_atLeastTwoChildren {F : L.Node} (hF : L.laminarTree.IsInner F) :
    2 ≤ (L.laminarTree.children F).card := by
  rcases L.laminarTree.isInner_iff_exists_child.1 hF with ⟨G, hG⟩
  have hGF : G.1 ⊂ F.1 := Finset.ssubset_iff_subset_ne.2 ⟨hG.2.1, fun h ↦ hG.1 (Subtype.ext h)⟩
  obtain ⟨v, hvF, hvG⟩ := Finset.exists_of_ssubset hGF
  have hlv : L.laminarTree.ProperDesc (L.leafEmb v) F := by
    refine ⟨(L.desc_leafEmb_iff v F).2 hvF, ?_⟩
    intro heq
    have hleaf : L.laminarTree.IsLeaf F := heq ▸ L.isLeaf_leafEmb v
    exact hF hleaf
  rcases L.laminarTree.exists_unique_child_of_properDesc hlv with ⟨H, ⟨hHchild, hvH⟩, _⟩
  have hGH : G ≠ H := by
    intro heq
    subst heq
    exact hvG ((L.desc_leafEmb_iff v G).1 hvH)
  have hsub : ({G, H} : Finset L.Node) ⊆ L.laminarTree.children F := by
    intro X hX
    rw [Finset.mem_insert, Finset.mem_singleton] at hX
    rw [L.laminarTree.mem_children]
    rcases hX with rfl | rfl
    · exact hG
    · exact hHchild
  have hcard : ({G, H} : Finset L.Node).card = 2 := Finset.card_pair hGH
  exact hcard ▸ Finset.card_le_card hsub

/-- Every element of an inner node `F` belongs to some child of `F`. -/
theorem exists_child_mem {F : L.Node} (hF : L.laminarTree.IsInner F) {u : U} (hu : u ∈ F.1) :
    ∃ G : L.Node, L.laminarTree.IsChild G F ∧ u ∈ G.1 := by
  have hlu : L.laminarTree.ProperDesc (L.leafEmb u) F := by
    refine ⟨(L.desc_leafEmb_iff u F).2 hu, ?_⟩
    intro heq
    exact hF (heq ▸ L.isLeaf_leafEmb u)
  rcases L.laminarTree.exists_unique_child_of_properDesc hlu with ⟨G, ⟨hG, huG⟩, _⟩
  exact ⟨G, hG, (L.desc_leafEmb_iff u G).1 huG⟩

/-- Distinct children of `F` are disjoint subsets of `U`. -/
theorem disjoint_of_isChild_ne {G H F : L.Node}
    (hG : L.laminarTree.IsChild G F) (hH : L.laminarTree.IsChild H F) (hne : G ≠ H) :
    Disjoint G.1 H.1 := by
  rw [Finset.disjoint_left]
  intro u huG huH
  exact L.laminarTree.not_desc_of_isChild_ne hG hH hne
    ((L.desc_leafEmb_iff u G).2 huG) ((L.desc_leafEmb_iff u H).2 huH)

end LaminarSystem

/-! ### Lemma `lem:backwardsDirection` (`main.tex:312-322`) -/

/-- `MSO`-formula over `{desc}` expressing that `x` is a leaf:
`leaf(x) := ∀ y (desc(y, x) → y = x)` (`main.tex:319`). -/
def leafTreeFormula : MSOFormula descVocab 1 0 :=
  .all (.imp (.rel .desc ![1, 0]) (.eq 1 0))

theorem realize_leafTreeFormula {V : Type u} [Fintype V] (T : RootedTree V) (x : V) :
    leafTreeFormula.Realize T.toExtStructure ![x] Fin.elim0 ↔ T.IsLeaf x := by
  simp only [leafTreeFormula, MSOFormula.realize_all, MSOFormula.realize_imp,
    MSOFormula.realize_eq]
  refine forall_congr' fun y ↦ ?_
  change (T.desc y x → y = x) ↔ (T.desc y x → y = x)
  rfl

/-- `MSO`-formula over `{desc}` expressing that `X` is the set of leaves of some subtree `T_y`:
`ψ_SET(X) := ∃ y ∀ x ((leaf(x) ∧ desc(x, y)) ↔ x ∈ X)` (`main.tex:320`, guarding `x` to leaves). -/
def setFromTreeFormula : MSOFormula descVocab 0 1 :=
  .ex (.all (.iff
    (.and (leafTreeFormula.rename ![1] Fin.elim0) (.rel .desc ![1, 0]))
    (.mem 1 0)))

theorem realize_setFromTreeFormula {V : Type u} [Fintype V] (T : RootedTree V) (X : Set V) :
    setFromTreeFormula.Realize T.toExtStructure Fin.elim0 ![X] ↔
      ∃ y : V, ∀ x : V, (T.IsLeaf x ∧ T.desc x y) ↔ x ∈ X := by
  simp only [setFromTreeFormula, MSOFormula.realize_ex, MSOFormula.realize_all,
    MSOFormula.realize_iff, MSOFormula.realize_and, MSOFormula.realize_rename,
    MSOFormula.realize_mem]
  refine exists_congr fun y ↦ forall_congr' fun x ↦ ?_
  have hleaf : leafTreeFormula.Realize T.toExtStructure
      (Fin.snoc (Fin.snoc Fin.elim0 y) x ∘ ![1])
      ((![X] : Fin 1 → Set T.toExtStructure.Univ) ∘ Fin.elim0) ↔ T.IsLeaf x := by
    have hv : Fin.snoc (Fin.snoc Fin.elim0 y) x ∘ ![1] = ![x] := by
      funext i
      fin_cases i
      rfl
    have hV : ((![X] : Fin 1 → Set T.toExtStructure.Univ) ∘ Fin.elim0 :
        Fin 0 → Set T.toExtStructure.Univ) = Fin.elim0 := by
      funext i
      exact i.elim0
    rw [hv, hV]
    exact realize_leafTreeFormula T x
  rw [hleaf]
  rfl

/-- Explicit `MSO`-interpretation from `{desc}` to `{SET}` (`main.tex:316-321`). -/
def backwardsDirectionInterp : MSOInterpretation descVocab setVocab where
  domain := leafTreeFormula
  relFormula R := nomatch R
  setPredFormula
    | .set => setFromTreeFormula

/-- The `MSO`-transduction from `{desc}` to `{SET}` consisting of the single interpretation
`backwardsDirectionInterp` (`main.tex:312-322`). -/
def backwardsDirectionTransduction : MSOTransduction descVocab setVocab :=
  MSOTransduction.single (.interpretation backwardsDirectionInterp)

private theorem setFromTreeFormula_laminar_iff {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (Y : Set U) :
    setFromTreeFormula.Realize L.laminarTree.toExtStructure Fin.elim0 ![L.leafEmb '' Y] ↔
      ∃ F ∈ L.family, (F : Set U) = Y := by
  refine (realize_setFromTreeFormula L.laminarTree (L.leafEmb '' Y)).trans ?_
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨F.1, F.2, ?_⟩
    ext u
    have hu := hF (L.leafEmb u)
    simp only [L.isLeaf_leafEmb, true_and, L.desc_leafEmb_iff] at hu
    exact hu.trans L.leafEmb.injective.mem_set_image
  · rintro ⟨F, hFmem, hFY⟩
    refine ⟨⟨F, hFmem⟩, fun v ↦ ?_⟩
    constructor
    · rintro ⟨hvleaf, hvF⟩
      rcases (L.isLeaf_laminarTree_iff v).1 hvleaf with ⟨u, rfl⟩
      have huF : u ∈ F := (L.desc_leafEmb_iff u ⟨F, hFmem⟩).1 hvF
      exact ⟨u, hFY ▸ huF, rfl⟩
    · rintro ⟨u, huY, rfl⟩
      refine ⟨L.isLeaf_leafEmb u, ?_⟩
      rw [L.desc_leafEmb_iff]
      have huF : u ∈ (F : Set U) := hFY ▸ huY
      exact huF

/-- Canonical isomorphism from `L.toExtStructure` to the image of `L.laminarTree.toExtStructure`
under `backwardsDirectionInterp`. -/
noncomputable def backwardsDirectionIso {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) :
    ExtIso L.toExtStructure (backwardsDirectionInterp.apply L.laminarTree.toExtStructure) := by
  let e : L.toExtStructure.Univ ≃
      (backwardsDirectionInterp.apply L.laminarTree.toExtStructure).Univ :=
    { toFun := fun u ↦ ⟨L.leafEmb u,
        (realize_leafTreeFormula L.laminarTree _).2 (L.isLeaf_leafEmb u)⟩
      invFun := fun x ↦
        have hx : ∃ u : U, x.1 = L.leafEmb u :=
          (L.isLeaf_laminarTree_iff x.1).1 ((realize_leafTreeFormula L.laminarTree x.1).1 x.2)
        hx.choose
      left_inv := fun u ↦ by
        have hspec :=
          ((L.isLeaf_laminarTree_iff (L.leafEmb u)).1 (L.isLeaf_leafEmb u)).choose_spec
        exact L.leafEmb.injective hspec.symm
      right_inv := fun x ↦ by
        apply Subtype.ext
        have hspec := ((L.isLeaf_laminarTree_iff x.1).1
          ((realize_leafTreeFormula L.laminarTree x.1).1 x.2)).choose_spec
        exact hspec.symm }
  refine ⟨e, (fun R ↦ nomatch R), fun P Xs ↦ ?_⟩
  cases P
  change setFromTreeFormula.Realize L.laminarTree.toExtStructure Fin.elim0
      (fun i ↦ Subtype.val '' (e '' Xs i)) ↔
    ∃ F ∈ L.family, (F : Set U) = Xs 0
  have hfun : (fun i : Fin 1 ↦ Subtype.val '' (e '' Xs i)) =
      (![L.leafEmb '' (Xs 0 : Set U)] : Fin 1 → Set L.laminarTree.toExtStructure.Univ) := by
    funext i
    fin_cases i
    ext v
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e u, ⟨u, hu, rfl⟩, rfl⟩
  rw [hfun]
  exact setFromTreeFormula_laminar_iff L (Xs 0)

/-- **Lemma** (`\label{lem:backwardsDirection}`, `main.tex:312-322`):
there exists an `MSO`-transduction `τ` (namely `backwardsDirectionTransduction`) which on input
the `{desc}`-structure of the laminar tree of any laminar set system `(U, ℱ)` produces a
`{SET}`-structure isomorphic to `(U, ℱ)`. -/
theorem lem_backwardsDirection :
    ∃ τ : MSOTransduction descVocab setVocab,
      ∀ {U : Type u} [Fintype U] [DecidableEq U] (L : LaminarSystem U),
        (∃ B, τ.Relates L.laminarTree.toExtStructure B) ∧
        (∀ B, τ.Relates L.laminarTree.toExtStructure B → Nonempty (ExtIso L.toExtStructure B)) := by
  refine ⟨backwardsDirectionTransduction, fun L ↦ ?_⟩
  simp only [backwardsDirectionTransduction, MSOTransduction.relates_single,
    AtomicTransduction.relates_interpretation]
  exact ⟨⟨_, rfl⟩, fun B hB ↦ hB ▸ ⟨backwardsDirectionIso L⟩⟩

/-- Lifted version of `backwardsDirectionInterp` preserving an extra unary colour predicate
on the leaves (used to transfer `EVEN` between laminar set systems and laminar trees in §4). -/
def backwardsDirectionInterpWithColor :
    MSOInterpretation (descVocab.addColors 1) (setVocab.addColors 1) where
  domain := leafTreeFormula.mapVocab (VocabHom.toAddColors descVocab 1)
  relFormula
    | .old R => nomatch R
    | .col i => .rel (.col i) ![0]
  setPredFormula
    | .set => setFromTreeFormula.mapVocab (VocabHom.toAddColors descVocab 1)

theorem realize_mapVocab_toAddColors {L : ExtVocab} (A : ExtStructure.{u} L)
    {k : ℕ} (cs : Fin k → Set A.Univ) {m n : ℕ} (φ : MSOFormula L m n)
    (v : Fin m → A.Univ) (V : Fin n → Set A.Univ) :
    (φ.mapVocab (VocabHom.toAddColors L k)).Realize (A.withColors cs) v V ↔
      φ.Realize A v V := by
  induction φ with
  | eq x y => rfl
  | mem x X => rfl
  | rel R xs => rfl
  | setPred P Xs => rfl
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ v V) (ih₂ v V)
  | ex φ ih => exact exists_congr fun a ↦ ih (Fin.snoc v a) V
  | exSet φ ih => exact exists_congr fun S ↦ ih v (Fin.snoc V S)

/-- Isomorphism for the lifted backwards-direction interpretation preserving a leaf subset `X`. -/
noncomputable def backwardsDirectionWithColorIso {U : Type u} [Fintype U] [DecidableEq U]
    (L : LaminarSystem U) (X : Set U) :
    ExtIso (L.toExtStructure.withColors ![X])
      (backwardsDirectionInterpWithColor.apply
        (L.laminarTree.toExtStructure.withColors ![L.leafEmb '' X])) := by
  let cs : Fin 1 → Set L.laminarTree.toExtStructure.Univ := ![L.leafEmb '' X]
  let e : (L.toExtStructure.withColors ![X]).Univ ≃
      (backwardsDirectionInterpWithColor.apply
        (L.laminarTree.toExtStructure.withColors cs)).Univ :=
    { toFun := fun u ↦ ⟨L.leafEmb u,
        (realize_mapVocab_toAddColors L.laminarTree.toExtStructure cs
          leafTreeFormula ![L.leafEmb u] Fin.elim0).2
          ((realize_leafTreeFormula L.laminarTree _).2 (L.isLeaf_leafEmb u))⟩
      invFun := fun x ↦
        have hx : ∃ u : U, x.1 = L.leafEmb u := by
          have h := (realize_mapVocab_toAddColors L.laminarTree.toExtStructure cs
            leafTreeFormula ![x.1] Fin.elim0).1 x.2
          exact (L.isLeaf_laminarTree_iff x.1).1 ((realize_leafTreeFormula L.laminarTree x.1).1 h)
        hx.choose
      left_inv := fun u ↦ by
        have hspec :=
          ((L.isLeaf_laminarTree_iff (L.leafEmb u)).1 (L.isLeaf_leafEmb u)).choose_spec
        exact L.leafEmb.injective hspec.symm
      right_inv := fun x ↦ by
        apply Subtype.ext
        have h := (realize_mapVocab_toAddColors L.laminarTree.toExtStructure cs
          leafTreeFormula ![x.1] Fin.elim0).1 x.2
        exact ((L.isLeaf_laminarTree_iff x.1).1
          ((realize_leafTreeFormula L.laminarTree x.1).1 h)).choose_spec.symm }
  refine ⟨e, fun R xs ↦ ?_, fun P Xs ↦ ?_⟩
  · cases R with
    | old R => exact nomatch R
    | col i =>
      fin_cases i
      change L.leafEmb (xs 0) ∈ L.leafEmb '' X ↔ xs 0 ∈ X
      exact L.leafEmb.injective.mem_set_image
  · cases P
    change (setFromTreeFormula.mapVocab (VocabHom.toAddColors descVocab 1)).Realize
        (L.laminarTree.toExtStructure.withColors cs) Fin.elim0
        (fun i ↦ Subtype.val '' (e '' Xs i)) ↔
      ∃ F ∈ L.family, (F : Set U) = Xs 0
    refine (realize_mapVocab_toAddColors L.laminarTree.toExtStructure cs
      setFromTreeFormula Fin.elim0 (fun i ↦ Subtype.val '' (e '' Xs i))).trans ?_
    have hfun : (fun i : Fin 1 ↦ Subtype.val '' (e '' Xs i)) =
        (![L.leafEmb '' (Xs 0 : Set U)] : Fin 1 → Set L.laminarTree.toExtStructure.Univ) := by
      funext i
      fin_cases i
      ext v
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨u, hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨e u, ⟨u, hu, rfl⟩, rfl⟩
    have hgoal : setFromTreeFormula.Realize L.laminarTree.toExtStructure Fin.elim0
        (fun i : Fin 1 ↦ Subtype.val '' (e '' Xs i)) ↔
        setFromTreeFormula.Realize L.laminarTree.toExtStructure Fin.elim0
          ![L.leafEmb '' (Xs 0 : Set U)] :=
      Iff.of_eq (congrArg (setFromTreeFormula.Realize L.laminarTree.toExtStructure Fin.elim0) hfun)
    exact hgoal.trans (setFromTreeFormula_laminar_iff L (Xs 0))

end Papers.arxiv_2512_02617
end
