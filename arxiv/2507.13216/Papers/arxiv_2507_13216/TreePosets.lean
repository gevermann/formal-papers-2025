module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.TreeDefs

/-!
# Arborescent Poset Model for $\mathcal{N}$-Trees and $\mathcal{N}$-Forests

This module equips every $\mathcal{N}$-tree `NTree ν` and $\mathcal{N}$-forest `NForest ν`
with its canonical arborescent poset of vertices (`NTree.Vertex`, `NForest.Vertex`) realized as
valid tree-path addresses under prefix order, proves `IsArborescentPoset`, and establishes
vertex-sum formulas for forest weights, subtree weights, and membership in
$\mathcal{F}^+(\mathcal{N})$.

## Main declarations

- `IsArborescentPoset`: finite posets in which every element has a totally ordered down-set.
- `NTree.Vertex`, `NForest.Vertex`: canonical vertex posets with `PartialOrder`, `Fintype`,
  `DecidableEq`, `IsArborescentPoset`, `vertexSubtree`, `vertexLabel`, `subtreeWeight`,
  `directSuccs`, and `roots`.
- `NForest.weight_eq_sum_vertexLabel`, `NForest.absWeight_eq_sum_vertexLabel`,
  `NForest.subtreeWeight_eq_sum`, `NForest.fPlus_iff_forall_subtreeWeight`: vertex-sum formulas
  and characterization of $\mathcal{F}^+(\mathcal{N})$.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.2: `IsArborescentPoset`, `NTree.Vertex`, `NForest.Vertex`,
  `NForest.vertexSubtree`, `NForest.vertexLabel`, `NForest.subtreeWeight`, `NForest.roots`.
- §3.5: `NForest.fPlus_iff_forall_subtreeWeight`.
- Appendix A: `NForest.directSuccs`, `NForest.roots`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

/-- An arborescent poset is a finite poset in which every element has a totally ordered
principal down-set (equivalently, at most one direct predecessor). -/
def IsArborescentPoset (α : Type*) [PartialOrder α] : Prop :=
  Finite α ∧ ∀ x y z : α, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x

theorem isArborescentPoset_def (α : Type*) [PartialOrder α] :
    IsArborescentPoset α =
      (Finite α ∧ ∀ x y z : α, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x) := by rfl

theorem isArborescentPoset_iff {α : Type*} [PartialOrder α] :
    IsArborescentPoset α ↔
      Finite α ∧ ∀ x y z : α, x ≤ z → y ≤ z → x ≤ y ∨ y ≤ x := Iff.rfl

private lemma option_get_congr {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome) (h₂ : o₂.isSome) : o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

end

namespace NForest

public section

private lemma deg_ofList {ν : ℕ} (l : List (NTree ν)) :
    (⟨Multiset.ofList l⟩ : NForest ν).deg = l.length := by
  induction l with
  | nil => exact deg_one ν
  | cons T l ih =>
    have h : (⟨Multiset.ofList (T :: l)⟩ : NForest ν) =
        singleton T * ⟨Multiset.ofList l⟩ := by
      ext1; simp [trees_mul, trees_singleton]
    rw [h, deg_mul, deg_singleton, ih, List.length_cons, add_comm]

private lemma size_ofList {ν : ℕ} (l : List (NTree ν)) :
    (⟨Multiset.ofList l⟩ : NForest ν).size = (l.map NTree.size).sum := by
  induction l with
  | nil =>
    have h0 : (⟨Multiset.ofList ([] : List (NTree ν))⟩ : NForest ν) = 1 := rfl
    rw [h0, size_one]; rfl
  | cons T l ih =>
    have h : (⟨Multiset.ofList (T :: l)⟩ : NForest ν) =
        singleton T * ⟨Multiset.ofList l⟩ := by
      ext1; simp [trees_mul, trees_singleton]
    rw [h, size_mul, size_singleton, ih, List.map_cons, List.sum_cons]

private lemma weight_ofList {ν : ℕ} (l : List (NTree ν)) :
    (⟨Multiset.ofList l⟩ : NForest ν).weight = (l.map NTree.weight).sum := by
  induction l with
  | nil =>
    have h0 : (⟨Multiset.ofList ([] : List (NTree ν))⟩ : NForest ν) = 1 := rfl
    rw [h0, weight_one]; rfl
  | cons T l ih =>
    have h : (⟨Multiset.ofList (T :: l)⟩ : NForest ν) =
        singleton T * ⟨Multiset.ofList l⟩ := by
      ext1; simp [trees_mul, trees_singleton]
    rw [h, weight_mul, weight_singleton, ih, List.map_cons, List.sum_cons]

private lemma fPlus_ofList {ν : ℕ} (l : List (NTree ν)) :
    FPlus (⟨Multiset.ofList l⟩ : NForest ν) ↔ ∀ T ∈ l, FPlus (singleton T) := by
  induction l with
  | nil =>
    have h0 : (⟨Multiset.ofList ([] : List (NTree ν))⟩ : NForest ν) = 1 := rfl
    rw [h0]
    simp [fPlus_one]
  | cons T l ih =>
    have h : (⟨Multiset.ofList (T :: l)⟩ : NForest ν) =
        singleton T * ⟨Multiset.ofList l⟩ := by
      ext1; simp [trees_mul, trees_singleton]
    rw [h, fPlus_mul, ih]
    simp

@[simp]
theorem sortedTrees_length {ν : ℕ} (F : NForest ν) : F.sortedTrees.length = F.deg := by
  have h := deg_ofList F.sortedTrees
  have hF : (⟨Multiset.ofList F.sortedTrees⟩ : NForest ν) = F := by
    ext1; exact F.multiset_sortedTrees
  rw [hF] at h
  exact h.symm

theorem prod_singleton_sortedTrees {ν : ℕ} (F : NForest ν) :
    (∏ i : Fin F.sortedTrees.length, singleton (F.sortedTrees[i])) = F := by
  have hmul : ∀ l : List (NTree ν),
      (∏ i : Fin l.length, singleton (l[i])).trees = Multiset.ofList l := by
    intro l
    induction l with
    | nil => simp [trees_one]
    | cons T l ih =>
      have hsucc : (∏ i : Fin (T :: l).length, singleton ((T :: l)[i])) =
          singleton T * ∏ i : Fin l.length, singleton (l[i]) :=
        Fin.prod_univ_succ (fun i : Fin (l.length + 1) ↦ singleton ((T :: l)[i]))
      rw [hsucc, trees_mul, trees_singleton, ih]
      simp
  ext1
  rw [hmul F.sortedTrees, F.multiset_sortedTrees]

theorem weight_eq_sum_sortedTrees {ν : ℕ} (F : NForest ν) :
    F.weight = ∑ i : Fin F.sortedTrees.length, (F.sortedTrees[i]).weight := by
  have hF : (⟨Multiset.ofList F.sortedTrees⟩ : NForest ν) = F := by
    ext1; exact F.multiset_sortedTrees
  have hw := weight_ofList F.sortedTrees
  rw [hF] at hw
  rw [hw, Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp

theorem size_eq_sum_sortedTrees {ν : ℕ} (F : NForest ν) :
    F.size = ∑ i : Fin F.sortedTrees.length, (F.sortedTrees[i]).size := by
  have hF : (⟨Multiset.ofList F.sortedTrees⟩ : NForest ν) = F := by
    ext1; exact F.multiset_sortedTrees
  have hs := size_ofList F.sortedTrees
  rw [hF] at hs
  rw [hs, Fin.sum_univ_def]
  congr 1
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ by simp

theorem fPlus_iff_forall_sortedTrees {ν : ℕ} (F : NForest ν) :
    FPlus F ↔ ∀ i : Fin F.sortedTrees.length, FPlus (singleton (F.sortedTrees[i])) := by
  have hF : (⟨Multiset.ofList F.sortedTrees⟩ : NForest ν) = F := by
    ext1; exact F.multiset_sortedTrees
  have hp := fPlus_ofList F.sortedTrees
  rw [hF] at hp
  rw [hp]
  constructor
  · intro h i; exact h _ (List.getElem_mem i.2)
  · intro h T hT
    rcases List.mem_iff_getElem.mp hT with ⟨k, hk, rfl⟩
    exact h ⟨k, hk⟩

theorem absWeight_mem_le {ν : ℕ} {F : NForest ν} {T : NTree ν} (hT : T ∈ F.trees) :
    (singleton T).absWeight ≤ F.absWeight := by
  have htrees : F.trees = {T} + F.trees.erase T := (Multiset.cons_erase hT).symm
  have hmul : F = singleton T * ⟨F.trees.erase T⟩ := by
    ext1; simpa [trees_mul, trees_singleton] using htrees
  conv_rhs => rw [hmul]
  rw [absWeight_mul]
  exact Nat.le_add_right _ _

end

end NForest

namespace NTree

public section

/-- Descendant tree at child-index path `p` inside `T`, or `none` if `p` is out of bounds. -/
noncomputable def subtreeAt? {ν : ℕ} (T : NTree ν) : List ℕ → Option (NTree ν)
  | [] => some T
  | i :: p => (T.children.sortedTrees[i]?).bind fun U ↦ U.subtreeAt? p

@[simp]
theorem subtreeAt?_nil {ν : ℕ} (T : NTree ν) : T.subtreeAt? [] = some T := by rfl

theorem subtreeAt?_cons {ν : ℕ} (T : NTree ν) (i : ℕ) (p : List ℕ) :
    T.subtreeAt? (i :: p) = (T.children.sortedTrees[i]?).bind fun U ↦ U.subtreeAt? p := by rfl

theorem subtreeAt?_append {ν : ℕ} (T : NTree ν) (p q : List ℕ) :
    T.subtreeAt? (p ++ q) = (T.subtreeAt? p).bind fun U ↦ U.subtreeAt? q := by
  induction p generalizing T with
  | nil => rfl
  | cons i ps ih =>
    simp only [List.cons_append, subtreeAt?_cons]
    cases h : T.children.sortedTrees[i]? with
    | none => rfl
    | some U => exact ih U

theorem weight_eq {ν : ℕ} (T : NTree ν) :
    T.weight = (T.rootLabel : Fin ν → ℤ) +
      ∑ i : Fin T.children.sortedTrees.length, (T.children.sortedTrees[i]).weight := by
  conv_lhs => rw [← attach_rootLabel_children T, NForest.weight_attach]
  congr 1
  exact NForest.weight_eq_sum_sortedTrees T.children

theorem size_eq {ν : ℕ} (T : NTree ν) :
    T.size = 1 +
      ∑ i : Fin T.children.sortedTrees.length, (T.children.sortedTrees[i]).size := by
  conv_lhs => rw [← attach_rootLabel_children T, NForest.size_attach]
  congr 1
  exact NForest.size_eq_sum_sortedTrees T.children

theorem size_sortedChild_lt {ν : ℕ} (T : NTree ν)
    (i : Fin T.children.sortedTrees.length) :
    (T.children.sortedTrees[i]).size < T.size :=
  Nat.lt_of_le_of_lt
    (NForest.size_mem_le (T.children.mem_sortedTrees_iff.mp (List.getElem_mem i.2)))
    (NForest.size_children_lt T)

end

@[expose] public section

/-- Canonical vertex type of an `𝒩`-tree `T`, realized as valid child-index paths. -/
@[ext]
structure Vertex {ν : ℕ} (T : NTree ν) : Type where
  /-- Path of child indices from the root of `T`. -/
  path : List ℕ
  /-- Validity of `path` inside `T`. -/
  valid : (T.subtreeAt? path).isSome
  deriving DecidableEq

end

public section

instance instPartialOrderVertex {ν : ℕ} (T : NTree ν) : PartialOrder (Vertex T) where
  le u v := u.path <+: v.path
  le_refl u := List.prefix_refl u.path
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm u v h₁ h₂ := Vertex.ext (h₁.eq_of_length_le h₂.length_le)

theorem vertex_le_iff {ν : ℕ} {T : NTree ν} {u v : Vertex T} :
    u ≤ v ↔ u.path <+: v.path := by rfl

instance instDecidableLEVertex {ν : ℕ} (T : NTree ν) :
    DecidableRel (α := Vertex T) (· ≤ ·) :=
  fun u v ↦ inferInstanceAs (Decidable (u.path <+: v.path))

instance instDecidableLTVertex {ν : ℕ} (T : NTree ν) :
    DecidableRel (α := Vertex T) (· < ·) :=
  fun u v ↦ decidable_of_iff (u.path <+: v.path ∧ ¬ v.path <+: u.path) (by
    dsimp only; rw [lt_iff_le_not_ge, vertex_le_iff, vertex_le_iff])

/-- Root vertex of an `𝒩`-tree `T`. -/
def rootVertex {ν : ℕ} (T : NTree ν) : Vertex T :=
  ⟨[], by simp⟩

@[simp]
theorem path_rootVertex {ν : ℕ} (T : NTree ν) : (rootVertex T).path = [] := by rfl

theorem rootVertex_le {ν : ℕ} {T : NTree ν} (v : Vertex T) : T.rootVertex ≤ v :=
  List.nil_prefix

/-- Subtree of `T` rooted at vertex `v`. -/
noncomputable def vertexSubtree {ν : ℕ} {T : NTree ν} (v : Vertex T) : NTree ν :=
  (T.subtreeAt? v.path).get v.valid

theorem vertexSubtree_def {ν : ℕ} {T : NTree ν} (v : Vertex T) :
    vertexSubtree v = (T.subtreeAt? v.path).get v.valid := by rfl

/-- Decoration label `N_T(v) ∈ 𝒩` at vertex `v` of `T`. -/
noncomputable def vertexLabel {ν : ℕ} {T : NTree ν} (v : Vertex T) : NIndex ν :=
  (vertexSubtree v).rootLabel

theorem vertexLabel_def {ν : ℕ} {T : NTree ν} (v : Vertex T) :
    vertexLabel v = (vertexSubtree v).rootLabel := by rfl

/-- Weight `\hat{v} = ‖Tree(v, T)‖ ∈ ℤ^ν` of the subtree rooted at `v`. -/
noncomputable def subtreeWeight {ν : ℕ} {T : NTree ν} (v : Vertex T) : Fin ν → ℤ :=
  (vertexSubtree v).weight

theorem subtreeWeight_def {ν : ℕ} {T : NTree ν} (v : Vertex T) :
    subtreeWeight v = (vertexSubtree v).weight := by rfl

@[simp]
theorem vertexSubtree_rootVertex {ν : ℕ} (T : NTree ν) :
    vertexSubtree (rootVertex T) = T := by
  simp [vertexSubtree, rootVertex]

@[simp]
theorem vertexLabel_rootVertex {ν : ℕ} (T : NTree ν) :
    vertexLabel (rootVertex T) = T.rootLabel := by
  simp [vertexLabel]

@[simp]
theorem subtreeWeight_rootVertex {ν : ℕ} (T : NTree ν) :
    subtreeWeight (rootVertex T) = T.weight := by
  simp [subtreeWeight]

theorem valid_cons_iff {ν : ℕ} (T : NTree ν) (i : ℕ) (p : List ℕ) :
    (T.subtreeAt? (i :: p)).isSome ↔
      ∃ h : i < T.children.sortedTrees.length,
        ((T.children.sortedTrees[i]).subtreeAt? p).isSome := by
  rw [subtreeAt?_cons]
  cases h : T.children.sortedTrees[i]? with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro hi
    rw [List.getElem?_eq_getElem hi] at h
    cases h
  | some U =>
    have hi : i < T.children.sortedTrees.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem hi] at h
    have hU := Option.some.inj h
    subst hU
    simp only [Option.bind_some]
    exact ⟨fun hs ↦ ⟨hi, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

/-- Inductive decomposition of `NTree.Vertex T` into its root and child subtrees' vertices. -/
noncomputable def vertexEquiv {ν : ℕ} (T : NTree ν) :
    Vertex T ≃
      Unit ⊕ (i : Fin T.children.sortedTrees.length) × Vertex (T.children.sortedTrees[i])
  where
  toFun v :=
    match hp : v.path with
    | [] => Sum.inl ()
    | k :: q =>
      let h := (valid_cons_iff T k q).mp (hp ▸ v.valid)
      Sum.inr ⟨⟨k, h.1⟩, ⟨q, h.2⟩⟩
  invFun
    | Sum.inl () => T.rootVertex
    | Sum.inr ⟨i, w⟩ => ⟨i.1 :: w.path, (valid_cons_iff T i.1 w.path).mpr ⟨i.2, w.valid⟩⟩
  left_inv v := by
    rcases v with ⟨p, hp⟩
    cases p with
    | nil => ext; rfl
    | cons k q => ext; rfl
  right_inv x := by
    rcases x with ⟨⟩ | ⟨i, ⟨p, hp⟩⟩
    · rfl
    · rfl

theorem vertexSubtree_vertexEquiv_inr {ν : ℕ} (T : NTree ν)
    (i : Fin T.children.sortedTrees.length) (w : Vertex (T.children.sortedTrees[i])) :
    vertexSubtree ((vertexEquiv T).symm (Sum.inr ⟨i, w⟩)) = vertexSubtree w := by
  simp only [vertexEquiv, Equiv.coe_fn_symm_mk, vertexSubtree]
  have h : T.subtreeAt? (i.1 :: w.path) = (T.children.sortedTrees[i]).subtreeAt? w.path := by
    rw [subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some]
    rfl
  exact option_get_congr h _ _

@[simp]
theorem vertexEquiv_rootVertex {ν : ℕ} (T : NTree ν) :
    vertexEquiv T T.rootVertex = Sum.inl () := by rfl

theorem vertexEquiv_cons {ν : ℕ} (T : NTree ν) (k : ℕ) (q : List ℕ)
    (hp : (T.subtreeAt? (k :: q)).isSome) :
    let h := (valid_cons_iff T k q).mp hp
    vertexEquiv T ⟨k :: q, hp⟩ = Sum.inr ⟨⟨k, h.1⟩, ⟨q, h.2⟩⟩ := by rfl

theorem finite_vertex {ν : ℕ} (T : NTree ν) : Finite (Vertex T) := by
  have hfin : ∀ i : Fin T.children.sortedTrees.length,
      Finite (Vertex (T.children.sortedTrees[i])) := fun i ↦
    have : T.children.sortedTrees[i].size < T.size := size_sortedChild_lt T i
    finite_vertex (T.children.sortedTrees[i])
  exact Finite.of_equiv _ (vertexEquiv T).symm
termination_by T.size
decreasing_by exact size_sortedChild_lt T i

noncomputable instance instFintypeVertex {ν : ℕ} (T : NTree ν) : Fintype (Vertex T) :=
  @Fintype.ofFinite (Vertex T) (finite_vertex T)

@[simp]
theorem card_vertex {ν : ℕ} (T : NTree ν) : Fintype.card (Vertex T) = T.size := by
  rw [Fintype.card_congr (vertexEquiv T), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma, size_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : T.children.sortedTrees[i].size < T.size := size_sortedChild_lt T i
  exact card_vertex (T.children.sortedTrees[i])
termination_by T.size
decreasing_by exact size_sortedChild_lt T i

theorem isArborescentPoset_vertex {ν : ℕ} (T : NTree ν) : IsArborescentPoset (Vertex T) :=
  ⟨Fintype.finite inferInstance, fun _ _ _ hxz hyz ↦
    List.prefix_or_prefix_of_prefix hxz hyz⟩

/-- Direct successors of a vertex `v` in `T`. -/
noncomputable def directSuccs {ν : ℕ} {T : NTree ν} (v : Vertex T) : Finset (Vertex T) :=
  Finset.univ.filter fun w ↦ CovBy v w

theorem weight_eq_sum_vertexLabel {ν : ℕ} (T : NTree ν) :
    T.weight = ∑ v : Vertex T, (vertexLabel v : Fin ν → ℤ) := by
  rw [weight_eq T]
  symm
  rw [Fintype.sum_equiv (vertexEquiv T) _ (fun x ↦ match x with
    | Sum.inl () => (T.rootLabel : Fin ν → ℤ)
    | Sum.inr ⟨_, w⟩ => (vertexLabel w : Fin ν → ℤ)) (fun v ↦ ?_)]
  · rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : T.children.sortedTrees[i].size < T.size := size_sortedChild_lt T i
    exact (weight_eq_sum_vertexLabel (T.children.sortedTrees[i])).symm
  · rcases v with ⟨p, hp⟩
    cases p with
    | nil =>
      have hv : (⟨[], hp⟩ : Vertex T) = T.rootVertex := rfl
      rw [hv, vertexEquiv_rootVertex, vertexLabel_rootVertex]
    | cons k q =>
      have hk := (valid_cons_iff T k q).mp hp
      have hsub := vertexSubtree_vertexEquiv_inr T ⟨k, hk.1⟩ ⟨q, hk.2⟩
      rw [vertexEquiv_cons T k q hp]
      dsimp only
      rw [vertexLabel, vertexLabel]
      have heq : (⟨k :: q, hp⟩ : Vertex T) =
          (vertexEquiv T).symm (Sum.inr ⟨⟨k, hk.1⟩, ⟨q, hk.2⟩⟩) := by
        ext; rfl
      rw [heq, hsub]
termination_by T.size
decreasing_by exact size_sortedChild_lt T i

theorem fPlus_singleton_iff_forall_subtreeWeight {ν : ℕ} (T : NTree ν) :
    NForest.FPlus (NForest.singleton T) ↔
      ∀ v : Vertex T, IsNonlinIndex ν (subtreeWeight v) := by
  have hT : T = attach T.rootLabel T.children := (attach_rootLabel_children T).symm
  have hfp : NForest.FPlus (NForest.singleton T) ↔
      IsNonlinIndex ν T.weight ∧
        ∀ i : Fin T.children.sortedTrees.length,
          NForest.FPlus (NForest.singleton (T.children.sortedTrees[i])) := by
    conv_lhs => rw [hT]
    rw [NForest.fPlus_singleton_attach, NForest.fPlus_iff_forall_sortedTrees, and_comm]
    refine and_congr ?_ Iff.rfl
    have hw : (T.rootLabel : Fin ν → ℤ) + T.children.weight = T.weight := by
      rw [← NForest.weight_attach T.rootLabel T.children, ← hT]
    rw [hw]
  rw [hfp]
  constructor
  · rintro ⟨hw, hc⟩ v
    rcases v with ⟨p, hp⟩
    cases p with
    | nil =>
      have hv : (⟨[], hp⟩ : Vertex T) = T.rootVertex := rfl
      rw [hv, subtreeWeight_rootVertex]
      exact hw
    | cons k q =>
      have hk := (valid_cons_iff T k q).mp hp
      let idx : Fin T.children.sortedTrees.length := ⟨k, hk.1⟩
      have ih := (fPlus_singleton_iff_forall_subtreeWeight _).mp (hc idx) ⟨q, hk.2⟩
      have heq : (⟨k :: q, hp⟩ : Vertex T) =
          (vertexEquiv T).symm (Sum.inr ⟨idx, ⟨q, hk.2⟩⟩) := by ext; rfl
      rw [subtreeWeight, heq, vertexSubtree_vertexEquiv_inr T idx ⟨q, hk.2⟩]
      exact ih
  · intro hv
    refine ⟨by simpa [subtreeWeight] using hv T.rootVertex, fun i ↦ ?_⟩
    refine (fPlus_singleton_iff_forall_subtreeWeight _).mpr fun w ↦ ?_
    have hsub := vertexSubtree_vertexEquiv_inr T i w
    simpa [subtreeWeight, hsub] using hv ((vertexEquiv T).symm (Sum.inr ⟨i, w⟩))
termination_by T.size
decreasing_by all_goals exact size_sortedChild_lt T _

end

end NTree

namespace NForest

public section

/-- Subtree at path `i :: p` inside `F.sortedTrees`, or `none` if empty or out of bounds. -/
noncomputable def subtreeAt? {ν : ℕ} (F : NForest ν) : List ℕ → Option (NTree ν)
  | [] => none
  | i :: p => (F.sortedTrees[i]?).bind fun T ↦ T.subtreeAt? p

@[simp]
theorem subtreeAt?_nil {ν : ℕ} (F : NForest ν) : F.subtreeAt? [] = none := by rfl

theorem subtreeAt?_cons {ν : ℕ} (F : NForest ν) (i : ℕ) (p : List ℕ) :
    F.subtreeAt? (i :: p) = (F.sortedTrees[i]?).bind fun T ↦ T.subtreeAt? p := by rfl

theorem subtreeAt?_append {ν : ℕ} (F : NForest ν) {p : List ℕ} (hp : p ≠ []) (q : List ℕ) :
    F.subtreeAt? (p ++ q) = (F.subtreeAt? p).bind fun T ↦ T.subtreeAt? q := by
  cases p with
  | nil => exact absurd rfl hp
  | cons i ps =>
    simp only [List.cons_append, subtreeAt?_cons]
    cases h : F.sortedTrees[i]? with
    | none => rfl
    | some T =>
      simp only [Option.bind_some]
      exact T.subtreeAt?_append ps q

theorem subtreeAt?_attach_cons {ν : ℕ} (n : NIndex ν) (G : NForest ν) (i : ℕ) (p : List ℕ) :
    (NTree.attach n G).subtreeAt? (i :: p) = G.subtreeAt? (i :: p) := by
  rw [NTree.subtreeAt?_cons, NTree.children_attach, subtreeAt?_cons]

theorem subtreeAt?_singleton_zero {ν : ℕ} (T : NTree ν) (p : List ℕ) :
    (singleton T).subtreeAt? (0 :: p) = T.subtreeAt? p := by
  simp [subtreeAt?_cons]

end

@[expose] public section

/-- Canonical vertex type of an `𝒩`-forest `F`, realized as valid non-empty tree-path
addresses in `F.sortedTrees`. -/
@[ext]
structure Vertex {ν : ℕ} (F : NForest ν) : Type where
  /-- Path `treeIdx :: treePath` locating a vertex in `F.sortedTrees`. -/
  path : List ℕ
  /-- Validity of `path` inside `F`. -/
  valid : (F.subtreeAt? path).isSome
  deriving DecidableEq

end

public section

instance instPartialOrderVertex {ν : ℕ} (F : NForest ν) : PartialOrder (Vertex F) where
  le u v := u.path <+: v.path
  le_refl u := List.prefix_refl u.path
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  le_antisymm u v h₁ h₂ := Vertex.ext (h₁.eq_of_length_le h₂.length_le)

theorem vertex_le_iff {ν : ℕ} {F : NForest ν} {u v : Vertex F} :
    u ≤ v ↔ u.path <+: v.path := by rfl

instance instDecidableLEVertex {ν : ℕ} (F : NForest ν) :
    DecidableRel (α := Vertex F) (· ≤ ·) :=
  fun u v ↦ inferInstanceAs (Decidable (u.path <+: v.path))

instance instDecidableLTVertex {ν : ℕ} (F : NForest ν) :
    DecidableRel (α := Vertex F) (· < ·) :=
  fun u v ↦ decidable_of_iff (u.path <+: v.path ∧ ¬ v.path <+: u.path) (by
    dsimp only; rw [lt_iff_le_not_ge, vertex_le_iff, vertex_le_iff])

theorem valid_cons_iff {ν : ℕ} (F : NForest ν) (i : ℕ) (p : List ℕ) :
    (F.subtreeAt? (i :: p)).isSome ↔
      ∃ h : i < F.sortedTrees.length, ((F.sortedTrees[i]).subtreeAt? p).isSome := by
  rw [subtreeAt?_cons]
  cases h : F.sortedTrees[i]? with
  | none =>
    simp only [Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    intro hi
    rw [List.getElem?_eq_getElem hi] at h
    cases h
  | some T =>
    have hi : i < F.sortedTrees.length := (List.getElem?_eq_some_iff.mp h).1
    rw [List.getElem?_eq_getElem hi] at h
    have hT := Option.some.inj h
    subst hT
    simp only [Option.bind_some]
    exact ⟨fun hs ↦ ⟨hi, hs⟩, fun ⟨_, hs⟩ ↦ hs⟩

theorem vertex_path_ne_nil {ν : ℕ} {F : NForest ν} (σ : Vertex F) : σ.path ≠ [] := by
  intro h
  have := σ.valid
  simp [h] at this

/-- Decomposition of `NForest.Vertex F` across the sorted tree components of `F`. -/
noncomputable def vertexEquiv {ν : ℕ} (F : NForest ν) :
    Vertex F ≃ (i : Fin F.sortedTrees.length) × NTree.Vertex (F.sortedTrees[i]) where
  toFun σ :=
    match hp : σ.path with
    | [] => absurd hp (vertex_path_ne_nil σ)
    | k :: q =>
      let h := (valid_cons_iff F k q).mp (hp ▸ σ.valid)
      ⟨⟨k, h.1⟩, ⟨q, h.2⟩⟩
  invFun p := ⟨p.1.1 :: p.2.path, (valid_cons_iff F p.1.1 p.2.path).mpr ⟨p.1.2, p.2.valid⟩⟩
  left_inv σ := by
    rcases σ with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons k q => ext; rfl
  right_inv p := by
    rcases p with ⟨i, ⟨q, hq⟩⟩
    rfl

theorem vertexEquiv_cons {ν : ℕ} (F : NForest ν) (k : ℕ) (q : List ℕ)
    (hp : (F.subtreeAt? (k :: q)).isSome) :
    let h := (valid_cons_iff F k q).mp hp
    vertexEquiv F ⟨k :: q, hp⟩ = ⟨⟨k, h.1⟩, ⟨q, h.2⟩⟩ := by rfl

theorem finite_vertex {ν : ℕ} (F : NForest ν) : Finite (Vertex F) :=
  Finite.of_equiv _ (vertexEquiv F).symm

noncomputable instance instFintypeVertex {ν : ℕ} (F : NForest ν) : Fintype (Vertex F) :=
  @Fintype.ofFinite (Vertex F) (finite_vertex F)

@[simp]
theorem card_vertex {ν : ℕ} (F : NForest ν) : Fintype.card (Vertex F) = F.size := by
  rw [Fintype.card_congr (vertexEquiv F), Fintype.card_sigma, size_eq_sum_sortedTrees]
  exact Finset.sum_congr rfl fun i _ ↦ NTree.card_vertex _

theorem isArborescentPoset_vertex {ν : ℕ} (F : NForest ν) : IsArborescentPoset (Vertex F) :=
  ⟨Fintype.finite inferInstance, fun _ _ _ hxz hyz ↦
    List.prefix_or_prefix_of_prefix hxz hyz⟩

/-- Subtree `Tree(σ, F)` of `F` rooted at vertex `σ`. -/
noncomputable def vertexSubtree {ν : ℕ} {F : NForest ν} (σ : Vertex F) : NTree ν :=
  (F.subtreeAt? σ.path).get σ.valid

theorem vertexSubtree_def {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    vertexSubtree σ = (F.subtreeAt? σ.path).get σ.valid := by rfl

/-- Decoration label `N_F(σ) ∈ 𝒩` at vertex `σ` of `F`. -/
noncomputable def vertexLabel {ν : ℕ} {F : NForest ν} (σ : Vertex F) : NIndex ν :=
  (vertexSubtree σ).rootLabel

theorem vertexLabel_def {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    vertexLabel σ = (vertexSubtree σ).rootLabel := by rfl

/-- Weight `\hat{σ} = ‖Tree(σ, F)‖ ∈ ℤ^ν` of vertex `σ` in `F`. -/
noncomputable def subtreeWeight {ν : ℕ} {F : NForest ν} (σ : Vertex F) : Fin ν → ℤ :=
  (vertexSubtree σ).weight

theorem subtreeWeight_def {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    subtreeWeight σ = (vertexSubtree σ).weight := by rfl

/-- Root vertex corresponding to the `i`-th sorted tree component of `F`. -/
def rootVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length) : Vertex F :=
  ⟨[i.1], (valid_cons_iff F i.1 []).mpr ⟨i.2, by simp⟩⟩

@[simp]
theorem path_rootVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length) :
    (rootVertex F i).path = [i.1] := by rfl

theorem rootVertex_injective {ν : ℕ} (F : NForest ν) : Function.Injective (rootVertex F) := by
  intro i j h
  exact Fin.ext (List.cons.inj (congrArg Vertex.path h)).1

@[simp]
theorem vertexSubtree_rootVertex {ν : ℕ} (F : NForest ν) (i : Fin F.sortedTrees.length) :
    vertexSubtree (rootVertex F i) = F.sortedTrees[i] := by
  simp only [vertexSubtree, rootVertex, subtreeAt?_cons, List.getElem?_eq_getElem i.2,
    Option.bind_some, NTree.subtreeAt?_nil, Option.get_some]
  rfl

/-- Set of minimal elements (roots) `R_F` of `Vertex F`. -/
noncomputable def roots {ν : ℕ} (F : NForest ν) : Finset (Vertex F) :=
  Finset.univ.filter fun σ ↦ ∀ μ : Vertex F, μ ≤ σ → σ ≤ μ

theorem mem_roots_iff_isMin {ν : ℕ} {F : NForest ν} {σ : Vertex F} :
    σ ∈ F.roots ↔ IsMin σ := by
  simp [roots, IsMin]

theorem isMin_iff_path_length_eq_one {ν : ℕ} {F : NForest ν} {σ : Vertex F} :
    IsMin σ ↔ σ.path.length = 1 := by
  constructor
  · intro hmin
    rcases hp : σ.path with _ | ⟨k, q⟩
    · exact absurd hp (vertex_path_ne_nil σ)
    · have hk : k < F.sortedTrees.length := ((valid_cons_iff F k q).mp (hp ▸ σ.valid)).1
      let r := rootVertex F ⟨k, hk⟩
      have hr : r ≤ σ := by
        rw [vertex_le_iff, hp, path_rootVertex]
        exact ⟨q, rfl⟩
      have hsr := hmin hr
      rw [vertex_le_iff, hp, path_rootVertex] at hsr
      have hlen : (k :: q).length ≤ ([k] : List ℕ).length := hsr.length_le
      simp only [List.length_cons, List.length_nil] at hlen ⊢
      omega
  · intro hlen μ hμ
    rw [vertex_le_iff] at hμ ⊢
    have hne := vertex_path_ne_nil μ
    have hμlen : 1 ≤ μ.path.length := List.length_pos_of_ne_nil hne
    have hEq := hμ.eq_of_length_le (by omega)
    rw [hEq]

theorem mem_roots_iff_exists_rootVertex {ν : ℕ} {F : NForest ν} {σ : Vertex F} :
    σ ∈ F.roots ↔ ∃ i : Fin F.sortedTrees.length, σ = rootVertex F i := by
  rw [mem_roots_iff_isMin, isMin_iff_path_length_eq_one]
  constructor
  · intro hlen
    rcases hp : σ.path with _ | ⟨k, q⟩
    · exact absurd hp (vertex_path_ne_nil σ)
    · have hq : q = [] := by
        simp only [hp, List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst hq
      have hk : k < F.sortedTrees.length := ((valid_cons_iff F k []).mp (hp ▸ σ.valid)).1
      exact ⟨⟨k, hk⟩, Vertex.ext hp⟩
  · rintro ⟨i, rfl⟩
    simp

theorem roots_eq_image_rootVertex {ν : ℕ} (F : NForest ν) :
    F.roots = Finset.univ.image (rootVertex F) := by
  ext σ
  simp [mem_roots_iff_exists_rootVertex, eq_comm]

@[simp]
theorem roots_card {ν : ℕ} (F : NForest ν) : F.roots.card = F.deg := by
  rw [roots_eq_image_rootVertex, Finset.card_image_of_injective _ (rootVertex_injective F),
    Finset.card_univ, Fintype.card_fin, sortedTrees_length]

/-- Unique root vertex of a singleton forest `singleton T`. -/
def singletonRoot {ν : ℕ} (T : NTree ν) : Vertex (singleton T) :=
  rootVertex (singleton T) ⟨0, by simp⟩

@[simp]
theorem path_singletonRoot {ν : ℕ} (T : NTree ν) : (singletonRoot T).path = [0] := by rfl

@[simp]
theorem roots_singleton {ν : ℕ} (T : NTree ν) : (singleton T).roots = {singletonRoot T} := by
  ext σ
  rw [mem_roots_iff_exists_rootVertex, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    have hlen : (singleton T).sortedTrees.length = 1 := by simp
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by have := i.2; omega)
    rw [hi]; rfl
  · rintro rfl; exact ⟨⟨0, by simp⟩, rfl⟩

/-- Direct successors `S_F^+(σ)` of a vertex `σ` in `F`. -/
noncomputable def directSuccs {ν : ℕ} {F : NForest ν} (σ : Vertex F) : Finset (Vertex F) :=
  Finset.univ.filter fun μ ↦ CovBy σ μ

theorem mem_directSuccs_iff_covBy {ν : ℕ} {F : NForest ν} {σ μ : Vertex F} :
    μ ∈ directSuccs σ ↔ CovBy σ μ := by
  simp [directSuccs]

private lemma subtreeAt?_append_vertex {ν : ℕ} {F : NForest ν} (σ : Vertex F) (q : List ℕ) :
    F.subtreeAt? (σ.path ++ q) = (vertexSubtree σ).subtreeAt? q := by
  rw [F.subtreeAt?_append (vertex_path_ne_nil σ), ← Option.some_get σ.valid, Option.bind_some]
  rfl

theorem mem_directSuccs_iff_exists {ν : ℕ} {F : NForest ν} {σ μ : Vertex F} :
    μ ∈ directSuccs σ ↔
      ∃ k : Fin (vertexSubtree σ).children.sortedTrees.length, μ.path = σ.path ++ [k.1] := by
  rw [mem_directSuccs_iff_covBy]
  constructor
  · intro hcov
    have hpref : σ.path <+: μ.path := hcov.1.le
    rcases hpref with ⟨t, ht⟩
    cases t with
    | nil =>
      rw [List.append_nil] at ht
      exact absurd (Vertex.ext ht) (ne_of_lt hcov.1)
    | cons k q =>
      have hvalid : (F.subtreeAt? (σ.path ++ k :: q)).isSome := ht ▸ μ.valid
      rw [subtreeAt?_append_vertex] at hvalid
      have hk : k < (vertexSubtree σ).children.sortedTrees.length :=
        ((NTree.valid_cons_iff _ k q).mp hvalid).1
      have hk_valid : (F.subtreeAt? (σ.path ++ [k])).isSome := by
        rw [subtreeAt?_append_vertex]
        exact (NTree.valid_cons_iff _ k []).mpr ⟨hk, by simp⟩
      let τ : Vertex F := ⟨σ.path ++ [k], hk_valid⟩
      have hστ : σ < τ := by
        rw [lt_iff_le_not_ge, vertex_le_iff, vertex_le_iff]
        refine ⟨List.prefix_append _ _, fun hle ↦ ?_⟩
        have := hle.length_le; simp [τ] at this
      have hq : q = [] := by
        by_contra hqne
        have hτμ : τ < μ := by
          rw [lt_iff_le_not_ge, vertex_le_iff, vertex_le_iff]
          refine ⟨⟨q, by simp [τ, ← ht]⟩, fun hle ↦ ?_⟩
          have := hle.length_le
          have hqlen : 0 < q.length := List.length_pos_of_ne_nil hqne
          simp only [τ, ← ht, List.length_append, List.length_cons, List.length_nil] at this
          omega
        exact hcov.2 hστ hτμ
      subst hq
      exact ⟨⟨k, hk⟩, ht.symm⟩
  · rintro ⟨k, hpath⟩
    have hlt : σ < μ := by
      rw [lt_iff_le_not_ge, vertex_le_iff, vertex_le_iff, hpath]
      refine ⟨List.prefix_append _ _, fun hle ↦ ?_⟩
      have := hle.length_le; simp at this
    refine ⟨hlt, fun τ hστ hτμ ↦ ?_⟩
    have h1 : σ.path.length < τ.path.length := by
      rcases vertex_le_iff.mp hστ.le with ⟨t, ht⟩
      cases t with
      | nil => rw [List.append_nil] at ht; exact absurd (Vertex.ext ht) (ne_of_lt hστ)
      | cons _ _ => simp [← ht]
    have h2 : τ.path.length < μ.path.length := by
      rcases vertex_le_iff.mp hτμ.le with ⟨t, ht⟩
      cases t with
      | nil => rw [List.append_nil] at ht; exact absurd (Vertex.ext ht) (ne_of_lt hτμ)
      | cons _ _ => simp [← ht]
    rw [hpath, List.length_append, List.length_cons, List.length_nil] at h2
    omega

theorem directSuccs_card {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    (directSuccs σ).card = (vertexSubtree σ).children.deg := by
  have himg : directSuccs σ =
      Finset.univ.image fun k : Fin (vertexSubtree σ).children.sortedTrees.length ↦
        (⟨σ.path ++ [k.1], by
          rw [subtreeAt?_append_vertex]
          exact (NTree.valid_cons_iff _ k.1 []).mpr ⟨k.2, by simp⟩⟩ : Vertex F) := by
    ext μ
    rw [mem_directSuccs_iff_exists, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, Finset.mem_univ k, Vertex.ext hk.symm⟩
    · rintro ⟨k, _, rfl⟩
      exact ⟨k, rfl⟩
  rw [himg, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hpath := List.append_cancel_left (congrArg Vertex.path hab)
    exact Fin.ext (List.cons.inj hpath).1

theorem vertexSubtree_vertexEquiv_symm {ν : ℕ} (F : NForest ν)
    (i : Fin F.sortedTrees.length) (v : NTree.Vertex (F.sortedTrees[i])) :
    vertexSubtree ((vertexEquiv F).symm ⟨i, v⟩) = NTree.vertexSubtree v := by
  simp only [vertexEquiv, Equiv.coe_fn_symm_mk, vertexSubtree, NTree.vertexSubtree]
  have h : F.subtreeAt? (i.1 :: v.path) = (F.sortedTrees[i]).subtreeAt? v.path := by
    rw [subtreeAt?_cons, List.getElem?_eq_getElem i.2, Option.bind_some]
    rfl
  exact option_get_congr h _ _

/-- Order isomorphism between `NTree.Vertex (vertexSubtree σ)` and `{ μ // σ ≤ μ }`. -/
noncomputable def upperEquiv {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    NTree.Vertex (vertexSubtree σ) ≃o { μ : Vertex F // σ ≤ μ } where
  toFun v :=
    ⟨⟨σ.path ++ v.path, by rw [subtreeAt?_append_vertex]; exact v.valid⟩,
    List.prefix_append _ _⟩
  invFun μ :=
    ⟨μ.1.path.drop σ.path.length, by
      rcases μ.2 with ⟨t, ht⟩
      have ht' : μ.1.path.drop σ.path.length = t := by rw [← ht]; simp
      rw [ht']
      have hv := μ.1.valid
      rw [← ht, subtreeAt?_append_vertex] at hv
      exact hv⟩
  left_inv v := by ext; simp
  right_inv μ := by
    ext1; ext1
    rcases μ.2 with ⟨t, ht⟩
    simp [← ht]
  map_rel_iff' {u v} := by
    simp [Subtype.mk_le_mk, vertex_le_iff, NTree.vertex_le_iff]

theorem vertexLabel_upperEquiv {ν : ℕ} {F : NForest ν} (σ : Vertex F)
    (v : NTree.Vertex (vertexSubtree σ)) :
    vertexLabel ((upperEquiv σ v).1) = NTree.vertexLabel v := by
  simp only [upperEquiv, RelIso.coe_fn_mk, Equiv.coe_fn_mk, vertexLabel, NTree.vertexLabel]
  congr 1
  simp only [vertexSubtree, NTree.vertexSubtree]
  exact option_get_congr (subtreeAt?_append_vertex σ v.path) _ _

theorem weight_eq_sum_vertexLabel {ν : ℕ} (F : NForest ν) :
    F.weight = ∑ σ : Vertex F, (vertexLabel σ : Fin ν → ℤ) := by
  symm
  rw [Fintype.sum_equiv (vertexEquiv F) _
    (fun p ↦ (NTree.vertexLabel p.2 : Fin ν → ℤ)) (fun σ ↦ ?_)]
  · rw [Fintype.sum_sigma]
    have htrees : (∑ i : Fin F.sortedTrees.length,
        ∑ v : NTree.Vertex (F.sortedTrees[i]), (NTree.vertexLabel v : Fin ν → ℤ)) =
        ∑ i : Fin F.sortedTrees.length, (F.sortedTrees[i]).weight := by
      refine Finset.sum_congr rfl fun i _ ↦ (NTree.weight_eq_sum_vertexLabel _).symm
    rw [htrees, ← weight_eq_sum_sortedTrees F]
  · rcases σ with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons k q =>
      have h := (valid_cons_iff F k q).mp hp
      have hsub := vertexSubtree_vertexEquiv_symm F ⟨k, h.1⟩ ⟨q, h.2⟩
      have heq : (⟨k :: q, hp⟩ : Vertex F) =
          (vertexEquiv F).symm ⟨⟨k, h.1⟩, ⟨q, h.2⟩⟩ := by
        ext; rfl
      rw [vertexEquiv_cons F k q hp]
      dsimp only
      rw [vertexLabel, NTree.vertexLabel, heq, hsub]

theorem absWeight_eq_sum_vertexLabel {ν : ℕ} (F : NForest ν) :
    F.absWeight = ∑ σ : Vertex F, (vertexLabel σ).absWeight := by
  apply Int.ofNat.inj
  change (F.absWeight : ℤ) = ((∑ σ : Vertex F, (vertexLabel σ).absWeight : ℕ) : ℤ)
  rw [natCast_absWeight, weight_eq_sum_vertexLabel, vecSum_def]
  simp only [Nat.cast_sum, NIndex.natCast_absWeight, vecSum_def, Finset.sum_apply]
  rw [Finset.sum_comm]

theorem subtreeWeight_eq_sum {ν : ℕ} {F : NForest ν} (σ : Vertex F) :
    subtreeWeight σ = ∑ μ : Vertex F with σ ≤ μ, (vertexLabel μ : Fin ν → ℤ) := by
  rw [subtreeWeight, NTree.weight_eq_sum_vertexLabel (vertexSubtree σ)]
  rw [Fintype.sum_equiv (upperEquiv σ).toEquiv _
    (fun μ : { μ : Vertex F // σ ≤ μ } ↦ (vertexLabel μ.1 : Fin ν → ℤ))
    (fun v ↦ congrArg (fun n : NIndex ν ↦ (n : Fin ν → ℤ)) (vertexLabel_upperEquiv σ v).symm)]
  symm
  rw [← Finset.sum_coe_sort (Finset.univ.filter fun μ ↦ σ ≤ μ)]
  refine Fintype.sum_equiv
    { toFun := fun μ ↦ ⟨μ.1, (Finset.mem_filter.mp μ.2).2⟩
      invFun := fun μ ↦ ⟨μ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, μ.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    _ _ fun _ ↦ rfl

theorem fPlus_iff_forall_subtreeWeight {ν : ℕ} {F : NForest ν} :
    FPlus F ↔ ∀ σ : Vertex F, IsNonlinIndex ν (subtreeWeight σ) := by
  rw [fPlus_iff_forall_sortedTrees]
  constructor
  · intro h σ
    rcases σ with ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons k q =>
      have hk := (valid_cons_iff F k q).mp hp
      have hnl := (NTree.fPlus_singleton_iff_forall_subtreeWeight _).mp (h ⟨k, hk.1⟩) ⟨q, hk.2⟩
      have hsub := vertexSubtree_vertexEquiv_symm F ⟨k, hk.1⟩ ⟨q, hk.2⟩
      dsimp only [vertexEquiv, Equiv.coe_fn_symm_mk] at hsub
      simpa [subtreeWeight, NTree.subtreeWeight, hsub] using hnl
  · intro h i
    refine (NTree.fPlus_singleton_iff_forall_subtreeWeight _).mpr fun v ↦ ?_
    have hsub := vertexSubtree_vertexEquiv_symm F i v
    simpa [subtreeWeight, NTree.subtreeWeight, hsub] using h ((vertexEquiv F).symm ⟨i, v⟩)

end

end NForest

end Papers.arxiv_2507_13216
