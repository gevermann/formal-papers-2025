module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loic Foissy, Xiao-Song Peng, Yunzhou Xie,
   Yi Zhang, "Moerdijk Hopf algebras of decorated rooted forests: an operated algebra approach",
   arXiv:2508.18658 (v1), https://arxiv.org/abs/2508.18658. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2508_18658.DecoratedForests

/-!
# Induced Subforests and Depth-First Vertex Decorations

This module formalizes in Lean with standard axioms the depth-first pre-order vertex decorations
`forestVertexDecor`, the `X`-leaf vertex sets $V_X(F)$ (`xVertices`, `card_xVertices`), the
induced subforest construction $F_I$ (`inducedSubforest`) for vertex subsets $I \subseteq V(F)$,
and the canonical strictly monotone vertex embeddings `subforestVertexEmb` ($\iota_I$).

## Main declarations

- `Papers.«arxiv-2508.18658».forestVertexDecor`, `xVertices`, `card_xVertices`: depth-first vertex
  decorations in `X ⊕ Ω` and $X$-leaf vertex subsets $V_X(F)$ with $|V_X(F)| = d_X(F)$.
- `Papers.«arxiv-2508.18658».graftEmb`, `mulLeftEmb`, `mulRightEmb`: structural vertex embeddings
  for grafting and concatenation of decorated forests.
- `Papers.«arxiv-2508.18658».inducedSubforest`, `weight_inducedSubforest`,
  `inducedSubforest_eq_one_iff`, `subforestVertexEmb`, `IsLeafVertex`,
  `isLeafVertex_inducedSubforest`, `card_finset_fin_weight`,
  `not_injective_inducedSubforest_graft_leafX_mul`,
  `card_image_inducedSubforest_graft_leafX_mul_lt`,
  `counterexample_remark_distinct_inducedSubforests`: induced subforests $F_I$, weight identity
  $|V(F_I)| = |I|$, strictly monotone vertex embeddings $\iota_I : V(F_I) \hookrightarrow_o
  V(F)$, leaf preservation, subset cardinality $2^{|V(F)|}$, and distinct-subforest counterexample.

## Source correspondence

- `MHopfalgebra-26Aug26.tex` (`arXiv:2508.18658v1`):
  - Section 2.4, Remark 2.12(a)–(c) (lines 1047–1068, 1136): `forestVertexDecor`, `xVertices`,
    `card_xVertices`, `inducedSubforest`, `IsLeafVertex`, `isLeafVertex_inducedSubforest`,
    `card_finset_fin_weight`, `not_injective_inducedSubforest_graft_leafX_mul`,
    `card_image_inducedSubforest_graft_leafX_mul_lt`,
    `counterexample_remark_distinct_inducedSubforests`, `inducedSubforest_empty`,
    `inducedSubforest_univ`, `weight_inducedSubforest`, `inducedSubforest_eq_one_iff`,
    `subforestVertexEmb`.

## Formalization notes

- Remark 2.12(b) (`MHopfalgebra-26Aug26.tex:1064`, `arXiv:2508.18658v1`) writes *"Since there are
  $2^{|V(F)|}$ subsets of $T_0$, there are $2^{|V(F)|}$ induced forests of $T$."* In addition to the
  variable-name typos ($T_0, T$ for $V(F), F$), `2 ^ F.weight` counts subsets
  `I : Finset (Fin F.weight)` (`card_finset_fin_weight`), whereas distinct induced subforests
  typically number strictly fewer than `2 ^ F.weight`
  (`not_injective_inducedSubforest_graft_leafX_mul`,
  `card_image_inducedSubforest_graft_leafX_mul_lt`, and
  `counterexample_remark_distinct_inducedSubforests` with `6 < 8 = 2 ^ 3`).
-/

public section

namespace Papers.arxiv_2508_18658

section InducedSubforests

variable {X Ω : Type*}

mutual
  /-- Ordered list of vertex decorations of a decorated planar rooted tree in depth-first
  pre-order. -/
  def treeDecorList : DecoratedTree X Ω → List (X ⊕ Ω)
    | .leafX x => [.inl x]
    | .nodeΩ ω cs => .inr ω :: forestDecorList cs

  /-- Ordered list of vertex decorations across a list of decorated planar rooted trees. -/
  def forestDecorList : List (DecoratedTree X Ω) → List (X ⊕ Ω)
    | [] => []
    | T :: ts => treeDecorList T ++ forestDecorList ts
end

private lemma forestDecorList_append (l₁ l₂ : List (DecoratedTree X Ω)) :
    forestDecorList (l₁ ++ l₂) = forestDecorList l₁ ++ forestDecorList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons T ts ih => simp [forestDecorList, ih, List.append_assoc]

mutual
  private theorem length_treeDecorList : ∀ T : DecoratedTree X Ω,
      (treeDecorList T).length = T.weight
    | .leafX _ => rfl
    | .nodeΩ _ cs => by
      rw [treeDecorList, List.length_cons, DecoratedTree.weight_nodeΩ, length_forestDecorList cs]

  private theorem length_forestDecorList : ∀ cs : List (DecoratedTree X Ω),
      (forestDecorList cs).length = (cs.map DecoratedTree.weight).sum
    | [] => rfl
    | T :: ts => by
      rw [forestDecorList, List.length_append, List.map_cons, List.sum_cons,
        length_treeDecorList T, length_forestDecorList ts]
end

private lemma length_forestDecorList_toList (F : DecoratedForest X Ω) :
    (forestDecorList F.toList).length = F.weight :=
  length_forestDecorList F.toList

private theorem toList_leafXForest (x : X) :
    (leafXForest (Ω := Ω) x).toList = [.leafX x] := by
  rw [leafXForest_def, DecoratedForest.toList_ofTree]

private theorem toList_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (graftForest ω F).toList = [.nodeΩ ω F.toList] := by
  rw [graftForest_def, DecoratedForest.toList_ofTree]

/-- Decoration of the `v`-th vertex of `F` in depth-first pre-order (`v_1 ≤_{h,r} … ≤_{h,r}
v_{|V(F)|}`), valued in `X ⊕ Ω`. -/
@[expose] def forestVertexDecor (F : DecoratedForest X Ω) (v : Fin F.weight) : X ⊕ Ω :=
  (forestDecorList F.toList)[v.1]'(by rw [length_forestDecorList_toList]; exact v.2)

/-- Definitional unfolding of `forestVertexDecor`. -/
theorem forestVertexDecor_def (F : DecoratedForest X Ω) (v : Fin F.weight) :
    forestVertexDecor F v =
      (forestDecorList F.toList)[v.1]'(by rw [length_forestDecorList_toList]; exact v.2) := rfl

private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    l₁[i]'h₁ = l₂[i]'h₂ := by
  subst hl; rfl

@[simp, grind =]
theorem forestVertexDecor_leafXForest (x : X) (v : Fin (leafXForest (Ω := Ω) x).weight) :
    forestVertexDecor (leafXForest (Ω := Ω) x) v = .inl x := by
  have hv : v.1 = 0 := by have := v.2; simp at this; omega
  rw [forestVertexDecor_def,
    list_getElem_congr (congrArg forestDecorList (toList_leafXForest x)) _
      (by simp [forestDecorList, treeDecorList, hv])]
  simp [forestDecorList, treeDecorList, hv]

@[simp, grind =]
theorem forestVertexDecor_graftForest_zero (ω : Ω) (F : DecoratedForest X Ω) :
    forestVertexDecor (graftForest ω F) ⟨0, by simp⟩ = .inr ω := by
  rw [forestVertexDecor_def,
    list_getElem_congr (congrArg forestDecorList (toList_graftForest ω F)) _
      (by simp [forestDecorList, treeDecorList])]
  simp [forestDecorList, treeDecorList]

@[simp, grind =]
theorem forestVertexDecor_graftForest_succ (ω : Ω) (F : DecoratedForest X Ω) (v : Fin F.weight) :
    forestVertexDecor (graftForest ω F) ⟨v.1 + 1, by simp [v.2]⟩ = forestVertexDecor F v := by
  have hv' : v.1 + 1 < (forestDecorList [DecoratedTree.nodeΩ ω F.toList]).length := by
    simp [forestDecorList, treeDecorList, length_forestDecorList_toList, v.2]
  rw [forestVertexDecor_def, forestVertexDecor_def,
    list_getElem_congr (congrArg forestDecorList (toList_graftForest ω F)) _ hv']
  simp [forestDecorList, treeDecorList]

@[simp]
theorem forestVertexDecor_mul_left (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₁.weight) :
    forestVertexDecor (F₁ * F₂) ⟨v.1, by simp; omega⟩ = forestVertexDecor F₁ v := by
  have hlt : v.1 < (forestDecorList F₁.toList).length := by
    rw [length_forestDecorList_toList]; exact v.2
  simp only [forestVertexDecor_def, DecoratedForest.toList_mul, forestDecorList_append]
  exact List.getElem_append_left hlt

@[simp]
theorem forestVertexDecor_mul_right (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₂.weight) :
    forestVertexDecor (F₁ * F₂) ⟨F₁.weight + v.1, by simp⟩ = forestVertexDecor F₂ v := by
  have hle : (forestDecorList F₁.toList).length ≤ F₁.weight + v.1 := by
    rw [length_forestDecorList_toList]; omega
  simp only [forestVertexDecor_def, DecoratedForest.toList_mul, forestDecorList_append]
  rw [List.getElem_append_right hle]
  congr 1
  rw [length_forestDecorList_toList]
  omega

/-- Subset $V_X(F) \subseteq V(F)$ of vertices decorated by elements of `X`. -/
@[expose] def xVertices (F : DecoratedForest X Ω) : Finset (Fin F.weight) :=
  Finset.univ.filter (fun v ↦ (forestVertexDecor F v).isLeft)

/-- Definitional unfolding of `xVertices`. -/
theorem xVertices_def (F : DecoratedForest X Ω) :
    xVertices F = Finset.univ.filter (fun v ↦ (forestVertexDecor F v).isLeft) := rfl

@[simp, grind =]
theorem mem_xVertices_iff {F : DecoratedForest X Ω} {v : Fin F.weight} :
    v ∈ xVertices F ↔ (forestVertexDecor F v).isLeft = true := by
  simp [xVertices_def]

/-- The root vertex `0` of `graftForest ω F` carries an `Ω`-decoration and is not in
`xVertices`. -/
theorem zero_notMem_xVertices_graftForest (ω : Ω) (F : DecoratedForest X Ω) :
    (⟨0, by simp⟩ : Fin (graftForest ω F).weight) ∉ xVertices (graftForest ω F) := by
  simp

/-- Canonical depth-first vertex embedding `Fin G.weight ↪ Fin (graftForest ω G).weight` sending
`v ↦ v + 1`. -/
@[expose] def graftEmb (ω : Ω) (G : DecoratedForest X Ω) :
    Fin G.weight ↪ Fin (graftForest ω G).weight where
  toFun v := ⟨v.1 + 1, by simp [v.2]⟩
  inj' u v h := Fin.ext (Nat.succ.inj (congrArg Fin.val h))

@[simp]
theorem graftEmb_apply (ω : Ω) (G : DecoratedForest X Ω) (v : Fin G.weight) :
    graftEmb ω G v = ⟨v.1 + 1, by simp [v.2]⟩ := rfl

/-- Canonical left vertex embedding `Fin F₁.weight ↪ Fin (F₁ * F₂).weight`. -/
@[expose] def mulLeftEmb (F₁ F₂ : DecoratedForest X Ω) :
    Fin F₁.weight ↪ Fin (F₁ * F₂).weight where
  toFun v := ⟨v.1, by simp; omega⟩
  inj' u v h := Fin.ext (congrArg (Fin.val : Fin (F₁ * F₂).weight → ℕ) h)

@[simp]
theorem mulLeftEmb_apply (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₁.weight) :
    mulLeftEmb F₁ F₂ v = ⟨v.1, by simp; omega⟩ := rfl

/-- Canonical right vertex embedding `Fin F₂.weight ↪ Fin (F₁ * F₂).weight` sending
`v ↦ F₁.weight + v`. -/
@[expose] def mulRightEmb (F₁ F₂ : DecoratedForest X Ω) :
    Fin F₂.weight ↪ Fin (F₁ * F₂).weight where
  toFun v := ⟨F₁.weight + v.1, by simp⟩
  inj' u v h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

@[simp]
theorem mulRightEmb_apply (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₂.weight) :
    mulRightEmb F₁ F₂ v = ⟨F₁.weight + v.1, by simp⟩ := rfl

/-- Disjointness of ranges of `mulLeftEmb` and `mulRightEmb` on subsets `A` and `B`. -/
theorem disjoint_map_mulLeftEmb_mulRightEmb {F₁ F₂ : DecoratedForest X Ω}
    (A : Finset (Fin F₁.weight)) (B : Finset (Fin F₂.weight)) :
    Disjoint (A.map (mulLeftEmb F₁ F₂)) (B.map (mulRightEmb F₁ F₂)) := by
  rw [Finset.disjoint_left]
  rintro _ hw₁ hw₂
  rcases Finset.mem_map.mp hw₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_map.mp hw₂ with ⟨v, _, hv⟩
  have hval : F₁.weight + v.1 = u.1 := congrArg Fin.val hv
  have hu2 := u.2; omega

/-- The cardinality $|V_X(F)|$ of `xVertices F` equals the number $d_X(F)$ of `X`-leaves of `F`. -/
@[simp, grind =]
theorem card_xVertices (F : DecoratedForest X Ω) : (xVertices F).card = F.numXLeaves := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    have hempty : (xVertices (1 : DecoratedForest X Ω)) = ∅ := by
      ext v; exact Fin.elim0 v
    rw [hempty, Finset.card_empty, DecoratedForest.numXLeaves_one]
  | leafX x =>
    have huniv : xVertices (leafXForest (Ω := Ω) x) = Finset.univ := by
      ext v; simp
    rw [huniv, Finset.card_univ, Fintype.card_fin, DecoratedForest.weight_leafXForest,
      DecoratedForest.numXLeaves_leafXForest]
  | graft ω G ih =>
    let emb := graftEmb (X := X) ω G
    have hmap : xVertices (graftForest ω G) = (xVertices G).map emb := by
      ext ⟨k, hk⟩
      cases k with
      | zero =>
        simp only [mem_xVertices_iff, forestVertexDecor_graftForest_zero, Sum.isLeft_inr,
          Bool.false_eq_true, Finset.mem_map, false_iff]
        rintro ⟨v, _, hv⟩
        exact Nat.succ_ne_zero v.1 (congrArg Fin.val hv)
      | succ k =>
        have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
        have hk_eq : (⟨k + 1, hk⟩ : Fin (graftForest ω G).weight) = emb ⟨k, hkG⟩ := rfl
        rw [hk_eq, mem_xVertices_iff, Finset.mem_map]
        rw [show forestVertexDecor (graftForest ω G) (emb ⟨k, hkG⟩) =
            forestVertexDecor G ⟨k, hkG⟩ from forestVertexDecor_graftForest_succ ω G ⟨k, hkG⟩]
        refine ⟨fun h ↦ ⟨⟨k, hkG⟩, mem_xVertices_iff.mpr h, rfl⟩, ?_⟩
        rintro ⟨v, hv, hveq⟩
        exact emb.injective hveq ▸ mem_xVertices_iff.mp hv
    rw [hmap, Finset.card_map, ih, DecoratedForest.numXLeaves_graftForest]
  | mul F₁ F₂ ih₁ ih₂ =>
    let emb₁ := mulLeftEmb F₁ F₂
    let emb₂ := mulRightEmb F₁ F₂
    have hunion : xVertices (F₁ * F₂) = (xVertices F₁).map emb₁ ∪ (xVertices F₂).map emb₂ := by
      ext ⟨k, hk⟩
      by_cases hk₁ : k < F₁.weight
      · have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₁ ⟨k, hk₁⟩ := rfl
        rw [hk_eq, mem_xVertices_iff]
        rw [show forestVertexDecor (F₁ * F₂) (emb₁ ⟨k, hk₁⟩) = forestVertexDecor F₁ ⟨k, hk₁⟩ from
          forestVertexDecor_mul_left F₁ F₂ ⟨k, hk₁⟩]
        rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
        refine ⟨fun h ↦ Or.inl ⟨⟨k, hk₁⟩, mem_xVertices_iff.mpr h, rfl⟩, ?_⟩
        rintro (⟨u, hu, hueq⟩ | ⟨v, _, hveq⟩)
        · exact emb₁.injective hueq ▸ mem_xVertices_iff.mp hu
        · have hval : F₁.weight + v.1 = k := congrArg Fin.val hveq; omega
      · have hk₂ : k - F₁.weight < F₂.weight := by rw [DecoratedForest.weight_mul] at hk; omega
        have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₂ ⟨k - F₁.weight, hk₂⟩ := by
          ext; change k = F₁.weight + (k - F₁.weight); omega
        rw [hk_eq, mem_xVertices_iff]
        rw [show forestVertexDecor (F₁ * F₂) (emb₂ ⟨k - F₁.weight, hk₂⟩) =
            forestVertexDecor F₂ ⟨k - F₁.weight, hk₂⟩ from
          forestVertexDecor_mul_right F₁ F₂ ⟨k - F₁.weight, hk₂⟩]
        rw [Finset.mem_union, Finset.mem_map, Finset.mem_map]
        refine ⟨fun h ↦ Or.inr ⟨⟨k - F₁.weight, hk₂⟩, mem_xVertices_iff.mpr h, rfl⟩, ?_⟩
        rintro (⟨u, _, hueq⟩ | ⟨v, hv, hveq⟩)
        · have hval : u.1 = F₁.weight + (k - F₁.weight) := congrArg Fin.val hueq
          have hu2 := u.2; omega
        · exact emb₂.injective hveq ▸ mem_xVertices_iff.mp hv
    rw [hunion, Finset.card_union_of_disjoint
        (disjoint_map_mulLeftEmb_mulRightEmb (xVertices F₁) (xVertices F₂)),
      Finset.card_map, Finset.card_map, ih₁, ih₂, DecoratedForest.numXLeaves_mul]

mutual
  /-- Helper recursive induced subforest on a decorated tree given a boolean vertex selector. -/
  def inducedSubtreePred : (T : DecoratedTree X Ω) → (Fin T.weight → Bool) →
      DecoratedForest X Ω
    | .leafX x, p => if p ⟨0, by simp⟩ then leafXForest x else 1
    | .nodeΩ ω cs, p =>
      let G := inducedSublistPred cs
        (fun i hi ↦ p ⟨i + 1, by rw [DecoratedTree.weight_nodeΩ]; omega⟩)
      if p ⟨0, by simp⟩ then graftForest ω G else G

  /-- Helper recursive induced subforest on a list of decorated trees. -/
  def inducedSublistPred : (cs : List (DecoratedTree X Ω)) →
      ((i : ℕ) → i < (cs.map DecoratedTree.weight).sum → Bool) → DecoratedForest X Ω
    | [], _ => 1
    | T :: ts, p =>
      inducedSubtreePred T
        (fun v ↦ p v.1 (by simp only [List.map_cons, List.sum_cons]; omega)) *
      inducedSublistPred ts
        (fun i hi ↦ p (T.weight + i) (by simp only [List.map_cons, List.sum_cons]; omega))
end

/-- Boolean-predicate presentation of the induced subforest of `F : DecoratedForest X Ω`. -/
def inducedSubforestPred (F : DecoratedForest X Ω) (p : Fin F.weight → Bool) :
    DecoratedForest X Ω :=
  inducedSublistPred F.toList (fun i hi ↦ p ⟨i, hi⟩)

/-- Induced subforest $F_I \in \mathcal{F}(X, \Omega)$ of a decorated planar rooted forest `F` on a
vertex subset `I : Finset (Fin F.weight)`. -/
@[expose] def inducedSubforest (F : DecoratedForest X Ω) (I : Finset (Fin F.weight)) :
    DecoratedForest X Ω :=
  inducedSubforestPred F (fun v ↦ decide (v ∈ I))

/-- Definitional unfolding of `inducedSubforest`. -/
theorem inducedSubforest_def (F : DecoratedForest X Ω) (I : Finset (Fin F.weight)) :
    inducedSubforest F I = inducedSubforestPred F (fun v ↦ decide (v ∈ I)) := rfl

private lemma inducedSublistPred_congr (cs : List (DecoratedTree X Ω))
    {p q : (i : ℕ) → i < (cs.map DecoratedTree.weight).sum → Bool}
    (hpq : ∀ i hi, p i hi = q i hi) :
    inducedSublistPred cs p = inducedSublistPred cs q := by
  congr
  funext i hi
  exact hpq i hi

private lemma inducedSublistPred_eq_of_toList {l₁ l₂ : List (DecoratedTree X Ω)} (hl : l₁ = l₂)
    (p : (i : ℕ) → i < (l₁.map DecoratedTree.weight).sum → Bool)
    (q : (i : ℕ) → i < (l₂.map DecoratedTree.weight).sum → Bool)
    (hpq : ∀ i h₁ h₂, p i h₁ = q i h₂) :
    inducedSublistPred l₁ p = inducedSublistPred l₂ q := by
  subst hl; exact inducedSublistPred_congr l₁ fun i hi ↦ hpq i hi hi

private lemma inducedSubforestPred_one (p : Fin (1 : DecoratedForest X Ω).weight → Bool) :
    inducedSubforestPred 1 p = 1 := rfl

private lemma inducedSubforestPred_leafXForest (x : X)
    (p : Fin (leafXForest (Ω := Ω) x).weight → Bool) :
    inducedSubforestPred (leafXForest x) p =
      if p ⟨0, by simp⟩ then leafXForest x else 1 := by
  have hlen : ([DecoratedTree.leafX (Ω := Ω) x].map DecoratedTree.weight).sum =
      (leafXForest (X := X) (Ω := Ω) x).weight := by
    rw [← toList_leafXForest x, ← DecoratedForest.weight_def]
  rw [inducedSubforestPred, inducedSublistPred_eq_of_toList (toList_leafXForest x) _
    (fun i hi ↦ p ⟨i, lt_of_lt_of_eq hi hlen⟩) (fun _ _ _ ↦ rfl)]
  simp only [inducedSublistPred, inducedSubtreePred, mul_one]

private lemma inducedSubforestPred_graftForest (ω : Ω) (F : DecoratedForest X Ω)
    (p : Fin (graftForest ω F).weight → Bool) :
    inducedSubforestPred (graftForest ω F) p =
      if p ⟨0, by simp⟩ then
        graftForest ω (inducedSubforestPred F (fun v ↦ p ⟨v.1 + 1, by simp [v.2]⟩))
      else
        inducedSubforestPred F (fun v ↦ p ⟨v.1 + 1, by simp [v.2]⟩) := by
  have hlen : ([DecoratedTree.nodeΩ ω F.toList].map DecoratedTree.weight).sum =
      (graftForest ω F).weight := by
    rw [← toList_graftForest ω F, ← DecoratedForest.weight_def]
  rw [inducedSubforestPred, inducedSublistPred_eq_of_toList (toList_graftForest ω F) _
    (fun i hi ↦ p ⟨i, lt_of_lt_of_eq hi hlen⟩) (fun _ _ _ ↦ rfl)]
  simp only [inducedSublistPred, inducedSubtreePred, mul_one]
  rfl

private lemma inducedSublistPred_append (l₁ l₂ : List (DecoratedTree X Ω))
    (p : (i : ℕ) → i < ((l₁ ++ l₂).map DecoratedTree.weight).sum → Bool) :
    inducedSublistPred (l₁ ++ l₂) p =
      inducedSublistPred l₁
        (fun i hi ↦ p i (by simp only [List.map_append, List.sum_append]; omega)) *
      inducedSublistPred l₂
        (fun i hi ↦ p ((l₁.map DecoratedTree.weight).sum + i)
          (by simp only [List.map_append, List.sum_append]; omega)) := by
  induction l₁ with
  | nil =>
    change inducedSublistPred l₂ (fun i hi ↦ p i _) =
      1 * inducedSublistPred l₂ (fun i hi ↦ p (0 + i) _)
    rw [one_mul]
    exact inducedSublistPred_congr l₂ fun i hi ↦ by congr 1; exact (Nat.zero_add i).symm
  | cons T ts ih =>
    simp only [List.cons_append, inducedSublistPred]
    rw [ih, mul_assoc]
    congr 2
    exact inducedSublistPred_congr l₂ fun i hi ↦ by
      congr 1
      simp [Nat.add_assoc]

private lemma inducedSubforestPred_mul (F₁ F₂ : DecoratedForest X Ω)
    (p : Fin (F₁ * F₂).weight → Bool) :
    inducedSubforestPred (F₁ * F₂) p =
      inducedSubforestPred F₁ (fun v ↦ p ⟨v.1, by simp; omega⟩) *
        inducedSubforestPred F₂ (fun v ↦ p ⟨F₁.weight + v.1, by simp⟩) := by
  simp only [inducedSubforestPred, DecoratedForest.toList_mul]
  exact inducedSublistPred_append F₁.toList F₂.toList _

@[simp, grind =]
theorem inducedSubforest_one (I : Finset (Fin (1 : DecoratedForest X Ω).weight)) :
    inducedSubforest 1 I = 1 := by
  rw [inducedSubforest_def, inducedSubforestPred_one]

@[simp, grind =]
theorem inducedSubforest_leafXForest (x : X)
    (I : Finset (Fin (leafXForest (Ω := Ω) x).weight)) :
    inducedSubforest (leafXForest x) I =
      if (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I then leafXForest x else 1 := by
  rw [inducedSubforest_def, inducedSubforestPred_leafXForest]
  simp

theorem inducedSubforest_leafXForest_pos (x : X)
    (I : Finset (Fin (leafXForest (Ω := Ω) x).weight))
    (h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I) :
    inducedSubforest (leafXForest x) I = leafXForest x := by
  rw [inducedSubforest_leafXForest, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

theorem inducedSubforest_leafXForest_neg (x : X)
    (I : Finset (Fin (leafXForest (Ω := Ω) x).weight))
    (h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∉ I) :
    inducedSubforest (leafXForest x) I = 1 := by
  rw [inducedSubforest_leafXForest, ite_eq_right_iff.mpr fun h ↦ absurd h h0]

theorem inducedSubforest_graftForest (ω : Ω) (F : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω F).weight)) :
    inducedSubforest (graftForest ω F) I =
      if (⟨0, by simp⟩ : Fin (graftForest ω F).weight) ∈ I then
        graftForest ω
          (inducedSubforest F (Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈ I))
      else
        inducedSubforest F (Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈ I) := by
  rw [inducedSubforest_def, inducedSubforestPred_graftForest]
  simp [inducedSubforest_def, inducedSubforestPred]

theorem inducedSubforest_graftForest_pos (ω : Ω) (F : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω F).weight))
    (h0 : (⟨0, by simp⟩ : Fin (graftForest ω F).weight) ∈ I) :
    inducedSubforest (graftForest ω F) I =
      graftForest ω
        (inducedSubforest F (Finset.univ.filter fun v ↦
          (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈ I)) := by
  rw [inducedSubforest_graftForest, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]

theorem inducedSubforest_graftForest_neg (ω : Ω) (F : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω F).weight))
    (h0 : (⟨0, by simp⟩ : Fin (graftForest ω F).weight) ∉ I) :
    inducedSubforest (graftForest ω F) I =
      inducedSubforest F (Finset.univ.filter fun v ↦
        (⟨v.1 + 1, by simp [v.2]⟩ : Fin _) ∈ I) := by
  rw [inducedSubforest_graftForest, ite_eq_right_iff.mpr fun h ↦ absurd h h0]

theorem inducedSubforest_mul (F₁ F₂ : DecoratedForest X Ω)
    (I : Finset (Fin (F₁ * F₂).weight)) :
    inducedSubforest (F₁ * F₂) I =
      inducedSubforest F₁ (Finset.univ.filter fun v ↦ (⟨v.1, by simp; omega⟩ : Fin _) ∈ I) *
        inducedSubforest F₂
          (Finset.univ.filter fun v ↦ (⟨F₁.weight + v.1, by simp⟩ : Fin _) ∈ I) := by
  rw [inducedSubforest_def, inducedSubforestPred_mul]
  simp [inducedSubforest_def, inducedSubforestPred]

/-- The induced subforest $F_\emptyset$ on the empty vertex set equals `1`. -/
@[simp, grind =]
theorem inducedSubforest_empty (F : DecoratedForest X Ω) :
    inducedSubforest F ∅ = 1 := by
  suffices h : ∀ G : DecoratedForest X Ω, inducedSubforestPred G (fun _ ↦ false) = 1 from h F
  intro G
  induction G using DecoratedForest.operated_induction with
  | one => exact inducedSubforestPred_one _
  | leafX x => simp [inducedSubforestPred_leafXForest]
  | graft ω H ih => simp [inducedSubforestPred_graftForest, ih]
  | mul G₁ G₂ ih₁ ih₂ => simp [inducedSubforestPred_mul, ih₁, ih₂]

/-- The induced subforest $F_{V(F)}$ on the full vertex set equals `F`. -/
@[simp, grind =]
theorem inducedSubforest_univ (F : DecoratedForest X Ω) :
    inducedSubforest F Finset.univ = F := by
  have htrue : (fun v : Fin F.weight ↦ decide (v ∈ (Finset.univ : Finset (Fin F.weight)))) =
      fun _ ↦ true := by ext v; simp
  rw [inducedSubforest_def, htrue]
  induction F using DecoratedForest.operated_induction with
  | one => exact inducedSubforestPred_one _
  | leafX x => simp [inducedSubforestPred_leafXForest]
  | graft ω H ih => simp [inducedSubforestPred_graftForest, ih]
  | mul G₁ G₂ ih₁ ih₂ => simp [inducedSubforestPred_mul, ih₁, ih₂]

private lemma weight_inducedSubforestPred (F : DecoratedForest X Ω) (p : Fin F.weight → Bool) :
    (inducedSubforestPred F p).weight = (Finset.univ.filter fun v ↦ p v = true).card := by
  induction F using DecoratedForest.operated_induction with
  | one =>
    have hempty : (Finset.univ.filter fun v : Fin (1 : DecoratedForest X Ω).weight ↦ p v = true) =
        ∅ := by ext v; exact Fin.elim0 v
    rw [inducedSubforestPred_one, hempty, Finset.card_empty, DecoratedForest.weight_one]
  | leafX x =>
    rw [inducedSubforestPred_leafXForest]
    split_ifs with hp
    · have hsing : (Finset.univ.filter fun v : Fin (leafXForest (Ω := Ω) x).weight ↦
          p v = true) = {⟨0, by simp⟩} := by
        ext v
        have hv0 : v = ⟨0, by simp⟩ := by ext; have := v.2; simp at this; omega
        simp [hv0, hp]
      rw [hsing, Finset.card_singleton, DecoratedForest.weight_leafXForest]
    · have hempty : (Finset.univ.filter fun v : Fin (leafXForest (Ω := Ω) x).weight ↦
          p v = true) = ∅ := by
        ext v
        have hv0 : v = ⟨0, by simp⟩ := by ext; have := v.2; simp at this; omega
        simp [hv0, hp]
      rw [hempty, Finset.card_empty, DecoratedForest.weight_one]
  | graft ω G ih =>
    rw [inducedSubforestPred_graftForest]
    let r : Fin (graftForest ω G).weight := ⟨0, by simp⟩
    let emb := graftEmb (X := X) ω G
    let S_sub : Finset (Fin (graftForest ω G).weight) :=
      (Finset.univ.filter fun v : Fin G.weight ↦ p (emb v) = true).map emb
    have hr_notMem : r ∉ S_sub := by
      simp only [S_sub, Finset.mem_map]
      rintro ⟨v, _, hv⟩
      exact Nat.succ_ne_zero v.1 (congrArg Fin.val hv)
    split_ifs with hp
    · have hp_r : p r = true := hp
      have hset : (Finset.univ.filter fun w : Fin (graftForest ω G).weight ↦ p w = true) =
          insert r S_sub := by
        ext ⟨k, hk⟩
        cases k with
        | zero =>
          have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
          rw [h0]
          simp [hp_r]
        | succ k =>
          have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
          have hk_eq : (⟨k + 1, hk⟩ : Fin (graftForest ω G).weight) = emb ⟨k, hkG⟩ := rfl
          rw [hk_eq]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            S_sub, Finset.mem_map, emb.injective.eq_iff, exists_eq_right]
          refine ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left ?_⟩
          intro h0
          exact Nat.succ_ne_zero k (congrArg Fin.val h0)
      rw [hset, Finset.card_insert_of_notMem hr_notMem, Finset.card_map,
        DecoratedForest.weight_graftForest, ih]
      rfl
    · have hp_r : p r ≠ true := hp
      have hset : (Finset.univ.filter fun w : Fin (graftForest ω G).weight ↦ p w = true) =
          S_sub := by
        ext ⟨k, hk⟩
        cases k with
        | zero =>
          have h0 : (⟨0, hk⟩ : Fin (graftForest ω G).weight) = r := rfl
          rw [h0, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, S_sub, Finset.mem_map]
          refine ⟨fun h ↦ absurd h hp_r, ?_⟩
          rintro ⟨v, _, hv⟩
          exact False.elim (Nat.succ_ne_zero v.1 (congrArg Fin.val hv))
        | succ k =>
          have hkG : k < G.weight := by rw [DecoratedForest.weight_graftForest] at hk; omega
          have hk_eq : (⟨k + 1, hk⟩ : Fin (graftForest ω G).weight) = emb ⟨k, hkG⟩ := rfl
          rw [hk_eq, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, S_sub, Finset.mem_map,
            emb.injective.eq_iff, exists_eq_right, Finset.mem_filter]
      rw [hset, Finset.card_map]
      exact ih _
  | mul F₁ F₂ ih₁ ih₂ =>
    rw [inducedSubforestPred_mul, DecoratedForest.weight_mul, ih₁, ih₂]
    let emb₁ := mulLeftEmb F₁ F₂
    let emb₂ := mulRightEmb F₁ F₂
    let S₁ := (Finset.univ.filter fun v : Fin F₁.weight ↦ p (emb₁ v) = true).map emb₁
    let S₂ := (Finset.univ.filter fun v : Fin F₂.weight ↦ p (emb₂ v) = true).map emb₂
    have hunion : (Finset.univ.filter fun w : Fin (F₁ * F₂).weight ↦ p w = true) = S₁ ∪ S₂ := by
      ext ⟨k, hk⟩
      by_cases hk₁ : k < F₁.weight
      · have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₁ ⟨k, hk₁⟩ := rfl
        rw [hk_eq, Finset.mem_filter, Finset.mem_union]
        simp only [Finset.mem_univ, true_and, S₁, S₂, Finset.mem_map,
          emb₁.injective.eq_iff, exists_eq_right, Finset.mem_filter]
        refine ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
        rcases h with h | ⟨v, _, hv⟩
        · exact h
        · have hval : F₁.weight + v.1 = k := congrArg Fin.val hv; omega
      · have hk₂ : k - F₁.weight < F₂.weight := by rw [DecoratedForest.weight_mul] at hk; omega
        have hk_eq : (⟨k, hk⟩ : Fin (F₁ * F₂).weight) = emb₂ ⟨k - F₁.weight, hk₂⟩ := by
          ext; change k = F₁.weight + (k - F₁.weight); omega
        rw [hk_eq, Finset.mem_filter, Finset.mem_union]
        simp only [Finset.mem_univ, true_and, S₁, S₂, Finset.mem_map,
          emb₂.injective.eq_iff, exists_eq_right, Finset.mem_filter]
        refine ⟨fun h ↦ Or.inr h, fun h ↦ ?_⟩
        rcases h with ⟨u, _, hu⟩ | h
        · have hval : u.1 = F₁.weight + (k - F₁.weight) := congrArg Fin.val hu
          have hu2 := u.2; omega
        · exact h
    rw [hunion, Finset.card_union_of_disjoint (disjoint_map_mulLeftEmb_mulRightEmb _ _),
      Finset.card_map, Finset.card_map]
    rfl

/-- Vertex weight of an induced subforest: $|V(F_I)| = |I|$. -/
@[simp, grind =]
theorem weight_inducedSubforest (F : DecoratedForest X Ω) (I : Finset (Fin F.weight)) :
    (inducedSubforest F I).weight = I.card := by
  rw [inducedSubforest_def, weight_inducedSubforestPred]
  congr 1
  ext v
  simp

/-- An induced subforest $F_I$ equals the empty forest `1` if and only if $I = \emptyset$. -/
@[simp, grind =]
theorem inducedSubforest_eq_one_iff {F : DecoratedForest X Ω} {I : Finset (Fin F.weight)} :
    inducedSubforest F I = 1 ↔ I = ∅ := by
  rw [← DecoratedForest.weight_eq_zero_iff, weight_inducedSubforest, Finset.card_eq_zero]

/-- Canonical strictly monotone vertex embedding $\iota_I : \mathrm{Fin}\,|V(F_I)| \hookrightarrow_o
\mathrm{Fin}\,|V(F)|$ identifying the depth-first vertices of $F_I$ with the elements of $I$ in
increasing order. -/
@[expose] noncomputable def subforestVertexEmb (F : DecoratedForest X Ω)
    (I : Finset (Fin F.weight)) :
    Fin (inducedSubforest F I).weight ↪o Fin F.weight :=
  I.orderEmbOfFin (weight_inducedSubforest F I).symm

/-- Definitional unfolding of `subforestVertexEmb`. -/
theorem subforestVertexEmb_def (F : DecoratedForest X Ω) (I : Finset (Fin F.weight)) :
    subforestVertexEmb F I = I.orderEmbOfFin (weight_inducedSubforest F I).symm := rfl

@[simp]
theorem subforestVertexEmb_mem (F : DecoratedForest X Ω) (I : Finset (Fin F.weight))
    (u : Fin (inducedSubforest F I).weight) :
    subforestVertexEmb F I u ∈ I :=
  Finset.orderEmbOfFin_mem I _ u

@[simp]
theorem map_subforestVertexEmb_univ (F : DecoratedForest X Ω) (I : Finset (Fin F.weight)) :
    Finset.univ.map (subforestVertexEmb F I).toEmbedding = I :=
  Finset.map_orderEmbOfFin_univ I _

theorem subforestVertexEmb_graft_notMem (ω : Ω) (G : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω G).weight))
    (h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∉ I) :
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    have hw : (inducedSubforest (graftForest ω G) I).weight = (inducedSubforest G I').weight := by
      rw [inducedSubforest_graftForest_neg ω G I h0]
    ∀ u : Fin (inducedSubforest G I').weight,
      subforestVertexEmb (graftForest ω G) I (Fin.cast hw.symm u) =
        graftEmb ω G (subforestVertexEmb G I' u) := by
  intro I' hw u
  let f : Fin (inducedSubforest (graftForest ω G) I).weight → Fin (graftForest ω G).weight :=
    fun w ↦ graftEmb ω G (subforestVertexEmb G I' (Fin.cast hw w))
  have hf_mem : ∀ w, f w ∈ I := fun w ↦ by
    have hm := subforestVertexEmb_mem G I' (Fin.cast hw w)
    exact (Finset.mem_filter.mp hm).2
  have hf_mono : StrictMono f := fun a b hab ↦ by
    change (subforestVertexEmb G I' (Fin.cast hw a)).1 + 1 <
      (subforestVertexEmb G I' (Fin.cast hw b)).1 + 1
    have hcast : Fin.cast hw a < Fin.cast hw b := hab
    exact Nat.succ_lt_succ ((subforestVertexEmb G I').strictMono hcast)
  have heq : f = subforestVertexEmb (graftForest ω G) I := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique (weight_inducedSubforest (graftForest ω G) I).symm
      hf_mem hf_mono
  have hu := congrFun heq (Fin.cast hw.symm u)
  simpa [f] using hu.symm

theorem subforestVertexEmb_graft_mem_zero (ω : Ω) (G : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω G).weight))
    (h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I) :
    have hpos : 0 < (inducedSubforest (graftForest ω G) I).weight := by
      rw [inducedSubforest_graftForest_pos ω G I h0, DecoratedForest.weight_graftForest]; omega
    subforestVertexEmb (graftForest ω G) I ⟨0, hpos⟩ = ⟨0, by simp⟩ := by
  intro hpos
  rw [subforestVertexEmb_def, Finset.orderEmbOfFin_zero _ hpos]
  have hmin : I.min' ⟨_, h0⟩ ≤ ⟨0, by simp⟩ := Finset.min'_le I ⟨0, by simp⟩ h0
  exact Fin.ext (Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hmin))

theorem subforestVertexEmb_graft_mem_succ (ω : Ω) (G : DecoratedForest X Ω)
    (I : Finset (Fin (graftForest ω G).weight))
    (h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I) :
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    have hw : (inducedSubforest (graftForest ω G) I).weight =
        (inducedSubforest G I').weight + 1 := by
      rw [inducedSubforest_graftForest_pos ω G I h0, DecoratedForest.weight_graftForest]
    ∀ u : Fin (inducedSubforest G I').weight,
      subforestVertexEmb (graftForest ω G) I ⟨u.1 + 1, by omega⟩ =
        graftEmb ω G (subforestVertexEmb G I' u) := by
  intro I' hw u
  let f : Fin (inducedSubforest (graftForest ω G) I).weight → Fin (graftForest ω G).weight :=
    fun w ↦
      if hw0 : w.1 = 0 then ⟨0, by simp⟩
      else graftEmb ω G (subforestVertexEmb G I' ⟨w.1 - 1, by omega⟩)
  have hf_mem : ∀ w, f w ∈ I := fun w ↦ by
    dsimp only [f]
    split_ifs with hw0
    · exact h0
    · have hm := subforestVertexEmb_mem G I' ⟨w.1 - 1, by omega⟩
      exact (Finset.mem_filter.mp hm).2
  have hf_mono : StrictMono f := fun a b hab ↦ by
    dsimp only [f]
    split_ifs with ha0 hb0
    · omega
    · exact Nat.zero_lt_succ _
    · omega
    · have hlt : (⟨a.1 - 1, by omega⟩ : Fin (inducedSubforest G I').weight) <
          ⟨b.1 - 1, by omega⟩ := by
        change a.1 - 1 < b.1 - 1
        have : a < b := hab
        omega
      exact Nat.succ_lt_succ ((subforestVertexEmb G I').strictMono hlt)
  have heq : f = subforestVertexEmb (graftForest ω G) I := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique (weight_inducedSubforest (graftForest ω G) I).symm
      hf_mem hf_mono
  have hu := congrFun heq ⟨u.1 + 1, by omega⟩
  simpa [f] using hu.symm

theorem subforestVertexEmb_mul_left (F₁ F₂ : DecoratedForest X Ω)
    (I : Finset (Fin (F₁ * F₂).weight)) :
    let I₁ : Finset (Fin F₁.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈ I
    let I₂ : Finset (Fin F₂.weight) :=
      Finset.univ.filter fun v ↦ (⟨F₁.weight + v.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈ I
    have hw : (inducedSubforest (F₁ * F₂) I).weight =
        (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      rw [inducedSubforest_mul, DecoratedForest.weight_mul]
    (∀ u : Fin (inducedSubforest F₁ I₁).weight,
      subforestVertexEmb (F₁ * F₂) I ⟨u.1, by omega⟩ =
        mulLeftEmb F₁ F₂ (subforestVertexEmb F₁ I₁ u)) ∧
    (∀ v : Fin (inducedSubforest F₂ I₂).weight,
      subforestVertexEmb (F₁ * F₂) I ⟨(inducedSubforest F₁ I₁).weight + v.1, by omega⟩ =
        mulRightEmb F₁ F₂ (subforestVertexEmb F₂ I₂ v)) := by
  intro I₁ I₂ hw
  let k₁ := (inducedSubforest F₁ I₁).weight
  let f : Fin (inducedSubforest (F₁ * F₂) I).weight → Fin (F₁ * F₂).weight := fun w ↦
    if hlt : w.1 < k₁ then
      mulLeftEmb F₁ F₂ (subforestVertexEmb F₁ I₁ ⟨w.1, hlt⟩)
    else
      mulRightEmb F₁ F₂ (subforestVertexEmb F₂ I₂ ⟨w.1 - k₁, by omega⟩)
  have hf_mem : ∀ w, f w ∈ I := fun w ↦ by
    dsimp only [f]
    split_ifs with hlt
    · exact (Finset.mem_filter.mp (subforestVertexEmb_mem F₁ I₁ ⟨w.1, hlt⟩)).2
    · exact (Finset.mem_filter.mp (subforestVertexEmb_mem F₂ I₂ ⟨w.1 - k₁, by omega⟩)).2
  have hf_mono : StrictMono f := fun a b hab ↦ by
    have hab' : a.1 < b.1 := hab
    dsimp only [f]
    split_ifs with ha hb
    · exact (subforestVertexEmb F₁ I₁).strictMono hab'
    · change (subforestVertexEmb F₁ I₁ ⟨a.1, ha⟩).1 < F₁.weight + _
      have := (subforestVertexEmb F₁ I₁ ⟨a.1, ha⟩).2
      omega
    · omega
    · change F₁.weight + _ < F₁.weight + _
      have hlt : (⟨a.1 - k₁, by omega⟩ : Fin (inducedSubforest F₂ I₂).weight) <
          ⟨b.1 - k₁, by omega⟩ := by change a.1 - k₁ < b.1 - k₁; omega
      exact Nat.add_lt_add_left ((subforestVertexEmb F₂ I₂).strictMono hlt) F₁.weight
  have heq : f = subforestVertexEmb (F₁ * F₂) I := by
    rw [subforestVertexEmb_def]
    exact Finset.orderEmbOfFin_unique (weight_inducedSubforest (F₁ * F₂) I).symm hf_mem hf_mono
  refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
  · have hu := congrFun heq ⟨u.1, by omega⟩
    have hlt : u.1 < k₁ := u.2
    simpa [f, hlt] using hu.symm
  · have hv := congrFun heq ⟨k₁ + v.1, by omega⟩
    have hnlt : ¬ k₁ + v.1 < k₁ := by omega
    have hsub : k₁ + v.1 - k₁ = v.1 := by omega
    change subforestVertexEmb (F₁ * F₂) I ⟨k₁ + v.1, _⟩ = _
    simpa [f, hnlt, hsub] using hv.symm

mutual
  /-- Structural predicate asserting that depth-first vertex `i` (0-indexed) of decorated tree `T`
  is a leaf (has no children). -/
  def IsTreeLeafIdx : DecoratedTree X Ω → ℕ → Prop
    | .leafX _, i => i = 0
    | .nodeΩ _ cs, i => if i = 0 then cs = [] else IsListLeafIdx cs (i - 1)

  /-- Structural predicate asserting that depth-first vertex `i` (0-indexed) of tree list `cs` is
  a leaf. -/
  def IsListLeafIdx : List (DecoratedTree X Ω) → ℕ → Prop
    | [], _ => False
    | T :: ts, i =>
      if i < T.weight then IsTreeLeafIdx T i else IsListLeafIdx ts (i - T.weight)
end

/-- `IsLeafVertex F v` holds when vertex `v : Fin F.weight` of `F` is a leaf (has no children). -/
def IsLeafVertex (F : DecoratedForest X Ω) (v : Fin F.weight) : Prop :=
  IsListLeafIdx F.toList v.val

/-- Definitional unfolding of `IsLeafVertex`. -/
theorem isLeafVertex_def (F : DecoratedForest X Ω) (v : Fin F.weight) :
    IsLeafVertex F v ↔ IsListLeafIdx F.toList v.val := Iff.rfl

private lemma isListLeafIdx_append (l₁ l₂ : List (DecoratedTree X Ω)) (i : ℕ) :
    IsListLeafIdx (l₁ ++ l₂) i ↔
      if i < (l₁.map DecoratedTree.weight).sum then IsListLeafIdx l₁ i
      else IsListLeafIdx l₂ (i - (l₁.map DecoratedTree.weight).sum) := by
  induction l₁ generalizing i with
  | nil => simp
  | cons T ts ih =>
    simp only [List.cons_append, IsListLeafIdx, List.map_cons, List.sum_cons]
    by_cases hT : i < T.weight
    · have hS : i < T.weight + (ts.map DecoratedTree.weight).sum := by omega
      simp [hT, hS]
    · simp only [hT, ite_false, ih (i - T.weight)]
      by_cases hS : i - T.weight < (ts.map DecoratedTree.weight).sum
      · have hS' : i < T.weight + (ts.map DecoratedTree.weight).sum := by omega
        simp [hS, hS']
      · have hS' : ¬ i < T.weight + (ts.map DecoratedTree.weight).sum := by omega
        simp only [hS, hS', ite_false, Nat.sub_sub]

private lemma isLeafVertex_congr {F₁ F₂ : DecoratedForest X Ω} (hF : F₁ = F₂)
    (v : Fin F₁.weight) :
    IsLeafVertex F₁ v ↔ IsLeafVertex F₂ (v.cast (congrArg DecoratedForest.weight hF)) := by
  subst hF; rfl

/-- Every vertex of `leafXForest x` is a leaf. -/
@[simp]
theorem isLeafVertex_leafXForest (x : X) (v : Fin (leafXForest (Ω := Ω) x).weight) :
    IsLeafVertex (leafXForest x) v := by
  have hv0 : v.1 = 0 := by have := v.2; simp at this; omega
  simp [isLeafVertex_def, toList_leafXForest, IsListLeafIdx, IsTreeLeafIdx, hv0]

/-- The root `0` of `graftForest ω F` is a leaf if and only if `F = 1`. -/
@[simp]
theorem isLeafVertex_graftForest_zero (ω : Ω) (F : DecoratedForest X Ω) :
    IsLeafVertex (graftForest ω F) ⟨0, by simp⟩ ↔ F = 1 := by
  simp [isLeafVertex_def, toList_graftForest, IsListLeafIdx, IsTreeLeafIdx,
    DecoratedForest.ext_iff]

/-- A non-root vertex `v + 1` of `graftForest ω F` is a leaf iff `v` is a leaf in `F`. -/
@[simp]
theorem isLeafVertex_graftForest_succ (ω : Ω) (F : DecoratedForest X Ω) (v : Fin F.weight) :
    IsLeafVertex (graftForest ω F) ⟨v.1 + 1, by simp [v.2]⟩ ↔ IsLeafVertex F v := by
  have hv : v.1 < (F.toList.map DecoratedTree.weight).sum := v.2
  simp [isLeafVertex_def, toList_graftForest, IsListLeafIdx, IsTreeLeafIdx, hv]

/-- Left-factor leaf characterization for `F₁ * F₂`. -/
theorem isLeafVertex_mul_left (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₁.weight) :
    IsLeafVertex (F₁ * F₂) (mulLeftEmb F₁ F₂ v) ↔ IsLeafVertex F₁ v := by
  simp only [isLeafVertex_def, DecoratedForest.toList_mul, mulLeftEmb_apply, isListLeafIdx_append]
  have hlt : v.1 < (F₁.toList.map DecoratedTree.weight).sum := v.2
  simp only [hlt, ite_true]

/-- Right-factor leaf characterization for `F₁ * F₂`. -/
theorem isLeafVertex_mul_right (F₁ F₂ : DecoratedForest X Ω) (v : Fin F₂.weight) :
    IsLeafVertex (F₁ * F₂) (mulRightEmb F₁ F₂ v) ↔ IsLeafVertex F₂ v := by
  simp only [isLeafVertex_def, DecoratedForest.toList_mul, mulRightEmb_apply, isListLeafIdx_append,
    ← DecoratedForest.weight_def]
  have hnlt : ¬ F₁.weight + v.1 < F₁.weight := by omega
  simp only [hnlt, ite_false, Nat.add_sub_cancel_left]

/-- Leaf preservation along `subforestVertexEmb`: every vertex `u` of `F_I` whose preimage
`subforestVertexEmb F I u` is a leaf in `F` remains a leaf in `F_I`. -/
theorem isLeafVertex_inducedSubforest (F : DecoratedForest X Ω) (I : Finset (Fin F.weight))
    (u : Fin (inducedSubforest F I).weight)
    (hleaf : IsLeafVertex F (subforestVertexEmb F I u)) :
    IsLeafVertex (inducedSubforest F I) u := by
  induction F using DecoratedForest.operated_induction with
  | one => exact Fin.elim0 (u.cast (by simp))
  | leafX x =>
    by_cases h0 : (⟨0, by simp⟩ : Fin (leafXForest (Ω := Ω) x).weight) ∈ I
    · have heq := inducedSubforest_leafXForest_pos x I h0
      exact (isLeafVertex_congr heq u).mpr (isLeafVertex_leafXForest x _)
    · have heq := inducedSubforest_leafXForest_neg x I h0
      exact Fin.elim0 (u.cast (by rw [heq, DecoratedForest.weight_one]))
  | graft ω G ih =>
    let I' : Finset (Fin G.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1 + 1, by simp [v.2]⟩ : Fin (graftForest ω G).weight) ∈ I
    by_cases h0 : (⟨0, by simp⟩ : Fin (graftForest ω G).weight) ∈ I
    · have heq := inducedSubforest_graftForest_pos ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight + 1 := by
        rw [heq, DecoratedForest.weight_graftForest]
      rcases u with ⟨ku, hku⟩
      cases ku with
      | zero =>
        rw [subforestVertexEmb_graft_mem_zero ω G I h0, isLeafVertex_graftForest_zero] at hleaf
        have hI' : inducedSubforest G I' = 1 := by subst hleaf; exact inducedSubforest_one I'
        rw [isLeafVertex_congr heq ⟨0, hku⟩]
        exact (isLeafVertex_graftForest_zero ω (inducedSubforest G I')).mpr hI'
      | succ ku =>
        have hku' : ku < (inducedSubforest G I').weight := by omega
        rw [subforestVertexEmb_graft_mem_succ ω G I h0 ⟨ku, hku'⟩] at hleaf
        change IsLeafVertex (graftForest ω G)
          ⟨(subforestVertexEmb G I' ⟨ku, hku'⟩).1 + 1, _⟩ at hleaf
        rw [isLeafVertex_graftForest_succ] at hleaf
        rw [isLeafVertex_congr heq ⟨ku + 1, hku⟩]
        exact (isLeafVertex_graftForest_succ ω (inducedSubforest G I') ⟨ku, hku'⟩).mpr
          (ih I' ⟨ku, hku'⟩ hleaf)
    · have heq := inducedSubforest_graftForest_neg ω G I h0
      have hw : (inducedSubforest (graftForest ω G) I).weight =
          (inducedSubforest G I').weight := congrArg DecoratedForest.weight heq
      have hemb := subforestVertexEmb_graft_notMem ω G I h0 (u.cast hw)
      have hcast : (u.cast hw).cast hw.symm = u := by ext; rfl
      rw [hcast] at hemb
      rw [hemb] at hleaf
      change IsLeafVertex (graftForest ω G)
        ⟨(subforestVertexEmb G I' (u.cast hw)).1 + 1, _⟩ at hleaf
      rw [isLeafVertex_graftForest_succ] at hleaf
      exact (isLeafVertex_congr heq u).mpr (ih I' (u.cast hw) hleaf)
  | mul F₁ F₂ ih₁ ih₂ =>
    let I₁ : Finset (Fin F₁.weight) :=
      Finset.univ.filter fun v ↦ (⟨v.1, by simp; omega⟩ : Fin (F₁ * F₂).weight) ∈ I
    let I₂ : Finset (Fin F₂.weight) :=
      Finset.univ.filter fun v ↦ (⟨F₁.weight + v.1, by simp⟩ : Fin (F₁ * F₂).weight) ∈ I
    have heq := inducedSubforest_mul F₁ F₂ I
    have hw : (inducedSubforest (F₁ * F₂) I).weight =
        (inducedSubforest F₁ I₁).weight + (inducedSubforest F₂ I₂).weight := by
      rw [heq, DecoratedForest.weight_mul]
    obtain ⟨hemb₁, hemb₂⟩ := subforestVertexEmb_mul_left F₁ F₂ I
    rcases u with ⟨ku, hku⟩
    by_cases hlt : ku < (inducedSubforest F₁ I₁).weight
    · have hu_eq : (⟨ku, hku⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(⟨ku, hlt⟩ : Fin (inducedSubforest F₁ I₁).weight).1, by omega⟩ := rfl
      rw [hu_eq, hemb₁ ⟨ku, hlt⟩, isLeafVertex_mul_left] at hleaf
      rw [isLeafVertex_congr heq ⟨ku, hku⟩]
      exact (isLeafVertex_mul_left (inducedSubforest F₁ I₁) (inducedSubforest F₂ I₂)
        ⟨ku, hlt⟩).mpr (ih₁ I₁ ⟨ku, hlt⟩ hleaf)
    · have hk₂ : ku - (inducedSubforest F₁ I₁).weight < (inducedSubforest F₂ I₂).weight := by
        omega
      have hu_eq : (⟨ku, hku⟩ : Fin (inducedSubforest (F₁ * F₂) I).weight) =
          ⟨(inducedSubforest F₁ I₁).weight + (⟨ku - _, hk₂⟩ :
            Fin (inducedSubforest F₂ I₂).weight).1, by omega⟩ := by
        ext; change ku = _ + (ku - _); omega
      rw [hu_eq, hemb₂ ⟨ku - (inducedSubforest F₁ I₁).weight, hk₂⟩,
        isLeafVertex_mul_right] at hleaf
      rw [hu_eq, isLeafVertex_congr heq]
      exact (isLeafVertex_mul_right (inducedSubforest F₁ I₁) (inducedSubforest F₂ I₂)
        ⟨ku - (inducedSubforest F₁ I₁).weight, hk₂⟩).mpr (ih₂ I₂ ⟨ku - _, hk₂⟩ hleaf)

/-- The finite type of vertex subsets `Finset (Fin F.weight)` has cardinality `2 ^ F.weight`. -/
theorem card_finset_fin_weight (F : DecoratedForest X Ω) :
    Fintype.card (Finset (Fin F.weight)) = 2 ^ F.weight := by
  rw [Fintype.card_finset, Fintype.card_fin]

private lemma inducedSubforest_graft_leafX_mul_eq (ω : Ω) (x : X)
    (I : Finset (Fin (graftForest ω (leafXForest x * leafXForest x)).weight)) :
    inducedSubforest (graftForest ω (leafXForest x * leafXForest x)) I =
      let F₁ :=
        if (⟨1, by simp⟩ : Fin (graftForest ω (leafXForest x * leafXForest x)).weight) ∈ I then
          leafXForest x
        else 1
      let F₂ :=
        if (⟨2, by simp⟩ : Fin (graftForest ω (leafXForest x * leafXForest x)).weight) ∈ I then
          leafXForest x
        else 1
      if (⟨0, by simp⟩ : Fin (graftForest ω (leafXForest x * leafXForest x)).weight) ∈ I then
        graftForest ω (F₁ * F₂)
      else F₁ * F₂ := by
  rw [inducedSubforest_graftForest, inducedSubforest_mul, inducedSubforest_leafXForest,
    inducedSubforest_leafXForest]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DecoratedForest.weight_leafXForest]

/-- On the single decorated tree $T = B_\omega^+(\bullet_x \bullet_x)$, distinct vertex subsets
$\{1\}$ and $\{2\}$ yield the same induced subforest $\bullet_x$, so `inducedSubforest T` is not
injective. -/
theorem not_injective_inducedSubforest_graft_leafX_mul (ω : Ω) (x : X) :
    ¬ Function.Injective
      (inducedSubforest (graftForest ω (leafXForest x * leafXForest x))) := by
  let T : DecoratedForest X Ω := graftForest ω (leafXForest x * leafXForest x)
  let I₁ : Finset (Fin T.weight) := {⟨1, by simp [T]⟩}
  let I₂ : Finset (Fin T.weight) := {⟨2, by simp [T]⟩}
  have hI12 : I₁ ≠ I₂ := by
    intro h
    have hm : (⟨1, by simp [T]⟩ : Fin T.weight) ∈ I₂ := h ▸ Finset.mem_singleton_self _
    simp [I₂, Fin.ext_iff] at hm
  have h1 : inducedSubforest T I₁ = leafXForest x := by
    dsimp only [T]
    rw [inducedSubforest_graft_leafX_mul_eq]
    simp [I₁, Fin.ext_iff]
  have h2 : inducedSubforest T I₂ = leafXForest x := by
    dsimp only [T]
    rw [inducedSubforest_graft_leafX_mul_eq]
    simp [I₂, Fin.ext_iff]
  intro hinj
  exact hI12 (hinj (h1.trans h2.symm))

/-- For any `[DecidableEq X] [DecidableEq Ω]`, the single tree $T = B_\omega^+(\bullet_x \bullet_x)$
has strictly fewer than `2 ^ T.weight` distinct induced subforests (`card < 2 ^ T.weight`). -/
theorem card_image_inducedSubforest_graft_leafX_mul_lt [DecidableEq X] [DecidableEq Ω]
    (ω : Ω) (x : X) :
    let T : DecoratedForest X Ω := graftForest ω (leafXForest x * leafXForest x)
    (Finset.univ.image (inducedSubforest T)).card < 2 ^ T.weight := by
  intro T
  let I₁ : Finset (Fin T.weight) := {⟨1, by simp [T]⟩}
  let I₂ : Finset (Fin T.weight) := {⟨2, by simp [T]⟩}
  have hI12 : I₁ ≠ I₂ := by
    intro h
    have hm : (⟨1, by simp [T]⟩ : Fin T.weight) ∈ I₂ := h ▸ Finset.mem_singleton_self _
    simp [I₂, Fin.ext_iff] at hm
  have him : inducedSubforest T I₁ = inducedSubforest T I₂ := by
    have h1 : inducedSubforest T I₁ = leafXForest x := by
      dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]; simp [I₁, Fin.ext_iff]
    have h2 : inducedSubforest T I₂ = leafXForest x := by
      dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]; simp [I₂, Fin.ext_iff]
    exact h1.trans h2.symm
  let s : Finset (Finset (Fin T.weight)) := Finset.univ.erase I₂
  have himage : Finset.univ.image (inducedSubforest T) = s.image (inducedSubforest T) := by
    refine Finset.Subset.antisymm (Finset.image_subset_iff.mpr fun I _ ↦ ?_)
      (Finset.image_subset_image (Finset.erase_subset _ _))
    by_cases hI : I = I₂
    · subst hI
      exact Finset.mem_image.mpr ⟨I₁, Finset.mem_erase.mpr ⟨hI12, Finset.mem_univ _⟩, him⟩
    · exact Finset.mem_image.mpr ⟨I, Finset.mem_erase.mpr ⟨hI, Finset.mem_univ _⟩, rfl⟩
  have hcard_le : (Finset.univ.image (inducedSubforest T)).card ≤ s.card := by
    rw [himage]
    exact Finset.card_image_le
  have hs_card : s.card < Fintype.card (Finset (Fin T.weight)) := by
    rw [← Finset.card_univ]
    exact Finset.card_erase_lt_of_mem (Finset.mem_univ I₂)
  rw [card_finset_fin_weight] at hs_card
  exact lt_of_le_of_lt hcard_le hs_card

/-- Explicit concrete counterexample refuting the literal claim that a forest `F` has
`2 ^ F.weight` distinct induced subforests: on the single three-vertex tree
`T = graftForest PUnit.unit (leafXForest PUnit.unit * leafXForest PUnit.unit)`, the map
`inducedSubforest T` is not injective and has image cardinality `6 < 8 = 2 ^ T.weight`. -/
theorem counterexample_remark_distinct_inducedSubforests :
    let T : DecoratedForest PUnit PUnit :=
      graftForest PUnit.unit (leafXForest PUnit.unit * leafXForest PUnit.unit)
    ¬ Function.Injective (inducedSubforest T) ∧
      (Finset.univ.image (inducedSubforest T)).card = 6 ∧
      (Finset.univ.image (inducedSubforest T)).card < 2 ^ T.weight := by
  intro T
  refine ⟨not_injective_inducedSubforest_graft_leafX_mul PUnit.unit PUnit.unit, ?_,
    card_image_inducedSubforest_graft_leafX_mul_lt PUnit.unit PUnit.unit⟩
  have heq : Finset.univ.image (inducedSubforest T) =
      {1, leafXForest PUnit.unit, leafXForest PUnit.unit * leafXForest PUnit.unit,
        leafΩForest PUnit.unit, graftForest PUnit.unit (leafXForest PUnit.unit), T} := by
    refine Finset.Subset.antisymm (Finset.image_subset_iff.mpr fun I _ ↦ ?_) ?_
    · by_cases h0 : (⟨0, by simp [T]⟩ : Fin T.weight) ∈ I <;>
        by_cases h1 : (⟨1, by simp [T]⟩ : Fin T.weight) ∈ I <;>
        by_cases h2 : (⟨2, by simp [T]⟩ : Fin T.weight) ∈ I
      all_goals
        dsimp only [T] at h0 h1 h2 ⊢
        rw [inducedSubforest_graft_leafX_mul_eq]
        simp [h0, h1, h2, graftForest_one]
    · intro F hF
      simp only [Finset.mem_insert, Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, inducedSubforest_empty T⟩
      · refine Finset.mem_image.mpr ⟨{⟨1, by simp [T]⟩}, Finset.mem_univ _, ?_⟩
        dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]; simp [Fin.ext_iff]
      · refine Finset.mem_image.mpr
          ⟨{⟨1, by simp [T]⟩, ⟨2, by simp [T]⟩}, Finset.mem_univ _, ?_⟩
        dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]; simp [Fin.ext_iff]
      · refine Finset.mem_image.mpr ⟨{⟨0, by simp [T]⟩}, Finset.mem_univ _, ?_⟩
        dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]
        simp [Fin.ext_iff, graftForest_one]
      · refine Finset.mem_image.mpr
          ⟨{⟨0, by simp [T]⟩, ⟨1, by simp [T]⟩}, Finset.mem_univ _, ?_⟩
        dsimp only [T]; rw [inducedSubforest_graft_leafX_mul_eq]; simp [Fin.ext_iff]
      · exact Finset.mem_image.mpr ⟨Finset.univ, Finset.mem_univ _, inducedSubforest_univ T⟩
  rw [heq]
  have h1 : (1 : DecoratedForest PUnit PUnit) ∉ ({leafXForest PUnit.unit,
      leafXForest PUnit.unit * leafXForest PUnit.unit, leafΩForest PUnit.unit,
      graftForest PUnit.unit (leafXForest PUnit.unit), T} :
        Finset (DecoratedForest PUnit PUnit)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp [T])
  have h2 : leafXForest (Ω := PUnit) PUnit.unit ∉
      ({leafXForest PUnit.unit * leafXForest PUnit.unit, leafΩForest PUnit.unit,
        graftForest PUnit.unit (leafXForest PUnit.unit), T} :
          Finset (DecoratedForest PUnit PUnit)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg (fun F ↦ F.numXLeaves) h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp [T])
  have h3 : leafXForest (Ω := PUnit) PUnit.unit * leafXForest PUnit.unit ∉
      ({leafΩForest PUnit.unit, graftForest PUnit.unit (leafXForest PUnit.unit), T} :
        Finset (DecoratedForest PUnit PUnit)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.breadth h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp [T])
  have h4 : leafΩForest (X := PUnit) PUnit.unit ∉
      ({graftForest PUnit.unit (leafXForest PUnit.unit), T} :
        Finset (DecoratedForest PUnit PUnit)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp)
    · exact absurd (congrArg DecoratedForest.weight h) (by simp [T])
  have h5 : graftForest (X := PUnit) PUnit.unit (leafXForest PUnit.unit) ≠ T := fun h ↦
    absurd (congrArg DecoratedForest.weight h) (by simp [T])
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_pair h5]

end InducedSubforests

end Papers.arxiv_2508_18658
