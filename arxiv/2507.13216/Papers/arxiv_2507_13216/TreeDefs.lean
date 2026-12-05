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

public import Papers.arxiv_2507_13216.Defs

/-!
# $\mathcal{N}$-Trees, $\mathcal{N}$-Forests, Coarmoulds, and Linearizing Armoulds

This module defines unordered rooted $\mathcal{N}$-trees `NTree`, the free commutative monoid of
$\mathcal{N}$-forests `NForest`, grafting `NTree.attach`, tree/forest invariants (`size`,
`deg`, `height`, `weight`, `absWeight`, `multFactor`, `sym`), Ecalle's coarmould $D_\bullet(a)$
associated with a nonlinear part $a \in \tilde{\mathscr{P}}_\nu$, the submonoid
$\mathcal{F}^+(\mathcal{N})$, the linearizing armoulds $S^\bullet(q)$ and
$\tilde{S}^\bullet(\lambda)$, and the universal vanishing sets $V(\mathcal{N})$ and
$NV(\mathcal{N})$.

## Main declarations

- `RawTree`, `NTree`, `NForest`: canonical child-sorted rooted $\mathcal{N}$-trees and multiset
  $\mathcal{N}$-forests.
- `NTree.attach`, `NTree.children`, `NTree.rootLabel`, `NTree.bambooTree`: grafting and bamboo
  trees.
- `NForest.size`, `NForest.deg`, `NForest.height`, `NForest.weight`, `NForest.absWeight`,
  `NForest.multFactor`, `NForest.sym`: combinatorial invariants.
- `coarmould`, `coarmouldTree`: recursive definition of $D_F(a)$ and $D_T(a)$.
- `FPlus`, `armouldDiff`, `armouldVF`, `IsUnivVanishing`, `NonVanishingForest`: $\mathcal{F}^+$,
  $S^\bullet(q)$, $\tilde{S}^\bullet(\lambda)$, $V(\mathcal{N})$, and $NV(\mathcal{N})$.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- §3.2: `NTree`, `NForest`,
  `NTree.attach`, `NTree.bambooTree`, `NForest.size`, `NForest.deg`, `NForest.height`,
  `NForest.weight`, `NForest.absWeight`, `NForest.size_le_absWeight`.
- §3.3: `coarmould`, `coarmouldTree`.
- §3.5:
  `FPlus`, `armouldDiff`, `armouldVF`.
- §5.1: `IsUnivVanishing`, `NonVanishingForest`.
- Appendix A: `NForest.sym`, `NForest.symTree`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

@[expose] public section

/-- Ordered rooted `𝒩`-decorated trees prior to canonical child sorting. -/
inductive RawTree (ν : ℕ) : Type
  | node (label : NIndex ν) (children : List (RawTree ν)) : RawTree ν

end

public section

namespace RawTree

mutual
  /-- Structural decidable equality on `RawTree ν`. -/
  def decEqRaw {ν : ℕ} : (a b : RawTree ν) → Decidable (a = b)
    | .node n₁ cs₁, .node n₂ cs₂ =>
      match decEq n₁ n₂ with
      | isFalse h => isFalse fun h' ↦ h (RawTree.node.inj h').1
      | isTrue h₁ =>
        match decEqList cs₁ cs₂ with
        | isFalse h => isFalse fun h' ↦ h (RawTree.node.inj h').2
        | isTrue h₂ => isTrue (by subst h₁ h₂; rfl)

  /-- Structural decidable equality on lists of `RawTree ν`. -/
  def decEqList {ν : ℕ} : (l₁ l₂ : List (RawTree ν)) → Decidable (l₁ = l₂)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse fun h ↦ by cases h
    | _ :: _, [] => isFalse fun h ↦ by cases h
    | a :: as, b :: bs =>
      match decEqRaw a b, decEqList as bs with
      | isTrue ha, isTrue has => isTrue (by subst ha has; rfl)
      | isFalse ha, _ => isFalse fun h ↦ ha (List.cons.inj h).1
      | _, isFalse has => isFalse fun h ↦ has (List.cons.inj h).2
end

/-- Decidable equality instance on `RawTree ν`. -/
instance instDecidableEq (ν : ℕ) : DecidableEq (RawTree ν) := decEqRaw

private noncomputable def ordIndex {ν : ℕ} (n₁ n₂ : NIndex ν) : Ordering :=
  if n₁ < n₂ then .lt else if n₁ = n₂ then .eq else .gt

private lemma ordIndex_self {ν : ℕ} (n : NIndex ν) : ordIndex n n = .eq := by
  simp [ordIndex]

private lemma ordIndex_eq_iff {ν : ℕ} {n₁ n₂ : NIndex ν} :
    ordIndex n₁ n₂ = .eq ↔ n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · simp [ordIndex, h, ne_of_lt h]
  · simp [ordIndex]
  · simp [ordIndex, lt_asymm h, ne_of_gt h]

private lemma ordIndex_lt_iff {ν : ℕ} {n₁ n₂ : NIndex ν} :
    ordIndex n₁ n₂ = .lt ↔ n₁ < n₂ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · simp [ordIndex, h]
  · simp [ordIndex]
  · simp [ordIndex, lt_asymm h, ne_of_gt h]

private lemma ordIndex_swap {ν : ℕ} (n₁ n₂ : NIndex ν) :
    (ordIndex n₁ n₂).swap = ordIndex n₂ n₁ := by
  rcases lt_trichotomy n₁ n₂ with h | rfl | h
  · simp [ordIndex, h, lt_asymm h, ne_of_gt h]
  · simp [ordIndex]
  · simp [ordIndex, h, lt_asymm h, ne_of_gt h]

/-- Structural lexicographic comparison on `RawTree ν`. -/
noncomputable def cmp {ν : ℕ} : RawTree ν → RawTree ν → Ordering
  | .node n₁ cs₁, .node n₂ cs₂ =>
    (ordIndex n₁ n₂).then (cmpList cs₁ cs₂)
where
  /-- Lexicographic comparison on lists of `RawTree ν`. -/
  cmpList {ν : ℕ} : List (RawTree ν) → List (RawTree ν) → Ordering
    | [], [] => .eq
    | [], _ :: _ => .lt
    | _ :: _, [] => .gt
    | a :: as, b :: bs => (cmp a b).then (cmpList as bs)

private lemma cmp_self_eq {ν : ℕ} (t : RawTree ν) : cmp t t = .eq := by
  match t with
  | .node n cs =>
    simp only [cmp, ordIndex_self, Ordering.eq_then]
    exact cmpList_self_eq cs
where
  cmpList_self_eq {ν : ℕ} (cs : List (RawTree ν)) : cmp.cmpList cs cs = .eq := by
    match cs with
    | [] => rfl
    | a :: as =>
      simp only [cmp.cmpList, cmp_self_eq a, Ordering.eq_then]
      exact cmpList_self_eq as

private lemma eq_of_cmp_eq {ν : ℕ} {t₁ t₂ : RawTree ν} (h : cmp t₁ t₂ = .eq) : t₁ = t₂ := by
  match t₁, t₂ with
  | .node n₁ cs₁, .node n₂ cs₂ =>
    simp only [cmp] at h
    rcases Ordering.then_eq_eq.mp h with ⟨hn, hcs⟩
    have hn' : n₁ = n₂ := ordIndex_eq_iff.mp hn
    have hcs' : cs₁ = cs₂ := eq_of_cmpList_eq hcs
    subst hn' hcs'
    rfl
where
  eq_of_cmpList_eq {ν : ℕ} {l₁ l₂ : List (RawTree ν)}
      (h : cmp.cmpList l₁ l₂ = .eq) : l₁ = l₂ := by
    match l₁, l₂ with
    | [], [] => rfl
    | [], _ :: _ => simp [cmp.cmpList] at h
    | _ :: _, [] => simp [cmp.cmpList] at h
    | a :: as, b :: bs =>
      simp only [cmp.cmpList] at h
      rcases Ordering.then_eq_eq.mp h with ⟨hab, hrest⟩
      rw [eq_of_cmp_eq hab, eq_of_cmpList_eq hrest]

private lemma cmp_swap {ν : ℕ} (t₁ t₂ : RawTree ν) : (cmp t₁ t₂).swap = cmp t₂ t₁ := by
  match t₁, t₂ with
  | .node n₁ cs₁, .node n₂ cs₂ =>
    simp only [cmp, Ordering.swap_then, ordIndex_swap, cmpList_swap cs₁ cs₂]
where
  cmpList_swap {ν : ℕ} (l₁ l₂ : List (RawTree ν)) :
      (cmp.cmpList l₁ l₂).swap = cmp.cmpList l₂ l₁ := by
    match l₁, l₂ with
    | [], [] => rfl
    | [], _ :: _ => rfl
    | _ :: _, [] => rfl
    | a :: as, b :: bs =>
      simp only [cmp.cmpList, Ordering.swap_then, cmp_swap a b, cmpList_swap as bs]

private lemma cmp_lt_trans {ν : ℕ} {t₁ t₂ t₃ : RawTree ν}
    (h₁ : cmp t₁ t₂ = .lt) (h₂ : cmp t₂ t₃ = .lt) : cmp t₁ t₃ = .lt := by
  match t₁, t₂, t₃ with
  | .node n₁ cs₁, .node n₂ cs₂, .node n₃ cs₃ =>
    simp only [cmp] at h₁ h₂ ⊢
    rcases Ordering.then_eq_lt.mp h₁ with hn₁ | ⟨hn₁, hc₁⟩
    · rw [ordIndex_lt_iff] at hn₁
      rcases Ordering.then_eq_lt.mp h₂ with hn₂ | ⟨hn₂, _⟩
      · rw [ordIndex_lt_iff] at hn₂
        exact Ordering.then_eq_lt.mpr (Or.inl (ordIndex_lt_iff.mpr (lt_trans hn₁ hn₂)))
      · rw [ordIndex_eq_iff] at hn₂
        rw [hn₂] at hn₁
        exact Ordering.then_eq_lt.mpr (Or.inl (ordIndex_lt_iff.mpr hn₁))
    · rw [ordIndex_eq_iff] at hn₁
      subst hn₁
      rcases Ordering.then_eq_lt.mp h₂ with hn₂ | ⟨hn₂, hc₂⟩
      · exact Ordering.then_eq_lt.mpr (Or.inl hn₂)
      · exact Ordering.then_eq_lt.mpr (Or.inr ⟨hn₂, cmpList_lt_trans hc₁ hc₂⟩)
where
  cmpList_lt_trans {ν : ℕ} {l₁ l₂ l₃ : List (RawTree ν)}
      (h₁ : cmp.cmpList l₁ l₂ = .lt) (h₂ : cmp.cmpList l₂ l₃ = .lt) :
      cmp.cmpList l₁ l₃ = .lt := by
    match l₁, l₂, l₃ with
    | [], [], _ => simp [cmp.cmpList] at h₁
    | _ :: _, [], _ => simp [cmp.cmpList] at h₁
    | [], _ :: _, [] => simp [cmp.cmpList] at h₂
    | [], _ :: _, _ :: _ => rfl
    | _ :: _, _ :: _, [] => simp [cmp.cmpList] at h₂
    | a :: as, b :: bs, c :: cs =>
      simp only [cmp.cmpList] at h₁ h₂ ⊢
      rcases Ordering.then_eq_lt.mp h₁ with ha | ⟨ha, has⟩
      · rcases Ordering.then_eq_lt.mp h₂ with hb | ⟨hb, _⟩
        · exact Ordering.then_eq_lt.mpr (Or.inl (cmp_lt_trans ha hb))
        · rw [eq_of_cmp_eq hb] at ha
          exact Ordering.then_eq_lt.mpr (Or.inl ha)
      · rw [eq_of_cmp_eq ha]
        rcases Ordering.then_eq_lt.mp h₂ with hb | ⟨hb, hbs⟩
        · exact Ordering.then_eq_lt.mpr (Or.inl hb)
        · exact Ordering.then_eq_lt.mpr (Or.inr ⟨hb, cmpList_lt_trans has hbs⟩)

/-- Canonical total order on `RawTree ν` used to sort child lists. -/
noncomputable instance instLinearOrder (ν : ℕ) : LinearOrder (RawTree ν) where
  le a b := cmp a b ≠ .gt
  lt a b := cmp a b = .lt
  le_refl a := by rw [cmp_self_eq]; decide
  le_trans a b c hab hbc := by
    rcases hc : cmp a b with _ | _ | _
    · rcases hd : cmp b c with _ | _ | _
      · have heq := cmp_lt_trans hc hd
        simp [heq]
      · rw [eq_of_cmp_eq hd] at hc; simp [hc]
      · exact absurd hd hbc
    · rw [eq_of_cmp_eq hc]; exact hbc
    · exact absurd hc hab
  lt_iff_le_not_ge a b := by
    have hsw := cmp_swap a b
    cases ha : cmp a b <;> cases hb : cmp b a <;> simp_all
  le_antisymm a b hab hba := by
    rcases ha : cmp a b with _ | _ | _
    · have hb : cmp b a = .gt := by rw [← cmp_swap a b, ha]; rfl
      exact absurd hb hba
    · exact eq_of_cmp_eq ha
    · exact absurd ha hab
  le_total a b := by
    have hsw := cmp_swap a b
    cases ha : cmp a b <;> cases hb : cmp b a <;> simp_all
  toDecidableLE a b := inferInstanceAs (Decidable (cmp a b ≠ .gt))
  toDecidableLT a b := inferInstanceAs (Decidable (cmp a b = .lt))
  toDecidableEq := instDecidableEq ν

/-- Canonical child-sorted representative predicate on `RawTree ν`. -/
def canonProp {ν : ℕ} : RawTree ν → Prop
  | .node _ cs => cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, canonProp c

theorem canonProp_node_iff {ν : ℕ} {n : NIndex ν} {cs : List (RawTree ν)} :
    canonProp (.node n cs) ↔ cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, canonProp c := by
  rw [canonProp]

/-- Size (number of vertices) of a `RawTree ν`. -/
def size {ν : ℕ} : RawTree ν → ℕ
  | .node _ cs => 1 + (cs.map size).sum

theorem size_pos {ν : ℕ} (t : RawTree ν) : 1 ≤ t.size := by
  cases t; simp [size]

/-- Height of a `RawTree ν`. -/
def height {ν : ℕ} : RawTree ν → ℕ
  | .node _ cs => 1 + (cs.map height).foldr max 0

/-- Weight `‖t‖ ∈ ℤ^ν` of a `RawTree ν`. -/
def weight {ν : ℕ} : RawTree ν → (Fin ν → ℤ)
  | .node n cs => (n : Fin ν → ℤ) + (cs.map weight).sum

/-- Predicate asserting that every subtree of `t` has weight in `𝒩`. -/
def HasAllNonlinSubtrees {ν : ℕ} : RawTree ν → Prop
  | .node n cs => IsNonlinIndex ν (weight (.node n cs)) ∧ ∀ c ∈ cs, c.HasAllNonlinSubtrees

theorem hasAllNonlinSubtrees_node_iff {ν : ℕ} {n : NIndex ν} {cs : List (RawTree ν)} :
    HasAllNonlinSubtrees (.node n cs) ↔
      IsNonlinIndex ν (weight (.node n cs)) ∧ ∀ c ∈ cs, c.HasAllNonlinSubtrees := by
  rw [HasAllNonlinSubtrees]

/-- Product `∏_σ (q^{\hat{σ}} - 1)^{-1}` over all vertices `σ` of `t`. -/
noncomputable def prodDiff {ν : ℕ} (q : Fin ν → ℂ) : RawTree ν → ℂ
  | .node n cs => (cPowZ q (weight (.node n cs)) - 1)⁻¹ * (cs.map (prodDiff q)).prod

/-- Product `∏_σ (λ · \hat{σ})^{-1}` over all vertices `σ` of `t`. -/
noncomputable def prodVF {ν : ℕ} (lam : Fin ν → ℂ) : RawTree ν → ℂ
  | .node n cs => (cDotZ lam (weight (.node n cs)))⁻¹ * (cs.map (prodVF lam)).prod

@[simp]
theorem prodDiff_node {ν : ℕ} (q : Fin ν → ℂ) (n : NIndex ν) (cs : List (RawTree ν)) :
    prodDiff q (.node n cs) =
      (cPowZ q (weight (.node n cs)) - 1)⁻¹ * (cs.map (prodDiff q)).prod := by
  rw [prodDiff]

@[simp]
theorem prodVF_node {ν : ℕ} (lam : Fin ν → ℂ) (n : NIndex ν) (cs : List (RawTree ν)) :
    prodVF lam (.node n cs) =
      (cDotZ lam (weight (.node n cs)))⁻¹ * (cs.map (prodVF lam)).prod := by
  rw [prodVF]

end RawTree

end

@[expose] public section

/-- Canonical unordered rooted `𝒩`-tree (`\mathcal{T}(\mathcal{N})`). -/
abbrev NTree (ν : ℕ) := { t : RawTree ν // t.canonProp }

/-- Free commutative monoid of `𝒩`-forests (`\mathcal{F}(\mathcal{N})`). -/
@[ext]
structure NForest (ν : ℕ) : Type where
  /-- Multiset of connected tree components of the forest. -/
  trees : Multiset (NTree ν)
  deriving DecidableEq

end

public section

namespace NForest

/-- Empty `𝒩`-forest `∅`. -/
instance instOne (ν : ℕ) : One (NForest ν) where
  one := ⟨0⟩

/-- Disjoint-union forest product. -/
instance instMul (ν : ℕ) : Mul (NForest ν) where
  mul F₁ F₂ := ⟨F₁.trees + F₂.trees⟩

/-- Free commutative monoid structure on `𝒩`-forests. -/
instance instCommMonoid (ν : ℕ) : CommMonoid (NForest ν) where
  mul_assoc a b c := by ext1; exact add_assoc a.trees b.trees c.trees
  one_mul a := by ext1; exact zero_add a.trees
  mul_one a := by ext1; exact add_zero a.trees
  mul_comm a b := by ext1; exact add_comm a.trees b.trees
  npow := npowRec

@[simp]
theorem trees_one (ν : ℕ) : (1 : NForest ν).trees = 0 := by rfl

@[simp]
theorem trees_mul {ν : ℕ} (F₁ F₂ : NForest ν) : (F₁ * F₂).trees = F₁.trees + F₂.trees := by rfl

/-- Embed a single `𝒩`-tree as a degree-`1` `𝒩`-forest. -/
def singleton {ν : ℕ} (T : NTree ν) : NForest ν := ⟨{T}⟩

@[simp]
theorem trees_singleton {ν : ℕ} (T : NTree ν) : (singleton T).trees = {T} := by rfl

/-- Canonical sorted list of trees of a forest. -/
noncomputable def sortedTrees {ν : ℕ} (F : NForest ν) : List (NTree ν) :=
  F.trees.sort (· ≤ ·)

theorem multiset_sortedTrees {ν : ℕ} (F : NForest ν) :
    Multiset.ofList F.sortedTrees = F.trees :=
  Multiset.sort_eq F.trees (· ≤ ·)

theorem pairwise_sortedTrees {ν : ℕ} (F : NForest ν) :
    F.sortedTrees.Pairwise (· ≤ ·) :=
  F.trees.pairwise_sort (· ≤ ·)

@[simp]
theorem sortedTrees_one (ν : ℕ) : (1 : NForest ν).sortedTrees = [] := by
  simp [sortedTrees]

@[simp]
theorem sortedTrees_singleton {ν : ℕ} (T : NTree ν) : (singleton T).sortedTrees = [T] := by
  simp [sortedTrees, singleton]

theorem mem_sortedTrees_iff {ν : ℕ} {F : NForest ν} {T : NTree ν} :
    T ∈ F.sortedTrees ↔ T ∈ F.trees := by
  rw [← Multiset.mem_coe, F.multiset_sortedTrees]

end NForest

namespace NTree

/-- Root decoration `N_T(ρ_T)` of an `𝒩`-tree. -/
def rootLabel {ν : ℕ} (T : NTree ν) : NIndex ν :=
  match T.1 with | .node n _ => n

/-- Forest of immediate subtrees attached under the root of `T`. -/
def children {ν : ℕ} (T : NTree ν) : NForest ν :=
  ⟨Multiset.ofList <|
    match h : T.1 with
    | .node _ cs =>
      cs.attach.map fun ⟨c, hc⟩ ↦
        ⟨c, by
          have hT := T.2
          rw [h, RawTree.canonProp_node_iff] at hT
          exact hT.2 c hc⟩⟩

/-- Grafting operation `n ↶ F` creating an `𝒩`-tree with root `n` over forest `F`. -/
noncomputable def attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) : NTree ν :=
  ⟨.node n (F.sortedTrees.map Subtype.val), by
    rw [RawTree.canonProp_node_iff]
    refine ⟨?_, ?_⟩
    · exact F.pairwise_sortedTrees.map Subtype.val fun _ _ h ↦ h
    · intro c hc
      rw [List.mem_map] at hc
      rcases hc with ⟨⟨x, hx⟩, _, rfl⟩
      exact hx⟩

@[simp]
theorem rootLabel_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (attach n F).rootLabel = n := by rfl

@[simp]
theorem children_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (attach n F).children = F := by
  ext1
  simp only [children, attach]
  rw [← F.multiset_sortedTrees]
  congr 1
  refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ Subtype.ext ?_
  · simp
  · simp

@[simp]
theorem attach_rootLabel_children {ν : ℕ} (T : NTree ν) :
    attach T.rootLabel T.children = T := by
  apply Subtype.ext
  rcases T with ⟨t, ht⟩
  cases t with
  | node n cs =>
    simp only [attach, rootLabel]
    congr 1
    have hcanon : cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, c.canonProp :=
      RawTree.canonProp_node_iff.mp ht
    have hperm :
        ((NForest.sortedTrees (children ⟨.node n cs, ht⟩)).map Subtype.val).Perm cs := by
      rw [← Multiset.coe_eq_coe]
      have hs := congrArg (Multiset.map Subtype.val)
        (children ⟨.node n cs, ht⟩).multiset_sortedTrees
      have hmap : (List.map (fun ⟨c, hc⟩ ↦ (⟨c, by
            rw [RawTree.canonProp_node_iff] at ht
            exact ht.2 c hc⟩ : NTree ν)) cs.attach).map Subtype.val = cs := by
        refine List.ext_getElem ?_ fun k hk₁ hk₂ ↦ ?_
        · simp
        · simp
      simpa [children, List.map_map, Function.comp_def, hmap] using hs
    have hsort :
        ((NForest.sortedTrees (children ⟨.node n cs, ht⟩)).map Subtype.val).Pairwise
          (· ≤ ·) :=
      (children ⟨.node n cs, ht⟩).pairwise_sortedTrees.map Subtype.val fun _ _ h ↦ h
    exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ ↦ le_antisymm h₁ h₂) hsort hcanon.1

/-- Inductive principle for `Prop` on `NTree ν` via `attach n F`. -/
theorem indOnAttach {ν : ℕ} {P : NTree ν → Prop}
    (h : ∀ (n : NIndex ν) (F : NForest ν), (∀ T ∈ F.trees, P T) → P (attach n F)) :
    ∀ T : NTree ν, P T := by
  intro T
  induction hsz : T.1.size using Nat.strong_induction_on generalizing T with
  | ind k ihk =>
    rcases T with ⟨t, ht⟩
    cases t with
    | node n cs =>
      let F := children ⟨.node n cs, ht⟩
      have ih : ∀ U ∈ F.trees, P U := by
        intro U hU
        have hcs : U.1 ∈ cs := by
          simp only [F, children, Multiset.mem_coe, List.mem_map, List.mem_attach,
            true_and, Subtype.exists] at hU
          rcases hU with ⟨c, hc, _, rfl⟩
          exact hc
        have hle : U.1.size ≤ (cs.map RawTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hcs)
        have hlt : U.1.size < k := by
          rw [← hsz, RawTree.size]
          omega
        exact ihk U.1.size hlt U rfl
      have heq : attach n F = ⟨.node n cs, ht⟩ := attach_rootLabel_children ⟨.node n cs, ht⟩
      rw [← heq]
      exact h n F ih

/-- Size (vertex count) of an `𝒩`-tree. -/
def size {ν : ℕ} (T : NTree ν) : ℕ := T.1.size

theorem size_pos {ν : ℕ} (T : NTree ν) : 1 ≤ T.size := T.1.size_pos

theorem size_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (attach n F).size = 1 + (F.trees.map size).sum := by
  simp only [size, attach, RawTree.size, List.map_map]
  congr 1
  conv_rhs => rw [← F.multiset_sortedTrees]
  rfl

/-- Height of an `𝒩`-tree (`≥ 1`). -/
def height {ν : ℕ} (T : NTree ν) : ℕ := T.1.height

theorem height_pos {ν : ℕ} (T : NTree ν) : 1 ≤ T.height := by
  rcases T with ⟨⟨n, cs⟩, ht⟩
  simp [height, RawTree.height]

/-- Weight `‖T‖ ∈ ℤ^ν` of an `𝒩`-tree (sum of vertex decorations). -/
def weight {ν : ℕ} (T : NTree ν) : Fin ν → ℤ := T.1.weight

/-- Bamboo tree `[n_1, …, n_r]` obtained by iterated unary grafting. -/
noncomputable def bambooTree {ν : ℕ} (n : NIndex ν) : List (NIndex ν) → NTree ν
  | [] => attach n 1
  | m :: ms => attach n (NForest.singleton (bambooTree m ms))

@[simp]
theorem bambooTree_nil {ν : ℕ} (n : NIndex ν) : bambooTree n [] = attach n 1 := by rfl

@[simp]
theorem bambooTree_cons {ν : ℕ} (n m : NIndex ν) (ms : List (NIndex ν)) :
    bambooTree n (m :: ms) = attach n (NForest.singleton (bambooTree m ms)) := by rfl

end NTree

namespace NForest

/-- Number of vertices `#F` of an `𝒩`-forest. -/
def size {ν : ℕ} (F : NForest ν) : ℕ := (F.trees.map NTree.size).sum

@[simp]
theorem size_one (ν : ℕ) : (1 : NForest ν).size = 0 := by simp [size]

@[simp]
theorem size_singleton {ν : ℕ} (T : NTree ν) : (singleton T).size = T.size := by simp [size]

@[simp]
theorem size_mul {ν : ℕ} (F₁ F₂ : NForest ν) : (F₁ * F₂).size = F₁.size + F₂.size := by
  simp [size]

@[simp]
theorem size_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (NTree.attach n F).size = 1 + F.size := by
  rw [NTree.size_attach, size]

theorem size_children_lt {ν : ℕ} (T : NTree ν) : T.children.size < T.size := by
  have h := size_attach T.rootLabel T.children
  rw [NTree.attach_rootLabel_children] at h
  omega

theorem size_mem_le {ν : ℕ} {F : NForest ν} {T : NTree ν} (hT : T ∈ F.trees) :
    T.size ≤ F.size :=
  Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) T.size (Multiset.mem_map_of_mem _ hT)

theorem size_eq_zero_iff {ν : ℕ} {F : NForest ν} : F.size = 0 ↔ F = 1 := by
  constructor
  · intro h
    ext1
    by_contra hne
    rcases Multiset.exists_mem_of_ne_zero hne with ⟨T, hT⟩
    have h1 := T.size_pos
    have h2 := size_mem_le hT
    omega
  · rintro rfl; simp

/-- Degree `deg(F)` of an `𝒩`-forest (number of tree components / roots). -/
def deg {ν : ℕ} (F : NForest ν) : ℕ := F.trees.card

@[simp]
theorem deg_one (ν : ℕ) : (1 : NForest ν).deg = 0 := by simp [deg]

@[simp]
theorem deg_singleton {ν : ℕ} (T : NTree ν) : (singleton T).deg = 1 := by simp [deg]

@[simp]
theorem deg_mul {ν : ℕ} (F₁ F₂ : NForest ν) : (F₁ * F₂).deg = F₁.deg + F₂.deg := by
  simp [deg]

theorem deg_le_size {ν : ℕ} (F : NForest ν) : F.deg ≤ F.size := by
  rcases F with ⟨m⟩
  induction m using Multiset.induction with
  | empty => simp [deg, size]
  | cons a s ih =>
    simp only [deg, size, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have := a.size_pos
    omega

/-- Height `h(F)` of an `𝒩`-forest (`0` for the empty forest). -/
def height {ν : ℕ} (F : NForest ν) : ℕ := F.trees.toFinset.sup NTree.height

@[simp]
theorem height_one (ν : ℕ) : (1 : NForest ν).height = 0 := by simp [height]

@[simp]
theorem height_singleton {ν : ℕ} (T : NTree ν) : (singleton T).height = T.height := by
  simp [height]

theorem height_mul {ν : ℕ} (F₁ F₂ : NForest ν) :
    (F₁ * F₂).height = max F₁.height F₂.height := by
  simp [height, Multiset.toFinset_add, Finset.sup_union]

private lemma foldr_max_map_eq_sup {ν : ℕ} (F : NForest ν) :
    (F.sortedTrees.map NTree.height).foldr max 0 = F.height := by
  rw [height]
  have hmem : ∀ x, x ∈ F.sortedTrees ↔ x ∈ F.trees.toFinset := by
    intro x; rw [mem_sortedTrees_iff, Multiset.mem_toFinset]
  have h1 :
      ∀ l : List (NTree ν), (l.map NTree.height).foldr max 0 = l.toFinset.sup NTree.height := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp [ih]
  rw [h1]
  congr 1
  ext x
  simpa [List.mem_toFinset] using hmem x

@[simp]
theorem height_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (NTree.attach n F).height = 1 + F.height := by
  simp only [NTree.height, NTree.attach, RawTree.height, List.map_map]
  rw [← foldr_max_map_eq_sup F]
  rfl

/-- Weight `‖F‖ ∈ ℤ^ν` of an `𝒩`-forest. -/
def weight {ν : ℕ} (F : NForest ν) : Fin ν → ℤ := (F.trees.map NTree.weight).sum

@[simp]
theorem weight_one (ν : ℕ) : (1 : NForest ν).weight = 0 := by simp [weight]

@[simp]
theorem weight_singleton {ν : ℕ} (T : NTree ν) : (singleton T).weight = T.weight := by
  simp [weight]

@[simp]
theorem weight_mul {ν : ℕ} (F₁ F₂ : NForest ν) :
    (F₁ * F₂).weight = F₁.weight + F₂.weight := by
  simp [weight]

@[simp]
theorem weight_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (NTree.attach n F).weight = (n : Fin ν → ℤ) + F.weight := by
  simp only [NTree.weight, NTree.attach, RawTree.weight, List.map_map]
  congr 1
  change (F.sortedTrees.map NTree.weight).sum = (F.trees.map NTree.weight).sum
  rw [← Multiset.sum_coe, ← Multiset.map_coe, F.multiset_sortedTrees]

/-- Total weight `|‖F‖| = ∑_i ‖F‖_i` as a natural number (always `≥ #F`). -/
def absWeight {ν : ℕ} (F : NForest ν) : ℕ := (vecSum F.weight).toNat

theorem size_le_vecSum_weight_tree {ν : ℕ} (T : NTree ν) :
    (T.size : ℤ) ≤ vecSum T.weight := by
  induction T using NTree.indOnAttach with
  | h n F ih =>
    rw [NTree.size_attach, weight_attach, vecSum_add]
    have hn : (1 : ℤ) ≤ vecSum n := n.one_le_vecSum
    have hF : ((F.trees.map NTree.size).sum : ℤ) ≤ vecSum F.weight := by
      clear hn
      rcases F with ⟨m⟩
      induction m using Multiset.induction with
      | empty => simp [weight]
      | cons a s ihs =>
        simp only [weight, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add,
          vecSum_add] at ih ihs ⊢
        exact add_le_add (ih a (Multiset.mem_cons_self a s))
          (ihs fun x hx ↦ ih x (Multiset.mem_cons_of_mem hx))
    omega

theorem size_le_vecSum_weight {ν : ℕ} (F : NForest ν) : (F.size : ℤ) ≤ vecSum F.weight := by
  rcases F with ⟨m⟩
  induction m using Multiset.induction with
  | empty => simp [size, weight]
  | cons a s ih =>
    have h1 := size_le_vecSum_weight_tree a
    simp only [size, weight, Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, vecSum_add] at ih ⊢
    exact add_le_add h1 ih

theorem vecSum_weight_nonneg {ν : ℕ} (F : NForest ν) : 0 ≤ vecSum F.weight :=
  le_trans (Nat.cast_nonneg _) (size_le_vecSum_weight F)

@[simp]
theorem natCast_absWeight {ν : ℕ} (F : NForest ν) : (F.absWeight : ℤ) = vecSum F.weight :=
  Int.toNat_of_nonneg (vecSum_weight_nonneg F)

theorem size_le_absWeight {ν : ℕ} (F : NForest ν) : F.size ≤ F.absWeight := by
  have := size_le_vecSum_weight F
  rw [← natCast_absWeight] at this
  exact Int.ofNat_le.mp this

@[simp]
theorem absWeight_one (ν : ℕ) : (1 : NForest ν).absWeight = 0 := by simp [absWeight]

@[simp]
theorem absWeight_mul {ν : ℕ} (F₁ F₂ : NForest ν) :
    (F₁ * F₂).absWeight = F₁.absWeight + F₂.absWeight := by
  apply Int.ofNat.inj
  simp [natCast_absWeight, vecSum_add]

@[simp]
theorem absWeight_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    (singleton (NTree.attach n F)).absWeight = n.absWeight + F.absWeight := by
  apply Int.ofNat.inj
  simp [natCast_absWeight, vecSum_add]

theorem absWeight_eq_zero_iff {ν : ℕ} {F : NForest ν} : F.absWeight = 0 ↔ F = 1 := by
  constructor
  · intro h
    have hsz := F.size_le_absWeight
    rw [h] at hsz
    exact size_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hsz)
  · rintro rfl; simp

/-- Multiplicity factorial `d_1! ⋯ d_r!` of an `𝒩`-forest. -/
def multFactor {ν : ℕ} (F : NForest ν) : ℕ :=
  ∏ T ∈ F.trees.toFinset, (F.trees.count T).factorial

theorem multFactor_pos {ν : ℕ} (F : NForest ν) : 0 < F.multFactor :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

@[simp]
theorem multFactor_one (ν : ℕ) : (1 : NForest ν).multFactor = 1 := by simp [multFactor]

@[simp]
theorem multFactor_singleton {ν : ℕ} (T : NTree ν) : (singleton T).multFactor = 1 := by
  simp [multFactor, singleton]

mutual
  /-- Symmetry factor `sym(F)` of an `𝒩`-forest (`\mathrm{sym}(F)` in Appendix A). -/
  def sym {ν : ℕ} (F : NForest ν) : ℕ :=
    ∏ T ∈ F.trees.toFinset.attach,
      (F.trees.count T.1).factorial * (symTree T.1) ^ (F.trees.count T.1)
  termination_by 2 * F.size + 1
  decreasing_by
    have hmem : T.1 ∈ F.trees := Multiset.mem_toFinset.mp T.2
    have hle : T.1.size ≤ F.size := size_mem_le hmem
    omega

  /-- Symmetry factor `sym(T)` of an `𝒩`-tree. -/
  def symTree {ν : ℕ} (T : NTree ν) : ℕ := sym T.children
  termination_by 2 * T.size
  decreasing_by
    have := size_children_lt T
    omega
end

theorem sym_pos {ν : ℕ} (F : NForest ν) : 0 < F.sym := by
  rw [sym]
  exact Finset.prod_pos fun ⟨T, hT⟩ _ ↦
    Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (symTree_pos T))
termination_by 2 * F.size + 1
decreasing_by
  have hmem : T ∈ F.trees := Multiset.mem_toFinset.mp hT
  have := size_mem_le hmem
  omega
where
  symTree_pos {ν : ℕ} (T : NTree ν) : 0 < symTree T := by
    rw [symTree]
    exact sym_pos T.children
  termination_by 2 * T.size
  decreasing_by
    have := size_children_lt T
    omega

@[simp]
theorem sym_one (ν : ℕ) : (1 : NForest ν).sym = 1 := by
  rw [sym]; simp

@[simp]
theorem symTree_attach {ν : ℕ} (n : NIndex ν) (F : NForest ν) :
    symTree (NTree.attach n F) = F.sym := by
  rw [symTree, NTree.children_attach]

@[simp]
theorem sym_singleton {ν : ℕ} (T : NTree ν) : (singleton T).sym = symTree T := by
  rw [sym]
  simp only [singleton]
  rw [Finset.prod_attach (f := fun x ↦
    (({T} : Multiset (NTree ν)).count x).factorial *
      (symTree x) ^ (({T} : Multiset (NTree ν)).count x))]
  simp

/-! ### Coarmould `D_•(a)` (`§3.3`), `ℱ^+(𝒩)`, and armoulds `S^•(q), S̃^•(λ)` (`§3.5`) -/

/-- Ordered differential operator associated to an arbitrary tree-operator and list of trees. -/
noncomputable def orderedForestOp {ν : ℕ} (op : NTree ν → FormalSeries ν → FormalSeries ν) :
    List (NTree ν) → FormalOp ν
  | [] => LinearMap.id
  | U :: rest =>
    ∑ i : Fin ν,
      (Algebra.lsmul ℂ ℂ (FormalSeries ν) (op U (MvPowerSeries.X i))) ∘ₗ
        ((orderedForestOp op rest) ∘ₗ (MvPowerSeries.pderiv i).toLinearMap)

@[simp]
theorem orderedForestOp_nil {ν : ℕ} (op : NTree ν → FormalSeries ν → FormalSeries ν) :
    orderedForestOp op [] = LinearMap.id := by rfl

@[simp]
theorem orderedForestOp_cons {ν : ℕ} (op : NTree ν → FormalSeries ν → FormalSeries ν)
    (U : NTree ν) (rest : List (NTree ν)) :
    orderedForestOp op (U :: rest) =
      ∑ i : Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν) (op U (MvPowerSeries.X i))) ∘ₗ
          ((orderedForestOp op rest) ∘ₗ (MvPowerSeries.pderiv i).toLinearMap) := by rfl

private lemma orderedForestOp_congr {ν : ℕ}
    {op₁ op₂ : NTree ν → FormalSeries ν → FormalSeries ν} (l : List (NTree ν))
    (h : ∀ T ∈ l, ∀ i : Fin ν, op₁ T (MvPowerSeries.X i) = op₂ T (MvPowerSeries.X i)) :
    orderedForestOp op₁ l = orderedForestOp op₂ l := by
  induction l with
  | nil => rfl
  | cons U rest ih =>
    simp only [orderedForestOp_cons]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h U List.mem_cons_self i, ih fun T hT j ↦ h T (List.mem_cons_of_mem _ hT) j]

mutual
  /-- Coarmould `D_F(a)` associated with a nonlinear part `a ∈ \tilde{\mathscr{P}}_ν`
  (`lemdefDbulf`). -/
  noncomputable def coarmould {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) : FormalOp ν :=
    ((F.multFactor : ℂ)⁻¹) •
      orderedForestOp
        (fun T ↦ if _ : T ∈ F.trees then coarmouldTree a T else 0)
        F.sortedTrees
  termination_by 2 * F.size + 1
  decreasing_by
    have hle : T.size ≤ F.size := size_mem_le ‹T ∈ F.trees›
    omega

  /-- Tree-indexed coarmould `D_T(a)` defined recursively by
  `D_{n ↶ F} = ∑_i D_F(a_{i,n} z^{n+e_i}) ∂_i`. -/
  noncomputable def coarmouldTree {ν : ℕ} (a : NonlinPart ν) (T : NTree ν) : FormalOp ν :=
    ∑ i : Fin ν,
      (Algebra.lsmul ℂ ℂ (FormalSeries ν)
        (coarmould a T.children
          (a.aCoeff i T.rootLabel • MvPowerSeries.monomial (T.rootLabel.shiftNat i) 1))) ∘ₗ
        (MvPowerSeries.pderiv i).toLinearMap
  termination_by 2 * T.size
  decreasing_by
    have := size_children_lt T
    omega
end

theorem coarmould_def {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) :
    coarmould a F =
      ((F.multFactor : ℂ)⁻¹) •
        orderedForestOp (fun T φ ↦ coarmouldTree a T φ) F.sortedTrees := by
  conv_lhs => rw [coarmould]
  congr 1
  refine orderedForestOp_congr F.sortedTrees fun T hT _ ↦ ?_
  have hmem : T ∈ F.trees := F.mem_sortedTrees_iff.mp hT
  rw [dite_eq_left hmem]

@[simp]
theorem coarmould_one {ν : ℕ} (a : NonlinPart ν) : coarmould a 1 = LinearMap.id := by
  rw [coarmould_def]
  simp [orderedForestOp_nil]

theorem coarmouldTree_eq {ν : ℕ} (a : NonlinPart ν) (T : NTree ν) :
    coarmouldTree a T =
      ∑ i : Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν)
          (coarmould a T.children
            (a.aCoeff i T.rootLabel • MvPowerSeries.monomial (T.rootLabel.shiftNat i) 1))) ∘ₗ
          (MvPowerSeries.pderiv i).toLinearMap := by
  rw [coarmouldTree]

@[simp]
theorem coarmould_singleton {ν : ℕ} (a : NonlinPart ν) (T : NTree ν) :
    coarmould a (singleton T) = coarmouldTree a T := by
  rw [coarmould_def]
  simp only [multFactor_singleton, Nat.cast_one, inv_one, one_smul, sortedTrees_singleton,
    orderedForestOp_cons, orderedForestOp_nil, LinearMap.id_comp]
  rw [coarmouldTree_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.lsmul_apply, smul_eq_mul,
    Derivation.coeFn_coe, MvPowerSeries.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem coarmould_attach {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν) (F : NForest ν) :
    coarmould a (singleton (NTree.attach n F)) =
      ∑ i : Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν)
          (coarmould a F (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1))) ∘ₗ
          (MvPowerSeries.pderiv i).toLinearMap := by
  rw [coarmould_singleton, coarmouldTree_eq, NTree.children_attach, NTree.rootLabel_attach]

/-- Submonoid `ℱ^+(𝒩) ⊂ ℱ(𝒩)` of forests whose every subtree weight lies in `𝒩`. -/
def FPlus {ν : ℕ} (F : NForest ν) : Prop :=
  ∀ T ∈ F.trees, T.1.HasAllNonlinSubtrees

@[simp]
theorem fPlus_one (ν : ℕ) : FPlus (1 : NForest ν) := by
  intro T hT; simp at hT

@[simp]
theorem fPlus_mul {ν : ℕ} {F₁ F₂ : NForest ν} :
    FPlus (F₁ * F₂) ↔ FPlus F₁ ∧ FPlus F₂ := by
  simp only [FPlus, trees_mul, Multiset.mem_add]
  exact ⟨fun h ↦ ⟨fun T hT ↦ h T (Or.inl hT), fun T hT ↦ h T (Or.inr hT)⟩,
    fun ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)⟩

@[simp]
theorem fPlus_singleton_attach {ν : ℕ} {n : NIndex ν} {F : NForest ν} :
    FPlus (singleton (NTree.attach n F)) ↔
      FPlus F ∧ IsNonlinIndex ν ((n : Fin ν → ℤ) + F.weight) := by
  simp only [FPlus, trees_singleton, Multiset.mem_singleton, forall_eq]
  have h1 : (NTree.attach n F).1.HasAllNonlinSubtrees ↔
      IsNonlinIndex ν ((n : Fin ν → ℤ) + F.weight) ∧
        ∀ c ∈ F.sortedTrees.map Subtype.val, c.HasAllNonlinSubtrees := by
    rw [NTree.attach, RawTree.hasAllNonlinSubtrees_node_iff]
    refine and_congr ?_ Iff.rfl
    have hw : RawTree.weight (.node n (F.sortedTrees.map Subtype.val)) =
        (n : Fin ν → ℤ) + F.weight := by
      simpa [NTree.weight, NTree.attach] using weight_attach n F
    rw [hw]
  rw [h1, and_comm]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h T hT
    have hmem : T.1 ∈ F.sortedTrees.map Subtype.val :=
      List.mem_map_of_mem (F.mem_sortedTrees_iff.mpr hT)
    exact h T.1 hmem
  · intro h c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨T, hT, rfl⟩
    exact h T (F.mem_sortedTrees_iff.mp hT)

/-- Linearizing armould `S^F(q)` for diffeomorphisms (`DefSbulqnu`). -/
noncomputable def armouldDiff {ν : ℕ} (q : Fin ν → ℂ) (F : NForest ν) : ℂ :=
  by classical exact if FPlus F then (F.trees.map fun T ↦ T.1.prodDiff q).prod else 0

/-- Linearizing armould `\tilde{S}^F(λ)` for vector fields (`DefSbulqnu`). -/
noncomputable def armouldVF {ν : ℕ} (lam : Fin ν → ℂ) (F : NForest ν) : ℂ :=
  by classical exact if FPlus F then (F.trees.map fun T ↦ T.1.prodVF lam).prod else 0

@[simp]
theorem armouldDiff_one {ν : ℕ} (q : Fin ν → ℂ) : armouldDiff q 1 = 1 := by
  classical
  simp [armouldDiff]

@[simp]
theorem armouldVF_one {ν : ℕ} (lam : Fin ν → ℂ) : armouldVF lam 1 = 1 := by
  classical
  simp [armouldVF]

theorem armouldDiff_eq_zero_of_not_fPlus {ν : ℕ} {q : Fin ν → ℂ} {F : NForest ν}
    (h : ¬ FPlus F) : armouldDiff q F = 0 := by
  classical
  simp [armouldDiff, h]

theorem armouldVF_eq_zero_of_not_fPlus {ν : ℕ} {lam : Fin ν → ℂ} {F : NForest ν}
    (h : ¬ FPlus F) : armouldVF lam F = 0 := by
  classical
  simp [armouldVF, h]

/-- Universal vanishing forest predicate `F ∈ V(𝒩)` (`D_F(a) = 0` for all
`a ∈ \tilde{\mathscr{P}}_ν`). -/
def IsUnivVanishing {ν : ℕ} (F : NForest ν) : Prop :=
  ∀ a : NonlinPart ν, coarmould a F = 0

/-- Non-vanishing forest predicate `F ∈ NV(𝒩)` (`defunivvanish`). -/
def NonVanishingForest {ν : ℕ} (F : NForest ν) : Prop :=
  ¬ IsUnivVanishing F

theorem isUnivVanishing_def {ν : ℕ} (F : NForest ν) :
    IsUnivVanishing F = ∀ a : NonlinPart ν, coarmould a F = 0 := by rfl

theorem nonVanishingForest_def {ν : ℕ} (F : NForest ν) :
    NonVanishingForest F = ¬ IsUnivVanishing F := by rfl

end NForest

end

end Papers.arxiv_2507_13216
