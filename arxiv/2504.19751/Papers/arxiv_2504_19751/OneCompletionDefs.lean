module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Koutsoutis, Kilian Krause, Chun-Hung
   Liu, Mirza Redzic, Torsten Ueckerdt, "On the Relation Between Treewidth, Tree-Independence
   Number, and Tree-Chromatic Number of Graphs", arXiv:2504.19751,
   https://arxiv.org/abs/2504.19751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.TreeParameters
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum

/-!
# 1-Completion of a Simple Graph and Preservation of Tree-Chromatic Number

This module formalizes the *1-completion* $C(H)$ of a simple graph $H$ (Section 2 of Koutsoutis,
Krause, Liu, Redzic, and Ueckerdt) and proves that taking the 1-completion preserves the
tree-chromatic number whenever $H$ has at least one edge (`lemma:completion-treex`).

## Main declarations

* `Papers.arxiv_2504_19751.oneCompletion`: the 1-completion $C(H)$ on `V ⊕ Hᶜ.edgeSet`, with
  `oneCompletion_def`, `oneCompletion_adj_iff`, and `@[simp]` adjacency characterizations.
* `Papers.arxiv_2504_19751.oneCompletion_neighborSet_inr`,
  `Papers.arxiv_2504_19751.oneCompletion_neighborSet_inr_mk`,
  `Papers.arxiv_2504_19751.oneCompletion_ncard_neighborSet_inr`,
  `Papers.arxiv_2504_19751.oneCompletion_degree_inr`: exact degree-`2` neighbor structure of
  each subdivision vertex `.inr e`.
* `Papers.arxiv_2504_19751.oneCompletionInduceInlIso`,
  `Papers.arxiv_2504_19751.oneCompletionIsoCongr`: induced-subgraph embedding of `H` and
  isomorphism congruence of `oneCompletion`.
* `Papers.arxiv_2504_19751.treeChromaticNum_oneCompletion_eq`:
  `(oneCompletion H).treeChromaticNum = H.treeChromaticNum` when `H.edgeSet.Nonempty`.

## Source correspondence

* Definition of 1-completion $C(H)$ (`main.tex:304-305`) — `oneCompletion`, `oneCompletion_def`,
  `oneCompletion_adj_iff`, `oneCompletion_ncard_neighborSet_inr`, `oneCompletion_degree_inr`.
* `\label{lemma:completion-treex}` (`main.tex:320-322`) — `treeChromaticNum_oneCompletion_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_19751

open SimpleGraph

/-! ### 1. Definition and Basic API of `oneCompletion` -/

section OneCompletionAPI

/-- The *1-completion* $C(H)$ of a simple graph `H`, obtained from `H` by adding, for each
non-edge $e = \{u, v\}$ of `H` (`e : Hᶜ.edgeSet`), a new degree-`2` vertex `.inr e` adjacent to
`.inl u` and `.inl v`. -/
def oneCompletion {V : Type*} (H : SimpleGraph V) : SimpleGraph (V ⊕ Hᶜ.edgeSet) where
  Adj
    | .inl u, .inl v => H.Adj u v
    | .inl u, .inr e => u ∈ e.1
    | .inr e, .inl u => u ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (u | e₁) (v | e₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by
    rintro (u | e) h
    · exact H.loopless.irrefl u h
    · exact h⟩

/-- Definitional expansion of adjacency in `oneCompletion H`. -/
theorem oneCompletion_def {V : Type*} (H : SimpleGraph V) (x y : V ⊕ Hᶜ.edgeSet) :
    (oneCompletion H).Adj x y =
      match x, y with
      | .inl u, .inl v => H.Adj u v
      | .inl u, .inr e => u ∈ e.1
      | .inr e, .inl u => u ∈ e.1
      | .inr _, .inr _ => False := by
  unfold oneCompletion
  rfl

/-- Characterization of adjacency in `oneCompletion H`. -/
theorem oneCompletion_adj_iff {V : Type*} (H : SimpleGraph V) (x y : V ⊕ Hᶜ.edgeSet) :
    (oneCompletion H).Adj x y ↔
      match x, y with
      | .inl u, .inl v => H.Adj u v
      | .inl u, .inr e => u ∈ e.1
      | .inr e, .inl u => u ∈ e.1
      | .inr _, .inr _ => False := by
  rw [oneCompletion_def]

@[simp]
theorem oneCompletion_adj_inl_inl {V : Type*} (H : SimpleGraph V) (u v : V) :
    (oneCompletion H).Adj (.inl u) (.inl v) ↔ H.Adj u v := by
  rw [oneCompletion_adj_iff]

@[simp]
theorem oneCompletion_adj_inl_inr {V : Type*} (H : SimpleGraph V) (u : V) (e : Hᶜ.edgeSet) :
    (oneCompletion H).Adj (.inl u) (.inr e) ↔ u ∈ e.1 := by
  rw [oneCompletion_adj_iff]

@[simp]
theorem oneCompletion_adj_inr_inl {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet) (u : V) :
    (oneCompletion H).Adj (.inr e) (.inl u) ↔ u ∈ e.1 := by
  rw [oneCompletion_adj_iff]

@[simp]
theorem oneCompletion_adj_inr_inr {V : Type*} (H : SimpleGraph V) (e₁ e₂ : Hᶜ.edgeSet) :
    (oneCompletion H).Adj (.inr e₁) (.inr e₂) ↔ False := by
  rw [oneCompletion_adj_iff]

/-- Canonical graph embedding of `H` into the left summand of `oneCompletion H`. -/
def oneCompletionInlEmbedding {V : Type*} (H : SimpleGraph V) : H ↪g oneCompletion H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := by
    intro u v
    simp

@[simp]
theorem oneCompletionInlEmbedding_apply {V : Type*} (H : SimpleGraph V) (u : V) :
    oneCompletionInlEmbedding H u = .inl u := by
  unfold oneCompletionInlEmbedding
  rfl

/-- Canonical isomorphism identifying `(oneCompletion H).induce (Set.range Sum.inl)` with `H`. -/
def oneCompletionInduceInlIso {V : Type*} (H : SimpleGraph V) :
    (oneCompletion H).induce (Set.range Sum.inl) ≃g H where
  toFun
    | ⟨.inl u, _⟩ => u
    | ⟨.inr _, h⟩ => absurd h (by simp)
  invFun u := ⟨.inl u, ⟨u, rfl⟩⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => absurd h (by simp)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | _, hx⟩ ⟨_ | _, hy⟩
    · simp
    · exact absurd hy (by simp)
    · exact absurd hx (by simp)
    · exact absurd hx (by simp)

@[simp]
theorem oneCompletionInduceInlIso_apply {V : Type*} (H : SimpleGraph V) (u : V)
    (hu : Sum.inl u ∈ Set.range (Sum.inl : V → V ⊕ Hᶜ.edgeSet)) :
    oneCompletionInduceInlIso H ⟨.inl u, hu⟩ = u := by
  unfold oneCompletionInduceInlIso
  rfl

@[simp]
theorem oneCompletionInduceInlIso_symm_apply {V : Type*} (H : SimpleGraph V) (u : V) :
    (oneCompletionInduceInlIso H).symm u = ⟨.inl u, ⟨u, rfl⟩⟩ := by
  unfold oneCompletionInduceInlIso
  rfl

/-- Graph isomorphisms preserve membership in the complement edge set under `Sym2.map`. -/
theorem map_mem_compl_edgeSet_iff {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) {s : Sym2 V} : Sym2.map e s ∈ H₂ᶜ.edgeSet ↔ s ∈ H₁ᶜ.edgeSet := by
  induction s using Sym2.ind with
  | _ u v => simp [SimpleGraph.mem_edgeSet, e.map_adj_iff, e.injective.eq_iff]

/-- Graph isomorphism congruence for `oneCompletion`. -/
def oneCompletionIsoCongr {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) : oneCompletion H₁ ≃g oneCompletion H₂ where
  toEquiv := Equiv.sumCongr e.toEquiv
    { toFun := fun s ↦ ⟨Sym2.map e s.1, (map_mem_compl_edgeSet_iff e).mpr s.2⟩
      invFun := fun s ↦ ⟨Sym2.map e.symm s.1, (map_mem_compl_edgeSet_iff e.symm).mpr s.2⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map])
      right_inv := fun ⟨t, _⟩ ↦ Subtype.ext (by simp [Sym2.map_map]) }
  map_rel_iff' := by
    rintro (u | s₁) (v | s₂)
    · simp [e.map_adj_iff]
    · simp [Sym2.mem_map, e.injective.eq_iff]
    · simp [Sym2.mem_map, e.injective.eq_iff]
    · simp

@[simp]
theorem oneCompletionIsoCongr_inl {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (u : V) :
    oneCompletionIsoCongr e (.inl u) = .inl (e u) := by
  unfold oneCompletionIsoCongr
  rfl

@[simp]
theorem oneCompletionIsoCongr_inr {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (s : H₁ᶜ.edgeSet) :
    oneCompletionIsoCongr e (.inr s) =
      .inr ⟨Sym2.map e s.1, (map_mem_compl_edgeSet_iff e).mpr s.2⟩ := by
  unfold oneCompletionIsoCongr
  rfl

@[simp]
theorem oneCompletionIsoCongr_symm_inl {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (u : W) :
    (oneCompletionIsoCongr e).symm (.inl u) = .inl (e.symm u) := by
  unfold oneCompletionIsoCongr
  rfl

@[simp]
theorem oneCompletionIsoCongr_symm_inr {V W : Type*} {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
    (e : H₁ ≃g H₂) (s : H₂ᶜ.edgeSet) :
    (oneCompletionIsoCongr e).symm (.inr s) =
      .inr ⟨Sym2.map e.symm s.1, (map_mem_compl_edgeSet_iff e.symm).mpr s.2⟩ := by
  unfold oneCompletionIsoCongr
  rfl

/-- The neighbor set of a subdivision vertex `.inr e` in `oneCompletion H` consists precisely of
the `.inl`-images of the two endpoints of `e`. -/
theorem oneCompletion_neighborSet_inr {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet) :
    (oneCompletion H).neighborSet (.inr e) = Sum.inl '' {u : V | u ∈ e.1} := by
  ext (u | e')
  · simp [SimpleGraph.mem_neighborSet]
  · simp [SimpleGraph.mem_neighborSet]

/-- Explicit two-element form of the neighbor set of `.inr ⟨s(u, v), he⟩` in `oneCompletion H`. -/
theorem oneCompletion_neighborSet_inr_mk {V : Type*} (H : SimpleGraph V) {u v : V}
    (he : s(u, v) ∈ Hᶜ.edgeSet) :
    (oneCompletion H).neighborSet (.inr ⟨s(u, v), he⟩) = {.inl u, .inl v} := by
  ext (w | e')
  · simp [SimpleGraph.mem_neighborSet, Sym2.mem_iff]
  · simp [SimpleGraph.mem_neighborSet]

/-- Every subdivision vertex `.inr e` has finite neighbor set in `oneCompletion H`. -/
theorem oneCompletion_finite_neighborSet_inr {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet) :
    ((oneCompletion H).neighborSet (.inr e)).Finite := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    rw [oneCompletion_neighborSet_inr_mk]
    exact Set.toFinite ({Sum.inl u, Sum.inl v} : Set (V ⊕ Hᶜ.edgeSet))

/-- Every subdivision vertex `.inr e` has exactly `2` neighbors in `oneCompletion H`. -/
theorem oneCompletion_ncard_neighborSet_inr {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet) :
    ((oneCompletion H).neighborSet (.inr e)).ncard = 2 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ u v =>
    have hne : u ≠ v := (Hᶜ.mem_edgeSet.mp hs).1
    rw [oneCompletion_neighborSet_inr_mk]
    exact Set.ncard_pair (fun h ↦ hne (Sum.inl.inj h))

/-- Every subdivision vertex `.inr e` has degree `2` in `oneCompletion H`. -/
theorem oneCompletion_degree_inr {V : Type*} (H : SimpleGraph V) (e : Hᶜ.edgeSet)
    [Fintype ((oneCompletion H).neighborSet (.inr e))] :
    (oneCompletion H).degree (.inr e) = 2 := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact oneCompletion_ncard_neighborSet_inr H e

/-- The neighbor set of an original vertex `.inl u` in `oneCompletion H`. -/
theorem oneCompletion_neighborSet_inl {V : Type*} (H : SimpleGraph V) (u : V) :
    (oneCompletion H).neighborSet (.inl u) =
      Sum.inl '' H.neighborSet u ∪ Sum.inr '' {e : Hᶜ.edgeSet | u ∈ e.1} := by
  ext (v | e)
  · simp [SimpleGraph.mem_neighborSet]
  · simp [SimpleGraph.mem_neighborSet]

/-- The subdivision vertices `Set.range Sum.inr` form an independent set in `oneCompletion H`. -/
theorem oneCompletion_isIndepSet_range_inr {V : Type*} (H : SimpleGraph V) :
    (oneCompletion H).IsIndepSet (Set.range (Sum.inr : Hᶜ.edgeSet → V ⊕ Hᶜ.edgeSet)) := by
  rintro _ ⟨e₁, rfl⟩ _ ⟨e₂, rfl⟩ _ hadj
  exact (oneCompletion_adj_inr_inr H e₁ e₂).mp hadj

end OneCompletionAPI

/-! ### 2. Preservation of Tree-Chromatic Number (`lemma:completion-treex`) -/

section CompletionTreeChromaticNum

/-- Attaching a family of leaf vertices `L` to a base graph `T₀` along `parent : L → I`. -/
private def attachLeaves {I L : Type*} (T₀ : SimpleGraph I) (parent : L → I) :
    SimpleGraph (I ⊕ L) where
  Adj
    | .inl t₁, .inl t₂ => T₀.Adj t₁ t₂
    | .inl t, .inr l => parent l = t
    | .inr l, .inl t => parent l = t
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (t₁ | l₁) (t₂ | l₂) h
    · exact h.symm
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨by
    rintro (t | l) h
    · exact T₀.loopless.irrefl t h
    · exact h⟩

private lemma attachLeaves_adj_inl_inl {I L : Type*} {T₀ : SimpleGraph I} {parent : L → I}
    {t₁ t₂ : I} : (attachLeaves T₀ parent).Adj (.inl t₁) (.inl t₂) ↔ T₀.Adj t₁ t₂ := Iff.rfl

private lemma attachLeaves_adj_inl_inr {I L : Type*} {T₀ : SimpleGraph I} {parent : L → I}
    {t : I} {l : L} : (attachLeaves T₀ parent).Adj (.inl t) (.inr l) ↔ parent l = t := Iff.rfl

private lemma attachLeaves_adj_inr_inl {I L : Type*} {T₀ : SimpleGraph I} {parent : L → I}
    {l : L} {t : I} : (attachLeaves T₀ parent).Adj (.inr l) (.inl t) ↔ parent l = t := Iff.rfl

private lemma attachLeaves_adj_inr_inr {I L : Type*} {T₀ : SimpleGraph I} {parent : L → I}
    {l₁ l₂ : L} : (attachLeaves T₀ parent).Adj (.inr l₁) (.inr l₂) ↔ False := Iff.rfl

private def attachLeavesInduceInlIso {I L : Type*} (T₀ : SimpleGraph I) (parent : L → I) :
    (attachLeaves T₀ parent).induce (Set.range Sum.inl) ≃g T₀ where
  toFun
    | ⟨.inl t, _⟩ => t
    | ⟨.inr _, h⟩ => absurd h (by simp)
  invFun t := ⟨.inl t, ⟨t, rfl⟩⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, h⟩ => absurd h (by simp)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | _, hx⟩ ⟨_ | _, hy⟩
    exacts [Iff.rfl, absurd hy (by simp), absurd hx (by simp), absurd hx (by simp)]

private lemma attachLeaves_adj_inr_eq {I L : Type*} {T₀ : SimpleGraph I} {parent : L → I}
    {l : L} {z : I ⊕ L} (h : (attachLeaves T₀ parent).Adj (.inr l) z) :
    z = .inl (parent l) := by
  cases z with
  | inl t => exact congrArg Sum.inl ((attachLeaves_adj_inr_inl).mp h).symm
  | inr l' => exact False.elim ((attachLeaves_adj_inr_inr).mp h)

private lemma attachLeaves_isTree {I L : Type*} {T₀ : SimpleGraph I} (hT₀ : T₀.IsTree)
    (parent : L → I) : (attachLeaves T₀ parent).IsTree := by
  classical
  let T := attachLeaves T₀ parent
  have hconn : T.Connected := by
    obtain ⟨t₀⟩ := hT₀.connected.nonempty
    refine (connected_iff _).mpr ⟨?_, ⟨.inl t₀⟩⟩
    let inlHom : T₀ →g T := ⟨Sum.inl, fun h ↦ h⟩
    have reach_from_t₀ : ∀ z : I ⊕ L, T.Reachable (.inl t₀) z := by
      rintro (t | l)
      · exact (hT₀.connected t₀ t).map inlHom
      · exact ((hT₀.connected t₀ (parent l)).map inlHom).trans
          (Adj.reachable (show T.Adj (.inl (parent l)) (.inr l) from rfl))
    exact fun z₁ z₂ ↦ (reach_from_t₀ z₁).symm.trans (reach_from_t₀ z₂)
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  by_cases hleaf : ∃ l : L, Sum.inr l ∈ c.support
  · obtain ⟨l, hl⟩ := hleaf
    let c' := c.rotate (.inr l) hl
    have hc' : c'.IsCycle := hc.rotate hl
    have hsnd : c'.snd = .inl (parent l) :=
      attachLeaves_adj_inr_eq (c'.adj_snd hc'.not_nil)
    have hpen : c'.penultimate = .inl (parent l) :=
      attachLeaves_adj_inr_eq (c'.adj_penultimate hc'.not_nil).symm
    exact hc'.snd_ne_penultimate (hsnd.trans hpen.symm)
  · have hsupp : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : I → I ⊕ L) := by
      intro z hz
      cases z with
      | inl t => exact ⟨t, rfl⟩
      | inr l => exact (hleaf ⟨l, hz⟩).elim
    exact hT₀.isAcyclic ((c.induce _ hsupp).map (attachLeavesInduceInlIso T₀ parent).toHom)
      ((Walk.IsCycle.of_map ((Walk.map_induce c hsupp).symm ▸ hc)).map
        (attachLeavesInduceInlIso T₀ parent).injective)

private def flip01 {k : ℕ} (hk : 2 ≤ k) (c : Fin k) : Fin k :=
  if c.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

private lemma flip01_ne {k : ℕ} (hk : 2 ≤ k) (c : Fin k) : flip01 hk c ≠ c := by
  intro heq
  by_cases h0 : c.val = 0
  · have hval := congrArg Fin.val heq
    simp only [flip01, h0, ↓reduceIte] at hval
    omega
  · have hval := congrArg Fin.val heq
    simp only [flip01, h0, ↓reduceIte] at hval
    exact h0 hval.symm

/-- If `H` is a finite simple graph with at least one edge, then its 1-completion has the same
tree-chromatic number as `H`. -/
theorem treeChromaticNum_oneCompletion_eq {V : Type*} [Finite V]
    (H : SimpleGraph V) (hE : H.edgeSet.Nonempty) :
    (oneCompletion H).treeChromaticNum = H.treeChromaticNum := by
  classical
  refine le_antisymm ?_ ?_
  · let k : ℕ := H.treeChromaticNum
    obtain ⟨n, T_H, X_H, hTD_H, hcol_H⟩ :=
      hasTreeChromaticNumLe_iff.mp H.hasTreeChromaticNumLe_treeChromaticNum
    have hk : 2 ≤ k := by
      obtain ⟨e₀, he₀⟩ := hE
      induction e₀ using Sym2.ind with
      | _ u₀ v₀ =>
        exact two_le_treeChromaticNum_of_adj (H.mem_edgeSet.mp he₀)
    let E₁ : Set Hᶜ.edgeSet := {e : Hᶜ.edgeSet | ∃ t : Fin n, ∀ u : V, u ∈ e.1 → u ∈ X_H t}
    let E₂ : Set Hᶜ.edgeSet := E₁ᶜ
    let parent : E₁ → Fin n := fun e ↦ Classical.choose e.2
    have hparent : ∀ e : E₁, ∀ u : V, u ∈ e.1.1 → u ∈ X_H (parent e) :=
      fun e ↦ Classical.choose_spec e.2
    let T : SimpleGraph (Fin n ⊕ E₁) := attachLeaves T_H parent
    have hT : T.IsTree := attachLeaves_isTree hTD_H.isTree parent
    let Y : Fin n ⊕ E₁ → Set (V ⊕ Hᶜ.edgeSet)
      | .inl t => Sum.inl '' X_H t ∪ Sum.inr '' E₂
      | .inr e => insert (.inr e.1) (Sum.inl '' {u : V | u ∈ e.1.1})
    have hmem_inl_inl : ∀ t u, .inl u ∈ Y (.inl t) ↔ u ∈ X_H t := by
      intro t u
      simp [Y]
    have hmem_inr_inl : ∀ t e, .inr e ∈ Y (.inl t) ↔ e ∈ E₂ := by
      intro t e
      simp [Y]
    have hmem_inl_inr : ∀ e₀ u, .inl u ∈ Y (.inr e₀) ↔ u ∈ e₀.1.1 := by
      intro e₀ u
      simp [Y]
    have hmem_inr_inr : ∀ e₀ e, .inr e ∈ Y (.inr e₀) ↔ e = e₀.1 := by
      intro e₀ e
      simp [Y]
    have hTD : (oneCompletion H).IsTreeDecomposition T Y := by
      refine ⟨hT, ?_, ?_, ?_⟩
      · ext x
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        cases x with
        | inl u =>
          obtain ⟨t, ht⟩ := hTD_H.exists_mem_of_vertex u
          exact ⟨.inl t, (hmem_inl_inl t u).mpr ht⟩
        | inr e =>
          by_cases he : e ∈ E₁
          · exact ⟨.inr ⟨e, he⟩, (hmem_inr_inr ⟨e, he⟩ e).mpr rfl⟩
          · obtain ⟨t₀⟩ := hTD_H.isTree.connected.nonempty
            exact ⟨.inl t₀, (hmem_inr_inl t₀ e).mpr he⟩
      · rintro (u | e₁) (v | e₂) hadj
        · obtain ⟨t, hu, hv⟩ :=
            hTD_H.exists_bag_of_adj ((oneCompletion_adj_inl_inl H u v).mp hadj)
          exact ⟨.inl t, (hmem_inl_inl t u).mpr hu, (hmem_inl_inl t v).mpr hv⟩
        · have hu : u ∈ e₂.1 := (oneCompletion_adj_inl_inr H u e₂).mp hadj
          by_cases he : e₂ ∈ E₁
          · exact ⟨.inr ⟨e₂, he⟩, (hmem_inl_inr ⟨e₂, he⟩ u).mpr hu,
              (hmem_inr_inr ⟨e₂, he⟩ e₂).mpr rfl⟩
          · obtain ⟨t, ht⟩ := hTD_H.exists_mem_of_vertex u
            exact ⟨.inl t, (hmem_inl_inl t u).mpr ht, (hmem_inr_inl t e₂).mpr he⟩
        · have hv : v ∈ e₁.1 := (oneCompletion_adj_inr_inl H e₁ v).mp hadj
          by_cases he : e₁ ∈ E₁
          · exact ⟨.inr ⟨e₁, he⟩, (hmem_inr_inr ⟨e₁, he⟩ e₁).mpr rfl,
              (hmem_inl_inr ⟨e₁, he⟩ v).mpr hv⟩
          · obtain ⟨t, ht⟩ := hTD_H.exists_mem_of_vertex v
            exact ⟨.inl t, (hmem_inr_inl t e₁).mpr he, (hmem_inl_inl t v).mpr ht⟩
        · exact ((oneCompletion_adj_inr_inr H e₁ e₂).mp hadj).elim
      · rintro (u | e)
        · let F : Set (Fin n ⊕ E₁) := {t | .inl u ∈ Y t}
          have hlift : ∀ {t₁ t₂ : Fin n} (ht₁ : u ∈ X_H t₁) (ht₂ : u ∈ X_H t₂),
              (T.induce F).Reachable ⟨.inl t₁, (hmem_inl_inl t₁ u).mpr ht₁⟩
                ⟨.inl t₂, (hmem_inl_inl t₂ u).mpr ht₂⟩ := by
            intro t₁ t₂ ht₁ ht₂
            obtain ⟨p⟩ := hTD_H.preconnected_fiber u ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
            let φ : T_H.induce {t | u ∈ X_H t} →g T.induce F :=
              { toFun := fun x ↦ ⟨.inl x.1, (hmem_inl_inl x.1 u).mpr x.2⟩
                map_rel' := fun hadj ↦ hadj }
            exact ⟨p.map φ⟩
          have htoInl : ∀ a : F,
              ∃ t : Fin n, ∃ ht : u ∈ X_H t,
                (T.induce F).Reachable a ⟨.inl t, (hmem_inl_inl t u).mpr ht⟩ := by
            rintro ⟨t | e', ha⟩
            · have ht : u ∈ X_H t := (hmem_inl_inl t u).mp ha
              exact ⟨t, ht, Reachable.refl _⟩
            · have hue : u ∈ e'.1.1 := (hmem_inl_inr e' u).mp ha
              have ht : u ∈ X_H (parent e') := hparent e' u hue
              have hadj : (T.induce F).Adj ⟨.inr e', ha⟩
                  ⟨.inl (parent e'), (hmem_inl_inl (parent e') u).mpr ht⟩ := rfl
              exact ⟨parent e', ht, hadj.reachable⟩
          intro a b
          obtain ⟨t₁, ht₁, ha⟩ := htoInl a
          obtain ⟨t₂, ht₂, hb⟩ := htoInl b
          exact ha.trans ((hlift ht₁ ht₂).trans hb.symm)
        · by_cases he : e ∈ E₁
          · have hsub : {t : Fin n ⊕ E₁ | .inr e ∈ Y t} = {.inr ⟨e, he⟩} := by
              ext (t | e')
              · simp [hmem_inr_inl, E₂, he]
              · simp only [Set.mem_ofPred_eq, hmem_inr_inr, Set.mem_singleton_iff, Sum.inr.injEq]
                exact ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ congrArg Subtype.val h.symm⟩
            rw [show (T.induce {t | .inr e ∈ Y t}).Preconnected ↔
                (T.induce ({.inr ⟨e, he⟩} : Set (Fin n ⊕ E₁))).Preconnected by rw [hsub]]
            rintro ⟨x, hx⟩ ⟨y, hy⟩
            obtain rfl : x = .inr ⟨e, he⟩ := hx
            obtain rfl : y = .inr ⟨e, he⟩ := hy
            exact Reachable.refl _
          · have hrange : {t : Fin n ⊕ E₁ | .inr e ∈ Y t} = Set.range Sum.inl := by
              ext (t | e')
              · simp [hmem_inr_inl, E₂, he]
              · simp only [Set.mem_ofPred_eq, hmem_inr_inr, Set.mem_range, reduceCtorEq,
                  exists_false, iff_false]
                intro heq
                exact he (heq ▸ e'.2)
            rw [show (T.induce {t | .inr e ∈ Y t}).Preconnected ↔
                (T.induce (Set.range (Sum.inl : Fin n → Fin n ⊕ E₁))).Preconnected by rw [hrange]]
            exact (attachLeavesInduceInlIso T_H parent).preconnected_iff.mpr
              hTD_H.isTree.connected.preconnected
    refine treeChromaticNum_le_iff.mpr (HasTreeChromaticNumLe.of_finite hTD ?_)
    rintro (t | e)
    · obtain ⟨c⟩ := hcol_H t
      have uniq_of_E₂ : ∀ e : Hᶜ.edgeSet, e ∈ E₂ →
          ∀ u₁ ∈ X_H t, u₁ ∈ e.1 → ∀ u₂ ∈ X_H t, u₂ ∈ e.1 → u₁ = u₂ := by
        intro ⟨s, hs⟩ he₂ u₁ hu₁ h₁ u₂ hu₂ h₂
        induction s using Sym2.ind with
        | _ a b =>
          by_contra hne
          apply he₂
          refine ⟨t, fun w hw ↦ ?_⟩
          simp only [Sym2.mem_iff] at h₁ h₂ hw
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact (hne rfl).elim
          · rcases hw with rfl | rfl <;> assumption
          · rcases hw with rfl | rfl <;> assumption
          · exact (hne rfl).elim
      let colorFn : Y (.inl t) → Fin k := fun ⟨x, hx⟩ ↦
        match x with
        | .inl u => c ⟨u, (hmem_inl_inl t u).mp hx⟩
        | .inr e =>
          if h : ∃ u : V, u ∈ X_H t ∧ u ∈ e.1 then
            flip01 hk (c ⟨h.choose, h.choose_spec.1⟩)
          else
            ⟨0, by omega⟩
      refine ⟨Coloring.mk colorFn ?_⟩
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
      cases x₁ with
      | inl u₁ =>
        cases x₂ with
        | inl u₂ =>
          have hadjH : (H.induce (X_H t)).Adj ⟨u₁, (hmem_inl_inl t u₁).mp hx₁⟩
              ⟨u₂, (hmem_inl_inl t u₂).mp hx₂⟩ :=
            (oneCompletion_adj_inl_inl H u₁ u₂).mp hadj
          exact c.valid hadjH
        | inr e =>
          have hu₁ : u₁ ∈ X_H t := (hmem_inl_inl t u₁).mp hx₁
          have hue : u₁ ∈ e.1 := (oneCompletion_adj_inl_inr H u₁ e).mp hadj
          have he₂ : e ∈ E₂ := (hmem_inr_inl t e).mp hx₂
          have hex : ∃ u : V, u ∈ X_H t ∧ u ∈ e.1 := ⟨u₁, hu₁, hue⟩
          have heq : hex.choose = u₁ :=
            uniq_of_E₂ e he₂ hex.choose hex.choose_spec.1 hex.choose_spec.2 u₁ hu₁ hue
          have hc_eq : c ⟨hex.choose, hex.choose_spec.1⟩ = c ⟨u₁, hu₁⟩ := by
            congr 1
            exact Subtype.ext heq
          dsimp only [colorFn]
          simp only [hex, ↓reduceDIte, hc_eq]
          exact (flip01_ne hk (c ⟨u₁, hu₁⟩)).symm
      | inr e =>
        cases x₂ with
        | inl u₂ =>
          have hu₂ : u₂ ∈ X_H t := (hmem_inl_inl t u₂).mp hx₂
          have hue : u₂ ∈ e.1 := (oneCompletion_adj_inr_inl H e u₂).mp hadj
          have he₂ : e ∈ E₂ := (hmem_inr_inl t e).mp hx₁
          have hex : ∃ u : V, u ∈ X_H t ∧ u ∈ e.1 := ⟨u₂, hu₂, hue⟩
          have heq : hex.choose = u₂ :=
            uniq_of_E₂ e he₂ hex.choose hex.choose_spec.1 hex.choose_spec.2 u₂ hu₂ hue
          have hc_eq : c ⟨hex.choose, hex.choose_spec.1⟩ = c ⟨u₂, hu₂⟩ := by
            congr 1
            exact Subtype.ext heq
          dsimp only [colorFn]
          simp only [hex, ↓reduceDIte, hc_eq]
          exact flip01_ne hk (c ⟨u₂, hu₂⟩)
        | inr e' =>
          exact ((oneCompletion_adj_inr_inr H e e').mp hadj).elim
    · let colorFn : Y (.inr e) → Fin k := fun ⟨x, _⟩ ↦
        match x with
        | .inl _ => ⟨0, by omega⟩
        | .inr _ => ⟨1, by omega⟩
      refine ⟨Coloring.mk colorFn ?_⟩
      rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
      cases x₁ with
      | inl u₁ =>
        cases x₂ with
        | inl u₂ =>
          have hu₁ : u₁ ∈ e.1.1 := (hmem_inl_inr e u₁).mp hx₁
          have hu₂ : u₂ ∈ e.1.1 := (hmem_inl_inr e u₂).mp hx₂
          have hadjH : H.Adj u₁ u₂ := (oneCompletion_adj_inl_inl H u₁ u₂).mp hadj
          have hne : u₁ ≠ u₂ := H.ne_of_adj hadjH
          rcases e with ⟨⟨s, hs⟩, _⟩
          induction s using Sym2.ind with
          | _ a b =>
            have hs_eq : s(u₁, u₂) = s(a, b) := by
              simp only [Sym2.mem_iff] at hu₁ hu₂
              rcases hu₁ with rfl | rfl <;> rcases hu₂ with rfl | rfl
              · exact (hne rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (hne rfl).elim
            have hnot : ¬ H.Adj u₁ u₂ := (Hᶜ.mem_edgeSet.mp (hs_eq ▸ hs)).2
            exact (hnot hadjH).elim
        | inr _ =>
          intro hcol
          have hval : (0 : ℕ) = 1 := congrArg Fin.val hcol
          omega
      | inr e₁ =>
        cases x₂ with
        | inl _ =>
          intro hcol
          have hval : (1 : ℕ) = 0 := congrArg Fin.val hcol
          omega
        | inr e₂ =>
          exact ((oneCompletion_adj_inr_inr H e₁ e₂).mp hadj).elim
  · rw [← (oneCompletionInduceInlIso H).treeChromaticNum_eq]
    exact (oneCompletion H).treeChromaticNum_induce_le (Set.range Sum.inl)

end CompletionTreeChromaticNum

end Papers.arxiv_2504_19751
