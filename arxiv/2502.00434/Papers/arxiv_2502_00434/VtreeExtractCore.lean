module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.TseitinForgetting

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Binary-Tree Vtree Extraction Core

Supporting infrastructure for `\label{lemma:stepOne}` of Alexis de Colnet, Stefan Szeider, and
Tianwei Zhang, *Compilation and Fast Model Counting beyond CNF* (`arXiv:2502.00434`):

1. `BinRootedSetup`: rooted binary trees defined by parent/rank/child-list data, proved to be
   `SimpleGraph.IsTree`.
2. `BinRootedSetup.extractVtree` and `BinRootedSetup.extractPos`: bottom-up vtree extraction and
   top-down position labeling from injective leaf labels.
3. `BinRootedSetup.extractBag` and `BinRootedSetup.cleanExtractTD`: retracting leaf positions onto
   their parent internal positions everywhere except the unique witness leaf, and intersecting with
   a connected vertex subset `Rc` containing all labeled leaves, yielding a width-`≤ 1` (bag size
   `≤ 2`) tree decomposition of `τ.toGraph` whose bags vanish outside `Rc` and place each leaf
   variable exclusively at its witness leaf.

## Main declarations

- `Papers.«arxiv-2502.00434».BinRootedSetup`
- `Papers.«arxiv-2502.00434».BinRootedSetup.extractVtree`
- `Papers.«arxiv-2502.00434».BinRootedSetup.extractVtree_spec`
- `Papers.«arxiv-2502.00434».BinRootedSetup.cleanExtractTD`

## Source correspondence

Internal extraction and leaf-retraction machinery supporting `\label{lemma:stepOne}` in
`main.tex` §4.2 (completed in `VtreeExtraction.lean`).
-/

public section

namespace Papers.arxiv_2502_00434

section ParentRankTree

variable {α : Type*}

/-- Undirected graph induced by a parent map whose rank strictly decreases toward the root `r₀`. -/
@[expose] def parentGraph (r₀ : α) (par : α → α) (rank : α → ℕ)
    (hdec : ∀ u, u ≠ r₀ → rank (par u) < rank u) : SimpleGraph α where
  Adj u v := (u ≠ r₀ ∧ par u = v) ∨ (v ≠ r₀ ∧ par v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hne, heq⟩ | ⟨hne, heq⟩ <;>
    · have := hdec u hne; rw [heq] at this; omega⟩

private lemma isTree_parentGraph (r₀ : α) (par : α → α) (rank : α → ℕ)
    (hdec : ∀ u, u ≠ r₀ → rank (par u) < rank u) :
    (parentGraph r₀ par rank hdec).IsTree := by
  let G := parentGraph r₀ par rank hdec
  have to_r₀ : ∀ k : ℕ, ∀ u : α, rank u < k → G.Reachable u r₀ := by
    intro k
    induction k with
    | zero => intro u hu; omega
    | succ k ih =>
      intro u hu
      by_cases h : u = r₀
      · subst h; exact .refl _
      · exact (SimpleGraph.Adj.reachable (.inl ⟨h, rfl⟩ : G.Adj u (par u))).trans
          (ih (par u) (Nat.lt_of_lt_of_le (hdec u h) (Nat.lt_succ_iff.mp hu)))
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff _).mpr
      ⟨fun a b ↦ (to_r₀ (rank a + 1) a (Nat.lt_succ_self _)).trans
        (to_r₀ (rank b + 1) b (Nat.lt_succ_self _)).symm, ⟨r₀⟩⟩
  have hacyc : G.IsAcyclic := by
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq rank ?_
    intro v u w hvu hvw hu hv
    have eq_par : ∀ {x}, G.Adj v x → rank x ≤ rank v → x = par v := by
      intro x hadj hle
      rcases hadj with ⟨_, rfl⟩ | ⟨hx, rfl⟩
      · rfl
      · have := hdec x hx; omega
    exact (eq_par hvu hu).trans (eq_par hvw hv).symm
  exact ⟨hconn, hacyc⟩

private lemma parentGraph_isChild_iff {r₀ : α} {par : α → α} {rank : α → ℕ}
    {hdec : ∀ u, u ≠ r₀ → rank (par u) < rank u} {p c : α} :
    (isTree_parentGraph r₀ par rank hdec).IsChild r₀ p c ↔ c ≠ r₀ ∧ par c = p := by
  let G := parentGraph r₀ par rank hdec
  let hG := isTree_parentGraph r₀ par rank hdec
  have hpath_le : ∀ k : ℕ, ∀ x : α, rank x < k →
      ∃ q : G.Walk r₀ x, q.IsPath ∧ (∀ z ∈ q.support, rank z ≤ rank x) ∧
        (x ≠ r₀ → par x ∈ q.support) := by
    intro k
    induction k with
    | zero => intro x hx; omega
    | succ k ih =>
      intro x hx
      by_cases hxr : x = r₀
      · subst hxr
        exact ⟨.nil, .nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz; exact le_rfl,
          fun h ↦ (h rfl).elim⟩
      · have hlt : rank (par x) < rank x := hdec x hxr
        obtain ⟨q, hq, hq_le, _⟩ := ih (par x) (Nat.lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp hx))
        have hadj : G.Adj (par x) x := .inr ⟨hxr, rfl⟩
        have hnot : x ∉ q.support := fun hm ↦ by have := hq_le x hm; omega
        refine ⟨q.concat hadj, hq.concat hnot hadj, fun z hz ↦ ?_, fun _ ↦ ?_⟩
        · rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz | rfl
          · exact (hq_le z hz).trans (Nat.le_of_lt hlt)
          · exact le_rfl
        · rw [SimpleGraph.Walk.support_concat, List.mem_append]
          exact .inl q.end_mem_support
  have hanc_par : ∀ u, u ≠ r₀ → hG.IsAncestor r₀ (par u) u := fun u hu ↦ by
    obtain ⟨q, hq, _, hmem⟩ := hpath_le (rank u + 1) u (Nat.lt_succ_self _)
    rw [SimpleGraph.IsTree.isAncestor_def, ← hG.uniquePath_eq_of_isPath hq]
    exact hmem hu
  constructor
  · intro hch
    rcases hch.adj with ⟨hp, rfl⟩ | ⟨hc, rfl⟩
    · exfalso; exact hch.ne (hG.isAncestor_antisymm hch.isAncestor (hanc_par p hp))
    · exact ⟨hc, rfl⟩
  · rintro ⟨hc, rfl⟩
    exact ⟨.inr ⟨hc, rfl⟩, hanc_par c hc⟩

private lemma parentGraph_rank_lt_of_isChild {r₀ : α} {par : α → α} {rank : α → ℕ}
    {hdec : ∀ u, u ≠ r₀ → rank (par u) < rank u} {p c : α}
    (hch : (isTree_parentGraph r₀ par rank hdec).IsChild r₀ p c) :
    rank p < rank c := by
  obtain ⟨hc, rfl⟩ := parentGraph_isChild_iff.mp hch
  exact hdec c hc

end ParentRankTree

section BinaryTreeVtree

variable {V α : Type*}

/-- Rooted binary tree on `α` given by a root, parent map, strictly increasing rank map bounded by
`maxRank`, and explicit duplicate-free child lists of length at most `2`. -/
structure BinRootedSetup (α : Type*) where
  /-- Root vertex of the binary tree. -/
  root : α
  /-- Parent map sending every non-root vertex strictly closer to `root`. -/
  par : α → α
  /-- Depth/rank function strictly decreasing along `par`. -/
  rank : α → ℕ
  /-- Uniform upper bound on `rank`. -/
  maxRank : ℕ
  /-- Every vertex has rank at most `maxRank`. -/
  rank_le : ∀ u, rank u ≤ maxRank
  /-- Every non-root vertex has strictly larger rank than its parent. -/
  rank_par_lt : ∀ u, u ≠ root → rank (par u) < rank u
  /-- Ordered duplicate-free list of children (of length at most `2`) of each vertex. -/
  childList : α → List α
  /-- Each child list has no duplicate entries. -/
  childList_nodup : ∀ u, (childList u).Nodup
  /-- Every vertex has at most two children. -/
  childList_len_le : ∀ u, (childList u).length ≤ 2
  /-- `childList u` lists precisely the non-root vertices whose parent is `u`. -/
  mem_childList_iff : ∀ u v, v ∈ childList u ↔ v ≠ root ∧ par v = u

/-- Underlying undirected tree graph of a `BinRootedSetup`. -/
@[expose] def BinRootedSetup.tree (B : BinRootedSetup α) : SimpleGraph α :=
  parentGraph B.root B.par B.rank B.rank_par_lt

/-- The underlying graph `B.tree` is a tree. -/
theorem BinRootedSetup.isTree (B : BinRootedSetup α) : B.tree.IsTree :=
  isTree_parentGraph B.root B.par B.rank B.rank_par_lt

lemma BinRootedSetup.isChild_iff (B : BinRootedSetup α) {u v : α} :
    B.isTree.IsChild B.root u v ↔ v ∈ B.childList u :=
  parentGraph_isChild_iff.trans (B.mem_childList_iff u v).symm

lemma BinRootedSetup.rank_lt_of_mem_childList (B : BinRootedSetup α) {u v : α}
    (hv : v ∈ B.childList u) : B.rank u < B.rank v :=
  parentGraph_rank_lt_of_isChild (B.isChild_iff.mpr hv)

lemma BinRootedSetup.sector_eq (B : BinRootedSetup α) (u : α) :
    B.isTree.sector B.root u =
      insert u (⋃ v ∈ B.childList u, B.isTree.sector B.root v) := by
  rw [B.isTree.sector_eq_insert_biUnion_children B.root u]
  ext w; simp [B.isChild_iff]

/-- Bottom-up vtree extraction on a binary rooted tree `B` from a partial leaf labeling. -/
def BinRootedSetup.extractVtree (B : BinRootedSetup α) (leafLabel : α → Option V)
    (u : α) : Option (Vtree V) :=
  match hl : B.childList u with
  | [] => (leafLabel u).map Vtree.leaf
  | [v] =>
    have : B.maxRank - B.rank v < B.maxRank - B.rank u := by
      have := B.rank_lt_of_mem_childList (hl ▸ List.mem_cons_self); have := B.rank_le v; omega
    B.extractVtree leafLabel v
  | [v₁, v₂] =>
    have : B.maxRank - B.rank v₁ < B.maxRank - B.rank u := by
      have := B.rank_lt_of_mem_childList (hl ▸ List.mem_cons_self); have := B.rank_le v₁; omega
    have : B.maxRank - B.rank v₂ < B.maxRank - B.rank u := by
      have := B.rank_lt_of_mem_childList (hl ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      have := B.rank_le v₂; omega
    match B.extractVtree leafLabel v₁, B.extractVtree leafLabel v₂ with
    | none, none => none
    | some τ₁, none => some τ₁
    | none, some τ₂ => some τ₂
    | some τ₁, some τ₂ => some (.node τ₁ τ₂)
  | _ :: _ :: _ :: _ => absurd (B.childList_len_le u) (by rw [hl]; simp)
termination_by B.maxRank - B.rank u

lemma BinRootedSetup.extractVtree_nil (B : BinRootedSetup α) (leafLabel : α → Option V)
    {u : α} (hl : B.childList u = []) :
    B.extractVtree leafLabel u = (leafLabel u).map Vtree.leaf := by
  rw [extractVtree]; split <;> simp_all

lemma BinRootedSetup.extractVtree_one (B : BinRootedSetup α) (leafLabel : α → Option V)
    {u v : α} (hl : B.childList u = [v]) :
    B.extractVtree leafLabel u = B.extractVtree leafLabel v := by
  rw [extractVtree]; split <;> simp_all

lemma BinRootedSetup.extractVtree_two (B : BinRootedSetup α) (leafLabel : α → Option V)
    {u v₁ v₂ : α} (hl : B.childList u = [v₁, v₂]) :
    B.extractVtree leafLabel u =
      match B.extractVtree leafLabel v₁, B.extractVtree leafLabel v₂ with
      | none, none => none
      | some τ₁, none => some τ₁
      | none, some τ₂ => some τ₂
      | some τ₁, some τ₂ => some (.node τ₁ τ₂) := by
  conv_lhs => rw [extractVtree]
  split
  · simp_all
  · simp_all
  · rename_i a₁ a₂ heq; rw [hl] at heq; injection heq with e₁ e₂; injection e₂ with e₂' _
    subst e₁; subst e₂'; rfl
  · simp_all

/-- Validity and variable-set specification of `BinRootedSetup.extractVtree`. -/
theorem BinRootedSetup.extractVtree_spec (B : BinRootedSetup α) (leafLabel : α → Option V)
    (hleaf_only : ∀ u v, leafLabel u = some v → B.childList u = [])
    (hleaf_inj : ∀ u₁ u₂ v, leafLabel u₁ = some v → leafLabel u₂ = some v → u₁ = u₂)
    (u : α) :
    match B.extractVtree leafLabel u with
    | none => ∀ w ∈ B.isTree.sector B.root u, leafLabel w = none
    | some σ => σ.IsValid ∧
        ∀ x : V, x ∈ σ.vars ↔ ∃ w ∈ B.isTree.sector B.root u, leafLabel w = some x := by
  suffices hrec : ∀ k : ℕ, ∀ u' : α, B.maxRank - B.rank u' < k →
      match B.extractVtree leafLabel u' with
      | none => ∀ w ∈ B.isTree.sector B.root u', leafLabel w = none
      | some σ => σ.IsValid ∧
          ∀ x : V, x ∈ σ.vars ↔ ∃ w ∈ B.isTree.sector B.root u', leafLabel w = some x from
    hrec (B.maxRank - B.rank u + 1) u (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro u' hu'; omega
  | succ k ih =>
    intro u' hu'
    cases hl : B.childList u' with
    | nil =>
      rw [B.extractVtree_nil leafLabel hl]
      have hsec : B.isTree.sector B.root u' = {u'} := by rw [B.sector_eq, hl]; simp
      cases hlb : leafLabel u' with
      | none => intro w hw; rw [hsec, Set.mem_singleton_iff] at hw; exact hw ▸ hlb
      | some x =>
        refine ⟨by simp [Vtree.isValid_iff], fun y ↦ ?_⟩
        rw [hsec]; simp [hlb, eq_comm]
    | cons v rest =>
      have hlab_none : leafLabel u' = none := by
        cases hlb : leafLabel u' with
        | none => rfl
        | some x => have := hleaf_only u' x hlb; rw [hl] at this; cases this
      cases rest with
      | nil =>
        rw [B.extractVtree_one leafLabel hl]
        have hv_mem : v ∈ B.childList u' := hl ▸ List.mem_cons_self
        have hv_lt : B.maxRank - B.rank v < k := by
          have := B.rank_lt_of_mem_childList hv_mem; have := B.rank_le v; omega
        have hsec1 : ∀ w, w ∈ B.isTree.sector B.root u' ↔
            w = u' ∨ w ∈ B.isTree.sector B.root v := fun w ↦ by rw [B.sector_eq, hl]; simp
        have ihv := ih v hv_lt
        cases hev : B.extractVtree leafLabel v with
        | none =>
          rw [hev] at ihv; intro w hw
          rcases (hsec1 w).mp hw with rfl | hwv
          exacts [hlab_none, ihv w hwv]
        | some σ =>
          rw [hev] at ihv
          refine ⟨ihv.1, fun x ↦ (ihv.2 x).trans ?_⟩
          refine ⟨fun ⟨w, hwv, hwx⟩ ↦ ⟨w, (hsec1 w).mpr (.inr hwv), hwx⟩, fun ⟨w, hwu, hwx⟩ ↦ ?_⟩
          rcases (hsec1 w).mp hwu with rfl | hwv
          · rw [hlab_none] at hwx; cases hwx
          · exact ⟨w, hwv, hwx⟩
      | cons v₂ rest₂ =>
        cases rest₂ with
        | nil =>
          rw [B.extractVtree_two leafLabel hl]
          have hv₁_mem : v ∈ B.childList u' := hl ▸ List.mem_cons_self
          have hv₂_mem : v₂ ∈ B.childList u' := hl ▸ List.mem_cons_of_mem _ List.mem_cons_self
          have hv_ne : v ≠ v₂ := by
            have hnd := B.childList_nodup u'; rw [hl, List.nodup_cons] at hnd
            exact fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
          have hdisj : Disjoint (B.isTree.sector B.root v) (B.isTree.sector B.root v₂) :=
            B.isTree.disjoint_sector_of_isChild_ne (B.isChild_iff.mpr hv₁_mem)
              (B.isChild_iff.mpr hv₂_mem) hv_ne
          have hsec2 : ∀ w, w ∈ B.isTree.sector B.root u' ↔
              w = u' ∨ w ∈ B.isTree.sector B.root v ∨ w ∈ B.isTree.sector B.root v₂ := fun w ↦ by
            rw [B.sector_eq, hl]; simp
          have ih₁ := ih v
            (by have := B.rank_lt_of_mem_childList hv₁_mem; have := B.rank_le v; omega)
          have ih₂ := ih v₂
            (by have := B.rank_lt_of_mem_childList hv₂_mem; have := B.rank_le v₂; omega)
          cases h₁ : B.extractVtree leafLabel v with
          | none =>
            rw [h₁] at ih₁
            cases h₂ : B.extractVtree leafLabel v₂ with
            | none =>
              rw [h₂] at ih₂; intro w hw
              rcases (hsec2 w).mp hw with rfl | hw₁ | hw₂
              exacts [hlab_none, ih₁ w hw₁, ih₂ w hw₂]
            | some σ₂ =>
              rw [h₂] at ih₂
              refine ⟨ih₂.1, fun x ↦ (ih₂.2 x).trans ?_⟩
              refine ⟨fun ⟨w, hw₂, hwx⟩ ↦ ⟨w, (hsec2 w).mpr (.inr (.inr hw₂)), hwx⟩,
                fun ⟨w, hwu, hwx⟩ ↦ ?_⟩
              rcases (hsec2 w).mp hwu with rfl | hw₁ | hw₂
              · rw [hlab_none] at hwx; cases hwx
              · rw [ih₁ w hw₁] at hwx; cases hwx
              · exact ⟨w, hw₂, hwx⟩
          | some σ₁ =>
            rw [h₁] at ih₁
            cases h₂ : B.extractVtree leafLabel v₂ with
            | none =>
              rw [h₂] at ih₂
              refine ⟨ih₁.1, fun x ↦ (ih₁.2 x).trans ?_⟩
              refine ⟨fun ⟨w, hw₁, hwx⟩ ↦ ⟨w, (hsec2 w).mpr (.inr (.inl hw₁)), hwx⟩,
                fun ⟨w, hwu, hwx⟩ ↦ ?_⟩
              rcases (hsec2 w).mp hwu with rfl | hw₁ | hw₂
              · rw [hlab_none] at hwx; cases hwx
              · exact ⟨w, hw₁, hwx⟩
              · rw [ih₂ w hw₂] at hwx; cases hwx
            | some σ₂ =>
              rw [h₂] at ih₂
              refine ⟨?_, fun x ↦ ?_⟩
              · rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append]
                refine ⟨ih₁.1, ih₂.1, fun x hx₁ y hy₂ hxy ↦ ?_⟩
                subst hxy
                obtain ⟨w₁, hw₁, hl₁⟩ := (ih₁.2 x).mp hx₁
                obtain ⟨w₂, hw₂, hl₂⟩ := (ih₂.2 x).mp hy₂
                exact Set.disjoint_left.mp hdisj hw₁ (hleaf_inj w₁ w₂ x hl₁ hl₂ ▸ hw₂)
              · rw [Vtree.vars_node, List.mem_append, ih₁.2 x, ih₂.2 x]
                constructor
                · rintro (⟨w, hw₁, hwx⟩ | ⟨w, hw₂, hwx⟩)
                  · exact ⟨w, (hsec2 w).mpr (.inr (.inl hw₁)), hwx⟩
                  · exact ⟨w, (hsec2 w).mpr (.inr (.inr hw₂)), hwx⟩
                · rintro ⟨w, hwu, hwx⟩
                  rcases (hsec2 w).mp hwu with rfl | hw₁ | hw₂
                  · rw [hlab_none] at hwx; cases hwx
                  · exact .inl ⟨w, hw₁, hwx⟩
                  · exact .inr ⟨w, hw₂, hwx⟩
        | cons _ _ => exact absurd (B.childList_len_le u') (by rw [hl]; simp)

/-- Top-down position labeling on active nodes of `B` into the extracted vtree at `B.root`. -/
def BinRootedSetup.extractPos [DecidableEq α] (B : BinRootedSetup α)
    (leafLabel : α → Option V) (u : α) : Option (List Bool) :=
  if _h : (B.extractVtree leafLabel u).isSome then
    if hu : u = B.root then
      some []
    else
      have : B.rank (B.par u) < B.rank u := B.rank_par_lt u hu
      match B.extractPos leafLabel (B.par u) with
      | none => none
      | some p =>
        match B.childList (B.par u) with
        | [v₁, v₂] =>
          if (B.extractVtree leafLabel v₁).isSome ∧ (B.extractVtree leafLabel v₂).isSome then
            if u = v₁ then some (p ++ [false]) else some (p ++ [true])
          else
            some p
        | _ => some p
  else
    none
termination_by B.rank u

private lemma BinRootedSetup.extractVtree_isSome_par (B : BinRootedSetup α)
    (leafLabel : α → Option V) {u : α} (hu : u ≠ B.root)
    (hact : (B.extractVtree leafLabel u).isSome) :
    (B.extractVtree leafLabel (B.par u)).isSome := by
  have hmem : u ∈ B.childList (B.par u) := (B.mem_childList_iff (B.par u) u).mpr ⟨hu, rfl⟩
  cases hl : B.childList (B.par u) with
  | nil => rw [hl] at hmem; cases hmem
  | cons v rest =>
    cases rest with
    | nil =>
      rw [B.extractVtree_one leafLabel hl]
      rw [hl, List.mem_singleton] at hmem; rwa [← hmem]
    | cons v₂ rest₂ =>
      cases rest₂ with
      | nil =>
        rw [B.extractVtree_two leafLabel hl]
        rw [hl, List.mem_cons, List.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · cases h₁ : B.extractVtree leafLabel u <;> cases h₂ : B.extractVtree leafLabel v₂ <;>
            simp_all
        · cases h₁ : B.extractVtree leafLabel v <;> cases h₂ : B.extractVtree leafLabel u <;>
            simp_all
      | cons _ _ => exact absurd (B.childList_len_le (B.par u)) (by rw [hl]; simp)

private lemma BinRootedSetup.extractPos_spec [DecidableEq α] (B : BinRootedSetup α)
    (leafLabel : α → Option V) {τ : Vtree V} (hroot : B.extractVtree leafLabel B.root = some τ)
    (u : α) :
    (∀ σ, B.extractVtree leafLabel u = some σ →
      ∃ p, B.extractPos leafLabel u = some p ∧ τ.subtreeAt p = some σ) ∧
    (B.extractVtree leafLabel u = none → B.extractPos leafLabel u = none) := by
  suffices hrec : ∀ k : ℕ, ∀ u' : α, B.rank u' < k →
      (∀ σ, B.extractVtree leafLabel u' = some σ →
        ∃ p, B.extractPos leafLabel u' = some p ∧ τ.subtreeAt p = some σ) ∧
      (B.extractVtree leafLabel u' = none → B.extractPos leafLabel u' = none) from
    hrec (B.rank u + 1) u (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro u' hu'; omega
  | succ k ih =>
    intro u' hu'
    constructor
    · intro σ hσ
      have hact : (B.extractVtree leafLabel u').isSome = true := by simp [hσ]
      by_cases hur : u' = B.root
      · subst hur
        rw [hroot] at hσ; injection hσ with e; subst e
        refine ⟨[], ?_, by simp⟩
        rw [BinRootedSetup.extractPos]; simp [hact]
      · have hpar_lt : B.rank (B.par u') < k := by have := B.rank_par_lt u' hur; omega
        obtain ⟨σp, hσp⟩ :=
          Option.isSome_iff_exists.mp (B.extractVtree_isSome_par leafLabel hur hact)
        obtain ⟨p, hp_pos, hp_sub⟩ := (ih (B.par u') hpar_lt).1 σp hσp
        have hmem : u' ∈ B.childList (B.par u') :=
          (B.mem_childList_iff (B.par u') u').mpr ⟨hur, rfl⟩
        have hpos_unfold : B.extractPos leafLabel u' =
            match B.childList (B.par u') with
            | [v₁, v₂] =>
              if (B.extractVtree leafLabel v₁).isSome ∧ (B.extractVtree leafLabel v₂).isSome then
                if u' = v₁ then some (p ++ [false]) else some (p ++ [true])
              else some p
            | _ => some p := by
          conv_lhs => rw [BinRootedSetup.extractPos]
          simp only [hact, hur, ↓reduceDIte, hp_pos]
        cases hl : B.childList (B.par u') with
        | nil => rw [hl] at hmem; cases hmem
        | cons v rest =>
          cases rest with
          | nil =>
            rw [hl, List.mem_singleton] at hmem; subst hmem
            rw [B.extractVtree_one leafLabel hl, hσ] at hσp
            injection hσp with e; subst e
            exact ⟨p, by rw [hpos_unfold, hl], hp_sub⟩
          | cons v₂ rest₂ =>
            cases rest₂ with
            | nil =>
              rw [hpos_unfold, hl]
              rw [B.extractVtree_two leafLabel hl] at hσp
              have hne : v ≠ v₂ := by
                have hnd := B.childList_nodup (B.par u'); rw [hl, List.nodup_cons] at hnd
                exact fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
              rw [hl, List.mem_cons, List.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · cases h₂ : B.extractVtree leafLabel v₂ with
                | none =>
                  rw [hσ, h₂] at hσp; injection hσp with e; subst e
                  exact ⟨p, by simp [h₂], hp_sub⟩
                | some σ₂ =>
                  rw [hσ, h₂] at hσp; injection hσp with e; subst e
                  refine ⟨p ++ [false], by simp [hσ, h₂], ?_⟩
                  rw [Vtree.subtreeAt_append, hp_sub]; simp
              · cases h₁ : B.extractVtree leafLabel v with
                | none =>
                  rw [h₁, hσ] at hσp; injection hσp with e; subst e
                  exact ⟨p, by simp [h₁], hp_sub⟩
                | some σ₁ =>
                  rw [h₁, hσ] at hσp; injection hσp with e; subst e
                  refine ⟨p ++ [true], by simp [h₁, hσ, hne.symm], ?_⟩
                  rw [Vtree.subtreeAt_append, hp_sub]; simp
            | cons _ _ => exact absurd (B.childList_len_le (B.par u')) (by rw [hl]; simp)
    · intro hnone
      rw [BinRootedSetup.extractPos]; simp [hnone]

private lemma BinRootedSetup.extractPos_step [DecidableEq α] (B : BinRootedSetup α)
    (leafLabel : α → Option V) {τ : Vtree V} (hroot : B.extractVtree leafLabel B.root = some τ)
    {u : α} {p : List Bool} (hp : B.extractPos leafLabel u = some p) (hur : u ≠ B.root) :
    ∃ pp, B.extractPos leafLabel (B.par u) = some pp ∧
      (p = pp ∨ p = pp ++ [false] ∨ p = pp ++ [true]) := by
  have hact : (B.extractVtree leafLabel u).isSome = true := by
    cases hv : B.extractVtree leafLabel u with
    | none => rw [(B.extractPos_spec leafLabel hroot u).2 hv] at hp; cases hp
    | some _ => rfl
  obtain ⟨σp, hσp⟩ := Option.isSome_iff_exists.mp (B.extractVtree_isSome_par leafLabel hur hact)
  obtain ⟨pp, hpp, _⟩ := (B.extractPos_spec leafLabel hroot (B.par u)).1 σp hσp
  refine ⟨pp, hpp, ?_⟩
  rw [BinRootedSetup.extractPos] at hp
  simp only [hact, hur, ↓reduceDIte, hpp] at hp
  cases hl : B.childList (B.par u) with
  | nil => simp [hl] at hp; exact .inl hp.symm
  | cons _ rest =>
    cases rest with
    | nil => simp [hl] at hp; exact .inl hp.symm
    | cons _ rest₂ =>
      cases rest₂ with
      | nil =>
        simp only [hl] at hp
        split_ifs at hp <;> injection hp with e
        · exact .inr (.inl e.symm)
        · exact .inr (.inr e.symm)
        · exact .inl e.symm
      | cons _ _ => simp [hl] at hp; exact .inl hp.symm

/-- Raw bag function on `B` for the extracted vtree `τ`: `{pos(u), pos(par u)}` on active nodes. -/
def BinRootedSetup.extractBag [DecidableEq α] (B : BinRootedSetup α)
    (leafLabel : α → Option V) (τ : Vtree V) (u : α) :
    Set {p : List Bool // p ∈ τ.ValidPos} :=
  {q | B.extractPos leafLabel u = some q.1 ∨
    (u ≠ B.root ∧ (B.extractVtree leafLabel u).isSome ∧
      B.extractPos leafLabel (B.par u) = some q.1)}

private lemma BinRootedSetup.extractBag_isTD [DecidableEq α] (B : BinRootedSetup α)
    (leafLabel : α → Option V) {τ : Vtree V}
    (hroot : B.extractVtree leafLabel B.root = some τ) :
    τ.toGraph.IsTreeDecomposition B.tree (B.extractBag leafLabel τ) ∧
    (∀ u : α, (B.extractBag leafLabel τ u).Finite ∧
      (B.extractBag leafLabel τ u).ncard ≤ 2) := by
  classical
  let bag := B.extractBag leafLabel τ
  have hpos_valid : ∀ u p, B.extractPos leafLabel u = some p →
      ∃ σ, B.extractVtree leafLabel u = some σ ∧ τ.subtreeAt p = some σ := by
    intro u p hp
    cases hv : B.extractVtree leafLabel u with
    | none => rw [(B.extractPos_spec leafLabel hroot u).2 hv] at hp; cases hp
    | some σ =>
      obtain ⟨p', hp', hsub⟩ := (B.extractPos_spec leafLabel hroot u).1 σ hv
      rw [hp'] at hp; injection hp with e; subst e; exact ⟨σ, rfl, hsub⟩
  have hpos_prefix_anc : ∀ {u w : α} {pu pw : List Bool},
      B.isTree.IsAncestor B.root u w →
      B.extractPos leafLabel u = some pu → B.extractPos leafLabel w = some pw →
      pu <+: pw := by
    suffices hrec : ∀ k : ℕ, ∀ u w : α, B.rank w < k →
        B.isTree.IsAncestor B.root u w → ∀ pu pw,
        B.extractPos leafLabel u = some pu → B.extractPos leafLabel w = some pw →
        pu <+: pw from
      fun {u w pu pw} hanc hu hw ↦ hrec (B.rank w + 1) u w (Nat.lt_succ_self _) hanc pu pw hu hw
    intro k
    induction k with
    | zero => intro _ w hw; omega
    | succ k ih =>
      intro u w hwk hanc pu pw hpu hpw
      by_cases huw : u = w
      · subst huw; rw [hpu] at hpw; injection hpw with e; subst e; exact List.prefix_rfl
      · have hwr : w ≠ B.root := fun h ↦ by
          subst h; exact huw ((B.isTree.isAncestor_root_iff).mp hanc)
        obtain ⟨pp, hpp, hstep⟩ := B.extractPos_step leafLabel hroot hpw hwr
        have hpar_eq : B.isTree.treeParent B.root w = B.par w :=
          (B.isTree.treeParent_eq_iff hwr).mpr
            (B.isChild_iff.mpr ((B.mem_childList_iff _ _).mpr ⟨hwr, rfl⟩))
        have hanc_par : B.isTree.IsAncestor B.root u (B.par w) := by
          rw [← hpar_eq]
          exact ((B.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp hanc).resolve_left huw
        have hpref := ih u (B.par w) (by have := B.rank_par_lt w hwr; omega) hanc_par pu pp hpu hpp
        rcases hstep with rfl | rfl | rfl
        · exact hpref
        · exact hpref.trans ⟨[false], rfl⟩
        · exact hpref.trans ⟨[true], rfl⟩
  have hsurj_and_edge : ∀ (q : {p : List Bool // p ∈ τ.ValidPos}),
      (∃ u, B.extractPos leafLabel u = some q.1) ∧
      (∀ (b : Bool), q.1 ++ [b] ∈ τ.ValidPos →
        ∃ u, u ≠ B.root ∧ B.extractPos leafLabel u = some (q.1 ++ [b]) ∧
          B.extractPos leafLabel (B.par u) = some q.1) := by
    have hsplit : ∀ k : ℕ, ∀ u : α, B.maxRank - B.rank u < k →
        ∀ p l r, B.extractPos leafLabel u = some p →
        B.extractVtree leafLabel u = some (.node l r) →
        ∃ w₁ w₂ : α, w₁ ≠ B.root ∧ w₂ ≠ B.root ∧
          B.extractPos leafLabel w₁ = some (p ++ [false]) ∧
          B.extractPos leafLabel (B.par w₁) = some p ∧
          B.extractPos leafLabel w₂ = some (p ++ [true]) ∧
          B.extractPos leafLabel (B.par w₂) = some p := by
      intro k
      induction k with
      | zero => intro u hu; omega
      | succ k ih =>
        intro u hu p l r hp hσ
        cases hl : B.childList u with
        | nil =>
          rw [B.extractVtree_nil leafLabel hl] at hσ
          cases hlb : leafLabel u <;> simp [hlb] at hσ
        | cons v rest =>
          cases rest with
          | nil =>
            have hv_mem : v ∈ B.childList u := hl ▸ List.mem_cons_self
            have hvr : v ≠ B.root := ((B.mem_childList_iff u v).mp hv_mem).1
            have hvp : B.par v = u := ((B.mem_childList_iff u v).mp hv_mem).2
            rw [B.extractVtree_one leafLabel hl] at hσ
            have hpv : B.extractPos leafLabel v = some p := by
              rw [BinRootedSetup.extractPos]
              simp only [show (B.extractVtree leafLabel v).isSome = true by simp [hσ],
                hvr, ↓reduceDIte, hvp, hp, hl]
            exact ih v (by have := B.rank_lt_of_mem_childList hv_mem; have := B.rank_le v; omega)
              p l r hpv hσ
          | cons v₂ rest₂ =>
            cases rest₂ with
            | nil =>
              have hv₁_mem : v ∈ B.childList u := hl ▸ List.mem_cons_self
              have hv₂_mem : v₂ ∈ B.childList u := hl ▸ List.mem_cons_of_mem _ List.mem_cons_self
              have hv₁r : v ≠ B.root := ((B.mem_childList_iff u v).mp hv₁_mem).1
              have hv₁p : B.par v = u := ((B.mem_childList_iff u v).mp hv₁_mem).2
              have hv₂r : v₂ ≠ B.root := ((B.mem_childList_iff u v₂).mp hv₂_mem).1
              have hv₂p : B.par v₂ = u := ((B.mem_childList_iff u v₂).mp hv₂_mem).2
              have hne : v ≠ v₂ := by
                have hnd := B.childList_nodup u; rw [hl, List.nodup_cons] at hnd
                exact fun h ↦ hnd.1 (h ▸ List.mem_cons_self)
              rw [B.extractVtree_two leafLabel hl] at hσ
              cases h₁ : B.extractVtree leafLabel v with
              | none =>
                cases h₂ : B.extractVtree leafLabel v₂ with
                | none => rw [h₁, h₂] at hσ; cases hσ
                | some σ₂ =>
                  rw [h₁, h₂] at hσ; injection hσ with e; subst e
                  have hpv₂ : B.extractPos leafLabel v₂ = some p := by
                    rw [BinRootedSetup.extractPos]; simp [h₂, hv₂r, hv₂p, hp, hl, h₁]
                  exact ih v₂
                    (by have := B.rank_lt_of_mem_childList hv₂_mem; have := B.rank_le v₂; omega)
                    p l r hpv₂ h₂
              | some σ₁ =>
                cases h₂ : B.extractVtree leafLabel v₂ with
                | none =>
                  rw [h₁, h₂] at hσ; injection hσ with e; subst e
                  have hpv₁ : B.extractPos leafLabel v = some p := by
                    rw [BinRootedSetup.extractPos]; simp [h₁, hv₁r, hv₁p, hp, hl, h₂]
                  exact ih v
                    (by have := B.rank_lt_of_mem_childList hv₁_mem; have := B.rank_le v; omega)
                    p l r hpv₁ h₁
                | some σ₂ =>
                  have hpv₁ : B.extractPos leafLabel v = some (p ++ [false]) := by
                    rw [BinRootedSetup.extractPos]; simp [h₁, hv₁r, hv₁p, hp, hl, h₂]
                  have hpv₂ : B.extractPos leafLabel v₂ = some (p ++ [true]) := by
                    rw [BinRootedSetup.extractPos]; simp [h₂, hv₂r, hv₂p, hp, hl, h₁, hne.symm]
                  exact ⟨v, v₂, hv₁r, hv₂r, hpv₁, by rw [hv₁p, hp], hpv₂, by rw [hv₂p, hp]⟩
            | cons _ _ => exact absurd (B.childList_len_le u) (by rw [hl]; simp)
    have hsurj : ∀ (n : ℕ) (p : List Bool), p.length = n → p ∈ τ.ValidPos →
        ∃ u, B.extractPos leafLabel u = some p := by
      intro n
      induction n with
      | zero =>
        intro p hp _
        have hp0 : p = [] := List.length_eq_zero_iff.mp hp
        subst hp0
        exact ⟨B.root, by rw [BinRootedSetup.extractPos]; simp [hroot]⟩
      | succ n ih =>
        intro p hplen hpval
        have hne : p ≠ [] := fun h ↦ by simp [h] at hplen
        let q := p.dropLast
        let b := p.getLast hne
        have hqp : q ++ [b] = p := List.dropLast_append_getLast hne
        have hqlen : q.length = n := by have := congrArg List.length hqp; simp at this; omega
        have hqval : q ∈ τ.ValidPos := Vtree.mem_validPos_of_prefix ⟨[b], hqp⟩ hpval
        obtain ⟨u, hu⟩ := ih q hqlen hqval
        obtain ⟨σ, hσ, hsub⟩ := hpos_valid u q hu
        cases σ with
        | leaf v =>
          rw [Vtree.mem_validPos_iff, ← hqp, Vtree.subtreeAt_append, hsub] at hpval; simp at hpval
        | node l r =>
          obtain ⟨w₁, w₂, _, _, hw₁, _, hw₂, _⟩ :=
            hsplit (B.maxRank - B.rank u + 1) u (Nat.lt_succ_self _) q l r hu hσ
          cases hb : b
          · exact ⟨w₁, by rw [← hqp, hb]; exact hw₁⟩
          · exact ⟨w₂, by rw [← hqp, hb]; exact hw₂⟩
    intro q
    refine ⟨hsurj q.1.length q.1 rfl q.2, fun b hchild ↦ ?_⟩
    obtain ⟨u, hu⟩ := hsurj q.1.length q.1 rfl q.2
    obtain ⟨σ, hσ, hsub⟩ := hpos_valid u q.1 hu
    cases σ with
    | leaf v =>
      rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append, hsub] at hchild; simp at hchild
    | node l r =>
      obtain ⟨w₁, w₂, hr₁, hr₂, hw₁, hp₁, hw₂, hp₂⟩ :=
        hsplit (B.maxRank - B.rank u + 1) u (Nat.lt_succ_self _) q.1 l r hu hσ
      cases b
      · exact ⟨w₁, hr₁, hw₁, hp₁⟩
      · exact ⟨w₂, hr₂, hw₂, hp₂⟩
  have hcomp_of_same_pos : ∀ {u w : α} {p : List Bool},
      B.extractPos leafLabel u = some p → B.extractPos leafLabel w = some p →
      B.isTree.IsAncestor B.root u w ∨ B.isTree.IsAncestor B.root w u := by
    intro u w p hu hw
    by_contra hnot; push Not at hnot
    have hfin_anc :
        {a : α | B.isTree.IsAncestor B.root a u ∧ B.isTree.IsAncestor B.root a w}.Finite := by
      have : {a : α | B.isTree.IsAncestor B.root a u ∧ B.isTree.IsAncestor B.root a w} ⊆
          {a : α | a ∈ (B.isTree.uniquePath B.root u).support} := fun _ h ↦ h.1
      exact (List.finite_toSet _).subset this
    let Sanc := hfin_anc.toFinset
    have hSanc_ne : Sanc.Nonempty := ⟨B.root, hfin_anc.mem_toFinset.mpr ⟨by simp, by simp⟩⟩
    obtain ⟨a, ha_mem, ha_max⟩ := Sanc.exists_max_image B.rank hSanc_ne
    obtain ⟨hau, haw⟩ := hfin_anc.mem_toFinset.mp ha_mem
    have hau_ne : u ≠ a := fun h ↦ hnot.1 (h ▸ haw)
    have haw_ne : w ≠ a := fun h ↦ hnot.2 (h ▸ hau)
    obtain ⟨c₁, ⟨hc₁, huc₁⟩, -⟩ :=
      (B.isTree.mem_sector_ne_iff_existsUnique_child (o := B.root)).mp ⟨hau, hau_ne⟩
    obtain ⟨c₂, ⟨hc₂, hwc₂⟩, -⟩ :=
      (B.isTree.mem_sector_ne_iff_existsUnique_child (o := B.root)).mp ⟨haw, haw_ne⟩
    have hc_ne : c₁ ≠ c₂ := by
      intro hceq; subst hceq
      have hle := ha_max c₁ (hfin_anc.mem_toFinset.mpr ⟨huc₁, hwc₂⟩)
      have hlt := parentGraph_rank_lt_of_isChild hc₁; omega
    have hact_anc : ∀ {x y : α}, B.isTree.IsAncestor B.root x y →
        (B.extractVtree leafLabel y).isSome → (B.extractVtree leafLabel x).isSome := by
      suffices hr : ∀ k : ℕ, ∀ x y : α, B.rank y < k → B.isTree.IsAncestor B.root x y →
          (B.extractVtree leafLabel y).isSome → (B.extractVtree leafLabel x).isSome from
        fun {x y} h1 h2 ↦ hr (B.rank y + 1) x y (Nat.lt_succ_self _) h1 h2
      intro k
      induction k with
      | zero => intro _ y hy; omega
      | succ k ih =>
        intro x y hyk hxy hyact
        by_cases h : x = y
        · subst h; exact hyact
        · have hyr : y ≠ B.root := fun h0 ↦ by
            subst h0; exact h ((B.isTree.isAncestor_root_iff).mp hxy)
          have hpar_eq : B.isTree.treeParent B.root y = B.par y :=
            (B.isTree.treeParent_eq_iff hyr).mpr
              (B.isChild_iff.mpr ((B.mem_childList_iff _ _).mpr ⟨hyr, rfl⟩))
          have hxy' : B.isTree.IsAncestor B.root x (B.par y) := by
            rw [← hpar_eq]
            exact ((B.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp hxy).resolve_left h
          exact ih x (B.par y) (by have := B.rank_par_lt y hyr; omega) hxy'
            (B.extractVtree_isSome_par leafLabel hyr hyact)
    obtain ⟨σu, hσu, _⟩ := hpos_valid u p hu
    obtain ⟨σw, hσw, _⟩ := hpos_valid w p hw
    have hc₁_act : (B.extractVtree leafLabel c₁).isSome := hact_anc huc₁ (by simp [hσu])
    have hc₂_act : (B.extractVtree leafLabel c₂).isSome := hact_anc hwc₂ (by simp [hσw])
    have ha_act : (B.extractVtree leafLabel a).isSome := hact_anc hau (by simp [hσu])
    obtain ⟨σa, hσa⟩ := Option.isSome_iff_exists.mp ha_act
    obtain ⟨pa, hpa, _⟩ := (B.extractPos_spec leafLabel hroot a).1 σa hσa
    have hm₁ : c₁ ∈ B.childList a := B.isChild_iff.mp hc₁
    have hm₂ : c₂ ∈ B.childList a := B.isChild_iff.mp hc₂
    cases hl : B.childList a with
    | nil => rw [hl] at hm₁; cases hm₁
    | cons v₁ rest =>
      cases rest with
      | nil => rw [hl, List.mem_singleton] at hm₁ hm₂; exact hc_ne (hm₁.trans hm₂.symm)
      | cons v₂ rest₂ =>
        cases rest₂ with
        | nil =>
          have hpair : (c₁ = v₁ ∧ c₂ = v₂) ∨ (c₁ = v₂ ∧ c₂ = v₁) := by
            rw [hl, List.mem_cons, List.mem_singleton] at hm₁ hm₂
            rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
            · exact (hc_ne rfl).elim
            · exact .inl ⟨rfl, rfl⟩
            · exact .inr ⟨rfl, rfl⟩
            · exact (hc_ne rfl).elim
          have hpos_v : ∀ (x : α), x ∈ B.childList a →
              B.extractPos leafLabel x = some (pa ++ [if x = v₁ then false else true]) := by
            intro x hx
            have hxr : x ≠ B.root := ((B.mem_childList_iff a x).mp hx).1
            have hxp : B.par x = a := ((B.mem_childList_iff a x).mp hx).2
            have hx_act : (B.extractVtree leafLabel x).isSome := by
              rw [hl, List.mem_cons, List.mem_singleton] at hx
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                rcases hx with rfl | rfl <;> assumption
            have hv₁_act : (B.extractVtree leafLabel v₁).isSome := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            have hv₂_act : (B.extractVtree leafLabel v₂).isSome := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
            rw [BinRootedSetup.extractPos]
            simp only [hx_act, hxr, ↓reduceDIte, hxp, hpa, hl, hv₁_act, hv₂_act, and_self,
              ↓reduceIte]
            split_ifs <;> rfl
          have hne_v : v₁ ≠ v₂ := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [hc_ne, hc_ne.symm]
          have hp₁ : pa ++ [false] <+: p := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpos_prefix_anc huc₁ (by simpa using hpos_v c₁ hm₁) hu
            · exact hpos_prefix_anc hwc₂ (by simpa using hpos_v c₂ hm₂) hw
          have hp₂ : pa ++ [true] <+: p := by
            rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hpos_prefix_anc hwc₂ (by simpa [hne_v.symm] using hpos_v c₂ hm₂) hw
            · exact hpos_prefix_anc huc₁ (by simpa [hne_v.symm] using hpos_v c₁ hm₁) hu
          obtain ⟨r₁, hr₁⟩ := hp₁; obtain ⟨r₂, hr₂⟩ := hp₂
          have heq := congrArg (fun l : List Bool ↦ l[pa.length]?) (hr₁.trans hr₂.symm)
          simp at heq
        | cons _ _ => exact absurd (B.childList_len_le a) (by rw [hl]; simp)
  have hfib : ∀ q : {p : List Bool // p ∈ τ.ValidPos},
      (B.tree.induce {u : α | q ∈ bag u}).Preconnected := by
    intro q
    let F := {u : α | q ∈ bag u}
    obtain ⟨u₀, hu₀⟩ := (hsurj_and_edge q).1
    have hu₀F : u₀ ∈ F := .inl hu₀
    have hchain : ∀ k : ℕ, ∀ u w : α, B.rank w < k → B.isTree.IsAncestor B.root u w →
        ∀ (hu : B.extractPos leafLabel u = some q.1) (hw : B.extractPos leafLabel w = some q.1),
        (B.tree.induce F).Reachable ⟨u, .inl hu⟩ ⟨w, .inl hw⟩ := by
      intro k
      induction k with
      | zero => intro _ w hw; omega
      | succ k ih =>
        intro u w hwk hanc hu hw
        by_cases huw : u = w
        · subst huw; exact .refl _
        · have hwr : w ≠ B.root := fun h ↦ by
            subst h; exact huw ((B.isTree.isAncestor_root_iff).mp hanc)
          obtain ⟨pp, hpp, hstep⟩ := B.extractPos_step leafLabel hroot hw hwr
          have hpar_eq : B.isTree.treeParent B.root w = B.par w :=
            (B.isTree.treeParent_eq_iff hwr).mpr
              (B.isChild_iff.mpr ((B.mem_childList_iff _ _).mpr ⟨hwr, rfl⟩))
          have hanc_par : B.isTree.IsAncestor B.root u (B.par w) := by
            rw [← hpar_eq]
            exact ((B.isTree.isAncestor_iff_eq_or_isAncestor_treeParent hwr).mp hanc).resolve_left
              huw
          have hpref : q.1 <+: pp := hpos_prefix_anc hanc_par hu hpp
          have hpp_eq : pp = q.1 := by
            rcases hstep with rfl | h1 | h1
            · rfl
            · have hlen := hpref.length_le; rw [h1] at hlen; simp at hlen
            · have hlen := hpref.length_le; rw [h1] at hlen; simp at hlen
          rw [hpp_eq] at hpp
          have hadj : (B.tree.induce F).Adj ⟨B.par w, .inl hpp⟩ ⟨w, .inl hw⟩ :=
            Or.inr ⟨hwr, rfl⟩
          exact (ih u (B.par w) (by have := B.rank_par_lt w hwr; omega) hanc_par hu hpp).trans
            hadj.reachable
    have to_u₀ : ∀ z : F, (B.tree.induce F).Reachable ⟨u₀, hu₀F⟩ z := by
      rintro ⟨w, hw | ⟨hwr, _, hpw⟩⟩
      · rcases hcomp_of_same_pos hu₀ hw with hanc | hanc
        · exact hchain (B.rank w + 1) u₀ w (Nat.lt_succ_self _) hanc hu₀ hw
        · exact (hchain (B.rank u₀ + 1) w u₀ (Nat.lt_succ_self _) hanc hw hu₀).symm
      · have hadj : (B.tree.induce F).Adj ⟨B.par w, .inl hpw⟩ ⟨w, .inr ⟨hwr, ‹_›, hpw⟩⟩ :=
          Or.inr ⟨hwr, rfl⟩
        rcases hcomp_of_same_pos hu₀ hpw with hanc | hanc
        · exact (hchain (B.rank (B.par w) + 1) u₀ (B.par w) (Nat.lt_succ_self _) hanc hu₀ hpw).trans
            hadj.reachable
        · exact ((hchain (B.rank u₀ + 1) (B.par w) u₀ (Nat.lt_succ_self _) hanc hpw hu₀).symm).trans
            hadj.reachable
    exact fun x y ↦ (to_u₀ x).symm.trans (to_u₀ y)
  refine ⟨⟨B.isTree, ?_, ?_, hfib⟩, ?_⟩
  · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨u, hu⟩ := (hsurj_and_edge q).1; exact ⟨u, .inl hu⟩
  · intro q₁ q₂ hadj
    rw [Vtree.toGraph_adj] at hadj
    rcases hadj with h | h | h | h
    · obtain ⟨u, hur, hu, hp⟩ := (hsurj_and_edge q₁).2 false (h ▸ q₂.2)
      obtain ⟨σ, hσ, _⟩ := hpos_valid u _ hu
      exact ⟨u, .inr ⟨hur, by simp [hσ], hp⟩, .inl (h ▸ hu)⟩
    · obtain ⟨u, hur, hu, hp⟩ := (hsurj_and_edge q₁).2 true (h ▸ q₂.2)
      obtain ⟨σ, hσ, _⟩ := hpos_valid u _ hu
      exact ⟨u, .inr ⟨hur, by simp [hσ], hp⟩, .inl (h ▸ hu)⟩
    · obtain ⟨u, hur, hu, hp⟩ := (hsurj_and_edge q₂).2 false (h ▸ q₁.2)
      obtain ⟨σ, hσ, _⟩ := hpos_valid u _ hu
      exact ⟨u, .inl (h ▸ hu), .inr ⟨hur, by simp [hσ], hp⟩⟩
    · obtain ⟨u, hur, hu, hp⟩ := (hsurj_and_edge q₂).2 true (h ▸ q₁.2)
      obtain ⟨σ, hσ, _⟩ := hpos_valid u _ hu
      exact ⟨u, .inl (h ▸ hu), .inr ⟨hur, by simp [hσ], hp⟩⟩
  · intro u
    have hsub : ∃ s : Finset {p : List Bool // p ∈ τ.ValidPos},
        s.card ≤ 2 ∧ bag u ⊆ (s : Set _) := by
      cases hu : B.extractPos leafLabel u with
      | none =>
        refine ⟨∅, by simp, fun q hq ↦ ?_⟩
        rcases hq with hq | ⟨_, hact, _⟩
        · rw [hu] at hq; cases hq
        · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hact
          obtain ⟨p, hp, _⟩ := (B.extractPos_spec leafLabel hroot u).1 σ hσ
          rw [hp] at hu; cases hu
      | some p =>
        obtain ⟨_, _, hsub_p⟩ := hpos_valid u p hu
        let qp : {p : List Bool // p ∈ τ.ValidPos} := ⟨p, by simp [hsub_p]⟩
        cases hpu : B.extractPos leafLabel (B.par u) with
        | none =>
          refine ⟨{qp}, by simp, fun q hq ↦ ?_⟩
          rcases hq with hq | ⟨_, _, hq⟩
          · rw [hu] at hq; injection hq with e; exact Finset.mem_singleton.mpr (Subtype.ext e.symm)
          · rw [hpu] at hq; cases hq
        | some pp =>
          obtain ⟨_, _, hsub_pp⟩ := hpos_valid (B.par u) pp hpu
          let qpp : {p : List Bool // p ∈ τ.ValidPos} := ⟨pp, by simp [hsub_pp]⟩
          refine ⟨{qp, qpp}, (Finset.card_insert_le _ _).trans (by simp), fun q hq ↦ ?_⟩
          rcases hq with hq | ⟨_, _, hq⟩
          · rw [hu] at hq; injection hq with e
            exact Finset.mem_coe.mpr (Finset.mem_insert.mpr (.inl (Subtype.ext e.symm)))
          · rw [hpu] at hq; injection hq with e
            exact Finset.mem_coe.mpr
              (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Subtype.ext e.symm))))
    obtain ⟨s, hscard, hssub⟩ := hsub
    exact ⟨s.finite_toSet.subset hssub,
      (Set.ncard_le_ncard hssub s.finite_toSet).trans (by rwa [Set.ncard_coe_finset])⟩

private lemma vtree_vars_ne_nil (τ : Vtree V) : τ.vars ≠ [] := by
  induction τ with
  | leaf v => simp
  | node l _ ihl _ => simp [ihl]

private lemma vtree_leaf_pos_unique {τ : Vtree V} (hval : τ.IsValid) {v : V} {p₁ p₂ : List Bool}
    (h₁ : τ.subtreeAt p₁ = some (.leaf v)) (h₂ : τ.subtreeAt p₂ = some (.leaf v)) : p₁ = p₂ := by
  induction τ generalizing p₁ p₂ with
  | leaf x => cases p₁ <;> cases p₂ <;> simp_all
  | node l r ihl ihr =>
    rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hval
    cases p₁ with
    | nil => simp at h₁
    | cons b₁ r₁ =>
      cases p₂ with
      | nil => simp at h₂
      | cons b₂ r₂ =>
        cases b₁ <;> cases b₂
        · exact congrArg (false :: ·) (ihl hval.1 h₁ h₂)
        · exfalso
          have h₁' : l.subtreeAt r₁ = some (.leaf v) := h₁
          have h₂' : r.subtreeAt r₂ = some (.leaf v) := h₂
          have hl : v ∈ l.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := l) (List.nil_prefix (l := r₁))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₁'] at this; exact this (by simp)
          have hr : v ∈ r.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := r) (List.nil_prefix (l := r₂))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₂'] at this; exact this (by simp)
          exact hval.2.2 v hl v hr rfl
        · exfalso
          have h₁' : r.subtreeAt r₁ = some (.leaf v) := h₁
          have h₂' : l.subtreeAt r₂ = some (.leaf v) := h₂
          have hl : v ∈ l.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := l) (List.nil_prefix (l := r₂))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₂'] at this; exact this (by simp)
          have hr : v ∈ r.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := r) (List.nil_prefix (l := r₁))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₁'] at this; exact this (by simp)
          exact hval.2.2 v hl v hr rfl
        · exact congrArg (true :: ·) (ihr hval.2.1 h₁ h₂)

/-- Retracting leaf positions onto their parent internal positions everywhere outside their unique
labeled witness leaf and intersecting with a preconnected vertex set `Rc` containing all labeled
leaves yields a width-`≤ 1` (bag size `≤ 2`) tree decomposition of `τ.toGraph` vanishing outside
`Rc` and placing every leaf position exclusively at its witness leaf. -/
theorem BinRootedSetup.cleanExtractTD (B : BinRootedSetup α)
    (lab : α → Option V) {τ : Vtree V} (hroot : B.extractVtree lab B.root = some τ)
    (hleaf_only : ∀ u v, lab u = some v → B.childList u = [])
    (hleaf_inj : ∀ u₁ u₂ v, lab u₁ = some v → lab u₂ = some v → u₁ = u₂)
    (Rc : Set α) (hRc_conn : (B.tree.induce Rc).Preconnected)
    (hlab_Rc : ∀ u v, lab u = some v → u ∈ Rc) :
    ∃ bc : α → Set {p : List Bool // p ∈ τ.ValidPos},
      τ.toGraph.IsTreeDecompositionOfWidthLe B.tree bc 1 ∧
      (∀ u, u ∉ Rc → bc u = ∅) ∧
      (∀ u q v, q ∈ bc u → τ.subtreeAt q.1 = some (.leaf v) → lab u = some v) := by
  classical
  let rawBag := B.extractBag lab τ
  obtain ⟨hraw_TD, hraw_card⟩ := B.extractBag_isTD lab hroot
  have hRc_closed : ∀ {u₁ u₂ z : α}, u₁ ∈ Rc → u₂ ∈ Rc →
      z ∈ (B.isTree.uniquePath u₁ u₂).support → z ∈ Rc := by
    intro u₁ u₂ z h₁ h₂ hz
    obtain ⟨p⟩ := hRc_conn ⟨u₁, h₁⟩ ⟨u₂, h₂⟩
    let q := p.toPath
    let emb : B.tree.induce Rc ↪g B.tree := SimpleGraph.Embedding.induce (G := B.tree) Rc
    have hmap_path : (q.1.map emb.toHom).IsPath := q.2.map emb.injective
    have heq : q.1.map emb.toHom = B.isTree.uniquePath (emb.toHom ⟨u₁, h₁⟩) (emb.toHom ⟨u₂, h₂⟩) :=
      B.isTree.uniquePath_eq_of_isPath hmap_path
    have hz' : z ∈ (q.1.map emb.toHom).support := by
      have hsup : (q.1.map emb.toHom).support = (B.isTree.uniquePath u₁ u₂).support :=
        congrArg SimpleGraph.Walk.support heq
      rwa [hsup]
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hz'
    rcases hz' with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
  have hsep_sector : ∀ {u w₁ w₂ : α},
      w₁ ∈ B.isTree.sector B.root u → w₂ ∉ B.isTree.sector B.root u →
      u ∈ (B.isTree.uniquePath w₁ w₂).support := by
    intro u w₁ w₂ h1 h2
    by_contra hu_not
    have hadj_stay : ∀ {a b : α}, B.tree.Adj a b →
        a ∈ B.isTree.sector B.root u → a ≠ u → b ∈ B.isTree.sector B.root u := by
      intro a b hadj ha hne
      rcases (B.isTree.adj_iff_isChild_or_isChild (o := B.root)).mp hadj with hch | hch
      · exact B.isTree.isAncestor_trans ha hch.isAncestor
      · have har : a ≠ B.root := fun h ↦ by
          subst h; exact hne ((B.isTree.isAncestor_root_iff).mp ha).symm
        have hpar_eq : b = B.isTree.treeParent B.root a :=
          ((B.isTree.treeParent_eq_iff har).mpr hch).symm
        rw [hpar_eq]
        exact ((B.isTree.isAncestor_iff_eq_or_isAncestor_treeParent har).mp ha).resolve_left
          hne.symm
    have hwalk : ∀ {a b : α} (p : B.tree.Walk a b),
        a ∈ B.isTree.sector B.root u → u ∉ p.support → b ∈ B.isTree.sector B.root u := by
      intro a b p
      induction p with
      | nil => intro ha _; exact ha
      | @cons a b d hab p' ih =>
        intro ha hnot
        have hne : a ≠ u := fun h ↦ hnot (h ▸ SimpleGraph.Walk.start_mem_support _)
        exact ih (hadj_stay hab ha hne) fun hm ↦ hnot (by simp [hm])
    exact h2 (hwalk (B.isTree.uniquePath w₁ w₂) h1 hu_not)
  cases τ with
  | leaf v =>
    have hspec_r := B.extractVtree_spec lab hleaf_only hleaf_inj B.root
    rw [hroot] at hspec_r
    obtain ⟨w, _, hw_lab⟩ := (hspec_r.2 v).mp (by simp)
    let bc_leaf : α → Set {p : List Bool // p ∈ (Vtree.leaf v).ValidPos} :=
      fun u ↦ if u = w then Set.univ else ∅
    have hsub_single : ∀ q : {p : List Bool // p ∈ (Vtree.leaf v).ValidPos}, q.1 = [] := by
      intro ⟨p, hp⟩
      cases p with
      | nil => rfl
      | cons _ _ => rw [Vtree.mem_validPos_iff] at hp; simp at hp
    refine ⟨bc_leaf, ⟨⟨B.isTree, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨w, by simp [bc_leaf]⟩
    · intro q₁ q₂ hadj
      rw [Vtree.toGraph_adj, hsub_single q₁, hsub_single q₂] at hadj; simp at hadj
    · intro q
      have hset : {u : α | q ∈ bc_leaf u} = {w} := by ext u; simp [bc_leaf]
      rw [hset]; rintro ⟨_, h1⟩ ⟨_, h2⟩
      simp only [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
    · intro u
      by_cases hu : u = w
      · subst hu
        let s : Finset {p : List Bool // p ∈ (Vtree.leaf v).ValidPos} :=
          {⟨[], Vtree.nil_mem_validPos _⟩}
        have hsub : bc_leaf u ⊆ (s : Set _) := fun q _ ↦ by
          simp only [s, Finset.coe_singleton, Set.mem_singleton_iff]
          exact Subtype.ext (hsub_single q)
        exact ⟨s.finite_toSet.subset hsub,
          (Set.ncard_le_ncard hsub s.finite_toSet).trans (by simp [s])⟩
      · simp [bc_leaf, hu]
    · intro u hnc
      have hne_w : u ≠ w := fun h ↦ hnc (h ▸ hlab_Rc w v hw_lab)
      simp [bc_leaf, hne_w]
    · intro u q v' hq hsub
      by_cases hu : u = w
      · subst hu
        rw [hsub_single q, Vtree.subtreeAt_nil] at hsub
        injection hsub with ev; injection ev with ev'; exact ev' ▸ hw_lab
      · simp [bc_leaf, hu] at hq
  | node l₀ r₀ =>
    let τc : Vtree V := .node l₀ r₀
    have hnil_int : ¬ τc.isLeafPos [] := by
      rw [Vtree.isLeafPos_iff, Vtree.subtreeAt_nil]
      rintro ⟨v, h⟩; dsimp [τc] at h; cases h
    let proj : {p : List Bool // p ∈ τc.ValidPos} → {p : List Bool // p ∈ τc.ValidPos} :=
      fun q ↦
        if τc.isLeafPos q.1 then
          ⟨q.1.dropLast, Vtree.mem_validPos_of_prefix (List.dropLast_prefix q.1) q.2⟩
        else q
    have hproj_int : ∀ q : {p : List Bool // p ∈ τc.ValidPos},
        ¬ τc.isLeafPos q.1 → proj q = q := fun q hq ↦ by
      dsimp only [proj]; simp only [hq, ↓reduceIte]
    have hproj_leaf : ∀ q : {p : List Bool // p ∈ τc.ValidPos}, τc.isLeafPos q.1 →
        q.1 ≠ [] ∧ ¬ τc.isLeafPos (proj q).1 ∧ τc.toGraph.Adj (proj q) q := by
      intro q hql
      have hne0 : q.1 ≠ [] := fun h ↦ hnil_int (h ▸ hql)
      have hdrop_app : q.1.dropLast ++ [q.1.getLast hne0] = q.1 :=
        List.dropLast_append_getLast hne0
      have hproj_eq : (proj q).1 = q.1.dropLast := by
        dsimp only [proj]; simp only [hql, ↓reduceIte]
      refine ⟨hne0, ?_, ?_⟩
      · rw [hproj_eq, Vtree.isLeafPos_iff]
        rintro ⟨v, hv⟩
        have hqval := q.2
        rw [Vtree.mem_validPos_iff, ← hdrop_app, Vtree.subtreeAt_append, hv] at hqval; simp at hqval
      · rw [Vtree.toGraph_adj, hproj_eq]
        cases hb : q.1.getLast hne0
        · exact .inl (hb ▸ hdrop_app).symm
        · exact .inr (.inl (hb ▸ hdrop_app).symm)
    have hpos_ne_nil_in_Rc : ∀ u p, B.extractPos lab u = some p → p ≠ [] → u ∈ Rc := by
      intro u p hpu hpne
      have hsub_u : ∃ σ, B.extractVtree lab u = some σ ∧ τc.subtreeAt p = some σ := by
        cases hv : B.extractVtree lab u with
        | none => rw [(B.extractPos_spec lab hroot u).2 hv] at hpu; cases hpu
        | some σ =>
          obtain ⟨p', hp', hsub'⟩ := (B.extractPos_spec lab hroot u).1 σ hv
          rw [hp'] at hpu; injection hpu with e; subst e; exact ⟨σ, rfl, hsub'⟩
      obtain ⟨σu, hσu, hsub_p⟩ := hsub_u
      have hsp_u := B.extractVtree_spec lab hleaf_only hleaf_inj u
      rw [hσu] at hsp_u
      obtain ⟨x₁, hx₁⟩ := List.exists_mem_of_ne_nil σu.vars (vtree_vars_ne_nil σu)
      obtain ⟨w₁, hw₁_sec, hw₁_lab⟩ := (hsp_u.2 x₁).mp hx₁
      have hsp_r := B.extractVtree_spec lab hleaf_only hleaf_inj B.root
      rw [hroot] at hsp_r
      have hdisj_lr : List.Disjoint l₀.vars r₀.vars := by
        have hval := hsp_r.1
        rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hval
        exact fun x hxl hxr ↦ hval.2.2 x hxl x hxr rfl
      have hex_outside : ∃ w₂ ∈ Rc, w₂ ∉ B.isTree.sector B.root u := by
        cases hp : p with
        | nil => exact (hpne hp).elim
        | cons b rest =>
          cases b
          · obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil r₀.vars (vtree_vars_ne_nil r₀)
            obtain ⟨w₂, _, hw₂_lab⟩ := (hsp_r.2 x₂).mp (by simp [hx₂])
            refine ⟨w₂, hlab_Rc w₂ x₂ hw₂_lab, fun hw₂_sec ↦ ?_⟩
            have hx₂_σu : x₂ ∈ σu.vars := (hsp_u.2 x₂).mpr ⟨w₂, hw₂_sec, hw₂_lab⟩
            have hsub_l :=
              Vtree.posVars_subset_of_prefix (τ := τc) (⟨rest, by simp [hp]⟩ : [false] <+: p)
            rw [Vtree.posVars_of_subtreeAt hsub_p, Vtree.posVars_of_subtreeAt
              (by simp [τc] : τc.subtreeAt [false] = some l₀)] at hsub_l
            exact hdisj_lr (hsub_l hx₂_σu) hx₂
          · obtain ⟨x₂, hx₂⟩ := List.exists_mem_of_ne_nil l₀.vars (vtree_vars_ne_nil l₀)
            obtain ⟨w₂, _, hw₂_lab⟩ := (hsp_r.2 x₂).mp (by simp [hx₂])
            refine ⟨w₂, hlab_Rc w₂ x₂ hw₂_lab, fun hw₂_sec ↦ ?_⟩
            have hx₂_σu : x₂ ∈ σu.vars := (hsp_u.2 x₂).mpr ⟨w₂, hw₂_sec, hw₂_lab⟩
            have hsub_r :=
              Vtree.posVars_subset_of_prefix (τ := τc) (⟨rest, by simp [hp]⟩ : [true] <+: p)
            rw [Vtree.posVars_of_subtreeAt hsub_p, Vtree.posVars_of_subtreeAt
              (by simp [τc] : τc.subtreeAt [true] = some r₀)] at hsub_r
            exact hdisj_lr hx₂ (hsub_r hx₂_σu)
      obtain ⟨w₂, hw₂_Rc, hw₂_nsec⟩ := hex_outside
      exact hRc_closed (hlab_Rc w₁ x₁ hw₁_lab) hw₂_Rc (hsep_sector hw₁_sec hw₂_nsec)
    have hraw_ne_nil_in_Rc : ∀ u (q : {p : List Bool // p ∈ τc.ValidPos}),
        q ∈ rawBag u → q.1 ≠ [] → u ∈ Rc := by
      intro u q hq hqne
      rcases hq with hpu | ⟨hur, hact, hpp⟩
      · exact hpos_ne_nil_in_Rc u q.1 hpu hqne
      · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.mp hact
        obtain ⟨pu, hpu, _⟩ := (B.extractPos_spec lab hroot u).1 σ hσ
        have hpune : pu ≠ [] := by
          intro h0; subst h0
          obtain ⟨pp, hpp', hstep⟩ := B.extractPos_step lab hroot hpu hur
          rw [hpp] at hpp'; injection hpp' with e; subst e
          rcases hstep with h1 | h1 | h1
          · exact hqne h1.symm
          · simp at h1
          · simp at h1
        exact hpos_ne_nil_in_Rc u pu hpu hpune
    have hleaf_wit : ∀ q : {p : List Bool // p ∈ τc.ValidPos}, ∀ v : V,
        τc.subtreeAt q.1 = some (.leaf v) →
        ∃! w : α, lab w = some v ∧ B.extractPos lab w = some q.1 := by
      intro q v hsub
      have hsp_r := B.extractVtree_spec lab hleaf_only hleaf_inj B.root
      rw [hroot] at hsp_r
      have hv_mem : v ∈ τc.vars := by
        have := Vtree.posVars_subset_of_prefix (τ := τc) (List.nil_prefix (l := q.1))
        rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt hsub] at this; exact this (by simp)
      obtain ⟨w, _, hw_lab⟩ := (hsp_r.2 v).mp hv_mem
      have hw_ev : B.extractVtree lab w = some (.leaf v) := by
        rw [B.extractVtree_nil lab (hleaf_only w v hw_lab), hw_lab]; rfl
      obtain ⟨pw, hpw, hsub_w⟩ := (B.extractPos_spec lab hroot w).1 (.leaf v) hw_ev
      have hp_eq : pw = q.1 := vtree_leaf_pos_unique hsp_r.1 hsub_w hsub
      exact ⟨w, ⟨hw_lab, hp_eq ▸ hpw⟩, fun w' ⟨hw'_lab, _⟩ ↦ hleaf_inj w' w v hw'_lab hw_lab⟩
    let bc_node : α → Set {p : List Bool // p ∈ τc.ValidPos} := fun u ↦
      if u ∈ Rc then
        if (lab u).isSome then
          {q | B.extractPos lab u = some q.1} ∪ proj '' {q | B.extractPos lab u = some q.1}
        else proj '' rawBag u
      else ∅
    have hlab_bag : ∀ u v, lab u = some v →
        ∃ q : {p : List Bool // p ∈ τc.ValidPos},
          B.extractPos lab u = some q.1 ∧ τc.subtreeAt q.1 = some (.leaf v) ∧
          bc_node u = {q, proj q} ∧ proj q ∈ proj '' rawBag u ∧
          ∀ r ∈ rawBag u, proj r = proj q := by
      intro u v hlu
      have hev_u : B.extractVtree lab u = some (.leaf v) := by
        rw [B.extractVtree_nil lab (hleaf_only u v hlu), hlu]; rfl
      obtain ⟨pu, hpu, hsub_u⟩ := (B.extractPos_spec lab hroot u).1 (.leaf v) hev_u
      let qu : {p : List Bool // p ∈ τc.ValidPos} := ⟨pu, by
        rw [Vtree.mem_validPos_iff]; exact Option.isSome_iff_exists.mpr ⟨.leaf v, hsub_u⟩⟩
      have hqu_leaf : τc.isLeafPos qu.1 := ⟨v, hsub_u⟩
      have hu_Rc : u ∈ Rc := hlab_Rc u v hlu
      have hbc_eq : bc_node u = {qu, proj qu} := by
        ext r
        simp only [bc_node, hu_Rc, ↓reduceIte, hlu, Option.isSome_some, Set.mem_union,
          Set.mem_ofPred_eq, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (hr | ⟨s, hs, rfl⟩)
          · rw [hpu] at hr; injection hr with e; exact .inl (Subtype.ext e.symm)
          · rw [hpu] at hs; injection hs with e; exact .inr (congrArg proj (Subtype.ext e.symm))
        · rintro (rfl | rfl)
          · exact .inl hpu
          · exact .inr ⟨qu, hpu, rfl⟩
      refine ⟨qu, hpu, hsub_u, hbc_eq, ⟨qu, .inl hpu, rfl⟩, fun r hr ↦ ?_⟩
      rcases hr with hr | ⟨hur, _, hpp⟩
      · rw [hpu] at hr; injection hr with e; exact congrArg proj (Subtype.ext e.symm)
      · obtain ⟨pp, hpp', hstep⟩ := B.extractPos_step lab hroot hpu hur
        rw [hpp] at hpp'; injection hpp' with e; subst e
        rcases hstep with heq | heq | heq
        · exact congrArg proj (Subtype.ext heq.symm)
        · have hr_eq : r = proj qu := Subtype.ext (by
            dsimp only [proj]; simp only [hqu_leaf, ↓reduceIte]; simp [qu, heq])
          rw [hr_eq, hproj_int _ (hproj_leaf qu hqu_leaf).2.1]
        · have hr_eq : r = proj qu := Subtype.ext (by
            dsimp only [proj]; simp only [hqu_leaf, ↓reduceIte]; simp [qu, heq])
          rw [hr_eq, hproj_int _ (hproj_leaf qu hqu_leaf).2.1]
    have hbc_int_iff : ∀ u (p : {q : List Bool // q ∈ τc.ValidPos}), ¬ τc.isLeafPos p.1 →
        (p ∈ bc_node u ↔ u ∈ Rc ∧ ∃ r ∈ rawBag u, proj r = p) := by
      intro u p hp_int
      by_cases huRc : u ∈ Rc
      · cases hlu : lab u with
        | none =>
          simp only [bc_node, huRc, ↓reduceIte, hlu, Option.isSome_none, Bool.false_eq_true,
            Set.mem_image, true_and]
          rfl
        | some v =>
          obtain ⟨qu, _, hsub_u, hbc_eq, hmem_proj, hall_proj⟩ := hlab_bag u v hlu
          rw [hbc_eq]
          simp only [huRc, true_and, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.elim (fun heq ↦ (hp_int (heq ▸ ⟨v, hsub_u⟩)).elim)
              (fun heq ↦ heq ▸ hmem_proj),
            fun ⟨r, hr, heq⟩ ↦ .inr (heq ▸ hall_proj r hr)⟩
      · simp [bc_node, huRc]
    have hbc_leaf_iff : ∀ u (q : {p : List Bool // p ∈ τc.ValidPos}) (v : V),
        τc.subtreeAt q.1 = some (.leaf v) → (q ∈ bc_node u ↔ lab u = some v) := by
      intro u q v hsub
      have hq_leaf : τc.isLeafPos q.1 := ⟨v, hsub⟩
      constructor
      · intro hq
        by_cases huRc : u ∈ Rc
        · cases hlu : lab u with
          | none =>
            simp only [bc_node, huRc, ↓reduceIte, hlu, Option.isSome_none, Bool.false_eq_true,
              Set.mem_image] at hq
            rcases hq with ⟨r, _, hr_eq⟩
            by_cases hrl : τc.isLeafPos r.1
            · exact ((hproj_leaf r hrl).2.1 (hr_eq ▸ hq_leaf)).elim
            · rw [hproj_int r hrl] at hr_eq; exact (hrl (hr_eq ▸ hq_leaf)).elim
          | some v' =>
            obtain ⟨qu, _, hsub_u, hbc_eq, _, _⟩ := hlab_bag u v' hlu
            rw [hbc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
            rcases hq with rfl | hproj_eq
            · rw [hsub] at hsub_u; injection hsub_u with ev; injection ev with ev'
              exact congrArg some ev'.symm
            · exact ((hproj_leaf qu ⟨v', hsub_u⟩).2.1 (hproj_eq ▸ hq_leaf)).elim
        · simp [bc_node, huRc] at hq
      · intro hlu
        obtain ⟨qu, hpu, _, hbc_eq, _, _⟩ := hlab_bag u v hlu
        obtain ⟨w, ⟨hw_lab, hw_pos⟩, _⟩ := hleaf_wit q v hsub
        have huw : u = w := hleaf_inj u w v hlu hw_lab
        subst huw; rw [hw_pos] at hpu; injection hpu with ep
        rw [hbc_eq, Set.mem_insert_iff]; exact .inl (Subtype.ext ep)
    refine ⟨bc_node, ⟨⟨B.isTree, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hql : τc.isLeafPos q.1
      · obtain ⟨v, hsub⟩ := hql
        obtain ⟨w, ⟨hw_lab, _⟩, _⟩ := hleaf_wit q v hsub
        exact ⟨w, (hbc_leaf_iff w q v hsub).mpr hw_lab⟩
      · have hsub_q : ∃ l r, τc.subtreeAt q.1 = some (.node l r) := by
          cases hsq : τc.subtreeAt q.1 with
          | none => have := q.2; rw [Vtree.mem_validPos_iff, hsq] at this; simp at this
          | some σ =>
            cases σ with
            | leaf v => exact (hql ⟨v, hsq⟩).elim
            | node l r => exact ⟨l, r, rfl⟩
        obtain ⟨l, r, hsq⟩ := hsub_q
        let q' : {p : List Bool // p ∈ τc.ValidPos} :=
          ⟨q.1 ++ [false], by rw [Vtree.mem_validPos_iff, Vtree.subtreeAt_append, hsq]; simp⟩
        obtain ⟨u, hqu, hq'u⟩ :=
          hraw_TD.exists_bag_of_adj ((Vtree.toGraph_adj).mpr (.inl rfl) : τc.toGraph.Adj q q')
        have huRc : u ∈ Rc := hraw_ne_nil_in_Rc u q' hq'u (by simp [q'])
        exact ⟨u, (hbc_int_iff u q hql).mpr ⟨huRc, q, hqu, hproj_int q hql⟩⟩
    · intro q₁ q₂ hadj
      by_cases h₁ : τc.isLeafPos q₁.1
      · obtain ⟨v, hsub⟩ := h₁
        obtain ⟨w, ⟨hw_lab, _⟩, _⟩ := hleaf_wit q₁ v hsub
        obtain ⟨qu, _, hsub_u, hbc_eq, _, _⟩ := hlab_bag w v hw_lab
        have hq₁_eq : q₁ = qu := by
          have := (hbc_leaf_iff w q₁ v hsub).mpr hw_lab
          rw [hbc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this
          exact this.resolve_right fun heq ↦ (hproj_leaf qu ⟨v, hsub_u⟩).2.1 (heq ▸ ⟨v, hsub⟩)
        have hq₂_eq : q₂ = proj q₁ := by
          have hql : τc.isLeafPos q₁.1 := ⟨v, hsub⟩
          rw [Vtree.toGraph_adj] at hadj
          rcases hadj with h | h | h | h
          · have := q₂.2; rw [Vtree.mem_validPos_iff, h, Vtree.subtreeAt_append, hsub] at this
            simp at this
          · have := q₂.2; rw [Vtree.mem_validPos_iff, h, Vtree.subtreeAt_append, hsub] at this
            simp at this
          · exact Subtype.ext (by dsimp only [proj]; simp only [hql, ↓reduceIte]; simp [h])
          · exact Subtype.ext (by dsimp only [proj]; simp only [hql, ↓reduceIte]; simp [h])
        refine ⟨w, (hbc_leaf_iff w q₁ v hsub).mpr hw_lab, ?_⟩
        rw [hbc_eq, hq₂_eq, hq₁_eq]; exact .inr rfl
      · by_cases h₂ : τc.isLeafPos q₂.1
        · obtain ⟨v, hsub⟩ := h₂
          obtain ⟨w, ⟨hw_lab, _⟩, _⟩ := hleaf_wit q₂ v hsub
          obtain ⟨qu, _, hsub_u, hbc_eq, _, _⟩ := hlab_bag w v hw_lab
          have hq₂_eq : q₂ = qu := by
            have := (hbc_leaf_iff w q₂ v hsub).mpr hw_lab
            rw [hbc_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at this
            exact this.resolve_right fun heq ↦ (hproj_leaf qu ⟨v, hsub_u⟩).2.1 (heq ▸ ⟨v, hsub⟩)
          have hq₁_eq : q₁ = proj q₂ := by
            have hql : τc.isLeafPos q₂.1 := ⟨v, hsub⟩
            rw [Vtree.toGraph_adj] at hadj
            rcases hadj with h | h | h | h
            · exact Subtype.ext (by dsimp only [proj]; simp only [hql, ↓reduceIte]; simp [h])
            · exact Subtype.ext (by dsimp only [proj]; simp only [hql, ↓reduceIte]; simp [h])
            · have := q₁.2; rw [Vtree.mem_validPos_iff, h, Vtree.subtreeAt_append, hsub] at this
              simp at this
            · have := q₁.2; rw [Vtree.mem_validPos_iff, h, Vtree.subtreeAt_append, hsub] at this
              simp at this
          refine ⟨w, ?_, (hbc_leaf_iff w q₂ v hsub).mpr hw_lab⟩
          rw [hbc_eq, hq₁_eq, hq₂_eq]; exact .inr rfl
        · obtain ⟨u, hu₁, hu₂⟩ := hraw_TD.exists_bag_of_adj hadj
          have huRc : u ∈ Rc := by
            rw [Vtree.toGraph_adj] at hadj
            rcases hadj with h | h | h | h
            · exact hraw_ne_nil_in_Rc u q₂ hu₂ (by rw [h]; simp)
            · exact hraw_ne_nil_in_Rc u q₂ hu₂ (by rw [h]; simp)
            · exact hraw_ne_nil_in_Rc u q₁ hu₁ (by rw [h]; simp)
            · exact hraw_ne_nil_in_Rc u q₁ hu₁ (by rw [h]; simp)
          exact ⟨u, (hbc_int_iff u q₁ h₁).mpr ⟨huRc, q₁, hu₁, hproj_int q₁ h₁⟩,
            (hbc_int_iff u q₂ h₂).mpr ⟨huRc, q₂, hu₂, hproj_int q₂ h₂⟩⟩
    · intro q
      by_cases hql : τc.isLeafPos q.1
      · obtain ⟨v, hsub⟩ := hql
        obtain ⟨w, ⟨hw_lab, _⟩, _⟩ := hleaf_wit q v hsub
        have hset : {u : α | q ∈ bc_node u} = {w} := by
          ext u; rw [Set.mem_ofPred_eq, hbc_leaf_iff u q v hsub, Set.mem_singleton_iff]
          exact ⟨fun h ↦ hleaf_inj u w v h hw_lab, fun h ↦ h ▸ hw_lab⟩
        rw [hset]; rintro ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
      · let Fraw : Set α := {u | ∃ r ∈ rawBag u, proj r = q}
        have hFraw_conn : (B.tree.induce Fraw).Preconnected := by
          obtain ⟨u₀, hu₀⟩ := hraw_TD.exists_mem_of_vertex q
          have hu₀F : u₀ ∈ Fraw := ⟨q, hu₀, hproj_int q hql⟩
          have lift_fib : ∀ (r : {p : List Bool // p ∈ τc.ValidPos}) (hrproj : proj r = q)
              {x y : {u | r ∈ rawBag u}},
              (B.tree.induce {u | r ∈ rawBag u}).Reachable x y →
              (B.tree.induce Fraw).Reachable ⟨x.1, r, x.2, hrproj⟩ ⟨y.1, r, y.2, hrproj⟩ := by
            intro r hrproj x y ⟨p⟩
            exact ⟨p.map ({ toFun := fun z ↦ ⟨z.1, r, z.2, hrproj⟩, map_rel' := id } :
              B.tree.induce {u | r ∈ rawBag u} →g B.tree.induce Fraw)⟩
          have to_u₀ : ∀ z : Fraw, (B.tree.induce Fraw).Reachable ⟨u₀, hu₀F⟩ z := by
            rintro ⟨u, r, hru, hrproj⟩
            by_cases hrq : r = q
            · subst hrq
              exact lift_fib r hrproj (hraw_TD.preconnected_fiber r ⟨u₀, hu₀⟩ ⟨u, hru⟩)
            · have hrl : τc.isLeafPos r.1 := by
                by_contra hnl; rw [hproj_int r hnl] at hrproj; exact hrq hrproj
              obtain ⟨w, hwq, hwr⟩ := hraw_TD.exists_bag_of_adj (hrproj ▸ (hproj_leaf r hrl).2.2)
              have r₁ :=
                lift_fib q (hproj_int q hql) (hraw_TD.preconnected_fiber q ⟨u₀, hu₀⟩ ⟨w, hwq⟩)
              have r₂ := lift_fib r hrproj (hraw_TD.preconnected_fiber r ⟨w, hwr⟩ ⟨u, hru⟩)
              exact r₁.trans r₂
          exact fun x y ↦ (to_u₀ x).symm.trans (to_u₀ y)
        have hset : {u : α | q ∈ bc_node u} = Rc ∩ Fraw := by ext u; exact hbc_int_iff u q hql
        rw [hset]
        rintro ⟨u₁, hRc₁, hF₁⟩ ⟨u₂, hRc₂, hF₂⟩
        obtain ⟨p⟩ := hFraw_conn ⟨u₁, hF₁⟩ ⟨u₂, hF₂⟩
        let qpath := p.toPath
        let embF : B.tree.induce Fraw ↪g B.tree := SimpleGraph.Embedding.induce (G := B.tree) Fraw
        have hmap_path : (qpath.1.map embF.toHom).IsPath := qpath.2.map embF.injective
        have heq_path : qpath.1.map embF.toHom =
            B.isTree.uniquePath (embF.toHom ⟨u₁, hF₁⟩) (embF.toHom ⟨u₂, hF₂⟩) :=
          B.isTree.uniquePath_eq_of_isPath hmap_path
        have hlift : ∀ {a b : Fraw} (w : (B.tree.induce Fraw).Walk a b),
            (∀ z ∈ w.support, z.1 ∈ Rc) → ∀ (ha : a.1 ∈ Rc) (hb : b.1 ∈ Rc),
              (B.tree.induce (Rc ∩ Fraw)).Reachable ⟨a.1, ha, a.2⟩ ⟨b.1, hb, b.2⟩ := by
          intro a b w
          induction w with
          | nil => intro _ _ _; exact .refl _
          | @cons x y z hxy w' ih =>
            intro hall hx hz
            have hy : y.1 ∈ Rc := hall y (by simp)
            have hadj' : (B.tree.induce (Rc ∩ Fraw)).Adj ⟨x.1, hx, x.2⟩ ⟨y.1, hy, y.2⟩ := hxy
            exact hadj'.reachable.trans (ih (fun t ht ↦ hall t (by simp [ht])) hy hz)
        refine hlift qpath.1 (fun z hz ↦ hRc_closed hRc₁ hRc₂ ?_) hRc₁ hRc₂
        have hsup : (B.isTree.uniquePath u₁ u₂).support = (qpath.1.map embF.toHom).support :=
          (congrArg SimpleGraph.Walk.support heq_path).symm
        rw [hsup, SimpleGraph.Walk.support_map, List.mem_map]; exact ⟨z, hz, rfl⟩
    · intro u
      by_cases huRc : u ∈ Rc
      · cases hlu : lab u with
        | none =>
          have hbc_eq : bc_node u = proj '' rawBag u := by simp [bc_node, huRc, hlu]
          rw [hbc_eq]
          exact ⟨(hraw_card u).1.image proj,
            (Set.ncard_image_le (hraw_card u).1).trans (hraw_card u).2⟩
        | some v =>
          obtain ⟨qu, _, _, hbc_eq, _, _⟩ := hlab_bag u v hlu
          rw [hbc_eq]
          exact ⟨(Set.finite_singleton _).insert _, (Set.ncard_insert_le _ _).trans (by simp)⟩
      · simp [bc_node, huRc]
    · intro u hnc; simp [bc_node, hnc]
    · intro u q v hq hsub; exact (hbc_leaf_iff u q v hsub).mp hq

end BinaryTreeVtree

end Papers.arxiv_2502_00434
