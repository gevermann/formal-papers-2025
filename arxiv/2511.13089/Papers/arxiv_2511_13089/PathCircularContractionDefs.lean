module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerry Toft, "A new minor-closed class of
   transversal matroids", arXiv:2511.13089 (v1), https://arxiv.org/abs/2511.13089. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of CC BY
   4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13089.PathCircularGraph

/-!
# Contraction Graph and Contracted Path Definitions

Core definitions and foundational validity lemmas for the path-contraction graph $G'$ and
contracted path construction $\mathcal{P}'$ from Section 4 (lines 689–791) of Gerry Toft, *A new
minor-closed class of transversal matroids* (`arXiv:2511.13089v1`), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2511_13089.ContractedVert`, `contractedGraph`,
  `contractedGraph_adj_inl_inl`, `contractedGraph_adj_inr_inl`, `contractedGraph_adj_inl_inr`,
  `contractedGraph_adj_inr_inr`: vertex type and simple graph structure for $G'$.
- `Papers.arxiv_2511_13089.mkGraphPath`, `vertIdx`, `mapCaseA`, `inrSeg`, `inrSegRev`,
  `bridgePath`, `mapInlSub`, `contractedVertsSubset`, `contractedVertsList`, `contractedPath`,
  `contractedPaths`, `literalContractedHeadRaw`, `literalContractedDropLast`,
  `literalContractedVerts`: contracted vertex list builders, contracted paths, and literal
  Section 4 path rule.
- `Papers.arxiv_2511_13089.coversVert`, `ValidContractedList`, `ValidCase01q`,
  `caseA_valid_and_mem`, `case01_valid_and_mem`: shared validity predicates and Case 0/1 and Case A
  verification lemmas.

## Source correspondence

In `transversal2.tex` (Section 4, `\label{minorclosed}`):

- Contracted graph $G'$ (line 689): `ContractedVert`, `contractedGraph`.
- Contracted path construction $\mathcal{P}'$ (line 691): `contractedVertsList`, `contractedPath`,
  `contractedPaths`, together with the literal prose construction `literalContractedVerts`.

## Formalization notes

The Section 4 line 691 literal-definition discrepancy witness is formalized in
`Papers.arxiv_2511_13089.PathCircularLemmas`.
-/

@[expose] public section

namespace Papers.arxiv_2511_13089

open Set Function

/-! ### 1. Contraction Graph (`ContractedVert` and `contractedGraph`) -/

/-- Vertices of the contracted graph $G'$: non-path vertices `{v : V // v ∉ p.verts}` together with
`p.verts.length - 1` subdivision vertices `u_{i,i+1}`. -/
abbrev ContractedVert {V : Type*} (G : SimpleGraph V) (p : GraphPath G) : Type _ :=
  {v : V // v ∉ p.verts} ⊕ Fin (p.verts.length - 1)

/-- Contracted graph $G'$ obtained by subdividing each edge of `p`, connecting `.inr 0` and
`.inr (k - 2)` to external neighbors of `p.verts[0]` and `p.verts[k - 1]` (plus each other when
adjacent in `G` and `k ≥ 4`), and deleting `p.verts`. -/
def contractedGraph {V : Type*} (G : SimpleGraph V) (p : GraphPath G) :
    SimpleGraph (ContractedVert G p) where
  Adj
    | .inl u, .inl v => G.Adj u.1 v.1
    | .inr i, .inl v =>
        (i.1 = 0 ∧ G.Adj (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt))) v.1) ∨
        (i.1 + 2 = p.verts.length ∧ G.Adj (p.verts[p.verts.length - 1]'(Nat.sub_lt
          (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one)) v.1)
    | .inl u, .inr j =>
        (j.1 = 0 ∧ G.Adj u.1 (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt)))) ∨
        (j.1 + 2 = p.verts.length ∧ G.Adj u.1 (p.verts[p.verts.length - 1]'(Nat.sub_lt
          (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt)) Nat.zero_lt_one)))
    | .inr i, .inr j => (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨
        (i ≠ j ∧ ((i.1 = 0 ∧ j.1 + 2 = p.verts.length) ∨ (j.1 = 0 ∧ i.1 + 2 = p.verts.length)) ∧
          G.Adj (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)))
            (p.verts[p.verts.length - 1]'(Nat.sub_lt
              (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one)))
  symm := ⟨fun x y h ↦ by
    rcases x with u | i <;> rcases y with v | j
    · exact h.symm
    · exact h.imp (fun h0 ↦ ⟨h0.1, h0.2.symm⟩) (fun hl ↦ ⟨hl.1, hl.2.symm⟩)
    · exact h.imp (fun h0 ↦ ⟨h0.1, h0.2.symm⟩) (fun hl ↦ ⟨hl.1, hl.2.symm⟩)
    · exact h.elim (fun hs ↦ Or.inl hs.symm) fun ⟨hn, hp, ha⟩ ↦ Or.inr ⟨hn.symm, hp.symm, ha⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with u | i
    · exact G.loopless.irrefl u.1 h
    · rcases h with hs | ⟨hne, _, _⟩ <;> [omega; exact hne rfl]⟩

/-- Adjacency in `contractedGraph G p` between two non-path vertices `u, v : {v // v ∉ p.verts}`. -/
@[simp, grind =]
theorem contractedGraph_adj_inl_inl {V : Type*} (G : SimpleGraph V)
    (p : GraphPath G) (u v : {v : V // v ∉ p.verts}) :
    (contractedGraph G p).Adj (.inl u) (.inl v) ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Adjacency in `contractedGraph G p` between subdivision vertex `.inr i` and non-path vertex
`.inl v`. -/
@[simp, grind =]
theorem contractedGraph_adj_inr_inl {V : Type*} (G : SimpleGraph V)
    (p : GraphPath G) (i : Fin (p.verts.length - 1)) (v : {v : V // v ∉ p.verts}) :
    (contractedGraph G p).Adj (.inr i) (.inl v) ↔
      (i.1 = 0 ∧ G.Adj (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt))) v.1) ∨
      (i.1 + 2 = p.verts.length ∧ G.Adj (p.verts[p.verts.length - 1]'(Nat.sub_lt
        (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one)) v.1) := Iff.rfl

/-- Adjacency in `contractedGraph G p` between non-path vertex `.inl u` and subdivision vertex
`.inr j`. -/
@[simp, grind =]
theorem contractedGraph_adj_inl_inr {V : Type*} (G : SimpleGraph V)
    (p : GraphPath G) (u : {v : V // v ∉ p.verts}) (j : Fin (p.verts.length - 1)) :
    (contractedGraph G p).Adj (.inl u) (.inr j) ↔
      (j.1 = 0 ∧ G.Adj u.1 (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt)))) ∨
      (j.1 + 2 = p.verts.length ∧ G.Adj u.1 (p.verts[p.verts.length - 1]'(Nat.sub_lt
        (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp j.isLt)) Nat.zero_lt_one))) := Iff.rfl

/-- Adjacency in `contractedGraph G p` between two subdivision vertices `.inr i` and `.inr j`. -/
@[simp, grind =]
theorem contractedGraph_adj_inr_inr {V : Type*} (G : SimpleGraph V)
    (p : GraphPath G) (i j : Fin (p.verts.length - 1)) :
    (contractedGraph G p).Adj (.inr i) (.inr j) ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) ∨
      (i ≠ j ∧ ((i.1 = 0 ∧ j.1 + 2 = p.verts.length) ∨ (j.1 = 0 ∧ i.1 + 2 = p.verts.length)) ∧
        G.Adj (p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)))
          (p.verts[p.verts.length - 1]'(Nat.sub_lt
            (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one))) := Iff.rfl

/-! ### 2. Contracted Path Construction -/

/-- Builds a `GraphPath G` from `l`, falling back to `GraphPath.nil` if `l` is invalid. -/
noncomputable def mkGraphPath {V : Type*} (G : SimpleGraph V) (l : List V) : GraphPath G := by
  classical exact if h : l.Nodup ∧ l.IsChain G.Adj then ⟨l, h.1, h.2⟩ else GraphPath.nil

/-- When `l` is duplicate-free and a `G`-chain, `(mkGraphPath G l).verts = l`. -/
theorem mkGraphPath_verts_of_valid {V : Type*} {G : SimpleGraph V} {l : List V}
    (hnd : l.Nodup) (hch : l.IsChain G.Adj) : (mkGraphPath G l).verts = l := by
  classical simp [mkGraphPath, hnd, hch]

/-- Every vertex appearing in `(mkGraphPath G l).verts` belongs to `l`. -/
theorem mem_mkGraphPath_verts_imp {V : Type*} {G : SimpleGraph V} {l : List V} {v : V}
    (hv : v ∈ (mkGraphPath G l).verts) : v ∈ l := by
  classical
  simp only [mkGraphPath] at hv
  split_ifs at hv
  · exact hv
  · simp at hv

/-- Index of `v` in `p.verts`, returning `0` if `v ∉ p.verts`. -/
noncomputable def vertIdx {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (v : V) : ℕ := by
  classical exact if h : v ∈ p.verts then (List.mem_iff_getElem.mp h).choose else 0

/-- For `v ∈ p.verts`, `vertIdx p v < p.verts.length`. -/
theorem vertIdx_lt {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {v : V}
    (hv : v ∈ p.verts) : vertIdx p v < p.verts.length := by
  classical simp only [vertIdx, hv, ↓reduceDIte]; exact (List.mem_iff_getElem.mp hv).choose_spec.1

/-- For `v ∈ p.verts`, `p.verts[vertIdx p v] = v`. -/
theorem getElem_vertIdx {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {v : V}
    (hv : v ∈ p.verts) : p.verts[vertIdx p v]'(vertIdx_lt hv) = v := by
  classical simp only [vertIdx, hv, ↓reduceDIte]; exact (List.mem_iff_getElem.mp hv).choose_spec.2

/-- The index of `p.verts[j]` in `p.verts` is `j`. -/
theorem vertIdx_getElem {V : Type*} {G : SimpleGraph V} (p : GraphPath G) {j : ℕ}
    (hj : j < p.verts.length) : vertIdx p (p.verts[j]'hj) = j :=
  (p.nodup.getElem_inj_iff).mp (getElem_vertIdx (List.getElem_mem hj))

/-- Vertex-wise contraction map in Case A (`¬ ∀ v ∈ p.verts, v ∈ q.verts`). -/
noncomputable def mapCaseA {V : Type*} {G : SimpleGraph V} (p q : GraphPath G) (v : V) :
    Option (ContractedVert G p) := by
  classical
  exact if hv : v ∉ p.verts then some (.inl ⟨v, hv⟩)
  else let j := vertIdx p v
    if _ : j < p.verts.length - 1 ∧
        ∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts then some (.inr ⟨j, by omega⟩)
    else if _ : 0 < j ∧ j < p.verts.length ∧
        ∀ t, j ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts then
      some (.inr ⟨j - 1, by omega⟩)
    else none

/-- Ascending contiguous slice `[.inr a, ..., .inr b]` of subdivision vertices of `p`. -/
def inrSeg {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (a b : ℕ) :
    List (ContractedVert G p) :=
  (((List.finRange (p.verts.length - 1)).drop a).take (b + 1 - a)).map Sum.inr

/-- Descending contiguous slice `[.inr b, ..., .inr a]` of subdivision vertices of `p`. -/
def inrSegRev {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (a b : ℕ) :
    List (ContractedVert G p) := (inrSeg p a b).reverse

/-- Unfolding characterization of `inrSegRev`. -/
theorem inrSegRev_def {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (a b : ℕ) :
    inrSegRev p a b = (inrSeg p a b).reverse := rfl

/-- Bridge/cyclic rearrangement of `p`'s subdivision vertices around an external bridge `mid`. -/
def bridgePath {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (c : ℕ) (mid : List (ContractedVert G p)) (rev : Bool) : List (ContractedVert G p) :=
  let res := inrSegRev p 0 (c - 1) ++ mid ++ inrSegRev p (max c 1) (p.verts.length - 2)
  if rev then res.reverse else res

/-- Unfolding of `bridgePath` in the unreversed case `rev = false`. -/
theorem bridgePath_false_eq {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (c : ℕ) (mid : List (ContractedVert G p)) :
    bridgePath p c mid false =
      inrSegRev p 0 (c - 1) ++ mid ++ inrSegRev p (max c 1) (p.verts.length - 2) := rfl

/-- Reversing `bridgePath p c mid false` gives `bridgePath p c mid true`. -/
theorem bridgePath_true_eq {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (c : ℕ) (mid : List (ContractedVert G p)) :
    bridgePath p c mid true = (bridgePath p c mid false).reverse := rfl

/-- Maps vertices of `l` outside `p.verts` to `.inl` vertices of `ContractedVert G p`. -/
noncomputable def mapInlSub {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (l : List V) :
    List (ContractedVert G p) := by
  classical exact l.filterMap (fun v ↦ if hv : v ∉ p.verts then some (.inl ⟨v, hv⟩) else none)

/-- Case B (`2 ≤ p.verts.length` and `∀ v ∈ p.verts, v ∈ q.verts`) builder for
`contractedVertsList p q`. -/
noncomputable def contractedVertsSubset {V : Type*} {G : SimpleGraph V}
    (p q : GraphPath G) : List (ContractedVert G p) := by
  classical
  exact
    let k := p.verts.length
    let ext₁ := q.verts.takeWhile (· ∉ p.verts); let rest₁ := q.verts.dropWhile (· ∉ p.verts)
    let mid := rest₁.takeWhile (· ∈ p.verts); let rest₂ := rest₁.dropWhile (· ∈ p.verts)
    if ∀ v ∈ rest₂, v ∉ p.verts then
      if _ : k = 2 then mapInlSub p ext₁ ++ [.inr ⟨0, by omega⟩] ++ mapInlSub p rest₂
      else if mid = p.verts then mapInlSub p ext₁ ++ inrSeg p 0 (k - 2) ++ mapInlSub p rest₂
      else if mid = p.verts.reverse then
        mapInlSub p ext₁ ++ inrSegRev p 0 (k - 2) ++ mapInlSub p rest₂
      else if hkpos : 0 < k then
        let j0 := vertIdx p (mid.headD (p.verts[0]'hkpos))
        let j1 := vertIdx p (mid.getLastD (p.verts[0]'hkpos))
        if j0 + 1 = j1 then bridgePath p j0 [] false else bridgePath p j1 [] true
      else []
    else let bridge := rest₂.takeWhile (· ∉ p.verts); let R := rest₂.dropWhile (· ∉ p.verts)
      let bridgeInl := mapInlSub p bridge
      if _ : k = 2 then [.inr ⟨0, by omega⟩] ++ bridgeInl
      else if hkpos : 0 < k then
        if mid.getLast? = some (p.verts[0]'hkpos) then
          bridgePath p (mid.length - 1) bridgeInl false
        else bridgePath p (R.length - 1) bridgeInl.reverse true
      else []

/-- Underlying vertex list for `contractedPath p q`. -/
noncomputable def contractedVertsList {V : Type*} {G : SimpleGraph V}
    (p q : GraphPath G) : List (ContractedVert G p) := by
  classical
  exact
    if _ : p.verts.length ≤ 1 then mapInlSub p q.verts
    else if _ : ∀ v ∈ p.verts, v ∈ q.verts then contractedVertsSubset p q
    else q.verts.filterMap (mapCaseA p q)

/-- Branch characterization of `contractedVertsList` when `p.verts.length ≤ 1`. -/
theorem contractedVertsList_of_length_le_one {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    (hk : p.verts.length ≤ 1) : contractedVertsList p q = mapInlSub p q.verts := by
  classical simp [contractedVertsList, hk]

/-- Branch characterization of `contractedVertsList` when `2 ≤ p.verts.length` and `q` misses
some vertex of `p`. -/
theorem contractedVertsList_of_not_subset {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    (hk : 2 ≤ p.verts.length) (hnot : ¬ ∀ v ∈ p.verts, v ∈ q.verts) :
    contractedVertsList p q = q.verts.filterMap (mapCaseA p q) := by
  classical
  have hk' : ¬ p.verts.length ≤ 1 := by omega
  simp [contractedVertsList, hk', hnot]

/-- Branch characterization of `contractedVertsList` in Case B (`2 ≤ p.verts.length` and
`∀ v ∈ p.verts, v ∈ q.verts`). -/
theorem contractedVertsList_of_subset {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    (hk : 2 ≤ p.verts.length) (hsub : ∀ v ∈ p.verts, v ∈ q.verts) :
    contractedVertsList p q = contractedVertsSubset p q := by
  classical
  have hk' : ¬ p.verts.length ≤ 1 := by omega
  simp only [contractedVertsList, eq_false hk', eq_true hsub, ↓reduceDIte]

/-- Contracted path `p'` in `contractedGraph G p` corresponding to `q`. -/
noncomputable def contractedPath {V : Type*} {G : SimpleGraph V} (p q : GraphPath G) :
    GraphPath (contractedGraph G p) := mkGraphPath (contractedGraph G p) (contractedVertsList p q)

/-- Unfolding characterization of `contractedPath`. -/
theorem contractedPath_def {V : Type*} {G : SimpleGraph V} (p q : GraphPath G) :
    contractedPath p q = mkGraphPath (contractedGraph G p) (contractedVertsList p q) := rfl

/-- Contracted path collection `P'` on `E \ {e₀}` obtained by contracting `p` in `G`. -/
noncomputable def contractedPaths {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (p : GraphPath G) (e₀ : α) :
    ↥(E \ {e₀}) → GraphPath (contractedGraph G p) :=
  fun e ↦ contractedPath p (P ⟨e.1, e.2.1⟩)

/-- Evaluation characterization of `contractedPaths`. -/
@[simp]
theorem contractedPaths_apply {α V : Type*} {G : SimpleGraph V} {E : Set α}
    (P : E → GraphPath G) (p : GraphPath G) (e₀ : α) (e : ↥(E \ {e₀})) :
    contractedPaths P p e₀ e = contractedPath p (P ⟨e.1, e.2.1⟩) := rfl

/-- Raw filtered vertex list for `literalContractedVerts` when `u₁ ∈ q.verts` (omitting `uₖ`). -/
noncomputable def literalContractedHeadRaw {V : Type*} {G : SimpleGraph V}
    (p q : GraphPath G) : List (ContractedVert G p) := by
  classical
  exact q.verts.filterMap fun v ↦
    if hv : v ∉ p.verts then some (.inl ⟨v, hv⟩)
    else let j := vertIdx p v; if hj : j < p.verts.length - 1 then some (.inr ⟨j, hj⟩) else none

/-- Drops the last vertex of `raw` when `2 ≤ raw.length` and its endpoints coincide. -/
noncomputable def literalContractedDropLast {α : Type*} (raw : List α) : List α := by
  classical
  exact if 2 ≤ raw.length ∧ raw.head? = raw.getLast? then raw.dropLast else raw

/-- Literal contracted vertex list from the Section 4 prose rule: omits `uₖ` when `u₁ ∈ q.verts`,
omits `u₁` when `uₖ ∈ q.verts` without `u₁`, and drops the last vertex when `2 ≤ len` and the
endpoints coincide. -/
noncomputable def literalContractedVerts {V : Type*} {G : SimpleGraph V} (p q : GraphPath G) :
    List (ContractedVert G p) := by
  classical
  exact
    if hne : p.verts = [] then mapInlSub p q.verts
    else literalContractedDropLast <|
      if p.verts.head hne ∈ q.verts then literalContractedHeadRaw p q
      else if p.verts.getLast hne ∈ q.verts then q.verts.filterMap fun v ↦
        if hv : v ∉ p.verts then some (.inl ⟨v, hv⟩)
        else let j := vertIdx p v
          if hj : 0 < j ∧ j < p.verts.length then some (.inr ⟨j - 1, by omega⟩) else none
      else mapInlSub p q.verts

/-- Branch characterization of `literalContractedVerts` when `p.verts ≠ []` and
`p.verts.head hne ∈ q.verts`. -/
theorem literalContractedVerts_of_head_mem {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    (hne : p.verts ≠ []) (hhead : p.verts.head hne ∈ q.verts) :
    literalContractedVerts p q = literalContractedDropLast (literalContractedHeadRaw p q) := by
  classical
  simp only [literalContractedVerts, eq_false hne, eq_true hhead, ↓reduceDIte, ↓reduceIte]

/-! ### 3. Shared Chain Helpers, Segment APIs, Case A, and Case 0/1 -/

/-- A duplicate-free list `a` whose elements all belong to `b` has `a.length ≤ b.length`. -/
theorem nodup_length_le_of_subset {α : Type*} {a b : List α}
    (ha : a.Nodup) (hs : ∀ x ∈ a, x ∈ b) : a.length ≤ b.length := by
  classical
  have h := Finset.card_le_card (show a.toFinset ⊆ b.toFinset from
    fun x hx ↦ List.mem_toFinset.mpr (hs x (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup ha] at h; exact h.trans (List.toFinset_card_le b)

/-- Every neighbor of an internal vertex `(P b).verts[i]` in a path-circular collection is one
of `(P b).verts[i - 1]` or `(P b).verts[i + 1]`. -/
theorem adj_internal_eq {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) {b : β} {i : ℕ} (hi0 : 0 < i)
    (hik : i + 1 < (P b).verts.length) {w : V}
    (hw : G.Adj ((P b).verts[i]'(Nat.lt_of_succ_lt hik)) w) :
    w = (P b).verts[i - 1]'(by omega) ∨ w = (P b).verts[i + 1]'hik := by
  have hm : w ∈ G.neighborSet ((P b).verts[i]'(Nat.lt_of_succ_lt hik)) := hw
  rwa [hP.neighborSet_getElem_eq_pair hi0 hik] at hm

/-- Any vertex `v ∈ l` distinct from `l.head` and `l.getLast` occurs at an internal index
`0 < t`, `t + 1 < l.length`. -/
theorem mem_internal_of_ne {V : Type*} {l : List V} (hne : l ≠ []) {v : V}
    (hv : v ∈ l) (h0 : v ≠ l.head hne) (hl : v ≠ l.getLast hne) :
    ∃ (t : ℕ) (_ : 0 < t) (htl : t + 1 < l.length), l[t]'(Nat.lt_of_succ_lt htl) = v := by
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
  rw [List.head_eq_getElem_zero] at h0; rw [List.getLast_eq_getElem] at hl
  exact ⟨t, Nat.pos_of_ne_zero fun h ↦ h0 (by simp [h]),
    lt_of_le_of_ne (Nat.lt_iff_add_one_le.mp ht) fun h ↦ hl (by congr 1; omega), rfl⟩

/-- Transporting `getElem` along a list equality `a = b`. -/
theorem getElem_eq_of_list_eq {α : Type*} {a b : List α} (h : a = b) {i : ℕ}
    (ha : i < a.length) (hb : i < b.length) : a[i]'ha = b[i]'hb := by subst h; rfl

/-- Relation expressing that a contracted vertex `u' : ContractedVert G p` covers `v : V` (either
`u' = .inl w` with `w.1 = v`, or `u' = .inr i` with `v = p.verts[i]` or `v = p.verts[i + 1]`). -/
def coversVert {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (u' : ContractedVert G p) (v : V) : Prop :=
  match u' with
  | .inl w => w.1 = v
  | .inr i => ∃ hi : i.1 + 1 < p.verts.length,
      p.verts[i.1]'(Nat.lt_of_succ_lt hi) = v ∨ p.verts[i.1 + 1]'hi = v

/-- Evaluation of `coversVert` on a non-path vertex `.inl w`. -/
@[simp]
theorem coversVert_inl {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (w : {v : V // v ∉ p.verts}) (v : V) :
    coversVert p (.inl w) v ↔ w.1 = v := Iff.rfl

/-- Evaluation of `coversVert` on a subdivision vertex `.inr i`. -/
@[simp]
theorem coversVert_inr {V : Type*} {G : SimpleGraph V} (p : GraphPath G)
    (i : Fin (p.verts.length - 1)) (v : V) :
    coversVert p (.inr i) v ↔ ∃ hi : i.1 + 1 < p.verts.length,
      p.verts[i.1]'(Nat.lt_of_succ_lt hi) = v ∨ p.verts[i.1 + 1]'hi = v := Iff.rfl

/-- If `3 ≤ p.verts.length` and `p.verts[0]` and `p.verts[p.verts.length - 1]` are adjacent in
`G`, then `.inr 0` and `.inr (p.verts.length - 2)` are adjacent in `contractedGraph G p`. -/
theorem contractedGraph_adj_ends {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    (hk3 : 3 ≤ p.verts.length)
    (hadj : G.Adj (p.verts[0]'(by omega)) (p.verts[p.verts.length - 1]'(by omega))) :
    (contractedGraph G p).Adj (.inr ⟨0, by omega⟩) (.inr ⟨p.verts.length - 2, by omega⟩) := by
  rw [contractedGraph_adj_inr_inr]
  rcases eq_or_ne p.verts.length 3 with h3 | _
  · left; left; dsimp; omega
  · right; exact ⟨Fin.ne_of_val_ne (by dsimp; omega), Or.inl ⟨rfl, by dsimp; omega⟩, hadj⟩

private lemma isChain_pm_one_nodup_range' (a : ℕ) :
    ∀ (l : List ℕ) (hne : l ≠ []), l.Nodup → (∀ x ∈ l, a ≤ x) → l.head hne = a →
      l.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x) → l = List.range' a l.length
  | [], hne, _, _, _, _ => (hne rfl).elim
  | [x], _, _, _, hx, _ => by simp only [List.head_cons] at hx; simp [hx]
  | x :: y :: t, _, hnd, hle, hx, hch => by
      simp only [List.head_cons] at hx; subst hx
      have hxy := (List.isChain_cons_cons.mp hch).1; have hy_ge : x ≤ y := hle y (by simp)
      have hxy_ne : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ by simp)
      have hsub := isChain_pm_one_nodup_range' (x + 1) (y :: t) (List.cons_ne_nil y t)
        (List.nodup_cons.mp hnd).2 (fun z hz ↦ by
          have := hle z (List.mem_cons_of_mem x hz)
          have hzx : z ≠ x := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ hz); omega)
        (by simpa using (by omega : y = x + 1)) (List.isChain_cons_cons.mp hch).2
      simpa [List.range'] using congrArg (x :: ·) hsub

/-- A duplicate-free `±1`-chain of natural numbers starting at `0` equals `List.range l.length`. -/
theorem isChain_pm_one_nodup_head_zero {l : List ℕ} (hne : l ≠ []) (hnd : l.Nodup)
    (hhead : l.head hne = 0) (hch : l.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x)) :
    l = List.range l.length := by
  simpa [List.range_eq_range'] using
    isChain_pm_one_nodup_range' 0 l hne hnd (fun _ _ ↦ Nat.zero_le _) hhead hch

/-- A duplicate-free `±1`-chain of natural numbers below `k` starting at `k - 1` descends
stepwise from `k - 1`. -/
theorem isChain_pm_one_nodup_head_top {k : ℕ} {l : List ℕ} (hne : l ≠ []) (hnd : l.Nodup)
    (hlt : ∀ x ∈ l, x < k) (hhead : l.head hne = k - 1)
    (hch : l.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x)) :
    l = (List.range l.length).map (fun t ↦ k - 1 - t) := by
  let l' := l.map (fun x ↦ k - 1 - x)
  have hl'_ch : l'.IsChain (fun x y ↦ x + 1 = y ∨ y + 1 = x) :=
    List.isChain_iff_getElem.mpr fun i hi ↦ by
      simp only [l', List.length_map] at hi; have := List.isChain_iff_getElem.mp hch i hi
      have := hlt _ (List.getElem_mem hi); have := hlt _ (List.getElem_mem (Nat.lt_of_succ_lt hi))
      simp only [l', List.getElem_map]; omega
  have hr := isChain_pm_one_nodup_head_zero (l := l') (by dsimp [l']; simp [hne])
    (List.Nodup.map_on (fun a ha b hb _ ↦ by
      have := hlt a ha; have := hlt b hb; omega) hnd) (by rw [List.head_map]; simp [hhead]) hl'_ch
  have hback : l'.map (fun t ↦ k - 1 - t) = l := by
    simp only [l', List.map_map, Function.comp_def]
    exact (List.map_congr_left fun x hx ↦ by have := hlt x hx; dsimp; omega).trans (List.map_id l)
  conv_lhs => rw [← hback, hr]; simp [l']

/-- Membership characterization of `mapInlSub p l`. -/
theorem mem_mapInlSub_iff {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {l : List V}
    {x : ContractedVert G p} :
    x ∈ mapInlSub p l ↔ ∃ v ∈ l, ∃ hv : v ∉ p.verts, x = .inl ⟨v, hv⟩ := by
  classical simp only [mapInlSub, List.mem_filterMap]
  exact ⟨fun ⟨v, hvl, ho⟩ ↦ by split_ifs at ho with hv; exact ⟨v, hvl, hv, by simp_all⟩,
    fun ⟨v, hvl, hv, he⟩ ↦ ⟨v, hvl, by simp [hv, he]⟩⟩

/-- `mapInlSub p` preserves duplicate-freeness. -/
theorem mapInlSub_nodup {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {l : List V}
    (hnd : l.Nodup) : (mapInlSub p l).Nodup := by
  classical refine List.Nodup.filterMap (fun v w y hv hw ↦ ?_) hnd
  simp only [Option.mem_def] at hv hw; split_ifs at hv hw; cases hv; cases hw; rfl

/-- `mapInlSub p` commutes with `List.reverse`. -/
theorem mapInlSub_reverse {V : Type*} {G : SimpleGraph V} {p : GraphPath G} (l : List V) :
    mapInlSub p l.reverse = (mapInlSub p l).reverse := by
  classical simp [mapInlSub, List.filterMap_reverse]

/-- `mapInlSub p` distributes over list concatenation. -/
theorem mapInlSub_append {V : Type*} {G : SimpleGraph V} {p : GraphPath G} (a b : List V) :
    mapInlSub p (a ++ b) = mapInlSub p a ++ mapInlSub p b := by
  classical simp [mapInlSub, List.filterMap_append]

/-- `mapInlSub p` drops a head element belonging to `p.verts`. -/
theorem mapInlSub_cons_mem {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {a : V}
    (ha : a ∈ p.verts) (t : List V) : mapInlSub p (a :: t) = mapInlSub p t := by
  classical simp [mapInlSub, ha]

/-- `mapInlSub p` returns `[]` on `[]`. -/
@[simp]
theorem mapInlSub_nil {V : Type*} {G : SimpleGraph V} (p : GraphPath G) :
    mapInlSub p [] = [] := by
  classical simp [mapInlSub]

/-- Length and indexed value characterization of `mapInlSub p l` when `l` is disjoint from
`p.verts`. -/
theorem mapInlSub_of_disj {V : Type*} {G : SimpleGraph V} {p : GraphPath G} :
    ∀ {l : List V}, (∀ v ∈ l, v ∉ p.verts) → (mapInlSub p l).length = l.length ∧
      ∀ (i : ℕ) (hi : i < l.length) (hi' : i < (mapInlSub p l).length),
        ∃ hv : l[i]'hi ∉ p.verts, (mapInlSub p l)[i]'hi' = .inl ⟨l[i]'hi, hv⟩
  | [], _ => by classical exact ⟨by simp [mapInlSub], fun _ hi _ ↦ absurd hi (by simp)⟩
  | a :: t, hout => by
      classical have ha : a ∉ p.verts := hout a (by simp)
      have hc : mapInlSub p (a :: t) = .inl ⟨a, ha⟩ :: mapInlSub p t := by simp [mapInlSub, ha]
      obtain ⟨hl, hg⟩ := mapInlSub_of_disj (p := p) fun v hv ↦ hout v (List.mem_cons_of_mem a hv)
      refine ⟨by simp [hc, hl], fun i hi hi' ↦ ?_⟩; cases i with
      | zero => exact ⟨ha, by simp [hc]⟩
      | succ m => obtain ⟨hm, he⟩ := hg m (Nat.lt_of_succ_lt_succ hi)
                    (by simp [hc] at hi'; omega); exact ⟨hm, by simpa [hc] using he⟩

/-- Head and last vertex of `mapInlSub p l` when `l` is nonempty and disjoint from `p.verts`. -/
theorem mapInlSub_head_getLast {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    {l : List V} (hl : l ≠ []) (hout : ∀ v ∈ l, v ∉ p.verts) :
    ∃ (hm : mapInlSub p l ≠ []) (h0 : l.head hl ∉ p.verts) (hl' : l.getLast hl ∉ p.verts),
      (mapInlSub p l).head hm = .inl ⟨l.head hl, h0⟩ ∧
      (mapInlSub p l).getLast hm = .inl ⟨l.getLast hl, hl'⟩ := by
  obtain ⟨hlen, hget⟩ := mapInlSub_of_disj (p := p) hout; have hpos := List.length_pos_of_ne_nil hl
  have hm : mapInlSub p l ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨h0, hh⟩ := hget 0 hpos (by omega); obtain ⟨hl', hgl⟩ := hget (l.length - 1) (by omega)
    (by omega)
  refine ⟨hm, by simpa [List.head_eq_getElem_zero] using h0,
    by simpa [List.getLast_eq_getElem] using hl',
    by simp only [List.head_eq_getElem_zero] at hh ⊢; convert hh,
    by simp only [List.getLast_eq_getElem]; convert hgl using 2; omega⟩

/-- `mapInlSub p l` is a chain in `contractedGraph G p` when `l` is a `G`-chain disjoint from
`p.verts`. -/
theorem mapInlSub_isChain {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {l : List V}
    (hch : l.IsChain G.Adj) (hout : ∀ v ∈ l, v ∉ p.verts) :
    (mapInlSub p l).IsChain (contractedGraph G p).Adj := by
  obtain ⟨hl, hg⟩ := mapInlSub_of_disj (p := p) hout; rw [List.isChain_iff_getElem]; intro i hi
  obtain ⟨_, h0⟩ := hg i (by omega) (by omega); obtain ⟨_, h1⟩ := hg (i + 1) (by omega) hi
  rw [h0, h1]; exact List.isChain_iff_getElem.mp hch i (by omega)

/-- Membership characterization of `inrSeg p a b` when `a ≤ b` and `b + 1 < p.verts.length`. -/
theorem mem_inrSeg_iff {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 < p.verts.length) {x : ContractedVert G p} :
    x ∈ inrSeg p a b ↔ ∃ i : Fin (p.verts.length - 1), x = .inr i ∧ a ≤ i.1 ∧ i.1 ≤ b := by
  simp only [inrSeg, List.mem_map]; refine ⟨fun ⟨i, hi, he⟩ ↦ ?_, fun ⟨i, he, hai, hib⟩ ↦ ?_⟩
  · obtain ⟨m, hm, hme⟩ := List.mem_iff_getElem.mp hi
    rw [List.getElem_take, List.getElem_drop, List.getElem_finRange] at hme; simp at hm
    exact ⟨i, he.symm, by rw [← hme]; simp, by rw [← hme]; simp; omega⟩
  · refine ⟨i, List.mem_iff_getElem.mpr ⟨i.1 - a, by simp; omega, ?_⟩, he.symm⟩
    simp only [List.getElem_take, List.getElem_drop, List.getElem_finRange]; ext; simp; omega

/-- Every segment `inrSeg p a b` is duplicate-free. -/
theorem inrSeg_nodup {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (a b : ℕ) :
    (inrSeg p a b).Nodup := List.Nodup.map Sum.inr_injective <|
  (List.nodup_finRange _).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))

/-- Every segment `inrSeg p a b` is a chain in `contractedGraph G p`. -/
theorem inrSeg_isChain {V : Type*} {G : SimpleGraph V} (p : GraphPath G) (a b : ℕ) :
    (inrSeg p a b).IsChain (contractedGraph G p).Adj := by
  rw [List.isChain_iff_getElem]; intro m hm
  simp only [inrSeg, List.length_map, List.length_take, List.length_drop,
    List.length_finRange] at hm
  simp only [inrSeg, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_finRange,
    contractedGraph_adj_inr_inr]; left; left; dsimp; omega

/-- Length of `inrSeg p a b` when `b + 1 < p.verts.length`. -/
theorem inrSeg_length {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {a b : ℕ}
    (hb : b + 1 < p.verts.length) : (inrSeg p a b).length = b + 1 - a := by simp [inrSeg]; omega

/-- First element of `inrSeg p a b` when `a ≤ b` and `b + 1 < p.verts.length`. -/
theorem inrSeg_head {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 < p.verts.length)
    (hne : inrSeg p a b ≠ [] := List.ne_nil_of_length_pos (by rw [inrSeg_length hb]; omega)) :
    (inrSeg p a b).head hne = .inr ⟨a, by omega⟩ := by rw [List.head_eq_getElem_zero]; simp [inrSeg]

/-- Last element of `inrSeg p a b` when `a ≤ b` and `b + 1 < p.verts.length`. -/
theorem inrSeg_getLast {V : Type*} {G : SimpleGraph V} {p : GraphPath G} {a b : ℕ}
    (hab : a ≤ b) (hb : b + 1 < p.verts.length)
    (hne : inrSeg p a b ≠ [] := List.ne_nil_of_length_pos (by rw [inrSeg_length hb]; omega)) :
    (inrSeg p a b).getLast hne = .inr ⟨b, by omega⟩ := by
  rw [List.getLast_eq_getElem]; conv_lhs => arg 2; rw [inrSeg_length hb]
  simp only [inrSeg, List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_finRange]
  congr 1; ext; dsimp; omega

/-- Concatenating two `R`-chains whose junction `(l₁.getLast, l₂.head)` satisfies `R` yields an
`R`-chain. -/
theorem isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ (hne₁ : l₁ ≠ []) (hne₂ : l₂ ≠ []), R (l₁.getLast hne₁) (l₂.head hne₂)) :
    (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_append]; refine ⟨h₁, h₂, fun a ha b hb ↦ ?_⟩
  have h1 : l₁ ≠ [] := fun h ↦ by simp [h] at ha
  have h2 : l₂ ≠ [] := fun h ↦ by simp [h] at hb
  rw [List.getLast?_eq_some_getLast h1, Option.mem_some_iff] at ha
  rw [List.head?_eq_some_head h2, Option.mem_some_iff] at hb; exact ha ▸ hb ▸ hlink h1 h2

/-- Membership characterization of `bridgePath p c mid rev`. -/
theorem mem_bridgePath_iff {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    (hk3 : 3 ≤ p.verts.length) {c : ℕ} (hc : c + 1 < p.verts.length)
    (mid : List (ContractedVert G p)) (rev : Bool) {x : ContractedVert G p} :
    x ∈ bridgePath p c mid rev ↔ x ∈ mid ∨ ∃ i : Fin (p.verts.length - 1), x = .inr i := by
  have hm : x ∈ inrSegRev p 0 (c - 1) ++ mid ++ inrSegRev p (max c 1) (p.verts.length - 2) ↔
      x ∈ mid ∨ ∃ i : Fin (p.verts.length - 1), x = .inr i := by
    simp only [List.mem_append, inrSegRev, List.mem_reverse,
      mem_inrSeg_iff (p := p) (a := 0) (b := c - 1) (Nat.zero_le _) (by omega),
      mem_inrSeg_iff (p := p) (a := max c 1) (b := p.verts.length - 2)
        (Nat.max_le.mpr ⟨by omega, by omega⟩) (by omega)]
    refine ⟨by rintro ((⟨i, rfl, _⟩ | hx) | ⟨i, rfl, _⟩) <;>
        [right; left; right] <;> first | exact hx | exact ⟨i, rfl⟩, ?_⟩
    rintro (hx | ⟨i, rfl⟩)
    · exact Or.inl (Or.inr hx)
    · by_cases hic : i.1 ≤ c - 1
      · exact Or.inl (Or.inl ⟨i, rfl, Nat.zero_le _, hic⟩)
      · exact Or.inr ⟨i, rfl, by omega, by omega⟩
  cases rev <;> [exact hm; exact List.mem_reverse.trans hm]

/-- `bridgePath p c mid rev` is duplicate-free whenever `mid` is duplicate-free and consists
purely of `.inl` vertices. -/
theorem bridgePath_nodup {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    (hk3 : 3 ≤ p.verts.length) {c : ℕ} (hc : c + 1 < p.verts.length)
    {mid : List (ContractedVert G p)} (hmid_nd : mid.Nodup)
    (hmid_inl : ∀ x ∈ mid, ∃ w, x = .inl w) (rev : Bool) :
    (bridgePath p c mid rev).Nodup := by
  let left := inrSegRev p 0 (c - 1); let right := inrSegRev p (max c 1) (p.verts.length - 2)
  have hL {a} (ha : a ∈ left) : ∃ i : Fin _, a = .inr i ∧ i.1 ≤ c - 1 := by
    obtain ⟨i, hi, _, hic⟩ := (mem_inrSeg_iff (p := p) (Nat.zero_le _) (by omega)).mp
      (List.mem_reverse.mp ha); exact ⟨i, hi, hic⟩
  have hR {b} (hb : b ∈ right) : ∃ j : Fin _, b = .inr j ∧ max c 1 ≤ j.1 := by
    obtain ⟨j, hj, hjm, _⟩ := (mem_inrSeg_iff (p := p) (Nat.max_le.mpr ⟨by omega, by omega⟩)
      (by omega)).mp (List.mem_reverse.mp hb); exact ⟨j, hj, hjm⟩
  have hnd := (List.nodup_append.mpr ⟨List.nodup_reverse.mpr (inrSeg_nodup _ _ _), hmid_nd,
    fun a ha b hb heq ↦ by obtain ⟨_, hi, _⟩ := hL ha; obtain ⟨_, hw⟩ := hmid_inl b hb
                           exact absurd (hi.symm.trans (heq.trans hw)) (by simp)⟩).append
    (List.nodup_reverse.mpr (inrSeg_nodup _ _ _)) fun b hbLM hbR ↦ by
      obtain ⟨j, hj, hjm⟩ := hR hbR; rcases List.mem_append.mp hbLM with hbL | hbM
      · obtain ⟨i, hi, hic⟩ := hL hbL; have := Sum.inr.inj (hi.symm.trans hj); omega
      · obtain ⟨_, hw⟩ := hmid_inl b hbM; exact absurd (hj.symm.trans hw) (by simp)
  cases rev <;> [exact hnd; exact List.nodup_reverse.mpr hnd]

/-- `bridgePath p c mid rev` is a chain in `contractedGraph G p` under appropriate endpoint
adjacencies on `mid`. -/
theorem bridgePath_isChain {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    (hk3 : 3 ≤ p.verts.length) {c : ℕ} (hc : c + 1 < p.verts.length)
    {mid : List (ContractedVert G p)} (hmid_ch : mid.IsChain (contractedGraph G p).Adj)
    (hempty : mid = [] →
      G.Adj (p.verts[0]'(by omega)) (p.verts[p.verts.length - 1]'(by omega)))
    (hnonempty : ∀ hne : mid ≠ [],
      (contractedGraph G p).Adj (.inr ⟨0, by omega⟩) (mid.head hne) ∧
      (contractedGraph G p).Adj (mid.getLast hne) (.inr ⟨p.verts.length - 2, by omega⟩))
    (rev : Bool) : (bridgePath p c mid rev).IsChain (contractedGraph G p).Adj := by
  let left := inrSegRev p 0 (c - 1); let right := inrSegRev p (max c 1) (p.verts.length - 2)
  have hrev_ch {a b : ℕ} : (inrSegRev p a b).IsChain (contractedGraph G p).Adj :=
    List.isChain_reverse.mpr ((inrSeg_isChain p a b).imp fun _ _ h ↦ h.symm)
  have hl : left.getLast (List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos
      (by rw [inrSeg_length (p := p) (by omega)]; omega))) = .inr ⟨0, by omega⟩ := by
    simpa [left, inrSegRev, List.getLast_reverse] using
      inrSeg_head (p := p) (a := 0) (b := c - 1) (Nat.zero_le _) (by omega)
  have hr : right.head (List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos
      (by rw [inrSeg_length (p := p) (by omega)]; omega))) =
      .inr ⟨p.verts.length - 2, by omega⟩ := by
    simpa [right, inrSegRev, List.head_reverse] using inrSeg_getLast (p := p)
      (a := max c 1) (b := p.verts.length - 2) (Nat.max_le.mpr ⟨by omega, by omega⟩) (by omega)
  have hres : (left ++ mid ++ right).IsChain (contractedGraph G p).Adj := by
    by_cases h0 : mid = []
    · subst h0; simp only [List.append_nil]
      refine isChain_append_of_adj hrev_ch hrev_ch fun _ _ ↦ ?_
      rw [hl, hr]; exact contractedGraph_adj_ends hk3 (hempty rfl)
    · refine isChain_append_of_adj (isChain_append_of_adj hrev_ch hmid_ch
        fun _ h2 ↦ by rw [hl]; exact (hnonempty h2).1) hrev_ch fun _ _ ↦ ?_
      rw [List.getLast_append_right h0, hr]; exact (hnonempty h0).2
  cases rev <;> [exact hres; exact List.isChain_reverse.mpr (hres.imp fun _ _ h ↦ h.symm)]

/-- Endpoints of `bridgePath p c mid false`: its head covers `p.verts[c]` and its last vertex
covers `p.verts[c + 1]`. -/
theorem bridgePath_ends_covers {V : Type*} {G : SimpleGraph V} {p : GraphPath G}
    (hk3 : 3 ≤ p.verts.length) {c : ℕ} (hc : c + 1 < p.verts.length)
    (mid : List (ContractedVert G p)) :
    ∃ hne : bridgePath p c mid false ≠ [],
      coversVert p ((bridgePath p c mid false).head hne) (p.verts[c]'(by omega)) ∧
      coversVert p ((bridgePath p c mid false).getLast hne) (p.verts[c + 1]'hc) ∧
      (bridgePath p c mid false).head hne = .inr ⟨c - 1, by omega⟩ ∧
      (bridgePath p c mid false).getLast hne = .inr ⟨max c 1, by omega⟩ := by
  let left := inrSegRev p 0 (c - 1); let right := inrSegRev p (max c 1) (p.verts.length - 2)
  have hL : left ≠ [] := List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos
    (by rw [inrSeg_length (p := p) (by omega)]; omega))
  have hR : right ≠ [] := List.reverse_ne_nil_iff.mpr (List.ne_nil_of_length_pos
    (by rw [inrSeg_length (p := p) (by omega)]; omega))
  have hne : bridgePath p c mid false ≠ [] := by
    simpa [bridgePath, left, right] using List.append_ne_nil_of_right_ne_nil (left ++ mid) hR
  have hhd_eq : (bridgePath p c mid false).head hne = .inr ⟨c - 1, by omega⟩ := by
    have h1 : (left ++ mid ++ right).head (by simpa [bridgePath, left, right] using hne) =
        left.head hL := by
      have hpos : 0 < left.length := List.length_pos_of_ne_nil hL
      rw [List.head_eq_getElem_zero, List.getElem_append_left (by simp [hpos]),
        List.getElem_append_left hpos, ← List.head_eq_getElem_zero]
    have h2 : left.head hL = .inr ⟨c - 1, by omega⟩ := by
      simpa [left, inrSegRev, List.head_reverse] using
        inrSeg_getLast (p := p) (a := 0) (b := c - 1) (Nat.zero_le _) (by omega)
    dsimp [bridgePath]; rw [h1, h2]
  have hgl_eq : (bridgePath p c mid false).getLast hne = .inr ⟨max c 1, by omega⟩ := by
    have h1 : (left ++ mid ++ right).getLast (by simpa [bridgePath, left, right] using hne) =
        right.getLast hR := List.getLast_append_right hR
    have h2 : right.getLast hR = .inr ⟨max c 1, by omega⟩ := by
      simpa [right, inrSegRev, List.getLast_reverse] using inrSeg_head (p := p)
        (a := max c 1) (b := p.verts.length - 2) (Nat.max_le.mpr ⟨by omega, by omega⟩) (by omega)
    dsimp [bridgePath]; rw [h1, h2]
  refine ⟨hne, ?_, ?_, hhd_eq, hgl_eq⟩ <;> [rw [hhd_eq]; rw [hgl_eq]] <;>
    exact ⟨by omega, by rcases Nat.eq_zero_or_pos c with rfl | _ <;>
      [left; right] <;> [rfl; (congr 1; dsimp; omega)]⟩

/-- Invariant satisfied by `contractedVertsList p q` when `2 ≤ p.verts.length`: `l` is a valid path
in `contractedGraph G p` satisfying the `.inl`/`.inr` membership equivalences, endpoint coverage,
and internal-vertex correspondence. -/
def ValidContractedList {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (l : List (ContractedVert G p)) : Prop :=
  l.Nodup ∧ l.IsChain (contractedGraph G p).Adj ∧
  (∀ u : {v : V // v ∉ p.verts}, (.inl u ∈ l ↔ u.1 ∈ q.verts)) ∧
  (∀ i : Fin (p.verts.length - 1), (.inr i ∈ l ↔
    p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∨
    p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts)) ∧
  (∀ hq : q.verts ≠ [], ∃ hl : l ≠ [],
    (coversVert p (l.head hl) (q.verts.head hq) ∨
      coversVert p (l.getLast hl) (q.verts.head hq)) ∧
    (coversVert p (l.head hl) (q.verts.getLast hq) ∨
      coversVert p (l.getLast hl) (q.verts.getLast hq))) ∧
  (∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < l.length),
    match l[t]'(Nat.lt_of_succ_lt htl) with
    | .inl w => ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
        q.verts[s]'(Nat.lt_of_succ_lt hsl) = w.1
    | .inr i =>
        p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∧
        p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts ∧
        (i.1 = 0 → ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
          q.verts[s]'(Nat.lt_of_succ_lt hsl) =
            p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt))) ∧
        (i.1 + 2 = p.verts.length → ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
          q.verts[s]'(Nat.lt_of_succ_lt hsl) = p.verts[p.verts.length - 1]'(Nat.sub_lt
            (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one)))

/-- An internal vertex of `q.reverse` is an internal vertex of `q`. -/
theorem rev_internal_mem {V : Type*} {G : SimpleGraph V} {q : GraphPath G} {v : V}
    (h : ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.reverse.verts.length),
      q.reverse.verts[s]'(Nat.lt_of_succ_lt hsl) = v) :
    ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
      q.verts[s]'(Nat.lt_of_succ_lt hsl) = v := by
  obtain ⟨s, hs0, hsl, hsq⟩ := h; simp only [GraphPath.verts_reverse, List.length_reverse] at hsl
  exact ⟨q.verts.length - 1 - s, by omega, by omega, (show q.verts[q.verts.length - 1 - s]'(by
    omega) = q.reverse.verts[s]'(by simp; omega) by
      simp only [GraphPath.verts_reverse, List.getElem_reverse]).trans hsq⟩

/-- `ValidContractedList` is preserved when reversing both `q` and `l`. -/
theorem ValidContractedList.reverse {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    {l : List (ContractedVert G p)} (h : ValidContractedList p q.reverse l) :
    ValidContractedList p q l.reverse := by
  rcases h with ⟨hnd, hch, hinl, hinr, hend, hint⟩
  refine ⟨List.nodup_reverse.mpr hnd, List.isChain_reverse.mpr (hch.imp fun _ _ h ↦ h.symm),
    fun u ↦ by simpa using hinl u, fun i ↦ by simpa using hinr i, fun hq ↦ ?_, fun t ht0 htl ↦ ?_⟩
  · obtain ⟨hl, h1, h2⟩ := hend (by simp [hq])
    exact ⟨List.reverse_ne_nil_iff.mpr hl,
      by simpa [List.head_reverse, List.getLast_reverse] using h2.symm,
      by simpa [List.head_reverse, List.getLast_reverse] using h1.symm⟩
  · simp only [List.length_reverse] at htl
    have hget := hint (l.length - 1 - t) (by omega) (by omega); rw [List.getElem_reverse]
    cases hcase : l[l.length - 1 - t]'(by omega) with
    | inl w => rw [hcase] at hget; exact rev_internal_mem hget
    | inr i => rw [hcase] at hget; rcases hget with ⟨h0, h1, h0i, hki⟩
               exact ⟨by simpa using h0, by simpa using h1,
                 fun hi0 ↦ rev_internal_mem (h0i hi0), fun hik ↦ rev_internal_mem (hki hik)⟩

/-- Helper verifying the internal-vertex condition of `ValidContractedList` in Case B when all
vertices of `p` belong to `q`. -/
theorem valid_internal_caseB {V : Type*} {G : SimpleGraph V} {p q : GraphPath G}
    {l : List (ContractedVert G p)} (hnd : l.Nodup) (hq_ne : q.verts ≠ []) (hl : l ≠ [])
    (hq_sub : ∀ v ∈ p.verts, v ∈ q.verts)
    (hinl_mem : ∀ w : {v : V // v ∉ p.verts}, .inl w ∈ l → w.1 ∈ q.verts)
    (hinl_end : ∀ w : {v : V // v ∉ p.verts}, .inl w ∈ l →
      (w.1 = q.verts.head hq_ne → .inl w = l.head hl ∨ .inl w = l.getLast hl) ∧
      (w.1 = q.verts.getLast hq_ne → .inl w = l.head hl ∨ .inl w = l.getLast hl))
    (h0_end : ∀ hk2 : 2 ≤ p.verts.length,
      (q.verts.head hq_ne = p.verts[0]'(by omega) →
        l.head hl = .inr ⟨0, by omega⟩ ∨ l.getLast hl = .inr ⟨0, by omega⟩) ∧
      (q.verts.getLast hq_ne = p.verts[0]'(by omega) →
        l.head hl = .inr ⟨0, by omega⟩ ∨ l.getLast hl = .inr ⟨0, by omega⟩))
    (hk_end : ∀ hk2 : 2 ≤ p.verts.length,
      (q.verts.head hq_ne = p.verts[p.verts.length - 1]'(by omega) →
        l.head hl = .inr ⟨p.verts.length - 2, by omega⟩ ∨
        l.getLast hl = .inr ⟨p.verts.length - 2, by omega⟩) ∧
      (q.verts.getLast hq_ne = p.verts[p.verts.length - 1]'(by omega) →
        l.head hl = .inr ⟨p.verts.length - 2, by omega⟩ ∨
        l.getLast hl = .inr ⟨p.verts.length - 2, by omega⟩))
    (t : ℕ) (ht0 : 0 < t) (htl : t + 1 < l.length) :
    match l[t]'(Nat.lt_of_succ_lt htl) with
    | .inl w => ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
        q.verts[s]'(Nat.lt_of_succ_lt hsl) = w.1
    | .inr i =>
        p.verts[i.1]'(Nat.lt_of_succ_lt (Nat.add_lt_of_lt_sub i.isLt)) ∈ q.verts ∧
        p.verts[i.1 + 1]'(Nat.add_lt_of_lt_sub i.isLt) ∈ q.verts ∧
        (i.1 = 0 → ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
          q.verts[s]'(Nat.lt_of_succ_lt hsl) =
            p.verts[0]'(Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt))) ∧
        (i.1 + 2 = p.verts.length → ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
          q.verts[s]'(Nat.lt_of_succ_lt hsl) = p.verts[p.verts.length - 1]'(Nat.sub_lt
            (Nat.zero_lt_of_lt (Nat.lt_pred_iff.mp i.isLt)) Nat.zero_lt_one)) := by
  have hnh : l[t]'(Nat.lt_of_succ_lt htl) ≠ l.head hl := by
    rw [List.head_eq_getElem_zero]; exact fun h ↦ absurd ((hnd.getElem_inj_iff).mp h) (by omega)
  have hng : l[t]'(Nat.lt_of_succ_lt htl) ≠ l.getLast hl := by
    rw [List.getLast_eq_getElem]; exact fun h ↦ absurd ((hnd.getElem_inj_iff).mp h) (by omega)
  cases hx : l[t]'(Nat.lt_of_succ_lt htl) with
  | inl w =>
      have hw : .inl w ∈ l := hx ▸ List.getElem_mem _
      exact mem_internal_of_ne hq_ne (hinl_mem w hw)
        (fun h ↦ ((hinl_end w hw).1 h).elim (fun e ↦ hnh (hx.trans e)) (fun e ↦ hng (hx.trans e)))
        (fun h ↦ ((hinl_end w hw).2 h).elim (fun e ↦ hnh (hx.trans e)) (fun e ↦ hng (hx.trans e)))
  | inr i =>
      have hi := i.isLt; have h0 := h0_end (by omega); have hk := hk_end (by omega)
      refine ⟨hq_sub _ (List.getElem_mem _), hq_sub _ (List.getElem_mem _), fun hi0 ↦ ?_,
        fun hik ↦ ?_⟩
      · have hieq : .inr i = (.inr ⟨0, by omega⟩ : ContractedVert G p) :=
          congrArg Sum.inr (Fin.ext hi0)
        exact mem_internal_of_ne hq_ne (hq_sub _ (List.getElem_mem _))
          (fun h ↦ (h0.1 h.symm).elim (fun e ↦ hnh (hx.trans (hieq.trans e.symm)))
            (fun e ↦ hng (hx.trans (hieq.trans e.symm))))
          (fun h ↦ (h0.2 h.symm).elim (fun e ↦ hnh (hx.trans (hieq.trans e.symm)))
            (fun e ↦ hng (hx.trans (hieq.trans e.symm))))
      · have hieq : .inr i = (.inr ⟨p.verts.length - 2, by omega⟩ : ContractedVert G p) :=
          congrArg Sum.inr (Fin.ext (by dsimp; omega))
        exact mem_internal_of_ne hq_ne (hq_sub _ (List.getElem_mem _))
          (fun h ↦ (hk.1 h.symm).elim (fun e ↦ hnh (hx.trans (hieq.trans e.symm)))
            (fun e ↦ hng (hx.trans (hieq.trans e.symm))))
          (fun h ↦ (hk.2 h.symm).elim (fun e ↦ hnh (hx.trans (hieq.trans e.symm)))
            (fun e ↦ hng (hx.trans (hieq.trans e.symm))))

private lemma caseA_dichotomy {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) {b₀ b : β} (hk2 : 2 ≤ (P b₀).verts.length)
    (hnot : ¬ ∀ v ∈ (P b₀).verts, v ∈ (P b).verts) :
    (∀ {j₁ j₂ : ℕ},
      (∀ t ≤ j₁, ∃ ht : t < (P b₀).verts.length, (P b₀).verts[t]'ht ∈ (P b).verts) →
      (j₂ < (P b₀).verts.length ∧
        ∀ t, j₂ ≤ t → (ht : t < (P b₀).verts.length) → (P b₀).verts[t]'ht ∈ (P b).verts) →
      j₁ + 1 < j₂) ∧
    (∀ {j : ℕ} (hj : j < (P b₀).verts.length), (P b₀).verts[j]'hj ∈ (P b).verts →
      (j < (P b₀).verts.length - 1 ∧
        ∀ t ≤ j, ∃ ht : t < (P b₀).verts.length, (P b₀).verts[t]'ht ∈ (P b).verts) ∨
      (0 < j ∧ ∀ t, j ≤ t → (ht : t < (P b₀).verts.length) →
        (P b₀).verts[t]'ht ∈ (P b).verts)) := by
  refine ⟨fun {j₁ j₂} hp hs ↦ by_contra fun hle ↦ hnot fun v hv ↦ ?_, fun {j} hj hmem ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hv
    rcases le_or_gt t j₁ with ht1 | ht2 <;> [exact (hp t ht1).2; exact hs.2 t (by omega) ht]
  · obtain ⟨m, hm, hmm⟩ : ∃ m, ∃ hm : m < (P b₀).verts.length,
        (P b₀).verts[m]'hm ∉ (P b).verts := by
      by_contra hall; push Not at hall
      exact hnot fun v hv ↦ by obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hv; exact hall m hm
    have hpb (hp : ∀ t ≤ j, ∃ ht : t < (P b₀).verts.length, (P b₀).verts[t]'ht ∈ (P b).verts) :
        j < (P b₀).verts.length - 1 := by_contra fun hge ↦ hmm (hp m (by omega)).2
    have hsb (hs : ∀ t, j ≤ t → (ht : t < (P b₀).verts.length) →
        (P b₀).verts[t]'ht ∈ (P b).verts) : 0 < j := by_contra fun hle ↦ hmm (hs m (by omega) hm)
    by_cases hj0 : j = 0
    · subst hj0; refine Or.inl ⟨hpb fun t ht ↦ ⟨by omega, ?_⟩, fun t ht ↦ ⟨by omega, ?_⟩⟩ <;>
        simpa [(by omega : t = 0)] using hmem
    · by_cases hjl : j = (P b₀).verts.length - 1
      · subst hjl; refine Or.inr ⟨hsb fun t ht _ ↦ ?_, fun t ht _ ↦ ?_⟩ <;>
          simpa [(by omega : t = (P b₀).verts.length - 1)] using hmem
      · rcases hP.prefix_or_suffix_mem_of_internal_mem (by omega) (by omega) hmem with hp | hs
        · exact Or.inl ⟨hpb fun t ht ↦ ⟨by omega, hp t ht⟩, fun t ht ↦ ⟨by omega, hp t ht⟩⟩
        · exact Or.inr ⟨hsb hs, hs⟩

private lemma mapCaseA_cases {V : Type*} {G : SimpleGraph V} {p q : GraphPath G} {v : V}
    {x : ContractedVert G p} (hx : mapCaseA p q v = some x) :
    (∃ hv : v ∉ p.verts, x = .inl ⟨v, hv⟩) ∨
    (∃ (j : ℕ) (hj : j < p.verts.length) (hlt : j < p.verts.length - 1), v = p.verts[j]'hj ∧
      (∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts) ∧ x = .inr ⟨j, hlt⟩) ∨
    (∃ (j : ℕ) (hj : j < p.verts.length) (hpos : 0 < j), v = p.verts[j]'hj ∧
      (∀ t, j ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts) ∧
      x = .inr ⟨j - 1, by omega⟩) := by
  classical
  by_cases hvp : v ∈ p.verts
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvp
    simp only [mapCaseA, List.getElem_mem, not_true_eq_false, ↓reduceDIte, vertIdx_getElem] at hx
    split_ifs at hx with hp hs
    · exact Or.inr (Or.inl ⟨j, hj, hp.1, rfl, hp.2, (Option.some.inj hx).symm⟩)
    · exact Or.inr (Or.inr ⟨j, hj, hs.1, rfl, hs.2.2, (Option.some.inj hx).symm⟩)
  · simp [mapCaseA, hvp] at hx; exact Or.inl ⟨hvp, hx.symm⟩

private lemma caseA_valid_of {V : Type*} {G : SimpleGraph V} (p q : GraphPath G)
    (hk2 : 2 ≤ p.verts.length)
    (hp_deg : ∀ i, 0 < i → ∀ h : i + 1 < p.verts.length,
      (G.neighborSet (p.verts[i]'(Nat.lt_of_succ_lt h))).ncard = 2)
    (hq_deg : ∀ i, 0 < i → ∀ h : i + 1 < q.verts.length,
      (G.neighborSet (q.verts[i]'(Nat.lt_of_succ_lt h))).ncard = 2)
    (hdisj : ∀ {j₁ j₂ : ℕ},
      (∀ t ≤ j₁, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts) →
      (j₂ < p.verts.length ∧
        ∀ t, j₂ ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts) → j₁ + 1 < j₂)
    (hcov_j : ∀ {j : ℕ} (hj : j < p.verts.length), p.verts[j]'hj ∈ q.verts →
      (j < p.verts.length - 1 ∧ ∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts) ∨
      (0 < j ∧ ∀ t, j ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts)) :
    ValidContractedList p q (q.verts.filterMap (mapCaseA p q)) := by
  classical
  have minl {v : V} (hv : v ∉ p.verts) : mapCaseA p q v = some (.inl ⟨v, hv⟩) := by
    simp [mapCaseA, hv]
  have mpref {j : ℕ} (hj : j < p.verts.length) (hlt : j < p.verts.length - 1)
      (hp : ∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts) :
      mapCaseA p q (p.verts[j]'hj) = some (.inr ⟨j, hlt⟩) := by
    simp only [mapCaseA, List.getElem_mem, not_true_eq_false, ↓reduceDIte, vertIdx_getElem]
    have hp' : j < p.verts.length - 1 ∧
        ∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts := ⟨hlt, hp⟩
    split_ifs; rfl
  have msuf {j : ℕ} (hj : j < p.verts.length) (hpos : 0 < j)
      (hnp : ¬ (j < p.verts.length - 1 ∧
        ∀ t ≤ j, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts))
      (hs : ∀ t, j ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts) :
      mapCaseA p q (p.verts[j]'hj) = some (.inr ⟨j - 1, by omega⟩) := by
    simp only [mapCaseA, List.getElem_mem, not_true_eq_false, ↓reduceDIte, vertIdx_getElem]
    have hs' : 0 < j ∧ j < p.verts.length ∧
        ∀ t, j ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts := ⟨hpos, hj, hs⟩
    split_ifs; rfl
  have inl_m {v : V} {u : {w : V // w ∉ p.verts}} (hx : mapCaseA p q v = some (.inl u)) :
      u.1 = v := by
    rcases mapCaseA_cases hx with ⟨_, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ <;>
      first | exact congrArg Subtype.val (Sum.inl.inj h) | cases h
  have inr_m {v : V} {i : Fin (p.verts.length - 1)} (hx : mapCaseA p q v = some (.inr i)) :
      (∃ hi : i.1 < p.verts.length, v = p.verts[i.1]'hi ∧
        ∀ t ≤ i.1, ∃ ht : t < p.verts.length, p.verts[t]'ht ∈ q.verts) ∨
      (∃ hi : i.1 + 1 < p.verts.length, v = p.verts[i.1 + 1]'hi ∧
        ∀ t, i.1 + 1 ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts) := by
    have hi := i.isLt
    rcases mapCaseA_cases hx with ⟨_, h⟩ | ⟨j, hj, _, hv, hp, h⟩ | ⟨j, hj, _, hv, hs, h⟩
    · cases h
    · have hE := congrArg Fin.val (Sum.inr.inj h); dsimp at hE; subst hE; exact Or.inl ⟨hj, hv, hp⟩
    · have hE := congrArg Fin.val (Sum.inr.inj h); dsimp at hE
      have hj1 : j = i.1 + 1 := by omega
      subst hj1; exact Or.inr ⟨hj, hv, hs⟩
  let g : V → ContractedVert G p := fun v ↦ (mapCaseA p q v).getD (.inr ⟨0, by omega⟩)
  have hg : ∀ v ∈ q.verts, mapCaseA p q v = some (g v) := fun v hv ↦ by
    have hs : ∃ x, mapCaseA p q v = some x := by
      by_cases hvp : v ∈ p.verts
      · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hvp
        rcases hcov_j hj hv with ⟨hlt, hp⟩ | ⟨hpos, hs⟩
        · exact ⟨_, mpref hj hlt hp⟩
        · exact ⟨_, msuf hj hpos (fun ⟨_, hp⟩ ↦ by have := hdisj hp ⟨hj, hs⟩; omega) hs⟩
      · exact ⟨_, minl hvp⟩
    obtain ⟨x, hx⟩ := hs; simp [g, hx]
  have hl_eq : q.verts.filterMap (mapCaseA p q) = q.verts.map g := by
    let rec go : ∀ l : List V, (∀ v ∈ l, mapCaseA p q v = some (g v)) →
        l.filterMap (mapCaseA p q) = l.map g
      | [], _ => rfl
      | a :: t, h => by simp [h a (by simp), go t fun v hv ↦ h v (List.mem_cons_of_mem a hv)]
    exact go q.verts hg
  have hinj : ∀ v ∈ q.verts, ∀ w ∈ q.verts, ∀ x,
      mapCaseA p q v = some x → mapCaseA p q w = some x → v = w := fun v _ w _ x hxv hxw ↦ by
    cases x with
    | inl u => exact (inl_m hxv).symm.trans (inl_m hxw)
    | inr i => rcases inr_m hxv with ⟨_, rfl, hp⟩ | ⟨_, rfl, hs⟩ <;>
        rcases inr_m hxw with ⟨_, rfl, hp'⟩ | ⟨_, rfl, hs'⟩ <;>
        first | rfl | exact absurd (hdisj hp ⟨by omega, hs'⟩) (by omega) |
          exact absurd (hdisj hp' ⟨by omega, hs⟩) (by omega)
  have hstep_inl {u : V} (hu : u ∉ p.verts) {i : Fin (p.verts.length - 1)} {w : V}
      (hadj : G.Adj u w) (hw : mapCaseA p q w = some (.inr i)) :
      (contractedGraph G p).Adj (.inl ⟨u, hu⟩) (.inr i) := by
    rw [contractedGraph_adj_inl_inr]
    have hnb {j : ℕ} (hj : j < p.verts.length) (hjw : w = p.verts[j]'hj) :
        j = 0 ∨ j = p.verts.length - 1 := by_contra fun _ ↦ by
      rw [hjw] at hadj; have hm : u ∈ G.neighborSet (p.verts[j]'hj) := hadj.symm
      rw [p.neighborSet_getElem_eq_pair (by omega) (by omega) (hp_deg j (by omega) (by omega))]
        at hm
      rcases hm with rfl | rfl <;> exact hu (List.getElem_mem _)
    have hi := i.isLt; rcases inr_m hw with ⟨hj, hw', _⟩ | ⟨hj, hw', _⟩
    · rcases hnb hj hw' with h0 | hl <;>
        [exact Or.inl ⟨h0, by simpa [hw', h0] using hadj⟩; omega]
    · rcases hnb hj hw' with h0 | hl <;>
        [omega; exact Or.inr ⟨by omega, by simpa [hw', hl] using hadj⟩]
  have hstep_p {j₁ j₂ : ℕ} (hj₁ : j₁ < p.verts.length) (hj₂ : j₂ < p.verts.length)
      (h12 : G.Adj (p.verts[j₁]'hj₁) (p.verts[j₂]'hj₂))
      (hm : (0 < j₁ ∧ j₁ + 1 < p.verts.length) ∨ (0 < j₂ ∧ j₂ + 1 < p.verts.length)) :
      j₁ + 1 = j₂ ∨ j₂ + 1 = j₁ := by
    rcases hm with ⟨h0, hl⟩ | ⟨h0, hl⟩
    · have hm' : p.verts[j₂]'hj₂ ∈ G.neighborSet (p.verts[j₁]'hj₁) := h12
      rw [p.neighborSet_getElem_eq_pair h0 hl (hp_deg j₁ h0 hl)] at hm'
      rcases hm' with e | e <;> have hEq := (p.nodup.getElem_inj_iff).mp e <;> omega
    · have hm' : p.verts[j₁]'hj₁ ∈ G.neighborSet (p.verts[j₂]'hj₂) := h12.symm
      rw [p.neighborSet_getElem_eq_pair h0 hl (hp_deg j₂ h0 hl)] at hm'
      rcases hm' with e | e <;> have hEq := (p.nodup.getElem_inj_iff).mp e <;> omega
  have hadj_ps {i m : Fin (p.verts.length - 1)} {v w : V} (hvw : G.Adj v w)
      (hvi : v = p.verts[i.1]'(by omega)) (hp : ∀ t ≤ i.1, ∃ ht : t < p.verts.length,
        p.verts[t]'ht ∈ q.verts) (hwm : w = p.verts[m.1 + 1]'(by omega))
      (hs : ∀ t, m.1 + 1 ≤ t → (ht : t < p.verts.length) → p.verts[t]'ht ∈ q.verts) :
      (contractedGraph G p).Adj (.inr i) (.inr m) := by
    have hi := i.isLt; have hm := m.isLt; have hlt := hdisj hp ⟨by omega, hs⟩; rw [hvi, hwm] at hvw
    have hn1 : ¬ (0 < i.1 ∧ i.1 + 1 < p.verts.length) :=
      fun h ↦ by have := hstep_p _ _ hvw (Or.inl h); omega
    have hn2 : ¬ (0 < m.1 + 1 ∧ m.1 + 2 < p.verts.length) :=
      fun h ↦ by have := hstep_p _ _ hvw (Or.inr h); omega
    have hi0 : i.1 = 0 := by omega
    have hmk : m.1 + 1 = p.verts.length - 1 := by omega
    rw [contractedGraph_adj_inr_inr]
    exact Or.inr ⟨Fin.ne_of_val_ne (by omega), Or.inl ⟨hi0, by omega⟩,
      by simpa only [hi0, hmk] using hvw⟩
  have hadj : ∀ {v w : V}, G.Adj v w → ∀ x y, mapCaseA p q v = some x →
      mapCaseA p q w = some y → (contractedGraph G p).Adj x y := fun {v w} hvw x y hx hy ↦ by
    cases x with
    | inl u => cases y with
        | inl z => simpa [inl_m hx, inl_m hy] using hvw
        | inr i => exact hstep_inl u.2 ((inl_m hx) ▸ hvw) hy
    | inr i => cases y with
        | inl z => exact (hstep_inl z.2 ((inl_m hy) ▸ hvw.symm) hx).symm
        | inr m =>
            have hi := i.isLt; have hm := m.isLt
            rcases inr_m hx with ⟨hvi, rfl, hp₁⟩ | ⟨hvi, rfl, hs₁⟩ <;>
              rcases inr_m hy with ⟨hwm, rfl, hp₂⟩ | ⟨hwm, rfl, hs₂⟩
            · have hne_im : i.1 ≠ m.1 := fun h ↦ hvw.ne (by simp [h])
              rw [contractedGraph_adj_inr_inr]; left; exact hstep_p hvi hwm hvw
                (if h : 0 < i.1 then Or.inl ⟨h, by omega⟩ else Or.inr ⟨by omega, by omega⟩)
            · exact hadj_ps hvw rfl hp₁ rfl hs₂
            · exact (hadj_ps hvw.symm rfl hp₂ rfl hs₁).symm
            · have hne_im : i.1 ≠ m.1 := fun h ↦ hvw.ne (by simp [h])
              rw [contractedGraph_adj_inr_inr]; left
              have hs := hstep_p hvi hwm hvw (if h : i.1 + 2 < p.verts.length
                then Or.inl ⟨by omega, by omega⟩ else Or.inr ⟨by omega, by omega⟩)
              omega
  have hcov {v : V} {u' : ContractedVert G p} (h : mapCaseA p q v = some u') :
      coversVert p u' v := by
    rcases mapCaseA_cases h with ⟨_, rfl⟩ | ⟨_, _, _, rfl, _, rfl⟩ | ⟨_, _, _, rfl, _, rfl⟩ <;>
      first | rfl | exact ⟨by omega, Or.inl rfl⟩ |
        exact ⟨by omega, Or.inr (by congr 1; dsimp; omega)⟩
  refine ⟨hl_eq ▸ List.Nodup.map_on (fun v hv w hw hvw ↦
      hinj v hv w hw _ (hg v hv) (hvw ▸ hg w hw)) q.nodup, ?_, ?_, ?_, ?_, fun t ht0 htl ↦ ?_⟩
  · rw [hl_eq, List.isChain_iff_getElem]; intro i hi
    simp only [List.length_map, List.getElem_map] at hi ⊢
    exact hadj (q.adj_getElem hi) _ _ (hg _ (List.getElem_mem _)) (hg _ (List.getElem_mem _))
  · intro u; simp only [List.mem_filterMap]
    exact ⟨fun ⟨_, hv, h⟩ ↦ (inl_m h) ▸ hv, fun hu ↦ ⟨u.1, hu, minl u.2⟩⟩
  · intro i; have hi := i.isLt; simp only [List.mem_filterMap]
    refine ⟨fun ⟨_, hv, h⟩ ↦ ?_, ?_⟩
    · rcases inr_m h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> [exact Or.inl hv; exact Or.inr hv]
    · have mk_suf (hpos : 0 < i.1 + 1) (hs : ∀ t, i.1 + 1 ≤ t → (ht : t < p.verts.length) →
          p.verts[t]'ht ∈ q.verts) : ∃ v ∈ q.verts, mapCaseA p q v = some (.inr i) :=
        ⟨_, hs (i.1 + 1) (le_refl _) (by omega), msuf (by omega) hpos
          (fun ⟨_, hp⟩ ↦ by have := hdisj hp ⟨by omega, hs⟩; omega) hs⟩
      rintro (hi0 | hi1)
      · rcases hcov_j (by omega) hi0 with ⟨hlt, hp⟩ | ⟨_, hs⟩
        · exact ⟨_, hi0, mpref (by omega) hlt hp⟩
        · exact mk_suf (by omega) fun t ht _ ↦ hs t (by omega) _
      · rcases hcov_j (by omega) hi1 with ⟨_, hp⟩ | ⟨_, hs⟩
        · exact ⟨_, (hp i.1 (by omega)).2, mpref (by omega) (by omega) fun t ht ↦ hp t (by omega)⟩
        · exact mk_suf (by omega) hs
  · intro hq; have hl : q.verts.filterMap (mapCaseA p q) ≠ [] := by simp [hl_eq, hq]
    refine ⟨hl, Or.inl ?_, Or.inr ?_⟩ <;> simp only [hl_eq, List.head_map, List.getLast_map] <;>
      exact hcov (hg _ (by first | exact List.head_mem hq | exact List.getLast_mem hq))
  · have htl' : t + 1 < q.verts.length := by simpa [hl_eq] using htl
    have hq := hg (q.verts[t]'(Nat.lt_of_succ_lt htl')) (List.getElem_mem _)
    have hge : (q.verts.filterMap (mapCaseA p q))[t]'(Nat.lt_of_succ_lt htl) =
        g (q.verts[t]'(Nat.lt_of_succ_lt htl')) := by
      rw [getElem_eq_of_list_eq hl_eq _ (by simp; omega), List.getElem_map]
    rw [hge]; cases hg_eq : g (q.verts[t]'(Nat.lt_of_succ_lt htl')) with
    | inl w => rw [hg_eq] at hq; exact ⟨t, ht0, htl', (inl_m hq).symm⟩
    | inr i =>
        rw [hg_eq] at hq; have hi := i.isLt
        have hqpair := q.neighborSet_getElem_eq_pair ht0 htl' (hq_deg t ht0 htl')
        have mem_of_adj {a b : ℕ} (ha : a < p.verts.length) (hb : b < p.verts.length)
            (had : G.Adj (p.verts[a]'ha) (p.verts[b]'hb))
            (heq : q.verts[t]'(Nat.lt_of_succ_lt htl') = p.verts[a]'ha) :
            p.verts[b]'hb ∈ q.verts := by
          have hm : p.verts[b]'hb ∈ G.neighborSet (q.verts[t]'(Nat.lt_of_succ_lt htl')) := heq ▸ had
          rw [hqpair] at hm; rcases hm with e | e <;> exact e ▸ List.getElem_mem (by omega)
        rcases inr_m hq with ⟨_, h0, hp⟩ | ⟨_, h1, hs⟩
        · have hmem1 := mem_of_adj (by omega) (by omega) (p.adj_getElem (i := i.1) (by omega)) h0
          refine ⟨h0 ▸ List.getElem_mem (by omega), hmem1,
            fun _ ↦ ⟨t, ht0, htl', h0.trans (by congr 1)⟩, fun hik ↦ ?_⟩
          exfalso; have := hdisj (j₁ := i.1) (j₂ := i.1 + 1) hp ⟨by omega, fun m hm _ ↦ by
            have hm1 : m = i.1 + 1 := by omega
            subst hm1; exact hmem1⟩; omega
        · have hmem0 :=
            mem_of_adj (by omega) (by omega) (p.adj_getElem (i := i.1) (by omega)).symm h1
          refine ⟨hmem0, h1 ▸ List.getElem_mem (by omega), fun hi0 ↦ ?_,
            fun hik ↦ ⟨t, ht0, htl', h1.trans (by congr 1; omega)⟩⟩
          exfalso; have h0eq : p.verts[0]'(by omega) = p.verts[i.1]'(by omega) := by
            congr 1; exact hi0.symm
          have := hdisj (j₁ := 0) (j₂ := i.1 + 1) (fun m hm ↦ ⟨by omega, by
            have hm0 : m = 0 := by omega
            subst hm0; exact h0eq ▸ hmem0⟩) ⟨by omega, hs⟩; omega

/-- Case A validity lemma: when `2 ≤ (P b₀).verts.length` and `P b` misses a vertex of `P b₀`,
`((P b).verts.filterMap (mapCaseA (P b₀) (P b)))` satisfies `ValidContractedList`. -/
theorem caseA_valid_and_mem {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) {b₀ b : β} (hk2 : 2 ≤ (P b₀).verts.length)
    (hnot : ¬ ∀ v ∈ (P b₀).verts, v ∈ (P b).verts) :
    ValidContractedList (P b₀) (P b) ((P b).verts.filterMap (mapCaseA (P b₀) (P b))) :=
  let ⟨hd, hc⟩ := caseA_dichotomy hP hk2 hnot
  caseA_valid_of (P b₀) (P b) hk2 (fun _ h0 hl ↦ hP.neighborSet_ncard_eq_two h0 hl)
    (fun _ h0 hl ↦ hP.neighborSet_ncard_eq_two h0 hl) hd hc

/-- Validity invariant for `mapInlSub p q.verts` when `p.verts.length ≤ 1`: establishes
duplicate-freeness, chain adjacency, `.inl` membership equivalence, emptiness of `Fin (k - 1)`,
internal vertex correspondence, and endpoint convexity in `mapInlSub p (P b').verts`. -/
def ValidCase01q {V β : Type*} {G : SimpleGraph V}
    (P : β → GraphPath G) (p q : GraphPath G) : Prop :=
  let l := mapInlSub p q.verts
  l.Nodup ∧ l.IsChain (contractedGraph G p).Adj ∧
  (∀ u : {v : V // v ∉ p.verts}, (.inl u ∈ l ↔ u.1 ∈ q.verts)) ∧
  (∀ _ : Fin (p.verts.length - 1), False) ∧
  (∀ (t : ℕ) (_ : 0 < t) (htl : t + 1 < l.length),
    (∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length) (w : {v : V // v ∉ p.verts}),
      l[t]'(Nat.lt_of_succ_lt htl) = .inl w ∧ w.1 = q.verts[s]'(Nat.lt_of_succ_lt hsl)) ∧
    ∀ b' : β, l[t]'(Nat.lt_of_succ_lt htl) ∈ mapInlSub p (P b').verts →
      l.head (List.ne_nil_of_length_pos (by omega)) ∈ mapInlSub p (P b').verts ∨
      l.getLast (List.ne_nil_of_length_pos (by omega)) ∈ mapInlSub p (P b').verts)

private lemma ValidCase01q.reverse {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    {p q : GraphPath G} (h : ValidCase01q P p q.reverse) : ValidCase01q P p q := by
  rcases h with ⟨hnd, hch, hinl, hfin, hint⟩
  have hrev : mapInlSub p q.reverse.verts = (mapInlSub p q.verts).reverse := by
    simpa [GraphPath.verts_reverse] using mapInlSub_reverse q.verts
  refine ⟨List.nodup_reverse.mp (hrev ▸ hnd),
    (List.isChain_reverse.mp (hrev ▸ hch)).imp (fun _ _ h ↦ h.symm),
    fun u ↦ by
      have h' := hinl u
      rwa [hrev, List.mem_reverse, GraphPath.verts_reverse, List.mem_reverse] at h',
    hfin, fun t ht0 htl ↦ ?_⟩
  have htl' : (mapInlSub p q.verts).length - 1 - t + 1 <
      (mapInlSub p q.reverse.verts).length := by
    rw [hrev, List.length_reverse]; omega
  obtain ⟨⟨s, hs0, hsl, w, htw, hsw⟩, hpc⟩ :=
    hint ((mapInlSub p q.verts).length - 1 - t) (by omega) htl'
  have hlt_l : t < (mapInlSub p q.verts).length := by omega
  have hget : (mapInlSub p q.verts)[t]'hlt_l =
      (mapInlSub p q.reverse.verts)[(mapInlSub p q.verts).length - 1 - t]'(by
        rw [hrev, List.length_reverse]; omega) := by
    rw [getElem_eq_of_list_eq hrev _ (by simp; omega), List.getElem_reverse]
    congr 1; omega
  refine ⟨?_, fun b' hm ↦ ?_⟩
  · obtain ⟨s', hs0', hsl', hsw'⟩ := rev_internal_mem ⟨s, hs0, hsl, hsw.symm⟩
    exact ⟨s', hs0', hsl', w, hget.trans htw, hsw'.symm⟩
  · have hm' : (mapInlSub p q.reverse.verts)[(mapInlSub p q.verts).length - 1 - t]'(by
        rw [hrev, List.length_reverse]; omega) ∈ mapInlSub p (P b').verts := hget ▸ hm
    have hne_q : mapInlSub p q.verts ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hne_qr : mapInlSub p q.reverse.verts ≠ [] := by rw [hrev]; simpa using hne_q
    have hhd_eq : (mapInlSub p q.reverse.verts).head hne_qr =
        (mapInlSub p q.verts).getLast hne_q := Option.some.inj <| by
      rw [← List.head?_eq_some_head hne_qr, hrev, List.head?_reverse,
        List.getLast?_eq_some_getLast hne_q]
    have hgl_eq : (mapInlSub p q.reverse.verts).getLast hne_qr =
        (mapInlSub p q.verts).head hne_q := Option.some.inj <| by
      rw [← List.getLast?_eq_some_getLast hne_qr, hrev, List.getLast?_reverse,
        List.head?_eq_some_head hne_q]
    rcases hpc b' hm' with hh | hl
    · exact Or.inr (hhd_eq ▸ hh)
    · exact Or.inl (hgl_eq ▸ hl)

/-- Case 0/1 validity lemma: when `(P b₀).verts.length ≤ 1`, `mapInlSub (P b₀) (P b).verts`
satisfies `ValidCase01q P (P b₀) (P b)`. -/
theorem case01_valid_and_mem {V β : Type*} {G : SimpleGraph V} {P : β → GraphPath G}
    (hP : IsPathCircularCollection G P) (b₀ b : β) (hk1 : (P b₀).verts.length ≤ 1) :
    ValidCase01q P (P b₀) (P b) := by
  classical
  have hfrom (q : GraphPath G) (sub : List V)
      (heq : mapInlSub (P b₀) q.verts = mapInlSub (P b₀) sub) (hch : sub.IsChain G.Adj)
      (hout : ∀ v ∈ sub, v ∉ (P b₀).verts)
      (hint : ∀ t, 0 < t → ∀ htl : t + 1 < sub.length,
        ∃ (s : ℕ) (_ : 0 < s) (hsl : s + 1 < q.verts.length),
          sub[t]'(Nat.lt_of_succ_lt htl) = q.verts[s]'(Nat.lt_of_succ_lt hsl))
      (hpc : ∀ (b' : β) t, 0 < t → ∀ htl : t + 1 < sub.length,
        sub[t]'(Nat.lt_of_succ_lt htl) ∈ (P b').verts →
        sub.head (List.ne_nil_of_length_pos (by omega)) ∈ (P b').verts ∨
        sub.getLast (List.ne_nil_of_length_pos (by omega)) ∈ (P b').verts) :
      ValidCase01q P (P b₀) q := by
    obtain ⟨hlen, hget⟩ := mapInlSub_of_disj (p := P b₀) hout
    have hl_len : (mapInlSub (P b₀) q.verts).length = sub.length := by rw [heq, hlen]
    refine ⟨mapInlSub_nodup q.nodup, heq ▸ mapInlSub_isChain hch hout,
      fun u ↦ mem_mapInlSub_iff.trans ⟨fun ⟨_, hv, _, he⟩ ↦ (Subtype.ext_iff.mp
        (Sum.inl.inj he)).symm ▸ hv, fun hu ↦ ⟨u.1, hu, u.2, rfl⟩⟩,
      fun i ↦ absurd i.isLt (by omega), fun t ht0 htl ↦ ⟨?_, fun b' hm ↦ ?_⟩⟩
    · have ht1 : t < sub.length := by omega
      obtain ⟨hw, htw⟩ := hget t ht1 (by omega); obtain ⟨s, hs0, hsl, hst⟩ := hint t ht0 (by omega)
      exact ⟨s, hs0, hsl, ⟨sub[t]'ht1, hw⟩, (getElem_eq_of_list_eq heq _ (by omega)).trans htw, hst⟩
    · have ht1 : t < sub.length := by omega
      have hne_s : sub ≠ [] := List.ne_nil_of_length_pos (by omega)
      obtain ⟨hw, htw⟩ := hget t ht1 (by omega)
      have hgt := (getElem_eq_of_list_eq heq (Nat.lt_of_succ_lt htl) (by omega)).trans htw
      rw [hgt, mem_mapInlSub_iff] at hm; obtain ⟨w, hwb', _, hwe⟩ := hm
      have hw_eq : sub[t]'ht1 = w := congrArg Subtype.val (Sum.inl.inj hwe)
      rw [← hw_eq] at hwb'
      obtain ⟨hm', _, _, hh_eq, hgl_eq⟩ := mapInlSub_head_getLast hne_s hout
      have hhd_l : (mapInlSub (P b₀) q.verts).head (List.ne_nil_of_length_pos (by omega)) =
          .inl ⟨sub.head hne_s, hout _ (List.head_mem hne_s)⟩ := by
        rw [List.head_eq_getElem_zero, getElem_eq_of_list_eq heq _ (List.length_pos_of_ne_nil hm'),
          ← List.head_eq_getElem_zero]; exact hh_eq
      have hgl_l : (mapInlSub (P b₀) q.verts).getLast (List.ne_nil_of_length_pos (by omega)) =
          .inl ⟨sub.getLast hne_s, hout _ (List.getLast_mem hne_s)⟩ := by
        have hlen_m : (mapInlSub (P b₀) q.verts).length - 1 = (mapInlSub (P b₀) sub).length - 1 :=
          by rw [heq]
        rw [List.getLast_eq_getElem, getElem_eq_of_list_eq heq _ (by omega)]
        simpa [List.getLast_eq_getElem hm', hlen_m] using hgl_eq
      rcases hpc b' t ht0 (by omega) hwb' with hh | hl
      · left; rw [hhd_l, mem_mapInlSub_iff]; exact ⟨_, hh, _, rfl⟩
      · right; rw [hgl_l, mem_mapInlSub_iff]; exact ⟨_, hl, _, rfl⟩
  by_cases hk0 : (P b₀).verts = []
  · exact hfrom (P b) (P b).verts rfl (P b).isChain (fun v _ h ↦ by simp [hk0] at h)
      (fun t ht0 htl ↦ ⟨t, ht0, htl, rfl⟩) (fun _ _ ht0 htl hm ↦ hP.head_or_getLast_mem ht0 htl hm)
  · have hk_eq : (P b₀).verts.length = 1 := by have := List.length_pos_of_ne_nil hk0; omega
    let u₀ := (P b₀).verts[0]'(by omega)
    have hu_eq : ∀ v, v ∈ (P b₀).verts ↔ v = u₀ := fun v ↦
      ⟨fun hv ↦ by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv; simp [u₀, (by omega : j = 0)],
       fun h ↦ h ▸ List.getElem_mem (by omega)⟩
    have hhead_case (q : GraphPath G) (hq : q.verts ≠ []) (hh : u₀ = q.verts.head hq)
        (hps : ∀ (b' : β) (i : ℕ), 0 < i → ∀ hi : i + 1 < q.verts.length,
          q.verts[i]'(Nat.lt_of_succ_lt hi) ∈ (P b').verts →
          (∀ j ≤ i, ∃ hj : j < q.verts.length, q.verts[j]'hj ∈ (P b').verts) ∨
          (∀ j, i ≤ j → ∀ hj : j < q.verts.length, q.verts[j]'hj ∈ (P b').verts)) :
        ValidCase01q P (P b₀) q := by
      let sub := q.verts.tail
      have hcons : q.verts = u₀ :: sub := by rw [hh]; exact (List.cons_head_tail hq).symm
      have hlen_sub : q.verts.length = sub.length + 1 := by rw [hcons]; simp
      refine hfrom q sub (by rw [hcons, mapInlSub_cons_mem ((hu_eq u₀).mpr rfl)])
        (hcons ▸ q.isChain |>.tail)
        (fun v hv hvp ↦ (List.nodup_cons.mp (hcons ▸ q.nodup)).1 (((hu_eq v).mp hvp) ▸ hv))
        (fun t ht0 htl ↦ ⟨t + 1, by omega, by omega, by
          rw [getElem_eq_of_list_eq hcons (by omega) (by simp; omega)]; rfl⟩)
        fun b' t ht0 htl hm ↦ ?_
      have hm' : q.verts[t + 1]'(by omega) ∈ (P b').verts := by
        rwa [getElem_eq_of_list_eq hcons (by omega) (by simp; omega)]
      rcases hps b' (t + 1) (by omega) (by omega) hm' with hp | hs
      · left; rw [List.head_eq_getElem_zero]; obtain ⟨_, h1'⟩ := hp 1 (by omega)
        rwa [getElem_eq_of_list_eq hcons (by omega) (by simp; omega)] at h1'
      · right; rw [List.getLast_eq_getElem]
        have hgl := hs (sub.length - 1 + 1) (by omega) (by omega)
        rw [getElem_eq_of_list_eq hcons (by omega) (by simp; omega)] at hgl
        exact hgl
    by_cases huq : u₀ ∈ (P b).verts
    · have hq : (P b).verts ≠ [] := List.ne_nil_of_mem huq
      have h_end : u₀ = (P b).verts.head hq ∨ u₀ = (P b).verts.getLast hq := by
        by_contra hne; rw [not_or] at hne
        obtain ⟨s, hs0, hsl, hsu⟩ := mem_internal_of_ne hq huq hne.1 hne.2
        rcases hP.head_or_getLast_mem (b' := b₀) hs0 hsl (hsu ▸ List.getElem_mem (by omega)) with
          hh | hl <;> [exact hne.1 ((hu_eq _).mp hh).symm; exact hne.2 ((hu_eq _).mp hl).symm]
      rcases h_end with hh | hl
      · exact hhead_case (P b) hq hh fun b' i hi0 hi hm ↦
          (hP.prefix_or_suffix_mem_of_internal_mem hi0 hi hm).imp
            (fun hp j hj ↦ ⟨by omega, hp j hj⟩) fun hs ↦ hs
      · refine ValidCase01q.reverse (hhead_case (P b).reverse (by simp [hq])
          (by simpa [List.head_reverse] using hl) fun b' i hi0 hi hm ↦ ?_)
        simp only [GraphPath.verts_reverse, List.length_reverse] at hi hm ⊢
        rw [List.getElem_reverse] at hm
        rcases hP.prefix_or_suffix_mem_of_internal_mem (b := b) (b' := b') (by omega) (by omega)
          hm with hp | hs
        · right; intro j hj1 hj2; rw [List.getElem_reverse]; exact hp _ (by omega)
        · left; intro j hj1; refine ⟨by omega, ?_⟩; rw [List.getElem_reverse]
          exact hs _ (by omega) (by omega)
    · exact hfrom (P b) (P b).verts rfl (P b).isChain (fun v hv hvp ↦ huq ((hu_eq v).mp hvp ▸ hv))
        (fun t ht0 htl ↦ ⟨t, ht0, htl, rfl⟩)
        (fun _ _ ht0 htl hm ↦ hP.head_or_getLast_mem ht0 htl hm)

end Papers.arxiv_2511_13089
