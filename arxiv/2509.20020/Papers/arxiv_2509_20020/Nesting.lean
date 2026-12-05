module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Wenig, Paul G. Rump, Mark Blacher,
   Joachim Giesen, "The Syntax and Semantics of einsum", arXiv:2509.20020,
   https://arxiv.org/abs/2509.20020. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Logic.Relation
public import Papers.arxiv_2509_20020.Algebraic
public import Papers.arxiv_2509_20020.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# General Nesting, Denesting, and Index Symbol Graphs

This module formalizes Section 6.2 (`sec:nesting:general`) of Maurice Wenig, Paul G. Rump,
Mark Blacher, and Joachim Giesen, *"The Syntax and Semantics of einsum"* (`arXiv:2509.20020`):

- **Definition (Index symbol map)** (`main.tex:635-639`): `IsIndexSymbolMap`,
  `extendSymbolMap` (`ν^*`), and `isIndexSymbolMap_image`.
- **Definition (Index symbol graph)** (`main.tex:644-657`): `IndexGraphVertex`,
  `indexSymbolGraph` (as a `SimpleGraph`), its equivalence with the generated identification
  relation `indexEquiv`, `RespectsIndexSymbolGraph`, and constructive existence
  `exists_respecting_symbolMap`.
- **Theorem (General nesting and denesting)** (`main.tex:669-677`, `thm:nesting:general`):
  `general_nesting_denesting_pair` (arbitrary inner/outer expressions via separate maps
  `νIn, νOut`), `general_nesting_denesting` (single map `ν` under inner/outer symbol
  disjointness as assumed in `main.tex:761`), and
  `general_nesting_denesting_collision_counterexample` showing why the disjointness condition
  from `main.tex:761` is necessary for a single map `ν`.
-/

public section

namespace Papers.arxiv_2509_20020

/-! ### Index Symbol Maps (`main.tex:635-639`) -/

/-- An index symbol map `ν : σ → τ` from a finite index symbol set `S` into a finite index
symbol set `S'` with `|S'| ≤ |S|` (Definition: Index symbol map, `main.tex:635-639`). -/
public def IsIndexSymbolMap {σ τ : Type*} (S : Finset σ) (S' : Finset τ) (ν : σ → τ) : Prop :=
  (∀ s ∈ S, ν s ∈ S') ∧ S'.card ≤ S.card

/-- The extension `ν*(I) = (ν(s₁), ..., ν(sₒ))` of an index symbol map `ν` to index strings
(Definition: Index symbol map, `main.tex:637-638`). -/
@[expose] public def extendSymbolMap {σ τ : Type*} (ν : σ → τ) (I : List σ) : List τ :=
  I.map ν

/-- Extending a symbol map to the empty index string yields the empty string. -/
theorem extendSymbolMap_nil {σ τ : Type*} (ν : σ → τ) : extendSymbolMap ν [] = [] := rfl

/-- Extending a symbol map to a cons string applies `ν` to the head and recurses on the tail. -/
theorem extendSymbolMap_cons {σ τ : Type*} (ν : σ → τ) (s : σ) (I : List σ) :
    extendSymbolMap ν (s :: I) = ν s :: extendSymbolMap ν I := rfl

/-- Every function `ν : σ → τ` induces an index symbol map from `S` onto its image `S.image ν`. -/
theorem isIndexSymbolMap_image {σ τ : Type*} [DecidableEq τ] (S : Finset σ) (ν : σ → τ) :
    IsIndexSymbolMap S (S.image ν) ν :=
  ⟨fun _ hs => Finset.mem_image_of_mem ν hs, Finset.card_image_le⟩

/-! ### Index Symbol Graphs (`main.tex:644-657`) -/

/-- Vertex set `{u₁, ..., u_d} ∪ {v₁, ..., v_d} ∪ {x₁, ..., x_d}` of the index symbol graph
for shared index strings of length `d` (`main.tex:650`). -/
public inductive IndexGraphVertex (d : ℕ) : Type
  | u : Fin d → IndexGraphVertex d
  | v : Fin d → IndexGraphVertex d
  | x : Fin d → IndexGraphVertex d
  deriving DecidableEq

/-- The undirected index symbol graph for inner output index string `Iu = (a₁, ..., a_d)` and
outer operand index string `Iu' = (b₁, ..., b_d)` of equal length `d`
(Definition: Index symbol graph, `main.tex:644-657`).

Edges connect `u i` to `u j` when `i ≠ j ∧ a_i = a_j`, `v i` to `v j` when `i ≠ j ∧ b_i = b_j`,
and both `u i` and `v i` to `x i` for all `i`. Trivial self-loops `i = j` are omitted per
`SimpleGraph` irreflexivity, which leaves reachability and connected components unchanged. -/
@[expose] public def indexSymbolGraph {σ : Type*} (Iu Iu' : List σ)
    (hlen : Iu.length = Iu'.length) :
    SimpleGraph (IndexGraphVertex Iu.length) where
  Adj w₁ w₂ :=
    match w₁, w₂ with
    | .u i, .u j => i ≠ j ∧ Iu[i] = Iu[j]
    | .v i, .v j => i ≠ j ∧ Iu'[i.cast hlen] = Iu'[j.cast hlen]
    | .u i, .x j => i = j
    | .x i, .u j => i = j
    | .v i, .x j => i = j
    | .x i, .v j => i = j
    | _, _ => False
  symm := ⟨fun w₁ w₂ h => by
    cases w₁ <;> cases w₂ <;> simp only at h ⊢
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h.symm
    · exact h.symm
    · exact h.symm⟩
  loopless := ⟨fun w h => by
    cases w <;> simp only at h
    · exact h.1 rfl
    · exact h.1 rfl⟩

/-- Two `u`-vertices with the same inner symbol are reachable in `indexSymbolGraph`. -/
theorem indexSymbolGraph_reachable_u_u_of_eq {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) {i j : Fin Iu.length} (h : Iu[i] = Iu[j]) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.u j) := by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (show (indexSymbolGraph Iu Iu' hlen).Adj (.u i) (.u j)
      from ⟨hij, h⟩)

/-- Two `v`-vertices with the same outer symbol are reachable in `indexSymbolGraph`. -/
theorem indexSymbolGraph_reachable_v_v_of_eq {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) {i j : Fin Iu.length}
    (h : Iu'[i.cast hlen] = Iu'[j.cast hlen]) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.v i) (.v j) := by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable (show (indexSymbolGraph Iu Iu' hlen).Adj (.v i) (.v j)
      from ⟨hij, h⟩)

/-- Corresponding `u i` and `v i` vertices are reachable via `x i`. -/
theorem indexSymbolGraph_reachable_u_v {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) (i : Fin Iu.length) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.v i) :=
  (SimpleGraph.Adj.reachable (show (indexSymbolGraph Iu Iu' hlen).Adj (.u i) (.x i) from rfl)).trans
    (SimpleGraph.Adj.reachable (show (indexSymbolGraph Iu Iu' hlen).Adj (.x i) (.v i) from rfl))

/-- Any pair of symbol colorings `(fu, fv)` agreeing on every paired position `(Iu[i], Iu'[i])`
is invariant across connected components of `indexSymbolGraph Iu Iu' hlen`. -/
theorem indexSymbolGraph_reachable_color {σ α : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) (fu fv : σ → α)
    (hpair : ∀ i : Fin Iu.length, fu Iu[i] = fv Iu'[i.cast hlen])
    {w₁ w₂ : IndexGraphVertex Iu.length}
    (hr : (indexSymbolGraph Iu Iu' hlen).Reachable w₁ w₂) :
    (let color : IndexGraphVertex Iu.length → α := fun w =>
      match w with | .u i => fu Iu[i] | .v i => fv Iu'[i.cast hlen] | .x i => fu Iu[i]
     color w₁ = color w₂) := by
  intro color
  rcases hr with ⟨p⟩
  induction p with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    have hstep : color a = color b := by
      cases a with
      | u i =>
        cases b with
        | u j => exact congrArg fu hab.2
        | v j => exact False.elim hab
        | x j => subst hab; rfl
      | v i =>
        cases b with
        | u j => exact False.elim hab
        | v j => exact congrArg fv hab.2
        | x j => subst hab; exact (hpair i).symm
      | x i =>
        cases b with
        | u j => subst hab; rfl
        | v j => subst hab; exact hpair i
        | x j => exact False.elim hab
    exact hstep.trans ih

/-- One-step symbol identification pairing `inl a_k` with `inr b_k` for each shared position `k`. -/
public def pairedIndexRel {σ : Type*} (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length) :
    (σ ⊕ σ) → (σ ⊕ σ) → Prop :=
  fun a b => ∃ k : Fin Iu.length, a = Sum.inl Iu[k] ∧ b = Sum.inr Iu'[k.cast hlen]

/-- Equivalence relation on `σ ⊕ σ` generated by identifying `inl Iu[k]` with `inr Iu'[k]` for
every shared position `k`. -/
public abbrev indexEquiv {σ : Type*} (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length) :
    (σ ⊕ σ) → (σ ⊕ σ) → Prop :=
  Relation.EqvGen (pairedIndexRel Iu Iu' hlen)

private def vertexSymbol {σ : Type*} (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length) :
    IndexGraphVertex Iu.length → σ ⊕ σ
  | .u i => Sum.inl Iu[i]
  | .v i => Sum.inr Iu'[i.cast hlen]
  | .x i => Sum.inl Iu[i]

private theorem indexEquiv_of_reachable {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) {w₁ w₂ : IndexGraphVertex Iu.length}
    (hr : (indexSymbolGraph Iu Iu' hlen).Reachable w₁ w₂) :
    indexEquiv Iu Iu' hlen (vertexSymbol Iu Iu' hlen w₁) (vertexSymbol Iu Iu' hlen w₂) := by
  rcases hr with ⟨p⟩
  induction p with
  | nil => exact Relation.EqvGen.refl _
  | @cons a b c hab _ ih =>
    have hstep : indexEquiv Iu Iu' hlen (vertexSymbol Iu Iu' hlen a)
        (vertexSymbol Iu Iu' hlen b) := by
      cases a <;> cases b <;> simp only [indexSymbolGraph, vertexSymbol] at hab ⊢
      · rw [hab.2]; exact Relation.EqvGen.refl _
      · subst hab; exact Relation.EqvGen.refl _
      · rw [hab.2]; exact Relation.EqvGen.refl _
      · subst hab; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨_, rfl, rfl⟩)
      · subst hab; exact Relation.EqvGen.refl _
      · subst hab; exact Relation.EqvGen.rel _ _ ⟨_, rfl, rfl⟩
    exact Relation.EqvGen.trans _ _ _ hstep ih

private def HasVertexFor {σ : Type*} (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length)
    (a : σ ⊕ σ) (w : IndexGraphVertex Iu.length) : Prop :=
  match a, w with
  | .inl s, .u i => Iu[i] = s
  | .inr t, .v i => Iu'[i.cast hlen] = t
  | _, _ => False

private theorem reachable_of_same_symbol {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) {a : σ ⊕ σ} {w₁ w₂ : IndexGraphVertex Iu.length}
    (h₁ : HasVertexFor Iu Iu' hlen a w₁) (h₂ : HasVertexFor Iu Iu' hlen a w₂) :
    (indexSymbolGraph Iu Iu' hlen).Reachable w₁ w₂ := by
  cases a <;> cases w₁ <;> cases w₂ <;> simp only [HasVertexFor] at h₁ h₂
  · exact indexSymbolGraph_reachable_u_u_of_eq hlen (h₁.trans h₂.symm)
  · exact indexSymbolGraph_reachable_v_v_of_eq hlen (h₁.trans h₂.symm)

private theorem eq_or_reachable_of_indexEquiv {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) {a b : σ ⊕ σ}
    (h : indexEquiv Iu Iu' hlen a b) :
    a = b ∨ ∃ w₁ w₂, HasVertexFor Iu Iu' hlen a w₁ ∧ HasVertexFor Iu Iu' hlen b w₂ ∧
      (indexSymbolGraph Iu Iu' hlen).Reachable w₁ w₂ := by
  induction h with
  | rel x y hxy =>
    obtain ⟨k, rfl, rfl⟩ := hxy
    exact Or.inr ⟨.u k, .v k, rfl, rfl, indexSymbolGraph_reachable_u_v hlen k⟩
  | refl x => exact Or.inl rfl
  | symm x y _ ih =>
    rcases ih with rfl | ⟨w₁, w₂, h₁, h₂, hr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨w₂, w₁, h₂, h₁, hr.symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨w₁, w₂, h₁, h₂, hr₁⟩
    · exact ih₂
    · rcases ih₂ with rfl | ⟨w₂', w₃, h₂', h₃, hr₂⟩
      · exact Or.inr ⟨w₁, w₂, h₁, h₂, hr₁⟩
      · exact Or.inr ⟨w₁, w₃, h₁, h₃,
          hr₁.trans ((reachable_of_same_symbol hlen h₂ h₂').trans hr₂)⟩

/-- Reachability between `u`-vertices in `indexSymbolGraph` coincides with `indexEquiv`. -/
theorem indexSymbolGraph_reachable_u_u_iff {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) (i j : Fin Iu.length) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.u j) ↔
      indexEquiv Iu Iu' hlen (.inl Iu[i]) (.inl Iu[j]) := by
  constructor
  · exact indexEquiv_of_reachable hlen
  · intro h
    rcases eq_or_reachable_of_indexEquiv hlen h with heq | ⟨w₁, w₂, h₁, h₂, hr⟩
    · exact indexSymbolGraph_reachable_u_u_of_eq hlen (Sum.inl.inj heq)
    · exact (reachable_of_same_symbol hlen (a := .inl Iu[i]) (w₁ := .u i) rfl h₁).trans
        (hr.trans (reachable_of_same_symbol hlen (a := .inl Iu[j]) h₂ (w₂ := .u j) rfl))

/-- Reachability between `v`-vertices in `indexSymbolGraph` coincides with `indexEquiv`. -/
theorem indexSymbolGraph_reachable_v_v_iff {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) (i j : Fin Iu.length) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.v i) (.v j) ↔
      indexEquiv Iu Iu' hlen (.inr Iu'[i.cast hlen]) (.inr Iu'[j.cast hlen]) := by
  constructor
  · exact indexEquiv_of_reachable hlen
  · intro h
    rcases eq_or_reachable_of_indexEquiv hlen h with heq | ⟨w₁, w₂, h₁, h₂, hr⟩
    · exact indexSymbolGraph_reachable_v_v_of_eq hlen (Sum.inr.inj heq)
    · exact (reachable_of_same_symbol hlen (a := .inr Iu'[i.cast hlen]) (w₁ := .v i) rfl h₁).trans
        (hr.trans (reachable_of_same_symbol hlen (a := .inr Iu'[j.cast hlen]) h₂ (w₂ := .v j) rfl))

/-- Reachability between a `u`-vertex and a `v`-vertex in `indexSymbolGraph` coincides with
`indexEquiv`. -/
theorem indexSymbolGraph_reachable_u_v_iff {σ : Type*} {Iu Iu' : List σ}
    (hlen : Iu.length = Iu'.length) (i j : Fin Iu.length) :
    (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.v j) ↔
      indexEquiv Iu Iu' hlen (.inl Iu[i]) (.inr Iu'[j.cast hlen]) := by
  constructor
  · exact indexEquiv_of_reachable hlen
  · intro h
    rcases eq_or_reachable_of_indexEquiv hlen h with heq | ⟨w₁, w₂, h₁, h₂, hr⟩
    · cases heq
    · exact (reachable_of_same_symbol hlen (a := .inl Iu[i]) (w₁ := .u i) rfl h₁).trans
        (hr.trans (reachable_of_same_symbol hlen (a := .inr Iu'[j.cast hlen]) h₂ (w₂ := .v j) rfl))

/-- A pair of symbol maps `(νIn, νOut)` respects the index symbol graph (`main.tex:659-676`) when:
1. symbols appearing in `Iu` or `Iu'` are mapped to the same target symbol iff their vertices
   belong to the same connected component of `indexSymbolGraph Iu Iu' hlen`;
2. symbols in `S_in \ σ(Iu)` and `S_out \ σ(Iu')` are mapped injectively and disjointly from all
   other symbols. -/
public structure RespectsIndexSymbolGraphPair {σ τ : Type*} (S_in S_out : Finset σ)
    (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length) (νIn νOut : σ → τ) : Prop where
  /-- Inner shared symbols map equally iff their `u`-vertices are in the same component. -/
  u_iff : ∀ i j : Fin Iu.length,
    νIn Iu[i] = νIn Iu[j] ↔ (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.u j)
  /-- Outer shared symbols map equally iff their `v`-vertices are in the same component. -/
  v_iff : ∀ i j : Fin Iu.length,
    νOut Iu'[i.cast hlen] = νOut Iu'[j.cast hlen] ↔
      (indexSymbolGraph Iu Iu' hlen).Reachable (.v i) (.v j)
  /-- Inner and outer shared symbols map equally iff `u i` and `v j` are in the same component. -/
  uv_iff : ∀ i j : Fin Iu.length,
    νIn Iu[i] = νOut Iu'[j.cast hlen] ↔ (indexSymbolGraph Iu Iu' hlen).Reachable (.u i) (.v j)
  /-- Inner symbols outside `Iu` are kept distinct from all other inner and outer symbols. -/
  in_fresh : ∀ s ∈ S_in, s ∉ Iu →
    (∀ s' ∈ S_in, νIn s = νIn s' → s = s') ∧ (∀ t ∈ S_out, νIn s ≠ νOut t)
  /-- Outer symbols outside `Iu'` are kept distinct from all other outer and inner symbols. -/
  out_fresh : ∀ t ∈ S_out, t ∉ Iu' →
    (∀ t' ∈ S_out, νOut t = νOut t' → t = t') ∧ (∀ s ∈ S_in, νOut t ≠ νIn s)

/-- Single-map specialization of `RespectsIndexSymbolGraphPair` when inner and outer symbol sets
are disjoint (`main.tex:669-677`, `main.tex:761`). -/
public abbrev RespectsIndexSymbolGraph {σ τ : Type*} (S_in S_out : Finset σ)
    (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length) (ν : σ → τ) : Prop :=
  RespectsIndexSymbolGraphPair S_in S_out Iu Iu' hlen ν ν

/-- Equivalence characterization: `(νIn, νOut)` respects the index symbol graph iff its copair
`Sum.elim νIn νOut` has kernel `indexEquiv` on `(S_in ⊕ S_out)`. -/
theorem respectsIndexSymbolGraphPair_iff_kernel {σ τ : Type*} {S_in S_out : Finset σ}
    {Iu Iu' : List σ} {hlen : Iu.length = Iu'.length} {νIn νOut : σ → τ}
    (hIu : ∀ s ∈ Iu, s ∈ S_in) (hIu' : ∀ s ∈ Iu', s ∈ S_out) :
    RespectsIndexSymbolGraphPair S_in S_out Iu Iu' hlen νIn νOut ↔
      ∀ (a b : σ ⊕ σ),
        (match a with | .inl s => s ∈ S_in | .inr t => t ∈ S_out) →
        (match b with | .inl s => s ∈ S_in | .inr t => t ∈ S_out) →
        (Sum.elim νIn νOut a = Sum.elim νIn νOut b ↔ indexEquiv Iu Iu' hlen a b) := by
  constructor
  · intro hresp a b ha hb
    cases a with
    | inl s₁ =>
      cases b with
      | inl s₂ =>
        simp only [Sum.elim_inl]
        by_cases hs₁ : s₁ ∈ Iu
        · by_cases hs₂ : s₂ ∈ Iu
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs₁
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs₂
            exact (hresp.u_iff ⟨i, hi⟩ ⟨j, hj⟩).trans (indexSymbolGraph_reachable_u_u_iff hlen _ _)
          · constructor
            · intro heq
              exact absurd ((hresp.in_fresh s₂ hb hs₂).1 s₁ ha heq.symm ▸ hs₁) hs₂
            · intro heqv
              rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨_, w₂, _, hw₂, _⟩
              · exact absurd (Sum.inl.inj heq ▸ hs₁) hs₂
              · cases w₂ with
                | u j => exact absurd (hw₂ ▸ List.getElem_mem j.2) hs₂
                | v j => cases hw₂
                | x j => cases hw₂
        · constructor
          · intro heq
            rw [(hresp.in_fresh s₁ ha hs₁).1 s₂ hb heq]
            exact Relation.EqvGen.refl _
          · intro heqv
            rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨w₁, _, hw₁, _, _⟩
            · rw [Sum.inl.inj heq]
            · cases w₁ with
              | u i => exact absurd (hw₁ ▸ List.getElem_mem i.2) hs₁
              | v i => cases hw₁
              | x i => cases hw₁
      | inr t₂ =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        by_cases hs₁ : s₁ ∈ Iu
        · by_cases ht₂ : t₂ ∈ Iu'
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs₁
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂
            have hj' : j < Iu.length := hlen.symm ▸ hj
            have hcast : Iu'[(⟨j, hj'⟩ : Fin Iu.length).cast hlen] = Iu'[j]'hj := rfl
            rw [← hcast]
            exact (hresp.uv_iff ⟨i, hi⟩ ⟨j, hj'⟩).trans
              (indexSymbolGraph_reachable_u_v_iff hlen _ _)
          · constructor
            · intro heq; exact absurd heq.symm ((hresp.out_fresh t₂ hb ht₂).2 s₁ ha)
            · intro heqv
              rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨_, w₂, _, hw₂, _⟩
              · cases heq
              · cases w₂ with
                | u j => cases hw₂
                | v j => exact absurd (hw₂ ▸ List.getElem_mem (j.cast hlen).2) ht₂
                | x j => cases hw₂
        · constructor
          · intro heq; exact absurd heq ((hresp.in_fresh s₁ ha hs₁).2 t₂ hb)
          · intro heqv
            rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨w₁, _, hw₁, _, _⟩
            · cases heq
            · cases w₁ with
              | u i => exact absurd (hw₁ ▸ List.getElem_mem i.2) hs₁
              | v i => cases hw₁
              | x i => cases hw₁
    | inr t₁ =>
      cases b with
      | inl s₂ =>
        simp only [Sum.elim_inl, Sum.elim_inr]
        by_cases ht₁ : t₁ ∈ Iu'
        · by_cases hs₂ : s₂ ∈ Iu
          · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₁
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs₂
            have hj' : j < Iu.length := hlen.symm ▸ hj
            have hcast : Iu'[(⟨j, hj'⟩ : Fin Iu.length).cast hlen] = Iu'[j]'hj := rfl
            rw [← hcast, eq_comm]
            refine (hresp.uv_iff ⟨i, hi⟩ ⟨j, hj'⟩).trans ?_
            rw [indexSymbolGraph_reachable_u_v_iff hlen]
            exact ⟨fun h => Relation.EqvGen.symm _ _ h, fun h => Relation.EqvGen.symm _ _ h⟩
          · constructor
            · intro heq; exact absurd heq.symm ((hresp.in_fresh s₂ hb hs₂).2 t₁ ha)
            · intro heqv
              rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨_, w₂, _, hw₂, _⟩
              · cases heq
              · cases w₂ with
                | u i => exact absurd (hw₂ ▸ List.getElem_mem i.2) hs₂
                | v i => cases hw₂
                | x i => cases hw₂
        · constructor
          · intro heq; exact absurd heq ((hresp.out_fresh t₁ ha ht₁).2 s₂ hb)
          · intro heqv
            rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨w₁, _, hw₁, _, _⟩
            · cases heq
            · cases w₁ with
              | u i => cases hw₁
              | v i => exact absurd (hw₁ ▸ List.getElem_mem (i.cast hlen).2) ht₁
              | x i => cases hw₁
      | inr t₂ =>
        simp only [Sum.elim_inr]
        by_cases ht₁ : t₁ ∈ Iu'
        · by_cases ht₂ : t₂ ∈ Iu'
          · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht₁
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht₂
            have hi' : i < Iu.length := hlen.symm ▸ hi
            have hj' : j < Iu.length := hlen.symm ▸ hj
            exact (hresp.v_iff ⟨i, hi'⟩ ⟨j, hj'⟩).trans
              (indexSymbolGraph_reachable_v_v_iff hlen _ _)
          · constructor
            · intro heq
              exact absurd ((hresp.out_fresh t₂ hb ht₂).1 t₁ ha heq.symm ▸ ht₁) ht₂
            · intro heqv
              rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨_, w₂, _, hw₂, _⟩
              · exact absurd (Sum.inr.inj heq ▸ ht₁) ht₂
              · cases w₂ with
                | u j => cases hw₂
                | v j => exact absurd (hw₂ ▸ List.getElem_mem (j.cast hlen).2) ht₂
                | x j => cases hw₂
        · constructor
          · intro heq
            rw [(hresp.out_fresh t₁ ha ht₁).1 t₂ hb heq]
            exact Relation.EqvGen.refl _
          · intro heqv
            rcases eq_or_reachable_of_indexEquiv hlen heqv with heq | ⟨w₁, _, hw₁, _, _⟩
            · rw [Sum.inr.inj heq]
            · cases w₁ with
              | u i => cases hw₁
              | v i => exact absurd (hw₁ ▸ List.getElem_mem (i.cast hlen).2) ht₁
              | x i => cases hw₁
  · intro hker
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact (hker (.inl Iu[i]) (.inl Iu[j]) (hIu _ (List.getElem_mem i.2))
        (hIu _ (List.getElem_mem j.2))).trans (indexSymbolGraph_reachable_u_u_iff hlen i j).symm
    · intro i j
      exact (hker (.inr Iu'[i.cast hlen]) (.inr Iu'[j.cast hlen])
        (hIu' _ (List.getElem_mem (i.cast hlen).2))
        (hIu' _ (List.getElem_mem (j.cast hlen).2))).trans
        (indexSymbolGraph_reachable_v_v_iff hlen i j).symm
    · intro i j
      exact (hker (.inl Iu[i]) (.inr Iu'[j.cast hlen]) (hIu _ (List.getElem_mem i.2))
        (hIu' _ (List.getElem_mem (j.cast hlen).2))).trans
        (indexSymbolGraph_reachable_u_v_iff hlen i j).symm
    · intro s hs hnot
      refine ⟨fun s' hs' heq => ?_, fun t ht heq => ?_⟩
      · have heqv := (hker (.inl s) (.inl s') hs hs').mp heq
        rcases eq_or_reachable_of_indexEquiv hlen heqv with h | ⟨w₁, _, hw₁, _, _⟩
        · exact Sum.inl.inj h
        · cases w₁ with
          | u i => exact absurd (hw₁ ▸ List.getElem_mem i.2) hnot
          | v i => cases hw₁
          | x i => cases hw₁
      · have heqv := (hker (.inl s) (.inr t) hs ht).mp heq
        rcases eq_or_reachable_of_indexEquiv hlen heqv with h | ⟨w₁, _, hw₁, _, _⟩
        · cases h
        · cases w₁ with
          | u i => exact absurd (hw₁ ▸ List.getElem_mem i.2) hnot
          | v i => cases hw₁
          | x i => cases hw₁
    · intro t ht hnot
      refine ⟨fun t' ht' heq => ?_, fun s hs heq => ?_⟩
      · have heqv := (hker (.inr t) (.inr t') ht ht').mp heq
        rcases eq_or_reachable_of_indexEquiv hlen heqv with h | ⟨w₁, _, hw₁, _, _⟩
        · exact Sum.inr.inj h
        · cases w₁ with
          | u i => cases hw₁
          | v i => exact absurd (hw₁ ▸ List.getElem_mem (i.cast hlen).2) hnot
          | x i => cases hw₁
      · have heqv := (hker (.inr t) (.inl s) ht hs).mp heq
        rcases eq_or_reachable_of_indexEquiv hlen heqv with h | ⟨w₁, _, hw₁, _, _⟩
        · cases h
        · cases w₁ with
          | u i => cases hw₁
          | v i => exact absurd (hw₁ ▸ List.getElem_mem (i.cast hlen).2) hnot
          | x i => cases hw₁

/-- Constructive existence of a symbol map respecting the index symbol graph
(`main.tex:660`, Steps (1)–(3) of `main.tex:679-683`): quotienting `σ ⊕ σ` by the component
equivalence `indexEquiv` produces a single map `ν` when `Disjoint S_in S_out`. -/
theorem exists_respecting_symbolMap.{u} {σ : Type u} [DecidableEq σ]
    (S_in S_out : Finset σ) (Iu Iu' : List σ) (hlen : Iu.length = Iu'.length)
    (hIu : ∀ s ∈ Iu, s ∈ S_in) (hIu' : ∀ s ∈ Iu', s ∈ S_out) (hdisj : Disjoint S_in S_out) :
    ∃ (τ : Type u) (_ : DecidableEq τ) (ν : σ → τ),
      RespectsIndexSymbolGraph S_in S_out Iu Iu' hlen ν ∧
      IsIndexSymbolMap (S_in ∪ S_out) ((S_in ∪ S_out).image ν) ν := by
  classical
  let setoid := Relation.EqvGen.setoid (pairedIndexRel Iu Iu' hlen)
  let τ : Type u := Quotient setoid
  let ν : σ → τ := fun s =>
    if s ∈ S_in then Quotient.mk setoid (.inl s) else Quotient.mk setoid (.inr s)
  have hν_in : ∀ s ∈ S_in, ν s = Quotient.mk setoid (.inl s) := fun s hs => by
    simp [ν, hs]
  have hν_out : ∀ t ∈ S_out, ν t = Quotient.mk setoid (.inr t) := fun t ht => by
    have hnot : t ∉ S_in := Finset.disjoint_right.mp hdisj ht
    simp [ν, hnot]
  refine ⟨τ, inferInstance, ν, ?_, isIndexSymbolMap_image _ ν⟩
  change RespectsIndexSymbolGraphPair S_in S_out Iu Iu' hlen ν ν
  rw [respectsIndexSymbolGraphPair_iff_kernel hIu hIu']
  intro a b ha hb
  cases a with
  | inl s₁ =>
    cases b with
    | inl s₂ =>
      simp only [Sum.elim_inl, hν_in s₁ ha, hν_in s₂ hb]
      exact Quotient.eq (r := setoid)
    | inr t₂ =>
      simp only [Sum.elim_inl, Sum.elim_inr, hν_in s₁ ha, hν_out t₂ hb]
      exact Quotient.eq (r := setoid)
  | inr t₁ =>
    cases b with
    | inl s₂ =>
      simp only [Sum.elim_inl, Sum.elim_inr, hν_out t₁ ha, hν_in s₂ hb]
      exact Quotient.eq (r := setoid)
    | inr t₂ =>
      simp only [Sum.elim_inr, hν_out t₁ ha, hν_out t₂ hb]
      exact Quotient.eq (r := setoid)

/-! ### General Nesting and Denesting (`main.tex:669-677`, `thm:nesting:general`) -/

private theorem axisLen_eq_of_indexEquiv {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {innerInputs outerRest : List (List σ × Tensor R)} {Iu Iu' Iv : List σ}
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hlen : Iu.length = Iu'.length) {a b : σ ⊕ σ} (heqv : indexEquiv Iu Iu' hlen a b) :
    Sum.elim (EinsumExpr.mk innerInputs Iu).axisLen
        (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).axisLen a =
      Sum.elim (EinsumExpr.mk innerInputs Iu).axisLen
        (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).axisLen
        b := by
  let eU : EinsumExpr σ R := ⟨innerInputs, Iu⟩
  let eV : EinsumExpr σ R := ⟨(Iu', eU.eval hU) :: outerRest, Iv⟩
  induction heqv with
  | rel x y hxy =>
    obtain ⟨k, rfl, rfl⟩ := hxy
    simp only [Sum.elim_inl, Sum.elim_inr]
    have hshapeU : (eU.eval hU).shape = Iu.map eU.axisLen := eU.eval_shape hU
    have hshapeV : (eU.eval hU).shape = Iu'.map eV.axisLen :=
      hV.hasAxisLen_axisLen (Iu', eU.eval hU) List.mem_cons_self
    have heq := congrArg (fun l : List ℕ => l.getD k.1 0) (hshapeU.symm.trans hshapeV)
    have hk' : k.1 < Iu'.length := hlen ▸ k.2
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, k.2, hk'] using heq
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Validity of the denested `einsum` expression produced by a pair of symbol maps `(νIn, νOut)`
respecting the index symbol graph. -/
theorem valid_general_denest_pair {σ τ R : Type*} [DecidableEq σ] [CommSemiring R]
    (innerInputs outerRest : List (List σ × Tensor R)) (Iu Iu' Iv : List σ)
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hlen : Iu.length = Iu'.length) (νIn νOut : σ → τ)
    (hresp : RespectsIndexSymbolGraphPair (EinsumExpr.mk innerInputs Iu).usedSymbols
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).usedSymbols
      Iu Iu' hlen νIn νOut) :
    (EinsumExpr.mk
      (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2)) ++
        outerRest.map (fun p => (extendSymbolMap νOut p.1, p.2)))
      (extendSymbolMap νOut Iv)).Valid := by
  classical
  let eU : EinsumExpr σ R := ⟨innerInputs, Iu⟩
  let eV : EinsumExpr σ R := ⟨(Iu', eU.eval hU) :: outerRest, Iv⟩
  have hIu : ∀ s ∈ Iu, s ∈ eU.usedSymbols := hU.out_subset_usedSymbols
  have hIu' : ∀ s ∈ Iu', s ∈ eV.usedSymbols := fun _ hs =>
    eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs
  have hker := (respectsIndexSymbolGraphPair_iff_kernel hIu hIu').mp hresp
  let validSum (a : σ ⊕ σ) : Prop :=
    match a with | .inl s => s ∈ eU.usedSymbols | .inr t => t ∈ eV.usedSymbols
  let dSum : σ ⊕ σ → ℕ := Sum.elim eU.axisLen eV.axisLen
  let dHat : τ → ℕ := fun c =>
    if h : ∃ a : σ ⊕ σ, validSum a ∧ Sum.elim νIn νOut a = c then dSum h.choose else 0
  have hdHat_eq : ∀ a : σ ⊕ σ, validSum a → dHat (Sum.elim νIn νOut a) = dSum a := by
    intro a ha
    have hex : ∃ a' : σ ⊕ σ, validSum a' ∧ Sum.elim νIn νOut a' = Sum.elim νIn νOut a :=
      ⟨a, ha, rfl⟩
    simp only [dHat, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    exact axisLen_eq_of_indexEquiv hU hV hlen ((hker hex.choose a hspec.1 ha).mp hspec.2)
  refine EinsumExpr.Valid.of_hasAxisLen (d := dHat) ?_ ?_
  · intro p hp
    rcases List.mem_append.mp hp with hpIn | hpOut
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpIn
      rw [hU.hasAxisLen_axisLen q hq, extendSymbolMap, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hdHat_eq (.inl s) (EinsumExpr.mem_usedSymbols.mpr ⟨q, hq, hs⟩)).symm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpOut
      rw [hV.hasAxisLen_axisLen q (List.mem_cons_of_mem _ hq), extendSymbolMap, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hdHat_eq (.inr s)
        (EinsumExpr.mem_usedSymbols.mpr ⟨q, List.mem_cons_of_mem _ hq, hs⟩)).symm
  · intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    obtain ⟨q, hq, htq⟩ := hV.out_subset t ht
    rcases List.mem_cons.mp hq with rfl | hqRest
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htq
      have hkU : k < Iu.length := hlen.symm ▸ hk
      have hsym : νIn Iu[k] = νOut Iu'[k] :=
        (hresp.uv_iff ⟨k, hkU⟩ ⟨k, hkU⟩).mpr (indexSymbolGraph_reachable_u_v hlen ⟨k, hkU⟩)
      obtain ⟨p, hp, hsp⟩ := hU.out_subset Iu[k] (List.getElem_mem hkU)
      exact ⟨(extendSymbolMap νIn p.1, p.2),
        List.mem_append_left _ (List.mem_map_of_mem hp),
        by rw [← hsym]; exact List.mem_map_of_mem hsp⟩
    · exact ⟨(extendSymbolMap νOut q.1, q.2),
        List.mem_append_right _ (List.mem_map_of_mem hqRest),
        List.mem_map_of_mem htq⟩

/-- **Theorem (General nesting and denesting, arbitrary colliding symbols)** (`main.tex:669-677`):
For any nested `einsum` expression `V` with inner expression `U` (even when inner and outer
expressions share colliding index symbols) and any pair of symbol maps `(νIn, νOut)` respecting
the index symbol graph, `V` is semantically equal to the denested expression using `νIn*` on inner
strings and `νOut*` on outer strings. -/
theorem general_nesting_denesting_pair {σ τ R : Type*} [DecidableEq σ] [DecidableEq τ]
    [CommSemiring R]
    (innerInputs outerRest : List (List σ × Tensor R)) (Iu Iu' Iv : List σ)
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hlen : Iu.length = Iu'.length) (νIn νOut : σ → τ)
    (hresp : RespectsIndexSymbolGraphPair (EinsumExpr.mk innerInputs Iu).usedSymbols
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).usedSymbols
      Iu Iu' hlen νIn νOut) :
    (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).eval hV =
      (EinsumExpr.mk
        (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2)) ++
          outerRest.map (fun p => (extendSymbolMap νOut p.1, p.2)))
        (extendSymbolMap νOut Iv)).eval
        (valid_general_denest_pair innerInputs outerRest Iu Iu' Iv hU hV hlen νIn νOut hresp) := by
  classical
  let eU : EinsumExpr σ R := ⟨innerInputs, Iu⟩
  let U : Tensor R := eU.eval hU
  let eV : EinsumExpr σ R := ⟨(Iu', U) :: outerRest, Iv⟩
  let eD : EinsumExpr τ R :=
    ⟨innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2)) ++
      outerRest.map (fun p => (extendSymbolMap νOut p.1, p.2)),
      extendSymbolMap νOut Iv⟩
  have hD : eD.Valid :=
    valid_general_denest_pair innerInputs outerRest Iu Iu' Iv hU hV hlen νIn νOut hresp
  have hIu : ∀ s ∈ Iu, s ∈ eU.usedSymbols := hU.out_subset_usedSymbols
  have hIu' : ∀ s ∈ Iu', s ∈ eV.usedSymbols := fun _ hs =>
    eV.mem_usedSymbols_of_getElem ⟨0, by simp [eV]⟩ hs
  have hker := (respectsIndexSymbolGraphPair_iff_kernel hIu hIu').mp hresp
  let validSum (a : σ ⊕ σ) : Prop :=
    match a with | .inl s => s ∈ eU.usedSymbols | .inr t => t ∈ eV.usedSymbols
  let dSum : σ ⊕ σ → ℕ := Sum.elim eU.axisLen eV.axisLen
  let dHat : τ → ℕ := fun c =>
    if h : ∃ a : σ ⊕ σ, validSum a ∧ Sum.elim νIn νOut a = c then dSum h.choose else 0
  have hdHat_eq : ∀ a : σ ⊕ σ, validSum a → dHat (Sum.elim νIn νOut a) = dSum a := by
    intro a ha
    have hex : ∃ a' : σ ⊕ σ, validSum a' ∧ Sum.elim νIn νOut a' = Sum.elim νIn νOut a :=
      ⟨a, ha, rfl⟩
    simp only [dHat, hex, ↓reduceDIte]
    have hspec := hex.choose_spec
    exact axisLen_eq_of_indexEquiv hU hV hlen ((hker hex.choose a hspec.1 ha).mp hspec.2)
  have hdD : HasAxisLen eD.inputs dHat := by
    intro p hp
    rcases List.mem_append.mp hp with hpIn | hpOut
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpIn
      rw [hU.hasAxisLen_axisLen q hq, extendSymbolMap, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hdHat_eq (.inl s) (EinsumExpr.mem_usedSymbols.mpr ⟨q, hq, hs⟩)).symm
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpOut
      rw [hV.hasAxisLen_axisLen q (List.mem_cons_of_mem _ hq), extendSymbolMap, List.map_map]
      refine List.map_congr_left fun s hs => ?_
      exact (hdHat_eq (.inr s)
        (EinsumExpr.mem_usedSymbols.mpr ⟨q, List.mem_cons_of_mem _ hq, hs⟩)).symm
  have hSD : ∀ c : τ, c ∈ eD.usedSymbols ↔ ∃ a : σ ⊕ σ, validSum a ∧ Sum.elim νIn νOut a = c := by
    intro c
    rw [EinsumExpr.mem_usedSymbols]
    constructor
    · rintro ⟨p, hp, hcp⟩
      rcases List.mem_append.mp hp with hpIn | hpOut
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpIn
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hcp
        exact ⟨.inl s, EinsumExpr.mem_usedSymbols.mpr ⟨q, hq, hs⟩, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hpOut
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcp
        exact ⟨.inr t, EinsumExpr.mem_usedSymbols.mpr ⟨q, List.mem_cons_of_mem _ hq, ht⟩, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      cases a with
      | inl s =>
        obtain ⟨q, hq, hsq⟩ := EinsumExpr.mem_usedSymbols.mp ha
        exact ⟨(extendSymbolMap νIn q.1, q.2), List.mem_append_left _ (List.mem_map_of_mem hq),
          List.mem_map_of_mem hsq⟩
      | inr t =>
        obtain ⟨q, hq, htq⟩ := EinsumExpr.mem_usedSymbols.mp ha
        rcases List.mem_cons.mp hq with rfl | hqRest
        · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem htq
          have hkU : k < Iu.length := hlen.symm ▸ hk
          have hsym : νIn Iu[k] = νOut Iu'[k] :=
            (hresp.uv_iff ⟨k, hkU⟩ ⟨k, hkU⟩).mpr (indexSymbolGraph_reachable_u_v hlen ⟨k, hkU⟩)
          obtain ⟨p, hp, hsp⟩ := hU.out_subset Iu[k] (List.getElem_mem hkU)
          exact ⟨(extendSymbolMap νIn p.1, p.2), List.mem_append_left _ (List.mem_map_of_mem hp),
            by change νOut Iu'[k] ∈ extendSymbolMap νIn p.1
               rw [← hsym]; exact List.mem_map_of_mem hsp⟩
        · exact ⟨(extendSymbolMap νOut q.1, q.2),
            List.mem_append_right _ (List.mem_map_of_mem hqRest),
            List.mem_map_of_mem htq⟩
  have hshape : (eV.eval hV).shape = (eD.evalWith dHat hdD hD.out_subset_usedSymbols).shape := by
    rw [eV.eval_shape hV, EinsumExpr.evalWith_shape]
    simp only [eD, extendSymbolMap, List.map_map]
    refine List.map_congr_left fun t ht => ?_
    exact (hdHat_eq (.inr t) (hV.out_subset_usedSymbols t ht)).symm
  rw [eD.eval_eq_evalWith hD hdD]
  refine Tensor.ext hshape fun x y hxy => ?_
  let x₀ : Pos (Iv.map eV.axisLen) := x
  let y₀ : Pos (eD.outIdx.map dHat) := y
  change (∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols eV.axisLen =>
        proj xv Iv hV.out_subset_usedSymbols = x₀),
      ∏ i : Fin eV.inputs.length,
        (eV.inputs[i]).2.entry
          (Pos.cast (hV.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
            (proj xv (eV.inputs[i]).1 (fun _ hs => eV.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xhat ∈ Finset.univ.filter (fun xhat : GlobalPos eD.usedSymbols dHat =>
        proj xhat eD.outIdx hD.out_subset_usedSymbols = y₀), _
  -- Step 1: Expand `U` inside `V` and distribute multiplication over the inner sum.
  have hU_shape_eq : Iu'.map eV.axisLen = Iu.map eU.axisLen := by
    have h1 := hV.hasAxisLen_axisLen (Iu', U) List.mem_cons_self
    have h2 := eU.eval_shape hU
    exact h1.symm.trans h2
  have hstep1 :
      (∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols eV.axisLen =>
          proj xv Iv hV.out_subset_usedSymbols = x₀),
        ∏ i : Fin eV.inputs.length,
          (eV.inputs[i]).2.entry
            (Pos.cast (hV.hasAxisLen_axisLen _ (List.getElem_mem i.2)).symm
              (proj xv (eV.inputs[i]).1 (fun _ hs => eV.mem_usedSymbols_of_getElem i hs)))) =
      ∑ xv ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols eV.axisLen =>
          proj xv Iv hV.out_subset_usedSymbols = x₀),
        ∑ xu ∈ Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols eU.axisLen =>
            proj xu Iu hU.out_subset_usedSymbols =
              Pos.cast hU_shape_eq (proj xv Iu' hIu')),
          (∏ j : Fin innerInputs.length,
            (innerInputs[j]).2.entry
              (Pos.cast (hU.hasAxisLen_axisLen _ (List.getElem_mem j.2)).symm
                (proj xu (innerInputs[j]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem j hs)))) *
          (∏ i : Fin outerRest.length,
            (outerRest[i]).2.entry
              (Pos.cast (hV.hasAxisLen_axisLen _
                (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
                (proj xv (outerRest[i]).1
                  (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨i.1 + 1, by simp [eV]⟩ hs)))) := by
    refine Finset.sum_congr rfl fun xv _ => ?_
    change ∏ i : Fin (outerRest.length + 1), _ = _
    rw [Fin.prod_univ_succ]
    have hUent :
        U.entry (Pos.cast (hV.hasAxisLen_axisLen _ List.mem_cons_self).symm (proj xv Iu' hIu')) =
          (eU.eval hU).entry (Pos.cast hU_shape_eq (proj xv Iu' hIu')) :=
      Tensor.entry_congr rfl (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr _ rfl)
    calc _ * _ = (eU.eval hU).entry (Pos.cast hU_shape_eq (proj xv Iu' hIu')) * _ :=
        congrArg (· * _) hUent
      _ = _ := by
        change (∑ xu ∈ Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols eU.axisLen =>
            proj xu Iu hU.out_subset_usedSymbols = Pos.cast hU_shape_eq (proj xv Iu' hIu')),
          ∏ j : Fin innerInputs.length,
            (innerInputs[j]).2.entry
              (Pos.cast (hU.hasAxisLen_axisLen _ (List.getElem_mem j.2)).symm
                (proj xu (innerInputs[j]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem j hs)))) *
          (∏ i : Fin outerRest.length,
            (outerRest[i]).2.entry
              (Pos.cast (hV.hasAxisLen_axisLen _
                (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
                (proj xv (outerRest[i]).1
                  (fun _ hs => eV.mem_usedSymbols_of_getElem i.succ hs)))) = _
        rw [Finset.sum_mul]
  rw [hstep1, Finset.sum_sigma']
  -- Step 2: Biject compatible pairs `(xv, xu)` with global positions in `eD`.
  let S_pairs := (Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols eV.axisLen =>
      proj xv Iv hV.out_subset_usedSymbols = x₀)).sigma (fun xv =>
    Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols eU.axisLen =>
      proj xu Iu hU.out_subset_usedSymbols = Pos.cast hU_shape_eq (proj xv Iu' hIu')))
  let S_denest := Finset.univ.filter (fun xhat : GlobalPos eD.usedSymbols dHat =>
      proj xhat eD.outIdx hD.out_subset_usedSymbols = y₀)
  change ∑ p ∈ S_pairs, _ = ∑ xhat ∈ S_denest, _
  have hcompat_eqv : ∀ (xv : GlobalPos eV.usedSymbols eV.axisLen)
      (xu : GlobalPos eU.usedSymbols eU.axisLen),
      proj xu Iu hU.out_subset_usedSymbols = Pos.cast hU_shape_eq (proj xv Iu' hIu') →
      ∀ (a b : σ ⊕ σ) (ha : validSum a) (hb : validSum b),
        indexEquiv Iu Iu' hlen a b →
        (match a, ha with | .inl s, hs => (xu ⟨s, hs⟩ : ℕ) | .inr t, ht => (xv ⟨t, ht⟩ : ℕ)) =
          (match b, hb with | .inl s, hs => (xu ⟨s, hs⟩ : ℕ) | .inr t, ht => (xv ⟨t, ht⟩ : ℕ)) := by
    intro xv xu hproj a b ha hb heqv
    have hval_a : ∀ (x y : σ ⊕ σ), indexEquiv Iu Iu' hlen x y →
        (∀ (hx : validSum x) (hy : validSum y),
          (match x, hx with | .inl s, hs => (xu ⟨s, hs⟩ : ℕ) | .inr t, ht => (xv ⟨t, ht⟩ : ℕ)) =
            (match y, hy with
              | .inl s, hs => (xu ⟨s, hs⟩ : ℕ)
              | .inr t, ht => (xv ⟨t, ht⟩ : ℕ))) := by
      intro x y h
      induction h with
      | rel x₁ y₁ hrel =>
        intro hx₁ hy₁
        obtain ⟨k, rfl, rfl⟩ := hrel
        have hk₁ : k.1 < (Iu.map eU.axisLen).length := by simpa only [List.length_map] using k.2
        have h1 := congrArg (fun p : Pos (Iu.map eU.axisLen) => (p ⟨k.1, hk₁⟩ : ℕ)) hproj
        simp only [proj_val, Pos.cast_val] at h1
        exact (GlobalPos.val_congr xu rfl).trans (h1.trans (GlobalPos.val_congr xv rfl))
      | refl _ => intro hx₁ hx₂; rfl
      | symm _ _ _ ih => intro hx hy; exact (ih hy hx).symm
      | trans x₁ y₁ z₁ h₁ h₂ ih₁ ih₂ =>
        intro hx₁ hz₁
        rcases eq_or_reachable_of_indexEquiv hlen h₁ with rfl | ⟨_, w₂, _, hw₂, _⟩
        · exact ih₂ hx₁ hz₁
        · have hy₁ : validSum y₁ := by
            cases y₁ with
            | inl s =>
              cases w₂ with
              | u j => exact hIu s (hw₂ ▸ List.getElem_mem j.2)
              | v j => cases hw₂
              | x j => cases hw₂
            | inr t =>
              cases w₂ with
              | u j => cases hw₂
              | v j => exact hIu' t (hw₂ ▸ List.getElem_mem (j.cast hlen).2)
              | x j => cases hw₂
          exact (ih₁ hx₁ hy₁).trans (ih₂ hy₁ hz₁)
    exact hval_a a b heqv ha hb
  have hshape_map : Iv.map eV.axisLen = eD.outIdx.map dHat := by
    simpa only [eV.eval_shape hV, EinsumExpr.evalWith_shape] using hshape
  symm
  refine Finset.sum_bij
    (fun (xhat : GlobalPos eD.usedSymbols dHat) _ =>
      let xv : GlobalPos eV.usedSymbols eV.axisLen := fun t =>
        Fin.cast (hdHat_eq (.inr t.1) t.2)
          (xhat ⟨νOut t.1, (hSD _).mpr ⟨.inr t.1, t.2, rfl⟩⟩)
      let xu : GlobalPos eU.usedSymbols eU.axisLen := fun s =>
        Fin.cast (hdHat_eq (.inl s.1) s.2)
          (xhat ⟨νIn s.1, (hSD _).mpr ⟨.inl s.1, s.2, rfl⟩⟩)
      ⟨xv, xu⟩) ?_ ?_ ?_ ?_
  · intro xhat hxhat
    simp only [S_denest, S_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and] at hxhat ⊢
    constructor
    · apply Pos.eq_of_val_eq
      intro k
      have hk₂ : k.1 < (eD.outIdx.map dHat).length := by rw [← hshape_map]; exact k.2
      have hkI : k.1 < Iv.length := by simpa only [List.length_map] using k.2
      have h2 := congrArg (fun p : Pos (eD.outIdx.map dHat) => (p ⟨k.1, hk₂⟩ : ℕ)) hxhat
      simp only [proj_val] at h2 ⊢
      have hget : eD.outIdx[k.1]'(by simpa [eD, extendSymbolMap] using hkI) = νOut Iv[k.1] :=
        List.getElem_map ..
      exact (GlobalPos.val_congr xhat hget.symm).trans (h2.trans (hxy k.1 k.2 hk₂).symm)
    · apply Pos.eq_of_val_eq
      intro k
      have hkI : k.1 < Iu.length := by simpa only [List.length_map] using k.2
      have hsym : νIn Iu[k.1] = νOut Iu'[(⟨k.1, hkI⟩ : Fin Iu.length).cast hlen] :=
        (hresp.uv_iff ⟨k.1, hkI⟩ ⟨k.1, hkI⟩).mpr (indexSymbolGraph_reachable_u_v hlen ⟨k.1, hkI⟩)
      simp only [proj_val, Pos.cast_val]
      exact GlobalPos.val_congr xhat hsym
  · intro x₁ _ x₂ _ h
    funext c
    obtain ⟨a, ha, hca⟩ := (hSD c.1).mp c.2
    cases a with
    | inl s =>
      have h2 := congrArg (fun p : (_ : GlobalPos eV.usedSymbols eV.axisLen) ×
          GlobalPos eU.usedSymbols eU.axisLen => (p.2 ⟨s, ha⟩ : ℕ)) h
      exact Fin.ext ((GlobalPos.val_congr x₁ hca.symm).trans
        (h2.trans (GlobalPos.val_congr x₂ hca)))
    | inr t =>
      have h1 := congrArg (fun p : (_ : GlobalPos eV.usedSymbols eV.axisLen) ×
          GlobalPos eU.usedSymbols eU.axisLen => (p.1 ⟨t, ha⟩ : ℕ)) h
      exact Fin.ext ((GlobalPos.val_congr x₁ hca.symm).trans
        (h1.trans (GlobalPos.val_congr x₂ hca)))
  · intro p hp
    simp only [S_pairs, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hpre : ∀ c : eD.usedSymbols, ∃ a : σ ⊕ σ, validSum a ∧ Sum.elim νIn νOut a = c.1 :=
      fun c => (hSD c.1).mp c.2
    let pickVal : (a : σ ⊕ σ) → validSum a → Fin (dSum a)
      | .inl s, hs => p.2 ⟨s, hs⟩
      | .inr t, ht => p.1 ⟨t, ht⟩
    have hpickVal_val : ∀ (a : σ ⊕ σ) (ha : validSum a),
        (pickVal a ha : ℕ) =
          (match a, ha with
            | .inl s, hs => (p.2 ⟨s, hs⟩ : ℕ)
            | .inr t, ht => (p.1 ⟨t, ht⟩ : ℕ)) := by
      intro a ha; cases a <;> rfl
    let xhat : GlobalPos eD.usedSymbols dHat := fun c =>
      let a := (hpre c).choose
      have ha : validSum a := (hpre c).choose_spec.1
      have hca : Sum.elim νIn νOut a = c.1 := (hpre c).choose_spec.2
      have hdeq : dSum a = dHat c.1 := by rw [← hca, hdHat_eq a ha]
      Fin.cast hdeq (pickVal a ha)
    have hxhat_val : ∀ (a : σ ⊕ σ) (ha : validSum a),
        (xhat ⟨Sum.elim νIn νOut a, (hSD _).mpr ⟨a, ha, rfl⟩⟩ : ℕ) =
          (match a, ha with
            | .inl s, hs => (p.2 ⟨s, hs⟩ : ℕ)
            | .inr t, ht => (p.1 ⟨t, ht⟩ : ℕ)) := by
      intro a ha
      let c : eD.usedSymbols := ⟨Sum.elim νIn νOut a, (hSD _).mpr ⟨a, ha, rfl⟩⟩
      have hspec := (hpre c).choose_spec
      have heqv : indexEquiv Iu Iu' hlen (hpre c).choose a :=
        (hker (hpre c).choose a hspec.1 ha).mp hspec.2
      have heq_match := hcompat_eqv p.1 p.2 hp.2 (hpre c).choose a hspec.1 ha heqv
      change (Fin.cast _ (pickVal (hpre c).choose hspec.1) : ℕ) = _
      rw [Fin.val_cast, hpickVal_val]
      exact heq_match
    refine ⟨xhat, ?_, ?_⟩
    · simp only [S_denest, Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k
      have hk₁ : k.1 < (Iv.map eV.axisLen).length := by rw [hshape_map]; exact k.2
      have hkI : k.1 < Iv.length := by simpa only [List.length_map] using hk₁
      have h1 := congrArg (fun q : Pos (Iv.map eV.axisLen) => (q ⟨k.1, hk₁⟩ : ℕ)) hp.1
      simp only [proj_val] at h1 ⊢
      have hget : eD.outIdx[k.1]'(by simpa [eD, extendSymbolMap] using hkI) = νOut Iv[k.1] :=
        List.getElem_map ..
      have hxv := hxhat_val (.inr Iv[k.1]) (hV.out_subset_usedSymbols _ (List.getElem_mem hkI))
      exact (GlobalPos.val_congr xhat hget).trans (hxv.trans (h1.trans (hxy k.1 hk₁ k.2)))
    · cases p with
      | mk xv xu =>
        refine Sigma.ext ?_ (heq_of_eq ?_)
        · funext t
          exact Fin.ext (hxhat_val (.inr t.1) t.2)
        · funext s
          exact Fin.ext (hxhat_val (.inl s.1) s.2)
  · intro xhat _
    let eIdx : Fin eD.inputs.length ≃ Fin innerInputs.length ⊕ Fin outerRest.length :=
      (finCongr (by simp [eD])).trans finSumFinEquiv.symm
    rw [Fintype.prod_equiv eIdx _ (fun z => Sum.elim
      (fun j : Fin innerInputs.length =>
        (innerInputs[j]).2.entry
          (Pos.cast (hU.hasAxisLen_axisLen _ (List.getElem_mem j.2)).symm
            (proj (fun s : eU.usedSymbols =>
              Fin.cast (hdHat_eq (.inl s.1) s.2)
                (xhat ⟨νIn s.1, (hSD _).mpr ⟨.inl s.1, s.2, rfl⟩⟩))
              (innerInputs[j]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem j hs))))
      (fun i : Fin outerRest.length =>
        (outerRest[i]).2.entry
          (Pos.cast (hV.hasAxisLen_axisLen _ (List.mem_cons_of_mem _ (List.getElem_mem i.2))).symm
            (proj (fun t : eV.usedSymbols =>
              Fin.cast (hdHat_eq (.inr t.1) t.2)
                (xhat ⟨νOut t.1, (hSD _).mpr ⟨.inr t.1, t.2, rfl⟩⟩))
              (outerRest[i]).1
              (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨i.1 + 1, by simp [eV]⟩ hs)))) z)]
    · exact Fintype.prod_sum_type _
    · intro i
      by_cases hlt : i.1 < innerInputs.length
      · have hsum : eIdx i = Sum.inl ⟨i.1, hlt⟩ := by
          simp only [eIdx, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp [finSumFinEquiv_apply_left, Fin.ext_iff]
        rw [hsum, Sum.elim_inl]
        have hlt_map :
            i.1 < (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2))).length := by
          simpa only [List.length_map] using hlt
        let q := innerInputs[i.1]'hlt
        have hpair : eD.inputs[i] = (extendSymbolMap νIn q.1, q.2) := by
          change (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2)) ++
            outerRest.map (fun p => (extendSymbolMap νOut p.1, p.2)))[i.1] = _
          rw [List.getElem_append_left hlt_map, List.getElem_map]
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k hk₁ hk₂
        simp only [Pos.cast_val, proj_val]
        have hI : (eD.inputs[i]).1 = extendSymbolMap νIn q.1 := congrArg Prod.fst hpair
        have hkU : k < q.1.length := by
          have := hU.lengths_match _ (List.getElem_mem hlt)
          change q.1.length = q.2.shape.length at this
          rw [this]
          exact hk₂
        have hkD : k < (eD.inputs[i]).1.length := by
          rw [hI, extendSymbolMap, List.length_map]; exact hkU
        have hsym : (eD.inputs[i]).1[k]'hkD = νIn (q.1[k]'hkU) := by
          simp only [hI, extendSymbolMap, List.getElem_map]
        exact GlobalPos.val_congr xhat hsym
      · have hle : innerInputs.length ≤ i.1 := Nat.le_of_not_lt hlt
        have hsub : i.1 - innerInputs.length < outerRest.length := by
          have hi := i.2; simp only [eD, List.length_append, List.length_map] at hi; omega
        have hsum : eIdx i = Sum.inr ⟨i.1 - innerInputs.length, hsub⟩ := by
          simp only [eIdx, Equiv.trans_apply, finCongr_apply]
          rw [Equiv.symm_apply_eq]
          simp only [finSumFinEquiv_apply_right, Fin.natAdd_mk, Fin.ext_iff, Fin.val_cast]
          omega
        rw [hsum, Sum.elim_inr]
        have hle_map :
            (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2))).length ≤ i.1 := by
          simpa only [List.length_map] using hle
        let q := outerRest[i.1 - innerInputs.length]'hsub
        have hpair : eD.inputs[i] = (extendSymbolMap νOut q.1, q.2) := by
          change (innerInputs.map (fun p => (extendSymbolMap νIn p.1, p.2)) ++
            outerRest.map (fun p => (extendSymbolMap νOut p.1, p.2)))[i.1] = _
          rw [List.getElem_append_right hle_map, List.getElem_map]
          simp only [List.length_map]
          rfl
        apply Tensor.entry_congr (congrArg Prod.snd hpair)
        intro k hk₁ hk₂
        simp only [Pos.cast_val, proj_val]
        have hI : (eD.inputs[i]).1 = extendSymbolMap νOut q.1 := congrArg Prod.fst hpair
        have hkV : k < q.1.length := by
          have := hV.lengths_match _ (List.mem_cons_of_mem _ (List.getElem_mem hsub))
          change q.1.length = q.2.shape.length at this
          rw [this]
          exact hk₂
        have hkD : k < (eD.inputs[i]).1.length := by
          rw [hI, extendSymbolMap, List.length_map]; exact hkV
        have hsym : (eD.inputs[i]).1[k]'hkD = νOut (q.1[k]'hkV) := by
          simp only [hI, extendSymbolMap, List.getElem_map]
        exact GlobalPos.val_congr xhat hsym

private theorem eval_congr_eq {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    {e₁ e₂ : EinsumExpr σ R} (heq : e₁ = e₂) (h₁ : e₁.Valid) (h₂ : e₂.Valid) :
    e₁.eval h₁ = e₂.eval h₂ := by
  subst heq
  rfl

/-- **Theorem (General nesting and denesting)** (`main.tex:669-677`, `thm:nesting:general`):
Given a nested `einsum` expression `V` whose inner and outer expressions have disjoint index symbol
sets (per the proof's standing renaming step at `main.tex:761`) and an index symbol map `ν : σ → τ`
respecting the index symbol graph, `V` is semantically equal to the denested expression
`#(ν*(I₁), ..., ν*(I_{m+n}) → ν*(Iᵥ); T₁, ..., T_{m+n})`. -/
theorem general_nesting_denesting {σ τ R : Type*} [DecidableEq σ] [DecidableEq τ]
    [CommSemiring R]
    (innerInputs outerRest : List (List σ × Tensor R)) (Iu Iu' Iv : List σ)
    (hU : (EinsumExpr.mk innerInputs Iu).Valid)
    (hV : (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).Valid)
    (hlen : Iu.length = Iu'.length) (ν : σ → τ)
    (hresp : RespectsIndexSymbolGraph (EinsumExpr.mk innerInputs Iu).usedSymbols
      (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).usedSymbols
      Iu Iu' hlen ν) :
    (EinsumExpr.mk ((Iu', (EinsumExpr.mk innerInputs Iu).eval hU) :: outerRest) Iv).eval hV =
      (EinsumExpr.mk ((innerInputs ++ outerRest).map (fun p => (extendSymbolMap ν p.1, p.2)))
        (extendSymbolMap ν Iv)).eval
        (by
          simpa only [List.map_append] using
            valid_general_denest_pair innerInputs outerRest Iu Iu' Iv hU hV hlen ν ν hresp) :=
  (general_nesting_denesting_pair innerInputs outerRest Iu Iu' Iv hU hV hlen ν ν hresp).trans
    (eval_congr_eq (by simp only [List.map_append]) _ _)

/-- **Necessity of inner/outer symbol disjointness for a single map `ν`** (`main.tex:669-677` vs
`main.tex:761`):
When inner and outer expressions collide on a symbol outside `Iu, Iu'` (here `V = #(λ, 0 → 0;
#(0 → λ; v), w)` with `v = (1, 0)` and `w = (0, 1)` over `ℕ`, where `Iu = Iu' = []` so the index
symbol graph is empty), NO single map `ν : ℕ → τ` produces a denested expression
`#(ν*(I₁), ν*(I₂) → ν*(Iv); v, w)` equal to `V`: the nested expression equals `w = (0, 1)`, whereas
for any `ν`, the denested expression computes the Hadamard product `v ⊙ w = (0, 0)`. -/
theorem general_nesting_denesting_collision_counterexample :
    ∃ (v w : Tensor ℕ)
      (hU : (EinsumExpr.mk [([0], v)] []).Valid)
      (hV : (EinsumExpr.mk [([], (EinsumExpr.mk [([0], v)] []).eval hU), ([0], w)] [0]).Valid),
      (∀ d ∈ v.shape, 0 < d) ∧ (∀ d ∈ w.shape, 0 < d) ∧
      ∀ (τ : Type) [DecidableEq τ] (ν : ℕ → τ)
        (hD : (EinsumExpr.mk [([ν 0], v), ([ν 0], w)] [ν 0]).Valid),
        (EinsumExpr.mk [([], (EinsumExpr.mk [([0], v)] []).eval hU), ([0], w)] [0]).eval hV ≠
          (EinsumExpr.mk [([ν 0], v), ([ν 0], w)] [ν 0]).eval hD := by
  let v : Tensor ℕ := ⟨[2], fun k => if (k ⟨0, Nat.zero_lt_one⟩ : ℕ) = 0 then 1 else 0⟩
  let w : Tensor ℕ := ⟨[2], fun k => if (k ⟨0, Nat.zero_lt_one⟩ : ℕ) = 1 then 1 else 0⟩
  let d : ℕ → ℕ := fun _ => 2
  have hdU : HasAxisLen [([0], v)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · simp at hp
  have hU : (EinsumExpr.mk [([0], v)] []).Valid :=
    EinsumExpr.Valid.of_hasAxisLen hdU (fun _ hs => by simp at hs)
  have hU_shape : ((EinsumExpr.mk [([0], v)] []).eval hU).shape = [] :=
    (EinsumExpr.mk [([0], v)] []).eval_shape_of_hasAxisLen hU hdU
  have hdV : HasAxisLen [([], (EinsumExpr.mk [([0], v)] []).eval hU), ([0], w)] d := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hU_shape
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · simp at hp
  have hV : (EinsumExpr.mk [([], (EinsumExpr.mk [([0], v)] []).eval hU), ([0], w)] [0]).Valid := by
    refine EinsumExpr.Valid.of_hasAxisLen hdV fun s hs => ?_
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨([0], w), List.mem_cons_of_mem _ List.mem_cons_self, by simp⟩
    · simp at hs
  refine ⟨v, w, hU, hV, by decide, by decide, ?_⟩
  intro τ _ ν hD heq
  let eV : EinsumExpr ℕ ℕ := ⟨[([], (EinsumExpr.mk [([0], v)] []).eval hU), ([0], w)], [0]⟩
  let eD : EinsumExpr τ ℕ := ⟨[([ν 0], v), ([ν 0], w)], [ν 0]⟩
  let dτ : τ → ℕ := fun _ => 2
  have hdD : HasAxisLen eD.inputs dτ := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · rfl
    · rcases List.mem_cons.mp hp with rfl | hp
      · rfl
      · simp at hp
  have hV_shape : (eV.eval hV).shape = [2] := eV.eval_shape_of_hasAxisLen hV hdV
  have hD_shape : (eD.eval hD).shape = [2] := eD.eval_shape_of_hasAxisLen hD hdD
  let pos1 : Pos [2] := fun k => ⟨1, by fin_cases k; exact Nat.one_lt_two⟩
  have hval_eq : (eV.eval hV).entry (Pos.cast hV_shape.symm pos1) =
      (eD.eval hD).entry (Pos.cast hD_shape.symm pos1) :=
    Tensor.entry_congr heq (fun k _ _ => by simp only [Pos.cast_val])
  have hD_zero : (eD.eval hD).entry (Pos.cast hD_shape.symm pos1) = 0 := by
    have hD_ent : (eD.eval hD).entry (Pos.cast hD_shape.symm pos1) =
        (eD.evalWith dτ hdD hD.out_subset_usedSymbols).entry pos1 :=
      Tensor.entry_congr (eD.eval_eq_evalWith hD hdD)
        (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos1 rfl)
    rw [hD_ent]
    rw [EinsumExpr.evalWith_entry]
    refine Finset.sum_eq_zero fun xhat hxhat => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxhat
    have hm : ν 0 ∈ eD.usedSymbols := EinsumExpr.mem_usedSymbols.mpr
      ⟨([ν 0], v), List.mem_cons_self, by simp⟩
    have h1 : (xhat ⟨ν 0, hm⟩ : ℕ) = 1 := by
      have h := congrArg (fun p : Pos [2] => (p ⟨0, Nat.zero_lt_one⟩ : ℕ)) hxhat
      exact (GlobalPos.val_congr xhat rfl).trans h
    change ∏ i : Fin 2, _ = 0
    rw [Fin.prod_univ_two]
    have h0len : 0 < eD.inputs.length := by simp [eD]
    have hv0 : (eD.inputs[0]'h0len).2.entry
        (Pos.cast (hdD _ (List.getElem_mem h0len)).symm
          (proj xhat (eD.inputs[0]'h0len).1
            (fun _ hs => eD.mem_usedSymbols_of_getElem ⟨0, h0len⟩ hs))) = 0 := by
      change (if ((Pos.cast _ (proj xhat (eD.inputs[0]'h0len).1 _) : Pos [2])
        ⟨0, Nat.zero_lt_one⟩ : ℕ) = 0 then 1 else 0) = 0
      simp only [Pos.cast_val, proj_val]
      have h0in : 0 < (eD.inputs[0]'h0len).1.length := by simp [eD]
      have hx0 : (xhat ⟨(eD.inputs[0]'h0len).1[0]'h0in,
          eD.mem_usedSymbols_of_getElem ⟨0, h0len⟩ (List.getElem_mem h0in)⟩ : ℕ) = 1 :=
        (GlobalPos.val_congr xhat rfl).trans h1
      rw [hx0]
      rfl
    exact (congrArg (· * _) hv0).trans (zero_mul _)
  have hV_pos : 0 < (eV.eval hV).entry (Pos.cast hV_shape.symm pos1) := by
    have hV_ent : (eV.eval hV).entry (Pos.cast hV_shape.symm pos1) =
        (eV.evalWith d hdV hV.out_subset_usedSymbols).entry pos1 :=
      Tensor.entry_congr (eV.eval_eq_evalWith hV hdV)
        (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr pos1 rfl)
    rw [hV_ent]
    rw [EinsumExpr.evalWith_entry]
    let xv1 : GlobalPos eV.usedSymbols d := fun _ => ⟨1, Nat.one_lt_two⟩
    have hxv1_mem : xv1 ∈ Finset.univ.filter (fun xv : GlobalPos eV.usedSymbols d =>
        proj xv [0] hV.out_subset_usedSymbols = pos1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Pos.eq_of_val_eq
      intro k; fin_cases k; rfl
    have hU_pos : 0 < ((EinsumExpr.mk [([0], v)] []).eval hU).entry
        (Pos.cast hU_shape.symm (proj xv1 [] (fun _ hs => by simp at hs))) := by
      let eU : EinsumExpr ℕ ℕ := ⟨[([0], v)], []⟩
      let xnil : Pos [] := proj xv1 [] (fun _ hs => by simp at hs)
      have hU_ent : (eU.eval hU).entry (Pos.cast hU_shape.symm xnil) =
          (eU.evalWith d hdU hU.out_subset_usedSymbols).entry xnil :=
        Tensor.entry_congr (eU.eval_eq_evalWith hU hdU)
          (fun k _ _ => by simp only [Pos.cast_val]; exact Pos.val_congr xnil rfl)
      change 0 < (eU.eval hU).entry (Pos.cast hU_shape.symm xnil)
      rw [hU_ent]
      rw [EinsumExpr.evalWith_entry]
      let xu0 : GlobalPos eU.usedSymbols d := fun _ => ⟨0, Nat.zero_lt_two⟩
      have hxu0_mem : xu0 ∈ Finset.univ.filter (fun xu : GlobalPos eU.usedSymbols d =>
          proj xu [] hU.out_subset_usedSymbols = xnil) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact funext fun k => Fin.elim0 k
      let gU : GlobalPos eU.usedSymbols d → ℕ := fun xu =>
        ∏ i : Fin eU.inputs.length,
          (eU.inputs[i]).2.entry
            (Pos.cast (hdU _ (List.getElem_mem i.2)).symm
              (proj xu (eU.inputs[i]).1 (fun _ hs => eU.mem_usedSymbols_of_getElem i hs)))
      have hgU : 0 < gU xu0 := by
        change 0 < ∏ i : Fin 1, _
        rw [Fin.prod_univ_one]
        change 0 < v.entry (Pos.cast (hdU ([0], v) List.mem_cons_self).symm
          (proj xu0 [0] (fun _ hs => eU.mem_usedSymbols_of_getElem ⟨0, by simp [eU]⟩ hs)))
        dsimp only [v]
        simp only [Pos.cast_val, proj_val, xu0, ↓reduceIte]
        exact Nat.zero_lt_one
      exact Nat.lt_of_lt_of_le hgU
        (Finset.single_le_sum (f := gU) (fun _ _ => Nat.zero_le _) hxu0_mem)
    let gV : GlobalPos eV.usedSymbols d → ℕ := fun xv =>
      ∏ i : Fin eV.inputs.length,
        (eV.inputs[i]).2.entry
          (Pos.cast (hdV _ (List.getElem_mem i.2)).symm
            (proj xv (eV.inputs[i]).1 (fun _ hs => eV.mem_usedSymbols_of_getElem i hs)))
    have hgV : 0 < gV xv1 := by
      change 0 < ∏ i : Fin 2, _
      rw [Fin.prod_univ_two]
      have h1len : 1 < eV.inputs.length := by simp [eV]
      have hw1 : 0 < (eV.inputs[1]'h1len).2.entry
          (Pos.cast (hdV _ (List.getElem_mem h1len)).symm
            (proj xv1 (eV.inputs[1]'h1len).1
              (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨1, h1len⟩ hs))) := by
        change 0 < w.entry (Pos.cast (hdV ([0], w) (List.mem_cons_of_mem _ List.mem_cons_self)).symm
          (proj xv1 [0] (fun _ hs => eV.mem_usedSymbols_of_getElem ⟨1, h1len⟩ hs)))
        dsimp only [w]
        simp only [Pos.cast_val, proj_val, xv1, ↓reduceIte]
        exact Nat.zero_lt_one
      exact Nat.mul_pos hU_pos hw1
    exact Nat.lt_of_lt_of_le hgV
      (Finset.single_le_sum (f := gV) (fun _ _ => Nat.zero_le _) hxv1_mem)
  omega

end Papers.arxiv_2509_20020
