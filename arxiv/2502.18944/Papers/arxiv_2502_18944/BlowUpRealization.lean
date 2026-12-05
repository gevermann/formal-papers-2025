module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, "Automorphisms and
   quotients of 2-colored quasi best match graphs", arXiv:2502.18944 (v1),
   https://arxiv.org/abs/2502.18944v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18944.EquivalentVertices

import Mathlib.Tactic.FinCases

/-!
# Vertex Blow-Ups and Realization of Twin-Class Symmetric Products

This module formalizes the vertex blow-up constructions (`Construction 4.6` / `ex010125`,
Figures 4–5, `L258-287`) and the realization theorem (`Theorem 4.7` / `th30102024`, `L288-290`) in
Section 4 of Annachiara Korchmaros, "Automorphisms and quotients of 2-colored quasi best match
graphs" (`arXiv:2502.18944v1`), placed in `namespace Papers.arxiv_2502_18944`:

1. **Single-vertex blow-up (`blowUpAt`, `IsTwoQBMG.blowUpAt`)**: duplicating a vertex `s` with an
   identical neighborhood (`sameNeighbor_blowUpAt_inr_inl`) preserves `IsTwoQBMG`.
2. **`Construction 4.6` (`ex010125`, Figures 4–5)**: starting from the 5-vertex 2-qBMG
   `blowUpBaseDigraph`, iterated blow-up produces `blowUpFirstDigraph` (`D[1]`, 6 vertices) and
   `blowUpSecondDigraph` (`D[1][2]`, 7 vertices, 2-qBMG with transpositions `(0 5)` and `(1 6)`),
   whereas simultaneous blow-up `blowUpSimultaneousDigraph` (`D[1,2]`) fails `(N2)` and does not
   make `0` and `5` twins.
3. **Realization theorem (`Theorem 4.7` / `th30102024`)**: for any `k : ℕ` and family of sets
   `X : Fin k → Type u`, there exists a 2-qBMG whose color-preserving automorphism group contains a
   normal subgroup isomorphic to `∀ i : Fin k, Equiv.Perm (X i)` (`exists_twoQBMG_normal_prod_perm`,
   constructed via `realizeTwinClassesDigraph` on the nonempty factors).

## Main declarations

- `Papers.arxiv_2502_18944.blowUpAt`, `Papers.arxiv_2502_18944.sameNeighbor_blowUpAt_inr_inl`,
  `Papers.arxiv_2502_18944.IsTwoQBMG.blowUpAt`
- `Papers.arxiv_2502_18944.blowUpBaseDigraph`,
  `Papers.arxiv_2502_18944.isTwoQBMG_blowUpBaseDigraph`,
  `Papers.arxiv_2502_18944.blowUpFirstDigraph`,
  `Papers.arxiv_2502_18944.isTwoQBMG_blowUpFirstDigraph`,
  `Papers.arxiv_2502_18944.blowUpSecondDigraph`,
  `Papers.arxiv_2502_18944.isTwoQBMG_blowUpSecondDigraph`,
  `Papers.arxiv_2502_18944.blowUpSimultaneousDigraph`,
  `Papers.arxiv_2502_18944.not_isTwoQBMG_blowUpSimultaneousDigraph`
- `Papers.arxiv_2502_18944.realizeTwinClassesDigraph`,
  `Papers.arxiv_2502_18944.isTwoQBMG_realizeTwinClassesDigraph`,
  `Papers.arxiv_2502_18944.realizeTwinClassesDigraphTwinAutEquiv`,
  `Papers.arxiv_2502_18944.exists_twoQBMG_normal_prod_perm`

## Source correspondence (`main_arxiv.tex`)

- `L258-287` (`Construction 4.6`, `ex010125`, Figures 4–5): `blowUpAt`, `IsTwoQBMG.blowUpAt`,
  `blowUpBaseDigraph`, `blowUpFirstDigraph`, `blowUpSecondDigraph`, `blowUpSimultaneousDigraph`.
- `L288-290` (`Theorem 4.7`, `th30102024`): `realizeTwinClassesDigraph`,
  `realizeTwinClassesDigraphTwinAutEquiv`, `exists_twoQBMG_normal_prod_perm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_18944

open Digraph Function

/-! ### 1. Single-Vertex Blow-Up and Construction 4.6 (Figures 4–5) -/

section BlowUp
variable {V : Type*}

/-- Blow-up of a digraph `D` at vertex `s`, adjoining a duplicate vertex `Sum.inr ()` with the
same out- and in-neighbors as `Sum.inl s` (`L258-259`). -/
def blowUpAt (D : Digraph V) (s : V) : Digraph (V ⊕ Unit) where
  Adj
    | .inl u, .inl v => D.Adj u v
    | .inl u, .inr _ => D.Adj u s
    | .inr _, .inl v => D.Adj s v
    | .inr _, .inr _ => False

private instance instDecidableRelBlowUpAt (D : Digraph V) [DecidableRel D.Adj] (s : V) :
    DecidableRel (blowUpAt D s).Adj
  | .inl u, .inl v => inferInstanceAs (Decidable (D.Adj u v))
  | .inl u, .inr _ => inferInstanceAs (Decidable (D.Adj u s))
  | .inr _, .inl v => inferInstanceAs (Decidable (D.Adj s v))
  | .inr _, .inr _ => instDecidableFalse

@[simp] theorem blowUpAt_adj_inl_inl (D : Digraph V) (s u v : V) :
    (blowUpAt D s).Adj (Sum.inl u) (Sum.inl v) ↔ D.Adj u v := .rfl
@[simp] theorem blowUpAt_adj_inl_inr (D : Digraph V) (s u : V) (x : Unit) :
    (blowUpAt D s).Adj (Sum.inl u) (Sum.inr x) ↔ D.Adj u s := .rfl
@[simp] theorem blowUpAt_adj_inr_inl (D : Digraph V) (s v : V) (x : Unit) :
    (blowUpAt D s).Adj (Sum.inr x) (Sum.inl v) ↔ D.Adj s v := .rfl
@[simp] theorem blowUpAt_adj_inr_inr (D : Digraph V) (s : V) (x y : Unit) :
    ¬ (blowUpAt D s).Adj (Sum.inr x) (Sum.inr y) := False.elim

/-- In `blowUpAt D s`, the new vertex `Sum.inr ()` is a twin of `Sum.inl s` whenever `D` is
loopless. -/
theorem sameNeighbor_blowUpAt_inr_inl {D : Digraph V} (hloop : D.IsLoopless) (s : V) :
    (blowUpAt D s).SameNeighbor (Sum.inr ()) (Sum.inl s) := by
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  refine ⟨fun w ↦ ?_, fun u ↦ ?_⟩
  · rcases w with v | ⟨⟩
    · rfl
    · exact iff_of_false (blowUpAt_adj_inr_inr D s () ()) (hloop s)
  · rcases u with v | ⟨⟩
    · rfl
    · exact iff_of_false (blowUpAt_adj_inr_inr D s () ()) (hloop s)

/-- Blowing up a 2-qBMG `(D, U, W)` at a single vertex `s` produces a 2-qBMG (`L287`). -/
theorem IsTwoQBMG.blowUpAt {D : Digraph V} {U W : Set V} (h : IsTwoQBMG D U W) (s : V) :
    let U' : Set (V ⊕ Unit) := (Sum.inl '' U) ∪ {x | x = Sum.inr () ∧ s ∈ U}
    let W' : Set (V ⊕ Unit) := (Sum.inl '' W) ∪ {x | x = Sum.inr () ∧ s ∈ W}
    IsTwoQBMG (Papers.arxiv_2502_18944.blowUpAt D s) U' W' := by
  dsimp only
  let proj : V ⊕ Unit → V := Sum.elim id (fun _ ↦ s)
  have hadj_iff : ∀ a b : V ⊕ Unit,
      (Papers.arxiv_2502_18944.blowUpAt D s).Adj a b ↔ D.Adj (proj a) (proj b) := by
    intro a b
    rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩ <;>
      simp [proj, Papers.arxiv_2502_18944.blowUpAt, h.isLoopless.not_adj_self s]
  have hmemU : ∀ a : V ⊕ Unit,
      a ∈ ((Sum.inl '' U) ∪ {x | x = Sum.inr () ∧ s ∈ U}) ↔ proj a ∈ U := by
    intro a; rcases a with u | ⟨⟩ <;> simp [proj]
  have hmemW : ∀ a : V ⊕ Unit,
      a ∈ ((Sum.inl '' W) ∪ {x | x = Sum.inr () ∧ s ∈ W}) ↔ proj a ∈ W := by
    intro a; rcases a with u | ⟨⟩ <;> simp [proj]
  have hbip : (Papers.arxiv_2502_18944.blowUpAt D s).IsBipartiteWith
      ((Sum.inl '' U) ∪ {x | x = Sum.inr () ∧ s ∈ U})
      ((Sum.inl '' W) ∪ {x | x = Sum.inr () ∧ s ∈ W}) := by
    refine ⟨Set.disjoint_left.mpr fun a haU haW ↦ ?_, ?_, fun a b hab ↦ ?_⟩
    · exact h.isBipartiteWith.not_mem_right_of_mem_left
        ((hmemU a).mp haU) ((hmemW a).mp haW)
    · ext a
      simp only [Set.mem_union, hmemU, hmemW, Set.mem_univ, iff_true]
      exact h.isBipartiteWith.mem_or_mem (proj a)
    · rw [hadj_iff] at hab
      rcases h.isBipartiteWith.mem_of_adj hab with ⟨haU, hbW⟩ | ⟨haW, hbU⟩
      · exact .inl ⟨(hmemU a).mpr haU, (hmemW b).mpr hbW⟩
      · exact .inr ⟨(hmemW a).mpr haW, (hmemU b).mpr hbU⟩
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro a b c d had hbc hcd
    rw [hadj_iff] at had hbc hcd
    rcases h.hasN1 had hbc hcd with hab | hba
    · exact .inl ((hadj_iff a b).mpr hab)
    · exact .inr ((hadj_iff b a).mpr hba)
  · intro a b c d hab hbc hcd
    rw [hadj_iff] at hab hbc hcd
    exact (hadj_iff a d).mpr (h.hasN2 hab hbc hcd)
  · intro a b c hac hbc
    rw [hadj_iff] at hac hbc
    rcases (hasN3_iff_adj.mp h.hasN3) hac hbc with hsub | hsub
    · exact .inl fun x hax ↦ (hadj_iff b x).mpr (hsub (proj x) ((hadj_iff a x).mp hax))
    · exact .inr fun x hbx ↦ (hadj_iff a x).mpr (hsub (proj x) ((hadj_iff b x).mp hbx))

end BlowUp

section Construction46

/-- **Construction 4.6 base graph (`figura100` left, `L262-271`)**: 5-vertex 2-qBMG (`0↔1, 2→1,
2→3, 3→4` in 0-based `Fin 5`). -/
def blowUpBaseDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)

private instance : DecidableRel blowUpBaseDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4)))

/-- `blowUpBaseDigraph` is a 2-qBMG with parts `{0, 2, 4}` and `{1, 3}`. -/
theorem isTwoQBMG_blowUpBaseDigraph : IsTwoQBMG blowUpBaseDigraph {0, 2, 4} {1, 3} := by
  have hbip : blowUpBaseDigraph.IsBipartiteWith {0, 2, 4} {1, 3} :=
    ⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
      by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
        fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> revert hut hvw htw <;> decide
  · intro u v w t huv hvw hwt
    fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> revert huv hvw hwt <;> decide
  · intro u v w huw hvw
    have h02 : ∀ x : Fin 5, blowUpBaseDigraph.Adj 0 x → blowUpBaseDigraph.Adj 2 x := by decide
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      first | exact absurd huw (by decide) | exact absurd hvw (by decide) |
        exact .inl (fun _ h ↦ h) | exact .inl h02 | exact .inr h02

/-- **Construction 4.6 first blow-up (`D[1]`, `figura100` right, `L263-271`)**: blowing up
`blowUpBaseDigraph` at vertex `0` (vertex `1` in 1-based indexing) by adding vertex `5`. -/
def blowUpFirstDigraph : Digraph (Fin 6) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)

private instance : DecidableRel blowUpFirstDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5)))

/-- `blowUpFirstDigraph` is isomorphic to `blowUpAt blowUpBaseDigraph 0` and is a 2-qBMG. -/
theorem isTwoQBMG_blowUpFirstDigraph : IsTwoQBMG blowUpFirstDigraph {0, 2, 4, 5} {1, 3} := by
  let φ : (blowUpAt blowUpBaseDigraph 0).Iso blowUpFirstDigraph :=
    { toFun := fun x ↦ match x with | .inl v => v.castSucc | .inr () => 5
      invFun := fun y ↦ if hy : y.val < 5 then .inl ⟨y.val, hy⟩ else .inr ()
      left_inv := fun x ↦ by
        rcases x with v | ⟨⟩
        · fin_cases v <;> decide
        · change (if hy : (5 : Fin 6).val < 5 then _ else Sum.inr ()) = Sum.inr ()
          simp
      right_inv := fun y ↦ by fin_cases y <;> decide
      map_rel_iff' := fun {a b} ↦ by
        rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inl_inl]
          fin_cases u <;> fin_cases v <;> decide
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inl_inr]
          fin_cases u <;> decide
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inr_inl]
          fin_cases v <;> decide
        · simp [blowUpAt_adj_inr_inr, blowUpFirstDigraph] }
  have h1 := isTwoQBMG_blowUpBaseDigraph.blowUpAt 0
  dsimp only at h1
  have h2 := (isTwoQBMG_iff_of_iso φ).mp h1
  have hU : φ '' ((Sum.inl '' ({0, 2, 4} : Set (Fin 5))) ∪
      {x | x = Sum.inr () ∧ (0 : Fin 5) ∈ ({0, 2, 4} : Set (Fin 5))}) = {0, 2, 4, 5} := by
    ext y; fin_cases y <;> simp [φ]
  have hW : φ '' ((Sum.inl '' ({1, 3} : Set (Fin 5))) ∪
      {x | x = Sum.inr () ∧ (0 : Fin 5) ∈ ({1, 3} : Set (Fin 5))}) = {1, 3} := by
    ext y; fin_cases y <;> simp [φ]
  rwa [hU, hW] at h2

/-- **Construction 4.6 iterated second blow-up (`D[1][2]`, `figura101` left, `L274-283`)**: blowing
up `blowUpFirstDigraph` at vertex `1` (vertex `2` in 1-based indexing) by adding vertex `6`. -/
def blowUpSecondDigraph : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨
    (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 2 ∧ v = 6)

private instance : DecidableRel blowUpSecondDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨
    (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨ (u = 6 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨
    (u = 2 ∧ v = 6)))

/-- `blowUpSecondDigraph` is a 2-qBMG with parts `{0, 2, 4, 5}` and `{1, 3, 6}`, and both
transpositions `(0 5)` and `(1 6)` are color-preserving automorphisms. -/
theorem isTwoQBMG_blowUpSecondDigraph :
    IsTwoQBMG blowUpSecondDigraph {0, 2, 4, 5} {1, 3, 6} ∧
    (∃ σ : blowUpSecondDigraph.colorPreservingAut {0, 2, 4, 5}, σ.1 0 = 5 ∧ σ.1 5 = 0) ∧
    (∃ τ : blowUpSecondDigraph.colorPreservingAut {0, 2, 4, 5}, τ.1 1 = 6 ∧ τ.1 6 = 1) := by
  let φ : (blowUpAt blowUpFirstDigraph 1).Iso blowUpSecondDigraph :=
    { toFun := fun x ↦ match x with | .inl v => v.castSucc | .inr () => 6
      invFun := fun y ↦ if hy : y.val < 6 then .inl ⟨y.val, hy⟩ else .inr ()
      left_inv := fun x ↦ by
        rcases x with v | ⟨⟩
        · fin_cases v <;> decide
        · change (if hy : (6 : Fin 7).val < 6 then _ else Sum.inr ()) = Sum.inr ()
          simp
      right_inv := fun y ↦ by fin_cases y <;> decide
      map_rel_iff' := fun {a b} ↦ by
        rcases a with u | ⟨⟩ <;> rcases b with v | ⟨⟩
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inl_inl]
          fin_cases u <;> fin_cases v <;> decide
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inl_inr]
          fin_cases u <;> decide
        · simp only [Equiv.coe_fn_mk, blowUpAt_adj_inr_inl]
          fin_cases v <;> decide
        · simp [blowUpAt_adj_inr_inr, blowUpSecondDigraph] }
  have h1 := isTwoQBMG_blowUpFirstDigraph.blowUpAt 1
  dsimp only at h1
  have h2 := (isTwoQBMG_iff_of_iso φ).mp h1
  have hU : φ '' ((Sum.inl '' ({0, 2, 4, 5} : Set (Fin 6))) ∪
      {x | x = Sum.inr () ∧ (1 : Fin 6) ∈ ({0, 2, 4, 5} : Set (Fin 6))}) =
      {0, 2, 4, 5} := by
    ext y; fin_cases y <;> simp [φ]
  have hW : φ '' ((Sum.inl '' ({1, 3} : Set (Fin 6))) ∪
      {x | x = Sum.inr () ∧ (1 : Fin 6) ∈ ({1, 3} : Set (Fin 6))}) = {1, 3, 6} := by
    ext y; fin_cases y <;> simp [φ]
  rw [hU, hW] at h2
  let σ : blowUpSecondDigraph.colorPreservingAut {0, 2, 4, 5} :=
    ⟨⟨Equiv.swap 0 5, fun {u v} ↦ by revert u v; decide⟩, fun v ↦ by fin_cases v <;> decide⟩
  let τ : blowUpSecondDigraph.colorPreservingAut {0, 2, 4, 5} :=
    ⟨⟨Equiv.swap 1 6, fun {u v} ↦ by revert u v; decide⟩, fun v ↦ by fin_cases v <;> decide⟩
  exact ⟨h2, ⟨σ, by decide, by decide⟩, ⟨τ, by decide, by decide⟩⟩

/-- **Construction 4.6 simultaneous blow-up (`D[1,2]`, `figura101` right, `L280-284`)**: adding
`5` and `6` simultaneously with edges `E ∪ {[5,1],[1,5],[6,0],[0,6],[2,6]}` (omitting
`[5,6],[6,5]`). -/
def blowUpSimultaneousDigraph : Digraph (Fin 7) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨
    (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨
    (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨ (u = 2 ∧ v = 6)

private instance : DecidableRel blowUpSimultaneousDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 4) ∨ (u = 5 ∧ v = 1) ∨ (u = 1 ∧ v = 5) ∨
    (u = 6 ∧ v = 0) ∨ (u = 0 ∧ v = 6) ∨ (u = 2 ∧ v = 6)))

/-- `blowUpSimultaneousDigraph` is bipartite with parts `{0, 2, 4, 5}` and `{1, 3, 6}`, yet is
neither a 2-qBMG (failing `(N2)` along `5 → 1 → 0 → 6`) nor does it make `0` and `5` twins. -/
theorem not_isTwoQBMG_blowUpSimultaneousDigraph :
    blowUpSimultaneousDigraph.IsBipartiteWith {0, 2, 4, 5} {1, 3, 6} ∧
    ¬ HasN2 blowUpSimultaneousDigraph ∧
    ¬ blowUpSimultaneousDigraph.SameNeighbor 0 5 := by
  refine ⟨⟨Set.disjoint_left.mpr fun v h1 h2 ↦ by fin_cases v <;> simp_all,
    by ext v; fin_cases v <;> simp, fun u v hadj ↦ by
      fin_cases u <;> fin_cases v <;> revert hadj <;> decide⟩, ?_, ?_⟩
  · intro hn2
    exact absurd (hn2 (by decide : blowUpSimultaneousDigraph.Adj 5 1)
      (by decide : blowUpSimultaneousDigraph.Adj 1 0)
      (by decide : blowUpSimultaneousDigraph.Adj 0 6)) (by decide)
  · intro hsame
    have h06 : blowUpSimultaneousDigraph.Adj 0 6 := by decide
    exact absurd ((sameOutNeighbor_iff.mp hsame.sameOutNeighbor 6).mp h06) (by decide)

end Construction46

/-! ### 2. Realization of Prescribed Twin-Class Symmetric Products (Theorem 4.7) -/

section Realization

/-- Bipartite digraph on `(Σ i : Fin k, X i) ⊕ Fin k` in which `Sum.inl ⟨i, x⟩` has out-neighbors
`{Sum.inr j | i ≤ j}` and no incoming arcs (`Theorem th30102024`, `L288-290`). -/
def realizeTwinClassesDigraph (k : ℕ) (X : Fin k → Type*) :
    Digraph ((Σ i : Fin k, X i) ⊕ Fin k) where
  Adj
    | .inl p, .inr j => p.1 ≤ j
    | _, _ => False

@[simp] theorem realizeTwinClassesDigraph_adj_inl_inr (k : ℕ) (X : Fin k → Type*)
    (p : Σ i : Fin k, X i) (j : Fin k) :
    (realizeTwinClassesDigraph k X).Adj (Sum.inl p) (Sum.inr j) ↔ p.1 ≤ j := .rfl
@[simp] theorem realizeTwinClassesDigraph_adj_inl_inl (k : ℕ) (X : Fin k → Type*)
    (p q : Σ i : Fin k, X i) :
    ¬ (realizeTwinClassesDigraph k X).Adj (Sum.inl p) (Sum.inl q) := False.elim
@[simp] theorem realizeTwinClassesDigraph_adj_inr_inl (k : ℕ) (X : Fin k → Type*)
    (j : Fin k) (p : Σ i : Fin k, X i) :
    ¬ (realizeTwinClassesDigraph k X).Adj (Sum.inr j) (Sum.inl p) := False.elim
@[simp] theorem realizeTwinClassesDigraph_adj_inr_inr (k : ℕ) (X : Fin k → Type*)
    (i j : Fin k) :
    ¬ (realizeTwinClassesDigraph k X).Adj (Sum.inr i) (Sum.inr j) := False.elim

/-- `realizeTwinClassesDigraph k X` is a 2-qBMG with parts `(Set.range Sum.inl, Set.range Sum.inr)`.
-/
theorem isTwoQBMG_realizeTwinClassesDigraph (k : ℕ) (X : Fin k → Type*) :
    IsTwoQBMG (realizeTwinClassesDigraph k X) (Set.range Sum.inl) (Set.range Sum.inr) := by
  have hbip : (realizeTwinClassesDigraph k X).IsBipartiteWith
      (Set.range Sum.inl) (Set.range Sum.inr) :=
    ⟨Set.disjoint_left.mpr fun _ ⟨p, hp⟩ ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hp.trans hj.symm),
      by ext x; rcases x with p | j <;> simp,
      fun u v hadj ↦ by
        rcases u with p | i <;> rcases v with q | j <;> simp at hadj
        exact .inl ⟨⟨p, rfl⟩, ⟨j, rfl⟩⟩⟩
  refine ⟨hbip, hbip.isLoopless, ?_, ?_, hasN3_iff_adj.mpr ?_⟩
  · intro u v w t hut hvw htw
    rcases t with p | i <;> rcases w with q | j <;> simp at htw
    rcases u with r | l <;> simp at hut
  · intro u v w t huv hvw hwt
    rcases v with p | i <;> rcases w with q | j <;> simp at hvw
    rcases t with r | l <;> simp at hwt
  · intro u v w huw hvw
    rcases u with p | i <;> rcases w with _ | j <;> simp at huw
    rcases v with q | i' <;> simp at hvw
    rcases le_total p.1 q.1 with hpq | hqp
    · right; intro x hx
      rcases x with r | l <;> simp only [realizeTwinClassesDigraph_adj_inl_inr,
        realizeTwinClassesDigraph_adj_inl_inl] at hx ⊢
      exact le_trans hpq hx
    · left; intro x hx
      rcases x with r | l <;> simp only [realizeTwinClassesDigraph_adj_inl_inr,
        realizeTwinClassesDigraph_adj_inl_inl] at hx ⊢
      exact le_trans hqp hx

/-- Exact characterization of twin equivalence in `realizeTwinClassesDigraph k X` when each
`X i` is nonempty. -/
theorem sameNeighbor_realizeTwinClassesDigraph_iff {k : ℕ} {X : Fin k → Type*}
    [∀ i, Nonempty (X i)] (u v : (Σ i : Fin k, X i) ⊕ Fin k) :
    (realizeTwinClassesDigraph k X).SameNeighbor u v ↔
      (∃ (i : Fin k) (x y : X i), u = Sum.inl ⟨i, x⟩ ∧ v = Sum.inl ⟨i, y⟩) ∨
      (∃ j : Fin k, u = Sum.inr j ∧ v = Sum.inr j) := by
  rw [sameNeighbor_iff, sameOutNeighbor_iff, sameInNeighbor_iff]
  rcases u with ⟨i₁, x₁⟩ | j₁ <;> rcases v with ⟨i₂, x₂⟩ | j₂
  · constructor
    · rintro ⟨hout, _⟩
      have h12 : i₁ ≤ i₂ := (hout (Sum.inr i₂)).mpr le_rfl
      have h21 : i₂ ≤ i₁ := (hout (Sum.inr i₁)).mp le_rfl
      obtain rfl : i₁ = i₂ := le_antisymm h12 h21
      exact .inl ⟨i₁, x₁, x₂, rfl, rfl⟩
    · rintro (⟨i, x, y, h1, h2⟩ | ⟨j, h1, _⟩)
      · obtain ⟨rfl, _⟩ := Sigma.mk.inj (Sum.inl.inj h1)
        obtain ⟨hi, _⟩ := Sigma.mk.inj (Sum.inl.inj h2)
        subst hi
        exact ⟨fun w ↦ by rcases w with p | j <;> simp, fun w ↦ by rcases w with p | j <;> simp⟩
      · exact absurd h1 Sum.inl_ne_inr
  · constructor
    · rintro ⟨hout, _⟩
      exact absurd ((hout (Sum.inr i₁)).mp le_rfl) (by simp)
    · rintro (⟨_, _, _, _, h2⟩ | ⟨_, h1, _⟩)
      · exact absurd h2 Sum.inr_ne_inl
      · exact absurd h1 Sum.inl_ne_inr
  · constructor
    · rintro ⟨hout, _⟩
      exact absurd ((hout (Sum.inr i₂)).mpr le_rfl) (by simp)
    · rintro (⟨_, _, _, h1, _⟩ | ⟨_, _, h2⟩)
      · exact absurd h1 Sum.inr_ne_inl
      · exact absurd h2 Sum.inl_ne_inr
  · constructor
    · rintro ⟨_, hin⟩
      obtain ⟨x₁⟩ := ‹∀ i, Nonempty (X i)› j₁
      obtain ⟨x₂⟩ := ‹∀ i, Nonempty (X i)› j₂
      have h12 : j₁ ≤ j₂ := (hin (Sum.inl ⟨j₁, x₁⟩)).mp le_rfl
      have h21 : j₂ ≤ j₁ := (hin (Sum.inl ⟨j₂, x₂⟩)).mpr le_rfl
      obtain rfl : j₁ = j₂ := le_antisymm h12 h21
      exact .inr ⟨j₁, rfl, rfl⟩
    · rintro (⟨_, _, _, h1, _⟩ | ⟨j, h1, h2⟩)
      · exact absurd h1 Sum.inr_ne_inl
      · obtain rfl := Sum.inr.inj h1
        obtain rfl := Sum.inr.inj h2
        exact ⟨fun _ ↦ .rfl, fun _ ↦ .rfl⟩

lemma realizeTwinClassesDigraph_twin_inl {k : ℕ} {X : Fin k → Type*}
    [∀ i, Nonempty (X i)] (σ : (realizeTwinClassesDigraph k X).twinAutSubgroup)
    (i : Fin k) (x : X i) :
    ∃ y : X i, σ.1 (Sum.inl ⟨i, x⟩) = Sum.inl ⟨i, y⟩ := by
  rcases (sameNeighbor_realizeTwinClassesDigraph_iff (σ.1 (Sum.inl ⟨i, x⟩))
    (Sum.inl ⟨i, x⟩)).mp (σ.2 (Sum.inl ⟨i, x⟩)) with ⟨i', y, _, h1, h2⟩ | ⟨_, _, h2⟩
  · obtain ⟨rfl, _⟩ := Sigma.mk.inj (Sum.inl.inj h2)
    exact ⟨y, h1⟩
  · exact absurd h2 Sum.inr_ne_inl.symm

lemma realizeTwinClassesDigraph_twin_inr {k : ℕ} {X : Fin k → Type*}
    [∀ i, Nonempty (X i)] (σ : (realizeTwinClassesDigraph k X).twinAutSubgroup) (j : Fin k) :
    σ.1 (Sum.inr j) = Sum.inr j := by
  rcases (sameNeighbor_realizeTwinClassesDigraph_iff (σ.1 (Sum.inr j))
    (Sum.inr j)).mp (σ.2 (Sum.inr j)) with ⟨_, _, _, _, h2⟩ | ⟨j', h1, h2⟩
  · exact absurd h2 Sum.inl_ne_inr.symm
  · obtain rfl := Sum.inr.inj h2
    exact h1

/-- The twin automorphism subgroup of `realizeTwinClassesDigraph k X` is canonically isomorphic to
`∀ i : Fin k, Equiv.Perm (X i)`. -/
noncomputable def realizeTwinClassesDigraphTwinAutEquiv (k : ℕ) (X : Fin k → Type*)
    [∀ i, Nonempty (X i)] :
    (realizeTwinClassesDigraph k X).twinAutSubgroup ≃* ∀ i : Fin k, Equiv.Perm (X i) where
  toFun σ i :=
    { toFun := fun x ↦ Classical.choose (realizeTwinClassesDigraph_twin_inl σ i x)
      invFun := fun x ↦ Classical.choose (realizeTwinClassesDigraph_twin_inl σ⁻¹ i x)
      left_inv := fun x ↦ by
        have h1 := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ i x)
        have h2 := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ⁻¹ i
          (Classical.choose (realizeTwinClassesDigraph_twin_inl σ i x)))
        have hinv : σ⁻¹.1 (σ.1 (Sum.inl ⟨i, x⟩)) = Sum.inl ⟨i, x⟩ := by
          change (σ⁻¹ * σ).1 (Sum.inl ⟨i, x⟩) = _; simp
        have h1' : (Sum.inl ⟨i, x⟩ : (Σ j : Fin k, X j) ⊕ Fin k) =
            σ⁻¹.1 (Sum.inl ⟨i, Classical.choose (realizeTwinClassesDigraph_twin_inl σ i x)⟩) :=
          hinv.symm.trans (congrArg σ⁻¹.1 h1)
        have h2' : (Sum.inl ⟨i, x⟩ : (Σ j : Fin k, X j) ⊕ Fin k) =
            Sum.inl ⟨i, Classical.choose (realizeTwinClassesDigraph_twin_inl σ⁻¹ i
              (Classical.choose (realizeTwinClassesDigraph_twin_inl σ i x)))⟩ :=
          h1'.trans h2
        exact (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h2')).2).symm
      right_inv := fun x ↦ by
        have h1 := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ⁻¹ i x)
        have h2 := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ i
          (Classical.choose (realizeTwinClassesDigraph_twin_inl σ⁻¹ i x)))
        have hinv : σ.1 (σ⁻¹.1 (Sum.inl ⟨i, x⟩)) = Sum.inl ⟨i, x⟩ := by
          change (σ * σ⁻¹).1 (Sum.inl ⟨i, x⟩) = _; simp
        have h1' : (Sum.inl ⟨i, x⟩ : (Σ j : Fin k, X j) ⊕ Fin k) =
            σ.1 (Sum.inl ⟨i,
              Classical.choose (realizeTwinClassesDigraph_twin_inl σ⁻¹ i x)⟩) :=
          hinv.symm.trans (congrArg σ.1 h1)
        have h2' : (Sum.inl ⟨i, x⟩ : (Σ j : Fin k, X j) ⊕ Fin k) =
            Sum.inl ⟨i, Classical.choose (realizeTwinClassesDigraph_twin_inl σ i
              (Classical.choose (realizeTwinClassesDigraph_twin_inl σ⁻¹ i x)))⟩ :=
          h1'.trans h2
        exact (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h2')).2).symm }
  invFun f :=
    ⟨{ toEquiv := Equiv.sumCongr (Equiv.sigmaCongrRight f) (Equiv.refl (Fin k))
       map_rel_iff' := fun {u v} ↦ by
         rcases u with ⟨i, x⟩ | i <;> rcases v with ⟨j, y⟩ | j <;> simp },
     fun u ↦ by
       rcases u with ⟨i, x⟩ | j
       · exact (sameNeighbor_realizeTwinClassesDigraph_iff _ _).mpr
           (.inl ⟨i, f i x, x, rfl, rfl⟩)
       · exact SameNeighbor.refl _ _⟩
  left_inv σ := by
    apply Subtype.ext; ext u; rcases u with ⟨i, x⟩ | j
    · exact (Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ i x)).symm
    · exact (realizeTwinClassesDigraph_twin_inr σ j).symm
  right_inv f := funext fun i ↦ Equiv.ext fun x ↦ by
    have h1 := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl
      ⟨{ toEquiv := Equiv.sumCongr (Equiv.sigmaCongrRight f) (Equiv.refl (Fin k))
         map_rel_iff' := fun {u v} ↦ by
           rcases u with ⟨a, b⟩ | a <;> rcases v with ⟨c, d⟩ | c <;> simp },
       fun u ↦ by
         rcases u with ⟨a, b⟩ | c
         · exact (sameNeighbor_realizeTwinClassesDigraph_iff _ _).mpr
             (.inl ⟨a, f a b, b, rfl, rfl⟩)
         · exact SameNeighbor.refl _ _⟩ i x)
    exact (eq_of_heq (Sigma.mk.inj (Sum.inl.inj h1)).2).symm
  map_mul' σ τ := funext fun i ↦ Equiv.ext fun x ↦ by
    have hmul := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl (σ * τ) i x)
    have hτ := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl τ i x)
    have hσ := Classical.choose_spec (realizeTwinClassesDigraph_twin_inl σ i
      (Classical.choose (realizeTwinClassesDigraph_twin_inl τ i x)))
    have hstep : (σ * τ).1 (Sum.inl ⟨i, x⟩) =
        Sum.inl ⟨i, Classical.choose (realizeTwinClassesDigraph_twin_inl σ i
          (Classical.choose (realizeTwinClassesDigraph_twin_inl τ i x)))⟩ :=
      (congrArg σ.1 hτ).trans hσ
    have heq := hmul.symm.trans hstep
    exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj heq)).2

/-- **Theorem 4.7 (`th30102024`, `L288-290`)**: for any `k : ℕ` and family of sets
`X : Fin k → Type u`, there exists a 2-qBMG `(D, U, W)` whose color-preserving automorphism
group `D.colorPreservingAut U` contains a normal subgroup isomorphic to
`∀ i : Fin k, Equiv.Perm (X i)`. -/
theorem exists_twoQBMG_normal_prod_perm.{u} (k : ℕ) (X : Fin k → Type u) :
    ∃ (V : Type u) (D : Digraph V) (U W : Set V) (Γ : Subgroup (D.Iso D)),
      Γ ≤ D.colorPreservingAut U ∧
      IsTwoQBMG D U W ∧
      (Γ.subgroupOf (D.colorPreservingAut U)).Normal ∧
      Nonempty (Γ ≃* ∀ i : Fin k, Equiv.Perm (X i)) := by
  classical
  let X' : Fin k → Type u := fun i ↦ if Nonempty (X i) then X i else ULift.{u} Unit
  have : ∀ i, Nonempty (X' i) := fun i ↦ by
    by_cases h : Nonempty (X i)
    · simp [X', h]
    · simp only [X', h, ↓reduceIte]
      exact ⟨ULift.up ()⟩
  let D := realizeTwinClassesDigraph k X'
  let U : Set ((Σ i : Fin k, X' i) ⊕ Fin k) := Set.range Sum.inl
  let W : Set ((Σ i : Fin k, X' i) ⊕ Fin k) := Set.range Sum.inr
  have hle : D.twinAutSubgroup ≤ D.colorPreservingAut U := by
    intro σ hσ v
    rcases (sameNeighbor_realizeTwinClassesDigraph_iff (σ v) v).mp (hσ v) with
      ⟨i, x, y, h1, h2⟩ | ⟨j, h1, h2⟩
    · simp only [U, Set.mem_range]; rw [h1, h2]
      exact ⟨fun _ ↦ ⟨⟨i, y⟩, rfl⟩, fun _ ↦ ⟨⟨i, x⟩, rfl⟩⟩
    · simp only [U, Set.mem_range]; rw [h1, h2]
  let permIso (i : Fin k) : Equiv.Perm (X' i) ≃* Equiv.Perm (X i) :=
    if h : Nonempty (X i) then
      have hX : X' i = X i := by simp [X', h]
      { toEquiv := Equiv.permCongr (Equiv.cast hX)
        map_mul' := fun a b ↦ Equiv.ext fun x ↦ by simp [Equiv.Perm.mul_apply] }
    else
      have hX : X' i = ULift.{u} Unit := by simp [X', h]
      have hsub : Subsingleton (X' i) :=
        ⟨fun a b ↦ (Equiv.cast hX).injective (Subsingleton.elim _ _)⟩
      { toFun := fun _ ↦ 1
        invFun := fun _ ↦ 1
        left_inv := fun _ ↦ Equiv.ext fun x ↦ hsub.elim _ _
        right_inv := fun _ ↦ Equiv.ext fun x ↦ absurd ⟨x⟩ h
        map_mul' := fun _ _ ↦ (mul_one 1).symm }
  let prodIso : (∀ i : Fin k, Equiv.Perm (X' i)) ≃* (∀ i : Fin k, Equiv.Perm (X i)) :=
    { toFun := fun f i ↦ permIso i (f i)
      invFun := fun g i ↦ (permIso i).symm (g i)
      left_inv := fun f ↦ funext fun i ↦ (permIso i).symm_apply_apply (f i)
      right_inv := fun g ↦ funext fun i ↦ (permIso i).apply_symm_apply (g i)
      map_mul' := fun f g ↦ funext fun i ↦ (permIso i).map_mul (f i) (g i) }
  exact ⟨(Σ i : Fin k, X' i) ⊕ Fin k, D, U, W, D.twinAutSubgroup, hle,
    isTwoQBMG_realizeTwinClassesDigraph k X',
    D.normal_twinAutSubgroup.subgroupOf (D.colorPreservingAut U),
    ⟨(realizeTwinClassesDigraphTwinAutEquiv k X').trans prodIso⟩⟩

end Realization

end Papers.arxiv_2502_18944
