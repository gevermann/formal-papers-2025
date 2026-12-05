module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeSATThree
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2510_18584.Complexity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD

/-!
# NP-Completeness of Vertex Cover on Graphs of Maximum Degree at Most 3

This module formalizes the polynomial-time reduction from `Cslib.Complexity.ThreeSATThree` to
`VertexCoverMaxDeg 3` (Vertex Cover on graphs of maximum degree at most 3, invoked as the starting
problem of Section 3 / Theorem 4 in `arXiv:2510.18584`, `main.tex:718-720`).

Each variable of a width-3, occurrence-3 CNF formula is encoded by a 6-cycle whose two minimum
vertex covers of size 3 correspond to truth assignments; each clause of length `L ∈ {1, 2, 3}` is
encoded by an `L`-clique requiring at least `L - 1` cover vertices; and each literal occurrence
connects its clause vertex to a distinct polarity-matching vertex of its variable's 6-cycle.

## Main definitions

* `Papers.arxiv_2510_18584.VertexCoverMaxDeg`: Vertex Cover restricted to graphs of maximum
  degree at most `Δ`.
* `Papers.arxiv_2510_18584.threeSATThreeToVC3`: executable polynomial-time reduction from
  `Cslib.Complexity.ThreeSATThree` to `VertexCoverMaxDeg 3`.

## Main results

* `Papers.arxiv_2510_18584.VertexCoverMaxDeg.mem_NP`: `VertexCoverMaxDeg Δ ∈ NP`.
* `Papers.arxiv_2510_18584.threeSATThreeToVC3_mem_iff`: exact equivalence of `ThreeSATThree` and
  `VertexCoverMaxDeg 3` under `threeSATThreeToVC3`.
* `Papers.arxiv_2510_18584.computableInPolyTime_threeSATThreeToVC3`: polynomial-time
  computability of `threeSATThreeToVC3`.
* `Papers.arxiv_2510_18584.VertexCoverMaxDeg3_npHard`,
  `Papers.arxiv_2510_18584.VertexCoverMaxDeg3_npComplete`: NP-completeness of Vertex Cover on
  graphs of maximum degree at most 3.

## References

* M. R. Garey, D. S. Johnson, L. Stockmeyer, *Some simplified NP-complete graph problems*,
  Theoretical Computer Science **1** (1976), 237–267.
* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2026).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph
open Cslib.Complexity
open Cslib.Logic.PL
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Bounded-degree Vertex Cover and `NP` membership -/

/-- **Vertex Cover** restricted to graphs of maximum degree at most `Δ`. -/
def VertexCoverMaxDeg (Δ : ℕ) : Set VertexCoverInstance :=
  {x | x ∈ VertexCover ∧ x.graph.induced.maxDegree ≤ Δ}

theorem mem_VertexCoverMaxDeg_iff {Δ : ℕ} {x : VertexCoverInstance} :
    x ∈ VertexCoverMaxDeg Δ ↔ x ∈ VertexCover ∧ x.graph.induced.maxDegree ≤ Δ := by rfl

/-- `VertexCoverMaxDeg Δ` belongs to `NP` for every `Δ : ℕ`. -/
theorem VertexCoverMaxDeg.mem_NP (Δ : ℕ) :
    VertexCoverMaxDeg Δ ∈ NP encVertexCoverInstance := by
  refine ⟨Polynomial.X,
    fun p => VertexCover.verifier p && maxDegreeLeBool Δ p.1.graph,
    bool_and' VertexCover.computableInPolyTime_verifier
      ((computableInPolyTime_maxDegreeLeBool Δ).comp
        (encVertexCoverInstance_graph_polyTime (fst encVertexCoverInstance encBits))),
    fun x => ?_⟩
  have hv := VertexCover.isVerifier x
  change x ∈ VertexCover ↔
    ∃ w : List Bool, w.length = Polynomial.X.eval (encVertexCoverInstance x).length ∧
      VertexCover.verifier (x, w) = true at hv
  change (x ∈ VertexCover ∧ x.graph.induced.maxDegree ≤ Δ) ↔
    ∃ w : List Bool, w.length = Polynomial.X.eval (encVertexCoverInstance x).length ∧
      (VertexCover.verifier (x, w) && maxDegreeLeBool Δ x.graph) = true
  simp only [Bool.and_eq_true, maxDegreeLeBool_eq_true_iff]
  constructor
  · rintro ⟨hx, hdeg⟩
    obtain ⟨w, hw, hvw⟩ := hv.mp hx
    exact ⟨w, hw, hvw, hdeg⟩
  · rintro ⟨w, hw, hvw, hdeg⟩
    exact ⟨hv.mpr ⟨w, hw, hvw⟩, hdeg⟩

/-! ### Reduction `ThreeSATThree → VertexCoverMaxDeg 3` -/

/-- Check that `φ` has non-empty clauses of length `≤ 3` and every variable occurs `≤ 3` times. -/
def isThreeSATThreeShape (φ : CNF ℕ) : Bool :=
  φ.all (fun c => !c.isEmpty && decide (c.length ≤ 3)) &&
  φ.vars.all (fun v => decide ((φ.vars.filter (· == v)).length ≤ 3))

/-- First index of `v` in `l` (or `0` if absent). -/
def lookupIdx (l : List ℕ) (v : ℕ) : ℕ :=
  (((l.zipIdx).find? (fun p => p.1 == v)).getD (0, 0)).2

/-- Number of occurrences of variable `v` strictly preceding position `(ci, li)` in `φ`. -/
def occIdx (φ : CNF ℕ) (ci li v : ℕ) : ℕ :=
  ((CNF.vars (φ.take ci)).filter (· == v)).length +
  ((((φ.getD ci []).take li).map Prod.fst).filter (· == v)).length

/-- Variable 6-cycle edges for `m` variables. -/
def varCycleEdges (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range m).map fun vi =>
    ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] : List (ℕ × ℕ)).map fun p =>
      (6 * vi + p.1, 6 * vi + p.2)).flatten

/-- Clause clique edges for all clauses of `φ`. -/
def clauseCliqueEdges (m : ℕ) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  ((List.range φ.length).map fun ci =>
    let L := (φ.getD ci []).length
    ((List.range L).map fun a =>
      ((List.range L).filter fun b => decide (a < b)).map fun b =>
        (6 * m + 3 * ci + a, 6 * m + 3 * ci + b)).flatten).flatten

/-- Cross-edges linking each literal position `(ci, li)` to its unique variable-cycle slot. -/
def crossEdges (m : ℕ) (vs : List ℕ) (φ : CNF ℕ) : List (ℕ × ℕ) :=
  ((List.range φ.length).map fun ci =>
    let c := φ.getD ci []
    (List.range c.length).map fun li =>
      let lit := c.getD li (0, false)
      (6 * m + 3 * ci + li,
        6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + if lit.2 then 0 else 1)).flatten

/-- Executable polynomial-time reduction from `ThreeSATThree` to `VertexCoverMaxDeg 3`. -/
def threeSATThreeToVC3 (φ : CNF ℕ) : VertexCoverInstance :=
  if isThreeSATThreeShape φ then
    let vs := φ.distinctVars
    let m := vs.length
    let verts := List.range (6 * m + 3 * φ.length)
    let edges := varCycleEdges m ++ clauseCliqueEdges m φ ++ crossEdges m vs φ
    let k := 3 * m + (φ.map fun c => c.length - 1).sum
    ⟨⟨verts, edges⟩, k⟩
  else
    ⟨⟨[0, 1], [(0, 1)]⟩, 0⟩

/-! ### Helper lemmas on `lookupIdx`, `occIdx`, and 6-cycle covers -/

private theorem isThreeSATThreeShape_eq_true_iff (φ : CNF ℕ) :
    isThreeSATThreeShape φ = true ↔
      (∀ c ∈ φ, c ≠ [] ∧ c.length ≤ 3) ∧ (∀ v, φ.vars.count v ≤ 3) := by
  simp only [isThreeSATThreeShape, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun v => ?_⟩
    by_cases hmem : v ∈ φ.vars
    · have := hv v hmem
      rwa [← List.count_eq_length_filter] at this
    · rw [List.count_eq_zero_of_not_mem hmem]; omega
  · rintro ⟨hc, hv⟩
    refine ⟨hc, fun v _ => ?_⟩
    rw [← List.count_eq_length_filter]
    exact hv v

private theorem lookupIdx_spec {l : List ℕ} (_hnd : l.Nodup) {v : ℕ} (hv : v ∈ l) :
    ∃ hlt : lookupIdx l v < l.length, l[lookupIdx l v]'hlt = v := by
  unfold lookupIdx
  cases hfind : (l.zipIdx).find? (fun p => p.1 == v) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_iff_getElem]
      exact ⟨i, by simpa using hi, by simp⟩
    have := hnone (l[i], i) hmem
    simp at this
  | some p =>
    have hmem : p ∈ l.zipIdx := List.mem_of_find?_eq_some hfind
    have hp : (p.1 == v) = true := List.find?_some (p := fun q : ℕ × ℕ => q.1 == v) hfind
    have hpv : p.1 = v := beq_iff_eq.mp hp
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at heq
    have hp2 : p.2 = i := by rw [← heq]
    have hp1 : l[i] = p.1 := by rw [← heq]
    simp only [Option.getD_some, hp2]
    exact ⟨hi, hp1.trans hpv⟩

private theorem lookupIdx_eq_of_getElem {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    lookupIdx l l[i] = i := by
  obtain ⟨hlt, heq⟩ := lookupIdx_spec hnd (List.getElem_mem hi)
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

private theorem list_split_at {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l = l.take i ++ l[i] :: l.drop (i + 1) := by
  conv_lhs => rw [← List.take_append_drop i l]
  rw [List.drop_eq_getElem_cons hi]

private theorem vars_take_append (φ : CNF ℕ) {ci : ℕ} (hci : ci < φ.length) :
    CNF.vars (φ.take (ci + 1)) = CNF.vars (φ.take ci) ++ (φ[ci]).map Prod.fst := by
  rw [CNF.vars, CNF.vars, List.take_succ_eq_append_getElem hci, List.flatten_append,
    List.map_append]
  simp

private theorem occIdx_lt_count (φ : CNF ℕ) {ci li : ℕ}
    (hci : ci < φ.length) (hli : li < (φ[ci]).length) :
    occIdx φ ci li (φ[ci][li]).1 < φ.vars.count (φ[ci][li]).1 := by
  unfold occIdx
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter]
  have hget : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci]
  rw [hget]
  have h1 : φ = φ.take ci ++ φ[ci] :: φ.drop (ci + 1) := list_split_at φ hci
  have h2 : φ[ci] = (φ[ci]).take li ++ (φ[ci][li]) :: (φ[ci]).drop (li + 1) :=
    list_split_at (φ[ci]) hli
  have h2m : (φ[ci]).map Prod.fst =
      ((φ[ci]).take li).map Prod.fst ++ (φ[ci][li]).1 :: ((φ[ci]).drop (li + 1)).map Prod.fst := by
    conv_lhs => rw [h2]
    simp only [List.map_append, List.map_cons]
  have hvars : φ.vars = CNF.vars (φ.take ci) ++ ((φ[ci]).take li).map Prod.fst ++
      (φ[ci][li]).1 :: (((φ[ci]).drop (li + 1)).map Prod.fst ++ CNF.vars (φ.drop (ci + 1))) := by
    conv_lhs => rw [h1]
    simp only [CNF.vars, List.flatten_append, List.flatten_cons, List.map_append]
    rw [h2m]
    simp only [List.append_assoc, List.cons_append]
  rw [hvars, List.count_append, List.count_append, List.count_cons_self]
  omega

private theorem occIdx_strict_mono (φ : CNF ℕ) {c₁ l₁ c₂ l₂ : ℕ}
    (hc₁ : c₁ < φ.length) (hl₁ : l₁ < (φ[c₁]).length)
    (hc₂ : c₂ < φ.length) (hl₂ : l₂ < (φ[c₂]).length)
    (hv : (φ[c₁][l₁]).1 = (φ[c₂][l₂]).1)
    (hlex : c₁ < c₂ ∨ (c₁ = c₂ ∧ l₁ < l₂)) :
    occIdx φ c₁ l₁ (φ[c₁][l₁]).1 < occIdx φ c₂ l₂ (φ[c₂][l₂]).1 := by
  rw [← hv]
  unfold occIdx
  rw [← List.count_eq_length_filter, ← List.count_eq_length_filter,
    ← List.count_eq_length_filter, ← List.count_eq_length_filter]
  have hg₁ : φ.getD c₁ [] = φ[c₁] := by simp [List.getD_eq_getElem?_getD, hc₁]
  have hg₂ : φ.getD c₂ [] = φ[c₂] := by simp [List.getD_eq_getElem?_getD, hc₂]
  rw [hg₁, hg₂]
  rcases hlex with hlt | ⟨rfl, hlt⟩
  · have htake : φ.take c₂ = φ.take (c₁ + 1) ++ (φ.take c₂).drop (c₁ + 1) := by
      have hsub : (φ.take c₂).take (c₁ + 1) = φ.take (c₁ + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      conv_lhs => rw [← List.take_append_drop (c₁ + 1) (φ.take c₂), hsub]
    have hvars : CNF.vars (φ.take c₂) =
        CNF.vars (φ.take c₁) ++ (φ[c₁]).map Prod.fst ++
          CNF.vars ((φ.take c₂).drop (c₁ + 1)) := by
      conv_lhs => rw [htake]
      rw [CNF.vars, List.flatten_append, List.map_append]
      change CNF.vars (φ.take (c₁ + 1)) ++ CNF.vars ((φ.take c₂).drop (c₁ + 1)) = _
      rw [vars_take_append φ hc₁]
    have hcnt : ∀ (cl : Clause ℕ) (li : ℕ) (hli : li < cl.length) (w : ℕ),
        w = (cl[li]).1 →
        (cl.map Prod.fst).count w =
          ((cl.take li).map Prod.fst).count w + 1 +
            ((cl.drop (li + 1)).map Prod.fst).count w := by
      intro cl li hli w hw
      have hsp := list_split_at cl hli
      conv_lhs => rw [hsp]
      simp only [List.map_append, List.map_cons, List.count_append, ← hw, List.count_cons_self]
      omega
    have hcnt1 := hcnt (φ[c₁]) l₁ hl₁ (φ[c₁][l₁]).1 rfl
    rw [hvars, List.count_append, List.count_append, hcnt1]
    omega
  · have htake : (φ[c₁]).take l₂ =
        (φ[c₁]).take l₁ ++ (φ[c₁][l₁]) :: ((φ[c₁]).take l₂).drop (l₁ + 1) := by
      have h1 : ((φ[c₁]).take l₂).take l₁ = (φ[c₁]).take l₁ := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hlt' : l₁ < ((φ[c₁]).take l₂).length := by rw [List.length_take]; omega
      have h2 : ((φ[c₁]).take l₂).drop l₁ =
          ((φ[c₁]).take l₂)[l₁]'hlt' :: ((φ[c₁]).take l₂).drop (l₁ + 1) :=
        List.drop_eq_getElem_cons hlt'
      conv_lhs => rw [← List.take_append_drop l₁ ((φ[c₁]).take l₂), h1, h2]
      simp [List.getElem_take]
    rw [htake, List.map_append, List.map_cons, List.count_append, List.count_cons_self]
    omega

private theorem occIdx_inj (φ : CNF ℕ) {c₁ l₁ c₂ l₂ : ℕ}
    (hc₁ : c₁ < φ.length) (hl₁ : l₁ < (φ[c₁]).length)
    (hc₂ : c₂ < φ.length) (hl₂ : l₂ < (φ[c₂]).length)
    (hv : (φ[c₁][l₁]).1 = (φ[c₂][l₂]).1)
    (hocc : occIdx φ c₁ l₁ (φ[c₁][l₁]).1 = occIdx φ c₂ l₂ (φ[c₂][l₂]).1) :
    c₁ = c₂ ∧ l₁ = l₂ := by
  by_contra hne
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · exact absurd hocc (Nat.ne_of_lt (occIdx_strict_mono φ hc₁ hl₁ hc₂ hl₂ hv (Or.inl h)))
  · rcases lt_trichotomy l₁ l₂ with hl | rfl | hl
    · exact absurd hocc (Nat.ne_of_lt
        (occIdx_strict_mono φ hc₁ hl₁ hc₂ hl₂ hv (Or.inr ⟨rfl, hl⟩)))
    · exact hne ⟨rfl, rfl⟩
    · exact absurd hocc.symm (Nat.ne_of_lt
        (occIdx_strict_mono φ hc₂ hl₂ hc₁ hl₁ hv.symm (Or.inr ⟨rfl, hl⟩)))
  · exact absurd hocc.symm (Nat.ne_of_lt
      (occIdx_strict_mono φ hc₂ hl₂ hc₁ hl₁ hv.symm (Or.inl h)))

/-- Any subset of `{base, ..., base + 5}` covering all 6 cycle edges has card `≥ 3`, and if card
equals `3` then it is either `{base, base+2, base+4}` or `{base+1, base+3, base+5}`. -/
private theorem six_cycle_cover_spec (S : Finset ℕ) (b : ℕ)
    (h01 : b ∈ S ∨ b + 1 ∈ S) (h12 : b + 1 ∈ S ∨ b + 2 ∈ S)
    (h23 : b + 2 ∈ S ∨ b + 3 ∈ S) (h34 : b + 3 ∈ S ∨ b + 4 ∈ S)
    (h45 : b + 4 ∈ S ∨ b + 5 ∈ S) (h50 : b + 5 ∈ S ∨ b ∈ S) :
    let blk : Finset ℕ := (Finset.range 6).image (b + ·)
    3 ≤ (S ∩ blk).card ∧
      ((S ∩ blk).card = 3 →
        (∀ r < 3, b + 2 * r ∈ S ∧ b + 2 * r + 1 ∉ S) ∨
        (∀ r < 3, b + 2 * r ∉ S ∧ b + 2 * r + 1 ∈ S)) := by
  classical
  intro blk
  have hblk_eq : blk = {b, b + 1, b + 2, b + 3, b + 4, b + 5} := by
    ext x
    simp only [blk, Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩; interval_cases t <;> simp
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, by omega, by omega⟩
      · exact ⟨1, by omega, rfl⟩
      · exact ⟨2, by omega, rfl⟩
      · exact ⟨3, by omega, rfl⟩
      · exact ⟨4, by omega, rfl⟩
      · exact ⟨5, by omega, rfl⟩
  have hstep : ∀ (x : ℕ) (T : Finset ℕ), x ∉ T →
      (S ∩ insert x T).card = (if x ∈ S then 1 else 0) + (S ∩ T).card := by
    intro x T hx
    by_cases hxs : x ∈ S
    · have heq : S ∩ insert x T = insert x (S ∩ T) := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyS, rfl | hyT⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyS, hyT⟩
        · rintro (rfl | ⟨hyS, hyT⟩)
          · exact ⟨hxs, Or.inl rfl⟩
          · exact ⟨hyS, Or.inr hyT⟩
      rw [heq, Finset.card_insert_of_notMem (fun h => hx (Finset.mem_inter.mp h).2)]
      simp only [hxs, ↓reduceIte]
      omega
    · have heq : S ∩ insert x T = S ∩ T := by
        ext y; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨hyS, rfl | hyT⟩
          · exact False.elim (hxs hyS)
          · exact ⟨hyS, hyT⟩
        · rintro ⟨hyS, hyT⟩; exact ⟨hyS, Or.inr hyT⟩
      rw [heq]; simp only [hxs, ↓reduceIte, Nat.zero_add]
  have hcard_eq : (S ∩ blk).card =
      (if b ∈ S then 1 else 0) + (if b + 1 ∈ S then 1 else 0) +
      (if b + 2 ∈ S then 1 else 0) + (if b + 3 ∈ S then 1 else 0) +
      (if b + 4 ∈ S then 1 else 0) + (if b + 5 ∈ S then 1 else 0) := by
    rw [hblk_eq, hstep b _ (by simp), hstep (b + 1) _ (by simp),
      hstep (b + 2) _ (by simp), hstep (b + 3) _ (by simp),
      hstep (b + 4) _ (by simp)]
    have hlast : (S ∩ {b + 5}).card = if b + 5 ∈ S then 1 else 0 := by
      by_cases h5 : b + 5 ∈ S
      · have : S ∩ {b + 5} = {b + 5} := by ext y; simp [h5]
        rw [this, Finset.card_singleton]; simp only [h5, ↓reduceIte]
      · have : S ∩ {b + 5} = ∅ := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
            not_and]
          rintro hy rfl
          exact h5 hy
        rw [this, Finset.card_empty]; simp only [h5, ↓reduceIte]
    rw [hlast]; omega
  have hp0 : 1 ≤ (if b ∈ S then 1 else 0) + (if b + 1 ∈ S then 1 else 0) := by
    rcases h01 with h | h <;> simp [h]
  have hp2 : 1 ≤ (if b + 2 ∈ S then 1 else 0) + (if b + 3 ∈ S then 1 else 0) := by
    rcases h23 with h | h <;> simp [h]
  have hp4 : 1 ≤ (if b + 4 ∈ S then 1 else 0) + (if b + 5 ∈ S then 1 else 0) := by
    rcases h45 with h | h <;> simp [h]
  refine ⟨by omega, fun h3 => ?_⟩
  have he0 : (if b ∈ S then 1 else 0) + (if b + 1 ∈ S then 1 else 0) = 1 := by omega
  have he2 : (if b + 2 ∈ S then 1 else 0) + (if b + 3 ∈ S then 1 else 0) = 1 := by omega
  have he4 : (if b + 4 ∈ S then 1 else 0) + (if b + 5 ∈ S then 1 else 0) = 1 := by omega
  by_cases c0 : b ∈ S
  · have c1 : b + 1 ∉ S := by intro h; simp [c0, h] at he0
    have c2 : b + 2 ∈ S := h12.resolve_left c1
    have c3 : b + 3 ∉ S := by intro h; simp [c2, h] at he2
    have c4 : b + 4 ∈ S := h34.resolve_left c3
    have c5 : b + 5 ∉ S := by intro h; simp [c4, h] at he4
    left; intro r hr; interval_cases r <;> simpa using ⟨‹_›, ‹_›⟩
  · have c1 : b + 1 ∈ S := h01.resolve_left c0
    have c5 : b + 5 ∈ S := h50.resolve_right c0
    have c4 : b + 4 ∉ S := by intro h; simp [h, c5] at he4
    have c3 : b + 3 ∈ S := h34.resolve_right c4
    have c2 : b + 2 ∉ S := by intro h; simp [h, c3] at he2
    right; intro r hr; interval_cases r <;> simpa using ⟨‹_›, ‹_›⟩

/-! ### Correctness and maximum-degree bound of `threeSATThreeToVC3` -/

private theorem mem_varCycleEdges_iff {m u v : ℕ} :
    (u, v) ∈ varCycleEdges m ↔
      ∃ vi < m,
        (u = 6 * vi ∧ v = 6 * vi + 1) ∨ (u = 6 * vi + 1 ∧ v = 6 * vi + 2) ∨
        (u = 6 * vi + 2 ∧ v = 6 * vi + 3) ∨ (u = 6 * vi + 3 ∧ v = 6 * vi + 4) ∨
        (u = 6 * vi + 4 ∧ v = 6 * vi + 5) ∨ (u = 6 * vi + 5 ∧ v = 6 * vi) := by
  simp only [varCycleEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨vi, hvi, rfl⟩, h⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨p, rfl | rfl | rfl | rfl | rfl | rfl, hu, hv⟩
    · exact ⟨vi, hvi, Or.inl ⟨by omega, by omega⟩⟩
    · exact ⟨vi, hvi, Or.inr (Or.inl ⟨by omega, by omega⟩)⟩
    · exact ⟨vi, hvi, Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))⟩
    · exact ⟨vi, hvi, Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))⟩
    · exact ⟨vi, hvi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))⟩
    · exact ⟨vi, hvi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))⟩
  · rintro ⟨vi, hvi, h⟩
    refine ⟨_, ⟨vi, hvi, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(0, 1), Or.inl rfl, by omega, by omega⟩
    · exact ⟨(1, 2), Or.inr (Or.inl rfl), by omega, by omega⟩
    · exact ⟨(2, 3), Or.inr (Or.inr (Or.inl rfl)), by omega, by omega⟩
    · exact ⟨(3, 4), Or.inr (Or.inr (Or.inr (Or.inl rfl))), by omega, by omega⟩
    · exact ⟨(4, 5), Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), by omega, by omega⟩
    · exact ⟨(5, 0), Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by omega, by omega⟩

private theorem mem_clauseCliqueEdges_iff {m : ℕ} {φ : CNF ℕ} {u v : ℕ} :
    (u, v) ∈ clauseCliqueEdges m φ ↔
      ∃ ci < φ.length, ∃ a < (φ.getD ci []).length, ∃ b < (φ.getD ci []).length,
        a < b ∧ u = 6 * m + 3 * ci + a ∧ v = 6 * m + 3 * ci + b := by
  simp only [clauseCliqueEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨ci, hci, rfl⟩, h1⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_range] at h1
    rcases h1 with ⟨_, ⟨a, ha, rfl⟩, h2⟩
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
      Prod.mk.injEq] at h2
    rcases h2 with ⟨b, ⟨hb, hab⟩, hu, hv⟩
    exact ⟨ci, hci, a, ha, b, hb, hab, hu.symm, hv.symm⟩
  · rintro ⟨ci, hci, a, ha, b, hb, hab, rfl, rfl⟩
    refine ⟨_, ⟨ci, hci, rfl⟩, ?_⟩
    simp only [List.mem_flatten, List.mem_map, List.mem_range]
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨b, ⟨hb, hab⟩, rfl⟩

private theorem mem_crossEdges_iff {m : ℕ} {vs : List ℕ} {φ : CNF ℕ} {u v : ℕ} :
    (u, v) ∈ crossEdges m vs φ ↔
      ∃ ci < φ.length, ∃ li < (φ.getD ci []).length,
        let lit := (φ.getD ci []).getD li (0, false)
        u = 6 * m + 3 * ci + li ∧
        v = 6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + if lit.2 then 0 else 1 := by
  simp only [crossEdges, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨ci, hci, rfl⟩, h1⟩
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at h1
    rcases h1 with ⟨li, hli, hu, hv⟩
    exact ⟨ci, hci, li, hli, hu.symm, hv.symm⟩
  · rintro ⟨ci, hci, li, hli, rfl, rfl⟩
    refine ⟨_, ⟨ci, hci, rfl⟩, ?_⟩
    simp only [List.mem_map, List.mem_range, Prod.mk.injEq]
    exact ⟨li, hli, rfl, rfl⟩

/-- The graph produced by `threeSATThreeToVC3 φ` always has maximum degree at most 3. -/
theorem threeSATThreeToVC3_maxDegree_le_three (φ : CNF ℕ) :
    (threeSATThreeToVC3 φ).graph.induced.maxDegree ≤ 3 := by
  classical
  by_cases hshape : isThreeSATThreeShape φ = true
  · set vs := φ.distinctVars
    set m := vs.length
    set G : Graph := ⟨List.range (6 * m + 3 * φ.length),
      varCycleEdges m ++ clauseCliqueEdges m φ ++ crossEdges m vs φ⟩
    have hGeq : (threeSATThreeToVC3 φ).graph = G := by
      simp [threeSATThreeToVC3, hshape, G, vs, m]
    rw [hGeq]
    obtain ⟨hcl, hcnt⟩ := (isThreeSATThreeShape_eq_true_iff φ).mp hshape
    have hnd_vs : vs.Nodup := CNF.nodup_distinctVars φ
    have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ φ.vars := fun _ => CNF.mem_distinctVars
    have hcross_lt : ∀ ci (hci : ci < φ.length) li (hli : li < (φ[ci]).length),
        let lit := φ[ci][li]
        lookupIdx vs lit.1 < m ∧ occIdx φ ci li lit.1 < 3 ∧
        6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + (if lit.2 then 0 else 1) < 6 * m := by
      intro ci hci li hli lit
      have hv_mem : lit.1 ∈ vs := (hmem_vs _).mpr
        (CNF.mem_vars.mpr ⟨φ[ci], List.getElem_mem hci, lit.2, List.getElem_mem hli⟩)
      obtain ⟨hvi, _⟩ := lookupIdx_spec hnd_vs hv_mem
      have hocc : occIdx φ ci li lit.1 < 3 :=
        lt_of_lt_of_le (occIdx_lt_count φ hci hli) (hcnt lit.1)
      have hp : (if lit.2 then 0 else 1) < 2 := by cases lit.2 <;> decide
      exact ⟨hvi, hocc, by omega⟩
    refine G.induced.maxDegree_le_of_forall_degree_le 3 fun u => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hu_lt : u.1 < 6 * m + 3 * φ.length := List.mem_range.mp u.2
    by_cases hu_var : u.1 < 6 * m
    · -- Variable vertex: 2 cycle neighbors + at most 1 cross-edge neighbor
      set vi := u.1 / 6
      set t := u.1 % 6
      have hvi : vi < m := by omega
      have hu_eq : u.1 = 6 * vi + t := by omega
      have ht : t < 6 := by omega
      let cycNbrs : Finset ℕ := {6 * vi + (t + 1) % 6, 6 * vi + (t + 5) % 6}
      have hcross_uniq : ∀ w₁ w₂ : ℕ, (w₁, u.1) ∈ crossEdges m vs φ →
          (w₂, u.1) ∈ crossEdges m vs φ → w₁ = w₂ := by
        intro w₁ w₂ h1 h2
        obtain ⟨c₁, hc₁, l₁, hl₁, rfl, he1⟩ := mem_crossEdges_iff.mp h1
        obtain ⟨c₂, hc₂, l₂, hl₂, rfl, he2⟩ := mem_crossEdges_iff.mp h2
        have hg₁ : φ.getD c₁ [] = φ[c₁] := by simp [List.getD_eq_getElem?_getD, hc₁]
        have hg₂ : φ.getD c₂ [] = φ[c₂] := by simp [List.getD_eq_getElem?_getD, hc₂]
        rw [hg₁] at hl₁ he1; rw [hg₂] at hl₂ he2
        have hlt1 : (φ[c₁]).getD l₁ (0, false) = φ[c₁][l₁] := by
          simp [List.getD_eq_getElem?_getD, hl₁]
        have hlt2 : (φ[c₂]).getD l₂ (0, false) = φ[c₂][l₂] := by
          simp [List.getD_eq_getElem?_getD, hl₂]
        rw [hlt1] at he1; rw [hlt2] at he2
        obtain ⟨hvi1, hocc1, _⟩ := hcross_lt c₁ hc₁ l₁ hl₁
        obtain ⟨hvi2, hocc2, _⟩ := hcross_lt c₂ hc₂ l₂ hl₂
        have hp1 : (if (φ[c₁][l₁]).2 then 0 else 1) < 2 := by cases (φ[c₁][l₁]).2 <;> decide
        have hp2 : (if (φ[c₂][l₂]).2 then 0 else 1) < 2 := by cases (φ[c₂][l₂]).2 <;> decide
        have hvi_eq : lookupIdx vs (φ[c₁][l₁]).1 = lookupIdx vs (φ[c₂][l₂]).1 := by omega
        have hocc_eq : occIdx φ c₁ l₁ (φ[c₁][l₁]).1 = occIdx φ c₂ l₂ (φ[c₂][l₂]).1 := by omega
        have hv1_mem : (φ[c₁][l₁]).1 ∈ vs := (hmem_vs _).mpr
          (CNF.mem_vars.mpr ⟨φ[c₁], List.getElem_mem hc₁, _, List.getElem_mem hl₁⟩)
        have hv2_mem : (φ[c₂][l₂]).1 ∈ vs := (hmem_vs _).mpr
          (CNF.mem_vars.mpr ⟨φ[c₂], List.getElem_mem hc₂, _, List.getElem_mem hl₂⟩)
        obtain ⟨hi1, heq1⟩ := lookupIdx_spec hnd_vs hv1_mem
        obtain ⟨hi2, heq2⟩ := lookupIdx_spec hnd_vs hv2_mem
        have hv_eq : (φ[c₁][l₁]).1 = (φ[c₂][l₂]).1 := by
          rw [← heq1, ← heq2]; congr 1
        obtain ⟨rfl, rfl⟩ := occIdx_inj φ hc₁ hl₁ hc₂ hl₂ hv_eq hocc_eq
        rfl
      have hsub_card : (G.induced.neighborFinset u).card ≤
          ((G.induced.neighborFinset u).image Subtype.val).card :=
        le_of_eq (Finset.card_image_of_injective _ Subtype.val_injective).symm
      refine hsub_card.trans ?_
      by_cases hex : ∃ w, (w, u.1) ∈ crossEdges m vs φ
      · obtain ⟨w₀, hw₀⟩ := hex
        have hsub : (G.induced.neighborFinset u).image Subtype.val ⊆ insert w₀ cycNbrs := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, Graph.toSimpleGraph_adj] at hv
          simp only [G, List.mem_append] at hv
          rcases hv.2 with ((hc | hcl) | hcr) | ((hc | hcl) | hcr)
          · obtain ⟨vi', _, hcase⟩ := mem_varCycleEdges_iff.mp hc
            simp only [Finset.mem_insert, cycNbrs, Finset.mem_singleton]
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              omega
          · obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := mem_clauseCliqueEdges_iff.mp hcl; omega
          · obtain ⟨_, _, _, _, h1, _⟩ := mem_crossEdges_iff.mp hcr; omega
          · obtain ⟨vi', _, hcase⟩ := mem_varCycleEdges_iff.mp hc
            simp only [Finset.mem_insert, cycNbrs, Finset.mem_singleton]
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              omega
          · obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := mem_clauseCliqueEdges_iff.mp hcl; omega
          · exact Finset.mem_insert.mpr (Or.inl (hcross_uniq v.1 w₀ hcr hw₀))
        refine (Finset.card_le_card hsub).trans ?_
        have hc2 : cycNbrs.card ≤ 2 := Finset.card_le_two
        exact (Finset.card_insert_le _ _).trans (by omega)
      · push Not at hex
        have hsub : (G.induced.neighborFinset u).image Subtype.val ⊆ cycNbrs := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
          rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, Graph.toSimpleGraph_adj] at hv
          simp only [G, List.mem_append] at hv
          rcases hv.2 with ((hc | hcl) | hcr) | ((hc | hcl) | hcr)
          · obtain ⟨vi', _, hcase⟩ := mem_varCycleEdges_iff.mp hc
            simp only [cycNbrs, Finset.mem_insert, Finset.mem_singleton]
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              omega
          · obtain ⟨_, _, _, _, _, _, _, h1, _⟩ := mem_clauseCliqueEdges_iff.mp hcl; omega
          · obtain ⟨_, _, _, _, h1, _⟩ := mem_crossEdges_iff.mp hcr; omega
          · obtain ⟨vi', _, hcase⟩ := mem_varCycleEdges_iff.mp hc
            simp only [cycNbrs, Finset.mem_insert, Finset.mem_singleton]
            rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              omega
          · obtain ⟨_, _, _, _, _, _, _, _, h2⟩ := mem_clauseCliqueEdges_iff.mp hcl; omega
          · exact False.elim (hex v.1 hcr)
        have hc2 : cycNbrs.card ≤ 2 := Finset.card_le_two
        exact (Finset.card_le_card hsub).trans (by omega)
    · -- Clause vertex: at most 2 clique neighbors + at most 1 cross-edge neighbor
      set ci := (u.1 - 6 * m) / 3
      set li := (u.1 - 6 * m) % 3
      have hci : ci < φ.length := by omega
      have hli3 : li < 3 := by omega
      have hu_eq : u.1 = 6 * m + 3 * ci + li := by omega
      have hcl_len : (φ.getD ci []).length ≤ 3 := by
        have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci]
        rw [hg]; exact (hcl φ[ci] (List.getElem_mem hci)).2
      let clNbrs : Finset ℕ :=
        ((Finset.range 3).erase li).image (fun b => 6 * m + 3 * ci + b)
      have hcl_card : clNbrs.card ≤ 2 := by
        refine Finset.card_image_le.trans ?_
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hli3), Finset.card_range]
      have hsub_card : (G.induced.neighborFinset u).card ≤
          ((G.induced.neighborFinset u).image Subtype.val).card :=
        le_of_eq (Finset.card_image_of_injective _ Subtype.val_injective).symm
      refine hsub_card.trans ?_
      let lit := (φ.getD ci []).getD li (0, false)
      let w₀ := 6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + if lit.2 then 0 else 1
      have hsub : (G.induced.neighborFinset u).image Subtype.val ⊆ insert w₀ clNbrs := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨v, hv, rfl⟩
        rw [SimpleGraph.mem_neighborFinset, Graph.induced_adj, Graph.toSimpleGraph_adj] at hv
        simp only [G, List.mem_append] at hv
        rcases hv.2 with ((hc | hcl') | hcr) | ((hc | hcl') | hcr)
        · obtain ⟨vi', hvi', hcase⟩ := mem_varCycleEdges_iff.mp hc
          rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · obtain ⟨ci', hci', a, ha, b, hb, hab, h1, h2⟩ := mem_clauseCliqueEdges_iff.mp hcl'
          have hcl'3 : (φ.getD ci' []).length ≤ 3 := by
            have hg : φ.getD ci' [] = φ[ci'] := by simp [List.getD_eq_getElem?_getD, hci']
            rw [hg]; exact (hcl φ[ci'] (List.getElem_mem hci')).2
          have hci_eq : ci' = ci := by omega
          subst hci_eq
          have ha_eq : a = li := by omega
          subst ha_eq
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, ?_, h2.symm⟩)
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        · obtain ⟨ci', hci', li', hli', h1, h2⟩ := mem_crossEdges_iff.mp hcr
          have hcl'3 : (φ.getD ci' []).length ≤ 3 := by
            have hg : φ.getD ci' [] = φ[ci'] := by simp [List.getD_eq_getElem?_getD, hci']
            rw [hg]; exact (hcl φ[ci'] (List.getElem_mem hci')).2
          have hci_eq : ci' = ci := by omega
          subst hci_eq
          have hli_eq : li' = li := by omega
          subst hli_eq
          exact Finset.mem_insert.mpr (Or.inl h2)
        · obtain ⟨vi', hvi', hcase⟩ := mem_varCycleEdges_iff.mp hc
          rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
        · obtain ⟨ci', hci', a, ha, b, hb, hab, h1, h2⟩ := mem_clauseCliqueEdges_iff.mp hcl'
          have hcl'3 : (φ.getD ci' []).length ≤ 3 := by
            have hg : φ.getD ci' [] = φ[ci'] := by simp [List.getD_eq_getElem?_getD, hci']
            rw [hg]; exact (hcl φ[ci'] (List.getElem_mem hci')).2
          have hci_eq : ci' = ci := by omega
          subst hci_eq
          have hb_eq : b = li := by omega
          subst hb_eq
          refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ?_, h1.symm⟩)
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
        · obtain ⟨ci', hci', li', hli', _, h2⟩ := mem_crossEdges_iff.mp hcr
          have hg : φ.getD ci' [] = φ[ci'] := by simp [List.getD_eq_getElem?_getD, hci']
          rw [hg] at hli' h2
          have hlt' : (φ[ci']).getD li' (0, false) = φ[ci'][li'] := by
            simp [List.getD_eq_getElem?_getD, hli']
          rw [hlt'] at h2
          obtain ⟨_, _, hlt6⟩ := hcross_lt ci' hci' li' hli'
          omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
  · have hGeq : (threeSATThreeToVC3 φ).graph = ⟨[0, 1], [(0, 1)]⟩ := by
      simp [threeSATThreeToVC3, hshape]
    rw [hGeq]
    refine (⟨[0, 1], [(0, 1)]⟩ : Graph).induced.maxDegree_le_of_forall_degree_le 3 fun u => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hcard : Fintype.card {v : ℕ // v ∈ (⟨[0, 1], [(0, 1)]⟩ : Graph).vertices} ≤ 2 := by
      rw [Graph.card_vertexSubtype ⟨[0, 1], [(0, 1)]⟩]
      decide
    exact (Finset.card_le_univ _).trans (by omega)

/-- Correctness of the reduction `threeSATThreeToVC3`: `φ ∈ ThreeSATThree` if and only if
`threeSATThreeToVC3 φ ∈ VertexCoverMaxDeg 3`. -/
theorem threeSATThreeToVC3_mem_iff (φ : CNF ℕ) :
    threeSATThreeToVC3 φ ∈ VertexCoverMaxDeg 3 ↔ φ ∈ ThreeSATThree := by
  classical
  rw [mem_VertexCoverMaxDeg_iff, and_iff_left (threeSATThreeToVC3_maxDegree_le_three φ)]
  unfold threeSATThreeToVC3
  dsimp only
  split_ifs with hshape
  · obtain ⟨hcl, hcnt⟩ := (isThreeSATThreeShape_eq_true_iff φ).mp hshape
    set vs := φ.distinctVars
    set m := vs.length
    set G : Graph := ⟨List.range (6 * m + 3 * φ.length),
      varCycleEdges m ++ clauseCliqueEdges m φ ++ crossEdges m vs φ⟩
    set k := 3 * m + (φ.map fun c => c.length - 1).sum
    have hnd_vs : vs.Nodup := CNF.nodup_distinctVars φ
    have hmem_vs : ∀ v, v ∈ vs ↔ v ∈ φ.vars := fun _ => CNF.mem_distinctVars
    have hcross_lt : ∀ ci (hci : ci < φ.length) li (hli : li < (φ[ci]).length),
        let lit := φ[ci][li]
        lookupIdx vs lit.1 < m ∧ occIdx φ ci li lit.1 < 3 ∧
        6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + (if lit.2 then 0 else 1) < 6 * m := by
      intro ci hci li hli lit
      have hv_mem : lit.1 ∈ vs := (hmem_vs _).mpr
        (CNF.mem_vars.mpr ⟨φ[ci], List.getElem_mem hci, lit.2, List.getElem_mem hli⟩)
      obtain ⟨hvi, _⟩ := lookupIdx_spec hnd_vs hv_mem
      have hocc : occIdx φ ci li lit.1 < 3 :=
        lt_of_lt_of_le (occIdx_lt_count φ hci hli) (hcnt lit.1)
      have hp : (if lit.2 then 0 else 1) < 2 := by cases lit.2 <;> decide
      exact ⟨hvi, hocc, by omega⟩
    have hsum_range : (φ.map fun c => c.length - 1).sum =
        ∑ ci ∈ Finset.range φ.length, ((φ.getD ci []).length - 1) := by
      have hgen : ∀ (l : CNF ℕ), (l.map fun c => c.length - 1).sum =
          ∑ ci ∈ Finset.range l.length, ((l.getD ci []).length - 1) := by
        intro l
        induction l with
        | nil => simp
        | cons c rest ih =>
          rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ']
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            List.getElem?_cons_succ]
          rw [ih, Nat.add_comm]
          simp only [List.getD_eq_getElem?_getD]
      exact hgen φ
    have hmem_G : ∀ u, u ∈ G.vertices ↔ u < 6 * m + 3 * φ.length := fun u => List.mem_range
    rw [mem_VertexCover_iff]
    change (∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card = k) ↔ φ ∈ ThreeSATThree
    constructor
    · rintro ⟨S, hSV, hScov, hScard⟩
      refine ⟨fun c hc => (hcl c hc).2, hcnt, ?_⟩
      -- Partition vertices into `m` variable 6-cycles and `φ.length` clause cliques
      let varBlk (vi : ℕ) : Finset ℕ := (Finset.range 6).image (6 * vi + ·)
      let clBlk (ci : ℕ) : Finset ℕ :=
        (Finset.range (φ.getD ci []).length).image (6 * m + 3 * ci + ·)
      have hvar_ge : ∀ vi ∈ Finset.range m,
          3 ≤ (S ∩ varBlk vi).card ∧
          ((S ∩ varBlk vi).card = 3 →
            (∀ r < 3, 6 * vi + 2 * r ∈ S ∧ 6 * vi + 2 * r + 1 ∉ S) ∨
            (∀ r < 3, 6 * vi + 2 * r ∉ S ∧ 6 * vi + 2 * r + 1 ∈ S)) := by
        intro vi hvi
        have hvi' : vi < m := Finset.mem_range.mp hvi
        have hedge : ∀ a b, (a, b) ∈ varCycleEdges m → a < 6 * m → b < 6 * m → a ≠ b →
            a ∈ S ∨ b ∈ S := fun a b hab ha hb hne =>
          hScov a ((hmem_G a).mpr (by omega)) b ((hmem_G b).mpr (by omega))
            (Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl (by simp [G, hab])⟩)
        refine six_cycle_cover_spec S (6 * vi) ?_ ?_ ?_ ?_ ?_ ?_
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr ⟨vi, hvi', Or.inl ⟨rfl, rfl⟩⟩)
            (by omega) (by omega) (by omega)
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr ⟨vi, hvi', Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)
            (by omega) (by omega) (by omega)
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr
            ⟨vi, hvi', Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)
            (by omega) (by omega) (by omega)
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr
            ⟨vi, hvi', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)
            (by omega) (by omega) (by omega)
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr
            ⟨vi, hvi', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩)
            (by omega) (by omega) (by omega)
        · exact hedge _ _ (mem_varCycleEdges_iff.mpr
            ⟨vi, hvi', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩)
            (by omega) (by omega) (by omega)
      have hcl_ge : ∀ ci ∈ Finset.range φ.length,
          (φ.getD ci []).length - 1 ≤ (S ∩ clBlk ci).card := by
        intro ci hci
        have hci' : ci < φ.length := Finset.mem_range.mp hci
        have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci']
        have hlen3 : (φ.getD ci []).length ≤ 3 := by
          rw [hg]; exact (hcl φ[ci] (List.getElem_mem hci')).2
        have hcard_blk : (clBlk ci).card = (φ.getD ci []).length := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        have hdiff_le : (clBlk ci \ S).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy => ?_
          by_contra hne
          rw [Finset.mem_sdiff] at hx hy
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx.1
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy.1
          rw [Finset.mem_range] at ha hb
          have hadj : G.toSimpleGraph.Adj (6 * m + 3 * ci + a) (6 * m + 3 * ci + b) := by
            rw [Graph.toSimpleGraph_adj]
            refine ⟨hne, ?_⟩
            rcases lt_or_gt_of_ne (show a ≠ b by omega) with hab | hba
            · left; simp only [G, List.mem_append]
              exact Or.inl (Or.inr (mem_clauseCliqueEdges_iff.mpr
                ⟨ci, hci', a, ha, b, hb, hab, rfl, rfl⟩))
            · right; simp only [G, List.mem_append]
              exact Or.inl (Or.inr (mem_clauseCliqueEdges_iff.mpr
                ⟨ci, hci', b, hb, a, ha, hba, rfl, rfl⟩))
          have hcov := hScov _ ((hmem_G _).mpr (by omega)) _ ((hmem_G _).mpr (by omega)) hadj
          exact hcov.elim hx.2 hy.2
        have hpart : (S ∩ clBlk ci).card + (clBlk ci \ S).card = (clBlk ci).card := by
          rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff (clBlk ci) S
        omega
      -- Disjointness of all blocks gives `∑_vi |S ∩ varBlk vi| + ∑_ci |S ∩ clBlk ci| ≤ |S| = k`
      have hdisj_var : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (fun vi => S ∩ varBlk vi) := by
        intro i _ j _ hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hy
        obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
        obtain ⟨b, hb, hxb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        rw [Finset.mem_range] at ha hb; omega
      have hdisj_cl : Set.PairwiseDisjoint (Finset.range φ.length : Set ℕ)
          (fun ci => S ∩ clBlk ci) := by
        intro i hi j hj hij
        rw [Function.onFun, Finset.disjoint_left]
        intro x hx hy
        have hi' : i < φ.length := Finset.mem_range.mp hi
        have hj' : j < φ.length := Finset.mem_range.mp hj
        have hli3 : (φ.getD i []).length ≤ 3 := by
          simp only [List.getD_eq_getElem?_getD, hi', getElem?_pos, Option.getD_some]
          exact (hcl φ[i] (List.getElem_mem hi')).2
        have hlj3 : (φ.getD j []).length ≤ 3 := by
          simp only [List.getD_eq_getElem?_getD, hj', getElem?_pos, Option.getD_some]
          exact (hcl φ[j] (List.getElem_mem hj')).2
        obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hx).2
        obtain ⟨b, hb, hxb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hy).2
        rw [Finset.mem_range] at ha hb; omega
      have hdisj_vc : Disjoint ((Finset.range m).biUnion fun vi => S ∩ varBlk vi)
          ((Finset.range φ.length).biUnion fun ci => S ∩ clBlk ci) := by
        rw [Finset.disjoint_left]
        intro x hx hy
        obtain ⟨vi, hvi, hxv⟩ := Finset.mem_biUnion.mp hx
        obtain ⟨ci, _, hxc⟩ := Finset.mem_biUnion.mp hy
        rw [Finset.mem_range] at hvi
        obtain ⟨a, ha, hxa⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxv).2
        obtain ⟨b, hb, hxb⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxc).2
        rw [Finset.mem_range] at ha hb; omega
      have hsum_le : (∑ vi ∈ Finset.range m, (S ∩ varBlk vi).card) +
          (∑ ci ∈ Finset.range φ.length, (S ∩ clBlk ci).card) ≤ S.card := by
        rw [← Finset.card_biUnion hdisj_var, ← Finset.card_biUnion hdisj_cl,
          ← Finset.card_union_of_disjoint hdisj_vc]
        refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_union.mp hx with h | h
        · obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hx').1
        · obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_inter.mp hx').1
      have hvar_sum_ge : 3 * m ≤ ∑ vi ∈ Finset.range m, (S ∩ varBlk vi).card := by
        have := Finset.sum_le_sum (fun vi hvi => (hvar_ge vi hvi).1)
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this; omega
      have hcl_sum_ge : (∑ ci ∈ Finset.range φ.length, ((φ.getD ci []).length - 1)) ≤
          ∑ ci ∈ Finset.range φ.length, (S ∩ clBlk ci).card :=
        Finset.sum_le_sum hcl_ge
      have hvar_sum_eq : ∑ vi ∈ Finset.range m, (S ∩ varBlk vi).card = 3 * m := by
        rw [hScard, show k = 3 * m + ∑ ci ∈ Finset.range φ.length, ((φ.getD ci []).length - 1)
          by rw [← hsum_range]] at hsum_le
        omega
      have hcl_sum_eq : ∑ ci ∈ Finset.range φ.length, (S ∩ clBlk ci).card =
          ∑ ci ∈ Finset.range φ.length, ((φ.getD ci []).length - 1) := by
        rw [hScard, show k = 3 * m + ∑ ci ∈ Finset.range φ.length, ((φ.getD ci []).length - 1)
          by rw [← hsum_range]] at hsum_le
        omega
      have hvar_each : ∀ vi ∈ Finset.range m, (S ∩ varBlk vi).card = 3 := by
        have h0 : ∑ vi ∈ Finset.range m, 3 = ∑ vi ∈ Finset.range m, (S ∩ varBlk vi).card := by
          rw [hvar_sum_eq]; simp [Nat.mul_comm]
        exact fun vi hvi => ((Finset.sum_eq_sum_iff_of_le (fun i hi => (hvar_ge i hi).1)).mp h0
          vi hvi).symm
      have hcl_each : ∀ ci ∈ Finset.range φ.length,
          (S ∩ clBlk ci).card = (φ.getD ci []).length - 1 := fun ci hci =>
        ((Finset.sum_eq_sum_iff_of_le hcl_ge).mp hcl_sum_eq.symm ci hci).symm
      -- Define satisfying assignment `σ v := decide (6 * lookupIdx vs v ∈ S)`
      refine ⟨fun v => decide (6 * lookupIdx vs v ∈ S), ?_⟩
      rw [CNF.eval_eq_true_iff]
      intro c hc
      obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc
      have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci]
      have hcl_ne : (φ[ci]).length ≠ 0 := by
        intro h0; exact (hcl φ[ci] (List.getElem_mem hci)).1 (List.eq_nil_of_length_eq_zero h0)
      have hcl_len3 : (φ[ci]).length ≤ 3 := (hcl φ[ci] (List.getElem_mem hci)).2
      have hcard_blk : (clBlk ci).card = (φ[ci]).length := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range, hg]
      have hcard_sc : (S ∩ clBlk ci).card = (φ[ci]).length - 1 := by
        rw [hcl_each ci (Finset.mem_range.mpr hci), hg]
      have hdiff_pos : 0 < (clBlk ci \ S).card := by
        have hpart : (S ∩ clBlk ci).card + (clBlk ci \ S).card = (clBlk ci).card := by
          rw [Finset.inter_comm]; exact Finset.card_inter_add_card_sdiff (clBlk ci) S
        omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hdiff_pos
      rw [Finset.mem_sdiff] at hx
      obtain ⟨li, hli, rfl⟩ := Finset.mem_image.mp hx.1
      rw [Finset.mem_range, hg] at hli
      rw [Clause.eval_eq_true_iff]
      refine ⟨φ[ci][li], List.getElem_mem hli, ?_⟩
      set lit := φ[ci][li]
      have hlen3 : (φ[ci]).length ≤ 3 := (hcl φ[ci] (List.getElem_mem hci)).2
      obtain ⟨hvi, hocc, hlt6m⟩ := hcross_lt ci hci li hli
      have hcr_edge : (6 * m + 3 * ci + li,
          6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + if lit.2 then 0 else 1) ∈
          crossEdges m vs φ := by
        refine mem_crossEdges_iff.mpr ⟨ci, hci, li, by rwa [hg], ?_⟩
        dsimp only
        have hget_lit : (φ.getD ci []).getD li (0, false) = lit := by
          rw [hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli, Option.getD_some]
        rw [hget_lit]
        exact ⟨rfl, rfl⟩
      have hcov_cr := hScov (6 * m + 3 * ci + li) ((hmem_G _).mpr (by omega))
        (6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 + if lit.2 then 0 else 1)
        ((hmem_G _).mpr (by dsimp only [lit] at *; omega))
        (Graph.toSimpleGraph_adj.mpr ⟨by dsimp only [lit] at *; omega, Or.inl (by
          simp only [G, List.mem_append]; exact Or.inr hcr_edge)⟩)
      have hvar_in : 6 * lookupIdx vs lit.1 + 2 * occIdx φ ci li lit.1 +
          (if lit.2 then 0 else 1) ∈ S := hcov_cr.resolve_left hx.2
      have hpol := (hvar_ge (lookupIdx vs lit.1) (Finset.mem_range.mpr hvi)).2
        (hvar_each _ (Finset.mem_range.mpr hvi))
      rcases hpol with htrue | hfalse
      · have h0 : 6 * lookupIdx vs lit.1 ∈ S := by simpa using (htrue 0 (by omega)).1
        cases hb : lit.2
        · exfalso; rw [hb] at hvar_in
          exact (htrue (occIdx φ ci li lit.1) hocc).2 hvar_in
        · simp [h0]
      · have h0 : 6 * lookupIdx vs lit.1 ∉ S := by simpa using (hfalse 0 (by omega)).1
        cases hb : lit.2
        · simp [h0]
        · exfalso; rw [hb] at hvar_in
          exact (hfalse (occIdx φ ci li lit.1) hocc).1 (by simpa using hvar_in)
    · -- Backward: satisfying assignment `σ` yields a vertex cover of size `k`
      rintro ⟨_, _, ⟨σ, hσ⟩⟩
      rw [CNF.eval_eq_true_iff] at hσ
      have hsat_idx : ∀ ci (hci : ci < φ.length),
          ∃ li, ∃ hli : li < (φ[ci]).length, σ (φ[ci][li]'hli).1 = (φ[ci][li]'hli).2 := by
        intro ci hci
        obtain ⟨lit, hlit, hev⟩ := (Clause.eval_eq_true_iff σ φ[ci]).mp
          (hσ φ[ci] (List.getElem_mem hci))
        obtain ⟨li, hli, rfl⟩ := List.mem_iff_getElem.mp hlit
        exact ⟨li, hli, hev⟩
      let pick (ci : ℕ) : ℕ :=
        if hci : ci < φ.length then Classical.choose (hsat_idx ci hci) else 0
      have hpick_spec : ∀ ci (hci : ci < φ.length),
          ∃ hlt : pick ci < (φ[ci]).length,
            σ (φ[ci][pick ci]'hlt).1 = (φ[ci][pick ci]'hlt).2 := by
        intro ci hci
        simp only [pick, hci, ↓reduceDIte]
        exact Classical.choose_spec (hsat_idx ci hci)
      let varSet (vi : ℕ) : Finset ℕ :=
        (Finset.range 3).image fun r =>
          6 * vi + 2 * r + if σ (vs.getD vi 0) then 0 else 1
      let clSet (ci : ℕ) : Finset ℕ :=
        ((Finset.range (φ.getD ci []).length).erase (pick ci)).image fun li =>
          6 * m + 3 * ci + li
      let S : Finset ℕ :=
        ((Finset.range m).biUnion varSet) ∪ ((Finset.range φ.length).biUnion clSet)
      refine ⟨S, ?_, ?_, ?_⟩
      · intro v hv
        rw [hmem_G]
        rcases Finset.mem_union.mp hv with hv | hv
        · obtain ⟨vi, hvi, hvr⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hvr
          rw [Finset.mem_range] at hvi hr
          have hp : (if σ (vs.getD vi 0) then 0 else 1) < 2 := by
            cases σ (vs.getD vi 0) <;> decide
          omega
        · obtain ⟨ci, hci, hcl'⟩ := Finset.mem_biUnion.mp hv
          obtain ⟨li, hli, rfl⟩ := Finset.mem_image.mp hcl'
          rw [Finset.mem_range] at hci
          have hli' : li < (φ.getD ci []).length :=
            Finset.mem_range.mp (Finset.mem_of_mem_erase hli)
          have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci]
          have h3 : (φ.getD ci []).length ≤ 3 := by
            rw [hg]; exact (hcl φ[ci] (List.getElem_mem hci)).2
          omega
      · intro u _ v _ hadj
        rw [Graph.toSimpleGraph_adj] at hadj
        have hcov_dir : ∀ a b, (a, b) ∈ G.edges → a ∈ S ∨ b ∈ S := by
          intro a b hab
          simp only [G, List.mem_append] at hab
          rcases hab with (hc | hcl') | hcr
          · obtain ⟨vi, hvi, hcase⟩ := mem_varCycleEdges_iff.mp hc
            have hmemV : ∀ r < 3,
                6 * vi + 2 * r + (if σ (vs.getD vi 0) then 0 else 1) ∈ S := fun r hr =>
              Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨vi, Finset.mem_range.mpr hvi, Finset.mem_image.mpr
                  ⟨r, Finset.mem_range.mpr hr, rfl⟩⟩)
            cases hσv : σ (vs.getD vi 0)
            · have hm0 := hmemV 0 (by omega); have hm1 := hmemV 1 (by omega)
              have hm2 := hmemV 2 (by omega)
              rw [hσv] at hm0 hm1 hm2
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · right; simpa using hm0
              · left; simpa using hm0
              · right; simpa using hm1
              · left; simpa using hm1
              · right; simpa using hm2
              · left; simpa using hm2
            · have hm0 := hmemV 0 (by omega); have hm1 := hmemV 1 (by omega)
              have hm2 := hmemV 2 (by omega)
              rw [hσv] at hm0 hm1 hm2
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left; simpa using hm0
              · right; simpa using hm1
              · left; simpa using hm1
              · right; simpa using hm2
              · left; simpa using hm2
              · right; simpa using hm0
          · obtain ⟨ci, hci, x, hx, y, hy, hxy, rfl, rfl⟩ := mem_clauseCliqueEdges_iff.mp hcl'
            by_cases hxp : x = pick ci
            · right
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨ci, Finset.mem_range.mpr hci, Finset.mem_image.mpr ⟨y, ?_, rfl⟩⟩)
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hy⟩
            · left
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨ci, Finset.mem_range.mpr hci, Finset.mem_image.mpr ⟨x, ?_, rfl⟩⟩)
              exact Finset.mem_erase.mpr ⟨hxp, Finset.mem_range.mpr hx⟩
          · obtain ⟨ci, hci, li, hli, rfl, rfl⟩ := mem_crossEdges_iff.mp hcr
            by_cases hlp : li = pick ci
            · right
              have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci]
              have hli' : li < (φ[ci]).length := by rwa [← hg]
              have hlit : (φ.getD ci []).getD li (0, false) = φ[ci][li] := by
                rw [hg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hli', Option.getD_some]
              rw [hlit]
              obtain ⟨hvi, hocc, _⟩ := hcross_lt ci hci li hli'
              have hv_mem : (φ[ci][li]).1 ∈ vs := (hmem_vs _).mpr
                (CNF.mem_vars.mpr ⟨φ[ci], List.getElem_mem hci, _, List.getElem_mem hli'⟩)
              obtain ⟨hlt_vi, heq_vi⟩ := lookupIdx_spec hnd_vs hv_mem
              have hget_vs : vs.getD (lookupIdx vs (φ[ci][li]).1) 0 = (φ[ci][li]).1 := by
                simp [List.getD_eq_getElem?_getD, hlt_vi, heq_vi]
              have hev : σ (vs.getD (lookupIdx vs (φ[ci][li]).1) 0) = (φ[ci][li]).2 := by
                rw [hget_vs]; subst hlp; exact (hpick_spec ci hci).2
              refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
                ⟨lookupIdx vs (φ[ci][li]).1, Finset.mem_range.mpr hvi,
                  Finset.mem_image.mpr ⟨occIdx φ ci li (φ[ci][li]).1,
                    Finset.mem_range.mpr hocc, by rw [hev]⟩⟩)
            · left
              refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨ci, Finset.mem_range.mpr hci, Finset.mem_image.mpr ⟨li, ?_, rfl⟩⟩)
              exact Finset.mem_erase.mpr ⟨hlp, Finset.mem_range.mpr hli⟩
        rcases hadj.2 with h | h
        · exact hcov_dir u v h
        · exact (hcov_dir v u h).symm
      · -- Cardinality `S.card = 3 * m + ∑ (L - 1)`
        have hdisj_v : Set.PairwiseDisjoint (Finset.range m : Set ℕ) varSet := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hy
          obtain ⟨r₁, hr₁, h1⟩ := Finset.mem_image.mp hx
          obtain ⟨r₂, hr₂, h2⟩ := Finset.mem_image.mp hy
          rw [Finset.mem_range] at hr₁ hr₂
          have hp1 : (if σ (vs.getD i 0) then 0 else 1) < 2 := by cases σ (vs.getD i 0) <;> decide
          have hp2 : (if σ (vs.getD j 0) then 0 else 1) < 2 := by cases σ (vs.getD j 0) <;> decide
          omega
        have hdisj_c : Set.PairwiseDisjoint (Finset.range φ.length : Set ℕ) clSet := by
          intro i hi j hj hij
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx hy
          have hi' : i < φ.length := Finset.mem_range.mp hi
          have hj' : j < φ.length := Finset.mem_range.mp hj
          have hli3 : (φ.getD i []).length ≤ 3 := by
            simp only [List.getD_eq_getElem?_getD, hi', getElem?_pos, Option.getD_some]
            exact (hcl φ[i] (List.getElem_mem hi')).2
          have hlj3 : (φ.getD j []).length ≤ 3 := by
            simp only [List.getD_eq_getElem?_getD, hj', getElem?_pos, Option.getD_some]
            exact (hcl φ[j] (List.getElem_mem hj')).2
          obtain ⟨a, ha, h1⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, h2⟩ := Finset.mem_image.mp hy
          have ha' := Finset.mem_range.mp (Finset.mem_of_mem_erase ha)
          have hb' := Finset.mem_range.mp (Finset.mem_of_mem_erase hb)
          omega
        have hdisj_vc : Disjoint ((Finset.range m).biUnion varSet)
            ((Finset.range φ.length).biUnion clSet) := by
          rw [Finset.disjoint_left]
          intro x hx hy
          obtain ⟨vi, hvi, hxv⟩ := Finset.mem_biUnion.mp hx
          obtain ⟨ci, _, hxc⟩ := Finset.mem_biUnion.mp hy
          rw [Finset.mem_range] at hvi
          obtain ⟨r, hr, h1⟩ := Finset.mem_image.mp hxv
          obtain ⟨li, _, h2⟩ := Finset.mem_image.mp hxc
          rw [Finset.mem_range] at hr
          have hp : (if σ (vs.getD vi 0) then 0 else 1) < 2 := by cases σ (vs.getD vi 0) <;> decide
          omega
        rw [Finset.card_union_of_disjoint hdisj_vc, Finset.card_biUnion hdisj_v,
          Finset.card_biUnion hdisj_c]
        have hv_card : ∀ vi ∈ Finset.range m, (varSet vi).card = 3 := by
          intro vi _
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]
        have hc_card : ∀ ci ∈ Finset.range φ.length,
            (clSet ci).card = (φ.getD ci []).length - 1 := by
          intro ci hci
          have hci' : ci < φ.length := Finset.mem_range.mp hci
          have hg : φ.getD ci [] = φ[ci] := by simp [List.getD_eq_getElem?_getD, hci']
          have hpick_mem : pick ci ∈ Finset.range (φ.getD ci []).length :=
            Finset.mem_range.mpr (by rw [hg]; exact (hpick_spec ci hci').1)
          rw [Finset.card_image_of_injective _ (fun _ _ h => by omega),
            Finset.card_erase_of_mem hpick_mem, Finset.card_range]
        rw [Finset.sum_congr rfl hv_card, Finset.sum_congr rfl hc_card, Finset.sum_const,
          Finset.card_range, smul_eq_mul, ← hsum_range]
        dsimp only [k]; omega
  · constructor
    · intro hvc
      obtain ⟨S, _, hcov, hcard⟩ := mem_VertexCover_iff.mp hvc
      have h01 := hcov 0 (by simp) 1 (by simp)
        (Graph.toSimpleGraph_adj.mpr ⟨by omega, Or.inl (by simp)⟩)
      have hne : S ≠ ∅ := by intro h; subst h; simp at h01
      exact absurd (Finset.card_eq_zero.mp hcard) hne
    · intro h3
      exfalso
      apply hshape
      rw [isThreeSATThreeShape_eq_true_iff]
      refine ⟨fun c hc => ⟨?_, h3.1 c hc⟩, h3.2.1⟩
      intro hnil
      subst hnil
      obtain ⟨σ, hσ⟩ := h3.2.2
      have := (CNF.eval_eq_true_iff σ φ).mp hσ [] hc
      simp at this

/-! ### Polynomial-time computability of `threeSATThreeToVC3` -/

private theorem computableInPolyTime_varCycleEdges :
    ComputableInPolyTime varCycleEdges encUnary (encList (encPair encNat encNat)) := by
  set encE := encPair encNat encNat
  set encP := encPair encUnary encUnary
  set encQ := encPair encP encP
  have hvi : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.2) encQ encUnary :=
    (snd encUnary encUnary).comp (fst encP encP)
  have hp1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.1) encQ encUnary :=
    (fst encUnary encUnary).comp (snd encP encP)
  have hp2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.2.2) encQ encUnary :=
    (snd encUnary encUnary).comp (snd encP encP)
  have hedge : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (ℕ × ℕ) => (6 * q.1.2 + q.2.1, 6 * q.1.2 + q.2.2)) encQ encE :=
    (unary_to_binary.comp (unary_add' (unary_mul' (const 6) hvi) hp1)).prod
    (unary_to_binary.comp (unary_add' (unary_mul' (const 6) hvi) hp2))
  have hsix : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] : List (ℕ × ℕ)).map fun q =>
          (6 * p.2 + q.1, 6 * p.2 + q.2)) encP (encList encE) :=
    mapWithInput (const ([(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] : List (ℕ × ℕ))) hedge
  unfold varCycleEdges
  exact (flatten encE).comp (mapWithInput range hsix)

/-- `threeSATThreeToVC3` is computable in polynomial time under `encCNF` and
`encVertexCoverInstance`. -/
theorem computableInPolyTime_threeSATThreeToVC3 :
    ComputableInPolyTime threeSATThreeToVC3 encCNF encVertexCoverInstance := by
  set encLit := encPair encNat encBool
  set encCl := encList encLit
  set encE := encPair encNat encNat
  set encLE := encList encE
  have hvars : ComputableInPolyTime (CNF.vars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_vars encNat
  have hdv : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    CNF.computableInPolyTime_distinctVars encNat
  have hshape : ComputableInPolyTime isThreeSATThreeShape encCNF encBool := by
    unfold isThreeSATThreeShape
    have h1 : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.all fun c => !c.isEmpty && decide (c.length ≤ 3)) encCNF encBool := by
      refine allWithInput id' ?_
      have hc := snd encCNF encCl
      exact bool_and.comp
        ((bool_not.comp ((listIsEmpty' encLit).comp hc)).prod
         (unary_le' ((length encLit).comp hc) (const 3)))
    have h2 : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.vars.all fun v => decide ((φ.vars.filter (· == v)).length ≤ 3))
        encCNF encBool := by
      refine allWithInput hvars ?_
      have hflt : ComputableInPolyTime
          (fun p : CNF ℕ × ℕ => p.1.vars.filter (· == p.2))
          (encPair encCNF encNat) (encList encNat) := by
        refine filterWithInput (hvars.comp (fst encCNF encNat)) ?_
        exact ComputableInPolyTime.beq (snd (encPair encCNF encNat) encNat)
          ((snd encCNF encNat).comp (fst (encPair encCNF encNat) encNat))
      exact unary_le' ((length encNat).comp hflt) (const 3)
    exact bool_and.comp (h1.prod h2)
  have hlookup : ComputableInPolyTime (fun p : List ℕ × ℕ => lookupIdx p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
    unfold lookupIdx
    have hl := fst (encList encNat) encNat
    have hv := snd (encList encNat) encNat
    have hzip := (zipIdx encNat).comp hl
    have hfind : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (p.1.zipIdx).find? fun q => q.1 == p.2)
        (encPair (encList encNat) encNat) (encOption (encPair encNat encUnary)) := by
      refine findWithInput hzip ?_
      exact ComputableInPolyTime.beq
        ((fst encNat encUnary).comp
          (snd (encPair (encList encNat) encNat) (encPair encNat encUnary)))
        (hv.comp (fst (encPair (encList encNat) encNat) (encPair encNat encUnary)))
    exact (snd encNat encUnary).comp (optionGetDWithInput hfind (const (0, 0)))
  have hocc : ComputableInPolyTime
      (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ => occIdx p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encCNF encUnary) encUnary) encNat) encUnary := by
    unfold occIdx
    set encP := encPair (encPair (encPair encCNF encUnary) encUnary) encNat
    have hφ := (fst encCNF encUnary).comp ((fst (encPair encCNF encUnary) encUnary).comp
      (fst (encPair (encPair encCNF encUnary) encUnary) encNat))
    have hci := (snd encCNF encUnary).comp ((fst (encPair encCNF encUnary) encUnary).comp
      (fst (encPair (encPair encCNF encUnary) encUnary) encNat))
    have hli := (snd (encPair encCNF encUnary) encUnary).comp
      (fst (encPair (encPair encCNF encUnary) encUnary) encNat)
    have hv := snd (encPair (encPair encCNF encUnary) encUnary) encNat
    have htake1 : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ => CNF.vars (p.1.1.1.take p.1.1.2))
        encP (encList encNat) :=
      hvars.comp (listTakeWithInput hφ hci)
    have hcnt1 : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
          ((CNF.vars (p.1.1.1.take p.1.1.2)).filter (· == p.2)).length)
        encP encUnary :=
      (length encNat).comp (filterWithInput htake1
        (ComputableInPolyTime.beq (snd encP encNat) (hv.comp (fst encP encNat))))
    have hcl := listGetDWithInput hφ hci []
    have htake2 : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ => ((p.1.1.1.getD p.1.1.2 []).take p.1.2).map Prod.fst)
        encP (encList encNat) :=
      mapWithInput (listTakeWithInput hcl hli) ((fst encNat encBool).comp (snd encP encLit))
    have hcnt2 : ComputableInPolyTime
        (fun p : ((CNF ℕ × ℕ) × ℕ) × ℕ =>
          ((((p.1.1.1.getD p.1.1.2 []).take p.1.2).map Prod.fst).filter (· == p.2)).length)
        encP encUnary :=
      (length encNat).comp (filterWithInput htake2
        (ComputableInPolyTime.beq (snd encP encNat) (hv.comp (fst encP encNat))))
    exact unary_add' hcnt1 hcnt2
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.distinctVars.length) encCNF encUnary :=
    (length encNat).comp hdv
  have hflen : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    CNF.computableInPolyTime_length id'
  have hverts : ComputableInPolyTime
      (fun φ : CNF ℕ => List.range (6 * φ.distinctVars.length + 3 * φ.length))
      encCNF (encList encNat) := by
    have htot := unary_add' (unary_mul' (const 6) hm) (unary_mul' (const 3) hflen)
    have hrg : ComputableInPolyTime
        (fun φ : CNF ℕ => List.range (6 * φ.distinctVars.length + 3 * φ.length))
        encCNF (encList encUnary) := range.comp htot
    exact ((map unary_to_binary).comp hrg).of_enc_eq fun φ => by simp
  have hvarEdges : ComputableInPolyTime
      (fun φ : CNF ℕ => varCycleEdges φ.distinctVars.length) encCNF encLE :=
    computableInPolyTime_varCycleEdges.comp hm
  have hclEdges : ComputableInPolyTime
      (fun φ : CNF ℕ => clauseCliqueEdges φ.distinctVars.length φ) encCNF encLE := by
    unfold clauseCliqueEdges
    refine (flatten encE).comp (mapWithInput (range.comp hflen) ?_)
    set encQ := encPair encCNF encUnary
    have hφQ := fst encCNF encUnary
    have hciQ := snd encCNF encUnary
    have hLQ := (length encLit).comp (listGetDWithInput hφQ hciQ [])
    refine (flatten encE).comp (mapWithInput (range.comp hLQ) ?_)
    set encR := encPair encQ encUnary
    have hqR := fst encQ encUnary
    have haR := snd encQ encUnary
    have hLR := hLQ.comp hqR
    have hflt : ComputableInPolyTime
        (fun r : (CNF ℕ × ℕ) × ℕ => (List.range (r.1.1.getD r.1.2 []).length).filter fun b =>
          decide (r.2 < b))
        encR (encList encUnary) :=
      filterWithInput (range.comp hLR)
        (unary_lt' (haR.comp (fst encR encUnary)) (snd encR encUnary))
    refine mapWithInput hflt ?_
    set encS := encPair encR encUnary
    have hrS := fst encR encUnary
    have hbS := snd encR encUnary
    have hφS := hφQ.comp (hqR.comp hrS)
    have hciS := hciQ.comp (hqR.comp hrS)
    have haS := haR.comp hrS
    have hbase := unary_add' (unary_mul' (const 6) (hm.comp hφS)) (unary_mul' (const 3) hciS)
    exact (unary_to_binary.comp (unary_add' hbase haS)).prod
      (unary_to_binary.comp (unary_add' hbase hbS))
  have hcrEdges : ComputableInPolyTime
      (fun φ : CNF ℕ => crossEdges φ.distinctVars.length φ.distinctVars φ) encCNF encLE := by
    unfold crossEdges
    refine (flatten encE).comp (mapWithInput (range.comp hflen) ?_)
    set encQ := encPair encCNF encUnary
    have hφQ := fst encCNF encUnary
    have hciQ := snd encCNF encUnary
    have hcQ := listGetDWithInput hφQ hciQ []
    refine mapWithInput (range.comp ((length encLit).comp hcQ)) ?_
    set encR := encPair encQ encUnary
    have hqR := fst encQ encUnary
    have hliR := snd encQ encUnary
    have hφR := hφQ.comp hqR
    have hciR := hciQ.comp hqR
    have hlit := listGetDWithInput (hcQ.comp hqR) hliR (0, false)
    have hvar := (fst encNat encBool).comp hlit
    have hpol := (snd encNat encBool).comp hlit
    have hu := unary_to_binary.comp
      (unary_add'
        (unary_add' (unary_mul' (const 6) (hm.comp hφR)) (unary_mul' (const 3) hciR)) hliR)
    have hvi := hlookup.comp ((hdv.comp hφR).prod hvar)
    have hro := hocc.comp (id'.prod hvar)
    have hbit : ComputableInPolyTime
        (fun r : (CNF ℕ × ℕ) × ℕ => if ((r.1.1.getD r.1.2 []).getD r.2 (0, false)).2 then 0 else 1)
        encR encUnary :=
      hpol.ite' (const 0) (const 1)
    have hv := unary_to_binary.comp
      (unary_add' (unary_add' (unary_mul' (const 6) hvi) (unary_mul' (const 2) hro)) hbit)
    exact hu.prod hv
  have hedges : ComputableInPolyTime
      (fun φ : CNF ℕ => varCycleEdges φ.distinctVars.length ++
        clauseCliqueEdges φ.distinctVars.length φ ++
        crossEdges φ.distinctVars.length φ.distinctVars φ)
      encCNF encLE :=
    (listAppend encE).comp (((listAppend encE).comp (hvarEdges.prod hclEdges)).prod hcrEdges)
  have hk : ComputableInPolyTime
      (fun φ : CNF ℕ => 3 * φ.distinctVars.length + (φ.map fun c => c.length - 1).sum)
      encCNF encNat := by
    have h1 := unary_to_binary.comp (unary_mul' (const 3) hm)
    have h2 : ComputableInPolyTime (fun φ : CNF ℕ => (φ.map fun c => c.length - 1).sum)
        encCNF encNat := by
      refine binary_sum.comp (mapWithInput id' ?_)
      exact unary_to_binary.comp (unary_sub' ((length encLit).comp (snd encCNF encCl)) (const 1))
    exact binary_add' h1 h2
  have hgood : ComputableInPolyTime
      (fun φ : CNF ℕ => (⟨⟨List.range (6 * φ.distinctVars.length + 3 * φ.length),
        varCycleEdges φ.distinctVars.length ++ clauseCliqueEdges φ.distinctVars.length φ ++
        crossEdges φ.distinctVars.length φ.distinctVars φ⟩,
        3 * φ.distinctVars.length + (φ.map fun c => c.length - 1).sum⟩ : VertexCoverInstance))
      encCNF encVertexCoverInstance :=
    encVertexCoverInstance_mk_polyTime (encGraph_mk_polyTime hverts hedges) hk
  unfold threeSATThreeToVC3
  exact hshape.ite' hgood (const (⟨⟨[0, 1], [(0, 1)]⟩, 0⟩ : VertexCoverInstance))

/-- **NP-hardness of Vertex Cover on graphs of maximum degree at most 3**. -/
theorem VertexCoverMaxDeg3_npHard : NPHard encVertexCoverInstance (VertexCoverMaxDeg 3) :=
  ThreeSATThree_npHard.trans
    (show PolyTimeReducible encCNF encVertexCoverInstance ThreeSATThree (VertexCoverMaxDeg 3) from
      ⟨threeSATThreeToVC3, computableInPolyTime_threeSATThreeToVC3, fun φ =>
        (threeSATThreeToVC3_mem_iff φ).symm⟩)

/-- **NP-completeness of Vertex Cover on graphs of maximum degree at most 3**. -/
theorem VertexCoverMaxDeg3_npComplete :
    NPComplete encVertexCoverInstance (VertexCoverMaxDeg 3) :=
  ⟨VertexCoverMaxDeg.mem_NP 3, VertexCoverMaxDeg3_npHard⟩

end Papers.arxiv_2510_18584
