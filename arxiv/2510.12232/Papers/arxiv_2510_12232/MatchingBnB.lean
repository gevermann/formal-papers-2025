module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Dransfeld, Marvin Künnemann, Mirza
   Redzic, Marcus Wunderlich, "Engineering Dominating Patterns: A Fine-grained Case Study",
   arXiv:2510.12232, https://arxiv.org/abs/2510.12232. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import PaperLib.Combinatorics.SimpleGraph.CoreOps.JoinNeighborhood
public import Papers.arxiv_2510_12232.BnBFramework
public import Papers.arxiv_2510_12232.Defs
public import Papers.arxiv_2510_12232.Heuristics

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Tailored Branch-and-Bound Solver for Dominating $k$-Matchings ($M_k$)

Formalizes Section 2.3.2 (`sssec:bnb-matchings`, `main.tex:401-432`) of
*Engineering Dominating Patterns: A Fine-grained Case Study* (`arXiv:2510.12232`).

## Main definitions

- `inducedDeg`, `startedVertices`, `IsPartialMatching`: representation of a partial matching
  assignment by finished edges (induced degree `1`), started edges (induced degree `0`), and
  remaining unstarted-edge capacity (`main.tex:408`).
- `domCount`: the number `D` of assigned vertices dominating a vertex `v` (`main.tex:422,429`).
- `IsExtendableMatching`: extendability of a vertex set `A` to a dominating `M_k`-pattern.
- `matchingNextCandidates`, `matchingBnBSolve`: the tailored Branch-and-Bound solver combining
  `DominationRule`, `ExtensionRule`, minimum-candidate selection, role-based extension filtering,
  and `3`-scattered pruning (`main.tex:407-422`).

## Main results

- `matchingPattern_isOrbitCover_singleton`: single-orbit initial candidates for `M_k`
  (`main.tex:407`).
- `isPartialMatching_complete_iff_iso`: exact characterization of complete `2k`-vertex partial
  matchings as induced `M_k` subgraphs (`main.tex:408`).
- `matching_D_eq_one_finished_counterexample`: concrete counterexample on `P_3` showing that
  `D = 1` alone is insufficient when the unique dominating neighbor already belongs to a finished
  edge (`main.tex:422`).
- `isPartialMatching_insert_iff`, `not_isPartialMatching_insert_of_two_le`: exact extension
  characterization by `D` and started-edge status (`main.tex:422`).
- `domCount_insert_of_notMem`, `domCount_erase_of_mem`: incremental domination-count maintenance
  (`main.tex:429`).
- `matching_dominationRule_safe`, `matching_extensionRule_safe`,
  `not_isExtendableMatching_of_dominating_no_started`: safety and exhaustiveness of the two
  branching rules (`main.tex:409-412`).
- `matchingBnBSolve_isSome_iff`: end-to-end soundness and completeness of the matching BnB solver.
-/

public section

namespace Papers.arxiv_2510_12232

open SimpleGraph SimpleGraph.CoreOps

section MatchingPartialState

variable {V : Type*}

/-- Every single vertex of `M_k` forms an orbit cover (`main.tex:407`). -/
theorem matchingPattern_isOrbitCover_singleton (k : ℕ) (p : Fin (2 * k)) :
    IsOrbitCover (matchingPattern k) [p] :=
  isOrbitCover_iff.2 fun u ↦
    ⟨p, List.mem_singleton_self p,
      areOrbitEquivalent_iff.2 (matchingPattern_vertexTransitive k p u)⟩

/-- Induced degree of a vertex `u` inside a finite vertex set `A`. -/
def inducedDeg (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u : V) : ℕ :=
  (A.filter (G.Adj u)).card

/-- Evaluation of `inducedDeg` as the cardinality of neighbors in `A`. -/
theorem inducedDeg_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (u : V) :
    inducedDeg G A u = (A.filter (G.Adj u)).card := by
  rfl

/-- Vertices of `A` belonging to *started* (unfinished) matching edges: induced degree `0` in `A`
(`main.tex:408`). -/
def startedVertices (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun u ↦ inducedDeg G A u = 0

/-- A finite vertex set `A` is a **valid partial `M_k`-assignment** if every vertex in `A` has
induced degree at most `1` in `A` (forming `f` finished edges and `s` started vertices) and
`f + s ≤ k`, equivalently `|A| + s ≤ 2k` (`main.tex:408`). -/
def IsPartialMatching (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Prop :=
  (∀ u ∈ A, inducedDeg G A u ≤ 1) ∧ A.card + (startedVertices G A).card ≤ 2 * k

/-- Characterization of `IsPartialMatching`. -/
theorem isPartialMatching_iff {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {A : Finset V} :
    IsPartialMatching G k A ↔
      (∀ u ∈ A, inducedDeg G A u ≤ 1) ∧ A.card + (startedVertices G A).card ≤ 2 * k := by
  rfl

/-- Decidability of `IsPartialMatching`. -/
instance instDecidableIsPartialMatching {G : SimpleGraph V} [DecidableRel G.Adj]
    (k : ℕ) (A : Finset V) : Decidable (IsPartialMatching G k A) :=
  decidable_of_iff
    ((∀ u ∈ A, inducedDeg G A u ≤ 1) ∧ A.card + (startedVertices G A).card ≤ 2 * k)
    isPartialMatching_iff.symm

/-- Number `D` of vertices in `A` dominating `v` (i.e. `v` itself if `v ∈ A`, plus neighbors of `v`
in `A`; `main.tex:422,429`). -/
def domCount [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (v : V) : ℕ :=
  (A.filter fun u ↦ u = v ∨ G.Adj u v).card

/-- For `v ∉ A`, `domCount G A v` equals `inducedDeg G A v` (number of neighbors of `v` in `A`). -/
theorem domCount_eq_inducedDeg_of_notMem [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {A : Finset V} {v : V} (hv : v ∉ A) :
    domCount G A v = inducedDeg G A v := by
  rw [domCount, inducedDeg]
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨huA, rfl | hadj⟩
    · exact False.elim (hv huA)
    · exact ⟨huA, hadj.symm⟩
  · rintro ⟨huA, hadj⟩
    exact ⟨huA, Or.inr hadj.symm⟩

/-- Incremental update invariant (`main.tex:429`): assigning a new vertex `u ∉ A` increments
`domCount` by `1` on `N_G[u]` and leaves it unchanged elsewhere. -/
theorem domCount_insert_of_notMem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {u : V} (hu : u ∉ A) (v : V) :
    domCount G (insert u A) v =
      domCount G A v + if v ∈ closedNeighborFinsetOf G u then 1 else 0 := by
  rw [domCount, domCount, Finset.filter_insert]
  have hiff : (u = v ∨ G.Adj u v) ↔ v ∈ closedNeighborFinsetOf G u := by
    rw [mem_closedNeighborFinsetOf, eq_comm]
  split_ifs with h1 h2 h2
  · have hnot : u ∉ A.filter (fun w ↦ w = v ∨ G.Adj w v) := fun h ↦ hu (Finset.mem_filter.1 h).1
    rw [Finset.card_insert_of_notMem hnot]
  · exact False.elim (h2 (hiff.1 h1))
  · exact False.elim (h1 (hiff.2 h2))
  · simp

/-- Incremental revert invariant (`main.tex:429`): unassigning `u ∈ A` decrements `domCount` by `1`
on `N_G[u]` and leaves it unchanged elsewhere. -/
theorem domCount_erase_of_mem [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A : Finset V} {u : V} (hu : u ∈ A) (v : V) :
    domCount G (A.erase u) v + (if v ∈ closedNeighborFinsetOf G u then 1 else 0) =
      domCount G A v := by
  have hins := domCount_insert_of_notMem (G := G) (A := A.erase u) (Finset.notMem_erase u A) v
  rw [Finset.insert_erase hu] at hins
  exact hins.symm

private lemma inducedDeg_one_iso_matchingPattern {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∀ (k : ℕ) (A : Finset V), A.card = 2 * k → (∀ u ∈ A, inducedDeg G A u = 1) →
      Nonempty (G.induce (A : Set V) ≃g matchingPattern k) := by
  classical
  intro k
  induction k with
  | zero =>
    intro A hcard _
    have hA : A = ∅ := Finset.card_eq_zero.1 hcard
    subst hA
    refine ⟨{ toFun := fun x ↦ False.elim (by simpa using x.2)
              invFun := fun i ↦ Fin.elim0 i
              left_inv := fun x ↦ False.elim (by simpa using x.2)
              right_inv := fun i ↦ Fin.elim0 i
              map_rel_iff' := fun {a _} ↦ False.elim (by simpa using a.2) }⟩
  | succ k ih =>
    intro A hcard hdeg
    have hne : A.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨u, huA⟩ := hne
    obtain ⟨v, hvpair⟩ := Finset.card_eq_one.1 (hdeg u huA)
    have hvmem : v ∈ A.filter (G.Adj u) := by rw [hvpair]; simp
    obtain ⟨hvA, huv⟩ := Finset.mem_filter.1 hvmem
    have huv_ne : u ≠ v := huv.ne
    have hupair : A.filter (G.Adj v) = {u} := by
      have hu_in : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, huv.symm⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 (hdeg v hvA)
      rw [hw] at hu_in
      have huw : u = w := Finset.mem_singleton.1 hu_in
      rw [hw, ← huw]
    let A' : Finset V := (A.erase u).erase v
    have hv_in_erase : v ∈ A.erase u := Finset.mem_erase.2 ⟨huv_ne.symm, hvA⟩
    have hcard' : A'.card = 2 * k := by
      have h1 : (A.erase u).card = A.card - 1 := Finset.card_erase_of_mem huA
      have h2 : A'.card = (A.erase u).card - 1 := Finset.card_erase_of_mem hv_in_erase
      omega
    have hno_u : ∀ w ∈ A', ¬ G.Adj w u := by
      intro w hw hadj
      have hwA : w ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hw_in : w ∈ A.filter (G.Adj u) := Finset.mem_filter.2 ⟨hwA, hadj.symm⟩
      rw [hvpair] at hw_in
      have hwv : w = v := Finset.mem_singleton.1 hw_in
      exact (Finset.mem_erase.1 hw).1 hwv
    have hno_v : ∀ w ∈ A', ¬ G.Adj w v := by
      intro w hw hadj
      have hwA : w ∈ A := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hw_in : w ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨hwA, hadj.symm⟩
      rw [hupair] at hw_in
      have hwu : w = u := Finset.mem_singleton.1 hw_in
      exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase hw)).1 hwu
    have hdeg' : ∀ w ∈ A', inducedDeg G A' w = 1 := by
      intro w hw
      have hfilt : A'.filter (G.Adj w) = A.filter (G.Adj w) := by
        ext x
        simp only [Finset.mem_filter, A', Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, _, hxA⟩, hwx⟩
          exact ⟨hxA, hwx⟩
        · rintro ⟨hxA, hwx⟩
          refine ⟨⟨?_, ?_, hxA⟩, hwx⟩
          · rintro rfl; exact hno_v w hw hwx
          · rintro rfl; exact hno_u w hw hwx
      rw [inducedDeg, hfilt]
      exact hdeg w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw))
    obtain ⟨e'⟩ := ih A' hcard' hdeg'
    let toF : ↑(A : Set V) → Fin (2 * (k + 1)) := fun x ↦
      if hx_u : x.1 = u then ⟨2 * k, by omega⟩
      else if hx_v : x.1 = v then ⟨2 * k + 1, by omega⟩
      else
        have hx' : x.1 ∈ A' := Finset.mem_erase.2 ⟨hx_v, Finset.mem_erase.2 ⟨hx_u, x.2⟩⟩
        ⟨(e' ⟨x.1, hx'⟩).val, by omega⟩
    let invF : Fin (2 * (k + 1)) → ↑(A : Set V) := fun i ↦
      if hi : i.val < 2 * k then
        let x := e'.symm ⟨i.val, hi⟩
        ⟨x.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)⟩
      else if i.val = 2 * k then ⟨u, huA⟩
      else ⟨v, hvA⟩
    have hleft : Function.LeftInverse invF toF := by
      intro x
      apply Subtype.ext
      dsimp only [toF, invF]
      by_cases hxu : x.1 = u
      · simp only [hxu, ↓reduceDIte, lt_self_iff_false, ↓reduceIte]
      · by_cases hxv : x.1 = v
        · simp only [hxv, huv_ne.symm, ↓reduceDIte]
          have h1 : ¬ (2 * k + 1 < 2 * k) := by omega
          have h2 : 2 * k + 1 ≠ 2 * k := by omega
          simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
        · simp only [hxu, hxv, ↓reduceDIte]
          have hx' : x.1 ∈ A' := Finset.mem_erase.2 ⟨hxv, Finset.mem_erase.2 ⟨hxu, x.2⟩⟩
          have hlt : (e' ⟨x.1, hx'⟩).val < 2 * k := (e' ⟨x.1, hx'⟩).isLt
          simp only [hlt, ↓reduceDIte]
          have hfin : (⟨(e' ⟨x.1, hx'⟩).val, hlt⟩ : Fin (2 * k)) = e' ⟨x.1, hx'⟩ := Fin.ext rfl
          rw [hfin, RelIso.symm_apply_apply]
    have hright : Function.RightInverse invF toF := by
      intro i
      apply Fin.ext
      dsimp only [toF, invF]
      by_cases hi : i.val < 2 * k
      · simp only [hi, ↓reduceDIte]
        set y := e'.symm ⟨i.val, hi⟩
        have hyu : y.1 ≠ u := (Finset.mem_erase.1 (Finset.mem_of_mem_erase y.2)).1
        have hyv : y.1 ≠ v := (Finset.mem_erase.1 y.2).1
        change (if hx_u : y.1 = u then (⟨2 * k, by omega⟩ : Fin (2 * (k + 1)))
          else if hx_v : y.1 = v then ⟨2 * k + 1, by omega⟩
          else ⟨(e' ⟨y.1, Finset.mem_erase.2 ⟨hx_v, Finset.mem_erase.2 ⟨hx_u,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.2)⟩⟩⟩).val, by omega⟩).val = i.val
        simp only [hyu, ↓reduceDIte, hyv]
        have heq : (⟨y.1, Finset.mem_erase.2 ⟨hyv, Finset.mem_erase.2 ⟨hyu,
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase y.2)⟩⟩⟩ : ↑(A' : Set V)) = y :=
          Subtype.ext rfl
        rw [heq, RelIso.apply_symm_apply]
      · simp only [hi, ↓reduceDIte]
        by_cases h2k : i.val = 2 * k
        · simp only [h2k, ↓reduceIte, ↓reduceDIte]
        · have h2k1 : i.val = 2 * k + 1 := by omega
          simp only [h2k, ↓reduceIte]
          simp only [huv_ne.symm, ↓reduceDIte]
          exact h2k1.symm
    refine ⟨{ toFun := toF
              invFun := invF
              left_inv := hleft
              right_inv := hright
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    change (matchingPattern (k + 1)).Adj (toF a) (toF b) ↔ G.Adj a.1 b.1
    rw [matchingPattern_adj]
    dsimp only [toF]
    by_cases hau : a.1 = u
    · simp only [hau, ↓reduceDIte]
      by_cases hbu : b.1 = u
      · simp [hbu]
      · by_cases hbv : b.1 = v
        · simp only [hbv, huv_ne.symm, ↓reduceDIte, ne_eq, Fin.ext_iff]
          exact ⟨fun _ ↦ huv, fun _ ↦ ⟨by omega, by omega⟩⟩
        · simp only [hbu, hbv, ↓reduceDIte]
          have hb' : b.1 ∈ A' := Finset.mem_erase.2 ⟨hbv, Finset.mem_erase.2 ⟨hbu, b.2⟩⟩
          have hlt := (e' ⟨b.1, hb'⟩).isLt
          exact ⟨fun ⟨hdiv, _⟩ ↦ by dsimp at hdiv; omega,
            fun hadj ↦ False.elim (hno_u b.1 hb' hadj.symm)⟩
    · by_cases hav : a.1 = v
      · simp only [hav, huv_ne.symm, ↓reduceDIte]
        by_cases hbu : b.1 = u
        · simp only [hbu, ↓reduceDIte, ne_eq, Fin.ext_iff]
          exact ⟨fun _ ↦ huv.symm, fun _ ↦ ⟨by omega, by omega⟩⟩
        · by_cases hbv : b.1 = v
          · simp [hbv, huv_ne.symm]
          · simp only [hbu, hbv, ↓reduceDIte]
            have hb' : b.1 ∈ A' := Finset.mem_erase.2 ⟨hbv, Finset.mem_erase.2 ⟨hbu, b.2⟩⟩
            have hlt := (e' ⟨b.1, hb'⟩).isLt
            exact ⟨fun ⟨hdiv, _⟩ ↦ by dsimp at hdiv; omega,
              fun hadj ↦ False.elim (hno_v b.1 hb' hadj.symm)⟩
      · simp only [hau, hav, ↓reduceDIte]
        have ha' : a.1 ∈ A' := Finset.mem_erase.2 ⟨hav, Finset.mem_erase.2 ⟨hau, a.2⟩⟩
        have hlta := (e' ⟨a.1, ha'⟩).isLt
        by_cases hbu : b.1 = u
        · simp only [hbu, ↓reduceDIte]
          exact ⟨fun ⟨hdiv, _⟩ ↦ by dsimp at hdiv; omega,
            fun hadj ↦ False.elim (hno_u a.1 ha' hadj)⟩
        · by_cases hbv : b.1 = v
          · simp only [hbv, huv_ne.symm, ↓reduceDIte]
            exact ⟨fun ⟨hdiv, _⟩ ↦ by dsimp at hdiv; omega,
              fun hadj ↦ False.elim (hno_v a.1 ha' hadj)⟩
          · simp only [hbu, hbv, ↓reduceDIte]
            have hb' : b.1 ∈ A' := Finset.mem_erase.2 ⟨hbv, Finset.mem_erase.2 ⟨hbu, b.2⟩⟩
            have hiff := e'.map_rel_iff (a := ⟨a.1, ha'⟩) (b := ⟨b.1, hb'⟩)
            change (matchingPattern k).Adj (e' ⟨a.1, ha'⟩) (e' ⟨b.1, hb'⟩) ↔ G.Adj a.1 b.1 at hiff
            rw [matchingPattern_adj] at hiff
            rw [← hiff]
            simp only [ne_eq, Fin.ext_iff]

/-- **Complete Partial Matching Characterization (`main.tex:408`)**: a `2k`-vertex subset `A` is a
valid partial `M_k`-assignment iff `G[A]` is isomorphic to `M_k`. -/
theorem isPartialMatching_complete_iff_iso {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} :
    (IsPartialMatching G k A ∧ A.card = 2 * k) ↔
      Nonempty (G.induce (A : Set V) ≃g matchingPattern k) := by
  classical
  constructor
  · rintro ⟨⟨hdeg, hcap⟩, hcard⟩
    have hst : (startedVertices G A).card = 0 := by omega
    have hst_empty : startedVertices G A = ∅ := Finset.card_eq_zero.1 hst
    have hdeg1 : ∀ u ∈ A, inducedDeg G A u = 1 := by
      intro u huA
      have hle := hdeg u huA
      have hne0 : inducedDeg G A u ≠ 0 := by
        intro h0
        have : u ∈ startedVertices G A := Finset.mem_filter.2 ⟨huA, h0⟩
        rw [hst_empty] at this
        exact Finset.notMem_empty u this
      omega
    exact inducedDeg_one_iso_matchingPattern k A hcard hdeg1
  · rintro ⟨e⟩
    have hcard : A.card = 2 * k := by
      simpa [Fintype.card_coe] using Fintype.card_congr e.toEquiv
    have hdeg1 : ∀ u ∈ A, inducedDeg G A u = 1 := by
      intro u huA
      let i := e ⟨u, huA⟩
      let j := matchingPartner i
      let w := e.symm j
      have hfilt : A.filter (G.Adj u) = {w.1} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxA, hux⟩
          have hadj : (matchingPattern k).Adj i (e ⟨x, hxA⟩) :=
            e.map_rel_iff.2 hux
          have hjeq : e ⟨x, hxA⟩ = j := matchingPattern_adj_iff_eq_partner.1 hadj
          have hsub : (⟨x, hxA⟩ : ↑(A : Set V)) = w := by
            apply e.injective
            simp [w, hjeq]
          exact congrArg Subtype.val hsub
        · rintro rfl
          refine ⟨w.2, ?_⟩
          have hadj : (matchingPattern k).Adj i j := matchingPattern_adj_iff_eq_partner.2 rfl
          have : (G.induce (A : Set V)).Adj ⟨u, huA⟩ w := by
            rw [← e.map_rel_iff]
            simpa [i, w] using hadj
          exact this
      rw [inducedDeg, hfilt, Finset.card_singleton]
    have hst : startedVertices G A = ∅ := by
      ext u
      simp only [startedVertices, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huA
      rw [hdeg1 u huA]
      omega
    exact ⟨⟨fun u hu ↦ by rw [hdeg1 u hu], by rw [hst, hcard]; simp⟩, hcard⟩

/-- **Formalization Note Counterexample (`main.tex:422`)**: on `P_3` (`0 - 1 - 2`) with `k = 2`
and partial matching `A = {0, 1}` (one finished edge), the unassigned vertex `v = 2` has
`D = domCount = 1`, yet `A ∪ {2}` is not a valid partial matching because vertex `1` acquires
induced degree `2`. -/
theorem matching_D_eq_one_finished_counterexample :
    let A : Finset (Fin 3) := {0, 1}
    IsPartialMatching (pathPattern 3) 2 A ∧
    (2 : Fin 3) ∉ A ∧
    domCount (pathPattern 3) A 2 = 1 ∧
    ¬ IsPartialMatching (pathPattern 3) 2 (insert 2 A) := by
  decide

/-- If `v ∉ A` is dominated by at least `2` vertices of `A`, inserting `v` cannot yield a valid
partial matching (`main.tex:422`). -/
theorem not_isPartialMatching_insert_of_two_le [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {v : V} (hv : v ∉ A)
    (hD : 2 ≤ domCount G A v) :
    ¬ IsPartialMatching G k (insert v A) := by
  intro ⟨hdeg, _⟩
  have hdv := hdeg v (Finset.mem_insert_self v A)
  have hfilt : (insert v A).filter (G.Adj v) = A.filter (G.Adj v) := by
    rw [Finset.filter_insert]
    simp
  rw [inducedDeg, hfilt] at hdv
  rw [domCount_eq_inducedDeg_of_notMem hv, inducedDeg] at hD
  omega

/-- **Exact Matching Extension Characterization (`main.tex:422`, repaired)**: for a valid partial
`M_k`-assignment `A` and `v ∉ A`, `insert v A` is a valid partial `M_k`-assignment iff either:
1. `D = 0` and `|A| + |started(A)| + 2 ≤ 2k` (starts a new edge), or
2. `D = 1` and the unique neighbor `w ∈ A` of `v` belongs to `startedVertices G A` (finishes that
   started edge). -/
theorem isPartialMatching_insert_iff [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {A : Finset V} (hA : IsPartialMatching G k A) {v : V} (hv : v ∉ A) :
    IsPartialMatching G k (insert v A) ↔
      (domCount G A v = 0 ∧ A.card + (startedVertices G A).card + 2 ≤ 2 * k) ∨
      (domCount G A v = 1 ∧ ∃ w ∈ startedVertices G A, G.Adj v w) := by
  have hD_eq : domCount G A v = (A.filter (G.Adj v)).card := by
    rw [domCount_eq_inducedDeg_of_notMem hv, inducedDeg]
  have hdeg_v : inducedDeg G (insert v A) v = (A.filter (G.Adj v)).card := by
    rw [inducedDeg, Finset.filter_insert]
    simp
  have hdeg_old : ∀ u ∈ A,
      inducedDeg G (insert v A) u = inducedDeg G A u + if G.Adj u v then 1 else 0 := by
    intro u _
    rw [inducedDeg, inducedDeg, Finset.filter_insert]
    split_ifs with hadj
    · have hnot : v ∉ A.filter (G.Adj u) := fun h ↦ hv (Finset.mem_filter.1 h).1
      rw [Finset.card_insert_of_notMem hnot]
    · simp
  constructor
  · intro ⟨hdeg', hcap'⟩
    have hdv_le : (A.filter (G.Adj v)).card ≤ 1 := by
      rw [← hdeg_v]
      exact hdeg' v (Finset.mem_insert_self v A)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hdv_le with h0 | h1
    · left
      refine ⟨by rw [hD_eq, h0], ?_⟩
      have hno : ∀ u ∈ A, ¬ G.Adj u v := by
        intro u huA hadj
        have hmem : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj.symm⟩
        rw [Finset.card_eq_zero.1 h0] at hmem
        exact Finset.notMem_empty u hmem
      have hst' : startedVertices G (insert v A) = insert v (startedVertices G A) := by
        ext u
        simp only [startedVertices, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huA, hdu⟩
          · exact Or.inl rfl
          · right
            refine ⟨huA, ?_⟩
            rw [hdeg_old u huA] at hdu
            simpa only [hno u huA, ↓reduceIte, add_zero] using hdu
        · rintro (rfl | ⟨huA, hdu⟩)
          · exact ⟨Or.inl rfl, by rw [hdeg_v, h0]⟩
          · refine ⟨Or.inr huA, ?_⟩
            rw [hdeg_old u huA]
            simp only [hno u huA, ↓reduceIte, add_zero, hdu]
      have hvst : v ∉ startedVertices G A := fun h ↦ hv (Finset.mem_filter.1 h).1
      rw [hst', Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvst] at hcap'
      omega
    · right
      refine ⟨by rw [hD_eq, h1], ?_⟩
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 h1
      have hwmem : w ∈ A.filter (G.Adj v) := by rw [hw]; simp
      obtain ⟨hwA, hvw⟩ := Finset.mem_filter.1 hwmem
      have hdw' := hdeg' w (Finset.mem_insert_of_mem hwA)
      rw [hdeg_old w hwA] at hdw'
      simp only [hvw.symm, ↓reduceIte] at hdw'
      have hdw0 : inducedDeg G A w = 0 := by omega
      exact ⟨w, Finset.mem_filter.2 ⟨hwA, hdw0⟩, hvw⟩
  · rintro (⟨hD0, hcap0⟩ | ⟨hD1, w, hwst, hvw⟩)
    · have h0 : (A.filter (G.Adj v)).card = 0 := by omega
      have hno : ∀ u ∈ A, ¬ G.Adj u v := by
        intro u huA hadj
        have hmem : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj.symm⟩
        rw [Finset.card_eq_zero.1 h0] at hmem
        exact Finset.notMem_empty u hmem
      have hst' : startedVertices G (insert v A) = insert v (startedVertices G A) := by
        ext u
        simp only [startedVertices, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | huA, hdu⟩
          · exact Or.inl rfl
          · right
            refine ⟨huA, ?_⟩
            rw [hdeg_old u huA] at hdu
            simpa only [hno u huA, ↓reduceIte, add_zero] using hdu
        · rintro (rfl | ⟨huA, hdu⟩)
          · exact ⟨Or.inl rfl, by rw [hdeg_v, h0]⟩
          · refine ⟨Or.inr huA, ?_⟩
            rw [hdeg_old u huA]
            simp only [hno u huA, ↓reduceIte, add_zero, hdu]
      have hvst : v ∉ startedVertices G A := fun h ↦ hv (Finset.mem_filter.1 h).1
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hu with rfl | huA
        · rw [hdeg_v, h0]; omega
        · rw [hdeg_old u huA]
          simp only [hno u huA, ↓reduceIte, add_zero]
          exact hA.1 u huA
      · rw [hst', Finset.card_insert_of_notMem hv, Finset.card_insert_of_notMem hvst]
        omega
    · have h1 : (A.filter (G.Adj v)).card = 1 := by omega
      obtain ⟨hwA, hdw0⟩ := Finset.mem_filter.1 hwst
      have hw_only : A.filter (G.Adj v) = {w} := by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 h1
        have hw_in : w ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨hwA, hvw⟩
        rw [hz] at hw_in
        rw [hz, Finset.mem_singleton.1 hw_in]
      have hno_other : ∀ u ∈ A, u ≠ w → ¬ G.Adj u v := by
        intro u huA huw hadj
        have hmem : u ∈ A.filter (G.Adj v) := Finset.mem_filter.2 ⟨huA, hadj.symm⟩
        rw [hw_only] at hmem
        exact huw (Finset.mem_singleton.1 hmem)
      have hst' : startedVertices G (insert v A) = (startedVertices G A).erase w := by
        ext u
        simp only [startedVertices, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨rfl | huA, hdu⟩
          · rw [hdeg_v, h1] at hdu; omega
          · by_cases huw : u = w
            · subst huw
              rw [hdeg_old u huA] at hdu
              simp only [hvw.symm, ↓reduceIte] at hdu
              omega
            · refine ⟨huw, huA, ?_⟩
              rw [hdeg_old u huA] at hdu
              simpa only [hno_other u huA huw, ↓reduceIte, add_zero] using hdu
        · rintro ⟨huw, huA, hdu⟩
          refine ⟨Or.inr huA, ?_⟩
          rw [hdeg_old u huA]
          simp only [hno_other u huA huw, ↓reduceIte, add_zero, hdu]
      refine ⟨fun u hu ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hu with rfl | huA
        · rw [hdeg_v, h1]
        · rw [hdeg_old u huA]
          by_cases huw : u = w
          · subst huw
            simp only [hvw.symm, ↓reduceIte, hdw0, zero_add, le_refl]
          · simp only [hno_other u huA huw, ↓reduceIte, add_zero]
            exact hA.1 u huA
      · rw [hst', Finset.card_insert_of_notMem hv, Finset.card_erase_of_mem hwst]
        have hpos : 0 < (startedVertices G A).card := Finset.card_pos.2 ⟨w, hwst⟩
        have hcap := hA.2
        omega

end MatchingPartialState

section MatchingBranchingRules

variable {V : Type*}

/-- `A` is extendable to a dominating `M_k`-pattern in `G`. -/
def IsExtendableMatching (G : SimpleGraph V) (k : ℕ) (A : Finset V) : Prop :=
  ∃ M : Finset V, A ⊆ M ∧ IsDominatingPattern G (matchingPattern k) (M : Set V)

/-- Characterization of `IsExtendableMatching`. -/
theorem isExtendableMatching_iff {G : SimpleGraph V} {k : ℕ} {A : Finset V} :
    IsExtendableMatching G k A ↔
      ∃ M : Finset V, A ⊆ M ∧ IsDominatingPattern G (matchingPattern k) (M : Set V) := by
  rfl

/-- Every extendable set is a valid partial matching. -/
theorem IsExtendableMatching.isPartialMatching {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} (h : IsExtendableMatching G k A) :
    IsPartialMatching G k A := by
  classical
  obtain ⟨M, hAM, hM⟩ := h
  have hMpm : IsPartialMatching G k M ∧ M.card = 2 * k :=
    isPartialMatching_complete_iff_iso.2 (isDominatingPattern_iff.1 hM).2
  have hdegM : ∀ u ∈ M, inducedDeg G M u = 1 := by
    intro u huM
    have hst0 : (startedVertices G M).card = 0 := by
      have := hMpm.1.2; omega
    have hst_emp : startedVertices G M = ∅ := Finset.card_eq_zero.1 hst0
    have hle := hMpm.1.1 u huM
    have hne : inducedDeg G M u ≠ 0 := fun h0 ↦ by
      have : u ∈ startedVertices G M := Finset.mem_filter.2 ⟨huM, h0⟩
      rw [hst_emp] at this; exact Finset.notMem_empty u this
    omega
  have hdegA : ∀ u ∈ A, inducedDeg G A u ≤ 1 := fun u huA ↦ by
    calc
      inducedDeg G A u = (A.filter (G.Adj u)).card := rfl
      _ ≤ (M.filter (G.Adj u)).card := Finset.card_le_card (Finset.filter_subset_filter _ hAM)
      _ = 1 := hdegM u (hAM huA)
  -- Each started vertex `w ∈ startedVertices G A` has a unique partner `p(w) ∈ M \ A`,
  -- and distinct started vertices have distinct partners (since `G[M]` is 1-regular).
  have hpartner : ∀ w ∈ startedVertices G A, ∃ x ∈ M \ A, G.Adj w x := by
    intro w hwst
    obtain ⟨hwA, hdw0⟩ := Finset.mem_filter.1 hwst
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (hdegM w (hAM hwA))
    have hxmem : x ∈ M.filter (G.Adj w) := by rw [hx]; simp
    obtain ⟨hxM, hwx⟩ := Finset.mem_filter.1 hxmem
    have hxnotA : x ∉ A := by
      intro hxA
      have : x ∈ A.filter (G.Adj w) := Finset.mem_filter.2 ⟨hxA, hwx⟩
      rw [Finset.card_eq_zero.1 hdw0] at this
      exact Finset.notMem_empty x this
    exact ⟨x, Finset.mem_sdiff.2 ⟨hxM, hxnotA⟩, hwx⟩
  have hst_le : (startedVertices G A).card ≤ (M \ A).card := by
    classical
    refine Finset.card_le_card_of_injOn
      (fun w ↦ if hw : w ∈ startedVertices G A then Classical.choose (hpartner w hw) else w)
      (fun w hw ↦ by
        simp only [Finset.mem_coe] at hw ⊢
        simp only [hw, dite_true]
        exact (Classical.choose_spec (hpartner w hw)).1)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ by
        simp only [Finset.mem_coe] at hw₁ hw₂
        simp only [hw₁, hw₂, dite_true] at heq
        set x := Classical.choose (hpartner w₁ hw₁)
        have hxM : x ∈ M := (Finset.mem_sdiff.1 (Classical.choose_spec (hpartner w₁ hw₁)).1).1
        have h1 : w₁ ∈ M.filter (G.Adj x) :=
          Finset.mem_filter.2 ⟨hAM (Finset.mem_filter.1 hw₁).1,
            (Classical.choose_spec (hpartner w₁ hw₁)).2.symm⟩
        have h2 : w₂ ∈ M.filter (G.Adj x) :=
          Finset.mem_filter.2 ⟨hAM (Finset.mem_filter.1 hw₂).1, by
            rw [heq]
            exact (Classical.choose_spec (hpartner w₂ hw₂)).2.symm⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.1 (hdegM x hxM)
        rw [hz] at h1 h2
        exact (Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm)
  have hdiff : A.card + (M \ A).card = M.card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hAM]
  exact ⟨hdegA, by omega⟩

/-- **Safety of `DominationRule` for Matchings (`main.tex:410`)**: for any undominated vertex
`v ∉ N_G[A]`, if `A` is extendable to a dominating `M_k`, then some `u ∈ N_G[v]` with `u ∉ A`
extends `A` to a dominating `M_k`. -/
theorem matching_dominationRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {v : V}
    (hv : v ∉ closedNeighborFinsetOfSet G A) (hext : IsExtendableMatching G k A) :
    ∃ u ∈ closedNeighborFinsetOf G v, u ∉ A ∧ IsExtendableMatching G k (insert u A) := by
  obtain ⟨M, hAM, hM⟩ := hext
  have hv' : v ∉ closedNeighborSetOfSet G (A : Set V) := by
    rwa [← coe_closedNeighborFinsetOfSet, Finset.mem_coe]
  obtain ⟨_, u, ⟨huM, hunotA⟩, huv⟩ :=
    exists_mem_closedNeighbor_undominated hv' (isDominatingPattern_iff.1 hM).1
  have huN : u ∈ closedNeighborFinsetOf G v := by
    rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
  exact ⟨u, huN, hunotA, M, Finset.insert_subset_iff.2 ⟨huM, hAM⟩, hM⟩

/-- **Safety of `ExtensionRule` for Matchings (`main.tex:411`)**: for any started (isolated in `A`)
vertex `w ∈ startedVertices G A`, if `A` is extendable to a dominating `M_k`, then some
`u ∈ N_G(w)` with `u ∉ A` extends `A` to a dominating `M_k`. -/
theorem matching_extensionRule_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} {w : V}
    (hw : w ∈ startedVertices G A) (hext : IsExtendableMatching G k A) :
    ∃ u ∈ G.neighborFinset w, u ∉ A ∧ IsExtendableMatching G k (insert u A) := by
  obtain ⟨M, hAM, hM⟩ := hext
  have hMpm : IsPartialMatching G k M ∧ M.card = 2 * k :=
    isPartialMatching_complete_iff_iso.2 (isDominatingPattern_iff.1 hM).2
  have hst0 : startedVertices G M = ∅ := Finset.card_eq_zero.1 (by have := hMpm.1.2; omega)
  obtain ⟨hwA, hdw0⟩ := Finset.mem_filter.1 hw
  have hdwM : inducedDeg G M w = 1 := by
    have hle := hMpm.1.1 w (hAM hwA)
    have hne : inducedDeg G M w ≠ 0 := fun h0 ↦ by
      have : w ∈ startedVertices G M := Finset.mem_filter.2 ⟨hAM hwA, h0⟩
      rw [hst0] at this; exact Finset.notMem_empty w this
    omega
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hdwM
  have humem : u ∈ M.filter (G.Adj w) := by rw [hu]; simp
  obtain ⟨huM, hwu⟩ := Finset.mem_filter.1 humem
  have hunotA : u ∉ A := by
    intro huA
    have : u ∈ A.filter (G.Adj w) := Finset.mem_filter.2 ⟨huA, hwu⟩
    rw [Finset.card_eq_zero.1 hdw0] at this
    exact Finset.notMem_empty u this
  exact ⟨u, (SimpleGraph.mem_neighborFinset G w u).2 hwu, hunotA,
    M, Finset.insert_subset_iff.2 ⟨huM, hAM⟩, hM⟩

/-- **Exhaustiveness of `DominationRule` + `ExtensionRule` for Matchings (`main.tex:409-412`)**:
if `A` is a partial `M_k`-matching with `|A| < 2k` that ALREADY dominates `G` and has no started
vertices, then `A` cannot be extended to any induced `M_k` (every external vertex is adjacent to
an already finished vertex of `A`, which would create a vertex of degree `≥ 2`). -/
theorem not_isExtendableMatching_of_dominating_no_started {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V}
    (hpm : IsPartialMatching G k A) (hlt : A.card < 2 * k)
    (hdom : G.IsDominatingSet (A : Set V)) (hnostart : startedVertices G A = ∅) :
    ¬ IsExtendableMatching G k A := by
  classical
  intro ⟨M, hAM, hM⟩
  have hMpm : IsPartialMatching G k M ∧ M.card = 2 * k :=
    isPartialMatching_complete_iff_iso.2 (isDominatingPattern_iff.1 hM).2
  have hdiff_ne : (M \ A).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hMA : M ⊆ A := Finset.sdiff_eq_empty_iff_subset.1 hemp
    have : M.card ≤ A.card := Finset.card_le_card hMA
    omega
  obtain ⟨x, hx⟩ := hdiff_ne
  obtain ⟨hxM, hxnotA⟩ := Finset.mem_sdiff.1 hx
  rcases SimpleGraph.isDominatingSet_iff.1 hdom x with hxA | ⟨a, haA, hxa⟩
  · exact hxnotA hxA
  · have hda1 : inducedDeg G A a = 1 := by
      have hle := hpm.1 a haA
      have hne0 : inducedDeg G A a ≠ 0 := fun h0 ↦ by
        have : a ∈ startedVertices G A := Finset.mem_filter.2 ⟨haA, h0⟩
        rw [hnostart] at this; exact Finset.notMem_empty a this
      omega
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 hda1
    have hbmem : b ∈ A.filter (G.Adj a) := by rw [hb]; simp
    obtain ⟨hbA, hab⟩ := Finset.mem_filter.1 hbmem
    have hxb : x ≠ b := fun h ↦ hxnotA (h ▸ hbA)
    have hsub : ({x, b} : Finset V) ⊆ M.filter (G.Adj a) := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyb
      · exact Finset.mem_filter.2 ⟨hxM, hxa.symm⟩
      · rw [Finset.mem_singleton.1 hyb]
        exact Finset.mem_filter.2 ⟨hAM hbA, hab⟩
    have h2 : 2 ≤ inducedDeg G M a := by
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hxb] at this
    have hle1 := hMpm.1.1 a (hAM haA)
    omega

/-- Branching candidate selection for `BnB-Solver for Matchings` (`main.tex:409-422`): picks the
smaller candidate finset among the minimum-degree `DominationRule` and `ExtensionRule` pivots
(when available), filtered to valid extensions maintaining `IsPartialMatching G k`. -/
noncomputable def matchingNextCandidates [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (A : Finset V) : Finset V :=
  let undom : Finset V := Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A
  let started : Finset V := startedVertices G A
  let raw : Finset V :=
    if hU : undom.Nonempty then
      let vDom := Classical.choose (undom.exists_min_image (fun v ↦ G.degree v) hU)
      let cDom := closedNeighborFinsetOf G vDom
      if hS : started.Nonempty then
        let wExt := Classical.choose (started.exists_min_image (fun w ↦ G.degree w) hS)
        let cExt := G.neighborFinset wExt
        if cDom.card ≤ cExt.card then cDom else cExt
      else cDom
    else if hS : started.Nonempty then
      let wExt := Classical.choose (started.exists_min_image (fun w ↦ G.degree w) hS)
      G.neighborFinset wExt
    else ∅
  raw.filter fun v ↦ v ∉ A ∧ IsPartialMatching G k (insert v A)

/-- Safety of `matchingNextCandidates`: if `A` is an incomplete extendable partial matching, then
`matchingNextCandidates G k A` contains a vertex `u ∉ A` keeping extendability. -/
theorem matchingNextCandidates_safe [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {A : Finset V} (hlt : A.card < 2 * k)
    (hext : IsExtendableMatching G k A) :
    ∃ u ∈ matchingNextCandidates G k A, u ∉ A ∧ IsExtendableMatching G k (insert u A) := by
  let undom : Finset V := Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A
  let started : Finset V := startedVertices G A
  have hdom_branch : ∀ hU : undom.Nonempty,
      let vDom := Classical.choose (undom.exists_min_image (fun v ↦ G.degree v) hU)
      ∃ u ∈ closedNeighborFinsetOf G vDom, u ∉ A ∧ IsExtendableMatching G k (insert u A) := by
    intro hU
    have hvU : Classical.choose (undom.exists_min_image (fun v ↦ G.degree v) hU) ∈ undom :=
      (Classical.choose_spec (undom.exists_min_image (fun v ↦ G.degree v) hU)).1
    exact matching_dominationRule_safe (Finset.mem_filter.1 hvU).2 hext
  have hext_branch : ∀ hS : started.Nonempty,
      let wExt := Classical.choose (started.exists_min_image (fun w ↦ G.degree w) hS)
      ∃ u ∈ G.neighborFinset wExt, u ∉ A ∧ IsExtendableMatching G k (insert u A) := by
    intro hS
    have hwS : Classical.choose (started.exists_min_image (fun w ↦ G.degree w) hS) ∈ started :=
      (Classical.choose_spec (started.exists_min_image (fun w ↦ G.degree w) hS)).1
    exact matching_extensionRule_safe hwS hext
  unfold matchingNextCandidates
  dsimp only
  by_cases hU : (Finset.univ.filter fun v ↦ v ∉ closedNeighborFinsetOfSet G A).Nonempty
  · by_cases hS : (startedVertices G A).Nonempty
    · simp only [hU, ↓reduceDIte, hS]
      split_ifs
      · obtain ⟨u, hu, hunotA, hext'⟩ := hdom_branch hU
        exact ⟨u, Finset.mem_filter.2 ⟨hu, hunotA, hext'.isPartialMatching⟩, hunotA, hext'⟩
      · obtain ⟨u, hu, hunotA, hext'⟩ := hext_branch hS
        exact ⟨u, Finset.mem_filter.2 ⟨hu, hunotA, hext'.isPartialMatching⟩, hunotA, hext'⟩
    · simp only [hU, ↓reduceDIte, hS]
      obtain ⟨u, hu, hunotA, hext'⟩ := hdom_branch hU
      exact ⟨u, Finset.mem_filter.2 ⟨hu, hunotA, hext'.isPartialMatching⟩, hunotA, hext'⟩
  · by_cases hS : (startedVertices G A).Nonempty
    · simp only [hU, ↓reduceDIte, hS]
      obtain ⟨u, hu, hunotA, hext'⟩ := hext_branch hS
      exact ⟨u, Finset.mem_filter.2 ⟨hu, hunotA, hext'.isPartialMatching⟩, hunotA, hext'⟩
    · exfalso
      have hdomA : G.IsDominatingSet (A : Set V) := by
        rw [SimpleGraph.isDominatingSet_iff]
        intro v
        have hv : v ∉ undom := fun h ↦ hU ⟨v, h⟩
        simp only [undom, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hv
        simpa [mem_closedNeighborFinsetOfSet_iff, Finset.mem_coe] using hv
      have hnostart : startedVertices G A = ∅ := Finset.not_nonempty_iff_eq_empty.1 hS
      exact not_isExtendableMatching_of_dominating_no_started hext.isPartialMatching hlt hdomA
        hnostart hext

/-- Recursive search kernel of the tailored **BnB-Solver for Matchings** (`main.tex:401-422`). -/
noncomputable def matchingBnBExtend [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (S : Finset V) :
    ℕ → Finset V → Option (Finset V)
  | fuel, A =>
    if A.card = 2 * k then
      if G.IsDominatingSet (A : Set V) then some A else none
    else if 2 * k < A.card + (undominatedThreeScattered G S A).card then
      none
    else
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        (matchingNextCandidates G k A).toList.findSome? fun u ↦
          matchingBnBExtend G k S fuel' (insert u A)

/-- Entry point for the tailored **BnB-Solver for Matchings** (`main.tex:407-422`), starting from
a low-degree dominator `v₀` (single-orbit start) and `3`-scattered set `S`. -/
noncomputable def matchingBnBSolve [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v₀ : V) (S : Finset V) :
    Option (Finset V) :=
  if k = 0 then
    if G.IsDominatingSet ((∅ : Finset V) : Set V) then some ∅ else none
  else
    (closedNeighborFinsetOf G v₀).toList.findSome? fun u ↦
      matchingBnBExtend G k S (2 * k - 1) {u}

private lemma matchingBnBExtend_sound [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} :
    ∀ (fuel : ℕ) (A : Finset V), IsPartialMatching G k A →
      ∀ M, matchingBnBExtend G k S fuel A = some M →
        IsDominatingPattern G (matchingPattern k) (M : Set V) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hA M hres
    unfold matchingBnBExtend at hres
    by_cases hcard : A.card = 2 * k
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (A : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact isDominatingPattern_iff.2 ⟨hdom, isPartialMatching_complete_iff_iso.1 ⟨hA, hcard⟩⟩
      · simp only [hdom, ↓reduceIte] at hres; cases hres
    · simp only [hcard, ↓reduceIte, ite_self] at hres; cases hres
  | succ fuel' ih =>
    intro A hA M hres
    unfold matchingBnBExtend at hres
    by_cases hcard : A.card = 2 * k
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hdom : G.IsDominatingSet (A : Set V)
      · simp only [hdom, ↓reduceIte, Option.some.injEq] at hres
        subst hres
        exact isDominatingPattern_iff.2 ⟨hdom, isPartialMatching_complete_iff_iso.1 ⟨hA, hcard⟩⟩
      · simp only [hdom, ↓reduceIte] at hres; cases hres
    · simp only [hcard, ↓reduceIte] at hres
      by_cases hpr : 2 * k < A.card + (undominatedThreeScattered G S A).card
      · simp only [hpr, ↓reduceIte] at hres; cases hres
      · simp only [hpr, ↓reduceIte] at hres
        obtain ⟨_, u, _, hsplit, hrec, _⟩ := List.findSome?_eq_some_iff.1 hres
        have hu : u ∈ matchingNextCandidates G k A :=
          Finset.mem_toList.1 (by rw [hsplit]; simp)
        have hA' : IsPartialMatching G k (insert u A) := by
          unfold matchingNextCandidates at hu
          exact (Finset.mem_filter.1 hu).2.2
        exact ih (insert u A) hA' M hrec

private lemma matchingBnBExtend_complete [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} {S : Finset V} (hS : IsThreeScattered G (S : Set V)) :
    ∀ (fuel : ℕ) (A : Finset V), 2 * k - A.card ≤ fuel → IsExtendableMatching G k A →
      (matchingBnBExtend G k S fuel A).isSome = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hfuel hext
    have hle : A.card ≤ 2 * k := by
      have := hext.isPartialMatching.2; omega
    have hcard : A.card = 2 * k := by omega
    obtain ⟨M, hAM, hM⟩ := hext
    have hMcard : M.card = 2 * k := by
      simpa using hM.card_eq
    have hMA : A = M := Finset.eq_of_subset_of_card_le hAM (by omega)
    have hdom : G.IsDominatingSet (A : Set V) := hMA ▸ (isDominatingPattern_iff.1 hM).1
    unfold matchingBnBExtend
    simp only [hcard, ↓reduceIte, hdom, Option.isSome_some]
  | succ fuel' ih =>
    intro A hfuel hext
    unfold matchingBnBExtend
    by_cases hcard : A.card = 2 * k
    · obtain ⟨M, hAM, hM⟩ := hext
      have hMcard : M.card = 2 * k := by simpa using hM.card_eq
      have hMA : A = M := Finset.eq_of_subset_of_card_le hAM (by omega)
      have hdom : G.IsDominatingSet (A : Set V) := hMA ▸ (isDominatingPattern_iff.1 hM).1
      simp only [hcard, ↓reduceIte, hdom, Option.isSome_some]
    · have hnotpr : ¬ (2 * k < A.card + (undominatedThreeScattered G S A).card) := by
        intro hgt
        obtain ⟨M, hAM, hM⟩ := hext
        have hMcard : M.card = 2 * k := by simpa using hM.card_eq
        exact no_dominatingSet_of_undominated_threeScattered_gt hS hgt
          ⟨M, hAM, by omega, (isDominatingPattern_iff.1 hM).1⟩
      simp only [hcard, ↓reduceIte, hnotpr]
      have hlt : A.card < 2 * k := by
        have := hext.isPartialMatching.2; omega
      obtain ⟨u, hu, hunotA, hext'⟩ := matchingNextCandidates_safe hlt hext
      have hcard' : (insert u A).card = A.card + 1 := Finset.card_insert_of_notMem hunotA
      have hrec := ih (insert u A) (by omega) hext'
      exact List.findSome?_isSome_iff.2 ⟨u, Finset.mem_toList.2 hu, hrec⟩

/-- **Soundness and Completeness of `BnB-Solver for Matchings` (`main.tex:401-422`)**:
for any finite graph `G`, `k : ℕ`, pivot vertex `v₀ : V`, and `3`-scattered set `S`,
`matchingBnBSolve G k v₀ S` succeeds iff `G` has a dominating `k`-matching `M_k`. -/
theorem matchingBnBSolve_isSome_iff [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} {v₀ : V} {S : Finset V}
    (hS : IsThreeScattered G (S : Set V)) :
    (matchingBnBSolve G k v₀ S).isSome = true ↔ HasDominatingPattern G (matchingPattern k) := by
  classical
  by_cases hk : k = 0
  · subst hk
    unfold matchingBnBSolve
    simp only [↓reduceIte]
    constructor
    · intro h
      by_cases hdom : G.IsDominatingSet ((∅ : Finset V) : Set V)
      · have hiso : Nonempty (G.induce ((∅ : Finset V) : Set V) ≃g matchingPattern 0) :=
          isPartialMatching_complete_iff_iso.1
            ⟨⟨fun _ hu ↦ False.elim (Finset.notMem_empty _ hu),
              by simp [startedVertices]⟩, rfl⟩
        exact hasDominatingPattern_iff.2 ⟨((∅ : Finset V) : Set V),
          isDominatingPattern_iff.2 ⟨hdom, hiso⟩⟩
      · simp only [hdom, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at h
    · intro hhas
      obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
      obtain ⟨hTdom, ⟨e⟩⟩ := isDominatingPattern_iff.1 hT
      have hTempty : T = ((∅ : Finset V) : Set V) := by
        ext x
        simp only [Finset.coe_empty, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact Fin.elim0 (e ⟨x, hx⟩)
      rw [hTempty] at hTdom
      simp only [hTdom, ↓reduceIte, Option.isSome_some]
  · unfold matchingBnBSolve
    simp only [hk, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨u, _, hu⟩ := List.findSome?_isSome_iff.1 h
      obtain ⟨M, hM⟩ := Option.isSome_iff_exists.1 hu
      have hsingle : IsPartialMatching G k ({u} : Finset V) := by
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · rw [Finset.mem_singleton.1 hx]
          have h0 : inducedDeg G ({u} : Finset V) u = 0 := by
            simp [inducedDeg]
          omega
        · have hst : (startedVertices G ({u} : Finset V)).card ≤ 1 := by
            rw [startedVertices]
            exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp)
          simp only [Finset.card_singleton]
          omega
      exact hasDominatingPattern_iff.2 ⟨(M : Set V), matchingBnBExtend_sound (2 * k - 1) {u}
        hsingle M hM⟩
    · intro hhas
      obtain ⟨T, hT⟩ := hasDominatingPattern_iff.1 hhas
      let M : Finset V := T.toFinset
      have hMT : (M : Set V) = T := Set.coe_toFinset T
      have hM : IsDominatingPattern G (matchingPattern k) (M : Set V) := hMT.symm ▸ hT
      obtain ⟨u, huM, huv₀⟩ :=
        dominatingSet_inter_closedNeighbor_nonempty (isDominatingPattern_iff.1 hM).1 v₀
      have huN : u ∈ closedNeighborFinsetOf G v₀ := by
        rwa [← Finset.mem_coe, coe_closedNeighborFinsetOf]
      have hext1 : IsExtendableMatching G k ({u} : Finset V) :=
        ⟨M, Finset.singleton_subset_iff.2 huM, hM⟩
      have hrec := matchingBnBExtend_complete hS (2 * k - 1) {u}
        (by simp) hext1
      exact List.findSome?_isSome_iff.2 ⟨u, Finset.mem_toList.2 huN, hrec⟩

end MatchingBranchingRules

end Papers.arxiv_2510_12232
