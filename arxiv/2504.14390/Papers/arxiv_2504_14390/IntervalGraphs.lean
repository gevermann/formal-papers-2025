module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14390.IntervalGreedy

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Polynomial-Time Multiset Defensive Domination on Interval Graphs (Section 3, Theorem 2)

Formalizes **Theorem 2** (`\label{thm:interval}`, `defensive_domination.tex:250, 473`) of
*A Note on the Complexity of Defensive Domination* (`arXiv:2504.14390`) under standard Lean axioms
on canonical `Cslib.Complexity` and `IsIntervalGraph` carriers:
`DefensiveDominatingMultiset` belongs to `P` when the input graph is given by a closed-interval
representation `I₁, …, I_n` (`defensive_domination.tex:476`), and every finite interval graph
(`IsIntervalGraph`) admits such a representation.

## Main definitions

* `IntervalMultisetDomInstance`, `encIntervalMultisetDom`: an interval-represented instance
  `(intervals, attackSize, defenseSize)` and its framed binary encoding.
* `IntervalMultisetDomInstance.toFinGraph`, `IntervalMultisetDomInstance.toDefensiveDomInstance`:
  the intersection graph on `Fin x.intervals.length` and the corresponding encoded
  `DefensiveDomInstance`.
* `intervalDefensiveDominatingMultiset`: `DefensiveDominatingMultiset` on interval-represented
  graphs (`defensive_domination.tex:250, 473–476`).
* `execGreedyDefense`, `intervalMultisetDomDecider`: executable polynomial-time implementation of
  **Algorithm 1** (`\label{alg:greedy}`, `defensive_domination.tex:483`) and the resulting decision
  procedure.

## Main results

* `IntervalMultisetDomInstance.isIntervalGraph_toFinGraph`,
  `exists_intervalMultisetDomInstance_of_isIntervalGraph`,
  `mem_intervalDefensiveDominatingMultiset_iff_toDefensiveDom`: exact equivalence between finite
  real interval graphs (`IsIntervalGraph`), `IntervalMultisetDomInstance`, and
  `defensiveDominatingMultiset`.
* `execGreedyDefense_eq_map_greedyDefenseList`, `computableInPolyTime_execGreedyDefense`,
  `intervalMultisetDomDecider_eq_true_iff`, `computableInPolyTime_intervalMultisetDomDecider`:
  agreement of the executable greedy algorithm with `greedyDefense` and its polynomial-time
  computability.
* `intervalDefensiveDominatingMultiset_mem_P`: **Theorem 2** (`\label{thm:interval}`,
  `defensive_domination.tex:250, 473`) — `intervalDefensiveDominatingMultiset ∈ P`.
* `intervalDefensiveDominatingMultiset_pathFour_witness`: non-degenerate positive and negative
  witness on the 4-vertex path `P₄` with attack size `k = 3`.
-/

public section

namespace Papers.arxiv_2504_14390

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 1. Encoded interval-represented instances and bridge to `IsIntervalGraph` -/

/-- An instance `(intervals, attackSize, defenseSize)` of `DefensiveDominatingMultiset` on an
interval graph given in closed-interval representation `I₁, …, I_n`
(`defensive_domination.tex:476`). -/
@[ext]
structure IntervalMultisetDomInstance where
  /-- List of closed intervals `[l_i, r_i]` representing vertices `0, …, n - 1`. -/
  intervals : List (ℕ × ℕ)
  /-- Positive attack-size bound `k`. -/
  attackSize : ℕ
  /-- Positive defense-size budget `ℓ`. -/
  defenseSize : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed binary encoding of `IntervalMultisetDomInstance`. -/
@[expose] def encIntervalMultisetDom : IntervalMultisetDomInstance ↪ List Bool where
  toFun x := encPair (encPair (encList (encPair encNat encNat)) encNat) encNat
    ((x.intervals, x.attackSize), x.defenseSize)
  inj' x y h := by
    have hp :=
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat).injective h
    rcases x with ⟨i₁, k₁, l₁⟩; rcases y with ⟨i₂, k₂, l₂⟩
    simp only [Prod.mk.injEq] at hp
    rw [hp.1.1, hp.1.2, hp.2]

private theorem polyOfEq {α β : Type} {eA : α ↪ List Bool} {eB : β ↪ List Bool}
    {f g : α → β} (hf : ComputableInPolyTime f eA eB) (h : ∀ x, f x = g x) :
    ComputableInPolyTime g eA eB := (funext h) ▸ hf

private theorem polyToTuple :
    ComputableInPolyTime (fun x : IntervalMultisetDomInstance =>
      ((x.intervals, x.attackSize), x.defenseSize)) encIntervalMultisetDom
      (encPair (encPair (encList (encPair encNat encNat)) encNat) encNat) :=
  (id' : ComputableInPolyTime id encIntervalMultisetDom encIntervalMultisetDom).of_enc_eq
    (g := fun x : IntervalMultisetDomInstance => ((x.intervals, x.attackSize), x.defenseSize))
    fun _ => rfl

private theorem polyIntervals :
    ComputableInPolyTime IntervalMultisetDomInstance.intervals encIntervalMultisetDom
      (encList (encPair encNat encNat)) :=
  (fst (encList (encPair encNat encNat)) encNat).comp
    ((fst (encPair (encList (encPair encNat encNat)) encNat) encNat).comp polyToTuple)

private theorem polyAttack :
    ComputableInPolyTime IntervalMultisetDomInstance.attackSize encIntervalMultisetDom encNat :=
  (snd (encList (encPair encNat encNat)) encNat).comp
    ((fst (encPair (encList (encPair encNat encNat)) encNat) encNat).comp polyToTuple)

private theorem polyDefense :
    ComputableInPolyTime IntervalMultisetDomInstance.defenseSize encIntervalMultisetDom encNat :=
  (snd (encPair (encList (encPair encNat encNat)) encNat) encNat).comp polyToTuple

/-- Validity predicate for `IntervalMultisetDomInstance`: positive parameters `k, ℓ ≥ 1` and
nonempty closed intervals `l_i ≤ r_i` for every `i`. -/
@[expose] def IntervalMultisetDomInstance.IsValid (x : IntervalMultisetDomInstance) : Prop :=
  1 ≤ x.attackSize ∧ 1 ≤ x.defenseSize ∧ ∀ p ∈ x.intervals, p.1 ≤ p.2

/-- Left endpoint `l_i` of vertex `i : Fin x.intervals.length`. -/
@[expose] def IntervalMultisetDomInstance.leftEnd (x : IntervalMultisetDomInstance)
    (i : Fin x.intervals.length) : ℕ :=
  x.intervals[i.1].1

/-- Right endpoint `r_i` of vertex `i : Fin x.intervals.length`. -/
@[expose] def IntervalMultisetDomInstance.rightEnd (x : IntervalMultisetDomInstance)
    (i : Fin x.intervals.length) : ℕ :=
  x.intervals[i.1].2

/-- The interval intersection graph on `Fin x.intervals.length` generated by `x.intervals`. -/
def IntervalMultisetDomInstance.toFinGraph (x : IntervalMultisetDomInstance) :
    _root_.SimpleGraph (Fin x.intervals.length) :=
  closedIntervalGraph x.leftEnd x.rightEnd

/-- On every valid instance `x`, `(x.leftEnd, x.rightEnd)` is a closed-interval representation of
`x.toFinGraph`. -/
theorem IntervalMultisetDomInstance.toIsClosedIntervalRepr_toFinGraph
    {x : IntervalMultisetDomInstance} (hx : x.IsValid) :
    IsClosedIntervalRepr x.toFinGraph x.leftEnd x.rightEnd :=
  isClosedIntervalRepr_closedIntervalGraph fun i => hx.2.2 _ (List.getElem_mem i.2)

/-- On every valid instance `x`, `x.toFinGraph` is a genuine real interval graph
(`IsIntervalGraph`). -/
theorem IntervalMultisetDomInstance.isIntervalGraph_toFinGraph
    {x : IntervalMultisetDomInstance} (hx : x.IsValid) :
    IsIntervalGraph x.toFinGraph :=
  (x.toIsClosedIntervalRepr_toFinGraph hx).isIntervalGraph_of_nat

/-- On every valid instance `x`, canonical tie-breaking perturbation yields a distinct-endpoint
representation of `x.toFinGraph` in `ℕ`. -/
theorem IntervalMultisetDomInstance.isDistinctEndpointRepr_perturb
    {x : IntervalMultisetDomInstance} (hx : x.IsValid) :
    IsDistinctEndpointRepr x.toFinGraph
      (perturbEndpointLeft x.leftEnd) (perturbEndpointRight x.rightEnd) :=
  isDistinctEndpointRepr_perturbEndpoint (x.toIsClosedIntervalRepr_toFinGraph hx)

/-- **Decision language `intervalDefensiveDominatingMultiset`**
(`defensive_domination.tex:250, 473–476`): valid interval-represented instances `(G, k, ℓ)`
admitting a `k`-defensive dominating multiset of cardinality at most `ℓ`. -/
@[expose] def intervalDefensiveDominatingMultiset : Set IntervalMultisetDomInstance :=
  {x | x.IsValid ∧ ∃ D : Multiset (Fin x.intervals.length),
    D.card ≤ x.defenseSize ∧ IsDefensiveDominatingMultiset x.toFinGraph x.attackSize D}

/-- Converts an interval-represented instance `x` into an explicit graph instance of
`defensiveDominatingMultiset`. -/
def IntervalMultisetDomInstance.toDefensiveDomInstance (x : IntervalMultisetDomInstance) :
    DefensiveDomInstance :=
  ⟨Graph.ofAdj x.intervals (fun p q => decide (p.1 ≤ q.2) && decide (q.1 ≤ p.2)),
    x.attackSize, x.defenseSize⟩

/-- For every valid `x`, `x.toFinGraph` is isomorphic to `x.toDefensiveDomInstance.graph.induced`.
-/
def IntervalMultisetDomInstance.toDefensiveDomIso {x : IntervalMultisetDomInstance}
    (hx : x.IsValid) : x.toFinGraph ≃g x.toDefensiveDomInstance.graph.induced := by
  let adj : ℕ × ℕ → ℕ × ℕ → Bool := fun p q => decide (p.1 ≤ q.2) && decide (q.1 ≤ p.2)
  have hsym : ∀ p q, adj p q = adj q p := fun p q => Bool.and_comm _ _
  refine (SimpleGraph.Iso.refl (G := x.toFinGraph)).trans
    (show x.toFinGraph ≃g x.toDefensiveDomInstance.graph.induced from ?_)
  refine (?_ : x.toFinGraph ≃g _root_.SimpleGraph.fromRel
    fun i j : Fin x.intervals.length => adj x.intervals[i.1] x.intervals[j.1] = true).trans
    (ofAdjInducedIso x.intervals adj hsym)
  refine ⟨Equiv.refl _, fun {i j} => ?_⟩
  simp only [Equiv.refl_apply, SimpleGraph.fromRel_adj, adj, Bool.and_eq_true, decide_eq_true_eq]
  by_cases hne : i = j
  · subst hne; simp
  · rw [(x.toIsClosedIntervalRepr_toFinGraph hx).adj_iff_le hne]
    simp only [leftEnd, rightEnd, ne_eq, hne, not_false_eq_true, true_and]
    tauto

private theorem map_iso_isDefensiveDominatingMultiset {A B : Type*} [Finite A] [Finite B]
    {GA : _root_.SimpleGraph A} {GB : _root_.SimpleGraph B} (f : GA ≃g GB) {k : ℕ}
    {D : Multiset A} (hD : IsDefensiveDominatingMultiset GA k D) :
    IsDefensiveDominatingMultiset GB k (D.map f) := by
  classical
  cases nonempty_fintype A; cases nonempty_fintype B
  rw [isDefensiveDominatingMultiset_iff_hall] at hD ⊢
  intro S hSk
  refine (Finset.card_map f.symm.toEquiv.toEmbedding (s := S) ▸
    hD (S.map f.symm.toEquiv.toEmbedding) (by rwa [Finset.card_map])).trans (le_of_eq ?_)
  simp only [multisetCount_eq_sum]
  refine Finset.sum_bij (fun u _ => f u)
    (fun u hu => by
      obtain ⟨a, ha, hadj⟩ := mem_closedNbrFinset.mp hu
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      exact mem_closedNbrFinset.mpr ⟨b, hb, hadj.imp
        (fun he => by rw [he]; exact f.apply_symm_apply b)
        fun ha' => by simpa using f.map_adj_iff.mpr ha'⟩)
    (fun _ _ _ _ h => f.injective h)
    (fun w hw => by
      obtain ⟨b, hb, hadj⟩ := mem_closedNbrFinset.mp hw
      exact ⟨f.symm w, mem_closedNbrFinset.mpr ⟨f.symm b, Finset.mem_map_of_mem _ hb,
        hadj.imp (congrArg f.symm) (f.symm.map_adj_iff.mpr ·)⟩, f.apply_symm_apply w⟩)
    fun u _ => (Multiset.count_map_eq_count' f D f.injective u).symm

/-- On every valid instance `x`, membership in `intervalDefensiveDominatingMultiset` agrees
identically with membership of `x.toDefensiveDomInstance` in `defensiveDominatingMultiset`. -/
theorem mem_intervalDefensiveDominatingMultiset_iff_toDefensiveDom
    {x : IntervalMultisetDomInstance} (hx : x.IsValid) :
    x ∈ intervalDefensiveDominatingMultiset ↔
      x.toDefensiveDomInstance ∈ defensiveDominatingMultiset := by
  classical
  let e := (x.toDefensiveDomIso hx)
  simp only [intervalDefensiveDominatingMultiset, mem_defensiveDominatingMultiset_iff,
    Set.mem_ofPred_eq,
    IntervalMultisetDomInstance.toDefensiveDomInstance, hx, hx.1, hx.2.1, true_and]
  exact ⟨fun ⟨D, hc, hD⟩ => ⟨D.map e, (Multiset.card_map _ D).trans_le hc,
      map_iso_isDefensiveDominatingMultiset e hD⟩,
    fun ⟨D, hc, hD⟩ => ⟨D.map e.symm, (Multiset.card_map _ D).trans_le hc,
      map_iso_isDefensiveDominatingMultiset e.symm hD⟩⟩

/-- Every finite real interval graph `G` (`IsIntervalGraph G`) admits a valid
`IntervalMultisetDomInstance` whose intersection graph is isomorphic to `G` and has identical
`(k, ℓ)`-defensive dominating multiset existence (`defensive_domination.tex:248, 476`). -/
theorem exists_intervalMultisetDomInstance_of_isIntervalGraph {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : IsIntervalGraph G) {k ℓ : ℕ} (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) :
    ∃ x : IntervalMultisetDomInstance, x.IsValid ∧ Nonempty (x.toFinGraph ≃g G) ∧
      (x ∈ intervalDefensiveDominatingMultiset ↔
        ∃ D : Multiset V, D.card ≤ ℓ ∧ IsDefensiveDominatingMultiset G k D) := by
  classical
  cases nonempty_fintype V
  obtain ⟨l, r, hlr⟩ := hG.exists_nat_isDistinctEndpointRepr
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let ivs : List (ℕ × ℕ) := (List.finRange (Fintype.card V)).map fun i => (l (e i), r (e i))
  have hlen : ivs.length = Fintype.card V := by simp [ivs]
  let x : IntervalMultisetDomInstance := ⟨ivs, k, ℓ⟩
  have hval : x.IsValid := ⟨hk, hℓ, fun p hp => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact hlr.toIsClosedIntervalRepr.le (e i)⟩
  let f : Fin x.intervals.length ≃ V := (finCongr hlen).trans e
  have hget : ∀ i : Fin x.intervals.length, x.intervals[i.1] = (l (f i), r (f i)) := fun i => by
    simp only [x, ivs, f, List.getElem_map, List.getElem_finRange, Equiv.trans_apply,
      finCongr_apply]
    rfl
  let iso : x.toFinGraph ≃g G := ⟨f, fun {i j} => by
    by_cases hne : i = j
    · subst hne; simp
    · rw [(x.toIsClosedIntervalRepr_toFinGraph hval).adj_iff_le hne,
        hlr.toIsClosedIntervalRepr.adj_iff_le (f.injective.ne hne)]
      simp [IntervalMultisetDomInstance.leftEnd, IntervalMultisetDomInstance.rightEnd, hget]⟩
  refine ⟨x, hval, ⟨iso⟩, ?_⟩
  simp only [intervalDefensiveDominatingMultiset, Set.mem_ofPred_eq, hval, true_and]
  exact ⟨fun ⟨D, hc, hD⟩ => ⟨D.map iso, (Multiset.card_map _ D).trans_le hc,
      map_iso_isDefensiveDominatingMultiset iso hD⟩,
    fun ⟨D, hc, hD⟩ => ⟨D.map iso.symm, (Multiset.card_map _ D).trans_le hc,
      map_iso_isDefensiveDominatingMultiset iso.symm hD⟩⟩

/-! ### 2. Executable polynomial-time Algorithm 1 and Theorem 2 (`\label{thm:interval}`) -/

private def plNat (x : IntervalMultisetDomInstance) (i : ℕ) : ℕ :=
  let n := x.intervals.length
  (2 * n + 2) * (x.intervals.getD i (0, 0)).1 + (n - 1 - i)

private def prNat (x : IntervalMultisetDomInstance) (i : ℕ) : ℕ :=
  let n := x.intervals.length
  (2 * n + 2) * (x.intervals.getD i (0, 0)).2 + (n + 1 + i)

private theorem plNat_eq (x : IntervalMultisetDomInstance) (i : Fin x.intervals.length) :
    plNat x i.1 = perturbEndpointLeft x.leftEnd i := by
  change plNat x i.1 = (2 * x.intervals.length + 2) * x.leftEnd i + (x.intervals.length - 1 - i.1)
  simp [plNat, IntervalMultisetDomInstance.leftEnd, List.getD_eq_getElem?_getD, i.2]

private theorem prNat_eq (x : IntervalMultisetDomInstance) (i : Fin x.intervals.length) :
    prNat x i.1 = perturbEndpointRight x.rightEnd i := by
  change prNat x i.1 = (2 * x.intervals.length + 2) * x.rightEnd i +
    (x.intervals.length + 1 + i.1)
  simp [prNat, IntervalMultisetDomInstance.rightEnd, List.getD_eq_getElem?_getD, i.2]

private def rRankNat (x : IntervalMultisetDomInstance) (v : ℕ) : ℕ :=
  ((List.range x.intervals.length).filter fun w => decide (prNat x w < prNat x v)).length

private def vAtRankNat (x : IntervalMultisetDomInstance) (idx : ℕ) : ℕ :=
  ((List.range x.intervals.length).filter fun v => decide (rRankNat x v = idx)).headD 0

private def bestDefNat (x : IntervalMultisetDomInstance) (v : ℕ) : ℕ :=
  ((List.range x.intervals.length).filter fun d =>
    decide (plNat x d < prNat x v) &&
      (List.range x.intervals.length).all fun u =>
        !(decide (plNat x u < prNat x v)) || decide (prNat x u ≤ prNat x d)).headD 0

private def inBlockBool (x : IntervalMultisetDomInstance) (v m b : ℕ) : Bool :=
  decide (prNat x b ≤ prNat x v) &&
    decide (((List.range x.intervals.length).filter fun u =>
      decide (prNat x u ≤ prNat x v) && decide (plNat x b < plNat x u)).length < m)

private def inNbrBlockBool (x : IntervalMultisetDomInstance) (v m d : ℕ) : Bool :=
  (List.range x.intervals.length).any fun b =>
    inBlockBool x v m b && decide (plNat x d < prNat x b) && decide (plNat x b < prNat x d)

private def execQueries (x : IntervalMultisetDomInstance) : List (ℕ × ℕ) :=
  let n := x.intervals.length
  let k := min n x.attackSize
  (List.range n).flatMap fun idx =>
    let v := vAtRankNat x idx
    (List.range (min (idx + 1) k)).map fun j => (v, j + 1)

private def execStep (x : IntervalMultisetDomInstance) (acc : List ℕ) (q : ℕ × ℕ) : List ℕ :=
  let cnt := (acc.filter (inNbrBlockBool x q.1 q.2)).length
  let deficit := q.2 - cnt
  acc ++ (List.range deficit).map fun _ => bestDefNat x q.1

/-- Executable implementation of **Algorithm 1** (`\label{alg:greedy}`,
`defensive_domination.tex:483`) returning the greedy multiset defense as a list of vertex indices in
`{0, …, x.intervals.length - 1}`. -/
def execGreedyDefense (x : IntervalMultisetDomInstance) : List ℕ :=
  (execQueries x).foldl (execStep x) []

private theorem filter_range_card_eq {n : ℕ} (P : Fin n → Prop) [DecidablePred P]
    (b : ℕ → Bool) (hb : ∀ i : Fin n, b i.1 = true ↔ P i) :
    ((List.range n).filter b).length = ((Finset.univ : Finset (Fin n)).filter P).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter b)]
  refine Finset.card_bij (fun k hk => ⟨k, List.mem_range.mp (List.mem_filter.mp
      (List.mem_toFinset.mp hk)).1⟩)
    (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hb _).mp (List.mem_filter.mp (List.mem_toFinset.mp hk)).2⟩)
    (fun _ _ _ _ h => congrArg Fin.val h)
    fun i hi => ⟨i.1, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.2, (hb i).mpr (Finset.mem_filter.mp hi).2⟩), rfl⟩

private theorem filter_singleton_headD {l : List ℕ} {P : ℕ → Bool} {a d : ℕ}
    (ha : a ∈ l) (hPa : P a = true) (huniq : ∀ b ∈ l, P b = true → b = a) :
    (l.filter P).headD d = a := by
  have hne : l.filter P ≠ [] := List.ne_nil_of_mem (List.mem_filter.mpr ⟨ha, hPa⟩)
  cases hf : l.filter P with
  | nil => exact (hne hf).elim
  | cons x xs =>
    have hx : x ∈ l.filter P := hf ▸ List.mem_cons_self
    obtain ⟨hxl, hPx⟩ := List.mem_filter.mp hx
    exact huniq x hxl hPx

/-- Exact agreement between `execGreedyDefense x` and the mathematical specification
`greedyDefenseList` of **Algorithm 1** on every valid instance `x`. -/
theorem execGreedyDefense_eq_map_greedyDefenseList {x : IntervalMultisetDomInstance}
    (hx : x.IsValid) :
    let n := x.intervals.length
    let hlr := (x.isDistinctEndpointRepr_perturb hx)
    execGreedyDefense x =
      (greedyDefenseList x.toFinGraph (perturbEndpointLeft x.leftEnd)
        (perturbEndpointRight x.rightEnd) hlr (min n x.attackSize)).map Fin.val := by
  classical
  intro n hlr
  let l := perturbEndpointLeft x.leftEnd
  let r := perturbEndpointRight x.rightEnd
  let G := x.toFinGraph
  have hrRank : ∀ v : Fin n, rRankNat x v.1 = endpointRank r v := fun v =>
    filter_range_card_eq (fun w => r w < r v) (fun w => decide (prNat x w < prNat x v))
      fun w => by simp [prNat_eq, r]
  have hvAt : ∀ idx : Fin (Fintype.card (Fin n)),
      vAtRankNat x idx.1 = ((sortedEquiv hlr.injective_right).symm idx).1 := fun idx => by
    let v := (sortedEquiv hlr.injective_right).symm idx
    have hv_rk : endpointRank r v = idx.1 := by
      rw [← val_sortedEquiv hlr.injective_right v,
        (sortedEquiv hlr.injective_right).apply_symm_apply]
    exact filter_singleton_headD (List.mem_range.mpr v.2)
      (decide_eq_true ((hrRank v).trans hv_rk)) fun b hb hPb => by
        let bf : Fin n := ⟨b, List.mem_range.mp hb⟩
        have hbf : endpointRank r bf = endpointRank r v :=
          (hrRank bf).symm.trans ((of_decide_eq_true hPb).trans hv_rk.symm)
        exact congrArg Fin.val (endpointRank_injective hlr.injective_right hbf)
  have hbest : ∀ v : Fin n, bestDefNat x v.1 = (bestDefender l r hlr v).1 := fun v => by
    let d := bestDefender l r hlr v
    refine filter_singleton_headD (List.mem_range.mpr d.2) ?_ fun b hb hPb => ?_
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
      refine ⟨by simpa [plNat_eq, prNat_eq, l, r] using bestDefender_left_lt hlr v,
        fun u hu => ?_⟩
      let uf : Fin n := ⟨u, hu⟩
      by_cases hlt : l uf < r v
      · exact .inr (by rw [show u = uf.1 from rfl, prNat_eq, prNat_eq]
                       exact bestDefender_right_ge_of_left_lt hlr v hlt)
      · exact .inl (by rw [show u = uf.1 from rfl, plNat_eq, prNat_eq]; exact not_lt.mp hlt)
    · let bf : Fin n := ⟨b, List.mem_range.mp hb⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hPb
      have hld : l bf < r v := by
        have h1 := hPb.1; rwa [show b = bf.1 from rfl, plNat_eq, prNat_eq] at h1
      have hmax : ∀ uf : Fin n, l uf < r v → r uf ≤ r bf := fun uf huf => by
        rcases hPb.2 uf.1 uf.2 with hn | hle
        · exact (hn (by rwa [plNat_eq, prNat_eq])).elim
        · rwa [show b = bf.1 from rfl, prNat_eq, prNat_eq] at hle
      exact congrArg Fin.val (bestDefender_eq_of_spec hlr v bf hld hmax)
  have hinBlk : ∀ (v : Fin n) (m : ℕ) (b : Fin n),
      inBlockBool x v.1 m b.1 = true ↔ b ∈ intervalBlock l r (r v) m := fun v m b => by
    have hcnt := filter_range_card_eq (fun u : Fin n => r u ≤ r v ∧ l b < l u)
      (fun u => decide (prNat x u ≤ prNat x v) && decide (plNat x b.1 < plNat x u))
      fun u => by simp [plNat_eq, prNat_eq, l, r]
    have hfeq : ((Finset.univ : Finset (Fin n)).filter fun u => r u ≤ r v ∧ l b < l u) =
        (verticesLeftOf r (r v)).filter fun u => l b < l u := by
      ext u; simp [mem_verticesLeftOf_iff]
    dsimp only [inBlockBool]
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, hcnt, hfeq,
      prNat_eq x b, prNat_eq x v, mem_intervalBlock_iff]
  have hinNbr : ∀ (v : Fin n) (m : ℕ) (d : Fin n),
      inNbrBlockBool x v.1 m d.1 = true ↔
        d ∈ closedNbrFinset G (intervalBlock l r (r v) m) := fun v m d => by
    simp only [inNbrBlockBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, mem_closedNbrFinset]
    constructor
    · rintro ⟨b, hb, ⟨hblk, h1⟩, h2⟩
      let bf : Fin n := ⟨b, hb⟩
      refine ⟨bf, (hinBlk v m bf).mp hblk, mem_closedNbrSet.mp
        ((mem_closedNbrSet_iff_of_distinct hlr).mpr ?_)⟩
      rw [show b = bf.1 from rfl, plNat_eq, prNat_eq] at h1 h2; exact ⟨h1, h2⟩
    · rintro ⟨bf, hblk, hadj⟩
      have h12 := (mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hadj)
      refine ⟨bf.1, bf.2, ⟨(hinBlk v m bf).mpr hblk, ?_⟩, ?_⟩
      · simpa [plNat_eq, prNat_eq, l, r] using h12.1
      · simpa [plNat_eq, prNat_eq, l, r] using h12.2
  have hcount : ∀ (acc : List (Fin n)) (v : Fin n) (m : ℕ),
      ((acc.map Fin.val).filter (inNbrBlockBool x v.1 m)).length =
        multisetCount (↑acc : Multiset (Fin n))
          (closedNbrFinset G (intervalBlock l r (r v) m)) := fun acc v m => by
    induction acc with
    | nil => simp [multisetCount_zero]
    | cons d ds ih =>
      have hcons : multisetCount (↑(d :: ds) : Multiset (Fin n))
          (closedNbrFinset G (intervalBlock l r (r v) m)) =
          (if d ∈ closedNbrFinset G (intervalBlock l r (r v) m) then 1 else 0) +
          multisetCount (↑ds : Multiset (Fin n))
            (closedNbrFinset G (intervalBlock l r (r v) m)) := by
        rw [← Multiset.cons_coe, ← Multiset.singleton_add, multisetCount_add]
        congr 1; rw [multisetCount_eq_sum]
        by_cases hd : d ∈ closedNbrFinset G (intervalBlock l r (r v) m)
        · rw [Finset.sum_eq_single d (fun z _ hz => by simp [hz]) fun h => (h hd).elim]; simp [hd]
        · rw [Finset.sum_eq_zero fun z hz => by
            have : z ≠ d := fun e => hd (e ▸ hz); simp [this]]; simp [hd]
      rw [hcons, List.map_cons, List.filter_cons]
      by_cases hb : inNbrBlockBool x v.1 m d.1 = true
      · simp [hb, (hinNbr v m d).mp hb, ih, add_comm]
      · have hnd : d ∉ closedNbrFinset G (intervalBlock l r (r v) m) :=
          fun h => hb ((hinNbr v m d).mpr h)
        simp [hb, hnd, ih]
  have hstep : ∀ (acc : List (Fin n)) (q : Fin n × ℕ),
      execStep x (acc.map Fin.val) (q.1.1, q.2) =
        (greedyStepList G l r hlr acc q).map Fin.val := fun acc q => by
    have hrep : ∀ t (u : ℕ), ((List.range t).map fun _ => u) = List.replicate t u := fun t u =>
      List.ext_getElem (by simp) fun i h1 h2 => by simp
    rw [greedyStepList_eq]; dsimp only [execStep]
    rw [hcount acc q.1 q.2, hbest q.1, hrep, List.map_append, List.map_replicate]
  have hfold : ∀ (qs : List (Fin n × ℕ)) (acc : List (Fin n)),
      (qs.map fun q => (q.1.1, q.2)).foldl (execStep x) (acc.map Fin.val) =
        (qs.foldl (greedyStepList G l r hlr) acc).map Fin.val := by
    intro qs; induction qs with
    | nil => intro acc; rfl
    | cons q qs ih => intro acc; rw [List.map_cons, List.foldl_cons, List.foldl_cons, hstep acc q,
      ih]
  have hqs : execQueries x =
      (greedyQueries hlr (min n x.attackSize)).map fun q => (q.1.1, q.2) := by
    have hfr : List.range n = (List.finRange (Fintype.card (Fin n))).map Fin.val :=
      List.ext_getElem (by simp [Fintype.card_fin]) fun i h1 h2 => by simp
    rw [greedyQueries_eq]; simp only [execQueries, List.map_flatMap, List.map_map]
    conv_lhs => rw [hfr, List.flatMap_map]
    refine List.flatMap_congr fun idx => ?_
    simp [hvAt idx, Function.comp_def, n]
  change (execQueries x).foldl (execStep x) (([] : List (Fin n)).map Fin.val) = _
  rw [hqs, hfold]; rfl

private theorem polyBinLe' {α : Type} {eA : α ↪ List Bool} {f g : α → ℕ}
    (hf : ComputableInPolyTime f eA encNat) (hg : ComputableInPolyTime g eA encNat) :
    ComputableInPolyTime (fun x => decide (f x ≤ g x)) eA encBool :=
  polyOfEq (bool_not.comp (binary_lt' hg hf)) fun x => by
    by_cases h : g x < f x
    · have : ¬ f x ≤ g x := not_le.mpr h; simp [h, this]
    · have : f x ≤ g x := not_lt.mp h; simp [h, this]

private theorem polyPlNat :
    ComputableInPolyTime (fun p : IntervalMultisetDomInstance × ℕ => plNat p.1 p.2)
      (encPair encIntervalMultisetDom encUnary) encNat := by
  let eP := encPair encIntervalMultisetDom encUnary
  have hb := ComputableInPolyTime.unary_to_binary
  have hivs := polyIntervals.comp (fst _ encUnary)
  have hn := (length_list (encPair encNat encNat)).comp hivs
  have hi := snd encIntervalMultisetDom encUnary
  have hmul := hb.comp (unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod (const 2)))
  have hl := (fst encNat encNat).comp (listGetDWithInput hivs hi (0, 0))
  have hoff := hb.comp (unary_sub.comp ((unary_sub.comp (hn.prod (const 1))).prod hi))
  exact binary_add' (binary_mul' hmul hl) hoff

private theorem polyPrNat :
    ComputableInPolyTime (fun p : IntervalMultisetDomInstance × ℕ => prNat p.1 p.2)
      (encPair encIntervalMultisetDom encUnary) encNat := by
  let eP := encPair encIntervalMultisetDom encUnary
  have hb := ComputableInPolyTime.unary_to_binary
  have hivs := polyIntervals.comp (fst _ encUnary)
  have hn := (length_list (encPair encNat encNat)).comp hivs
  have hi := snd encIntervalMultisetDom encUnary
  have hmul := hb.comp (unary_add.comp ((unary_mul.comp ((const 2).prod hn)).prod (const 2)))
  have hr := (snd encNat encNat).comp (listGetDWithInput hivs hi (0, 0))
  have hoff := hb.comp (unary_add.comp ((unary_add.comp (hn.prod (const 1))).prod hi))
  exact binary_add' (binary_mul' hmul hr) hoff

private theorem polyBestDefNat :
    ComputableInPolyTime (fun p : IntervalMultisetDomInstance × ℕ => bestDefNat p.1 p.2)
      (encPair encIntervalMultisetDom encUnary) encUnary := by
  let e1 := encPair encIntervalMultisetDom encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  have hn1 := (length_list (encPair encNat encNat)).comp (polyIntervals.comp (fst _ encUnary))
  have hx2 := (fst encIntervalMultisetDom encUnary).comp (fst e1 encUnary)
  have hv2 := (snd encIntervalMultisetDom encUnary).comp (fst e1 encUnary)
  have hd2 := snd e1 encUnary
  have hx3 := hx2.comp (fst e2 encUnary)
  have hv3 := hv2.comp (fst e2 encUnary)
  have hd3 := hd2.comp (fst e2 encUnary)
  have hu3 := snd e2 encUnary
  have hall := allWithInput (test := fun (q : (IntervalMultisetDomInstance × ℕ) × ℕ) u =>
      !(decide (plNat q.1.1 u < prNat q.1.1 q.1.2)) || decide (prNat q.1.1 u ≤ prNat q.1.1 q.2))
    (range.comp (hn1.comp (fst e1 encUnary)))
    ((bool_not.comp (binary_lt' (polyPlNat.comp (hx3.prod hu3))
      (polyPrNat.comp (hx3.prod hv3)))).bool_or'
      (polyBinLe' (polyPrNat.comp (hx3.prod hu3)) (polyPrNat.comp (hx3.prod hd3))))
  exact listHeadDWithInput
    (filterWithInput (range.comp hn1)
      ((binary_lt' (polyPlNat.comp (hx2.prod hd2)) (polyPrNat.comp (hx2.prod hv2))).bool_and' hall))
    (const 0)

private theorem polyInBlockBool :
    ComputableInPolyTime (fun q : ((IntervalMultisetDomInstance × ℕ) × ℕ) × ℕ =>
      inBlockBool q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encIntervalMultisetDom encUnary) encUnary) encUnary) encBool := by
  let eI := encIntervalMultisetDom
  let e1 := encPair eI encUnary; let e2 := encPair e1 encUnary; let e3 := encPair e2 encUnary
  have hn := (length_list (encPair encNat encNat)).comp polyIntervals
  have hx3 := (fst eI encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have hv3 := (snd eI encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary))
  have hm3 := (snd e1 encUnary).comp (fst e2 encUnary)
  have hb3 := snd e2 encUnary
  have hx4 := hx3.comp (fst e3 encUnary)
  have hv4 := hv3.comp (fst e3 encUnary)
  have hb4 := hb3.comp (fst e3 encUnary)
  have hu4 := snd e3 encUnary
  have hcnt := (length_list encUnary).comp (filterWithInput
    (test := fun (q : ((IntervalMultisetDomInstance × ℕ) × ℕ) × ℕ) u =>
      decide (prNat q.1.1.1 u ≤ prNat q.1.1.1 q.1.1.2) &&
        decide (plNat q.1.1.1 q.2 < plNat q.1.1.1 u))
    (range.comp (hn.comp hx3))
    ((polyBinLe' (polyPrNat.comp (hx4.prod hu4)) (polyPrNat.comp (hx4.prod hv4))).bool_and'
      (binary_lt' (polyPlNat.comp (hx4.prod hb4)) (polyPlNat.comp (hx4.prod hu4)))))
  exact (polyBinLe' (polyPrNat.comp (hx3.prod hb3)) (polyPrNat.comp (hx3.prod hv3))).bool_and'
    (unary_lt.comp (hcnt.prod hm3))

private theorem polyInNbrBlockBool :
    ComputableInPolyTime (fun q : ((IntervalMultisetDomInstance × ℕ) × ℕ) × ℕ =>
      inNbrBlockBool q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encIntervalMultisetDom encUnary) encUnary) encUnary) encBool := by
  let eI := encIntervalMultisetDom
  let e1 := encPair eI encUnary; let e2 := encPair e1 encUnary; let e3 := encPair e2 encUnary
  have hn := (length_list (encPair encNat encNat)).comp polyIntervals
  have hx4 := (fst eI encUnary).comp ((fst e1 encUnary).comp ((fst e2 encUnary).comp
    (fst e3 encUnary)))
  have hv4 := (snd eI encUnary).comp ((fst e1 encUnary).comp ((fst e2 encUnary).comp
    (fst e3 encUnary)))
  have hm4 := (snd e1 encUnary).comp ((fst e2 encUnary).comp (fst e3 encUnary))
  have hd4 := (snd e2 encUnary).comp (fst e3 encUnary)
  have hb4 := snd e3 encUnary
  have hblk := polyInBlockBool.comp (((hx4.prod hv4).prod hm4).prod hb4)
  exact anyWithInput
    (range.comp (hn.comp ((fst eI encUnary).comp ((fst e1 encUnary).comp (fst e2 encUnary)))))
    ((hblk.bool_and' (binary_lt' (polyPlNat.comp (hx4.prod hd4))
      (polyPrNat.comp (hx4.prod hb4)))).bool_and'
      (binary_lt' (polyPlNat.comp (hx4.prod hb4)) (polyPrNat.comp (hx4.prod hd4))))

private theorem polyExecQueries :
    ComputableInPolyTime execQueries encIntervalMultisetDom
      (encList (encPair encUnary encUnary)) := by
  let eI := encIntervalMultisetDom
  let e1 := encPair eI encUnary
  let e2 := encPair e1 encUnary
  let e3 := encPair e2 encUnary
  have hn := (length_list (encPair encNat encNat)).comp polyIntervals
  have hk := binary_min_unary' hn polyAttack
  have hx2 := (fst eI encUnary).comp (fst e1 encUnary)
  have hv2 := snd e1 encUnary
  have hx3 := hx2.comp (fst e2 encUnary)
  have hv3 := hv2.comp (fst e2 encUnary)
  have hw3 := snd e2 encUnary
  have hrk : ComputableInPolyTime (fun q : (IntervalMultisetDomInstance × ℕ) × ℕ =>
      rRankNat q.1.1 q.2) e2 encUnary := (length_list encUnary).comp (filterWithInput
    (test := fun (q : (IntervalMultisetDomInstance × ℕ) × ℕ) w =>
      decide (prNat q.1.1 w < prNat q.1.1 q.2))
    (range.comp (hn.comp hx2))
    (binary_lt' (polyPrNat.comp (hx3.prod hw3)) (polyPrNat.comp (hx3.prod hv3))))
  have hvAt : ComputableInPolyTime (fun p : IntervalMultisetDomInstance × ℕ =>
      vAtRankNat p.1 p.2) e1 encUnary :=
    listHeadDWithInput (filterWithInput (range.comp (hn.comp (fst eI encUnary)))
      (decide_eq' hrk ((snd eI encUnary).comp (fst e1 encUnary)))) (const 0)
  have hlim := unary_min.comp
    ((unary_add.comp ((snd eI encUnary).prod (const 1))).prod (hk.comp (fst eI encUnary)))
  exact flatMapWithInput (range.comp hn) (mapWithInput (range.comp hlim)
    ((hvAt.comp (fst e1 encUnary)).prod (unary_add.comp ((snd e1 encUnary).prod (const 1)))))

private theorem polyExecCnt :
    ComputableInPolyTime
      (fun s : (IntervalMultisetDomInstance × List ℕ) × (ℕ × ℕ) =>
        (s.1.2.filter (inNbrBlockBool s.1.1 s.2.1 s.2.2)).length)
      (encPair (encPair encIntervalMultisetDom (encList encUnary)) (encPair encUnary encUnary))
      encUnary := by
  let eI := encIntervalMultisetDom; let eB := encList encUnary
  let eA := encPair encUnary encUnary; let eS := encPair (encPair eI eB) eA
  have hp1 := (fst (encPair eI eB) eA).comp (fst eS encUnary)
  have hp2 := (snd (encPair eI eB) eA).comp (fst eS encUnary)
  have harg := ((((fst eI eB).comp hp1).prod ((fst encUnary encUnary).comp hp2)).prod
    ((snd encUnary encUnary).comp hp2)).prod (snd eS encUnary)
  exact (length_list encUnary).comp (filterWithInput
    (test := fun (s : (IntervalMultisetDomInstance × List ℕ) × (ℕ × ℕ)) d =>
      inNbrBlockBool s.1.1 s.2.1 s.2.2 d)
    ((snd eI eB).comp (fst (encPair eI eB) eA)) (polyInNbrBlockBool.comp harg))

private theorem polyRepUnary :
    ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map fun _ => p.2)
      (encPair encUnary encUnary) (encList encUnary) :=
  mapWithInput (f := fun (p : ℕ × ℕ) _ => p.2) (range.comp (fst encUnary encUnary))
    ((snd encUnary encUnary).comp (fst (encPair encUnary encUnary) encUnary))

private theorem polyExecNew :
    ComputableInPolyTime
      (fun s : (IntervalMultisetDomInstance × List ℕ) × (ℕ × ℕ) =>
        (List.range (s.2.2 - (s.1.2.filter (inNbrBlockBool s.1.1 s.2.1 s.2.2)).length)).map
          fun _ => bestDefNat s.1.1 s.2.1)
      (encPair (encPair encIntervalMultisetDom (encList encUnary)) (encPair encUnary encUnary))
      (encList encUnary) := by
  let eI := encIntervalMultisetDom; let eB := encList encUnary; let eA := encPair encUnary encUnary
  have hxS := (fst eI eB).comp (fst (encPair eI eB) eA)
  have hvS := (fst encUnary encUnary).comp (snd (encPair eI eB) eA)
  have hmS := (snd encUnary encUnary).comp (snd (encPair eI eB) eA)
  exact polyRepUnary.comp
    ((unary_sub.comp (hmS.prod polyExecCnt)).prod (polyBestDefNat.comp (hxS.prod hvS)))

private theorem polyExecStep :
    ComputableInPolyTime
      (fun s : (IntervalMultisetDomInstance × List ℕ) × (ℕ × ℕ) => execStep s.1.1 s.1.2 s.2)
      (encPair (encPair encIntervalMultisetDom (encList encUnary)) (encPair encUnary encUnary))
      (encList encUnary) :=
  ((snd encIntervalMultisetDom (encList encUnary)).comp
    (fst (encPair encIntervalMultisetDom (encList encUnary))
      (encPair encUnary encUnary))).listAppend' polyExecNew

/-- **Algorithm 1** (`execGreedyDefense`) is computable in polynomial time
(`defensive_domination.tex:492`). -/
theorem computableInPolyTime_execGreedyDefense :
    ComputableInPolyTime execGreedyDefense encIntervalMultisetDom (encList encUnary) := by
  have hstep := polyExecStep
  have hn := (length_list (encPair encNat encNat)).comp polyIntervals
  have hgrowth_poly : PolyBounded (fun x => (encIntervalMultisetDom x).length)
      fun x => x.intervals.length * (2 * x.intervals.length + 1) :=
    (unary_mul.comp (hn.prod (unary_add.comp
      ((unary_mul.comp ((const 2).prod hn)).prod (const 1))))).polyBounded
  refine foldlWithInput_of_bounded_growth (const [])
    ⟨polyExecQueries, hstep, inferInstance, inferInstance⟩ ⟨hgrowth_poly, fun x acc q hq => ?_⟩
  let n := x.intervals.length
  simp only [execQueries, List.mem_flatMap, List.mem_range, List.mem_map] at hq
  obtain ⟨idx, hidx, j, hj, rfl⟩ := hq
  have hm_le : j + 1 ≤ n := by omega
  have hd_le : bestDefNat x (vAtRankNat x idx) ≤ n := by
    dsimp only [bestDefNat]
    cases hf : ((List.range n).filter _) with
    | nil => exact Nat.zero_le n
    | cons d ds =>
      have hd : d ∈ List.range n := (List.mem_filter.mp (hf ▸ List.mem_cons_self)).1
      exact (List.mem_range.mp hd).le
  simp only [execStep, encList_append, List.length_append]
  refine Nat.add_le_add_left ?_ _
  refine (length_encList_le encUnary _ (b := n) fun a ha => ?_).trans ?_
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    change (List.replicate _ true).length ≤ n; rwa [List.length_replicate]
  · simp only [List.length_map, List.length_range]
    exact Nat.mul_le_mul_right (2 * n + 1) (by omega)

/-- Executable polynomial-time decider for `intervalDefensiveDominatingMultiset`. -/
def intervalMultisetDomDecider (x : IntervalMultisetDomInstance) : Bool :=
  decide (1 ≤ x.attackSize) && decide (1 ≤ x.defenseSize) &&
    (x.intervals.all fun p => decide (p.1 ≤ p.2)) &&
    decide ((execGreedyDefense x).length ≤ x.defenseSize)

/-- Exact correctness of `intervalMultisetDomDecider` (`defensive_domination.tex:494–539`): on every
instance `x`, `intervalMultisetDomDecider x = true ↔ x ∈ intervalDefensiveDominatingMultiset`. -/
theorem intervalMultisetDomDecider_eq_true_iff (x : IntervalMultisetDomInstance) :
    intervalMultisetDomDecider x = true ↔ x ∈ intervalDefensiveDominatingMultiset := by
  have hclamp : ∀ (D : Multiset (Fin x.intervals.length)),
      IsDefensiveDominatingMultiset x.toFinGraph x.attackSize D ↔
        IsDefensiveDominatingMultiset x.toFinGraph (min x.intervals.length x.attackSize) D :=
    fun D => ⟨fun h A hA => h A (hA.trans (Nat.min_le_right _ _)),
      fun h A hA => h A (le_min ((Finset.card_le_univ A).trans
        (by rw [Fintype.card_fin])) hA)⟩
  simp only [intervalMultisetDomDecider, intervalDefensiveDominatingMultiset,
    IntervalMultisetDomInstance.IsValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Set.mem_ofPred_eq, and_assoc]
  refine and_congr_right fun hk => and_congr_right fun hℓ => and_congr_right fun hiv => ?_
  have hx : x.IsValid := ⟨hk, hℓ, hiv⟩
  let hlr := (x.isDistinctEndpointRepr_perturb hx)
  let k' := min x.intervals.length x.attackSize
  let GD := greedyDefense x.toFinGraph (perturbEndpointLeft x.leftEnd)
    (perturbEndpointRight x.rightEnd) hlr k'
  have hlen : (execGreedyDefense x).length = GD.card := by
    rw [execGreedyDefense_eq_map_greedyDefenseList hx, List.length_map]; rfl
  rw [hlen]
  exact ⟨fun hle => ⟨GD, hle, (hclamp GD).mpr
      (greedyDefense_isDefensiveDominatingMultiset _ _ _ hlr k')⟩,
    fun ⟨D, hDc, hD⟩ => (card_greedyDefense_le _ _ _ hlr k' ((hclamp D).mp hD)).trans hDc⟩

/-- `intervalMultisetDomDecider` is computable in polynomial time. -/
theorem computableInPolyTime_intervalMultisetDomDecider :
    ComputableInPolyTime intervalMultisetDomDecider encIntervalMultisetDom encBool := by
  have h1 := polyBinLe' (const 1) polyAttack
  have h2 := polyBinLe' (const 1) polyDefense
  have h3 := allWithInput (test := fun _ (p : ℕ × ℕ) => decide (p.1 ≤ p.2)) polyIntervals
    (polyBinLe' ((fst encNat encNat).comp (snd _ _)) ((snd encNat encNat).comp (snd _ _)))
  have h4 := polyBinLe' (ComputableInPolyTime.unary_to_binary.comp
    ((length_list encUnary).comp computableInPolyTime_execGreedyDefense)) polyDefense
  exact (((h1.bool_and' h2).bool_and' h3).bool_and' h4)

/-- **Theorem 2** (`\label{thm:interval}`, `defensive_domination.tex:250, 473`):
`DefensiveDominatingMultiset` belongs to `P` when restricted to interval graphs given by a
closed-interval representation. -/
theorem intervalDefensiveDominatingMultiset_mem_P :
    intervalDefensiveDominatingMultiset ∈ P encIntervalMultisetDom :=
  ⟨intervalMultisetDomDecider, computableInPolyTime_intervalMultisetDomDecider,
    fun x => (intervalMultisetDomDecider_eq_true_iff x).symm⟩

/-- Non-degenerate positive and negative witness for `intervalDefensiveDominatingMultiset` on the
4-vertex path `P₄` (represented by `[0, 1], [1, 2], [2, 3], [3, 4]`) with attack size `k = 3`:
`3` defenders suffice (placing two at vertex `1` and one at vertex `2`), while `2` defenders do not
(a 3-vertex attack cannot be countered by 2 defenders). -/
theorem intervalDefensiveDominatingMultiset_pathFour_witness :
    let ivs : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4)]
    (⟨ivs, 3, 3⟩ : IntervalMultisetDomInstance) ∈ intervalDefensiveDominatingMultiset ∧
    (⟨ivs, 3, 2⟩ : IntervalMultisetDomInstance) ∉ intervalDefensiveDominatingMultiset := by
  intro ivs
  constructor
  · exact (intervalMultisetDomDecider_eq_true_iff ⟨ivs, 3, 3⟩).mp (by decide)
  · intro h
    have : intervalMultisetDomDecider ⟨ivs, 3, 2⟩ = true :=
      (intervalMultisetDomDecider_eq_true_iff ⟨ivs, 3, 2⟩).mpr h
    have hf : intervalMultisetDomDecider ⟨ivs, 3, 2⟩ = false := by decide
    exact Bool.false_ne_true (hf.symm.trans this)

end Papers.arxiv_2504_14390
