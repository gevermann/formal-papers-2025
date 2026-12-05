module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dildar Ali, Suman Banerjee, Yamuna Prasad,
   "Balanced Popularity in Multi-Product Billboard Advertisement", arXiv:2510.20600,
   https://arxiv.org/abs/2510.20600. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SetCover
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2510_20600.Defs
import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Encodable MPIM Instances, Set Cover NP-Hardness, and Polynomial-Time Reduction

This module provides the concrete database-backed finite MPIM representation, binary bitstring
encodings, the `NP`-hardness of unweighted `Cslib.Complexity.SetCover`, the polynomial-time
2-product balanced-popularity reduction `setCoverToMPIM`, and the polynomial-time positive-influence
decider `hasPositiveInfluenceBool` used in `Papers.arxiv_2510_20600.Hardness` to prove
Theorem 1 (`\label{NP-hard}`, `main.tex:150-152`).

## Main definitions

* `Papers.arxiv_2510_20600.FiniteMPIMInstance`: concrete encodable database-backed MPIM input
  constructing a `BillboardDatabase` and `TrajectoryDatabase` (Definitions 1–4).
* `Papers.arxiv_2510_20600.encFiniteMPIM`, `Papers.arxiv_2510_20600.encMPIMAlloc`, and
  `Papers.arxiv_2510_20600.encMPIMDecision`: canonical binary encodings.
* `Papers.arxiv_2510_20600.MPIMDecision`: decision version of MPIM (`OPT(I) ≥ τ`).
* `Papers.arxiv_2510_20600.setCoverToMPIM` and
  `Papers.arxiv_2510_20600.hasPositiveInfluenceBool`: polynomial-time reduction from Set Cover
  and polynomial-time positive-influence check.

## Main results

* `Papers.arxiv_2510_20600.setCover_npHard`: `Cslib.Complexity.SetCover` is `NP`-hard.
* `Papers.arxiv_2510_20600.computableInPolyTime_setCoverToMPIM`: `setCoverToMPIM` is computable
  in multi-tape polynomial time.
* `Papers.arxiv_2510_20600.computableInPolyTime_hasPositiveInfluenceBool`:
  `hasPositiveInfluenceBool` is computable in multi-tape polynomial time.
-/

public section

namespace Papers.arxiv_2510_20600

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Concrete Encodable Database-Backed MPIM Instances -/

/-- A concrete finite database-backed MPIM input directly encoding a `BillboardDatabase` (with
positive integer panel sizes `max 1 s`, integer billboard locations, and `numTimeSteps` slots of
duration `1` over `[0, numTimeSteps]`), a `TrajectoryDatabase` (user location traces and relevant
product lists), positive integer product budgets `max 1 k`, and integer balance threshold `theta`.
-/
@[ext]
structure FiniteMPIMInstance where
  /-- Positive panel sizes of billboards (interpreted as `max 1 size`; empty defaults to `[1]`). -/
  billboardSizes : List ℕ
  /-- Locations of billboards (defaulting to `0` if omitted). -/
  billboardLocs : List ℕ
  /-- Number of unit-duration time steps `T` (`\Delta = 1`). -/
  numTimeSteps : ℕ
  /-- Per-user location trace across timestamps `t = 0, 1, ..., T - 1`. -/
  userTraces : List (List ℕ)
  /-- Per-user list of relevant product indices `\mathcal{P}(u)`. -/
  userProducts : List (List ℕ)
  /-- Product budgets `k_0, ..., k_{\ell - 1}` (interpreted as `max 1 k_i`). -/
  budgets : List ℕ
  /-- Nonnegative integer fairness threshold `\theta`. -/
  theta : ℕ
  deriving DecidableEq, Repr

namespace FiniteMPIMInstance

/-- Number of billboards `max 1 I.billboardSizes.length`, guaranteed positive. -/
@[expose] def numBillboards (I : FiniteMPIMInstance) : ℕ :=
  max 1 I.billboardSizes.length

/-- `I.numBillboards` equals `max 1 I.billboardSizes.length`. -/
theorem numBillboards_eq (I : FiniteMPIMInstance) :
    I.numBillboards = max 1 I.billboardSizes.length := by
  rfl

/-- `I.numBillboards` is strictly positive. -/
theorem numBillboards_pos (I : FiniteMPIMInstance) : 0 < I.numBillboards :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)

/-- Associated `BillboardDatabase` using `Option ℕ` locations (`some loc` for each billboard). -/
@[expose] def toBillboardDB (I : FiniteMPIMInstance) :
    BillboardDatabase (Fin I.numBillboards) (Option ℕ) where
  billboards := Finset.univ
  billboards_nonempty := ⟨⟨0, I.numBillboards_pos⟩, Finset.mem_univ _⟩
  loc b := some (I.billboardLocs.getD b.1 0)
  size b := ((max 1 (I.billboardSizes.getD b.1 1) : ℕ) : ℝ)
  size_pos b _ := by
    have h1 : 1 ≤ max 1 (I.billboardSizes.getD b.1 1) := Nat.le_max_left 1 _
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  tStart := 0
  tEnd := I.numTimeSteps
  tStart_le_tEnd := Nat.zero_le _
  delta := 1
  delta_pos := Nat.zero_lt_one
  delta_dvd := one_dvd _

@[simp]
theorem toBillboardDB_billboards (I : FiniteMPIMInstance) :
    I.toBillboardDB.billboards = Finset.univ := rfl

@[simp]
theorem toBillboardDB_loc (I : FiniteMPIMInstance) (b : Fin I.numBillboards) :
    I.toBillboardDB.loc b = some (I.billboardLocs.getD b.1 0) := rfl

@[simp]
theorem toBillboardDB_size (I : FiniteMPIMInstance) (b : Fin I.numBillboards) :
    I.toBillboardDB.size b = ((max 1 (I.billboardSizes.getD b.1 1) : ℕ) : ℝ) := rfl

@[simp]
theorem toBillboardDB_tStart (I : FiniteMPIMInstance) : I.toBillboardDB.tStart = 0 := rfl

@[simp]
theorem toBillboardDB_tEnd (I : FiniteMPIMInstance) : I.toBillboardDB.tEnd = I.numTimeSteps := rfl

@[simp]
theorem toBillboardDB_delta (I : FiniteMPIMInstance) : I.toBillboardDB.delta = 1 := rfl

@[simp]
theorem toBillboardDB_numTimeSteps (I : FiniteMPIMInstance) :
    I.toBillboardDB.numTimeSteps = I.numTimeSteps := by
  rw [BillboardDatabase.numTimeSteps_eq]
  simp [toBillboardDB]

/-- Associated `TrajectoryDatabase` where `locInterval u t _` returns `some loc` if `t` is within
user `u`'s trace, and `none` otherwise. -/
@[expose] def toTrajectoryDB (I : FiniteMPIMInstance) :
    TrajectoryDatabase (Fin I.userTraces.length) (Option ℕ) (Fin I.budgets.length) where
  users := Finset.univ
  locInterval u t _ := (I.userTraces.getD u.1 [])[t]?
  relevantProducts u :=
    Finset.univ.filter fun p : Fin I.budgets.length => p.1 ∈ I.userProducts.getD u.1 []

@[simp]
theorem toTrajectoryDB_users (I : FiniteMPIMInstance) : I.toTrajectoryDB.users = Finset.univ := rfl

@[simp]
theorem toTrajectoryDB_locInterval (I : FiniteMPIMInstance) (u : Fin I.userTraces.length)
    (t₁ t₂ : ℕ) :
    I.toTrajectoryDB.locInterval u t₁ t₂ = (I.userTraces.getD u.1 [])[t₁]? := rfl

@[simp]
theorem toTrajectoryDB_relevantProducts (I : FiniteMPIMInstance) (u : Fin I.userTraces.length) :
    I.toTrajectoryDB.relevantProducts u =
      Finset.univ.filter fun p : Fin I.budgets.length => p.1 ∈ I.userProducts.getD u.1 [] := rfl

/-- Associated `MPIMInstance` obtained directly from `I.toBillboardDB` and `I.toTrajectoryDB` via
Definitions 1–4 (`MPIMInstance.ofDatabases`). -/
@[expose] noncomputable def toMPIMInstance (I : FiniteMPIMInstance) :
    MPIMInstance (BillboardSlot (Fin I.numBillboards))
      (Fin I.userTraces.length) (Fin I.budgets.length) :=
  MPIMInstance.ofDatabases I.toBillboardDB I.toTrajectoryDB Finset.univ
    (fun p => max 1 (I.budgets.getD p.1 1))
    (fun _ _ => Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _))
    (I.theta : ℝ) (Nat.cast_nonneg _)

@[simp]
theorem toMPIMInstance_slots (I : FiniteMPIMInstance) :
    I.toMPIMInstance.slots = I.toBillboardDB.allSlots :=
  MPIMInstance.ofDatabases_slots ..

@[simp]
theorem toMPIMInstance_products (I : FiniteMPIMInstance) :
    I.toMPIMInstance.products = Finset.univ :=
  MPIMInstance.ofDatabases_products ..

@[simp]
theorem toMPIMInstance_relevantUsers (I : FiniteMPIMInstance) (p : Fin I.budgets.length) :
    I.toMPIMInstance.relevantUsers p = I.toTrajectoryDB.relevantUsers p :=
  MPIMInstance.ofDatabases_relevantUsers ..

@[simp]
theorem toMPIMInstance_prob (I : FiniteMPIMInstance)
    (s : BillboardSlot (Fin I.numBillboards)) (u : Fin I.userTraces.length) :
    I.toMPIMInstance.prob s u =
      if s ∈ I.toBillboardDB.allSlots then influenceProb I.toBillboardDB I.toTrajectoryDB s u
      else 0 :=
  MPIMInstance.ofDatabases_prob ..

@[simp]
theorem toMPIMInstance_budget (I : FiniteMPIMInstance) (p : Fin I.budgets.length) :
    I.toMPIMInstance.budget p = max 1 (I.budgets.getD p.1 1) :=
  MPIMInstance.ofDatabases_budget ..

@[simp]
theorem toMPIMInstance_theta (I : FiniteMPIMInstance) :
    I.toMPIMInstance.theta = (I.theta : ℝ) :=
  MPIMInstance.ofDatabases_theta ..

/-- Decode a concrete slot list allocation `alloc : List (List (ℕ × ℕ))` (listing `(billboard, t)`
pairs for each product `p`) into a function `Fin I.budgets.length → Finset (BillboardSlot _)`. -/
def decodeAlloc (I : FiniteMPIMInstance) (alloc : List (List (ℕ × ℕ))) :
    Fin I.budgets.length → Finset (BillboardSlot (Fin I.numBillboards)) := fun p =>
  ((alloc.getD p.1 []).filterMap fun st =>
    if hb : st.1 < I.numBillboards then
      if st.2 < I.numTimeSteps then
        some ⟨⟨st.1, hb⟩, st.2, 1⟩
      else none
    else none).toFinset

/-- Membership characterization for `I.decodeAlloc alloc p`. -/
theorem mem_decodeAlloc (I : FiniteMPIMInstance) (alloc : List (List (ℕ × ℕ)))
    (p : Fin I.budgets.length) (s : BillboardSlot (Fin I.numBillboards)) :
    s ∈ I.decodeAlloc alloc p ↔
      ∃ st ∈ alloc.getD p.1 [],
        ∃ hb : st.1 < I.numBillboards, st.2 < I.numTimeSteps ∧
          s = ⟨⟨st.1, hb⟩, st.2, 1⟩ := by
  simp only [decodeAlloc, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨st, hst, hopt⟩
    by_cases hb : st.1 < I.numBillboards
    · by_cases ht : st.2 < I.numTimeSteps
      · simp only [hb, ht, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hopt
        exact ⟨st, hst, hb, ht, hopt.symm⟩
      · simp [hb, ht] at hopt
    · simp [hb] at hopt
  · rintro ⟨st, hst, hb, ht, hseq⟩
    refine ⟨st, hst, ?_⟩
    simp [hb, ht, hseq]

/-- Every slot in `I.decodeAlloc alloc p` lies in `I.toBillboardDB.allSlots`. -/
theorem decodeAlloc_subset_slots (I : FiniteMPIMInstance) (alloc : List (List (ℕ × ℕ)))
    (p : Fin I.budgets.length) :
    I.decodeAlloc alloc p ⊆ I.toMPIMInstance.slots := by
  intro s hs
  obtain ⟨st, _, hb, ht, rfl⟩ := (I.mem_decodeAlloc alloc p s).1 hs
  rw [toMPIMInstance_slots]
  exact (I.toBillboardDB.mem_allSlots).2 ⟨⟨st.1, hb⟩, Finset.mem_univ _, st.2, by
    simpa [toBillboardDB_numTimeSteps] using ht, by simp [toBillboardDB]⟩

/-- Flatten `FiniteMPIMInstance` into nested standard containers for canonical binary encoding. -/
@[expose] def toTuple (I : FiniteMPIMInstance) :
    (List ℕ × List ℕ) × ((ℕ × List (List ℕ)) × ((List (List ℕ) × List ℕ) × ℕ)) :=
  ((I.billboardSizes, I.billboardLocs),
    ((I.numTimeSteps, I.userTraces), ((I.userProducts, I.budgets), I.theta)))

/-- `toTuple` is injective. -/
theorem toTuple_injective : Function.Injective toTuple := by
  intro a b h
  cases a; cases b
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

end FiniteMPIMInstance

/-- Canonical binary bitstring encoding of `FiniteMPIMInstance`. -/
@[expose] def encFiniteMPIM : FiniteMPIMInstance ↪ List Bool :=
  Function.Embedding.trans
    ⟨FiniteMPIMInstance.toTuple, FiniteMPIMInstance.toTuple_injective⟩
    (encPair (encPair (encList encNat) (encList encNat))
      (encPair (encPair encNat (encList (encList encNat)))
        (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat)))

/-- Canonical binary encoding of concrete slot allocations `List (List (ℕ × ℕ))`. -/
abbrev encMPIMAlloc : List (List (ℕ × ℕ)) ↪ List Bool :=
  encList (encList (encPair encNat encNat))

/-- Decision version of MPIM (`main.tex:124-152`): pairs `(I, τ)` such that `I` admits a feasible
allocation achieving total influence at least `τ`. -/
@[expose] def MPIMDecision : Set (FiniteMPIMInstance × ℕ) :=
  {p | ∃ alloc, p.1.toMPIMInstance.IsFeasibleAllocation alloc ∧
    (p.2 : ℝ) ≤ p.1.toMPIMInstance.totalInfluence alloc}

/-- Canonical binary encoding of `MPIMDecision` instances. -/
abbrev encMPIMDecision : FiniteMPIMInstance × ℕ ↪ List Bool :=
  encPair encFiniteMPIM encNat

/-! ### NP-Hardness of Unweighted Set Cover (`Cslib.Complexity.SetCover`) -/

private def vertexCoverToSetCover (x : VertexCoverInstance) : SetSystem × ℕ :=
  let vs := x.graph.vertices.eraseDupsBy fun a b => decide (a = b)
  let es := (VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
  if decide (x.k ≤ vs.length) then
    let ground := List.range es.length
    let sets := vs.map fun v =>
      (es.zipIdx.filter fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd
    (⟨ground, sets⟩, x.k)
  else
    (⟨[0], []⟩, 0)

private theorem computableInPolyTime_vertexCoverToSetCover :
    ComputableInPolyTime vertexCoverToSetCover encVertexCoverInstance encSetCover := by
  have hG : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph)
      encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime ComputableInPolyTime.id'
  have hk : ComputableInPolyTime (fun x : VertexCoverInstance => x.k)
      encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime ComputableInPolyTime.id'
  have hverts : ComputableInPolyTime (fun x : VertexCoverInstance => x.graph.vertices)
      encVertexCoverInstance (encList encNat) :=
    encGraph_vertices_polyTime hG
  have hvs : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.vertices.eraseDupsBy fun a b => decide (a = b))
      encVertexCoverInstance (encList encNat) := by
    refine ComputableInPolyTime.eraseDupsByWithInput hverts ?_
    have h1 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.1.2)
        (encPair (encPair encVertexCoverInstance encNat) encNat) encNat :=
      (ComputableInPolyTime.snd encVertexCoverInstance encNat).comp
        (ComputableInPolyTime.fst (encPair encVertexCoverInstance encNat) encNat)
    have h2 : ComputableInPolyTime (fun q : (VertexCoverInstance × ℕ) × ℕ => q.2)
        (encPair (encPair encVertexCoverInstance encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encPair encVertexCoverInstance encNat) encNat
    exact h1.decide_eq' h2
  have hdecl : ComputableInPolyTime
      (fun x : VertexCoverInstance => VertexCover.declaredEdges x.graph)
      encVertexCoverInstance (encList (encPair encNat encNat)) :=
    VertexCover.computableInPolyTime_declaredEdges.comp hG
  have hes : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2))
      encVertexCoverInstance (encList (encPair encNat encNat)) := by
    refine (ComputableInPolyTime.filter (encA := encPair encNat encNat) ?_).comp hdecl
    exact ComputableInPolyTime.decide_ne
      (ComputableInPolyTime.fst encNat encNat) (ComputableInPolyTime.snd encNat encNat)
  have hguard : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        decide (x.k ≤ (x.graph.vertices.eraseDupsBy fun a b => decide (a = b)).length))
      encVertexCoverInstance encBool :=
    ComputableInPolyTime.binary_le' hk (ComputableInPolyTime.length_list_binary' hvs)
  have hground : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        List.range ((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).length)
      encVertexCoverInstance (encList encNat) := by
    have hrg : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          List.range
            ((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).length)
        encVertexCoverInstance (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.length_list (encPair encNat encNat)).comp hes)
    have hmap : ComputableInPolyTime
        (fun x : VertexCoverInstance =>
          (List.range
            ((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).length).map
              fun n => n)
        encVertexCoverInstance (encList encNat) :=
      ComputableInPolyTime.mapWith
        (f := fun p : Unit × ℕ => p.2)
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnit encUnary))
        (ComputableInPolyTime.const ()) hrg
    have heq : (fun x : VertexCoverInstance =>
          (List.range
            ((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).length).map
              fun n => n) =
        (fun x : VertexCoverInstance =>
          List.range
            ((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).length) :=
      funext fun _ => List.map_id _
    rwa [heq] at hmap
  have hsets : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (x.graph.vertices.eraseDupsBy fun a b => decide (a = b)).map fun v =>
          (((VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)).zipIdx.filter
            fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd)
      encVertexCoverInstance encNatSetList := by
    dsimp only [encNatSetList]
    refine ComputableInPolyTime.mapWith
      (f := fun q : VertexCoverInstance × ℕ =>
        (((VertexCover.declaredEdges q.1.graph).filter fun e => decide (e.1 ≠ e.2)).zipIdx.filter
          fun ei => decide (ei.1.1 = q.2) || decide (ei.1.2 = q.2)).map Prod.snd)
      (encB := encList encNat) ?_ ComputableInPolyTime.id' hvs
    let encXV := encPair encVertexCoverInstance encNat
    have hzip : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ =>
          ((VertexCover.declaredEdges q.1.graph).filter fun e => decide (e.1 ≠ e.2)).zipIdx)
        encXV (encList (encPair (encPair encNat encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encPair encNat encNat)).comp
        (hes.comp (ComputableInPolyTime.fst _ _))
    have hfilt : ComputableInPolyTime
        (fun q : VertexCoverInstance × ℕ =>
          (((VertexCover.declaredEdges q.1.graph).filter fun e =>
              decide (e.1 ≠ e.2)).zipIdx).filter fun ei =>
            decide (ei.1.1 = q.2) || decide (ei.1.2 = q.2))
        encXV (encList (encPair (encPair encNat encNat) encUnary)) := by
      refine ComputableInPolyTime.filterWithInput hzip ?_
      let encE := encPair encXV (encPair (encPair encNat encNat) encUnary)
      have hv : ComputableInPolyTime
          (fun r : (VertexCoverInstance × ℕ) × ((ℕ × ℕ) × ℕ) => r.1.2) encE encNat :=
        (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have he1 : ComputableInPolyTime
          (fun r : (VertexCoverInstance × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.1) encE encNat :=
        (ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      have he2 : ComputableInPolyTime
          (fun r : (VertexCoverInstance × ℕ) × ((ℕ × ℕ) × ℕ) => r.2.1.2) encE encNat :=
        (ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      exact ComputableInPolyTime.bool_or' (he1.decide_eq' hv) (he2.decide_eq' hv)
    exact ComputableInPolyTime.mapWith
      (f := fun p : Unit × ((ℕ × ℕ) × ℕ) => p.2.2)
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd encUnit _)))
      (ComputableInPolyTime.const ()) hfilt
  have hmain : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        let vs := x.graph.vertices.eraseDupsBy fun a b => decide (a = b)
        let es := (VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
        (SetSystem.mk (List.range es.length)
          (vs.map fun v =>
            (es.zipIdx.filter fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd),
          x.k))
      encVertexCoverInstance encSetCover :=
    (computableInPolyTime_setSystemMk hground hsets).prod hk
  have hite := ComputableInPolyTime.ite' hguard hmain
    (ComputableInPolyTime.const ((⟨[0], []⟩ : SetSystem), (0 : ℕ)))
  have hfn : (fun x =>
      if decide (x.k ≤ (x.graph.vertices.eraseDupsBy fun a b => decide (a = b)).length) = true
      then
        let vs := x.graph.vertices.eraseDupsBy fun a b => decide (a = b)
        let es := (VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
        (SetSystem.mk (List.range es.length)
          (vs.map fun v =>
            (es.zipIdx.filter fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd),
          x.k)
      else (⟨[0], []⟩, 0)) = vertexCoverToSetCover := by
    funext x
    rfl
  rwa [hfn] at hite

/-- Unweighted Set Cover (`Cslib.Complexity.SetCover`) is `NP`-hard, via polynomial-time reduction
from `Cslib.Complexity.VertexCover`. -/
theorem setCover_npHard : NPHard encSetCover SetCover := by
  refine VertexCover_npHard.trans
    ⟨vertexCoverToSetCover, computableInPolyTime_vertexCoverToSetCover, fun x => ?_⟩
  rw [mem_VertexCover_iff_exists_card_le]
  let vs := x.graph.vertices.eraseDupsBy fun a b => decide (a = b)
  let es := (VertexCover.declaredEdges x.graph).filter fun e => decide (e.1 ≠ e.2)
  have hvs_mem : ∀ v, v ∈ vs ↔ v ∈ x.graph.vertices := fun _ => List.mem_eraseDupsBy_eq
  have hvs_nd : vs.Nodup := List.nodup_eraseDupsBy_eq x.graph.vertices
  have hvs_card : vs.length = x.graph.vertices.toFinset.card := by
    have hfin : vs.toFinset = x.graph.vertices.toFinset := by
      ext v; simp [hvs_mem]
    rw [← hfin, List.toFinset_card_of_nodup hvs_nd]
  have hes_mem : ∀ e, e ∈ es ↔
      e ∈ x.graph.edges ∧ e.1 ∈ x.graph.vertices ∧ e.2 ∈ x.graph.vertices ∧ e.1 ≠ e.2 := by
    intro e
    simp only [es, List.mem_filter, VertexCover.mem_declaredEdges, decide_eq_true_eq, and_assoc]
  change _ ↔ (if decide (x.k ≤ vs.length) = true then
    (⟨List.range es.length, vs.map fun v =>
      (es.zipIdx.filter fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd⟩, x.k)
    else (⟨[0], []⟩, 0)) ∈ SetCover
  by_cases hkle : x.k ≤ vs.length
  · simp only [hkle, decide_true, ↓reduceIte, mem_SetCover_iff]
    let sets := vs.map fun v =>
      (es.zipIdx.filter fun ei => decide (ei.1.1 = v) || decide (ei.1.2 = v)).map Prod.snd
    have hsets_len : sets.length = vs.length := List.length_map _
    have hmem_sets : ∀ (i : Fin sets.length) (r : ℕ),
        r ∈ sets[i.1]'i.2 ↔
          ∃ hr : r < es.length,
            (es[r]'hr).1 = vs[i.1]'(hsets_len ▸ i.2) ∨
              (es[r]'hr).2 = vs[i.1]'(hsets_len ▸ i.2) := by
      intro i r
      simp only [sets, List.getElem_map, List.mem_map, List.mem_filter, Bool.or_eq_true,
        decide_eq_true_eq, List.mem_zipIdx_iff_getElem?]
      constructor
      · rintro ⟨⟨e, r'⟩, ⟨hget, hinc⟩, rfl⟩
        have hr' : r' < es.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        rw [List.getElem?_eq_getElem hr', Option.some.injEq] at hget
        exact ⟨hr', hget ▸ hinc⟩
      · rintro ⟨hr, hinc⟩
        exact ⟨(es[r]'hr, r), ⟨by simp [List.getElem?_eq_getElem hr], hinc⟩, rfl⟩
    constructor
    · rintro ⟨_, S, hSV, hScov, hScard⟩
      let C : Finset (Fin sets.length) :=
        Finset.univ.filter fun i : Fin sets.length => vs[i.1]'(hsets_len ▸ i.2) ∈ S
      refine ⟨C, ?_, ?_⟩
      · intro r hr
        rw [List.mem_range] at hr
        have he := (hes_mem (es[r]'hr)).1 (List.getElem_mem hr)
        have hadj : x.graph.toSimpleGraph.Adj (es[r]'hr).1 (es[r]'hr).2 :=
          Graph.toSimpleGraph_adj.2 ⟨he.2.2.2, Or.inl he.1⟩
        rcases hScov _ he.2.1 _ he.2.2.1 hadj with h1 | h2
        · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((hvs_mem _).2 he.2.1)
          let idx : Fin sets.length := ⟨j, hsets_len.symm ▸ hj⟩
          refine ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [idx, hjv] using h1⟩,
            (hmem_sets idx r).2 ⟨hr, Or.inl hjv.symm⟩⟩
        · obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem ((hvs_mem _).2 he.2.2.1)
          let idx : Fin sets.length := ⟨j, hsets_len.symm ▸ hj⟩
          refine ⟨idx, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [idx, hjv] using h2⟩,
            (hmem_sets idx r).2 ⟨hr, Or.inr hjv.symm⟩⟩
      · have hle : C.card ≤ S.card := by
          refine Finset.card_le_card_of_injOn (fun i : Fin sets.length => vs[i.1]'(hsets_len ▸ i.2))
            (fun i hi => (Finset.mem_filter.1 hi).2) ?_
          intro i₁ _ i₂ _ h
          have hinj : (⟨i₁.1, hsets_len ▸ i₁.2⟩ : Fin vs.length) = ⟨i₂.1, hsets_len ▸ i₂.2⟩ :=
            (List.nodup_iff_injective_getElem.1 hvs_nd) h
          exact Fin.ext (congrArg (Fin.val : Fin vs.length → ℕ) hinj)
        exact hle.trans hScard
    · rintro ⟨C, hCcov, hCcard⟩
      let S : Finset ℕ := C.image fun i : Fin sets.length => vs[i.1]'(hsets_len ▸ i.2)
      refine ⟨hvs_card ▸ hkle, S, ?_, ?_, Finset.card_image_le.trans hCcard⟩
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
        exact (hvs_mem _).1 (List.getElem_mem _)
      · intro u hu v hv huv
        obtain ⟨hne, hedge | hedge⟩ := Graph.toSimpleGraph_adj.1 huv
        · have he : (u, v) ∈ es := (hes_mem (u, v)).2 ⟨hedge, hu, hv, hne⟩
          obtain ⟨r, hr, hre⟩ := List.getElem_of_mem he
          obtain ⟨i, hiC, hir⟩ := hCcov r (List.mem_range.2 hr)
          obtain ⟨_, hinc⟩ := (hmem_sets i r).1 hir
          rw [hre] at hinc
          rcases hinc with h1 | h2
          · exact Or.inl (Finset.mem_image.2 ⟨i, hiC, h1.symm⟩)
          · exact Or.inr (Finset.mem_image.2 ⟨i, hiC, h2.symm⟩)
        · have he : (v, u) ∈ es := (hes_mem (v, u)).2 ⟨hedge, hv, hu, hne.symm⟩
          obtain ⟨r, hr, hre⟩ := List.getElem_of_mem he
          obtain ⟨i, hiC, hir⟩ := hCcov r (List.mem_range.2 hr)
          obtain ⟨_, hinc⟩ := (hmem_sets i r).1 hir
          rw [hre] at hinc
          rcases hinc with h1 | h2
          · exact Or.inr (Finset.mem_image.2 ⟨i, hiC, h1.symm⟩)
          · exact Or.inl (Finset.mem_image.2 ⟨i, hiC, h2.symm⟩)
  · simp only [hkle, decide_false, Bool.false_eq_true, ↓reduceIte, mem_SetCover_iff]
    constructor
    · rintro ⟨hk, _⟩; exact absurd (hvs_card ▸ hk) hkle
    · rintro ⟨C, hC, _⟩
      obtain ⟨i, _, _⟩ := hC 0 (by simp)
      exact Fin.elim0 i

/-! ### Polynomial-Time 2-Product Balanced-Popularity Reduction from Set Cover -/

/-- Constant YES `FiniteMPIMInstance` (`OPT = 4`) used when `S.ground = []`. -/
@[expose] def trivialYesMPIM : FiniteMPIMInstance where
  billboardSizes := [1]
  billboardLocs := [0]
  numTimeSteps := 2
  userTraces := [[0, 1], [0, 1], [1, 0], [1, 0]]
  userProducts := [[0], [0], [1], [1]]
  budgets := [1, 1]
  theta := 1

@[simp] theorem trivialYesMPIM_billboardSizes : trivialYesMPIM.billboardSizes = [1] := rfl
@[simp] theorem trivialYesMPIM_billboardLocs : trivialYesMPIM.billboardLocs = [0] := rfl
@[simp] theorem trivialYesMPIM_numBillboards : trivialYesMPIM.numBillboards = 1 := rfl
@[simp] theorem trivialYesMPIM_numTimeSteps : trivialYesMPIM.numTimeSteps = 2 := rfl
@[simp] theorem trivialYesMPIM_userTraces :
    trivialYesMPIM.userTraces = [[0, 1], [0, 1], [1, 0], [1, 0]] := rfl
@[simp] theorem trivialYesMPIM_userProducts :
    trivialYesMPIM.userProducts = [[0], [0], [1], [1]] := rfl
@[simp] theorem trivialYesMPIM_budgets : trivialYesMPIM.budgets = [1, 1] := rfl
@[simp] theorem trivialYesMPIM_theta : trivialYesMPIM.theta = 1 := rfl

/-- Constant NO `FiniteMPIMInstance` (`OPT = 0`) used when `S.ground ≠ []` and `k = 0`. -/
@[expose] def trivialNoMPIM : FiniteMPIMInstance where
  billboardSizes := [1]
  billboardLocs := [0]
  numTimeSteps := 1
  userTraces := [[1], [1], [0], [0]]
  userProducts := [[0], [0], [1], [1]]
  budgets := [1, 1]
  theta := 1

@[simp] theorem trivialNoMPIM_billboardSizes : trivialNoMPIM.billboardSizes = [1] := rfl
@[simp] theorem trivialNoMPIM_billboardLocs : trivialNoMPIM.billboardLocs = [0] := rfl
@[simp] theorem trivialNoMPIM_numBillboards : trivialNoMPIM.numBillboards = 1 := rfl
@[simp] theorem trivialNoMPIM_numTimeSteps : trivialNoMPIM.numTimeSteps = 1 := rfl
@[simp] theorem trivialNoMPIM_userTraces :
    trivialNoMPIM.userTraces = [[1], [1], [0], [0]] := rfl
@[simp] theorem trivialNoMPIM_userProducts :
    trivialNoMPIM.userProducts = [[0], [0], [1], [1]] := rfl
@[simp] theorem trivialNoMPIM_budgets : trivialNoMPIM.budgets = [1, 1] := rfl
@[simp] theorem trivialNoMPIM_theta : trivialNoMPIM.theta = 1 := rfl

/-- Core 2-product balanced-popularity gadget mapping `(S, k)` (with deduplicated ground `U`) to a
`FiniteMPIMInstance` with `1` billboard of size `1`, `m + 1` time slots, `2|U|` users per product,
budgets `[k, 1]`, and threshold `\theta = 1`. -/
@[expose] def setCoverGadgetMPIM (S : SetSystem) (k : ℕ) (U : List ℕ) : FiniteMPIMInstance :=
  let traces0 : List (List ℕ) :=
    U.map fun u => (S.sets.map fun A => if u ∈ A then 0 else 1) ++ [1]
  let trace1 : List ℕ := List.replicate S.sets.length 1 ++ [0]
  let traces1 : List (List ℕ) := List.replicate U.length trace1
  { billboardSizes := [1]
    billboardLocs := [0]
    numTimeSteps := S.sets.length + 1
    userTraces := (traces0 ++ traces0) ++ (traces1 ++ traces1)
    userProducts :=
      List.replicate (U.length + U.length) [0] ++ List.replicate (U.length + U.length) [1]
    budgets := [k, 1]
    theta := 1 }

@[simp] theorem setCoverGadgetMPIM_billboardSizes (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).billboardSizes = [1] := rfl
@[simp] theorem setCoverGadgetMPIM_billboardLocs (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).billboardLocs = [0] := rfl
@[simp] theorem setCoverGadgetMPIM_numBillboards (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).numBillboards = 1 := rfl
@[simp] theorem setCoverGadgetMPIM_numTimeSteps (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).numTimeSteps = S.sets.length + 1 := rfl
theorem setCoverGadgetMPIM_userTraces (S : SetSystem) (k : ℕ) (U : List ℕ) :
    let traces0 := U.map fun u => (S.sets.map fun A => if u ∈ A then 0 else 1) ++ [1]
    let traces1 := List.replicate U.length (List.replicate S.sets.length 1 ++ [0])
    (setCoverGadgetMPIM S k U).userTraces = (traces0 ++ traces0) ++ (traces1 ++ traces1) := rfl
@[simp] theorem setCoverGadgetMPIM_userProducts (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).userProducts =
      List.replicate (U.length + U.length) [0] ++ List.replicate (U.length + U.length) [1] := rfl
@[simp] theorem setCoverGadgetMPIM_budgets (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).budgets = [k, 1] := rfl
@[simp] theorem setCoverGadgetMPIM_theta (S : SetSystem) (k : ℕ) (U : List ℕ) :
    (setCoverGadgetMPIM S k U).theta = 1 := rfl

/-- Polynomial-time reduction from `Cslib.Complexity.SetCover` to `FiniteMPIMInstance`. -/
@[expose] def setCoverToMPIM (p : SetSystem × ℕ) : FiniteMPIMInstance :=
  let U := p.1.ground.eraseDupsBy fun a b => decide (a = b)
  if U.isEmpty then trivialYesMPIM
  else if decide (p.2 = 0) then trivialNoMPIM
  else setCoverGadgetMPIM p.1 p.2 U

private theorem computableInPolyTime_finiteMPIMMk {γ : Type} {enc : γ ↪ List Bool}
    {bs bl : γ → List ℕ} {nt : γ → ℕ} {ut up : γ → List (List ℕ)} {bd : γ → List ℕ}
    {th : γ → ℕ}
    (hbs : ComputableInPolyTime bs enc (encList encNat))
    (hbl : ComputableInPolyTime bl enc (encList encNat))
    (hnt : ComputableInPolyTime nt enc encNat)
    (hut : ComputableInPolyTime ut enc (encList (encList encNat)))
    (hup : ComputableInPolyTime up enc (encList (encList encNat)))
    (hbd : ComputableInPolyTime bd enc (encList encNat))
    (hth : ComputableInPolyTime th enc encNat) :
    ComputableInPolyTime
      (fun x => FiniteMPIMInstance.mk (bs x) (bl x) (nt x) (ut x) (up x) (bd x) (th x))
      enc encFiniteMPIM := by
  have htup : ComputableInPolyTime
      (fun x => FiniteMPIMInstance.toTuple
        (FiniteMPIMInstance.mk (bs x) (bl x) (nt x) (ut x) (up x) (bd x) (th x)))
      enc
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encPair encNat (encList (encList encNat)))
          (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat))) :=
    (hbs.prod hbl).prod ((hnt.prod hut).prod ((hup.prod hbd).prod hth))
  rcases htup with ⟨t, s, ht, hs, htm⟩
  exact ⟨t, s, ht, hs, htm⟩

/-- `setCoverToMPIM` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_setCoverToMPIM :
    ComputableInPolyTime setCoverToMPIM encSetCover encFiniteMPIM := by
  have hS : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1) encSetCover encSetSystem :=
    ComputableInPolyTime.fst encSetSystem encNat
  have hk : ComputableInPolyTime (fun p : SetSystem × ℕ => p.2) encSetCover encNat :=
    ComputableInPolyTime.snd encSetSystem encNat
  have hground : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.ground)
      encSetCover (encList encNat) :=
    computableInPolyTime_setSystemGround.comp hS
  have hsets : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets)
      encSetCover (encList (encList encNat)) :=
    computableInPolyTime_setSystemSets.comp hS
  have hU : ComputableInPolyTime
      (fun p : SetSystem × ℕ => p.1.ground.eraseDupsBy fun a b => decide (a = b))
      encSetCover (encList encNat) := by
    refine ComputableInPolyTime.eraseDupsByWithInput hground ?_
    have h1 : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.1.2)
        (encPair (encPair encSetCover encNat) encNat) encNat :=
      (ComputableInPolyTime.snd encSetCover encNat).comp
        (ComputableInPolyTime.fst (encPair encSetCover encNat) encNat)
    have h2 : ComputableInPolyTime (fun q : ((SetSystem × ℕ) × ℕ) × ℕ => q.2)
        (encPair (encPair encSetCover encNat) encNat) encNat :=
      ComputableInPolyTime.snd (encPair encSetCover encNat) encNat
    exact h1.decide_eq' h2
  have hUlen : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (p.1.ground.eraseDupsBy fun a b => decide (a = b)).length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hU
  have hsetsLenUnary : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encUnary :=
    (ComputableInPolyTime.length_list (encList encNat)).comp hsets
  have hsetsLenBin : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length)
      encSetCover encNat :=
    ComputableInPolyTime.length_list_binary' hsets
  have hnt : ComputableInPolyTime (fun p : SetSystem × ℕ => p.1.sets.length + 1)
      encSetCover encNat :=
    ComputableInPolyTime.binary_add' hsetsLenBin (ComputableInPolyTime.const 1)
  have htrace0 : ComputableInPolyTime
      (fun q : (SetSystem × ℕ) × ℕ =>
        (q.1.1.sets.map fun A => if q.2 ∈ A then 0 else 1) ++ [1])
      (encPair encSetCover encNat) (encList encNat) := by
    have hqSets : ComputableInPolyTime (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets)
        (encPair encSetCover encNat) (encList (encList encNat)) :=
      hsets.comp (ComputableInPolyTime.fst encSetCover encNat)
    have hmap : ComputableInPolyTime
        (fun q : (SetSystem × ℕ) × ℕ => q.1.1.sets.map fun A => if q.2 ∈ A then 0 else 1)
        (encPair encSetCover encNat) (encList encNat) := by
      refine ComputableInPolyTime.mapWith
        (f := fun r : ((SetSystem × ℕ) × ℕ) × List ℕ => if r.1.2 ∈ r.2 then 0 else 1)
        ?_ ComputableInPolyTime.id' hqSets
      have hmem : ComputableInPolyTime
          (fun r : ((SetSystem × ℕ) × ℕ) × List ℕ => decide (r.1.2 ∈ r.2))
          (encPair (encPair encSetCover encNat) (encList encNat)) encBool :=
        ComputableInPolyTime.decide_mem
          (ComputableInPolyTime.snd (encPair encSetCover encNat) (encList encNat))
          ((ComputableInPolyTime.snd encSetCover encNat).comp
            (ComputableInPolyTime.fst (encPair encSetCover encNat) (encList encNat)))
      have hite : ComputableInPolyTime
          (fun r : ((SetSystem × ℕ) × ℕ) × List ℕ =>
            if decide (r.1.2 ∈ r.2) = true then (0 : ℕ) else 1)
          (encPair (encPair encSetCover encNat) (encList encNat)) encNat :=
        ComputableInPolyTime.ite' hmem
          (ComputableInPolyTime.const (0 : ℕ)) (ComputableInPolyTime.const (1 : ℕ))
      have hfn : (fun r : ((SetSystem × ℕ) × ℕ) × List ℕ =>
          if decide (r.1.2 ∈ r.2) = true then (0 : ℕ) else 1) =
          (fun r => if r.1.2 ∈ r.2 then 0 else 1) := by
        funext r; by_cases h : r.1.2 ∈ r.2 <;> simp [h]
      rwa [hfn] at hite
    exact (ComputableInPolyTime.listAppend encNat).comp
      (hmap.prod (ComputableInPolyTime.const [1]))
  have htraces0 : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (p.1.ground.eraseDupsBy fun a b => decide (a = b)).map fun u =>
          (p.1.sets.map fun A => if u ∈ A then 0 else 1) ++ [1])
      encSetCover (encList (encList encNat)) :=
    ComputableInPolyTime.mapWith htrace0 ComputableInPolyTime.id' hU
  have htrace1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ => List.replicate p.1.sets.length 1 ++ [0])
      encSetCover (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp
      ((ComputableInPolyTime.replicate hsetsLenUnary (ComputableInPolyTime.const 1)).prod
        (ComputableInPolyTime.const [0]))
  have htraces1 : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        List.replicate (p.1.ground.eraseDupsBy fun a b => decide (a = b)).length
          (List.replicate p.1.sets.length 1 ++ [0]))
      encSetCover (encList (encList encNat)) :=
    ComputableInPolyTime.replicate hUlen htrace1
  have huserTraces : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        let U := p.1.ground.eraseDupsBy fun a b => decide (a = b)
        let t0 := U.map fun u => (p.1.sets.map fun A => if u ∈ A then 0 else 1) ++ [1]
        let t1 := List.replicate U.length (List.replicate p.1.sets.length 1 ++ [0])
        (t0 ++ t0) ++ (t1 ++ t1))
      encSetCover (encList (encList encNat)) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp
      (((ComputableInPolyTime.listAppend (encList encNat)).comp (htraces0.prod htraces0)).prod
        ((ComputableInPolyTime.listAppend (encList encNat)).comp (htraces1.prod htraces1)))
  have htwoU : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        (p.1.ground.eraseDupsBy fun a b => decide (a = b)).length +
          (p.1.ground.eraseDupsBy fun a b => decide (a = b)).length)
      encSetCover encUnary :=
    ComputableInPolyTime.unary_add' hUlen hUlen
  have huserProducts : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        let len := (p.1.ground.eraseDupsBy fun a b => decide (a = b)).length
        List.replicate (len + len) [0] ++ List.replicate (len + len) [1])
      encSetCover (encList (encList encNat)) :=
    (ComputableInPolyTime.listAppend (encList encNat)).comp
      ((ComputableInPolyTime.replicate htwoU (ComputableInPolyTime.const [0])).prod
        (ComputableInPolyTime.replicate htwoU (ComputableInPolyTime.const [1])))
  have hbudgets : ComputableInPolyTime (fun p : SetSystem × ℕ => [p.2, 1])
      encSetCover (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (hk.prod (ComputableInPolyTime.const [1]))
  have hgadget : ComputableInPolyTime
      (fun p : SetSystem × ℕ =>
        setCoverGadgetMPIM p.1 p.2 (p.1.ground.eraseDupsBy fun a b => decide (a = b)))
      encSetCover encFiniteMPIM :=
    computableInPolyTime_finiteMPIMMk
      (ComputableInPolyTime.const [1]) (ComputableInPolyTime.const [0])
      hnt huserTraces huserProducts hbudgets (ComputableInPolyTime.const 1)
  have hEmpty : ComputableInPolyTime
      (fun p : SetSystem × ℕ => (p.1.ground.eraseDupsBy fun a b => decide (a = b)).isEmpty)
      encSetCover encBool :=
    (ComputableInPolyTime.listIsEmpty' encNat).comp hU
  have hkZero : ComputableInPolyTime (fun p : SetSystem × ℕ => decide (p.2 = 0))
      encSetCover encBool :=
    hk.decide_eq' (ComputableInPolyTime.const (0 : ℕ))
  have hinner := ComputableInPolyTime.ite' hkZero
    (ComputableInPolyTime.const trivialNoMPIM) hgadget
  have houter := ComputableInPolyTime.ite' hEmpty
    (ComputableInPolyTime.const trivialYesMPIM) hinner
  have hfn : (fun p : SetSystem × ℕ =>
      if (p.1.ground.eraseDupsBy fun a b => decide (a = b)).isEmpty = true then trivialYesMPIM
      else if decide (p.2 = 0) = true then trivialNoMPIM
      else setCoverGadgetMPIM p.1 p.2 (p.1.ground.eraseDupsBy fun a b => decide (a = b))) =
      setCoverToMPIM := by
    funext p
    rfl
  rwa [hfn] at houter

/-! ### Polynomial-Time Positive-Influence Decider -/

/-- Exact polynomial-time Boolean check deciding whether a decoded concrete allocation achieves
strictly positive total influence on a `FiniteMPIMInstance`. -/
@[expose] def hasPositiveInfluenceBool (I : FiniteMPIMInstance)
    (alloc : List (List (ℕ × ℕ))) : Bool :=
  alloc.zipIdx.any fun sp =>
    decide (sp.2 < I.budgets.length) &&
    sp.1.any fun st =>
      decide (st.2 < I.numTimeSteps) &&
      (List.range I.numBillboards).any fun b =>
        decide (b = st.1) &&
        I.userTraces.zipIdx.any fun tu =>
          decide (sp.2 ∈ I.userProducts.getD tu.2 []) &&
          tu.1.zipIdx.any fun lt =>
            decide (lt.2 = st.2) && decide (lt.1 = I.billboardLocs.getD b 0)

/-- Existential characterization of `hasPositiveInfluenceBool I alloc = true`. -/
theorem hasPositiveInfluenceBool_eq_true_iff_exists (I : FiniteMPIMInstance)
    (alloc : List (List (ℕ × ℕ))) :
    hasPositiveInfluenceBool I alloc = true ↔
      ∃ sp : List (ℕ × ℕ) × ℕ, alloc[sp.2]? = some sp.1 ∧ sp.2 < I.budgets.length ∧
        ∃ st ∈ sp.1, st.2 < I.numTimeSteps ∧
          ∃ b < I.numBillboards, b = st.1 ∧
            ∃ tu : List ℕ × ℕ, I.userTraces[tu.2]? = some tu.1 ∧
              sp.2 ∈ I.userProducts.getD tu.2 [] ∧
              ∃ lt : ℕ × ℕ, tu.1[lt.2]? = some lt.1 ∧
                lt.2 = st.2 ∧ lt.1 = I.billboardLocs.getD b 0 := by
  simp only [hasPositiveInfluenceBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_zipIdx_iff_getElem?, List.mem_range]

/-- `hasPositiveInfluenceBool` is computable in multi-tape polynomial time. -/
theorem computableInPolyTime_hasPositiveInfluenceBool :
    ComputableInPolyTime (fun p : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      hasPositiveInfluenceBool p.1 p.2)
      (encPair encFiniteMPIM encMPIMAlloc) encBool := by
  let encP := encPair encFiniteMPIM encMPIMAlloc
  have hI : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) => q.1)
      encP encFiniteMPIM := ComputableInPolyTime.fst encFiniteMPIM encMPIMAlloc
  have hA : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) => q.2)
      encP encMPIMAlloc := ComputableInPolyTime.snd encFiniteMPIM encMPIMAlloc
  have hTup : ComputableInPolyTime
      (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) => q.1.toTuple)
      encP
      (encPair (encPair (encList encNat) (encList encNat))
        (encPair (encPair encNat (encList (encList encNat)))
          (encPair (encPair (encList (encList encNat)) (encList encNat)) encNat))) := by
    rcases hI with ⟨t, s, ht, hs, htm⟩
    exact ⟨t, s, ht, hs, htm⟩
  have hBS : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.billboardSizes) encP (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp hTup)
  have hBL : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.billboardLocs) encP (encList encNat) :=
    (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp hTup)
  have hNT : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.numTimeSteps) encP encNat :=
    (ComputableInPolyTime.fst encNat (encList (encList encNat))).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hTup))
  have hUT : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.userTraces) encP (encList (encList encNat)) :=
    (ComputableInPolyTime.snd encNat (encList (encList encNat))).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hTup))
  have hUP : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.userProducts) encP (encList (encList encNat)) :=
    (ComputableInPolyTime.fst (encList (encList encNat)) (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hTup)))
  have hBD : ComputableInPolyTime (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) =>
      q.1.budgets) encP (encList encNat) :=
    (ComputableInPolyTime.snd (encList (encList encNat)) (encList encNat)).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hTup)))
  have hzipA : ComputableInPolyTime
      (fun q : FiniteMPIMInstance × List (List (ℕ × ℕ)) => q.2.zipIdx)
      encP (encList (encPair (encList (encPair encNat encNat)) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList (encPair encNat encNat))).comp hA
  refine ComputableInPolyTime.anyWithInput hzipA ?_
  let enc1 := encPair encP (encPair (encList (encPair encNat encNat)) encUnary)
  have h1q : ComputableInPolyTime (fun x : (FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ) => x.1) enc1 encP := ComputableInPolyTime.fst _ _
  have h1sp : ComputableInPolyTime (fun x : (FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ) => x.2) enc1 (encPair (encList (encPair encNat encNat)) encUnary) :=
    ComputableInPolyTime.snd _ _
  have hpLt : ComputableInPolyTime (fun x : (FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ) => decide (x.2.2 < x.1.1.budgets.length)) enc1 encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.snd _ _).comp h1sp))
      (ComputableInPolyTime.length_list_binary' (hBD.comp h1q))
  refine ComputableInPolyTime.bool_and' hpLt ?_
  refine ComputableInPolyTime.anyWithInput ((ComputableInPolyTime.fst _ _).comp h1sp) ?_
  let enc2 := encPair enc1 (encPair encNat encNat)
  have h2x : ComputableInPolyTime (fun y : ((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => y.1) enc2 enc1 := ComputableInPolyTime.fst _ _
  have h2st : ComputableInPolyTime (fun y : ((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => y.2) enc2 (encPair encNat encNat) :=
    ComputableInPolyTime.snd _ _
  have htLt : ComputableInPolyTime (fun y : ((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => decide (y.2.2 < y.1.1.1.numTimeSteps)) enc2 encBool :=
    ComputableInPolyTime.binary_lt'
      ((ComputableInPolyTime.snd encNat encNat).comp h2st)
      (hNT.comp (h1q.comp h2x))
  refine ComputableInPolyTime.bool_and' htLt ?_
  have hnumB : ComputableInPolyTime (fun y : ((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ) => y.1.1.1.numBillboards) enc2 encUnary :=
    ComputableInPolyTime.unary_max.comp
      ((ComputableInPolyTime.const 1).prod
        ((ComputableInPolyTime.length_list encNat).comp (hBS.comp (h1q.comp h2x))))
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.range.comp hnumB) ?_
  let enc3 := encPair enc2 encUnary
  have h3y : ComputableInPolyTime (fun z : (((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ => z.1) enc3 enc2 := ComputableInPolyTime.fst _ _
  have h3b : ComputableInPolyTime (fun z : (((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ => z.2) enc3 encUnary := ComputableInPolyTime.snd _ _
  have hbEq : ComputableInPolyTime (fun z : (((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ => decide (z.2 = z.1.2.1)) enc3 encBool :=
    (ComputableInPolyTime.unary_to_binary.comp h3b).decide_eq'
      ((ComputableInPolyTime.fst encNat encNat).comp (h2st.comp h3y))
  refine ComputableInPolyTime.bool_and' hbEq ?_
  have hzipUT : ComputableInPolyTime (fun z : (((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ => z.1.1.1.1.userTraces.zipIdx)
      enc3 (encList (encPair (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp (hUT.comp (h1q.comp (h2x.comp h3y)))
  refine ComputableInPolyTime.anyWithInput hzipUT ?_
  let enc4 := encPair enc3 (encPair (encList encNat) encUnary)
  have h4z : ComputableInPolyTime (fun w : ((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) => w.1) enc4 enc3 :=
    ComputableInPolyTime.fst _ _
  have h4tu : ComputableInPolyTime (fun w : ((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) => w.2)
      enc4 (encPair (encList encNat) encUnary) := ComputableInPolyTime.snd _ _
  have hprodList : ComputableInPolyTime (fun w : ((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) =>
      w.1.1.1.1.1.userProducts.getD w.2.2 []) enc4 (encList encNat) :=
    ComputableInPolyTime.listGetDWithInput
      (hUP.comp (h1q.comp (h2x.comp (h3y.comp h4z))))
      ((ComputableInPolyTime.snd _ _).comp h4tu) []
  have hpMem : ComputableInPolyTime (fun w : ((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) =>
      decide (w.1.1.1.2.2 ∈ w.1.1.1.1.1.userProducts.getD w.2.2 [])) enc4 encBool :=
    ComputableInPolyTime.decide_mem hprodList
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd _ _).comp (h1sp.comp (h2x.comp (h3y.comp h4z)))))
  refine ComputableInPolyTime.bool_and' hpMem ?_
  have hzipTr : ComputableInPolyTime (fun w : ((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ) => w.2.1.zipIdx)
      enc4 (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp ((ComputableInPolyTime.fst _ _).comp h4tu)
  refine ComputableInPolyTime.anyWithInput hzipTr ?_
  let enc5 := encPair enc4 (encPair encNat encUnary)
  have h5w : ComputableInPolyTime (fun v : (((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => v.1) enc5 enc4 :=
    ComputableInPolyTime.fst _ _
  have h5lt : ComputableInPolyTime (fun v : (((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) => v.2)
      enc5 (encPair encNat encUnary) := ComputableInPolyTime.snd _ _
  have htEq : ComputableInPolyTime (fun v : (((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (v.2.2 = v.1.1.1.2.2)) enc5 encBool :=
    (ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp h5lt)).decide_eq'
      ((ComputableInPolyTime.snd encNat encNat).comp (h2st.comp (h3y.comp (h4z.comp h5w))))
  have hlocVal : ComputableInPolyTime (fun v : (((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
      v.1.1.1.1.1.1.billboardLocs.getD v.1.1.2 0) enc5 encNat :=
    ComputableInPolyTime.listGetDWithInput
      (hBL.comp (h1q.comp (h2x.comp (h3y.comp (h4z.comp h5w)))))
      (h3b.comp (h4z.comp h5w)) 0
  have hlocEq : ComputableInPolyTime (fun v : (((((FiniteMPIMInstance × List (List (ℕ × ℕ))) ×
      (List (ℕ × ℕ) × ℕ)) × (ℕ × ℕ)) × ℕ) × (List ℕ × ℕ)) × (ℕ × ℕ) =>
      decide (v.2.1 = v.1.1.1.1.1.1.billboardLocs.getD v.1.1.2 0)) enc5 encBool :=
    ((ComputableInPolyTime.fst encNat encUnary).comp h5lt).decide_eq' hlocVal
  exact ComputableInPolyTime.bool_and' htEq hlocEq

end Papers.arxiv_2510_20600
