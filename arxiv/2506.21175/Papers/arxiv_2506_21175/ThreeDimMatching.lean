module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ThreeExactCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# NP-Hardness of Unary 3-Dimensional Matching

Self-contained polynomial-time reduction from `Cslib.Complexity.ThreeExactCover` (`3XC`) to
unary-encoded **3-Dimensional Matching** (`ThreeDimMatching`, `3DM`), providing the intermediate
problem for the strong NP-completeness of Numerical 3-Dimensional Matching in `Numerical3DM.lean`.

## Main definitions

* `Papers.arxiv_2506_21175.ThreeDimMatchingInstance`: instance `(size, triples)` of `3DM`.
* `Papers.arxiv_2506_21175.encThreeDimMatching`: unary encoding of `ThreeDimMatchingInstance`.
* `Papers.arxiv_2506_21175.ThreeDimMatching`: the `3DM` decision language.
* `Papers.arxiv_2506_21175.threeXCToThreeDM`: polynomial-time reduction `3XC ≤_p 3DM`.

## Main results

* `Papers.arxiv_2506_21175.polyTimeReducible_threeExactCover_threeDimMatching`:
  `PolyTimeReducible encNatSetList encThreeDimMatching ThreeExactCover ThreeDimMatching`.
* `Papers.arxiv_2506_21175.threeDimMatching_npHard`: unary `3DM` is NP-hard.
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- An instance of 3-Dimensional Matching (`3DM`): target set size `size` (representing three
disjoint sets `A = B = C = {0, ..., size - 1}`) and a list of allowed triples `W ⊆ ℕ × ℕ × ℕ`. -/
@[ext]
structure ThreeDimMatchingInstance where
  /-- Size of each of the three disjoint sets `A`, `B`, `C`. -/
  size : ℕ
  /-- List of allowed triples `(a, b, c)`. -/
  triples : List (ℕ × ℕ × ℕ)

/-- Unary encoding of `ThreeDimMatchingInstance`. -/
def encThreeDimMatching : ThreeDimMatchingInstance ↪ List Bool :=
  ⟨fun x =>
      encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))) (x.size, x.triples),
    fun x y h => by
      have hp := (encPair encUnary
        (encList (encPair encUnary (encPair encUnary encUnary)))).injective h
      cases x; cases y
      simp only [Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl⟩; rfl⟩

/-- Unfolding equation for `encThreeDimMatching`. -/
theorem encThreeDimMatching_apply (x : ThreeDimMatchingInstance) :
    encThreeDimMatching x =
      encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary)))
        (x.size, x.triples) := by
  rfl

/-- **3-Dimensional Matching (`3DM`)**: existence of permutations `πB, πC` of `Fin size` such that
every triple `(a, πB a, πC a)` belongs to `triples`. -/
def ThreeDimMatching : Set ThreeDimMatchingInstance :=
  {x | ∃ (πB πC : Equiv.Perm (Fin x.size)),
    ∀ a : Fin x.size, (a.val, (πB a).val, (πC a).val) ∈ x.triples}

/-- Membership characterization for `ThreeDimMatching`. -/
theorem mem_threeDimMatching_iff {x : ThreeDimMatchingInstance} :
    x ∈ ThreeDimMatching ↔
      ∃ (πB πC : Equiv.Perm (Fin x.size)),
        ∀ a : Fin x.size, (a.val, (πB a).val, (πC a).val) ∈ x.triples := by rfl

private lemma threeDimMatching_noInstance :
    (⟨1, []⟩ : ThreeDimMatchingInstance) ∉ ThreeDimMatching := by
  rintro ⟨πB, πC, h⟩
  simpa using h ⟨0, by decide⟩

private lemma ptPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma ptCons {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {h : γ → α} {t : γ → List α}
    (hh : ComputableInPolyTime h encIn encA) (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (ptPair hh ht)

private lemma ptAppend {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l r : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hr : ComputableInPolyTime r encIn (encList encA)) :
    ComputableInPolyTime (fun x => l x ++ r x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (ptPair hl hr)

private lemma ptAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (ptPair hp hq)

private def isTripleBool (S : List ℕ) : Bool :=
  (S.length == 3) && (S.getD 0 0 != S.getD 1 0) && (S.getD 0 0 != S.getD 2 0) &&
    (S.getD 1 0 != S.getD 2 0)

private lemma isTripleBool_iff (S : List ℕ) : isTripleBool S = true ↔ S.length = 3 ∧ S.Nodup := by
  rcases S with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, t⟩⟩⟩⟩
  all_goals simp [isTripleBool, List.getD, List.nodup_cons, and_assoc, and_left_comm, and_comm]

private def universeOf (C : List (List ℕ)) : List ℕ :=
  Graph.distinctVertices ⟨C.flatten, []⟩

private lemma mem_universeOf {C : List (List ℕ)} {u : ℕ} :
    u ∈ universeOf C ↔ u ∈ C.flatten :=
  Graph.mem_distinctVertices

private lemma nodup_universeOf (C : List (List ℕ)) : (universeOf C).Nodup :=
  Graph.nodup_distinctVertices ⟨C.flatten, []⟩

private def idxIn (U : List ℕ) (u : ℕ) : ℕ :=
  (((U.zipIdx).filter fun p => p.1 == u).getD 0 (0, 0)).2

private lemma nodup_zipIdx_aux {α : Type*} (l : List α) : l.zipIdx.Nodup :=
  List.Nodup.of_map Prod.snd (by
    have h : l.zipIdx.map Prod.snd = List.range l.length := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    rw [h]; exact List.nodup_range)

private lemma idxIn_lt_and_get {U : List ℕ} (hnd : U.Nodup) {u : ℕ} (hu : u ∈ U) :
    idxIn U u < U.length ∧ U.getD (idxIn U u) 0 = u := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hfilt : (U.zipIdx.filter fun p => p.1 == U[i]) = [(U[i], i)] := by
    have hmem : (U[i], i) ∈ U.zipIdx.filter fun p => p.1 == U[i] := by
      simp [List.mem_filter, List.mem_zipIdx_iff_getElem?, hi]
    have hnd_z : (U.zipIdx.filter fun p => p.1 == U[i]).Nodup := (nodup_zipIdx_aux U).filter _
    have hall : ∀ p ∈ U.zipIdx.filter fun p => p.1 == U[i], p = (U[i], i) := by
      intro ⟨v, j⟩ hp
      simp only [List.mem_filter, List.mem_zipIdx_iff_getElem?, beq_iff_eq] at hp
      obtain ⟨hget, rfl⟩ := hp
      have hj : j < U.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        simp at hget
      rw [List.getElem?_eq_getElem hj, Option.some.injEq] at hget
      have hji : j = i := (List.Nodup.getElem_inj_iff hnd).mp hget
      subst hji; rfl
    cases h : U.zipIdx.filter fun p => p.1 == U[i] with
    | nil => rw [h] at hmem; simp at hmem
    | cons p rest =>
      rw [h] at hnd_z hall
      have hp : p = (U[i], i) := hall p (List.mem_cons_self ..)
      subst hp
      cases rest with
      | nil => rfl
      | cons q rest' =>
        have hq : q = (U[i], i) := hall q (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        subst hq
        simp only [List.nodup_cons, List.mem_cons, true_or, not_true_eq_false, false_and] at hnd_z
  simp only [idxIn, hfilt, List.getD_cons_zero]
  exact ⟨hi, by simp [List.getD, hi]⟩

private lemma idxIn_inj {U : List ℕ} (hnd : U.Nodup) {u v : ℕ} (hu : u ∈ U) (hv : v ∈ U)
    (heq : idxIn U u = idxIn U v) : u = v := by
  have hu' := (idxIn_lt_and_get hnd hu).2
  have hv' := (idxIn_lt_and_get hnd hv).2
  rw [← hu', ← hv', heq]

private def valid3XC (C : List (List ℕ)) : Bool :=
  let U := universeOf C
  C.all isTripleBool &&
    ((List.range (U.length + 1)).any fun q => 3 * q == U.length) &&
    decide (U.length ≤ 3 * C.length)

private def threeXCTriples (C : List (List ℕ)) : List (ℕ × ℕ × ℕ) :=
  let U := universeOf C
  let m := C.length
  let dummyCount := 3 * m - U.length
  C.zipIdx.flatMap fun sr =>
    let S := sr.1
    let r := sr.2
    let sel :=
      [(3 * r, 3 * r, idxIn U (S.getD 0 0)),
       (3 * r + 1, 3 * r + 1, idxIn U (S.getD 1 0)),
       (3 * r + 2, 3 * r + 2, idxIn U (S.getD 2 0))]
    let skip := (List.range dummyCount).flatMap fun d =>
      [(3 * r, 3 * r + 1, U.length + d),
       (3 * r + 1, 3 * r + 2, U.length + d),
       (3 * r + 2, 3 * r, U.length + d)]
    sel ++ skip

/-- Polynomial-time reduction from `ThreeExactCover` (`3XC`) to `ThreeDimMatching` (`3DM`). -/
def threeXCToThreeDM (C : List (List ℕ)) : ThreeDimMatchingInstance :=
  if valid3XC C then ⟨3 * C.length, threeXCTriples C⟩ else ⟨1, []⟩

private lemma computableInPolyTime_universeOf :
    ComputableInPolyTime universeOf encNatSetList (encList encNat) := by
  have hmk : ComputableInPolyTime (fun C : List (List ℕ) => (⟨C.flatten, []⟩ : Graph))
      encNatSetList encGraph := by
    have hflat : ComputableInPolyTime (fun C : List (List ℕ) => (C.flatten, ([] : List (ℕ × ℕ))))
        encNatSetList (encPair (encList encNat) (encList (encPair encNat encNat))) :=
      ptPair (ComputableInPolyTime.flatten encNat) (ComputableInPolyTime.const [])
    have heq : ComputableInPolyTime
        (fun p : List ℕ × List (ℕ × ℕ) => (⟨p.1, p.2⟩ : Graph))
        (encPair (encList encNat) (encList (encPair encNat encNat))) encGraph :=
      ComputableInPolyTime.of_eq fun _ => rfl
    exact heq.comp hflat
  exact Graph.computableInPolyTime_distinctVertices.comp hmk

private lemma computableInPolyTime_isTripleBool :
    ComputableInPolyTime isTripleBool (encList encNat) encBool := by
  unfold isTripleBool
  have hlen : ComputableInPolyTime (fun S : List ℕ => S.length == 3) (encList encNat) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.length_list encNat)
      (ComputableInPolyTime.const 3)
  have hg (k : ℕ) : ComputableInPolyTime (fun S : List ℕ => S.getD k 0) (encList encNat) encNat :=
    ComputableInPolyTime.listGetDWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const k) 0
  exact ptAnd (ptAnd (ptAnd hlen (ComputableInPolyTime.bne (hg 0) (hg 1)))
    (ComputableInPolyTime.bne (hg 0) (hg 2))) (ComputableInPolyTime.bne (hg 1) (hg 2))

private lemma computableInPolyTime_idxIn :
    ComputableInPolyTime (fun p : List ℕ × ℕ => idxIn p.1 p.2)
      (encPair (encList encNat) encNat) encUnary := by
  unfold idxIn
  have hzip : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp (ComputableInPolyTime.fst _ _)
  have hfilt : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter fun q => q.1 == p.2)
      (encPair (encList encNat) encNat) (encList (encPair encNat encUnary)) :=
    ComputableInPolyTime.filterWithInput hzip
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.fst encNat encUnary).comp (ComputableInPolyTime.snd _ _))
        ((ComputableInPolyTime.snd (encList encNat) encNat).comp (ComputableInPolyTime.fst _ _)))
  have hget : ComputableInPolyTime
      (fun p : List ℕ × ℕ => (p.1.zipIdx.filter fun q => q.1 == p.2).getD 0 (0, 0))
      (encPair (encList encNat) encNat) (encPair encNat encUnary) :=
    ComputableInPolyTime.listGetDWithInput hfilt (ComputableInPolyTime.const 0) (0, 0)
  exact (ComputableInPolyTime.snd encNat encUnary).comp hget

private lemma computableInPolyTime_valid3XC :
    ComputableInPolyTime valid3XC encNatSetList encBool := by
  unfold valid3XC encNatSetList
  have h1 : ComputableInPolyTime (fun C : List (List ℕ) => C.all isTripleBool)
      (encList (encList encNat)) encBool :=
    ComputableInPolyTime.allWithInput ComputableInPolyTime.id'
      (computableInPolyTime_isTripleBool.comp (ComputableInPolyTime.snd _ _))
  have hUlen : ComputableInPolyTime (fun C : List (List ℕ) => (universeOf C).length)
      (encList (encList encNat)) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_universeOf
  have h2 : ComputableInPolyTime
      (fun C : List (List ℕ) =>
        (List.range ((universeOf C).length + 1)).any fun q => 3 * q == (universeOf C).length)
      (encList (encList encNat)) encBool := by
    have hrng : ComputableInPolyTime
        (fun C : List (List ℕ) => List.range ((universeOf C).length + 1))
        (encList (encList encNat)) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' hUlen (ComputableInPolyTime.const 1))
    refine ComputableInPolyTime.anyWithInput hrng ?_
    exact ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.snd _ _))
      (hUlen.comp (ComputableInPolyTime.fst _ _))
  have h3 : ComputableInPolyTime
      (fun C : List (List ℕ) => decide ((universeOf C).length ≤ 3 * C.length))
      (encList (encList encNat)) encBool := by
    have hright : ComputableInPolyTime (fun C : List (List ℕ) => 3 * C.length)
        (encList (encList encNat)) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
        (ComputableInPolyTime.length_list (encList encNat))
    have hbeq := ComputableInPolyTime.unary_beq
      (ComputableInPolyTime.unary_sub' hUlen hright) (ComputableInPolyTime.const 0)
    have hfun : (fun C : List (List ℕ) => decide ((universeOf C).length ≤ 3 * C.length)) =
        (fun C => ((universeOf C).length - 3 * C.length) == 0) := by
      funext C; by_cases h : (universeOf C).length ≤ 3 * C.length
      · simp [h]
      · simp [h]; omega
    rwa [hfun]
  exact ptAnd (ptAnd h1 h2) h3

private lemma computableInPolyTime_threeXCTriples :
    ComputableInPolyTime threeXCTriples encNatSetList
      (encList (encPair encUnary (encPair encUnary encUnary))) := by
  unfold threeXCTriples encNatSetList
  have hzip : ComputableInPolyTime (fun C : List (List ℕ) => C.zipIdx)
      (encList (encList encNat)) (encList (encPair (encList encNat) encUnary)) :=
    ComputableInPolyTime.zipIdx (encList encNat)
  refine ComputableInPolyTime.flatMapWithInput hzip ?_
  let encP := encPair (encList (encList encNat)) (encPair (encList encNat) encUnary)
  let encT := encPair encUnary (encPair encUnary encUnary)
  have hC : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => p.1)
      encP (encList (encList encNat)) := ComputableInPolyTime.fst _ _
  have hS : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => p.2.1)
      encP (encList encNat) := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hr : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => p.2.2)
      encP encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hU : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => universeOf p.1)
      encP (encList encNat) := computableInPolyTime_universeOf.comp hC
  have hUlen : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × ℕ) => (universeOf p.1).length)
      encP encUnary := (ComputableInPolyTime.length_list encNat).comp hU
  have h3r : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => 3 * p.2.2)
      encP encUnary := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hr
  have h3r1 : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => 3 * p.2.2 + 1)
      encP encUnary := ComputableInPolyTime.unary_add' h3r (ComputableInPolyTime.const 1)
  have h3r2 : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => 3 * p.2.2 + 2)
      encP encUnary := ComputableInPolyTime.unary_add' h3r (ComputableInPolyTime.const 2)
  have hidx (k : ℕ) : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × ℕ) => idxIn (universeOf p.1) (p.2.1.getD k 0))
      encP encUnary := by
    have hget : ComputableInPolyTime (fun p : List (List ℕ) × (List ℕ × ℕ) => p.2.1.getD k 0)
        encP encNat :=
      ComputableInPolyTime.listGetDWithInput hS (ComputableInPolyTime.const k) 0
    exact computableInPolyTime_idxIn.comp (ptPair hU hget)
  have hsel : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × ℕ) =>
        [(3 * p.2.2, 3 * p.2.2, idxIn (universeOf p.1) (p.2.1.getD 0 0)),
         (3 * p.2.2 + 1, 3 * p.2.2 + 1, idxIn (universeOf p.1) (p.2.1.getD 1 0)),
         (3 * p.2.2 + 2, 3 * p.2.2 + 2, idxIn (universeOf p.1) (p.2.1.getD 2 0))])
      encP (encList encT) :=
    ptCons (ptPair h3r (ptPair h3r (hidx 0)))
      (ptCons (ptPair h3r1 (ptPair h3r1 (hidx 1)))
        (ptCons (ptPair h3r2 (ptPair h3r2 (hidx 2))) (ComputableInPolyTime.const [])))
  have hskip : ComputableInPolyTime
      (fun p : List (List ℕ) × (List ℕ × ℕ) =>
        (List.range (3 * p.1.length - (universeOf p.1).length)).flatMap fun d =>
          [(3 * p.2.2, 3 * p.2.2 + 1, (universeOf p.1).length + d),
           (3 * p.2.2 + 1, 3 * p.2.2 + 2, (universeOf p.1).length + d),
           (3 * p.2.2 + 2, 3 * p.2.2, (universeOf p.1).length + d)])
      encP (encList encT) := by
    have hcnt : ComputableInPolyTime
        (fun p : List (List ℕ) × (List ℕ × ℕ) => 3 * p.1.length - (universeOf p.1).length)
        encP encUnary :=
      ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
          ((ComputableInPolyTime.length_list (encList encNat)).comp hC))
        hUlen
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hcnt) ?_
    let encQ := encPair encP encUnary
    have h3r' : ComputableInPolyTime (fun q : (List (List ℕ) × (List ℕ × ℕ)) × ℕ => 3 * q.1.2.2)
        encQ encUnary := h3r.comp (ComputableInPolyTime.fst _ _)
    have h3r1' : ComputableInPolyTime
        (fun q : (List (List ℕ) × (List ℕ × ℕ)) × ℕ => 3 * q.1.2.2 + 1)
        encQ encUnary := h3r1.comp (ComputableInPolyTime.fst _ _)
    have h3r2' : ComputableInPolyTime
        (fun q : (List (List ℕ) × (List ℕ × ℕ)) × ℕ => 3 * q.1.2.2 + 2)
        encQ encUnary := h3r2.comp (ComputableInPolyTime.fst _ _)
    have hd : ComputableInPolyTime
        (fun q : (List (List ℕ) × (List ℕ × ℕ)) × ℕ => (universeOf q.1.1).length + q.2)
        encQ encUnary :=
      ComputableInPolyTime.unary_add' (hUlen.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _)
    exact ptCons (ptPair h3r' (ptPair h3r1' hd))
      (ptCons (ptPair h3r1' (ptPair h3r2' hd))
        (ptCons (ptPair h3r2' (ptPair h3r' hd)) (ComputableInPolyTime.const [])))
  exact ptAppend hsel hskip

private lemma computableInPolyTime_threeXCToThreeDM :
    ComputableInPolyTime threeXCToThreeDM encNatSetList encThreeDimMatching := by
  have hmk : ComputableInPolyTime
      (fun p : ℕ × List (ℕ × ℕ × ℕ) => (⟨p.1, p.2⟩ : ThreeDimMatchingInstance))
      (encPair encUnary (encList (encPair encUnary (encPair encUnary encUnary))))
      encThreeDimMatching :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hlen3 : ComputableInPolyTime (fun C : List (List ℕ) => 3 * C.length)
      encNatSetList encUnary := by
    unfold encNatSetList
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3)
      (ComputableInPolyTime.length_list (encList encNat))
  have hpair := ptPair hlen3 computableInPolyTime_threeXCTriples
  exact ComputableInPolyTime.ite' computableInPolyTime_valid3XC
    (hmk.comp hpair) (ComputableInPolyTime.const (⟨1, []⟩ : ThreeDimMatchingInstance))

private lemma mem_threeXCTriples_iff {C : List (List ℕ)} {a b c : ℕ} :
    (a, b, c) ∈ threeXCTriples C ↔
      ∃ (r : ℕ) (hr : r < C.length),
        ((a = 3 * r ∧ b = 3 * r ∧ c = idxIn (universeOf C) ((C[r]'hr).getD 0 0)) ∨
         (a = 3 * r + 1 ∧ b = 3 * r + 1 ∧ c = idxIn (universeOf C) ((C[r]'hr).getD 1 0)) ∨
         (a = 3 * r + 2 ∧ b = 3 * r + 2 ∧ c = idxIn (universeOf C) ((C[r]'hr).getD 2 0)) ∨
         ∃ d < 3 * C.length - (universeOf C).length,
           c = (universeOf C).length + d ∧
           ((a = 3 * r ∧ b = 3 * r + 1) ∨
            (a = 3 * r + 1 ∧ b = 3 * r + 2) ∨
            (a = 3 * r + 2 ∧ b = 3 * r))) := by
  simp only [threeXCTriples, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨S, r⟩, hS, hmem⟩
    have hr : r < C.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hS; simp at hS
    rw [List.getElem?_eq_getElem hr, Option.some.injEq] at hS
    subst hS
    refine ⟨r, hr, ?_⟩
    rcases hmem with (h | h | h) | ⟨d, hd, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨d, hd, h.2.2, Or.inl ⟨h.1, h.2.1⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨d, hd, h.2.2, Or.inr (Or.inl ⟨h.1, h.2.1⟩)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨d, hd, h.2.2, Or.inr (Or.inr ⟨h.1, h.2.1⟩)⟩))
  · rintro ⟨r, hr, h⟩
    refine ⟨(C[r]'hr, r), by simp [hr], ?_⟩
    rcases h with h | h | h | ⟨d, hd, hc, h | h | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr ⟨d, hd, Or.inl ⟨h.1, h.2, hc⟩⟩
    · exact Or.inr ⟨d, hd, Or.inr (Or.inl ⟨h.1, h.2, hc⟩)⟩
    · exact Or.inr ⟨d, hd, Or.inr (Or.inr ⟨h.1, h.2, hc⟩)⟩

private lemma threeXCToThreeDM_mem_iff (C : List (List ℕ)) :
    threeXCToThreeDM C ∈ ThreeDimMatching ↔ C ∈ ThreeExactCover := by
  classical
  constructor
  · intro h3dm
    by_cases hval : valid3XC C = true
    · simp only [threeXCToThreeDM, hval, ↓reduceIte] at h3dm
      obtain ⟨πB, πC, hπ⟩ := h3dm
      dsimp only at πB πC hπ
      simp only [valid3XC, Bool.and_eq_true, List.all_eq_true, isTripleBool_iff,
        List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq] at hval
      obtain ⟨⟨hTriples, ⟨q, -, hUlen3⟩⟩, hUle⟩ := hval
      refine ⟨hTriples, ?_⟩
      have hstep : ∀ (r : Fin C.length) (t : Fin 3),
          ((πB ⟨3 * r.val + t.val, by omega⟩).val = 3 * r.val + t.val ∧
            (πC ⟨3 * r.val + t.val, by omega⟩).val =
              idxIn (universeOf C) ((C[r.val]).getD t.val 0)) ∨
          ((πB ⟨3 * r.val + t.val, by omega⟩).val = 3 * r.val + (t.val + 1) % 3 ∧
            (universeOf C).length ≤ (πC ⟨3 * r.val + t.val, by omega⟩).val) := by
        intro r t
        have ht := mem_threeXCTriples_iff.mp (hπ ⟨3 * r.val + t.val, by omega⟩)
        obtain ⟨r', hr', hcases⟩ := ht
        fin_cases t
        · rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, -, -⟩ | ⟨ha, -, -⟩ |
            ⟨d, -, hc, ⟨ha, hb⟩ | ⟨ha, -⟩ | ⟨ha, -⟩⟩ <;> dsimp at ha ⊢
          · have : r' = r.val := by omega
            subst this; exact Or.inl ⟨hb, hc⟩
          · omega
          · omega
          · have : r' = r.val := by omega
            dsimp at hc; subst this; exact Or.inr ⟨hb, by omega⟩
          · omega
          · omega
        · rcases hcases with ⟨ha, -, -⟩ | ⟨ha, hb, hc⟩ | ⟨ha, -, -⟩ |
            ⟨d, -, hc, ⟨ha, -⟩ | ⟨ha, hb⟩ | ⟨ha, -⟩⟩ <;> dsimp at ha ⊢
          · omega
          · have : r' = r.val := by omega
            subst this; exact Or.inl ⟨hb, hc⟩
          · omega
          · omega
          · have : r' = r.val := by omega
            dsimp at hc; subst this; exact Or.inr ⟨hb, by omega⟩
          · omega
        · rcases hcases with ⟨ha, -, -⟩ | ⟨ha, -, -⟩ | ⟨ha, hb, hc⟩ |
            ⟨d, -, hc, ⟨ha, -⟩ | ⟨ha, -⟩ | ⟨ha, hb⟩⟩ <;> dsimp at ha ⊢
          · omega
          · omega
          · have : r' = r.val := by omega
            subst this; exact Or.inl ⟨hb, hc⟩
          · omega
          · omega
          · have : r' = r.val := by omega
            dsimp at hc; subst this; exact Or.inr ⟨hb, by omega⟩
      have hblock : ∀ r : Fin C.length,
          ((∀ t : Fin 3,
              (πB ⟨3 * r.val + t.val, by omega⟩).val = 3 * r.val + t.val ∧
              (πC ⟨3 * r.val + t.val, by omega⟩).val =
                idxIn (universeOf C) ((C[r.val]).getD t.val 0)) ∨
           (∀ t : Fin 3,
              (πB ⟨3 * r.val + t.val, by omega⟩).val = 3 * r.val + (t.val + 1) % 3 ∧
              (universeOf C).length ≤ (πC ⟨3 * r.val + t.val, by omega⟩).val)) := by
        intro r
        have h0 := hstep r 0
        have h1 := hstep r 1
        have h2 := hstep r 2
        rcases h0 with ⟨hb0, hc0⟩ | ⟨hb0, hc0⟩
        · left
          have h2_sel : (πB ⟨3 * r.val + 2, by omega⟩).val = 3 * r.val + 2 ∧
              (πC ⟨3 * r.val + 2, by omega⟩).val =
                idxIn (universeOf C) ((C[r.val]).getD 2 0) := by
            rcases h2 with h2 | ⟨hb2, -⟩
            · exact h2
            · exfalso
              have heq : πB ⟨3 * r.val + 2, by omega⟩ = πB ⟨3 * r.val + 0, by omega⟩ :=
                Fin.ext (by dsimp at hb0 hb2 ⊢; omega)
              have hinj := congrArg Fin.val (πB.injective heq)
              dsimp at hinj; omega
          have h1_sel : (πB ⟨3 * r.val + 1, by omega⟩).val = 3 * r.val + 1 ∧
              (πC ⟨3 * r.val + 1, by omega⟩).val =
                idxIn (universeOf C) ((C[r.val]).getD 1 0) := by
            rcases h1 with h1 | ⟨hb1, -⟩
            · exact h1
            · exfalso
              have heq : πB ⟨3 * r.val + 1, by omega⟩ = πB ⟨3 * r.val + 2, by omega⟩ :=
                Fin.ext (by dsimp at hb1 h2_sel ⊢; omega)
              have hinj := congrArg Fin.val (πB.injective heq)
              dsimp at hinj; omega
          intro t; fin_cases t
          · exact ⟨hb0, hc0⟩
          · exact h1_sel
          · exact h2_sel
        · right
          have h1_skip : (πB ⟨3 * r.val + 1, by omega⟩).val = 3 * r.val + 2 ∧
              (universeOf C).length ≤ (πC ⟨3 * r.val + 1, by omega⟩).val := by
            rcases h1 with ⟨hb1, -⟩ | h1
            · exfalso
              have heq : πB ⟨3 * r.val + 1, by omega⟩ = πB ⟨3 * r.val + 0, by omega⟩ :=
                Fin.ext (by dsimp at hb0 hb1 ⊢; omega)
              have hinj := congrArg Fin.val (πB.injective heq)
              dsimp at hinj; omega
            · exact h1
          have h2_skip : (πB ⟨3 * r.val + 2, by omega⟩).val = 3 * r.val + 0 ∧
              (universeOf C).length ≤ (πC ⟨3 * r.val + 2, by omega⟩).val := by
            rcases h2 with ⟨hb2, -⟩ | h2
            · exfalso
              have heq : πB ⟨3 * r.val + 2, by omega⟩ = πB ⟨3 * r.val + 1, by omega⟩ :=
                Fin.ext (by dsimp at hb2 h1_skip ⊢; omega)
              have hinj := congrArg Fin.val (πB.injective heq)
              dsimp at hinj; omega
            · exact h2
          intro t; fin_cases t
          · exact ⟨hb0, hc0⟩
          · exact h1_skip
          · exact h2_skip
      let selIdx : Finset (Fin C.length) :=
        Finset.univ.filter fun r : Fin C.length =>
          (πB ⟨3 * r.val, by omega⟩).val = 3 * r.val
      let D : Finset (List ℕ) := selIdx.image fun r => C[r.val]
      refine ⟨D, ?_, ?_⟩
      · intro S hS
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hS
        exact List.getElem_mem r.isLt
      · intro u hu
        have huU : u ∈ universeOf C := mem_universeOf.mpr hu
        have hidx_lt : idxIn (universeOf C) u < (universeOf C).length :=
          (idxIn_lt_and_get (nodup_universeOf C) huU).1
        let cIdx : Fin (3 * C.length) := ⟨idxIn (universeOf C) u, by omega⟩
        let a : Fin (3 * C.length) := πC.symm cIdx
        let r0 : Fin C.length := ⟨a.val / 3, by omega⟩
        let t0 : Fin 3 := ⟨a.val % 3, by omega⟩
        have ha_eq : a = ⟨3 * r0.val + t0.val, by omega⟩ := Fin.ext (by dsimp [r0, t0]; omega)
        have hπCa : (πC ⟨3 * r0.val + t0.val, by omega⟩).val = idxIn (universeOf C) u := by
          rw [← ha_eq]; simp [a, cIdx]
        have hr0_sel : ∀ t : Fin 3,
            (πB ⟨3 * r0.val + t.val, by omega⟩).val = 3 * r0.val + t.val ∧
            (πC ⟨3 * r0.val + t.val, by omega⟩).val =
              idxIn (universeOf C) ((C[r0.val]).getD t.val 0) := by
          rcases hblock r0 with h | h
          · exact h
          · exfalso; have := (h t0).2; omega
        have hmem_r0 : r0 ∈ selIdx := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simpa using (hr0_sel 0).1
        have hu_in_r0 : u ∈ C[r0.val] := by
          have hlen := (hTriples C[r0.val] (List.getElem_mem r0.isLt)).1
          have hget_mem : (C[r0.val]).getD t0.val 0 ∈ universeOf C := by
            rw [mem_universeOf, List.mem_flatten]
            refine ⟨C[r0.val], List.getElem_mem r0.isLt, ?_⟩
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_mem (by omega)
          have heq_idx : idxIn (universeOf C) ((C[r0.val]).getD t0.val 0) =
              idxIn (universeOf C) u := by
            rw [← (hr0_sel t0).2, hπCa]
          have hu_eq := idxIn_inj (nodup_universeOf C) hget_mem huU heq_idx
          have hm : (C[r0.val]).getD t0.val 0 ∈ C[r0.val] := by
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_mem (by omega)
          exact Eq.subst (motive := fun x => x ∈ C[r0.val]) hu_eq hm
        have hfilt_eq : D.filter (u ∈ ·) = {C[r0.val]} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hSD, huS⟩
            obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hSD
            have hr1_b : (πB ⟨3 * r1.val, by omega⟩).val = 3 * r1.val :=
              (Finset.mem_filter.mp hr1).2
            have hr1_sel : ∀ t : Fin 3,
                (πB ⟨3 * r1.val + t.val, by omega⟩).val = 3 * r1.val + t.val ∧
                (πC ⟨3 * r1.val + t.val, by omega⟩).val =
                  idxIn (universeOf C) ((C[r1.val]).getD t.val 0) := by
              rcases hblock r1 with h | h
              · exact h
              · exfalso; have h0 := (h 0).1; dsimp at h0; omega
            have hlen1 := (hTriples C[r1.val] (List.getElem_mem r1.isLt)).1
            obtain ⟨t1, ht1, ht1_eq⟩ := List.getElem_of_mem huS
            have hget1 : (C[r1.val]).getD t1 0 = u := by
              rw [List.getD_eq_getElem _ _ ht1]; exact ht1_eq
            have hπC1 : (πC ⟨3 * r1.val + t1, by omega⟩).val = idxIn (universeOf C) u := by
              have h := (hr1_sel ⟨t1, by omega⟩).2
              dsimp at h; rw [hget1] at h; exact h
            have hfin_eq : (⟨3 * r1.val + t1, by omega⟩ : Fin (3 * C.length)) =
                ⟨3 * r0.val + t0.val, by omega⟩ :=
              πC.injective (Fin.ext (hπC1.trans hπCa.symm))
            have hval_eq := congrArg Fin.val hfin_eq
            dsimp at hval_eq
            have hr_eq : r1.val = r0.val := by omega
            simp [hr_eq]
          · rintro rfl
            exact ⟨Finset.mem_image.mpr ⟨r0, hmem_r0, rfl⟩, hu_in_r0⟩
        rw [hfilt_eq, Finset.card_singleton]
    · simp only [Bool.not_eq_true] at hval
      simp only [threeXCToThreeDM, hval, Bool.false_eq_true, ↓reduceIte] at h3dm
      exact absurd h3dm threeDimMatching_noInstance
  · rintro ⟨hTriples, D, hDC, hDcov⟩
    have hUcard : (universeOf C).length = 3 * D.card := by
      have hUeq : (universeOf C).toFinset = D.biUnion List.toFinset := by
        ext u
        simp only [List.mem_toFinset, mem_universeOf, Finset.mem_biUnion]
        constructor
        · intro hu
          have hpos : 0 < (D.filter (u ∈ ·)).card := by rw [hDcov u hu]; omega
          obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
          exact ⟨S, (Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2⟩
        · rintro ⟨S, hSD, huS⟩
          exact List.mem_flatten.mpr ⟨S, hDC S hSD, huS⟩
      have hdisj : (D : Set (List ℕ)).PairwiseDisjoint List.toFinset := by
        intro S₁ hS₁ S₂ hS₂ hne
        change Disjoint S₁.toFinset S₂.toFinset
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        rw [List.mem_toFinset] at hu₁ hu₂
        have huF : u ∈ C.flatten := List.mem_flatten.mpr ⟨S₁, hDC S₁ hS₁, hu₁⟩
        have h1 : S₁ ∈ D.filter (u ∈ ·) := Finset.mem_filter.mpr ⟨hS₁, hu₁⟩
        have h2 : S₂ ∈ D.filter (u ∈ ·) := Finset.mem_filter.mpr ⟨hS₂, hu₂⟩
        have hcard1 := hDcov u huF
        exact hne (Finset.card_le_one.mp hcard1.le S₁ h1 S₂ h2)
      have hcard_eq : (universeOf C).toFinset.card = ∑ S ∈ D, S.toFinset.card := by
        rw [hUeq, Finset.card_biUnion hdisj]
      rw [List.toFinset_card_of_nodup (nodup_universeOf C)] at hcard_eq
      rw [hcard_eq]
      have h3 : ∀ S ∈ D, S.toFinset.card = 3 := by
        intro S hS
        have ⟨hlen, hnd⟩ := hTriples S (hDC S hS)
        rw [List.toFinset_card_of_nodup hnd, hlen]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    have hDle : D.card ≤ C.length := by
      have hsub : D ⊆ C.toFinset := fun S hS => List.mem_toFinset.mpr (hDC S hS)
      exact (Finset.card_le_card hsub).trans (List.toFinset_card_le C)
    have hval : valid3XC C = true := by
      simp only [valid3XC, Bool.and_eq_true, List.all_eq_true, isTripleBool_iff,
        List.any_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨hTriples, ⟨D.card, by omega, by omega⟩⟩, by omega⟩
    simp only [threeXCToThreeDM, hval, ↓reduceIte]
    have hex_idx : ∀ S : D, ∃ r : Fin C.length, C[r.val] = S.val := by
      intro ⟨S, hS⟩
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (hDC S hS)
      exact ⟨⟨i, hi⟩, heq⟩
    choose pick hpick using hex_idx
    have hpick_inj : Function.Injective pick := by
      intro S₁ S₂ h
      apply Subtype.ext
      rw [← hpick S₁, ← hpick S₂, h]
    let selSet : Finset (Fin C.length) := Finset.univ.image pick
    let skipSet : Finset (Fin C.length) := Finset.univ \ selSet
    have hsel_card : selSet.card = D.card := by
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe]
    have hskip_card : skipSet.card = C.length - D.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hsel_card]
    have hskip_equiv_card : Fintype.card {r : Fin C.length // r ∈ skipSet} = C.length - D.card := by
      rw [Fintype.card_coe, hskip_card]
    let skipEnum : {r : Fin C.length // r ∈ skipSet} ≃ Fin (C.length - D.card) :=
      Fintype.equivFinOfCardEq hskip_equiv_card
    let fB : Fin (3 * C.length) → Fin (3 * C.length) := fun a =>
      let r : Fin C.length := ⟨a.val / 3, by omega⟩
      let t := a.val % 3
      if r ∈ selSet then a
      else ⟨3 * r.val + (t + 1) % 3, by omega⟩
    have hfB_inj : Function.Injective fB := by
      intro a₁ a₂ h
      have hv := congrArg Fin.val h
      dsimp only [fB] at hv
      have hr : a₁.val / 3 = a₂.val / 3 := by
        split_ifs at hv <;> (try dsimp only at hv) <;> omega
      have hmem : (⟨a₁.val / 3, by omega⟩ : Fin C.length) ∈ selSet ↔
          (⟨a₂.val / 3, by omega⟩ : Fin C.length) ∈ selSet := by
        simp [hr]
      by_cases hs : (⟨a₁.val / 3, by omega⟩ : Fin C.length) ∈ selSet
      · have hs2 := hmem.mp hs
        rw [ite_eq_left hs, ite_eq_left hs2] at hv
        exact Fin.ext hv
      · have hs2 : (⟨a₂.val / 3, by omega⟩ : Fin C.length) ∉ selSet := fun h2 => hs (hmem.mpr h2)
        rw [ite_eq_right hs, ite_eq_right hs2] at hv
        dsimp only at hv
        exact Fin.ext (by omega)
    let fC : Fin (3 * C.length) → Fin (3 * C.length) := fun a =>
      let r : Fin C.length := ⟨a.val / 3, by omega⟩
      let t := a.val % 3
      if hr : r ∈ selSet then
        ⟨idxIn (universeOf C) ((C[r.val]).getD t 0), by
          have hlen := (hTriples C[r.val] (List.getElem_mem r.isLt)).1
          have hmem : (C[r.val]).getD t 0 ∈ universeOf C := by
            rw [mem_universeOf, List.mem_flatten]
            refine ⟨C[r.val], List.getElem_mem r.isLt, ?_⟩
            rw [List.getD_eq_getElem _ _ (by omega)]
            exact List.getElem_mem (by omega)
          have := (idxIn_lt_and_get (nodup_universeOf C) hmem).1
          omega⟩
      else
        let r' : {r : Fin C.length // r ∈ skipSet} :=
          ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩
        ⟨(universeOf C).length + 3 * (skipEnum r').val + t, by
          have := (skipEnum r').isLt
          omega⟩
    have hfC_inj : Function.Injective fC := by
      intro a₁ a₂ h
      have hv := congrArg Fin.val h
      dsimp only [fC] at hv
      let r₁ : Fin C.length := ⟨a₁.val / 3, by omega⟩
      let r₂ : Fin C.length := ⟨a₂.val / 3, by omega⟩
      by_cases h1 : r₁ ∈ selSet <;> by_cases h2 : r₂ ∈ selSet
      · rw [dite_eq_left h1, dite_eq_left h2] at hv
        dsimp only at hv
        have hlen1 := (hTriples C[r₁.val] (List.getElem_mem r₁.isLt)).1
        have hnd1 := (hTriples C[r₁.val] (List.getElem_mem r₁.isLt)).2
        have hlen2 := (hTriples C[r₂.val] (List.getElem_mem r₂.isLt)).1
        have hm1 : (C[r₁.val]).getD (a₁.val % 3) 0 ∈ universeOf C := by
          rw [mem_universeOf, List.mem_flatten]
          refine ⟨C[r₁.val], List.getElem_mem r₁.isLt, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hm2 : (C[r₂.val]).getD (a₂.val % 3) 0 ∈ universeOf C := by
          rw [mem_universeOf, List.mem_flatten]
          refine ⟨C[r₂.val], List.getElem_mem r₂.isLt, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have heq_u := idxIn_inj (nodup_universeOf C) hm1 hm2 hv
        obtain ⟨S₁, -, hS₁⟩ := Finset.mem_image.mp h1
        obtain ⟨S₂, -, hS₂⟩ := Finset.mem_image.mp h2
        have hu1 : (C[r₁.val]).getD (a₁.val % 3) 0 ∈ S₁.val := by
          rw [← hpick S₁, hS₁, List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem (by omega)
        have hu2 : (C[r₁.val]).getD (a₁.val % 3) 0 ∈ S₂.val := by
          rw [heq_u, ← hpick S₂, hS₂, List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem (by omega)
        have hcard1 := hDcov _ (mem_universeOf.mp hm1)
        have hS_eq : S₁.val = S₂.val := Finset.card_le_one.mp hcard1.le S₁.val
          (Finset.mem_filter.mpr ⟨S₁.property, hu1⟩) S₂.val
          (Finset.mem_filter.mpr ⟨S₂.property, hu2⟩)
        have hr_eq : r₁ = r₂ := by
          rw [← hS₁, ← hS₂, Subtype.ext hS_eq]
        have hr_val : a₁.val / 3 = a₂.val / 3 := congrArg Fin.val hr_eq
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at heq_u
        have ht_eq : a₁.val % 3 = a₂.val % 3 := by
          have h1' : C[r₁.val][a₁.val % 3]'(by omega) = C[r₁.val][a₂.val % 3]'(by omega) := by
            refine heq_u.trans ?_
            congr 1; simp [hr_eq]
          exact (List.Nodup.getElem_inj_iff hnd1).mp h1'
        exact Fin.ext (by omega)
      · rw [dite_eq_left h1, dite_eq_right h2] at hv
        dsimp only at hv
        have hlen1 := (hTriples C[r₁.val] (List.getElem_mem r₁.isLt)).1
        have hm1 : (C[r₁.val]).getD (a₁.val % 3) 0 ∈ universeOf C := by
          rw [mem_universeOf, List.mem_flatten]
          refine ⟨C[r₁.val], List.getElem_mem r₁.isLt, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hlt : idxIn (universeOf C) ((C[a₁.val / 3]).getD (a₁.val % 3) 0) <
            (universeOf C).length := (idxIn_lt_and_get (nodup_universeOf C) hm1).1
        omega
      · rw [dite_eq_right h1, dite_eq_left h2] at hv
        dsimp only at hv
        have hlen2 := (hTriples C[r₂.val] (List.getElem_mem r₂.isLt)).1
        have hm2 : (C[r₂.val]).getD (a₂.val % 3) 0 ∈ universeOf C := by
          rw [mem_universeOf, List.mem_flatten]
          refine ⟨C[r₂.val], List.getElem_mem r₂.isLt, ?_⟩
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hlt : idxIn (universeOf C) ((C[a₂.val / 3]).getD (a₂.val % 3) 0) <
            (universeOf C).length := (idxIn_lt_and_get (nodup_universeOf C) hm2).1
        omega
      · rw [dite_eq_right h1, dite_eq_right h2] at hv
        dsimp only at hv
        let r₁' : {r : Fin C.length // r ∈ skipSet} :=
          ⟨r₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩
        let r₂' : {r : Fin C.length // r ∈ skipSet} :=
          ⟨r₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩
        have hv' : (universeOf C).length + 3 * (skipEnum r₁').val + a₁.val % 3 =
            (universeOf C).length + 3 * (skipEnum r₂').val + a₂.val % 3 := hv
        have henum : skipEnum r₁' = skipEnum r₂' := Fin.ext (by omega)
        have hr_eq : r₁ = r₂ := congrArg Subtype.val (skipEnum.injective henum)
        have hr_val : a₁.val / 3 = a₂.val / 3 := congrArg Fin.val hr_eq
        exact Fin.ext (by omega)
    let πB : Equiv.Perm (Fin (3 * C.length)) :=
      Equiv.ofBijective fB ((Fintype.bijective_iff_injective_and_card fB).mpr ⟨hfB_inj, rfl⟩)
    let πC : Equiv.Perm (Fin (3 * C.length)) :=
      Equiv.ofBijective fC ((Fintype.bijective_iff_injective_and_card fC).mpr ⟨hfC_inj, rfl⟩)
    refine ⟨πB, πC, fun a => ?_⟩
    change (a.val, (πB a).val, (πC a).val) ∈ threeXCTriples C
    rw [mem_threeXCTriples_iff]
    let r : Fin C.length := ⟨a.val / 3, by have := a.isLt; dsimp only at this; omega⟩
    have hrval : r.val = a.val / 3 := rfl
    refine ⟨r.val, r.isLt, ?_⟩
    dsimp only [πB, πC, Equiv.ofBijective_apply, fB, fC]
    by_cases hr : r ∈ selSet
    · rw [ite_eq_left hr, dite_eq_left hr]
      dsimp only
      have ht : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
      rcases ht with ht | ht | ht
      · exact Or.inl ⟨by omega, by omega, by rw [ht]⟩
      · exact Or.inr (Or.inl ⟨by omega, by omega, by rw [ht]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by rw [ht]⟩))
    · rw [ite_eq_right hr, dite_eq_right hr]
      dsimp only
      let r' : {r : Fin C.length // r ∈ skipSet} :=
        ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩
      refine Or.inr (Or.inr (Or.inr ⟨3 * (skipEnum r').val + a.val % 3, ?_,
        by dsimp [r', r]; omega, ?_⟩))
      · have := (skipEnum r').isLt; omega
      · have ht : a.val % 3 = 0 ∨ a.val % 3 = 1 ∨ a.val % 3 = 2 := by omega
        rcases ht with ht | ht | ht
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- `ThreeExactCover` reduces in polynomial time to unary `ThreeDimMatching`. -/
theorem polyTimeReducible_threeExactCover_threeDimMatching :
    PolyTimeReducible encNatSetList encThreeDimMatching ThreeExactCover ThreeDimMatching :=
  ⟨threeXCToThreeDM, computableInPolyTime_threeXCToThreeDM,
    fun C => (threeXCToThreeDM_mem_iff C).symm⟩

/-- `ThreeDimMatching` (with unary encoding) is NP-hard. -/
theorem threeDimMatching_npHard : NPHard encThreeDimMatching ThreeDimMatching :=
  ThreeExactCover_npHard.trans polyTimeReducible_threeExactCover_threeDimMatching

end Papers.arxiv_2506_21175
