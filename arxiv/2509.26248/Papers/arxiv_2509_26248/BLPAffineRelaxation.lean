module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katzper Michno, "On Boolean PCSPs with
   Polynomial Threshold Polymorphisms", arXiv:2509.26248, https://arxiv.org/abs/2509.26248.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26248.Defs
public import Papers.arxiv_2509_26248.EllipsoidPolyTime
public import Papers.arxiv_2509_26248.IntLinearSolve
public import CslibFrontier.Computability.PolyTime.CSP.ToCNF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Executable BLP + Affine IP Relaxation and Polynomial-Time Certificate

This module constructs the executable Basic Linear Programming (BLP) and Affine Integer Programming
(Affine IP) relaxation used to prove **Theorem 1.16** (`BLPAffine.lean`), certifies its
polynomial-time computability on multi-tape Turing machines via `lpFeasibleDecider` and
`intLinearFeasible`, and proves the exact algebraic characterization of the homogeneous BLP
constraints together with fiber-cardinality rounding lemmas for symmetric polymorphisms.

## Main definitions

* `blpBaseHom`: homogeneous BLP linear inequality system for a CSP instance.
* `blpAffineSystem`: integer linear system of the Affine IP relaxation restricted to a support list.
* `blpAffineDecider`: executable polynomial-time BLP + Affine IP decision procedure.

## Main results

* `computableInPolyTime_blpAffineDecider`: `blpAffineDecider` runs in polynomial time.
* `blpBaseHom_sat_iff`: exact algebraic equivalence for rational solutions of `blpBaseHom`.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function Cslib Cslib.Logic.PL Cslib.Complexity Cslib.LinearAlgebra
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators IntTable

/-! ### Executable BLP + Affine IP row builders and polytime certificates -/

/-- First occurrence index of `v` in a variable list `l` (or `0` if absent). -/
def blpFirstIdx (l : List ℕ) (v : ℕ) : ℕ :=
  ((l.zipIdx.find? fun p ↦ p.1 == v).getD (0, 0)).2

/-- Specification of `blpFirstIdx` on elements appearing in `l`. -/
theorem blpFirstIdx_spec {l : List ℕ} {v : ℕ} (hv : v ∈ l) :
    blpFirstIdx l v < l.length ∧ l.getD (blpFirstIdx l v) 0 = v := by
  unfold blpFirstIdx
  cases hfind : l.zipIdx.find? (fun p ↦ p.1 == v) with
  | none =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hmem : (l[i], i) ∈ l.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi], by simp⟩
    have hno := List.find?_eq_none.1 hfind (l[i], i) hmem
    simp at hno
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hpred := List.find?_some hfind
    simp only [beq_iff_eq] at hpred
    rw [List.mem_iff_getElem] at hmem
    rcases hmem with ⟨i, hi, hp⟩
    simp only [List.length_zipIdx] at hi
    simp only [List.getElem_zipIdx, Nat.zero_add] at hp
    have hp1 : p.1 = l[i] := by rw [← hp]
    have hp2 : p.2 = i := by rw [← hp]
    simp only [Option.getD_some, hp2]
    refine ⟨hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hp1.symm.trans hpred

private theorem polyTime_blpFirstIdx {γ : Type} {encIn : γ ↪ List Bool}
    {l : γ → List ℕ} {v : γ → ℕ}
    (hl : ComputableInPolyTime l encIn (encList encNat))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x ↦ blpFirstIdx (l x) (v x)) encIn encUnary := by
  unfold blpFirstIdx
  have hzip : ComputableInPolyTime (fun x ↦ (l x).zipIdx)
      encIn (encList (encPair encNat encUnary)) :=
    (ComputableInPolyTime.zipIdx encNat).comp hl
  have htest : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 == q.1)
      (encPair encNat (encPair encNat encUnary)) encBool :=
    ComputableInPolyTime.beq
      ((fst encNat encUnary).comp (snd encNat (encPair encNat encUnary)))
      (fst encNat (encPair encNat encUnary))
  have hfind : ComputableInPolyTime
      (fun x ↦ (l x).zipIdx.find? (fun p ↦ p.1 == v x))
      encIn (encOption (encPair encNat encUnary)) :=
    ComputableInPolyTime.findWith htest hv hzip
  have hget : ComputableInPolyTime
      (fun x ↦ ((l x).zipIdx.find? (fun p ↦ p.1 == v x)).getD (0, 0))
      encIn (encPair encNat encUnary) :=
    ComputableInPolyTime.optionGetDWithInput hfind (const (0, 0))
  exact (snd encNat encUnary).comp hget

private lemma getD_map_range_blp {α : Type*} (f : ℕ → α) (d : α) {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simp [hk])]; simp

/-- Two-sided inequality pair encoding `coeffs · w = 0`. -/
def eqZeroPair (coeffs : List ℤ) : List LinearInequality :=
  [⟨coeffs, 0⟩, ⟨coeffs.map Neg.neg, 0⟩]

/-- Unit lower-bound inequality `-w[idx] ≤ b`, i.e., `w[idx] ≥ -b`. -/
def unitNegIneq (L idx : ℕ) (b : ℤ) : LinearInequality :=
  ⟨(List.range L).map fun j ↦ if j = idx then (-1 : ℤ) else 0, b⟩

/-- Unit upper-bound inequality `w[idx] ≤ b`. -/
def unitPosIneq (L idx : ℕ) (b : ℤ) : LinearInequality :=
  ⟨(List.range L).map fun j ↦ if j = idx then (1 : ℤ) else 0, b⟩

/-- Coefficient of column `col` in the homogeneous variable simplex equation for slot `u`. -/
def varSimplexCoeff (dA numVars u col : ℕ) : ℤ :=
  if u * dA ≤ col ∧ col < (u + 1) * dA then 1 else if col = numVars then -1 else 0

/-- Coefficient of column `col` in the Affine IP variable simplex equation for slot `u`. -/
def varSimplexAffCoeff (dA u col : ℕ) : ℤ :=
  if u * dA ≤ col ∧ col < (u + 1) * dA then 1 else 0

/-- Coefficient of column `col` in the homogeneous constraint simplex equation for constraint
`ci`. -/
def constrSimplexCoeff (dA maxTup V numVars ci lenR col : ℕ) : ℤ :=
  if V * dA + ci * maxTup ≤ col ∧ col < V * dA + ci * maxTup + lenR then 1
  else if col = numVars then -1 else 0

/-- Coefficient of column `col` in the Affine IP constraint simplex equation for constraint `ci`. -/
def constrSimplexAffCoeff (dA maxTup V ci lenR col : ℕ) : ℤ :=
  if V * dA + ci * maxTup ≤ col ∧ col < V * dA + ci * maxTup + lenR then 1 else 0

/-- Coefficient of column `col` in the marginal consistency equation for `(ci, u, a)`. -/
def marginalCoeff (dA maxTup V ci u : ℕ) (matchTis : List ℕ) (a col : ℕ) : ℤ :=
  if col = u * dA + a then -1
  else if matchTis.any (fun ti ↦ col == V * dA + ci * maxTup + ti) then 1
  else 0

/-- Matching tuple indices `ti` where `(validTuples r)[ti] j = a`. -/
def blpMatchTis {Rel : Type} {arity : Rel → ℕ} {dA : ℕ}
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (r : Rel) (j : Fin (arity r)) (a : Fin dA) : List ℕ :=
  ((validTuples r).zipIdx.filter fun p ↦ p.1 j == a).map Prod.snd

/-- Membership characterization for `blpMatchTis`. -/
theorem blpMatchTis_mem_iff {Rel : Type} {arity : Rel → ℕ} {dA : ℕ}
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (r : Rel) (j : Fin (arity r)) (a : Fin dA) (ti : ℕ) :
    ti ∈ blpMatchTis validTuples r j a ↔
      ∃ hti : ti < (validTuples r).length, ((validTuples r)[ti]'hti) j = a := by
  simp only [blpMatchTis, List.mem_map, List.mem_filter, beq_iff_eq, Prod.exists]
  constructor
  · rintro ⟨t, ti', ⟨hzip, htj⟩, rfl⟩
    rw [List.mem_iff_getElem] at hzip
    obtain ⟨idx, hidx, hget⟩ := hzip
    simp only [List.length_zipIdx] at hidx
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    exact ⟨hidx, htj⟩
  · rintro ⟨hti, htj⟩
    refine ⟨(validTuples r)[ti], ti, ⟨?_, htj⟩, rfl⟩
    rw [List.mem_iff_getElem]
    exact ⟨ti, by simp [hti], by simp⟩

/-- Homogeneous BLP inequalities contributed by a single indexed constraint `(c, ci)`. -/
def blpConstrHom {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ)) : List LinearInequality :=
  let vars := q.1.1
  let V := vars.length
  let numVars := q.1.2
  let c := q.2.1
  let ci := q.2.2
  allRels.flatMap fun r ↦
    if c.rel == r then
      eqZeroPair ((List.range (numVars + 1)).map
        (constrSimplexCoeff dA maxTup V numVars ci (validTuples r).length)) ++
      (((List.range maxTup).filter fun ti ↦ (validTuples r).length ≤ ti).map fun ti ↦
        unitPosIneq (numVars + 1) (V * dA + ci * maxTup + ti) 0) ++
      ((List.finRange (arity r)).flatMap fun j ↦
        (List.finRange dA).flatMap fun a ↦
          eqZeroPair ((List.range (numVars + 1)).map
            (marginalCoeff dA maxTup V ci (blpFirstIdx vars (c.scope.getD j.1 0))
              (blpMatchTis validTuples r j a) a.1)))
    else []

/-- Full homogeneous BLP inequality list for a CSP instance `F`. -/
def blpBaseHom {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (F : CSP Rel ℕ) : List LinearInequality :=
  let vars := F.flatMap (·.scope)
  let V := vars.length
  let numVars := V * dA + F.length * maxTup
  ((List.range (numVars + 1)).map fun col ↦ unitNegIneq (numVars + 1) col 0) ++
  ((List.range V).flatMap fun u ↦
    eqZeroPair ((List.range (numVars + 1)).map (varSimplexCoeff dA numVars u))) ++
  (F.zipIdx.flatMap fun p ↦ blpConstrHom dA maxTup allRels validTuples ((vars, numVars), p))

/-- Affine IP row pairs `(row, rhs)` contributed by a single indexed constraint `(c, ci)`. -/
def blpConstrAffRows {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ)) : List (List ℤ × ℤ) :=
  let vars := q.1.1
  let V := vars.length
  let supp := q.1.2
  let c := q.2.1
  let ci := q.2.2
  allRels.flatMap fun r ↦
    if c.rel == r then
      [(supp.map (constrSimplexAffCoeff dA maxTup V ci (validTuples r).length), (1 : ℤ))] ++
      ((List.finRange (arity r)).flatMap fun j ↦
        (List.finRange dA).map fun a ↦
          (supp.map (marginalCoeff dA maxTup V ci (blpFirstIdx vars (c.scope.getD j.1 0))
            (blpMatchTis validTuples r j a) a.1), (0 : ℤ)))
    else []

/-- All Affine IP row pairs `(row, rhs)` for `(F, supp)`. -/
def blpAffineRows {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : CSP Rel ℕ × List ℕ) : List (List ℤ × ℤ) :=
  let F := q.1
  let supp := q.2
  let vars := F.flatMap (·.scope)
  let V := vars.length
  ((List.range V).map fun u ↦ (supp.map (varSimplexAffCoeff dA u), (1 : ℤ))) ++
  (F.zipIdx.flatMap fun p ↦ blpConstrAffRows dA maxTup allRels validTuples ((vars, supp), p))

/-- Integer linear system `(A, b)` of the Affine IP relaxation restricted to support `supp`. -/
def blpAffineSystem {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : CSP Rel ℕ × List ℕ) : IntTable × List ℤ :=
  let rows := blpAffineRows dA maxTup allRels validTuples q
  (⟨rows.length, q.2.length, rows.map Prod.fst⟩, rows.map Prod.snd)

/-- Executable BLP + Affine IP decision procedure for a finite CSP signature. -/
def blpAffineDecider {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (F : CSP Rel ℕ) : Bool :=
  let wf := F.all fun c ↦ allRels.any fun r ↦ (c.rel == r) && (c.scope.length == arity r)
  if !wf then false
  else
    let vars := F.flatMap (·.scope)
    let numVars := vars.length * dA + F.length * maxTup
    let hom := blpBaseHom dA maxTup allRels validTuples F
    if !lpFeasibleDecider (hom ++ [unitNegIneq (numVars + 1) numVars (-1)]) then false
    else
      let supp := (List.range numVars).filter fun idx ↦
        lpFeasibleDecider (hom ++ [unitNegIneq (numVars + 1) idx (-1)])
      intLinearFeasible (blpAffineSystem dA maxTup allRels validTuples (F, supp))

/-- Characterization of acceptance by `blpAffineDecider`. -/
theorem blpAffineDecider_eq_true_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) (F : CSP Rel ℕ) :
    let vars := F.flatMap (·.scope)
    let numVars := vars.length * dA + F.length * maxTup
    let hom := blpBaseHom dA maxTup allRels validTuples F
    let supp := (List.range numVars).filter fun idx ↦
      lpFeasibleDecider (hom ++ [unitNegIneq (numVars + 1) idx (-1)])
    blpAffineDecider dA maxTup allRels validTuples F = true ↔
      (F.all fun c ↦ allRels.any fun r ↦ (c.rel == r) && (c.scope.length == arity r)) = true ∧
      lpFeasibleDecider (hom ++ [unitNegIneq (numVars + 1) numVars (-1)]) = true ∧
      intLinearFeasible (blpAffineSystem dA maxTup allRels validTuples (F, supp)) = true := by
  dsimp only
  unfold blpAffineDecider
  cases hwf : F.all fun c ↦ allRels.any fun r ↦ (c.rel == r) && (c.scope.length == arity r)
  · simp
  · dsimp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hsc : lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
        [unitNegIneq ((F.flatMap (·.scope)).length * dA + F.length * maxTup + 1)
          ((F.flatMap (·.scope)).length * dA + F.length * maxTup) (-1)])
    · simp
    · simp

/-- Away from the homogenizing column `numVars`, `varSimplexAffCoeff` equals `varSimplexCoeff`. -/
theorem varSimplexAffCoeff_eq_varSimplexCoeff {dA numVars u col : ℕ} (hne : col ≠ numVars) :
    varSimplexAffCoeff dA u col = varSimplexCoeff dA numVars u col := by
  unfold varSimplexAffCoeff varSimplexCoeff
  simp [hne]

/-- Away from the homogenizing column `numVars`, `constrSimplexAffCoeff` equals
`constrSimplexCoeff`. -/
theorem constrSimplexAffCoeff_eq_constrSimplexCoeff {dA maxTup V numVars ci lenR col : ℕ}
    (hne : col ≠ numVars) :
    constrSimplexAffCoeff dA maxTup V ci lenR col =
      constrSimplexCoeff dA maxTup V numVars ci lenR col := by
  unfold constrSimplexAffCoeff constrSimplexCoeff
  simp [hne]

/-- Characterization of `intLinearFeasible (blpAffineSystem ...)` in terms of `blpAffineRows`. -/
theorem intLinearFeasible_blpAffineSystem_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (F : CSP Rel ℕ) (supp : List ℕ) :
    intLinearFeasible (blpAffineSystem dA maxTup allRels validTuples (F, supp)) = true ↔
      ∃ z : Fin supp.length → ℤ,
        ∀ p ∈ blpAffineRows dA maxTup allRels validTuples (F, supp),
          ∑ k : Fin supp.length, p.1.getD k.1 0 * z k = p.2 := by
  rw [intLinearFeasible_spec]
  unfold blpAffineSystem
  set rows := blpAffineRows dA maxTup allRels validTuples (F, supp)
  refine exists_congr fun z ↦ ⟨fun h p hp ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    have h1 := congrFun h ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply, RowTable.entry] at h1
    rw [List.getD_eq_getElem _ [] (by simp [hi]), List.getElem_map,
      List.getD_eq_getElem _ 0 (by simp [hi]), List.getElem_map] at h1
    exact h1
  · simp only [Matrix.mulVec, dotProduct, RowTable.toMatrix_apply, RowTable.entry]
    rw [List.getD_eq_getElem _ [] (by simp [i.2]), List.getElem_map,
      List.getD_eq_getElem _ 0 (by simp [i.2]), List.getElem_map]
    exact h rows[i.1] (List.getElem_mem i.2)

/-- Membership characterization for `blpConstrAffRows`. -/
theorem mem_blpConstrAffRows_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    {dA maxTup : ℕ} {allRels : List Rel} (hall : ∀ r : Rel, r ∈ allRels)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (vars supp : List ℕ) (c : Constraint Rel ℕ) (ci : ℕ) (p : List ℤ × ℤ) :
    p ∈ blpConstrAffRows dA maxTup allRels validTuples ((vars, supp), (c, ci)) ↔
      p = (supp.map (constrSimplexAffCoeff dA maxTup vars.length ci (validTuples c.rel).length),
        (1 : ℤ)) ∨
      ∃ (j : Fin (arity c.rel)) (a : Fin dA),
        p = (supp.map (marginalCoeff dA maxTup vars.length ci
          (blpFirstIdx vars (c.scope.getD j.1 0)) (blpMatchTis validTuples c.rel j a) a.1),
          (0 : ℤ)) := by
  simp only [blpConstrAffRows, List.mem_flatMap]
  constructor
  · rintro ⟨r, _, hr⟩
    by_cases hcr : c.rel = r
    · subst hcr
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton,
        List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hr
      rcases hr with rfl | ⟨j, a, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, a, rfl⟩
    · simp [beq_eq_false_iff_ne.2 hcr] at hr
  · intro h
    refine ⟨c.rel, hall c.rel, ?_⟩
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton,
      List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    rcases h with rfl | ⟨j, a, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨j, a, rfl⟩

/-- Membership characterization for `blpAffineRows`. -/
theorem mem_blpAffineRows_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (F : CSP Rel ℕ) (supp : List ℕ) (p : List ℤ × ℤ) :
    p ∈ blpAffineRows dA maxTup allRels validTuples (F, supp) ↔
      (∃ u < (F.flatMap (·.scope)).length, p = (supp.map (varSimplexAffCoeff dA u), (1 : ℤ))) ∨
      ∃ (ci : ℕ) (hci : ci < F.length),
        p ∈ blpConstrAffRows dA maxTup allRels validTuples
          ((F.flatMap (·.scope), supp), (F[ci]'hci, ci)) := by
  simp only [blpAffineRows, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap]
  constructor
  · rintro (⟨u, hu, rfl⟩ | ⟨⟨c, ci⟩, hzip, hp⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · rw [List.mem_iff_getElem] at hzip
      obtain ⟨i, hi, hget⟩ := hzip
      simp only [List.length_zipIdx] at hi
      simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
      obtain ⟨rfl, rfl⟩ := hget
      exact Or.inr ⟨i, hi, hp⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨ci, hci, hp⟩)
    · exact Or.inl ⟨u, hu, rfl⟩
    · refine Or.inr ⟨(F[ci]'hci, ci), ?_, hp⟩
      rw [List.mem_iff_getElem]
      exact ⟨ci, by simp [hci], by simp⟩

/-- Defining equation for `blpAffineSystem`. -/
theorem blpAffineSystem_eq {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : CSP Rel ℕ × List ℕ) :
    blpAffineSystem dA maxTup allRels validTuples q =
      let rows := blpAffineRows dA maxTup allRels validTuples q
      (⟨rows.length, q.2.length, rows.map Prod.fst⟩, rows.map Prod.snd) := by
  unfold blpAffineSystem; rfl

/-- Defining equation for `blpAffineRows`. -/
theorem blpAffineRows_eq {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : CSP Rel ℕ × List ℕ) :
    blpAffineRows dA maxTup allRels validTuples q =
      let vars := q.1.flatMap (·.scope)
      ((List.range vars.length).map fun u ↦ (q.2.map (varSimplexAffCoeff dA u), (1 : ℤ))) ++
      (q.1.zipIdx.flatMap fun p ↦
        blpConstrAffRows dA maxTup allRels validTuples ((vars, q.2), p)) := by
  unfold blpAffineRows; rfl

/-- Defining equation for `blpConstrAffRows`. -/
theorem blpConstrAffRows_eq {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} (dA maxTup : ℕ)
    (allRels : List Rel) (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA))
    (q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ)) :
    blpConstrAffRows dA maxTup allRels validTuples q =
      allRels.flatMap fun r ↦
        if q.2.1.rel == r then
          [(q.1.2.map (constrSimplexAffCoeff dA maxTup q.1.1.length q.2.2
            (validTuples r).length), (1 : ℤ))] ++
          ((List.finRange (arity r)).flatMap fun j ↦
            (List.finRange dA).map fun a ↦
              (q.1.2.map (marginalCoeff dA maxTup q.1.1.length q.2.2
                (blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0))
                (blpMatchTis validTuples r j a) a.1), (0 : ℤ)))
        else [] := by
  unfold blpConstrAffRows; rfl

/-- Equality of `varSimplexAffCoeff` and `varSimplexCoeff` on columns `< numVars`. -/
theorem varSimplexAffCoeff_eq_coeff {dA numVars u col : ℕ} (h : col < numVars) :
    varSimplexAffCoeff dA u col = varSimplexCoeff dA numVars u col := by
  unfold varSimplexAffCoeff varSimplexCoeff
  simp [h.ne]

/-- Equality of `constrSimplexAffCoeff` and `constrSimplexCoeff` on columns `< numVars`. -/
theorem constrSimplexAffCoeff_eq_coeff {dA maxTup V numVars ci lenR col : ℕ} (h : col < numVars) :
    constrSimplexAffCoeff dA maxTup V ci lenR col =
      constrSimplexCoeff dA maxTup V numVars ci lenR col := by
  unfold constrSimplexAffCoeff constrSimplexCoeff
  simp [h.ne]

/-! ### Multi-tape Turing machine polynomial-time certificate -/

private lemma polyTime_eqZeroPair {γ : Type} {encIn : γ ↪ List Bool}
    {f : γ → List ℤ} (hf : ComputableInPolyTime f encIn (encList encIntBin)) :
    ComputableInPolyTime (fun x ↦ eqZeroPair (f x)) encIn LPFeasibility.encSystem := by
  unfold eqZeroPair
  have hneg : ComputableInPolyTime (fun x ↦ (f x).map Neg.neg) encIn (encList encIntBin) :=
    mapWithInput hf (by fun_prop)
  have h1 : ComputableInPolyTime (fun x ↦ LinearInequality.mk (f x) 0)
      encIn encLinearInequality := by fun_prop
  have h2 : ComputableInPolyTime (fun x ↦ LinearInequality.mk ((f x).map Neg.neg) 0)
      encIn encLinearInequality := by fun_prop
  exact h1.cons' (h2.cons' (const []))

private lemma polyTime_unitNegIneq {γ : Type} {encIn : γ ↪ List Bool}
    {L idx : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) (b : ℤ) :
    ComputableInPolyTime (fun x ↦ unitNegIneq (L x) (idx x) b) encIn encLinearInequality := by
  unfold unitNegIneq
  have hcoeffs : ComputableInPolyTime
      (fun x ↦ (List.range (L x)).map fun j ↦ if j = idx x then (-1 : ℤ) else 0)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hL) ?_
    exact (decide_eq' (snd encIn encUnary) (hidx.comp (fst encIn encUnary))).ite_decide
      (const (-1)) (const 0)
  fun_prop

private lemma polyTime_unitPosIneq {γ : Type} {encIn : γ ↪ List Bool}
    {L idx : γ → ℕ} (hL : ComputableInPolyTime L encIn encUnary)
    (hidx : ComputableInPolyTime idx encIn encUnary) (b : ℤ) :
    ComputableInPolyTime (fun x ↦ unitPosIneq (L x) (idx x) b) encIn encLinearInequality := by
  unfold unitPosIneq
  have hcoeffs : ComputableInPolyTime
      (fun x ↦ (List.range (L x)).map fun j ↦ if j = idx x then (1 : ℤ) else 0)
      encIn (encList encIntBin) := by
    refine mapWithInput (unary_range' hL) ?_
    exact (decide_eq' (snd encIn encUnary) (hidx.comp (fst encIn encUnary))).ite_decide
      (const 1) (const 0)
  fun_prop

private lemma polyTime_varSimplexCoeff {γ : Type} {encIn : γ ↪ List Bool}
    (dA : ℕ) {numVars u col : γ → ℕ}
    (hN : ComputableInPolyTime numVars encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hcol : ComputableInPolyTime col encIn encUnary) :
    ComputableInPolyTime (fun x ↦ varSimplexCoeff dA (numVars x) (u x) (col x))
      encIn encIntBin := by
  unfold varSimplexCoeff
  have hlo := unary_le' (unary_mul' hu (const dA)) hcol
  have hhi := unary_lt' hcol (unary_mul' (unary_add' hu (const 1)) (const dA))
  have hand : ComputableInPolyTime
      (fun x ↦ decide (u x * dA ≤ col x ∧ col x < (u x + 1) * dA)) encIn encBool := by
    have heq : (fun x ↦ decide (u x * dA ≤ col x ∧ col x < (u x + 1) * dA)) =
        fun x ↦ decide (u x * dA ≤ col x) && decide (col x < (u x + 1) * dA) := by
      funext x; simp
    rw [heq]; exact hlo.bool_and' hhi
  exact hand.ite_decide (const 1) ((decide_eq' hcol hN).ite_decide (const (-1)) (const 0))

private lemma polyTime_varSimplexAffCoeff {γ : Type} {encIn : γ ↪ List Bool}
    (dA : ℕ) {u col : γ → ℕ}
    (hu : ComputableInPolyTime u encIn encUnary)
    (hcol : ComputableInPolyTime col encIn encUnary) :
    ComputableInPolyTime (fun x ↦ varSimplexAffCoeff dA (u x) (col x)) encIn encIntBin := by
  unfold varSimplexAffCoeff
  have hlo := unary_le' (unary_mul' hu (const dA)) hcol
  have hhi := unary_lt' hcol (unary_mul' (unary_add' hu (const 1)) (const dA))
  have hand : ComputableInPolyTime
      (fun x ↦ decide (u x * dA ≤ col x ∧ col x < (u x + 1) * dA)) encIn encBool := by
    have heq : (fun x ↦ decide (u x * dA ≤ col x ∧ col x < (u x + 1) * dA)) =
        fun x ↦ decide (u x * dA ≤ col x) && decide (col x < (u x + 1) * dA) := by
      funext x; simp
    rw [heq]; exact hlo.bool_and' hhi
  exact hand.ite_decide (const 1) (const 0)

private lemma polyTime_constrSimplexCoeff {γ : Type} {encIn : γ ↪ List Bool}
    (dA maxTup lenR : ℕ) {V numVars ci col : γ → ℕ}
    (hV : ComputableInPolyTime V encIn encUnary)
    (hN : ComputableInPolyTime numVars encIn encUnary)
    (hci : ComputableInPolyTime ci encIn encUnary)
    (hcol : ComputableInPolyTime col encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ constrSimplexCoeff dA maxTup (V x) (numVars x) (ci x) lenR (col x))
      encIn encIntBin := by
  unfold constrSimplexCoeff
  have hbase := unary_add' (unary_mul' hV (const dA)) (unary_mul' hci (const maxTup))
  have hlo := unary_le' hbase hcol
  have hhi := unary_lt' hcol (unary_add' hbase (const lenR))
  have hand : ComputableInPolyTime
      (fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x ∧
        col x < V x * dA + ci x * maxTup + lenR)) encIn encBool := by
    have heq : (fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x ∧
        col x < V x * dA + ci x * maxTup + lenR)) =
        fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x) &&
          decide (col x < V x * dA + ci x * maxTup + lenR) := by
      funext x; simp
    rw [heq]; exact hlo.bool_and' hhi
  exact hand.ite_decide (const 1) ((decide_eq' hcol hN).ite_decide (const (-1)) (const 0))

private lemma polyTime_constrSimplexAffCoeff {γ : Type} {encIn : γ ↪ List Bool}
    (dA maxTup lenR : ℕ) {V ci col : γ → ℕ}
    (hV : ComputableInPolyTime V encIn encUnary)
    (hci : ComputableInPolyTime ci encIn encUnary)
    (hcol : ComputableInPolyTime col encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ constrSimplexAffCoeff dA maxTup (V x) (ci x) lenR (col x))
      encIn encIntBin := by
  unfold constrSimplexAffCoeff
  have hbase := unary_add' (unary_mul' hV (const dA)) (unary_mul' hci (const maxTup))
  have hlo := unary_le' hbase hcol
  have hhi := unary_lt' hcol (unary_add' hbase (const lenR))
  have hand : ComputableInPolyTime
      (fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x ∧
        col x < V x * dA + ci x * maxTup + lenR)) encIn encBool := by
    have heq : (fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x ∧
        col x < V x * dA + ci x * maxTup + lenR)) =
        fun x ↦ decide (V x * dA + ci x * maxTup ≤ col x) &&
          decide (col x < V x * dA + ci x * maxTup + lenR) := by
      funext x; simp
    rw [heq]; exact hlo.bool_and' hhi
  exact hand.ite_decide (const 1) (const 0)

private lemma polyTime_marginalCoeff {γ : Type} {encIn : γ ↪ List Bool}
    (dA maxTup : ℕ) (matchTis : List ℕ) (a : ℕ) {V ci u col : γ → ℕ}
    (hV : ComputableInPolyTime V encIn encUnary)
    (hci : ComputableInPolyTime ci encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary)
    (hcol : ComputableInPolyTime col encIn encUnary) :
    ComputableInPolyTime
      (fun x ↦ marginalCoeff dA maxTup (V x) (ci x) (u x) matchTis a (col x))
      encIn encIntBin := by
  unfold marginalCoeff
  have hxeq := decide_eq' hcol (unary_add' (unary_mul' hu (const dA)) (const a))
  have hany : ComputableInPolyTime
      (fun x ↦ matchTis.any fun ti ↦ col x == V x * dA + ci x * maxTup + ti)
      encIn encBool := by
    refine anyConst matchTis fun ti _ ↦ ?_
    exact unary_beq hcol
      (unary_add' (unary_add' (unary_mul' hV (const dA)) (unary_mul' hci (const maxTup)))
        (const ti))
  exact hxeq.ite_decide (const (-1)) (hany.ite (const 1) (const 0))

private theorem blpConstrHom_poly {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) :
    ComputableInPolyTime (blpConstrHom dA maxTup allRels validTuples)
      (encPair (encPair (encList encNat) encUnary)
        (encPair (encConstraint encRel encNat) encUnary))
      LPFeasibility.encSystem := by
  unfold blpConstrHom
  set encQ := encPair (encPair (encList encNat) encUnary)
    (encPair (encConstraint encRel encNat) encUnary)
  refine flatMapConst allRels fun r _ ↦ ?_
  have hvarsQ : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.1) encQ (encList encNat) :=
    (fst _ _).fst'
  have hVQ : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.1.length) encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvarsQ
  have hnumQ : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.2) encQ encUnary :=
    (fst _ _).snd'
  have hcQ : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.2.1)
      encQ (encConstraint encRel encNat) :=
    (snd _ _).fst'
  have hciQ : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.2.2) encQ encUnary :=
    (snd _ _).snd'
  have hrel := ComputableInPolyTime.beq (encConstraint_rel_polyTime hcQ) (const r)
  have hcsimp : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦
        eqZeroPair ((List.range (q.1.2 + 1)).map
          (constrSimplexCoeff dA maxTup q.1.1.length q.1.2 q.2.2 (validTuples r).length)))
      encQ LPFeasibility.encSystem := by
    refine polyTime_eqZeroPair (mapWithInput (unary_range' (unary_add' hnumQ (const 1))) ?_)
    exact polyTime_constrSimplexCoeff dA maxTup (validTuples r).length
      (hVQ.comp (fst encQ encUnary)) (hnumQ.comp (fst encQ encUnary))
      (hciQ.comp (fst encQ encUnary)) (snd encQ encUnary)
  have hunused : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦
        ((List.range maxTup).filter fun ti ↦ (validTuples r).length ≤ ti).map fun ti ↦
          unitPosIneq (q.1.2 + 1) (q.1.1.length * dA + q.2.2 * maxTup + ti) 0)
      encQ LPFeasibility.encSystem := by
    refine mapConst ((List.range maxTup).filter fun ti ↦ (validTuples r).length ≤ ti)
      fun ti _ ↦ ?_
    exact polyTime_unitPosIneq (unary_add' hnumQ (const 1))
      (unary_add' (unary_add' (unary_mul' hVQ (const dA)) (unary_mul' hciQ (const maxTup)))
        (const ti)) 0
  have hmarg : ComputableInPolyTime
      (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦
        (List.finRange (arity r)).flatMap fun j ↦
          (List.finRange dA).flatMap fun a ↦
            eqZeroPair ((List.range (q.1.2 + 1)).map
              (marginalCoeff dA maxTup q.1.1.length q.2.2
                (blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0))
                (blpMatchTis validTuples r j a) a.1)))
      encQ LPFeasibility.encSystem := by
    refine flatMapConst (List.finRange (arity r)) fun j _ ↦ ?_
    have huQ : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × (Constraint Rel ℕ × ℕ) ↦
          blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0)) encQ encUnary :=
      polyTime_blpFirstIdx hvarsQ
        (listGetDWithInput (encConstraint_scope_polyTime hcQ) (const j.1) 0)
    refine flatMapConst (List.finRange dA) fun a _ ↦ ?_
    refine polyTime_eqZeroPair (mapWithInput (unary_range' (unary_add' hnumQ (const 1))) ?_)
    exact polyTime_marginalCoeff dA maxTup (blpMatchTis validTuples r j a) a.1
      (hVQ.comp (fst encQ encUnary)) (hciQ.comp (fst encQ encUnary))
      (huQ.comp (fst encQ encUnary)) (snd encQ encUnary)
  have hbody := (listAppend encLinearInequality).comp
    (((listAppend encLinearInequality).comp (hcsimp.prod hunused)).prod hmarg)
  exact hrel.ite hbody (const [])

private theorem blpBaseHom_poly {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) :
    ComputableInPolyTime (blpBaseHom dA maxTup allRels validTuples)
      (encCSP encRel encNat) LPFeasibility.encSystem := by
  unfold blpBaseHom
  set encF := encCSP encRel encNat
  have hvars : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.flatMap (·.scope))
      encF (encList encNat) := by
    have hmap : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.map (·.scope))
        encF (encList (encList encNat)) :=
      mapWith (encConstraint_scope_polyTime (snd encBool (encConstraint encRel encNat)))
        (const true) id'
    exact (flatten encNat).comp hmap
  have hV : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ (F.flatMap (·.scope)).length)
      encF encUnary := (ComputableInPolyTime.length_list encNat).comp hvars
  have hM : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.length) encF encUnary :=
    ComputableInPolyTime.length_list (encConstraint encRel encNat)
  have hnumVars : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦ (F.flatMap (·.scope)).length * dA + F.length * maxTup)
      encF encUnary :=
    unary_add' (unary_mul' hV (const dA)) (unary_mul' hM (const maxTup))
  have hnn : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let numVars := (F.flatMap (·.scope)).length * dA + F.length * maxTup
        (List.range (numVars + 1)).map fun col ↦ unitNegIneq (numVars + 1) col 0)
      encF LPFeasibility.encSystem := by
    refine mapWithInput (unary_range' (unary_add' hnumVars (const 1))) ?_
    exact polyTime_unitNegIneq (unary_add' (hnumVars.comp (fst encF encUnary)) (const 1))
      (snd encF encUnary) 0
  have hvsimp : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let V := (F.flatMap (·.scope)).length
        let numVars := V * dA + F.length * maxTup
        (List.range V).flatMap fun u ↦
          eqZeroPair ((List.range (numVars + 1)).map (varSimplexCoeff dA numVars u)))
      encF LPFeasibility.encSystem := by
    refine flatMapWithInput (unary_range' hV) ?_
    have hN1 := hnumVars.comp (fst encF encUnary)
    have hu1 := snd encF encUnary
    refine polyTime_eqZeroPair (mapWithInput (unary_range' (unary_add' hN1 (const 1))) ?_)
    exact polyTime_varSimplexCoeff dA (hN1.comp (fst (encPair encF encUnary) encUnary))
      (hu1.comp (fst (encPair encF encUnary) encUnary))
      (snd (encPair encF encUnary) encUnary)
  have hzipF : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.zipIdx)
      encF (encList (encPair (encConstraint encRel encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encConstraint encRel encNat)).comp id'
  have hcon : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let vars := F.flatMap (·.scope)
        let numVars := vars.length * dA + F.length * maxTup
        F.zipIdx.flatMap fun p ↦ blpConstrHom dA maxTup allRels validTuples ((vars, numVars), p))
      encF LPFeasibility.encSystem :=
    flatMapWith (blpConstrHom_poly encRel dA maxTup allRels validTuples)
      (hvars.prod hnumVars) hzipF
  exact (listAppend encLinearInequality).comp
    (((listAppend encLinearInequality).comp (hnn.prod hvsimp)).prod hcon)

private theorem blpConstrAffRows_poly {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) :
    ComputableInPolyTime (blpConstrAffRows dA maxTup allRels validTuples)
      (encPair (encPair (encList encNat) (encList encUnary))
        (encPair (encConstraint encRel encNat) encUnary))
      (encList (encPair (encList encIntBin) encIntBin)) := by
  unfold blpConstrAffRows
  set encRow := encPair (encList encIntBin) encIntBin
  set encQA := encPair (encPair (encList encNat) (encList encUnary))
    (encPair (encConstraint encRel encNat) encUnary)
  refine flatMapConst allRels fun r _ ↦ ?_
  have hvarsQ : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.1) encQA (encList encNat) :=
    (fst _ _).fst'
  have hVQ : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.1.length) encQA encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hvarsQ
  have hsuppQ : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.1.2) encQA (encList encUnary) :=
    (fst _ _).snd'
  have hcQ : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.2.1)
      encQA (encConstraint encRel encNat) :=
    (snd _ _).fst'
  have hciQ : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦ q.2.2) encQA encUnary :=
    (snd _ _).snd'
  have hrel := ComputableInPolyTime.beq (encConstraint_rel_polyTime hcQ) (const r)
  have hcsimp : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦
        [(q.1.2.map (constrSimplexAffCoeff dA maxTup q.1.1.length q.2.2
          (validTuples r).length), (1 : ℤ))])
      encQA (encList encRow) := by
    have hvec : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦
          q.1.2.map (constrSimplexAffCoeff dA maxTup q.1.1.length q.2.2
            (validTuples r).length))
        encQA (encList encIntBin) := by
      refine mapWithInput hsuppQ ?_
      exact polyTime_constrSimplexAffCoeff dA maxTup (validTuples r).length
        (hVQ.comp (fst encQA encUnary)) (hciQ.comp (fst encQA encUnary)) (snd encQA encUnary)
    exact (hvec.prod (const (1 : ℤ))).cons' (const [])
  have hmarg : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦
        (List.finRange (arity r)).flatMap fun j ↦
          (List.finRange dA).map fun a ↦
            (q.1.2.map (marginalCoeff dA maxTup q.1.1.length q.2.2
              (blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0))
              (blpMatchTis validTuples r j a) a.1), (0 : ℤ)))
      encQA (encList encRow) := by
    refine flatMapConst (List.finRange (arity r)) fun j _ ↦ ?_
    have huQ : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦
          blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0)) encQA encUnary :=
      polyTime_blpFirstIdx hvarsQ
        (listGetDWithInput (encConstraint_scope_polyTime hcQ) (const j.1) 0)
    refine mapConst (List.finRange dA) fun a _ ↦ ?_
    have hvec : ComputableInPolyTime
        (fun q : (List ℕ × List ℕ) × (Constraint Rel ℕ × ℕ) ↦
          q.1.2.map (marginalCoeff dA maxTup q.1.1.length q.2.2
            (blpFirstIdx q.1.1 (q.2.1.scope.getD j.1 0))
            (blpMatchTis validTuples r j a) a.1))
        encQA (encList encIntBin) := by
      refine mapWithInput hsuppQ ?_
      exact polyTime_marginalCoeff dA maxTup (blpMatchTis validTuples r j a) a.1
        (hVQ.comp (fst encQA encUnary)) (hciQ.comp (fst encQA encUnary))
        (huQ.comp (fst encQA encUnary)) (snd encQA encUnary)
    exact hvec.prod (const (0 : ℤ))
  exact hrel.ite ((listAppend encRow).comp (hcsimp.prod hmarg)) (const [])

private theorem blpAffineSystem_poly {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) :
    ComputableInPolyTime (blpAffineSystem dA maxTup allRels validTuples)
      (encPair (encCSP encRel encNat) (encList encUnary))
      (encPair IntTable.enc (encList encIntBin)) := by
  unfold blpAffineSystem
  set encF := encCSP encRel encNat
  set encIn := encPair encF (encList encUnary)
  let encRow := encPair (encList encIntBin) encIntBin
  have hrows_poly : ComputableInPolyTime (blpAffineRows dA maxTup allRels validTuples)
      encIn (encList encRow) := by
    unfold blpAffineRows
    have hF_in : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.1) encIn encF :=
      fst encF (encList encUnary)
    have hsupp_in : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.2)
        encIn (encList encUnary) := snd encF (encList encUnary)
    have hvars_in : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.1.flatMap (·.scope))
        encIn (encList encNat) := by
      have hmap : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.1.map (·.scope))
          encIn (encList (encList encNat)) :=
        mapWith (encConstraint_scope_polyTime (snd encBool (encConstraint encRel encNat)))
          (const true) hF_in
      exact (flatten encNat).comp hmap
    have hV_in : ComputableInPolyTime
        (fun q : CSP Rel ℕ × List ℕ ↦ (q.1.flatMap (·.scope)).length) encIn encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hvars_in
    have hvrows : ComputableInPolyTime
        (fun q : CSP Rel ℕ × List ℕ ↦
          (List.range (q.1.flatMap (·.scope)).length).map fun u ↦
            (q.2.map (varSimplexAffCoeff dA u), (1 : ℤ)))
        encIn (encList encRow) := by
      refine mapWithInput (unary_range' hV_in) ?_
      have hsupp1 := hsupp_in.comp (fst encIn encUnary)
      have hu1 := snd encIn encUnary
      have hvec : ComputableInPolyTime
          (fun p : (CSP Rel ℕ × List ℕ) × ℕ ↦ p.1.2.map (varSimplexAffCoeff dA p.2))
          (encPair encIn encUnary) (encList encIntBin) := by
        refine mapWithInput hsupp1 ?_
        exact polyTime_varSimplexAffCoeff dA (hu1.comp (fst (encPair encIn encUnary) encUnary))
          (snd (encPair encIn encUnary) encUnary)
      exact hvec.prod (const (1 : ℤ))
    have hzip_in : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.1.zipIdx)
        encIn (encList (encPair (encConstraint encRel encNat) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encConstraint encRel encNat)).comp hF_in
    have hcrows : ComputableInPolyTime
        (fun q : CSP Rel ℕ × List ℕ ↦
          q.1.zipIdx.flatMap fun p ↦
            blpConstrAffRows dA maxTup allRels validTuples ((q.1.flatMap (·.scope), q.2), p))
        encIn (encList encRow) :=
      flatMapWith (blpConstrAffRows_poly encRel dA maxTup allRels validTuples)
        (hvars_in.prod hsupp_in) hzip_in
    exact (listAppend encRow).comp (hvrows.prod hcrows)
  have hnumR : ComputableInPolyTime
      (fun q : CSP Rel ℕ × List ℕ ↦ (blpAffineRows dA maxTup allRels validTuples q).length)
      encIn encUnary := (ComputableInPolyTime.length_list encRow).comp hrows_poly
  have hnumC : ComputableInPolyTime (fun q : CSP Rel ℕ × List ℕ ↦ q.2.length)
      encIn encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp (snd encF (encList encUnary))
  have hmat : ComputableInPolyTime
      (fun q : CSP Rel ℕ × List ℕ ↦ (blpAffineRows dA maxTup allRels validTuples q).map Prod.fst)
      encIn (encList (encList encIntBin)) :=
    mapWithInput hrows_poly (by fun_prop)
  have hrhs : ComputableInPolyTime
      (fun q : CSP Rel ℕ × List ℕ ↦ (blpAffineRows dA maxTup allRels validTuples q).map Prod.snd)
      encIn (encList encIntBin) :=
    mapWithInput hrows_poly (by fun_prop)
  have htbl : ComputableInPolyTime
      (fun q : CSP Rel ℕ × List ℕ ↦
        (RowTable.mk (blpAffineRows dA maxTup allRels validTuples q).length q.2.length
          ((blpAffineRows dA maxTup allRels validTuples q).map Prod.fst) : IntTable))
      encIn IntTable.enc := by fun_prop
  exact htbl.prod hrhs

/-- **Polynomial-time computability of `blpAffineDecider`** on multi-tape Turing machines. -/
theorem computableInPolyTime_blpAffineDecider {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    (encRel : Rel ↪ List Bool) (dA maxTup : ℕ) (allRels : List Rel)
    (validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)) :
    ComputableInPolyTime (blpAffineDecider dA maxTup allRels validTuples)
      (encCSP encRel encNat) encBool := by
  unfold blpAffineDecider
  set encF := encCSP encRel encNat
  have hvars : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.flatMap (·.scope))
      encF (encList encNat) := by
    have hmap : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.map (·.scope))
        encF (encList (encList encNat)) :=
      mapWith (encConstraint_scope_polyTime (snd encBool (encConstraint encRel encNat)))
        (const true) id'
    exact (flatten encNat).comp hmap
  have hV : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ (F.flatMap (·.scope)).length)
      encF encUnary := (ComputableInPolyTime.length_list encNat).comp hvars
  have hM : ComputableInPolyTime (fun F : CSP Rel ℕ ↦ F.length) encF encUnary :=
    ComputableInPolyTime.length_list (encConstraint encRel encNat)
  have hnumVars : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦ (F.flatMap (·.scope)).length * dA + F.length * maxTup)
      encF encUnary :=
    unary_add' (unary_mul' hV (const dA)) (unary_mul' hM (const maxTup))
  have hwf : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        F.all fun c ↦ allRels.any fun r ↦ (c.rel == r) && (c.scope.length == arity r))
      encF encBool := by
    refine allWithInput id' ?_
    refine anyConst allRels fun r _ ↦ ?_
    have hc := snd encF (encConstraint encRel encNat)
    exact (ComputableInPolyTime.beq (encConstraint_rel_polyTime hc) (const r)).bool_and'
      (unary_beq ((ComputableInPolyTime.length_list encNat).comp
        (encConstraint_scope_polyTime hc)) (const (arity r)))
  have hhom := blpBaseHom_poly encRel dA maxTup allRels validTuples
  have hscale : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let numVars := (F.flatMap (·.scope)).length * dA + F.length * maxTup
        lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
          [unitNegIneq (numVars + 1) numVars (-1)]))
      encF encBool := by
    refine computableInPolyTime_lpFeasibleDecider.comp ?_
    have hunit := polyTime_unitNegIneq (unary_add' hnumVars (const 1)) hnumVars (-1)
    exact (listAppend encLinearInequality).comp (hhom.prod (hunit.cons' (const [])))
  have hsupp : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let numVars := (F.flatMap (·.scope)).length * dA + F.length * maxTup
        (List.range numVars).filter fun idx ↦
          lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
            [unitNegIneq (numVars + 1) idx (-1)]))
      encF (encList encUnary) := by
    refine filterWithInput (unary_range' hnumVars) ?_
    refine computableInPolyTime_lpFeasibleDecider.comp ?_
    have hhom1 := hhom.comp (fst encF encUnary)
    have hN1 := hnumVars.comp (fst encF encUnary)
    have hidx1 := snd encF encUnary
    have hunit := polyTime_unitNegIneq (unary_add' hN1 (const 1)) hidx1 (-1)
    exact (listAppend encLinearInequality).comp (hhom1.prod (hunit.cons' (const [])))
  have hilp : ComputableInPolyTime
      (fun F : CSP Rel ℕ ↦
        let numVars := (F.flatMap (·.scope)).length * dA + F.length * maxTup
        let supp := (List.range numVars).filter fun idx ↦
          lpFeasibleDecider (blpBaseHom dA maxTup allRels validTuples F ++
            [unitNegIneq (numVars + 1) idx (-1)])
        intLinearFeasible (blpAffineSystem dA maxTup allRels validTuples (F, supp)))
      encF encBool :=
    computableInPolyTime_intLinearFeasible.comp
      ((blpAffineSystem_poly encRel dA maxTup allRels validTuples).comp (id'.prod hsupp))
  exact (bool_not.comp hwf).ite (const false) ((bool_not.comp hscale).ite (const false) hilp)

/-! ### Algebraic evaluation lemmas for BLP inequalities and Affine IP rows -/

/-- Two-sided inequality pair `eqZeroPair coeffs` holds iff `coeffs · x = 0`. -/
theorem sum_eqZeroPair_iff {coeffs : List ℤ} {x : ℕ → ℚ} :
    (∀ c ∈ eqZeroPair coeffs,
      ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j ≤ c.bound) ↔
      ∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : ℚ) * x j = 0 := by
  simp only [eqZeroPair, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Int.cast_zero, List.length_map]
  have hneg : ∑ j ∈ Finset.range coeffs.length,
      (((coeffs.map Neg.neg).getD j 0 : ℤ) : ℚ) * x j =
      -(∑ j ∈ Finset.range coeffs.length, (coeffs.getD j 0 : ℚ) * x j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < coeffs.length := Finset.mem_range.1 hj
    rw [List.getD_eq_getElem _ 0 (by simp [hjlt]), List.getElem_map,
      List.getD_eq_getElem _ 0 hjlt]
    simp
  rw [hneg]
  constructor
  · rintro ⟨h1, h2⟩; linarith
  · intro h; rw [h]; norm_num

/-- `unitNegIneq L idx b` holds iff `-b ≤ x idx`. -/
theorem sum_unitNegIneq_iff {L idx : ℕ} (hidx : idx < L) {b : ℤ} {x : ℕ → ℚ} :
    (∑ j ∈ Finset.range (unitNegIneq L idx b).coeffs.length,
      ((unitNegIneq L idx b).coeffs.getD j 0 : ℚ) * x j ≤ (unitNegIneq L idx b).bound) ↔
      -(b : ℚ) ≤ x idx := by
  simp only [unitNegIneq, List.length_map, List.length_range]
  have hsum : ∑ j ∈ Finset.range L,
      ((((List.range L).map fun j ↦ if j = idx then (-1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) * x j =
      -x idx := by
    rw [Finset.sum_eq_single idx]
    · rw [getD_map_range_blp _ 0 hidx]; simp
    · intro j hj hne
      rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hj)]; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.2 hidx) hnot
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- `unitPosIneq L idx b` holds iff `x idx ≤ b`. -/
theorem sum_unitPosIneq_iff {L idx : ℕ} (hidx : idx < L) {b : ℤ} {x : ℕ → ℚ} :
    (∑ j ∈ Finset.range (unitPosIneq L idx b).coeffs.length,
      ((unitPosIneq L idx b).coeffs.getD j 0 : ℚ) * x j ≤ (unitPosIneq L idx b).bound) ↔
      x idx ≤ (b : ℚ) := by
  simp only [unitPosIneq, List.length_map, List.length_range]
  have hsum : ∑ j ∈ Finset.range L,
      ((((List.range L).map fun j ↦ if j = idx then (1 : ℤ) else 0).getD j 0 : ℤ) : ℚ) * x j =
      x idx := by
    rw [Finset.sum_eq_single idx]
    · rw [getD_map_range_blp _ 0 hidx]; simp
    · intro j hj hne
      rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hj)]; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.2 hidx) hnot
  rw [hsum]

/-- Evaluation of the variable simplex row inner product. -/
theorem sum_varSimplexCoeff {dA V numVars u : ℕ} (hu : u < V) (hV : V * dA ≤ numVars)
    (w : ℕ → ℚ) :
    ∑ col ∈ Finset.range (numVars + 1),
      (varSimplexCoeff dA numVars u col : ℚ) * w col =
      (∑ a ∈ Finset.range dA, w (u * dA + a)) - w numVars := by
  have hu1 : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
  rw [Finset.sum_range_succ]
  have hlast : (varSimplexCoeff dA numVars u numVars : ℚ) * w numVars = -w numVars := by
    unfold varSimplexCoeff
    have hnot : ¬ (u * dA ≤ numVars ∧ numVars < (u + 1) * dA) := by omega
    simp [hnot]
  rw [hlast]
  have hfirst : ∑ col ∈ Finset.range numVars, (varSimplexCoeff dA numVars u col : ℚ) * w col =
      ∑ a ∈ Finset.range dA, w (u * dA + a) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range numVars)
      (fun col ↦ u * dA ≤ col ∧ col < (u + 1) * dA)]
    have h0 : ∑ col ∈ (Finset.range numVars).filter
        (fun col ↦ ¬ (u * dA ≤ col ∧ col < (u + 1) * dA)),
        (varSimplexCoeff dA numVars u col : ℚ) * w col = 0 := by
      refine Finset.sum_eq_zero fun col hcol ↦ ?_
      have hlt : col < numVars := Finset.mem_range.1 (Finset.mem_filter.1 hcol).1
      have hnot := (Finset.mem_filter.1 hcol).2
      unfold varSimplexCoeff
      simp [hnot, hlt.ne]
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun a _ ↦ u * dA + a) ?_ ?_ ?_ ?_).symm
    · intro a ha
      have ha' := Finset.mem_range.1 ha
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, ?_⟩
      · have : u * dA + a < (u + 1) * dA := by rw [Nat.add_mul, one_mul]; omega
        omega
      · rw [Nat.add_mul, one_mul]; omega
    · intro a₁ _ a₂ _ h; omega
    · intro col hcol
      have ⟨hlo, hhi⟩ := (Finset.mem_filter.1 hcol).2
      rw [Nat.add_mul, one_mul] at hhi
      exact ⟨col - u * dA, Finset.mem_range.2 (by omega), by omega⟩
    · intro a ha
      have ha' := Finset.mem_range.1 ha
      unfold varSimplexCoeff
      have hcond : u * dA ≤ u * dA + a ∧ u * dA + a < (u + 1) * dA := by
        rw [Nat.add_mul, one_mul]; omega
      simp [hcond]
  rw [hfirst]; ring

/-- Evaluation of the constraint simplex row inner product. -/
theorem sum_constrSimplexCoeff {dA maxTup V M numVars ci lenR : ℕ}
    (hci : ci < M) (hlen : lenR ≤ maxTup) (hN : numVars = V * dA + M * maxTup) (w : ℕ → ℚ) :
    ∑ col ∈ Finset.range (numVars + 1),
      (constrSimplexCoeff dA maxTup V numVars ci lenR col : ℚ) * w col =
      (∑ ti ∈ Finset.range lenR, w (V * dA + ci * maxTup + ti)) - w numVars := by
  have hbase_le : V * dA + ci * maxTup + lenR ≤ numVars := by
    have : (ci + 1) * maxTup ≤ M * maxTup := Nat.mul_le_mul_right maxTup (by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  rw [Finset.sum_range_succ]
  have hlast : (constrSimplexCoeff dA maxTup V numVars ci lenR numVars : ℚ) * w numVars =
      -w numVars := by
    unfold constrSimplexCoeff
    have hnot : ¬ (V * dA + ci * maxTup ≤ numVars ∧ numVars < V * dA + ci * maxTup + lenR) := by
      omega
    simp [hnot]
  rw [hlast]
  have hfirst : ∑ col ∈ Finset.range numVars,
      (constrSimplexCoeff dA maxTup V numVars ci lenR col : ℚ) * w col =
      ∑ ti ∈ Finset.range lenR, w (V * dA + ci * maxTup + ti) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range numVars)
      (fun col ↦ V * dA + ci * maxTup ≤ col ∧ col < V * dA + ci * maxTup + lenR)]
    have h0 : ∑ col ∈ (Finset.range numVars).filter
        (fun col ↦ ¬ (V * dA + ci * maxTup ≤ col ∧ col < V * dA + ci * maxTup + lenR)),
        (constrSimplexCoeff dA maxTup V numVars ci lenR col : ℚ) * w col = 0 := by
      refine Finset.sum_eq_zero fun col hcol ↦ ?_
      have hlt : col < numVars := Finset.mem_range.1 (Finset.mem_filter.1 hcol).1
      have hnot := (Finset.mem_filter.1 hcol).2
      unfold constrSimplexCoeff
      simp [hnot, hlt.ne]
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun ti _ ↦ V * dA + ci * maxTup + ti) ?_ ?_ ?_ ?_).symm
    · intro ti hti
      have hti' := Finset.mem_range.1 hti
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩
    · intro t₁ _ t₂ _ h; omega
    · intro col hcol
      have ⟨hlo, hhi⟩ := (Finset.mem_filter.1 hcol).2
      exact ⟨col - (V * dA + ci * maxTup), Finset.mem_range.2 (by omega), by omega⟩
    · intro ti hti
      have hti' := Finset.mem_range.1 hti
      unfold constrSimplexCoeff
      have hcond : V * dA + ci * maxTup ≤ V * dA + ci * maxTup + ti ∧
          V * dA + ci * maxTup + ti < V * dA + ci * maxTup + lenR := by omega
      simp [hcond]
  rw [hfirst]; ring

/-- Evaluation of the marginal consistency row inner product. -/
theorem sum_marginalCoeff {dA maxTup V M numVars ci u a : ℕ} {matchTis : List ℕ}
    (hu : u < V) (ha : a < dA) (hci : ci < M) (hN : numVars = V * dA + M * maxTup)
    (hmatch_lt : ∀ ti ∈ matchTis, ti < maxTup) (w : ℕ → ℚ) :
    ∑ col ∈ Finset.range (numVars + 1),
      (marginalCoeff dA maxTup V ci u matchTis a col : ℚ) * w col =
      (∑ ti ∈ matchTis.toFinset, w (V * dA + ci * maxTup + ti)) - w (u * dA + a) := by
  have hx_lt : u * dA + a < V * dA := by
    have : (u + 1) * dA ≤ V * dA := Nat.mul_le_mul_right dA (by omega)
    rw [Nat.add_mul, one_mul] at this; omega
  have hx_in : u * dA + a ∈ Finset.range (numVars + 1) := Finset.mem_range.2 (by omega)
  rw [← Finset.add_sum_erase _ _ hx_in]
  have hx_term : (marginalCoeff dA maxTup V ci u matchTis a (u * dA + a) : ℚ) * w (u * dA + a) =
      -w (u * dA + a) := by
    unfold marginalCoeff; simp
  rw [hx_term]
  have hrest : ∑ col ∈ (Finset.range (numVars + 1)).erase (u * dA + a),
      (marginalCoeff dA maxTup V ci u matchTis a col : ℚ) * w col =
      ∑ ti ∈ matchTis.toFinset, w (V * dA + ci * maxTup + ti) := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (numVars + 1)).erase (u * dA + a))
      (fun col ↦ matchTis.any fun ti ↦ col == V * dA + ci * maxTup + ti)]
    have h0 : ∑ col ∈ ((Finset.range (numVars + 1)).erase (u * dA + a)).filter
        (fun col ↦ ¬ (matchTis.any fun ti ↦ col == V * dA + ci * maxTup + ti) = true),
        (marginalCoeff dA maxTup V ci u matchTis a col : ℚ) * w col = 0 := by
      refine Finset.sum_eq_zero fun col hcol ↦ ?_
      have hne : col ≠ u * dA + a := Finset.ne_of_mem_erase (Finset.mem_filter.1 hcol).1
      have hnot := (Finset.mem_filter.1 hcol).2
      unfold marginalCoeff
      simp [hne, Bool.eq_false_iff.2 hnot]
    rw [h0, add_zero]
    refine (Finset.sum_bij (fun ti _ ↦ V * dA + ci * maxTup + ti) ?_ ?_ ?_ ?_).symm
    · intro ti hti
      have htim : ti ∈ matchTis := List.mem_toFinset.1 hti
      have htilt := hmatch_lt ti htim
      have hci1 : (ci + 1) * maxTup ≤ M * maxTup := Nat.mul_le_mul_right maxTup (by omega)
      rw [Nat.add_mul, one_mul] at hci1
      refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩, ?_⟩
      exact List.any_eq_true.2 ⟨ti, htim, beq_self_eq_true _⟩
    · intro t₁ _ t₂ _ h; omega
    · intro col hcol
      have hany := List.any_eq_true.1 (Finset.mem_filter.1 hcol).2
      obtain ⟨ti, htim, hceq⟩ := hany
      exact ⟨ti, List.mem_toFinset.2 htim, (beq_iff_eq.1 hceq).symm⟩
    · intro ti hti
      have htim : ti ∈ matchTis := List.mem_toFinset.1 hti
      unfold marginalCoeff
      have hne : V * dA + ci * maxTup + ti ≠ u * dA + a := by omega
      have hany : (matchTis.any fun t ↦ V * dA + ci * maxTup + ti == V * dA + ci * maxTup + t) =
          true := List.any_eq_true.2 ⟨ti, htim, beq_self_eq_true _⟩
      simp [hne, hany]
  rw [hrest]; ring

/-- Rewriting a support-indexed inner product as a full-range inner product with zero extension. -/
theorem sum_supp_eq_sum_range {numVars : ℕ} {supp : List ℕ} (hnd : supp.Nodup)
    (hlt : ∀ k ∈ supp, k < numVars) (f : ℕ → ℤ) (z : Fin supp.length → ℤ) :
    let zFull : ℕ → ℤ := fun col ↦
      if h : ∃ k : Fin supp.length, supp[k.1] = col then z (Classical.choose h) else 0
    ∑ k : Fin supp.length, f supp[k.1] * z k =
      ∑ col ∈ Finset.range numVars, f col * zFull col := by
  intro zFull
  have hzFull_at : ∀ k : Fin supp.length, zFull supp[k.1] = z k := fun k ↦ by
    have hex : ∃ k' : Fin supp.length, supp[k'.1] = supp[k.1] := ⟨k, rfl⟩
    dsimp only [zFull]
    simp only [hex, ↓reduceDIte]
    have hch := Classical.choose_spec hex
    have heq : Classical.choose hex = k :=
      Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 hch)
    rw [heq]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range numVars) (fun col ↦ col ∈ supp)]
  have h0 : ∑ col ∈ (Finset.range numVars).filter (fun col ↦ col ∉ supp), f col * zFull col =
    0 := by
    refine Finset.sum_eq_zero fun col hcol ↦ ?_
    have hnot : col ∉ supp := (Finset.mem_filter.1 hcol).2
    have hnex : ¬ ∃ k : Fin supp.length, supp[k.1] = col := by
      rintro ⟨k, rfl⟩; exact hnot (List.getElem_mem k.2)
    simp [zFull, hnex]
  rw [h0, add_zero]
  refine Finset.sum_bij (fun k _ ↦ supp[k.1]) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ (List.getElem_mem k.2)),
      List.getElem_mem k.2⟩
  · intro k₁ _ k₂ _ h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h)
  · intro col hcol
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (Finset.mem_filter.1 hcol).2
    exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩
  · intro k _
    rw [hzFull_at k]

/-- Characterization of the executable well-formedness check in `blpAffineDecider`. -/
theorem blpWellFormed_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ}
    {allRels : List Rel} (hall : ∀ r : Rel, r ∈ allRels) (F : CSP Rel ℕ) :
    (F.all fun c ↦ allRels.any fun r ↦ (c.rel == r) && (c.scope.length == arity r)) = true ↔
      F.WellFormed arity := by
  simp only [List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, CSP.WellFormed]
  constructor
  · intro h c hc
    obtain ⟨r, _, rfl, hlen⟩ := h c hc
    exact hlen
  · intro h c hc
    exact ⟨c.rel, hall c.rel, rfl, h c hc⟩

/-- Exact algebraic characterization of rational solutions to `blpBaseHom`. -/
theorem blpBaseHom_sat_iff {Rel : Type} [DecidableEq Rel] {arity : Rel → ℕ} {dA maxTup : ℕ}
    {allRels : List Rel} (hall : ∀ r : Rel, r ∈ allRels)
    {validTuples : (r : Rel) → List (Fin (arity r) → Fin dA)}
    (hvalid_le : ∀ r : Rel, (validTuples r).length ≤ maxTup)
    {F : CSP Rel ℕ} (hwf : F.WellFormed arity) (w : ℕ → ℚ) :
    let vars := F.flatMap (·.scope)
    let V := vars.length
    let numVars := V * dA + F.length * maxTup
    (∀ ineq ∈ blpBaseHom dA maxTup allRels validTuples F,
      ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤ ineq.bound) ↔
      ((∀ col ≤ numVars, 0 ≤ w col) ∧
       (∀ u < V, ∑ a ∈ Finset.range dA, w (u * dA + a) = w numVars) ∧
       (∀ (ci : ℕ) (hci : ci < F.length),
         let c := F[ci]'hci
         (∑ ti ∈ Finset.range (validTuples c.rel).length, w (V * dA + ci * maxTup + ti) =
           w numVars) ∧
         (∀ ti, (validTuples c.rel).length ≤ ti → ti < maxTup →
           w (V * dA + ci * maxTup + ti) ≤ 0) ∧
         (∀ (j : Fin (arity c.rel)) (a : Fin dA),
           let u := blpFirstIdx vars (c.scope.getD j.1 0)
           ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti) =
             w (u * dA + a.1)))) := by
  dsimp only
  set vars := F.flatMap (·.scope)
  set V := vars.length
  set numVars := V * dA + F.length * maxTup
  have hu_lt : ∀ (ci : ℕ) (hci : ci < F.length) (j : Fin (arity (F[ci]'hci).rel)),
      blpFirstIdx vars ((F[ci]'hci).scope.getD j.1 0) < V := by
    intro ci hci j
    have hclen : (F[ci]'hci).scope.length = arity (F[ci]'hci).rel :=
      hwf _ (List.getElem_mem hci)
    have hjlt : j.1 < (F[ci]'hci).scope.length := hclen.symm ▸ j.2
    have hmem : (F[ci]'hci).scope.getD j.1 0 ∈ vars := by
      rw [List.getD_eq_getElem _ 0 hjlt]
      exact List.mem_flatMap.2 ⟨F[ci]'hci, List.getElem_mem hci, List.getElem_mem hjlt⟩
    exact (blpFirstIdx_spec hmem).1
  have h1_iff : (∀ ineq ∈ (List.range (numVars + 1)).map
        (fun col ↦ unitNegIneq (numVars + 1) col 0),
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤ ineq.bound) ↔
      ∀ col ≤ numVars, 0 ≤ w col := by
    simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro h col hcol
      have hlt : col < numVars + 1 := by omega
      simpa using (sum_unitNegIneq_iff hlt (b := 0) (x := w)).1 (h col hlt)
    · intro h col hlt
      simpa using (sum_unitNegIneq_iff hlt (b := 0) (x := w)).2 (by simpa using h col (by omega))
  have h2_iff : (∀ ineq ∈ (List.range V).flatMap (fun u ↦
        eqZeroPair ((List.range (numVars + 1)).map (varSimplexCoeff dA numVars u))),
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤ ineq.bound) ↔
      ∀ u < V, ∑ a ∈ Finset.range dA, w (u * dA + a) = w numVars := by
    simp only [List.mem_flatMap, List.mem_range]
    constructor
    · intro h u hu
      have heq := (sum_eqZeroPair_iff (x := w)).1 fun ineq hi ↦ h ineq ⟨u, hu, hi⟩
      simp only [List.length_map, List.length_range] at heq
      have hrew : ∑ j ∈ Finset.range (numVars + 1),
          ((((List.range (numVars + 1)).map (varSimplexCoeff dA numVars u)).getD j 0 : ℤ) : ℚ) *
            w j =
          (∑ a ∈ Finset.range dA, w (u * dA + a)) - w numVars := by
        rw [← sum_varSimplexCoeff hu (by omega : V * dA ≤ numVars) w]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hj)]
      rw [hrew, sub_eq_zero] at heq
      exact heq
    · intro h ineq ⟨u, hu, hi⟩
      refine (sum_eqZeroPair_iff (x := w)).2 ?_ ineq hi
      simp only [List.length_map, List.length_range]
      have hrew : ∑ j ∈ Finset.range (numVars + 1),
          ((((List.range (numVars + 1)).map (varSimplexCoeff dA numVars u)).getD j 0 : ℤ) : ℚ) *
            w j =
          (∑ a ∈ Finset.range dA, w (u * dA + a)) - w numVars := by
        rw [← sum_varSimplexCoeff hu (by omega : V * dA ≤ numVars) w]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hj)]
      rw [hrew, h u hu, sub_self]
  have h3_iff : (∀ ineq ∈ F.zipIdx.flatMap
        (fun p ↦ blpConstrHom dA maxTup allRels validTuples ((vars, numVars), p)),
        ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤ ineq.bound) ↔
      ∀ (ci : ℕ) (hci : ci < F.length),
        let c := F[ci]'hci
        (∑ ti ∈ Finset.range (validTuples c.rel).length, w (V * dA + ci * maxTup + ti) =
          w numVars) ∧
        (∀ ti, (validTuples c.rel).length ≤ ti → ti < maxTup →
          w (V * dA + ci * maxTup + ti) ≤ 0) ∧
        (∀ (j : Fin (arity c.rel)) (a : Fin dA),
          let u := blpFirstIdx vars (c.scope.getD j.1 0)
          ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti) =
            w (u * dA + a.1)) := by
    have hzip_mem : ∀ (c : Constraint Rel ℕ) (ci : ℕ), (c, ci) ∈ F.zipIdx ↔
        ∃ hci : ci < F.length, c = F[ci]'hci := by
      intro c ci
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, hget⟩
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hget
        obtain ⟨rfl, rfl⟩ := hget
        exact ⟨hi, rfl⟩
      · rintro ⟨hci, rfl⟩
        exact ⟨ci, by simp [hci], by simp⟩
    have hconstr_one : ∀ (ci : ℕ) (hci : ci < F.length),
        let c := F[ci]'hci
        (∀ ineq ∈ blpConstrHom dA maxTup allRels validTuples ((vars, numVars), (c, ci)),
          ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤
            ineq.bound) ↔
        ((∑ ti ∈ Finset.range (validTuples c.rel).length, w (V * dA + ci * maxTup + ti) =
          w numVars) ∧
         (∀ ti, (validTuples c.rel).length ≤ ti → ti < maxTup →
           w (V * dA + ci * maxTup + ti) ≤ 0) ∧
         (∀ (j : Fin (arity c.rel)) (a : Fin dA),
           let u := blpFirstIdx vars (c.scope.getD j.1 0)
           ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti) =
             w (u * dA + a.1))) := by
      intro ci hci
      set c := F[ci]'hci
      have hmem_constr : ∀ ineq : LinearInequality,
          ineq ∈ blpConstrHom dA maxTup allRels validTuples ((vars, numVars), (c, ci)) ↔
            ineq ∈ eqZeroPair ((List.range (numVars + 1)).map
              (constrSimplexCoeff dA maxTup V numVars ci (validTuples c.rel).length)) ∨
            ineq ∈ (((List.range maxTup).filter fun ti ↦ (validTuples c.rel).length ≤ ti).map
              fun ti ↦ unitPosIneq (numVars + 1) (V * dA + ci * maxTup + ti) 0) ∨
            ineq ∈ ((List.finRange (arity c.rel)).flatMap fun j ↦
              (List.finRange dA).flatMap fun a ↦
                eqZeroPair ((List.range (numVars + 1)).map
                  (marginalCoeff dA maxTup V ci (blpFirstIdx vars (c.scope.getD j.1 0))
                    (blpMatchTis validTuples c.rel j a) a.1))) := by
        intro ineq
        simp only [blpConstrHom, List.mem_flatMap]
        constructor
        · rintro ⟨r, _, hr⟩
          by_cases hcr : c.rel = r
          · subst hcr
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_append,
              List.mem_flatMap] at hr
            dsimp only [V]; tauto
          · simp [beq_eq_false_iff_ne.2 hcr] at hr
        · intro h
          refine ⟨c.rel, hall c.rel, ?_⟩
          simp only [beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_flatMap]
          dsimp only [V] at h; tauto
      have hA : (∀ ineq ∈ eqZeroPair ((List.range (numVars + 1)).map
            (constrSimplexCoeff dA maxTup V numVars ci (validTuples c.rel).length)),
            ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤
              ineq.bound) ↔
          ∑ ti ∈ Finset.range (validTuples c.rel).length, w (V * dA + ci * maxTup + ti) =
            w numVars := by
        rw [sum_eqZeroPair_iff]
        simp only [List.length_map, List.length_range]
        have hrew : ∑ j ∈ Finset.range (numVars + 1),
            ((((List.range (numVars + 1)).map (constrSimplexCoeff dA maxTup V numVars ci
              (validTuples c.rel).length)).getD j 0 : ℤ) : ℚ) * w j =
            (∑ ti ∈ Finset.range (validTuples c.rel).length, w (V * dA + ci * maxTup + ti)) -
              w numVars := by
          rw [← sum_constrSimplexCoeff hci (hvalid_le c.rel) rfl w]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hj)]
        rw [hrew, sub_eq_zero]
      have hB : (∀ ineq ∈ (((List.range maxTup).filter fun ti ↦ (validTuples c.rel).length ≤ ti).map
            fun ti ↦ unitPosIneq (numVars + 1) (V * dA + ci * maxTup + ti) 0),
            ∑ j ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD j 0 : ℚ) * w j ≤
              ineq.bound) ↔
          ∀ ti, (validTuples c.rel).length ≤ ti → ti < maxTup →
            w (V * dA + ci * maxTup + ti) ≤ 0 := by
        simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · intro h ti hge hlt
          have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
            Nat.mul_le_mul_right maxTup (by omega)
          rw [Nat.add_mul, one_mul] at hci1
          have hidx : V * dA + ci * maxTup + ti < numVars + 1 := by omega
          simpa using (sum_unitPosIneq_iff hidx (b := 0) (x := w)).1
            (h _ ⟨ti, ⟨hlt, hge⟩, rfl⟩)
        · rintro h ineq ⟨ti, ⟨hlt, hge⟩, rfl⟩
          have hci1 : (ci + 1) * maxTup ≤ F.length * maxTup :=
            Nat.mul_le_mul_right maxTup (by omega)
          rw [Nat.add_mul, one_mul] at hci1
          have hidx : V * dA + ci * maxTup + ti < numVars + 1 := by omega
          simpa using (sum_unitPosIneq_iff hidx (b := 0) (x := w)).2 (h ti hge hlt)
      have hC : (∀ ineq ∈ ((List.finRange (arity c.rel)).flatMap fun j ↦
            (List.finRange dA).flatMap fun a ↦
              eqZeroPair ((List.range (numVars + 1)).map
                (marginalCoeff dA maxTup V ci (blpFirstIdx vars (c.scope.getD j.1 0))
                  (blpMatchTis validTuples c.rel j a) a.1))),
            ∑ k ∈ Finset.range ineq.coeffs.length, (ineq.coeffs.getD k 0 : ℚ) * w k ≤
              ineq.bound) ↔
          ∀ (j : Fin (arity c.rel)) (a : Fin dA),
            ∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti) =
              w (blpFirstIdx vars (c.scope.getD j.1 0) * dA + a.1) := by
        simp only [List.mem_flatMap, List.mem_finRange, true_and]
        constructor
        · intro h j a
          have heq := (sum_eqZeroPair_iff (x := w)).1 fun ineq hi ↦ h ineq ⟨j, a, hi⟩
          simp only [List.length_map, List.length_range] at heq
          have hmatch_lt : ∀ ti ∈ blpMatchTis validTuples c.rel j a, ti < maxTup := fun ti hti ↦
            lt_of_lt_of_le (blpMatchTis_mem_iff validTuples c.rel j a ti |>.1 hti).1
              (hvalid_le c.rel)
          have hrew : ∑ k ∈ Finset.range (numVars + 1),
              ((((List.range (numVars + 1)).map (marginalCoeff dA maxTup V ci
                (blpFirstIdx vars (c.scope.getD j.1 0))
                (blpMatchTis validTuples c.rel j a) a.1)).getD k 0 : ℤ) : ℚ) * w k =
              (∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti)) -
                w (blpFirstIdx vars (c.scope.getD j.1 0) * dA + a.1) := by
            rw [← sum_marginalCoeff (hu_lt ci hci j) a.2 hci rfl hmatch_lt w]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hk)]
          rw [hrew, sub_eq_zero] at heq
          exact heq
        · intro h ineq ⟨j, a, hi⟩
          refine (sum_eqZeroPair_iff (x := w)).2 ?_ ineq hi
          simp only [List.length_map, List.length_range]
          have hmatch_lt : ∀ ti ∈ blpMatchTis validTuples c.rel j a, ti < maxTup := fun ti hti ↦
            lt_of_lt_of_le (blpMatchTis_mem_iff validTuples c.rel j a ti |>.1 hti).1
              (hvalid_le c.rel)
          have hrew : ∑ k ∈ Finset.range (numVars + 1),
              ((((List.range (numVars + 1)).map (marginalCoeff dA maxTup V ci
                (blpFirstIdx vars (c.scope.getD j.1 0))
                (blpMatchTis validTuples c.rel j a) a.1)).getD k 0 : ℤ) : ℚ) * w k =
              (∑ ti ∈ (blpMatchTis validTuples c.rel j a).toFinset, w (V * dA + ci * maxTup + ti)) -
                w (blpFirstIdx vars (c.scope.getD j.1 0) * dA + a.1) := by
            rw [← sum_marginalCoeff (hu_lt ci hci j) a.2 hci rfl hmatch_lt w]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [getD_map_range_blp _ 0 (Finset.mem_range.1 hk)]
          rw [hrew, h j a, sub_self]
      simp_rw [hmem_constr]
      rw [← hA, ← hB, ← hC]
      constructor
      · intro h
        exact ⟨fun i hi ↦ h i (Or.inl hi), fun i hi ↦ h i (Or.inr (Or.inl hi)),
          fun i hi ↦ h i (Or.inr (Or.inr hi))⟩
      · rintro ⟨h1, h2, h3⟩ i (hi | hi | hi)
        · exact h1 i hi
        · exact h2 i hi
        · exact h3 i hi
    constructor
    · intro h ci hci
      exact (hconstr_one ci hci).1 fun ineq hi ↦
        h ineq (List.mem_flatMap.2 ⟨(F[ci]'hci, ci), (hzip_mem _ _).2 ⟨hci, rfl⟩, hi⟩)
    · intro h ineq hineq
      obtain ⟨⟨c, ci⟩, hzip, hi⟩ := List.mem_flatMap.1 hineq
      obtain ⟨hci, rfl⟩ := (hzip_mem c ci).1 hzip
      exact (hconstr_one ci hci).2 (h ci hci) ineq hi
  simp only [blpBaseHom, List.mem_append]
  rw [← h1_iff, ← h2_iff, ← h3_iff]
  constructor
  · intro h
    exact ⟨fun i hi ↦ h i (Or.inl (Or.inl hi)), fun i hi ↦ h i (Or.inl (Or.inr hi)),
      fun i hi ↦ h i (Or.inr hi)⟩
  · rintro ⟨h1, h2, h3⟩ i ((hi | hi) | hi)
    · exact h1 i hi
    · exact h2 i hi
    · exact h3 i hi

end Papers.arxiv_2509_26248
