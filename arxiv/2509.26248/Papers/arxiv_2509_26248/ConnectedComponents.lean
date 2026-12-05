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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# Shared-Symbol Minor Conditions (`GeneralPMC`) and Polytime Connected Components

This module provides two foundational building blocks for the BBKO21 indicator-structure reduction
(`BBKOIndicator.lean`) and the layered Label Cover hardness reduction (`LayeredHardness.lean`):

1. **Shared-symbol minor conditions (`GeneralPMC`)**: identical syntax to `MinorCondition n`,
   interpreted by a single symbol map `ζ` rather than disjoint left/right maps, together with the
   disjoint even/odd reduction `PMC n M ≤_p GeneralPMC n M` and polynomial-time projection/builder
   lemmas for `MinorIdentity n`.
2. **Polynomial-time connected components (`computeReps`)**: given `N` vertices `0, …, N - 1` and
   an undirected edge list `edges : List (ℕ × ℕ)`, `N` rounds of Bellman–Ford min-neighbor
   relaxation compute a representative table in polynomial time, certified by `computeReps_spec`
   and `computableInPolyTime_computeReps`.
-/

public section

namespace Papers.arxiv_2509_26248

open Finset Function
open Cslib.Complexity Turing.MultiTapeTM

/-! ### Polytime accessors and constructors for `MinorIdentity` -/

private theorem polyTime_minorId_toTuple (n : ℕ) :
    ComputableInPolyTime
      (fun idn : MinorIdentity n ↦ (idn.lhs, idn.rhs, idn.lhsAr, idn.rhsAr, idn.mapList))
      (encMinorIdentity n)
      (encPair encUnary (encPair encUnary (encPair encUnary
        (encPair encUnary (encList encUnary))))) :=
  ComputableInPolyTime.of_eq fun idn ↦ (encMinorIdentity_apply n idn).symm

/-- Reading `MinorIdentity.lhs` is computable in polynomial time. -/
theorem polyTime_minorId_lhs {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → MinorIdentity n} (hf : ComputableInPolyTime f encIn (encMinorIdentity n)) :
    ComputableInPolyTime (fun x ↦ (f x).lhs) encIn encUnary :=
  (polyTime_minorId_toTuple n).fst'.comp hf

/-- Reading `MinorIdentity.rhs` is computable in polynomial time. -/
theorem polyTime_minorId_rhs {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → MinorIdentity n} (hf : ComputableInPolyTime f encIn (encMinorIdentity n)) :
    ComputableInPolyTime (fun x ↦ (f x).rhs) encIn encUnary :=
  (polyTime_minorId_toTuple n).snd'.fst'.comp hf

/-- Reading `MinorIdentity.lhsAr` is computable in polynomial time. -/
theorem polyTime_minorId_lhsAr {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → MinorIdentity n} (hf : ComputableInPolyTime f encIn (encMinorIdentity n)) :
    ComputableInPolyTime (fun x ↦ (f x).lhsAr) encIn encUnary :=
  (polyTime_minorId_toTuple n).snd'.snd'.fst'.comp hf

/-- Reading `MinorIdentity.rhsAr` is computable in polynomial time. -/
theorem polyTime_minorId_rhsAr {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → MinorIdentity n} (hf : ComputableInPolyTime f encIn (encMinorIdentity n)) :
    ComputableInPolyTime (fun x ↦ (f x).rhsAr) encIn encUnary :=
  (polyTime_minorId_toTuple n).snd'.snd'.snd'.fst'.comp hf

/-- Reading `MinorIdentity.mapList` is computable in polynomial time. -/
theorem polyTime_minorId_mapList {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {f : γ → MinorIdentity n} (hf : ComputableInPolyTime f encIn (encMinorIdentity n)) :
    ComputableInPolyTime (fun x ↦ (f x).mapList) encIn (encList encUnary) :=
  (polyTime_minorId_toTuple n).snd'.snd'.snd'.snd'.comp hf

/-- Constructing a `MinorIdentity` from polynomial-time components is computable in polynomial
time. -/
theorem polyTime_minorId_mk {γ : Type} {encIn : γ ↪ List Bool} {n : ℕ}
    {lhs rhs lhsAr rhsAr : γ → ℕ} {mapList : γ → List ℕ}
    (hlhs : ComputableInPolyTime lhs encIn encUnary)
    (hrhs : ComputableInPolyTime rhs encIn encUnary)
    (hlhsAr : ComputableInPolyTime lhsAr encIn encUnary)
    (hrhsAr : ComputableInPolyTime rhsAr encIn encUnary)
    (hmap : ComputableInPolyTime mapList encIn (encList encUnary)) :
    ComputableInPolyTime
      (fun x ↦ (⟨lhs x, rhs x, lhsAr x, rhsAr x, mapList x⟩ : MinorIdentity n))
      encIn (encMinorIdentity n) :=
  (hlhs.prod (hrhs.prod (hlhsAr.prod (hrhsAr.prod hmap)))).of_enc_eq fun x ↦
    encMinorIdentity_apply n ⟨lhs x, rhs x, lhsAr x, rhsAr x, mapList x⟩

/-! ### Shared-symbol minor conditions (`GeneralPMC`) -/

/-- Well-formedness of a shared-symbol minor condition: every identity is well-formed and every
symbol appearing on either side has a consistent arity. -/
def GeneralMinorCondition.WellFormed {n : ℕ} (mc : MinorCondition n) : Prop :=
  (∀ e ∈ mc, e.WellFormed) ∧
  (∀ e₁ ∈ mc, ∀ e₂ ∈ mc,
    (e₁.lhs = e₂.lhs → e₁.lhsAr = e₂.lhsAr) ∧
    (e₁.rhs = e₂.rhs → e₁.rhsAr = e₂.rhsAr) ∧
    (e₁.lhs = e₂.rhs → e₁.lhsAr = e₂.rhsAr))

/-- Characterization of `GeneralMinorCondition.WellFormed`. -/
theorem generalMinorCondition_wellFormed_iff {n : ℕ} {mc : MinorCondition n} :
    GeneralMinorCondition.WellFormed mc ↔
      (∀ e ∈ mc, e.WellFormed) ∧
      (∀ e₁ ∈ mc, ∀ e₂ ∈ mc,
        (e₁.lhs = e₂.lhs → e₁.lhsAr = e₂.lhsAr) ∧
        (e₁.rhs = e₂.rhs → e₁.rhsAr = e₂.rhsAr) ∧
        (e₁.lhs = e₂.rhs → e₁.lhsAr = e₂.rhsAr)) :=
  Iff.rfl

/-- Satisfaction of a shared-symbol minor condition `mc` in a minion `M`: a single symbol map `ζ`
interprets all symbols into `M` and satisfies every minor identity. -/
def GeneralMinorCondition.SatisfiedIn {n : ℕ} {A B : Type*} (M : Minion A B)
    (mc : MinorCondition n) : Prop :=
  GeneralMinorCondition.WellFormed mc ∧
  ∃ ζ : ∀ (_s ar : ℕ), 0 < ar → (Fin ar → A) → B,
    ∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
      ζ e.lhs e.lhsAr hwf.1 ∈ M.ops e.lhsAr ∧
      ζ e.rhs e.rhsAr hwf.2.2.1 ∈ M.ops e.rhsAr ∧
      minor (ζ e.lhs e.lhsAr hwf.1) (e.toMap hwf) = ζ e.rhs e.rhsAr hwf.2.2.1

/-- Characterization of `GeneralMinorCondition.SatisfiedIn`. -/
theorem generalMinorCondition_satisfiedIn_iff {n : ℕ} {A B : Type*} {M : Minion A B}
    {mc : MinorCondition n} :
    GeneralMinorCondition.SatisfiedIn M mc ↔
      GeneralMinorCondition.WellFormed mc ∧
      ∃ ζ : ∀ (_s ar : ℕ), 0 < ar → (Fin ar → A) → B,
        ∀ (e : MinorIdentity n) (_ : e ∈ mc) (hwf : e.WellFormed),
          ζ e.lhs e.lhsAr hwf.1 ∈ M.ops e.lhsAr ∧
          ζ e.rhs e.rhsAr hwf.2.2.1 ∈ M.ops e.rhsAr ∧
          minor (ζ e.lhs e.lhsAr hwf.1) (e.toMap hwf) = ζ e.rhs e.rhsAr hwf.2.2.1 :=
  Iff.rfl

/-- A shared-symbol minor condition is trivial if it is satisfied in the projection minion `P₂`. -/
def GeneralMinorCondition.IsTrivial {n : ℕ} (mc : MinorCondition n) : Prop :=
  GeneralMinorCondition.SatisfiedIn (projMinion Bool) mc

/-- Characterization of `GeneralMinorCondition.IsTrivial`. -/
theorem generalMinorCondition_isTrivial_iff {n : ℕ} {mc : MinorCondition n} :
    GeneralMinorCondition.IsTrivial mc ↔ GeneralMinorCondition.SatisfiedIn (projMinion Bool) mc :=
  Iff.rfl

/-- Every trivial shared-symbol minor condition is satisfied in every nonempty minion. -/
theorem GeneralMinorCondition.SatisfiedIn.of_isTrivial {n : ℕ} {A B : Type*} {M : Minion A B}
    (hM : M.IsNonempty) {mc : MinorCondition n} (htriv : GeneralMinorCondition.IsTrivial mc) :
    GeneralMinorCondition.SatisfiedIn M mc := by
  classical
  rw [minion_isNonempty_iff] at hM
  obtain ⟨h, hh⟩ := hM
  obtain ⟨hwf, ζ, hζ⟩ := htriv
  have hproj_eq : ∀ {m : ℕ} {i j : Fin m},
      (fun x : Fin m → Bool ↦ x i) = (fun x ↦ x j) → i = j := by
    intro m i j heq
    by_contra hne
    have hval := congrFun heq (fun k ↦ decide (k = i))
    simp at hval
    exact hne hval.symm
  let lift : ∀ {m : ℕ}, 0 < m → ((Fin m → Bool) → Bool) → (Fin m → A) → B := fun {m} hm f ↦
    if hf : ∃ i : Fin m, f = fun x ↦ x i then
      minor h (fun _ : Fin 1 ↦ Classical.choose hf)
    else
      minor h (fun _ : Fin 1 ↦ ⟨0, hm⟩)
  have hlift_proj : ∀ {m : ℕ} (hm : 0 < m) (i : Fin m),
      lift hm (fun x : Fin m → Bool ↦ x i) = minor h (fun _ : Fin 1 ↦ i) := by
    intro m hm i
    have hex : ∃ j : Fin m, (fun x : Fin m → Bool ↦ x i) = fun x ↦ x j := ⟨i, rfl⟩
    simp only [lift, dite_eq_left hex]
    rw [(hproj_eq (Classical.choose_spec hex)).symm]
  refine ⟨hwf, fun s ar har ↦ lift har (ζ s ar har), fun e he hewf ↦ ?_⟩
  obtain ⟨hL, hR, hid⟩ := hζ e he hewf
  obtain ⟨i, hi⟩ := mem_projMinion_iff.1 hL
  obtain ⟨j, hj⟩ := mem_projMinion_iff.1 hR
  rw [hi, hj] at hid
  have hpi : e.toMap hewf i = j := hproj_eq hid
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    rw [hi, hlift_proj hewf.1 i]
    exact M.minor_closed Nat.zero_lt_one hewf.1 (fun _ ↦ i) hh
  · dsimp only
    rw [hj, hlift_proj hewf.2.2.1 j]
    exact M.minor_closed Nat.zero_lt_one hewf.2.2.1 (fun _ ↦ j) hh
  · dsimp only
    rw [hi, hj, hlift_proj hewf.1 i, hlift_proj hewf.2.2.1 j]
    funext x
    simp [minor, Function.comp_def, hpi]

/-- The shared-symbol Promise Minor Condition problem `GeneralPMC n M`. -/
def GeneralPMC (n : ℕ) {A B : Type*} (M : Minion A B) (hM : M.IsNonempty) :
    PromiseProblem (MinorCondition n) where
  yes := {mc | GeneralMinorCondition.IsTrivial mc}
  no := {mc | ¬ GeneralMinorCondition.WellFormed mc ∨ ¬ GeneralMinorCondition.SatisfiedIn M mc}
  disjoint := Set.disjoint_left.2 fun mc htriv hno ↦ by
    rcases hno with hwf | hsat
    · exact hwf htriv.1
    · exact hsat (GeneralMinorCondition.SatisfiedIn.of_isTrivial hM htriv)

/-- Characterization of `GeneralPMC` yes-instances. -/
theorem mem_generalPMC_yes_iff {n : ℕ} {A B : Type*} {M : Minion A B} {hM : M.IsNonempty}
    {mc : MinorCondition n} :
    mc ∈ (GeneralPMC n M hM).yes ↔ GeneralMinorCondition.IsTrivial mc :=
  Iff.rfl

/-- Characterization of `GeneralPMC` no-instances. -/
theorem mem_generalPMC_no_iff {n : ℕ} {A B : Type*} {M : Minion A B} {hM : M.IsNonempty}
    {mc : MinorCondition n} :
    mc ∈ (GeneralPMC n M hM).no ↔
      ¬ GeneralMinorCondition.WellFormed mc ∨ ¬ GeneralMinorCondition.SatisfiedIn M mc :=
  Iff.rfl

private def splitMinorId {n : ℕ} (e : MinorIdentity n) : MinorIdentity n :=
  ⟨2 * e.lhs, 2 * e.rhs + 1, e.lhsAr, e.rhsAr, e.mapList⟩

private theorem splitMinorId_wf_iff {n : ℕ} (mc : MinorCondition n) :
    GeneralMinorCondition.WellFormed (mc.map splitMinorId) ↔ mc.WellFormed := by
  rw [generalMinorCondition_wellFormed_iff, minorCondition_wellFormed_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ h1 (splitMinorId e) (List.mem_map_of_mem he),
      fun e₁ he₁ e₂ he₂ heq ↦ (h2 _ (List.mem_map_of_mem he₁) _
        (List.mem_map_of_mem he₂)).1 (by dsimp [splitMinorId]; omega),
      fun e₁ he₁ e₂ he₂ heq ↦ (h2 _ (List.mem_map_of_mem he₁) _
        (List.mem_map_of_mem he₂)).2.1 (by dsimp [splitMinorId]; omega)⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro e' he'
      rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
      exact h1 e he
    · intro e₁' he₁' e₂' he₂'
      rcases List.mem_map.1 he₁' with ⟨e₁, he₁, rfl⟩
      rcases List.mem_map.1 he₂' with ⟨e₂, he₂, rfl⟩
      refine ⟨fun h ↦ h2 e₁ he₁ e₂ he₂ (by dsimp [splitMinorId] at h; omega),
        fun h ↦ h3 e₁ he₁ e₂ he₂ (by dsimp [splitMinorId] at h; omega),
        fun h ↦ by dsimp [splitMinorId] at h; omega⟩

private theorem splitMinorId_sat_iff {n : ℕ} {C D : Type*} (N : Minion C D)
    (mc : MinorCondition n) :
    GeneralMinorCondition.SatisfiedIn N (mc.map splitMinorId) ↔ mc.SatisfiedIn N := by
  rw [generalMinorCondition_satisfiedIn_iff, minorCondition_satisfiedIn_iff, splitMinorId_wf_iff]
  have htoMap : ∀ (e : MinorIdentity n) (hewf : e.WellFormed),
      (splitMinorId e).toMap (show (splitMinorId e).WellFormed from hewf) = e.toMap hewf := by
    intro e hewf
    funext i; ext
    have h1 := minorIdentity_toMap_val (idn := splitMinorId e)
      (show (splitMinorId e).WellFormed from hewf) i
    have h2 := minorIdentity_toMap_val (idn := e) hewf i
    exact h1.trans h2.symm
  constructor
  · rintro ⟨hwf, ζ, hζ⟩
    refine ⟨hwf, fun u ar har ↦ ζ (2 * u) ar har, fun v ar har ↦ ζ (2 * v + 1) ar har,
      ?_, ?_, ?_⟩
    · intro e he hewf
      exact (hζ (splitMinorId e) (List.mem_map_of_mem he) hewf).1
    · intro e he hewf
      exact (hζ (splitMinorId e) (List.mem_map_of_mem he) hewf).2.1
    · intro e he hewf
      have h := (hζ (splitMinorId e) (List.mem_map_of_mem he) hewf).2.2
      rwa [htoMap e hewf] at h
  · rintro ⟨hwf, ζL, ζR, hL, hR, hid⟩
    refine ⟨hwf, fun s ar har ↦ if s % 2 = 0 then ζL (s / 2) ar har else ζR (s / 2) ar har,
      fun e' he' hewf ↦ ?_⟩
    rcases List.mem_map.1 he' with ⟨e, he, rfl⟩
    have h1 : (2 * e.lhs) % 2 = 0 := by omega
    have h2 : (2 * e.lhs) / 2 = e.lhs := by omega
    have h3 : (2 * e.rhs + 1) % 2 ≠ 0 := by omega
    have h4 : (2 * e.rhs + 1) / 2 = e.rhs := by omega
    rw [htoMap e hewf]
    dsimp only [splitMinorId]
    simp only [h1, h2, h3, h4, ite_true, ite_false]
    exact ⟨hL e he hewf, hR e he hewf, hid e he hewf⟩

/-- `PMC n M ≤_p GeneralPMC n M` via disjoint even/odd symbol numbering (`lhs ↦ 2·lhs`,
`rhs ↦ 2·rhs + 1`). -/
theorem polyTimeReducible_pmc_generalPMC (n : ℕ) {A B : Type*} (M : Minion A B)
    (hM : M.IsNonempty) :
    PromiseProblem.PolyTimeReducible (encMinorCondition n) (encMinorCondition n)
      (PMC n M hM) (GeneralPMC n M hM) := by
  have hcomp : ComputableInPolyTime (List.map (splitMinorId (n := n)))
      (encMinorCondition n) (encMinorCondition n) := by
    rw [encMinorCondition_eq]
    have hsplit : ComputableInPolyTime (splitMinorId (n := n))
        (encMinorIdentity n) (encMinorIdentity n) := by
      refine polyTime_minorId_mk ?_ ?_ (polyTime_minorId_lhsAr ComputableInPolyTime.id')
        (polyTime_minorId_rhsAr ComputableInPolyTime.id')
        (polyTime_minorId_mapList ComputableInPolyTime.id')
      · exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
          (polyTime_minorId_lhs ComputableInPolyTime.id')
      · exact ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
            (polyTime_minorId_rhs ComputableInPolyTime.id'))
          (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.mapWith (hsplit.comp (ComputableInPolyTime.snd encBool _))
      (ComputableInPolyTime.const true) ComputableInPolyTime.id'
  refine ⟨List.map splitMinorId, hcomp, fun mc hmc ↦ ?_, fun mc hmc ↦ ?_⟩
  · rw [mem_generalPMC_yes_iff, generalMinorCondition_isTrivial_iff, splitMinorId_sat_iff]
    rw [mem_pmc_yes_iff, minorCondition_isTrivial_iff] at hmc
    exact hmc
  · rw [mem_generalPMC_no_iff, splitMinorId_wf_iff, splitMinorId_sat_iff]
    rw [mem_pmc_no_iff] at hmc
    exact hmc

/-! ### Polynomial-time connected components via Bellman–Ford min-neighbor relaxation -/

private lemma getElem_eq_of_eq {α : Type*} (l : List α) {i j : ℕ} (h : i = j)
    (hi : i < l.length) (hj : j < l.length) : l[i] = l[j] := by
  subst h; rfl

private lemma list_getD_of_lt {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]

private lemma list_getD_of_ge {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

/-- One min-neighbor relaxation step across a single undirected edge `e = (u, v)`. -/
def relaxEdge (rep : List ℕ) (e : ℕ × ℕ) : List ℕ :=
  let a := rep.getD e.1 e.1
  let b := rep.getD e.2 e.2
  let m := min a b
  (rep.set e.1 m).set e.2 m

/-- One full relaxation sweep across all edges. -/
def relaxStep (edges : List (ℕ × ℕ)) (rep : List ℕ) : List ℕ :=
  edges.foldl relaxEdge rep

/-- Connected-component representative table on `0, ..., N - 1` computed by `N` relaxation sweeps
from `List.range N`. -/
def computeReps (N : ℕ) (edges : List (ℕ × ℕ)) : List ℕ :=
  (relaxStep edges)^[N] (List.range N)

private theorem length_relaxEdge (rep : List ℕ) (e : ℕ × ℕ) :
    (relaxEdge rep e).length = rep.length := by
  simp [relaxEdge]

private theorem getD_relaxEdge_le (rep : List ℕ) (e : ℕ × ℕ) (i : ℕ)
    (hi : i < rep.length) :
    (relaxEdge rep e).getD i i ≤ rep.getD i i := by
  unfold relaxEdge
  dsimp only
  rw [list_getD_of_lt _ _ _ (by simp [hi]), list_getD_of_lt _ _ _ hi]
  by_cases h2 : e.2 = i
  · subst h2
    rw [List.getElem_set_self (by simp [hi]), list_getD_of_lt _ _ _ hi]
    exact min_le_right _ _
  · rw [List.getElem_set_ne (by omega)]
    by_cases h1 : e.1 = i
    · subst h1
      rw [List.getElem_set_self (by simp [hi]), list_getD_of_lt _ _ _ hi]
      exact min_le_left _ _
    · rw [List.getElem_set_ne (by omega)]

private theorem getD_relaxEdge_fst_le (rep : List ℕ) (e : ℕ × ℕ)
    (h1 : e.1 < rep.length) :
    (relaxEdge rep e).getD e.1 e.1 ≤ min (rep.getD e.1 e.1) (rep.getD e.2 e.2) := by
  unfold relaxEdge
  dsimp only
  rw [list_getD_of_lt _ _ _ (by simp [h1])]
  by_cases heq : e.2 = e.1
  · rw [heq, List.getElem_set_self (by simp [h1])]
  · rw [List.getElem_set_ne (by omega), List.getElem_set_self (by simp [h1])]

private theorem getD_relaxEdge_snd_le (rep : List ℕ) (e : ℕ × ℕ)
    (h2 : e.2 < rep.length) :
    (relaxEdge rep e).getD e.2 e.2 ≤ min (rep.getD e.1 e.1) (rep.getD e.2 e.2) := by
  unfold relaxEdge
  dsimp only
  rw [list_getD_of_lt _ _ _ (by simp [h2]), List.getElem_set_self (by simp [h2])]

private theorem length_relaxStep (edges : List (ℕ × ℕ)) (rep : List ℕ) :
    (relaxStep edges rep).length = rep.length := by
  unfold relaxStep
  induction edges generalizing rep with
  | nil => rfl
  | cons e es ih => simp only [List.foldl_cons, ih, length_relaxEdge]

private theorem getD_relaxStep_le (edges : List (ℕ × ℕ)) (rep : List ℕ) (i : ℕ)
    (hi : i < rep.length) :
    (relaxStep edges rep).getD i i ≤ rep.getD i i := by
  unfold relaxStep
  induction edges generalizing rep with
  | nil => exact le_rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hi' : i < (relaxEdge rep e).length := by rwa [length_relaxEdge]
    exact (ih (relaxEdge rep e) hi').trans (getD_relaxEdge_le rep e i hi)

private theorem getD_relaxStep_mem_edges (edges : List (ℕ × ℕ)) (rep : List ℕ)
    (hbd : ∀ e ∈ edges, e.1 < rep.length ∧ e.2 < rep.length)
    {u v : ℕ} (huv : (u, v) ∈ edges) :
    (relaxStep edges rep).getD u u ≤ rep.getD v v ∧
    (relaxStep edges rep).getD v v ≤ rep.getD u u := by
  unfold relaxStep
  induction edges generalizing rep with
  | nil => simp at huv
  | cons e es ih =>
    simp only [List.foldl_cons]
    have hbd_es : ∀ e' ∈ es,
        e'.1 < (relaxEdge rep e).length ∧ e'.2 < (relaxEdge rep e).length := by
      intro e' he'
      rw [length_relaxEdge]
      exact hbd e' (List.mem_cons_of_mem e he')
    rcases List.mem_cons.1 huv with rfl | hmem
    · have hu : u < rep.length := (hbd (u, v) List.mem_cons_self).1
      have hv : v < rep.length := (hbd (u, v) List.mem_cons_self).2
      have hu' : u < (relaxEdge rep (u, v)).length := by rwa [length_relaxEdge]
      have hv' : v < (relaxEdge rep (u, v)).length := by rwa [length_relaxEdge]
      constructor
      · exact (getD_relaxStep_le es _ u hu').trans
          ((getD_relaxEdge_fst_le rep (u, v) hu).trans (min_le_right _ _))
      · exact (getD_relaxStep_le es _ v hv').trans
          ((getD_relaxEdge_snd_le rep (u, v) hv).trans (min_le_left _ _))
    · have hu : u < rep.length := (hbd (u, v) (List.mem_cons_of_mem e hmem)).1
      have hv : v < rep.length := (hbd (u, v) (List.mem_cons_of_mem e hmem)).2
      obtain ⟨h1, h2⟩ := ih (relaxEdge rep e) hbd_es hmem
      exact ⟨h1.trans (getD_relaxEdge_le rep e v hv), h2.trans (getD_relaxEdge_le rep e u hu)⟩

private theorem relaxEdge_preserves_reach (edges : List (ℕ × ℕ)) (rep : List ℕ)
    {e : ℕ × ℕ} (he : e ∈ edges)
    (hreach : ∀ i < rep.length, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i (rep.getD i i)) :
    ∀ i < (relaxEdge rep e).length,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i ((relaxEdge rep e).getD i i) := by
  intro i hi
  rw [length_relaxEdge] at hi
  unfold relaxEdge
  dsimp only
  rw [list_getD_of_lt _ _ _ (by simp [hi])]
  have hm_reach : ∀ x, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) x e.1 →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) x e.2 →
      e.1 < rep.length → e.2 < rep.length →
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) x
        (min (rep.getD e.1 e.1) (rep.getD e.2 e.2)) := by
    intro x hx1 hx2 h1 h2
    rcases min_cases (rep.getD e.1 e.1) (rep.getD e.2 e.2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rw [hm]; exact Relation.EqvGen.trans _ _ _ hx1 (hreach e.1 h1)
    · rw [hm]; exact Relation.EqvGen.trans _ _ _ hx2 (hreach e.2 h2)
  by_cases h2 : e.2 = i
  · subst h2
    rw [List.getElem_set_self (by simp [hi])]
    by_cases h1 : e.1 < rep.length
    · exact hm_reach e.2 (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ he))
        (Relation.EqvGen.refl _) h1 hi
    · have hget1 : rep.getD e.1 e.1 = e.1 := list_getD_of_ge rep e.1 e.1 (by omega)
      rcases min_cases (rep.getD e.1 e.1) (rep.getD e.2 e.2) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm, hget1]; exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ he)
      · rw [hm]; exact hreach e.2 hi
  · rw [List.getElem_set_ne (by omega)]
    by_cases h1 : e.1 = i
    · subst h1
      rw [List.getElem_set_self (by simp [hi])]
      by_cases h2lt : e.2 < rep.length
      · exact hm_reach e.1 (Relation.EqvGen.refl _) (Relation.EqvGen.rel _ _ he) hi h2lt
      · have hget2 : rep.getD e.2 e.2 = e.2 := list_getD_of_ge rep e.2 e.2 (by omega)
        rcases min_cases (rep.getD e.1 e.1) (rep.getD e.2 e.2) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact hreach e.1 hi
        · rw [hm, hget2]; exact Relation.EqvGen.rel _ _ he
    · rw [List.getElem_set_ne (by omega)]
      have hri := hreach i hi
      rwa [list_getD_of_lt _ _ _ hi] at hri

private theorem relaxEdge_lt (rep : List ℕ) (e : ℕ × ℕ) (N : ℕ)
    (hlen : rep.length = N) (hbd : e.1 < N ∧ e.2 < N)
    (hlt : ∀ x ∈ rep, x < N) :
    ∀ x ∈ relaxEdge rep e, x < N := by
  have ha : rep.getD e.1 e.1 < N := by
    rw [list_getD_of_lt _ _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  have hm : min (rep.getD e.1 e.1) (rep.getD e.2 e.2) < N := lt_of_le_of_lt (min_le_left _ _) ha
  intro x hx
  unfold relaxEdge at hx
  dsimp only at hx
  rcases List.mem_or_eq_of_mem_set hx with hx1 | rfl
  · rcases List.mem_or_eq_of_mem_set hx1 with hx2 | rfl
    · exact hlt x hx2
    · exact hm
  · exact hm

private theorem relaxStep_lt (edges : List (ℕ × ℕ)) (rep : List ℕ) (N : ℕ)
    (hlen : rep.length = N) (hbd : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    (hlt : ∀ x ∈ rep, x < N) :
    ∀ x ∈ relaxStep edges rep, x < N := by
  unfold relaxStep
  induction edges generalizing rep with
  | nil => exact hlt
  | cons e es ih =>
    simp only [List.foldl_cons]
    refine ih (relaxEdge rep e) ?_ (fun e' he' ↦ hbd e' (List.mem_cons_of_mem e he')) ?_
    · rw [length_relaxEdge, hlen]
    · exact relaxEdge_lt rep e N hlen (hbd e List.mem_cons_self) hlt

private theorem relaxStep_reach (edges : List (ℕ × ℕ)) (rep : List ℕ)
    (hreach : ∀ i < rep.length, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i (rep.getD i i)) :
    ∀ i < (relaxStep edges rep).length,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i ((relaxStep edges rep).getD i i) := by
  have haux : ∀ (es : List (ℕ × ℕ)) (r : List ℕ),
      (∀ e ∈ es, e ∈ edges) →
      (∀ i < r.length, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i (r.getD i i)) →
      ∀ i < (es.foldl relaxEdge r).length,
        Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i ((es.foldl relaxEdge r).getD i i) := by
    intro es
    induction es with
    | nil => intro r _ hr; exact hr
    | cons e es ih =>
      intro r hsub hr
      simp only [List.foldl_cons]
      refine ih (relaxEdge r e) (fun e' he' ↦ hsub e' (List.mem_cons_of_mem e he')) ?_
      exact relaxEdge_preserves_reach edges r (hsub e List.mem_cons_self) hr
  exact haux edges rep (fun _ h ↦ h) hreach

private theorem length_iter_relaxStep (edges : List (ℕ × ℕ)) (N k : ℕ) :
    ((relaxStep edges)^[k] (List.range N)).length = N := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', length_relaxStep, ih]

private theorem iter_relaxStep_lt (edges : List (ℕ × ℕ)) (N : ℕ)
    (hbd : ∀ e ∈ edges, e.1 < N ∧ e.2 < N) (k : ℕ) :
    ∀ x ∈ (relaxStep edges)^[k] (List.range N), x < N := by
  induction k with
  | zero => intro x hx; simpa [List.mem_range] using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact relaxStep_lt edges _ N (length_iter_relaxStep edges N k) hbd ih

private theorem iter_relaxStep_mono (edges : List (ℕ × ℕ)) (N : ℕ) (k₁ k₂ : ℕ) (hle : k₁ ≤ k₂)
    (i : ℕ) (hi : i < N) :
    ((relaxStep edges)^[k₂] (List.range N)).getD i i ≤
      ((relaxStep edges)^[k₁] (List.range N)).getD i i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    refine (getD_relaxStep_le edges _ i ?_).trans ih
    rw [length_iter_relaxStep]; exact hi

private theorem iter_relaxStep_reach (edges : List (ℕ × ℕ)) (N k : ℕ) :
    ∀ i < N, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) i
      (((relaxStep edges)^[k] (List.range N)).getD i i) := by
  induction k with
  | zero =>
    intro i hi
    simp only [Function.iterate_zero_apply]
    rw [list_getD_of_lt _ _ _ (by simp [hi]), List.getElem_range]
    exact Relation.EqvGen.refl i
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    have h := relaxStep_reach edges ((relaxStep edges)^[k] (List.range N))
      (fun j hj ↦ ih j (by rwa [length_iter_relaxStep] at hj))
    exact h i (by rw [length_relaxStep, length_iter_relaxStep]; exact hi)

private theorem eqvGen_lt_of_lt {edges : List (ℕ × ℕ)} {N : ℕ}
    (hbd : ∀ e ∈ edges, e.1 < N ∧ e.2 < N) {a b : ℕ}
    (h : Relation.EqvGen (fun x y ↦ (x, y) ∈ edges) a b) :
    (a < N → b < N) ∧ (b < N → a < N) := by
  induction h with
  | rel x y hxy => exact ⟨fun _ ↦ (hbd (x, y) hxy).2, fun _ ↦ (hbd (x, y) hxy).1⟩
  | refl => exact ⟨id, id⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih1 ih2 => exact ⟨fun ha ↦ ih2.1 (ih1.1 ha), fun hc ↦ ih1.2 (ih2.2 hc)⟩

/-- Existence of a simple (hence length `≤ N`) undirected path inside `{0, ..., N - 1}` between
equivalent vertices yields `(computeReps N edges).getD u u ≤ v`. -/
private theorem eqvGen_le_iter_relaxStep (edges : List (ℕ × ℕ)) (N : ℕ)
    (hbd : ∀ e ∈ edges, e.1 < N ∧ e.2 < N)
    {u v : ℕ} (hu : u < N) (hv : v < N)
    (hreach : Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) u v) :
    (computeReps N edges).getD u u ≤ v := by
  have hex_path : ∃ p : List ℕ, p.head? = some u ∧ p.getLast? = some v ∧
      (∀ x ∈ p, x < N) ∧
      (∀ i (hi : i + 1 < p.length), (p[i], p[i + 1]) ∈ edges ∨ (p[i + 1], p[i]) ∈ edges) := by
    induction hreach with
    | rel a b hab =>
      refine ⟨[a, b], rfl, rfl, fun x hx ↦ ?_, fun i hi ↦ ?_⟩
      · rcases List.mem_cons.1 hx with hxa | hx
        · rw [hxa]; exact (hbd (a, b) hab).1
        · rcases List.mem_singleton.1 hx with hxb; rw [hxb]; exact (hbd (a, b) hab).2
      · have hi0 : i = 0 := by simp at hi; omega
        subst hi0; left; exact hab
    | refl a =>
      exact ⟨[a], rfl, rfl, fun x hx ↦ by rcases List.mem_singleton.1 hx with rfl; exact hu,
        fun i hi ↦ by simp at hi⟩
    | symm a b _ ih =>
      obtain ⟨p, hhd, hlast, hlt, hadj⟩ := ih hv hu
      refine ⟨p.reverse, by simp [List.head?_reverse, hlast], by simp [List.getLast?_reverse, hhd],
        fun x hx ↦ hlt x (List.mem_reverse.1 hx), fun i hi ↦ ?_⟩
      simp only [List.length_reverse] at hi
      have hidx : p.length - 1 - (i + 1) + 1 = p.length - 1 - i := by omega
      have h1 := hadj (p.length - 1 - (i + 1)) (by omega)
      simp only [List.getElem_reverse]
      have heq : p[p.length - 1 - (i + 1) + 1]'(by omega) = p[p.length - 1 - i]'(by omega) :=
        getElem_eq_of_eq p hidx _ _
      rw [heq] at h1
      exact h1.symm
    | trans a b c hab _ ih1 ih2 =>
      have hb : b < N := (eqvGen_lt_of_lt hbd hab).1 hu
      obtain ⟨p1, hhd1, hlast1, hlt1, hadj1⟩ := ih1 hu hb
      obtain ⟨p2, hhd2, hlast2, hlt2, hadj2⟩ := ih2 hb hv
      cases p2 with
      | nil => simp at hhd2
      | cons b' t2 =>
        simp only [List.head?_cons, Option.some.injEq] at hhd2
        subst hhd2
        have hp1_ne : p1 ≠ [] := by intro h; simp [h] at hhd1
        refine ⟨p1 ++ t2, by rw [List.head?_append_of_ne_nil _ hp1_ne, hhd1], ?_,
          fun x hx ↦ by
            rcases List.mem_append.1 hx with h1 | h2
            · exact hlt1 x h1
            · exact hlt2 x (List.mem_cons_of_mem _ h2),
          fun i hi ↦ ?_⟩
        · cases t2 with
          | nil => simpa [List.getLast?_singleton] using hlast1.trans (by simpa using hlast2)
          | cons y ys =>
            rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            simpa using hlast2
        · by_cases hi1 : i + 1 < p1.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hi1]
            exact hadj1 i hi1
          · by_cases hi2 : i + 1 = p1.length
            · have hi_eq : i = p1.length - 1 := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              have hp1_last : p1[i]'(by omega) = b' := by
                rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
                  Option.some.injEq] at hlast1
                exact (getElem_eq_of_eq p1 hi_eq _ _).trans hlast1
              have ht2_0 : t2[i + 1 - p1.length]'(by simp at hi; omega) =
                  t2[0]'(by simp at hi; omega) :=
                getElem_eq_of_eq t2 (by omega) _ _
              rw [hp1_last, ht2_0]
              have h0 := hadj2 0 (by simp only [List.length_cons]; simp at hi; omega)
              simpa using h0
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              have hlt' : (i - p1.length + 1) + 1 < (b' :: t2).length := by
                simp only [List.length_append] at hi; simp only [List.length_cons]; omega
              have hstep := hadj2 (i - p1.length + 1) hlt'
              have heq1 : t2[i + 1 - p1.length]'(by simp at hi; omega) =
                  t2[i - p1.length + 1]'(by simp at hi; omega) :=
                getElem_eq_of_eq t2 (by omega) _ _
              rw [heq1]
              simpa using hstep
  classical
  let P : ℕ → Prop := fun L ↦ ∃ p : List ℕ, p.length = L ∧ p.head? = some u ∧
    p.getLast? = some v ∧ (∀ x ∈ p, x < N) ∧
    (∀ i (hi : i + 1 < p.length), (p[i], p[i + 1]) ∈ edges ∨ (p[i + 1], p[i]) ∈ edges)
  have hexL : ∃ L, P L := by
    obtain ⟨p, h1, h2, h3, h4⟩ := hex_path
    exact ⟨p.length, p, rfl, h1, h2, h3, h4⟩
  let Lmin := Nat.find hexL
  obtain ⟨p, hpL, hhd, hlast, hlt, hadj⟩ := Nat.find_spec hexL
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    ext
    dsimp only at hij ⊢
    by_contra hne
    wlog hlt_ij : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne) (by omega)
    let q := p.take (i + 1) ++ p.drop (j + 1)
    have hq_len : q.length < Lmin := by
      have hp_eq : p.length = Lmin := hpL
      simp only [q, List.length_append, List.length_take, List.length_drop]
      omega
    have hq_hd : q.head? = some u := by
      have hne1 : p.take (i + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      rw [List.head?_append_of_ne_nil _ hne1, List.head?_take]
      simpa [show i + 1 ≠ 0 by omega] using hhd
    have hq_last : q.getLast? = some v := by
      by_cases hj1 : j + 1 < p.length
      · have hne2 : p.drop (j + 1) ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
        rw [List.getLast?_append_of_ne_nil _ hne2, List.getLast?_drop]
        simpa [show ¬ p.length ≤ j + 1 by omega] using hlast
      · have hj_last : j = p.length - 1 := by omega
        have hdrop : p.drop (j + 1) = [] := List.drop_eq_nil_iff.2 (by omega)
        simp only [q, hdrop, List.append_nil]
        rw [List.getLast?_eq_getElem?, List.length_take, Nat.min_eq_left (by omega)]
        rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_take]
        have hlast' := hlast
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast'
        have hpj : p[p.length - 1]'(by omega) = p[j]'hj := getElem_eq_of_eq p hj_last.symm _ _
        have hpi : p[i + 1 - 1]'(by omega) = p[i]'hi := getElem_eq_of_eq p (by omega) _ _
        rw [hpi, hij, ← hpj]
        exact hlast'
    have hq_lt : ∀ x ∈ q, x < N := fun x hx ↦ by
      rcases List.mem_append.1 hx with h1 | h2
      · exact hlt x (List.mem_of_mem_take h1)
      · exact hlt x (List.mem_of_mem_drop h2)
    have hq_adj : ∀ k (hk : k + 1 < q.length),
        (q[k], q[k + 1]) ∈ edges ∨ (q[k + 1], q[k]) ∈ edges := by
      intro k hk
      have hlen1 : (p.take (i + 1)).length = i + 1 := by simp; omega
      by_cases hk1 : k + 1 < i + 1
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_take]
        exact hadj k (by omega)
      · by_cases hk2 : k = i
        · subst hk2
          rw [List.getElem_append_left (by omega), List.getElem_take,
            List.getElem_append_right (by omega), List.getElem_drop]
          have h0 : p[j + 1 + (k + 1 - (p.take (k + 1)).length)]'(by
              simp only [q, List.length_append, hlen1, List.length_drop] at hk; omega) =
              p[j + 1]'(by
                simp only [q, List.length_append, hlen1, List.length_drop] at hk; omega) :=
            getElem_eq_of_eq p (by omega) _ _
          rw [hij, h0]
          exact hadj j (by simp only [q, List.length_append, hlen1, List.length_drop] at hk; omega)
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
            List.getElem_drop, List.getElem_drop]
          have hlt_a : j + 1 + (k - (i + 1)) + 1 < p.length := by
            simp only [q, List.length_append, hlen1, List.length_drop] at hk; omega
          have h1 : p[j + 1 + (k - (p.take (i + 1)).length)]'(by omega) =
              p[j + 1 + (k - (i + 1))]'(by omega) := getElem_eq_of_eq p (by omega) _ _
          have h2 : p[j + 1 + (k + 1 - (p.take (i + 1)).length)]'(by omega) =
              p[j + 1 + (k - (i + 1)) + 1]'hlt_a := getElem_eq_of_eq p (by omega) _ _
          rw [h1, h2]
          exact hadj (j + 1 + (k - (i + 1))) hlt_a
    exact Nat.find_min hexL hq_len ⟨q, rfl, hq_hd, hq_last, hq_lt, hq_adj⟩
  have hp_le_N : p.length ≤ N := by
    have hsub : p.toFinset ⊆ Finset.range N := by
      intro x hx; exact Finset.mem_range.2 (hlt x (List.mem_toFinset.1 hx))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnodup, Finset.card_range] at hcard
    exact hcard
  have hstep : ∀ d (hd : d < p.length),
      ((relaxStep edges)^[d] (List.range N)).getD (p[p.length - 1 - d]'(by omega))
        (p[p.length - 1 - d]'(by omega)) ≤ v := by
    intro d
    induction d with
    | zero =>
      intro hd
      simp only [Function.iterate_zero_apply, Nat.sub_zero]
      have hlast' := hlast
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega),
        Option.some.injEq] at hlast'
      rw [hlast', list_getD_of_lt _ _ _ (by simp [hv]), List.getElem_range]
    | succ d ih =>
      intro hd
      rw [Function.iterate_succ_apply']
      let a := p[p.length - 1 - (d + 1)]'(by omega)
      let b := p[p.length - 1 - d]'(by omega)
      have hab : (a, b) ∈ edges ∨ (b, a) ∈ edges := by
        have h1 := hadj (p.length - 1 - (d + 1)) (by omega)
        have heq : p[p.length - 1 - (d + 1) + 1]'(by omega) = b :=
          getElem_eq_of_eq p (by omega) _ _
        rw [heq] at h1
        exact h1
      have hbd' : ∀ e ∈ edges,
          e.1 < ((relaxStep edges)^[d] (List.range N)).length ∧
          e.2 < ((relaxStep edges)^[d] (List.range N)).length := by
        intro e he; rw [length_iter_relaxStep]; exact hbd e he
      have hle : (relaxStep edges ((relaxStep edges)^[d] (List.range N))).getD a a ≤
          ((relaxStep edges)^[d] (List.range N)).getD b b := by
        rcases hab with h1 | h2
        · exact (getD_relaxStep_mem_edges edges _ hbd' h1).1
        · exact (getD_relaxStep_mem_edges edges _ hbd' h2).2
      exact hle.trans (ih (by omega))
  have hp_pos : 0 < p.length := by
    cases p with
    | nil => simp at hhd
    | cons _ _ => simp
  have hu_eq : p[p.length - 1 - (p.length - 1)]'(by omega) = u := by
    have h0 : p[p.length - 1 - (p.length - 1)]'(by omega) = p[0]'hp_pos :=
      getElem_eq_of_eq p (by omega) _ _
    rw [h0]
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hp_pos, Option.some.injEq] at hhd
    exact hhd
  have h1 := hstep (p.length - 1) (by omega)
  rw [hu_eq] at h1
  exact (iter_relaxStep_mono edges N (p.length - 1) N (by omega) u hu).trans h1

/-- Soundness and completeness properties of `computeReps N edges` when all edge endpoints are
below `N`. -/
theorem computeReps_spec (N : ℕ) (edges : List (ℕ × ℕ))
    (hbd : ∀ e ∈ edges, e.1 < N ∧ e.2 < N) :
    (computeReps N edges).length = N ∧
    (∀ u < N, (computeReps N edges).getD u 0 < N) ∧
    (∀ u < N, Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) u ((computeReps N edges).getD u 0)) ∧
    (∀ e ∈ edges, (computeReps N edges).getD e.1 0 = (computeReps N edges).getD e.2 0) := by
  have hlen : (computeReps N edges).length = N := length_iter_relaxStep edges N N
  have hgetD : ∀ u < N, (computeReps N edges).getD u 0 = (computeReps N edges).getD u u := by
    intro u hu
    rw [list_getD_of_lt _ _ _ (by omega), list_getD_of_lt _ _ _ (by omega)]
  have hlt : ∀ u < N, (computeReps N edges).getD u 0 < N := by
    intro u hu
    rw [list_getD_of_lt _ _ _ (by omega)]
    exact iter_relaxStep_lt edges N hbd N _ (List.getElem_mem _)
  have hreach : ∀ u < N,
      Relation.EqvGen (fun a b ↦ (a, b) ∈ edges) u ((computeReps N edges).getD u 0) := by
    intro u hu
    rw [hgetD u hu]
    exact iter_relaxStep_reach edges N N u hu
  refine ⟨hlen, hlt, hreach, fun e he ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hbd e he
  rw [hgetD e.1 h1, hgetD e.2 h2]
  have hr1 := iter_relaxStep_reach edges N N e.1 h1
  have hr2 := iter_relaxStep_reach edges N N e.2 h2
  have hle1 : (computeReps N edges).getD e.1 e.1 ≤ (computeReps N edges).getD e.2 e.2 :=
    eqvGen_le_iter_relaxStep edges N hbd h1 (by rw [← hgetD e.2 h2]; exact hlt e.2 h2)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ he) hr2)
  have hle2 : (computeReps N edges).getD e.2 e.2 ≤ (computeReps N edges).getD e.1 e.1 :=
    eqvGen_le_iter_relaxStep edges N hbd h2 (by rw [← hgetD e.1 h1]; exact hlt e.1 h1)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ he)) hr1)
  omega

/-- `computeReps` is computable in polynomial time whenever all edge endpoints are below `N`. -/
theorem computableInPolyTime_computeReps {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {edges : γ → List (ℕ × ℕ)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hedges : ComputableInPolyTime edges encIn (encList (encPair encUnary encUnary)))
    (hbd : ∀ x, ∀ e ∈ edges x, e.1 < N x ∧ e.2 < N x) :
    ComputableInPolyTime (fun x ↦ computeReps (N x) (edges x)) encIn (encList encUnary) := by
  have hrelaxEdge : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × ℕ) ↦ relaxEdge p.1 p.2)
      (encPair (encList encUnary) (encPair encUnary encUnary)) (encList encUnary) := by
    have heq : (fun p : List ℕ × (ℕ × ℕ) ↦ relaxEdge p.1 p.2) = fun p ↦
        let a := if p.2.1 < p.1.length then p.1.getD p.2.1 0 else p.2.1
        let b := if p.2.2 < p.1.length then p.1.getD p.2.2 0 else p.2.2
        let m := min a b
        (p.1.set p.2.1 m).set p.2.2 m := by
      funext ⟨rep, e⟩
      simp only [relaxEdge]
      have hget : ∀ k, rep.getD k k = if k < rep.length then rep.getD k 0 else k := by
        intro k
        by_cases hk : k < rep.length
        · simp [hk]
        · simp [hk]
      simp only [hget]
    rw [heq]
    let encE := encPair (encList encUnary) (encPair encUnary encUnary)
    have hrep_p : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) ↦ p.1) encE (encList encUnary) :=
      ComputableInPolyTime.fst _ _
    have hlen_p : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) ↦ p.1.length) encE encUnary := by
      fun_prop
    have he1_p : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) ↦ p.2.1) encE encUnary :=
      (ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)).fst'
    have he2_p : ComputableInPolyTime (fun p : List ℕ × (ℕ × ℕ) ↦ p.2.2) encE encUnary :=
      (ComputableInPolyTime.snd (encList encUnary) (encPair encUnary encUnary)).snd'
    have ha : ComputableInPolyTime
        (fun p : List ℕ × (ℕ × ℕ) ↦ if p.2.1 < p.1.length then p.1.getD p.2.1 0 else p.2.1)
        encE encUnary := by
      simpa only [decide_eq_true_eq] using
        (ComputableInPolyTime.unary_lt' he1_p hlen_p).ite'
          (ComputableInPolyTime.listGetDWithInput hrep_p he1_p 0) he1_p
    have hb : ComputableInPolyTime
        (fun p : List ℕ × (ℕ × ℕ) ↦ if p.2.2 < p.1.length then p.1.getD p.2.2 0 else p.2.2)
        encE encUnary := by
      simpa only [decide_eq_true_eq] using
        (ComputableInPolyTime.unary_lt' he2_p hlen_p).ite'
          (ComputableInPolyTime.listGetDWithInput hrep_p he2_p 0) he2_p
    have hm : ComputableInPolyTime
        (fun p : List ℕ × (ℕ × ℕ) ↦
          min (if p.2.1 < p.1.length then p.1.getD p.2.1 0 else p.2.1)
              (if p.2.2 < p.1.length then p.1.getD p.2.2 0 else p.2.2))
        encE encUnary :=
      ComputableInPolyTime.unary_min.comp (ha.prod hb)
    have hset1 := ComputableInPolyTime.listSetWithInput encUnary hrep_p he1_p hm
    exact ComputableInPolyTime.listSetWithInput encUnary hset1 he2_p hm
  have hrelaxStep : ComputableInPolyTime
      (fun p : List (ℕ × ℕ) × List ℕ ↦ relaxStep p.1 p.2)
      (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) (encList encUnary) := by
    let encP := encPair (encList (encPair encUnary encUnary)) (encList encUnary)
    have hM_poly : PolyBounded (fun p : List (ℕ × ℕ) × List ℕ ↦ (encP p).length)
        (fun p ↦ (encP p).length * (2 * (encP p).length + 1)) :=
      PolyBounded.self.mul ((PolyBounded.const 2 |>.mul PolyBounded.self).add (PolyBounded.const 1))
    refine (ComputableInPolyTime.foldl_spec
      (encIn := encP) (encA := encPair encUnary encUnary) (encB := encList encUnary)
      (list := Prod.fst) (init := Prod.snd) (step := relaxEdge)
      (by fun_prop) (by fun_prop) hrelaxEdge
      (fun p _ rep ↦ rep.length = p.2.length ∧ ∀ x ∈ rep, x ≤ (encP p).length)
      (fun p ↦ ⟨rfl, fun x hx ↦ by
        have h1 : x ≤ (encList encUnary p.2).length := by
          have := (inferInstance : SizedListEncoding encUnary (encList encUnary)).length_elem_le
            p.2 x hx
          simpa using this
        have h2 : (encList encUnary p.2).length ≤ (encP p).length := by simp [encP]
        exact h1.trans h2⟩)
      (fun p _ state e hpref ⟨hlen, hle⟩ ↦ ?_)
      (size := fun p ↦ (encP p).length * (2 * (encP p).length + 1)) hM_poly
      (fun p _ state _ ⟨hlen, hle⟩ ↦ ?_)).1
    · refine ⟨by rw [length_relaxEdge, hlen], fun x hx ↦ ?_⟩
      have he_mem : e ∈ p.1 := hpref.subset (by simp)
      have he_len : (encPair encUnary encUnary e).length ≤
          (encList (encPair encUnary encUnary) p.1).length :=
        (inferInstance : SizedListEncoding (encPair encUnary encUnary)
          (encList (encPair encUnary encUnary))).length_elem_le p.1 e he_mem
      have hpair_le : (encList (encPair encUnary encUnary) p.1).length ≤ (encP p).length := by
        simp [encP]; omega
      have he1_le : e.1 ≤ (encP p).length := by
        have : e.1 ≤ (encPair encUnary encUnary e).length := by simp; omega
        exact this.trans (he_len.trans hpair_le)
      have ha_le : state.getD e.1 e.1 ≤ (encP p).length := by
        by_cases h1 : e.1 < state.length
        · rw [list_getD_of_lt _ _ _ h1]; exact hle _ (List.getElem_mem _)
        · rw [list_getD_of_ge _ _ _ (Nat.le_of_not_lt h1)]; exact he1_le
      have hm_le : min (state.getD e.1 e.1) (state.getD e.2 e.2) ≤ (encP p).length :=
        (min_le_left _ _).trans ha_le
      unfold relaxEdge at hx
      dsimp only at hx
      rcases List.mem_or_eq_of_mem_set hx with hx1 | rfl
      · rcases List.mem_or_eq_of_mem_set hx1 with hx2 | rfl
        · exact hle x hx2
        · exact hm_le
      · exact hm_le
    · have hlen_le : state.length ≤ (encP p).length := by
        rw [hlen]
        have h1 : p.2.length ≤ (encList encUnary p.2).length :=
          (inferInstance : SizedListEncoding encUnary (encList encUnary)).length_le p.2
        have h2 : (encList encUnary p.2).length ≤ (encP p).length := by simp [encP]
        exact h1.trans h2
      exact (length_encList_le encUnary state (fun x hx ↦ by simpa using hle x hx)).trans
        (Nat.mul_le_mul_right _ hlen_le)
  have hinit : ComputableInPolyTime (fun x ↦ List.range (N x)) encIn (encList encUnary) := by
    fun_prop
  have hN_pb : PolyBounded (fun x ↦ (encIn x).length) N := hN.polyBounded
  have hbound : PolyBounded (fun x ↦ (encIn x).length) (fun x ↦ N x * (2 * N x + 1)) :=
    hN_pb.mul ((PolyBounded.const 2 |>.mul hN_pb).add (PolyBounded.const 1))
  refine ComputableInPolyTime.iterateWith hedges hN hinit hrelaxStep hbound ?_
  intro x i _
  have hlen := length_iter_relaxStep (edges x) (N x) i
  have hlt := iter_relaxStep_lt (edges x) (N x) (hbd x) i
  have h1 := length_encList_le encUnary ((relaxStep (edges x))^[i] (List.range (N x)))
    (b := N x) (fun v hv ↦ by simpa using Nat.le_of_lt (hlt v hv))
  simpa [hlen] using h1

end Papers.arxiv_2509_26248
