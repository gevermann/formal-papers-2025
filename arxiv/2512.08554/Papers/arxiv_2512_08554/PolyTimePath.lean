module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Dupont-Bouillard, "Extended
   formulations for induced tree and path polytopes of chordal graphs", arXiv:2512.08554,
   https://arxiv.org/abs/2512.08554. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08554.ChordalPathDP
public import Papers.arxiv_2512_08554.PolyTimeTree
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Complexity Certificate for Induced Paths (Corollary 2.18)

This module certifies multi-tape Turing machine polynomial-time computability
(`ComputableInPolyTime` and membership in `Cslib.Complexity.P encWeightedGraph`) for the
maximum-weight induced path dynamic program on chordal graphs with arbitrary signed vertex and edge
weights:

* **Corollary 2.18 (`main.tex:910-912`)**: maximum-weight induced path in a chordal graph.

Because the polynomial-time DP runs directly on the graph adjacency bitstring and binary integer
weight tables after PEO reindexing, its correctness is completely independent of the refuted
facet-count claim (Theorem 2.16).

## Main results

* `computableInPolyTime_maxWeightInducedPathOpt`: multi-tape TM polynomial-time computability of
  `maxWeightInducedPathOpt`.
* `maxWeightedInducedPathChordal_mem_P`: **Corollary 2.18** (`MaxWeightedInducedPathChordal ∈ P`).
-/

public section

namespace Papers.arxiv_2512_08554

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Option-Table Encodings and Length Bounds -/

private abbrev encOptInt : Option ℤ ↪ List Bool := encOption encIntBin

private abbrev encOptTable : List (List (Option ℤ)) ↪ List Bool :=
  encList (encList encOptInt)


private abbrev encPathDPState : PathDPState ↪ List Bool :=
  encPair
    (encPair (encPair (encList encIntBin) encOptTable) encOptTable)
    (encPair (encList encOptTable) (encList encOptTable))


private theorem length_encOption_le {α : Type} (enc : α ↪ List Bool) (o : Option α) {b : ℕ}
    (h : ∀ a, o = some a → (enc a).length ≤ b) :
    (encOption enc o).length ≤ b + 1 := by
  cases o with
  | none => simp [encOption_none]
  | some a =>
    simp only [encOption_some, List.length_cons]
    have := h a rfl
    omega


private theorem length_encOptTable_le (mat : List (List (Option ℤ))) {r c b : ℕ}
    (hr : mat.length ≤ r) (hc : ∀ row ∈ mat, row.length ≤ c)
    (hb : ∀ row ∈ mat, ∀ o ∈ row, (encOptInt o).length ≤ b) :
    (encOptTable mat).length ≤ r * (2 * (c * (2 * b + 1)) + 1) := by
  refine (length_encList_le (encList encOptInt) mat (b := c * (2 * b + 1)) fun row hrow ↦ ?_).trans
    (Nat.mul_le_mul_right _ hr)
  exact (length_encList_le encOptInt row fun o ho ↦ hb row hrow o ho).trans
    (Nat.mul_le_mul_right _ (hc row hrow))


/-! ### Polynomial-Time Path DP (Corollary 2.18) -/

private theorem computableInPolyTime_optMax {α : Type} {encIn : α ↪ List Bool}
    {o₁ o₂ : α → Option ℤ}
    (h1 : ComputableInPolyTime o₁ encIn encOptInt)
    (h2 : ComputableInPolyTime o₂ encIn encOptInt) :
    ComputableInPolyTime (fun x ↦ optMax (o₁ x) (o₂ x)) encIn encOptInt := by
  have h : ComputableInPolyTime
      (fun x ↦ (o₁ x).elim (o₂ x) fun a ↦
        (o₂ x).elim (some a) fun b ↦ some (if decide (a ≤ b) then b else a))
      encIn encOptInt :=
    optionElimWithInput h1 h2 <|
      optionElimWithInput (h2.comp (fst _ _)) ((optionSome encIntBin).comp (snd _ _)) <|
        (optionSome encIntBin).comp
          ((intBin_le' ((snd _ _).comp (fst _ _)) (snd _ _)).ite
            (snd _ _) ((snd _ _).comp (fst _ _)))
  refine h.of_enc_eq fun x ↦ congrArg encOptInt ?_
  cases o₁ x with
  | none => rfl
  | some a =>
    cases o₂ x with
    | none => rfl
    | some b =>
      dsimp only [Option.elim_some]
      rw [optMax_some]
      by_cases hle : a ≤ b <;> simp [hle]

private theorem computableInPolyTime_optAdd {α : Type} {encIn : α ↪ List Bool}
    {o₁ o₂ : α → Option ℤ}
    (h1 : ComputableInPolyTime o₁ encIn encOptInt)
    (h2 : ComputableInPolyTime o₂ encIn encOptInt) :
    ComputableInPolyTime (fun x ↦ optAdd (o₁ x) (o₂ x)) encIn encOptInt := by
  have h : ComputableInPolyTime
      (fun x ↦ (o₁ x).elim none fun a ↦ (o₂ x).elim none fun b ↦ some (a + b))
      encIn encOptInt :=
    optionElimWithInput h1 (const none) <|
      optionElimWithInput (h2.comp (fst _ _)) (const none) <|
        (optionSome encIntBin).comp (intBin_add' ((snd _ _).comp (fst _ _)) (snd _ _))
  refine h.of_enc_eq fun x ↦ congrArg encOptInt ?_
  cases o₁ x <;> cases o₂ x <;> rfl

private theorem computableInPolyTime_optAddInt {α : Type} {encIn : α ↪ List Bool}
    {c : α → ℤ} {o : α → Option ℤ}
    (hc : ComputableInPolyTime c encIn encIntBin)
    (ho : ComputableInPolyTime o encIn encOptInt) :
    ComputableInPolyTime (fun x ↦ optAddInt (c x) (o x)) encIn encOptInt := by
  have h : ComputableInPolyTime (fun x ↦ (o x).map (fun z ↦ c x + z)) encIn encOptInt :=
    optionMapWithInput (f := fun x z ↦ c x + z) ho
      (intBin_add' (hc.comp' (fst encIn encIntBin)) (snd encIn encIntBin))
  refine h.of_enc_eq fun x ↦ congrArg encOptInt ?_
  cases o x <;> rfl

private theorem computableInPolyTime_optRowEntry {α : Type} {encIn : α ↪ List Bool}
    {rows : α → List (List (Option ℤ))} {i j : α → ℕ}
    (hrows : ComputableInPolyTime rows encIn encOptTable)
    (hi : ComputableInPolyTime i encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x ↦ optRowEntry (rows x) (i x) (j x)) encIn encOptInt :=
  listGetDWithInput (listGetDWithInput hrows hi []) hj none

private theorem computableInPolyTime_optTabulate {α : Type} {encIn : α ↪ List Bool}
    {r c : α → ℕ} {g : α → ℕ → ℕ → Option ℤ}
    (hr : ComputableInPolyTime r encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hg : ComputableInPolyTime (fun p : (α × ℕ) × ℕ ↦ g p.1.1 p.1.2 p.2)
      (encPair (encPair encIn encUnary) encUnary) encOptInt) :
    ComputableInPolyTime (fun x ↦ optTabulate (r x) (c x) (g x)) encIn encOptTable := by
  simp_rw [optTabulate_formula]
  refine mapWithInput (range.comp hr) ?_
  exact mapWithInput (range.comp (hc.comp (fst _ _))) hg

private theorem list_getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < l.length
  · rw [List.getElem?_eq_getElem h, Option.getD_some]
    exact Or.inl (List.getElem_mem h)
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none]
    exact Or.inr rfl

private theorem optRowEntry_size_le (t : List (List (Option ℤ))) (i j : ℕ) {z : ℤ}
    (h : optRowEntry t i j = some z) : z.natAbs.size ≤ (encOptTable t).length := by
  rw [optRowEntry_apply] at h
  rcases list_getD_mem_or t i [] with hrow | hnil
  · rcases list_getD_mem_or (t.getD i []) j none with ho | hnone
    · have h1 := SizedListEncoding.length_elem_le (encA := encOptInt)
        (encL := encList encOptInt) _ _ ho
      have h2 := SizedListEncoding.length_elem_le (encA := encList encOptInt)
        (encL := encOptTable) t _ hrow
      have h3 := h1.trans h2
      rw [h, encOption_some, List.length_cons, length_encIntBin] at h3
      omega
    · rw [hnone] at h; cases h
  · rw [hnil] at h; simp at h

private theorem optRowEntry_list_size_le (ts : List (List (List (Option ℤ)))) (c i j : ℕ) {z : ℤ}
    (h : optRowEntry (ts.getD c []) i j = some z) :
    z.natAbs.size ≤ (encList encOptTable ts).length := by
  rcases list_getD_mem_or ts c [] with hmat | hnil
  · have h1 := optRowEntry_size_le (ts.getD c []) i j h
    have h2 := SizedListEncoding.length_elem_le (encA := encOptTable)
      (encL := encList encOptTable) ts _ hmat
    exact h1.trans h2
  · rw [hnil, optRowEntry_nil] at h; cases h

private theorem optMax_size_le {o₁ o₂ : Option ℤ} {B : ℕ}
    (h1 : ∀ z, o₁ = some z → z.natAbs.size ≤ B)
    (h2 : ∀ z, o₂ = some z → z.natAbs.size ≤ B) :
    ∀ z, optMax o₁ o₂ = some z → z.natAbs.size ≤ B := by
  cases o₁ with
  | none => exact h2
  | some a =>
    cases o₂ with
    | none => exact h1
    | some b =>
      intro z hz
      rw [optMax_some] at hz
      split_ifs at hz with hle
      · exact h2 z hz
      · exact h1 z hz

private theorem optAdd_size_le {o₁ o₂ : Option ℤ} {B : ℕ}
    (h1 : ∀ z, o₁ = some z → z.natAbs.size ≤ B)
    (h2 : ∀ z, o₂ = some z → z.natAbs.size ≤ B) :
    ∀ z, optAdd o₁ o₂ = some z → z.natAbs.size ≤ B + 1 := by
  cases o₁ with
  | none => intro z h; cases h
  | some a =>
    cases o₂ with
    | none => intro z h; cases h
    | some b =>
      intro z hz
      have hzab : a + b = z := Option.some.inj hz
      rw [← hzab]
      have ha := h1 a rfl
      have hb := h2 b rfl
      have hs := Int.size_natAbs_add_le a b
      omega

private abbrev PathFoldSingleIn :=
  ((List Bool × ℕ) × (List (List (Option ℤ)) × List (List (Option ℤ)))) × (ℕ × ℕ)

private abbrev encPathFoldSingleIn : PathFoldSingleIn ↪ List Bool :=
  encPair (encPair (encPair encBits encUnary) (encPair encOptTable encOptTable))
    (encPair encUnary encUnary)

private theorem computableInPolyTime_pathFoldSingle_step :
    ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦
        if adjAt q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.1.2.2 then
          let c1 := optRowEntry q.1.1.1.2.1 q.2 q.1.1.2.2
          let c2 := optRowEntry q.1.1.1.2.2 q.2 q.1.1.2.2
          (optMax q.1.2.1 c1, optMax q.1.2.2 (optMax (optAdd q.1.2.1 c1) c2))
        else q.1.2)
      (encPair (encPair encPathFoldSingleIn (encPair encOptInt encOptInt)) encUnary)
      (encPair encOptInt encOptInt) := by
  let encQ := encPair (encPair encPathFoldSingleIn (encPair encOptInt encOptInt)) encUnary
  have hcond : ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦
        adjAt q.1.1.1.1.1 q.1.1.1.1.2 q.2 q.1.1.2.2) encQ encBool :=
    computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hc1 : ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦
        optRowEntry q.1.1.1.2.1 q.2 q.1.1.2.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  have hc2 : ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦
        optRowEntry q.1.1.1.2.2 q.2 q.1.1.2.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  have ha1 : ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦ q.1.2.1) encQ encOptInt := by
    fun_prop
  have ha2 : ComputableInPolyTime
      (fun q : (PathFoldSingleIn × (Option ℤ × Option ℤ)) × ℕ ↦ q.1.2.2) encQ encOptInt := by
    fun_prop
  have hthen := (computableInPolyTime_optMax ha1 hc1).prod
    (computableInPolyTime_optMax ha2
      (computableInPolyTime_optMax (computableInPolyTime_optAdd ha1 hc1) hc2))
  exact hcond.ite hthen (by fun_prop)

private theorem computableInPolyTime_pathFoldSingle :
    ComputableInPolyTime
      (fun p : PathFoldSingleIn ↦
        pathFoldSingle p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
      encPathFoldSingleIn (encPair encOptInt encOptInt) := by
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPair encOptInt encOptInt) (encP := encPathFoldSingleIn)
    (par := id)
    (list := fun p : PathFoldSingleIn ↦ childrenList p.1.1.1 p.1.1.2 p.2.1)
    (step := fun p acc c ↦
      if adjAt p.1.1.1 p.1.1.2 c p.2.2 then
        let c1 := optRowEntry p.1.2.1 c p.2.2
        let c2 := optRowEntry p.1.2.2 c p.2.2
        (optMax acc.1 c1, optMax acc.2 (optMax (optAdd acc.1 c1) c2))
      else acc)
    id' (computableInPolyTime_childrenList (by fun_prop) (by fun_prop) (by fun_prop))
    (const (none, none)) computableInPolyTime_pathFoldSingle_step
    (fun p _ acc ↦
      let B := (encPathFoldSingleIn p).length
      (∀ z, acc.1 = some z → z.natAbs.size ≤ B) ∧
      (∀ z, acc.2 = some z → z.natAbs.size ≤ B + 1))
    (fun _ ↦ ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩)
    (fun p _ acc c _ ⟨h1, h2⟩ ↦ by
      dsimp only
      split_ifs
      · have hB1 : (encOptTable p.1.2.1).length ≤ (encPathFoldSingleIn p).length := by
          simp only [length_encPair]; omega
        have hB2 : (encOptTable p.1.2.2).length ≤ (encPathFoldSingleIn p).length := by
          simp only [length_encPair]; omega
        have hc1 : ∀ z, optRowEntry p.1.2.1 c p.2.2 = some z →
            z.natAbs.size ≤ (encPathFoldSingleIn p).length := fun z hz ↦
          (optRowEntry_size_le _ _ _ hz).trans hB1
        have hc2 : ∀ z, optRowEntry p.1.2.2 c p.2.2 = some z →
            z.natAbs.size ≤ (encPathFoldSingleIn p).length + 1 := fun z hz ↦
          ((optRowEntry_size_le _ _ _ hz).trans hB2).trans (Nat.le_succ _)
        exact ⟨optMax_size_le h1 hc1,
          optMax_size_le h2 (optMax_size_le (optAdd_size_le h1 hc1) hc2)⟩
      · exact ⟨h1, h2⟩)
    (size := fun p ↦ 4 * (encPathFoldSingleIn p).length + 20)
    (PolyBounded.of_forall_le 20 1 fun _ ↦ by simp only [pow_one]; omega)
    (fun p _ acc _ ⟨h1, h2⟩ ↦ by
      have hl1 : (encOptInt acc.1).length ≤ (encPathFoldSingleIn p).length + 2 :=
        length_encOption_le encIntBin acc.1 fun z hz ↦ by
          rw [length_encIntBin]; have := h1 z hz; omega
      have hl2 : (encOptInt acc.2).length ≤ (encPathFoldSingleIn p).length + 3 :=
        length_encOption_le encIntBin acc.2 fun z hz ↦ by
          rw [length_encIntBin]; have := h2 z hz; omega
      rw [length_encPair]; omega)).1
  exact hfold.of_enc_eq fun p ↦
    congrArg (encPair encOptInt encOptInt) (pathFoldSingle_formula _ _ _ _ _ _).symm

private abbrev PathFoldPairIn :=
  (((List Bool × ℕ) × List (List (Option ℤ))) ×
    (List (List (List (Option ℤ))) × List (List (List (Option ℤ))))) ×
  ((ℕ × ℕ) × ℕ)

private abbrev encPathFoldPairIn : PathFoldPairIn ↪ List Bool :=
  encPair
    (encPair (encPair (encPair encBits encUnary) encOptTable)
      (encPair (encList encOptTable) (encList encOptTable)))
    (encPair (encPair encUnary encUnary) encUnary)

private abbrev encPathFoldPairOut : ((Option ℤ × Option ℤ) × Option ℤ) ↪ List Bool :=
  encPair (encPair encOptInt encOptInt) encOptInt

private theorem computableInPolyTime_pathFoldPair_step :
    ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        let hx := adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.2 q.1.1.2.1.2
        let hy := adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.2 q.1.1.2.2
        let c10 := if hx && hy then optRowEntry (q.1.1.1.2.1.getD q.2 []) q.1.1.2.1.2 q.1.1.2.2
                   else if hx then optRowEntry q.1.1.1.1.2 q.2 q.1.1.2.1.2 else none
        let c01 := if hx && hy then optRowEntry (q.1.1.1.2.1.getD q.2 []) q.1.1.2.2 q.1.1.2.1.2
                   else if hy then optRowEntry q.1.1.1.1.2 q.2 q.1.1.2.2 else none
        let c11 := if hx && hy then optRowEntry (q.1.1.1.2.2.getD q.2 []) q.1.1.2.1.2 q.1.1.2.2
                   else none
        ((optMax q.1.2.1.1 c10, optMax q.1.2.1.2 c01),
         optMax q.1.2.2 (optMax c11 (optMax (optAdd q.1.2.1.1 c01) (optAdd q.1.2.1.2 c10)))))
      (encPair (encPair encPathFoldPairIn encPathFoldPairOut) encUnary) encPathFoldPairOut := by
  let encQ := encPair (encPair encPathFoldPairIn encPathFoldPairOut) encUnary
  have hhx : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.2 q.1.1.2.1.2) encQ encBool :=
    computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hhy : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.2 q.1.1.2.2) encQ encBool :=
    computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hxy := bool_and' hhx hhy
  have hp21_c : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        q.1.1.1.2.1.getD q.2 []) encQ encOptTable :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  have hp22_c : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        q.1.1.1.2.2.getD q.2 []) encQ encOptTable :=
    listGetDWithInput (by fun_prop) (by fun_prop) []
  have h21xy : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        optRowEntry (q.1.1.1.2.1.getD q.2 []) q.1.1.2.1.2 q.1.1.2.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry hp21_c (by fun_prop) (by fun_prop)
  have h21yx : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        optRowEntry (q.1.1.1.2.1.getD q.2 []) q.1.1.2.2 q.1.1.2.1.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry hp21_c (by fun_prop) (by fun_prop)
  have h22xy : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        optRowEntry (q.1.1.1.2.2.getD q.2 []) q.1.1.2.1.2 q.1.1.2.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry hp22_c (by fun_prop) (by fun_prop)
  have h11x : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        optRowEntry q.1.1.1.1.2 q.2 q.1.1.2.1.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  have h11y : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦
        optRowEntry q.1.1.1.1.2 q.2 q.1.1.2.2) encQ encOptInt :=
    computableInPolyTime_optRowEntry (by fun_prop) (by fun_prop) (by fun_prop)
  have hc10 := hxy.ite h21xy (hhx.ite h11x (const none))
  have hc01 := hxy.ite h21yx (hhy.ite h11y (const none))
  have hc11 := hxy.ite h22xy (const none)
  have ha10 : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦ q.1.2.1.1)
      encQ encOptInt := by fun_prop
  have ha01 : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦ q.1.2.1.2)
      encQ encOptInt := by fun_prop
  have ha11 : ComputableInPolyTime
      (fun q : (PathFoldPairIn × ((Option ℤ × Option ℤ) × Option ℤ)) × ℕ ↦ q.1.2.2)
      encQ encOptInt := by fun_prop
  exact ((computableInPolyTime_optMax ha10 hc10).prod
    (computableInPolyTime_optMax ha01 hc01)).prod
    (computableInPolyTime_optMax ha11
      (computableInPolyTime_optMax hc11
        (computableInPolyTime_optMax
          (computableInPolyTime_optAdd ha10 hc01)
          (computableInPolyTime_optAdd ha01 hc10))))

private theorem computableInPolyTime_pathFoldPair :
    ComputableInPolyTime
      (fun p : PathFoldPairIn ↦
        pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
      encPathFoldPairIn encPathFoldPairOut := by
  have hfold := (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPathFoldPairOut) (encP := encPathFoldPairIn)
    (par := id)
    (list := fun p : PathFoldPairIn ↦ childrenList p.1.1.1.1 p.1.1.1.2 p.2.1.1)
    (step := fun p acc c ↦
      let hx := adjAt p.1.1.1.1 p.1.1.1.2 c p.2.1.2
      let hy := adjAt p.1.1.1.1 p.1.1.1.2 c p.2.2
      let c10 := if hx && hy then optRowEntry (p.1.2.1.getD c []) p.2.1.2 p.2.2
                 else if hx then optRowEntry p.1.1.2 c p.2.1.2 else none
      let c01 := if hx && hy then optRowEntry (p.1.2.1.getD c []) p.2.2 p.2.1.2
                 else if hy then optRowEntry p.1.1.2 c p.2.2 else none
      let c11 := if hx && hy then optRowEntry (p.1.2.2.getD c []) p.2.1.2 p.2.2
                 else none
      ((optMax acc.1.1 c10, optMax acc.1.2 c01),
       optMax acc.2 (optMax c11 (optMax (optAdd acc.1.1 c01) (optAdd acc.1.2 c10)))))
    id' (computableInPolyTime_childrenList (by fun_prop) (by fun_prop) (by fun_prop))
    (const ((none, none), none)) computableInPolyTime_pathFoldPair_step
    (fun p _ acc ↦
      let B := (encPathFoldPairIn p).length
      (∀ z, acc.1.1 = some z → z.natAbs.size ≤ B) ∧
      (∀ z, acc.1.2 = some z → z.natAbs.size ≤ B) ∧
      (∀ z, acc.2 = some z → z.natAbs.size ≤ B + 1))
    (fun _ ↦ ⟨(fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩)
    (fun p _ acc c _ ⟨h10, h01, h11⟩ ↦ by
      dsimp only
      have hB1 : (encOptTable p.1.1.2).length ≤ (encPathFoldPairIn p).length := by
        simp only [length_encPair]; omega
      have hB21 : (encList encOptTable p.1.2.1).length ≤ (encPathFoldPairIn p).length := by
        simp only [length_encPair]; omega
      have hB22 : (encList encOptTable p.1.2.2).length ≤ (encPathFoldPairIn p).length := by
        simp only [length_encPair]; omega
      have hc10 : ∀ z, (if adjAt p.1.1.1.1 p.1.1.1.2 c p.2.1.2 &&
            adjAt p.1.1.1.1 p.1.1.1.2 c p.2.2 then
            optRowEntry (p.1.2.1.getD c []) p.2.1.2 p.2.2
          else if adjAt p.1.1.1.1 p.1.1.1.2 c p.2.1.2 then
            optRowEntry p.1.1.2 c p.2.1.2
          else none) = some z → z.natAbs.size ≤ (encPathFoldPairIn p).length := by
        intro z hz; split_ifs at hz
        · exact (optRowEntry_list_size_le _ _ _ _ hz).trans hB21
        · exact (optRowEntry_size_le _ _ _ hz).trans hB1
      have hc01 : ∀ z, (if adjAt p.1.1.1.1 p.1.1.1.2 c p.2.1.2 &&
            adjAt p.1.1.1.1 p.1.1.1.2 c p.2.2 then
            optRowEntry (p.1.2.1.getD c []) p.2.2 p.2.1.2
          else if adjAt p.1.1.1.1 p.1.1.1.2 c p.2.2 then
            optRowEntry p.1.1.2 c p.2.2
          else none) = some z → z.natAbs.size ≤ (encPathFoldPairIn p).length := by
        intro z hz; split_ifs at hz
        · exact (optRowEntry_list_size_le _ _ _ _ hz).trans hB21
        · exact (optRowEntry_size_le _ _ _ hz).trans hB1
      have hc11 : ∀ z, (if adjAt p.1.1.1.1 p.1.1.1.2 c p.2.1.2 &&
            adjAt p.1.1.1.1 p.1.1.1.2 c p.2.2 then
            optRowEntry (p.1.2.2.getD c []) p.2.1.2 p.2.2
          else none) = some z → z.natAbs.size ≤ (encPathFoldPairIn p).length + 1 := by
        intro z hz; split_ifs at hz
        exact ((optRowEntry_list_size_le _ _ _ _ hz).trans hB22).trans (Nat.le_succ _)
      exact ⟨optMax_size_le h10 hc10, optMax_size_le h01 hc01,
        optMax_size_le h11 (optMax_size_le hc11
          (optMax_size_le (optAdd_size_le h10 hc01) (optAdd_size_le h01 hc10)))⟩)
    (size := fun p ↦ 10 * (encPathFoldPairIn p).length + 40)
    (PolyBounded.of_forall_le 40 1 fun _ ↦ by simp only [pow_one]; omega)
    (fun p _ acc _ ⟨h10, h01, h11⟩ ↦ by
      have hl1 : (encOptInt acc.1.1).length ≤ (encPathFoldPairIn p).length + 2 :=
        length_encOption_le encIntBin acc.1.1 fun z hz ↦ by
          rw [length_encIntBin]; have := h10 z hz; omega
      have hl2 : (encOptInt acc.1.2).length ≤ (encPathFoldPairIn p).length + 2 :=
        length_encOption_le encIntBin acc.1.2 fun z hz ↦ by
          rw [length_encIntBin]; have := h01 z hz; omega
      have hl3 : (encOptInt acc.2).length ≤ (encPathFoldPairIn p).length + 3 :=
        length_encOption_le encIntBin acc.2 fun z hz ↦ by
          rw [length_encIntBin]; have := h11 z hz; omega
      rw [encPathFoldPairOut, length_encPair, length_encPair]; omega)).1
  exact hfold.of_enc_eq fun p ↦
    congrArg encPathFoldPairOut (pathFoldPair_formula _ _ _ _ _ _ _ _).symm

private abbrev encPathDPStepIn : ((TreeParam × PathDPState) × ℕ) ↪ List Bool :=
  encPair (encPair encTreeParam encPathDPState) encUnary

private theorem computableInPolyTime_pathFoldSingle_at {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n : α → ℕ} {p11 p12 : α → List (List (Option ℤ))}
    {j x : α → ℕ}
    (hb : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (h11 : ComputableInPolyTime p11 encIn encOptTable)
    (h12 : ComputableInPolyTime p12 encIn encOptTable)
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) :
    ComputableInPolyTime (fun a ↦ pathFoldSingle (bits a) (n a) (p11 a) (p12 a) (j a) (x a))
      encIn (encPair encOptInt encOptInt) :=
  (ComputableInPolyTime.comp'
    (f := fun p : PathFoldSingleIn ↦
      pathFoldSingle p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2)
    computableInPolyTime_pathFoldSingle
    (((hb.prod hn).prod (h11.prod h12)).prod (hj.prod hx))).of_enc_eq fun _ ↦ rfl

private theorem computableInPolyTime_pathFoldPair_at {α : Type} {encIn : α ↪ List Bool}
    {bits : α → List Bool} {n : α → ℕ} {p11 : α → List (List (Option ℤ))}
    {p21 p22 : α → List (List (List (Option ℤ)))} {j x y : α → ℕ}
    (hb : ComputableInPolyTime bits encIn encBits)
    (hn : ComputableInPolyTime n encIn encUnary)
    (h11 : ComputableInPolyTime p11 encIn encOptTable)
    (h21 : ComputableInPolyTime p21 encIn (encList encOptTable))
    (h22 : ComputableInPolyTime p22 encIn (encList encOptTable))
    (hj : ComputableInPolyTime j encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary)
    (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime
      (fun a ↦ pathFoldPair (bits a) (n a) (p11 a) (p21 a) (p22 a) (j a) (x a) (y a))
      encIn encPathFoldPairOut :=
  (ComputableInPolyTime.comp'
    (f := fun p : PathFoldPairIn ↦
      pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1.1 p.2.1.2 p.2.2)
    computableInPolyTime_pathFoldPair
    ((((hb.prod hn).prod h11).prod (h21.prod h22)).prod ((hj.prod hx).prod hy))).of_enc_eq
    fun _ ↦ rfl

private theorem computableInPolyTime_pathDPStep_cond2 :
    ComputableInPolyTime
      (fun q : (((TreeParam × PathDPState) × ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2 < q.1.2 ∧ q.1.1.2 < q.2 ∧ q.1.2 ≠ q.2) &&
          adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.2 q.1.2 &&
          adjAt q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.2 q.2)
      (encPair (encPair encPathDPStepIn encUnary) encUnary) encBool := by
  let encQ2 := encPair (encPair encPathDPStepIn encUnary) encUnary
  have hlt : ComputableInPolyTime
      (fun q : (((TreeParam × PathDPState) × ℕ) × ℕ) × ℕ ↦
        decide (q.1.1.2 < q.1.2) && decide (q.1.1.2 < q.2) && !(q.1.2 == q.2)) encQ2 encBool :=
    bool_and' (bool_and' (unary_lt' (by fun_prop) (by fun_prop))
      (unary_lt' (by fun_prop) (by fun_prop)))
      (bool_not.comp (unary_beq (by fun_prop) (by fun_prop)))
  exact bool_and' (bool_and' (hlt.of_enc_eq fun q ↦ by
      by_cases h : q.1.2 = q.2
      · simp [h]
      · simp [beq_eq_false_iff_ne.mpr h, h])
    (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
    (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_pathDPStep_d2_10 :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        optTabulate p.1.1.1.2 p.1.1.1.2 fun a b ↦
          if decide (p.2 < a ∧ p.2 < b ∧ a ≠ b) &&
              adjAt p.1.1.1.1 p.1.1.1.2 p.2 a && adjAt p.1.1.1.1 p.1.1.1.2 p.2 b then
            (pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.2.1 p.1.2.2.2 p.2 a b).1.1
          else none) encPathDPStepIn encOptTable :=
  computableInPolyTime_optTabulate (by fun_prop) (by fun_prop) <|
    computableInPolyTime_pathDPStep_cond2.ite
      ((fst encOptInt encOptInt).comp' ((fst (encPair encOptInt encOptInt) encOptInt).comp'
        (computableInPolyTime_pathFoldPair_at (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))))
      (const none)

private theorem computableInPolyTime_pathDPStep_d2_11 :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        optTabulate p.1.1.1.2 p.1.1.1.2 fun a b ↦
          if decide (p.2 < a ∧ p.2 < b ∧ a ≠ b) &&
              adjAt p.1.1.1.1 p.1.1.1.2 p.2 a && adjAt p.1.1.1.1 p.1.1.1.2 p.2 b then
            (pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.2.1 p.1.2.2.2 p.2 a b).2
          else none) encPathDPStepIn encOptTable :=
  computableInPolyTime_optTabulate (by fun_prop) (by fun_prop) <|
    computableInPolyTime_pathDPStep_cond2.ite
      ((snd (encPair encOptInt encOptInt) encOptInt).comp'
        (computableInPolyTime_pathFoldPair_at (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))
      (const none)

private theorem computableInPolyTime_pathDPStep_d1_1 :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        (List.range p.1.1.1.2).map fun a ↦
          if decide (p.2 < a) && adjAt p.1.1.1.1 p.1.1.1.2 p.2 a then
            let fs := pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 a
            let fp := pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.2.1 p.1.2.2.2 p.2 p.2 a
            let optJ := optAddInt (p.1.1.2.1.getD p.2 0 + Cslib.rowEntry p.1.1.2.2 p.2 a)
              (optMax (some 0) fp.1.1)
            optMax fs.1 optJ
          else none) encPathDPStepIn (encList encOptInt) := by
  refine mapWithInput (range.comp (by fun_prop)) ?_
  let encQ1 := encPair encPathDPStepIn encUnary
  have hcond : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        decide (q.1.2 < q.2) && adjAt q.1.1.1.1.1 q.1.1.1.1.2 q.1.2 q.2) encQ1 encBool :=
    bool_and' (unary_lt' (by fun_prop) (by fun_prop))
      (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hfs : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        pathFoldSingle q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.1.2 q.1.1.2.1.2 q.1.2 q.2)
      encQ1 (encPair encOptInt encOptInt) :=
    computableInPolyTime_pathFoldSingle_at (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hfp : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        pathFoldPair q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.1.2 q.1.1.2.2.1 q.1.1.2.2.2
          q.1.2 q.1.2 q.2) encQ1 encPathFoldPairOut :=
    computableInPolyTime_pathFoldPair_at (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hc : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        q.1.1.1.2.1.getD q.1.2 0 + Cslib.rowEntry q.1.1.1.2.2 q.1.2 q.2) encQ1 encIntBin :=
    intBin_add' (listGetDWithInput (by fun_prop) (by fun_prop) (0 : ℤ))
      (Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
  exact hcond.ite
    (computableInPolyTime_optMax ((fst _ _).comp' hfs)
      (computableInPolyTime_optAddInt hc
        (computableInPolyTime_optMax (const (some 0))
          ((fst _ _).comp' ((fst _ _).comp' hfp)))))
    (const none)

private theorem computableInPolyTime_pathDPStep_d1_2 :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        (List.range p.1.1.1.2).map fun a ↦
          if decide (p.2 < a) && adjAt p.1.1.1.1 p.1.1.1.2 p.2 a then
            let fs := pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 a
            let fp := pathFoldPair p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.2.1 p.1.2.2.2 p.2 p.2 a
            let optJ := optAddInt (p.1.1.2.1.getD p.2 0 + Cslib.rowEntry p.1.1.2.2 p.2 a)
              (optMax fp.1.2 fp.2)
            optMax fs.2 optJ
          else none) encPathDPStepIn (encList encOptInt) := by
  refine mapWithInput (range.comp (by fun_prop)) ?_
  let encQ1 := encPair encPathDPStepIn encUnary
  have hcond : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        decide (q.1.2 < q.2) && adjAt q.1.1.1.1.1 q.1.1.1.1.2 q.1.2 q.2) encQ1 encBool :=
    bool_and' (unary_lt' (by fun_prop) (by fun_prop))
      (computableInPolyTime_adjAt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hfs : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        pathFoldSingle q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.1.2 q.1.1.2.1.2 q.1.2 q.2)
      encQ1 (encPair encOptInt encOptInt) :=
    computableInPolyTime_pathFoldSingle_at (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hfp : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        pathFoldPair q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.2.1.1.2 q.1.1.2.2.1 q.1.1.2.2.2
          q.1.2 q.1.2 q.2) encQ1 encPathFoldPairOut :=
    computableInPolyTime_pathFoldPair_at (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hc : ComputableInPolyTime
      (fun q : ((TreeParam × PathDPState) × ℕ) × ℕ ↦
        q.1.1.1.2.1.getD q.1.2 0 + Cslib.rowEntry q.1.1.1.2.2 q.1.2 q.2) encQ1 encIntBin :=
    intBin_add' (listGetDWithInput (by fun_prop) (by fun_prop) (0 : ℤ))
      (Cslib.computableInPolyTime_rowEntry (by fun_prop) (by fun_prop) (by fun_prop))
  exact hcond.ite
    (computableInPolyTime_optMax ((snd _ _).comp' hfs)
      (computableInPolyTime_optAddInt hc
        (computableInPolyTime_optMax
          ((snd _ _).comp' ((fst _ _).comp' hfp))
          ((snd _ _).comp' hfp))))
    (const none)

private theorem computableInPolyTime_pathDPStep_d0 :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        let fsj := pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 p.2
        (childrenList p.1.1.1.1 p.1.1.1.2 p.2).foldl
          (fun acc c ↦ max acc (p.1.2.1.1.1.getD c 0))
          (p.1.1.2.1.getD p.2 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0))
      encPathDPStepIn encIntBin := by
  have hfs : ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 p.2)
      encPathDPStepIn (encPair encOptInt encOptInt) :=
    computableInPolyTime_pathFoldSingle_at (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  have hbestJ : ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        let fsj := pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 p.2
        p.1.1.2.1.getD p.2 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0)
      encPathDPStepIn encIntBin :=
    intBin_add' (listGetDWithInput (by fun_prop) (by fun_prop) (0 : ℤ))
      (optionGetDWithInput
        (computableInPolyTime_optMax (const (some 0))
          (computableInPolyTime_optMax ((fst _ _).comp' hfs) ((snd _ _).comp' hfs)))
        (const 0))
  exact computableInPolyTime_foldl_max
    (par := fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.1.1.1)
    (list := fun p ↦ childrenList p.1.1.1.1 p.1.1.1.2 p.2)
    (init := fun p ↦
      let fsj := pathFoldSingle p.1.1.1.1 p.1.1.1.2 p.1.2.1.1.2 p.1.2.1.2 p.2 p.2
      p.1.1.2.1.getD p.2 0 + (optMax (some 0) (optMax fsj.1 fsj.2)).getD 0)
    (val := fun (l : List ℤ) (c : ℕ) ↦ l.getD c 0)
    (by fun_prop)
    (computableInPolyTime_childrenList (by fun_prop) (by fun_prop) (by fun_prop))
    hbestJ
    (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)

private theorem computableInPolyTime_pathDPStep :
    ComputableInPolyTime
      (fun p : (TreeParam × PathDPState) × ℕ ↦
        pathDPStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      encPathDPStepIn encPathDPState := by
  have hp0 := (listAppend encIntBin).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.1.1.1)
        encPathDPStepIn (encList encIntBin)).prod
      ((cons encIntBin).comp' (computableInPolyTime_pathDPStep_d0.prod (const []))))
  have hp11 := (listAppend (encList encOptInt)).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.1.1.2)
        encPathDPStepIn encOptTable).prod
      ((cons (encList encOptInt)).comp' (computableInPolyTime_pathDPStep_d1_1.prod (const []))))
  have hp12 := (listAppend (encList encOptInt)).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.1.2)
        encPathDPStepIn encOptTable).prod
      ((cons (encList encOptInt)).comp' (computableInPolyTime_pathDPStep_d1_2.prod (const []))))
  have hp21 := (listAppend encOptTable).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.2.1)
        encPathDPStepIn (encList encOptTable)).prod
      ((cons encOptTable).comp' (computableInPolyTime_pathDPStep_d2_10.prod (const []))))
  have hp22 := (listAppend encOptTable).comp'
    ((by fun_prop : ComputableInPolyTime
        (fun p : (TreeParam × PathDPState) × ℕ ↦ p.1.2.2.2)
        encPathDPStepIn (encList encOptTable)).prod
      ((cons encOptTable).comp' (computableInPolyTime_pathDPStep_d2_11.prod (const []))))
  exact (((hp0.prod hp11).prod hp12).prod (hp21.prod hp22)).of_enc_eq fun p ↦
    congrArg encPathDPState (pathDPStep_formula _ _ _ _ _ _).symm

private theorem length_encPathDPState_of_inv (inst inst' : WeightedGraphInstance)
    (hn : inst'.g.n = inst.g.n) (hW : totalAbsWeight inst' = totalAbsWeight inst)
    {k : ℕ} (hk : k ≤ inst.g.n) {st : PathDPState} (hinv : PathDPInv inst' k st) :
    (encPathDPState st).length ≤ 500 * ((encWeightedGraph inst).length + 1) ^ 4 := by
  have hB : (totalAbsWeight inst').size ≤ 2 * (encWeightedGraph inst).length := by
    rw [hW]; exact totalAbsWeight_size_le inst
  have hnL : inst.g.n ≤ (encWeightedGraph inst).length := n_le_encWeightedGraph inst
  generalize (encWeightedGraph inst).length = L at hB hnL ⊢
  obtain ⟨hl0, hl11, hl12, hl21, hl22, hr11, hr12, hm21, hm22,
    hb0, hb11, hb12, hb21, hb22, _⟩ := hinv
  have hopt_le : ∀ o : Option ℤ, (∀ z, o = some z → z.natAbs ≤ totalAbsWeight inst') →
      (encOptInt o).length ≤ 2 * L + 2 := fun o ho ↦
    length_encOption_le encIntBin o fun z hz ↦
      (length_encIntBin_le_of_natAbs_le (ho z hz)).trans (by omega)
  have hlen0 : (encList encIntBin st.1.1.1).length ≤ L * (2 * (2 * L + 1) + 1) := by
    have h1 := length_encList_le encIntBin st.1.1.1 (b := 2 * L + 1) fun z hz ↦
      (length_encIntBin_le_of_natAbs_le (hb0 z hz)).trans (by omega)
    have : st.1.1.1.length ≤ L := by omega
    nlinarith
  have hlen11 : (encOptTable st.1.1.2).length ≤ L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1) :=
    length_encOptTable_le st.1.1.2 (r := L) (c := L) (b := 2 * L + 2)
      (by omega) (fun row hr ↦ by rw [hr11 row hr, hn]; exact hnL)
      (fun row hr o ho ↦ hopt_le o (hb11 row hr o ho))
  have hlen12 : (encOptTable st.1.2).length ≤ L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1) :=
    length_encOptTable_le st.1.2 (r := L) (c := L) (b := 2 * L + 2)
      (by omega) (fun row hr ↦ by rw [hr12 row hr, hn]; exact hnL)
      (fun row hr o ho ↦ hopt_le o (hb12 row hr o ho))
  have hlen21 : (encList encOptTable st.2.1).length ≤
      L * (2 * (L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1)) + 1) := by
    have h1 := length_encList_le encOptTable st.2.1
      (b := L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1)) fun mat hm ↦
      length_encOptTable_le mat (r := L) (c := L) (b := 2 * L + 2)
        (by rw [(hm21 mat hm).1, hn]; exact hnL)
        (fun row hr ↦ by rw [(hm21 mat hm).2 row hr, hn]; exact hnL)
        (fun row hr o ho ↦ hopt_le o (hb21 mat hm row hr o ho))
    have : st.2.1.length ≤ L := by omega
    nlinarith
  have hlen22 : (encList encOptTable st.2.2).length ≤
      L * (2 * (L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1)) + 1) := by
    have h1 := length_encList_le encOptTable st.2.2
      (b := L * (2 * (L * (2 * (2 * L + 2) + 1)) + 1)) fun mat hm ↦
      length_encOptTable_le mat (r := L) (c := L) (b := 2 * L + 2)
        (by rw [(hm22 mat hm).1, hn]; exact hnL)
        (fun row hr ↦ by rw [(hm22 mat hm).2 row hr, hn]; exact hnL)
        (fun row hr o ho ↦ hopt_le o (hb22 mat hm row hr o ho))
    have : st.2.2.length ≤ L := by omega
    nlinarith
  simp only [length_encPair]
  have hpow : 500 * (L + 1) ^ 4 =
      500 + 2000 * L + 3000 * L ^ 2 + 2000 * L ^ 3 + 500 * L ^ 4 := by ring
  nlinarith

private theorem computableInPolyTime_pathDP_fold :
    ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        (if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
          List.range inst.g.n else []).foldl
          (fun st k ↦
            pathDPStep (reindexedParam inst).1.1 (reindexedParam inst).1.2
              (reindexedParam inst).2.1 (reindexedParam inst).2.2 st k)
          ((([], []), []), ([], [])))
      encWeightedGraph encPathDPState := by
  have hiterList : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        if (findPEO inst.adjBits inst.g.n).length = inst.g.n then List.range inst.g.n else [])
      encWeightedGraph (encList encUnary) :=
    (computableInPolyTime_peoOk.ite (range.comp computableInPolyTime_gn) (const [])).of_enc_eq
      fun inst ↦ by
        by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n <;> simp [h]
  refine (foldlWith_spec (encA := encUnary) (encL := encList encUnary)
    (encB := encPathDPState) (encP := encTreeParam)
    (step := fun p st k ↦ pathDPStep p.1.1 p.1.2 p.2.1 p.2.2 st k)
    computableInPolyTime_reindexedParam hiterList (const ((([], []), []), ([], [])))
    computableInPolyTime_pathDPStep
    (fun inst consumed st ↦
      if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
        ∃ σ : Fin inst.g.n ≃ Fin inst.g.n,
          let inst' := reindexInstance inst σ
          IsIdentityPEO inst'.g.graph ∧
          reindexedParam inst =
            ((inst'.adjBits, inst'.g.n), (inst'.vWeightList, inst'.eWeightTable)) ∧
          PathDPInv inst' consumed.length st
      else st = ((([], []), []), ([], [])))
    (fun inst ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h]
        obtain ⟨σ, hpeo, hpar⟩ := exists_reindexed_peo inst h
        exact ⟨σ, hpeo, hpar, pathDPInv_take (reindexInstance inst σ) hpeo 0 (Nat.zero_le _)⟩
      · rw [ite_eq_right h])
    (fun inst consumed st val hpref hinv ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h] at hpref hinv ⊢
        obtain ⟨σ, hpeo, hpar, hpi⟩ := hinv
        obtain ⟨hcr, hlen_le⟩ := prefix_range_eq_take hpref
        have hval : val = consumed.length := by
          have := congrArg (fun l : List ℕ ↦ l[consumed.length]?) hcr
          simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
            List.getElem?_range (show consumed.length < (consumed ++ [val]).length by simp),
            Option.some.injEq] at this
          exact this
        have hk : consumed.length < (reindexInstance inst σ).g.n := by
          simp only [List.length_append, List.length_singleton] at hlen_le
          change consumed.length < inst.g.n; omega
        refine ⟨σ, hpeo, hpar, ?_⟩
        rw [hpar, hval, List.length_append, List.length_singleton]
        exact pathDPStep_preserves (reindexInstance inst σ) hpeo hk hpi
      · rw [ite_eq_right h] at hpref
        obtain ⟨t, ht⟩ := hpref
        have := congrArg List.length ht; simp at this)
    (size := fun inst ↦ 500 * ((encWeightedGraph inst).length + 1) ^ 4)
    (PolyBounded.of_forall_le 500 4 fun _ ↦ le_rfl)
    (fun inst consumed st hpref hinv ↦ by
      by_cases h : (findPEO inst.adjBits inst.g.n).length = inst.g.n
      · rw [ite_eq_left h] at hpref hinv
        obtain ⟨σ, _, _, hpi⟩ := hinv
        have hlen := (prefix_range_eq_take hpref).2
        exact length_encPathDPState_of_inv inst (reindexInstance inst σ) rfl
          (totalAbsWeight_reindex inst σ) hlen hpi
      · rw [ite_eq_right h] at hinv; rw [hinv]
        simp [encList_nil]
        have : 1 ≤ ((encWeightedGraph inst).length + 1) ^ 4 :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega)).1

/-- Multi-tape Turing machine polynomial-time computability of `maxWeightInducedPathOpt`. -/
theorem computableInPolyTime_maxWeightInducedPathOpt :
    ComputableInPolyTime maxWeightInducedPathOpt encWeightedGraph (encOption encIntBin) := by
  have hp0_proj : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦
        ((if (findPEO inst.adjBits inst.g.n).length = inst.g.n then
          List.range inst.g.n else []).foldl
          (fun st k ↦
            pathDPStep (reindexedParam inst).1.1 (reindexedParam inst).1.2
              (reindexedParam inst).2.1 (reindexedParam inst).2.2 st k)
          ((([], []), []), ([], []))).1.1.1)
      encWeightedGraph (encList encIntBin) :=
    (fst (encList encIntBin) encOptTable).comp'
      ((fst _ encOptTable).comp' ((fst _ _).comp' computableInPolyTime_pathDP_fold))
  have hmax_roots :=
    computableInPolyTime_foldl_max
      (val := fun (l : List ℤ) (r : ℕ) ↦ l.getD r 0)
      hp0_proj
      (computableInPolyTime_rootsList
        ((fst encBits encUnary).comp' ((fst _ _).comp' computableInPolyTime_reindexedParam))
        ((snd encBits encUnary).comp' ((fst _ _).comp' computableInPolyTime_reindexedParam)))
      (listGetDWithInput hp0_proj
        (unary_sub.comp' (((snd encBits encUnary).comp'
          ((fst _ _).comp' computableInPolyTime_reindexedParam)).prod (const 1))) 0)
      (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
  have hpos : ComputableInPolyTime
      (fun inst : WeightedGraphInstance ↦ decide (0 < inst.g.n)) encWeightedGraph encBool :=
    unary_lt' (const 0) computableInPolyTime_gn
  have hfinal := (bool_and' computableInPolyTime_peoOk hpos).ite
    ((optionSome encIntBin).comp' hmax_roots) (const none)
  refine hfinal.of_enc_eq fun inst ↦ congrArg (encOption encIntBin) ?_
  rw [maxWeightInducedPathOpt_formula]
  dsimp only
  simp_rw [pathDPMax_formula, pathDP_formula, reindexedParam_eq]
  by_cases hlen : (findPEO inst.adjBits inst.g.n).length = inst.g.n
  · by_cases hn0 : inst.g.n = 0
    · simp [hn0]
    · have hpos' : 0 < inst.g.n := Nat.pos_of_ne_zero hn0
      simp [hlen, hn0, hpos']
  · simp [hlen]

/-- **Corollary 2.18 (`main.tex:910-912`)**:
Finding a maximum-weight induced path in a chordal graph with arbitrary vertex and edge weights
(expressed as its standard decision language `MaxWeightedInducedPathChordal`) belongs to `P`. -/
theorem maxWeightedInducedPathChordal_mem_P :
    MaxWeightedInducedPathChordal ∈ Cslib.Complexity.P encWeightedGraph := by
  rw [Cslib.Complexity.mem_P]
  let dec : WeightedGraphInstance → Bool := fun inst ↦
    (maxWeightInducedPathOpt inst).elim false fun M ↦ decide (inst.target ≤ M)
  refine ⟨dec, ?_, fun inst ↦ ?_⟩
  · exact optionElimWithInput computableInPolyTime_maxWeightInducedPathOpt (const false)
      (intBin_le' (computableInPolyTime_target.comp (fst _ _)) (snd _ _))
  · have hspec := maxWeightInducedPathOpt_spec inst
    rw [mem_maxWeightedInducedPathChordal_iff]
    dsimp only [dec]
    cases hres : maxWeightInducedPathOpt inst with
    | none =>
      rw [hres] at hspec
      simp only [Option.elim_none, Bool.false_eq_true, iff_false]
      rintro ⟨hch, W, hWp, _⟩
      obtain ⟨v, _⟩ := hWp.isInducedTree.nonempty
      exact hspec ⟨hch, Nat.pos_of_ne_zero (Fin.pos_iff_nonempty.mpr ⟨v⟩).ne'⟩
    | some M =>
      rw [hres] at hspec
      obtain ⟨hch, _, ⟨W₀, hW₀p, hW₀w⟩, hmax⟩ := hspec
      simp only [Option.elim_some, decide_eq_true_eq]
      constructor
      · rintro ⟨_, W, hWp, hle⟩
        exact le_trans hle (hmax W hWp)
      · intro hle
        exact ⟨hch, W₀, hW₀p, hW₀w.symm ▸ hle⟩

end Papers.arxiv_2512_08554
