module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.SourcesBase
public import Papers.arxiv_2504_04639.GridCompRoots
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# 1D Binary Affine-Linear Coordinate Solver (`solve1DBinary`) — Algorithm and Polytime Proof

This module defines `solve1DBinary` and proves its polynomial-time computability
(`computableInPolyTime_solve1DBinary`). Correctness is proved in `SuperGridCoords1DSpec`.
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section SuperGridCoordSolvers1D

/-- A 1D super-grid constraint graph `(N, origs, eqE, incE, dblE)`. -/
abbrev Graph1DBin := ℕ × List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- Standard polynomial-time encoding of `Graph1DBin` (vertex indices in unary). -/
abbrev encGraph1DBin : Graph1DBin ↪ List Bool :=
  encPair encUnary
    (encPair (encList encUnary)
      (encPair (encList (encPair encUnary encUnary))
        (encPair (encList (encPair encUnary encUnary))
          (encList (encPair encUnary encUnary)))))

/-- Bias offset `(N + 1) * 2 ^ (2 * N + 2)` keeping shifted affine constants strictly positive in
`ℕ` and divisible by `2 ^ N`. -/
@[expose] def superBias (N : ℕ) : ℕ :=
  (N + 1) * 2 ^ (2 * N + 2)

theorem superBias_eq (N : ℕ) : superBias N = (N + 1) * 2 ^ (2 * N + 2) := rfl

/-- Binary minimum on `ℕ`. -/
@[expose] def natBinMin (a b : ℕ) : ℕ :=
  if a < b then a else b

/-- Binary absolute difference `|a - b|` on `ℕ`. -/
@[expose] def natAbsDiff (a b : ℕ) : ℕ :=
  if a < b then b - a else a - b

theorem natAbsDiff_le {a b c : ℕ} (ha : a ≤ c) (hb : b ≤ c) : natAbsDiff a b ≤ c := by
  dsimp only [natAbsDiff]; split_ifs <;> omega

/-- Left-biased option fallback. -/
@[expose] def optOrElse {α : Type} (a b : Option α) : Option α :=
  if a.isSome then a else b

/-- Map a function over an `Option (ℕ × ℕ)`. -/
@[expose] def optMapPair (f : ℕ × ℕ → ℕ × ℕ) (o : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  if o.isSome then some (f (o.getD (0, 0))) else none

/-- Unfolding `optOrElse` on `some`. -/
theorem optOrElse_some {α : Type} (x : α) (b : Option α) :
    optOrElse (some x) b = some x := rfl

/-- Unfolding `optOrElse` on `none`. -/
theorem optOrElse_none {α : Type} (b : Option α) :
    optOrElse none b = b := rfl

/-- Unfolding `optMapPair` on `some`. -/
theorem optMapPair_some (f : ℕ × ℕ → ℕ × ℕ) (x : ℕ × ℕ) :
    optMapPair f (some x) = some (f x) := rfl

/-- Unfolding `optMapPair` on `none`. -/
theorem optMapPair_none (f : ℕ × ℕ → ℕ × ℕ) :
    optMapPair f none = none := rfl

/-- `natBinMin` coincides with `min`. -/
theorem natBinMin_eq_min (a b : ℕ) : natBinMin a b = min a b := by
  dsimp only [natBinMin]; split_ifs <;> omega

/-- Linear equation `A₁ * x + B₁ = A₂ * x + B₂` with `A₁ ≠ A₂` solved via `natAbsDiff`. -/
theorem natAbsDiff_div_eq {A₁ A₂ B₁ B₂ x : ℕ}
    (hne : A₁ ≠ A₂) (heq : A₁ * x + B₁ = A₂ * x + B₂) :
    natAbsDiff B₂ B₁ / natAbsDiff A₁ A₂ = x := by
  dsimp only [natAbsDiff]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hB : B₂ ≤ B₁ := by nlinarith
    have hmul : (A₂ - A₁) * x = B₁ - B₂ := by
      rw [Nat.sub_mul]; omega
    simp only [hlt, ↓reduceIte]
    split_ifs with h1
    · rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hBeq : B₁ = B₂ := by omega
      have hx0 : x = 0 := by nlinarith
      subst hx0; simp [hBeq]
  · have hnotA : ¬ A₁ < A₂ := not_lt.mpr (le_of_lt hgt)
    have hB : B₁ ≤ B₂ := by nlinarith
    have hmul : (A₁ - A₂) * x = B₂ - B₁ := by
      rw [Nat.sub_mul]; omega
    simp only [hnotA, ↓reduceIte]
    split_ifs with h1
    · omega
    · rw [← hmul, Nat.mul_div_cancel_left _ (by omega)]

/-- One BFS propagation round for shifted affine expressions `(p_v, sB_v)`. -/
@[expose] def affStep (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (aff : List (Option (ℕ × ℕ))) :
    List (Option (ℕ × ℕ)) :=
  let B := superBias N
  let powN := 2 ^ N
  let capB := 2 * B
  let capP := 2 * N
  (List.range N).map fun v =>
    let cur := aff.getD v none
    let fromEq := eqE.foldl (fun acc e =>
      optOrElse acc
        (if e.2 == v then
           optMapPair (fun x => (min capP x.1, natBinMin capB x.2)) (aff.getD e.1 none)
         else if e.1 == v then
           optMapPair (fun x => (min capP x.1, natBinMin capB x.2)) (aff.getD e.2 none)
         else none)) none
    let fromInc := incE.foldl (fun acc e =>
      optOrElse acc
        (if e.2 == v then
           optMapPair (fun x => (min capP x.1, natBinMin capB (x.2 + powN))) (aff.getD e.1 none)
         else if e.1 == v then
           optMapPair (fun x => (min capP x.1, natBinMin capB (x.2 - powN))) (aff.getD e.2 none)
         else none)) none
    let fromDbl := dblE.foldl (fun acc e =>
      optOrElse acc
        (if e.2 == v then
           optMapPair (fun x => (min capP (x.1 + 1), natBinMin capB (2 * x.2 - B)))
             (aff.getD e.1 none)
         else if e.1 == v then
           optMapPair (fun x => (min capP (x.1 - 1), natBinMin capB ((x.2 + B) / 2)))
             (aff.getD e.2 none)
         else none)) none
    optOrElse cur (optOrElse fromEq (optOrElse fromInc fromDbl))

theorem affStep_getD (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (aff : List (Option (ℕ × ℕ)))
    {v : ℕ} (hv : v < N) :
    (affStep N eqE incE dblE aff).getD v none =
      let B := superBias N
      let powN := 2 ^ N
      let capB := 2 * B
      let capP := 2 * N
      let cur := aff.getD v none
      let fromEq := eqE.foldl (fun acc e =>
        optOrElse acc
          (if e.2 == v then
             optMapPair (fun x => (min capP x.1, natBinMin capB x.2)) (aff.getD e.1 none)
           else if e.1 == v then
             optMapPair (fun x => (min capP x.1, natBinMin capB x.2)) (aff.getD e.2 none)
           else none)) none
      let fromInc := incE.foldl (fun acc e =>
        optOrElse acc
          (if e.2 == v then
             optMapPair (fun x => (min capP x.1, natBinMin capB (x.2 + powN))) (aff.getD e.1 none)
           else if e.1 == v then
             optMapPair (fun x => (min capP x.1, natBinMin capB (x.2 - powN))) (aff.getD e.2 none)
           else none)) none
      let fromDbl := dblE.foldl (fun acc e =>
        optOrElse acc
          (if e.2 == v then
             optMapPair (fun x => (min capP (x.1 + 1), natBinMin capB (2 * x.2 - B)))
               (aff.getD e.1 none)
           else if e.1 == v then
             optMapPair (fun x => (min capP (x.1 - 1), natBinMin capB ((x.2 + B) / 2)))
               (aff.getD e.2 none)
           else none)) none
      optOrElse cur (optOrElse fromEq (optOrElse fromInc fromDbl)) := by
  rw [List.getD_eq_getElem _ _ (by simp [affStep, hv])]
  simp only [affStep, List.getElem_map, List.getElem_range]

/-- Run `N` rounds of shifted affine propagation from the component roots. -/
@[expose] def affOffsets (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (comp : List ℕ) :
    List (Option (ℕ × ℕ)) :=
  let init := (List.range N).map fun v =>
    if comp.getD v N == v then some (N, superBias N) else none
  (affStep N eqE incE dblE)^[N] init

theorem affOffsets_eq_iterate (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (comp : List ℕ) :
    affOffsets N eqE incE dblE comp =
      (affStep N eqE incE dblE)^[N] ((List.range N).map fun v =>
        if comp.getD v N == v then some (N, superBias N) else none) := rfl

/-- Compute the binary root value `X_r` for a component root `r`. -/
@[expose] def rootValBin (N : ℕ) (origs : List ℕ) (eqE incE dblE : List (ℕ × ℕ))
    (comp : List ℕ) (aff : List (Option (ℕ × ℕ))) (r : ℕ) : ℕ :=
  let B := superBias N
  let powN := 2 ^ N
  let getP (v : ℕ) : ℕ := ((aff.getD v none).getD (N, B)).1
  let getB (v : ℕ) : ℕ := ((aff.getD v none).getD (N, B)).2
  let o1 := origs.find? fun u => comp.getD u N == r
  let o2 := eqE.find? fun e => comp.getD e.1 N == r && !(getP e.1 == getP e.2)
  let o3 := incE.find? fun e => comp.getD e.1 N == r && !(getP e.1 == getP e.2)
  let o4 := dblE.find? fun e => comp.getD e.1 N == r && !(getP e.1 + 1 == getP e.2)
  if o1.isSome then
    let u0 := o1.getD 0
    (powN + B - getB u0) / 2 ^ getP u0
  else if o2.isSome then
    let e := o2.getD (0, 0)
    natAbsDiff (getB e.2) (getB e.1) / natAbsDiff (2 ^ getP e.1) (2 ^ getP e.2)
  else if o3.isSome then
    let e := o3.getD (0, 0)
    natAbsDiff (getB e.1 + powN) (getB e.2) / natAbsDiff (2 ^ getP e.2) (2 ^ getP e.1)
  else if o4.isSome then
    let e := o4.getD (0, 0)
    natAbsDiff (2 * getB e.1) (getB e.2 + B) / natAbsDiff (2 ^ getP e.2) (2 ^ (getP e.1 + 1))
  else
    let minPair := (List.range N).foldl (fun acc w =>
      if comp.getD w N == r then
        let pw := getP w
        if pw < acc.1 then (pw, getB w) else acc
      else acc) (N, B)
    let k := N - minPair.1
    let powK := 2 ^ k
    let qB := minPair.2 / 2 ^ minPair.1
    (powK - qB % powK) + B

theorem rootValBin_eq_ite (N : ℕ) (origs : List ℕ) (eqE incE dblE : List (ℕ × ℕ))
    (comp : List ℕ) (aff : List (Option (ℕ × ℕ))) (r : ℕ) :
    rootValBin N origs eqE incE dblE comp aff r =
      let B := superBias N
      let powN := 2 ^ N
      let getP (v : ℕ) : ℕ := ((aff.getD v none).getD (N, B)).1
      let getB (v : ℕ) : ℕ := ((aff.getD v none).getD (N, B)).2
      let o1 := origs.find? fun u => comp.getD u N == r
      let o2 := eqE.find? fun e => comp.getD e.1 N == r && !(getP e.1 == getP e.2)
      let o3 := incE.find? fun e => comp.getD e.1 N == r && !(getP e.1 == getP e.2)
      let o4 := dblE.find? fun e => comp.getD e.1 N == r && !(getP e.1 + 1 == getP e.2)
      if o1.isSome then
        let u0 := o1.getD 0
        (powN + B - getB u0) / 2 ^ getP u0
      else if o2.isSome then
        let e := o2.getD (0, 0)
        natAbsDiff (getB e.2) (getB e.1) / natAbsDiff (2 ^ getP e.1) (2 ^ getP e.2)
      else if o3.isSome then
        let e := o3.getD (0, 0)
        natAbsDiff (getB e.1 + powN) (getB e.2) / natAbsDiff (2 ^ getP e.2) (2 ^ getP e.1)
      else if o4.isSome then
        let e := o4.getD (0, 0)
        natAbsDiff (2 * getB e.1) (getB e.2 + B) / natAbsDiff (2 ^ getP e.2) (2 ^ (getP e.1 + 1))
      else
        let minPair := (List.range N).foldl (fun acc w =>
          if comp.getD w N == r then
            let pw := getP w
            if pw < acc.1 then (pw, getB w) else acc
          else acc) (N, B)
        let k := N - minPair.1
        let powK := 2 ^ k
        let qB := minPair.2 / 2 ^ minPair.1
        (powK - qB % powK) + B := rfl

/-- Solve a 1D super-grid constraint graph `(N, origs, eqE, incE, dblE)` in binary coordinates. -/
@[expose] def solve1DBinary (g : Graph1DBin) : List ℕ :=
  let N := g.1
  let origs := g.2.1
  let eqE := g.2.2.1
  let incE := g.2.2.2.1
  let dblE := g.2.2.2.2
  let comp := compRoots N (eqE ++ incE ++ dblE)
  let aff := affOffsets N eqE incE dblE comp
  let B := superBias N
  let powN := 2 ^ N
  (List.range N).map fun v =>
    let r := comp.getD v N
    let Xr := rootValBin N origs eqE incE dblE comp aff r
    let pv := ((aff.getD v none).getD (N, B)).1
    let sBv := ((aff.getD v none).getD (N, B)).2
    (2 ^ pv * Xr + sBv - B) / powN

@[simp] theorem solve1DBinary_length (g : Graph1DBin) : (solve1DBinary g).length = g.1 := by
  simp [solve1DBinary]

theorem solve1DBinary_getD (g : Graph1DBin) {v : ℕ} (hv : v < g.1) :
    (solve1DBinary g).getD v 0 =
      let N := g.1
      let origs := g.2.1
      let eqE := g.2.2.1
      let incE := g.2.2.2.1
      let dblE := g.2.2.2.2
      let comp := compRoots N (eqE ++ incE ++ dblE)
      let aff := affOffsets N eqE incE dblE comp
      let B := superBias N
      let r := comp.getD v N
      let Xr := rootValBin N origs eqE incE dblE comp aff r
      let pv := ((aff.getD v none).getD (N, B)).1
      let sBv := ((aff.getD v none).getD (N, B)).2
      (2 ^ pv * Xr + sBv - B) / 2 ^ N := by
  rw [List.getD_eq_getElem _ _ (by simp [solve1DBinary, hv])]
  simp only [solve1DBinary, List.getElem_map, List.getElem_range]

/-! ### Encoding Size Bounds and Polynomial-Time Computability -/

/-- Elementary exponential bound `n + 1 ≤ 2 ^ n`. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Upper bound `2 * superBias N < 2 ^ (3 * N + 5)`. -/
theorem two_mul_superBias_lt_pow (N : ℕ) : 2 * superBias N < 2 ^ (3 * N + 5) := by
  dsimp only [superBias]
  have h1 : N + 1 ≤ 2 ^ N := succ_le_two_pow N
  have h2 : 2 * (N + 1) * 2 ^ (2 * N + 2) ≤ 2 * 2 ^ N * 2 ^ (2 * N + 2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
  have h3 : 2 * 2 ^ N * 2 ^ (2 * N + 2) = 2 ^ (3 * N + 3) := by
    have : 2 * 2 ^ N = 2 ^ (N + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [this, ← Nat.pow_add]; congr 1; omega
  have h4 : 2 ^ (3 * N + 3) < 2 ^ (3 * N + 5) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have h5 : 2 * ((N + 1) * 2 ^ (2 * N + 2)) = 2 * (N + 1) * 2 ^ (2 * N + 2) := by ring
  omega

private theorem encOptPair_len_le {N : ℕ} {o : Option (ℕ × ℕ)}
    (ho : ∀ x, o = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N) :
    (encOption (encPair encUnary encNat) o).length ≤ 7 * N + 7 := by
  cases o with
  | none => simp
  | some x =>
    obtain ⟨hp, hB⟩ := ho x rfl
    have hlt : x.2 < 2 ^ (3 * N + 5) := lt_of_le_of_lt hB (two_mul_superBias_lt_pow N)
    have hlenB : (encNat x.2).length ≤ 3 * N + 5 := length_encNat_le_of_lt_two_pow hlt
    simp only [encOption_some, List.length_cons, length_encPair, encUnary_apply,
      List.length_replicate]
    omega

private theorem encList_optPair_len_le {N : ℕ} {l : List (Option (ℕ × ℕ))}
    (hl : ∀ o ∈ l, ∀ x, o = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N) :
    (encList (encOption (encPair encUnary encNat)) l).length ≤ l.length * (14 * N + 15) := by
  induction l with
  | nil => simp
  | cons o rest ih =>
    have ho := encOptPair_len_le (hl o List.mem_cons_self)
    have hr := ih (fun o' ho' => hl o' (List.mem_cons_of_mem o ho'))
    simp only [encList_cons, List.length_append, length_frame, List.length_cons, Nat.add_mul,
      one_mul]
    omega

/-- Length invariant for `affStep`. -/
theorem affStep_length (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (aff : List (Option (ℕ × ℕ))) :
    (affStep N eqE incE dblE aff).length = N := by
  simp [affStep]

/-- Entry bound invariant for `affStep`. -/
theorem affStep_bound (N : ℕ) (eqE incE dblE : List (ℕ × ℕ)) (aff : List (Option (ℕ × ℕ)))
    (haff : ∀ o ∈ aff, ∀ x, o = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N) :
    ∀ o ∈ affStep N eqE incE dblE aff, ∀ x, o = some x →
      x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N := by
  have hget : ∀ k x, aff.getD k none = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N := by
    intro k x hk
    by_cases hlt : k < aff.length
    · rw [List.getD_eq_getElem _ _ hlt] at hk; exact haff _ (List.getElem_mem hlt) x hk
    · rw [List.getD_eq_default _ _ (by omega)] at hk; cases hk
  have hor : ∀ (a b : Option (ℕ × ℕ)),
      (∀ x, a = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N) →
      (∀ x, b = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N) →
      ∀ x, optOrElse a b = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N := by
    intro a b ha hb x hx
    cases a with
    | some y => rw [optOrElse_some] at hx; exact ha x hx
    | none => rw [optOrElse_none] at hx; exact hb x hx
  have hmap : ∀ (f : ℕ × ℕ → ℕ × ℕ) (o : Option (ℕ × ℕ)),
      (∀ y, (f y).1 ≤ 2 * N ∧ (f y).2 ≤ 2 * superBias N) →
      ∀ x, optMapPair f o = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N := by
    intro f o hf x hx
    cases o with
    | none => rw [optMapPair_none] at hx; cases hx
    | some y => rw [optMapPair_some] at hx; injection hx with h; subst h; exact hf y
  have hfold : ∀ (l : List (ℕ × ℕ)) (step : ℕ × ℕ → Option (ℕ × ℕ))
      (hstep : ∀ e x, step e = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N)
      (init : Option (ℕ × ℕ))
      (hi : ∀ x, init = some x → x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N),
      ∀ x, l.foldl (fun acc e => optOrElse acc (step e)) init = some x →
        x.1 ≤ 2 * N ∧ x.2 ≤ 2 * superBias N := by
    intro l; induction l with
    | nil => intro _ _ init hi; exact hi
    | cons e rest ih =>
      intro step hstep init hi
      exact ih step hstep _ (hor init (step e) hi (hstep e))
  have hcl : ∀ (a b : ℕ), min (2 * N) a ≤ 2 * N ∧ natBinMin (2 * superBias N) b ≤ 2 * superBias N :=
    fun _ _ => ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
  intro o ho x hx
  simp only [affStep, List.mem_map, List.mem_range] at ho
  obtain ⟨v, _, rfl⟩ := ho
  refine hor _ _ (hget v) (hor _ _ ?_ (hor _ _ ?_ ?_)) x hx
  · refine hfold eqE _ (fun e => ?_) none (fun _ h => by cases h)
    split_ifs
    · exact hmap _ _ fun y => hcl y.1 y.2
    · exact hmap _ _ fun y => hcl y.1 y.2
    · intro _ h; cases h
  · refine hfold incE _ (fun e => ?_) none (fun _ h => by cases h)
    split_ifs
    · exact hmap _ _ fun y => hcl y.1 (y.2 + 2 ^ N)
    · exact hmap _ _ fun y => hcl y.1 (y.2 - 2 ^ N)
    · intro _ h; cases h
  · refine hfold dblE _ (fun e => ?_) none (fun _ h => by cases h)
    split_ifs
    · exact hmap _ _ fun y => hcl (y.1 + 1) (2 * y.2 - superBias N)
    · exact hmap _ _ fun y => hcl (y.1 - 1) ((y.2 + superBias N) / 2)
    · intro _ h; cases h

private theorem poly_natBinMin {γ : Type} {enc : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => natBinMin (f x) (g x)) enc encNat :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hf hg) hf hg).of_enc_eq fun x =>
    congrArg encNat (by simp [natBinMin])

private theorem poly_natAbsDiff {γ : Type} {enc : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f enc encNat) (hg : ComputableInPolyTime g enc encNat) :
    ComputableInPolyTime (fun x => natAbsDiff (f x) (g x)) enc encNat :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.binary_lt' hf hg)
    (ComputableInPolyTime.binary_sub' hg hf)
    (ComputableInPolyTime.binary_sub' hf hg)).of_enc_eq fun x =>
    congrArg encNat (by simp [natAbsDiff])

private theorem poly_superBias {γ : Type} {enc : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x => superBias (f x)) enc encNat := by
  unfold superBias
  have h1 : ComputableInPolyTime (fun x => f x + 1) enc encUnary := by fun_prop
  have h2 : ComputableInPolyTime (fun x => 2 * f x + 2) enc encUnary := by fun_prop
  exact ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.unary_to_binary.comp h1)
    (ComputableInPolyTime.binary_two_pow.comp h2)

private theorem poly_optOrElse {γ α : Type} {enc : γ ↪ List Bool} {encA : α ↪ List Bool}
    {f g : γ → Option α}
    (hf : ComputableInPolyTime f enc (encOption encA))
    (hg : ComputableInPolyTime g enc (encOption encA)) :
    ComputableInPolyTime (fun x => optOrElse (f x) (g x)) enc (encOption encA) :=
  (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome hf) hf hg).of_enc_eq fun x =>
    congrArg (encOption encA) (by rfl)

private theorem poly_optMapPair {γ : Type} {enc : γ ↪ List Bool}
    {f1 : γ → ℕ × ℕ → ℕ} {f2 : γ → ℕ × ℕ → ℕ} {o : γ → Option (ℕ × ℕ)}
    (ho : ComputableInPolyTime o enc (encOption (encPair encUnary encNat)))
    (hf1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => f1 p.1 p.2)
      (encPair enc (encPair encUnary encNat)) encUnary)
    (hf2 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => f2 p.1 p.2)
      (encPair enc (encPair encUnary encNat)) encNat) :
    ComputableInPolyTime (fun x => optMapPair (fun y => (f1 x y, f2 x y)) (o x))
      enc (encOption (encPair encUnary encNat)) := by
  unfold optMapPair
  have hget : ComputableInPolyTime (fun x => (o x).getD (0, 0)) enc (encPair encUnary encNat) :=
    ComputableInPolyTime.optionGetDWithInput ho (ComputableInPolyTime.const (0, 0))
  have hin : ComputableInPolyTime (fun x => (x, (o x).getD (0, 0)))
      enc (encPair enc (encPair encUnary encNat)) := ComputableInPolyTime.id'.prod hget
  have hsome : ComputableInPolyTime (fun x => some (f1 x ((o x).getD (0, 0)),
      f2 x ((o x).getD (0, 0)))) enc (encOption (encPair encUnary encNat)) :=
    (ComputableInPolyTime.optionSome (encPair encUnary encNat)).comp
      ((hf1.comp hin).prod (hf2.comp hin))
  exact (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome ho)
    hsome (ComputableInPolyTime.const none)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_affOffsets :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
        affOffsets p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      (encPair (encPair encUnary (encPair (encList (encPair encUnary encUnary))
        (encPair (encList (encPair encUnary encUnary)) (encList (encPair encUnary encUnary)))))
        (encList encUnary))
      (encList (encOption (encPair encUnary encNat))) := by
  let encE := encList (encPair encUnary encUnary)
  let encPar := encPair encUnary (encPair encE (encPair encE encE))
  let encIn := encPair encPar (encList encUnary)
  let encVal := encPair encUnary encNat
  let encOpt := encOption encVal
  let encSt := encList encOpt
  have hinit : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List ℕ =>
        (List.range p.1.1).map fun v =>
          if p.2.getD v p.1.1 == v then some (p.1.1, superBias p.1.1) else none)
      encIn encSt := by
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    let encQ := encPair encIn encUnary
    have hN : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List ℕ) × ℕ => q.1.1.1) encQ encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hcomp : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List ℕ) × ℕ => q.1.2) encQ (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List ℕ) × ℕ => q.2) encQ encUnary := ComputableInPolyTime.snd _ _
    have hget : ComputableInPolyTime (fun q : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List ℕ) × ℕ => q.1.2.getD q.2 q.1.1.1) encQ encUnary :=
      (ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcomp hv) hN).of_enc_eq fun q =>
        congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    exact ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq hget hv)
      ((ComputableInPolyTime.optionSome encVal).comp (hN.prod (poly_superBias hN)))
      (ComputableInPolyTime.const none)
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option (ℕ × ℕ)) =>
        affStep q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
      (encPair encPar encSt) encSt := by
    unfold affStep
    refine ComputableInPolyTime.mapWithInput
      (ComputableInPolyTime.range.comp ((ComputableInPolyTime.fst _ _).comp
        (ComputableInPolyTime.fst _ _))) ?_
    let encCtx := encPair (encPair encPar encSt) encUnary
    have hN : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.1.1.1) encCtx encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have heqE : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.1.1.2.1) encCtx encE :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
    have hincE : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.1.1.2.2.1) encCtx encE :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    have hdblE : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.1.1.2.2.2) encCtx encE :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))))
    have haff : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.1.2) encCtx encSt :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) ×
        List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ => r.2) encCtx encUnary :=
      ComputableInPolyTime.snd _ _
    have hcur := ComputableInPolyTime.listGetDWithInput haff hv none
    let encS := encPair (encPair encCtx encOpt) (encPair encUnary encUnary)
    have hctxS := (ComputableInPolyTime.fst encCtx encOpt).comp
      (ComputableInPolyTime.fst (encPair encCtx encOpt) (encPair encUnary encUnary))
    have haccS := (ComputableInPolyTime.snd encCtx encOpt).comp
      (ComputableInPolyTime.fst (encPair encCtx encOpt) (encPair encUnary encUnary))
    have he1S := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd (encPair encCtx encOpt) (encPair encUnary encUnary))
    have he2S := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd (encPair encCtx encOpt) (encPair encUnary encUnary))
    have hNS := hN.comp hctxS
    have haffS := haff.comp hctxS
    have hvS := hv.comp hctxS
    have hg1S := ComputableInPolyTime.listGetDWithInput haffS he1S none
    have hg2S := ComputableInPolyTime.listGetDWithInput haffS he2S none
    have hBndPoly : PolyBounded (fun r => (encCtx r).length) (fun r => 7 * r.1.1.1 + 7) := by
      have hp : ComputableInPolyTime (fun r => 7 * r.1.1.1 + 7) encCtx encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hN)
          (ComputableInPolyTime.const 7)
      exact hp.polyBounded
    have hfoldBnd : ∀ (l : List (ℕ × ℕ)) (N0 : ℕ) (step : ℕ × ℕ → Option (ℕ × ℕ)),
        (∀ e x, step e = some x → x.1 ≤ 2 * N0 ∧ x.2 ≤ 2 * superBias N0) →
        ∀ i, (encOpt ((l.take i).foldl (fun acc e => optOrElse acc (step e)) none)).length ≤
          7 * N0 + 7 := by
      intro l N0 step hst i
      refine encOptPair_len_le ?_
      have hinv : ∀ (m : List (ℕ × ℕ)) (init : Option (ℕ × ℕ)),
          (∀ x, init = some x → x.1 ≤ 2 * N0 ∧ x.2 ≤ 2 * superBias N0) →
          ∀ x, m.foldl (fun acc e => optOrElse acc (step e)) init = some x →
            x.1 ≤ 2 * N0 ∧ x.2 ≤ 2 * superBias N0 := by
        intro m; induction m with
        | nil => intro init hi; exact hi
        | cons e rest ih =>
          intro init hi; apply ih
          intro x hx; dsimp only at hx
          cases init with
          | some y => rw [optOrElse_some] at hx; exact hi x hx
          | none => rw [optOrElse_none] at hx; exact hst e x hx
      exact hinv (l.take i) none (fun _ h => by cases h)
    have hN' := hNS.comp (ComputableInPolyTime.fst encS encVal)
    have hp' := (ComputableInPolyTime.fst encUnary encNat).comp
      (ComputableInPolyTime.snd encS encVal)
    have hb' := (ComputableInPolyTime.snd encUnary encNat).comp
      (ComputableInPolyTime.snd encS encVal)
    have h2N := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hN'
    have hB' := poly_superBias hN'
    have h2B := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hB'
    have hpow := ComputableInPolyTime.binary_two_pow.comp hN'
    have hcapP := ComputableInPolyTime.unary_min.comp (h2N.prod hp')
    have hcapB := poly_natBinMin h2B hb'
    have hfromEq : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ =>
          r.1.1.2.1.foldl (fun acc e =>
            optOrElse acc
              (if e.2 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) x.1,
                   natBinMin (2 * superBias r.1.1.1) x.2)) (r.1.2.getD e.1 none)
               else if e.1 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) x.1,
                   natBinMin (2 * superBias r.1.1.1) x.2)) (r.1.2.getD e.2 none)
               else none)) none) encCtx encOpt := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary) (encL := encE)
        (encB := encOpt) (encP := encCtx) ComputableInPolyTime.id' heqE
        (ComputableInPolyTime.const none) ?_ (B := fun r => 7 * r.1.1.1 + 7) hBndPoly ?_
      · exact poly_optOrElse haccS
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he2S hvS)
            (poly_optMapPair hg1S hcapP hcapB)
            (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he1S hvS)
              (poly_optMapPair hg2S hcapP hcapB) (ComputableInPolyTime.const none)))
      · intro r i _
        refine hfoldBnd r.1.1.2.1 r.1.1.1 _ (fun e x hx => ?_) i
        split_ifs at hx
        · cases ho : r.1.2.getD e.1 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
        · cases ho : r.1.2.getD e.2 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
    have hfromInc : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ =>
          r.1.1.2.2.1.foldl (fun acc e =>
            optOrElse acc
              (if e.2 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) x.1,
                   natBinMin (2 * superBias r.1.1.1) (x.2 + 2 ^ r.1.1.1))) (r.1.2.getD e.1 none)
               else if e.1 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) x.1,
                   natBinMin (2 * superBias r.1.1.1) (x.2 - 2 ^ r.1.1.1))) (r.1.2.getD e.2 none)
               else none)) none) encCtx encOpt := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary) (encL := encE)
        (encB := encOpt) (encP := encCtx) ComputableInPolyTime.id' hincE
        (ComputableInPolyTime.const none) ?_ (B := fun r => 7 * r.1.1.1 + 7) hBndPoly ?_
      · have haddB := poly_natBinMin h2B (ComputableInPolyTime.binary_add' hb' hpow)
        have hsubB := poly_natBinMin h2B (ComputableInPolyTime.binary_sub' hb' hpow)
        exact poly_optOrElse haccS
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he2S hvS)
            (poly_optMapPair hg1S hcapP haddB)
            (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he1S hvS)
              (poly_optMapPair hg2S hcapP hsubB) (ComputableInPolyTime.const none)))
      · intro r i _
        refine hfoldBnd r.1.1.2.2.1 r.1.1.1 _ (fun e x hx => ?_) i
        split_ifs at hx
        · cases ho : r.1.2.getD e.1 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
        · cases ho : r.1.2.getD e.2 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
    have hfromDbl : ComputableInPolyTime
        (fun r : ((ℕ × List (ℕ × ℕ) × List (ℕ × ℕ) × List (ℕ × ℕ)) × List (Option (ℕ × ℕ))) × ℕ =>
          r.1.1.2.2.2.foldl (fun acc e =>
            optOrElse acc
              (if e.2 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) (x.1 + 1),
                   natBinMin (2 * superBias r.1.1.1) (2 * x.2 - superBias r.1.1.1)))
                   (r.1.2.getD e.1 none)
               else if e.1 == r.2 then
                 optMapPair (fun x => (min (2 * r.1.1.1) (x.1 - 1),
                   natBinMin (2 * superBias r.1.1.1) ((x.2 + superBias r.1.1.1) / 2)))
                   (r.1.2.getD e.2 none)
               else none)) none) encCtx encOpt := by
      refine ComputableInPolyTime.foldlWith (encA := encPair encUnary encUnary) (encL := encE)
        (encB := encOpt) (encP := encCtx) ComputableInPolyTime.id' hdblE
        (ComputableInPolyTime.const none) ?_ (B := fun r => 7 * r.1.1.1 + 7) hBndPoly ?_
      · have hpFwd := ComputableInPolyTime.unary_min.comp
          (h2N.prod (ComputableInPolyTime.unary_add' hp' (ComputableInPolyTime.const 1)))
        have hpBwd := ComputableInPolyTime.unary_min.comp
          (h2N.prod (ComputableInPolyTime.unary_sub.comp (hp'.prod (ComputableInPolyTime.const 1))))
        have hbFwd := poly_natBinMin h2B
          (ComputableInPolyTime.binary_sub'
            (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hb') hB')
        have hbBwd := poly_natBinMin h2B
          (ComputableInPolyTime.binary_div'
            (ComputableInPolyTime.binary_add' hb' hB') (ComputableInPolyTime.const 2))
        exact poly_optOrElse haccS
          (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he2S hvS)
            (poly_optMapPair hg1S hpFwd hbFwd)
            (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_beq he1S hvS)
              (poly_optMapPair hg2S hpBwd hbBwd) (ComputableInPolyTime.const none)))
      · intro r i _
        refine hfoldBnd r.1.1.2.2.2 r.1.1.1 _ (fun e x hx => ?_) i
        split_ifs at hx
        · cases ho : r.1.2.getD e.1 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
        · cases ho : r.1.2.getD e.2 none with
          | none => rw [ho, optMapPair_none] at hx; cases hx
          | some y =>
            rw [ho, optMapPair_some] at hx; injection hx with h; subst h
            exact ⟨Nat.min_le_left _ _, by rw [natBinMin_eq_min]; exact Nat.min_le_left _ _⟩
    exact poly_optOrElse hcur (poly_optOrElse hfromEq (poly_optOrElse hfromInc hfromDbl))
  refine ComputableInPolyTime.iterateWith (encPar := encPar) (encState := encSt)
    (step := fun par st => affStep par.1 par.2.1 par.2.2.1 par.2.2.2 st)
    (ComputableInPolyTime.fst _ _)
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    hinit hstep (bound := fun p => p.1.1 * (14 * p.1.1 + 15)) ?_ ?_
  · have hN := (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst encPar (encList encUnary))
    have hp : ComputableInPolyTime (fun p => p.1.1 * (14 * p.1.1 + 15)) encIn encUnary :=
      ComputableInPolyTime.unary_mul' hN
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 14) hN)
          (ComputableInPolyTime.const 15))
    exact hp.polyBounded
  · intro p i _
    have hinv : ∀ j, ((affStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)^[j]
        ((List.range p.1.1).map fun v =>
          if p.2.getD v p.1.1 == v then some (p.1.1, superBias p.1.1) else none)).length =
          p.1.1 ∧
        ∀ o ∈ (affStep p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2)^[j]
          ((List.range p.1.1).map fun v =>
            if p.2.getD v p.1.1 == v then some (p.1.1, superBias p.1.1) else none),
          ∀ x, o = some x → x.1 ≤ 2 * p.1.1 ∧ x.2 ≤ 2 * superBias p.1.1 := by
      intro j; induction j with
      | zero =>
        refine ⟨by simp, fun o ho x hx => ?_⟩
        simp only [Function.iterate_zero_apply, List.mem_map, List.mem_range] at ho
        obtain ⟨v, _, rfl⟩ := ho
        split_ifs at hx
        · injection hx with h; subst h; exact ⟨by omega, by omega⟩
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨affStep_length _ _ _ _ _, affStep_bound _ _ _ _ _ ih.2⟩
    have hlen := (hinv i).1
    have hle := encList_optPair_len_le (hinv i).2
    rw [hlen] at hle
    exact hle

private theorem computableInPolyTime_rootValBin :
    ComputableInPolyTime
      (fun p : ((Graph1DBin × List ℕ) × List (Option (ℕ × ℕ))) × ℕ =>
        rootValBin p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2.1 p.1.1.1.2.2.2.1 p.1.1.1.2.2.2.2
          p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encGraph1DBin (encList encUnary))
        (encList (encOption (encPair encUnary encNat)))) encUnary)
      encNat := by
  unfold rootValBin
  let encE := encList (encPair encUnary encUnary)
  let encVal := encPair encUnary encNat
  let encSt := encList (encOption encVal)
  let encCtx := encPair (encPair (encPair encGraph1DBin (encList encUnary)) encSt) encUnary
  have hgC := (ComputableInPolyTime.fst encGraph1DBin (encList encUnary)).comp
    ((ComputableInPolyTime.fst (encPair encGraph1DBin (encList encUnary)) encSt).comp
      (ComputableInPolyTime.fst _ encUnary))
  have hcompC := (ComputableInPolyTime.snd encGraph1DBin (encList encUnary)).comp
    ((ComputableInPolyTime.fst (encPair encGraph1DBin (encList encUnary)) encSt).comp
      (ComputableInPolyTime.fst _ encUnary))
  have haffC := (ComputableInPolyTime.snd (encPair encGraph1DBin (encList encUnary)) encSt).comp
    (ComputableInPolyTime.fst _ encUnary)
  have hrC := ComputableInPolyTime.snd
    (encPair (encPair encGraph1DBin (encList encUnary)) encSt) encUnary
  have hNC := (ComputableInPolyTime.fst encUnary _).comp hgC
  have horigC := (ComputableInPolyTime.fst (encList encUnary) _).comp
    ((ComputableInPolyTime.snd encUnary _).comp hgC)
  have heqC := (ComputableInPolyTime.fst encE _).comp
    ((ComputableInPolyTime.snd (encList encUnary) _).comp
      ((ComputableInPolyTime.snd encUnary _).comp hgC))
  have hincC := (ComputableInPolyTime.fst encE encE).comp
    ((ComputableInPolyTime.snd encE _).comp
      ((ComputableInPolyTime.snd (encList encUnary) _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hgC)))
  have hdblC := (ComputableInPolyTime.snd encE encE).comp
    ((ComputableInPolyTime.snd encE _).comp
      ((ComputableInPolyTime.snd (encList encUnary) _).comp
        ((ComputableInPolyTime.snd encUnary _).comp hgC)))
  have hBC := poly_superBias hNC
  have hpowNC := ComputableInPolyTime.binary_two_pow.comp hNC
  have mkGetVal : ∀ {γ : Type} {enc : γ ↪ List Bool}
      {fAff : γ → List (Option (ℕ × ℕ))} {fN fIdx : γ → ℕ},
      ComputableInPolyTime fAff enc encSt →
      ComputableInPolyTime fN enc encUnary →
      ComputableInPolyTime fIdx enc encUnary →
      ComputableInPolyTime (fun x => ((fAff x).getD (fIdx x) none).getD (fN x, superBias (fN x)))
        enc encVal := fun hA hN hI =>
    ComputableInPolyTime.optionGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hA hI none) (hN.prod (poly_superBias hN))
  have ho1 : ComputableInPolyTime (fun p => p.1.1.1.2.1.find? fun u =>
      p.1.1.2.getD u p.1.1.1.1 == p.2) encCtx (encOption encUnary) := by
    refine ComputableInPolyTime.findWithInput horigC ?_
    have h1 := ComputableInPolyTime.fst encCtx encUnary
    have hu := ComputableInPolyTime.snd encCtx encUnary
    have hcu : ComputableInPolyTime (fun q => q.1.1.1.2.getD q.2 q.1.1.1.1.1)
        (encPair encCtx encUnary) encUnary :=
      (ComputableInPolyTime.optionGetDWithInput (poly_listGet? (hcompC.comp h1) hu)
        (hNC.comp h1)).of_enc_eq fun q => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    exact ComputableInPolyTime.unary_beq hcu (hrC.comp h1)
  have mkEdgeFind : ∀ (fE : (((Graph1DBin × List ℕ) × List (Option (ℕ × ℕ))) × ℕ) → List (ℕ × ℕ))
      (sh : ℕ), ComputableInPolyTime fE encCtx encE →
      ComputableInPolyTime (fun p => (fE p).find? fun e =>
        p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
        !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 + sh ==
          ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1))
        encCtx (encOption (encPair encUnary encUnary)) := fun fE sh hfE => by
    refine ComputableInPolyTime.findWithInput hfE ?_
    have h1 := ComputableInPolyTime.fst encCtx (encPair encUnary encUnary)
    have he1 := (ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.snd encCtx (encPair encUnary encUnary))
    have he2 := (ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.snd encCtx (encPair encUnary encUnary))
    have hce1 : ComputableInPolyTime (fun q => q.1.1.1.2.getD q.2.1 q.1.1.1.1.1)
        (encPair encCtx (encPair encUnary encUnary)) encUnary :=
      (ComputableInPolyTime.optionGetDWithInput (poly_listGet? (hcompC.comp h1) he1)
        (hNC.comp h1)).of_enc_eq fun q => congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
    have hp1 := (ComputableInPolyTime.fst encUnary encNat).comp
      (mkGetVal (haffC.comp h1) (hNC.comp h1) he1)
    have hp2 := (ComputableInPolyTime.fst encUnary encNat).comp
      (mkGetVal (haffC.comp h1) (hNC.comp h1) he2)
    let hneq : ComputableInPolyTime _ (encPair encCtx (encPair encUnary encUnary)) encBool :=
      ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq
          (ComputableInPolyTime.unary_add' hp1 (ComputableInPolyTime.const sh)) hp2)
        (ComputableInPolyTime.const false) (ComputableInPolyTime.const true)
    have hite : ∀ a b : Bool,
        (if a = true then (if b = true then false else true) else false) = (a && !b) := by
      intro a b; cases a <;> cases b <;> rfl
    exact (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_beq hce1 (hrC.comp h1))
      hneq (ComputableInPolyTime.const false)).of_enc_eq fun q =>
        congrArg encBool (by dsimp only [Function.comp_apply]; exact (hite _ _).symm)
  have ho2 : ComputableInPolyTime (fun p => p.1.1.1.2.2.1.find? fun e =>
      p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
      !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 ==
        ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1))
      encCtx (encOption (encPair encUnary encUnary)) :=
    (mkEdgeFind (fun p => p.1.1.1.2.2.1) 0 heqC).of_enc_eq fun _ =>
      congrArg (encOption (encPair encUnary encUnary)) (by simp only [Nat.add_zero])
  have ho3 : ComputableInPolyTime (fun p => p.1.1.1.2.2.2.1.find? fun e =>
      p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
      !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 ==
        ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1))
      encCtx (encOption (encPair encUnary encUnary)) :=
    (mkEdgeFind (fun p => p.1.1.1.2.2.2.1) 0 hincC).of_enc_eq fun _ =>
      congrArg (encOption (encPair encUnary encUnary)) (by simp only [Nat.add_zero])
  have ho4 := mkEdgeFind (fun p => p.1.1.1.2.2.2.2) 1 hdblC
  have hb1 : ComputableInPolyTime (fun p =>
      let u0 := (p.1.1.1.2.1.find? fun u => p.1.1.2.getD u p.1.1.1.1 == p.2).getD 0
      let v0 := (p.1.2.getD u0 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      (2 ^ p.1.1.1.1 + superBias p.1.1.1.1 - v0.2) / 2 ^ v0.1) encCtx encNat := by
    have hu0 := ComputableInPolyTime.optionGetDWithInput ho1 (ComputableInPolyTime.const 0)
    have hv0 := mkGetVal haffC hNC hu0
    exact ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' hpowNC hBC)
        ((ComputableInPolyTime.snd encUnary encNat).comp hv0))
      (ComputableInPolyTime.binary_two_pow.comp
        ((ComputableInPolyTime.fst encUnary encNat).comp hv0))
  have hb2 : ComputableInPolyTime (fun p =>
      let e := (p.1.1.1.2.2.1.find? fun e =>
        p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
        !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 ==
          ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1)).getD (0, 0)
      let v1 := (p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      let v2 := (p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      natAbsDiff v2.2 v1.2 / natAbsDiff (2 ^ v1.1) (2 ^ v2.1)) encCtx encNat := by
    have he := ComputableInPolyTime.optionGetDWithInput ho2 (ComputableInPolyTime.const (0, 0))
    have hv1 := mkGetVal haffC hNC ((ComputableInPolyTime.fst encUnary encUnary).comp he)
    have hv2 := mkGetVal haffC hNC ((ComputableInPolyTime.snd encUnary encUnary).comp he)
    exact ComputableInPolyTime.binary_div'
      (poly_natAbsDiff ((ComputableInPolyTime.snd encUnary encNat).comp hv2)
        ((ComputableInPolyTime.snd encUnary encNat).comp hv1))
      (poly_natAbsDiff
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.fst encUnary encNat).comp hv1))
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.fst encUnary encNat).comp hv2)))
  have hb3 : ComputableInPolyTime (fun p =>
      let e := (p.1.1.1.2.2.2.1.find? fun e =>
        p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
        !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 ==
          ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1)).getD (0, 0)
      let v1 := (p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      let v2 := (p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      natAbsDiff (v1.2 + 2 ^ p.1.1.1.1) v2.2 / natAbsDiff (2 ^ v2.1) (2 ^ v1.1)) encCtx encNat := by
    have he := ComputableInPolyTime.optionGetDWithInput ho3 (ComputableInPolyTime.const (0, 0))
    have hv1 := mkGetVal haffC hNC ((ComputableInPolyTime.fst encUnary encUnary).comp he)
    have hv2 := mkGetVal haffC hNC ((ComputableInPolyTime.snd encUnary encUnary).comp he)
    exact ComputableInPolyTime.binary_div'
      (poly_natAbsDiff
        (ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.snd encUnary encNat).comp hv1) hpowNC)
        ((ComputableInPolyTime.snd encUnary encNat).comp hv2))
      (poly_natAbsDiff
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.fst encUnary encNat).comp hv2))
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.fst encUnary encNat).comp hv1)))
  have hb4 : ComputableInPolyTime (fun p =>
      let e := (p.1.1.1.2.2.2.2.find? fun e =>
        p.1.1.2.getD e.1 p.1.1.1.1 == p.2 &&
        !(((p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1 + 1 ==
          ((p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)).1)).getD (0, 0)
      let v1 := (p.1.2.getD e.1 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      let v2 := (p.1.2.getD e.2 none).getD (p.1.1.1.1, superBias p.1.1.1.1)
      natAbsDiff (2 * v1.2) (v2.2 + superBias p.1.1.1.1) /
        natAbsDiff (2 ^ v2.1) (2 ^ (v1.1 + 1))) encCtx encNat := by
    have he := ComputableInPolyTime.optionGetDWithInput ho4 (ComputableInPolyTime.const (0, 0))
    have hv1 := mkGetVal haffC hNC ((ComputableInPolyTime.fst encUnary encUnary).comp he)
    have hv2 := mkGetVal haffC hNC ((ComputableInPolyTime.snd encUnary encUnary).comp he)
    exact ComputableInPolyTime.binary_div'
      (poly_natAbsDiff
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
          ((ComputableInPolyTime.snd encUnary encNat).comp hv1))
        (ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.snd encUnary encNat).comp hv2) hBC))
      (poly_natAbsDiff
        (ComputableInPolyTime.binary_two_pow.comp
          ((ComputableInPolyTime.fst encUnary encNat).comp hv2))
        (ComputableInPolyTime.binary_two_pow.comp
          (ComputableInPolyTime.unary_add' ((ComputableInPolyTime.fst encUnary encNat).comp hv1)
            (ComputableInPolyTime.const 1))))
  have hminPair : ComputableInPolyTime (fun p =>
      (List.range p.1.1.1.1).foldl (fun acc w =>
        if p.1.1.2.getD w p.1.1.1.1 == p.2 then
          let vw := (p.1.2.getD w none).getD (p.1.1.1.1, superBias p.1.1.1.1)
          if vw.1 < acc.1 then (vw.1, vw.2) else acc
        else acc) (p.1.1.1.1, superBias p.1.1.1.1)) encCtx encVal := by
    have hBndM : PolyBounded (fun p => (encCtx p).length)
        (fun p => (encSt p.1.2).length + 7 * p.1.1.1.1 + 7) := by
      have h1 : PolyBounded (fun p => (encCtx p).length) (fun p => (encSt p.1.2).length) :=
        haffC.polyBounded_length
      have hp : ComputableInPolyTime (fun p => 7 * p.1.1.1.1 + 7) encCtx encUnary :=
        ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 7) hNC)
          (ComputableInPolyTime.const 7)
      have h2 := hp.polyBounded
      exact h1.add h2
    refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
      (encB := encVal) (encP := encCtx) ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hNC) (hNC.prod hBC) ?_
      (B := fun p => (encSt p.1.2).length + 7 * p.1.1.1.1 + 7) hBndM ?_
    · let encS := encPair (encPair encCtx encVal) encUnary
      have hctxS := (ComputableInPolyTime.fst encCtx encVal).comp
        (ComputableInPolyTime.fst (encPair encCtx encVal) encUnary)
      have haccS := (ComputableInPolyTime.snd encCtx encVal).comp
        (ComputableInPolyTime.fst (encPair encCtx encVal) encUnary)
      have hwS := ComputableInPolyTime.snd (encPair encCtx encVal) encUnary
      have hcwS : ComputableInPolyTime (fun q => q.1.1.1.1.2.getD q.2 q.1.1.1.1.1.1)
          encS encUnary :=
        (ComputableInPolyTime.optionGetDWithInput (poly_listGet? (hcompC.comp hctxS) hwS)
          (hNC.comp hctxS)).of_enc_eq fun q =>
            congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
      have hvwS := mkGetVal (haffC.comp hctxS) (hNC.comp hctxS) hwS
      have hpwS := (ComputableInPolyTime.fst encUnary encNat).comp hvwS
      have hbwS := (ComputableInPolyTime.snd encUnary encNat).comp hvwS
      have hpaS := (ComputableInPolyTime.fst encUnary encNat).comp haccS
      exact (ComputableInPolyTime.ite'
        (ComputableInPolyTime.unary_beq hcwS (hrC.comp hctxS))
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hpwS hpaS)
          (hpwS.prod hbwS) haccS)
        haccS).of_enc_eq fun q => congrArg encVal (by
          simp only [Function.comp_apply, decide_eq_true_eq])
    · intro p i _
      have hinitLen : (encVal (p.1.1.1.1, superBias p.1.1.1.1)).length ≤
          (encSt p.1.2).length + 7 * p.1.1.1.1 + 7 := by
        have hlt : superBias p.1.1.1.1 < 2 ^ (3 * p.1.1.1.1 + 5) :=
          lt_of_le_of_lt (by omega) (two_mul_superBias_lt_pow p.1.1.1.1)
        have hlenB := length_encNat_le_of_lt_two_pow hlt
        simp only [encVal, length_encPair, encUnary_apply, List.length_replicate]; omega
      have hgetLen : ∀ w,
          (encVal ((p.1.2.getD w none).getD (p.1.1.1.1, superBias p.1.1.1.1))).length ≤
          (encSt p.1.2).length + 7 * p.1.1.1.1 + 7 := by
        intro w
        cases hgw : p.1.2.getD w none with
        | none => simpa only [Option.getD_none] using hinitLen
        | some x =>
          simp only [Option.getD_some]
          by_cases hlt : w < p.1.2.length
          · rw [List.getD_eq_getElem _ _ hlt] at hgw
            have hmem : some x ∈ p.1.2 := hgw ▸ List.getElem_mem hlt
            have hle := length_le_encList_of_mem (encOption encVal) hmem
            simp only [encOption_some, List.length_cons] at hle
            change (encVal x).length + 1 ≤ (encSt p.1.2).length at hle
            omega
          · rw [List.getD_eq_default _ _ (by omega)] at hgw; cases hgw
      have hfoldLen : ∀ (l : List ℕ) (init : ℕ × ℕ),
          (encVal init).length ≤ (encSt p.1.2).length + 7 * p.1.1.1.1 + 7 →
          (encVal (l.foldl (fun acc w =>
            if p.1.1.2.getD w p.1.1.1.1 == p.2 then
              let vw := (p.1.2.getD w none).getD (p.1.1.1.1, superBias p.1.1.1.1)
              if vw.1 < acc.1 then (vw.1, vw.2) else acc
            else acc) init)).length ≤ (encSt p.1.2).length + 7 * p.1.1.1.1 + 7 := by
        intro l; induction l with
        | nil => intro init hi; exact hi
        | cons w rest ih =>
          intro init hi; simp only [List.foldl_cons]; apply ih
          split_ifs
          · exact hgetLen w
          · exact hi
          · exact hi
      exact hfoldLen ((List.range p.1.1.1.1).take i) _ hinitLen
  have hb5 : ComputableInPolyTime (fun p =>
      let minPair := (List.range p.1.1.1.1).foldl (fun acc w =>
        if p.1.1.2.getD w p.1.1.1.1 == p.2 then
          let vw := (p.1.2.getD w none).getD (p.1.1.1.1, superBias p.1.1.1.1)
          if vw.1 < acc.1 then (vw.1, vw.2) else acc
        else acc) (p.1.1.1.1, superBias p.1.1.1.1)
      let k := p.1.1.1.1 - minPair.1
      let powK := 2 ^ k
      let qB := minPair.2 / 2 ^ minPair.1
      (powK - qB % powK) + superBias p.1.1.1.1) encCtx encNat := by
    have hm1 := (ComputableInPolyTime.fst encUnary encNat).comp hminPair
    have hm2 := (ComputableInPolyTime.snd encUnary encNat).comp hminPair
    have hk := ComputableInPolyTime.unary_sub.comp (hNC.prod hm1)
    have hpowK := ComputableInPolyTime.binary_two_pow.comp hk
    have hqB := ComputableInPolyTime.binary_div' hm2 (ComputableInPolyTime.binary_two_pow.comp hm1)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_sub' hpowK (ComputableInPolyTime.binary_mod' hqB hpowK)) hBC
  exact ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome ho1) hb1
    (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome ho2) hb2
      (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome ho3) hb3
        (ComputableInPolyTime.ite' (ComputableInPolyTime.optionIsSome ho4) hb4 hb5)))

/-- `solve1DBinary` runs in polynomial time with binary coordinate output. -/
theorem computableInPolyTime_solve1DBinary :
    ComputableInPolyTime solve1DBinary encGraph1DBin (encList encNat) := by
  unfold solve1DBinary
  let encE := encList (encPair encUnary encUnary)
  let encVal := encPair encUnary encNat
  let encSt := encList (encOption encVal)
  have hN0 : ComputableInPolyTime (fun g : Graph1DBin => g.1) encGraph1DBin encUnary :=
    ComputableInPolyTime.fst _ _
  have heq0 : ComputableInPolyTime (fun g : Graph1DBin => g.2.2.1) encGraph1DBin encE :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      (ComputableInPolyTime.snd _ _))
  have hinc0 : ComputableInPolyTime (fun g : Graph1DBin => g.2.2.2.1) encGraph1DBin encE :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hdbl0 : ComputableInPolyTime (fun g : Graph1DBin => g.2.2.2.2) encGraph1DBin encE :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hcomp : ComputableInPolyTime
      (fun g : Graph1DBin => compRoots g.1 (g.2.2.1 ++ g.2.2.2.1 ++ g.2.2.2.2))
      encGraph1DBin (encList encUnary) := by
    have hall : ComputableInPolyTime (fun g : Graph1DBin => g.2.2.1 ++ g.2.2.2.1 ++ g.2.2.2.2)
        encGraph1DBin encE :=
      (ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp
        (((ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp
          (heq0.prod hinc0)).prod hdbl0)
    exact computableInPolyTime_compRoots.comp (hN0.prod hall)
  have haff : ComputableInPolyTime
      (fun g : Graph1DBin => affOffsets g.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
        (compRoots g.1 (g.2.2.1 ++ g.2.2.2.1 ++ g.2.2.2.2))) encGraph1DBin encSt :=
    (computableInPolyTime_affOffsets.comp
      ((hN0.prod (heq0.prod (hinc0.prod hdbl0))).prod hcomp)).of_enc_eq fun _ => rfl
  refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hN0) ?_
  have hgC := ComputableInPolyTime.fst encGraph1DBin encUnary
  have hvC := ComputableInPolyTime.snd encGraph1DBin encUnary
  have hNC : ComputableInPolyTime (fun p : Graph1DBin × ℕ => p.1.1)
      (encPair encGraph1DBin encUnary) encUnary :=
    (hN0.comp hgC).of_enc_eq fun _ => rfl
  have hcompC : ComputableInPolyTime
      (fun p : Graph1DBin × ℕ => compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2))
      (encPair encGraph1DBin encUnary) (encList encUnary) :=
    (hcomp.comp hgC).of_enc_eq fun _ => rfl
  have haffC : ComputableInPolyTime
      (fun p : Graph1DBin × ℕ => affOffsets p.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2)))
      (encPair encGraph1DBin encUnary) encSt :=
    (haff.comp hgC).of_enc_eq fun _ => rfl
  have hBC : ComputableInPolyTime (fun p : Graph1DBin × ℕ => superBias p.1.1)
      (encPair encGraph1DBin encUnary) encNat :=
    poly_superBias hNC
  have hpowNC : ComputableInPolyTime (fun p : Graph1DBin × ℕ => 2 ^ p.1.1)
      (encPair encGraph1DBin encUnary) encNat :=
    (ComputableInPolyTime.binary_two_pow.comp hNC).of_enc_eq fun _ => rfl
  have hrC : ComputableInPolyTime
      (fun p : Graph1DBin × ℕ =>
        (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2)).getD p.2 p.1.1)
      (encPair encGraph1DBin encUnary) encUnary :=
    (ComputableInPolyTime.optionGetDWithInput (poly_listGet? hcompC hvC) hNC).of_enc_eq fun p =>
      congrArg encUnary (List.getD_eq_getElem?_getD ..).symm
  have hvalV := ComputableInPolyTime.optionGetDWithInput
    (ComputableInPolyTime.listGetDWithInput haffC hvC none) (hNC.prod hBC)
  have hpvC := (ComputableInPolyTime.fst encUnary encNat).comp hvalV
  have hsBvC := (ComputableInPolyTime.snd encUnary encNat).comp hvalV
  have hXrC : ComputableInPolyTime
      (fun p : Graph1DBin × ℕ =>
        rootValBin p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
          (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2))
          (affOffsets p.1.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
            (compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2)))
          ((compRoots p.1.1 (p.1.2.2.1 ++ p.1.2.2.2.1 ++ p.1.2.2.2.2)).getD p.2 p.1.1))
      (encPair encGraph1DBin encUnary) encNat :=
    (computableInPolyTime_rootValBin.comp (((hgC.prod hcompC).prod haffC).prod hrC)).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.binary_two_pow.comp hpvC) hXrC)
        hsBvC)
      hBC)
    hpowNC).of_enc_eq fun _ => rfl

end SuperGridCoordSolvers1D

end Papers.arxiv_2504_04639
