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

public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2506_21175.DecisionProblems
public import Papers.arxiv_2506_21175.Numerical3DM
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_21175.PrefixSumStructure

/-!
# Section 3.1: Strong NP-Completeness of `Min-Σ|Prefixsum|` and `1-WiggleMin`

Formalization of **Theorem 3.7** (`main.tex:466-500`) and **Corollary 3.8** (`main.tex:502-505`) of
`arXiv:2506.21175`: unary-encoded `Min-Σ|Prefixsum|`, constant-time-point `1-WiggleMin` (`ℓ = 2`),
and constant-time-point `Weighted-1-WiggleMin` (`ℓ = 9`) are strongly NP-complete, via
polynomial-time reductions from unary `Numerical3DM`.

## Main definitions

* `Papers.arxiv_2506_21175.n3dmToMinAbsPrefixSum`: polynomial-time reduction from unary
  `Numerical3DM` to unary `MinAbsPrefixSumDecision` (`main.tex:478-479`).
* `Papers.arxiv_2506_21175.n3dmToOneWiggleTwoTime`: polynomial-time reduction to unary
  `PWiggleMinConstTimeDecision 1 2` (`main.tex:502-505`).
* `Papers.arxiv_2506_21175.n3dmToWeightedOneWiggleNineTime`: polynomial-time reduction to unary
  `WeightedPWiggleMinConstTimeDecision 1 9` (`main.tex:502-505`).

## Main results

* `Papers.arxiv_2506_21175.theorem_minAbsPrefixSum_strongly_npComplete`: **Theorem 3.7**
  (`main.tex:466-468`).
* `Papers.arxiv_2506_21175.corollary_oneWiggleMin_constTime_strongly_npComplete` and
  `Papers.arxiv_2506_21175.corollary_weightedOneWiggleMin_constTime_strongly_npComplete`:
  **Corollary 3.8** (`main.tex:503-505`).
-/

public section

namespace Papers.arxiv_2506_21175

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Polynomial-time combinators and instance validation -/

private lemma shPair {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encB) :
    ComputableInPolyTime (fun x => (f x, g x)) encIn (encPair encA encB) :=
  ComputableInPolyTime.pair (enc := encPair encA encB) hf hg

private lemma shCons {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {h : γ → α} {t : γ → List α}
    (hh : ComputableInPolyTime h encIn encA) (ht : ComputableInPolyTime t encIn (encList encA)) :
    ComputableInPolyTime (fun x => h x :: t x) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (shPair hh ht)

private lemma shAppend {α γ : Type} {encIn : γ ↪ List Bool} {encA : α ↪ List Bool}
    {l r : γ → List α}
    (hl : ComputableInPolyTime l encIn (encList encA))
    (hr : ComputableInPolyTime r encIn (encList encA)) :
    ComputableInPolyTime (fun x => l x ++ r x) encIn (encList encA) :=
  (ComputableInPolyTime.listAppend encA).comp (shPair hl hr)

private lemma shAnd {γ : Type} {encIn : γ ↪ List Bool} {p q : γ → Bool}
    (hp : ComputableInPolyTime p encIn encBool) (hq : ComputableInPolyTime q encIn encBool) :
    ComputableInPolyTime (fun x => p x && q x) encIn encBool :=
  (ComputableInPolyTime.of_finite (encIn := encPair encBool encBool)
    (encOut := encBool) (fun b : Bool × Bool => b.1 && b.2)).comp (shPair hp hq)

private lemma shUnaryLt {γ : Type} {encIn : γ ↪ List Bool} {f g : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) (hg : ComputableInPolyTime g encIn encUnary) :
    ComputableInPolyTime (fun x => decide (f x < g x)) encIn encBool := by
  have hbeq := ComputableInPolyTime.unary_beq
    (ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' hf (ComputableInPolyTime.const 1)) hg)
    (ComputableInPolyTime.const 0)
  have hfun : (fun x => decide (f x < g x)) = (fun x => (f x + 1 - g x) == 0) := by
    funext x; by_cases h : f x < g x
    · simp [h]
    · simp [h]; omega
  rwa [hfun]

private def validN3DMForPrefixSum (inst : Numerical3DMInstance) : Bool :=
  (inst.xs.length == inst.ys.length) &&
  (inst.xs.length == inst.zs.length) &&
  (inst.xs.sum + inst.ys.sum + inst.zs.sum == inst.xs.length * inst.bound) &&
  (inst.xs.all fun x => decide (0 < x) && decide (x < inst.bound)) &&
  (inst.ys.all fun y => decide (0 < y) && decide (y < inst.bound)) &&
  (inst.zs.all fun z => decide (0 < z) && decide (z < inst.bound))

private def n3dmPrefixElems (inst : Numerical3DMInstance) : List ℤ :=
  inst.xs.map (fun x : ℕ => (x : ℤ)) ++
  inst.ys.map (fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ)) ++
  inst.zs.map (fun z : ℕ => (z : ℤ) - ((3 * inst.bound : ℕ) : ℤ))

private def n3dmPrefixBound (inst : Numerical3DMInstance) : ℕ :=
  inst.xs.sum + inst.ys.sum + 2 * inst.xs.length * inst.bound

/-- Reduction of **Theorem 3.7** (`main.tex:478-479`): maps a valid `Numerical3DMInstance`
`(X, Y, Z, b)` to `S = X ∪ (Y + 2b) ∪ (Z - 3b)` with bound `∑ X + ∑ Y + 2kb = (∑ |s|) / 2`, and
maps invalid instances to a fixed no-instance. -/
def n3dmToMinAbsPrefixSum (inst : Numerical3DMInstance) : MinAbsPrefixSumInstance :=
  if validN3DMForPrefixSum inst then
    ⟨n3dmPrefixElems inst, n3dmPrefixBound inst⟩
  else
    ⟨[1, -1], 0⟩

/-- Reduction for **Corollary 3.8** (`1-WiggleMin`, `ℓ = 2` time points, `main.tex:502-505`):
composes `n3dmToMinAbsPrefixSum` with the discrete 2-time-point embedding of Lemma 2.1. -/
def n3dmToOneWiggleTwoTime (inst : Numerical3DMInstance) : WiggleMinInstance :=
  if validN3DMForPrefixSum inst then
    let rows :=
      inst.xs.map (fun x => [0, x]) ++
      inst.ys.map (fun y => [0, y + 2 * inst.bound]) ++
      inst.zs.map (fun z => [3 * inst.bound - z, 0])
    ⟨rows, 2, n3dmPrefixBound inst⟩
  else
    ⟨[[0, 1], [1, 0]], 2, 0⟩

/-- Reduction for **Corollary 3.8** (`Weighted-1-WiggleMin`, `ℓ = 9` time points,
`main.tex:502-505`): composes `n3dmToOneWiggleTwoTime` with the discrete Lemma 2.2 embedding using
height `M = 3 * bound + 1`. -/
def n3dmToWeightedOneWiggleNineTime (inst : Numerical3DMInstance) : WiggleMinInstance :=
  if validN3DMForPrefixSum inst then
    let M := 3 * inst.bound + 1
    let rows :=
      inst.xs.map (fun x => [M, M + x, M, M - x, M, M, M, M, M]) ++
      inst.ys.map (fun y =>
        [M, M + (y + 2 * inst.bound), M, M - (y + 2 * inst.bound), M, M, M, M, M]) ++
      inst.zs.map (fun z =>
        [M, M - (3 * inst.bound - z), M, M + (3 * inst.bound - z), M, M, M, M, M])
    ⟨rows, 9, 4 * M * n3dmPrefixBound inst⟩
  else
    ⟨[[2, 3, 2, 1, 2, 2, 2, 2, 2], [2, 1, 2, 3, 2, 2, 2, 2, 2]], 9, 0⟩

/-! ### Polynomial-time computability of the three reductions -/

private lemma shN3dmUnpack :
    ComputableInPolyTime
      (fun inst : Numerical3DMInstance => ((inst.xs, inst.ys), (inst.zs, inst.bound)))
      encNumerical3DMUnary
      (encPair (encPair (encList encUnary) (encList encUnary))
        (encPair (encList encUnary) encUnary)) :=
  ComputableInPolyTime.of_eq fun inst => (encNumerical3DMUnary_apply inst).symm

private lemma shN3dmXs : ComputableInPolyTime (fun i : Numerical3DMInstance => i.xs)
    encNumerical3DMUnary (encList encUnary) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).comp shN3dmUnpack

private lemma shN3dmYs : ComputableInPolyTime (fun i : Numerical3DMInstance => i.ys)
    encNumerical3DMUnary (encList encUnary) :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).comp shN3dmUnpack

private lemma shN3dmZs : ComputableInPolyTime (fun i : Numerical3DMInstance => i.zs)
    encNumerical3DMUnary (encList encUnary) :=
  ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp shN3dmUnpack

private lemma shN3dmBound : ComputableInPolyTime (fun i : Numerical3DMInstance => i.bound)
    encNumerical3DMUnary encUnary :=
  ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp shN3dmUnpack

private lemma computableInPolyTime_validN3DMForPrefixSum :
    ComputableInPolyTime validN3DMForPrefixSum encNumerical3DMUnary encBool := by
  have hxs := shN3dmXs
  have hys := shN3dmYs
  have hzs := shN3dmZs
  have hbd := shN3dmBound
  have hlx : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.xs.length)
      encNumerical3DMUnary encUnary := (ComputableInPolyTime.length_list encUnary).comp hxs
  have hly : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.ys.length)
      encNumerical3DMUnary encUnary := (ComputableInPolyTime.length_list encUnary).comp hys
  have hlz : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.zs.length)
      encNumerical3DMUnary encUnary := (ComputableInPolyTime.length_list encUnary).comp hzs
  have hsx : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.xs.sum)
      encNumerical3DMUnary encUnary := computableInPolyTime_list_unary_sum.comp hxs
  have hsy : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.ys.sum)
      encNumerical3DMUnary encUnary := computableInPolyTime_list_unary_sum.comp hys
  have hsz : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.zs.sum)
      encNumerical3DMUnary encUnary := computableInPolyTime_list_unary_sum.comp hzs
  have hall : ∀ (l : Numerical3DMInstance → List ℕ),
      ComputableInPolyTime l encNumerical3DMUnary (encList encUnary) →
      ComputableInPolyTime
        (fun inst => (l inst).all fun v => decide (0 < v) && decide (v < inst.bound))
        encNumerical3DMUnary encBool := by
    intro l hl
    refine ComputableInPolyTime.allWithInput hl ?_
    have hbd' : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.1.bound)
        (encPair encNumerical3DMUnary encUnary) encUnary :=
      hbd.comp (ComputableInPolyTime.fst encNumerical3DMUnary encUnary)
    exact shAnd
      (shUnaryLt (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.snd encNumerical3DMUnary encUnary))
      (shUnaryLt (ComputableInPolyTime.snd encNumerical3DMUnary encUnary) hbd')
  unfold validN3DMForPrefixSum
  exact shAnd
    (shAnd
      (shAnd
        (shAnd
          (shAnd (ComputableInPolyTime.unary_beq hlx hly)
            (ComputableInPolyTime.unary_beq hlx hlz))
          (ComputableInPolyTime.unary_beq
            (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hsx hsy) hsz)
            (ComputableInPolyTime.unary_mul' hlx hbd)))
        (hall _ hxs))
      (hall _ hys))
    (hall _ hzs)

private lemma computableInPolyTime_n3dmPrefixBound :
    ComputableInPolyTime n3dmPrefixBound encNumerical3DMUnary encUnary := by
  have hxs := shN3dmXs
  have hys := shN3dmYs
  have hbd := shN3dmBound
  have hsx : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.xs.sum)
      encNumerical3DMUnary encUnary := computableInPolyTime_list_unary_sum.comp hxs
  have hsy : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.ys.sum)
      encNumerical3DMUnary encUnary := computableInPolyTime_list_unary_sum.comp hys
  have hlx : ComputableInPolyTime (fun inst : Numerical3DMInstance => inst.xs.length)
      encNumerical3DMUnary encUnary := (ComputableInPolyTime.length_list encUnary).comp hxs
  unfold n3dmPrefixBound
  exact ComputableInPolyTime.unary_add'
    (ComputableInPolyTime.unary_add' hsx hsy)
    (ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hlx) hbd)

private lemma computableInPolyTime_n3dmToMinAbsPrefixSum :
    ComputableInPolyTime n3dmToMinAbsPrefixSum encNumerical3DMUnary encMinAbsPrefixSumUnary := by
  have hxs := shN3dmXs
  have hys := shN3dmYs
  have hzs := shN3dmZs
  have hbd := shN3dmBound
  have hbd' : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.1.bound)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    hbd.comp (ComputableInPolyTime.fst encNumerical3DMUnary encUnary)
  have hv : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.2)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encNumerical3DMUnary encUnary
  have hX' : ComputableInPolyTime
      (fun inst : Numerical3DMInstance => inst.xs.map fun x : ℕ => (x : ℤ))
      encNumerical3DMUnary (encList encIntUnary) := by
    have hbody : ComputableInPolyTime
        (fun p : Numerical3DMInstance × ℕ => (p.2 : ℤ))
        (encPair encNumerical3DMUnary encUnary) encIntUnary := by
      have h := computableInPolyTime_natSub_to_intUnary hv (ComputableInPolyTime.const 0)
      convert h using 1; funext p; omega
    exact ComputableInPolyTime.mapWithInput hxs hbody
  have hY' : ComputableInPolyTime
      (fun inst : Numerical3DMInstance => inst.ys.map fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ))
      encNumerical3DMUnary (encList encIntUnary) := by
    have hbody : ComputableInPolyTime
        (fun p : Numerical3DMInstance × ℕ => ((p.2 + 2 * p.1.bound : ℕ) : ℤ))
        (encPair encNumerical3DMUnary encUnary) encIntUnary := by
      have h := computableInPolyTime_natSub_to_intUnary
        (ComputableInPolyTime.unary_add' hv
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hbd'))
        (ComputableInPolyTime.const 0)
      convert h using 1; funext p; omega
    exact ComputableInPolyTime.mapWithInput hys hbody
  have hZ' : ComputableInPolyTime
      (fun inst : Numerical3DMInstance =>
        inst.zs.map fun z : ℕ => (z : ℤ) - ((3 * inst.bound : ℕ) : ℤ))
      encNumerical3DMUnary (encList encIntUnary) := by
    have hbody : ComputableInPolyTime
        (fun p : Numerical3DMInstance × ℕ => (p.2 : ℤ) - ((3 * p.1.bound : ℕ) : ℤ))
        (encPair encNumerical3DMUnary encUnary) encIntUnary :=
      computableInPolyTime_natSub_to_intUnary hv
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hbd')
    exact ComputableInPolyTime.mapWithInput hzs hbody
  have hS : ComputableInPolyTime n3dmPrefixElems encNumerical3DMUnary (encList encIntUnary) :=
    shAppend (shAppend hX' hY') hZ'
  have hmk : ComputableInPolyTime
      (fun p : List ℤ × ℕ => (⟨p.1, p.2⟩ : MinAbsPrefixSumInstance))
      (encPair (encList encIntUnary) encUnary) encMinAbsPrefixSumUnary :=
    ComputableInPolyTime.of_eq fun p => encMinAbsPrefixSumUnary_apply ⟨p.1, p.2⟩
  have hbody := hmk.comp (shPair hS computableInPolyTime_n3dmPrefixBound)
  unfold n3dmToMinAbsPrefixSum
  exact ComputableInPolyTime.ite' computableInPolyTime_validN3DMForPrefixSum hbody
    (ComputableInPolyTime.const (⟨[1, -1], 0⟩ : MinAbsPrefixSumInstance))

private lemma computableInPolyTime_n3dmToOneWiggleTwoTime :
    ComputableInPolyTime n3dmToOneWiggleTwoTime encNumerical3DMUnary encWiggleMinUnary := by
  have hxs := shN3dmXs
  have hys := shN3dmYs
  have hzs := shN3dmZs
  have hbd := shN3dmBound
  have hbd' : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.1.bound)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    hbd.comp (ComputableInPolyTime.fst encNumerical3DMUnary encUnary)
  have hv : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.2)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encNumerical3DMUnary encUnary
  have hnil : ComputableInPolyTime (fun _ : Numerical3DMInstance × ℕ => ([] : List ℕ))
      (encPair encNumerical3DMUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.const []
  have hX : ComputableInPolyTime
      (fun inst : Numerical3DMInstance => inst.xs.map fun x => [0, x])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hxs
      (shCons (ComputableInPolyTime.const 0) (shCons hv hnil))
  have hY : ComputableInPolyTime
      (fun inst : Numerical3DMInstance => inst.ys.map fun y => [0, y + 2 * inst.bound])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hys
      (shCons (ComputableInPolyTime.const 0)
        (shCons (ComputableInPolyTime.unary_add' hv
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hbd')) hnil))
  have hZ : ComputableInPolyTime
      (fun inst : Numerical3DMInstance => inst.zs.map fun z => [3 * inst.bound - z, 0])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hzs
      (shCons (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hbd') hv)
        (shCons (ComputableInPolyTime.const 0) hnil))
  have hrows := shAppend (shAppend hX hY) hZ
  have hmk : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => (⟨p.1.1, p.1.2, p.2⟩ : WiggleMinInstance))
      (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) encWiggleMinUnary :=
    ComputableInPolyTime.of_eq fun p => encWiggleMinUnary_apply ⟨p.1.1, p.1.2, p.2⟩
  have hbody := hmk.comp (shPair (shPair hrows (ComputableInPolyTime.const 2))
    computableInPolyTime_n3dmPrefixBound)
  unfold n3dmToOneWiggleTwoTime
  exact ComputableInPolyTime.ite' computableInPolyTime_validN3DMForPrefixSum hbody
    (ComputableInPolyTime.const (⟨[[0, 1], [1, 0]], 2, 0⟩ : WiggleMinInstance))

private lemma computableInPolyTime_n3dmToWeightedOneWiggleNineTime :
    ComputableInPolyTime n3dmToWeightedOneWiggleNineTime
      encNumerical3DMUnary encWiggleMinUnary := by
  have hxs := shN3dmXs
  have hys := shN3dmYs
  have hzs := shN3dmZs
  have hbd := shN3dmBound
  have hM : ComputableInPolyTime (fun inst : Numerical3DMInstance => 3 * inst.bound + 1)
      encNumerical3DMUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hbd)
      (ComputableInPolyTime.const 1)
  have hbd' : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.1.bound)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    hbd.comp (ComputableInPolyTime.fst encNumerical3DMUnary encUnary)
  have hM' : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => 3 * p.1.bound + 1)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    hM.comp (ComputableInPolyTime.fst encNumerical3DMUnary encUnary)
  have hv : ComputableInPolyTime (fun p : Numerical3DMInstance × ℕ => p.2)
      (encPair encNumerical3DMUnary encUnary) encUnary :=
    ComputableInPolyTime.snd encNumerical3DMUnary encUnary
  have hnil : ComputableInPolyTime (fun _ : Numerical3DMInstance × ℕ => ([] : List ℕ))
      (encPair encNumerical3DMUnary encUnary) (encList encUnary) :=
    ComputableInPolyTime.const []
  have htail5 : ComputableInPolyTime
      (fun p : Numerical3DMInstance × ℕ =>
        let M := 3 * p.1.bound + 1
        [M, M, M, M, M])
      (encPair encNumerical3DMUnary encUnary) (encList encUnary) :=
    shCons hM' (shCons hM' (shCons hM' (shCons hM' (shCons hM' hnil))))
  have mkRow (a b : Numerical3DMInstance × ℕ → ℕ)
      (ha : ComputableInPolyTime a (encPair encNumerical3DMUnary encUnary) encUnary)
      (hb : ComputableInPolyTime b (encPair encNumerical3DMUnary encUnary) encUnary) :
      ComputableInPolyTime
        (fun p : Numerical3DMInstance × ℕ =>
          let M := 3 * p.1.bound + 1
          [M, a p, M, b p, M, M, M, M, M])
        (encPair encNumerical3DMUnary encUnary) (encList encUnary) :=
    shCons hM' (shCons ha (shCons hM' (shCons hb htail5)))
  have hX : ComputableInPolyTime (fun inst : Numerical3DMInstance =>
      let M := 3 * inst.bound + 1
      inst.xs.map fun x => [M, M + x, M, M - x, M, M, M, M, M])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hxs
      (mkRow _ _ (ComputableInPolyTime.unary_add' hM' hv)
        (ComputableInPolyTime.unary_sub' hM' hv))
  have hYshift := ComputableInPolyTime.unary_add' hv
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hbd')
  have hY : ComputableInPolyTime (fun inst : Numerical3DMInstance =>
      let M := 3 * inst.bound + 1
      inst.ys.map fun y =>
        [M, M + (y + 2 * inst.bound), M, M - (y + 2 * inst.bound), M, M, M, M, M])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hys
      (mkRow _ _ (ComputableInPolyTime.unary_add' hM' hYshift)
        (ComputableInPolyTime.unary_sub' hM' hYshift))
  have hZshift := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 3) hbd') hv
  have hZ : ComputableInPolyTime (fun inst : Numerical3DMInstance =>
      let M := 3 * inst.bound + 1
      inst.zs.map fun z =>
        [M, M - (3 * inst.bound - z), M, M + (3 * inst.bound - z), M, M, M, M, M])
      encNumerical3DMUnary (encList (encList encUnary)) :=
    ComputableInPolyTime.mapWithInput hzs
      (mkRow _ _ (ComputableInPolyTime.unary_sub' hM' hZshift)
        (ComputableInPolyTime.unary_add' hM' hZshift))
  have hrows := shAppend (shAppend hX hY) hZ
  have hbdOut := ComputableInPolyTime.unary_mul'
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4) hM)
    computableInPolyTime_n3dmPrefixBound
  have hmk : ComputableInPolyTime
      (fun p : (List (List ℕ) × ℕ) × ℕ => (⟨p.1.1, p.1.2, p.2⟩ : WiggleMinInstance))
      (encPair (encPair (encList (encList encUnary)) encUnary) encUnary) encWiggleMinUnary :=
    ComputableInPolyTime.of_eq fun p => encWiggleMinUnary_apply ⟨p.1.1, p.1.2, p.2⟩
  have hbody := hmk.comp (shPair (shPair hrows (ComputableInPolyTime.const 9)) hbdOut)
  unfold n3dmToWeightedOneWiggleNineTime
  exact ComputableInPolyTime.ite' computableInPolyTime_validN3DMForPrefixSum hbody
    (ComputableInPolyTime.const
      (⟨[[2, 3, 2, 1, 2, 2, 2, 2, 2], [2, 1, 2, 3, 2, 2, 2, 2, 2]], 9, 0⟩ : WiggleMinInstance))

/-! ### Correctness of Theorem 3.7 and Corollary 3.8 -/

private lemma list_sum_eq_fin_sum_nat (l : List ℕ) :
    (l.sum : ℝ) = ∑ i : Fin l.length, (l[i.val] : ℝ) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.sum_cons, Nat.cast_add, ih]
    change (a : ℝ) + ∑ i : Fin t.length, (t[i.val] : ℝ) =
      ∑ i : Fin (t.length + 1), ((a :: t)[i.val] : ℝ)
    rw [Fin.sum_univ_succ]; rfl

private lemma validN3DM_of_mem {inst : Numerical3DMInstance} (h : inst ∈ Numerical3DM) :
    validN3DMForPrefixSum inst = true := by
  rw [mem_numerical3DM_iff] at h
  obtain ⟨hxy, hxz, hxs, hys, hzs, πY, πZ, hsum⟩ := h
  have htot : inst.xs.sum + inst.ys.sum + inst.zs.sum = inst.xs.length * inst.bound := by
    have hsum_fin : ∀ (l : List ℕ), l.sum = ∑ i : Fin l.length, l[i.val] := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.sum_cons, ih]
        change a + ∑ i : Fin t.length, t[i.val] = ∑ i : Fin (t.length + 1), (a :: t)[i.val]
        rw [Fin.sum_univ_succ]; rfl
    have hsumY : inst.ys.sum = ∑ i : Fin inst.xs.length, inst.ys.getD (πY i).val 0 := by
      rw [hsum_fin inst.ys]
      let e : Fin inst.xs.length ≃ Fin inst.ys.length := πY.trans (finCongr hxy)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (πY i).val < inst.ys.length := by omega
      rw [List.getD_eq_getElem _ _ hlt]; rfl
    have hsumZ : inst.zs.sum = ∑ i : Fin inst.xs.length, inst.zs.getD (πZ i).val 0 := by
      rw [hsum_fin inst.zs]
      let e : Fin inst.xs.length ≃ Fin inst.zs.length := πZ.trans (finCongr hxz)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hlt : (πZ i).val < inst.zs.length := by omega
      rw [List.getD_eq_getElem _ _ hlt]; rfl
    have hsumX : inst.xs.sum = ∑ i : Fin inst.xs.length, inst.xs.getD i.val 0 := by
      rw [hsum_fin inst.xs]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.getD_eq_getElem _ _ i.isLt]
    rw [hsumX, hsumY, hsumZ, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hconst :
        ∑ i : Fin inst.xs.length,
          (inst.xs.getD i.val 0 + inst.ys.getD (πY i).val 0 + inst.zs.getD (πZ i).val 0) =
        ∑ _i : Fin inst.xs.length, inst.bound :=
      Finset.sum_congr rfl fun i _ => hsum i
    rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp only [validN3DMForPrefixSum, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hxy, hxz⟩, htot⟩, hxs⟩, hys⟩, hzs⟩

private lemma noInst_prefixSum : (⟨[1, -1], 0⟩ : MinAbsPrefixSumInstance) ∉
    MinAbsPrefixSumDecision := by
  rw [mem_minAbsPrefixSumDecision_iff]
  rintro ⟨π, hle⟩
  have hlb := lemma_lowerbound
    (fun i : Fin ([1, -1] : List ℤ).length => (([1, -1] : List ℤ)[i.val] : ℝ)) π
  have hsum : (∑ i : Fin ([1, -1] : List ℤ).length,
      |(([1, -1] : List ℤ)[i.val] : ℝ)|) = 2 := by
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two,
      Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ]
    norm_num
  rw [hsum] at hlb
  norm_num at hlb hle
  linarith

private lemma n3dmPrefixElems_length {inst : Numerical3DMInstance}
    (hxy : inst.xs.length = inst.ys.length) (hxz : inst.xs.length = inst.zs.length) :
    (n3dmPrefixElems inst).length = 3 * inst.xs.length := by
  simp only [n3dmPrefixElems, List.length_append, List.length_map]
  omega

private lemma n3dmPrefixElems_getElem {inst : Numerical3DMInstance}
    (hxy : inst.xs.length = inst.ys.length) (hxz : inst.xs.length = inst.zs.length)
    (i : ℕ) (hi : i < (n3dmPrefixElems inst).length) :
    let k := inst.xs.length
    ((n3dmPrefixElems inst)[i] : ℝ) =
      if h1 : i < k then (inst.xs[i]'(by omega) : ℝ)
      else if h2 : i < 2 * k then (inst.ys[i - k]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)
      else (inst.zs[i - 2 * k]'(by have := n3dmPrefixElems_length hxy hxz; omega) : ℝ) -
        3 * (inst.bound : ℝ) := by
  intro k
  have hlen := n3dmPrefixElems_length hxy hxz
  dsimp only [n3dmPrefixElems] at hi ⊢
  split_ifs with h1 h2
  · have hlt : i < (inst.xs.map (fun x : ℕ => (x : ℤ)) ++
        inst.ys.map (fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ))).length := by
      simp; omega
    rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; omega),
      List.getElem_map]
    push_cast; rfl
  · have hlt : i < (inst.xs.map (fun x : ℕ => (x : ℤ)) ++
        inst.ys.map (fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ))).length := by
      simp [hxy]; omega
    have hge : (inst.xs.map (fun x : ℕ => (x : ℤ))).length ≤ i := by simp; omega
    rw [List.getElem_append_left hlt, List.getElem_append_right hge, List.getElem_map]
    simp only [List.length_map]; push_cast; rfl
  · have hge : (inst.xs.map (fun x : ℕ => (x : ℤ)) ++
        inst.ys.map (fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ))).length ≤ i := by
      simp [hxy]; omega
    rw [List.getElem_append_right hge, List.getElem_map]
    have hsub : i - (inst.xs.map (fun x : ℕ => (x : ℤ)) ++
        inst.ys.map (fun y : ℕ => ((y + 2 * inst.bound : ℕ) : ℤ))).length = i - 2 * k := by
      simp [hxy]; omega
    simp only [hsub]; push_cast; rfl

private def finThreeMulEquiv (k : ℕ) : Fin (3 * k) ≃ Fin 3 × Fin k where
  toFun i :=
    (⟨i.val / k, by
        have hi := i.isLt
        have hkpos : 0 < k := by omega
        exact Nat.div_lt_of_lt_mul (by omega)⟩,
      ⟨i.val % k, Nat.mod_lt _ (by have := i.isLt; omega)⟩)
  invFun p := ⟨p.1.val * k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
  left_inv i := by
    ext; dsimp
    have hk : 0 < k := by have := i.isLt; omega
    have := Nat.div_add_mod i.val k; nlinarith
  right_inv p := by
    have hk : 0 < k := by have := p.2.isLt; omega
    ext <;> dsimp
    · rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]

private lemma valid_prefixSum_structure {inst : Numerical3DMInstance}
    (hval : validN3DMForPrefixSum inst = true) :
    let S : Fin (n3dmPrefixElems inst).length → ℝ := fun i => ((n3dmPrefixElems inst)[i.val] : ℝ)
    IsNiceInstance S ∧ (∑ i, |S i|) / 2 = (n3dmPrefixBound inst : ℝ) := by
  intro S
  simp only [validN3DMForPrefixSum, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at hval
  obtain ⟨⟨⟨⟨⟨hxy, hxz⟩, htot⟩, hxs⟩, hys⟩, hzs⟩ := hval
  set k := inst.xs.length
  have hlen : (n3dmPrefixElems inst).length = 3 * k := n3dmPrefixElems_length hxy hxz
  have hS_get : ∀ i : Fin (n3dmPrefixElems inst).length,
      S i =
        if h1 : i.val < k then (inst.xs[i.val]'(by omega) : ℝ)
        else if h2 : i.val < 2 * k then (inst.ys[i.val - k]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)
        else (inst.zs[i.val - 2 * k]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) :=
    fun i => n3dmPrefixElems_getElem hxy hxz i.val i.isLt
  have hsplit_sum : ∀ (g : Fin (n3dmPrefixElems inst).length → ℝ),
      ∑ i : Fin (n3dmPrefixElems inst).length, g i =
        (∑ j : Fin k, g ⟨j.val, by omega⟩) +
        (∑ j : Fin k, g ⟨k + j.val, by omega⟩) +
        (∑ j : Fin k, g ⟨2 * k + j.val, by omega⟩) := by
    intro g
    let e : Fin (n3dmPrefixElems inst).length ≃ Fin 3 × Fin k :=
      (finCongr hlen).trans (finThreeMulEquiv k)
    rw [Fintype.sum_equiv e g (fun p => g (e.symm p)) (fun i => by simp)]
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    have h0 : ∀ j : Fin k, e.symm (0, j) = ⟨j.val, by omega⟩ := fun j => by
      ext; simp [e, finThreeMulEquiv]
    have h1 : ∀ j : Fin k, e.symm (1, j) = ⟨k + j.val, by omega⟩ := fun j => by
      ext; simp [e, finThreeMulEquiv]
    have h2 : ∀ j : Fin k, e.symm (2, j) = ⟨2 * k + j.val, by omega⟩ := fun j => by
      ext; simp [e, finThreeMulEquiv]
    simp_rw [h0, h1, h2]
  have hS0 : ∀ j : Fin k, S ⟨j.val, by omega⟩ = (inst.xs[j.val] : ℝ) := fun j => by
    rw [hS_get]; simp [j.isLt]
  have hS1 : ∀ j : Fin k,
      S ⟨k + j.val, by omega⟩ = (inst.ys[j.val]'(by omega) : ℝ) + 2 * (inst.bound : ℝ) := by
    intro j; rw [hS_get]
    have h1 : ¬ k + j.val < k := by omega
    have h2 : k + j.val < 2 * k := by omega
    simp [h1, h2]
  have hS2 : ∀ j : Fin k,
      S ⟨2 * k + j.val, by omega⟩ = (inst.zs[j.val]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) := by
    intro j; rw [hS_get]
    have h1 : ¬ 2 * k + j.val < k := by omega
    have h2 : ¬ 2 * k + j.val < 2 * k := by omega
    simp [h1, h2]
  have hsumX : ∑ j : Fin k, (inst.xs[j.val] : ℝ) = (inst.xs.sum : ℝ) :=
    (list_sum_eq_fin_sum_nat inst.xs).symm
  have hsumY : ∑ j : Fin k, (inst.ys[j.val]'(by omega) : ℝ) = (inst.ys.sum : ℝ) := by
    rw [list_sum_eq_fin_sum_nat inst.ys]
    exact Fintype.sum_equiv (finCongr hxy) _ _ fun j => rfl
  have hsumZ : ∑ j : Fin k, (inst.zs[j.val]'(by omega) : ℝ) = (inst.zs.sum : ℝ) := by
    rw [list_sum_eq_fin_sum_nat inst.zs]
    exact Fintype.sum_equiv (finCongr hxz) _ _ fun j => rfl
  have htotR : (inst.xs.sum : ℝ) + (inst.ys.sum : ℝ) + (inst.zs.sum : ℝ) =
      (k : ℝ) * (inst.bound : ℝ) := by exact_mod_cast htot
  have hsum0 : ∑ i, S i = 0 := by
    rw [hsplit_sum]
    simp_rw [hS0, hS1, hS2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsumX, hsumY, hsumZ]
    linarith
  have hsign : ∀ i : Fin (n3dmPrefixElems inst).length,
      (i.val < 2 * k → 0 < S i) ∧ (2 * k ≤ i.val → S i < 0) := by
    intro i
    rw [hS_get]
    constructor
    · intro hlt
      split_ifs with h1
      · have hpos := (hxs _ (List.getElem_mem (show i.val < inst.xs.length by omega))).1
        exact_mod_cast hpos
      · have hpos := (hys _ (List.getElem_mem (show i.val - k < inst.ys.length by omega))).1
        have hposR : (0 : ℝ) < (inst.ys[i.val - k]'(by omega) : ℝ) := by exact_mod_cast hpos
        have hb0 : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
        linarith
    · intro hge
      have h1 : ¬ i.val < k := by omega
      have h2 : ¬ i.val < 2 * k := by omega
      simp only [h1, h2, ↓reduceDIte]
      have hltb := (hzs _ (List.getElem_mem (show i.val - 2 * k < inst.zs.length by omega))).2
      have hltbR : (inst.zs[i.val - 2 * k]'(by omega) : ℝ) < (inst.bound : ℝ) := by
        exact_mod_cast hltb
      have hb0 : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
      linarith
  have hpos_card : (Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => 0 < S i).card =
      2 * ((n3dmPrefixElems inst).length / 3) := by
    have heq : (Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => 0 < S i) =
        Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => i.val < 2 * k := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hp => by by_contra hge; linarith [(hsign i).2 (by omega)], (hsign i).1⟩
    rw [heq, (Finset.card_bij (fun (i : Fin (n3dmPrefixElems inst).length) hi =>
        (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin (2 * k)))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩,
        rfl⟩)).trans
      (by rw [Finset.card_univ, Fintype.card_fin]), hlen]
    omega
  have hneg_card : (Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => S i < 0).card =
      (n3dmPrefixElems inst).length / 3 := by
    have heq : (Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => S i < 0) =
        Finset.univ.filter fun i : Fin (n3dmPrefixElems inst).length => 2 * k ≤ i.val := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hn => by by_contra hlt; linarith [(hsign i).1 (by omega)], (hsign i).2⟩
    rw [heq, (Finset.card_bij (fun (i : Fin (n3dmPrefixElems inst).length) hi =>
        (⟨i.val - 2 * k, by have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv : a.val - 2 * k = b.val - 2 * k := by simpa using congrArg Fin.val h
        exact Fin.ext (by omega))
      (fun j _ => ⟨⟨2 * k + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by ext; dsimp; omega⟩)).trans
      (by rw [Finset.card_univ, Fintype.card_fin]), hlen]
    omega
  have habs_sum : (∑ i, |S i|) / 2 = (n3dmPrefixBound inst : ℝ) := by
    rw [hsplit_sum]
    have ha0 : ∀ j : Fin k, |S ⟨j.val, by omega⟩| = (inst.xs[j.val] : ℝ) := fun j => by
      rw [abs_of_pos ((hsign ⟨j.val, by omega⟩).1 (by dsimp; omega)), hS0]
    have ha1 : ∀ j : Fin k,
        |S ⟨k + j.val, by omega⟩| = (inst.ys[j.val]'(by omega) : ℝ) + 2 * (inst.bound : ℝ) :=
      fun j => by
        rw [abs_of_pos ((hsign ⟨k + j.val, by omega⟩).1 (by dsimp; omega)), hS1]
    have ha2 : ∀ j : Fin k,
        |S ⟨2 * k + j.val, by omega⟩| = 3 * (inst.bound : ℝ) - (inst.zs[j.val]'(by omega) : ℝ) :=
      fun j => by
        rw [abs_of_neg ((hsign ⟨2 * k + j.val, by omega⟩).2 (by dsimp; omega)), hS2]; ring
    simp_rw [ha0, ha1, ha2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsumX, hsumY, hsumZ]
    unfold n3dmPrefixBound
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    change ((inst.xs.sum : ℝ) + ((inst.ys.sum : ℝ) + (k : ℝ) * (2 * (inst.bound : ℝ))) +
      ((k : ℝ) * (3 * (inst.bound : ℝ)) - (inst.zs.sum : ℝ))) / 2 =
      (inst.xs.sum : ℝ) + (inst.ys.sum : ℝ) + 2 * (k : ℝ) * (inst.bound : ℝ)
    linarith
  exact ⟨(isNiceInstance_iff S).mpr ⟨hsum0, ⟨k, hlen⟩, hpos_card, hneg_card⟩, habs_sum⟩

private lemma n3dmToMinAbsPrefixSum_mem_iff (inst : Numerical3DMInstance) :
    n3dmToMinAbsPrefixSum inst ∈ MinAbsPrefixSumDecision ↔ inst ∈ Numerical3DM := by
  by_cases hval : validN3DMForPrefixSum inst = true
  · simp only [n3dmToMinAbsPrefixSum, hval, ↓reduceIte, mem_minAbsPrefixSumDecision_iff,
      mem_numerical3DM_iff]
    obtain ⟨hNice, habs⟩ := valid_prefixSum_structure hval
    have hval' := hval
    simp only [validN3DMForPrefixSum, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hval'
    obtain ⟨⟨⟨⟨⟨hxy, hxz⟩, htot⟩, hxs⟩, hys⟩, hzs⟩ := hval'
    set k := inst.xs.length
    set S : Fin (n3dmPrefixElems inst).length → ℝ := fun i => ((n3dmPrefixElems inst)[i.val] : ℝ)
    have hlen : (n3dmPrefixElems inst).length = 3 * k := n3dmPrefixElems_length hxy hxz
    have hS_get : ∀ i : Fin (n3dmPrefixElems inst).length,
        S i =
          if h1 : i.val < k then (inst.xs[i.val]'(by omega) : ℝ)
          else if h2 : i.val < 2 * k then
            (inst.ys[i.val - k]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)
          else (inst.zs[i.val - 2 * k]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) :=
      fun i => n3dmPrefixElems_getElem hxy hxz i.val i.isLt
    constructor
    · rintro ⟨π, hcost⟩
      refine ⟨hxy, hxz, hxs, hys, hzs, ?_⟩
      have hba : IsBoundAchieving S π :=
        (isBoundAchieving_iff S π).mpr (le_antisymm (by linarith) (lemma_lowerbound S π))
      have htriple : ∀ m : Fin k,
          2 * k ≤ (π ⟨3 * m.val + 1, by omega⟩).val ∧
          (((π ⟨3 * m.val, by omega⟩).val < k ∧
              k ≤ (π ⟨3 * m.val + 2, by omega⟩).val ∧ (π ⟨3 * m.val + 2, by omega⟩).val < 2 * k) ∨
           ((π ⟨3 * m.val + 2, by omega⟩).val < k ∧
              k ≤ (π ⟨3 * m.val, by omega⟩).val ∧ (π ⟨3 * m.val, by omega⟩).val < 2 * k)) ∧
          S (π ⟨3 * m.val, by omega⟩) + S (π ⟨3 * m.val + 1, by omega⟩) +
            S (π ⟨3 * m.val + 2, by omega⟩) = 0 := by
        intro m
        have hs0 := lemma_sign_properties hNice hba ⟨3 * m.val, by omega⟩
        have hs1 := lemma_sign_properties hNice hba ⟨3 * m.val + 1, by omega⟩
        have hs2 := lemma_sign_properties hNice hba ⟨3 * m.val + 2, by omega⟩
        have hpos0 : 0 < S (π ⟨3 * m.val, by omega⟩) := hs0.1.mpr (Or.inr (by dsimp; omega))
        have hneg1 : S (π ⟨3 * m.val + 1, by omega⟩) < 0 := hs1.2.1.mpr (by dsimp; omega)
        have hpos2 : 0 < S (π ⟨3 * m.val + 2, by omega⟩) := hs2.1.mpr (Or.inl (by dsimp; omega))
        have hp_end : prefixSum S π (3 * m.val + 3) = 0 := hs2.2.2 (by dsimp; omega)
        have hp_start : prefixSum S π (3 * m.val) = 0 := by
          rcases Nat.eq_zero_or_pos m.val with hm0 | hmpos
          · simp [hm0]
          · have hprev := lemma_sign_properties hNice hba ⟨3 * m.val - 1, by omega⟩
            have h0 := hprev.2.2 (by dsimp; omega)
            have heq : 3 * m.val - 1 + 1 = 3 * m.val := by omega
            rwa [heq] at h0
        have hsum3 : S (π ⟨3 * m.val, by omega⟩) + S (π ⟨3 * m.val + 1, by omega⟩) +
            S (π ⟨3 * m.val + 2, by omega⟩) = 0 := by
          have st0 := prefixSum_succ S π ⟨3 * m.val, by omega⟩
          have st1 := prefixSum_succ S π ⟨3 * m.val + 1, by omega⟩
          have st2 := prefixSum_succ S π ⟨3 * m.val + 2, by omega⟩
          dsimp only at st0 st1 st2
          linarith
        have hidx_pos : ∀ i : Fin (n3dmPrefixElems inst).length, 0 < S i → i.val < 2 * k := by
          intro i hp; by_contra hge
          rw [hS_get] at hp
          have h1 : ¬ i.val < k := by omega
          have h2 : ¬ i.val < 2 * k := by omega
          simp only [h1, h2, ↓reduceDIte] at hp
          have hltb : (inst.zs[i.val - 2 * k]'(by omega) : ℝ) < (inst.bound : ℝ) := by
            exact_mod_cast (hzs _ (List.getElem_mem _)).2
          have hb0 : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
          linarith
        have hidx_neg : ∀ i : Fin (n3dmPrefixElems inst).length, S i < 0 → 2 * k ≤ i.val := by
          intro i hn; by_contra hlt
          rw [hS_get] at hn
          split_ifs at hn with h1 h2
          · have hpos : (0 : ℝ) < (inst.xs[i.val]'(by omega) : ℝ) := by
              exact_mod_cast (hxs _ (List.getElem_mem _)).1
            linarith
          · have hpos : (0 : ℝ) < (inst.ys[i.val - k]'(by omega) : ℝ) := by
              exact_mod_cast (hys _ (List.getElem_mem _)).1
            have hb0 : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
            linarith
          · omega
        have h1_ge : 2 * k ≤ (π ⟨3 * m.val + 1, by omega⟩).val := hidx_neg _ hneg1
        have h0_lt : (π ⟨3 * m.val, by omega⟩).val < 2 * k := hidx_pos _ hpos0
        have h2_lt : (π ⟨3 * m.val + 2, by omega⟩).val < 2 * k := hidx_pos _ hpos2
        have hv_bnd : 2 * (inst.bound : ℝ) < -S (π ⟨3 * m.val + 1, by omega⟩) ∧
            -S (π ⟨3 * m.val + 1, by omega⟩) < 3 * (inst.bound : ℝ) := by
          rw [hS_get]
          have ha : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < k := by omega
          have hb : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < 2 * k := by omega
          simp only [ha, hb, ↓reduceDIte]
          have hz_rng := hzs _ (List.getElem_mem (show (π ⟨3 * m.val + 1, by omega⟩).val - 2 * k <
            inst.zs.length by omega))
          have h1 : (0 : ℝ) < (inst.zs[(π ⟨3 * m.val + 1, by omega⟩).val - 2 * k]'(by omega) : ℝ) :=
            by exact_mod_cast hz_rng.1
          have h2 : (inst.zs[(π ⟨3 * m.val + 1, by omega⟩).val - 2 * k]'(by omega) : ℝ) <
              (inst.bound : ℝ) := by exact_mod_cast hz_rng.2
          constructor <;> linarith
        refine ⟨h1_ge, ?_, hsum3⟩
        by_cases h0k : (π ⟨3 * m.val, by omega⟩).val < k
        · left
          refine ⟨h0k, ?_, h2_lt⟩
          by_contra h2k
          have hu : S (π ⟨3 * m.val, by omega⟩) < (inst.bound : ℝ) := by
            rw [hS_get]; simp only [h0k, ↓reduceDIte]
            exact_mod_cast (hxs _ (List.getElem_mem _)).2
          have hw : S (π ⟨3 * m.val + 2, by omega⟩) < (inst.bound : ℝ) := by
            rw [hS_get]; simp only [show (π ⟨3 * m.val +
              2, by omega⟩).val < k by omega, ↓reduceDIte]
            exact_mod_cast (hxs _ (List.getElem_mem _)).2
          linarith
        · right
          refine ⟨?_, by omega, h0_lt⟩
          by_contra h2k
          have hu : 2 * (inst.bound : ℝ) < S (π ⟨3 * m.val, by omega⟩) := by
            rw [hS_get]; simp only [h0k, h0_lt, ↓reduceDIte]
            have hp : (0 : ℝ) < (inst.ys[(π ⟨3 * m.val, by omega⟩).val - k]'(by omega) : ℝ) := by
              exact_mod_cast (hys _ (List.getElem_mem _)).1
            linarith
          have hw : 2 * (inst.bound : ℝ) < S (π ⟨3 * m.val + 2, by omega⟩) := by
            rw [hS_get]; simp only [h2k, h2_lt, ↓reduceDIte]
            have hp : (0 : ℝ) < (inst.ys[(π ⟨3 * m.val +
              2, by omega⟩).val - k]'(by omega) : ℝ) := by
              exact_mod_cast (hys _ (List.getElem_mem _)).1
            linarith
          have hb0 : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
          linarith
      -- Extract bijections `fX, fY, fZ : Fin k ≃ Fin k` from the `k` triples.
      let gX : Fin k → Fin k := fun m =>
        if h : (π ⟨3 * m.val, by omega⟩).val < k then ⟨(π ⟨3 * m.val, by omega⟩).val, h⟩
        else ⟨(π ⟨3 * m.val + 2, by omega⟩).val, by
          rcases (htriple m).2.1 with ⟨h0, -⟩ | ⟨h2, -⟩
          · exact absurd h0 h
          · exact h2⟩
      let gY : Fin k → Fin k := fun m =>
        if h : (π ⟨3 * m.val, by omega⟩).val < k then
          ⟨(π ⟨3 * m.val + 2, by omega⟩).val - k, by
            rcases (htriple m).2.1 with ⟨-, -, h2⟩ | ⟨-, h0, -⟩
            · omega
            · omega⟩
        else
          ⟨(π ⟨3 * m.val, by omega⟩).val - k, by
            rcases (htriple m).2.1 with ⟨h0, -⟩ | ⟨-, -, h0⟩
            · exact absurd h0 h
            · omega⟩
      let gZ : Fin k → Fin k := fun m =>
        ⟨(π ⟨3 * m.val + 1, by omega⟩).val - 2 * k, by
          have := (htriple m).1; have := (π ⟨3 * m.val + 1, by omega⟩).isLt; omega⟩
      have hgX_inj : Function.Injective gX := by
        intro m₁ m₂ heq
        have hv : (gX m₁).val = (gX m₂).val := congrArg Fin.val heq
        dsimp only [gX] at hv
        split_ifs at hv with h₁ h₂ h₂
        · have hπeq := π.injective (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
        · have hπeq := π.injective (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
        · have hπeq := π.injective (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
        · have hπeq := π.injective (Fin.ext hv)
          exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
      have hgY_inj : Function.Injective gY := by
        intro m₁ m₂ heq
        have hv : (gY m₁).val = (gY m₂).val := congrArg Fin.val heq
        dsimp only [gY] at hv
        split_ifs at hv with h₁ h₂ h₂ <;> dsimp only at hv
        · rcases (htriple m₁).2.1 with ⟨-, h1ge, -⟩ | ⟨-, h1ge, -⟩ <;> try omega
          rcases (htriple m₂).2.1 with ⟨-, h2ge, -⟩ | ⟨-, h2ge, -⟩ <;> try omega
          have hπeq := π.injective (Fin.ext (show (π ⟨3 * m₁.val + 2, by omega⟩).val =
            (π ⟨3 * m₂.val + 2, by omega⟩).val by omega))
          exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
        · rcases (htriple m₁).2.1 with ⟨-, h1ge, -⟩ | ⟨-, h1ge, -⟩ <;> try omega
          rcases (htriple m₂).2.1 with ⟨h2lt, -⟩ | ⟨-, h2ge, -⟩
          · exact absurd h2lt h₂
          · have hπeq := π.injective (Fin.ext (show (π ⟨3 * m₁.val + 2, by omega⟩).val =
              (π ⟨3 * m₂.val, by omega⟩).val by omega))
            have := congrArg Fin.val hπeq; dsimp at this; omega
        · rcases (htriple m₁).2.1 with ⟨h1lt, -⟩ | ⟨-, h1ge, -⟩
          · exact absurd h1lt h₁
          · rcases (htriple m₂).2.1 with ⟨-, h2ge, -⟩ | ⟨-, h2ge, -⟩ <;> try omega
            have hπeq := π.injective (Fin.ext (show (π ⟨3 * m₁.val, by omega⟩).val =
              (π ⟨3 * m₂.val + 2, by omega⟩).val by omega))
            have := congrArg Fin.val hπeq; dsimp at this; omega
        · rcases (htriple m₁).2.1 with ⟨h1lt, -⟩ | ⟨-, h1ge, -⟩
          · exact absurd h1lt h₁
          · rcases (htriple m₂).2.1 with ⟨h2lt, -⟩ | ⟨-, h2ge, -⟩
            · exact absurd h2lt h₂
            · have hπeq := π.injective (Fin.ext (show (π ⟨3 * m₁.val, by omega⟩).val =
                (π ⟨3 * m₂.val, by omega⟩).val by omega))
              exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
      have hgZ_inj : Function.Injective gZ := by
        intro m₁ m₂ heq
        have hv : (gZ m₁).val = (gZ m₂).val := congrArg Fin.val heq
        dsimp only [gZ] at hv
        have h1 := (htriple m₁).1
        have h2 := (htriple m₂).1
        have hπeq := π.injective (Fin.ext (show (π ⟨3 * m₁.val + 1, by omega⟩).val =
          (π ⟨3 * m₂.val + 1, by omega⟩).val by omega))
        exact Fin.ext (by have := congrArg Fin.val hπeq; dsimp at this; omega)
      let eX : Fin k ≃ Fin k := Equiv.ofBijective gX
        ((Fintype.bijective_iff_injective_and_card gX).mpr ⟨hgX_inj, rfl⟩)
      let eY : Fin k ≃ Fin k := Equiv.ofBijective gY
        ((Fintype.bijective_iff_injective_and_card gY).mpr ⟨hgY_inj, rfl⟩)
      let eZ : Fin k ≃ Fin k := Equiv.ofBijective gZ
        ((Fintype.bijective_iff_injective_and_card gZ).mpr ⟨hgZ_inj, rfl⟩)
      refine ⟨eX.symm.trans eY, eX.symm.trans eZ, fun i => ?_⟩
      simp only [Equiv.trans_apply]
      generalize hm_eq : eX.symm i = m
      have hmX : gX m = i := by rw [← hm_eq]; exact eX.apply_symm_apply i
      have hsum3 := (htriple m).2.2
      have h1_ge := (htriple m).1
      have hSz : S (π ⟨3 * m.val + 1, by omega⟩) =
          (inst.zs[(gZ m).val]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) := by
        rw [hS_get]
        have ha : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < k := by omega
        have hb : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < 2 * k := by omega
        simp only [ha, hb, ↓reduceDIte]; rfl
      have hSxy : S (π ⟨3 * m.val, by omega⟩) + S (π ⟨3 * m.val + 2, by omega⟩) =
          (inst.xs[(gX m).val] : ℝ) +
          ((inst.ys[(gY m).val]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)) := by
        by_cases h0k : (π ⟨3 * m.val, by omega⟩).val < k
        · rcases (htriple m).2.1 with ⟨-, h2ge, h2lt⟩ | ⟨-, h0ge, -⟩
          · have hgX_v : (gX m).val = (π ⟨3 * m.val, by omega⟩).val := by simp [gX, h0k]
            have hgY_v : (gY m).val = (π ⟨3 * m.val + 2, by omega⟩).val - k := by simp [gY, h0k]
            have hx_eq : inst.xs[(π ⟨3 * m.val, by omega⟩).val]'(by omega) =
                inst.xs[(gX m).val] := by congr 1; exact hgX_v.symm
            have hy_eq : inst.ys[(π ⟨3 * m.val + 2, by omega⟩).val - k]'(by omega) =
                inst.ys[(gY m).val]'(by omega) := by congr 1; exact hgY_v.symm
            rw [hS_get, hS_get]
            have h2nk : ¬ (π ⟨3 * m.val + 2, by omega⟩).val < k := by omega
            simp only [h0k, h2nk, h2lt, ↓reduceDIte]
            rw [hx_eq, hy_eq]
          · omega
        · rcases (htriple m).2.1 with ⟨h0lt, -⟩ | ⟨h2lt, h0ge, h0lt⟩
          · exact absurd h0lt h0k
          · have hgX_v : (gX m).val = (π ⟨3 * m.val + 2, by omega⟩).val := by simp [gX, h0k]
            have hgY_v : (gY m).val = (π ⟨3 * m.val, by omega⟩).val - k := by simp [gY, h0k]
            have hx_eq : inst.xs[(π ⟨3 * m.val + 2, by omega⟩).val]'(by omega) =
                inst.xs[(gX m).val] := by congr 1; exact hgX_v.symm
            have hy_eq : inst.ys[(π ⟨3 * m.val, by omega⟩).val - k]'(by omega) =
                inst.ys[(gY m).val]'(by omega) := by congr 1; exact hgY_v.symm
            rw [hS_get, hS_get]
            simp only [h0k, h0lt, h2lt, ↓reduceDIte]
            rw [hx_eq, hy_eq]; ring
      have hreal : (inst.xs[i.val] : ℝ) + (inst.ys[(eY m).val]'(by omega) : ℝ) +
          (inst.zs[(eZ m).val]'(by omega) : ℝ) = (inst.bound : ℝ) := by
        have hx' : (inst.xs[(gX m).val] : ℝ) = (inst.xs[i.val] : ℝ) := by simp only [hmX]
        have hy' : (inst.ys[(gY m).val]'(by omega) : ℝ) = (inst.ys[(eY m).val]'(by omega) : ℝ) :=
          rfl
        have hz' : (inst.zs[(gZ m).val]'(by omega) : ℝ) = (inst.zs[(eZ m).val]'(by omega) : ℝ) :=
          rfl
        linarith
      have hnat : inst.xs[i.val] + inst.ys[(eY m).val]'(by omega) +
          inst.zs[(eZ m).val]'(by omega) = inst.bound := by exact_mod_cast hreal
      rw [List.getD_eq_getElem _ _ i.isLt,
        List.getD_eq_getElem _ _ (show (eY m).val < inst.ys.length by omega),
        List.getD_eq_getElem _ _ (show (eZ m).val < inst.zs.length by omega)]
      exact hnat
    · rintro ⟨-, -, -, -, -, πY, πZ, hsum⟩
      let f : Fin (3 * k) → Fin (3 * k) := fun j =>
        let m := j.val / 3
        let r := j.val % 3
        if r = 0 then ⟨m, by omega⟩
        else if r = 1 then ⟨2 * k + (πZ ⟨m, by omega⟩).val, by omega⟩
        else ⟨k + (πY ⟨m, by omega⟩).val, by omega⟩
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        have hv : (f j₁).val = (f j₂).val := congrArg Fin.val heq
        dsimp only [f] at hv
        split_ifs at hv with hr1 hr2 hr2 hr1' hr2' hr2' <;> dsimp only at hv
        · exact Fin.ext (by omega)
        · omega
        · omega
        · omega
        · have hZ := πZ.injective (Fin.ext (show (πZ ⟨j₁.val / 3, by omega⟩).val =
            (πZ ⟨j₂.val / 3, by omega⟩).val by omega))
          have hm : j₁.val / 3 = j₂.val / 3 := congrArg Fin.val hZ
          exact Fin.ext (by omega)
        · omega
        · omega
        · omega
        · have hY := πY.injective (Fin.ext (show (πY ⟨j₁.val / 3, by omega⟩).val =
            (πY ⟨j₂.val / 3, by omega⟩).val by omega))
          have hm : j₁.val / 3 = j₂.val / 3 := congrArg Fin.val hY
          exact Fin.ext (by omega)
      let π3 : Equiv.Perm (Fin (3 * k)) := Equiv.ofBijective f
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
      let π : Equiv.Perm (Fin (n3dmPrefixElems inst).length) :=
        (finCongr hlen).trans (π3.trans (finCongr hlen.symm))
      refine ⟨π, ?_⟩
      have hS_step : ∀ m : Fin k,
          S (π ⟨3 * m.val, by omega⟩) = (inst.xs[m.val] : ℝ) ∧
          S (π ⟨3 * m.val + 1, by omega⟩) =
            (inst.zs[(πZ m).val]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) ∧
          S (π ⟨3 * m.val + 2, by omega⟩) =
            (inst.ys[(πY m).val]'(by omega) : ℝ) + 2 * (inst.bound : ℝ) := by
        intro m
        refine ⟨?_, ?_, ?_⟩
        · have hval0 : (π ⟨3 * m.val, by omega⟩).val = m.val := by
            simp only [π, Equiv.trans_apply, finCongr_apply, Fin.val_cast, π3,
              Equiv.ofBijective_apply, f]
            have hdiv : (3 * m.val) / 3 = m.val := by omega
            have hmod : (3 * m.val) % 3 = 0 := by omega
            simp [hdiv, hmod]
          rw [hS_get]; simp [hval0, m.isLt]
        · have hval1 : (π ⟨3 * m.val + 1, by omega⟩).val = 2 * k + (πZ m).val := by
            simp only [π, Equiv.trans_apply, finCongr_apply, Fin.val_cast, π3,
              Equiv.ofBijective_apply, f]
            have hdiv : (3 * m.val + 1) / 3 = m.val := by omega
            have hmod : (3 * m.val + 1) % 3 = 1 := by omega
            simp [hdiv, hmod]
          rw [hS_get]
          have ha : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < k := by omega
          have hb : ¬ (π ⟨3 * m.val + 1, by omega⟩).val < 2 * k := by omega
          simp only [ha, hb, ↓reduceDIte]; simp [hval1]
        · have hval2 : (π ⟨3 * m.val + 2, by omega⟩).val = k + (πY m).val := by
            simp only [π, Equiv.trans_apply, finCongr_apply, Fin.val_cast, π3,
              Equiv.ofBijective_apply, f]
            have hdiv : (3 * m.val + 2) / 3 = m.val := by omega
            have hmod : (3 * m.val + 2) % 3 = 2 := by omega
            simp [hdiv, hmod]
          rw [hS_get]
          have ha : ¬ (π ⟨3 * m.val + 2, by omega⟩).val < k := by omega
          have hb : (π ⟨3 * m.val + 2, by omega⟩).val < 2 * k := by omega
          simp only [ha, hb, ↓reduceDIte]; simp [hval2]
      have hsum_zero : ∀ m : Fin k,
          S (π ⟨3 * m.val, by omega⟩) + S (π ⟨3 * m.val + 1, by omega⟩) +
            S (π ⟨3 * m.val + 2, by omega⟩) = 0 := by
        intro m
        obtain ⟨h0, h1, h2⟩ := hS_step m
        have hm := hsum m
        rw [List.getD_eq_getElem _ _ m.isLt,
          List.getD_eq_getElem _ _ (show (πY m).val < inst.ys.length by omega),
          List.getD_eq_getElem _ _ (show (πZ m).val < inst.zs.length by omega)] at hm
        have hmR : (inst.xs[m.val] : ℝ) + (inst.ys[(πY m).val]'(by omega) : ℝ) +
            (inst.zs[(πZ m).val]'(by omega) : ℝ) = (inst.bound : ℝ) := by exact_mod_cast hm
        linarith
      have hpref3 : ∀ m ≤ k, prefixSum S π (3 * m) = 0 := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
          have h0 := ih (by omega)
          have st0 := prefixSum_succ S π ⟨3 * m, by omega⟩
          have st1 := prefixSum_succ S π ⟨3 * m + 1, by omega⟩
          have st2 := prefixSum_succ S π ⟨3 * m + 2, by omega⟩
          have hz := hsum_zero ⟨m, by omega⟩
          dsimp only at st0 st1 st2 hz
          have h3 : 3 * (m + 1) = 3 * m + 2 + 1 := by omega
          rw [h3]; linarith
      have hcost_eq : minPrefixSumCost S π = (n3dmPrefixBound inst : ℝ) := by
        rw [minPrefixSumCost_eq_sum]
        let e : Fin (n3dmPrefixElems inst).length ≃ Fin k × Fin 3 :=
          (finCongr hlen).trans
            { toFun := fun j => (⟨j.val / 3, by omega⟩, ⟨j.val % 3, by omega⟩)
              invFun := fun p => ⟨3 * p.1.val + p.2.val, by omega⟩
              left_inv := fun j => by ext; dsimp; omega
              right_inv := fun p => by ext <;> dsimp <;> omega }
        rw [Fintype.sum_equiv e _ (fun p => |prefixSum S π ((e.symm p).val + 1)|)
          (fun j => by simp)]
        rw [Fintype.sum_prod_type]
        have hblk : ∀ m : Fin k,
            ∑ r : Fin 3, |prefixSum S π ((e.symm (m, r)).val + 1)| =
              (inst.xs[m.val] : ℝ) + (inst.ys[(πY m).val]'(by omega) : ℝ) +
                2 * (inst.bound : ℝ) := by
          intro m
          rw [Fin.sum_univ_three]
          have hv0 : (e.symm (m, 0)).val = 3 * m.val := by simp [e]
          have hv1 : (e.symm (m, 1)).val = 3 * m.val + 1 := by simp [e]
          have hv2 : (e.symm (m, 2)).val = 3 * m.val + 2 := by simp [e]
          rw [hv0, hv1, hv2]
          have hp0 := hpref3 m.val m.isLt.le
          have hp3 := hpref3 (m.val + 1) m.isLt
          have st0 := prefixSum_succ S π ⟨3 * m.val, by omega⟩
          have st1 := prefixSum_succ S π ⟨3 * m.val + 1, by omega⟩
          have st2 := prefixSum_succ S π ⟨3 * m.val + 2, by omega⟩
          obtain ⟨hs0, hs1, hs2⟩ := hS_step m
          dsimp only at st0 st1 st2
          have h3eq : 3 * (m.val + 1) = 3 * m.val + 2 + 1 := by omega
          rw [h3eq] at hp3
          have hP1 : prefixSum S π (3 * m.val + 1) = (inst.xs[m.val] : ℝ) := by linarith
          have hP2 : prefixSum S π (3 * m.val + 1 + 1) =
              -((inst.ys[(πY m).val]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)) := by linarith
          rw [hP1, hP2, hp3, abs_zero, abs_neg,
            abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (by positivity)]
          ring
        simp_rw [hblk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hsumX : ∑ m : Fin k, (inst.xs[m.val] : ℝ) = (inst.xs.sum : ℝ) :=
          (list_sum_eq_fin_sum_nat inst.xs).symm
        have hsumY : ∑ m : Fin k, (inst.ys[(πY m).val]'(by omega) : ℝ) = (inst.ys.sum : ℝ) := by
          rw [list_sum_eq_fin_sum_nat inst.ys]
          let eY : Fin k ≃ Fin inst.ys.length := πY.trans (finCongr hxy)
          rw [← Equiv.sum_comp eY]
          rfl
        rw [hsumX, hsumY]
        unfold n3dmPrefixBound
        push_cast
        ring
      rw [hcost_eq]
  · simp only [Bool.not_eq_true] at hval
    simp only [n3dmToMinAbsPrefixSum, hval, Bool.false_eq_true, ↓reduceIte]
    constructor
    · intro h; exact absurd h noInst_prefixSum
    · intro h; exfalso; rw [validN3DM_of_mem h] at hval; simp at hval

/-- `Numerical3DM` reduces in polynomial time to unary `MinAbsPrefixSumDecision`. -/
theorem polyTimeReducible_numerical3DM_minAbsPrefixSum :
    PolyTimeReducible encNumerical3DMUnary encMinAbsPrefixSumUnary
      Numerical3DM MinAbsPrefixSumDecision :=
  ⟨n3dmToMinAbsPrefixSum, computableInPolyTime_n3dmToMinAbsPrefixSum,
    fun inst => (n3dmToMinAbsPrefixSum_mem_iff inst).symm⟩

/-- **Theorem 3.7** (`main.tex:466-468`): the decision variant of `Min-Σ|Prefixsum|` is strongly
NP-complete (i.e., NP-complete under unary encoding). -/
theorem theorem_minAbsPrefixSum_strongly_npComplete :
    NPComplete encMinAbsPrefixSumUnary MinAbsPrefixSumDecision :=
  ⟨minAbsPrefixSum_mem_NP_unary,
    numerical3DM_strongly_npComplete.2.trans polyTimeReducible_numerical3DM_minAbsPrefixSum⟩

/-! ### Corollary 3.8: constant-time-point `1-WiggleMin` and `Weighted-1-WiggleMin` -/

private lemma n3dmToOneWiggleTwoTime_mem_iff (inst : Numerical3DMInstance) :
    n3dmToOneWiggleTwoTime inst ∈ PWiggleMinConstTimeDecision 1 2 ↔ inst ∈ Numerical3DM := by
  rw [← n3dmToMinAbsPrefixSum_mem_iff inst]
  by_cases hval : validN3DMForPrefixSum inst = true
  · simp only [n3dmToOneWiggleTwoTime, n3dmToMinAbsPrefixSum, hval, ↓reduceIte,
      mem_pWiggleMinConstTimeDecision_iff, mem_pWiggleMinDecision_iff,
      mem_minAbsPrefixSumDecision_iff]
    have hval' := hval
    simp only [validN3DMForPrefixSum, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hval'
    obtain ⟨⟨⟨⟨⟨hxy, hxz⟩, -⟩, hxs⟩, hys⟩, hzs⟩ := hval'
    set k := inst.xs.length
    set rows :=
      inst.xs.map (fun x => [0, x]) ++
      inst.ys.map (fun y => [0, y + 2 * inst.bound]) ++
      inst.zs.map (fun z => [3 * inst.bound - z, 0])
    have hrows_len2 : ∀ row ∈ rows, row.length = 2 := by
      intro row hrow
      simp only [rows, List.mem_append, List.mem_map] at hrow
      rcases hrow with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    have hlen_eq : rows.length = (n3dmPrefixElems inst).length := by
      simp only [rows, n3dmPrefixElems, List.length_append, List.length_map]
    let e : Fin rows.length ≃ Fin (n3dmPrefixElems inst).length := finCongr hlen_eq
    have hF_eq : ∀ (i : Fin rows.length) (t : Fin 2),
        matrixOfNatRows rows 2 i t =
          prefSumToTwoTimeSeries
            (fun j : Fin (n3dmPrefixElems inst).length => ((n3dmPrefixElems inst)[j.val] : ℝ))
            (e i) t := by
      intro i t
      rw [matrixOfNatRows_apply, prefSumToTwoTimeSeries_apply]
      have hlen3 : (n3dmPrefixElems inst).length = 3 * k := n3dmPrefixElems_length hxy hxz
      have hget : ((n3dmPrefixElems inst)[(e i).val] : ℝ) =
          if h1 : i.val < k then (inst.xs[i.val]'(by omega) : ℝ)
          else if h2 : i.val < 2 * k then (inst.ys[i.val - k]'(by omega) : ℝ) + 2 * (inst.bound : ℝ)
          else (inst.zs[i.val - 2 * k]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) :=
        n3dmPrefixElems_getElem hxy hxz i.val (by omega)
      by_cases h1 : i.val < k
      · have hpos : (0 : ℝ) ≤ (inst.xs[i.val] : ℝ) := Nat.cast_nonneg _
        have hlt : i.val < (inst.xs.map (fun x => [0, x]) ++
            inst.ys.map (fun y => [0, y + 2 * inst.bound])).length := by simp; omega
        have hrow : rows[i.val] = [0, inst.xs[i.val]] := by
          simp only [rows]
          rw [List.getElem_append_left hlt, List.getElem_append_left (by simp; omega),
            List.getElem_map]
        rw [hrow, hget]; simp only [h1, ↓reduceDIte, hpos]
        fin_cases t <;> simp
      · by_cases h2 : i.val < 2 * k
        · have hpos : (0 : ℝ) ≤ (inst.ys[i.val - k]'(by omega) : ℝ) + 2 * (inst.bound : ℝ) := by
            positivity
          have hlt : i.val < (inst.xs.map (fun x => [0, x]) ++
              inst.ys.map (fun y => [0, y + 2 * inst.bound])).length := by simp [k, hxy]; omega
          have hge : (inst.xs.map (fun x => [0, x])).length ≤ i.val := by simp; omega
          have hrow : rows[i.val] = [0, inst.ys[i.val - k]'(by omega) + 2 * inst.bound] := by
            simp only [rows]
            rw [List.getElem_append_left hlt, List.getElem_append_right hge, List.getElem_map]
            simp [k]
          rw [hrow, hget]; simp only [h1, h2, ↓reduceDIte, hpos]
          fin_cases t <;> simp [Nat.cast_add, Nat.cast_mul]
        · have hltb : inst.zs[i.val - 2 * k]'(by omega) < inst.bound :=
            (hzs _ (List.getElem_mem _)).2
          have hneg : ¬ (0 : ℝ) ≤
              (inst.zs[i.val - 2 * k]'(by omega) : ℝ) - 3 * (inst.bound : ℝ) := by
            have : (inst.zs[i.val - 2 * k]'(by omega) : ℝ) < (inst.bound : ℝ) := by
              exact_mod_cast hltb
            have : (0 : ℝ) ≤ (inst.bound : ℝ) := Nat.cast_nonneg _
            linarith
          have hge : (inst.xs.map (fun x => [0, x]) ++
              inst.ys.map (fun y => [0, y + 2 * inst.bound])).length ≤ i.val := by
            simp [k, hxy]; omega
          have hrow : rows[i.val] = [3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega), 0] := by
            simp only [rows]
            rw [List.getElem_append_right hge, List.getElem_map]
            have hsub : i.val - (inst.xs.length + inst.ys.length) = i.val - 2 * k := by omega
            simp only [List.length_append, List.length_map, hsub]
          rw [hrow, hget]; simp only [h1, h2, ↓reduceDIte, hneg]
          fin_cases t
          · simp only [List.getD_cons_zero, ↓reduceIte]
            have hle3 : inst.zs[i.val - 2 * k]'(by omega) ≤ 3 * inst.bound := by omega
            rw [Nat.cast_sub hle3]; push_cast; ring
          · simp
    have hcost_eq : ∀ π : Equiv.Perm (Fin rows.length),
        pWiggleCost 1 (matrixOfNatRows rows 2) π =
          minPrefixSumCost (fun j : Fin (n3dmPrefixElems inst).length =>
            ((n3dmPrefixElems inst)[j.val] : ℝ)) (e.symm.trans (π.trans e)) := by
      intro π
      rw [← pWiggleCost_one_prefSumToTwoTimeSeries]
      rw [pWiggleCost_eq_sum, pWiggleCost_eq_sum]
      refine Fintype.sum_equiv e _ _ fun i => Finset.sum_congr rfl fun t _ => ?_
      congr 2
      rw [wiggle_eq_sum, wiggle_eq_sum]
      refine Finset.sum_bij (fun (a : Fin rows.length) _ => e a)
        (fun a ha => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha)
        (fun _ _ _ _ h => e.injective h)
        (fun b hb => ⟨e.symm b, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb,
          e.apply_symm_apply b⟩) fun a _ => ?_
      have h1 := hF_eq (π a) ⟨t.val + 1, by omega⟩
      have h0 := hF_eq (π a) ⟨t.val, by omega⟩
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1 h0 ⊢
      rw [h1, h0]
    constructor
    · rintro ⟨-, -, -, π, hle⟩
      exact ⟨e.symm.trans (π.trans e), by rwa [← hcost_eq π]⟩
    · rintro ⟨π', hle⟩
      refine ⟨trivial, by omega, hrows_len2, e.trans (π'.trans e.symm), ?_⟩
      rw [hcost_eq]
      have hπ : e.symm.trans ((e.trans (π'.trans e.symm)).trans e) = π' := by
        ext j; simp
      rwa [hπ]
  · simp only [Bool.not_eq_true] at hval
    simp only [n3dmToOneWiggleTwoTime, n3dmToMinAbsPrefixSum, hval, Bool.false_eq_true, ↓reduceIte,
      mem_pWiggleMinConstTimeDecision_iff, mem_pWiggleMinDecision_iff]
    constructor
    · rintro ⟨-, -, -, π, hle⟩
      exfalso
      have hF : matrixOfNatRows [[0, 1], [1, 0]] 2 =
          prefSumToTwoTimeSeries (fun i : Fin 2 => (([1, -1] : List ℤ)[i.val] : ℝ)) := by
        funext i t
        rw [matrixOfNatRows_apply, prefSumToTwoTimeSeries_apply]
        fin_cases i <;> fin_cases t <;> norm_num
      rw [hF, pWiggleCost_one_prefSumToTwoTimeSeries] at hle
      exact noInst_prefixSum ((mem_minAbsPrefixSumDecision_iff (inst := ⟨[1, -1], 0⟩)).mpr ⟨π, hle⟩)
    · intro h; exact absurd h noInst_prefixSum

private lemma n3dmToWeightedOneWiggleNineTime_mem_iff (inst : Numerical3DMInstance) :
    n3dmToWeightedOneWiggleNineTime inst ∈ WeightedPWiggleMinConstTimeDecision 1 9 ↔
      inst ∈ Numerical3DM := by
  rw [← n3dmToOneWiggleTwoTime_mem_iff inst]
  by_cases hval : validN3DMForPrefixSum inst = true
  · simp only [n3dmToWeightedOneWiggleNineTime, n3dmToOneWiggleTwoTime, hval, ↓reduceIte,
      mem_weightedPWiggleMinConstTimeDecision_iff, mem_weightedPWiggleMinDecision_iff,
      mem_pWiggleMinConstTimeDecision_iff, mem_pWiggleMinDecision_iff]
    have hval' := hval
    simp only [validN3DMForPrefixSum, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      decide_eq_true_eq] at hval'
    obtain ⟨⟨⟨⟨⟨hxy, hxz⟩, htot⟩, hxs⟩, hys⟩, hzs⟩ := hval'
    set k := inst.xs.length
    set M := 3 * inst.bound + 1
    set rows2 :=
      inst.xs.map (fun x => [0, x]) ++
      inst.ys.map (fun y => [0, y + 2 * inst.bound]) ++
      inst.zs.map (fun z => [3 * inst.bound - z, 0])
    set rows9 :=
      inst.xs.map (fun x => [M, M + x, M, M - x, M, M, M, M, M]) ++
      inst.ys.map (fun y =>
        [M, M + (y + 2 * inst.bound), M, M - (y + 2 * inst.bound), M, M, M, M, M]) ++
      inst.zs.map (fun z =>
        [M, M - (3 * inst.bound - z), M, M + (3 * inst.bound - z), M, M, M, M, M])
    have hrows2_len : ∀ row ∈ rows2, row.length = 2 := by
      intro row hrow
      simp only [rows2, List.mem_append, List.mem_map] at hrow
      rcases hrow with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    have hrows9_len : ∀ row ∈ rows9, row.length = 9 := by
      intro row hrow
      simp only [rows9, List.mem_append, List.mem_map] at hrow
      rcases hrow with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> rfl
    have hlen_eq : rows9.length = rows2.length := by
      simp only [rows9, rows2, List.length_append, List.length_map]
    let e : Fin rows9.length ≃ Fin rows2.length := finCongr hlen_eq
    have hbal2 : IsBalanced (matrixOfNatRows rows2 2) := by
      rw [isBalanced_iff]
      intro t₁ t₂
      have hcol : ∀ t : Fin 2, ∑ i : Fin rows2.length, matrixOfNatRows rows2 2 i t =
          (inst.xs.sum : ℝ) + (inst.ys.sum : ℝ) + 2 * (k : ℝ) * (inst.bound : ℝ) := by
        intro t
        have hlen3 : rows2.length = 3 * k := by
          simp only [rows2, List.length_append, List.length_map]; omega
        let e3 : Fin rows2.length ≃ Fin 3 × Fin k :=
          (finCongr hlen3).trans (finThreeMulEquiv k)
        rw [Fintype.sum_equiv e3 _ (fun p => matrixOfNatRows rows2 2 (e3.symm p) t)
          (fun i => by simp)]
        rw [Fintype.sum_prod_type, Fin.sum_univ_three]
        have h0 : ∀ j : Fin k, rows2[(e3.symm (0, j)).val] = [0, inst.xs[j.val]] := fun j => by
          have hv : (e3.symm (0, j)).val = j.val := by simp [e3, finThreeMulEquiv]
          simp only [hv, rows2]
          rw [List.getElem_append_left (by simp [k]; omega),
            List.getElem_append_left (by simp [k]), List.getElem_map]
        have h1 : ∀ j : Fin k,
            rows2[(e3.symm (1, j)).val] = [0, inst.ys[j.val]'(by omega) + 2 * inst.bound] := by
          intro j
          have hv : (e3.symm (1, j)).val = k + j.val := by simp [e3, finThreeMulEquiv]
          simp only [hv, rows2]
          rw [List.getElem_append_left (by simp [k, hxy]; omega),
            List.getElem_append_right (by simp [k]), List.getElem_map]
          simp [k]
        have h2 : ∀ j : Fin k,
            rows2[(e3.symm (2, j)).val] = [3 * inst.bound - inst.zs[j.val]'(by omega), 0] := by
          intro j
          have hv : (e3.symm (2, j)).val = 2 * k + j.val := by simp [e3, finThreeMulEquiv]
          simp only [hv, rows2]
          rw [List.getElem_append_right (by simp [hxy]; omega), List.getElem_map]
          simp only [List.length_append, List.length_map]
          have hsub : 2 * k + j.val - (inst.xs.length + inst.ys.length) = j.val := by omega
          simp only [hsub]
        have hsumX : ∑ j : Fin k, (inst.xs[j.val] : ℝ) = (inst.xs.sum : ℝ) :=
          (list_sum_eq_fin_sum_nat inst.xs).symm
        have hsumY : ∑ j : Fin k, (inst.ys[j.val]'(by omega) : ℝ) = (inst.ys.sum : ℝ) := by
          rw [list_sum_eq_fin_sum_nat inst.ys]
          exact Fintype.sum_equiv (finCongr hxy) _ _ fun _ => rfl
        have hsumZ : ∑ j : Fin k, (inst.zs[j.val]'(by omega) : ℝ) = (inst.zs.sum : ℝ) := by
          rw [list_sum_eq_fin_sum_nat inst.zs]
          exact Fintype.sum_equiv (finCongr hxz) _ _ fun _ => rfl
        have htotR : (inst.xs.sum : ℝ) + (inst.ys.sum : ℝ) + (inst.zs.sum : ℝ) =
            (k : ℝ) * (inst.bound : ℝ) := by exact_mod_cast htot
        fin_cases t
        · simp only [matrixOfNatRows_apply, h0, h1, h2, Fin.isValue,
            List.getD_cons_zero, Nat.cast_zero, Finset.sum_const_zero, zero_add]
          have hle3 : ∀ j : Fin k, inst.zs[j.val]'(by omega) ≤ 3 * inst.bound := fun j => by
            have := (hzs _ (List.getElem_mem (show j.val < inst.zs.length by omega))).2; omega
          simp_rw [Nat.cast_sub (hle3 _), Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumZ]
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          linarith
        · simp only [matrixOfNatRows_apply, h0, h1, h2, Fin.isValue,
            List.getD_cons_succ, List.getD_cons_zero, Nat.cast_zero, Finset.sum_const_zero,
            add_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hsumX, hsumY]; ring
      rw [hcol t₁, hcol t₂]
    have hF9_eq : ∀ (i : Fin rows9.length) (t : Fin 9),
        matrixOfNatRows rows9 9 i t =
          unweightedToWeighted (matrixOfNatRows rows2 2) (M : ℝ) (e i) t := by
      intro i t
      rw [matrixOfNatRows_apply, unweightedToWeighted_apply]
      dsimp only
      simp only [matrixOfNatRows_apply]
      have hei : (e i).val = i.val := rfl
      have hlen9 : rows9.length = 3 * k := by
        simp only [rows9, List.length_append, List.length_map]; omega
      by_cases h1 : i.val < k
      · have hxlt : inst.xs[i.val] < inst.bound := (hxs _ (List.getElem_mem _)).2
        have hr2 : rows2[(e i).val] = [0, inst.xs[i.val]] := by
          simp only [hei, rows2]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_map]
        have hr9 : rows9[i.val] =
          [M, M + inst.xs[i.val], M, M - inst.xs[i.val], M, M, M, M, M] := by
          simp only [rows9]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by simp; omega), List.getElem_map]
        rw [hr9, hr2]
        have hleM : inst.xs[i.val] ≤ M := by omega
        fin_cases t <;> simp [Nat.cast_sub hleM]
      · by_cases h2 : i.val < 2 * k
        · have hylt : inst.ys[i.val - k]'(by omega) < inst.bound := (hys _ (List.getElem_mem _)).2
          have hr2 : rows2[(e i).val] = [0, inst.ys[i.val - k]'(by omega) + 2 * inst.bound] := by
            simp only [hei, rows2]
            rw [List.getElem_append_left (by simp [k, hxy]; omega),
              List.getElem_append_right (by simp; omega), List.getElem_map]
            simp [k]
          have hr9 : rows9[i.val] =
              [M, M + (inst.ys[i.val - k]'(by omega) + 2 * inst.bound), M,
                M - (inst.ys[i.val - k]'(by omega) + 2 * inst.bound), M, M, M, M, M] := by
            simp only [rows9]
            rw [List.getElem_append_left (by simp [k, hxy]; omega),
              List.getElem_append_right (by simp; omega), List.getElem_map]
            simp [k]
          rw [hr9, hr2]
          have hleM : inst.ys[i.val - k]'(by omega) + 2 * inst.bound ≤ M := by omega
          fin_cases t <;> simp [Nat.cast_sub hleM]
        · have hzlt : inst.zs[i.val - 2 * k]'(by omega) < inst.bound :=
            (hzs _ (List.getElem_mem _)).2
          have hsub_idx : i.val - (inst.xs.length + inst.ys.length) = i.val - 2 * k := by omega
          have hr2 : rows2[(e i).val] =
              [3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega), 0] := by
            simp only [hei, rows2]
            rw [List.getElem_append_right (by simp [k, hxy]; omega), List.getElem_map]
            simp only [List.length_append, List.length_map, hsub_idx]
          have hr9 : rows9[i.val] =
              [M, M - (3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega)), M,
                M + (3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega)), M, M, M, M, M] := by
            simp only [rows9]
            rw [List.getElem_append_right (by simp [k, hxy]; omega), List.getElem_map]
            simp only [List.length_append, List.length_map, hsub_idx]
          rw [hr9, hr2]
          have hle3 : inst.zs[i.val - 2 * k]'(by omega) ≤ 3 * inst.bound := by omega
          have hleM : 3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega) ≤ M := by omega
          have hsub3R : ((3 * inst.bound - inst.zs[i.val - 2 * k]'(by omega) : ℕ) : ℝ) =
              3 * (inst.bound : ℝ) - (inst.zs[i.val - 2 * k]'(by omega) : ℝ) := by
            rw [Nat.cast_sub hle3]; push_cast; ring
          fin_cases t <;> simp [Nat.cast_sub hleM, hsub3R] <;> ring
    have hcost9 : ∀ π : Equiv.Perm (Fin rows9.length),
        weightedPWiggleCost 1 (matrixOfNatRows rows9 9) π =
          4 * (M : ℝ) * pWiggleCost 1 (matrixOfNatRows rows2 2) (e.symm.trans (π.trans e)) := by
      intro π
      rw [← weightedPWiggleCost_unweightedToWeighted (p := 1) (by omega) hbal2 (M : ℝ)]
      rw [weightedPWiggleCost_eq_sum, weightedPWiggleCost_eq_sum]
      refine Fintype.sum_equiv e _ _ fun i => Finset.sum_congr rfl fun t _ => ?_
      have hbw : borderWeight (matrixOfNatRows rows9 9) π i t =
          borderWeight (unweightedToWeighted (matrixOfNatRows rows2 2) (M : ℝ))
            (e.symm.trans (π.trans e)) (e i) t := by
        rw [borderWeight_eq, borderWeight_eq]
        have hi_iff : i.val + 1 < rows9.length ↔ (e i).val + 1 < rows2.length := by
          simp [e, hlen_eq]
        by_cases hi : i.val + 1 < rows9.length
        · have hi' : (e i).val + 1 < rows2.length := hi_iff.mp hi
          simp only [hi, hi', ↓reduceDIte, Equiv.trans_apply, Equiv.symm_apply_apply]
          have hnxt : e.symm ⟨(e i).val + 1, hi'⟩ = ⟨i.val + 1, hi⟩ := by ext; simp [e]
          rw [hnxt, hF9_eq, hF9_eq, hF9_eq, hF9_eq]
        · have hi' : ¬ (e i).val + 1 < rows2.length := fun h => hi (hi_iff.mpr h)
          simp only [hi, hi', ↓reduceDIte, Equiv.trans_apply, Equiv.symm_apply_apply]
          rw [hF9_eq, hF9_eq]
      have hw : wiggle (matrixOfNatRows rows9 9) π (i.val + 1) t =
          wiggle (unweightedToWeighted (matrixOfNatRows rows2 2) (M : ℝ))
            (e.symm.trans (π.trans e)) ((e i).val + 1) t := by
        rw [wiggle_eq_sum, wiggle_eq_sum]
        refine Finset.sum_bij (fun (a : Fin rows9.length) _ => e a)
          (fun a ha => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; exact ha)
          (fun _ _ _ _ h => e.injective h)
          (fun b hb => ⟨e.symm b, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢; exact hb,
            e.apply_symm_apply b⟩) fun a _ => ?_
        simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
        rw [hF9_eq, hF9_eq]
      rw [hbw, hw]
    have hMpos : (0 : ℝ) < 4 * (M : ℝ) := by positivity
    constructor
    · rintro ⟨-, -, -, π, hle⟩
      refine ⟨trivial, by omega, hrows2_len, e.symm.trans (π.trans e), ?_⟩
      rw [hcost9] at hle
      push_cast at hle
      nlinarith
    · rintro ⟨-, -, -, π', hle⟩
      refine ⟨trivial, by omega, hrows9_len, e.trans (π'.trans e.symm), ?_⟩
      rw [hcost9]
      have hπ : e.symm.trans ((e.trans (π'.trans e.symm)).trans e) = π' := by ext j; simp
      rw [hπ]
      push_cast
      nlinarith
  · simp only [Bool.not_eq_true] at hval
    simp only [n3dmToWeightedOneWiggleNineTime, n3dmToOneWiggleTwoTime, hval, Bool.false_eq_true,
      ↓reduceIte, mem_weightedPWiggleMinConstTimeDecision_iff, mem_weightedPWiggleMinDecision_iff,
      mem_pWiggleMinConstTimeDecision_iff, mem_pWiggleMinDecision_iff]
    have hF2 : matrixOfNatRows [[0, 1], [1, 0]] 2 =
        prefSumToTwoTimeSeries (fun i : Fin 2 => (([1, -1] : List ℤ)[i.val] : ℝ)) := by
      funext i t; rw [matrixOfNatRows_apply, prefSumToTwoTimeSeries_apply]
      fin_cases i <;> fin_cases t <;> norm_num
    constructor
    · rintro ⟨-, -, -, π, hle⟩
      exfalso
      have hbal : IsBalanced (matrixOfNatRows [[0, 1], [1, 0]] 2) := by
        rw [isBalanced_iff]; intro t₁ t₂
        fin_cases t₁ <;> fin_cases t₂ <;> simp [Fin.sum_univ_two, matrixOfNatRows_apply]
      have hF9 : matrixOfNatRows [[2, 3, 2, 1, 2, 2, 2, 2, 2], [2, 1, 2, 3, 2, 2, 2, 2, 2]] 9 =
          unweightedToWeighted (matrixOfNatRows [[0, 1], [1, 0]] 2) (2 : ℝ) := by
        funext i t; rw [matrixOfNatRows_apply, unweightedToWeighted_apply]
        dsimp only; simp only [matrixOfNatRows_apply]; fin_cases i <;> fin_cases t <;> norm_num
      rw [hF9, weightedPWiggleCost_unweightedToWeighted (by omega) hbal 2 π, hF2,
        pWiggleCost_one_prefSumToTwoTimeSeries] at hle
      have hle' : minPrefixSumCost (fun i : Fin ([1, -1] : List ℤ).length =>
          (([1, -1] : List ℤ)[i.val] : ℝ)) π ≤ ((0 : ℕ) : ℝ) := by
        simp only [Nat.cast_zero] at hle ⊢
        change 4 * (2 : ℝ) * minPrefixSumCost (fun i : Fin 2 =>
          (([1, -1] : List ℤ)[i.val] : ℝ)) π ≤ 0 at hle
        change minPrefixSumCost (fun i : Fin 2 => (([1, -1] : List ℤ)[i.val] : ℝ)) π ≤ 0
        linarith
      exact noInst_prefixSum ((mem_minAbsPrefixSumDecision_iff (inst :=
        ⟨[1, -1], 0⟩)).mpr ⟨π, hle'⟩)
    · rintro ⟨-, -, -, π, hle⟩
      rw [hF2, pWiggleCost_one_prefSumToTwoTimeSeries] at hle
      exact absurd ((mem_minAbsPrefixSumDecision_iff (inst := ⟨[1, -1], 0⟩)).mpr ⟨π, hle⟩)
        noInst_prefixSum

/-- **Corollary 3.8 (unweighted)** (`main.tex:503-505`): `1-WiggleMin` is strongly NP-complete
even for a constant number of time points (`ℓ = 2`). -/
theorem corollary_oneWiggleMin_constTime_strongly_npComplete :
    NPComplete encWiggleMinUnary (PWiggleMinConstTimeDecision 1 2) :=
  ⟨pWiggleMinConstTime_mem_NP_unary 1 2,
    numerical3DM_strongly_npComplete.2.trans
      ⟨n3dmToOneWiggleTwoTime, computableInPolyTime_n3dmToOneWiggleTwoTime,
        fun inst => (n3dmToOneWiggleTwoTime_mem_iff inst).symm⟩⟩

/-- **Corollary 3.8 (weighted)** (`main.tex:503-505`): `Weighted-1-WiggleMin` is strongly
NP-complete even for a constant number of time points (`ℓ = 9`). -/
theorem corollary_weightedOneWiggleMin_constTime_strongly_npComplete :
    NPComplete encWiggleMinUnary (WeightedPWiggleMinConstTimeDecision 1 9) :=
  ⟨weightedPWiggleMinConstTime_mem_NP_unary 1 9,
    numerical3DM_strongly_npComplete.2.trans
      ⟨n3dmToWeightedOneWiggleNineTime, computableInPolyTime_n3dmToWeightedOneWiggleNineTime,
        fun inst => (n3dmToWeightedOneWiggleNineTime_mem_iff inst).symm⟩⟩

end Papers.arxiv_2506_21175
