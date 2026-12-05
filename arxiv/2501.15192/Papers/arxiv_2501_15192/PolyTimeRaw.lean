module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ludwig Staiger, "A polynomial-time
   algorithm for the automatic Baire property", arXiv:2501.15192,
   https://arxiv.org/abs/2501.15192. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15192.FinAutomata
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-!
# Polynomial-Time Raw Algorithms for the Automatic Baire Property

Raw tuple-level implementations of the reachability closure, terminal strongly connected
component finder, Section 4.1 Muller automaton construction, and Section 4.2 quadratic Büchi
automaton construction from Ludwig Staiger, *A Polynomial-Time Algorithm for the Automatic
Baire Property* (`arXiv:2501.15192`, Section 4), together with `ComputableInPolyTime`
certificates verified via `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2501_15192.RawMuller`, `RawBuchi`, `encRawMuller`, `encRawBuchi`:
  raw tuple representations matching `FinMuller.toRaw` and `FinBuchi.toRaw`.
* `Papers.arxiv_2501_15192.reachMat`: `n`-step transitive closure matrix on `RawDA`.
* `Papers.arxiv_2501_15192.isTermState`, `isTermRep`, `termReps`, `termMask`, `termMasks`,
  `termLists`: terminal strongly connected component detection and enumeration.
* `Papers.arxiv_2501_15192.rawBaireMuller`: Section 4.1 construction `M ↦ (M₁, M₂)`.
* `Papers.arxiv_2501_15192.rawBaireBuchi`: Section 4.2 construction `M ↦ (B₁, B₂)`.

## Main results

* `Papers.arxiv_2501_15192.reachMat_polyTime`: reachability matrix computation is in `P`.
* `Papers.arxiv_2501_15192.rawBaireMuller_polyTime`: Section 4.1 construction is in `P`.
* `Papers.arxiv_2501_15192.rawBaireBuchi_polyTime`: Section 4.2 construction is in `P`.
-/

public section

namespace Papers.arxiv_2501_15192

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Raw representations and basic projections -/

/-- Raw tuple representation matching `FinMuller.toRaw`. -/
abbrev RawMuller : Type := RawDA × List (List Bool)

/-- Raw tuple representation matching `FinBuchi.toRaw`. -/
abbrev RawBuchi : Type := RawDA × List Bool

/-- Canonical encoding of `RawMuller`, identical to `encFinMuller ∘ toRaw`. -/
def encRawMuller : RawMuller ↪ List Bool :=
  encPair encRawDA (encList encBits)

/-- Canonical encoding of `RawBuchi`, identical to `encFinBuchi ∘ toRaw`. -/
def encRawBuchi : RawBuchi ↪ List Bool :=
  encPair encRawDA encBits

theorem encRawMuller_apply (x : RawMuller) :
    encRawMuller x = encPair encRawDA (encList encBits) x := by
  rfl

theorem encRawBuchi_apply (x : RawBuchi) :
    encRawBuchi x = encPair encRawDA encBits x := by
  rfl

/-- Number of states `n` of a `RawDA`. -/
def rawN (A : RawDA) : ℕ := A.1

/-- Number of input symbols `r` of a `RawDA`. -/
def rawR (A : RawDA) : ℕ := A.2.1

/-- Initial state index `s₀` of a `RawDA`. -/
def rawStart (A : RawDA) : ℕ := A.2.2.1

/-- Transition indicator bitstring of a `RawDA`. -/
def rawTB (A : RawDA) : List Bool := A.2.2.2

theorem rawN_eq (A : RawDA) : rawN A = A.1 := by rfl
theorem rawR_eq (A : RawDA) : rawR A = A.2.1 := by rfl
theorem rawStart_eq (A : RawDA) : rawStart A = A.2.2.1 := by rfl
theorem rawTB_eq (A : RawDA) : rawTB A = A.2.2.2 := by rfl

private theorem encRawDA_eq :
    encRawDA = encPair encUnary (encPair encUnary (encPair encUnary encBits)) :=
  Function.Embedding.ext encRawDA_apply

private theorem encRawMuller_eq : encRawMuller = encPair encRawDA (encList encBits) := rfl
private theorem encRawBuchi_eq : encRawBuchi = encPair encRawDA encBits := rfl

private theorem rawN_pt : ComputableInPolyTime rawN encRawDA encUnary := by
  rw [encRawDA_eq]; unfold rawN; fun_prop

private theorem rawR_pt : ComputableInPolyTime rawR encRawDA encUnary := by
  rw [encRawDA_eq]; unfold rawR; fun_prop

private theorem rawStart_pt : ComputableInPolyTime rawStart encRawDA encUnary := by
  rw [encRawDA_eq]; unfold rawStart; fun_prop

private theorem rawTB_pt : ComputableInPolyTime rawTB encRawDA encBits := by
  rw [encRawDA_eq]; unfold rawTB; fun_prop

private theorem mkRawDA_pt {α : Type} {enc : α ↪ List Bool}
    {fn fr fs : α → ℕ} {ftb : α → List Bool}
    (hn : ComputableInPolyTime fn enc encUnary)
    (hr : ComputableInPolyTime fr enc encUnary)
    (hs : ComputableInPolyTime fs enc encUnary)
    (htb : ComputableInPolyTime ftb enc encBits) :
    ComputableInPolyTime (fun a => ((fn a, fr a, fs a, ftb a) : RawDA)) enc encRawDA := by
  rw [encRawDA_eq]
  exact hn.prod (hr.prod (hs.prod htb))

/-! ### Transition lookup, adjacency, and transitive closure -/

/-- Raw transition indicator `(s, x) → t`. -/
def rawTrans (A : RawDA) (s x t : ℕ) : Bool :=
  (rawTB A).getD ((s * rawR A + x) * rawN A + t) false

theorem rawTrans_eq (A : RawDA) (s x t : ℕ) :
    rawTrans A s x t = (rawTB A).getD ((s * rawR A + x) * rawN A + t) false := by
  rfl

/-- Raw directed adjacency `∃ x < r, δ(u, x) = v`. -/
def rawAdj (A : RawDA) (u v : ℕ) : Bool :=
  (List.range (rawR A)).any fun x => rawTrans A u x v

theorem rawAdj_eq (A : RawDA) (u v : ℕ) :
    rawAdj A u v = (List.range (rawR A)).any fun x => rawTrans A u x v := by
  rfl

/-- Raw deterministic transition target `δ(s, x)` (first `t < n` with `rawTrans A s x t`). -/
def rawDelta (A : RawDA) (s x : ℕ) : ℕ :=
  ((List.range (rawN A)).find? fun t => rawTrans A s x t).getD 0

theorem rawDelta_eq (A : RawDA) (s x : ℕ) :
    rawDelta A s x = ((List.range (rawN A)).find? fun t => rawTrans A s x t).getD 0 := by
  rfl

/-- Initial `n × n` identity reachability bitmatrix. -/
def reachInit (n : ℕ) : List Bool :=
  (List.range n).flatMap fun u => (List.range n).map fun v => u == v

theorem reachInit_eq (n : ℕ) :
    reachInit n = (List.range n).flatMap fun u => (List.range n).map fun v => u == v := by
  rfl

theorem length_reachInit (n : ℕ) : (reachInit n).length = n * n := by
  simp [reachInit, List.length_flatMap]

/-- One step of transitive closure on an `n × n` reachability bitmatrix. -/
def reachStep (A : RawDA) (reach : List Bool) : List Bool :=
  (List.range (rawN A)).flatMap fun u =>
    (List.range (rawN A)).map fun v =>
      reach.getD (u * rawN A + v) false ||
      (List.range (rawN A)).any fun w =>
        reach.getD (u * rawN A + w) false && rawAdj A w v

theorem reachStep_eq (A : RawDA) (reach : List Bool) :
    reachStep A reach =
      (List.range (rawN A)).flatMap fun u =>
        (List.range (rawN A)).map fun v =>
          reach.getD (u * rawN A + v) false ||
          (List.range (rawN A)).any fun w =>
            reach.getD (u * rawN A + w) false && rawAdj A w v := by
  rfl

theorem length_reachStep (A : RawDA) (reach : List Bool) :
    (reachStep A reach).length = rawN A * rawN A := by
  simp [reachStep, List.length_flatMap]

/-- Full reachability bitmatrix `reachMat A` (`n` steps from the identity matrix). -/
def reachMat (A : RawDA) : List Bool :=
  (reachStep A)^[rawN A] (reachInit (rawN A))

theorem reachMat_eq (A : RawDA) :
    reachMat A = (reachStep A)^[rawN A] (reachInit (rawN A)) := by
  rfl

theorem length_reachMat_iterate (A : RawDA) (i : ℕ) :
    ((reachStep A)^[i] (reachInit (rawN A))).length = rawN A * rawN A := by
  cases i with
  | zero => exact length_reachInit (rawN A)
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact length_reachStep A _

theorem length_reachMat (A : RawDA) : (reachMat A).length = rawN A * rawN A :=
  length_reachMat_iterate A (rawN A)

private theorem rawTrans_pt :
    ComputableInPolyTime (fun p : ((RawDA × ℕ) × ℕ) × ℕ => rawTrans p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) encBool := by
  unfold rawTrans
  have htb : ComputableInPolyTime (fun p : ((RawDA × ℕ) × ℕ) × ℕ => rawTB p.1.1.1)
      (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) encBits := by
    exact rawTB_pt.comp (by fun_prop)
  have hr : ComputableInPolyTime (fun p : ((RawDA × ℕ) × ℕ) × ℕ => rawR p.1.1.1)
      (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) encUnary :=
    rawR_pt.comp (by fun_prop)
  have hn : ComputableInPolyTime (fun p : ((RawDA × ℕ) × ℕ) × ℕ => rawN p.1.1.1)
      (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) encUnary :=
    rawN_pt.comp (by fun_prop)
  polytime

private theorem rawAdj_pt :
    ComputableInPolyTime (fun p : (RawDA × ℕ) × ℕ => rawAdj p.1.1 p.1.2 p.2)
      (encPair (encPair encRawDA encUnary) encUnary) encBool := by
  unfold rawAdj
  have hr : ComputableInPolyTime (fun p : (RawDA × ℕ) × ℕ => rawR p.1.1)
      (encPair (encPair encRawDA encUnary) encUnary) encUnary :=
    rawR_pt.comp (by fun_prop)
  have hbody : ComputableInPolyTime
      (fun q : ((RawDA × ℕ) × ℕ) × ℕ => rawTrans q.1.1.1 q.1.1.2 q.2 q.1.2)
      (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) encBool := by
    have hperm : ComputableInPolyTime
        (fun q : ((RawDA × ℕ) × ℕ) × ℕ => (((q.1.1.1, q.1.1.2), q.2), q.1.2))
        (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary)
        (encPair (encPair (encPair encRawDA encUnary) encUnary) encUnary) := by fun_prop
    exact rawTrans_pt.comp hperm
  exact anyWithInput (range.comp hr) hbody

private theorem rawDelta_pt :
    ComputableInPolyTime (fun p : (RawDA × ℕ) × ℕ => rawDelta p.1.1 p.1.2 p.2)
      (encPair (encPair encRawDA encUnary) encUnary) encUnary := by
  unfold rawDelta
  have hn : ComputableInPolyTime (fun p : (RawDA × ℕ) × ℕ => rawN p.1.1)
      (encPair (encPair encRawDA encUnary) encUnary) encUnary :=
    rawN_pt.comp (by fun_prop)
  exact optionGetDWithInput (findWithInput (range.comp hn) rawTrans_pt) (const 0)

private theorem reachInit_pt :
    ComputableInPolyTime reachInit encUnary encBits := by
  unfold reachInit
  refine flatMapToBitsWithInput range ?_
  exact mapToBitsWithInput (range.comp (fst encUnary encUnary)) (by polytime)

private theorem reachStep_pt :
    ComputableInPolyTime (fun p : RawDA × List Bool => reachStep p.1 p.2)
      (encPair encRawDA encBits) encBits := by
  unfold reachStep
  have hn : ComputableInPolyTime (fun p : RawDA × List Bool => rawN p.1)
      (encPair encRawDA encBits) encUnary := rawN_pt.comp (fst encRawDA encBits)
  refine flatMapToBitsWithInput (range.comp hn) ?_
  have hn1 : ComputableInPolyTime (fun q : (RawDA × List Bool) × ℕ => rawN q.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawN_pt.comp (by fun_prop)
  refine mapToBitsWithInput (range.comp hn1) ?_
  have hn2 : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
      (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
    rawN_pt.comp (by fun_prop)
  have hdirect : ComputableInPolyTime
      (fun q : ((RawDA × List Bool) × ℕ) × ℕ =>
        q.1.1.2.getD (q.1.2 * rawN q.1.1.1 + q.2) false)
      (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encBool := by
    polytime
  have hstep1 : ComputableInPolyTime
      (fun q : (((RawDA × List Bool) × ℕ) × ℕ) × ℕ =>
        q.1.1.1.2.getD (q.1.1.2 * rawN q.1.1.1.1 + q.2) false &&
        rawAdj q.1.1.1.1 q.2 q.1.2)
      (encPair (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary)
      encBool := by
    have hn3 : ComputableInPolyTime
        (fun q : (((RawDA × List Bool) × ℕ) × ℕ) × ℕ => rawN q.1.1.1.1)
        (encPair (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary)
        encUnary := rawN_pt.comp (by fun_prop)
    have h1 : ComputableInPolyTime
        (fun q : (((RawDA × List Bool) × ℕ) × ℕ) × ℕ =>
          q.1.1.1.2.getD (q.1.1.2 * rawN q.1.1.1.1 + q.2) false)
        (encPair (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary)
        encBool := by polytime
    have h2 : ComputableInPolyTime
        (fun q : (((RawDA × List Bool) × ℕ) × ℕ) × ℕ => rawAdj q.1.1.1.1 q.2 q.1.2)
        (encPair (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary)
        encBool := by
      have hperm : ComputableInPolyTime
          (fun q : (((RawDA × List Bool) × ℕ) × ℕ) × ℕ => ((q.1.1.1.1, q.2), q.1.2))
          (encPair (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary)
          (encPair (encPair encRawDA encUnary) encUnary) := by fun_prop
      exact rawAdj_pt.comp hperm
    exact bool_and.comp (h1.prod h2)
  exact bool_or.comp (hdirect.prod (anyWithInput (range.comp hn2) hstep1))

/-- Computing the transitive closure reachability matrix `reachMat` is in polynomial time. -/
theorem reachMat_polyTime : ComputableInPolyTime reachMat encRawDA encBits := by
  unfold reachMat
  have hbound : ComputableInPolyTime (fun A : RawDA => rawN A * rawN A) encRawDA encUnary :=
    unary_mul.comp (rawN_pt.prod rawN_pt)
  exact iterateWith id' rawN_pt (reachInit_pt.comp rawN_pt) reachStep_pt hbound.polyBounded
    (fun A i _ => by simp only [encBits_apply, length_reachMat_iterate, le_rfl])

/-! ### Terminal SCC detection and quotient construction (Section 4.1) -/

/-- Lookup `(u, v)` in an `n × n` reachability bitmatrix `R`. -/
def hasReach (R : List Bool) (n u v : ℕ) : Bool :=
  R.getD (u * n + v) false

theorem hasReach_eq (R : List Bool) (n u v : ℕ) :
    hasReach R n u v = R.getD (u * n + v) false := by
  rfl

/-- State `s` belongs to a terminal SCC iff it is reachable from `s₀` and mutually reachable
with every state reachable from it. -/
def isTermState (R : List Bool) (n s₀ s : ℕ) : Bool :=
  hasReach R n s₀ s &&
  (List.range n).all fun u => !hasReach R n s u || hasReach R n u s

theorem isTermState_eq (R : List Bool) (n s₀ s : ℕ) :
    isTermState R n s₀ s =
      (hasReach R n s₀ s &&
        (List.range n).all fun u => !hasReach R n s u || hasReach R n u s) := by
  rfl

/-- Canonical representative of a terminal SCC: the minimum index in its SCC. -/
def isTermRep (R : List Bool) (n s₀ s : ℕ) : Bool :=
  isTermState R n s₀ s && (List.range s).all fun u => !hasReach R n s u

theorem isTermRep_eq (R : List Bool) (n s₀ s : ℕ) :
    isTermRep R n s₀ s =
      (isTermState R n s₀ s && (List.range s).all fun u => !hasReach R n s u) := by
  rfl

/-- List of canonical representatives of all terminal SCCs of `A`. -/
def termReps (A : RawDA) (R : List Bool) : List ℕ :=
  (List.range (rawN A)).filter fun s => isTermRep R (rawN A) (rawStart A) s

theorem termReps_eq (A : RawDA) (R : List Bool) :
    termReps A R = (List.range (rawN A)).filter fun s => isTermRep R (rawN A) (rawStart A) s := by
  rfl

/-- Characteristic bitvector of length `n` for the terminal SCC of representative `rep`. -/
def termMask (R : List Bool) (n rep : ℕ) : List Bool :=
  (List.range n).map fun u => hasReach R n rep u

theorem termMask_eq (R : List Bool) (n rep : ℕ) :
    termMask R n rep = (List.range n).map fun u => hasReach R n rep u := by
  rfl

/-- Explicit list of characteristic bitvectors of `SCC_A^t`. -/
def termMasks (A : RawDA) (R : List Bool) : List (List Bool) :=
  (termReps A R).map fun rep => termMask R (rawN A) rep

theorem termMasks_eq (A : RawDA) (R : List Bool) :
    termMasks A R = (termReps A R).map fun rep => termMask R (rawN A) rep := by
  rfl

/-- Explicit list of ordered state lists for each terminal SCC in `SCC_A^t`. -/
def termLists (A : RawDA) (R : List Bool) : List (List ℕ) :=
  (termReps A R).map fun rep => (List.range (rawN A)).filter fun u => hasReach R (rawN A) rep u

theorem termLists_eq (A : RawDA) (R : List Bool) :
    termLists A R =
      (termReps A R).map fun rep =>
        (List.range (rawN A)).filter fun u => hasReach R (rawN A) rep u := by
  rfl

/-- Canonical representative for a terminal-SCC state `s`. -/
def termRepOf (R : List Bool) (n s : ℕ) : ℕ :=
  ((List.range n).find? fun u => hasReach R n s u).getD s

theorem termRepOf_eq (R : List Bool) (n s : ℕ) :
    termRepOf R n s = ((List.range n).find? fun u => hasReach R n s u).getD s := by
  rfl

/-- States kept after collapsing each terminal SCC to its canonical representative. -/
def keptStates (A : RawDA) (R : List Bool) : List ℕ :=
  (List.range (rawN A)).filter fun s =>
    !isTermState R (rawN A) (rawStart A) s || isTermRep R (rawN A) (rawStart A) s

theorem keptStates_eq (A : RawDA) (R : List Bool) :
    keptStates A R =
      (List.range (rawN A)).filter fun s =>
        !isTermState R (rawN A) (rawStart A) s || isTermRep R (rawN A) (rawStart A) s := by
  rfl

/-- Quotient representative in `keptStates` for state `s`. -/
def quotState (A : RawDA) (R : List Bool) (s : ℕ) : ℕ :=
  if isTermState R (rawN A) (rawStart A) s then termRepOf R (rawN A) s else s

theorem quotState_eq (A : RawDA) (R : List Bool) (s : ℕ) :
    quotState A R s =
      if isTermState R (rawN A) (rawStart A) s then termRepOf R (rawN A) s else s := by
  rfl

/-- Index of `quotState A R s` inside `keptStates A R`. -/
def quotIdx (A : RawDA) (R : List Bool) (s : ℕ) : ℕ :=
  (keptStates A R).idxOf (quotState A R s)

theorem quotIdx_eq (A : RawDA) (R : List Bool) (s : ℕ) :
    quotIdx A R s = (keptStates A R).idxOf (quotState A R s) := by
  rfl

/-- Quotient deterministic automaton `A₁` merging each terminal SCC into a single sink state
(Section 4.1, lines 570–582). -/
def rawMergedDA (A : RawDA) (R : List Bool) : RawDA :=
  let ks := keptStates A R
  let n₁ := ks.length
  let s₀₁ := quotIdx A R (rawStart A)
  let tb₁ :=
    (List.range n₁).flatMap fun q =>
      (List.range (rawR A)).flatMap fun x =>
        (List.range n₁).map fun t =>
          quotIdx A R (rawDelta A (ks.getD q 0) x) == t
  (n₁, rawR A, s₀₁, tb₁)

theorem rawMergedDA_eq (A : RawDA) (R : List Bool) :
    rawMergedDA A R =
      let ks := keptStates A R
      let n₁ := ks.length
      let s₀₁ := quotIdx A R (rawStart A)
      let tb₁ :=
        (List.range n₁).flatMap fun q =>
          (List.range (rawR A)).flatMap fun x =>
            (List.range n₁).map fun t =>
              quotIdx A R (rawDelta A (ks.getD q 0) x) == t
      (n₁, rawR A, s₀₁, tb₁) := by
  rfl

/-- Terminal SCC representatives whose SCC appears in the Muller table `T`. -/
def accTermReps (M : RawMuller) (R : List Bool) : List ℕ :=
  (termReps M.1 R).filter fun rep =>
    M.2.any fun row => row == termMask R (rawN M.1) rep

theorem accTermReps_eq (M : RawMuller) (R : List Bool) :
    accTermReps M R =
      (termReps M.1 R).filter fun rep =>
        M.2.any fun row => row == termMask R (rawN M.1) rep := by
  rfl

/-- Section 4.1 Muller construction `M ↦ ((A₁, T₁), (A₂, T₂))` on raw representations. -/
def rawBaireMuller (M : RawMuller) : RawMuller × RawMuller :=
  let R := reachMat M.1
  let A₁ := rawMergedDA M.1 R
  let n₁ := (keptStates M.1 R).length
  let T₁ := (accTermReps M R).map fun rep =>
    (List.range n₁).map fun i => i == quotIdx M.1 R rep
  let A₂ := M.1
  let T₂ := termMasks M.1 R
  ((A₁, T₁), (A₂, T₂))

theorem rawBaireMuller_eq (M : RawMuller) :
    rawBaireMuller M =
      let R := reachMat M.1
      let A₁ := rawMergedDA M.1 R
      let n₁ := (keptStates M.1 R).length
      let T₁ := (accTermReps M R).map fun rep =>
        (List.range n₁).map fun i => i == quotIdx M.1 R rep
      ((A₁, T₁), (M.1, termMasks M.1 R)) := by
  rfl

/-! ### Section 4.2 quadratic Büchi construction on raw representations -/

/-- Packed next-state function on `0 .. n + n * n - 1` implementing Theorem 9 (`maxLoopTr`). -/
def rawMaxLoopNext (A : RawDA) (Zs : List (List ℕ)) (q x : ℕ) : ℕ :=
  let n := rawN A
  let st := if q < n then q else (q - n) / n
  let cnt := if q < n then 0 else (q - n) % n + 1
  let s' := rawDelta A st x
  let c' :=
    if cnt == 0 then
      if Zs.any (fun L => L.head? == some s') then 1 else 0
    else
      (Zs.find? (fun L => L.any (fun u => u == st))).elim 0 fun L =>
        if L.any (fun u => u == s') && decide (cnt < L.length) then
          if L[cnt]? == some s' then cnt + 1 else cnt
        else 0
  if c' == 0 then s' else n + s' * n + (c' - 1)

theorem rawMaxLoopNext_eq (A : RawDA) (Zs : List (List ℕ)) (q x : ℕ) :
    rawMaxLoopNext A Zs q x =
      let n := rawN A
      let st := if q < n then q else (q - n) / n
      let cnt := if q < n then 0 else (q - n) % n + 1
      let s' := rawDelta A st x
      let c' :=
        if cnt == 0 then
          if Zs.any (fun L => L.head? == some s') then 1 else 0
        else
          (Zs.find? (fun L => L.any (fun u => u == st))).elim 0 fun L =>
            if L.any (fun u => u == s') && decide (cnt < L.length) then
              if L[cnt]? == some s' then cnt + 1 else cnt
            else 0
      if c' == 0 then s' else n + s' * n + (c' - 1) := by
  rfl

/-- Packed accepting predicate on `0 .. n + n * n - 1` implementing `maxLoopAccept`. -/
def rawMaxLoopAccept (n : ℕ) (Zs : List (List ℕ)) (q : ℕ) : Bool :=
  let st := if q < n then q else (q - n) / n
  let cnt := if q < n then 0 else (q - n) % n + 1
  Zs.any fun L =>
    (cnt == L.length) && decide (1 ≤ L.length) && (L[L.length - 1]? == some st)

theorem rawMaxLoopAccept_eq (n : ℕ) (Zs : List (List ℕ)) (q : ℕ) :
    rawMaxLoopAccept n Zs q =
      let st := if q < n then q else (q - n) / n
      let cnt := if q < n then 0 else (q - n) % n + 1
      Zs.any fun L =>
        (cnt == L.length) && decide (1 ≤ L.length) && (L[L.length - 1]? == some st) := by
  rfl

/-- Section 4.2 Büchi construction `M ↦ (B₁, B₂)` on raw representations. -/
def rawBaireBuchi (M : RawMuller) : RawBuchi × RawBuchi :=
  let R := reachMat M.1
  let A₁ := rawMergedDA M.1 R
  let n₁ := (keptStates M.1 R).length
  let accReps := accTermReps M R
  let acc₁ := (List.range n₁).map fun i => accReps.any fun rep => i == quotIdx M.1 R rep
  let Zs := termLists M.1 R
  let n := rawN M.1
  let n₂ := n + n * n
  let tb₂ :=
    (List.range n₂).flatMap fun q =>
      (List.range (rawR M.1)).flatMap fun x =>
        (List.range n₂).map fun q' => rawMaxLoopNext M.1 Zs q x == q'
  let A₂ : RawDA := (n₂, rawR M.1, rawStart M.1, tb₂)
  let acc₂ := (List.range n₂).map fun q => rawMaxLoopAccept n Zs q
  ((A₁, acc₁), (A₂, acc₂))

theorem rawBaireBuchi_eq (M : RawMuller) :
    rawBaireBuchi M =
      let R := reachMat M.1
      let A₁ := rawMergedDA M.1 R
      let n₁ := (keptStates M.1 R).length
      let accReps := accTermReps M R
      let acc₁ := (List.range n₁).map fun i => accReps.any fun rep => i == quotIdx M.1 R rep
      let Zs := termLists M.1 R
      let n := rawN M.1
      let n₂ := n + n * n
      let tb₂ :=
        (List.range n₂).flatMap fun q =>
          (List.range (rawR M.1)).flatMap fun x =>
            (List.range n₂).map fun q' => rawMaxLoopNext M.1 Zs q x == q'
      let A₂ : RawDA := (n₂, rawR M.1, rawStart M.1, tb₂)
      let acc₂ := (List.range n₂).map fun q => rawMaxLoopAccept n Zs q
      ((A₁, acc₁), (A₂, acc₂)) := by
  rfl

/-! ### Polynomial-time certificates for `rawBaireMuller` and `rawBaireBuchi` -/

private abbrev DAR := RawDA × List Bool
private def encDAR : DAR ↪ List Bool := encPair encRawDA encBits

private theorem encDAR_eq : encDAR = encPair encRawDA encBits := rfl

private theorem hasReach_pt :
    ComputableInPolyTime (fun p : ((List Bool × ℕ) × ℕ) × ℕ => hasReach p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encBits encUnary) encUnary) encUnary) encBool := by
  unfold hasReach
  polytime

private theorem isTermState_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => isTermState p.1.2 (rawN p.1.1) (rawStart p.1.1) p.2)
      (encPair encDAR encUnary) encBool := by
  rw [encDAR_eq]
  unfold isTermState hasReach
  have hn : ComputableInPolyTime (fun p : (RawDA × List Bool) × ℕ => rawN p.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawN_pt.comp (by fun_prop)
  have hs0 : ComputableInPolyTime (fun p : (RawDA × List Bool) × ℕ => rawStart p.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawStart_pt.comp (by fun_prop)
  have h1 : ComputableInPolyTime
      (fun p : (RawDA × List Bool) × ℕ => p.1.2.getD (rawStart p.1.1 * rawN p.1.1 + p.2) false)
      (encPair (encPair encRawDA encBits) encUnary) encBool := by polytime
  have hbody : ComputableInPolyTime
      (fun q : ((RawDA × List Bool) × ℕ) × ℕ =>
        !q.1.1.2.getD (q.1.2 * rawN q.1.1.1 + q.2) false ||
        q.1.1.2.getD (q.2 * rawN q.1.1.1 + q.1.2) false)
      (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encBool := by
    have hn' : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
        (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
      rawN_pt.comp (by fun_prop)
    polytime
  exact bool_and.comp (h1.prod (allWithInput (range.comp hn) hbody))

private theorem isTermRep_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => isTermRep p.1.2 (rawN p.1.1) (rawStart p.1.1) p.2)
      (encPair encDAR encUnary) encBool := by
  unfold isTermRep
  have hbody : ComputableInPolyTime
      (fun q : (DAR × ℕ) × ℕ => !hasReach q.1.1.2 (rawN q.1.1.1) q.1.2 q.2)
      (encPair (encPair encDAR encUnary) encUnary) encBool := by
    rw [encDAR_eq]
    unfold hasReach
    have hn' : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
        (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
      rawN_pt.comp (by fun_prop)
    polytime
  have hrange : ComputableInPolyTime (fun p : DAR × ℕ => List.range p.2)
      (encPair encDAR encUnary) (encList encUnary) := range.comp (snd encDAR encUnary)
  exact bool_and.comp (isTermState_pt.prod (allWithInput hrange hbody))

private theorem termReps_pt :
    ComputableInPolyTime (fun p : DAR => termReps p.1 p.2) encDAR (encList encUnary) := by
  unfold termReps
  have hn : ComputableInPolyTime (fun p : DAR => rawN p.1) encDAR encUnary := by
    rw [encDAR_eq]; exact rawN_pt.comp (fst encRawDA encBits)
  exact filterWithInput (range.comp hn) isTermRep_pt

private theorem termMask_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => termMask p.1.2 (rawN p.1.1) p.2)
      (encPair encDAR encUnary) encBits := by
  rw [encDAR_eq]
  unfold termMask hasReach
  have hn : ComputableInPolyTime (fun p : (RawDA × List Bool) × ℕ => rawN p.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawN_pt.comp (by fun_prop)
  refine mapToBitsWithInput (range.comp hn) ?_
  have hn' : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
      (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
    rawN_pt.comp (by fun_prop)
  polytime

private theorem termMasks_pt :
    ComputableInPolyTime (fun p : DAR => termMasks p.1 p.2) encDAR (encList encBits) := by
  unfold termMasks
  exact mapWithInput termReps_pt termMask_pt

private theorem termLists_pt :
    ComputableInPolyTime (fun p : DAR => termLists p.1 p.2) encDAR
      (encList (encList encUnary)) := by
  unfold termLists
  refine mapWithInput termReps_pt ?_
  rw [encDAR_eq]
  unfold hasReach
  have hn : ComputableInPolyTime (fun p : (RawDA × List Bool) × ℕ => rawN p.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawN_pt.comp (by fun_prop)
  refine filterWithInput (range.comp hn) ?_
  have hn' : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
      (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
    rawN_pt.comp (by fun_prop)
  polytime

private theorem termRepOf_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => termRepOf p.1.2 (rawN p.1.1) p.2)
      (encPair encDAR encUnary) encUnary := by
  rw [encDAR_eq]
  unfold termRepOf hasReach
  have hn : ComputableInPolyTime (fun p : (RawDA × List Bool) × ℕ => rawN p.1.1)
      (encPair (encPair encRawDA encBits) encUnary) encUnary := rawN_pt.comp (by fun_prop)
  have hfind : ComputableInPolyTime
      (fun p : (RawDA × List Bool) × ℕ =>
        (List.range (rawN p.1.1)).find? fun u => p.1.2.getD (p.2 * rawN p.1.1 + u) false)
      (encPair (encPair encRawDA encBits) encUnary) (encOption encUnary) := by
    refine findWithInput (range.comp hn) ?_
    have hn' : ComputableInPolyTime (fun q : ((RawDA × List Bool) × ℕ) × ℕ => rawN q.1.1.1)
        (encPair (encPair (encPair encRawDA encBits) encUnary) encUnary) encUnary :=
      rawN_pt.comp (by fun_prop)
    polytime
  exact optionGetDWithInput hfind (snd (encPair encRawDA encBits) encUnary)

private theorem keptStates_pt :
    ComputableInPolyTime (fun p : DAR => keptStates p.1 p.2) encDAR (encList encUnary) := by
  unfold keptStates
  have hn : ComputableInPolyTime (fun p : DAR => rawN p.1) encDAR encUnary := by
    rw [encDAR_eq]; exact rawN_pt.comp (fst encRawDA encBits)
  exact filterWithInput (range.comp hn)
    (bool_or.comp ((bool_not.comp isTermState_pt).prod isTermRep_pt))

private theorem quotState_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => quotState p.1.1 p.1.2 p.2)
      (encPair encDAR encUnary) encUnary := by
  unfold quotState
  exact isTermState_pt.ite termRepOf_pt (snd encDAR encUnary)

private theorem quotIdx_pt :
    ComputableInPolyTime (fun p : DAR × ℕ => quotIdx p.1.1 p.1.2 p.2)
      (encPair encDAR encUnary) encUnary := by
  unfold quotIdx
  exact idxOfWithInput (keptStates_pt.comp (fst encDAR encUnary)) quotState_pt

private theorem rawMergedDA_entry_pt :
    ComputableInPolyTime
      (fun q : ((DAR × ℕ) × ℕ) × ℕ =>
        quotIdx q.1.1.1.1 q.1.1.1.2
          (rawDelta q.1.1.1.1 ((keptStates q.1.1.1.1 q.1.1.1.2).getD q.1.1.2 0) q.1.2) == q.2)
      (encPair (encPair (encPair encDAR encUnary) encUnary) encUnary) encBool := by
  let E1 := encPair encDAR encUnary
  let E2 := encPair E1 encUnary
  let E3 := encPair E2 encUnary
  have hdar2 : ComputableInPolyTime (fun q : (DAR × ℕ) × ℕ => q.1.1) E2 encDAR :=
    (fst encDAR encUnary).comp' (fst E1 encUnary)
  have hdar3 : ComputableInPolyTime (fun q : ((DAR × ℕ) × ℕ) × ℕ => q.1.1.1) E3 encDAR :=
    hdar2.comp' (fst E2 encUnary)
  have hq3 : ComputableInPolyTime (fun q : ((DAR × ℕ) × ℕ) × ℕ => q.1.1.2) E3 encUnary :=
    (snd encDAR encUnary).comp' ((fst E1 encUnary).comp' (fst E2 encUnary))
  have hx3 : ComputableInPolyTime (fun q : ((DAR × ℕ) × ℕ) × ℕ => q.1.2) E3 encUnary :=
    (snd E1 encUnary).comp' (fst E2 encUnary)
  have ht3 : ComputableInPolyTime (fun q : ((DAR × ℕ) × ℕ) × ℕ => q.2) E3 encUnary :=
    snd E2 encUnary
  have hks : ComputableInPolyTime
      (fun q : ((DAR × ℕ) × ℕ) × ℕ => (keptStates q.1.1.1.1 q.1.1.1.2).getD q.1.1.2 0)
      E3 encUnary :=
    listGetDWithInput (keptStates_pt.comp' hdar3) hq3 0
  have hda1 : ComputableInPolyTime (fun p : DAR => p.1) encDAR encRawDA := by
    rw [encDAR_eq]; exact fst encRawDA encBits
  have hda3 : ComputableInPolyTime (fun q : ((DAR × ℕ) × ℕ) × ℕ => q.1.1.1.1) E3 encRawDA :=
    hda1.comp' hdar3
  have hdelta : ComputableInPolyTime
      (fun q : ((DAR × ℕ) × ℕ) × ℕ =>
        rawDelta q.1.1.1.1 ((keptStates q.1.1.1.1 q.1.1.1.2).getD q.1.1.2 0) q.1.2)
      E3 encUnary :=
    rawDelta_pt.comp' ((hda3.prod hks).prod hx3)
  have hqi : ComputableInPolyTime
      (fun q : ((DAR × ℕ) × ℕ) × ℕ =>
        quotIdx q.1.1.1.1 q.1.1.1.2
          (rawDelta q.1.1.1.1 ((keptStates q.1.1.1.1 q.1.1.1.2).getD q.1.1.2 0) q.1.2))
      E3 encUnary :=
    quotIdx_pt.comp' (hdar3.prod hdelta)
  exact unary_beq hqi ht3

private theorem rawMergedDA_pt :
    ComputableInPolyTime (fun p : DAR => rawMergedDA p.1 p.2) encDAR encRawDA := by
  unfold rawMergedDA
  have hn₁ : ComputableInPolyTime (fun p : DAR => (keptStates p.1 p.2).length) encDAR encUnary :=
    (length_list encUnary).comp' keptStates_pt
  have hr : ComputableInPolyTime (fun p : DAR => rawR p.1) encDAR encUnary := by
    rw [encDAR_eq]; exact rawR_pt.comp' (fst encRawDA encBits)
  have hs0 : ComputableInPolyTime (fun p : DAR => rawStart p.1) encDAR encUnary := by
    rw [encDAR_eq]; exact rawStart_pt.comp' (fst encRawDA encBits)
  have hs0₁ : ComputableInPolyTime (fun p : DAR => quotIdx p.1 p.2 (rawStart p.1))
      encDAR encUnary := quotIdx_pt.comp' (id'.prod hs0)
  have htb₁ : ComputableInPolyTime
      (fun p : DAR =>
        (List.range (keptStates p.1 p.2).length).flatMap fun q =>
          (List.range (rawR p.1)).flatMap fun x =>
            (List.range (keptStates p.1 p.2).length).map fun t =>
              quotIdx p.1 p.2 (rawDelta p.1 ((keptStates p.1 p.2).getD q 0) x) == t)
      encDAR encBits := by
    let E1 := encPair encDAR encUnary
    let E2 := encPair E1 encUnary
    refine flatMapToBitsWithInput (range.comp' hn₁) ?_
    have hr1 : ComputableInPolyTime (fun q : DAR × ℕ => rawR q.1.1) E1 encUnary :=
      hr.comp' (fst encDAR encUnary)
    refine flatMapToBitsWithInput (range.comp' hr1) ?_
    have hdar2 : ComputableInPolyTime (fun q : (DAR × ℕ) × ℕ => q.1.1) E2 encDAR :=
      (fst encDAR encUnary).comp' (fst E1 encUnary)
    have hn12 : ComputableInPolyTime (fun q : (DAR × ℕ) × ℕ => (keptStates q.1.1.1 q.1.1.2).length)
        E2 encUnary := hn₁.comp' hdar2
    exact mapToBitsWithInput (range.comp' hn12) rawMergedDA_entry_pt
  exact mkRawDA_pt hn₁ hr hs0₁ htb₁

private theorem accTermReps_pt :
    ComputableInPolyTime (fun p : RawMuller × List Bool => accTermReps p.1 p.2)
      (encPair encRawMuller encBits) (encList encUnary) := by
  unfold accTermReps
  have hdar : ComputableInPolyTime (fun p : RawMuller × List Bool => ((p.1.1, p.2) : DAR))
      (encPair encRawMuller encBits) encDAR := by
    rw [encRawMuller_eq, encDAR_eq]
    exact ((fst encRawDA (encList encBits)).comp (fst _ encBits)).prod (snd _ encBits)
  refine filterWithInput (termReps_pt.comp hdar) ?_
  have htab : ComputableInPolyTime (fun q : (RawMuller × List Bool) × ℕ => q.1.1.2)
      (encPair (encPair encRawMuller encBits) encUnary) (encList encBits) := by
    have ht : ComputableInPolyTime (fun M : RawMuller => M.2) encRawMuller (encList encBits) := by
      rw [encRawMuller_eq]; exact snd encRawDA (encList encBits)
    exact ht.comp (by fun_prop)
  refine anyWithInput htab ?_
  have hmask : ComputableInPolyTime
      (fun q : ((RawMuller × List Bool) × ℕ) × List Bool =>
        termMask q.1.1.2 (rawN q.1.1.1.1) q.1.2)
      (encPair (encPair (encPair encRawMuller encBits) encUnary) encBits) encBits := by
    have harg : ComputableInPolyTime
        (fun q : ((RawMuller × List Bool) × ℕ) × List Bool => (((q.1.1.1.1, q.1.1.2) : DAR), q.1.2))
        (encPair (encPair (encPair encRawMuller encBits) encUnary) encBits)
        (encPair encDAR encUnary) :=
      (hdar.comp (by fun_prop)).prod (by fun_prop)
    exact termMask_pt.comp harg
  exact beq (snd _ encBits) hmask

/-- **Section 4.1 polynomial-time certificate**: `rawBaireMuller` is computable in polynomial
time under `encRawMuller`. -/
theorem rawBaireMuller_polyTime :
    ComputableInPolyTime rawBaireMuller encRawMuller (encPair encRawMuller encRawMuller) := by
  unfold rawBaireMuller
  have hda : ComputableInPolyTime (fun M : RawMuller => M.1) encRawMuller encRawDA := by
    rw [encRawMuller_eq]; exact fst encRawDA (encList encBits)
  have hR : ComputableInPolyTime (fun M : RawMuller => reachMat M.1) encRawMuller encBits :=
    reachMat_polyTime.comp hda
  have hdar : ComputableInPolyTime (fun M : RawMuller => ((M.1, reachMat M.1) : DAR))
      encRawMuller encDAR := by
    rw [encDAR_eq]; exact hda.prod hR
  have hA₁ : ComputableInPolyTime (fun M : RawMuller => rawMergedDA M.1 (reachMat M.1))
      encRawMuller encRawDA := rawMergedDA_pt.comp hdar
  have hacc : ComputableInPolyTime (fun M : RawMuller => accTermReps M (reachMat M.1))
      encRawMuller (encList encUnary) := accTermReps_pt.comp (id'.prod hR)
  have hT₁ : ComputableInPolyTime
      (fun M : RawMuller =>
        (accTermReps M (reachMat M.1)).map fun rep =>
          (List.range (keptStates M.1 (reachMat M.1)).length).map fun i =>
            i == quotIdx M.1 (reachMat M.1) rep)
      encRawMuller (encList encBits) := by
    refine mapWithInput hacc ?_
    have hn₁ : ComputableInPolyTime
        (fun p : RawMuller × ℕ => (keptStates p.1.1 (reachMat p.1.1)).length)
        (encPair encRawMuller encUnary) encUnary :=
      ((length_list encUnary).comp (keptStates_pt.comp hdar)).comp (fst encRawMuller encUnary)
    refine mapToBitsWithInput (range.comp hn₁) ?_
    have hqi : ComputableInPolyTime
        (fun q : (RawMuller × ℕ) × ℕ => quotIdx q.1.1.1 (reachMat q.1.1.1) q.1.2)
        (encPair (encPair encRawMuller encUnary) encUnary) encUnary :=
      quotIdx_pt.comp ((hdar.comp (by fun_prop)).prod (by fun_prop))
    exact unary_beq (snd _ encUnary) hqi
  have hT₂ : ComputableInPolyTime (fun M : RawMuller => termMasks M.1 (reachMat M.1))
      encRawMuller (encList encBits) := termMasks_pt.comp hdar
  have hM₁ : ComputableInPolyTime
      (fun M : RawMuller =>
        ((rawMergedDA M.1 (reachMat M.1),
          (accTermReps M (reachMat M.1)).map fun rep =>
            (List.range (keptStates M.1 (reachMat M.1)).length).map fun i =>
              i == quotIdx M.1 (reachMat M.1) rep) : RawMuller))
      encRawMuller encRawMuller := by
    rw [encRawMuller_eq]; exact hA₁.prod hT₁
  have hM₂ : ComputableInPolyTime
      (fun M : RawMuller => ((M.1, termMasks M.1 (reachMat M.1)) : RawMuller))
      encRawMuller encRawMuller := by
    rw [encRawMuller_eq]; exact hda.prod hT₂
  exact hM₁.prod hM₂

private theorem rawMaxLoopNext_pt :
    ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        rawMaxLoopNext p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encRawDA (encList (encList encUnary))) encUnary) encUnary)
      encUnary := by
  unfold rawMaxLoopNext
  let E := encPair (encPair (encPair encRawDA (encList (encList encUnary))) encUnary) encUnary
  have hn : ComputableInPolyTime (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ => rawN p.1.1.1)
      E encUnary := rawN_pt.comp (by fun_prop)
  have hq : ComputableInPolyTime (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ => p.1.2)
      E encUnary := by fun_prop
  have hx : ComputableInPolyTime (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ => p.2)
      E encUnary := by fun_prop
  have hZs : ComputableInPolyTime (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ => p.1.1.2)
      E (encList (encList encUnary)) := by fun_prop
  have hst : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        if p.1.2 < rawN p.1.1.1 then p.1.2 else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1)
      E encUnary := by polytime
  have hcnt : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        if p.1.2 < rawN p.1.1.1 then 0 else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1)
      E encUnary := by polytime
  have hs' : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        rawDelta p.1.1.1
          (if p.1.2 < rawN p.1.1.1 then p.1.2 else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)
      E encUnary := rawDelta_pt.comp (((by fun_prop : ComputableInPolyTime
        (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ => p.1.1.1) E encRawDA).prod hst).prod hx)
  have hzeroBranch : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        if p.1.1.2.any (fun L => L.head? ==
            some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2))
        then 1 else 0) E encUnary := by
    have hany : ComputableInPolyTime
        (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
          p.1.1.2.any fun L => L.head? ==
            some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2))
        E encBool := by
      refine anyWithInput hZs ?_
      exact beq ((head? encUnary).comp (snd E (encList encUnary)))
        ((optionSome encUnary).comp (hs'.comp (fst E (encList encUnary))))
    exact hany.ite (const 1) (const 0)
  have hposBranch : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        (p.1.1.2.find? fun L => L.any fun u =>
            u == (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1)).elim 0 fun L =>
          if L.any (fun u => u == rawDelta p.1.1.1
              (if p.1.2 < rawN p.1.1.1 then p.1.2
                else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2) &&
            decide ((if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) < L.length)
          then
            if L[if p.1.2 < rawN p.1.1.1 then 0
                else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1]? ==
              some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
                else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)
            then (if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) + 1
            else (if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1)
          else 0) E encUnary := by
    have hfind : ComputableInPolyTime
        (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
          p.1.1.2.find? fun L => L.any fun u =>
            u == (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1))
        E (encOption (encList encUnary)) := by
      refine findWithInput hZs ?_
      refine anyWithInput (snd E (encList encUnary)) ?_
      exact unary_beq (snd _ encUnary) (hst.comp (by fun_prop))
    refine optionElimWithInput hfind (const 0) ?_
    have hs'1 := hs'.comp (fst E (encList encUnary))
    have hcnt1 := hcnt.comp (fst E (encList encUnary))
    have hL := snd E (encList encUnary)
    have hmem : ComputableInPolyTime
        (fun q : (((RawDA × List (List ℕ)) × ℕ) × ℕ) × List ℕ =>
          q.2.any fun u => u == rawDelta q.1.1.1.1
            (if q.1.1.2 < rawN q.1.1.1.1 then q.1.1.2
              else (q.1.1.2 - rawN q.1.1.1.1) / rawN q.1.1.1.1) q.1.2)
        (encPair E (encList encUnary)) encBool := by
      refine anyWithInput hL ?_
      exact unary_beq (snd _ encUnary) (hs'1.comp (fst _ encUnary))
    have hlt : ComputableInPolyTime
        (fun q : (((RawDA × List (List ℕ)) × ℕ) × ℕ) × List ℕ =>
          decide ((if q.1.1.2 < rawN q.1.1.1.1 then 0
            else (q.1.1.2 - rawN q.1.1.1.1) % rawN q.1.1.1.1 + 1) < q.2.length))
        (encPair E (encList encUnary)) encBool := by polytime
    have hget : ComputableInPolyTime
        (fun q : (((RawDA × List (List ℕ)) × ℕ) × ℕ) × List ℕ =>
          q.2[if q.1.1.2 < rawN q.1.1.1.1 then 0
            else (q.1.1.2 - rawN q.1.1.1.1) % rawN q.1.1.1.1 + 1]? ==
          some (rawDelta q.1.1.1.1 (if q.1.1.2 < rawN q.1.1.1.1 then q.1.1.2
            else (q.1.1.2 - rawN q.1.1.1.1) / rawN q.1.1.1.1) q.1.2))
        (encPair E (encList encUnary)) encBool :=
      beq (getElem? hL hcnt1) ((optionSome encUnary).comp hs'1)
    have hinner : ComputableInPolyTime
        (fun q : (((RawDA × List (List ℕ)) × ℕ) × ℕ) × List ℕ =>
          if q.2[if q.1.1.2 < rawN q.1.1.1.1 then 0
              else (q.1.1.2 - rawN q.1.1.1.1) % rawN q.1.1.1.1 + 1]? ==
            some (rawDelta q.1.1.1.1 (if q.1.1.2 < rawN q.1.1.1.1 then q.1.1.2
              else (q.1.1.2 - rawN q.1.1.1.1) / rawN q.1.1.1.1) q.1.2)
          then (if q.1.1.2 < rawN q.1.1.1.1 then 0
            else (q.1.1.2 - rawN q.1.1.1.1) % rawN q.1.1.1.1 + 1) + 1
          else (if q.1.1.2 < rawN q.1.1.1.1 then 0
            else (q.1.1.2 - rawN q.1.1.1.1) % rawN q.1.1.1.1 + 1))
        (encPair E (encList encUnary)) encUnary :=
      hget.ite (unary_add.comp (hcnt1.prod (const 1))) hcnt1
    exact (bool_and.comp (hmem.prod hlt)).ite hinner (const 0)
  have hc' : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        if (if p.1.2 < rawN p.1.1.1 then 0 else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) == 0
        then (if p.1.1.2.any (fun L => L.head? ==
            some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)) then 1 else 0)
        else (p.1.1.2.find? fun L => L.any fun u =>
            u == (if p.1.2 < rawN p.1.1.1 then p.1.2
              else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1)).elim 0 fun L =>
          if L.any (fun u => u == rawDelta p.1.1.1
              (if p.1.2 < rawN p.1.1.1 then p.1.2
                else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2) &&
            decide ((if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) < L.length)
          then
            if L[if p.1.2 < rawN p.1.1.1 then 0
                else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1]? ==
              some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
                else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)
            then (if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) + 1
            else (if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1)
          else 0) E encUnary :=
    (unary_beq hcnt (const 0)).ite hzeroBranch hposBranch
  have hpack : ComputableInPolyTime
      (fun p : ((RawDA × List (List ℕ)) × ℕ) × ℕ =>
        rawN p.1.1.1 +
          rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
            else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2 * rawN p.1.1.1 +
          ((if (if p.1.2 < rawN p.1.1.1 then 0
              else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) == 0
            then (if p.1.1.2.any (fun L => L.head? ==
                some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
                  else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)) then 1 else 0)
            else (p.1.1.2.find? fun L => L.any fun u =>
                u == (if p.1.2 < rawN p.1.1.1 then p.1.2
                  else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1)).elim 0 fun L =>
              if L.any (fun u => u == rawDelta p.1.1.1
                  (if p.1.2 < rawN p.1.1.1 then p.1.2
                    else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2) &&
                decide ((if p.1.2 < rawN p.1.1.1 then 0
                  else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) < L.length)
              then
                if L[if p.1.2 < rawN p.1.1.1 then 0
                    else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1]? ==
                  some (rawDelta p.1.1.1 (if p.1.2 < rawN p.1.1.1 then p.1.2
                    else (p.1.2 - rawN p.1.1.1) / rawN p.1.1.1) p.2)
                then (if p.1.2 < rawN p.1.1.1 then 0
                  else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1) + 1
                else (if p.1.2 < rawN p.1.1.1 then 0
                  else (p.1.2 - rawN p.1.1.1) % rawN p.1.1.1 + 1)
              else 0) - 1)) E encUnary := by
    exact unary_add.comp ((unary_add.comp (hn.prod (unary_mul.comp (hs'.prod hn)))).prod
      (unary_sub.comp (hc'.prod (const 1))))
  exact (unary_beq hc' (const 0)).ite hs' hpack

private theorem rawMaxLoopAccept_pt :
    ComputableInPolyTime
      (fun p : (ℕ × List (List ℕ)) × ℕ => rawMaxLoopAccept p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encList encUnary))) encUnary) encBool := by
  unfold rawMaxLoopAccept
  let E := encPair (encPair encUnary (encList (encList encUnary))) encUnary
  have hZs : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ => p.1.2)
      E (encList (encList encUnary)) := by fun_prop
  refine anyWithInput hZs ?_
  have hst : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        if q.1.2 < q.1.1.1 then q.1.2 else (q.1.2 - q.1.1.1) / q.1.1.1)
      (encPair E (encList encUnary)) encUnary := by polytime
  have hcnt : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        if q.1.2 < q.1.1.1 then 0 else (q.1.2 - q.1.1.1) % q.1.1.1 + 1)
      (encPair E (encList encUnary)) encUnary := by polytime
  have hL := snd E (encList encUnary)
  have hlen : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ => q.2.length)
      (encPair E (encList encUnary)) encUnary := (length_list encUnary).comp hL
  have h1 : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        ((if q.1.2 < q.1.1.1 then 0 else (q.1.2 - q.1.1.1) % q.1.1.1 + 1) == q.2.length) &&
          decide (1 ≤ q.2.length))
      (encPair E (encList encUnary)) encBool := by polytime
  have h2 : ComputableInPolyTime
      (fun q : ((ℕ × List (List ℕ)) × ℕ) × List ℕ =>
        q.2[q.2.length - 1]? ==
          some (if q.1.2 < q.1.1.1 then q.1.2 else (q.1.2 - q.1.1.1) / q.1.1.1))
      (encPair E (encList encUnary)) encBool :=
    beq (getElem? hL (unary_sub.comp (hlen.prod (const 1)))) ((optionSome encUnary).comp hst)
  exact bool_and.comp (h1.prod h2)

private theorem rawBaireBuchi_entry₂_pt :
    ComputableInPolyTime
      (fun t : ((RawMuller × ℕ) × ℕ) × ℕ =>
        rawMaxLoopNext t.1.1.1.1 (termLists t.1.1.1.1 (reachMat t.1.1.1.1)) t.1.1.2 t.1.2 == t.2)
      (encPair (encPair (encPair encRawMuller encUnary) encUnary) encUnary) encBool := by
  let E1 := encPair encRawMuller encUnary
  let E2 := encPair E1 encUnary
  let E3 := encPair E2 encUnary
  have hda : ComputableInPolyTime (fun M : RawMuller => M.1) encRawMuller encRawDA := by
    rw [encRawMuller_eq]; exact fst encRawDA (encList encBits)
  have hR : ComputableInPolyTime (fun M : RawMuller => reachMat M.1) encRawMuller encBits :=
    reachMat_polyTime.comp' hda
  have hdar : ComputableInPolyTime (fun M : RawMuller => ((M.1, reachMat M.1) : DAR))
      encRawMuller encDAR := by
    rw [encDAR_eq]; exact hda.prod hR
  have hZs : ComputableInPolyTime (fun M : RawMuller => termLists M.1 (reachMat M.1))
      encRawMuller (encList (encList encUnary)) := termLists_pt.comp' hdar
  have hM3 : ComputableInPolyTime (fun t : ((RawMuller × ℕ) × ℕ) × ℕ => t.1.1.1)
      E3 encRawMuller :=
    ((fst encRawMuller encUnary).comp' (fst E1 encUnary)).comp' (fst E2 encUnary)
  have hq3 : ComputableInPolyTime (fun t : ((RawMuller × ℕ) × ℕ) × ℕ => t.1.1.2)
      E3 encUnary := (snd encRawMuller encUnary).comp' ((fst E1 encUnary).comp' (fst E2 encUnary))
  have hx3 : ComputableInPolyTime (fun t : ((RawMuller × ℕ) × ℕ) × ℕ => t.1.2)
      E3 encUnary := (snd E1 encUnary).comp' (fst E2 encUnary)
  have hq'3 : ComputableInPolyTime (fun t : ((RawMuller × ℕ) × ℕ) × ℕ => t.2)
      E3 encUnary := snd E2 encUnary
  have hnext : ComputableInPolyTime
      (fun t : ((RawMuller × ℕ) × ℕ) × ℕ =>
        rawMaxLoopNext t.1.1.1.1 (termLists t.1.1.1.1 (reachMat t.1.1.1.1)) t.1.1.2 t.1.2)
      E3 encUnary :=
    rawMaxLoopNext_pt.comp' ((((hda.comp' hM3).prod (hZs.comp' hM3)).prod hq3).prod hx3)
  exact unary_beq hnext hq'3

private theorem rawBaireBuchi_tb₂_pt :
    ComputableInPolyTime
      (fun M : RawMuller =>
        (List.range (rawN M.1 + rawN M.1 * rawN M.1)).flatMap fun q =>
          (List.range (rawR M.1)).flatMap fun x =>
            (List.range (rawN M.1 + rawN M.1 * rawN M.1)).map fun q' =>
              rawMaxLoopNext M.1 (termLists M.1 (reachMat M.1)) q x == q')
      encRawMuller encBits := by
  let E1 := encPair encRawMuller encUnary
  let E2 := encPair E1 encUnary
  have hda : ComputableInPolyTime (fun M : RawMuller => M.1) encRawMuller encRawDA := by
    rw [encRawMuller_eq]; exact fst encRawDA (encList encBits)
  have hn : ComputableInPolyTime (fun M : RawMuller => rawN M.1) encRawMuller encUnary :=
    rawN_pt.comp' hda
  have hr : ComputableInPolyTime (fun M : RawMuller => rawR M.1) encRawMuller encUnary :=
    rawR_pt.comp' hda
  have hn₂ : ComputableInPolyTime (fun M : RawMuller => rawN M.1 + rawN M.1 * rawN M.1)
      encRawMuller encUnary := unary_add.comp' (hn.prod (unary_mul.comp' (hn.prod hn)))
  refine flatMapToBitsWithInput (range.comp' hn₂) ?_
  refine flatMapToBitsWithInput (range.comp' (hr.comp' (fst encRawMuller encUnary))) ?_
  have hM2 : ComputableInPolyTime (fun t : (RawMuller × ℕ) × ℕ => t.1.1) E2 encRawMuller :=
    (fst encRawMuller encUnary).comp' (fst E1 encUnary)
  exact mapToBitsWithInput (range.comp' (hn₂.comp' hM2)) rawBaireBuchi_entry₂_pt

/-- **Section 4.2 polynomial-time certificate**: `rawBaireBuchi` is computable in polynomial
time under `encRawMuller` and `encRawBuchi`. -/
theorem rawBaireBuchi_polyTime :
    ComputableInPolyTime rawBaireBuchi encRawMuller (encPair encRawBuchi encRawBuchi) := by
  unfold rawBaireBuchi
  have hda : ComputableInPolyTime (fun M : RawMuller => M.1) encRawMuller encRawDA := by
    rw [encRawMuller_eq]; exact fst encRawDA (encList encBits)
  have hR : ComputableInPolyTime (fun M : RawMuller => reachMat M.1) encRawMuller encBits :=
    reachMat_polyTime.comp' hda
  have hdar : ComputableInPolyTime (fun M : RawMuller => ((M.1, reachMat M.1) : DAR))
      encRawMuller encDAR := by
    rw [encDAR_eq]; exact hda.prod hR
  have hA₁ : ComputableInPolyTime (fun M : RawMuller => rawMergedDA M.1 (reachMat M.1))
      encRawMuller encRawDA := rawMergedDA_pt.comp' hdar
  have hn₁ : ComputableInPolyTime
      (fun M : RawMuller => (keptStates M.1 (reachMat M.1)).length) encRawMuller encUnary :=
    (length_list encUnary).comp' (keptStates_pt.comp' hdar)
  have haccReps : ComputableInPolyTime (fun M : RawMuller => accTermReps M (reachMat M.1))
      encRawMuller (encList encUnary) := accTermReps_pt.comp' (id'.prod hR)
  have hacc₁ : ComputableInPolyTime
      (fun M : RawMuller =>
        (List.range (keptStates M.1 (reachMat M.1)).length).map fun i =>
          (accTermReps M (reachMat M.1)).any fun rep => i == quotIdx M.1 (reachMat M.1) rep)
      encRawMuller encBits := by
    let E1 := encPair encRawMuller encUnary
    refine mapToBitsWithInput (range.comp' hn₁) ?_
    refine anyWithInput (haccReps.comp' (fst encRawMuller encUnary)) ?_
    have hdar2 : ComputableInPolyTime
        (fun q : (RawMuller × ℕ) × ℕ => ((q.1.1.1, reachMat q.1.1.1) : DAR))
        (encPair E1 encUnary) encDAR :=
      hdar.comp' ((fst encRawMuller encUnary).comp' (fst E1 encUnary))
    have hqi : ComputableInPolyTime
        (fun q : (RawMuller × ℕ) × ℕ => quotIdx q.1.1.1 (reachMat q.1.1.1) q.2)
        (encPair E1 encUnary) encUnary :=
      quotIdx_pt.comp' (hdar2.prod (snd E1 encUnary))
    have hi2 : ComputableInPolyTime (fun q : (RawMuller × ℕ) × ℕ => q.1.2)
        (encPair E1 encUnary) encUnary :=
      (snd encRawMuller encUnary).comp' (fst E1 encUnary)
    exact unary_beq hi2 hqi
  have hZs : ComputableInPolyTime (fun M : RawMuller => termLists M.1 (reachMat M.1))
      encRawMuller (encList (encList encUnary)) := termLists_pt.comp' hdar
  have hn : ComputableInPolyTime (fun M : RawMuller => rawN M.1) encRawMuller encUnary :=
    rawN_pt.comp' hda
  have hr : ComputableInPolyTime (fun M : RawMuller => rawR M.1) encRawMuller encUnary :=
    rawR_pt.comp' hda
  have hs0 : ComputableInPolyTime (fun M : RawMuller => rawStart M.1) encRawMuller encUnary :=
    rawStart_pt.comp' hda
  have hn₂ : ComputableInPolyTime (fun M : RawMuller => rawN M.1 + rawN M.1 * rawN M.1)
      encRawMuller encUnary := unary_add.comp' (hn.prod (unary_mul.comp' (hn.prod hn)))
  have hA₂ : ComputableInPolyTime
      (fun M : RawMuller =>
        ((rawN M.1 + rawN M.1 * rawN M.1, rawR M.1, rawStart M.1,
          (List.range (rawN M.1 + rawN M.1 * rawN M.1)).flatMap fun q =>
            (List.range (rawR M.1)).flatMap fun x =>
              (List.range (rawN M.1 + rawN M.1 * rawN M.1)).map fun q' =>
                rawMaxLoopNext M.1 (termLists M.1 (reachMat M.1)) q x == q') : RawDA))
      encRawMuller encRawDA := mkRawDA_pt hn₂ hr hs0 rawBaireBuchi_tb₂_pt
  have hacc₂ : ComputableInPolyTime
      (fun M : RawMuller =>
        (List.range (rawN M.1 + rawN M.1 * rawN M.1)).map fun q =>
          rawMaxLoopAccept (rawN M.1) (termLists M.1 (reachMat M.1)) q)
      encRawMuller encBits := by
    refine mapToBitsWithInput (range.comp' hn₂) ?_
    exact rawMaxLoopAccept_pt.comp'
      (((hn.comp' (fst encRawMuller encUnary)).prod (hZs.comp' (fst encRawMuller encUnary))).prod
        (snd encRawMuller encUnary))
  have hB₁ : ComputableInPolyTime
      (fun M : RawMuller =>
        ((rawMergedDA M.1 (reachMat M.1),
          (List.range (keptStates M.1 (reachMat M.1)).length).map fun i =>
            (accTermReps M (reachMat M.1)).any fun rep => i == quotIdx M.1 (reachMat M.1) rep) :
          RawBuchi))
      encRawMuller encRawBuchi := by
    rw [encRawBuchi_eq]; exact hA₁.prod hacc₁
  have hB₂ : ComputableInPolyTime
      (fun M : RawMuller =>
        (((rawN M.1 + rawN M.1 * rawN M.1, rawR M.1, rawStart M.1,
          (List.range (rawN M.1 + rawN M.1 * rawN M.1)).flatMap fun q =>
            (List.range (rawR M.1)).flatMap fun x =>
              (List.range (rawN M.1 + rawN M.1 * rawN M.1)).map fun q' =>
                rawMaxLoopNext M.1 (termLists M.1 (reachMat M.1)) q x == q'),
          (List.range (rawN M.1 + rawN M.1 * rawN M.1)).map fun q =>
            rawMaxLoopAccept (rawN M.1) (termLists M.1 (reachMat M.1)) q) : RawBuchi))
      encRawMuller encRawBuchi := by
    rw [encRawBuchi_eq]; exact hA₂.prod hacc₂
  exact hB₁.prod hB₂

end Papers.arxiv_2501_15192
