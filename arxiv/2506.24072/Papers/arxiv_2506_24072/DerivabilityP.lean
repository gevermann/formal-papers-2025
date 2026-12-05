module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R Ramanujam, Vaishnavi Sundararajan, S P
   Suresh, "Protocol insecurity with finitely many sessions and XOR", arXiv:2506.24072,
   https://arxiv.org/abs/2506.24072. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_24072.DagClosure
public import Papers.arxiv_2506_24072.SubtermProperty
public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Complexity.Problems.XORSAT.Dense
import Mathlib.Tactic.FunProp

/-!
# Polynomial-Time Dolev–Yao Derivability with XOR (Theorem 6)

This module formalizes Theorem 6 (`main.tex:450–461`) of R Ramanujam, Vaishnavi Sundararajan,
and S P Suresh, *Protocol insecurity with finitely many sessions and XOR* (`arXiv:2506.24072`):
given a DAG representing a normalized finite set `X ∪ {t}` of size `N = ‖X ∪ {t}‖ = |st(X ∪ {t})|`,
deciding whether `X ⊢_dy t` lies in the native multi-tape Turing machine complexity class
`Cslib.Complexity.P`.

Following `main.tex:454–461`, each iteration `oneStep` enlarges the current derived-node bitmask `Y`
in two stages:
1. Stage 1 (`stage1Bit`): apply all non-XOR constructor/destructor rules (`pk`, `pair`, `senc`,
   `aenc`, `split`, `sdec`, `adec`) plus the nullary XOR `0`.
2. Stage 2 (`xorInput`): test whether a DAG node `u` is an XOR combination of nodes in `Y` by
   solving a dense linear system over `GF(2)` via `Cslib.Complexity.XORSAT.Dense.decide`.

Iterating `oneStep` `N` times stabilizes at a fixed point containing `t` iff `X ⊢_dy t` (by the
Normalization Theorem and Subterm Property from `Derivations` and `SubtermProperty`).

## Main definitions

* `Papers.arxiv_2506_24072.DagDerivInstance`, `encDagDerivInstance`: DAG-represented derivability
  instances `(X, t)` and their canonical binary encoding.
* `Papers.arxiv_2506_24072.dagDerivLanguage`: the Dolev–Yao with XOR derivability language.
* `Papers.arxiv_2506_24072.oneStep`, `derivClosure`, `derivCheck`: the two-stage saturation
  algorithm over `GF(2)` Gaussian elimination (`Cslib.Complexity.XORSAT.Dense.decide`).

## Main results

* `Papers.arxiv_2506_24072.derivCheck_eq_true_iff`: soundness and completeness of `derivCheck`.
* `Papers.arxiv_2506_24072.computableInPolyTime_derivClosure`,
  `computableInPolyTime_derivCheck`: native multi-tape polynomial-time certificates.
* `Papers.arxiv_2506_24072.thm_derivability_mem_P`: **Theorem 6 (`main.tex:450–452`)**,
  `dagDerivLanguage ∈ Cslib.Complexity.P encDagDerivInstance`.
* `Papers.arxiv_2506_24072.exists_dagDerivInstance_of_normalized`: every normalized `(X, t)`
  has a canonical DAG representation of exact node count `‖X ∪ {t}‖`.
* `Papers.arxiv_2506_24072.non_vacuity_dagDerivLanguage`: concrete positive and negative
  instances in `dagDerivLanguage`.
-/

public section

namespace Papers.arxiv_2506_24072

open Turing.MultiTapeTM
open Cslib.Complexity

/-! ### DAG derivability instances and language -/

/-- A DAG-represented derivability query `(X, t)` over `V = N = K = ℕ`, `zero = 0`, `idKey`. -/
@[ext] structure DagDerivInstance where
  /-- Topologically ordered hash-consed DAG containing `st(X ∪ {t})`. -/
  nodes : List DagNode
  /-- DAG indices of the premise set `X`. -/
  premises : List ℕ
  /-- DAG index of the target term `t`. -/
  target : ℕ
  deriving DecidableEq

/-- Canonical binary encoding of `DagDerivInstance`. -/
enc_structure encDagDerivInstance : DagDerivInstance where
  nodes : (encList encDagNode), premises : (encList encNat), target : encNat

/-- Well-formedness of a DAG derivability instance. -/
@[expose] def DagDerivInstance.WellFormed (inst : DagDerivInstance) : Prop :=
  DagWellFormed inst.nodes ∧
  (∀ i ∈ inst.premises, i < inst.nodes.length) ∧
  inst.target < inst.nodes.length

/-- Semantic premise set `X` represented by `inst`. -/
def DagDerivInstance.premiseSet (inst : DagDerivInstance) : Finset (Term ℕ ℕ ℕ) :=
  (inst.premises.map (fun i => (evalDag inst.nodes).getD i (.name 0))).toFinset

/-- Semantic target term `t` represented by `inst`. -/
def DagDerivInstance.targetTerm (inst : DagDerivInstance) : Term ℕ ℕ ℕ :=
  (evalDag inst.nodes).getD inst.target (.name 0)

theorem DagDerivInstance.mem_premiseSet {inst : DagDerivInstance} {u : Term ℕ ℕ ℕ} :
    u ∈ inst.premiseSet ↔
      ∃ i ∈ inst.premises, (evalDag inst.nodes).getD i (.name 0) = u := by
  simp [premiseSet]

theorem DagDerivInstance.targetTerm_eq (inst : DagDerivInstance) :
    inst.targetTerm = (evalDag inst.nodes).getD inst.target (.name 0) := by
  simp [targetTerm]

/-- The Dolev–Yao with XOR derivability decision problem (`main.tex:450–452`): well-formed DAG
instances `(X, t)` satisfying `X ⊢_dy t`. -/
@[expose] def dagDerivLanguage : Set DagDerivInstance :=
  {inst | inst.WellFormed ∧ Derivation.Derives 0 idKey inst.premiseSet inst.targetTerm}

/-! ### Two-stage saturation algorithm (`main.tex:454–461`) -/

/-- Stage 1 of `oneStep`: check whether node `u` is already in `Y`, equals `0`, or is derivable
from `Y` by a single non-XOR rule (`pk`, `pair`, `senc`, `aenc`, `split`, `sdec`, `adec`). -/
def stage1Bit (nodes : List DagNode) (Y : List Bool) (u : ℕ) : Bool :=
  let nd := nodes.getD u defaultDagNode
  Y.getD u false ||
  (decide (nd.tag = 1) && decide (nd.arg1 = 0)) ||
  (decide (nd.tag = 2) && Y.getD nd.arg1 false) ||
  ((decide (nd.tag = 3) || decide (nd.tag = 4) || decide (nd.tag = 5)) &&
    Y.getD nd.arg1 false && Y.getD nd.arg2 false) ||
  (List.range nodes.length).any (fun j =>
    Y.getD j false &&
    let ndj := nodes.getD j defaultDagNode
    (decide (ndj.tag = 3) && (decide (ndj.arg1 = u) || decide (ndj.arg2 = u))) ||
    (decide (ndj.tag = 4) && decide (ndj.arg1 = u) && Y.getD ndj.arg2 false) ||
    (decide (ndj.tag = 5) && decide (ndj.arg1 = u) &&
      Y.getD (nodes.getD ndj.arg2 defaultDagNode).arg1 false))

/-- Row `r` of the `GF(2)` linear system testing whether node `u` is an XOR of nodes in `Y`. -/
def xorRow (nodes : List DagNode) (Y : List Bool) (u r : ℕ) :
    XORSAT.Dense.Row :=
  ⟨(List.range nodes.length).map (fun j => Y.getD j false && hasStdFactor nodes j r),
    hasStdFactor nodes u r⟩

/-- Dense `GF(2)` XOR-SAT instance testing whether `evalDag[u] = nf(⊕ M)` for some `M ⊆ Y`. -/
def xorInput (nodes : List DagNode) (Y : List Bool) (u : ℕ) :
    XORSAT.Dense.Input :=
  ⟨nodes.length, (List.range nodes.length).map (fun r => xorRow nodes Y u r)⟩

/-- One saturation round `onestep(Y)` combining Stage 1 and Stage 2 (`main.tex:455–460`). -/
def oneStep (nodes : List DagNode) (Y : List Bool) : List Bool :=
  (List.range nodes.length).map (fun u =>
    stage1Bit nodes Y u || XORSAT.Dense.decide (xorInput nodes Y u))

/-- Fixed-point saturation `Y_N = onestep^[N](init)` (`main.tex:458`). -/
def derivClosure (nodes : List DagNode) (init : List Bool) : List Bool :=
  (oneStep nodes)^[nodes.length] init

/-- Convert a list of node indices into a bitmask of length `n`. -/
def initMaskOfIndices (n : ℕ) (idxs : List ℕ) : List Bool :=
  (List.range n).map (fun i => idxs.contains i)

/-- Tuple-level core of `derivCheck` on `((nodes, premises), target)`. -/
def derivCheckCore (p : (List DagNode × List ℕ) × ℕ) : Bool :=
  dagWellFormedBool p.1.1 &&
  p.1.2.all (fun i => decide (i < p.1.1.length)) &&
  decide (p.2 < p.1.1.length) &&
  (derivClosure p.1.1 (initMaskOfIndices p.1.1.length p.1.2)).getD p.2 false

/-- Complete polynomial-time decider for `dagDerivLanguage` (`main.tex:450–461`). -/
def derivCheck (inst : DagDerivInstance) : Bool :=
  derivCheckCore ((inst.nodes, inst.premises), inst.target)

@[simp] theorem oneStep_length (nodes : List DagNode) (Y : List Bool) :
    (oneStep nodes Y).length = nodes.length := by
  simp [oneStep]

@[simp] theorem initMaskOfIndices_length (n : ℕ) (idxs : List ℕ) :
    (initMaskOfIndices n idxs).length = n := by
  simp [initMaskOfIndices]

theorem initMaskOfIndices_getD (n : ℕ) (idxs : List ℕ) {i : ℕ} (hi : i < n) :
    (initMaskOfIndices n idxs).getD i false = idxs.contains i := by
  simp [initMaskOfIndices, List.getD_eq_getElem?_getD, List.getElem?_range hi]

/-! ### `GF(2)` parity bridge lemmas -/

private theorem dot_range_eq_true_iff (N : ℕ) (p : ℕ → Bool) (a : List Bool) (ha : a.length = N) :
    XORSAT.Dense.dot ((List.range N).map p) a = true ↔
      ((List.range N).countP (fun j => p j && a.getD j false)) % 2 = 1 := by
  induction N generalizing p a with
  | zero =>
    cases a with
    | nil => simp [XORSAT.Dense.dot]
    | cons _ _ => simp at ha
  | succ N ih =>
    cases a with
    | nil => simp at ha
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at ha
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, XORSAT.Dense.dot,
        List.countP_cons, List.countP_map]
      have hcomp1 : (fun x => (p (x + 1) && (b :: bs).getD (x + 1) false)) =
          (fun x => p (x + 1) && bs.getD x false) := by
        funext x; simp [List.getD_eq_getElem?_getD]
      have h0 : (b :: bs).getD 0 false = b := rfl
      have hih := ih (fun x => p (x + 1)) bs ha
      have hadd : (p 0 * b + XORSAT.Dense.dot ((List.range N).map (p ∘ Nat.succ)) bs = true) ↔
          (xor (p 0 && b)
            (XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs) = true) := by
        change (p 0 * b + XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs = true) ↔ _
        generalize p 0 = c
        generalize XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs = d
        cases c <;> cases b <;> cases d <;> decide
      rw [hadd, h0]
      change (xor (p 0 && b)
        (XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs) = true) ↔
        (((List.range N).countP (fun x => p (x + 1) && bs.getD x false)) +
          if p 0 && b then 1 else 0) % 2 = 1
      cases hpb : p 0 && b with
      | false =>
        simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hih
      | true =>
        simp only [Bool.true_xor, ↓reduceIte, Bool.not_eq_true']
        have hnot : (XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs = false) ↔
            ¬ (XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs = true) := by
          cases XORSAT.Dense.dot ((List.range N).map (fun x => p (x + 1))) bs <;> decide
        rw [hnot, hih]
        omega

private theorem mem_nfXorSet_iff_countP_odd (ts : List (Term ℕ ℕ ℕ)) (w : Term ℕ ℕ ℕ) :
    w ∈ Term.nfXorSet 0 ts ↔
      (ts.countP (fun t => decide (w ∈ Term.stdFactors 0 (Term.nf 0 t)))) % 2 = 1 := by
  induction ts with
  | nil => simp
  | cons t rest ih =>
    rw [Term.nfXorSet_cons, Finset.mem_symmDiff, List.countP_cons, ih]
    by_cases h : w ∈ Term.stdFactors 0 (Term.nf 0 t)
    · simp only [h, true_and, not_true_eq_false, and_false, or_false, decide_true, ↓reduceIte]
      omega
    · simp only [h, false_and, not_false_eq_true, and_true, false_or, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero]

private theorem xorInput_decide_eq_true_iff {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (Y : List Bool) {u : ℕ} (hu : u < nodes.length) :
    XORSAT.Dense.decide (xorInput nodes Y u) = true ↔
      ∃ ts : List (Term ℕ ℕ ℕ),
        (∀ w ∈ ts, ∃ j, ∃ hj : j < nodes.length,
          Y.getD j false = true ∧
          (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) = w) ∧
        Term.nf 0 (.xor ts) = (evalDag nodes)[u]'(by rw [evalDag_length]; exact hu) := by
  rw [XORSAT.Dense.decide_eq_true_iff]
  have hwidth : XORSAT.Dense.Width (xorInput nodes Y u).width (xorInput nodes Y u).rows := by
    intro e he
    simp only [xorInput, List.mem_map] at he
    rcases he with ⟨r, _, rfl⟩
    simp [xorInput, xorRow]
  simp only [XORSAT.Dense.Satisfiable, XORSAT.Dense.Holds, xorInput]
  constructor
  · rintro ⟨_, a, ha, hholds⟩
    let chosen := (List.range nodes.length).filter (fun j => Y.getD j false && a.getD j false)
    let ts := chosen.map (fun j => (evalDag nodes).getD j (.name 0))
    refine ⟨ts, ?_, ?_⟩
    · intro w hw
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      rcases List.mem_filter.mp hj with ⟨hjr, hya⟩
      have hjl := List.mem_range.mp hjr
      exact ⟨j, hjl, (Bool.and_eq_true _ _).mp hya |>.1, (evalDag_getD_eq_getElem nodes hjl).symm⟩
    · rw [← (isNormalized_evalDag hwf hu).nf_eq, Term.nf_eq_iff_stdFactors_eq,
        Term.stdFactors_nf_xor, (isNormalized_evalDag hwf hu).nf_eq]
      ext w
      have hsub_all : ∀ s ∈ Term.nfXorSet 0 ts ∪
          Term.stdFactors 0 ((evalDag nodes)[u]'(by rw [evalDag_length]; exact hu)),
          s ∈ (evalDag nodes).toFinset := by
        intro s hs
        rcases Finset.mem_union.mp hs with h1 | h2
        · have hsf := (mem_nfXorSet_iff_countP_odd ts s).mp h1
          have hpos : 0 < ts.countP (fun t => decide (s ∈ Term.stdFactors 0 (Term.nf 0 t))) := by
            omega
          rcases List.countP_pos_iff.mp hpos with ⟨t, ht, hst⟩
          rcases List.mem_map.mp ht with ⟨j, hj, rfl⟩
          have hjl := List.mem_range.mp (List.mem_filter.mp hj).1
          rw [evalDag_getD_eq_getElem nodes hjl, (isNormalized_evalDag hwf hjl).nf_eq] at hst
          have hst' := of_decide_eq_true hst
          have hnz :
              (evalDag nodes)[j]'(by rw [evalDag_length]; exact hjl) ≠ .name 0 := fun hz => by
            rw [hz, Term.stdFactors_name_zero] at hst'; exact Finset.notMem_empty s hst'
          exact subterms_evalDag_subset hwf hjl (Term.factor_mem_subterms
            ((Term.mem_factors_iff_mem_stdFactors (isNormalized_evalDag hwf hjl) hnz).mpr hst'))
        · have hnz : (evalDag nodes)[u]'(by rw [evalDag_length]; exact hu) ≠ .name 0 := fun hz => by
            rw [hz, Term.stdFactors_name_zero] at h2; exact Finset.notMem_empty s h2
          exact subterms_evalDag_subset hwf hu (Term.factor_mem_subterms
            ((Term.mem_factors_iff_mem_stdFactors (isNormalized_evalDag hwf hu) hnz).mpr h2))
      by_cases hw_dag : w ∈ (evalDag nodes).toFinset
      · rw [List.mem_toFinset, List.mem_iff_getElem] at hw_dag
        rcases hw_dag with ⟨r, hr, rfl⟩
        have hrl : r < nodes.length := by simpa [evalDag_length] using hr
        have hrow := hholds (xorRow nodes Y u r)
          (List.mem_map.mpr ⟨r, List.mem_range.mpr hrl, rfl⟩)
        rw [mem_nfXorSet_iff_countP_odd, ← hasStdFactor_eq_true_iff hwf hu hrl]
        have hcnt : ts.countP
            (fun t => decide ((evalDag nodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
              Term.stdFactors 0 (Term.nf 0 t))) =
            (List.range nodes.length).countP
              (fun j => (Y.getD j false && hasStdFactor nodes j r) && a.getD j false) := by
          have hstep1 : ts.countP
              (fun t => decide ((evalDag nodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
                Term.stdFactors 0 (Term.nf 0 t))) =
              chosen.countP (fun j => hasStdFactor nodes j r) := by
            rw [List.countP_map]
            refine List.countP_congr (fun j hj => ?_)
            have hjl := List.mem_range.mp (List.mem_filter.mp hj).1
            simp only [Function.comp_apply, evalDag_getD_eq_getElem nodes hjl,
              (isNormalized_evalDag hwf hjl).nf_eq]
            rw [decide_eq_true_eq, hasStdFactor_eq_true_iff hwf hjl hrl]
          rw [hstep1, List.countP_filter]
          refine List.countP_congr (fun j _ => ?_)
          cases Y.getD j false <;> cases hasStdFactor nodes j r <;> cases a.getD j false <;> decide
        rw [hcnt, ← dot_range_eq_true_iff nodes.length
          (fun j => Y.getD j false && hasStdFactor nodes j r) a ha]
        exact ⟨fun h => hrow.symm.trans h, fun h => hrow.trans h⟩
      · constructor
        · intro hw1; exact absurd (hsub_all w (Finset.mem_union_left _ hw1)) hw_dag
        · intro hw2; exact absurd (hsub_all w (Finset.mem_union_right _ hw2)) hw_dag
  · rintro ⟨ts, hts, hnf⟩
    let idxs : List ℕ := ts.map (fun w => (evalDag nodes).idxOf w)
    let a : List Bool := (List.range nodes.length).map (fun j => decide ((idxs.count j) % 2 = 1))
    refine ⟨hwidth, a, by simp [a], ?_⟩
    intro e he
    rcases List.mem_map.mp he with ⟨r, hr, rfl⟩
    have hrl : r < nodes.length := List.mem_range.mp hr
    simp only [xorRow]
    rw [Bool.eq_iff_iff, dot_range_eq_true_iff nodes.length _ a (by simp [a]),
      hasStdFactor_eq_true_iff hwf hu hrl, ← hnf, Term.stdFactors_nf_xor,
      mem_nfXorSet_iff_countP_odd]
    have hcnt_parity :
        ((List.range nodes.length).countP
          (fun j => (Y.getD j false && hasStdFactor nodes j r) && a.getD j false)) % 2 =
        (ts.countP (fun t =>
          decide ((evalDag nodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
            Term.stdFactors 0 (Term.nf 0 t)))) % 2 := by
      have hts_eval : ∀ w ∈ ts,
          ∃ j, ∃ hj : j < nodes.length, Y.getD j false = true ∧
            (evalDag nodes).idxOf w = j ∧
            (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) = w := by
        intro w hw
        rcases hts w hw with ⟨j, hjl, hjY, hjeq⟩
        have hidx : (evalDag nodes).idxOf w = j := by
          rw [← hjeq]
          exact List.Nodup.idxOf_getElem (evalDag_nodup hwf) j (by rw [evalDag_length]; exact hjl)
        exact ⟨j, hjl, hjY, hidx, hjeq⟩
      have hsum_eq :
          ts.countP (fun t =>
            decide ((evalDag nodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
              Term.stdFactors 0 (Term.nf 0 t))) =
          ((List.range nodes.length).map (fun j =>
            if hasStdFactor nodes j r then idxs.count j else 0)).sum := by
        have h1 : ts.countP (fun t =>
              decide ((evalDag nodes)[r]'(by rw [evalDag_length]; exact hrl) ∈
                Term.stdFactors 0 (Term.nf 0 t))) =
            idxs.countP (fun j => hasStdFactor nodes j r) := by
          rw [List.countP_map]
          refine List.countP_congr (fun t ht => ?_)
          rcases hts_eval t ht with ⟨j, hjl, _, hidx, hjeq⟩
          simp only [Function.comp_apply, hidx]
          rw [← hjeq, (isNormalized_evalDag hwf hjl).nf_eq, decide_eq_true_eq,
            hasStdFactor_eq_true_iff hwf hjl hrl]
        rw [h1]
        have hmem_range : ∀ j ∈ idxs, j < nodes.length := by
          intro j hj
          rcases List.mem_map.mp hj with ⟨t, ht, rfl⟩
          rcases hts_eval t ht with ⟨k, hkl, _, hidx, _⟩
          omega
        clear h1 hts_eval hts hnf
        suffices hsum : ∀ l : List ℕ, (∀ j ∈ l, j < nodes.length) →
            l.countP (fun j => hasStdFactor nodes j r) =
            ((List.range nodes.length).map (fun j =>
              if hasStdFactor nodes j r then l.count j else 0)).sum from
          hsum idxs hmem_range
        intro l hl
        induction l with
        | nil => simp
        | cons x xs ih =>
          have hx : x < nodes.length := hl x List.mem_cons_self
          have hxs : ∀ j ∈ xs, j < nodes.length :=
            fun j hj => hl j (List.mem_cons_of_mem x hj)
          rw [List.countP_cons, ih hxs]
          have hsplit : ∀ (m : ℕ),
              ((List.range m).map (fun j =>
                if hasStdFactor nodes j r then (x :: xs).count j else 0)).sum =
              ((List.range m).map (fun j =>
                if hasStdFactor nodes j r then xs.count j else 0)).sum +
              (if x < m ∧ hasStdFactor nodes x r = true then 1 else 0) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [List.range_succ, List.map_append, List.sum_append, List.map_append,
                List.sum_append, ihm]
              simp only [List.map_singleton, List.sum_singleton, List.count_cons, beq_iff_eq]
              by_cases hxm : x = m
              · subst hxm
                by_cases hf : hasStdFactor nodes x r = true
                · simp [hf]; omega
                · simp [hf]
              · have h1 : (x < m + 1) ↔ (x < m) := by omega
                by_cases hf : hasStdFactor nodes m r = true
                · simp [hxm, h1, hf]; omega
                · simp [h1, hf]
          rw [hsplit nodes.length]
          by_cases hf : hasStdFactor nodes x r = true
          · simp [hx, hf]
          · simp [hx, hf]
      rw [hsum_eq]
      have hmod : ∀ (l : List ℕ), (∀ j ∈ l, j < nodes.length) →
          (l.countP (fun j => (Y.getD j false && hasStdFactor nodes j r) && a.getD j false)) % 2 =
          ((l.map (fun j => if hasStdFactor nodes j r then idxs.count j else 0)).sum) % 2 := by
        intro l hl
        induction l with
        | nil => simp
        | cons j js ihj =>
          have hjl := hl j List.mem_cons_self
          have hjs := fun k hk => hl k (List.mem_cons_of_mem j hk)
          rw [List.countP_cons, List.map_cons, List.sum_cons]
          have ha_j : a.getD j false = decide ((idxs.count j) % 2 = 1) := by
            simp [a, List.getD_eq_getElem?_getD, List.getElem?_range hjl]
          have hpos_Y : 0 < idxs.count j → Y.getD j false = true := by
            intro hpos
            have hjmem : j ∈ idxs := List.count_pos_iff.mp hpos
            rcases List.mem_map.mp hjmem with ⟨t, ht, hidx⟩
            rcases hts_eval t ht with ⟨k, _, hkY, hkidx, _⟩
            have hjk : k = j := hkidx.symm.trans hidx
            exact hjk ▸ hkY
          have hih := ihj hjs
          by_cases hf : hasStdFactor nodes j r = true
          · by_cases hodd : (idxs.count j) % 2 = 1
            · have hYj : Y.getD j false = true := hpos_Y (by omega)
              simp only [hf, hYj, ha_j, hodd, decide_true, Bool.and_self, ↓reduceIte]
              omega
            · simp only [hf, ha_j, hodd, decide_false, Bool.and_false, Bool.false_eq_true,
                ↓reduceIte, Nat.add_zero]
              omega
          · simp only [hf, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Nat.add_zero, Nat.zero_add]
            exact hih
      exact hmod (List.range nodes.length) (fun j hj => List.mem_range.mp hj)
    rw [hcnt_parity]

/-! ### Soundness and completeness of `derivCheck` (`main.tex:454–461`) -/

private theorem oneStep_mono (nodes : List DagNode) (Y : List Bool) {u : ℕ}
    (hu : u < nodes.length) (hY : Y.getD u false = true) :
    (oneStep nodes Y).getD u false = true := by
  simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hu, Option.map_some, Option.getD_some, Bool.or_eq_true]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (by simpa [List.getD_eq_getElem?_getD] using hY)))))

private theorem derivClosure_sound {nodes : List DagNode} (hwf : DagWellFormed nodes)
    (X : Finset (Term ℕ ℕ ℕ)) (init : List Bool)
    (hinit : ∀ i (hi : i < nodes.length), init.getD i false = true →
      (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) ∈ X) :
    ∀ k i (hi : i < nodes.length),
      ((oneStep nodes)^[k] init).getD i false = true →
      Derivation.Derives 0 idKey X ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) := by
  intro k
  induction k with
  | zero =>
    intro i hi h0
    exact Derivation.derives_of_mem (hinit i hi h0) (isNormalized_evalDag hwf hi)
  | succ k ih =>
    intro i hi hstep
    rw [Function.iterate_succ_apply'] at hstep
    let Y := (oneStep nodes)^[k] init
    have hstep' : stage1Bit nodes Y i = true ∨ XORSAT.Dense.decide (xorInput nodes Y i) = true := by
      simpa [oneStep, Y, List.getD_eq_getElem?_getD, List.getElem?_range hi] using hstep
    rcases hstep' with hs1 | hs2
    · simp only [stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        List.any_eq_true] at hs1
      rcases hs1 with ((((hkeep | ⟨ht1, ha1⟩) | ⟨ht2, harg1⟩) | ⟨⟨ht345, harg1⟩, harg2⟩) |
        ⟨j, hjr, hjY, hdest⟩)
      · exact ih i hi (by simpa [Y, List.getD_eq_getElem?_getD] using hkeep)
      · rw [evalDag_getElem_eq_name hi ht1, ha1]; exact Derivation.derives_zero X
      · rcases evalDag_getElem_eq_pk hwf hi ht2 with ⟨h1, ht1, heq⟩
        have h1l := lt_trans h1 hi
        rcases ih _ h1l (by simpa [Y, List.getD_eq_getElem?_getD] using harg1) with ⟨π₁, hπ₁⟩
        have hname : (evalDag nodes)[nodes[i].arg1]'(by rw [evalDag_length]; exact h1l) =
            .name (idKey nodes[nodes[i].arg1].arg1) := evalDag_getElem_eq_name h1l ht1
        exact ⟨Derivation.castConc heq.symm (.pk (Derivation.castConc hname π₁)),
          by rw [Derivation.axioms_castConc, Derivation.axioms_pk, Derivation.axioms_castConc]
             exact hπ₁⟩
      · rcases ht345 with (ht3 | ht4) | ht5
        · rcases evalDag_getElem_eq_pair hwf hi ht3 with ⟨h1, h2, heq⟩
          rcases ih _ (lt_trans h1 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg1)
            with ⟨π₁, hπ₁⟩
          rcases ih _ (lt_trans h2 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg2)
            with ⟨π₂, hπ₂⟩
          rw [heq]
          exact ⟨.pair π₁ π₂, by rw [Derivation.axioms_pair]; exact Finset.union_subset hπ₁ hπ₂⟩
        · rcases evalDag_getElem_eq_senc hwf hi ht4 with ⟨h1, h2, heq⟩
          rcases ih _ (lt_trans h1 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg1)
            with ⟨π₁, hπ₁⟩
          rcases ih _ (lt_trans h2 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg2)
            with ⟨π₂, hπ₂⟩
          rw [heq]
          exact ⟨.senc π₁ π₂, by rw [Derivation.axioms_senc]; exact Finset.union_subset hπ₁ hπ₂⟩
        · rcases evalDag_getElem_eq_aenc hwf hi ht5 with ⟨h1, h2, ht2, hk, _, heq⟩
          rcases ih _ (lt_trans h1 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg1)
            with ⟨π₁, hπ₁⟩
          rcases ih _ (lt_trans h2 hi) (by simpa [Y, List.getD_eq_getElem?_getD] using harg2)
            with ⟨π₂, hπ₂⟩
          rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hi) ht2 with ⟨_, _, hpk⟩
          exact ⟨Derivation.castConc heq.symm (.aenc π₁ (Derivation.castConc hpk π₂)), by
            rw [Derivation.axioms_castConc, Derivation.axioms_aenc, Derivation.axioms_castConc]
            exact Finset.union_subset hπ₁ hπ₂⟩
      · have hjl := List.mem_range.mp hjr
        rcases ih j hjl (by simpa [Y, List.getD_eq_getElem?_getD] using hjY) with ⟨πj, hπj⟩
        simp only [List.getElem?_eq_getElem hjl, Option.getD_some] at hdest
        rcases hdest with ((⟨ht3, harg1 | harg2⟩ | ⟨⟨ht4, harg1⟩, harg2⟩) | ⟨⟨ht5, harg1⟩, hkey⟩)
        · rcases evalDag_getElem_eq_pair hwf hjl ht3 with ⟨h1, h2, heq⟩
          have h1eq :
              (evalDag nodes)[nodes[j].arg1]'(by rw [evalDag_length]; exact lt_trans h1 hjl) =
              (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) := by simp [harg1]
          exact ⟨Derivation.castConc h1eq (.splitL (Derivation.castConc heq πj)),
            by simpa [Derivation.axioms_castConc, Derivation.axioms_splitL] using hπj⟩
        · rcases evalDag_getElem_eq_pair hwf hjl ht3 with ⟨h1, h2, heq⟩
          have h2eq :
              (evalDag nodes)[nodes[j].arg2]'(by rw [evalDag_length]; exact lt_trans h2 hjl) =
              (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) := by simp [harg2]
          exact ⟨Derivation.castConc h2eq (.splitR (Derivation.castConc heq πj)),
            by simpa [Derivation.axioms_castConc, Derivation.axioms_splitR] using hπj⟩
        · rcases evalDag_getElem_eq_senc hwf hjl ht4 with ⟨h1, h2, heq⟩
          rcases ih _ (lt_trans h2 hjl) (by simpa [Y, List.getD_eq_getElem?_getD] using harg2)
            with ⟨π₂, hπ₂⟩
          have h1eq :
              (evalDag nodes)[nodes[j].arg1]'(by rw [evalDag_length]; exact lt_trans h1 hjl) =
              (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) := by simp [harg1]
          exact ⟨Derivation.castConc h1eq (.sdec (Derivation.castConc heq πj) π₂), by
            rw [Derivation.axioms_castConc, Derivation.axioms_sdec, Derivation.axioms_castConc]
            exact Finset.union_subset hπj hπ₂⟩
        · rcases evalDag_getElem_eq_aenc hwf hjl ht5 with ⟨h1, h2, ht2, hk, htk, heq⟩
          have h2l := lt_trans h2 hjl
          have hkl := lt_trans hk h2l
          simp only [List.getElem?_eq_getElem h2l, Option.getD_some] at hkey
          rcases ih _ hkl (by simpa [Y, List.getD_eq_getElem?_getD] using hkey) with ⟨πk, hπk⟩
          have h1eq :
              (evalDag nodes)[nodes[j].arg1]'(by rw [evalDag_length]; exact lt_trans h1 hjl) =
              (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) := by simp [harg1]
          have hname :
              (evalDag nodes)[nodes[nodes[j].arg2].arg1]'(by rw [evalDag_length]; exact hkl) =
              .name (idKey nodes[nodes[nodes[j].arg2].arg1].arg1) :=
            evalDag_getElem_eq_name hkl htk
          exact ⟨Derivation.castConc h1eq
              (.adec (Derivation.castConc heq πj) (Derivation.castConc hname πk)), by
            rw [Derivation.axioms_castConc, Derivation.axioms_adec, Derivation.axioms_castConc,
              Derivation.axioms_castConc]
            exact Finset.union_subset hπj hπk⟩
    · rcases (xorInput_decide_eq_true_iff hwf Y hi).mp hs2 with ⟨ts, hts, hnf⟩
      have hlist : ∀ l : List (Term ℕ ℕ ℕ),
          (∀ w ∈ l, Derivation.Derives 0 idKey X w) →
          ∃ ps : DerivList 0 idKey l, Derivation.axiomsList ps ⊆ X := by
        intro l hl
        induction l with
        | nil => exact ⟨.nil, by rw [Derivation.axiomsList_nil]; exact Finset.empty_subset _⟩
        | cons w ws ihw =>
          rcases hl w List.mem_cons_self with ⟨πw, hπw⟩
          rcases ihw (fun v hv => hl v (List.mem_cons_of_mem w hv)) with ⟨ps, hps⟩
          exact ⟨.cons πw ps, by
            rw [Derivation.axiomsList_cons]; exact Finset.union_subset hπw hps⟩
      rcases hlist ts (fun w hw => by
        rcases hts w hw with ⟨j, hjl, hjY, rfl⟩
        exact ih j hjl hjY) with ⟨ps, hps⟩
      exact ⟨.xor ps hnf.symm, by rw [Derivation.axioms_xor]; exact hps⟩

private theorem oneStep_stabilizes (nodes : List DagNode) (init : List Bool)
    (hinit : init.length = nodes.length) :
    oneStep nodes (derivClosure nodes init) = derivClosure nodes init := by
  let N := nodes.length
  let maskSet : ℕ → Finset ℕ := fun k =>
    (Finset.range N).filter (fun i => ((oneStep nodes)^[k] init).getD i false = true)
  have hlen : ∀ k, ((oneStep nodes)^[k] init).length = N := by
    intro k
    cases k with
    | zero => exact hinit
    | succ k' => rw [Function.iterate_succ_apply', oneStep_length]
  have hmono : ∀ k, maskSet k ⊆ maskSet (k + 1) := by
    intro k i hi
    rcases Finset.mem_filter.mp hi with ⟨hir, him⟩
    refine Finset.mem_filter.mpr ⟨hir, ?_⟩
    rw [Function.iterate_succ_apply']
    exact oneStep_mono nodes _ (Finset.mem_range.mp hir) him
  have heq_of_set_eq : ∀ k, maskSet k = maskSet (k + 1) →
      (oneStep nodes)^[k + 1] init = (oneStep nodes)^[k] init := by
    intro k hsk
    refine List.ext_getElem (by rw [hlen, hlen]) (fun i hi1 hi2 => ?_)
    have hiN : i < N := by rwa [hlen] at hi1
    have hmem : i ∈ maskSet (k + 1) ↔ i ∈ maskSet k := by rw [hsk]
    simp only [maskSet, Finset.mem_filter, Finset.mem_range, hiN, true_and,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.getD_some] at hmem
    exact Bool.eq_iff_iff.mpr hmem
  have hstep_from : ∀ m, (oneStep nodes)^[m + 1] init = (oneStep nodes)^[m] init →
      ∀ d, (oneStep nodes)^[m + d + 1] init = (oneStep nodes)^[m + d] init := by
    intro m hm d
    induction d with
    | zero => simpa using hm
    | succ d ihd =>
      have heq1 : (oneStep nodes)^[m + (d + 1) + 1] init =
          oneStep nodes ((oneStep nodes)^[m + d + 1] init) := by
        rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, Function.iterate_succ_apply']
      have heq2 : (oneStep nodes)^[m + (d + 1)] init =
          oneStep nodes ((oneStep nodes)^[m + d] init) := by
        rw [show m + (d + 1) = (m + d) + 1 by omega, Function.iterate_succ_apply']
      rw [heq1, heq2, ihd]
  have hex : ∃ m ≤ N, maskSet m = maskSet (m + 1) := by
    by_cases hlt : ∃ m < N, maskSet m = maskSet (m + 1)
    · rcases hlt with ⟨m, hm, hmeq⟩; exact ⟨m, le_of_lt hm, hmeq⟩
    · push Not at hlt
      have hcard : ∀ k ≤ N, k ≤ (maskSet k).card := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ k ihk =>
          intro hk
          have hss : maskSet k ⊂ maskSet (k + 1) :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hmono k, hlt k (by omega)⟩
          have h1 := Finset.card_lt_card hss
          have h2 := ihk (by omega)
          omega
      have hEqN : maskSet N = Finset.range N :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by simpa [Finset.card_range] using hcard N le_rfl)
      have hEqN1 : maskSet (N + 1) = Finset.range N :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
          (by rw [← hEqN]; exact Finset.card_le_card (hmono N))
      exact ⟨N, le_rfl, hEqN.trans hEqN1.symm⟩
  rcases hex with ⟨m, hm, hmeq⟩
  have h1 := hstep_from m (heq_of_set_eq m hmeq) (N - m)
  have hNm : m + (N - m) = N := by omega
  rw [hNm, Function.iterate_succ_apply'] at h1
  exact h1

mutual
  private theorem deriv_in_fixpoint {nodes : List DagNode} (hwf : DagWellFormed nodes)
      {premises : List ℕ} (hprem : ∀ i ∈ premises, i < nodes.length)
      {clos : List Bool} (hfix : oneStep nodes clos = clos)
      (hclos_init : ∀ i (_hi : i < nodes.length), i ∈ premises → clos.getD i false = true) :
      {t : Term ℕ ℕ ℕ} → (δ : Derivation 0 idKey t) →
      δ.axioms ⊆ (premises.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset →
      δ.terms ⊆ (evalDag nodes).toFinset →
      ∀ i (hi : i < nodes.length),
        (evalDag nodes)[i]'(by rw [evalDag_length]; exact hi) = t →
        clos.getD i false = true
    | t, .ax _, hax, _, i, hi, heq => by
      have ht : t ∈ (premises.map (fun j => (evalDag nodes).getD j (.name 0))).toFinset :=
        hax (by rw [Derivation.axioms_ax]; exact Finset.mem_singleton_self t)
      rw [List.mem_toFinset, List.mem_map] at ht
      rcases ht with ⟨j, hj, hjeq⟩
      have hjl := hprem j hj
      rw [evalDag_getD_eq_getElem nodes hjl] at hjeq
      have hij : i = j := (evalDag_injective_and_xor hwf).1 i j hi hjl (heq.trans hjeq.symm)
      exact hij ▸ hclos_init j hjl hj
    | .pk k, .pk π₁, hax, hterms, i, hi, heq => by
      have htag : nodes[i].tag = 2 := by
        have hct := evalDag_ctorTag hwf hi; rw [heq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_pk hwf hi htag with ⟨h1, ht1, hpk⟩
      have h1l := lt_trans h1 hi
      have hkeq : nodes[nodes[i].arg1].arg1 = k := by
        have := hpk.symm.trans heq; simpa using this
      have h1_eval : (evalDag nodes)[nodes[i].arg1]'(by rw [evalDag_length]; exact h1l) =
          .name k := by
        rw [evalDag_getElem_eq_name h1l ht1, hkeq]
      have h1clos : clos.getD nodes[i].arg1 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by simpa [Derivation.axioms_pk] using hax)
          (by
            intro w hw
            exact hterms (by rw [Derivation.terms_pk]; exact Finset.mem_insert_of_mem hw))
          nodes[i].arg1 h1l h1_eval
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inl (Or.inr
        ⟨htag, by simpa [List.getD_eq_getElem?_getD] using h1clos⟩)))
    | .pair u v, .pair π₁ π₂, hax, hterms, i, hi, heq => by
      have htag : nodes[i].tag = 3 := by
        have hct := evalDag_ctorTag hwf hi; rw [heq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_pair hwf hi htag with ⟨h1, h2, hpeq⟩
      have huv := hpeq.symm.trans heq
      simp only [Term.pair.injEq] at huv
      have h1clos : clos.getD nodes[i].arg1 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by rw [Derivation.axioms_pair] at hax; exact Finset.union_subset_left hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
          nodes[i].arg1 (lt_trans h1 hi) huv.1
      have h2clos : clos.getD nodes[i].arg2 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₂
          (by rw [Derivation.axioms_pair] at hax; exact Finset.union_subset_right hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_pair]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
          nodes[i].arg2 (lt_trans h2 hi) huv.2
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr ⟨⟨Or.inl (Or.inl htag),
        by simpa [List.getD_eq_getElem?_getD] using h1clos⟩,
        by simpa [List.getD_eq_getElem?_getD] using h2clos⟩))
    | .senc u v, .senc π₁ π₂, hax, hterms, i, hi, heq => by
      have htag : nodes[i].tag = 4 := by
        have hct := evalDag_ctorTag hwf hi; rw [heq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_senc hwf hi htag with ⟨h1, h2, hpeq⟩
      have huv := hpeq.symm.trans heq
      simp only [Term.senc.injEq] at huv
      have h1clos : clos.getD nodes[i].arg1 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by rw [Derivation.axioms_senc] at hax; exact Finset.union_subset_left hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
          nodes[i].arg1 (lt_trans h1 hi) huv.1
      have h2clos : clos.getD nodes[i].arg2 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₂
          (by rw [Derivation.axioms_senc] at hax; exact Finset.union_subset_right hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_senc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
          nodes[i].arg2 (lt_trans h2 hi) huv.2
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr ⟨⟨Or.inl (Or.inr htag),
        by simpa [List.getD_eq_getElem?_getD] using h1clos⟩,
        by simpa [List.getD_eq_getElem?_getD] using h2clos⟩))
    | .aenc u k, .aenc π₁ π₂, hax, hterms, i, hi, heq => by
      have htag : nodes[i].tag = 5 := by
        have hct := evalDag_ctorTag hwf hi; rw [heq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_aenc hwf hi htag with ⟨h1, h2, ht2, hk, _, hpeq⟩
      have huk := hpeq.symm.trans heq
      simp only [Term.aenc.injEq] at huk
      have h1clos : clos.getD nodes[i].arg1 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by rw [Derivation.axioms_aenc] at hax; exact Finset.union_subset_left hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_aenc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
          nodes[i].arg1 (lt_trans h1 hi) huk.1
      have h2_eval : (evalDag nodes)[nodes[i].arg2]'(by rw [evalDag_length]; exact lt_trans h2 hi) =
          .pk k := by
        rcases evalDag_getElem_eq_pk hwf (lt_trans h2 hi) ht2 with ⟨_, _, hpk⟩
        rw [hpk, huk.2]
      have h2clos : clos.getD nodes[i].arg2 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₂
          (by rw [Derivation.axioms_aenc] at hax; exact Finset.union_subset_right hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_aenc]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
          nodes[i].arg2 (lt_trans h2 hi) h2_eval
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, List.getElem?_eq_getElem hi,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inl (Or.inl (Or.inr ⟨⟨Or.inr htag,
        by simpa [List.getD_eq_getElem?_getD] using h1clos⟩,
        by simpa [List.getD_eq_getElem?_getD] using h2clos⟩))
    | u, .splitL (t₂ := v) π₁, hax, hterms, i, hi, heq => by
      have hp_mem : Term.pair u v ∈ (evalDag nodes).toFinset :=
        hterms (by
          rw [Derivation.terms_splitL]
          exact Finset.mem_insert_of_mem (Derivation.conc_mem_terms π₁))
      rw [List.mem_toFinset, List.mem_iff_getElem] at hp_mem
      rcases hp_mem with ⟨j, hj, hjeq⟩
      have hjl : j < nodes.length := by simpa [evalDag_length] using hj
      have hjclos : clos.getD j false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by simpa [Derivation.axioms_splitL] using hax)
          (by
            intro w hw
            exact hterms (by rw [Derivation.terms_splitL]; exact Finset.mem_insert_of_mem hw))
          j hjl hjeq
      have htag : nodes[j].tag = 3 := by
        have hct := evalDag_ctorTag hwf hjl; rw [hjeq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_pair hwf hjl htag with ⟨h1, _, hpeq⟩
      have h1eq : (evalDag nodes)[nodes[j].arg1]'(by rw [evalDag_length]; exact lt_trans h1 hjl) =
          u := by
        have := hpeq.symm.trans hjeq; simp only [Term.pair.injEq] at this; exact this.1
      have ha1 : nodes[j].arg1 = i :=
        (evalDag_injective_and_xor hwf).1 _ i (lt_trans h1 hjl) hi (h1eq.trans heq.symm)
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true]
      refine Or.inl (Or.inr ⟨j, List.mem_range.mpr hjl, ?_⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.getElem?_eq_getElem hjl, Option.getD_some,
        decide_eq_true_eq]
      exact ⟨by simpa [List.getD_eq_getElem?_getD] using hjclos,
        Or.inl (Or.inl ⟨htag, Or.inl ha1⟩)⟩
    | v, .splitR (t₁ := u) π₁, hax, hterms, i, hi, heq => by
      have hp_mem : Term.pair u v ∈ (evalDag nodes).toFinset :=
        hterms (by
          rw [Derivation.terms_splitR]
          exact Finset.mem_insert_of_mem (Derivation.conc_mem_terms π₁))
      rw [List.mem_toFinset, List.mem_iff_getElem] at hp_mem
      rcases hp_mem with ⟨j, hj, hjeq⟩
      have hjl : j < nodes.length := by simpa [evalDag_length] using hj
      have hjclos : clos.getD j false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by simpa [Derivation.axioms_splitR] using hax)
          (by
            intro w hw
            exact hterms (by rw [Derivation.terms_splitR]; exact Finset.mem_insert_of_mem hw))
          j hjl hjeq
      have htag : nodes[j].tag = 3 := by
        have hct := evalDag_ctorTag hwf hjl; rw [hjeq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_pair hwf hjl htag with ⟨_, h2, hpeq⟩
      have h2eq : (evalDag nodes)[nodes[j].arg2]'(by rw [evalDag_length]; exact lt_trans h2 hjl) =
          v := by
        have := hpeq.symm.trans hjeq; simp only [Term.pair.injEq] at this; exact this.2
      have ha2 : nodes[j].arg2 = i :=
        (evalDag_injective_and_xor hwf).1 _ i (lt_trans h2 hjl) hi (h2eq.trans heq.symm)
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true]
      refine Or.inl (Or.inr ⟨j, List.mem_range.mpr hjl, ?_⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.getElem?_eq_getElem hjl, Option.getD_some,
        decide_eq_true_eq]
      exact ⟨by simpa [List.getD_eq_getElem?_getD] using hjclos,
        Or.inl (Or.inl ⟨htag, Or.inr ha2⟩)⟩
    | u, .sdec (v := v) π₁ π₂, hax, hterms, i, hi, heq => by
      have hp_mem : Term.senc u v ∈ (evalDag nodes).toFinset :=
        hterms (by
          rw [Derivation.terms_sdec]
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Derivation.conc_mem_terms π₁)))
      rw [List.mem_toFinset, List.mem_iff_getElem] at hp_mem
      rcases hp_mem with ⟨j, hj, hjeq⟩
      have hjl : j < nodes.length := by simpa [evalDag_length] using hj
      have hjclos : clos.getD j false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by rw [Derivation.axioms_sdec] at hax; exact Finset.union_subset_left hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_sdec]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
          j hjl hjeq
      have htag : nodes[j].tag = 4 := by
        have hct := evalDag_ctorTag hwf hjl; rw [hjeq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_senc hwf hjl htag with ⟨h1, h2, hpeq⟩
      have huv := hpeq.symm.trans hjeq
      simp only [Term.senc.injEq] at huv
      have ha1 : nodes[j].arg1 = i :=
        (evalDag_injective_and_xor hwf).1 _ i (lt_trans h1 hjl) hi (huv.1.trans heq.symm)
      have h2clos : clos.getD nodes[j].arg2 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₂
          (by rw [Derivation.axioms_sdec] at hax; exact Finset.union_subset_right hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_sdec]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
          nodes[j].arg2 (lt_trans h2 hjl) huv.2
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true]
      refine Or.inl (Or.inr ⟨j, List.mem_range.mpr hjl, ?_⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.getElem?_eq_getElem hjl, Option.getD_some,
        decide_eq_true_eq]
      exact ⟨by simpa [List.getD_eq_getElem?_getD] using hjclos,
        Or.inl (Or.inr ⟨⟨htag, ha1⟩, by simpa [List.getD_eq_getElem?_getD] using h2clos⟩)⟩
    | u, .adec (k := k) π₁ π₂, hax, hterms, i, hi, heq => by
      have hp_mem : Term.aenc u k ∈ (evalDag nodes).toFinset :=
        hterms (by
          rw [Derivation.terms_adec]
          exact Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (Derivation.conc_mem_terms π₁)))
      rw [List.mem_toFinset, List.mem_iff_getElem] at hp_mem
      rcases hp_mem with ⟨j, hj, hjeq⟩
      have hjl : j < nodes.length := by simpa [evalDag_length] using hj
      have hjclos : clos.getD j false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₁
          (by rw [Derivation.axioms_adec] at hax; exact Finset.union_subset_left hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_adec]
              exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hw)))
          j hjl hjeq
      have htag : nodes[j].tag = 5 := by
        have hct := evalDag_ctorTag hwf hjl; rw [hjeq] at hct; exact hct.symm
      rcases evalDag_getElem_eq_aenc hwf hjl htag with ⟨h1, h2, _, hk, htk, hpeq⟩
      have huk := hpeq.symm.trans hjeq
      simp only [Term.aenc.injEq] at huk
      have ha1 : nodes[j].arg1 = i :=
        (evalDag_injective_and_xor hwf).1 _ i (lt_trans h1 hjl) hi (huk.1.trans heq.symm)
      have h2l := lt_trans h2 hjl
      have hkl := lt_trans hk h2l
      have hk_eval :
          (evalDag nodes)[nodes[nodes[j].arg2].arg1]'(by rw [evalDag_length]; exact hkl) =
          .name k := by
        rw [evalDag_getElem_eq_name hkl htk, huk.2]
      have hkclos : clos.getD nodes[nodes[j].arg2].arg1 false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π₂
          (by rw [Derivation.axioms_adec] at hax; exact Finset.union_subset_right hax)
          (by
            intro w hw
            exact hterms (by
              rw [Derivation.terms_adec]
              exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hw)))
          nodes[nodes[j].arg2].arg1 hkl hk_eval
      rw [← hfix]
      simp only [oneStep, stage1Bit, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true,
        List.any_eq_true]
      refine Or.inl (Or.inr ⟨j, List.mem_range.mpr hjl, ?_⟩)
      simp only [Bool.and_eq_true, Bool.or_eq_true, List.getElem?_eq_getElem hjl,
        List.getElem?_eq_getElem h2l, Option.getD_some, decide_eq_true_eq]
      exact ⟨by simpa [List.getD_eq_getElem?_getD] using hjclos,
        Or.inr ⟨⟨htag, ha1⟩, by simpa [List.getD_eq_getElem?_getD] using hkclos⟩⟩
    | t, .xor (ts := ts) ps hnf, hax, hterms, i, hi, heq => by
      have hlist := derivList_in_fixpoint hwf hprem hfix hclos_init ps
        (by simpa [Derivation.axioms_xor] using hax)
        (by
          intro w hw
          exact hterms (by rw [Derivation.terms_xor]; exact Finset.mem_insert_of_mem hw))
      have hxor_ok : XORSAT.Dense.decide (xorInput nodes clos i) = true :=
        (xorInput_decide_eq_true_iff hwf clos hi).mpr ⟨ts, hlist, hnf.symm.trans heq.symm⟩
      rw [← hfix]
      simp only [oneStep, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.getD_some, Bool.or_eq_true]
      exact Or.inr hxor_ok

  private theorem derivList_in_fixpoint {nodes : List DagNode} (hwf : DagWellFormed nodes)
      {premises : List ℕ} (hprem : ∀ i ∈ premises, i < nodes.length)
      {clos : List Bool} (hfix : oneStep nodes clos = clos)
      (hclos_init : ∀ i (_hi : i < nodes.length), i ∈ premises → clos.getD i false = true) :
      {ts : List (Term ℕ ℕ ℕ)} → (ps : DerivList 0 idKey ts) →
      Derivation.axiomsList ps ⊆
        (premises.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset →
      Derivation.termsList ps ⊆ (evalDag nodes).toFinset →
      ∀ u ∈ ts, ∃ j, ∃ hj : j < nodes.length,
        clos.getD j false = true ∧
        (evalDag nodes)[j]'(by rw [evalDag_length]; exact hj) = u
    | [], .nil, _, _, _, hu => False.elim (List.not_mem_nil hu)
    | a :: as, .cons π ps, hax, hterms, u, hu => by
      have htail := derivList_in_fixpoint hwf hprem hfix hclos_init ps
        (by rw [Derivation.axiomsList_cons] at hax; exact Finset.union_subset_right hax)
        (by rw [Derivation.termsList_cons] at hterms; exact Finset.union_subset_right hterms)
      have ha_mem : a ∈ (evalDag nodes).toFinset :=
        hterms (by
          rw [Derivation.termsList_cons]
          exact Finset.mem_union_left _ (Derivation.conc_mem_terms π))
      rw [List.mem_toFinset, List.mem_iff_getElem] at ha_mem
      rcases ha_mem with ⟨j, hj, hjeq⟩
      have hjl : j < nodes.length := by simpa [evalDag_length] using hj
      have hjclos : clos.getD j false = true :=
        deriv_in_fixpoint hwf hprem hfix hclos_init π
          (by rw [Derivation.axiomsList_cons] at hax; exact Finset.union_subset_left hax)
          (by rw [Derivation.termsList_cons] at hterms; exact Finset.union_subset_left hterms)
          j hjl hjeq
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact ⟨j, hjl, hjclos, hjeq⟩
      · exact htail u hu'
end

/-- **Soundness and completeness of `derivCheck`** (`main.tex:454–461`):
`derivCheck inst = true ↔ inst ∈ dagDerivLanguage`. -/
theorem derivCheck_eq_true_iff (inst : DagDerivInstance) :
    derivCheck inst = true ↔ inst ∈ dagDerivLanguage := by
  simp only [derivCheck, derivCheckCore, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    dagDerivLanguage, Set.mem_ofPred_eq, DagDerivInstance.WellFormed, dagWellFormed_iff_bool]
  constructor
  · rintro ⟨⟨⟨hwf, hprem⟩, htarg⟩, hclos⟩
    refine ⟨⟨hwf, hprem, htarg⟩, ?_⟩
    have hinit : ∀ i (hi : i < inst.nodes.length),
        (initMaskOfIndices inst.nodes.length inst.premises).getD i false = true →
        (evalDag inst.nodes)[i]'(by rw [evalDag_length]; exact hi) ∈ inst.premiseSet := by
      intro i hi hmi
      rw [initMaskOfIndices_getD _ _ hi, List.contains_iff_mem] at hmi
      exact DagDerivInstance.mem_premiseSet.mpr ⟨i, hmi, evalDag_getD_eq_getElem inst.nodes hi⟩
    have hder := derivClosure_sound hwf inst.premiseSet
      (initMaskOfIndices inst.nodes.length inst.premises) hinit inst.nodes.length inst.target htarg
      hclos
    rw [DagDerivInstance.targetTerm_eq, evalDag_getD_eq_getElem inst.nodes htarg]
    exact hder
  · rintro ⟨⟨hwf, hprem, htarg⟩, hder⟩
    refine ⟨⟨⟨hwf, hprem⟩, htarg⟩, ?_⟩
    let init := initMaskOfIndices inst.nodes.length inst.premises
    let clos := derivClosure inst.nodes init
    have hfix : oneStep inst.nodes clos = clos :=
      oneStep_stabilizes inst.nodes init (initMaskOfIndices_length _ _)
    have hclos_init : ∀ i (hi : i < inst.nodes.length),
        i ∈ inst.premises → clos.getD i false = true := by
      have hiter : ∀ k i (hi : i < inst.nodes.length),
          init.getD i false = true → ((oneStep inst.nodes)^[k] init).getD i false = true := by
        intro k
        induction k with
        | zero => intro i _ h; exact h
        | succ k ihk =>
          intro i hi h0
          rw [Function.iterate_succ_apply']
          exact oneStep_mono inst.nodes _ hi (ihk i hi h0)
      intro i hi hip
      exact hiter inst.nodes.length i hi
        (by rw [initMaskOfIndices_getD _ _ hi, List.contains_iff_mem]; exact hip)
    rcases Derivation.exists_normal_derivation hder with ⟨π, hπ_norm, hπ_ax⟩
    have hπ_terms : π.terms ⊆ (evalDag inst.nodes).toFinset := by
      have hsub := (Derivation.subterm_property π hπ_norm hπ_ax).1
      have hsub_ax : Term.subtermsSet idKey (insert inst.targetTerm inst.premiseSet) ⊆
          (evalDag inst.nodes).toFinset := by
        intro w hw
        rcases Term.mem_subtermsSet.mp hw with ⟨u, hu, hwu⟩
        rcases Finset.mem_insert.mp hu with rfl | huax
        · rw [DagDerivInstance.targetTerm_eq, evalDag_getD_eq_getElem inst.nodes htarg] at hwu
          exact subterms_evalDag_subset hwf htarg hwu
        · rcases DagDerivInstance.mem_premiseSet.mp huax with ⟨j, hj, rfl⟩
          have hjl := hprem j hj
          rw [evalDag_getD_eq_getElem inst.nodes hjl] at hwu
          exact subterms_evalDag_subset hwf hjl hwu
      exact hsub.trans hsub_ax
    exact deriv_in_fixpoint hwf hprem hfix hclos_init π
      (by simpa [DagDerivInstance.premiseSet] using hπ_ax) hπ_terms inst.target htarg
      (evalDag_getD_eq_getElem inst.nodes htarg).symm

/-! ### Native multi-tape polynomial-time certificates and Theorem 6 -/

open ComputableInPolyTime

/-- Stage 1 of `oneStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_stage1Bit :
    ComputableInPolyTime (fun p : (List DagNode × List Bool) × ℕ => stage1Bit p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool := by
  have hnd : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ => p.1.1.getD p.2 defaultDagNode)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encDagNode := by fun_prop
  have htag := encDagNode_tag_polyTime hnd
  have ha1 := encDagNode_arg1_polyTime hnd
  have ha2 := encDagNode_arg2_polyTime hnd
  have hy_u : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ => p.1.2.getD p.2 false)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool := by fun_prop
  have hy_arg1 : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ =>
        p.1.2.getD (p.1.1.getD p.2 defaultDagNode).arg1 false)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool :=
    listGetD_binary false (by fun_prop) ha1
  have hy_arg2 : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ =>
        p.1.2.getD (p.1.1.getD p.2 defaultDagNode).arg2 false)
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool :=
    listGetD_binary false (by fun_prop) ha2
  have hany : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ =>
        (List.range p.1.1.length).any (fun j =>
          p.1.2.getD j false &&
          let ndj := p.1.1.getD j defaultDagNode
          (decide (ndj.tag = 3) && (decide (ndj.arg1 = p.2) || decide (ndj.arg2 = p.2))) ||
          (decide (ndj.tag = 4) && decide (ndj.arg1 = p.2) && p.1.2.getD ndj.arg2 false) ||
          (decide (ndj.tag = 5) && decide (ndj.arg1 = p.2) &&
            p.1.2.getD (p.1.1.getD ndj.arg2 defaultDagNode).arg1 false)))
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool := by
    refine anyWithInput (by fun_prop) ?_
    have hndj : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.1.1.getD q.2 defaultDagNode)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        encDagNode := by fun_prop
    have htagj := encDagNode_tag_polyTime hndj
    have ha1j := encDagNode_arg1_polyTime hndj
    have ha2j := encDagNode_arg2_polyTime hndj
    have hyj : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.1.2.getD q.2 false)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        encBool := by fun_prop
    have hu_bin : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.2)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        encNat :=
      unary_to_binary.comp (by fun_prop)
    have ha1_eq := decide_eq' ha1j hu_bin
    have ha2_eq := decide_eq' ha2j hu_bin
    have hy_a2 := listGetD_binary (encA := encBool) false
      (by fun_prop : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBits) ha2j
    have hpk_node := listGetD_binary (encA := encDagNode) defaultDagNode
      (by fun_prop : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.1.1)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
        (encList encDagNode)) ha2j
    have hy_key := listGetD_binary (encA := encBool) false
      (by fun_prop : ComputableInPolyTime
        (fun q : ((List DagNode × List Bool) × ℕ) × ℕ => q.1.1.2)
        (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBits)
      (encDagNode_arg1_polyTime hpk_node)
    have ht3 := decide_eq' htagj (const 3)
    have ht4 := decide_eq' htagj (const 4)
    have ht5 := decide_eq' htagj (const 5)
    exact hyj.bool_and'
      (((ht3.bool_and' (ha1_eq.bool_or' ha2_eq)).bool_or'
        ((ht4.bool_and' ha1_eq).bool_and' hy_a2)).bool_or'
        ((ht5.bool_and' ha1_eq).bool_and' hy_key))
  have ht1 := decide_eq' htag (const 1)
  have ht2 := decide_eq' htag (const 2)
  have ht3 := decide_eq' htag (const 3)
  have ht4 := decide_eq' htag (const 4)
  have ht5 := decide_eq' htag (const 5)
  have ha10 := decide_eq' ha1 (const 0)
  unfold stage1Bit
  exact ((((hy_u.bool_or' (ht1.bool_and' ha10)).bool_or' (ht2.bool_and' hy_arg1)).bool_or'
    ((((ht3.bool_or' ht4).bool_or' ht5).bool_and' hy_arg1).bool_and' hy_arg2)).bool_or' hany)

/-- Constructing one `GF(2)` row `xorRow` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_xorRow :
    ComputableInPolyTime
      (fun p : ((List DagNode × List Bool) × ℕ) × ℕ => xorRow p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
      XORSAT.Dense.encRow := by
  have hcoeffs : ComputableInPolyTime
      (fun p : ((List DagNode × List Bool) × ℕ) × ℕ =>
        (List.range p.1.1.1.length).map (fun j =>
          p.1.1.2.getD j false && hasStdFactor p.1.1.1 j p.2))
      (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBits := by
    refine mapToBitsWithInput (by fun_prop) ?_
    have hsf : ComputableInPolyTime
        (fun q : (((List DagNode × List Bool) × ℕ) × ℕ) × ℕ =>
          hasStdFactor q.1.1.1.1 q.2 q.1.2)
        (encPair (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary)
          encUnary) encBool :=
      computableInPolyTime_hasStdFactor.comp
        (((by fun_prop : ComputableInPolyTime
          (fun q : (((List DagNode × List Bool) × ℕ) × ℕ) × ℕ => q.1.1.1.1) _ _).prod
          (snd _ _)).prod (by fun_prop))
    exact bool_and' (by fun_prop) hsf
  have hrhs : ComputableInPolyTime
      (fun p : ((List DagNode × List Bool) × ℕ) × ℕ => hasStdFactor p.1.1.1 p.1.2 p.2)
      (encPair (encPair (encPair (encList encDagNode) encBits) encUnary) encUnary) encBool :=
    computableInPolyTime_hasStdFactor.comp
      (((by fun_prop : ComputableInPolyTime
        (fun p : ((List DagNode × List Bool) × ℕ) × ℕ => p.1.1.1) _ _).prod
        (by fun_prop)).prod (snd _ _))
  exact XORSAT.Dense.encRow_mk_polyTime hcoeffs hrhs

/-- Constructing the dense `GF(2)` system `xorInput` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_xorInput :
    ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ => xorInput p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encDagNode) encBits) encUnary)
      XORSAT.Dense.encInput := by
  have hrows : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ =>
        (List.range p.1.1.length).map (fun r => xorRow p.1.1 p.1.2 p.2 r))
      (encPair (encPair (encList encDagNode) encBits) encUnary) XORSAT.Dense.encSystem :=
    mapWithInput (by fun_prop) computableInPolyTime_xorRow
  exact XORSAT.Dense.encInput_mk_polyTime (by fun_prop) hrows

/-- One saturation round `oneStep` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_oneStep :
    ComputableInPolyTime (fun p : List DagNode × List Bool => oneStep p.1 p.2)
      (encPair (encList encDagNode) encBits) encBits := by
  unfold oneStep
  refine mapToBitsWithInput (by fun_prop) ?_
  have hs2 : ComputableInPolyTime
      (fun p : (List DagNode × List Bool) × ℕ =>
        XORSAT.Dense.decide (xorInput p.1.1 p.1.2 p.2))
      (encPair (encPair (encList encDagNode) encBits) encUnary) encBool :=
    XORSAT.Dense.computableInPolyTime_decide.comp computableInPolyTime_xorInput
  exact bool_or' computableInPolyTime_stage1Bit hs2

/-- Fixed-point saturation `derivClosure` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_derivClosure :
    ComputableInPolyTime (fun p : List DagNode × List Bool => derivClosure p.1 p.2)
      (encPair (encList encDagNode) encBits) encBits := by
  unfold derivClosure
  refine iterateWith (fst _ _) (by fun_prop) (snd _ _) computableInPolyTime_oneStep
    (bound := fun p : List DagNode × List Bool => max p.1.length p.2.length) ?_ ?_
  · have h1 : PolyBounded
        (fun p : List DagNode × List Bool => (encPair (encList encDagNode) encBits p).length)
        (fun p => p.1.length) := by
      simpa using (by fun_prop : ComputableInPolyTime
        (fun p : List DagNode × List Bool => p.1.length)
        (encPair (encList encDagNode) encBits) encUnary).polyBounded
    have h2 : PolyBounded
        (fun p : List DagNode × List Bool => (encPair (encList encDagNode) encBits p).length)
        (fun p => p.2.length) := by
      simpa using (by fun_prop : ComputableInPolyTime
        (fun p : List DagNode × List Bool => p.2.length)
        (encPair (encList encDagNode) encBits) encUnary).polyBounded
    exact (h1.add h2).mono (fun _ => by omega)
  · intro p i _
    cases i with
    | zero => simp [encBits]
    | succ i =>
      rw [Function.iterate_succ_apply']
      simp [encBits, oneStep_length]

/-- Computing `initMaskOfIndices` for unary length `n` and binary index list `idxs` is
computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_initMaskOfIndices :
    ComputableInPolyTime (fun p : ℕ × List ℕ => initMaskOfIndices p.1 p.2)
      (encPair encUnary (encList encNat)) encBits := by
  unfold initMaskOfIndices
  refine mapToBitsWithInput (by fun_prop) ?_
  exact contains (by fun_prop) (unary_to_binary.comp (snd _ _))

/-- Soundness and completeness of `derivCheckCore` on `((nodes, premises), target)`. -/
theorem derivCheckCore_eq_true_iff (nodes : List DagNode) (premises : List ℕ) (target : ℕ) :
    derivCheckCore ((nodes, premises), target) = true ↔
      DagWellFormed nodes ∧
      (∀ i ∈ premises, i < nodes.length) ∧
      target < nodes.length ∧
      Derivation.Derives 0 idKey
        (premises.map (fun i => (evalDag nodes).getD i (.name 0))).toFinset
        ((evalDag nodes).getD target (.name 0)) := by
  simpa [derivCheck, dagDerivLanguage, DagDerivInstance.WellFormed, DagDerivInstance.premiseSet,
    DagDerivInstance.targetTerm, and_assoc] using derivCheck_eq_true_iff ⟨nodes, premises, target⟩

/-- The tuple-level derivability core `derivCheckCore` is computable in polynomial time. -/
theorem computableInPolyTime_derivCheckCore :
    ComputableInPolyTime derivCheckCore
      (encPair (encPair (encList encDagNode) (encList encNat)) encNat) encBool := by
  let encIn := encPair (encPair (encList encDagNode) (encList encNat)) encNat
  have hnodes : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × ℕ => p.1.1) encIn (encList encDagNode) :=
    (fst _ _).comp (fst _ _)
  have hprems : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × ℕ => p.1.2) encIn (encList encNat) :=
    (snd _ _).comp (fst _ _)
  have htarg_id : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × ℕ => p.2) encIn encNat :=
    snd _ _
  have hlen : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × ℕ => p.1.1.length) encIn encUnary :=
    (length_list encDagNode).comp hnodes
  have hwf := computableInPolyTime_dagWellFormedBool.comp hnodes
  have hprem : ComputableInPolyTime
      (fun p : (List DagNode × List ℕ) × ℕ =>
        p.1.2.all (fun i => decide (i < p.1.1.length))) encIn encBool := by
    refine allWithInput hprems ?_
    exact binary_lt' (snd _ _) (unary_to_binary.comp (hlen.comp (fst _ _)))
  have htarg := binary_lt' htarg_id (unary_to_binary.comp hlen)
  have hinit := computableInPolyTime_initMaskOfIndices.comp (hlen.prod hprems)
  have hclos := computableInPolyTime_derivClosure.comp (hnodes.prod hinit)
  have hbit := listGetD_binary (encA := encBool) false hclos htarg_id
  have hall := ((hwf.bool_and' hprem).bool_and' htarg).bool_and' hbit
  convert hall using 1
  funext a
  simp only [derivCheckCore, Function.comp_apply]

/-- The Dolev–Yao with XOR derivability decider `derivCheck` is computable in polynomial time on
native multi-tape Turing machines. -/
theorem computableInPolyTime_derivCheck :
    ComputableInPolyTime derivCheck encDagDerivInstance encBool := by
  have hnodes : ComputableInPolyTime (fun inst : DagDerivInstance => inst.nodes)
      encDagDerivInstance (encList encDagNode) :=
    encDagDerivInstance_nodes_polyTime (id' (encIn := encDagDerivInstance))
  have hprems : ComputableInPolyTime (fun inst : DagDerivInstance => inst.premises)
      encDagDerivInstance (encList encNat) :=
    encDagDerivInstance_premises_polyTime (id' (encIn := encDagDerivInstance))
  have htarg_id : ComputableInPolyTime (fun inst : DagDerivInstance => inst.target)
      encDagDerivInstance encNat :=
    encDagDerivInstance_target_polyTime (id' (encIn := encDagDerivInstance))
  have hcomp := computableInPolyTime_derivCheckCore.comp ((hnodes.prod hprems).prod htarg_id)
  convert hcomp using 1
  funext a
  simp only [derivCheck, Function.comp_apply]

/-- **Theorem 6 (`main.tex:450–452`)**: Dolev–Yao with XOR derivability on DAG-represented
normalized sets `X ∪ {t}` belongs to the native multi-tape Turing machine complexity class `P`. -/
theorem thm_derivability_mem_P :
    dagDerivLanguage ∈ Cslib.Complexity.P encDagDerivInstance :=
  ⟨derivCheck, computableInPolyTime_derivCheck, fun inst => (derivCheck_eq_true_iff inst).symm⟩

/-! ### Representation completeness and non-vacuity witness -/

/-- Every normalized finite premise set `X` and normalized target `t` has a canonical well-formed
DAG representation `inst` with `inst.nodes.length = ‖X ∪ {t}‖ = |st(X ∪ {t})|`. -/
theorem exists_dagDerivInstance_of_normalized
    (X : Finset (Term ℕ ℕ ℕ)) (t : Term ℕ ℕ ℕ)
    (hX : ∀ u ∈ X, Term.IsNormalized 0 u) (ht : Term.IsNormalized 0 t) :
    ∃ inst : DagDerivInstance,
      inst.WellFormed ∧
      inst.premiseSet = X ∧
      inst.targetTerm = t ∧
      inst.nodes.length = (Term.subtermsSet idKey (insert t X)).card ∧
      (inst ∈ dagDerivLanguage ↔ Derivation.Derives 0 idKey X t) := by
  let S := insert t X
  have hS : ∀ u ∈ S, Term.IsNormalized 0 u := fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | huX
    · exact ht
    · exact hX u huX
  rcases dagOfTermSet_spec hS with ⟨hwf, hlen, _, hmem⟩
  let nodes := dagOfTermSet S
  let premises := X.toList.map (fun u => (evalDag nodes).idxOf u)
  let target := (evalDag nodes).idxOf t
  have hidx_spec : ∀ u ∈ S,
      (evalDag nodes).idxOf u < nodes.length ∧
      (evalDag nodes).getD ((evalDag nodes).idxOf u) (.name 0) = u := by
    intro u hu
    rcases hmem u (Term.mem_subtermsSet.mpr ⟨u, hu, Term.self_mem_subterms _ _⟩) with ⟨i, hi, rfl⟩
    have hidx : (evalDag nodes).idxOf ((evalDag nodes)[i]'(by rw [evalDag_length]; exact hi)) = i :=
      List.Nodup.idxOf_getElem (evalDag_nodup hwf) i (by rw [evalDag_length]; exact hi)
    rw [hidx, evalDag_getD_eq_getElem nodes hi]
    exact ⟨hi, rfl⟩
  let inst : DagDerivInstance := ⟨nodes, premises, target⟩
  have hwf_inst : inst.WellFormed := by
    refine ⟨hwf, ?_, (hidx_spec t (Finset.mem_insert_self t X)).1⟩
    intro i hi
    rcases List.mem_map.mp hi with ⟨u, hu, rfl⟩
    exact (hidx_spec u (Finset.mem_insert_of_mem (Finset.mem_toList.mp hu))).1
  have hprem_eq : inst.premiseSet = X := by
    ext u
    rw [DagDerivInstance.mem_premiseSet]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases List.mem_map.mp hi with ⟨v, hv, rfl⟩
      have hvX := Finset.mem_toList.mp hv
      rw [(hidx_spec v (Finset.mem_insert_of_mem hvX)).2]
      exact hvX
    · intro huX
      exact ⟨(evalDag nodes).idxOf u, List.mem_map_of_mem (Finset.mem_toList.mpr huX),
        (hidx_spec u (Finset.mem_insert_of_mem huX)).2⟩
  have htarg_eq : inst.targetTerm = t :=
    (hidx_spec t (Finset.mem_insert_self t X)).2
  refine ⟨inst, hwf_inst, hprem_eq, htarg_eq, hlen, ?_⟩
  simp [dagDerivLanguage, hwf_inst, hprem_eq, htarg_eq]

/-- Concrete non-vacuity witness for `dagDerivLanguage`: `{a ⊕ b, b} ⊢_dy a` belongs to
`dagDerivLanguage`, whereas `{b} ⊬_dy a` does not. -/
theorem non_vacuity_dagDerivLanguage :
    ∃ pos neg : DagDerivInstance,
      pos.WellFormed ∧ pos ∈ dagDerivLanguage ∧
      neg.WellFormed ∧ neg ∉ dagDerivLanguage := by
  let a : Term ℕ ℕ ℕ := .name 2
  let b : Term ℕ ℕ ℕ := .name 3
  let ab : Term ℕ ℕ ℕ := Term.nf 0 (.xor [a, b])
  have hpos_norm : ∀ u ∈ ({b, ab} : Finset (Term ℕ ℕ ℕ)), Term.IsNormalized 0 u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact Term.isNormalized_name 0 3
    · rw [Finset.mem_singleton] at hu'; subst hu'; exact Term.isNormalized_nf 0 _
  have hneg_norm : ∀ u ∈ ({b} : Finset (Term ℕ ℕ ℕ)), Term.IsNormalized 0 u := by
    intro u hu; rw [Finset.mem_singleton] at hu; subst hu; exact Term.isNormalized_name 0 3
  rcases exists_dagDerivInstance_of_normalized {b, ab} a hpos_norm (Term.isNormalized_name 0 2)
    with ⟨pos, hpos_wf, _, _, _, hpos_iff⟩
  rcases exists_dagDerivInstance_of_normalized {b} a hneg_norm (Term.isNormalized_name 0 2)
    with ⟨neg, hneg_wf, _, _, _, hneg_iff⟩
  have hpos_der : Derivation.Derives 0 idKey {b, ab} a := by
    have hnf : a = Term.nf 0 (.xor [b, ab]) := by
      dsimp only [a, b, ab]
      rw [← (Term.isNormalized_name 0 2).nf_eq, Term.nf_eq_iff_stdFactors_eq,
        Term.stdFactors_nf_xor, Term.nfXorSet_cons, Term.nfXorSet_cons, Term.nfXorSet_nil,
        (Term.isNormalized_name 0 2).nf_eq, (Term.isNormalized_name 0 3).nf_eq,
        (Term.isNormalized_nf 0 _).nf_eq, Term.stdFactors_nf_xor, Term.nfXorSet_cons,
        Term.nfXorSet_cons, Term.nfXorSet_nil, (Term.isNormalized_name 0 2).nf_eq,
        (Term.isNormalized_name 0 3).nf_eq,
        Term.stdFactors_of_standard_ne_zero (t := .name 2) trivial (by simp),
        Term.stdFactors_of_standard_ne_zero (t := .name 3) trivial (by simp)]
      ext w
      by_cases h2 : w = .name 2 <;> by_cases h3 : w = .name 3 <;>
        simp [Finset.mem_symmDiff, h2, h3]
    refine ⟨.xor (.cons (.ax (Term.isNormalized_name 0 3))
        (.cons (.ax (Term.isNormalized_nf 0 _)) .nil)) hnf, ?_⟩
    simp [b, ab]
  have hneg_not : ¬ Derivation.Derives 0 idKey {Term.name (V := ℕ) (K := ℕ) 3} (.name 2) := by
    intro hder
    rcases Derivation.exists_normal_derivation hder with ⟨π, hnorm, hax⟩
    have hdest : π.IsDestructor := by
      intro hcon
      cases π with
      | ax _ | splitL _ | splitR _ | sdec _ _ | adec _ _ =>
        simp at hcon
      | xor _ _ =>
        rw [Derivation.isConstructor_xor_iff] at hcon
        simp at hcon
    have hsub := (Derivation.subterm_property π hnorm hax).2 hdest
    have ha_in : Term.name (V := ℕ) (K := ℕ) 2 ∈ Term.subtermsSet idKey {.name 3} :=
      hsub (Derivation.conc_mem_terms π)
    rcases Term.mem_subtermsSet.mp ha_in with ⟨u, hu, hau⟩
    rw [Finset.mem_singleton] at hu; subst hu
    simp at hau
  exact ⟨pos, neg, hpos_wf, hpos_iff.mpr hpos_der, hneg_wf, fun h => hneg_not (hneg_iff.mp h)⟩

end Papers.arxiv_2506_24072

