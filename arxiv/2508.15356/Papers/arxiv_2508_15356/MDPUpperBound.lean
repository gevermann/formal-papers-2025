module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Léonard Brice, Krishnendu
   Chatterjee, K. S. Thejaswini, "ε-Stationary Nash Equilibria in Multi-player Stochastic Graph
   Games", arXiv:2508.15356v1, https://arxiv.org/abs/2508.15356v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15356.FloatPayoffEval
public import Papers.arxiv_2508_15356.MDPOptimality
public import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic

/-!
# coNP Upper Bound for Approximate Value of Floating-Point MDPs

This module formalizes **Result `Result:Approximate_MDPs` (`main.tex:811-822`)**:

* `mdpInduceMat`: builds the `FloatMat` of the Markov chain induced by a pure stationary MDP
  strategy `π : List ℕ`.
* `checkMDPDev`: polynomial-time verifier checking whether a pure strategy `π` achieves
  `approxPayoffScaled / 2^{2ℓ} > α`.
* `approxMDPProblem_mem_promiseCoNP`: proves
  `approxMDPProblem ∈ promiseClass (coNP encMDPThreshold)` by showing the complementary witness
  language `{m | ∃ π, checkMDPDev (m, π) = true}` lies in `NP encMDPThreshold` via
  `mem_NP_of_check`, pure stationary MDP optimality (`mdpVal_attained_by_pure`), and
  `approxPayoffScaled_spec`.
-/

public section

namespace Papers.arxiv_2508_15356

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Induced floating-point Markov chain and NP witness checker for MDPs -/

/-- Terminal indicator mask for an `MDPThresholdInstance`. -/
@[expose] def mdpIsTermList (m : MDPThresholdInstance) : List Bool :=
  (List.range m.numVertices).map fun v => (m.edges.getD v []).isEmpty

/-- Floating-point weight matrix of the Markov chain induced by a pure strategy `π : List ℕ`
on an `MDPThresholdInstance`. -/
@[expose] def mdpInduceMat (m : MDPThresholdInstance) (π : List ℕ) : FloatMat :=
  (List.range m.numVertices).map fun v =>
    (List.range m.numVertices).map fun w =>
      if (m.edges.getD v []).isEmpty then
        if w = v then ⟨1, 0⟩ else ⟨0, 0⟩
      else if m.isPlayer.getD v false then
        if w = π.getD v 0 then ⟨1, 0⟩ else ⟨0, 0⟩
      else
        matGet m.weights v w

/-- Polynomial-time NP check witnessing that the MDP optimal value exceeds `α` (using `π : List ℕ`
encoding a pure stationary strategy). -/
@[expose] def checkMDPDev (x : MDPThresholdInstance × List ℕ) : Bool :=
  let m := x.1
  let π := x.2
  let validLen := decide (π.length = m.numVertices)
  let validChoices := (List.range m.numVertices).all fun v =>
    if m.isPlayer.getD v false && !((m.edges.getD v []).isEmpty) then
      (m.edges.getD v []).any (fun w => decide (w = π.getD v 0)) &&
        decide (π.getD v 0 < m.numVertices)
    else
      decide (π.getD v 0 = 0)
  let S := approxPayoffScaled m.prec m.numVertices (mdpInduceMat m π)
    (mdpIsTermList m) m.payoffs m.init
  let aboveAlpha := decide (m.alpha.num * 2 ^ (2 * m.prec) < S * m.alpha.den)
  validLen && validChoices && aboveAlpha

private theorem computableInPolyTime_mdpIsTermList {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} (hf : ComputableInPolyTime f enc encMDPThreshold) :
    ComputableInPolyTime (fun a => mdpIsTermList (f a)) enc (encList encBool) := by
  unfold mdpIsTermList
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encBool)
    (ComputableInPolyTime.range.comp (computableInPolyTime_mdp_numVertices hf)) ?_
  have hedges : ComputableInPolyTime (fun p : α × ℕ => (f p.1).edges.getD p.2 [])
      (encPair enc encUnary) (encList encUnary) :=
    ComputableInPolyTime.listGetDWithInput
      ((computableInPolyTime_mdp_edges hf).comp (ComputableInPolyTime.fst enc encUnary))
      (ComputableInPolyTime.snd enc encUnary) []
  exact (ComputableInPolyTime.listIsEmpty' encUnary).comp hedges

private theorem computableInPolyTime_mdpInduceMat {α : Type} {enc : α ↪ List Bool}
    {f : α → MDPThresholdInstance} {π : α → List ℕ}
    (hf : ComputableInPolyTime f enc encMDPThreshold)
    (hπ : ComputableInPolyTime π enc (encList encUnary)) :
    ComputableInPolyTime (fun a => mdpInduceMat (f a) (π a)) enc encFloatMat := by
  unfold mdpInduceMat
  have hn := computableInPolyTime_mdp_numVertices hf
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encList encFloatNum)
    (ComputableInPolyTime.range.comp hn) ?_
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (encB := encFloatNum)
    (ComputableInPolyTime.range.comp (hn.comp (ComputableInPolyTime.fst enc encUnary))) ?_
  have hf1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => f q.1.1)
      (encPair (encPair enc encUnary) encUnary) encMDPThreshold :=
    hf.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hπ1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => π q.1.1)
      (encPair (encPair enc encUnary) encUnary) (encList encUnary) :=
    hπ.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hv1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.1.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw1 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => q.2)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hterm : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => ((f q.1.1).edges.getD q.1.2 []).isEmpty)
      (encPair (encPair enc encUnary) encUnary) encBool :=
    (ComputableInPolyTime.listIsEmpty' encUnary).comp
      (ComputableInPolyTime.listGetDWithInput (computableInPolyTime_mdp_edges hf1) hv1 [])
  have hisP : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (f q.1.1).isPlayer.getD q.1.2 false)
      (encPair (encPair enc encUnary) encUnary) encBool :=
    ComputableInPolyTime.listGetDWithInput (computableInPolyTime_mdp_isPlayer hf1) hv1 false
  have hπv : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => (π q.1.1).getD q.1.2 0)
      (encPair (encPair enc encUnary) encUnary) encUnary :=
    ComputableInPolyTime.listGetDWithInput hπ1 hv1 0
  have heq_wv : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    ComputableInPolyTime.decide_eq' hw1 hv1
  have heq_wπ : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => decide (q.2 = (π q.1.1).getD q.1.2 0))
      (encPair (encPair enc encUnary) encUnary) encBool :=
    ComputableInPolyTime.decide_eq' hw1 hπv
  have hbr1 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ => if decide (q.2 = q.1.2) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq_wv.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  have hbr2 : ComputableInPolyTime
      (fun q : (α × ℕ) × ℕ =>
        if decide (q.2 = (π q.1.1).getD q.1.2 0) then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    heq_wπ.ite (ComputableInPolyTime.const (⟨1, 0⟩ : FloatNum))
      (ComputableInPolyTime.const (⟨0, 0⟩ : FloatNum))
  have hbr3 : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => matGet (f q.1.1).weights q.1.2 q.2)
      (encPair (encPair enc encUnary) encUnary) encFloatNum :=
    computableInPolyTime_matGet (computableInPolyTime_mdp_weights hf1) hv1 hw1
  simpa only [decide_eq_true_eq] using hterm.ite hbr1 (hisP.ite hbr2 hbr3)

theorem computableInPolyTime_checkMDPDev :
    ComputableInPolyTime checkMDPDev
      (encPair encMDPThreshold (encList encUnary)) encBool := by
  unfold checkMDPDev
  have hm : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ => x.1)
      (encPair encMDPThreshold (encList encUnary)) encMDPThreshold :=
    ComputableInPolyTime.fst _ _
  have hπ : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ => x.2)
      (encPair encMDPThreshold (encList encUnary)) (encList encUnary) :=
    ComputableInPolyTime.snd _ _
  have hn := computableInPolyTime_mdp_numVertices hm
  have hlen : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ =>
      decide (x.2.length = x.1.numVertices))
      (encPair encMDPThreshold (encList encUnary)) encBool := by
    have hπlen : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ => x.2.length)
        (encPair encMDPThreshold (encList encUnary)) encUnary :=
      (ComputableInPolyTime.length encUnary).comp hπ
    exact ComputableInPolyTime.decide_eq' hπlen hn
  have hvalid : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ =>
      (List.range x.1.numVertices).all fun v =>
        if x.1.isPlayer.getD v false && !((x.1.edges.getD v []).isEmpty) then
          (x.1.edges.getD v []).any (fun w => decide (w = x.2.getD v 0)) &&
            decide (x.2.getD v 0 < x.1.numVertices)
        else
          decide (x.2.getD v 0 = 0))
      (encPair encMDPThreshold (encList encUnary)) encBool := by
    refine ComputableInPolyTime.allWith
      (encP := encPair encMDPThreshold (encList encUnary)) (encA := encUnary)
      (test := fun q : (MDPThresholdInstance × List ℕ) × ℕ =>
        if q.1.1.isPlayer.getD q.2 false && !((q.1.1.edges.getD q.2 []).isEmpty) then
          (q.1.1.edges.getD q.2 []).any (fun w => decide (w = q.1.2.getD q.2 0)) &&
            decide (q.1.2.getD q.2 0 < q.1.1.numVertices)
        else
          decide (q.1.2.getD q.2 0 = 0))
      (par := fun x => x) (list := fun x => List.range x.1.numVertices)
      ?_ ComputableInPolyTime.id' (ComputableInPolyTime.range.comp hn)
    have hxf : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ => q.1.1)
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) encMDPThreshold :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hxπ : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ => q.1.2)
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) (encList encUnary) :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hv : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ => q.2)
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) encUnary :=
      ComputableInPolyTime.snd _ _
    have hisP := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_mdp_isPlayer hxf)
      hv false
    have hedg := ComputableInPolyTime.listGetDWithInput (computableInPolyTime_mdp_edges hxf) hv []
    have hne : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ => !((q.1.1.edges.getD q.2 []).isEmpty))
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.bool_not.comp ((ComputableInPolyTime.listIsEmpty' encUnary).comp hedg)
    have hcond := ComputableInPolyTime.bool_and' hisP hne
    have hπv := ComputableInPolyTime.listGetDWithInput hxπ hv 0
    have hany : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ =>
          (q.1.1.edges.getD q.2 []).any fun w => decide (w = q.1.2.getD q.2 0))
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary) hedg ?_
      exact ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.snd _ _)
        (hπv.comp (ComputableInPolyTime.fst _ _))
    have hlt : ComputableInPolyTime
        (fun q : (MDPThresholdInstance × List ℕ) × ℕ =>
          decide (q.1.2.getD q.2 0 < q.1.1.numVertices))
        (encPair (encPair encMDPThreshold (encList encUnary)) encUnary) encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp hπv)
        (ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_mdp_numVertices hxf))
    have hbrT := ComputableInPolyTime.bool_and' hany hlt
    have hbrF := ComputableInPolyTime.decide_eq' hπv (ComputableInPolyTime.const 0)
    exact hcond.ite hbrT hbrF
  have hS := computableInPolyTime_approxPayoffScaled
    (computableInPolyTime_mdp_prec hm) hn
    (computableInPolyTime_mdpInduceMat hm hπ)
    (computableInPolyTime_mdpIsTermList hm)
    (computableInPolyTime_mdp_payoffs hm)
    (computableInPolyTime_mdp_init hm)
  have h2p : ComputableInPolyTime (fun x : MDPThresholdInstance × List ℕ => 2 ^ (2 * x.1.prec))
      (encPair encMDPThreshold (encList encUnary)) encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (computableInPolyTime_mdp_prec hm))
  have hlhs := ComputableInPolyTime.binary_mul.comp
    ((computableInPolyTime_binRat_num (computableInPolyTime_mdp_alpha hm)).prod h2p)
  have hrhs := ComputableInPolyTime.binary_mul.comp
    (hS.prod (computableInPolyTime_binRat_den (computableInPolyTime_mdp_alpha hm)))
  have habove := ComputableInPolyTime.binary_lt' hlhs hrhs
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hlen hvalid) habove

/-- Complementary witness language for `approxMDPProblem`: MDPs admitting a pure strategy whose
approximated expected payoff strictly exceeds `α`. -/
@[expose] def mdpAboveSet : Set MDPThresholdInstance :=
  {m | ∃ π : List ℕ, checkMDPDev (m, π) = true}

theorem mdpAboveSet_mem_NP : mdpAboveSet ∈ NP encMDPThreshold := by
  refine mem_NP_of_check (p := Polynomial.C 3 * Polynomial.X ^ 2 + Polynomial.C 1)
    (Decoder.list Decoder.unary) computableInPolyTime_checkMDPDev
    (fun m π h => ⟨π, h⟩) ?_
  rintro m ⟨π, hπ⟩
  refine ⟨π, hπ, ?_⟩
  unfold checkMDPDev at hπ
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hπ
  obtain ⟨⟨hlen, hchoices⟩, _⟩ := hπ
  have hbound : ∀ x ∈ π, (encUnary x).length ≤ m.numVertices := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < m.numVertices := by omega
    have hci := hchoices i hi'
    have hget : π.getD i 0 = π[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [hget] at hci
    have hxle : π[i] ≤ m.numVertices := by
      split_ifs at hci
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hci; omega
      · simp only [decide_eq_true_eq] at hci; omega
    simpa [encUnary_apply, List.length_replicate] using hxle
  have hlist := length_encList_le_of_forall encUnary hbound
  rw [hlen] at hlist
  have hnle := m.mdp_numVertices_le_encLen
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hsq : m.numVertices ≤ m.numVertices ^ 2 + 1 := by
    cases m.numVertices <;> nlinarith
  nlinarith

private def mdpPureOfList {m : MDPThresholdInstance} (hm : m.WellFormed) (π : List ℕ)
    (hvalid : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = true →
      m.edges.getD v.1 [] ≠ [] →
      π.getD v.1 0 ∈ m.edges.getD v.1 [] ∧ π.getD v.1 0 < m.numVertices) :
    (m.toMDP hm).PureStrategy () where
  choice v :=
    if hlt : π.getD v.1 0 < m.numVertices then ⟨π.getD v.1 0, hlt⟩ else ⟨0, hm.numVertices_pos⟩
  choice_mem v ho hne := by
    rw [m.toMDP_owner hm v] at ho
    have hisP : m.isPlayer.getD v.1 false = true := by
      cases h : m.isPlayer.getD v.1 false
      · rw [h] at ho; simp at ho
      · rfl
    rw [m.toMDP_edges hm v] at hne ⊢
    have hne' : m.edges.getD v.1 [] ≠ [] :=
      (MDPThresholdInstance.edgeFinset_nonempty_iff hm v).mp hne
    obtain ⟨hmem, hlt⟩ := hvalid v hisP hne'
    simp only [hlt, ↓reduceDIte]
    exact (MDPThresholdInstance.mem_edgeFinset m v _).mpr hmem

private theorem mdpInduceMat_spec {m : MDPThresholdInstance} (hm : m.WellFormed)
    (π : List ℕ)
    (hvalid : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = true →
      m.edges.getD v.1 [] ≠ [] →
      π.getD v.1 0 ∈ m.edges.getD v.1 [] ∧ π.getD v.1 0 < m.numVertices) :
    (∀ i j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).IsPrec m.prec) ∧
    (∀ i : Fin m.numVertices, 0 < ∑ j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).val) ∧
    matOfFloat (matToFin (mdpInduceMat m π)) =
      (m.toMDP hm).transitionMatrix (fun _ => (mdpPureOfList hm π hvalid).toStrategy) := by
  set M := m.toMDP hm
  set πPure := mdpPureOfList hm π hvalid
  have hn1 : 1 ≤ m.numVertices := hm.numVertices_pos
  have hprec1 : 1 < 2 ^ m.prec := by
    have : 1000 ≤ m.prec := by nlinarith [hm.prec_ge]
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m.prec := Nat.pow_le_pow_right (by omega) (by omega)
  have hmat_entry : ∀ i j : Fin m.numVertices,
      matToFin (mdpInduceMat m π) i j =
        if (m.edges.getD i.1 []).isEmpty then (if j.1 = i.1 then ⟨1, 0⟩ else ⟨0, 0⟩)
        else if m.isPlayer.getD i.1 false then (if j.1 = π.getD i.1 0 then ⟨1, 0⟩ else ⟨0, 0⟩)
        else matGet m.weights i.1 j.1 := fun i j => by
    rw [matToFin_apply, matGet_eq]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, mdpInduceMat,
      List.getElem?_map, List.getElem?_range i.2]
    simp only [Option.map_some, Option.getD_some]
    rw [List.getElem?_map, List.getElem?_range j.2]
    simp only [Option.map_some, Option.getD_some]
  have hprec : ∀ i j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).IsPrec m.prec := by
    intro i j
    rw [hmat_entry i j]
    split_ifs
    · exact hprec1
    · exact Nat.two_pow_pos _
    · exact hprec1
    · exact Nat.two_pow_pos _
    · rw [matGet_eq]
      have hi : i.1 < m.weights.length := by rw [hm.weights_len]; exact i.2
      have hrow_eq : m.weights.getD i.1 [] = m.weights[i.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hrow : m.weights[i.1] ∈ m.weights := List.getElem_mem hi
      have hj : j.1 < m.weights[i.1].length := by rw [hm.weights_row_len _ hrow]; exact j.2
      rw [hrow_eq]
      have hmem : m.weights[i.1].getD j.1 ⟨0, 0⟩ ∈ m.weights[i.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj
      exact hm.weights_prec _ hrow _ hmem
  have hrowpos : ∀ i : Fin m.numVertices,
      0 < ∑ j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).val := by
    intro i
    by_cases hempty : (m.edges.getD i.1 []).isEmpty = true
    · have hsum : ∑ j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).val = 1 := by
        rw [Finset.sum_eq_single i]
        · rw [hmat_entry i i, hempty]; simp [FloatNum.val_one_zero]
        · intro j _ hji
          rw [hmat_entry i j, hempty]; simp [Fin.val_ne_of_ne hji, FloatNum.val_zero_mantissa]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    · have hne : m.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
      by_cases hisP : m.isPlayer.getD i.1 false = true
      · obtain ⟨_, hlt⟩ := hvalid i hisP hne
        let tgt : Fin m.numVertices := ⟨π.getD i.1 0, hlt⟩
        have hsum : ∑ j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).val = 1 := by
          rw [Finset.sum_eq_single tgt]
          · rw [hmat_entry i tgt]
            simp only [hempty, Bool.false_eq_true, hisP, ↓reduceIte, tgt, FloatNum.val_one_zero]
          · intro j _ hjt
            have hne_val : j.1 ≠ π.getD i.1 0 := fun h => hjt (Fin.ext h)
            rw [hmat_entry i j]
            simp only [hempty, Bool.false_eq_true, hisP, hne_val, ↓reduceIte,
              FloatNum.val_zero_mantissa]
          · intro ht; exact absurd (Finset.mem_univ tgt) ht
        linarith
      · have hisP' : m.isPlayer.getD i.1 false = false := Bool.eq_false_iff.mpr hisP
        have hsum : ∑ j : Fin m.numVertices, (matToFin (mdpInduceMat m π) i j).val =
            ∑ j : Fin m.numVertices, ((m.weights.getD i.1 []).getD j.1 ⟨0, 0⟩).val :=
          Finset.sum_congr rfl fun j _ => by
            rw [hmat_entry i j]
            simp only [hempty, hisP', Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hsum]
        exact hm.weights_rowpos i hisP' hne
  refine ⟨hprec, hrowpos, ?_⟩
  funext i j
  rw [matOfFloat_apply]
  by_cases hempty : (m.edges.getD i.1 []).isEmpty = true
  · have hnil : m.edges.getD i.1 [] = [] := List.isEmpty_iff.mp hempty
    have hterm : M.edges i = ∅ := by
      rw [m.toMDP_edges hm i, ← Finset.not_nonempty_iff_eq_empty]
      intro hne
      exact (MDPThresholdInstance.edgeFinset_nonempty_iff hm i).mp hne hnil
    rw [M.transitionMatrix_terminal _ hterm j]
    have hsum : ∑ u : Fin m.numVertices, (matToFin (mdpInduceMat m π) i u).val = 1 := by
      rw [Finset.sum_eq_single i]
      · rw [hmat_entry i i, hempty]; simp [FloatNum.val_one_zero]
      · intro u _ hui
        rw [hmat_entry i u, hempty]; simp [Fin.val_ne_of_ne hui, FloatNum.val_zero_mantissa]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, div_one, hmat_entry i j]
    simp only [hempty, ↓reduceIte]
    by_cases hji : j = i
    · subst hji; simp [FloatNum.val_one_zero]
    · have hji' : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
      simp [hji', hji, FloatNum.val_zero_mantissa]
  · have hne' : m.edges.getD i.1 [] ≠ [] := fun h => hempty (by rw [h]; rfl)
    have hne : (M.edges i).Nonempty := by
      rw [m.toMDP_edges hm i]
      exact (MDPThresholdInstance.edgeFinset_nonempty_iff hm i).mpr hne'
    by_cases hisP : m.isPlayer.getD i.1 false = true
    · obtain ⟨_, hlt⟩ := hvalid i hisP hne'
      let tgt : Fin m.numVertices := ⟨π.getD i.1 0, hlt⟩
      have ho : M.owner i = some () := by rw [m.toMDP_owner hm i, hisP]; rfl
      rw [M.transitionMatrix_player _ hne ho j]
      have hsum : ∑ u : Fin m.numVertices, (matToFin (mdpInduceMat m π) i u).val = 1 := by
        rw [Finset.sum_eq_single tgt]
        · rw [hmat_entry i tgt]
          simp only [hempty, Bool.false_eq_true, hisP, ↓reduceIte, tgt, FloatNum.val_one_zero]
        · intro u _ hut
          have hne_val : u.1 ≠ π.getD i.1 0 := fun h => hut (Fin.ext h)
          rw [hmat_entry i u]
          simp only [hempty, Bool.false_eq_true, hisP, hne_val, ↓reduceIte,
            FloatNum.val_zero_mantissa]
        · intro ht; exact absurd (Finset.mem_univ tgt) ht
      rw [hsum, div_one, hmat_entry i j]
      simp only [hempty, hisP, ↓reduceIte,
        StochasticGame.PureStrategy.toStrategy_dist, ho, hne, true_and, πPure, mdpPureOfList, hlt,
        ↓reduceDIte]
      change (if j.1 = π.getD i.1 0 then (⟨1, 0⟩ : FloatNum) else ⟨0, 0⟩).val =
        if j = tgt then 1 else 0
      by_cases hjt : j.1 = π.getD i.1 0
      · have hjeq : j = tgt := Fin.ext hjt
        simp only [hjt, ↓reduceIte]
        simp only [hjeq, ↓reduceIte, FloatNum.val_one_zero]
      · have hjne : j ≠ tgt := fun h => hjt (congrArg Fin.val h)
        simp only [hjt, hjne, ↓reduceIte, FloatNum.val_zero_mantissa]
    · have hisP' : m.isPlayer.getD i.1 false = false := Bool.eq_false_iff.mpr hisP
      have ho : M.owner i = none := by rw [m.toMDP_owner hm i, hisP']; rfl
      rw [M.transitionMatrix_stochastic _ hne ho j, m.toMDP_prob hm i j]
      have hnum : (matToFin (mdpInduceMat m π) i j).val =
          ((m.weights.getD i.1 []).getD j.1 ⟨0, 0⟩).val := by
        rw [hmat_entry i j]; simp only [hempty, hisP', Bool.false_eq_true, ↓reduceIte]; rfl
      have hden : ∑ u : Fin m.numVertices, (matToFin (mdpInduceMat m π) i u).val =
          ∑ u : Fin m.numVertices, ((m.weights.getD i.1 []).getD u.1 ⟨0, 0⟩).val :=
        Finset.sum_congr rfl fun u _ => by
          rw [hmat_entry i u]; simp only [hempty, hisP', Bool.false_eq_true, ↓reduceIte]; rfl
      rw [hnum, hden, hisP']
      split_ifs with h
      · rfl
      · exact absurd ⟨rfl, hne'⟩ h

/-- **Result `Result:Approximate_MDPs` (`main.tex:811-822`)**:
Deciding whether the optimal value of a floating-point MDP (`ℓ ≥ 1000 n^2 + κ`) is at most
`α - 2^{-κ}` (yes) versus at least `α + 2^{-κ}` (no) belongs to `promise-coNP`. -/
theorem approxMDPProblem_mem_promiseCoNP :
    approxMDPProblem ∈ promiseClass (coNP encMDPThreshold) := by
  refine ⟨mdpAboveSetᶜ, mem_coNP.mpr (by simpa using mdpAboveSet_mem_NP), ?_, ?_⟩
  · -- Soundness: `yes ⊆ mdpAboveSetᶜ`
    rintro m ⟨hm, hval_le⟩ ⟨π, hπ⟩
    have : Nonempty (Fin m.numVertices) := ⟨⟨0, hm.numVertices_pos⟩⟩
    unfold checkMDPDev at hπ
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hπ
    obtain ⟨⟨_, hchoices⟩, habove⟩ := hπ
    have hvalid : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = true →
        m.edges.getD v.1 [] ≠ [] →
        π.getD v.1 0 ∈ m.edges.getD v.1 [] ∧ π.getD v.1 0 < m.numVertices := by
      intro v hisP hne
      have hci := hchoices v.1 v.2
      have hne_bool : (!((m.edges.getD v.1 []).isEmpty)) = true := by
        cases h : m.edges.getD v.1 [] with
        | nil => exact absurd h hne
        | cons _ _ => rfl
      simp only [hisP, hne_bool, and_self, ↓reduceIte, Bool.and_eq_true, List.any_eq_true,
        decide_eq_true_eq] at hci
      obtain ⟨⟨w, hwmem, hweq⟩, hlt⟩ := hci
      exact ⟨hweq ▸ hwmem, hlt⟩
    obtain ⟨hprec, hrowpos, hmat_eq⟩ := mdpInduceMat_spec hm π hvalid
    set M := m.toMDP hm
    set πPure := mdpPureOfList hm π hvalid
    have hTabs : ∀ t ∈ M.terminals, matOfFloat (matToFin (mdpInduceMat m π)) t t = 1 := by
      intro t ht
      rw [hmat_eq]
      exact M.transitionMatrix_terminal_self _ ((M.mem_terminals t).mp ht)
    have hisTerm : ∀ x : Fin m.numVertices,
        (mdpIsTermList m).getD x.1 false = decide (x ∈ M.terminals) := fun x => by
      unfold mdpIsTermList
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
      simp only [Option.map_some, Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, M.mem_terminals, StochasticGame.isTerminal_iff, m.toMDP_edges hm x,
        List.isEmpty_iff, ← Finset.not_nonempty_iff_eq_empty, ← not_ne_iff]
      exact not_iff_not.mpr (MDPThresholdInstance.edgeFinset_nonempty_iff hm x).symm
    have hpay_valid : ∀ t ∈ M.terminals,
        0 < (m.payoffs.getD t.1 BinRat.zero).den ∧
        (m.payoffs.getD t.1 BinRat.zero).num ≤ (m.payoffs.getD t.1 BinRat.zero).den := by
      intro t _
      have ht : t.1 < m.payoffs.length := by rw [hm.payoffs_len]; exact t.2
      have hmem : m.payoffs.getD t.1 BinRat.zero ∈ m.payoffs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht
      exact hm.payoffs_valid _ hmem
    have hspec := approxPayoffScaled_spec (le_trans (Nat.le_add_right _ _) hm.prec_ge)
      (mdpInduceMat m π) M.terminals (mdpIsTermList m) m.payoffs
      hprec hrowpos hTabs hisTerm hpay_valid ⟨m.init, hm.init_lt⟩
    have herr_lt := eightyThree_mul_pow_five_lt_half hm.numVertices_pos hm.prec_ge
    have hexp_eq : expectedReward (matOfFloat (matToFin (mdpInduceMat m π))) M.terminals
        (fun x => (m.payoffs.getD x.1 BinRat.zero).val) ⟨m.init, hm.init_lt⟩ =
        M.expectedPayoffFrom (fun _ => πPure.toStrategy) () ⟨m.init, hm.init_lt⟩ := by
      rw [hmat_eq, M.expectedPayoffFrom_eq_expectedReward]
      congr 1; funext x; exact (m.toMDP_payoff hm x).symm
    rw [hexp_eq] at hspec
    have hle_val : M.expectedPayoffFrom (fun _ => πPure.toStrategy) () ⟨m.init, hm.init_lt⟩ ≤
        M.mdpVal ⟨m.init, hm.init_lt⟩ := by
      rw [M.mdpVal_eq_iSup]
      refine le_ciSup (f := fun σ : M.Strategy () =>
          M.expectedPayoffFrom (fun _ => σ) () ⟨m.init, hm.init_lt⟩)
        ⟨1, by rintro _ ⟨σ, rfl⟩; exact M.expectedPayoffFrom_le_one _ () _⟩ πPure.toStrategy
    set S := approxPayoffScaled m.prec m.numVertices (mdpInduceMat m π)
      (mdpIsTermList m) m.payoffs m.init
    have hS_gt : m.alpha.val < (S : ℝ) / (2 : ℝ) ^ (2 * m.prec) := by
      have hd : (0 : ℝ) < (m.alpha.den : ℝ) := Nat.cast_pos.mpr hm.alpha_valid.1
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * m.prec) := by positivity
      rw [BinRat.val_eq_div, div_lt_div_iff₀ hd h2p]
      exact_mod_cast habove
    have hhalf_lt : (2 : ℝ) ^ (-((m.kappa + 1 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-(m.kappa : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hupper := (abs_le.mp hspec).2
    linarith
  · -- Completeness: `Disjoint mdpAboveSetᶜ approxMDPProblem.no`
    refine Set.disjoint_left.mpr fun m hnot ⟨hm, hval_ge⟩ => hnot ?_
    have : Nonempty (Fin m.numVertices) := ⟨⟨0, hm.numVertices_pos⟩⟩
    set M := m.toMDP hm
    obtain ⟨πStar, hopt⟩ := M.mdpVal_attained_by_pure
    let π : List ℕ := (List.range m.numVertices).map fun v =>
      if hv : v < m.numVertices then
        if m.isPlayer.getD v false = true ∧ m.edges.getD v [] ≠ [] then
          (πStar.choice ⟨v, hv⟩).1
        else 0
      else 0
    have hπ_get : ∀ v : Fin m.numVertices, π.getD v.1 0 =
        if m.isPlayer.getD v.1 false = true ∧ m.edges.getD v.1 [] ≠ [] then
          (πStar.choice v).1
        else 0 := fun v => by
      dsimp only [π]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range v.2]
      simp [v.2]
    have hvalid : ∀ v : Fin m.numVertices, m.isPlayer.getD v.1 false = true →
        m.edges.getD v.1 [] ≠ [] →
        π.getD v.1 0 ∈ m.edges.getD v.1 [] ∧ π.getD v.1 0 < m.numVertices := by
      intro v hisP hne
      rw [hπ_get v]
      simp only [hisP, hne, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      have ho : M.owner v = some () := by rw [m.toMDP_owner hm v, hisP]; rfl
      have hne' : (M.edges v).Nonempty := by
        rw [m.toMDP_edges hm v]
        exact (MDPThresholdInstance.edgeFinset_nonempty_iff hm v).mpr hne
      have hmem := πStar.choice_mem v ho hne'
      rw [m.toMDP_edges hm v] at hmem
      exact ⟨(MDPThresholdInstance.mem_edgeFinset m v _).mp hmem, (πStar.choice v).2⟩
    obtain ⟨hprec, hrowpos, hmat_eq⟩ := mdpInduceMat_spec hm π hvalid
    have hmat_star : matOfFloat (matToFin (mdpInduceMat m π)) =
        M.transitionMatrix (fun _ => πStar.toStrategy) := by
      rw [hmat_eq]
      congr 1; funext u; cases u; ext v w
      simp only [StochasticGame.PureStrategy.toStrategy_dist]
      by_cases hc : M.owner v = some () ∧ (M.edges v).Nonempty
      · have hisP : m.isPlayer.getD v.1 false = true := by
          rw [m.toMDP_owner hm v] at hc
          cases h : m.isPlayer.getD v.1 false
          · rw [h] at hc; simp at hc
          · rfl
        have hne' : m.edges.getD v.1 [] ≠ [] := by
          rw [m.toMDP_edges hm v] at hc
          exact (MDPThresholdInstance.edgeFinset_nonempty_iff hm v).mp hc.2
        have hch : (mdpPureOfList hm π hvalid).choice v = πStar.choice v := by
          unfold mdpPureOfList
          dsimp only
          have hlt := (hvalid v hisP hne').2
          simp only [hlt, ↓reduceDIte]
          apply Fin.ext
          change π.getD v.1 0 = (πStar.choice v).1
          rw [hπ_get v]
          simp only [hisP, hne', ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        rw [hch]
      · split_ifs <;> tauto
    have hTabs : ∀ t ∈ M.terminals, matOfFloat (matToFin (mdpInduceMat m π)) t t = 1 := by
      intro t ht
      rw [hmat_star]
      exact M.transitionMatrix_terminal_self _ ((M.mem_terminals t).mp ht)
    have hisTerm : ∀ x : Fin m.numVertices,
        (mdpIsTermList m).getD x.1 false = decide (x ∈ M.terminals) := fun x => by
      unfold mdpIsTermList
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
      simp only [Option.map_some, Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq, M.mem_terminals, StochasticGame.isTerminal_iff, m.toMDP_edges hm x,
        List.isEmpty_iff, ← Finset.not_nonempty_iff_eq_empty, ← not_ne_iff]
      exact not_iff_not.mpr (MDPThresholdInstance.edgeFinset_nonempty_iff hm x).symm
    have hpay_valid : ∀ t ∈ M.terminals,
        0 < (m.payoffs.getD t.1 BinRat.zero).den ∧
        (m.payoffs.getD t.1 BinRat.zero).num ≤ (m.payoffs.getD t.1 BinRat.zero).den := by
      intro t _
      have ht : t.1 < m.payoffs.length := by rw [hm.payoffs_len]; exact t.2
      have hmem : m.payoffs.getD t.1 BinRat.zero ∈ m.payoffs := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht
      exact hm.payoffs_valid _ hmem
    have hspec := approxPayoffScaled_spec (le_trans (Nat.le_add_right _ _) hm.prec_ge)
      (mdpInduceMat m π) M.terminals (mdpIsTermList m) m.payoffs
      hprec hrowpos hTabs hisTerm hpay_valid ⟨m.init, hm.init_lt⟩
    have herr_lt := eightyThree_mul_pow_five_lt_half hm.numVertices_pos hm.prec_ge
    have hexp_eq : expectedReward (matOfFloat (matToFin (mdpInduceMat m π))) M.terminals
        (fun x => (m.payoffs.getD x.1 BinRat.zero).val) ⟨m.init, hm.init_lt⟩ =
        M.mdpVal ⟨m.init, hm.init_lt⟩ := by
      rw [hmat_star, hopt ⟨m.init, hm.init_lt⟩, M.expectedPayoffFrom_eq_expectedReward]
      congr 1; funext x; exact (m.toMDP_payoff hm x).symm
    rw [hexp_eq] at hspec
    have hhalf_lt : (2 : ℝ) ^ (-((m.kappa + 1 : ℕ) : ℤ)) < (2 : ℝ) ^ (-(m.kappa : ℤ)) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    have hlower := (abs_le.mp hspec).1
    set S := approxPayoffScaled m.prec m.numVertices (mdpInduceMat m π)
      (mdpIsTermList m) m.payoffs m.init
    have hS_gt : m.alpha.val < (S : ℝ) / (2 : ℝ) ^ (2 * m.prec) := by linarith
    have habove : m.alpha.num * 2 ^ (2 * m.prec) < S * m.alpha.den := by
      have hd : (0 : ℝ) < (m.alpha.den : ℝ) := Nat.cast_pos.mpr hm.alpha_valid.1
      have h2p : (0 : ℝ) < (2 : ℝ) ^ (2 * m.prec) := by positivity
      rw [BinRat.val_eq_div, div_lt_div_iff₀ hd h2p] at hS_gt
      exact_mod_cast hS_gt
    refine ⟨π, ?_⟩
    unfold checkMDPDev
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨by simp [π], fun v hv => ?_⟩, habove⟩
    split_ifs with hc
    · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq]
      have hisP : m.isPlayer.getD v false = true := hc.1
      have hne : m.edges.getD v [] ≠ [] := by
        intro hnil
        have h2 := hc.2
        rw [hnil] at h2; simp at h2
      obtain ⟨hmem, hlt⟩ := hvalid ⟨v, hv⟩ hisP hne
      exact ⟨⟨π.getD v 0, hmem, rfl⟩, hlt⟩
    · simp only [decide_eq_true_eq]
      rw [hπ_get ⟨v, hv⟩]
      have hnot : ¬ (m.isPlayer.getD v false = true ∧ m.edges.getD v [] ≠ []) := by
        rintro ⟨hisP, hne⟩
        have hne_b : (!((m.edges.getD v []).isEmpty)) = true := by
          cases h : m.edges.getD v [] with
          | nil => exact absurd h hne
          | cons _ _ => rfl
        exact hc ⟨hisP, hne_b⟩
      simp only [hnot, ↓reduceIte]

end Papers.arxiv_2508_15356
