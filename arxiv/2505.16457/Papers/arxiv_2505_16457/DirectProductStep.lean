module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuya Hasegawa, François Le Gall, Augusto
   Modanese, "Maximum Separation of Quantum Communication Complexity With and Without Shared
   Entanglement", arXiv:2505.16457, https://arxiv.org/abs/2505.16457. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2505_16457/README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Computability.PCP.TwoProverGame.Quantum
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Papers.arxiv_2505_16457.DirectProductProtocol
public import Papers.arxiv_2505_16457.DirectProductSymmetry
public import Papers.arxiv_2505_16457.Models
public import Papers.arxiv_2505_16457.QuantumInfoHelpers
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
import CslibFrontier.Foundations.Quantum.Naimark
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step Conditional Direct Product Inequality (`arXiv:2505.16457`)

This module combines the operator-domination bounds (`protocol_bobFinal_domination` and
`protocol_aliceFinal_domination`), the block-diagonal classical–quantum relative-entropy bound
(`cq_domination_sum_relativeEntropy_le`), and the single-coordinate Uhlmann/Pinsker reduction
(`single_coord_uhlmann_bound`) to establish the inductive step `protocol_cond_winProb_exists_coord`
of Theorem 5 (`body.tex:98-102`).

## Main results

* `Papers.arxiv_2505_16457.protocol_cond_winProb_exists_coord`:
  for any product-distribution game `G`, interactive entanglement-assisted quantum protocol `P` for
  `G.pow n`, and proper subset `C ⊂ Fin n` with `0 < winProbOn P G C`, there exists `i ∉ C` such
  that `winProbOn P G (insert i C)` is bounded by `winProbOn P G C` times `G.quantumValue` plus a
  square-root information-cost error term.
-/

public section

namespace Papers.arxiv_2505_16457

open Cslib Cslib.PCP Cslib.Quantum Cslib.Probability Matrix Finset
open scoped Kronecker MatrixOrder ComplexOrder

/-- Equivalence splitting a `Fin n`-indexed tuple along `eIdx : Fin n ≃ C ⊕ Fin m`. -/
private def splitFn {n m : ℕ} {C : Finset (Fin n)}
    (eIdx : Fin n ≃ {j : Fin n // j ∈ C} ⊕ Fin m) (α : Type*) :
    (Fin n → α) ≃ ({j : Fin n // j ∈ C} → α) × (Fin m → α) :=
  (Equiv.arrowCongr eIdx (Equiv.refl α)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

private theorem splitFn_symm_apply {n m : ℕ} {C : Finset (Fin n)}
    (eIdx : Fin n ≃ {j : Fin n // j ∈ C} ⊕ Fin m) {α : Type*}
    (fC : {j : Fin n // j ∈ C} → α) (fbar : Fin m → α) (i : Fin n) :
    (splitFn eIdx α).symm (fC, fbar) i = Sum.elim fC fbar (eIdx i) := rfl

private theorem single_step_cauchy_schwarz {D : Type*} [Fintype D]
    (pD : PMF D) (w DB DA : D → ℝ) (v RHS : ℝ) (m : ℕ) (hm : 0 < m)
    (hnn : ∀ d ∈ pD.support, 0 ≤ DB d + DA d)
    (hsingle : ∀ d ∈ pD.support, w d - v ≤ Real.sqrt (2 * (DB d + DA d)))
    (hsum : (m : ℝ) * ∑ d : D, (pD d).toReal * (DB d + DA d) ≤ RHS) :
    ∑ d : D, (pD d).toReal * w d ≤ v + Real.sqrt (2 * RHS / (m : ℝ)) := by
  classical
  have havg_le :
      (∑ d : D, (pD d).toReal * w d) - v ≤
      ∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d)) := by
    have hq_mul : v = ∑ d : D, (pD d).toReal * v := by
      rw [← Finset.sum_mul, Probability.PMF.sum_toReal pD, one_mul]
    conv_lhs => rw [hq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← mul_sub]
    by_cases hd : d ∈ pD.support
    · exact mul_le_mul_of_nonneg_left (hsingle d hd) ENNReal.toReal_nonneg
    · have h0 : (pD d).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ d).mpr hd]
      simp [h0]
  have hcs :
      ∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d)) ≤
        Real.sqrt (2 * ∑ d : D, (pD d).toReal * (DB d + DA d)) := by
    have hsq : (∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d))) ^ 2 ≤
        2 * ∑ d : D, (pD d).toReal * (DB d + DA d) := by
      have hrew : ∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d)) =
          ∑ d : D, Real.sqrt (pD d).toReal *
            (Real.sqrt (pD d).toReal * Real.sqrt (2 * (DB d + DA d))) := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg]
      rw [hrew]
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset D)
        (fun d => Real.sqrt (pD d).toReal)
        (fun d => Real.sqrt (pD d).toReal * Real.sqrt (2 * (DB d + DA d)))
      refine hcs0.trans_eq ?_
      have h1 : ∑ d : D, Real.sqrt (pD d).toReal ^ 2 = 1 := by
        simp_rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        exact Probability.PMF.sum_toReal pD
      have h2 : ∑ d : D, (Real.sqrt (pD d).toReal *
          Real.sqrt (2 * (DB d + DA d))) ^ 2 =
          2 * ∑ d : D, (pD d).toReal * (DB d + DA d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : d ∈ pD.support
        · rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
            Real.sq_sqrt (mul_nonneg (by norm_num) (hnn d hd))]
          ring
        · have h0 : (pD d).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ d).mpr hd]
          simp [h0]
      rw [h1, h2, one_mul]
    have hnn_sum : 0 ≤ ∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d)) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
    calc ∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d))
        = Real.sqrt ((∑ d : D, (pD d).toReal * Real.sqrt (2 * (DB d + DA d))) ^ 2) :=
          (Real.sqrt_sq hnn_sum).symm
      _ ≤ Real.sqrt (2 * ∑ d : D, (pD d).toReal * (DB d + DA d)) :=
          Real.sqrt_le_sqrt hsq
  have hdiv_le :
      2 * (∑ d : D, (pD d).toReal * (DB d + DA d)) ≤ 2 * RHS / (m : ℝ) := by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [le_div_iff₀ hmR]
    linarith [hsum]
  have hsqrt_le : Real.sqrt (2 * ∑ d : D, (pD d).toReal * (DB d + DA d)) ≤
      Real.sqrt (2 * RHS / (m : ℝ)) := Real.sqrt_le_sqrt hdiv_le
  linarith [havg_le, hcs, hsqrt_le]

/-- **Jain–Kundu single-step conditional winning-probability bound**:
given a product-distribution two-prover game `G` (`G.questions = pX × pY`), an interactive
entanglement-assisted quantum protocol `P` for `G.pow n`, and a proper subset `C ⊂ Fin n` with
`0 < winProbOn P G C`, there exists a fresh coordinate `i ∉ C` bounding
`winProbOn P G (insert i C)` in terms of `G.quantumValue`, `winProbOn P G C`, `C.card`, and
`P.qubits`. -/
theorem protocol_cond_winProb_exists_coord {X Y A B ιA ιB : Type*}
    [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B] [Nonempty ιA] [Nonempty ιB]
    (G : TwoProverGame X Y A B) (pX : PMF X) (pY : PMF Y)
    (hG : G.questions = pX.bind fun x => pY.map (x, ·))
    {n : ℕ} (P : QuantumProtocol (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B) ιA ιB)
    (C : Finset (Fin n)) (hC : C.card < n) (hpC : 0 < winProbOn P G C) :
    ∃ i : Fin n, i ∉ C ∧
      winProbOn P G (insert i C) ≤
        winProbOn P G C *
          (G.quantumValue +
            Real.sqrt (2 * (2 * Real.log (1 / winProbOn P G C) +
              (C.card : ℝ) * Real.log ((Fintype.card A : ℝ) * Fintype.card B) +
              2 * Real.log 2 * (P.qubits : ℝ)) / ((n - C.card : ℕ) : ℝ))) := by
  classical
  set q := P.qubits
  set pC := winProbOn P G C
  set m := n - C.card
  have hm_pos : 0 < m := Nat.sub_pos_of_lt hC
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have hcard_out : Fintype.card {i : Fin n // i ∉ C} = m := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  let eOut : Fin m ≃ {i : Fin n // i ∉ C} := (Fintype.equivFinOfCardEq hcard_out).symm
  let eIdx : Fin n ≃ {j : Fin n // j ∈ C} ⊕ Fin m :=
    { toFun := fun i => if h : i ∈ C then Sum.inl ⟨i, h⟩ else Sum.inr (eOut.symm ⟨i, h⟩)
      invFun := fun s => Sum.elim Subtype.val (fun k => (eOut k).1) s
      left_inv := fun i => by by_cases h : i ∈ C <;> simp [h]
      right_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr k => simp [(eOut k).2] }
  let sX := splitFn eIdx X
  let sY := splitFn eIdx Y
  let sA := splitFn eIdx A
  let sB := splitFn eIdx B
  let XC := {j : Fin n // j ∈ C} → X
  let YC := {j : Fin n // j ∈ C} → Y
  let AC := {j : Fin n // j ∈ C} → A
  let BC := {j : Fin n // j ∈ C} → B
  let Xbar := Fin m → X
  let Ybar := Fin m → Y
  let Abar := Fin m → A
  let Bbar := Fin m → B
  let D := XC × YC × AC × BC
  let pX_n : PMF (Fin n → X) := Probability.PMF.pi fun _ : Fin n => pX
  let pY_n : PMF (Fin n → Y) := Probability.PMF.pi fun _ : Fin n => pY
  let pXC : PMF XC := Probability.PMF.pi fun _ => pX
  let pYC : PMF YC := Probability.PMF.pi fun _ => pY
  let pXbar : PMF Xbar := Probability.PMF.pi fun _ => pX
  let pYbar : PMF Ybar := Probability.PMF.pi fun _ => pY
  have hpX_split : ∀ (xC : XC) (xbar : Xbar),
      pX_n (sX.symm (xC, xbar)) = pXC xC * pXbar xbar := by
    intro xC xbar
    change (Probability.PMF.pi fun _ : Fin n => pX) (sX.symm (xC, xbar)) =
      (Probability.PMF.pi fun _ : {j : Fin n // j ∈ C} => pX) xC *
        (Probability.PMF.pi fun _ : Fin m => pX) xbar
    simp only [Probability.PMF.pi_apply]
    rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
    simp only [sX, splitFn_symm_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  have hpY_split : ∀ (yC : YC) (ybar : Ybar),
      pY_n (sY.symm (yC, ybar)) = pYC yC * pYbar ybar := by
    intro yC ybar
    change (Probability.PMF.pi fun _ : Fin n => pY) (sY.symm (yC, ybar)) =
      (Probability.PMF.pi fun _ : {j : Fin n // j ∈ C} => pY) yC *
        (Probability.PMF.pi fun _ : Fin m => pY) ybar
    simp only [Probability.PMF.pi_apply]
    rw [← eIdx.symm.prod_comp, Fintype.prod_sum_type]
    simp only [sY, splitFn_symm_apply, Equiv.apply_symm_apply, Sum.elim_inl, Sum.elim_inr]
  let dil (x : Fin n → X) (y : Fin n → Y)
      (pA : AliceReg P.dir q ιA × (Fin n → A)) (pB : BobReg P.dir q ιB × (Fin n → B)) : ℂ :=
    (((P.alicePOVM x).naimarkIsometry ⊗ₖ (P.bobPOVM y).naimarkIsometry) *ᵥ
      (P.finalBipartiteState x y).ofLp) (pA, pB)
  let Ψ_amp (d : D) (xbar : Xbar) (ybar : Ybar)
      (uA : AliceReg P.dir q ιA × Abar) (uB : BobReg P.dir q ιB × Bbar) : ℂ :=
    let x := sX.symm (d.1, xbar)
    let y := sY.symm (d.2.1, ybar)
    let a := sA.symm (d.2.2.1, uA.2)
    let b := sB.symm (d.2.2.2, uB.2)
    ((Real.sqrt ((pX_n x).toReal * (pY_n y).toReal) : ℝ) : ℂ) * dil x y (uA.1, a) (uB.1, b)
  let WC (d : D) : Prop := ∀ j : {j : Fin n // j ∈ C},
    G.accepts (d.1 j) (d.2.1 j) (d.2.2.1 j) (d.2.2.2 j)
  let massD (d : D) : ℝ :=
    ∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
      ∑ uB : BobReg P.dir q ιB × Bbar, ‖Ψ_amp d xbar ybar uA uB‖ ^ 2
  have hmassD_nn : ∀ d, 0 ≤ massD d := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmass_eq_ans : ∀ (d : D) (xbar : Xbar) (ybar : Ybar) (abar : Abar) (bbar : Bbar),
      ∑ rA : AliceReg P.dir q ιA, ∑ rB : BobReg P.dir q ιB,
        ‖Ψ_amp d xbar ybar (rA, abar) (rB, bbar)‖ ^ 2 =
      ((G.pow n).questions
        (sX.symm (d.1, xbar), sY.symm (d.2.1, ybar))).toReal *
      (P.answers (sX.symm (d.1, xbar)) (sY.symm (d.2.1, ybar))
        (sA.symm (d.2.2.1, abar), sB.symm (d.2.2.2, bbar))).toReal := by
    intro d xbar ybar abar bbar
    simp only [Ψ_amp, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), ← Finset.mul_sum]
    rw [pow_questions_prod_apply G pX pY hG n, ENNReal.toReal_mul,
      sum_norm_sq_naimark_finalBipartiteState]
  have hsum_WC : ∑ d : D, (if WC d then massD d else 0) = pC := by
    dsimp only [pC]
    rw [winProbOn_eq_sum]
    conv_rhs => rw [← sX.symm.sum_comp, Fintype.sum_prod_type]
    conv_rhs =>
      arg 2; ext xC; arg 2; ext xbar
      rw [← sY.symm.sum_comp, Fintype.sum_prod_type]
    conv_rhs =>
      arg 2; ext xC; arg 2; ext xbar; arg 2; ext yC; arg 2; ext ybar
      rw [← sA.symm.sum_comp, Fintype.sum_prod_type]
      arg 2; arg 2; ext aC; arg 2; ext abar
      rw [← sB.symm.sum_comp, Fintype.sum_prod_type]
    have hacc_iff : ∀ (xC : XC) (xbar : Xbar) (yC : YC) (ybar : Ybar)
        (aC : AC) (abar : Abar) (bC : BC) (bbar : Bbar),
        (∀ j ∈ C, G.accepts (sX.symm (xC, xbar) j) (sY.symm (yC, ybar) j)
          (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)) ↔
        WC (xC, yC, aC, bC) := by
      intro xC xbar yC ybar aC abar bC bbar
      constructor
      · intro h j
        have hj := h j.1 j.2
        simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, j.2] using hj
      · intro h j hj
        have hj' := h ⟨j, hj⟩
        simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, hj] using hj'
    conv_lhs =>
      rw [Fintype.sum_prod_type]
      arg 2; ext xC; rw [Fintype.sum_prod_type]
      arg 2; ext yC; rw [Fintype.sum_prod_type]
    symm
    have hinner : ∀ xC : XC,
        ∑ xbar : Xbar, ∑ yC : YC, ∑ ybar : Ybar,
          ((G.pow n).questions (sX.symm (xC, xbar), sY.symm (yC, ybar))).toReal *
          ∑ aC : AC, ∑ abar : Abar, ∑ bC : BC, ∑ bbar : Bbar,
            (if ∀ j ∈ C, G.accepts (sX.symm (xC, xbar) j) (sY.symm (yC, ybar) j)
              (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)
             then (P.answers (sX.symm (xC, xbar)) (sY.symm (yC, ybar))
               (sA.symm (aC, abar), sB.symm (bC, bbar))).toReal else 0) =
        ∑ yC : YC, ∑ aC : AC, ∑ bC : BC,
          if WC (xC, yC, aC, bC) then massD (xC, yC, aC, bC) else 0 := by
      intro xC
      have hterm : ∀ xbar yC ybar,
          ((G.pow n).questions (sX.symm (xC, xbar), sY.symm (yC, ybar))).toReal *
          ∑ aC : AC, ∑ abar : Abar, ∑ bC : BC, ∑ bbar : Bbar,
            (if ∀ j ∈ C, G.accepts (sX.symm (xC, xbar) j) (sY.symm (yC, ybar) j)
              (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)
             then (P.answers (sX.symm (xC, xbar)) (sY.symm (yC, ybar))
               (sA.symm (aC, abar), sB.symm (bC, bbar))).toReal else 0) =
          ∑ aC : AC, ∑ bC : BC, if WC (xC, yC, aC, bC) then
            ∑ uA : AliceReg P.dir q ιA × Abar, ∑ uB : BobReg P.dir q ιB × Bbar,
              ‖Ψ_amp (xC, yC, aC, bC) xbar ybar uA uB‖ ^ 2 else 0 := by
        intro xbar yC ybar
        simp_rw [hacc_iff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun aC _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bC _ => ?_
        by_cases hw : WC (xC, yC, aC, bC)
        · simp only [hw, ↓reduceIte]
          conv_rhs =>
            rw [Fintype.sum_prod_type]
            arg 2; ext rA; arg 2; ext abar; rw [Fintype.sum_prod_type]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun abar _ => ?_
          conv_rhs => arg 2; ext rA; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun bbar _ => ?_
          rw [hmass_eq_ans (xC, yC, aC, bC) xbar ybar abar bbar]
        · simp [hw]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun yC _ => ?_
      conv_lhs => arg 2; ext xbar; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun aC _ => ?_
      conv_lhs => arg 2; ext xbar; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bC _ => ?_
      by_cases hw : WC (xC, yC, aC, bC) <;> simp [hw, massD]
    exact Finset.sum_congr rfl fun xC _ => hinner xC
  let pD_fn (d : D) : ℝ := if WC d then massD d / pC else 0
  have hpD_nn : ∀ d, 0 ≤ pD_fn d := fun d => by
    dsimp only [pD_fn]; split_ifs
    · exact div_nonneg (hmassD_nn d) hpC.le
    · exact le_rfl
  have hpD_sum : ∑ d : D, ENNReal.ofReal (pD_fn d) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun d _ => hpD_nn d)]
    have h1 : ∑ d : D, pD_fn d = 1 := by
      have hdiv : ∑ d : D, pD_fn d = (∑ d : D, if WC d then massD d else 0) / pC := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun d _ => by dsimp only [pD_fn]; split_ifs <;> simp
      rw [hdiv, hsum_WC, div_self hpC.ne']
    rw [h1, ENNReal.ofReal_one]
  let pD : PMF D := PMF.ofFintype (fun d => ENNReal.ofReal (pD_fn d)) hpD_sum
  have hpD_toReal : ∀ d, (pD d).toReal = pD_fn d := fun d => by
    simp [pD, ENNReal.toReal_ofReal (hpD_nn d)]
  let uA0 : AliceReg P.dir q ιA × Abar :=
    ((Classical.arbitrary ιA, fun _ => false), fun _ => Classical.arbitrary A)
  let uB0 : BobReg P.dir q ιB × Bbar :=
    ((Classical.arbitrary ιB, fun _ => false), fun _ => Classical.arbitrary B)
  let Φ_d (d : D) : EuclideanSpace ℂ
      ((Xbar × (AliceReg P.dir q ιA × Abar)) × (Ybar × (BobReg P.dir q ιB × Bbar))) :=
    if 0 < massD d then
      (((Real.sqrt (massD d))⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (fun p => Ψ_amp d p.1.1 p.2.1 p.1.2 p.2.2)
    else ket (((fun _ => Classical.arbitrary X), uA0), ((fun _ => Classical.arbitrary Y), uB0))
  have hnorm_Φ_d : ∀ d, ‖Φ_d d‖ = 1 := fun d => by
    dsimp only [Φ_d]
    split_ifs with hm
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsq : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) => Ψ_amp d p.1.1 p.2.1 p.1.2 p.2.2)‖ ^ 2 =
          massD d := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        conv_lhs => arg 2; ext xbar; arg 2; ext uA; rw [Fintype.sum_prod_type]
        conv_lhs => arg 2; ext xbar; rw [Finset.sum_comm]
      have h1 : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) => Ψ_amp d p.1.1 p.2.1 p.1.2 p.2.2)‖ =
          Real.sqrt (massD d) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr hm).ne']
    · exact norm_ket _
  let qXbar_fn (d : D) (xbar : Xbar) : ℝ :=
    ∑ uA : AliceReg P.dir q ιA × Abar, ∑ ybar : Ybar, ∑ uB : BobReg P.dir q ιB × Bbar,
      ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
  have hqXbar_nn : ∀ d xbar, 0 ≤ qXbar_fn d xbar := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqXbar_sum : ∀ d, ∑ xbar : Xbar, ENNReal.ofReal (qXbar_fn d xbar) = 1 := fun d => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun xbar _ => hqXbar_nn d xbar)]
    have htot : ∑ xbar : Xbar, qXbar_fn d xbar = ‖Φ_d d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun uA _ => ?_
      exact (Fintype.sum_prod_type
        (fun p : Ybar × (BobReg P.dir q ιB × Bbar) => ‖(Φ_d d).ofLp ((xbar, uA), p)‖ ^ 2)).symm
    rw [htot, hnorm_Φ_d d]; norm_num
  let qXbar (d : D) : PMF Xbar :=
    PMF.ofFintype (fun xbar => ENNReal.ofReal (qXbar_fn d xbar)) (hqXbar_sum d)
  let qYbar_fn (d : D) (ybar : Ybar) : ℝ :=
    ∑ xbar : Xbar, ∑ uA : AliceReg P.dir q ιA × Abar, ∑ uB : BobReg P.dir q ιB × Bbar,
      ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
  have hqYbar_nn : ∀ d ybar, 0 ≤ qYbar_fn d ybar := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hqYbar_sum : ∀ d, ∑ ybar : Ybar, ENNReal.ofReal (qYbar_fn d ybar) = 1 := fun d => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ybar _ => hqYbar_nn d ybar)]
    have htot : ∑ ybar : Ybar, qYbar_fn d ybar = ‖Φ_d d‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
      conv_rhs => arg 2; ext xbar; arg 2; ext uA; rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xbar _ => ?_
      rw [Finset.sum_comm]
    rw [htot, hnorm_Φ_d d]; norm_num
  let qYbar (d : D) : PMF Ybar :=
    PMF.ofFintype (fun ybar => ENNReal.ofReal (qYbar_fn d ybar)) (hqYbar_sum d)
  let Φ_dx (d : D) (xbar : Xbar) : EuclideanSpace ℂ
      ((Xbar × (AliceReg P.dir q ιA × Abar)) × (Ybar × (BobReg P.dir q ιB × Bbar))) :=
    if 0 < qXbar_fn d xbar then
      (((Real.sqrt (qXbar_fn d xbar))⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (fun p => if p.1.1 = xbar then (Φ_d d).ofLp p else 0)
    else Φ_d d
  let Φ_dy (d : D) (ybar : Ybar) : EuclideanSpace ℂ
      ((Xbar × (AliceReg P.dir q ιA × Abar)) × (Ybar × (BobReg P.dir q ιB × Bbar))) :=
    if 0 < qYbar_fn d ybar then
      (((Real.sqrt (qYbar_fn d ybar))⁻¹ : ℝ) : ℂ) •
        WithLp.toLp 2 (fun p => if p.2.1 = ybar then (Φ_d d).ofLp p else 0)
    else Φ_d d
  let ρB (d : D) (xbar : Xbar) :
      Matrix (Ybar × (BobReg P.dir q ιB × Bbar)) (Ybar × (BobReg P.dir q ιB × Bbar)) ℂ :=
    partialTraceLeft (pureState (Φ_dx d xbar))
  let ρA (d : D) (ybar : Ybar) :
      Matrix (Xbar × (AliceReg P.dir q ιA × Abar)) (Xbar × (AliceReg P.dir q ιA × Abar)) ℂ :=
    partialTraceRight (pureState (Φ_dy d ybar))
  have hnorm_Φ_dx : ∀ d xbar, ‖Φ_dx d xbar‖ = 1 := fun d xbar => by
    dsimp only [Φ_dx]
    split_ifs with hx
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsq : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) =>
          if p.1.1 = xbar then (Φ_d d).ofLp p else 0)‖ ^ 2 = qXbar_fn d xbar := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type,
          Finset.sum_eq_single xbar]
        · refine Finset.sum_congr rfl fun uA _ => ?_
          rw [Fintype.sum_prod_type]; simp
        · intro x' _ hx'; simp [hx']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) =>
          if p.1.1 = xbar then (Φ_d d).ofLp p else 0)‖ = Real.sqrt (qXbar_fn d xbar) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne']
    · exact hnorm_Φ_d d
  have hnorm_Φ_dy : ∀ d ybar, ‖Φ_dy d ybar‖ = 1 := fun d ybar => by
    dsimp only [Φ_dy]
    split_ifs with hy
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      have hsq : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) =>
          if p.2.1 = ybar then (Φ_d d).ofLp p else 0)‖ ^ 2 = qYbar_fn d ybar := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun uA _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ybar]
        · simp
        · intro y' _ hy'; simp [hy']
        · intro h; exact absurd (Finset.mem_univ _) h
      have h1 : ‖WithLp.toLp 2 (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) ×
          (Ybar × (BobReg P.dir q ιB × Bbar)) =>
          if p.2.1 = ybar then (Φ_d d).ofLp p else 0)‖ = Real.sqrt (qYbar_fn d ybar) := by
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr hy).ne']
    · exact hnorm_Φ_d d
  have hρB_dm : ∀ d xbar, IsDensityMatrix (ρB d xbar) :=
    fun d xbar => (isDensityMatrix_pureState (hnorm_Φ_dx d xbar)).partialTraceLeft
  have hρA_dm : ∀ d ybar, IsDensityMatrix (ρA d ybar) :=
    fun d ybar => (isDensityMatrix_pureState (hnorm_Φ_dy d ybar)).partialTraceRight
  have hρB_block : ∀ d xbar,
      ((pD d).toReal * (qXbar d xbar).toReal) • ρB d xbar =
        if WC d then
          (pC)⁻¹ • Matrix.of fun q₁ q₂ =>
            ∑ uA : AliceReg P.dir q ιA × Abar,
              Ψ_amp d xbar q₁.1 uA q₁.2 * star (Ψ_amp d xbar q₂.1 uA q₂.2)
        else 0 := by
    intro d xbar
    ext q₁ q₂
    simp only [Matrix.smul_apply, hpD_toReal, pD_fn, qXbar, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hqXbar_nn d xbar)]
    by_cases hwc : WC d
    · simp only [hwc, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
      by_cases hm : 0 < massD d
      · by_cases hx : 0 < qXbar_fn d xbar
        · simp only [ρB, partialTraceLeft_apply, pureState_apply, Φ_dx, hx, ↓reduceIte,
            PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single xbar]
          · simp only [↓reduceIte, Φ_d, hm, PiLp.smul_apply, smul_eq_mul, map_mul,
              Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun uA _ => ?_
            have hsc : (massD d / pC * qXbar_fn d xbar) *
                ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) = pC⁻¹ := by
              have hs1 := (Real.sqrt_pos.mpr hx).ne'
              have hs2 := (Real.sqrt_pos.mpr hm).ne'
              calc (massD d / pC * qXbar_fn d xbar) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹)
                  = ((Real.sqrt (massD d) * Real.sqrt (massD d)) / pC *
                      (Real.sqrt (qXbar_fn d xbar) * Real.sqrt (qXbar_fn d xbar))) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) := by
                    rw [Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hx.le]
                _ = pC⁻¹ := by field_simp [hs1, hs2, hpC.ne']
            rw [← Complex.star_def]
            calc ((massD d / pC * qXbar_fn d xbar : ℝ) : ℂ) *
                  (((Real.sqrt (qXbar_fn d xbar))⁻¹ : ℝ) *
                    (((Real.sqrt (massD d))⁻¹ : ℝ) * Ψ_amp d xbar q₁.1 uA q₁.2) *
                  (((Real.sqrt (qXbar_fn d xbar))⁻¹ : ℝ) *
                    (((Real.sqrt (massD d))⁻¹ : ℝ) * star (Ψ_amp d xbar q₂.1 uA q₂.2))))
                = (((massD d / pC * qXbar_fn d xbar) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qXbar_fn d xbar))⁻¹ * (Real.sqrt (massD d))⁻¹) : ℝ) : ℂ) *
                  (Ψ_amp d xbar q₁.1 uA q₁.2 * star (Ψ_amp d xbar q₂.1 uA q₂.2)) := by
                  push_cast; ring
              _ = (pC⁻¹ : ℝ) * (Ψ_amp d xbar q₁.1 uA q₁.2 * star (Ψ_amp d xbar q₂.1 uA q₂.2)) := by
                  rw [hsc]
          · intro x' _ hx'; simp [hx']
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hx0 : qXbar_fn d xbar = 0 := le_antisymm (not_lt.mp hx) (hqXbar_nn d xbar)
          rw [hx0, mul_zero, Complex.ofReal_zero, zero_mul]
          symm
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uA _ => ?_)
          have h0 : ‖(Φ_d d).ofLp ((xbar, uA), q₁)‖ ^ 2 = 0 := by
            have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hx0
              uA (Finset.mem_univ _)
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 q₁.1 (Finset.mem_univ _)
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
              q₁.2 (Finset.mem_univ _)
          have hval : (Φ_d d).ofLp ((xbar, uA), q₁) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          simp only [Φ_d, hm, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
            Complex.ofReal_eq_zero, inv_eq_zero] at hval
          have hamp : Ψ_amp d xbar q₁.1 uA q₁.2 = 0 :=
            hval.resolve_left (Real.sqrt_pos.mpr hm).ne'
          rw [hamp, zero_mul]
      · have hm0 : massD d = 0 := le_antisymm (not_lt.mp hm) (hmassD_nn d)
        rw [hm0, zero_div, zero_mul, Complex.ofReal_zero, zero_mul]
        symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uA _ => ?_)
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hm0 xbar (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1
          q₁.1 (Finset.mem_univ _)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 uA (Finset.mem_univ _)
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3
          q₁.2 (Finset.mem_univ _)
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h4), zero_mul]
    · simp [hwc]
  have hρA_block : ∀ d ybar,
      ((pD d).toReal * (qYbar d ybar).toReal) • ρA d ybar =
        if WC d then
          (pC)⁻¹ • Matrix.of fun p₁ p₂ =>
            ∑ uB : BobReg P.dir q ιB × Bbar,
              Ψ_amp d p₁.1 ybar p₁.2 uB * star (Ψ_amp d p₂.1 ybar p₂.2 uB)
        else 0 := by
    intro d ybar
    ext p₁ p₂
    simp only [Matrix.smul_apply, hpD_toReal, pD_fn, qYbar, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (hqYbar_nn d ybar)]
    by_cases hwc : WC d
    · simp only [hwc, ↓reduceIte, Matrix.smul_apply, Matrix.of_apply, Complex.real_smul]
      by_cases hm : 0 < massD d
      · by_cases hy : 0 < qYbar_fn d ybar
        · simp only [ρA, partialTraceRight_apply, pureState_apply, Φ_dy, hy, ↓reduceIte,
            PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single ybar]
          · simp only [↓reduceIte, Φ_d, hm, PiLp.smul_apply, smul_eq_mul, map_mul,
              Complex.conj_ofReal, Finset.mul_sum]
            refine Finset.sum_congr rfl fun uB _ => ?_
            have hsc : (massD d / pC * qYbar_fn d ybar) *
                ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) = pC⁻¹ := by
              have hs1 := (Real.sqrt_pos.mpr hy).ne'
              have hs2 := (Real.sqrt_pos.mpr hm).ne'
              calc (massD d / pC * qYbar_fn d ybar) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹)
                  = ((Real.sqrt (massD d) * Real.sqrt (massD d)) / pC *
                      (Real.sqrt (qYbar_fn d ybar) * Real.sqrt (qYbar_fn d ybar))) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) := by
                    rw [Real.mul_self_sqrt hm.le, Real.mul_self_sqrt hy.le]
                _ = pC⁻¹ := by field_simp [hs1, hs2, hpC.ne']
            rw [← Complex.star_def]
            calc ((massD d / pC * qYbar_fn d ybar : ℝ) : ℂ) *
                  (((Real.sqrt (qYbar_fn d ybar))⁻¹ : ℝ) *
                    (((Real.sqrt (massD d))⁻¹ : ℝ) * Ψ_amp d p₁.1 ybar p₁.2 uB) *
                  (((Real.sqrt (qYbar_fn d ybar))⁻¹ : ℝ) *
                    (((Real.sqrt (massD d))⁻¹ : ℝ) * star (Ψ_amp d p₂.1 ybar p₂.2 uB))))
                = (((massD d / pC * qYbar_fn d ybar) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) *
                    ((Real.sqrt (qYbar_fn d ybar))⁻¹ * (Real.sqrt (massD d))⁻¹) : ℝ) : ℂ) *
                  (Ψ_amp d p₁.1 ybar p₁.2 uB * star (Ψ_amp d p₂.1 ybar p₂.2 uB)) := by
                  push_cast; ring
              _ = (pC⁻¹ : ℝ) * (Ψ_amp d p₁.1 ybar p₁.2 uB * star (Ψ_amp d p₂.1 ybar p₂.2 uB)) := by
                  rw [hsc]
          · intro y' _ hy'; simp [hy']
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hy0 : qYbar_fn d ybar = 0 := le_antisymm (not_lt.mp hy) (hqYbar_nn d ybar)
          rw [hy0, mul_zero, Complex.ofReal_zero, zero_mul]
          symm
          refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uB _ => ?_)
          have h0 : ‖(Φ_d d).ofLp (p₁, (ybar, uB))‖ ^ 2 = 0 := by
            have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hy0
              p₁.1 (Finset.mem_univ _)
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1 p₁.2 (Finset.mem_univ _)
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h2
              uB (Finset.mem_univ _)
          have hval : (Φ_d d).ofLp (p₁, (ybar, uB)) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
          simp only [Φ_d, hm, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
            Complex.ofReal_eq_zero, inv_eq_zero] at hval
          have hamp : Ψ_amp d p₁.1 ybar p₁.2 uB = 0 :=
            hval.resolve_left (Real.sqrt_pos.mpr hm).ne'
          rw [hamp, zero_mul]
      · have hm0 : massD d = 0 := le_antisymm (not_lt.mp hm) (hmassD_nn d)
        rw [hm0, zero_div, zero_mul, Complex.ofReal_zero, zero_mul]
        symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun uB _ => ?_)
        have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hm0 p₁.1 (Finset.mem_univ _)
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1
          ybar (Finset.mem_univ _)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 p₁.2 (Finset.mem_univ _)
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3
          uB (Finset.mem_univ _)
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp h4), zero_mul]
    · simp [hwc]
  -- Bob-side domination -> `hbound_B`.
  obtain ⟨σB, hσB_dm, hσB_le⟩ := protocol_bobFinal_domination P pY_n
  let eB_sys : (YC × BC) × (Ybar × (BobReg P.dir q ιB × Bbar)) ≃
      (Fin n → Y) × (BobReg P.dir q ιB × (Fin n → B)) :=
    { toFun := fun ⟨⟨yC, bC⟩, ⟨ybar, rB, bbar⟩⟩ =>
        (sY.symm (yC, ybar), (rB, sB.symm (bC, bbar)))
      invFun := fun ⟨y, rB, b⟩ =>
        (((sY y).1, (sB b).1), ((sY y).2, rB, (sB b).2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  let σB_slice (ycbc : YC × BC) :
      Matrix (Ybar × (BobReg P.dir q ιB × Bbar)) (Ybar × (BobReg P.dir q ιB × Bbar)) ℂ :=
    σB.submatrix (fun q => eB_sys (ycbc, q)) (fun q => eB_sys (ycbc, q))
  have hσB_slice_psd : ∀ ycbc, (σB_slice ycbc).PosSemidef :=
    fun ycbc => hσB_dm.posSemidef.submatrix _
  have hσB_slice_tr : ∑ ycbc : YC × BC, (σB_slice ycbc).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, σB_slice, Matrix.submatrix_apply]
    rw [← Fintype.sum_prod_type', eB_sys.sum_comp (fun p => σB p p)]
    exact hσB_dm.trace_eq_one
  have hdom_B : ∀ (d : D) (xbar : Xbar),
      ((pD d).toReal * (qXbar d xbar).toReal) • ρB d xbar ≤
        (((4 : ℝ) ^ aliceToBobCount P.dir q) / pC * (pXC d.1).toReal * (pXbar xbar).toReal) •
          σB_slice (d.2.1, d.2.2.2) := by
    intro d xbar
    rw [hρB_block d xbar]
    split_ifs with hwc
    · let x := sX.symm (d.1, xbar)
      have h1 : Matrix.of (fun q₁ q₂ : Ybar × (BobReg P.dir q ιB × Bbar) =>
            ∑ uA : AliceReg P.dir q ιA × Abar,
              Ψ_amp d xbar q₁.1 uA q₁.2 * star (Ψ_amp d xbar q₂.1 uA q₂.2)) ≤
          (pX_n x).toReal •
            (partialTraceLeft (pureState (WithLp.toLp 2
              (fun p : (AliceReg P.dir q ιA × (Fin n → A)) ×
                  ((Fin n → Y) × (BobReg P.dir q ιB × (Fin n → B))) =>
                ((Real.sqrt (pY_n p.2.1).toReal : ℝ) : ℂ) * dil x p.2.1 p.1 p.2.2)))).submatrix
              (fun q => eB_sys ((d.2.1, d.2.2.2), q)) (fun q => eB_sys ((d.2.1, d.2.2.2), q)) := by
        rw [Matrix.le_iff]
        let f_slice (aC' : AC) :
            Matrix (Ybar × (BobReg P.dir q ιB × Bbar)) (Ybar × (BobReg P.dir q ιB × Bbar)) ℂ :=
          Matrix.of fun q₁ q₂ =>
            ∑ uA : AliceReg P.dir q ιA × Abar,
              Ψ_amp (d.1, d.2.1, aC', d.2.2.2) xbar q₁.1 uA q₁.2 *
                star (Ψ_amp (d.1, d.2.1, aC', d.2.2.2) xbar q₂.1 uA q₂.2)
        have hf_psd : ∀ aC', (f_slice aC').PosSemidef := fun aC' => by
          have heq : f_slice aC' = partialTraceLeft (pureState (WithLp.toLp 2
              (fun p : (AliceReg P.dir q ιA × Abar) × (Ybar × (BobReg P.dir q ιB × Bbar)) =>
                Ψ_amp (d.1, d.2.1, aC', d.2.2.2) xbar p.2.1 p.1 p.2.2))) := by
            ext q₁ q₂; simp [f_slice, partialTraceLeft_apply, pureState_apply]
          rw [heq]
          exact posSemidef_partialTraceLeft (posSemidef_pureState _)
        have hsum_eq : (pX_n x).toReal •
            (partialTraceLeft (pureState (WithLp.toLp 2
              (fun p : (AliceReg P.dir q ιA × (Fin n → A)) ×
                  ((Fin n → Y) × (BobReg P.dir q ιB × (Fin n → B))) =>
                ((Real.sqrt (pY_n p.2.1).toReal : ℝ) : ℂ) * dil x p.2.1 p.1 p.2.2)))).submatrix
              (fun q => eB_sys ((d.2.1, d.2.2.2), q)) (fun q => eB_sys ((d.2.1, d.2.2.2), q)) =
            ∑ aC' : AC, f_slice aC' := by
          ext q₁ q₂
          simp only [Matrix.smul_apply, Matrix.submatrix_apply, partialTraceLeft_apply,
            pureState_apply, Complex.real_smul, Matrix.sum_apply, f_slice, Matrix.of_apply]
          rw [Fintype.sum_prod_type]
          conv_lhs =>
            arg 2; arg 2; ext rA
            rw [← sA.symm.sum_comp, Fintype.sum_prod_type]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun aC' _ => ?_
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rA _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun abar _ => ?_
          simp only [Ψ_amp, eB_sys, Equiv.coe_fn_mk, star_mul', Complex.star_def,
            Complex.conj_ofReal, x]
          have hsq : ∀ y₁ y₂ : Fin n → Y,
              ((pX_n x).toReal : ℂ) *
                (((Real.sqrt (pY_n y₁).toReal : ℝ) : ℂ) *
                  ((Real.sqrt (pY_n y₂).toReal : ℝ) : ℂ)) =
              ((Real.sqrt ((pX_n x).toReal * (pY_n y₁).toReal) : ℝ) : ℂ) *
                ((Real.sqrt ((pX_n x).toReal * (pY_n y₂).toReal) : ℝ) : ℂ) := fun y₁ y₂ => by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
            calc (pX_n x).toReal * (Real.sqrt (pY_n y₁).toReal * Real.sqrt (pY_n y₂).toReal)
                = (Real.sqrt (pX_n x).toReal * Real.sqrt (pX_n x).toReal) *
                    (Real.sqrt (pY_n y₁).toReal * Real.sqrt (pY_n y₂).toReal) := by
                  rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
              _ = _ := by ring
          calc ((pX_n x).toReal : ℂ) *
                (((Real.sqrt (pY_n (sY.symm (d.2.1, q₁.1))).toReal : ℝ) : ℂ) *
                  dil x (sY.symm (d.2.1, q₁.1)) (rA, sA.symm (aC', abar))
                    (q₁.2.1, sB.symm (d.2.2.2, q₁.2.2)) *
                (((Real.sqrt (pY_n (sY.symm (d.2.1, q₂.1))).toReal : ℝ) : ℂ) *
                  star (dil x (sY.symm (d.2.1, q₂.1)) (rA, sA.symm (aC', abar))
                    (q₂.2.1, sB.symm (d.2.2.2, q₂.2.2)))))
              = (((pX_n x).toReal : ℂ) *
                  (((Real.sqrt (pY_n (sY.symm (d.2.1, q₁.1))).toReal : ℝ) : ℂ) *
                    ((Real.sqrt (pY_n (sY.symm (d.2.1, q₂.1))).toReal : ℝ) : ℂ))) *
                (dil x (sY.symm (d.2.1, q₁.1)) (rA, sA.symm (aC', abar))
                    (q₁.2.1, sB.symm (d.2.2.2, q₁.2.2)) *
                  star (dil x (sY.symm (d.2.1, q₂.1)) (rA, sA.symm (aC', abar))
                    (q₂.2.1, sB.symm (d.2.2.2, q₂.2.2)))) := by ring
            _ = _ := by
              rw [hsq, ← Complex.star_def]
              simp only [mul_comm (pX_n _).toReal, x]
              ring
        rw [hsum_eq]
        have hdiff : (∑ aC' : AC, f_slice aC') - f_slice d.2.2.1 =
            ∑ aC' ∈ Finset.univ.erase d.2.2.1, f_slice aC' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.2.2.1), add_sub_cancel_left]
        rw [hdiff]
        exact Matrix.nonneg_iff_posSemidef.mp
          (Finset.sum_nonneg fun aC' _ => Matrix.nonneg_iff_posSemidef.mpr (hf_psd aC'))
      have h2 := hσB_le x
      have h2_sub : (partialTraceLeft (pureState (WithLp.toLp 2
            (fun p : (AliceReg P.dir q ιA × (Fin n → A)) ×
                ((Fin n → Y) × (BobReg P.dir q ιB × (Fin n → B))) =>
              ((Real.sqrt (pY_n p.2.1).toReal : ℝ) : ℂ) * dil x p.2.1 p.1 p.2.2)))).submatrix
            (fun q => eB_sys ((d.2.1, d.2.2.2), q)) (fun q => eB_sys ((d.2.1, d.2.2.2), q)) ≤
          ((4 : ℝ) ^ aliceToBobCount P.dir q) • σB_slice (d.2.1, d.2.2.2) := by
        rw [Matrix.le_iff] at h2 ⊢
        exact h2.submatrix _
      have h3 : (pC)⁻¹ • Matrix.of (fun q₁ q₂ : Ybar × (BobReg P.dir q ιB × Bbar) =>
            ∑ uA : AliceReg P.dir q ιA × Abar,
              Ψ_amp d xbar q₁.1 uA q₁.2 * star (Ψ_amp d xbar q₂.1 uA q₂.2)) ≤
          (pC)⁻¹ • ((pX_n x).toReal •
            (((4 : ℝ) ^ aliceToBobCount P.dir q) • σB_slice (d.2.1, d.2.2.2))) := by
        have hmid := h1.trans (by
          rw [Matrix.le_iff] at h2_sub ⊢
          rw [← smul_sub]
          exact h2_sub.smul ENNReal.toReal_nonneg)
        rw [Matrix.le_iff] at hmid ⊢
        rw [← smul_sub]
        exact hmid.smul (inv_nonneg.mpr hpC.le)
      refine h3.trans_eq ?_
      rw [smul_smul, smul_smul, hpX_split d.1 xbar, ENNReal.toReal_mul]
      congr 1; ring
    · exact Matrix.nonneg_iff_posSemidef.mpr ((hσB_slice_psd _).smul (by positivity))
  have hbound_B := cq_domination_sum_relativeEntropy_le pXC pX pD qXbar ρB hρB_dm
    σB_slice hσB_slice_psd hσB_slice_tr hpC
    (by positivity : (0 : ℝ) < (4 : ℝ) ^ aliceToBobCount P.dir q) hdom_B
  -- Alice-side domination -> `hbound_A`.
  obtain ⟨σA, hσA_dm, hσA_le⟩ := protocol_aliceFinal_domination P pX_n
  let eD_swap : D ≃ YC × XC × BC × AC :=
    { toFun := fun ⟨xC, yC, aC, bC⟩ => (yC, xC, bC, aC)
      invFun := fun ⟨yC, xC, bC, aC⟩ => (xC, yC, aC, bC)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  let eA_sys : (XC × AC) × (Xbar × (AliceReg P.dir q ιA × Abar)) ≃
      (Fin n → X) × (AliceReg P.dir q ιA × (Fin n → A)) :=
    { toFun := fun ⟨⟨xC, aC⟩, ⟨xbar, rA, abar⟩⟩ =>
        (sX.symm (xC, xbar), (rA, sA.symm (aC, abar)))
      invFun := fun ⟨x, rA, a⟩ =>
        (((sX x).1, (sA a).1), ((sX x).2, rA, (sA a).2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by simp
      right_inv := fun ⟨_, _, _⟩ => by simp }
  let σA_slice (xcac : XC × AC) :
      Matrix (Xbar × (AliceReg P.dir q ιA × Abar)) (Xbar × (AliceReg P.dir q ιA × Abar)) ℂ :=
    σA.submatrix (fun p => eA_sys (xcac, p)) (fun p => eA_sys (xcac, p))
  have hσA_slice_psd : ∀ xcac, (σA_slice xcac).PosSemidef :=
    fun xcac => hσA_dm.posSemidef.submatrix _
  have hσA_slice_tr : ∑ xcac : XC × AC, (σA_slice xcac).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, σA_slice, Matrix.submatrix_apply]
    rw [← Fintype.sum_prod_type', eA_sys.sum_comp (fun p => σA p p)]
    exact hσA_dm.trace_eq_one
  have hdom_A : ∀ (ds : YC × XC × BC × AC) (ybar : Ybar),
      (((pD.map eD_swap) ds).toReal * (qYbar (eD_swap.symm ds) ybar).toReal) •
          ρA (eD_swap.symm ds) ybar ≤
        (((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) / pC *
          (pYC ds.1).toReal * (pYbar ybar).toReal) • σA_slice (ds.2.1, ds.2.2.2) := by
    intro ds ybar
    rw [Probability.PMF.map_equiv_apply]
    set d := eD_swap.symm ds
    rw [hρA_block d ybar]
    split_ifs with hwc
    · let y := sY.symm (d.2.1, ybar)
      have h1 : Matrix.of (fun p₁ p₂ : Xbar × (AliceReg P.dir q ιA × Abar) =>
            ∑ uB : BobReg P.dir q ιB × Bbar,
              Ψ_amp d p₁.1 ybar p₁.2 uB * star (Ψ_amp d p₂.1 ybar p₂.2 uB)) ≤
          (pY_n y).toReal •
            (partialTraceRight (pureState (WithLp.toLp 2
              (fun p : ((Fin n → X) × (AliceReg P.dir q ιA × (Fin n → A))) ×
                  (BobReg P.dir q ιB × (Fin n → B)) =>
                ((Real.sqrt (pX_n p.1.1).toReal : ℝ) : ℂ) * dil p.1.1 y p.1.2 p.2)))).submatrix
              (fun p => eA_sys ((d.1, d.2.2.1), p)) (fun p => eA_sys ((d.1, d.2.2.1), p)) := by
        rw [Matrix.le_iff]
        let f_slice (bC' : BC) :
            Matrix (Xbar × (AliceReg P.dir q ιA × Abar)) (Xbar × (AliceReg P.dir q ιA × Abar)) ℂ :=
          Matrix.of fun p₁ p₂ =>
            ∑ uB : BobReg P.dir q ιB × Bbar,
              Ψ_amp (d.1, d.2.1, d.2.2.1, bC') p₁.1 ybar p₁.2 uB *
                star (Ψ_amp (d.1, d.2.1, d.2.2.1, bC') p₂.1 ybar p₂.2 uB)
        have hf_psd : ∀ bC', (f_slice bC').PosSemidef := fun bC' => by
          have heq : f_slice bC' = partialTraceRight (pureState (WithLp.toLp 2
              (fun p : (Xbar × (AliceReg P.dir q ιA × Abar)) × (BobReg P.dir q ιB × Bbar) =>
                Ψ_amp (d.1, d.2.1, d.2.2.1, bC') p.1.1 ybar p.1.2 p.2))) := by
            ext p₁ p₂; simp [f_slice, partialTraceRight_apply, pureState_apply]
          rw [heq]
          exact posSemidef_partialTraceRight (posSemidef_pureState _)
        have hsum_eq : (pY_n y).toReal •
            (partialTraceRight (pureState (WithLp.toLp 2
              (fun p : ((Fin n → X) × (AliceReg P.dir q ιA × (Fin n → A))) ×
                  (BobReg P.dir q ιB × (Fin n → B)) =>
                ((Real.sqrt (pX_n p.1.1).toReal : ℝ) : ℂ) * dil p.1.1 y p.1.2 p.2)))).submatrix
              (fun p => eA_sys ((d.1, d.2.2.1), p)) (fun p => eA_sys ((d.1, d.2.2.1), p)) =
            ∑ bC' : BC, f_slice bC' := by
          ext p₁ p₂
          simp only [Matrix.smul_apply, Matrix.submatrix_apply, partialTraceRight_apply,
            pureState_apply, Complex.real_smul, Matrix.sum_apply, f_slice, Matrix.of_apply]
          rw [Fintype.sum_prod_type]
          conv_lhs =>
            arg 2; arg 2; ext rB
            rw [← sB.symm.sum_comp, Fintype.sum_prod_type]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun bC' _ => ?_
          conv_rhs => rw [Fintype.sum_prod_type]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun rB _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun bbar _ => ?_
          simp only [Ψ_amp, eA_sys, Equiv.coe_fn_mk, star_mul', Complex.star_def,
            Complex.conj_ofReal, y]
          have hsq : ∀ x₁ x₂ : Fin n → X,
              ((pY_n y).toReal : ℂ) *
                (((Real.sqrt (pX_n x₁).toReal : ℝ) : ℂ) *
                  ((Real.sqrt (pX_n x₂).toReal : ℝ) : ℂ)) =
              ((Real.sqrt ((pX_n x₁).toReal * (pY_n y).toReal) : ℝ) : ℂ) *
                ((Real.sqrt ((pX_n x₂).toReal * (pY_n y).toReal) : ℝ) : ℂ) := fun x₁ x₂ => by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            congr 1
            rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg]
            calc (pY_n y).toReal * (Real.sqrt (pX_n x₁).toReal * Real.sqrt (pX_n x₂).toReal)
                = (Real.sqrt (pY_n y).toReal * Real.sqrt (pY_n y).toReal) *
                    (Real.sqrt (pX_n x₁).toReal * Real.sqrt (pX_n x₂).toReal) := by
                  rw [Real.mul_self_sqrt ENNReal.toReal_nonneg]
              _ = _ := by ring
          calc ((pY_n y).toReal : ℂ) *
                (((Real.sqrt (pX_n (sX.symm (d.1, p₁.1))).toReal : ℝ) : ℂ) *
                  dil (sX.symm (d.1, p₁.1)) y
                    (p₁.2.1, sA.symm (d.2.2.1, p₁.2.2))
                    (rB, sB.symm (bC', bbar)) *
                (((Real.sqrt (pX_n (sX.symm (d.1, p₂.1))).toReal : ℝ) : ℂ) *
                  star (dil (sX.symm (d.1, p₂.1)) y
                    (p₂.2.1, sA.symm (d.2.2.1, p₂.2.2))
                    (rB, sB.symm (bC', bbar)))))
              = (((pY_n y).toReal : ℂ) *
                  (((Real.sqrt (pX_n (sX.symm (d.1, p₁.1))).toReal : ℝ) : ℂ) *
                    ((Real.sqrt (pX_n (sX.symm (d.1, p₂.1))).toReal : ℝ) : ℂ))) *
                (dil (sX.symm (d.1, p₁.1)) y
                    (p₁.2.1, sA.symm (d.2.2.1, p₁.2.2))
                    (rB, sB.symm (bC', bbar)) *
                  star (dil (sX.symm (d.1, p₂.1)) y
                    (p₂.2.1, sA.symm (d.2.2.1, p₂.2.2))
                    (rB, sB.symm (bC', bbar)))) := by ring
            _ = _ := by
              rw [hsq, ← Complex.star_def]
              simp only [mul_comm (pX_n _).toReal, y]
              ring
        rw [hsum_eq]
        have hdiff : (∑ bC' : BC, f_slice bC') - f_slice d.2.2.2 =
            ∑ bC' ∈ Finset.univ.erase d.2.2.2, f_slice bC' := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d.2.2.2), add_sub_cancel_left]
        rw [hdiff]
        exact Matrix.nonneg_iff_posSemidef.mp
          (Finset.sum_nonneg fun bC' _ => Matrix.nonneg_iff_posSemidef.mpr (hf_psd bC'))
      have h2 := hσA_le y
      have h2_sub : (partialTraceRight (pureState (WithLp.toLp 2
            (fun p : ((Fin n → X) × (AliceReg P.dir q ιA × (Fin n → A))) ×
                (BobReg P.dir q ιB × (Fin n → B)) =>
              ((Real.sqrt (pX_n p.1.1).toReal : ℝ) : ℂ) * dil p.1.1 y p.1.2 p.2)))).submatrix
            (fun p => eA_sys ((d.1, d.2.2.1), p)) (fun p => eA_sys ((d.1, d.2.2.1), p)) ≤
          ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σA_slice (d.1, d.2.2.1) := by
        rw [Matrix.le_iff] at h2 ⊢
        exact h2.submatrix _
      have h3 : (pC)⁻¹ • Matrix.of (fun p₁ p₂ : Xbar × (AliceReg P.dir q ιA × Abar) =>
            ∑ uB : BobReg P.dir q ιB × Bbar,
              Ψ_amp d p₁.1 ybar p₁.2 uB * star (Ψ_amp d p₂.1 ybar p₂.2 uB)) ≤
          (pC)⁻¹ • ((pY_n y).toReal •
            (((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) • σA_slice (d.1, d.2.2.1))) := by
        have hmid := h1.trans (by
          rw [Matrix.le_iff] at h2_sub ⊢
          rw [← smul_sub]
          exact h2_sub.smul ENNReal.toReal_nonneg)
        rw [Matrix.le_iff] at hmid ⊢
        rw [← smul_sub]
        exact hmid.smul (inv_nonneg.mpr hpC.le)
      refine h3.trans_eq ?_
      rw [smul_smul, smul_smul, hpY_split d.2.1 ybar, ENNReal.toReal_mul]
      have hd1 : d.2.1 = ds.1 := rfl
      have hd2 : (d.1, d.2.2.1) = (ds.2.1, ds.2.2.2) := rfl
      rw [hd1, hd2]
      congr 1; ring
    · exact Matrix.nonneg_iff_posSemidef.mpr ((hσA_slice_psd _).smul (by positivity))
  have hbound_A_raw := cq_domination_sum_relativeEntropy_le pYC pY (pD.map eD_swap)
    (fun ds => qYbar (eD_swap.symm ds)) (fun ds => ρA (eD_swap.symm ds))
    (fun ds => hρA_dm (eD_swap.symm ds)) σA_slice hσA_slice_psd hσA_slice_tr hpC
    (by positivity : (0 : ℝ) < (4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) hdom_A
  have hbound_A :
      ∑ k : Fin m, ∑ d : D,
        ((pD d).toReal : WithTop ℝ) *
          relativeEntropy
            (classicalQuantumState ((qYbar d).map fun y => y k)
              (coordinateQuantumMarginal (qYbar d) (ρA d) k))
            (classicalQuantumState pY
              (fun _ => partialTraceRight (classicalQuantumState (qYbar d) (ρA d)))) ≤
        ((Real.log (1 / pC) + Real.log (Fintype.card BC : ℝ) +
          Real.log ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) : ℝ) : WithTop ℝ) := by
    refine le_trans (le_of_eq ?_) hbound_A_raw
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← eD_swap.sum_comp]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Probability.PMF.map_equiv_apply]
    simp only [Equiv.symm_apply_apply]
    convert rfl
  -- Combine Alice + Bob relative entropy sums and extract real-valued minimum coordinate `k₀`.
  let DB_top (d : D) (k : Fin m) : WithTop ℝ :=
    relativeEntropy
      (classicalQuantumState ((qXbar d).map fun x => x k)
        (coordinateQuantumMarginal (qXbar d) (ρB d) k))
      (classicalQuantumState pX
        (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d))))
  let DA_top (d : D) (k : Fin m) : WithTop ℝ :=
    relativeEntropy
      (classicalQuantumState ((qYbar d).map fun y => y k)
        (coordinateQuantumMarginal (qYbar d) (ρA d) k))
      (classicalQuantumState pY
        (fun _ => partialTraceRight (classicalQuantumState (qYbar d) (ρA d))))
  let RHS_real : ℝ :=
    2 * Real.log (1 / pC) + (C.card : ℝ) * Real.log ((Fintype.card A : ℝ) * Fintype.card B) +
      2 * Real.log 2 * (q : ℝ)
  have hRHS_eq :
      (Real.log (1 / pC) + Real.log (Fintype.card AC : ℝ) +
        Real.log ((4 : ℝ) ^ aliceToBobCount P.dir q)) +
      (Real.log (1 / pC) + Real.log (Fintype.card BC : ℝ) +
        Real.log ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q)) = RHS_real := by
    have hAC_card : (Fintype.card AC : ℝ) = (Fintype.card A : ℝ) ^ C.card := by simp [AC]
    have hBC_card : (Fintype.card BC : ℝ) = (Fintype.card B : ℝ) ^ C.card := by simp [BC]
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast; ring
    have hq_sum : (aliceToBobCount P.dir q : ℝ) +
        (aliceToBobCount (fun j => !P.dir j) q : ℝ) = (q : ℝ) := by
      exact_mod_cast aliceToBobCount_add_neg P.dir
    dsimp only [RHS_real]
    rw [hAC_card, hBC_card, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, h4,
      Real.log_mul (Nat.cast_pos.mpr Fintype.card_pos).ne' (Nat.cast_pos.mpr Fintype.card_pos).ne']
    linear_combination (2 * Real.log 2) * hq_sum
  have htotal_top :
      ∑ k : Fin m, ∑ d : D, ((pD d).toReal : WithTop ℝ) * (DB_top d k + DA_top d k) ≤
        (RHS_real : WithTop ℝ) := by
    calc ∑ k : Fin m, ∑ d : D, ((pD d).toReal : WithTop ℝ) * (DB_top d k + DA_top d k)
        = (∑ k : Fin m, ∑ d : D, ((pD d).toReal : WithTop ℝ) * DB_top d k) +
          (∑ k : Fin m, ∑ d : D, ((pD d).toReal : WithTop ℝ) * DA_top d k) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => withTop_mul_add ENNReal.toReal_nonneg _ _
      _ ≤ ((Real.log (1 / pC) + Real.log (Fintype.card AC : ℝ) +
              Real.log ((4 : ℝ) ^ aliceToBobCount P.dir q) : ℝ) : WithTop ℝ) +
          ((Real.log (1 / pC) + Real.log (Fintype.card BC : ℝ) +
              Real.log ((4 : ℝ) ^ aliceToBobCount (fun j => !P.dir j) q) : ℝ) : WithTop ℝ) :=
          add_le_add (by convert hbound_B) (by convert hbound_A)
      _ = (RHS_real : WithTop ℝ) := by rw [← WithTop.coe_add, hRHS_eq]
  let DB_r (d : D) (k : Fin m) : ℝ :=
    relativeEntropyReal
      (classicalQuantumState ((qXbar d).map fun x => x k)
        (coordinateQuantumMarginal (qXbar d) (ρB d) k))
      (classicalQuantumState pX
        (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d))))
  let DA_r (d : D) (k : Fin m) : ℝ :=
    relativeEntropyReal
      (classicalQuantumState ((qYbar d).map fun y => y k)
        (coordinateQuantumMarginal (qYbar d) (ρA d) k))
      (classicalQuantumState pY
        (fun _ => partialTraceRight (classicalQuantumState (qYbar d) (ρA d))))
  have hfin_d : ∀ d ∈ pD.support, ∀ k : Fin m,
      DB_top d k = (DB_r d k : WithTop ℝ) ∧ DA_top d k = (DA_r d k : WithTop ℝ) ∧
      ((qXbar d).map fun x => x k).support ⊆ pX.support ∧
      ((qYbar d).map fun y => y k).support ⊆ pY.support := by
    intro d hd k
    have hpD_pos : 0 < (pD d).toReal := ENNReal.toReal_pos hd (pD.apply_ne_top d)
    have hnot_top : ((pD d).toReal : WithTop ℝ) * (DB_top d k + DA_top d k) ≠ ⊤ := by
      intro htop
      have hsum_top : ∑ k' : Fin m, ∑ d' : D,
          ((pD d').toReal : WithTop ℝ) * (DB_top d' k' + DA_top d' k') = ⊤ :=
        WithTop.sum_eq_top.mpr ⟨k, Finset.mem_univ k,
          WithTop.sum_eq_top.mpr ⟨d, Finset.mem_univ d, htop⟩⟩
      rw [hsum_top] at htotal_top
      exact (WithTop.coe_ne_top (a := RHS_real)) (top_unique htotal_top)
    have hsum_ne_top : DB_top d k + DA_top d k ≠ ⊤ := fun h => by
      have hnz : ((pD d).toReal : WithTop ℝ) ≠ 0 := by exact_mod_cast hpD_pos.ne'
      exact hnot_top (by rw [h, WithTop.mul_top hnz])
    have hB_ne : DB_top d k ≠ ⊤ := fun h => hsum_ne_top (by rw [h, WithTop.top_add])
    have hA_ne : DA_top d k ≠ ⊤ := fun h => hsum_ne_top (by rw [h, WithTop.add_top])
    have hB_supp : SupportLE
        (classicalQuantumState ((qXbar d).map fun x => x k)
          (coordinateQuantumMarginal (qXbar d) (ρB d) k))
        (classicalQuantumState pX
          (fun _ => partialTraceRight (classicalQuantumState (qXbar d) (ρB d)))) := by
      by_contra hns; exact hB_ne (relativeEntropy_of_not_supportLE hns)
    have hA_supp : SupportLE
        (classicalQuantumState ((qYbar d).map fun y => y k)
          (coordinateQuantumMarginal (qYbar d) (ρA d) k))
        (classicalQuantumState pY
          (fun _ => partialTraceRight (classicalQuantumState (qYbar d) (ρA d)))) := by
      by_contra hns; exact hA_ne (relativeEntropy_of_not_supportLE hns)
    have hB_dm_c : ∀ a, IsDensityMatrix (coordinateQuantumMarginal (qXbar d) (ρB d) k a) :=
      fun a => isDensityMatrix_coordinateQuantumMarginal (qXbar d) (hρB_dm d) k a
    have hA_dm_c : ∀ b, IsDensityMatrix (coordinateQuantumMarginal (qYbar d) (ρA d) k b) :=
      fun b => isDensityMatrix_coordinateQuantumMarginal (qYbar d) (hρA_dm d) k b
    exact ⟨relativeEntropy_of_supportLE hB_supp, relativeEntropy_of_supportLE hA_supp,
      ((supportLE_classicalQuantumState_iff _ _ hB_dm_c).mp hB_supp).1,
      ((supportLE_classicalQuantumState_iff _ _ hA_dm_c).mp hA_supp).1⟩
  have hsum_real :
      ∑ k : Fin m, ∑ d : D, (pD d).toReal * (DB_r d k + DA_r d k) ≤ RHS_real := by
    rw [← WithTop.coe_le_coe]
    refine le_trans (le_of_eq ?_) htotal_top
    rw [WithTop.coe_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [WithTop.coe_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d ∈ pD.support
    · obtain ⟨hB, hA, _, _⟩ := hfin_d d hd k
      rw [hB, hA, ← WithTop.coe_add, ← WithTop.coe_mul]
    · have h0 : (pD d).toReal = 0 := by simp [(PMF.apply_eq_zero_iff _ d).mpr hd]
      simp [h0]
  obtain ⟨k₀, _, hk₀_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin m))
    (fun k => ∑ d : D, (pD d).toReal * (DB_r d k + DA_r d k)) Finset.univ_nonempty
  have hk₀_le : (m : ℝ) * (∑ d : D, (pD d).toReal * (DB_r d k₀ + DA_r d k₀)) ≤ RHS_real := by
    calc (m : ℝ) * (∑ d : D, (pD d).toReal * (DB_r d k₀ + DA_r d k₀))
        = ∑ _k : Fin m, ∑ d : D, (pD d).toReal * (DB_r d k₀ + DA_r d k₀) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin m, ∑ d : D, (pD d).toReal * (DB_r d k + DA_r d k) :=
          Finset.sum_le_sum fun k _ => hk₀_min k (Finset.mem_univ k)
      _ ≤ RHS_real := hsum_real
  -- Apply `coord_winProb_sub_quantumValue_le_sqrt_two_add` at coordinate `k₀` for each `d`.
  let i₀ : Fin n := (eOut k₀).1
  have hi₀_notMem : i₀ ∉ C := (eOut k₀).2
  have hDB_nn : ∀ d ∈ pD.support, 0 ≤ DB_r d k₀ := fun d hd => by
    obtain ⟨hB_eq, _, _, _⟩ := hfin_d d hd k₀
    have hnn := relativeEntropy_nonneg
      (isDensityMatrix_classicalQuantumState ((qXbar d).map fun x => x k₀)
        (fun a => isDensityMatrix_coordinateQuantumMarginal (qXbar d) (hρB_dm d) k₀ a))
      (isDensityMatrix_classicalQuantumState pX fun _ =>
        (isDensityMatrix_classicalQuantumState (qXbar d) (hρB_dm d)).partialTraceRight)
    rw [show relativeEntropy _ _ = DB_top d k₀ from rfl, hB_eq] at hnn
    exact WithTop.coe_le_coe.mp hnn
  have hDA_nn : ∀ d ∈ pD.support, 0 ≤ DA_r d k₀ := fun d hd => by
    obtain ⟨_, hA_eq, _, _⟩ := hfin_d d hd k₀
    have hnn := relativeEntropy_nonneg
      (isDensityMatrix_classicalQuantumState ((qYbar d).map fun y => y k₀)
        (fun b => isDensityMatrix_coordinateQuantumMarginal (qYbar d) (hρA_dm d) k₀ b))
      (isDensityMatrix_classicalQuantumState pY fun _ =>
        (isDensityMatrix_classicalQuantumState (qYbar d) (hρA_dm d)).partialTraceRight)
    rw [show relativeEntropy _ _ = DA_top d k₀ from rfl, hA_eq] at hnn
    exact WithTop.coe_le_coe.mp hnn
  have hsingle_d : ∀ d ∈ pD.support,
      (∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
          ∑ uB : BobReg P.dir q ιB × Bbar,
          if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
            ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
          else 0) - G.quantumValue ≤
        Real.sqrt (2 * (DB_r d k₀ + DA_r d k₀)) := by
    intro d hd
    obtain ⟨_, _, hsuppX, hsuppY⟩ := hfin_d d hd k₀
    have hstep := coord_winProb_sub_quantumValue_le_sqrt_two_add G pX pY hG k₀
      (fun uA : AliceReg P.dir q ιA × Abar => uA.2 k₀)
      (fun uB : BobReg P.dir q ιB × Bbar => uB.2 k₀)
      (Φ_d d) (hnorm_Φ_d d)
      (qXbar d) (fun xbar => by
        simp only [qXbar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqXbar_nn d xbar), qXbar_fn]
        convert rfl)
      (qYbar d) (fun ybar => by
        simp only [qYbar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqYbar_nn d ybar), qYbar_fn]
        convert rfl)
      (ρB d) (hρB_dm d) (fun xbar => by
        simp only [ρB, Φ_dx, qXbar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqXbar_nn d xbar)]
        congr 2)
      (ρA d) (hρA_dm d) (fun ybar => by
        simp only [ρA, Φ_dy, qYbar, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hqYbar_nn d ybar)]
        congr 2)
      hsuppX hsuppY
    dsimp only at hstep
    have hstep' := hstep (by have h := hDB_nn d hd; dsimp only [DB_r] at h; convert h)
      (by have h := hDA_nn d hd; dsimp only [DA_r] at h; convert h)
    dsimp only [DB_r, DA_r]
    convert hstep'
  -- Express `winProbOn P G (insert i₀ C)` via the conditioned states `Φ_d`.
  have hwin_insert :
      winProbOn P G (insert i₀ C) =
        pC * ∑ d : D, (pD d).toReal *
          ∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
            ∑ uB : BobReg P.dir q ιB × Bbar,
            if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
              ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
            else 0 := by
    have hterm_d : ∀ d : D,
        pC * ((pD d).toReal *
          ∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
            ∑ uB : BobReg P.dir q ιB × Bbar,
            if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
              ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2
            else 0) =
        if WC d then
          ∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
            ∑ uB : BobReg P.dir q ιB × Bbar,
            if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
              ‖Ψ_amp d xbar ybar uA uB‖ ^ 2
            else 0
        else 0 := by
      intro d
      rw [hpD_toReal]
      dsimp only [pD_fn]
      split_ifs with hwc
      · by_cases hm : 0 < massD d
        · rw [← mul_assoc, mul_div_cancel₀ _ hpC.ne', Finset.mul_sum]
          refine Finset.sum_congr rfl fun xbar _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ybar _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun uA _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun uB _ => ?_
          split_ifs with hacc
          · simp only [Φ_d, hm, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, norm_mul, mul_pow,
              Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt hm.le]
            rw [← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
          · simp
        · have hm0 : massD d = 0 := le_antisymm (not_lt.mp hm) (hmassD_nn d)
          rw [hm0, zero_div, zero_mul, mul_zero]
          symm
          refine Finset.sum_eq_zero fun xbar _ => Finset.sum_eq_zero fun ybar _ =>
            Finset.sum_eq_zero fun uA _ => Finset.sum_eq_zero fun uB _ => ?_
          split_ifs
          · have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hm0 xbar (Finset.mem_univ _)
            have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h1
              ybar (Finset.mem_univ _)
            have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp h2 uA (Finset.mem_univ _)
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp h3
              uB (Finset.mem_univ _)
          · rfl
      · simp
    rw [Finset.mul_sum]
    simp_rw [hterm_d]
    rw [winProbOn_eq_sum]
    rw [← sX.symm.sum_comp, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext xC; arg 2; ext xbar
      rw [← sY.symm.sum_comp, Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext xC; arg 2; ext xbar; arg 2; ext yC; arg 2; ext ybar
      rw [← sA.symm.sum_comp, Fintype.sum_prod_type]
      arg 2; arg 2; ext aC; arg 2; ext abar
      rw [← sB.symm.sum_comp, Fintype.sum_prod_type]
    have hacc_ins : ∀ (xC : XC) (xbar : Xbar) (yC : YC) (ybar : Ybar)
        (aC : AC) (abar : Abar) (bC : BC) (bbar : Bbar),
        (∀ j ∈ insert i₀ C, G.accepts (sX.symm (xC, xbar) j)
          (sY.symm (yC, ybar) j)
          (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)) ↔
        (WC (xC, yC, aC, bC) ∧ G.accepts (xbar k₀) (ybar k₀) (abar k₀) (bbar k₀)) := by
      intro xC xbar yC ybar aC abar bC bbar
      constructor
      · intro h
        refine ⟨fun j => ?_, ?_⟩
        · have hj := h j.1 (Finset.mem_insert_of_mem j.2)
          simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, j.2] using hj
        · have hi := h i₀ (Finset.mem_insert_self i₀ C)
          simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, hi₀_notMem, i₀] using hi
      · rintro ⟨h1, h2⟩ j hj
        rcases Finset.mem_insert.mp hj with rfl | hjC
        · simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, hi₀_notMem, i₀] using h2
        · simpa [sX, sY, sA, sB, splitFn_symm_apply, eIdx, hjC] using h1 ⟨j, hjC⟩
    conv_rhs =>
      rw [Fintype.sum_prod_type]
      arg 2; ext xC; rw [Fintype.sum_prod_type]
      arg 2; ext yC; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun xC _ => ?_
    have hterm : ∀ xbar yC ybar,
        ((G.pow n).questions (sX.symm (xC, xbar), sY.symm (yC, ybar))).toReal *
        ∑ aC : AC, ∑ abar : Abar, ∑ bC : BC, ∑ bbar : Bbar,
          (if ∀ j ∈ insert i₀ C, G.accepts (sX.symm (xC, xbar) j)
              (sY.symm (yC, ybar) j)
              (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)
           then (P.answers (sX.symm (xC, xbar)) (sY.symm (yC, ybar))
             (sA.symm (aC, abar), sB.symm (bC, bbar))).toReal else 0) =
        ∑ aC : AC, ∑ bC : BC, if WC (xC, yC, aC, bC) then
          ∑ uA : AliceReg P.dir q ιA × Abar, ∑ uB : BobReg P.dir q ιB × Bbar,
            if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
              ‖Ψ_amp (xC, yC, aC, bC) xbar ybar uA uB‖ ^ 2 else 0 else 0 := by
      intro xbar yC ybar
      simp_rw [hacc_ins, Finset.mul_sum]
      refine Finset.sum_congr rfl fun aC _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun bC _ => ?_
      by_cases hw : WC (xC, yC, aC, bC)
      · simp only [hw, true_and, ↓reduceIte]
        conv_rhs =>
          rw [Fintype.sum_prod_type]
          arg 2; ext rA; arg 2; ext abar; rw [Fintype.sum_prod_type]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun abar _ => ?_
        conv_rhs => arg 2; ext rA; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun bbar _ => ?_
        by_cases ha : G.accepts (xbar k₀) (ybar k₀) (abar k₀) (bbar k₀)
        · simp only [ha, ↓reduceIte]
          rw [hmass_eq_ans (xC, yC, aC, bC) xbar ybar abar bbar]
        · simp [ha]
      · simp [hw]
    have hrew_lhs :
        (∑ xbar : Xbar, ∑ yC : YC, ∑ ybar : Ybar,
          ((G.pow n).questions (sX.symm (xC, xbar), sY.symm (yC, ybar))).toReal *
          ∑ aC : AC, ∑ abar : Abar, ∑ bC : BC, ∑ bbar : Bbar,
            (if ∀ j ∈ insert i₀ C, G.accepts (sX.symm (xC, xbar) j) (sY.symm (yC, ybar) j)
                (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j)
             then (P.answers (sX.symm (xC, xbar)) (sY.symm (yC, ybar))
               (sA.symm (aC, abar), sB.symm (bC, bbar))).toReal else 0)) =
        ∑ xbar : Xbar, ∑ yC : YC, ∑ ybar : Ybar,
          ∑ aC : AC, ∑ bC : BC, if WC (xC, yC, aC, bC) then
            ∑ uA : AliceReg P.dir q ιA × Abar, ∑ uB : BobReg P.dir q ιB × Bbar,
              if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
                ‖Ψ_amp (xC, yC, aC, bC) xbar ybar uA uB‖ ^ 2 else 0 else 0 :=
      Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun yC _ =>
        Finset.sum_congr rfl fun ybar _ => hterm xbar yC ybar
    refine (Finset.sum_congr rfl fun xbar _ => Finset.sum_congr rfl fun yC _ =>
      Finset.sum_congr rfl fun ybar _ => congrArg _ (Finset.sum_congr rfl fun aC _ =>
        Finset.sum_congr rfl fun abar _ => Finset.sum_congr rfl fun bC _ =>
          Finset.sum_congr rfl fun bbar _ => by
            by_cases h : ∀ j ∈ insert i₀ C, G.accepts (sX.symm (xC, xbar) j)
              (sY.symm (yC, ybar) j) (sA.symm (aC, abar) j) (sB.symm (bC, bbar) j) <;>
              simp [h])).trans (hrew_lhs.trans ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun yC _ => ?_
    conv_lhs => arg 2; ext xbar; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun aC _ => ?_
    conv_lhs => arg 2; ext xbar; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun bC _ => ?_
    by_cases hw : WC (xC, yC, aC, bC) <;> simp [hw]
  refine ⟨i₀, hi₀_notMem, ?_⟩
  rw [hwin_insert]
  refine mul_le_mul_of_nonneg_left ?_ hpC.le
  exact single_step_cauchy_schwarz pD
    (fun d => ∑ xbar : Xbar, ∑ ybar : Ybar, ∑ uA : AliceReg P.dir q ιA × Abar,
      ∑ uB : BobReg P.dir q ιB × Bbar,
      if G.accepts (xbar k₀) (ybar k₀) (uA.2 k₀) (uB.2 k₀) then
        ‖(Φ_d d).ofLp ((xbar, uA), (ybar, uB))‖ ^ 2 else 0)
    (fun d => DB_r d k₀) (fun d => DA_r d k₀) G.quantumValue RHS_real m hm_pos
    (fun d hd => add_nonneg (hDB_nn d hd) (hDA_nn d hd)) hsingle_d hk₀_le

end Papers.arxiv_2505_16457
