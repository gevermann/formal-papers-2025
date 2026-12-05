module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avantika Agarwal, Srijita Kundu,
   "Non-Standard Oracles for Bounded-Error Complexity Classes", arXiv:2504.19470,
   https://arxiv.org/abs/2504.19470. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2504_19470.Defs
public import Papers.arxiv_2504_19470.MarriottWatrousAlgebra

import CslibFrontier.Computability.Circuit.Quantum.Counter
import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Combinatorics.MajorityVote.Weighted
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Strong Witness-Preserving Error Reduction for `QMA^U` (Marriott–Watrous)

This module formalizes Marriott and Watrous's strong (in-place, witness-length-preserving) error
reduction for quantum verifiers relative to any quantum oracle `U` (`[MW05]`, Theorem 3.3), used in
**Lemma 4.1** of Agarwal and Kundu (`arXiv:2504.19470`) to prove `QMA^U ⊆ PQP^U`.

## Main definitions

* `Papers.arxiv_2504_19470.UniformUnitaryOracleVerifierFamily.strongAmplify`: witness-preserving
  Marriott–Watrous amplified verifier family for `2 R(n)` alternating measurements.

## Main results

* `UniformUnitaryOracleVerifierFamily.exists_one_sub_le_acceptProb_strongAmplify`:
  completeness amplification (`≥ 2 / 3` → `1 - (8 / 9) ^ R(n)`).
* `Papers.arxiv_2504_19470.UniformUnitaryOracleVerifierFamily.acceptProb_strongAmplify_le`:
  soundness amplification (`≤ 1 / 3` → `(8 / 9) ^ R(n)`).
* `Papers.arxiv_2504_19470.UniformUnitaryOracleVerifierFamily.exists_strongAmplify_exp`:
  exponential error reduction to `1 - 2^{-r(n)}` / `2^{-r(n)}` preserving witness length `p(n)`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Turing.MultiTapeTM Finset
open scoped Matrix ComplexOrder

namespace MarriottWatrous

section CircuitConstruction

/-! ### 5. Exact Quantum Evolution through `copyRange` and `measLoopCodes` -/

/-- Basis configuration on `strongWidth n m p R` with `x` on `xCopy` (`m .. m + n - 1`),
`b t` on `bBase + t` (`t < tCur`), and `false` elsewhere outside `0 .. m - 1`. -/
def auxConfig (n m p R : ℕ) (x : List Bool) {tCur : ℕ} (_ht : tCur ≤ 2 * R)
    (b : Fin tCur → Bool) : Fin (strongWidth n m p R) → Bool := fun q =>
  if h1 : m ≤ q.1 ∧ q.1 < m + n then x.getD (q.1 - m) false
  else if h2 : bBase n m p ≤ q.1 ∧ q.1 < bBase n m p + tCur then b ⟨q.1 - bBase n m p, by omega⟩
  else false

theorem auxConfig_update_next {n m p R : ℕ} (x : List Bool) {t : ℕ} (ht : t + 1 ≤ 2 * R)
    (b : Fin (t + 1) → Bool) :
    Function.update
      (auxConfig n m p R x (by omega : t ≤ 2 * R) (fun j : Fin t => b ⟨j.1, by omega⟩))
      ⟨bBase n m p + t, by unfold strongWidth counterBase eBase; omega⟩ (b ⟨t, by omega⟩) =
    auxConfig n m p R x ht b := by
  funext q
  by_cases hq : q =
    ⟨bBase n m p + t, by simp only [strongWidth_eq, counterBase_eq, eBase_eq]; omega⟩
  · subst hq
    rw [Function.update_self]
    unfold auxConfig
    have hnot1 : ¬(m ≤ bBase n m p + t ∧ bBase n m p + t < m + n) := by simp only [bBase_eq]; omega
    have h2 : bBase n m p ≤ bBase n m p + t ∧ bBase n m p + t < bBase n m p + (t + 1) := by omega
    rw [dite_eq_right hnot1, dite_eq_left h2]
    congr 1; ext; dsimp only; omega
  · rw [Function.update_of_ne hq]
    have hqne : q.1 ≠ bBase n m p + t := fun h => hq (Fin.ext h)
    unfold auxConfig
    split_ifs with h1 h2 h3 <;> try rfl
    · omega
    · omega

/-- Action of a single `CNOT(target, [0])` on `embedState (Fin.castLEEmb hmW) y φ` when
`y ⟨target, ht⟩ = false`: splits `φ` into `(I - P_1) φ` (with `target = false`) and
`P_1 φ` (with `target = true`). -/
theorem eval_cnot_zero_embedState {m W target : ℕ} (hm0 : 0 < m) (hmW : m ≤ W)
    (ht1 : m ≤ target) (ht2 : target < W) (U : QuantumOracle) (y : Fin W → Bool)
    (hy : y ⟨target, ht2⟩ = false) (φ : Qubits m) :
    (ofOracleCodes W U [.gate (false, false, target, [0])]).eval
        (embedState (Fin.castLEEmb hmW) y φ) =
      embedState (Fin.castLEEmb hmW) y
        (projComp (basisProj fun z : Fin m → Bool => z ⟨0, hm0⟩ = true) false φ) +
      embedState (Fin.castLEEmb hmW) (Function.update y ⟨target, ht2⟩ true)
        (projComp (basisProj fun z : Fin m → Bool => z ⟨0, hm0⟩ = true) true φ) := by
  have hcl : IsClassical W [(false, target, [0])] := by
    intro g hg; obtain rfl := List.mem_singleton.mp hg
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have heq_codes : ofOracleCodes W U [.gate (false, false, target, [0])] =
      Circuit.ofCodes W [(false, target, [0])] :=
    ofOracleCodes_embedClassicalCodes W U [(false, target, [0])]
  rw [heq_codes]
  let e : Fin m ↪ Fin W := Fin.castLEEmb hmW
  have hket (z : Fin m → Bool) :
      (Circuit.ofCodes W [(false, target, [0])]).eval (ket (glue e z y)) =
        ket (glue e z (if z ⟨0, hm0⟩ then Function.update y ⟨target, ht2⟩ true else y)) := by
    rw [Circuit.eval_ofCodes_ket hcl]
    congr 1
    refine funext_readBit fun q => ?_
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    simp only [target_mk, controls_mk, List.all_cons, List.all_nil, Bool.and_true, ht2, and_true]
    have h0 : readBit (glue e z y) 0 = z ⟨0, hm0⟩ := by
      rw [readBit_of_lt _ (by omega : 0 < W)]
      exact glue_apply_emb e z y ⟨0, hm0⟩
    rw [h0]
    by_cases hq : q = target
    · subst hq
      have hnot : ∀ i : Fin m, (e i : ℕ) ≠ q := fun i => by
        have := i.2; simp only [e, Fin.castLEEmb_apply, Fin.val_castLE]; omega
      rw [decide_eq_true rfl, Bool.true_and, readBit_glue_of_forall_ne e z y hnot,
        readBit_of_lt _ ht2, hy, Bool.false_xor]
      cases hz0 : z ⟨0, hm0⟩
      · simp [readBit_glue_of_forall_ne e z y hnot, readBit_of_lt _ ht2, hy]
      · simp [readBit_glue_of_forall_ne e z _ hnot, readBit_of_lt _ ht2, Function.update_self]
    · simp only [hq, decide_false, Bool.false_and, Bool.xor_false]
      by_cases hqm : q < m
      · have hqW : q < W := lt_of_lt_of_le hqm hmW
        rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
        change glue e z y (e ⟨q, hqm⟩) =
          glue e z (if z ⟨0, hm0⟩ then Function.update y ⟨target, ht2⟩ true else y) (e ⟨q, hqm⟩)
        rw [glue_apply_emb, glue_apply_emb]
      · by_cases hqW : q < W
        · have hnot : ∀ i : Fin m, (e i : ℕ) ≠ q := fun i => by
            have := i.2; simp only [e, Fin.castLEEmb_apply, Fin.val_castLE]; omega
          rw [readBit_glue_of_forall_ne e z y hnot, readBit_glue_of_forall_ne e z _ hnot,
            readBit_of_lt _ hqW, readBit_of_lt _ hqW]
          cases z ⟨0, hm0⟩
          · rfl
          · simp only [↓reduceIte]
            rw [Function.update_of_ne fun h => hq (congrArg Fin.val h)]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  rw [embedState_eq_sum, embedState_eq_sum, embedState_eq_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, hket z]
  simp only [projComp_false, projComp_true, WithLp.ofLp_sub, Pi.sub_apply, basisProj_apply]
  cases hz0 : z ⟨0, hm0⟩ <;> simp [e]

/-- Action of a single `P₀` measurement round (`checkPi0Codes`) on
`embedState (Fin.castLEEmb hmW) y φ`. -/
theorem eval_checkPi0_embedState {n m p R target : ℕ} (hnp : n + p ≤ m)
    (ht1 : bBase n m p ≤ target) (ht2 : target < strongWidth n m p R)
    (U : QuantumOracle) (x : List Bool) (hx : x.length = n)
    (y : Fin (strongWidth n m p R) → Bool)
    (hy_xcopy : ∀ j < n, readBit y (m + j) = x.getD j false)
    (hy_scr : ∀ q, chkBase n m ≤ q → q < bBase n m p → readBit y q = false)
    (hy_tgt : y ⟨target, ht2⟩ = false)
    (φ : Qubits m) :
    let hmW : m ≤ strongWidth n m p R := (strongWidth_ge n m p R).1
    let P₀ := basisProj fun z : Fin m → Bool => AgreeOff (blockEmb n hnp) z (inputState m x)
    (ofOracleCodes (strongWidth n m p R) U
        (embedClassicalCodes (checkPi0Codes n m p target))).eval
        (embedState (Fin.castLEEmb hmW) y φ) =
      embedState (Fin.castLEEmb hmW) y (projComp P₀ false φ) +
      embedState (Fin.castLEEmb hmW) (Function.update y ⟨target,
        ht2⟩ true) (projComp P₀ true φ) := by
  intro hmW P₀
  have hcl := isClassical_checkPi0Codes (W := strongWidth n m p R) hnp ht1 ht2
  rw [ofOracleCodes_embedClassicalCodes]
  let e : Fin m ↪ Fin (strongWidth n m p R) := Fin.castLEEmb hmW
  have hket (z : Fin m → Bool) :
      (Circuit.ofCodes (strongWidth n m p R) (checkPi0Codes n m p target)).eval (ket (glue e z y)) =
        ket (glue e z (if AgreeOff (blockEmb n hnp) z (inputState m x)
          then Function.update y ⟨target, ht2⟩ true else y)) := by
    rw [Circuit.eval_ofCodes_ket hcl]
    have hscr_g : ∀ q, chkBase n m ≤ q → q < bBase n m p → readBit (glue e z y) q = false := by
      intro q hq1 hq2
      rw [readBit_glue_of_forall_ne e z y fun i => by
        have := i.2; simp only [e, Fin.castLEEmb_apply, Fin.val_castLE]
        simp only [chkBase_eq] at hq1; omega]
      exact hy_scr q hq1 hq2
    rw [readBit_classicalRun_checkPi0Codes hnp ht1 ht2 (glue e z y) hscr_g]
    have hnot_tgt : ∀ i : Fin m, e i ≠ ⟨target, ht2⟩ := fun i h => by
      have hi := i.2
      have hval := congrArg Fin.val h
      simp only [e, Fin.castLEEmb_apply, Fin.val_castLE] at hval
      simp only [bBase_eq] at ht1; omega
    have hg_tgt : glue e z y ⟨target, ht2⟩ = false := by
      rw [glue_of_not e z y hnot_tgt, hy_tgt]
    have hpred : decide ((∀ j < n, readBit (glue e z y) j = readBit (glue e z y) (m + j)) ∧
        (∀ j, n + p ≤ j → j < m → readBit (glue e z y) j = false)) =
        decide (AgreeOff (blockEmb n hnp) z (inputState m x)) := by
      refine decide_eq_decide.mpr
        ⟨fun ⟨h1, h2⟩ q hq => ?_, fun h => ⟨fun j hj => ?_, fun j hj1 hj2 => ?_⟩⟩
      · have hq_not : q.1 < n ∨ n + p ≤ q.1 := by
          by_contra hcon; push Not at hcon
          exact hq ⟨q.1 - n, by omega⟩ (Fin.ext (by rw [blockEmb_apply_val]; dsimp only; omega))
        rcases hq_not with hqn | hqhi
        · have hj := h1 q.1 hqn
          rw [readBit_of_lt _ (lt_of_lt_of_le q.2 hmW),
            show (⟨q.1, lt_of_lt_of_le q.2 hmW⟩ : Fin (strongWidth n m p R)) = e q from rfl,
            glue_apply_emb, readBit_glue_of_forall_ne e z y (fun i => by
              have := i.2; simp only [e, Fin.castLEEmb_apply, Fin.val_castLE]; omega),
            hy_xcopy q.1 hqn] at hj
          exact hj
        · have hj := h2 q.1 hqhi q.2
          rw [readBit_of_lt _ (lt_of_lt_of_le q.2 hmW),
            show (⟨q.1, lt_of_lt_of_le q.2 hmW⟩ : Fin (strongWidth n m p R)) = e q from rfl,
            glue_apply_emb] at hj
          rw [hj, inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by rw [hx]; omega)]
          rfl
      · have hjm : j < m := by omega
        have hnot_blk : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨j, hjm⟩ := fun i h => by
          have := congrArg Fin.val h; rw [blockEmb_apply_val] at this; dsimp only at this; omega
        have hq := h ⟨j, hjm⟩ hnot_blk
        rw [readBit_of_lt _ (lt_of_lt_of_le hjm hmW),
          show (⟨j, lt_of_lt_of_le hjm hmW⟩ : Fin (strongWidth n m p R)) = e ⟨j, hjm⟩ from rfl,
          glue_apply_emb, hq, readBit_glue_of_forall_ne e z y (fun i => by
            have := i.2; simp only [e, Fin.castLEEmb_apply, Fin.val_castLE]; omega),
          hy_xcopy j hj]
        rfl
      · have hnot_blk : ∀ i : Fin p, blockEmb n hnp i ≠ ⟨j, hj2⟩ := fun i h => by
          have := congrArg Fin.val h; rw [blockEmb_apply_val] at this; dsimp only at this; omega
        have hq := h ⟨j, hj2⟩ hnot_blk
        rw [readBit_of_lt _ (lt_of_lt_of_le hj2 hmW),
          show (⟨j, lt_of_lt_of_le hj2 hmW⟩ : Fin (strongWidth n m p R)) = e ⟨j, hj2⟩ from rfl,
          glue_apply_emb, hq, inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by dsimp only; rw [hx]; omega)]
        rfl
    rw [hg_tgt, Bool.false_xor, hpred]
    congr 1
    by_cases ha : AgreeOff (blockEmb n hnp) z (inputState m x)
    · rw [ite_eq_left ha, decide_eq_true ha]
      funext q
      by_cases hqt : q = ⟨target, ht2⟩
      · subst hqt; rw [Function.update_self, glue_of_not e z _ hnot_tgt, Function.update_self]
      · rw [Function.update_of_ne hqt]
        by_cases hqe : ∃ i, e i = q
        · obtain ⟨i, rfl⟩ := hqe; rw [glue_apply_emb, glue_apply_emb]
        · push Not at hqe
          rw [glue_of_not e z _ hqe, glue_of_not e z _ hqe, Function.update_of_ne hqt]
    · rw [ite_eq_right ha, decide_eq_false ha]
      exact Function.update_eq_self_iff.mpr hg_tgt.symm
  rw [embedState_eq_sum, embedState_eq_sum, embedState_eq_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, hket z]
  simp only [projComp_false, projComp_true, WithLp.ofLp_sub, Pi.sub_apply, basisProj_apply, P₀]
  by_cases ha : AgreeOff (blockEmb n hnp) z (inputState m x) <;> simp [ha, e]

/-- **Quantum state after `t ≤ 2 * R` alternating measurements**:
the exact coherent superposition `∑ b : Fin t →
  Bool, embedState (castLEEmb) (auxConfig b) (altProjApply P₀ P₁ b φ)`. -/
theorem eval_measLoop_prefix {n m p R : ℕ} (hm0 : 0 < m) (hnp : n + p ≤ m)
    (U : QuantumOracle) {gs : List UnitaryOracleGateCode} (hgs : ∀ g ∈ gs, g.WellFormed m)
    (x : List Bool) (hx : x.length = n) (φ : Qubits m) :
    let hmW : m ≤ strongWidth n m p R := (strongWidth_ge n m p R).1
    let UV := (ofOracleCodes m U gs).eval
    let P₀ := basisProj fun z : Fin m → Bool => AgreeOff (blockEmb n hnp) z (inputState m x)
    let P₁ : Qubits m →ₗ[ℂ] Qubits m :=
      UV.symm.toLinearMap.comp
        ((basisProj fun z : Fin m → Bool => z ⟨0, hm0⟩ = true).comp UV.toLinearMap)
    ∀ (t : ℕ) (ht : t ≤ 2 * R),
      let prefixCodes := (List.range t).flatMap fun s =>
        if s % 2 = 0 then
          gs ++ [.gate (false, false, bBase n m p + s, [0])] ++ oracleCircuitInv gs
        else
          embedClassicalCodes (checkPi0Codes n m p (bBase n m p + s))
      (ofOracleCodes (strongWidth n m p R) U prefixCodes).eval
        (embedState (Fin.castLEEmb hmW) (auxConfig n m p R x (Nat.zero_le _) Fin.elim0) φ) =
      ∑ b : Fin t → Bool,
        embedState (Fin.castLEEmb hmW) (auxConfig n m p R x ht b) (altProjApply P₀ P₁ b φ) := by
  intro hmW UV P₀ P₁ t
  induction t with
  | zero =>
    intro ht
    dsimp only
    simp only [List.range_zero, List.flatMap_nil, ofOracleCodes_nil, Circuit.eval_nil]
    rw [Finset.sum_eq_single Fin.elim0]
    · rw [altProjApply_zero]
    · intro b _ hb; exact absurd (Subsingleton.elim b Fin.elim0) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ t ih =>
    intro ht
    dsimp only
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ofOracleCodes_append,
      Circuit.eval_append, ih (by omega), map_sum]
    have hsplit_sum :
        (∑ b : Fin (t + 1) → Bool,
          embedState (Fin.castLEEmb hmW) (auxConfig n m p R x ht b) (altProjApply P₀ P₁ b φ)) =
        ∑ b' : Fin t → Bool,
          (embedState (Fin.castLEEmb hmW)
              (auxConfig n m p R x ht (Fin.snoc b' false))
              (altProjApply P₀ P₁ (Fin.snoc b' false) φ) +
           embedState (Fin.castLEEmb hmW)
              (auxConfig n m p R x ht (Fin.snoc b' true))
              (altProjApply P₀ P₁ (Fin.snoc b' true) φ)) := by
      let eSnoc : (Fin t → Bool) × Bool ≃ (Fin (t + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun b => (fun j => b ⟨j.1, by omega⟩, b ⟨t, by omega⟩)
          left_inv := fun ⟨b', c⟩ => by
            ext j
            · simp [Fin.snoc, j.2]
            · simp [Fin.snoc]
          right_inv := fun b => by
            funext j
            by_cases hj : j.1 < t
            · simp [Fin.snoc, hj]
            · have hjt : j = ⟨t, Nat.lt_succ_self t⟩ :=
                Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp hj))
              rw [hjt]; simp [Fin.snoc] }
      rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b' _ => ?_
      rw [Fintype.sum_bool, add_comm]
      rfl
    rw [hsplit_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    have ht_lt : bBase n m p + t < strongWidth n m p R := by
      simp only [strongWidth_eq, counterBase_eq, eBase_eq]; omega
    have haux_t :
        auxConfig n m p R x (by omega : t ≤ 2 * R) b' ⟨bBase n m p + t, ht_lt⟩ = false := by
      unfold auxConfig
      have h1 : ¬(m ≤ bBase n m p + t ∧ bBase n m p + t < m + n) := by simp only [bBase_eq]; omega
      have h2 : ¬(bBase n m p ≤ bBase n m p + t ∧ bBase n m p + t < bBase n m p + t) := by omega
      rw [dite_eq_right h1, dite_eq_right h2]
    have hsnoc_f : auxConfig n m p R x ht (Fin.snoc b' false) =
        auxConfig n m p R x (by omega : t ≤ 2 * R) b' := by
      rw [← auxConfig_update_next x ht (Fin.snoc b' false)]
      have hpre :
          (fun j : Fin t => (Fin.snoc (α := fun _ => Bool) b' false)
            ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) = b' := by
        funext j; simp [Fin.snoc, j.isLt]
      have hlst : (Fin.snoc (α := fun _ => Bool) b' false) ⟨t, Nat.lt_succ_self t⟩ = false := by
        simp [Fin.snoc]
      rw [hpre, hlst, Function.update_eq_self_iff.mpr haux_t.symm]
    have hsnoc_t : auxConfig n m p R x ht (Fin.snoc b' true) =
        Function.update (auxConfig n m p R x (by omega : t ≤ 2 * R) b')
          ⟨bBase n m p + t, ht_lt⟩ true := by
      rw [← auxConfig_update_next x ht (Fin.snoc b' true)]
      have hpre :
          (fun j : Fin t => (Fin.snoc (α := fun _ => Bool) b' true)
            ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) = b' := by
        funext j; simp [Fin.snoc, j.isLt]
      have hlst : (Fin.snoc (α := fun _ => Bool) b' true) ⟨t, Nat.lt_succ_self t⟩ = true := by
        simp [Fin.snoc]
      rw [hpre, hlst]
    have halt_f : altProjApply P₀ P₁ (Fin.snoc b' false) φ =
        projComp (if t % 2 = 0 then P₁ else P₀) false (altProjApply P₀ P₁ b' φ) := by
      rw [altProjApply_succ]
      have hpre :
          (fun j : Fin t => (Fin.snoc (α := fun _ => Bool) b' false)
            ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) = b' := by
        funext j; simp [Fin.snoc, j.isLt]
      have hlst : (Fin.snoc (α := fun _ => Bool) b' false) ⟨t, Nat.lt_succ_self t⟩ = false := by
        simp [Fin.snoc]
      rw [hpre, hlst]
    have halt_t : altProjApply P₀ P₁ (Fin.snoc b' true) φ =
        projComp (if t % 2 = 0 then P₁ else P₀) true (altProjApply P₀ P₁ b' φ) := by
      rw [altProjApply_succ]
      have hpre :
          (fun j : Fin t => (Fin.snoc (α := fun _ => Bool) b' true)
            ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩) = b' := by
        funext j; simp [Fin.snoc, j.isLt]
      have hlst : (Fin.snoc (α := fun _ => Bool) b' true) ⟨t, Nat.lt_succ_self t⟩ = true := by
        simp [Fin.snoc]
      rw [hpre, hlst]
    rw [hsnoc_f, hsnoc_t, halt_f, halt_t]
    set ψ := altProjApply P₀ P₁ b' φ
    by_cases hev : t % 2 = 0
    · simp only [hev, ↓reduceIte]
      rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
        ofOracleCodes_mono hmW U hgs, Circuit.eval_mapWires_embedState,
        eval_cnot_zero_embedState hm0 hmW (by simp only [bBase_eq]; omega) ht_lt U _ haux_t,
        map_add, ofOracleCodes_mono hmW U (wellFormed_oracleCircuitInv hgs),
        Circuit.eval_mapWires_embedState, Circuit.eval_mapWires_embedState]
      congr 1
      · congr 1
        rw [eval_ofOracleCodes_inv_eq_symm, projComp_false, projComp_false, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
        rfl
      · congr 1
        rw [eval_ofOracleCodes_inv_eq_symm, projComp_true, projComp_true]
        rfl
    · simp only [hev, ↓reduceIte]
      refine eval_checkPi0_embedState hnp (by omega) ht_lt U x hx _ ?_ ?_ haux_t ψ
      · intro j hj
        rw [readBit_of_lt _ (by
          simp only [strongWidth_eq, counterBase_eq, eBase_eq, bBase_eq]; omega)]
        unfold auxConfig
        rw [dite_eq_left (by omega : m ≤ m + j ∧ m + j < m + n), Nat.add_sub_cancel_left]
      · intro q hq1 hq2
        rw [readBit_of_lt _ (by simp only [strongWidth_eq, counterBase_eq, eBase_eq]; omega)]
        unfold auxConfig
        have h1 : ¬(m ≤ q ∧ q < m + n) := by simp only [chkBase_eq] at hq1; omega
        have h2 : ¬(bBase n m p ≤ q ∧ q < bBase n m p + t) := by omega
        rw [dite_eq_right h1, dite_eq_right h2]

/-! ### 6. Exact Spectral Acceptance Probability Formula -/

/-- **Main spectral acceptance formula** for Marriott–Watrous strong amplification:
for any `V : UniformUnitaryOracleVerifierFamily`, quantum oracle `U`, input `x` of length `n`,
round count `R`, and witness `ψ : Qubits (V.witnessLength n)`, there is a Hermitian acceptance
matrix `Q` on `Fin (V.witnessLength n) → Bool` whose eigenvalues `λ_i` satisfy
`λ_i = V.acceptProb U x (b i)` and
`oracleAcceptProb (strongWidth ...) U (strongCodes ...) ... =
  ∑ i, ‖repr ψ i‖² · Pr_{Bern(λ_i)^{2R}}[count > R]`. -/
theorem measureProb_strongCodes (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    (x : List Bool) (R : ℕ) :
    let n := x.length
    let m := V.width n
    let p := V.witnessLength n
    let W := strongWidth n m p R
    let hnpW : n + p ≤ W := (V.add_witnessLength_le n).trans (strongWidth_ge n m p R).1
    ∃ (Q : Matrix (Fin p → Bool) (Fin p → Bool) ℂ) (hQ : Matrix.IsHermitian Q),
      (∀ i, Matrix.IsHermitian.eigenvalues hQ i =
        V.acceptProb U x (Matrix.IsHermitian.eigenvectorBasis hQ i)) ∧
      (∀ ψ : Qubits p, V.acceptProb U x ψ =
        ∑ i, ‖((Matrix.IsHermitian.eigenvectorBasis hQ).repr ψ) i‖ ^ 2 *
          Matrix.IsHermitian.eigenvalues hQ i) ∧
      (∀ ψ : Qubits p,
        measureProb
          ((ofOracleCodes W U (strongCodes n m p R (V.gates n))).eval
            (embedState (blockEmb n hnpW) (inputState W x) ψ))
          (accepting W) =
        ∑ i, ‖((Matrix.IsHermitian.eigenvectorBasis hQ).repr ψ) i‖ ^ 2 *
          ∑ e : Fin (2 * R) → Bool with R < (univ.filter fun j => e j = true).card,
            ∏ j : Fin (2 * R),
              if e j then Matrix.IsHermitian.eigenvalues hQ i
              else 1 - Matrix.IsHermitian.eigenvalues hQ i) := by
  intro n m p W hnpW
  have hnp : n + p ≤ m := V.add_witnessLength_le n
  have hm0 : 0 < m := V.width_pos n
  have hmW : m ≤ W := (strongWidth_ge n m p R).1
  let E : Qubits p →ₗᵢ[ℂ] Qubits m := embedState (V.witnessQubits n) (inputState m x)
  let UV := (ofOracleCodes m U (V.gates n)).eval
  let P1 : Qubits m →ₗ[ℂ] Qubits m := basisProj fun z : Fin m → Bool => z ⟨0, hm0⟩ = true
  let P₀ : Qubits m →ₗ[ℂ] Qubits m :=
    basisProj fun z : Fin m → Bool => AgreeOff (blockEmb n hnp) z (inputState m x)
  let P₁ : Qubits m →ₗ[ℂ] Qubits m := UV.symm.toLinearMap.comp (P1.comp UV.toLinearMap)
  -- Hermitian acceptance matrix `Q z w = ⟪P1 (UV (E |z⟩)), P1 (UV (E |w⟩))⟫`.
  let Q : Matrix (Fin p → Bool) (Fin p → Bool) ℂ := fun z w =>
    @inner ℂ _ _ (P1 (UV (E (ket z)))) (P1 (UV (E (ket w))))
  have hQ : Matrix.IsHermitian Q := by
    ext z w
    rw [Matrix.conjTranspose_apply, ← starRingEnd_apply]
    exact inner_conj_symm _ _
  have hQ_inner (φ ψ : Qubits p) :
      @inner ℂ _ _ (P1 (UV (E φ))) (P1 (UV (E ψ))) =
        @inner ℂ _ _ φ (WithLp.toLp 2 (Q *ᵥ ψ.ofLp)) := by
    conv_lhs => rw [← sum_smul_ket φ, ← sum_smul_ket ψ]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    rw [Finset.sum_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Q, starRingEnd_apply]
    ring
  have hQ_vec (ψ : Qubits p) (z : Fin p → Bool) :
      (Q *ᵥ ψ.ofLp) z = @inner ℂ _ _ (E (ket z)) (P₁ (E ψ)) := by
    calc (Q *ᵥ ψ.ofLp) z
        = @inner ℂ _ _ (ket z) (WithLp.toLp 2 (Q *ᵥ ψ.ofLp)) := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            simp [ket_apply]
      _ = @inner ℂ _ _ (P1 (UV (E (ket z)))) (P1 (UV (E ψ))) := (hQ_inner (ket z) ψ).symm
      _ = @inner ℂ _ _ (UV (E (ket z))) (P1 (P1 (UV (E ψ)))) := inner_basisProj_left _ _ _
      _ = @inner ℂ _ _ (UV (E (ket z))) (P1 (UV (E ψ))) := by rw [basisProj_idempotent]
      _ = @inner ℂ _ _ (UV (E (ket z))) (UV (P₁ (E ψ))) := by
            have hup : UV (P₁ (E ψ)) = P1 (UV (E ψ)) := by
              change UV (UV.symm (P1 (UV (E ψ)))) = P1 (UV (E ψ))
              exact UV.apply_symm_apply _
            rw [hup]
      _ = @inner ℂ _ _ (E (ket z)) (P₁ (E ψ)) := UV.inner_map_map _ _
  have hP1_norm_sq (φ : Qubits m) : ‖P1 φ‖ ^ 2 = measureProb φ (accepting m) := by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hfilt : (Finset.univ.filter fun y : Fin m → Bool => y ⟨0, hm0⟩ = true) = accepting m := by
      ext y; simp [mem_accepting hm0]
    rw [← hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [P1, basisProj_apply]
    split_ifs <;> simp
  have hV_accept (ψ : Qubits p) :
      V.acceptProb U x ψ = (@inner ℂ _ _ ψ (WithLp.toLp 2 (Q *ᵥ ψ.ofLp))).re := by
    rw [UniformUnitaryOracleVerifierFamily.acceptProb_eq, ← hP1_norm_sq]
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (P1 (UV (E ψ)))
    rw [hQ_inner ψ ψ] at h
    have hre := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using hre.symm
  -- Eigenbasis properties: `P₀ (E (b i)) = E (b i)` and `P₀ (P₁ (E (b i))) = λ_i • E (b i)`.
  let b := Matrix.IsHermitian.eigenvectorBasis hQ
  let lam := Matrix.IsHermitian.eigenvalues hQ
  have hQ_eig (i : Fin p → Bool) :
      WithLp.toLp 2 (Q *ᵥ (b i).ofLp) = (lam i : ℂ) • b i := by
    ext z
    have hm := congrFun (hQ.mulVec_eigenvectorBasis i) z
    simpa [b, lam, Complex.real_smul] using hm
  have hV_eig (i : Fin p → Bool) : lam i = V.acceptProb U x (b i) := by
    rw [hV_accept, hQ_eig, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
    simp
  have hV_spectral (ψ : Qubits p) :
      V.acceptProb U x ψ = ∑ i, ‖(b.repr ψ) i‖ ^ 2 * lam i := by
    rw [hV_accept]
    have hψ : ψ = ∑ i, (b.repr ψ) i • b i := (b.sum_repr ψ).symm
    have hQψ : WithLp.toLp 2 (Q *ᵥ ψ.ofLp) = ∑ i, ((b.repr ψ) i * (lam i : ℂ)) • b i := by
      conv_lhs => rw [hψ]
      ext z
      rw [WithLp.ofLp_toLp, WithLp.ofLp_sum, Matrix.mulVec_sum, Finset.sum_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul]
      have hi := congrFun (hQ.mulVec_eigenvectorBasis i) z
      simp only [Pi.smul_apply, Complex.real_smul] at hi
      rw [hi]; ring
    rw [hQψ]
    have hinner : @inner ℂ _ _ ψ (∑ i, ((b.repr ψ) i * (lam i : ℂ)) • b i) =
        ∑ i, ((‖(b.repr ψ) i‖ ^ 2 * lam i : ℝ) : ℂ) := by
      nth_rw 1 [hψ]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
        have hsq : (b.repr ψ) i * star ((b.repr ψ) i) = ((‖(b.repr ψ) i‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
        simp only [starRingEnd_apply]
        calc (b.repr ψ) i * (lam i : ℂ) * (star ((b.repr ψ) i) * ((1 : ℝ) : ℂ) ^ 2)
            = ((b.repr ψ) i * star ((b.repr ψ) i)) * (lam i : ℂ) := by push_cast; ring
          _ = ((‖(b.repr ψ) i‖ ^ 2 * lam i : ℝ) : ℂ) := by rw [hsq, ← Complex.ofReal_mul]
      · intro j _ hji
        rw [b.orthonormal.2 hji, mul_zero]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    rw [hinner, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  -- Symmetry & idempotence of `P₀` and `P₁`.
  have hP₀_symm : ∀ u v, @inner ℂ _ _ (P₀ u) v = @inner ℂ _ _ u (P₀ v) :=
    inner_basisProj_left _
  have hP₀_idem : ∀ u, P₀ (P₀ u) = P₀ u := basisProj_idempotent _
  have hP₁_symm : ∀ u v, @inner ℂ _ _ (P₁ u) v = @inner ℂ _ _ u (P₁ v) := by
    intro u v
    change @inner ℂ _ _ (UV.symm (P1 (UV u))) v = @inner ℂ _ _ u (UV.symm (P1 (UV v)))
    calc @inner ℂ _ _ (UV.symm (P1 (UV u))) v
        = @inner ℂ _ _ (UV (UV.symm (P1 (UV u)))) (UV v) := (UV.inner_map_map _ _).symm
      _ = @inner ℂ _ _ (P1 (UV u)) (UV v) := by rw [LinearIsometryEquiv.apply_symm_apply]
      _ = @inner ℂ _ _ (UV u) (P1 (UV v)) := inner_basisProj_left _ _ _
      _ = @inner ℂ _ _ (UV u) (UV (UV.symm (P1 (UV v)))) := by
            rw [LinearIsometryEquiv.apply_symm_apply]
      _ = @inner ℂ _ _ u (UV.symm (P1 (UV v))) := UV.inner_map_map _ _
  have hP₁_idem : ∀ u, P₁ (P₁ u) = P₁ u := by
    intro u
    change UV.symm (P1 (UV (UV.symm (P1 (UV u))))) = UV.symm (P1 (UV u))
    rw [LinearIsometryEquiv.apply_symm_apply, basisProj_idempotent]
  have hP₀_E (φ : Qubits p) : P₀ (E φ) = E φ := by
    ext y
    simp only [P₀, basisProj_apply, E, embedState_apply,
      UniformUnitaryOracleVerifierFamily.witnessQubits_eq]
    split_ifs <;> rfl
  have hP₀_P₁_E (i : Fin p → Bool) : P₀ (P₁ (E (b i))) = (lam i : ℂ) • E (b i) := by
    ext y
    simp only [P₀, basisProj_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hy : AgreeOff (blockEmb n hnp) y (inputState m x)
    · simp only [hy, ↓reduceIte]
      have hEb : (E (b i)).ofLp y = (b i).ofLp (y ∘ blockEmb n hnp) := by
        simp [E, embedState_apply, UniformUnitaryOracleVerifierFamily.witnessQubits_eq, hy]
      rw [hEb]
      have hglue : glue (blockEmb n hnp) (y ∘ blockEmb n hnp) (inputState m x) = y :=
        glue_comp_of_agreeOff hy
      have hcoord : (P₁ (E (b i))).ofLp y =
          @inner ℂ _ _ (E (ket (y ∘ blockEmb n hnp))) (P₁ (E (b i))) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp only [E, UniformUnitaryOracleVerifierFamily.witnessQubits_eq, embedState_ket, hglue,
          ket_apply, Pi.star_apply]
        simp
      rw [hcoord, ← hQ_vec (b i) (y ∘ blockEmb n hnp)]
      have hmul := congrFun (hQ.mulVec_eigenvectorBasis i) (y ∘ blockEmb n hnp)
      simpa [b, lam, Complex.real_smul] using hmul
    · simp only [hy, ↓reduceIte]
      have hEb : (E (b i)).ofLp y = 0 := by
        simp [E, embedState_apply, UniformUnitaryOracleVerifierFamily.witnessQubits_eq, hy]
      rw [hEb, mul_zero]
  refine ⟨Q, hQ, hV_eig, hV_spectral, fun ψ => ?_⟩
  -- Step 1: `copyRange 0 m n` transforms `embedState (blockEmb n hnpW) (inputState W x) ψ` into
  -- `embedState (Fin.castLEEmb hmW) (auxConfig ... Fin.elim0) (E ψ)`!
  have hcopy_init :
      (ofOracleCodes W U (embedClassicalCodes (copyRange 0 m n))).eval
        (embedState (blockEmb n hnpW) (inputState W x) ψ) =
      embedState (Fin.castLEEmb hmW) (auxConfig n m p R x (Nat.zero_le _) Fin.elim0) (E ψ) := by
    rw [ofOracleCodes_embedClassicalCodes]
    have hcl_copy : IsClassical W (copyRange 0 m n) := by
      intro g hg; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_range] at hj
      exact ⟨rfl, by
        unfold W; simp only [strongWidth_eq, counterBase_eq, eBase_eq, bBase_eq]
        simp [WellFormed]; omega⟩
    conv_lhs => rw [embedState_eq_sum, map_sum]
    conv_rhs => rw [← sum_smul_ket ψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, map_smul, Circuit.eval_ofCodes_ket hcl_copy,
      show E (ket z) = ket (glue (V.witnessQubits n) z (inputState m x)) from embedState_ket _ _ _,
      embedState_ket]
    congr 1
    refine congrArg ket (funext_readBit fun q => ?_)
    rw [readBit_classicalRun_copyRange (Or.inl (by omega)) (by omega)
      (by unfold W; simp only [strongWidth_eq, counterBase_eq, eBase_eq, bBase_eq]; omega)]
    by_cases hqm : q < m
    · have hqW : q < W := lt_of_lt_of_le hqm hmW
      rw [ite_eq_right (by omega), readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      change glue (blockEmb n hnpW) z (inputState W x) ⟨q, hqW⟩ =
        glue (Fin.castLEEmb hmW) (glue (V.witnessQubits n) z (inputState m x)) _
          (Fin.castLEEmb hmW ⟨q, hqm⟩)
      rw [glue_apply_emb]
      by_cases hqw : n ≤ q ∧ q < n + p
      · have he1 : (⟨q, hqW⟩ : Fin W) = blockEmb n hnpW ⟨q - n, by omega⟩ := by
          ext; rw [blockEmb_apply_val]; dsimp only; omega
        have he2 : (⟨q, hqm⟩ : Fin m) = V.witnessQubits n ⟨q - n, by omega⟩ := by
          ext; simp only [UniformUnitaryOracleVerifierFamily.witnessQubits_eq]
          rw [blockEmb_apply_val]; dsimp only; omega
        rw [he1, he2, glue_apply_emb, glue_apply_emb]
      · have hnot1 : ∀ i : Fin p, blockEmb n hnpW i ≠ ⟨q, hqW⟩ := fun i h => by
          have := congrArg Fin.val h; rw [blockEmb_apply_val] at this; dsimp only at this; omega
        have hnot2 : ∀ i : Fin p, V.witnessQubits n i ≠ ⟨q, hqm⟩ := fun i h => by
          have := congrArg Fin.val h
          simp only [UniformUnitaryOracleVerifierFamily.witnessQubits_eq] at this
          rw [blockEmb_apply_val] at this; omega
        rw [glue_of_not _ _ _ hnot1, glue_of_not _ _ _ hnot2]
        rfl
    · by_cases hqW : q < W
      · have hnot_m : ∀ i : Fin m, (Fin.castLEEmb hmW i : ℕ) ≠ q := fun i => by
          have := i.2; simp only [Fin.castLEEmb_apply, Fin.val_castLE]; omega
        have hnot_w : ∀ i : Fin p, (blockEmb n hnpW i : ℕ) ≠ q := fun i => by
          have := i.2; rw [blockEmb_apply_val]; omega
        rw [readBit_glue_of_forall_ne (Fin.castLEEmb hmW) _ _ hnot_m,
          readBit_glue_of_forall_ne (blockEmb n hnpW) _ _ hnot_w]
        by_cases hxc : m ≤ q ∧ q < m + n
        · rw [ite_eq_left hxc, readBit_of_lt _ hqW, readBit_of_lt _ hqW,
            readBit_glue_of_forall_ne (blockEmb n hnpW) _ _
              (fun i => by have := i.2; rw [blockEmb_apply_val]; omega),
            readBit_of_lt _ (by omega : 0 + (q - m) < W),
            inputState, List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : x.length ≤ q),
            Option.getD_none, Bool.false_xor]
          unfold auxConfig
          rw [dite_eq_left hxc]
          simp [inputState]
        · rw [ite_eq_right hxc, readBit_of_lt _ hqW, readBit_of_lt _ hqW, inputState,
            List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by omega : x.length ≤ q),
            Option.getD_none]
          unfold auxConfig
          rw [dite_eq_right hxc, dite_eq_right (by omega)]
      · rw [ite_eq_right (by
          unfold W at hqW
          simp only [strongWidth_eq, counterBase_eq, eBase_eq, bBase_eq] at hqW; omega),
          readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  -- Step 2: Run `measLoopCodes` then `postClassicalCodes`, using `measureProb_eval_ofCodes`!
  rw [strongCodes_eq, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
    Circuit.eval_append, hcopy_init]
  simp only [measLoopCodes_eq]
  rw [eval_measLoop_prefix hm0 hnp U (V.wellFormed n) x rfl (E ψ) (2 * R) le_rfl,
    ofOracleCodes_embedClassicalCodes,
    Circuit.measureProb_eval_ofCodes isClassical_postClassicalCodes]
  -- Compute squared amplitude of each basis string `y : Fin W → Bool`:
  -- non-zero ONLY when `y` agrees off `0..m-1` with `auxConfig ... b` for a UNIQUE `b`!
  set Ψ_mid : Qubits W := ∑ b : Fin (2 * R) → Bool,
    embedState (Fin.castLEEmb hmW) (auxConfig n m p R x le_rfl b) (altProjApply P₀ P₁ b (E ψ))
  have hamp (y : Fin W → Bool) :
      ‖Ψ_mid.ofLp y‖ ^ 2 =
        ∑ b : Fin (2 * R) → Bool,
          if AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
            ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2
          else 0 := by
    have huniq : ∀ b₁ b₂ : Fin (2 * R) → Bool,
        AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b₁) →
        AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b₂) → b₁ = b₂ := by
      intro b₁ b₂ h1 h2
      funext j
      let qj : Fin W :=
        ⟨bBase n m p +
          j.1, by unfold W; simp only [strongWidth_eq, counterBase_eq, eBase_eq]; omega⟩
      have hnot : ∀ i : Fin m, Fin.castLEEmb hmW i ≠ qj := fun i h => by
        have := i.2; have hval := congrArg Fin.val h
        simp only [Fin.castLEEmb_apply, Fin.val_castLE, qj] at hval
        simp only [bBase_eq] at hval; omega
      have e1 := h1 qj hnot
      have e2 := h2 qj hnot
      have hval (b : Fin (2 * R) → Bool) : auxConfig n m p R x le_rfl b qj = b j := by
        unfold auxConfig
        have hnot1 : ¬(m ≤ qj.1 ∧ qj.1 < m + n) := by dsimp only [qj]; simp only [bBase_eq]; omega
        have h2' : bBase n m p ≤ qj.1 ∧ qj.1 < bBase n m p + 2 * R := by
          dsimp only [qj]; omega
        rw [dite_eq_right hnot1, dite_eq_left h2']
        congr 1; ext; dsimp only [qj]; omega
      rw [hval] at e1 e2
      exact e1.symm.trans e2
    simp only [Ψ_mid, WithLp.ofLp_sum, Finset.sum_apply, embedState_apply]
    by_cases hex : ∃ b : Fin (2 * R) → Bool,
        AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b)
    · obtain ⟨b₀, hb₀⟩ := hex
      rw [Finset.sum_eq_single b₀, Finset.sum_eq_single b₀, ite_eq_left hb₀, ite_eq_left hb₀]
      · intro b _ hne
        rw [ite_eq_right fun h => hne (huniq b b₀ h hb₀)]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hne
        rw [ite_eq_right fun h => hne (huniq b b₀ h hb₀)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · push Not at hex
      simp [hex]
  simp only [hamp]
  -- Swap sum over `y` and `b` cleanly:
  calc ∑ y : Fin W → Bool,
        (if classicalRun (postClassicalCodes n m p R) y ∈ accepting W then
          ∑ b : Fin (2 * R) → Bool,
            if AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
              ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2
            else 0
        else 0)
      = ∑ y : Fin W → Bool, ∑ b : Fin (2 * R) → Bool,
          if classicalRun (postClassicalCodes n m p R) y ∈ accepting W ∧
            AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
            ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2
          else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hacc : classicalRun (postClassicalCodes n m p R) y ∈ accepting W
        · simp [hacc]
        · simp [hacc]
    _ = ∑ b : Fin (2 * R) → Bool, ∑ y : Fin W → Bool,
          if classicalRun (postClassicalCodes n m p R) y ∈ accepting W ∧
            AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
            ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2
          else 0 := Finset.sum_comm
    _ = ∑ b : Fin (2 * R) → Bool with R < (univ.filter fun j => stepMatchBit b j = true).card,
          ‖altProjApply P₀ P₁ b (E ψ)‖ ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hacc_iff (y : Fin W → Bool)
            (hag : AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b)) :
            (classicalRun (postClassicalCodes n m p R) y ∈ accepting W) ↔
              R < (univ.filter fun j => stepMatchBit b j = true).card := by
          have hz : ∀ q, eBase n m p R ≤ q → readBit y q = false := by
            intro q hq
            by_cases hqW : q < W
            · rw [readBit_of_lt _ hqW]
              have hnot : ∀ i : Fin m, Fin.castLEEmb hmW i ≠ ⟨q, hqW⟩ := fun i h => by
                have := i.2; have hval := congrArg Fin.val h
                simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hval
                simp only [eBase_eq, bBase_eq] at hq; omega
              rw [hag ⟨q, hqW⟩ hnot]
              unfold auxConfig
              rw [dite_eq_right (by dsimp only; simp only [eBase_eq, bBase_eq] at hq; omega),
                dite_eq_right (by dsimp only; simp only [eBase_eq] at hq; omega)]
            · rw [readBit_of_le _ (by omega)]
          rw [mem_accepting_postClassicalCodes y hz]
          have hbread : (fun i : Fin (2 * R) => readBit y (bBase n m p + i.1)) = b := by
            funext i
            have hiW : bBase n m p + i.1 < W := by
              unfold W; simp only [strongWidth_eq, counterBase_eq, eBase_eq]; omega
            rw [readBit_of_lt _ hiW]
            have hnot : ∀ j : Fin m, Fin.castLEEmb hmW j ≠ ⟨bBase n m p + i.1, hiW⟩ := fun j h => by
              have := j.2; have hval := congrArg Fin.val h
              simp only [Fin.castLEEmb_apply, Fin.val_castLE] at hval
              simp only [bBase_eq] at hval; omega
            rw [hag ⟨bBase n m p + i.1, hiW⟩ hnot]
            unfold auxConfig
            rw [dite_eq_right (by dsimp only; simp only [bBase_eq]; omega),
              dite_eq_left (by dsimp only; omega)]
            congr 1; ext; dsimp only; omega
          rw [hbread]
        by_cases hwin : R < (univ.filter fun j => stepMatchBit b j = true).card
        · rw [ite_eq_left hwin, EuclideanSpace.norm_sq_eq]
          have hstep : ∀ y : Fin W → Bool,
              (if classicalRun (postClassicalCodes n m p R) y ∈ accepting W ∧
                  AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
                ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0) =
              (if AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b) then
                ‖(altProjApply P₀ P₁ b (E ψ)).ofLp (y ∘ Fin.castLEEmb hmW)‖ ^ 2 else 0) := by
            intro y
            by_cases hag : AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b)
            · simp [hag, (hacc_iff y hag).mpr hwin]
            · simp [hag]
          simp only [hstep]
          exact sum_agreeOff_comp (Fin.castLEEmb hmW) (auxConfig n m p R x le_rfl b)
            fun z => ‖(altProjApply P₀ P₁ b (E ψ)).ofLp z‖ ^ 2
        · rw [ite_eq_right hwin]
          refine Finset.sum_eq_zero fun y _ => ?_
          by_cases hag : AgreeOff (Fin.castLEEmb hmW) y (auxConfig n m p R x le_rfl b)
          · simp [hag, (hacc_iff y hag).not.mpr hwin]
          · simp [hag]
    _ = ∑ c : Fin (2 * R) → Bool with R < (univ.filter fun j => stepMatchBit c j = true).card,
          ∑ i : Fin p → Bool, ‖(b.repr ψ) i‖ ^ 2 *
            ∏ j : Fin (2 * R), if stepMatchBit c j then lam i else 1 - lam i := by
        refine Finset.sum_congr rfl fun c _ => ?_
        have hψ : ψ = ∑ i, (b.repr ψ) i • b i := (b.sum_repr ψ).symm
        conv_lhs => rw [hψ, map_sum, altProjApply_sum]
        have hterm (i : Fin p → Bool) :
            altProjApply P₀ P₁ c (E ((b.repr ψ) i • b i)) =
              (b.repr ψ) i • altProjApply P₀ P₁ c (E (b i)) := by
          rw [map_smul, altProjApply_smul]
        simp only [hterm]
        have horth : ∀ i ∈ (Finset.univ : Finset (Fin p → Bool)),
            ∀ j ∈ (Finset.univ : Finset (Fin p → Bool)), i ≠ j →
              @inner ℂ _ _ ((b.repr ψ) i • altProjApply P₀ P₁ c (E (b i)))
                ((b.repr ψ) j • altProjApply P₀ P₁ c (E (b j))) = 0 := by
          intro i _ j _ hij
          rw [inner_smul_left, inner_smul_right,
            inner_altProjApply_eq_zero P₀ P₁ hP₀_symm hP₁_symm hP₀_idem hP₁_idem
              (hP₀_E (b i)) (hP₀_P₁_E i) (hP₀_E (b j)) (hP₀_P₁_E j)
              (by rw [E.inner_map_map, b.orthonormal.2 hij]) c,
            mul_zero, mul_zero]
        have hpyth : ‖∑ i : Fin p → Bool, (b.repr ψ) i • altProjApply P₀ P₁ c (E (b i))‖ ^ 2 =
            ∑ i : Fin p → Bool, ‖(b.repr ψ) i • altProjApply P₀ P₁ c (E (b i))‖ ^ 2 := by
          have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ)
            (∑ i : Fin p → Bool, (b.repr ψ) i • altProjApply P₀ P₁ c (E (b i)))
          rw [sum_inner] at h
          have hsum : (∑ i : Fin p → Bool,
              @inner ℂ _ _ ((b.repr ψ) i • altProjApply P₀ P₁ c (E (b i)))
                (∑ j : Fin p → Bool, (b.repr ψ) j • altProjApply P₀ P₁ c (E (b j)))) =
              ∑ i : Fin p → Bool,
                ((‖(b.repr ψ) i • altProjApply P₀ P₁ c (E (b i))‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum, Finset.sum_eq_single i]
            · rw [inner_self_eq_norm_sq_to_K]; simp
            · intro j _ hji; exact horth i (Finset.mem_univ _) j (Finset.mem_univ _) hji.symm
            · intro hi; exact absurd (Finset.mem_univ _) hi
          rw [hsum, ← Complex.ofReal_sum] at h
          exact Complex.ofReal_injective (by simpa [← Complex.ofReal_pow] using h.symm)
        rw [hpyth]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_smul, mul_pow,
          norm_sq_altProjApply_jordan P₀ P₁ hP₀_symm hP₁_symm hP₀_idem hP₁_idem (lam i) (E (b i))
            (by rw [E.norm_map, b.orthonormal.1 i]) (hP₀_E (b i)) (hP₀_P₁_E i) c]
    _ = ∑ i : Fin p → Bool, ‖(b.repr ψ) i‖ ^ 2 *
          ∑ e : Fin (2 * R) → Bool with R < (univ.filter fun j => e j = true).card,
            ∏ j : Fin (2 * R), if e j then lam i else 1 - lam i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_bij (fun c _ => stepMatchEquiv (2 * R) c)
          (fun c hc => by
            rw [Finset.mem_filter] at hc ⊢
            exact ⟨Finset.mem_univ _, by simpa [stepMatchEquiv_apply] using hc.2⟩)
          (fun c₁ _ c₂ _ h => (stepMatchEquiv (2 * R)).injective h)
          (fun e he => by
            rw [Finset.mem_filter] at he
            refine ⟨(stepMatchEquiv (2 * R)).symm e, ?_,
              (stepMatchEquiv (2 * R)).apply_symm_apply e⟩
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hinv : stepMatchBit ((stepMatchEquiv (2 * R)).symm e) = e := by
              rw [← stepMatchEquiv_apply]
              exact (stepMatchEquiv (2 * R)).apply_symm_apply e
            simpa [hinv] using he.2)
          (fun c _ => by simp [stepMatchEquiv_apply])

/-! ### 7. Polynomial-Time Uniformity of `strongCodes` -/

private theorem computableInPolyTime_oracleOpKind_inv :
    ComputableInPolyTime OracleOpKind.inv encOracleOpKind encOracleOpKind := by
  have hraw : ComputableInPolyTime
      (fun p : Bool × Bool => (p.1, !p.2))
      (encPair encBool encBool) (encPair encBool encBool) := by fun_prop
  refine (hraw.comp (ComputableInPolyTime.of_eq (f := fun k : OracleOpKind =>
    match k with
    | .fwd => (false, false)
    | .dag => (false, true)
    | .trans => (true, false)
    | .conj => (true, true)) (encIn := encOracleOpKind) (encOut := encPair encBool encBool)
    (fun k => by cases k <;> rfl))).of_enc_eq fun k => by
    cases k <;> rfl

private theorem computableInPolyTime_unitaryOracleGateCode_inv :
    ComputableInPolyTime UnitaryOracleGateCode.inv
      encUnitaryOracleGateCode encUnitaryOracleGateCode := by
  let encPayload := encOracleCallPayload
  have hgate : ComputableInPolyTime
      (fun c : PhaseGateCode =>
        UnitaryOracleGateCode.gate (if c.1 then (true, !c.2.1, c.2.2) else c))
      encPhaseGateCode encUnitaryOracleGateCode := by
    have h1 : ComputableInPolyTime (fun c : PhaseGateCode => c.1)
        encPhaseGateCode encBool := ComputableInPolyTime.fst _ _
    have h2 : ComputableInPolyTime (fun c : PhaseGateCode => c.2.1)
        encPhaseGateCode encBool := by fun_prop
    have h3 : ComputableInPolyTime (fun c : PhaseGateCode => c.2.2)
        encPhaseGateCode (encPair encUnary (encList encUnary)) := by fun_prop
    have hinv_p : ComputableInPolyTime
        (fun c : PhaseGateCode => ((true, !c.2.1, c.2.2) : PhaseGateCode))
        encPhaseGateCode encPhaseGateCode :=
      (ComputableInPolyTime.const true).prod ((ComputableInPolyTime.bool_not.comp h2).prod h3)
    exact computableInPolyTime_unitaryOracleGateCode_gate
      (h1.ite' hinv_p (ComputableInPolyTime.id' (encIn := encPhaseGateCode)))
  have horc : ComputableInPolyTime
      (fun q : OracleOpKind × Option ℕ × List ℕ =>
        UnitaryOracleGateCode.oracle q.1.inv q.2.1 q.2.2)
      encPayload encUnitaryOracleGateCode := by
    have hq1 := ComputableInPolyTime.fst encOracleOpKind
      (encPair (encOption encUnary) (encList encUnary))
    have hq2 := ComputableInPolyTime.snd encOracleOpKind
      (encPair (encOption encUnary) (encList encUnary))
    have hpair := (computableInPolyTime_oracleOpKind_inv.comp hq1).prod hq2
    exact ((ComputableInPolyTime.sumInr encPhaseGateCode encPayload).comp hpair).of_enc_eq
      fun _ => rfl
  have helim := ComputableInPolyTime.sumElim hgate horc
  exact (helim.comp (ComputableInPolyTime.of_eq
    (f := fun g : UnitaryOracleGateCode => match g with
      | .gate c => Sum.inl c
      | .oracle k c ts => Sum.inr (k, c, ts))
    (encIn := encUnitaryOracleGateCode) (encOut := encSum encPhaseGateCode encPayload)
    (fun g => by cases g <;> rfl))).of_enc_eq fun g => by
    cases g with
    | gate c => rcases c with ⟨_ | _, fl, t, cs⟩ <;> rfl
    | oracle k c ts => rfl

private theorem computableInPolyTime_oracleCircuitInv {α : Type} {encA : α ↪ List Bool}
    {gs : α → List UnitaryOracleGateCode}
    (hgs : ComputableInPolyTime gs encA (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime (fun a => oracleCircuitInv (gs a))
      encA (encList encUnitaryOracleGateCode) := by
  simp only [oracleCircuitInv_eq]
  exact (ComputableInPolyTime.listReverse encUnitaryOracleGateCode).comp
    ((ComputableInPolyTime.map computableInPolyTime_unitaryOracleGateCode_inv).comp hgs)

theorem computableInPolyTime_strongCodes {n m p R : ℕ → ℕ}
    {gs : ℕ → List UnitaryOracleGateCode}
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hR : ComputableInPolyTime R encUnary encUnary)
    (hgs : ComputableInPolyTime gs encUnary (encList encUnitaryOracleGateCode)) :
    ComputableInPolyTime (fun k => strongCodes (n k) (m k) (p k) (R k) (gs k))
      encUnary (encList encUnitaryOracleGateCode) := by
  have hcopy := computableInPolyTime_embedClassicalCodes
    (computableInPolyTime_copyRange (ComputableInPolyTime.const 0) hm hn)
  have hchk : ComputableInPolyTime (fun k => chkBase (n k) (m k)) encUnary encUnary := by
    simp only [chkBase_eq]; fun_prop
  have hacc : ComputableInPolyTime (fun k => accBase (n k) (m k) (p k)) encUnary encUnary := by
    simp only [accBase_eq]; fun_prop
  have hbb : ComputableInPolyTime (fun k => bBase (n k) (m k) (p k)) encUnary encUnary := by
    simp only [bBase_eq]; fun_prop
  have heb : ComputableInPolyTime (fun k => eBase (n k) (m k) (p k) (R k)) encUnary encUnary := by
    simp only [eBase_eq, bBase_eq]; fun_prop
  have hcb : ComputableInPolyTime (fun k => counterBase (n k) (m k) (p k) (R k))
      encUnary encUnary := by
    simp only [counterBase_eq, eBase_eq, bBase_eq]; fun_prop
  have hout : ComputableInPolyTime (fun k => outWire (n k) (m k) (p k) (R k))
      encUnary encUnary := by
    simp only [outWire_eq, counterBase_eq, eBase_eq, bBase_eq]; unfold Counter.level; fun_prop
  have hpi0 : ComputableInPolyTime (fun k => pi0ComputeCodes (n k) (m k) (p k))
      encUnary (encList encGateCode) := by
    simp only [pi0ComputeCodes_eq, chkBase_eq, accBase_eq]
    have h1 : ComputableInPolyTime
        (fun k => (List.range (n k)).flatMap fun j =>
          ([(false, m k + n k + j, []), (false, m k + n k + j, [j]),
            (false, m k + n k + j, [m k + j])] : List GateCode))
        encUnary (encList encGateCode) := by fun_prop
    have h2 : ComputableInPolyTime
        (fun k => (List.range (m k - p k - n k)).flatMap fun j =>
          ([(false, m k + n k + n k + j, []),
            (false, m k + n k + n k + j, [n k + p k + j])] : List GateCode))
        encUnary (encList encGateCode) := by fun_prop
    have h3 : ComputableInPolyTime
        (fun k => ((false, m k + n k + (m k - p k), []) : GateCode) ::
          (List.range (m k - p k)).map fun j =>
            ((false, m k + n k + (m k - p k) + j + 1,
              [m k + n k + (m k - p k) + j, m k + n k + j]) : GateCode))
        encUnary (encList encGateCode) := by fun_prop
    have happ := ComputableInPolyTime.listAppend encGateCode
    exact happ.comp ((happ.comp (h1.prod h2)).prod h3)
  have hpi0Rev : ComputableInPolyTime (fun k => (pi0ComputeCodes (n k) (m k) (p k)).reverse)
      encUnary (encList encGateCode) :=
    (ComputableInPolyTime.listReverse encGateCode).comp hpi0
  have hgsInv := computableInPolyTime_oracleCircuitInv hgs
  let encStepPar := encPair (encPair encUnary encUnary)
    (encPair (encPair (encList encUnitaryOracleGateCode) (encList encUnitaryOracleGateCode))
      (encPair (encList encGateCode) (encList encGateCode)))
  have hstepPar : ComputableInPolyTime
      (fun k => ((bBase (n k) (m k) (p k), accBase (n k) (m k) (p k) + (m k - p k)),
        ((gs k, oracleCircuitInv (gs k)),
          (pi0ComputeCodes (n k) (m k) (p k), (pi0ComputeCodes (n k) (m k) (p k)).reverse))))
      encUnary encStepPar :=
    (hbb.prod (by simp only [accBase_eq]; fun_prop)).prod
      ((hgs.prod hgsInv).prod (hpi0.prod hpi0Rev))
  have hloopStep : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
          (List GateCode × List GateCode))) × ℕ =>
        if q.2 % 2 = 0 then
          q.1.2.1.1 ++ [.gate (false, false, q.1.1.1 + q.2, [0])] ++ q.1.2.1.2
        else
          embedClassicalCodes
            (q.1.2.2.1 ++ [(false, q.1.1.1 + q.2, [q.1.1.2])] ++ q.1.2.2.2))
      (encPair encStepPar encUnary) (encList encUnitaryOracleGateCode) := by
    let encQ := encPair encStepPar encUnary
    have hq1 := ComputableInPolyTime.fst encStepPar encUnary
    have hq2 := ComputableInPolyTime.snd encStepPar encUnary
    have hev : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
            (List GateCode × List GateCode))) × ℕ => decide (q.2 % 2 = 0))
        encQ encBool := by
      have hdiv := ComputableInPolyTime.unary_mod.comp
        (hq2.prod (ComputableInPolyTime.const 2))
      exact hdiv.decide_eq' (ComputableInPolyTime.const 0)
    have hbt : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
            (List GateCode × List GateCode))) × ℕ => q.1.1.1 + q.2)
        encQ encUnary := ComputableInPolyTime.unary_add.comp (hq1.fst'.fst'.prod hq2)
    have hevBranch : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
            (List GateCode × List GateCode))) × ℕ =>
          q.1.2.1.1 ++ [.gate (false, false, q.1.1.1 + q.2, [0])] ++ q.1.2.1.2)
        encQ (encList encUnitaryOracleGateCode) := by
      have hcnot_g : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
              (List GateCode × List GateCode))) × ℕ =>
            UnitaryOracleGateCode.gate (false, false, q.1.1.1 + q.2, [0]))
          encQ encUnitaryOracleGateCode :=
        computableInPolyTime_unitaryOracleGateCode_gate
          ((ComputableInPolyTime.const false).prod
            ((ComputableInPolyTime.const false).prod
              (hbt.prod (ComputableInPolyTime.const [0]))))
      have hsing := (ComputableInPolyTime.cons encUnitaryOracleGateCode).comp
        (hcnot_g.prod (ComputableInPolyTime.const []))
      have happ := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
      exact happ.comp ((happ.comp (hq1.snd'.fst'.fst'.prod hsing)).prod hq1.snd'.fst'.snd')
    have hoddBranch : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
            (List GateCode × List GateCode))) × ℕ =>
          embedClassicalCodes
            (q.1.2.2.1 ++ [(false, q.1.1.1 + q.2, [q.1.1.2])] ++ q.1.2.2.2))
        encQ (encList encUnitaryOracleGateCode) := by
      have hmid_c : ComputableInPolyTime
          (fun q : ((ℕ × ℕ) × ((List UnitaryOracleGateCode × List UnitaryOracleGateCode) ×
              (List GateCode × List GateCode))) × ℕ =>
            ((false, q.1.1.1 + q.2, [q.1.1.2]) : GateCode))
          encQ encGateCode :=
        (ComputableInPolyTime.const false).prod
          (hbt.prod ((ComputableInPolyTime.cons encUnary).comp
            (hq1.fst'.snd'.prod (ComputableInPolyTime.const []))))
      have hsing := (ComputableInPolyTime.cons encGateCode).comp
        (hmid_c.prod (ComputableInPolyTime.const []))
      have happ := ComputableInPolyTime.listAppend encGateCode
      exact computableInPolyTime_embedClassicalCodes
        (happ.comp ((happ.comp (hq1.snd'.snd'.fst'.prod hsing)).prod hq1.snd'.snd'.snd'))
    exact (hev.ite' hevBranch hoddBranch).of_enc_eq fun _ => by simp
  have hmeas : ComputableInPolyTime (fun k => measLoopCodes (n k) (m k) (p k) (R k) (gs k))
      encUnary (encList encUnitaryOracleGateCode) := by
    have hflat := ComputableInPolyTime.flatMapWith hloopStep hstepPar
      (by fun_prop : ComputableInPolyTime (fun k => List.range (2 * R k))
        encUnary (encList encUnary))
    exact hflat.of_enc_eq fun _ => rfl
  have heqM : ComputableInPolyTime
      (fun k => eqMatchCodes (bBase (n k) (m k) (p k)) (eBase (n k) (m k) (p k) (R k)) (2 * R k))
      encUnary (encList encGateCode) := by
    have hpos : ComputableInPolyTime (fun k => decide (2 * R k = 0)) encUnary encBool := by fun_prop
    have hne : ComputableInPolyTime
        (fun k => ((false, eBase (n k) (m k) (p k) (R k), [bBase (n k) (m k) (p k)]) : GateCode) ::
          (List.range (2 * R k - 1)).flatMap fun j =>
            ([(false, eBase (n k) (m k) (p k) (R k) + j + 1, []),
              (false, eBase (n k) (m k) (p k) (R k) + j + 1, [bBase (n k) (m k) (p k) + j]),
              (false, eBase (n k) (m k) (p k) (R k) + j + 1, [bBase (n k) (m k) (p k) + j + 1])] :
              List GateCode))
        encUnary (encList encGateCode) := by
      have hhead : ComputableInPolyTime
          (fun k => ((false, eBase (n k) (m k) (p k) (R k), [bBase (n k) (m k) (p k)]) : GateCode))
          encUnary encGateCode :=
        (ComputableInPolyTime.const false).prod
          (heb.prod ((ComputableInPolyTime.cons encUnary).comp
            (hbb.prod (ComputableInPolyTime.const []))))
      have hbody : ComputableInPolyTime
          (fun q : (ℕ × ℕ) × ℕ =>
            ([(false, q.1.2 + q.2 + 1, []),
              (false, q.1.2 + q.2 + 1, [q.1.1 + q.2]),
              (false, q.1.2 + q.2 + 1, [q.1.1 + q.2 + 1])] : List GateCode))
          (encPair (encPair encUnary encUnary) encUnary) (encList encGateCode) := by fun_prop
      have htail := ComputableInPolyTime.flatMapWith hbody (hbb.prod heb)
        (by fun_prop : ComputableInPolyTime (fun k => List.range (2 * R k - 1))
          encUnary (encList encUnary))
      exact (ComputableInPolyTime.cons encGateCode).comp (hhead.prod htail)
    exact (hpos.ite' (ComputableInPolyTime.const []) hne).of_enc_eq fun k => by
      cases h2 : 2 * R k with
      | zero => simp [eqMatchCodes_zero]
      | succ r => simp [eqMatchCodes_succ]
  have hcnt : ComputableInPolyTime
      (fun k => Counter.codes (counterBase (n k) (m k) (p k) (R k)) (R k + 1)
        (fun s => eBase (n k) (m k) (p k) (R k) + s) (2 * R k))
      encUnary (encList encGateCode) := by
    have hfst := ComputableInPolyTime.fst encUnary encUnary
    have hsnd := ComputableInPolyTime.snd encUnary encUnary
    have hstage := Amplify.computableInPolyTime_stage (enc := encPair encUnary encUnary)
      (base := fun q => counterBase (n q.1) (m q.1) (p q.1) (R q.1))
      (T := fun q => R q.1 + 1)
      (b := fun q => eBase (n q.1) (m q.1) (p q.1) (R q.1) + q.2)
      (s := fun q => q.2)
      (hcb.comp hfst)
      (ComputableInPolyTime.unary_add.comp ((hR.comp hfst).prod (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.unary_add.comp ((heb.comp hfst).prod hsnd))
      hsnd
    have hinit : ComputableInPolyTime
        (fun k => ((false, counterBase (n k) (m k) (p k) (R k), []) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod (hcb.prod (ComputableInPolyTime.const []))
    have hflat := ComputableInPolyTime.flatMapWith hstage ComputableInPolyTime.id'
      (by fun_prop : ComputableInPolyTime (fun k => List.range (2 * R k))
        encUnary (encList encUnary))
    exact ((ComputableInPolyTime.cons encGateCode).comp (hinit.prod hflat)).of_enc_eq fun _ => by
      unfold Counter.codes; rfl
  have hswap : ComputableInPolyTime (fun k => swapCodes (outWire (n k) (m k) (p k) (R k)))
      encUnary (encList encGateCode) := by
    have hg1 : ComputableInPolyTime
        (fun k => ((false, 0, [outWire (n k) (m k) (p k) (R k)]) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod
        ((ComputableInPolyTime.const 0).prod
          ((ComputableInPolyTime.cons encUnary).comp (hout.prod (ComputableInPolyTime.const []))))
    have hg2 : ComputableInPolyTime
        (fun k => ((false, outWire (n k) (m k) (p k) (R k), [0]) : GateCode))
        encUnary encGateCode :=
      (ComputableInPolyTime.const false).prod
        (hout.prod (ComputableInPolyTime.const [0]))
    have hc := ComputableInPolyTime.cons encGateCode
    exact (hc.comp (hg1.prod (hc.comp (hg2.prod (hc.comp
      (hg1.prod (ComputableInPolyTime.const []))))))).of_enc_eq fun _ => rfl
  have hpost : ComputableInPolyTime
      (fun k => embedClassicalCodes (postClassicalCodes (n k) (m k) (p k) (R k)))
      encUnary (encList encUnitaryOracleGateCode) := by
    have happ := ComputableInPolyTime.listAppend encGateCode
    exact computableInPolyTime_embedClassicalCodes
      (happ.comp ((happ.comp (heqM.prod hcnt)).prod hswap))
  have happO := ComputableInPolyTime.listAppend encUnitaryOracleGateCode
  exact happO.comp ((happO.comp (hcopy.prod hmeas)).prod hpost)

end CircuitConstruction

end MarriottWatrous

/-! ### 8. Public API: `UniformUnitaryOracleVerifierFamily.strongAmplify` -/

namespace UniformUnitaryOracleVerifierFamily

open MarriottWatrous

/-- **Marriott–Watrous strong witness-preserving amplification** (`[MW05]`, Theorem 3.3):
amplifies a uniform unitary oracle verifier family `V` using `2 * R(n)` alternating measurements
while preserving the exact witness length `V.witnessLength n`. -/
def strongAmplify (V : UniformUnitaryOracleVerifierFamily) (R : ℕ → ℕ)
    (hR : ComputableInPolyTime R encUnary encUnary) : UniformUnitaryOracleVerifierFamily where
  width n := strongWidth n (V.width n) (V.witnessLength n) (R n)
  gates n := strongCodes n (V.width n) (V.witnessLength n) (R n) (V.gates n)
  witnessLength := V.witnessLength
  computableInPolyTime_width := by
    have hw := V.computableInPolyTime_width
    have hp := V.computableInPolyTime_witnessLength
    unfold strongWidth counterBase eBase bBase
    fun_prop
  computableInPolyTime_gates :=
    computableInPolyTime_strongCodes ComputableInPolyTime.id' V.computableInPolyTime_width
      V.computableInPolyTime_witnessLength hR V.computableInPolyTime_gates
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  le_width n := (V.le_width n).trans (strongWidth_ge n (V.width n) (V.witnessLength n) (R n)).1
  width_pos n := lt_of_lt_of_le (V.width_pos n)
    (strongWidth_ge n (V.width n) (V.witnessLength n) (R n)).1
  add_witnessLength_le n :=
    (V.add_witnessLength_le n).trans (strongWidth_ge n (V.width n) (V.witnessLength n) (R n)).1
  wellFormed n g hg := by
    set m := V.width n
    set p := V.witnessLength n
    set W := strongWidth n m p (R n)
    have hnp : n + p ≤ m := V.add_witnessLength_le n
    have hmW : m ≤ W := (strongWidth_ge n m p (R n)).1
    unfold strongCodes at hg
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · refine wellFormed_embedClassicalCodes ?_ g hg
      intro c hc; obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
      rw [List.mem_range] at hj
      exact ⟨rfl, by unfold W strongWidth counterBase eBase bBase; simp [WellFormed]; omega⟩
    · unfold measLoopCodes at hg
      obtain ⟨t, ht, hgt⟩ := List.mem_flatMap.mp hg
      rw [List.mem_range] at ht
      split_ifs at hgt with hev
      · simp only [List.mem_append, List.mem_singleton] at hgt
        rcases hgt with (hgt | rfl) | hgt
        · exact wellFormed_mono hmW (V.wellFormed n g hgt)
        · have hm0 : 0 < m := V.width_pos n
          exact by
            change GateCode.WellFormed W (false, bBase n m p + t, [0])
            unfold W strongWidth counterBase eBase bBase
            simp [WellFormed]; omega
        · exact wellFormed_mono hmW (wellFormed_oracleCircuitInv (V.wellFormed n) g hgt)
      · exact wellFormed_embedClassicalCodes
          (isClassical_checkPi0Codes hnp (by omega)
            (by unfold W strongWidth counterBase eBase; omega)) g hgt
    · exact wellFormed_embedClassicalCodes isClassical_postClassicalCodes g hg

private theorem sum_bernoulli (lam : ℝ) : ∑ c : Bool, (if c then lam else 1 - lam) = 1 := by
  simp

private theorem bernoulli_maj_ge {lam : ℝ} (_h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hge : 2 / 3 ≤ lam)
    (R : ℕ) :
    1 - (8 / 9 : ℝ) ^ R ≤
      ∑ e : Fin (2 * R) → Bool with R < (univ.filter fun j => e j = true).card,
        ∏ j : Fin (2 * R), if e j then lam else 1 - lam := by
  have hq : ∀ c : Bool, 0 ≤ if c then lam else 1 - lam := fun c => by cases c <;> simp <;> linarith
  have hbad := Cslib.sum_prod_le_of_card_filter_le (fun c : Bool => if c then lam else 1 - lam) hq
    (sum_bernoulli lam) {true} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * lam)) R
  simp only [mem_singleton] at hbad
  have htotal := (Fintype.sum_pow (fun c : Bool => if c then lam else 1 - lam) (2 * R)).symm
  rw [sum_bernoulli, one_pow, ← sum_filter_add_sum_filter_not univ
    (fun e : Fin (2 * R) → Bool => R < (univ.filter fun j => e j = true).card)] at htotal
  simp only [not_lt] at htotal
  linarith

private theorem bernoulli_maj_le {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (hle : lam ≤ 1 / 3)
    (R : ℕ) :
    (∑ e : Fin (2 * R) → Bool with R < (univ.filter fun j => e j = true).card,
        ∏ j : Fin (2 * R), if e j then lam else 1 - lam) ≤ (8 / 9 : ℝ) ^ R := by
  have hq : ∀ c : Bool, 0 ≤ if c then lam else 1 - lam := fun c => by cases c <;> simp <;> linarith
  have hbad := Cslib.sum_prod_le_of_card_filter_le (fun c : Bool => if c then lam else 1 - lam) hq
    (sum_bernoulli lam) {false} (by simpa using (by linarith : (2 : ℝ) ≤ 3 * (1 - lam))) R
  simp only [mem_singleton] at hbad
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => prod_nonneg fun j _ => hq _) hbad
  rw [mem_filter] at he ⊢
  refine ⟨mem_univ _, ?_⟩
  have hcard := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * R))))
    (fun j => e j = true)
  have heq : (univ.filter fun j => ¬e j = true) = univ.filter fun j => e j = false := by
    ext j; simp
  rw [heq, card_univ, Fintype.card_fin] at hcard
  omega

/-- **Strong completeness amplification (`[MW05]`, Theorem 3.3)**: if `V` accepts some unit witness
with probability `≥ 2 / 3`, then `V.strongAmplify R hR` accepts a unit witness of the **same**
length `V.witnessLength x.length` with probability `≥ 1 - (8 / 9) ^ R x.length`. -/
theorem exists_one_sub_le_acceptProb_strongAmplify (V : UniformUnitaryOracleVerifierFamily)
    (U : QuantumOracle) {R : ℕ → ℕ} (hR : ComputableInPolyTime R encUnary encUnary)
    {x : List Bool} {ψ : Qubits (V.witnessLength x.length)}
    (hψ : ‖ψ‖ = 1) (hacc : (2 : ℝ) / 3 ≤ V.acceptProb U x ψ) :
    ∃ φ : Qubits ((V.strongAmplify R hR).witnessLength x.length), ‖φ‖ = 1 ∧
      1 - (8 / 9 : ℝ) ^ R x.length ≤ (V.strongAmplify R hR).acceptProb U x φ := by
  obtain ⟨Q, hQ, heig, hspec, hamp⟩ := measureProb_strongCodes V U x (R x.length)
  let b := Matrix.IsHermitian.eigenvectorBasis hQ
  let lam := Matrix.IsHermitian.eigenvalues hQ
  have hsum_c : ∑ i, ‖(b.repr ψ) i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, LinearIsometryEquiv.norm_map, hψ, one_pow]
  -- Since `∑ ‖c_i‖² * λ_i ≥ 2/3` and `∑ ‖c_i‖² = 1`, some eigenvalue `λ_{i₀} ≥ 2/3`.
  have hex : ∃ i₀, (2 : ℝ) / 3 ≤ lam i₀ := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i, ‖(b.repr ψ) i‖ ^ 2 * lam i <
        ∑ i, ‖(b.repr ψ) i‖ ^ 2 * ((2 : ℝ) / 3) := by
      refine Finset.sum_lt_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hall i).le (sq_nonneg _)) ?_
      have hne : ∃ i, 0 < ‖(b.repr ψ) i‖ ^ 2 := by
        by_contra h0; push Not at h0
        have hzero : ∑ i, ‖(b.repr ψ) i‖ ^ 2 = 0 :=
          Finset.sum_eq_zero fun i _ => le_antisymm (h0 i) (sq_nonneg _)
        linarith
      obtain ⟨i₀, hi₀⟩ := hne
      exact ⟨i₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall i₀) hi₀⟩
    rw [← Finset.sum_mul, hsum_c, one_mul, ← hspec ψ] at hlt
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨b i₀, b.orthonormal.1 i₀, ?_⟩
  have h0 : 0 ≤ lam i₀ := by
    dsimp only [lam]; rw [heig i₀]; exact V.acceptProb_nonneg U x _
  have h1 : lam i₀ ≤ 1 := by
    dsimp only [lam]; rw [heig i₀]; exact V.acceptProb_le_one U x (b.orthonormal.1 i₀)
  unfold UniformUnitaryOracleVerifierFamily.strongAmplify
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq,
    UniformUnitaryOracleVerifierFamily.witnessQubits_eq]
  have hamp_i₀ := hamp (b i₀)
  have hrepr : ∀ i, ‖(hQ.eigenvectorBasis.repr (b i₀)) i‖ ^ 2 =
      if i = i₀ then 1 else 0 := fun i => by
    change ‖(b.repr (b i₀)) i‖ ^ 2 = if i = i₀ then 1 else 0
    rw [b.repr_self]
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  simp only [hrepr, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    at hamp_i₀
  rw [hamp_i₀]
  exact bernoulli_maj_ge h0 h1 hi₀ (R x.length)

/-- **Strong soundness amplification (`[MW05]`, Theorem 3.3)**: if `V` accepts every unit witness
with probability `≤ 1 / 3`, then `V.strongAmplify R hR` accepts every unit witness of the **same**
length `V.witnessLength x.length` with probability `≤ (8 / 9) ^ R x.length`. -/
theorem acceptProb_strongAmplify_le (V : UniformUnitaryOracleVerifierFamily) (U : QuantumOracle)
    {R : ℕ → ℕ} (hR : ComputableInPolyTime R encUnary encUnary)
    {x : List Bool} (hsound : ∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 →
      V.acceptProb U x ψ ≤ 1 / 3)
    (φ : Qubits ((V.strongAmplify R hR).witnessLength x.length)) (hφ : ‖φ‖ = 1) :
    (V.strongAmplify R hR).acceptProb U x φ ≤ (8 / 9 : ℝ) ^ R x.length := by
  unfold UniformUnitaryOracleVerifierFamily.strongAmplify at φ hφ ⊢
  dsimp only at φ hφ ⊢
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq,
    UniformUnitaryOracleVerifierFamily.witnessQubits_eq]
  obtain ⟨Q, hQ, heig, _, hamp⟩ := measureProb_strongCodes V U x (R x.length)
  let b := Matrix.IsHermitian.eigenvectorBasis hQ
  let lam := Matrix.IsHermitian.eigenvalues hQ
  have hsum_c : ∑ i, ‖(b.repr φ) i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map, hφ, one_pow]
  rw [hamp φ]
  calc ∑ i, ‖(b.repr φ) i‖ ^ 2 *
        (∑ e : Fin (2 * R x.length) → Bool with
            R x.length < (univ.filter fun j => e j = true).card,
          ∏ j : Fin (2 * R x.length), if e j then lam i else 1 - lam i)
      ≤ ∑ i, ‖(b.repr φ) i‖ ^ 2 * (8 / 9 : ℝ) ^ R x.length := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h0 : 0 ≤ lam i := by dsimp only [lam]; rw [heig i]; exact V.acceptProb_nonneg U x _
        have h1 : lam i ≤ 1 := by
          dsimp only [lam]; rw [heig i]; exact V.acceptProb_le_one U x (b.orthonormal.1 i)
        have hle : lam i ≤ 1 / 3 := by
          dsimp only [lam]; rw [heig i]; exact hsound _ (b.orthonormal.1 i)
        exact bernoulli_maj_le h0 h1 hle (R x.length)
    _ = (8 / 9 : ℝ) ^ R x.length := by rw [← Finset.sum_mul, hsum_c, one_mul]

/-- **Exponential strong error reduction for `QMA^U`**: for any polynomial-time computable exponent
`r : ℕ → ℕ`, there is a uniform unitary oracle verifier family `W` with the **exact same** witness
length `V.witnessLength` and error at most `2 ^ (-r n)` for every quantum oracle `U`. -/
theorem exists_strongAmplify_exp (V : UniformUnitaryOracleVerifierFamily)
    (r : ℕ → ℕ) (hr : ComputableInPolyTime r encUnary encUnary) :
    ∃ W : UniformUnitaryOracleVerifierFamily,
      W.witnessLength = V.witnessLength ∧
      (∀ (U : QuantumOracle) (x : List Bool) (ψ : Qubits (V.witnessLength x.length)),
        ‖ψ‖ = 1 → (2 : ℝ) / 3 ≤ V.acceptProb U x ψ →
        ∃ φ : Qubits (W.witnessLength x.length), ‖φ‖ = 1 ∧
          1 - ((2 : ℝ) ^ r x.length)⁻¹ ≤ W.acceptProb U x φ) ∧
      (∀ (U : QuantumOracle) (x : List Bool),
        (∀ ψ : Qubits (V.witnessLength x.length), ‖ψ‖ = 1 → V.acceptProb U x ψ ≤ 1 / 3) →
        ∀ φ : Qubits (W.witnessLength x.length), ‖φ‖ = 1 →
          W.acceptProb U x φ ≤ ((2 : ℝ) ^ r x.length)⁻¹) := by
  have hR : ComputableInPolyTime (fun n => 6 * r n) encUnary encUnary := by fun_prop
  refine ⟨V.strongAmplify (fun n => 6 * r n) hR, rfl, fun U x ψ hψ hacc => ?_,
    fun U x hsound φ hφ => ?_⟩
  · obtain ⟨φ, hφ, h⟩ := V.exists_one_sub_le_acceptProb_strongAmplify U hR hψ hacc
    exact ⟨φ, hφ, le_trans (by linarith [eight_ninths_pow_le (r x.length)]) h⟩
  · exact (V.acceptProb_strongAmplify_le U hR hsound φ hφ).trans (eight_ninths_pow_le (r x.length))

end UniformUnitaryOracleVerifierFamily

end Papers.arxiv_2504_19470
