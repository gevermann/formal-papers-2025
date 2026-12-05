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

public import Papers.arxiv_2504_19470.LLPYOracleItem1Soundness

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible

/-!
# Exact 8-Stage State Evolution of `llpyQMAVerifier` (Lemma 5.2 Item 1)

This module proves the exact unitary state evolution of each of the 8 stages of `llpyQMAVerifier`
(`llpyStep1LoadR`, `llpyStep2Grover`, `llpyStepHadE`, `llpyStep4PrepDual`, `llpyStep5CopyCE`,
`llpyStep6UncompC`, `llpyStepHadE`, `llpyStep8Check`), together with binary Poisson summation over
`dualBitCode n = Submodule.euclideanDual (primalBitCode n)`.

## Main definitions

* `Papers.arxiv_2504_19470.LLPY.llpyWriteState`: canonical basis state carrying `(x, e, r, c)`
  with clean ancillas.
* `Papers.arxiv_2504_19470.LLPY.bitDot`: mod-2 inner product count on bit vectors.
* `Papers.arxiv_2504_19470.LLPY.llpyBadSet`: error-word set `B` outside unique-decoding radius
  `13 / 25` from `0` or within `< 13 / 25` of a nonzero dual codeword.

## Main results

* `Papers.arxiv_2504_19470.LLPY.eval_llpyStep1LoadR_ket`,
  `eval_llpyStep2Grover_block`, `eval_llpyStepHadE_ket`, `eval_llpyStep4PrepDual_ket`,
  `eval_llpyStep5CopyCE_ket`, `eval_llpyStep6UncompC_ket_good`,
  `eval_llpyStep8Check_ket_accept`: exact stage-by-stage action of `llpyQMAVerifier`.
* `Papers.arxiv_2504_19470.LLPY.sum_sign_dualBitCode`: exact character-orthogonality / Poisson
  summation identity for `dualBitCode n`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits.Boolean Finset
open scoped BigOperators

/-! ### 1. Canonical Basis State and Hadamard Walsh–Fourier Action -/

/-- Canonical basis state on `llpyVerifierWidth n` qubits holding input `x`, witness register `e`,
sampled index `r`, dual register `c`, and `false` on all ancillas (`hdrPos`, `diffPos`, `minusQ`,
`inPos`, `outPos`, `scrPos`). -/
@[expose] noncomputable def llpyWriteState (n : ℕ) (x : List Bool)
    (e : Fin (llpyWordBits n) → Bool) (r : Fin n → Bool)
    (c : Fin (llpyWordBits n) → Bool) : Fin (llpyVerifierWidth n) → Bool := fun p =>
  if p.1 < n then x.getD p.1 false
  else if h1 : llpyEPos n ≤ p.1 ∧ p.1 < llpyEPos n + llpyWordBits n then
    e ⟨p.1 - llpyEPos n, by omega⟩
  else if h2 : llpyRPos n ≤ p.1 ∧ p.1 < llpyRPos n + n then
    r ⟨p.1 - llpyRPos n, by omega⟩
  else if h3 : llpyCPos n ≤ p.1 ∧ p.1 < llpyCPos n + llpyWordBits n then
    c ⟨p.1 - llpyCPos n, by omega⟩
  else false

theorem readBit_llpyWriteState (n : ℕ) (x : List Bool) (e : Fin (llpyWordBits n) → Bool)
    (r : Fin n → Bool) (c : Fin (llpyWordBits n) → Bool) (p : ℕ) :
    readBit (llpyWriteState n x e r c) p =
      if p < n then x.getD p false
      else if h1 : llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n then
        e ⟨p - llpyEPos n, by omega⟩
      else if h2 : llpyRPos n ≤ p ∧ p < llpyRPos n + n then
        r ⟨p - llpyRPos n, by omega⟩
      else if h3 : llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n then
        c ⟨p - llpyCPos n, by omega⟩
      else false := by
  by_cases hp : p < llpyVerifierWidth n
  · rw [readBit_of_lt _ hp]; rfl
  · rw [readBit_of_le _ (by omega)]
    have hlt : llpyCPos n + llpyWordBits n < llpyVerifierWidth n := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]; omega
    have h1 : ¬(p < n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq] at hp; omega
    have h2 : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq] at hp
      simp only [llpyEPos_eq]; omega
    have h3 : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq] at hp
      omega
    have h4 : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n) := by omega
    simp [h1, h2, h3, h4]

theorem llpyWriteState_eq_glue {n : ℕ} {x : List Bool} (hx : x.length = n)
    (e : Fin (llpyWordBits n) → Bool) :
    llpyWriteState n x e (fun _ => false) (fun _ => false) =
      glue (llpyQMAVerifier.witnessQubits n) (hx ▸ e) (inputState (llpyVerifierWidth n) x) := by
  subst hx
  let n := x.length
  let emb : Fin (llpyWordBits n) ↪ Fin (llpyVerifierWidth n) :=
    blockEmb n (llpyQMAVerifier.add_witnessLength_le n)
  change llpyWriteState n x e (fun _ => false) (fun _ => false) =
    glue emb e (inputState (llpyVerifierWidth n) x)
  refine funext_readBit fun p => ?_
  rw [readBit_llpyWriteState]
  by_cases hp : p < llpyVerifierWidth n
  · rw [readBit_of_lt (glue emb e (inputState (llpyVerifierWidth n) x)) hp]
    by_cases h1 : p < n
    · rw [ite_eq_left h1, glue_of_not _ _ _ (fun i hi => by
        have hval : i.1 + n = p := congrArg Fin.val hi
        omega)]
      simp [inputState]
    · rw [ite_eq_right h1]
      by_cases h2 : llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n
      · rw [dite_eq_left h2]
        have heq : (⟨p, hp⟩ : Fin (llpyVerifierWidth n)) =
            emb ⟨p - n, by simp only [llpyEPos_eq] at h2; omega⟩ := by
          ext; change p = (p - n) + n
          simp only [llpyEPos_eq] at h2; omega
        rw [heq, glue_apply_emb]; rfl
      · rw [dite_eq_right h2]
        rw [glue_of_not _ _ _ (fun i hi => by
          have hval : i.1 + n = p := congrArg Fin.val hi
          have hi2 : i.1 < llpyWordBits n := i.2
          simp only [llpyEPos_eq] at h2; omega)]
        simp only [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : x.length ≤ p), Option.getD_none]
        split_ifs <;> rfl
  · rw [readBit_of_le (glue emb e (inputState (llpyVerifierWidth n) x)) (by omega)]
    have hlt : llpyCPos n + llpyWordBits n < llpyVerifierWidth n := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq]; omega
    have h1 : ¬(p < n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq] at hp; omega
    have h2 : ¬(llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq] at hp
      simp only [llpyEPos_eq]; omega
    have h3 : ¬(llpyRPos n ≤ p ∧ p < llpyRPos n + n) := by
      simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq,
        llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq] at hp
      omega
    have h4 : ¬(llpyCPos n ≤ p ∧ p < llpyCPos n + llpyWordBits n) := by omega
    simp [h1, h2, h3, h4]

/-- Bitwise inner product `∑ k, (a k && b k).toNat` on `Fin m → Bool`. -/
@[expose] def bitDot {m : ℕ} (a b : Fin m → Bool) : ℕ :=
  ∑ k : Fin m, if a k && b k then 1 else 0

theorem bitDot_eq {m : ℕ} (a b : Fin m → Bool) :
    bitDot a b = ∑ k : Fin m, if a k && b k then 1 else 0 := rfl

theorem neg_one_pow_bitDot_eq_prod {m : ℕ} (a b : Fin m → Bool) :
    (-1 : ℂ) ^ bitDot a b = ∏ k : Fin m, if a k && b k then (-1 : ℂ) else 1 := by
  unfold bitDot
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem neg_one_pow_bitDot_zmod2 {m : ℕ} (a b : Fin m → Bool) :
    (-1 : ℂ) ^ bitDot a b =
      if (fun k => bitToZ2 (a k)) ⬝ᵥ (fun k => bitToZ2 (b k)) = (0 : ZMod 2) then 1 else -1 := by
  have hcast : ((bitDot a b : ℕ) : ZMod 2) =
      (fun k => bitToZ2 (a k)) ⬝ᵥ (fun k => bitToZ2 (b k)) := by
    unfold bitDot dotProduct
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    cases a k <;> cases b k <;> decide
  rw [← hcast]
  rcases Nat.even_or_odd (bitDot a b) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hz : ((bitDot a b : ℕ) : ZMod 2) = 0 := by
      rw [hr]; push_cast; exact CharTwo.add_self_eq_zero _
    rw [hz, ite_eq_left rfl, hr, ← two_mul, pow_mul]; simp
  · have h1 : ((bitDot a b : ℕ) : ZMod 2) = 1 := by
      rw [hr]; push_cast
      have h2 : (2 : ZMod 2) = 0 := rfl
      rw [h2, zero_mul, zero_add]
    rw [h1, ite_eq_right one_ne_zero, hr, pow_add, pow_mul]
    simp [show (-1 : ℂ) ^ 2 = 1 by norm_num]

/-- Applying `H` on a contiguous range `[base, base + m)` of qubits acts as the exact
Walsh–Hadamard transform `2^{-m/2} ∑_{s'} (-1)^{s · s'} |s'⟩`. -/
theorem eval_hadamard_range_ket {W base m : ℕ} (U : QuantumOracle) (hbm : base + m ≤ W)
    (X : Fin W → Bool) :
    (ofOracleCodes W U ((List.range m).map fun k =>
        UnitaryOracleGateCode.gate (false, true, base + k, []))).eval (ket X) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m •
        ∑ s : Fin m → Bool,
          (-1 : ℂ) ^ bitDot (fun k : Fin m => X ⟨base + k.1, by omega⟩) s •
            ket (fun p : Fin W =>
              if h : base ≤ p.1 ∧ p.1 < base + m then s ⟨p.1 - base, by omega⟩ else X p) := by
  induction m generalizing X with
  | zero =>
    simp only [List.range_zero, List.map_nil, ofOracleCodes_nil, Circuit.eval_nil, pow_zero,
      one_smul]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp only [bitDot, Finset.univ_eq_empty, Finset.sum_empty, pow_zero, one_smul]
      congr 1; funext p; rw [dite_eq_right (by omega)]
    · intro s _ hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, ofOracleCodes_append,
      Circuit.eval_append, ih (by omega) X, map_smul, map_sum]
    have hq_lt : base + m < W := by omega
    let qFin : Fin W := ⟨base + m, hq_lt⟩
    have hH : GateCode.toPlacedGate? W (true, base + m, []) =
        some ⟨1, Gate.hadamard, ⟨![qFin], fun i j _ => Subsingleton.elim i j⟩⟩ := by
      simp [GateCode.toPlacedGate?, hq_lt, qFin]
    have hlast (Y : Fin W → Bool) :
        (ofOracleCodes W U [.gate (false, true, base + m, [])]).eval (ket Y) =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
            (ket (Function.update Y qFin false) +
              (if Y qFin then (-1 : ℂ) else 1) • ket (Function.update Y qFin true)) := by
      simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
        UnitaryOracleGateCode.toPlacedGate?_gate,
          PhaseGateCode.toPlacedGate?, hH,
        Circuit.eval_cons, Circuit.eval_nil]
      rw [GateCode.eval_toPlacedGate_hadamard_ket hH hq_lt, Fintype.sum_bool]
      cases hYq : Y qFin <;> simp [qFin, smul_add, smul_neg, add_comm]
    have hpow : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (m + 1) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := pow_succ _ m
    rw [hpow, ← smul_smul]
    congr 1
    simp_rw [map_smul, hlast, smul_comm (_ : ℂ) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)), ← Finset.smul_sum]
    congr 1
    -- Re-index `Fin (m + 1) → Bool` via `(Fin m → Bool) × Bool`.
    let eSnoc : (Fin m → Bool) × Bool ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p i => if h : i.1 < m then p.1 ⟨i.1, h⟩ else p.2
        invFun := fun s => (fun k => s ⟨k.1, by omega⟩, s ⟨m, Nat.lt_succ_self m⟩)
        left_inv := fun ⟨s, b⟩ => by ext <;> simp
        right_inv := fun s => by
          funext ⟨k, hk⟩
          by_cases h : k < m
          · simp [h]
          · have : k = m := by omega
            subst this; simp }
    conv_rhs => rw [← Equiv.sum_comp eSnoc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_bool, smul_add]
    conv_rhs => rw [add_comm]
    have hYq : (if h : base ≤ qFin.1 ∧ qFin.1 < base + m then s ⟨qFin.1 - base, by omega⟩
        else X qFin) = X qFin :=
      dite_eq_right (by dsimp only [qFin]; omega)
    rw [hYq]
    have hdot (b : Bool) :
        (-1 : ℂ) ^ bitDot (fun k : Fin (m + 1) => X ⟨base + k.1, by omega⟩) (eSnoc (s, b)) =
          (-1 : ℂ) ^ bitDot (fun k : Fin m => X ⟨base + k.1, by omega⟩) s *
            (if X qFin && b then (-1 : ℂ) else 1) := by
      rw [neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod, Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun k _ => ?_
        simp [eSnoc, k.2]
      · simp [eSnoc, qFin]
    have hket (b : Bool) :
        Function.update (fun p : Fin W =>
          if h : base ≤ p.1 ∧ p.1 < base + m then s ⟨p.1 - base, by omega⟩ else X p) qFin b =
        (fun p : Fin W =>
          if h : base ≤ p.1 ∧ p.1 < base + (m + 1) then eSnoc (s, b) ⟨p.1 - base, by omega⟩
          else X p) := by
      funext p
      by_cases hp : p = qFin
      · subst hp
        rw [Function.update_self, dite_eq_left (by dsimp only [qFin]; omega)]
        simp [eSnoc, qFin]
      · rw [Function.update_of_ne hp]
        have hpne : p.1 ≠ base + m := fun h => hp (Fin.ext h)
        by_cases h1 : base ≤ p.1 ∧ p.1 < base + m
        · rw [dite_eq_left h1, dite_eq_left (by omega)]
          simp [eSnoc, show p.1 - base < m by omega]
        · rw [dite_eq_right h1, dite_eq_right (by omega)]
    rw [hdot false, hdot true, hket false, hket true]
    cases X qFin <;> simp

/-! ### 2. Stage-by-Stage Unitary Action of `llpyQMAVerifier` -/

/-- **Stage 1**: if `O (type0Query n j.1) = r j` for all `j : Fin n`, then `llpyStep1LoadR n`
loads `r` into `rPos` while keeping `E` and all ancillas clean. -/
theorem eval_llpyStep1LoadR_ket {O : ClassicalOracle} {n : ℕ} {r : Fin n → Bool}
    (hO : ∀ j : Fin n, O (type0Query n j.1) = r j) (x : List Bool)
    (e : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O) (llpyStep1LoadR n)).eval
        (ket (llpyWriteState n x e (fun _ => false) (fun _ => false))) =
      ket (llpyWriteState n x e r (fun _ => false)) := by
  set W := llpyVerifierWidth n
  set hP := llpyHdrPos n
  set rP := llpyRPos n
  let iter (j : ℕ) : List UnitaryOracleGateCode :=
    let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
      if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []
    embedClassicalCodes setH ++
      oracleKickbackCodes (rP + j) ((List.range (n + 1)).map fun k => hP + k) ++
      embedClassicalCodes setH
  have hprefix (m : ℕ) (hm : m ≤ n) :
      (ofOracleCodes W (classicalPhaseOracle O) ((List.range m).flatMap iter)).eval
          (ket (llpyWriteState n x e (fun _ => false) (fun _ => false))) =
        ket (llpyWriteState n x e (fun j => if j.1 < m then r j else false) (fun _ => false)) := by
    induction m with
    | zero =>
      simp [ofOracleCodes_nil, Circuit.eval_nil]
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ofOracleCodes_append, Circuit.eval_append, ih (by omega)]
      let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
        if k ≠ 0 ∧ k ≠ m + 1 then [(false, hP + k, [])] else []
      have hsetH_cl : IsClassical W setH := IsClassical.flatMap fun k hk => by
        rw [List.mem_range] at hk
        split_ifs
        · intro c hc; obtain rfl := List.mem_singleton.mp hc
          refine ⟨rfl, ?_⟩
          simp only [WellFormed]
          unfold W hP; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq,
            llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq]
          simp; omega
        · intro c hc; simp at hc
      have hsetH_run (Z : Fin W → Bool) (p : ℕ) :
          readBit (classicalRun setH Z) p =
            if hP ≤ p ∧ p < hP + (n + 1) ∧ p ≠ hP ∧ p ≠ hP + m + 1 then !readBit Z p
            else readBit Z p := by
        have hread : ∀ g ∈ setH, ∀ g' ∈ setH, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
          obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hg'
          split_ifs at hc
          · obtain rfl := List.mem_singleton.mp hc; simp
          · simp at hc
        rw [readBit_classicalRun_of_forall_notMem hsetH_cl hread]
        have hfl : ∀ (t : ℕ) (acc : Bool),
            ((List.range t).flatMap fun k =>
              if k ≠ 0 ∧ k ≠ m + 1 then [(false, hP + k, [])] else []).foldl
                (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit Z))) acc =
              if hP ≤ p ∧ p < hP + t ∧ p ≠ hP ∧ p ≠ hP + m + 1 then !acc else acc := by
          intro t
          induction t with
          | zero =>
            intro acc
            simp only [List.range_zero, List.flatMap_nil, List.foldl_nil, add_zero,
              show ¬(hP ≤ p ∧ p < hP ∧ p ≠ hP ∧ p ≠ hP + m + 1) by omega, ↓reduceIte]
          | succ t iht =>
            intro acc
            rw [List.range_succ, List.flatMap_append, List.foldl_append, iht]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
            by_cases htcond : t ≠ 0 ∧ t ≠ m + 1
            · rw [ite_eq_left htcond]
              simp only [List.foldl_cons, List.foldl_nil, List.all_nil, Bool.and_true]
              by_cases hprev : hP ≤ p ∧ p < hP + t ∧ p ≠ hP ∧ p ≠ hP + m + 1
              · rw [ite_eq_left hprev, decide_eq_false (by omega : p ≠ hP + t), Bool.xor_false,
                  ite_eq_left (by omega)]
              · rw [ite_eq_right hprev]
                by_cases hpt : p = hP + t
                · subst hpt
                  rw [decide_eq_true rfl, Bool.xor_true, ite_eq_left (by omega)]
                · rw [decide_eq_false hpt, Bool.xor_false, ite_eq_right (by omega)]
            · rw [ite_eq_right htcond, List.foldl_nil]
              by_cases hprev : hP ≤ p ∧ p < hP + t ∧ p ≠ hP ∧ p ≠ hP + m + 1
              · rw [ite_eq_left hprev, ite_eq_left (by omega)]
              · rw [ite_eq_right hprev, ite_eq_right (by omega)]
        exact hfl (n + 1) (readBit Z p)
      set Z0 := llpyWriteState n x e (fun j => if j.1 < m then r j else false) (fun _ => false)
      set Z1 := classicalRun setH Z0
      have hrP_lt : rP + m < W := by
        unfold W rP; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq,
          llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq]; omega
      have hZ1_rm : Z1 ⟨rP + m, hrP_lt⟩ = false := by
        rw [← readBit_of_lt Z1 hrP_lt]
        dsimp only [Z1]
        rw [hsetH_run, ite_eq_right (by unfold hP rP; simp only [llpyHdrPos_eq]; omega),
          readBit_llpyWriteState]
        simp [show ¬(rP + m < n) by unfold rP; simp only [llpyRPos_eq]; omega,
          show ¬(llpyEPos n ≤ rP + m ∧ rP + m < llpyEPos n + llpyWordBits n) by
            unfold rP; simp only [llpyRPos_eq, llpyEPos_eq]; omega,
          show llpyRPos n ≤ rP + m ∧ rP + m < llpyRPos n + n by unfold rP; omega,
          show ¬(rP + m - llpyRPos n < m) by unfold rP; omega]
      have hq_eq : ((List.range (n + 1)).map fun k => hP + k).map (readBit Z1) =
          type0Query n m := by
        rw [List.map_map]
        refine List.ext_getElem (by rw [length_type0Query hm]; simp) fun k hk1 hk2 => ?_
        simp only [List.length_map, List.length_range] at hk1
        simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
        dsimp only [Z1]
        rw [hsetH_run]
        have hZ0_hk : readBit Z0 (hP + k) = false := by
          rw [readBit_llpyWriteState]
          have hpos : llpyEPos n = n ∧ rP = n + llpyWordBits n ∧ hP = rP + n ∧
              llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) ∧
              llpyInPos n = llpyMinusQ n + 1 ∧ llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
              llpyDiffPos n = hP + (n + 2) ∧ llpyRPos n = rP :=
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp [show ¬(hP + k < n) by omega,
            show ¬(llpyEPos n ≤ hP + k ∧ hP + k < llpyEPos n + llpyWordBits n) by omega,
            show ¬(llpyRPos n ≤ hP + k ∧ hP + k < llpyRPos n + n) by omega,
            show ¬(llpyCPos n ≤ hP + k ∧ hP + k < llpyCPos n + llpyWordBits n) by omega]
        rw [hZ0_hk]
        cases k with
        | zero => simp [type0Query_eq]
        | succ k' =>
          simp only [type0Query_eq, List.getElem_cons_succ]
          by_cases hk'm : k' < m
          · rw [ite_eq_left (by omega), List.getElem_append_left (by simp; omega),
              List.getElem_replicate]; rfl
          · by_cases hk'eq : k' = m
            · subst hk'eq
              rw [ite_eq_right (by omega), List.getElem_append_right (by simp)]
              simp
            · rw [ite_eq_left (by omega), List.getElem_append_right (by simp; omega)]
              have hget : ∀ (i : ℕ) (hi : i < (false :: List.replicate (n - 1 - m) true).length),
                  i ≠ 0 → (false :: List.replicate (n - 1 - m) true)[i] = true := by
                intro i hi hne
                cases i with
                | zero => exact absurd rfl hne
                | succ j => simp
              rw [hget _ _ (by simp; omega)]; rfl
      have hkick := eval_oracleKickbackCodes_ket O (W := W) (a := rP + m)
        (qs := (List.range (n + 1)).map fun k => hP + k) hrP_lt
        (fun q hq => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hk
          unfold W hP; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq,
            llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq]; omega)
        (by
          rw [List.nodup_cons]
          refine ⟨?_, (List.nodup_range).map fun a b h => by omega⟩
          intro hm'
          obtain ⟨k, _, heq⟩ :=
            List.mem_map.mp hm'; unfold hP rP at heq; simp only [llpyHdrPos_eq] at heq; omega)
        Z1 hZ1_rm
      rw [hq_eq, hO ⟨m, hm⟩] at hkick
      dsimp only [iter]
      rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
        eval_embedClassicalCodes_ket _ hsetH_cl]
      change (ofOracleCodes W (classicalPhaseOracle O) (embedClassicalCodes setH)).eval
          ((ofOracleCodes W (classicalPhaseOracle O)
            (oracleKickbackCodes (rP + m) _)).eval (ket Z1)) = _
      rw [hkick, eval_embedClassicalCodes_ket _ hsetH_cl]
      congr 1
      refine funext_readBit fun p => ?_
      rw [hsetH_run]
      by_cases hp : p = rP + m
      · subst hp
        rw [ite_eq_right (by unfold hP rP; simp only [llpyHdrPos_eq]; omega),
          readBit_of_lt _ hrP_lt,
          Function.update_self, readBit_llpyWriteState]
        simp [show ¬(rP + m < n) by unfold rP; simp only [llpyRPos_eq]; omega,
          show ¬(llpyEPos n ≤ rP + m ∧ rP + m < llpyEPos n + llpyWordBits n) by
            unfold rP; simp only [llpyRPos_eq, llpyEPos_eq]; omega,
          show llpyRPos n ≤ rP + m ∧ rP + m < llpyRPos n + n by unfold rP; omega,
          show rP + m - llpyRPos n = m by unfold rP; omega]
      · have hupd : readBit (Function.update Z1 ⟨rP + m, hrP_lt⟩ (r ⟨m, hm⟩)) p = readBit Z1 p := by
          by_cases hpW : p < W
          · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
              Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
        rw [hupd]
        dsimp only [Z1]
        rw [hsetH_run]
        have hself : (if hP ≤ p ∧ p < hP + (n + 1) ∧ p ≠ hP ∧ p ≠ hP + m + 1 then
              !(if hP ≤ p ∧ p < hP + (n + 1) ∧ p ≠ hP ∧ p ≠ hP + m + 1 then !readBit Z0 p
                else readBit Z0 p)
            else if hP ≤ p ∧ p < hP + (n + 1) ∧ p ≠ hP ∧ p ≠ hP + m + 1 then !readBit Z0 p
            else readBit Z0 p) = readBit Z0 p := by
          split_ifs <;> simp
        rw [hself, readBit_llpyWriteState, readBit_llpyWriteState]
        by_cases c1 : p < n
        · rw [ite_eq_left c1, ite_eq_left c1]
        · rw [ite_eq_right c1, ite_eq_right c1]
          by_cases c2 : llpyEPos n ≤ p ∧ p < llpyEPos n + llpyWordBits n
          · rw [dite_eq_left c2, dite_eq_left c2]
          · rw [dite_eq_right c2, dite_eq_right c2]
            by_cases c3 : llpyRPos n ≤ p ∧ p < llpyRPos n + n
            · rw [dite_eq_left c3, dite_eq_left c3]
              have hne : p - llpyRPos n ≠ m := by unfold rP at hp; omega
              have hiff : p - llpyRPos n < m ↔ p - llpyRPos n < m + 1 := by omega
              simp [hiff]
            · rw [dite_eq_right c3, dite_eq_right c3]
  change (ofOracleCodes W (classicalPhaseOracle O) ((List.range n).flatMap iter)).eval _ = _
  rw [hprefix n le_rfl]
  congr 1; funext p; unfold llpyWriteState
  split_ifs with h1 h2 h3 h4 <;> first | rfl | simp [show p.1 - llpyRPos n < n by omega]

/-- Single-block negative Grover reflection `-D_L = I - 2 |+^L⟩⟨+^L|` on `Fin L → Bool`
amplitudes. -/
@[expose] noncomputable def negGroverAmp {L : ℕ} (f : (Fin L → Bool) → ℂ) : (Fin L → Bool) → ℂ :=
  fun u => f u - ((2 : ℝ) / (2 : ℝ) ^ L : ℂ) * ∑ v : Fin L → Bool, f v

theorem negGroverAmp_apply {L : ℕ} (f : (Fin L → Bool) → ℂ) (u : Fin L → Bool) :
    negGroverAmp f u = f u - ((2 : ℝ) / (2 : ℝ) ^ L : ℂ) * ∑ v : Fin L → Bool, f v := rfl

private theorem llpyMinusQ_lt_width (n : ℕ) : llpyMinusQ n < llpyVerifierWidth n := by
  simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq, llpyInPos_eq]; omega

/-- Basis state with `llpyMinusQ n` set to `b` and all other ancillas clean. -/
private noncomputable def llpyWsM (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (e : Fin (llpyWordBits n) → Bool) (b : Bool) : Fin (llpyVerifierWidth n) → Bool :=
  Function.update (llpyWriteState n x e r (fun _ => false))
    ⟨llpyMinusQ n, llpyMinusQ_lt_width n⟩ b

private theorem llpyWsM_false (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (e : Fin (llpyWordBits n) → Bool) :
    llpyWsM n x r e false = llpyWriteState n x e r (fun _ => false) := by
  apply Function.update_eq_self_iff.mpr
  rw [← readBit_of_lt (llpyWriteState n x e r (fun _ => false)) (llpyMinusQ_lt_width n),
    readBit_llpyWriteState]
  have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧ llpyHdrPos n = llpyRPos n + n ∧
      llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp [show ¬(llpyMinusQ n < n) by omega,
    show ¬(llpyEPos n ≤ llpyMinusQ n ∧ llpyMinusQ n < llpyEPos n + llpyWordBits n) by omega,
    show ¬(llpyRPos n ≤ llpyMinusQ n ∧ llpyMinusQ n < llpyRPos n + n) by omega,
    show ¬(llpyCPos n ≤ llpyMinusQ n ∧ llpyMinusQ n < llpyCPos n + llpyWordBits n) by omega]

private theorem eval_llpyPrepMinus (U : QuantumOracle) (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (e : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U
        [.gate (false, false, llpyMinusQ n, []), .gate (false, true, llpyMinusQ n, [])]).eval
        (ket (llpyWriteState n x e r (fun _ => false))) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (llpyWsM n x r e false) - ket (llpyWsM n x r e true)) := by
  have hmQ_lt : llpyMinusQ n < llpyVerifierWidth n := llpyMinusQ_lt_width n
  let mQFin : Fin (llpyVerifierWidth n) := ⟨llpyMinusQ n, hmQ_lt⟩
  have hXcl : IsClassical (llpyVerifierWidth n) [(false, llpyMinusQ n, [])] := fun c hc => by
    obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hsplit : ([UnitaryOracleGateCode.gate (false, false, llpyMinusQ n, []),
      UnitaryOracleGateCode.gate (false, true, llpyMinusQ n, [])] : List UnitaryOracleGateCode) =
      embedClassicalCodes [(false, llpyMinusQ n, [])] ++
      ((List.range 1).map fun k =>
        UnitaryOracleGateCode.gate (false, true, llpyMinusQ n + k, [])) :=
    rfl
  rw [hsplit, ofOracleCodes_append, Circuit.eval_append, eval_embedClassicalCodes_ket _ hXcl,
    eval_hadamard_range_ket U (by omega : llpyMinusQ n + 1 ≤ llpyVerifierWidth n)]
  have hstepX : classicalRun [(false, llpyMinusQ n, [])] (llpyWriteState n x e r (fun _ => false)) =
      llpyWsM n x r e true := by
    refine funext_readBit fun p => ?_
    rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep]
    by_cases hp : p = llpyMinusQ n
    · subst hp
      rw [readBit_of_lt _ hmQ_lt, readBit_of_lt _ hmQ_lt, ← llpyWsM_false n x r e]
      dsimp only [llpyWsM]
      rw [Function.update_self, Function.update_self]
      simp [hmQ_lt]
    · simp only [target_mk, controls_mk, hp, false_and, decide_false, Bool.false_and,
        Bool.xor_false]
      by_cases hpW : p < llpyVerifierWidth n
      · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  rw [hstepX, pow_one]
  congr 1
  let e1 : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b, invFun := fun s => s 0,
      left_inv := fun _ => rfl, right_inv := fun s => funext fun i => by fin_cases i; rfl }
  rw [← Equiv.sum_comp e1, Fintype.sum_bool, add_comm]
  have h0 : (fun p : Fin (llpyVerifierWidth n) =>
      if h : llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1 then
        e1 false ⟨p.1 - llpyMinusQ n, by omega⟩
      else llpyWsM n x r e true p) = llpyWsM n x r e false := by
    funext p; by_cases hp : p = mQFin
    · subst hp; simp [llpyWsM, mQFin, e1]
    · have : ¬(llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1) :=
        fun h => hp (Fin.ext (by dsimp only [mQFin]; omega))
      rw [dite_eq_right this]; simp only [llpyWsM]
      rw [Function.update_of_ne hp, Function.update_of_ne hp]
  have h1 : (fun p : Fin (llpyVerifierWidth n) =>
      if h : llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1 then e1 true ⟨p.1 - llpyMinusQ n, by omega⟩
      else llpyWsM n x r e true p) = llpyWsM n x r e true := by
    funext p; by_cases hp : p = mQFin
    · subst hp; simp [llpyWsM, mQFin, e1]
    · have : ¬(llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1) :=
        fun h => hp (Fin.ext (by dsimp only [mQFin]; omega))
      rw [dite_eq_right this]
  have hd0 : bitDot (fun k : Fin 1 => llpyWsM n x r e true ⟨llpyMinusQ n + k.1, by omega⟩)
      (e1 false) = 0 := by
    simp [bitDot, e1]
  have hd1 : bitDot (fun k : Fin 1 => llpyWsM n x r e true ⟨llpyMinusQ n + k.1, by omega⟩)
      (e1 true) = 1 := by
    simp [bitDot, e1, llpyWsM]
  rw [h0, h1, hd0, hd1]; simp [sub_eq_add_neg]

private theorem eval_llpyUncompMinus (U : QuantumOracle) (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (e : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U
        [.gate (false, true, llpyMinusQ n, []), .gate (false, false, llpyMinusQ n, [])]).eval
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          (ket (llpyWsM n x r e false) - ket (llpyWsM n x r e true))) =
      ket (llpyWriteState n x e r (fun _ => false)) := by
  have hmQ_lt : llpyMinusQ n < llpyVerifierWidth n := llpyMinusQ_lt_width n
  let mQFin : Fin (llpyVerifierWidth n) := ⟨llpyMinusQ n, hmQ_lt⟩
  have hXcl : IsClassical (llpyVerifierWidth n) [(false, llpyMinusQ n, [])] := fun c hc => by
    obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hHH (φ : Qubits (llpyVerifierWidth n)) :
      (ofOracleCodes (llpyVerifierWidth n) U [.gate (false, true, llpyMinusQ n, [])]).eval
        ((ofOracleCodes (llpyVerifierWidth n) U [.gate (false, true, llpyMinusQ n, [])]).eval φ) =
        φ := by
    conv_lhs => rw [← sum_smul_ket φ]
    conv_rhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have h1 : ([UnitaryOracleGateCode.gate (false, true, llpyMinusQ n, [])] :
        List UnitaryOracleGateCode) =
        ((List.range 1).map fun k =>
          UnitaryOracleGateCode.gate (false, true, llpyMinusQ n + k, [])) := rfl
    rw [h1, eval_hadamard_range_ket U (by omega : llpyMinusQ n + 1 ≤ llpyVerifierWidth n),
      map_smul, map_sum]
    simp_rw [map_smul,
      eval_hadamard_range_ket U (by omega : llpyMinusQ n + 1 ≤ llpyVerifierWidth n)]
    let e1 : Bool ≃ (Fin 1 → Bool) :=
      { toFun := fun b _ => b, invFun := fun s => s 0,
        left_inv := fun _ => rfl, right_inv := fun s => funext fun i => by fin_cases i; rfl }
    simp only [pow_one]
    simp_rw [smul_comm ((-1 : ℂ) ^ _) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)), ← Finset.smul_sum, smul_smul]
    have hhalf : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      norm_cast; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [hhalf]
    conv_lhs => arg 2; rw [← Equiv.sum_comp e1, Fintype.sum_bool]
    simp_rw [← Equiv.sum_comp e1, Fintype.sum_bool]
    have hupd (Y : Fin (llpyVerifierWidth n) → Bool) (b : Bool) :
        (fun p : Fin (llpyVerifierWidth n) =>
          if h : llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1 then b else Y p) =
          Function.update Y mQFin b := by
      funext p; by_cases hp : p = mQFin
      · subst hp; simp [mQFin]
      · have : ¬(llpyMinusQ n ≤ p.1 ∧ p.1 < llpyMinusQ n + 1) :=
          fun h => hp (Fin.ext (by dsimp only [mQFin]; omega))
        rw [dite_eq_right this, Function.update_of_ne hp]
    have hmQ_mem : llpyMinusQ n ≤ llpyMinusQ n ∧ llpyMinusQ n < llpyMinusQ n + 1 := by omega
    simp only [e1, Equiv.coe_fn_mk, hupd, bitDot, Fin.sum_univ_one, Fin.val_zero, add_zero,
      hmQ_mem, Function.update_idem]
    cases hz : z mQFin
    · have hz0 : Function.update z mQFin false = z := Function.update_eq_self_iff.mpr hz.symm
      ext y; by_cases hy : y = z <;> simp [hz, hz0, hy]; norm_num
    · have hz1 : Function.update z mQFin true = z := Function.update_eq_self_iff.mpr hz.symm
      ext y; by_cases hy : y = z <;> simp [hz, hz1, hy]; norm_num
  have hXX (z : Fin (llpyVerifierWidth n) → Bool) :
      (ofOracleCodes (llpyVerifierWidth n) U [.gate (false, false, llpyMinusQ n, [])]).eval
        ((ofOracleCodes (llpyVerifierWidth n) U [.gate (false, false, llpyMinusQ n, [])]).eval
          (ket z)) = ket z := by
    change (ofOracleCodes (llpyVerifierWidth n) U
        (embedClassicalCodes [(false, llpyMinusQ n, [])])).eval
      ((ofOracleCodes (llpyVerifierWidth n) U
        (embedClassicalCodes [(false, llpyMinusQ n, [])])).eval (ket z)) = ket z
    rw [eval_embedClassicalCodes_ket _ hXcl, eval_embedClassicalCodes_ket _ hXcl]
    congr 1
    refine funext_readBit fun p => ?_
    simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_nil, Bool.and_true]
    by_cases hp : p = llpyMinusQ n <;> simp [hp, hmQ_lt]
  rw [← eval_llpyPrepMinus U n x r e]
  rw [show ([UnitaryOracleGateCode.gate (false, true, llpyMinusQ n, []),
      .gate (false, false, llpyMinusQ n, [])] : List UnitaryOracleGateCode) =
      [.gate (false, true, llpyMinusQ n, [])] ++ [.gate (false, false, llpyMinusQ n, [])] by rfl,
    show ([UnitaryOracleGateCode.gate (false, false, llpyMinusQ n, []),
      .gate (false, true, llpyMinusQ n, [])] : List UnitaryOracleGateCode) =
      [.gate (false, false, llpyMinusQ n, [])] ++ [.gate (false, true, llpyMinusQ n, [])] by rfl,
    ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
    hHH, hXX]

private theorem classicalRun_update_comm {W : ℕ} (qFin : Fin W) (val : Bool)
    (gs : List GateCode) (hno : ∀ g ∈ gs, g.2.1 ≠ qFin.1 ∧ qFin.1 ∉ g.2.2) (Z : Fin W → Bool) :
    classicalRun gs (Function.update Z qFin val) =
      Function.update (classicalRun gs Z) qFin val := by
  induction gs generalizing Z with
  | nil => rfl
  | cons g gs ih =>
    rw [classicalRun_cons, classicalRun_cons]
    have h1 := hno g List.mem_cons_self
    have hstep : classicalStep g (Function.update Z qFin val) =
        Function.update (classicalStep g Z) qFin val := by
      refine funext_readBit fun q => ?_
      have hall : g.2.2.all (readBit (Function.update Z qFin val)) = g.2.2.all (readBit Z) := by
        have hmem : ∀ c ∈ g.2.2, readBit (Function.update Z qFin val) c = readBit Z c := by
          intro c hc
          have hne : c ≠ qFin.1 := fun h => h1.2 (h ▸ hc)
          by_cases hcW : c < W
          · rw [readBit_of_lt _ hcW, readBit_of_lt _ hcW,
              Function.update_of_ne (fun h => hne (congrArg Fin.val h))]
          · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
        generalize g.2.2 = cs at hmem ⊢
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          simp only [List.all_cons]
          rw [hmem c List.mem_cons_self,
            ihc fun c' hc' => hmem c' (List.mem_cons_of_mem _ hc')]
      rw [readBit_classicalStep]
      by_cases hqm : q = qFin.1
      · subst hqm
        rw [readBit_of_lt _ qFin.2, Function.update_self, readBit_of_lt _ qFin.2,
          Function.update_self]
        have hne : qFin.1 ≠ g.2.1 := h1.1.symm
        simp [hne]
      · by_cases hqW : q < W
        · rw [readBit_of_lt _ hqW, Function.update_of_ne (fun h => hqm (congrArg Fin.val h)),
            readBit_of_lt _ hqW, Function.update_of_ne (fun h => hqm (congrArg Fin.val h)),
            ← readBit_of_lt (classicalStep g Z) hqW, readBit_classicalStep,
            ← readBit_of_lt Z hqW, hall]
        · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
          simp [show ¬(q = g.2.1 ∧ g.2.1 < W) by omega]
    rw [hstep]
    exact ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg')) _

private theorem eval_llpyBlockMidKick (U : QuantumOracle) (n : ℕ) (x : List Bool)
    (r : Fin n → Bool) (i : Fin n) (e : Fin (llpyWordBits n) → Bool) (b : Bool) :
    let bPos := llpyEPos n + i.1 * llpyBlockBits n
    let xB : List GateCode := (List.range (llpyBlockBits n)).map fun k => (false, bPos + k, [])
    let prefAnd : List GateCode :=
      (false, llpyDiffPos n, []) :: (List.range (llpyBlockBits n)).map fun k =>
        (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])
    let kick : List GateCode := [(false, llpyMinusQ n, [llpyRPos n + i.1,
      llpyDiffPos n + llpyBlockBits n])]
    (ofOracleCodes (llpyVerifierWidth n) U (embedClassicalCodes
        (xB ++ prefAnd ++ kick ++ prefAnd.reverse ++ xB))).eval (ket (llpyWsM n x r e b)) =
      ket (llpyWsM n x r e (b ^^ (r i && decide (llpyBlockOfWord n e i = fun _ => false)))) := by
  intro bPos xB prefAnd kick
  have hmQ_lt : llpyMinusQ n < llpyVerifierWidth n := llpyMinusQ_lt_width n
  let mQFin : Fin (llpyVerifierWidth n) := ⟨llpyMinusQ n, hmQ_lt⟩
  have hbi : i.1 * llpyBlockBits n + llpyBlockBits n ≤ llpyWordBits n := by
    have : i.1 + 1 ≤ n := i.2; simp only [llpyWordBits_eq]; nlinarith
  have hpos : llpyEPos n = n ∧ llpyRPos n = n + llpyWordBits n ∧
      llpyHdrPos n = llpyRPos n + n ∧ llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧ llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbPos_eq : bPos = llpyEPos n + i.1 * llpyBlockBits n := rfl
  have hxB_cl : IsClassical (llpyVerifierWidth n) xB := fun c hc => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
    exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hpref_cl : IsClassical (llpyVerifierWidth n) prefAnd :=
    IsClassical.cons.mpr ⟨⟨rfl, by simp [WellFormed]; omega⟩, fun c hc => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
      exact ⟨rfl, by simp [WellFormed]; omega⟩⟩
  have hkick_cl : IsClassical (llpyVerifierWidth n) kick := fun c hc => by
    obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by simp [WellFormed]; omega⟩
  have hall_cl :
      IsClassical (llpyVerifierWidth n) (xB ++ prefAnd ++ kick ++ prefAnd.reverse ++ xB) := by
    simp only [IsClassical.append]
    exact ⟨⟨⟨⟨hxB_cl, hpref_cl⟩, hkick_cl⟩, isClassical_reverse hpref_cl⟩, hxB_cl⟩
  rw [eval_embedClassicalCodes_ket _ hall_cl]
  congr 1
  have hxB_run (Z : Fin (llpyVerifierWidth n) → Bool) (p : ℕ) :
      readBit (classicalRun xB Z) p =
        if bPos ≤ p ∧ p < bPos + llpyBlockBits n then !readBit Z p else readBit Z p := by
    have hread : ∀ g ∈ xB, ∀ g' ∈ xB, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'; simp
    rw [readBit_classicalRun_of_forall_notMem hxB_cl hread, List.foldl_map]
    change (List.range (llpyBlockBits n)).foldl
      (fun b k => b ^^ (decide (p = bPos + k) && [].all (readBit Z))) (readBit Z p) = _
    by_cases hp : bPos ≤ p ∧ p < bPos + llpyBlockBits n
    · rw [ite_eq_left hp]
      have hfold := foldl_xor_range (llpyBlockBits n) (p - bPos)
        (fun k => decide (p = bPos + k) && [].all (readBit Z)) (readBit Z p)
        (fun k _ hne => by simp [show p ≠ bPos + k by omega])
      rw [hfold, decide_eq_true (by omega : p - bPos < llpyBlockBits n),
        decide_eq_true (by omega : p = bPos + (p - bPos)), List.all_nil, Bool.and_true,
        Bool.true_and, Bool.xor_true]
    · rw [ite_eq_right hp]
      have hfold := foldl_xor_range (llpyBlockBits n) (llpyBlockBits n)
        (fun k => decide (p = bPos + k) && [].all (readBit Z)) (readBit Z p)
        (fun k hk _ => by simp [show p ≠ bPos + k by omega])
      rw [hfold, decide_eq_false (lt_irrefl (llpyBlockBits n)), Bool.false_and, Bool.xor_false]
  set Z1 := classicalRun xB (llpyWsM n x r e b)
  have hpref_run (t : ℕ) (ht : t ≤ llpyBlockBits n) :
      let Y := classicalRun ((false, llpyDiffPos n, []) :: (List.range t).map fun k =>
        (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])) Z1
      readBit Y (llpyDiffPos n + t) =
        decide (∀ k : Fin (llpyBlockBits n), k.1 < t → llpyBlockOfWord n e i k = false) ∧
      ∀ q, (q < llpyDiffPos n ∨ llpyDiffPos n + t < q) → readBit Y q = readBit Z1 q := by
    induction t with
    | zero =>
      simp only [List.range_zero, List.map_nil, classicalRun_cons, classicalRun_nil, add_zero]
      have hdP0 : readBit Z1 (llpyDiffPos n) = false := by
        rw [hxB_run, ite_eq_right (by omega),
          readBit_of_lt _ (by omega : llpyDiffPos n < llpyVerifierWidth n)]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          ← readBit_of_lt (llpyWriteState n x e r (fun _ => false))
            (by omega : llpyDiffPos n < llpyVerifierWidth n),
          readBit_llpyWriteState]
        simp [show ¬(llpyDiffPos n < n) by omega,
          show ¬(llpyEPos n ≤ llpyDiffPos n ∧
            llpyDiffPos n < llpyEPos n + llpyWordBits n) by omega,
          show ¬(llpyRPos n ≤ llpyDiffPos n ∧ llpyDiffPos n < llpyRPos n + n) by omega,
          show ¬(llpyCPos n ≤ llpyDiffPos n ∧
            llpyDiffPos n < llpyCPos n + llpyWordBits n) by omega]
      refine ⟨by rw [readBit_classicalStep, hdP0]
                 simp [show llpyDiffPos n < llpyVerifierWidth n by omega],
        fun q hq => by rw [readBit_classicalStep]; simp [show q ≠ llpyDiffPos n by omega]⟩
    | succ t ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [List.range_succ, List.map_append, List.map_singleton, ← List.cons_append,
        classicalRun_append, classicalRun_cons, classicalRun_nil]
      set Yprev := classicalRun ((false, llpyDiffPos n, []) :: (List.range t).map fun k =>
        (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])) Z1
      have hYprev_t1 : readBit Yprev (llpyDiffPos n + t + 1) = false := by
        rw [ih2 (llpyDiffPos n + t + 1) (Or.inr (by omega)), hxB_run, ite_eq_right (by omega),
          readBit_of_lt _ (by omega : llpyDiffPos n + t + 1 < llpyVerifierWidth n)]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          ← readBit_of_lt (llpyWriteState n x e r (fun _ => false))
            (by omega : llpyDiffPos n + t + 1 < llpyVerifierWidth n),
          readBit_llpyWriteState]
        simp [show ¬(llpyDiffPos n + t + 1 < n) by omega,
          show ¬(llpyEPos n ≤ llpyDiffPos n + t + 1 ∧
            llpyDiffPos n + t + 1 < llpyEPos n + llpyWordBits n) by omega,
          show ¬(llpyRPos n ≤ llpyDiffPos n + t + 1 ∧
            llpyDiffPos n + t + 1 < llpyRPos n + n) by omega,
          show ¬(llpyCPos n ≤ llpyDiffPos n + t + 1 ∧
            llpyDiffPos n + t + 1 < llpyCPos n + llpyWordBits n) by omega]
      have hYprev_bt : readBit Yprev (bPos + t) = !(llpyBlockOfWord n e i ⟨t, by omega⟩) := by
        rw [ih2 (bPos + t) (Or.inl (by omega)), hxB_run, ite_eq_left (by omega),
          readBit_of_lt _ (by omega : bPos + t < llpyVerifierWidth n)]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne
            (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
          ← readBit_of_lt (llpyWriteState n x e r (fun _ => false))
            (by omega : bPos + t < llpyVerifierWidth n),
          readBit_llpyWriteState,
          ite_eq_right (by omega : ¬(bPos + t < n)),
          dite_eq_left (by omega : llpyEPos n ≤ bPos + t ∧ bPos + t < llpyEPos n + llpyWordBits n)]
        simp only [llpyBlockOfWord_apply]
        congr 2; ext
        rw [blockBitEquiv_apply_val]; dsimp only [bPos]; omega
      constructor
      · rw [show llpyDiffPos n + (t + 1) = llpyDiffPos n + t + 1 by omega, readBit_classicalStep]
        simp only [target_mk, controls_mk,
          show llpyDiffPos n + t + 1 < llpyVerifierWidth n by omega, and_true, decide_true,
          List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, hYprev_t1, Bool.false_xor,
          ih1, hYprev_bt]
        by_cases h1 : ∀ k : Fin (llpyBlockBits n), k.1 < t → llpyBlockOfWord n e i k = false
        · by_cases h2 : llpyBlockOfWord n e i ⟨t, by omega⟩ = false
          · rw [decide_eq_true h1, h2]; simp only [Bool.not_false, Bool.and_true]
            exact (decide_eq_true fun k hk => by
              rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with heq | hlt
              · convert h2 using 2; exact Fin.ext heq
              · exact h1 k hlt).symm
          · have h2t : llpyBlockOfWord n e i ⟨t, by omega⟩ = true :=
              Bool.eq_true_of_not_eq_false h2
            rw [decide_eq_true h1, h2t]; simp only [Bool.not_true, Bool.and_false]
            exact (decide_eq_false fun ha => h2 (ha ⟨t, by omega⟩ (Nat.lt_succ_self t))).symm
        · rw [decide_eq_false h1, Bool.false_and]
          exact (decide_eq_false fun ha => h1 fun k hk => ha k (Nat.lt_succ_of_lt hk)).symm
      · intro q hq
        rw [readBit_classicalStep]
        simp only [target_mk, controls_mk, show q ≠ llpyDiffPos n + t + 1 by omega, false_and,
          decide_false, Bool.false_and, Bool.xor_false]
        exact ih2 q (by omega)
  obtain ⟨hP1, hP2⟩ := hpref_run (llpyBlockBits n) le_rfl
  set Z2 := classicalRun prefAnd Z1
  have hZ2_dL : readBit Z2 (llpyDiffPos n + llpyBlockBits n) =
      decide (llpyBlockOfWord n e i = fun _ => false) := by
    change readBit (classicalRun _ Z1) (llpyDiffPos n + llpyBlockBits n) = _
    rw [hP1]
    exact decide_eq_decide.mpr ⟨fun h => funext fun k => h k k.2, fun h k _ => congrFun h k⟩
  have hZ2_ri : readBit Z2 (llpyRPos n + i.1) = r i := by
    rw [show Z2 = classicalRun _ Z1 from rfl, hP2 (llpyRPos n + i.1) (Or.inl (by omega)),
      hxB_run, ite_eq_right (by omega),
      readBit_of_lt _ (by omega : llpyRPos n + i.1 < llpyVerifierWidth n)]
    dsimp only [llpyWsM]
    rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp only at this; omega),
      ← readBit_of_lt (llpyWriteState n x e r (fun _ => false))
        (by omega : llpyRPos n + i.1 < llpyVerifierWidth n),
      readBit_llpyWriteState]
    simp [show ¬(llpyRPos n + i.1 < n) by omega,
      show ¬(llpyEPos n ≤ llpyRPos n + i.1 ∧
        llpyRPos n + i.1 < llpyEPos n + llpyWordBits n) by omega,
      show llpyRPos n ≤ llpyRPos n + i.1 ∧ llpyRPos n + i.1 < llpyRPos n + n by omega]
  have hZ2_mQ : readBit Z2 (llpyMinusQ n) = b := by
    rw [show Z2 = classicalRun _ Z1 from rfl, hP2 (llpyMinusQ n) (Or.inr (by omega)),
      hxB_run, ite_eq_right (by omega), readBit_of_lt _ hmQ_lt]
    dsimp only [llpyWsM]; rw [Function.update_self]
  have hZ3_eq : classicalRun kick Z2 =
      Function.update Z2 mQFin (b ^^ (r i &&
        decide (llpyBlockOfWord n e i = fun _ => false))) := by
    refine funext_readBit fun p => ?_
    simp only [kick, classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
      controls_mk, List.all_cons, List.all_nil, Bool.and_true, hZ2_ri, hZ2_dL]
    by_cases hp : p = llpyMinusQ n
    · subst hp
      rw [hZ2_mQ, readBit_of_lt _ hmQ_lt, Function.update_self]
      simp [hmQ_lt]
    · simp only [hp, false_and, decide_false, Bool.false_and, Bool.xor_false]
      by_cases hpW : p < llpyVerifierWidth n
      · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
          Function.update_of_ne (fun h => hp (congrArg Fin.val h))]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
  have hno : ∀ g ∈ prefAnd.reverse, g.2.1 ≠ mQFin.1 ∧ mQFin.1 ∉ g.2.2 := by
    intro g hg; rw [List.mem_reverse] at hg
    simp only [prefAnd, List.mem_cons, List.mem_map, List.mem_range] at hg
    rcases hg with rfl | ⟨k, hk, rfl⟩
    · exact ⟨by dsimp only [mQFin]; omega, by simp⟩
    · exact ⟨by dsimp only [mQFin]; omega, by dsimp only [mQFin]; simp; omega⟩
  have hrev_cancel : classicalRun prefAnd.reverse Z2 = Z1 := by
    have hrev_eq : ∀ (gs : List GateCode) (Y : Fin (llpyVerifierWidth n) → Bool),
        classicalRun gs.reverse Y = classicalUnrun gs Y := by
      intro gs
      induction gs with
      | nil => intro Y; rfl
      | cons g gs ih =>
        intro Y
        rw [List.reverse_cons, classicalRun_append, classicalRun_cons, classicalRun_nil, ih,
          classicalUnrun_cons]
    rw [hrev_eq prefAnd Z2]
    exact classicalUnrun_classicalRun hpref_cl Z1
  simp only [classicalRun_append]
  change classicalRun xB (classicalRun prefAnd.reverse (classicalRun kick Z2)) = _
  rw [hZ3_eq, classicalRun_update_comm mQFin _ prefAnd.reverse hno Z2, hrev_cancel]
  refine funext_readBit fun p => ?_
  rw [hxB_run]
  by_cases hpm : p = llpyMinusQ n
  · subst hpm
    rw [ite_eq_right (by omega), readBit_of_lt _ hmQ_lt, Function.update_self,
      readBit_of_lt _ hmQ_lt]
    dsimp only [llpyWsM]; rw [Function.update_self]
  · have hupd : readBit (Function.update Z1 mQFin
        (b ^^ (r i && decide (llpyBlockOfWord n e i = fun _ => false)))) p = readBit Z1 p := by
      by_cases hpW : p < llpyVerifierWidth n
      · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW,
          Function.update_of_ne (fun h => hpm (congrArg Fin.val h))]
      · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]
    rw [hupd, hxB_run]
    have hself : (if bPos ≤ p ∧ p < bPos + llpyBlockBits n then
          !(if bPos ≤ p ∧ p < bPos + llpyBlockBits n then !readBit (llpyWsM n x r e b) p
            else readBit (llpyWsM n x r e b) p)
        else if bPos ≤ p ∧ p < bPos + llpyBlockBits n then !readBit (llpyWsM n x r e b) p
        else readBit (llpyWsM n x r e b) p) = readBit (llpyWsM n x r e b) p := by
      split_ifs <;> simp
    rw [hself]
    by_cases hpW : p < llpyVerifierWidth n
    · rw [readBit_of_lt _ hpW, readBit_of_lt _ hpW]
      dsimp only [llpyWsM]
      rw [Function.update_of_ne (fun h => hpm (congrArg Fin.val h)),
        Function.update_of_ne (fun h => hpm (congrArg Fin.val h))]
    · rw [readBit_of_le _ (by omega), readBit_of_le _ (by omega)]

private def llpyBlockGates (n i : ℕ) : List UnitaryOracleGateCode :=
  let bPos := llpyEPos n + i * llpyBlockBits n
  let hadB : List UnitaryOracleGateCode :=
    (List.range (llpyBlockBits n)).map fun k => .gate (false, true, bPos + k, [])
  let xB : List GateCode := (List.range (llpyBlockBits n)).map fun k => (false, bPos + k, [])
  let prefAnd : List GateCode :=
    (false, llpyDiffPos n, []) :: (List.range (llpyBlockBits n)).map fun k =>
      (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])
  let kick : List GateCode :=
    [(false, llpyMinusQ n, [llpyRPos n + i, llpyDiffPos n + llpyBlockBits n])]
  hadB ++ embedClassicalCodes (xB ++ prefAnd ++ kick ++ prefAnd.reverse ++ xB) ++ hadB

private theorem eval_llpyBlockGrover (U : QuantumOracle) (n : ℕ) (x : List Bool)
    (r : Fin n → Bool) (i : Fin n) (e : Fin (llpyWordBits n) → Bool) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyBlockGates n i.1)).eval
        (ket (llpyWsM n x r e false) - ket (llpyWsM n x r e true)) =
      ∑ u : Fin (llpyBlockBits n) → Bool,
        ((if u = llpyBlockOfWord n e i then (1 : ℂ) else 0) -
          (if r i then ((2 : ℝ) / (2 : ℝ) ^ llpyBlockBits n : ℂ) else 0)) •
          (ket (llpyWsM n x r ((wordBlockEquiv n).symm
              (Function.update (wordBlockEquiv n e) i u)) false) -
           ket (llpyWsM n x r ((wordBlockEquiv n).symm
              (Function.update (wordBlockEquiv n e) i u)) true)) := by
  have hmQ_lt : llpyMinusQ n < llpyVerifierWidth n := llpyMinusQ_lt_width n
  let mQFin : Fin (llpyVerifierWidth n) := ⟨llpyMinusQ n, hmQ_lt⟩
  let bPos := llpyEPos n + i.1 * llpyBlockBits n
  have hbi : i.1 * llpyBlockBits n + llpyBlockBits n ≤ llpyWordBits n := by
    have : i.1 + 1 ≤ n := i.2; simp only [llpyWordBits_eq]; nlinarith
  have hbm : bPos + llpyBlockBits n ≤ llpyVerifierWidth n := by
    unfold bPos; simp only [llpyVerifierWidth_eq, llpyScrPos_eq, llpyOutPos_eq, llpyCPos_eq,
      llpyInPos_eq, llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq, llpyEPos_eq]; omega
  let updE (u : Fin (llpyBlockBits n) → Bool) : Fin (llpyWordBits n) → Bool :=
    (wordBlockEquiv n).symm (Function.update (wordBlockEquiv n e) i u)
  have hwsM_upd (u : Fin (llpyBlockBits n) → Bool) (b : Bool) :
      (fun p : Fin (llpyVerifierWidth n) =>
        if h : bPos ≤ p.1 ∧ p.1 < bPos + llpyBlockBits n then u ⟨p.1 - bPos, by omega⟩
        else llpyWsM n x r e b p) = llpyWsM n x r (updE u) b := by
    funext p
    by_cases hpm : p = mQFin
    · subst hpm
      have hnot : ¬(bPos ≤ llpyMinusQ n ∧ llpyMinusQ n < bPos + llpyBlockBits n) := by
        unfold bPos; simp only [llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq,
          llpyEPos_eq]; omega
      rw [dite_eq_right hnot]; simp [llpyWsM, mQFin]
    · by_cases hbp : bPos ≤ p.1 ∧ p.1 < bPos + llpyBlockBits n
      · rw [dite_eq_left hbp]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne hpm]
        have h1 := readBit_llpyWriteState n x (updE u) r (fun _ => false) p.1
        rw [readBit_of_lt _ p.2] at h1
        rw [h1]
        have hne1 : ¬(p.1 < n) := by unfold bPos at hbp; simp only [llpyEPos_eq] at hbp; omega
        have he2 : llpyEPos n ≤ p.1 ∧ p.1 < llpyEPos n + llpyWordBits n := by
          unfold bPos at hbp; omega
        rw [ite_eq_right hne1, dite_eq_left he2]
        have hbe : blockBitEquiv n (i, ⟨p.1 - bPos, by omega⟩) =
            ⟨p.1 - llpyEPos n, by omega⟩ := by
          ext; rw [blockBitEquiv_apply_val]; dsimp only [bPos]; omega
        have hsym : (blockBitEquiv n).symm ⟨p.1 - llpyEPos n, by omega⟩ =
            (i, ⟨p.1 - bPos, by omega⟩) := by
          rw [← hbe, Equiv.symm_apply_apply]
        simp [updE, wordBlockEquiv_apply, wordBlockEquiv_symm_apply, hsym]
      · rw [dite_eq_right hbp]
        dsimp only [llpyWsM]
        rw [Function.update_of_ne hpm, Function.update_of_ne hpm]
        have h1 := readBit_llpyWriteState n x e r (fun _ => false) p.1
        have h2 := readBit_llpyWriteState n x (updE u) r (fun _ => false) p.1
        rw [readBit_of_lt _ p.2] at h1 h2; rw [h1, h2]
        split_ifs with c1 c2
        · rfl
        · simp only [updE, wordBlockEquiv_apply, wordBlockEquiv_symm_apply]
          have hfst : ((blockBitEquiv n).symm ⟨p.1 - llpyEPos n, by omega⟩).1 ≠ i := by
            intro heq
            have hval := congrArg Fin.val
              ((blockBitEquiv n).apply_symm_apply ⟨p.1 - llpyEPos n, by omega⟩)
            rw [blockBitEquiv_apply_val, heq] at hval
            dsimp only at hval
            have h2lt := ((blockBitEquiv n).symm ⟨p.1 - llpyEPos n, by omega⟩).2.2
            dsimp only [bPos] at hbp; omega
          simp [Function.update_of_ne hfst, llpyBlockOfWord_apply]
        · rfl
        · rfl
        · rfl
  have hmid_minus (u : Fin (llpyBlockBits n) → Bool) :
      (ofOracleCodes (llpyVerifierWidth n) U (embedClassicalCodes
          (((List.range (llpyBlockBits n)).map fun k => (false, bPos + k, [])) ++
           ((false, llpyDiffPos n, []) :: (List.range (llpyBlockBits n)).map fun k =>
             (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])) ++
           [(false, llpyMinusQ n, [llpyRPos n + i.1, llpyDiffPos n + llpyBlockBits n])] ++
           ((false, llpyDiffPos n, []) :: (List.range (llpyBlockBits n)).map fun k =>
             (false, llpyDiffPos n + k + 1, [llpyDiffPos n + k, bPos + k])).reverse ++
           ((List.range (llpyBlockBits n)).map fun k => (false, bPos + k, []))))).eval
          (ket (llpyWsM n x r (updE u) false) - ket (llpyWsM n x r (updE u) true)) =
        (if r i && decide (u = fun _ => false) then (-1 : ℂ) else 1) •
          (ket (llpyWsM n x r (updE u) false) - ket (llpyWsM n x r (updE u) true)) := by
    rw [map_sub, eval_llpyBlockMidKick U n x r i (updE u) false,
      eval_llpyBlockMidKick U n x r i (updE u) true]
    have hblk : llpyBlockOfWord n (updE u) i = u := by
      funext k; simp only [llpyBlockOfWord_apply]; simp [updE, wordBlockEquiv_apply,
        wordBlockEquiv_symm_apply]
    rw [hblk]
    cases r i
    · simp
    · cases decide (u = fun _ => false) <;> simp
  have hread_wsM (u : Fin (llpyBlockBits n) → Bool) (b : Bool) (k : Fin (llpyBlockBits n)) :
      llpyWsM n x r (updE u) b ⟨bPos + k.1, by omega⟩ = u k := by
    have hne : (⟨bPos + k.1, by omega⟩ : Fin (llpyVerifierWidth n)) ≠ mQFin := fun h => by
      have := congrArg Fin.val h
      dsimp only [mQFin] at this
      unfold bPos at this; simp only [llpyMinusQ_eq, llpyDiffPos_eq, llpyHdrPos_eq, llpyRPos_eq,
        llpyEPos_eq] at this; omega
    dsimp only [llpyWsM]
    rw [Function.update_of_ne hne,
      ← readBit_of_lt (llpyWriteState n x (updE u) r (fun _ => false))
        (by omega : bPos + k.1 < llpyVerifierWidth n),
      readBit_llpyWriteState,
      ite_eq_right (by unfold bPos; simp only [llpyEPos_eq]; omega : ¬(bPos + k.1 < n)),
      dite_eq_left (by unfold bPos; omega :
        llpyEPos n ≤ bPos + k.1 ∧ bPos + k.1 < llpyEPos n + llpyWordBits n)]
    have hbe : blockBitEquiv n (i, k) = ⟨bPos + k.1 - llpyEPos n, by omega⟩ := by
      ext; rw [blockBitEquiv_apply_val]; dsimp only [bPos]; omega
    have hsym : (blockBitEquiv n).symm ⟨bPos + k.1 - llpyEPos n, by omega⟩ = (i, k) := by
      rw [← hbe, Equiv.symm_apply_apply]
    simp [updE, wordBlockEquiv_apply, wordBlockEquiv_symm_apply, hsym]
  have hread_e (b : Bool) (k : Fin (llpyBlockBits n)) :
      llpyWsM n x r e b ⟨bPos + k.1, by omega⟩ = llpyBlockOfWord n e i k := by
    have h1 : updE (llpyBlockOfWord n e i) = e := by
      apply (wordBlockEquiv n).injective
      funext j k'; by_cases hj : j = i
      · subst hj; simp [updE, wordBlockEquiv_apply,
        llpyBlockOfWord_apply]
      · simp [updE, hj]
    simpa [h1] using hread_wsM (llpyBlockOfWord n e i) b k
  have hhad (Y : Fin (llpyVerifierWidth n) → Bool) :
      (ofOracleCodes (llpyVerifierWidth n) U ((List.range (llpyBlockBits n)).map fun k =>
          UnitaryOracleGateCode.gate
            (false, true, llpyEPos n + i.1 * llpyBlockBits n + k, []))).eval (ket Y) =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ llpyBlockBits n •
          ∑ s : Fin (llpyBlockBits n) → Bool,
            (-1 : ℂ) ^ bitDot (fun k : Fin (llpyBlockBits n) => Y ⟨bPos + k.1, by omega⟩) s •
              ket (fun p : Fin (llpyVerifierWidth n) =>
                if h : bPos ≤ p.1 ∧ p.1 < bPos + llpyBlockBits n then s ⟨p.1 - bPos, by omega⟩
                else Y p) :=
    eval_hadamard_range_ket U hbm Y
  dsimp only [llpyBlockGates]
  dsimp only [bPos] at hmid_minus
  rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
    map_sub, hhad (llpyWsM n x r e false), hhad (llpyWsM n x r e true), ← smul_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [hwsM_upd, hread_e, ← smul_sub, map_smul, map_sum, map_smul, hmid_minus,
    map_smul, map_sub, hhad, ← smul_sub, ← Finset.sum_sub_distrib]
  have hwsM_upd2 (s u : Fin (llpyBlockBits n) → Bool) (b : Bool) :
      (fun p : Fin (llpyVerifierWidth n) =>
        if h : bPos ≤ p.1 ∧ p.1 < bPos + llpyBlockBits n then u ⟨p.1 - bPos, by omega⟩
        else llpyWsM n x r (updE s) b p) = llpyWsM n x r (updE u) b := by
    have h2 := hwsM_upd u b
    funext p
    by_cases hbp : bPos ≤ p.1 ∧ p.1 < bPos + llpyBlockBits n
    · rw [dite_eq_left hbp, ← h2]; dsimp only; rw [dite_eq_left hbp]
    · rw [dite_eq_right hbp, ← h2]; dsimp only; rw [dite_eq_right hbp]
      have h3 := congrFun (hwsM_upd s b) p
      rw [dite_eq_right hbp] at h3
      exact h3.symm
  simp_rw [hwsM_upd2, hread_wsM, ← smul_sub,
    smul_comm (_ : ℂ) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ llpyBlockBits n),
    ← Finset.smul_sum, smul_smul]
  have hscale : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ llpyBlockBits n *
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ llpyBlockBits n =
      (((2 : ℝ) ^ llpyBlockBits n : ℂ))⁻¹ := by
    rw [← mul_pow]
    have h1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; rfl
    rw [h1, ← inv_pow]; push_cast; rfl
  rw [hscale, Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp_rw [← Finset.sum_smul]
  congr 1
  have hsum_char (a : Fin (llpyBlockBits n) → Bool) :
      (∑ s : Fin (llpyBlockBits n) → Bool, (-1 : ℂ) ^ bitDot a s) =
        if a = fun _ => false then ((2 : ℝ) ^ llpyBlockBits n : ℂ) else 0 := by
    simp_rw [neg_one_pow_bitDot_eq_prod]
    have hfact : (∑ s : Fin (llpyBlockBits n) → Bool,
          ∏ k : Fin (llpyBlockBits n), if a k && s k then (-1 : ℂ) else 1) =
        ∏ k : Fin (llpyBlockBits n), ∑ b : Bool, if a k && b then (-1 : ℂ) else 1 :=
      (Fintype.prod_sum fun k b => if a k && b then (-1 : ℂ) else 1).symm
    rw [hfact]
    by_cases ha : a = fun _ => false
    · subst ha
      simp
    · rw [ite_eq_right ha]
      have hex : ∃ k : Fin (llpyBlockBits n), a k = true := by
        by_contra hall; push Not at hall
        exact ha (funext fun k => Bool.eq_false_iff.mpr (hall k))
      obtain ⟨k₀, hk₀⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ k₀) ?_
      simp [hk₀]
  have hdot_xor (s : Fin (llpyBlockBits n) → Bool) :
      (-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) s * (-1 : ℂ) ^ bitDot s u =
        (-1 : ℂ) ^ bitDot (fun k => llpyBlockOfWord n e i k ^^ u k) s := by
    rw [neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod, neg_one_pow_bitDot_eq_prod,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    cases llpyBlockOfWord n e i k <;> cases u k <;> cases s k <;> norm_num
  have hterm (s : Fin (llpyBlockBits n) → Bool) :
      (((2 : ℝ) ^ llpyBlockBits n : ℂ))⁻¹ *
        ((-1 : ℂ) ^ bitDot (llpyBlockOfWord n e i) s *
          ((if r i && decide (s = fun _ => false) then (-1 : ℂ) else 1) *
            (-1 : ℂ) ^ bitDot s u)) =
      (((2 : ℝ) ^ llpyBlockBits n : ℂ))⁻¹ *
          (-1 : ℂ) ^ bitDot (fun k => llpyBlockOfWord n e i k ^^ u k) s -
        (if s = fun _ => false then
          (if r i then ((2 : ℝ) / (2 : ℝ) ^ llpyBlockBits n : ℂ) else 0) else 0) := by
    have h1 := hdot_xor s
    by_cases hs : s = fun _ => false
    · subst hs
      have hz : bitDot (fun k => llpyBlockOfWord n e i k ^^ u k) (fun _ => false) = 0 := by
        simp [bitDot]
      have hz1 : bitDot (llpyBlockOfWord n e i) (fun _ => false) = 0 := by simp [bitDot]
      have hz2 : bitDot (fun _ => false) u = 0 := by simp [bitDot]
      cases r i <;> simp [hz, hz1, hz2, div_eq_mul_inv]; ring
    · simp only [hs, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul,
        sub_zero]
      rw [h1]
  have hsum_eq :
      (∑ s : Fin (llpyBlockBits n) → Bool,
        (((2 : ℝ) ^ llpyBlockBits n : ℂ))⁻¹ *
          (((-1 : ℂ) ^ bitDot (fun k => llpyBlockOfWord n e i k) s *
            (if r i && decide (s = fun _ => false) then (-1 : ℂ) else 1)) *
          (-1 : ℂ) ^ bitDot (fun k => s k) u)) =
      ∑ s : Fin (llpyBlockBits n) → Bool,
        ((((2 : ℝ) ^ llpyBlockBits n : ℂ))⁻¹ *
            (-1 : ℂ) ^ bitDot (fun k => llpyBlockOfWord n e i k ^^ u k) s -
          (if s = fun _ => false then
            (if r i then ((2 : ℝ) / (2 : ℝ) ^ llpyBlockBits n : ℂ) else 0) else 0)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_assoc]; exact hterm s
  rw [hsum_eq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_char, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hxor_iff : (fun k => llpyBlockOfWord n e i k ^^ u k) = (fun _ => false) ↔
      u = llpyBlockOfWord n e i := by
    constructor
    · intro h; funext k
      have hk := congrFun h k
      revert hk; cases llpyBlockOfWord n e i k <;> cases u k <;> decide
    · intro h; subst h; funext k; simp
  have h2ne : ((2 : ℝ) ^ llpyBlockBits n : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero (llpyBlockBits n) (by norm_num : (2 : ℝ) ≠ 0)
  by_cases hu : u = llpyBlockOfWord n e i
  · rw [ite_eq_left (hxor_iff.mpr hu), ite_eq_left hu, inv_mul_cancel₀ h2ne]
  · rw [ite_eq_right (mt hxor_iff.mp hu), ite_eq_right hu, mul_zero]

/-- **Stage 2**: on any product amplitude `e ↦ ∏ i, f i (block e i)` with fixed `r` in `rPos`,
`llpyStep2Grover n` applies `if r i then negGroverAmp (f i) else f i` independently to each block
`i < n`, leaving `rPos` and all ancillas clean! -/
theorem eval_llpyStep2Grover_prod (U : QuantumOracle) (n : ℕ) (x : List Bool) (r : Fin n → Bool)
    (f : Fin n → (Fin (llpyBlockBits n) → Bool) → ℂ) :
    (ofOracleCodes (llpyVerifierWidth n) U (llpyStep2Grover n)).eval
        (∑ e : Fin (llpyWordBits n) → Bool,
          (∏ i : Fin n, f i (llpyBlockOfWord n e i)) •
            ket (llpyWriteState n x e r (fun _ => false))) =
      ∑ e : Fin (llpyWordBits n) → Bool,
        (∏ i : Fin n,
          (if r i then negGroverAmp (f i) else f i) (llpyBlockOfWord n e i)) •
          ket (llpyWriteState n x e r (fun _ => false)) := by
  have hbody (m : ℕ) (hm : m ≤ n) :
      (ofOracleCodes (llpyVerifierWidth n) U ((List.range m).flatMap (llpyBlockGates n))).eval
          (∑ e : Fin (llpyWordBits n) → Bool,
            (∏ i : Fin n, f i (llpyBlockOfWord n e i)) •
              (ket (llpyWsM n x r e false) - ket (llpyWsM n x r e true))) =
        ∑ e : Fin (llpyWordBits n) → Bool,
          (∏ i : Fin n,
            (if i.1 < m then (if r i then negGroverAmp (f i) else f i) else f i)
              (llpyBlockOfWord n e i)) •
            (ket (llpyWsM n x r e false) - ket (llpyWsM n x r e true)) := by
    induction m with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, ofOracleCodes_nil, Circuit.eval_nil]
      refine Finset.sum_congr rfl fun e _ => by simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ofOracleCodes_append, Circuit.eval_append, ih (by omega), map_sum]
      simp_rw [map_smul, eval_llpyBlockGrover U n x r ⟨m, hm⟩]
      let mFin : Fin n := ⟨m, hm⟩
      let g (i : Fin n) : (Fin (llpyBlockBits n) → Bool) → ℂ :=
        if i.1 < m then (if r i then negGroverAmp (f i) else f i) else f i
      let g' (i : Fin n) : (Fin (llpyBlockBits n) → Bool) → ℂ :=
        if i.1 < m + 1 then (if r i then negGroverAmp (f i) else f i) else f i
      let RestB := {i : Fin n // i ≠ mFin}
      let splitB : (Fin (llpyWordBits n) → Bool) ≃
          (RestB → Fin (llpyBlockBits n) → Bool) × (Fin (llpyBlockBits n) → Bool) :=
        (wordBlockEquiv n).trans
          { toFun := fun b => (fun i => b i.1, b mFin)
            invFun := fun p i => if h : i = mFin then p.2 else p.1 ⟨i, h⟩
            left_inv := fun b => by funext i; by_cases h : i = mFin <;> simp [h]
            right_inv := fun ⟨bR, bm⟩ => by
              apply Prod.ext
              · funext i; simp [i.2]
              · simp }
      have hupd_eq (bR : RestB → Fin (llpyBlockBits n) → Bool)
          (u v : Fin (llpyBlockBits n) → Bool) :
          (wordBlockEquiv n).symm
              (Function.update (wordBlockEquiv n (splitB.symm (bR, u))) mFin v) =
            splitB.symm (bR, v) := by
        apply (wordBlockEquiv n).injective
        funext i
        by_cases h : i = mFin <;> simp [splitB, h]
      rw [← Equiv.sum_comp splitB.symm, Fintype.sum_prod_type]
      conv_rhs => rw [← Equiv.sum_comp splitB.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun bR _ => ?_
      simp_rw [Finset.smul_sum]
      have hupd_eq' (u v : Fin (llpyBlockBits n) → Bool) :
          (wordBlockEquiv n).symm
              (Function.update (wordBlockEquiv n (splitB.symm (bR, u))) ⟨m, hm⟩ v) =
            splitB.symm (bR, v) := hupd_eq bR u v
      simp_rw [hupd_eq']
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp_rw [smul_smul, ← Finset.sum_smul]
      congr 1
      have hblk_symm (u : Fin (llpyBlockBits n) → Bool) (i : Fin n) :
          llpyBlockOfWord n (splitB.symm (bR, u)) i =
            wordBlockEquiv n (splitB.symm (bR, u)) i := rfl
      have hprod_split (F : Fin n → (Fin (llpyBlockBits n) → Bool) → ℂ)
          (u : Fin (llpyBlockBits n) → Bool) :
          (∏ i : Fin n, F i (llpyBlockOfWord n (splitB.symm (bR, u)) i)) =
            F mFin u * ∏ i : RestB, F i.1 (bR i) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ mFin)]
        congr 1
        · rw [hblk_symm]; simp [splitB]
        · refine Finset.prod_bij (fun i _ => ⟨i, (Finset.mem_erase.mp ‹_›).1⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
            fun i hi => ?_
          have hne : i ≠ mFin := (Finset.mem_erase.mp hi).1
          rw [hblk_symm]; simp [splitB, hne]
      have hrest_eq : (∏ i : RestB, g i.1 (bR i)) = ∏ i : RestB, g' i.1 (bR i) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        have hne : i.1.1 ≠ m := fun h => i.2 (Fin.ext h)
        have hiff : i.1.1 < m ↔ i.1.1 < m + 1 := by omega
        simp [g, g', hiff]
      have hblk_u (u : Fin (llpyBlockBits n) → Bool) :
          llpyBlockOfWord n (splitB.symm (bR, u)) ⟨m, hm⟩ = u := by
        rw [hblk_symm]; simp [splitB, mFin]
      have hprod_g (u : Fin (llpyBlockBits n) → Bool) :
          (∏ i : Fin n,
            (if i.1 < m then (if r i then negGroverAmp (f i) else f i) else f i)
              (llpyBlockOfWord n (splitB.symm (bR, u)) i)) =
            g mFin u * ∏ i : RestB, g i.1 (bR i) := hprod_split g u
      have hprod_g' :
          (∏ i : Fin n,
            (if i.1 < m + 1 then (if r i then negGroverAmp (f i) else f i) else f i)
              (llpyBlockOfWord n (splitB.symm (bR, v)) i)) =
            g' mFin v * ∏ i : RestB, g' i.1 (bR i) := hprod_split g' v
      simp_rw [hprod_g, hblk_u]
      rw [hprod_g', ← hrest_eq]
      have hg_m : g mFin = f mFin := by funext u; simp [g, mFin]
      have hg'_m : g' mFin = (if r mFin then negGroverAmp (f mFin) else f mFin) := by
        funext u; simp [g', mFin]
      rw [hg_m, hg'_m]
      have hcalc : (∑ u : Fin (llpyBlockBits n) → Bool,
            f mFin u * (∏ i : RestB, g i.1 (bR i)) *
              ((if v = u then (1 : ℂ) else 0) -
                if r mFin then ((2 : ℝ) / (2 : ℝ) ^ llpyBlockBits n : ℂ) else 0)) =
          (∑ u : Fin (llpyBlockBits n) → Bool,
            f mFin u * ((if v = u then (1 : ℂ) else 0) -
              if r mFin then ((2 : ℝ) / (2 : ℝ) ^ llpyBlockBits n : ℂ) else 0)) *
            (∏ i : RestB, g i.1 (bR i)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => by ring
      rw [hcalc]
      congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ u : Fin (llpyBlockBits n) → Bool,
            f mFin u * if v = u then (1 : ℂ) else 0) = f mFin v := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [huv.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, ← Finset.sum_mul]
      cases r mFin <;> simp [negGroverAmp, mul_comm]
  have hstep2_eq : llpyStep2Grover n =
      [.gate (false, false, llpyMinusQ n, []), .gate (false, true, llpyMinusQ n, [])] ++
        (List.range n).flatMap (llpyBlockGates n) ++
        [.gate (false, true, llpyMinusQ n, []), .gate (false, false, llpyMinusQ n, [])] := rfl
  rw [hstep2_eq, ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
    Circuit.eval_append, map_sum]
  simp_rw [map_smul, eval_llpyPrepMinus U n x r,
    smul_comm (_ : ℂ) ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)), ← Finset.smul_sum, map_smul]
  rw [hbody n le_rfl, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [map_smul, smul_comm ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)), ← map_smul,
    eval_llpyUncompMinus U n x r e]
  congr 1
  refine Finset.prod_congr rfl fun i _ => by simp [i.2]


end LLPY

end Papers.arxiv_2504_19470
