module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Caleb Koch, Jane Lange, Carmen
   Strassle, Li-Yang Tan, "The power of quantum circuits in sampling", arXiv:2510.03645,
   https://arxiv.org/abs/2510.03645. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03645.QuantumSamplerCircuit

import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact State-Vector Semantics of the YZ Quantum Oracle Sampler

This module proves the exact closed-form computational-basis semantics of every stage of
`yzQuantumSampler`:

* `eval_groverOraclePhaseCodes_ket` and `eval_groverBlockCodes_ket`: exact amplitude formula for
  one Grover iteration on block `i`.
* `yzQuantumSampler_run_eq`: exact product-state characterization after Stages 0–1 followed by
  the oracle-free post-stage unitary `yzPostStageCodes`.
* `eval_yzStage2_ket`, `eval_yzStage3_ket`, `eval_yzStage4_ket_good`, `eval_yzStage5_ket`: exact
  basis-state action of Stages 2–5.
-/

public section

namespace Papers.arxiv_2510_03645

open Cslib Cslib.BitString Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM

private theorem yzSampOffsets_eq (n ℓ : ℕ) :
    yzSampPrefW n ℓ = max (2 * n + 1 + ℓ) (yzSymBits n + 1) ∧
    yzSampXStart n ℓ = max (yzSampPrefW n ℓ) (yzOutBits n) ∧
    yzSampAStart n ℓ = yzSampXStart n ℓ + yzOutBits n ∧
    yzSampUStart n ℓ = yzSampAStart n ℓ + n ∧
    yzSampAncStart n ℓ = yzSampUStart n ℓ + yzDualBits n ∧
    yzSampWidth n ℓ = yzSampAncStart n ℓ + yzSampAncSize n :=
  ⟨yzSampPrefW_eq n ℓ, yzSampXStart_eq n ℓ, yzSampAStart_eq n ℓ,
    yzSampUStart_eq n ℓ, yzSampAncStart_eq n ℓ, yzSampWidth_eq n ℓ⟩

/-- Action of `groverOraclePhaseCodes` on any computational-basis state with clean query/response
prefix `[0, w + B]`. -/
theorem eval_groverOraclePhaseCodes_ket {n ℓ : ℕ} (i : Fin n)
    (O_bool : BitString (yzSymBits n) → Bool) (X : Fin (yzSampWidth n ℓ) → Bool)
    (hclean : ∀ q ≤ yzSymBits n, readBit X q = false) :
    let w := yzFieldDeg n
    let B := yzBlockBits n
    let bx := yzSampXStart n ℓ + i.val * B
    let a := yzSampAStart n ℓ + i.val
    Circuit.eval
      (OracleCircuit.toCircuit (yzSampWidth n ℓ) (fun q (_ : Fin 1) => O_bool q)
        (groverOraclePhaseCodes w B bx a i.val))
      (ket X) =
    (if yzBlockOracle n O_bool i (fun k : Fin B => readBit X (bx + k.val)) = false ∧
        readBit X a = false then (-1 : ℂ) else 1) • ket X := by
  dsimp only
  let w := yzFieldDeg n
  let B := yzBlockBits n
  let Qw := w + B
  let bx := yzSampXStart n ℓ + i.val * B
  let a := yzSampAStart n ℓ + i.val
  let W := yzSampWidth n ℓ
  let pre : List GateCode := setBitsCodes 0 (lowBits w i.val) ++ swapBlockCodes w bx B
  let phase : List GateCode :=
    [(false, Qw, []), (false, a, [])] ++ czCodes Qw a ++ [(false, a, []), (false, Qw, [])]
  have hsym : yzSymBits n = Qw := yzSymBits_eq n
  obtain ⟨hPref, hX, hA, hU, hAnc, hW⟩ := yzSampOffsets_eq n ℓ
  have hpref2 : Qw + 1 ≤ yzSampPrefW n ℓ := by rw [hPref, ← hsym]; exact le_max_right _ _
  have hx1 : yzSampPrefW n ℓ ≤ yzSampXStart n ℓ := by rw [hX]; exact le_max_left _ _
  have hN_eq : yzOutBits n = n * B := yzOutBits_eq n
  have hbx_end : bx + B ≤ yzSampAStart n ℓ := by
    have hmul : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
    have h1 : i.val * B + B = (i.val + 1) * B := by ring
    omega
  have ha_lt : a < W := by have := i.isLt; omega
  have hQw_lt : Qw < W := by omega
  have hpre_cl : IsClassical W pre :=
    IsClassical.append.mpr
      ⟨isClassical_setBitsCodes (by rw [zero_add, length_lowBits]; omega),
        isClassical_swapBlockCodes (by omega) (by omega)⟩
  have hq_le : yzSymBits n + 1 ≤ W := by omega
  -- Evaluate the 5 parts of `groverOraclePhaseCodes`.
  rw [groverOraclePhaseCodes_eq]
  simp only [OracleCircuit.toCircuit_append, toCircuit_liftCodes, Cslib.Quantum.Circuit.eval_append]
  change Circuit.eval (Circuit.ofCodes W pre.reverse)
      (Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query])
        (Circuit.eval (Circuit.ofCodes W phase)
          (Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query])
            (Circuit.eval (Circuit.ofCodes W pre) (ket X))))) = _
  rw [Circuit.eval_ofCodes_ket hpre_cl]
  set X₁ := classicalRun pre X
  -- Identify query bits and response bit of `X₁`.
  have hX₁_q : ∀ k : Fin (yzSymBits n),
      X₁ ⟨k.val, by omega⟩ =
        yzSymEnc n ⟨i, (yzBlockEquiv n).symm (fun r : Fin B => readBit X (bx + r.val))⟩ k := by
    intro k
    rw [← readBit_of_lt X₁ (by omega : k.val < W)]
    have hX₁_r : readBit X₁ k.val =
        if w ≤ k.val ∧ k.val < w + B then readBit X (bx + (k.val - w))
        else if k.val < w then (lowBits w i.val).getD k.val false
        else readBit X k.val := by
      dsimp only [X₁, pre]
      rw [classicalRun_append, readBit_classicalRun_swapBlockCodes (by omega) (by omega)]
      by_cases hkw : w ≤ k.val ∧ k.val < w + B
      · rw [ite_eq_left hkw, ite_eq_left hkw, readBit_classicalRun_setBitsCodes
          (by rw [zero_add, length_lowBits]; omega), ite_eq_right (by rw [length_lowBits]; omega)]
      · rw [ite_eq_right hkw, ite_eq_right hkw, ite_eq_right (by omega)]
        rw [readBit_classicalRun_setBitsCodes (by rw [zero_add, length_lowBits]; omega)]
        by_cases hlt : k.val < w
        · rw [ite_eq_left (by rw [length_lowBits]; omega), ite_eq_left hlt,
            hclean k.val (by omega), Bool.false_xor, Nat.sub_zero]
        · rw [ite_eq_right (by rw [length_lowBits]; omega), ite_eq_right hlt]
    rw [hX₁_r]
    have hn_lt : n < 2 ^ w := by have := two_pow_yzFieldDeg_gt n; nlinarith
    by_cases hlt : k.val < w
    · rw [ite_eq_right (by omega), ite_eq_left hlt, yzSymEnc_apply_lt n _ k hlt]
      rw [BitString.equivFin_symm_apply]
      have hlb := BitString.lowBits_eq_ofFn_equivFin_symm w ⟨i.val, lt_trans i.isLt hn_lt⟩
      rw [hlb, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hlt, ↓reduceDIte, Option.getD_some, BitString.equivFin_symm_apply]
      rfl
    · have hge : w ≤ k.val := not_lt.mp hlt
      have hkw : w ≤ k.val ∧ k.val < w + B := ⟨hge, by have := k.isLt; omega⟩
      rw [ite_eq_left hkw, yzSymEnc_apply_ge n _ k hge]
      simp only [Equiv.apply_symm_apply]
      rfl
  have hX₁_resp : X₁ ⟨Qw, hQw_lt⟩ = false := by
    rw [← readBit_of_lt X₁ hQw_lt]
    dsimp only [X₁, pre]
    rw [classicalRun_append, readBit_classicalRun_swapBlockCodes (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      readBit_classicalRun_setBitsCodes (by rw [zero_add, length_lowBits]; omega),
      ite_eq_right (by rw [length_lowBits]; omega)]
    exact hclean Qw (by omega)
  have hX₁_a : X₁ ⟨a, ha_lt⟩ = readBit X a := by
    rw [← readBit_of_lt X₁ ha_lt]
    dsimp only [X₁, pre]
    rw [classicalRun_append, readBit_classicalRun_swapBlockCodes (by omega) (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega),
      readBit_classicalRun_setBitsCodes (by rw [zero_add, length_lowBits]; omega),
      ite_eq_right (by rw [length_lowBits]; omega)]
  -- First query: XORs `ov := yzBlockOracle n O_bool i ...` into wire `Qw`.
  let ov : Bool := yzBlockOracle n O_bool i (fun r : Fin B => readBit X (bx + r.val))
  have hq1 : Circuit.eval
      (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query]) (ket X₁) =
      ket (Function.update X₁ ⟨Qw, hQw_lt⟩ ov) := by
    have h := eval_query_ket hq_le O_bool X₁
    have hfin_eq : (⟨yzSymBits n, by omega⟩ : Fin W) = ⟨Qw, hQw_lt⟩ := Fin.ext hsym
    rw [hfin_eq, hX₁_resp, Bool.false_xor] at h
    rw [h]
    congr 1; congr 1
    change O_bool (fun k : Fin (yzSymBits n) => X₁ ⟨k.val, by omega⟩) = ov
    simp only [ov, yzBlockOracle_apply]
    congr 1
    funext k
    exact hX₁_q k
  rw [hq1]
  set X₂ := Function.update X₁ ⟨Qw, hQw_lt⟩ ov
  -- Phase block: flips `Qw` and `a`, applies `CZ(Qw, a)`, un-flips `a` and `Qw`.
  have hfl1 : IsClassical W [(false, Qw, []), (false, a, [])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨rfl, by simp, by simp, by simp; omega⟩
  have hfl2 : IsClassical W [(false, a, []), (false, Qw, [])] := by
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact ⟨rfl, by simp, by simp, by simp; omega⟩
  have hphase_eval : Circuit.eval (Circuit.ofCodes W phase) (ket X₂) =
      (if ov = false ∧ readBit X a = false then (-1 : ℂ) else 1) • ket X₂ := by
    dsimp only [phase]
    rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
      Cslib.Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hfl1,
      eval_czCodes_ket hQw_lt ha_lt (by omega), map_smul, Circuit.eval_ofCodes_ket hfl2]
    have hrev : [(false, a, []), (false, Qw, [])] =
        ([(false, Qw, []), (false, a, [])] : List GateCode).reverse := rfl
    rw [hrev, classicalRun_reverse, classicalUnrun_classicalRun hfl1]
    have hne_Qa : Qw ≠ a := by omega
    have hne_aQ : a ≠ Qw := by omega
    have hQw_lt' : Qw < yzSampWidth n ℓ := hQw_lt
    have ha_lt' : a < yzSampWidth n ℓ := ha_lt
    have hY_Qw : classicalRun [(false, Qw, []), (false, a, [])] X₂ ⟨Qw, hQw_lt⟩ = !ov := by
      rw [← readBit_of_lt (classicalRun [(false, Qw, []), (false, a, [])] X₂) hQw_lt]
      simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
        controls_mk, List.all_nil, hQw_lt', hne_Qa, and_self, false_and, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true,
        readBit_of_lt X₂ hQw_lt, X₂, Function.update_self]
    have hY_a : classicalRun [(false, Qw, []), (false, a, [])] X₂ ⟨a, ha_lt⟩ = !readBit X a := by
      rw [← readBit_of_lt (classicalRun [(false, Qw, []), (false, a, [])] X₂) ha_lt]
      simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, target_mk,
        controls_mk, List.all_nil, ha_lt', hne_aQ, and_self, false_and, decide_true,
        decide_false, Bool.true_and, Bool.false_and, Bool.xor_false, Bool.xor_true,
        readBit_of_lt X₂ ha_lt, X₂,
        Function.update_of_ne (show (⟨a, ha_lt⟩ : Fin W) ≠ ⟨Qw, hQw_lt⟩ from fun h =>
          hne_aQ (congrArg Fin.val h)), hX₁_a]
    rw [hY_Qw, hY_a]
    cases ov <;> cases readBit X a <;> rfl
  rw [hphase_eval, map_smul, map_smul]
  -- Second query restores `X₁`, and `pre.reverse` restores `X`.
  have hq2 : Circuit.eval
      (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q) [.query]) (ket X₂) =
      ket X₁ := by
    have h := eval_query_ket hq_le O_bool X₂
    have hfin_eq : (⟨yzSymBits n, by omega⟩ : Fin W) = ⟨Qw, hQw_lt⟩ := Fin.ext hsym
    rw [hfin_eq] at h
    rw [h]
    congr 1
    have hX₂_q : (fun k : Fin (yzSymBits n) => X₂ ⟨k.val, by omega⟩) =
        fun k : Fin (yzSymBits n) => X₁ ⟨k.val, by omega⟩ := by
      funext k
      exact Function.update_of_ne (fun heq => by
        have hv : k.val = Qw := congrArg Fin.val heq
        have := k.isLt; omega) _ _
    have hO_eq : O_bool (fun k : Fin (yzSymBits n) => X₂ ⟨k.val, by omega⟩) = ov := by
      rw [hX₂_q]
      simp only [ov, yzBlockOracle_apply]
      congr 1; funext k; exact hX₁_q k
    rw [hO_eq]
    funext j
    by_cases hj : j = ⟨Qw, hQw_lt⟩
    · subst hj
      simp [X₂, hX₁_resp]
    · simp [X₂, hj]
  rw [hq2, Circuit.eval_ofCodes_ket (isClassical_reverse hpre_cl),
    classicalRun_reverse, classicalUnrun_classicalRun hpre_cl]

/-- Exact action of one Grover step `groverBlockCodes` on block `i` starting from any basis state
`X` with `x_i = 0`, `a_i = false`, clean prefix `[0, w + B]`, and clean ancillas. -/
theorem eval_groverBlockCodes_ket {n ℓ : ℕ} (i : Fin n)
    (O_bool : BitString (yzSymBits n) → Bool) (X : Fin (yzSampWidth n ℓ) → Bool)
    (hclean_pref : ∀ q ≤ yzSymBits n, readBit X q = false)
    (hclean_blk : ∀ k < yzBlockBits n,
      readBit X (yzSampXStart n ℓ + i.val * yzBlockBits n + k) = false)
    (hclean_a : readBit X (yzSampAStart n ℓ + i.val) = false)
    (hclean_anc : ∀ t < yzBlockBits n - 1, readBit X (yzSampAncStart n ℓ + t) = false) :
    let w := yzFieldDeg n
    let B := yzBlockBits n
    let bx := yzSampXStart n ℓ + i.val * B
    let a := yzSampAStart n ℓ + i.val
    let anc := yzSampAncStart n ℓ
    let W := yzSampWidth n ℓ
    have hbxW : bx + B ≤ W := by
      have hN := yzOutBits_eq n
      have hA := yzSampAStart_eq n ℓ
      have hU := yzSampUStart_eq n ℓ
      have hAnc := yzSampAncStart_eq n ℓ
      have hW := yzSampWidth_eq n ℓ
      have hmul : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
      have h1 : i.val * B + B = (i.val + 1) * B := by ring
      dsimp only [B, bx, W] at *
      omega
    have haW : a < W := by
      have hU := yzSampUStart_eq n ℓ
      have hAnc := yzSampAncStart_eq n ℓ
      have hW := yzSampWidth_eq n ℓ
      have := i.isLt; omega
    Circuit.eval
      (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
        (groverBlockCodes w B (yzSampXStart n ℓ) (yzSampAStart n ℓ) anc i.val))
      (ket X) =
    ∑ xi : BitString B, ∑ ai : Bool,
      yzGroverBlockAmp n O_bool i xi ai •
        ket (Function.update (glue (blockEmb bx hbxW) xi X) ⟨a, haW⟩ ai) := by
  dsimp only
  let w := yzFieldDeg n
  let B := yzBlockBits n
  let bx := yzSampXStart n ℓ + i.val * B
  let a := yzSampAStart n ℓ + i.val
  let anc := yzSampAncStart n ℓ
  let W := yzSampWidth n ℓ
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 i)
  have hB2 : 2 ≤ B := yzBlockBits_ge_two hn1
  have hsym : yzSymBits n = w + B := yzSymBits_eq n
  obtain ⟨hPref, hX, hA, hU, hAnc, hW⟩ := yzSampOffsets_eq n ℓ
  have hAncS := yzSampAncSize_eq n
  have hpref2 : yzSymBits n + 1 ≤ yzSampPrefW n ℓ := by rw [hPref]; exact le_max_right _ _
  have hx1 : yzSampPrefW n ℓ ≤ yzSampXStart n ℓ := by rw [hX]; exact le_max_left _ _
  have hN_eq : yzOutBits n = n * B := yzOutBits_eq n
  have hbx_end : bx + B ≤ yzSampAStart n ℓ := by
    have hmul : (i.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B i.isLt
    have h1 : i.val * B + B = (i.val + 1) * B := by ring
    omega
  have ha_lt_anc : a < anc := by have := i.isLt; omega
  have hanc_B : B + 1 ≤ yzSampAncSize n := by rw [hAncS]; exact le_max_left _ _
  have hbxW : bx + B ≤ W := by omega
  have haW : a < W := by omega
  have hancW : anc + (B - 1) ≤ W := by omega
  -- Helper: basis state `mkS xi ai = Function.update (glue (blockEmb bx hbxW) xi X) ⟨a, haW⟩ ai`.
  let mkS : BitString B → Bool → (Fin W → Bool) := fun xi ai =>
    Function.update (glue (blockEmb bx hbxW) xi X) ⟨a, haW⟩ ai
  have hmkS_read_blk (xi : BitString B) (ai : Bool) (k : Fin B) :
      readBit (mkS xi ai) (bx + k.val) = xi k := by
    rw [readBit_of_lt _ (by omega : bx + k.val < W)]
    dsimp only [mkS]
    rw [Function.update_of_ne (fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega),
      glue_blockEmb_apply, dite_eq_left (by simp [k.isLt])]
    congr 1; apply Fin.ext; simp
  have hmkS_read_a (xi : BitString B) (ai : Bool) : readBit (mkS xi ai) a = ai := by
    rw [readBit_of_lt _ haW]; simp [mkS]
  have hmkS_read_out (xi : BitString B) (ai : Bool) {q : ℕ}
      (hq1 : ¬(bx ≤ q ∧ q < bx + B)) (hq2 : q ≠ a) :
      readBit (mkS xi ai) q = readBit X q := by
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      dsimp only [mkS]
      rw [Function.update_of_ne (fun h => hq2 (congrArg Fin.val h)),
        glue_blockEmb_apply, dite_eq_right hq1]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]
  have hmkS_zero : mkS (fun _ => false) false = X := by
    refine funext_readBit fun q => ?_
    by_cases hqa : q = a
    · subst hqa; rw [hmkS_read_a, hclean_a]
    · by_cases hqb : bx ≤ q ∧ q < bx + B
      · have h := hmkS_read_blk (fun _ => false) false ⟨q - bx, by omega⟩
        rw [Nat.add_sub_cancel' hqb.1] at h
        rw [h, ← Nat.add_sub_cancel' hqb.1, hclean_blk (q - bx) (by omega)]
      · exact hmkS_read_out _ _ hqb hqa
  -- Helper: `H_blk := hadamardCodes bx B ++ [(true, a, [])]` on any `mkS xi ai`.
  let H_blk : List GateCode := hadamardCodes bx B ++ [(true, a, [])]
  let sB : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (B + 1)
  have hH_eval (xi : BitString B) (ai : Bool) :
      Circuit.eval (Circuit.ofCodes W H_blk) (ket (mkS xi ai)) =
        ∑ r : BitString B, ∑ b : Bool,
          ((if (xi ⬝ᵥ r) ^^ (ai && b) then (-1 : ℂ) else 1) * sB) • ket (mkS r b) := by
    obtain ⟨gH, hgH⟩ : ∃ g, toPlacedGate? W (true, a, []) = some g :=
      Option.isSome_iff_exists.mp (isSome_toPlacedGate?_iff.mpr ⟨haW, rfl⟩)
    have hC : Circuit.ofCodes W [(true, a, [])] = [gH] := by simp [Circuit.ofCodes, hgH]
    dsimp only [H_blk]
    rw [Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
      eval_hadamardCodes_ket_any hbxW (mkS xi ai), hC, map_sum]
    simp_rw [map_smul, Circuit.eval_cons, Circuit.eval_nil, eval_toPlacedGate_hadamard_ket hgH haW,
      Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun b _ => ?_
    have hcomp : mkS xi ai ∘ blockEmb bx hbxW = xi := by
      funext k
      have hk := hmkS_read_blk xi ai k
      rw [readBit_of_lt _ (by omega : bx + k.val < W)] at hk
      have hidx : blockEmb bx hbxW k = ⟨bx + k.val, by omega⟩ := by
        apply Fin.ext; rw [blockEmb_apply_val]; dsimp only; omega
      exact (congrArg (mkS xi ai) hidx).trans hk
    have ha_val : glue (blockEmb bx hbxW) r (mkS xi ai) ⟨a, haW⟩ = ai := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp; omega)]
      simp [mkS]
    have hupd_eq : Function.update (glue (blockEmb bx hbxW) r (mkS xi ai)) ⟨a, haW⟩ b =
        mkS r b := by
      funext q
      by_cases hqa : q = ⟨a, haW⟩
      · subst hqa; simp [mkS]
      · rw [Function.update_of_ne hqa]
        dsimp only [mkS]
        rw [Function.update_of_ne hqa, glue_blockEmb_apply, glue_blockEmb_apply]
        split_ifs with hqb
        · rfl
        · rw [Function.update_of_ne hqa, glue_blockEmb_apply, dite_eq_right hqb]
    rw [hcomp, ha_val, hupd_eq]
    congr 1
    dsimp only [sB]
    rw [pow_succ]
    cases (xi ⬝ᵥ r) <;> cases (ai && b) <;> simp
  -- Helper: `H_blk |0^{B+1}⟩ = |s⟩ = ∑_{xi, ai} sB • |mkS xi ai⟩`.
  have hH_zero : Circuit.eval (Circuit.ofCodes W H_blk) (ket X) =
      ∑ xi : BitString B, ∑ ai : Bool, sB • ket (mkS xi ai) := by
    rw [← hmkS_zero, hH_eval]
    refine Finset.sum_congr rfl fun xi _ => Finset.sum_congr rfl fun ai _ => ?_
    have hdot : (fun _ : Fin B => false) ⬝ᵥ xi = false :=
      Finset.sum_eq_zero fun k _ => Bool.false_and (xi k)
    simp [hdot]
  -- Helper: `groverDiffusionCodes` acts on `mkS xi ai` as `|mkS xi ai⟩ - 2 sB • |s⟩`!
  have hdiff_eval (xi : BitString B) (ai : Bool) :
      Circuit.eval (Circuit.ofCodes W (groverDiffusionCodes bx B a anc)) (ket (mkS xi ai)) =
        ket (mkS xi ai) - (2 * sB) • (∑ r : BitString B, ∑ b : Bool, sB • ket (mkS r b)) := by
    let X_blk : List GateCode := xLayerCodes bx B ++ [(false, a, [])]
    have hX_cl : IsClassical W X_blk :=
      IsClassical.append.mpr ⟨isClassical_xLayerCodes hbxW, by
        intro g hg; rw [List.mem_singleton.mp hg]; exact ⟨rfl, by simp, by simp, by simp; omega⟩⟩
    have hX_mkS (r : BitString B) (b : Bool) :
        classicalRun X_blk (mkS r b) = mkS (fun k => !r k) (!b) := by
      refine funext_readBit fun q => ?_
      dsimp only [X_blk]
      rw [classicalRun_append, classicalRun_cons, classicalRun_nil, readBit_classicalStep,
        readBit_classicalRun_xLayerCodes hbxW]
      by_cases hqa : q = a
      · subst hqa
        simp [haW, hmkS_read_a, show ¬(bx ≤ a ∧ a < bx + B) by omega]
      · simp only [target_mk, controls_mk, hqa, false_and, decide_false, Bool.false_and,
          Bool.xor_false]
        by_cases hqb : bx ≤ q ∧ q < bx + B
        · rw [ite_eq_left hqb]
          have h1 := hmkS_read_blk r b ⟨q - bx, by omega⟩
          have h2 := hmkS_read_blk (fun k => !r k) (!b) ⟨q - bx, by omega⟩
          rw [Nat.add_sub_cancel' hqb.1] at h1 h2
          rw [h1, h2]
        · rw [ite_eq_right hqb, hmkS_read_out r b hqb hqa, hmkS_read_out _ _ hqb hqa]
    -- Evaluate `X_blk ; MCZ ; X_blk` on `mkS r b`: negates iff `r = 0 ∧ b = false`!
    have hXMX (r : BitString B) (b : Bool) :
        Circuit.eval (Circuit.ofCodes W (X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk))
          (ket (mkS r b)) =
          (if r = (fun _ => false) ∧ b = false then (-1 : ℂ) else 1) • ket (mkS r b) := by
      rw [Circuit.ofCodes_append, Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
        Cslib.Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket hX_cl, hX_mkS]
      have hanc' : ∀ t < B - 1, readBit (mkS (fun k => !r k) (!b)) (anc + t) = false :=
        fun t ht => by
        rw [hmkS_read_out _ _ (by omega) (by omega)]
        exact hclean_anc t ht
      rw [eval_mczBlockPlusOne_ket hB2 (by omega) ha_lt_anc hancW _ hanc', map_smul,
        Circuit.eval_ofCodes_ket hX_cl, hX_mkS]
      have hinv : mkS (fun k => !!r k) (!!b) = mkS r b := by simp
      rw [hinv]
      congr 1
      have hall_iff :
          ((List.range B).all (fun j => readBit (mkS (fun k => !r k) (!b)) (bx + j)) &&
            readBit (mkS (fun k => !r k) (!b)) a) = true ↔
          (r = (fun _ => false) ∧ b = false) := by
        rw [Bool.and_eq_true, List.all_eq_true, hmkS_read_a]
        constructor
        · rintro ⟨hr, hb⟩
          refine ⟨funext fun k => ?_, Bool.eq_false_iff.mpr fun h => by subst h; cases hb⟩
          have h1 := hr k.val (List.mem_range.mpr k.isLt)
          rw [hmkS_read_blk] at h1
          exact Bool.eq_false_iff.mpr fun hk => by rw [hk] at h1; cases h1
        · rintro ⟨rfl, rfl⟩
          refine ⟨fun j hj => ?_, rfl⟩
          have hj_lt : j < B := List.mem_range.mp hj
          simpa using hmkS_read_blk (fun _ : Fin B => true) true ⟨j, hj_lt⟩
      by_cases hcond : r = (fun _ => false) ∧ b = false
      · rw [ite_eq_left hcond, ite_eq_left (hall_iff.mpr hcond)]
      · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (hall_iff.mp h))]
    -- Now sandwich `X_blk ; MCZ ; X_blk` between `H_blk` and `H_blk`, using `H_blk^2 = I`!
    have hH_inv (z : BitString B) (c : Bool) :
        Circuit.eval (Circuit.ofCodes W H_blk)
          (Circuit.eval (Circuit.ofCodes W H_blk) (ket (mkS z c))) = ket (mkS z c) := by
      have hsB_sq' : sB * sB = ((2 : ℂ) ^ (B + 1))⁻¹ := by
        dsimp only [sB]
        rw [← mul_pow]
        have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          push_cast; rfl
        rw [hs2, inv_pow]
      rw [hH_eval, map_sum]
      simp_rw [map_sum, map_smul, hH_eval, Finset.smul_sum, smul_smul]
      rw [← Fintype.sum_prod_type']
      conv_lhs => arg 2; ext p; rw [← Fintype.sum_prod_type']
      rw [Finset.sum_comm]
      have hterm (q : BitString B × Bool) :
          (∑ p : BitString B × Bool,
            (((if (z ⬝ᵥ p.1) ^^ (c && p.2) then (-1 : ℂ) else 1) * sB) *
              ((if (p.1 ⬝ᵥ q.1) ^^ (p.2 && q.2) then (-1 : ℂ) else 1) * sB)) •
              ket (mkS q.1 q.2)) =
          (if q = (z, c) then (1 : ℂ) else 0) • ket (mkS q.1 q.2) := by
        rw [← Finset.sum_smul]
        congr 1
        rw [Fintype.sum_prod_type]
        have hfac : ∀ (r : BitString B) (b : Bool),
            (((if (z ⬝ᵥ r) ^^ (c && b) then (-1 : ℂ) else 1) * sB) *
              ((if (r ⬝ᵥ q.1) ^^ (b && q.2) then (-1 : ℂ) else 1) * sB)) =
            (sB * sB) *
              ((if (z + q.1) ⬝ᵥ r then (-1 : ℂ) else 1) *
                (if (c ^^ q.2) && b then (-1 : ℂ) else 1)) := by
          intro r b
          have hdot_add : (z + q.1) ⬝ᵥ r = ((z ⬝ᵥ r) ^^ (r ⬝ᵥ q.1)) := by
            have hcomm : q.1 ⬝ᵥ r = r ⬝ᵥ q.1 := dotProduct_comm q.1 r
            rw [← hcomm, ← Bool.add_eq_xor]
            simp only [dotProduct, Pi.add_apply]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            cases z k <;> cases q.1 k <;> cases r k <;> rfl
          rw [hdot_add]
          cases (z ⬝ᵥ r) <;> cases (r ⬝ᵥ q.1) <;> cases c <;> cases b <;> cases q.2 <;>
            simp
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sum_sign_dotProduct_bool]
        have hb_sum : (∑ b : Bool, if (c ^^ q.2) && b then (-1 : ℂ) else 1) =
            if c = q.2 then 2 else 0 := by
          rw [Fintype.sum_bool]
          cases c <;> cases q.2 <;> norm_num
        rw [hb_sum, hsB_sq']
        have hadd0 : z + q.1 = 0 ↔ q.1 = z := by
          constructor
          · intro h; funext k; have hk := congrFun h k
            simp only [Pi.add_apply, Pi.zero_apply, Bool.add_eq_xor] at hk
            revert hk; cases z k <;> cases q.1 k <;> decide
          · rintro rfl; funext k
            exact Bool.xor_self (q.1 k)
        by_cases hqeq : q = (z, c)
        · rcases q with ⟨q1, q2⟩
          injection hqeq with h1 h2
          subst h1; subst h2
          rw [ite_eq_left rfl, ite_eq_left (hadd0.mpr rfl), ite_eq_left rfl]
          rw [pow_succ]
          have h2B : (2 : ℂ) ^ B ≠ 0 := pow_ne_zero B (by norm_num)
          field_simp [h2B]
        · rw [ite_eq_right hqeq]
          by_cases h1 : z + q.1 = 0
          · have h2 : c ≠ q.2 := fun hc => hqeq (Prod.ext (hadd0.mp h1) hc.symm)
            rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero]
          · rw [ite_eq_right h1, zero_mul, mul_zero]
      simp_rw [hterm]
      rw [Finset.sum_eq_single (z, c)]
      · simp
      · intro q _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [groverDiffusionCodes_eq]
    have hsplit : Circuit.ofCodes W
        (H_blk ++ X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk ++ H_blk) =
        Circuit.ofCodes W H_blk ++
          Circuit.ofCodes W (X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk) ++
          Circuit.ofCodes W H_blk := by
      simp [Circuit.ofCodes_append, List.append_assoc]
    rw [hsplit, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append]
    have hmid :
        Circuit.eval (Circuit.ofCodes W (X_blk ++ mczBlockPlusOne bx B a anc ++ X_blk))
          (Circuit.eval (Circuit.ofCodes W H_blk) (ket (mkS xi ai))) =
        ∑ r : BitString B, ∑ b : Bool,
          ((if (xi ⬝ᵥ r) ^^ (ai && b) then (-1 : ℂ) else 1) * sB) •
            ((if r = (fun _ => false) ∧ b = false then (-1 : ℂ) else 1) • ket (mkS r b)) := by
      rw [hH_eval xi ai, map_sum]
      simp_rw [map_sum, map_smul, hXMX]
    rw [hmid]
    have hsub_term :
        (∑ r : BitString B, ∑ b : Bool,
          ((if (xi ⬝ᵥ r) ^^ (ai && b) then (-1 : ℂ) else 1) * sB) •
            ((if r = (fun _ => false) ∧ b = false then (-1 : ℂ) else 1) • ket (mkS r b))) =
        Circuit.eval (Circuit.ofCodes W H_blk) (ket (mkS xi ai)) -
          (2 * sB) • ket (mkS (fun _ => false) false) := by
      rw [hH_eval xi ai, sub_eq_add_neg, ← neg_smul]
      have hdiff :
          (∑ r : BitString B, ∑ b : Bool,
            ((if (xi ⬝ᵥ r) ^^ (ai && b) then (-1 : ℂ) else 1) * sB) •
              ((if r = (fun _ => false) ∧ b = false then (-1 : ℂ) else 1) • ket (mkS r b))) -
          (∑ r : BitString B, ∑ b : Bool,
            ((if (xi ⬝ᵥ r) ^^ (ai && b) then (-1 : ℂ) else 1) * sB) • ket (mkS r b)) =
          (-(2 * sB)) • ket (mkS (fun _ => false) false) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single (fun _ : Fin B => false)]
        · rw [Finset.sum_eq_single false]
          · have hdot0 : xi ⬝ᵥ (fun _ : Fin B => false) = false :=
              Finset.sum_eq_zero fun k _ => Bool.and_false (xi k)
            simp only [hdot0, Bool.and_false, Bool.xor_false, Bool.false_eq_true, ↓reduceIte,
              one_mul, and_self, smul_smul]
            rw [← sub_smul]; congr 1; ring
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro r _ hr
          exact Finset.sum_eq_zero fun b _ => by simp [hr]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact eq_add_of_sub_eq' hdiff
    rw [hsub_term, map_sub, map_smul, hH_inv xi ai, hmkS_zero, hH_zero]
  -- Combine Stage 1a (`H_blk`), Stage 1b (`groverOraclePhaseCodes`), and Stage 1c (diffusion).
  rw [groverBlockCodes_eq]
  rw [OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append, toCircuit_liftCodes,
    toCircuit_liftCodes, Cslib.Quantum.Circuit.eval_append, Cslib.Quantum.Circuit.eval_append]
  change Circuit.eval (Circuit.ofCodes W (groverDiffusionCodes bx B a anc))
      (Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
          (groverOraclePhaseCodes w B bx a i.val))
        (Circuit.eval (Circuit.ofCodes W H_blk) (ket X))) = _
  rw [hH_zero, map_sum]
  simp_rw [map_sum, map_smul]
  have hphase_mkS (xi : BitString B) (ai : Bool) :
      Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
        (groverOraclePhaseCodes w B bx a i.val)) (ket (mkS xi ai)) =
      (if yzBlockOracle n O_bool i xi = false ∧ ai = false then (-1 : ℂ) else 1) •
        ket (mkS xi ai) := by
    have hcl : ∀ q ≤ yzSymBits n, readBit (mkS xi ai) q = false := fun q hq => by
      rw [hmkS_read_out xi ai (by omega) (by omega)]
      exact hclean_pref q hq
    have h := eval_groverOraclePhaseCodes_ket (ℓ := ℓ) i O_bool (mkS xi ai) hcl
    have hfn : (fun k : Fin B => readBit (mkS xi ai) (bx + k.val)) = xi :=
      funext fun k => hmkS_read_blk xi ai k
    change Circuit.eval (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
        (groverOraclePhaseCodes w B bx a i.val)) (ket (mkS xi ai)) =
      (if yzBlockOracle n O_bool i (fun k : Fin B => readBit (mkS xi ai) (bx + k.val)) = false ∧
          readBit (mkS xi ai) a = false then (-1 : ℂ) else 1) • ket (mkS xi ai) at h
    rw [hfn, hmkS_read_a] at h
    exact h
  simp_rw [hphase_mkS, map_smul, hdiff_eval, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have hsB_sq : sB * sB = ((2 : ℂ) ^ (B + 1))⁻¹ := by
    dsimp only [sB]
    rw [← mul_pow]
    have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    rw [hs2, inv_pow]
  have hsum_scalar :
      (∑ xi : BitString B, ∑ ai : Bool,
        sB * (if yzBlockOracle n O_bool i xi = false ∧ ai = false then (-1 : ℂ) else 1) *
          (2 * sB)) =
      2 * (1 - (yzBlockNullFrac n O_bool i : ℂ)) := by
    have hfactor : ∀ (xi : BitString B) (ai : Bool),
        sB * (if yzBlockOracle n O_bool i xi = false ∧ ai = false then (-1 : ℂ) else 1) * (2 * sB) =
        (2 * (sB * sB)) *
          (1 - if yzBlockOracle n O_bool i xi = false ∧ ai = false then (2 : ℂ) else 0) := by
      intro xi ai
      split_ifs <;> ring
    simp_rw [hfactor, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, hsB_sq]
    have hmarked :
        (∑ xi : BitString B, ∑ ai : Bool,
          if yzBlockOracle n O_bool i xi = false ∧ ai = false then (2 : ℂ) else 0) =
        2 * ((Finset.univ.filter fun xi : BitString B =>
          yzBlockOracle n O_bool i xi = false).card : ℂ) := by
      simp_rw [Fintype.sum_bool]
      simp only [Bool.true_eq_false, and_false, ↓reduceIte, zero_add, and_true,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hmarked, yzBlockNullFrac_eq]
    dsimp only [B]
    push_cast
    rw [pow_succ]
    have h2B : (2 : ℂ) ^ yzBlockBits n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2B]
  simp_rw [← Finset.sum_smul]
  have hsum_eq :
      (∑ x : BitString B, ∑ x_1 : Bool,
        sB * ((if yzBlockOracle n O_bool i x = false ∧ x_1 = false then (-1 : ℂ) else 1) *
          (2 * sB))) =
      2 * (1 - (yzBlockNullFrac n O_bool i : ℂ)) := by
    rw [← hsum_scalar]
    refine Finset.sum_congr rfl fun xi _ => Finset.sum_congr rfl fun ai _ => by ring
  rw [hsum_eq, Finset.smul_sum]
  simp_rw [Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun xi _ => Finset.sum_congr rfl fun ai _ => ?_
  rw [← sub_smul]
  congr 1
  rw [yzGroverBlockAmp_eq]
  split_ifs <;> ring

/-! ### 6. Full Stage 0 + Stage 1 closed form and Stage 2–5 semantics -/

/-- Exact closed-form Stage-1 Grover product state on `(R_x, R_a)` with clean `R_u = 0` for any
input-length parameter `ℓ`. -/
theorem eval_yzStage1_ket {n : ℕ} (ℓ : ℕ) (hn : 1 ≤ n)
    (O_bool : BitString (yzSymBits n) → Bool) :
    Circuit.eval
      (OracleCircuit.toCircuit (yzSampWidth n ℓ) (fun q (_ : Fin 1) => O_bool q)
        ((List.range n).flatMap fun i =>
          groverBlockCodes (yzFieldDeg n) (yzBlockBits n)
            (yzSampXStart n ℓ) (yzSampAStart n ℓ) (yzSampAncStart n ℓ) i))
      (ket fun _ => false) =
    ∑ x : BitString (yzOutBits n), ∑ a : Fin n → Bool,
      (∏ i : Fin n, yzGroverBlockAmp n O_bool i (yzBlockSlice n x i) (a i)) •
        ket (yzSampPack n ℓ x a 0) := by
  let w := yzFieldDeg n
  let B := yzBlockBits n
  let xStart := yzSampXStart n ℓ
  let aStart := yzSampAStart n ℓ
  let uStart := yzSampUStart n ℓ
  let ancStart := yzSampAncStart n ℓ
  let W := yzSampWidth n ℓ
  obtain ⟨hPref, hX, hA, hU, hAnc, hW⟩ := yzSampOffsets_eq n ℓ
  have hpref2 : yzSymBits n + 1 ≤ yzSampPrefW n ℓ := by rw [hPref]; exact le_max_right _ _
  have hx1 : yzSampPrefW n ℓ ≤ xStart := by dsimp only [xStart]; rw [hX]; exact le_max_left _ _
  have hN_eq : yzOutBits n = n * B := yzOutBits_eq n
  -- Stage 1: induction on `k ≤ n`.
  let packPref (k : ℕ) (xs : Fin k → BitString B) (as : Fin k → Bool) : Fin W → Bool :=
    fun q =>
      if hx : ∃ j : Fin k, xStart + j.val * B ≤ q.val ∧ q.val < xStart + j.val * B + B then
        xs (Classical.choose hx)
          ⟨q.val - (xStart + (Classical.choose hx).val * B),
            by have hj := Classical.choose_spec hx; omega⟩
      else if ha : ∃ j : Fin k, q.val = aStart + j.val then
        as (Classical.choose ha)
      else false
  have hpack_read_blk {k : ℕ} (hk : k ≤ n) (xs : Fin k → BitString B) (as : Fin k → Bool)
      (j : Fin k) (r : Fin B) :
      readBit (packPref k xs as) (xStart + j.val * B + r.val) = xs j r := by
    have hqW : xStart + j.val * B + r.val < W := by
      have hmul : (j.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by have := j.isLt; omega)
      have h1 : j.val * B + B = (j.val + 1) * B := by ring
      have := r.isLt; omega
    rw [readBit_of_lt _ hqW]
    dsimp only [packPref]
    have hex : ∃ j' : Fin k, xStart + j'.val * B ≤ xStart + j.val * B + r.val ∧
        xStart + j.val * B + r.val < xStart + j'.val * B + B :=
      ⟨j, by omega, by have := r.isLt; omega⟩
    rw [dite_eq_left hex]
    have hj_eq : Classical.choose hex = j := by
      have hsp := Classical.choose_spec hex
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (Classical.choose hex).val + 1 ≤ j.val := hlt
        have hmul := Nat.mul_le_mul_right B this
        rw [Nat.add_mul, one_mul] at hmul; omega
      · have : j.val + 1 ≤ (Classical.choose hex).val := hgt
        have hmul := Nat.mul_le_mul_right B this
        rw [Nat.add_mul, one_mul] at hmul
        have := r.isLt; omega
    simp only [hj_eq, Nat.add_sub_cancel_left, Fin.eta]
  have hpack_read_a {k : ℕ} (hk : k ≤ n) (xs : Fin k → BitString B) (as : Fin k → Bool)
      (j : Fin k) :
      readBit (packPref k xs as) (aStart + j.val) = as j := by
    have hqW : aStart + j.val < W := by have := j.isLt; omega
    rw [readBit_of_lt _ hqW]
    dsimp only [packPref]
    have hno_x : ¬∃ j' : Fin k, xStart + j'.val * B ≤ aStart + j.val ∧
        aStart + j.val < xStart + j'.val * B + B := by
      rintro ⟨j', _, hlt⟩
      have hmul : (j'.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B (by have := j'.isLt; omega)
      have h1 : j'.val * B + B = (j'.val + 1) * B := by ring
      omega
    rw [dite_eq_right hno_x]
    have hex : ∃ j' : Fin k, aStart + j.val = aStart + j'.val := ⟨j, rfl⟩
    rw [dite_eq_left hex]
    have hj_eq : Classical.choose hex = j := by
      have hsp := Classical.choose_spec hex
      exact Fin.ext (by omega)
    rw [hj_eq]
  have hpack_read_zero {k : ℕ} (xs : Fin k → BitString B) (as : Fin k → Bool) (q : ℕ)
      (hqx : ∀ j : Fin k, ¬(xStart + j.val * B ≤ q ∧ q < xStart + j.val * B + B))
      (hqa : ∀ j : Fin k, q ≠ aStart + j.val) :
      readBit (packPref k xs as) q = false := by
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW]
      dsimp only [packPref]
      rw [dite_eq_right (by rintro ⟨j, hj⟩; exact hqx j hj),
        dite_eq_right (by rintro ⟨j, hj⟩; exact hqa j hj)]
    · rw [readBit_of_le _ (not_lt.mp hqW)]
  have hind : ∀ k (hk : k ≤ n),
      Circuit.eval
        (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
          ((List.range k).flatMap fun i => groverBlockCodes w B xStart aStart ancStart i))
        (ket fun _ => false) =
      ∑ xs : Fin k → BitString B, ∑ as : Fin k → Bool,
        (∏ j : Fin k, yzGroverBlockAmp n O_bool ⟨j.val, by omega⟩ (xs j) (as j)) •
          ket (packPref k xs as) := by
    intro k hk
    induction k with
    | zero =>
      simp only [List.range_zero, List.flatMap_nil, OracleCircuit.toCircuit, List.filterMap_nil,
        Circuit.eval_nil, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
        Finset.prod_empty, one_smul]
      congr 1
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        OracleCircuit.toCircuit_append, Cslib.Quantum.Circuit.eval_append, ih (by omega),
        map_sum]
      simp_rw [map_sum, map_smul]
      let ik : Fin n := ⟨k, hk⟩
      have hbxW : xStart + k * B + B ≤ W := by
        have hmul : (k + 1) * B ≤ n * B := Nat.mul_le_mul_right B hk
        have h1 : k * B + B = (k + 1) * B := by ring
        omega
      have haW : aStart + k < W := by omega
      have hstep (xs : Fin k → BitString B) (as : Fin k → Bool) :
          Circuit.eval
            (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
              (groverBlockCodes w B xStart aStart ancStart k))
            (ket (packPref k xs as)) =
          ∑ xk : BitString B, ∑ ak : Bool,
            yzGroverBlockAmp n O_bool ik xk ak •
              ket (packPref (k + 1) (Fin.snoc xs xk) (Fin.snoc as ak)) := by
        have hcl_pref : ∀ q ≤ yzSymBits n, readBit (packPref k xs as) q = false := fun q hq =>
          hpack_read_zero xs as q (fun j => by omega) (fun j => by omega)
        have hcl_blk : ∀ r < B, readBit (packPref k xs as) (xStart + k * B + r) = false :=
          fun r hr => hpack_read_zero xs as _
            (fun j => by
              have hmul : (j.val + 1) * B ≤ k * B := Nat.mul_le_mul_right B j.isLt
              have h1 : j.val * B + B = (j.val + 1) * B := by ring
              omega)
            (fun j => by
              have hmul : (k + 1) * B ≤ n * B := Nat.mul_le_mul_right B hk
              have h1 : k * B + B = (k + 1) * B := by ring
              omega)
        have hcl_a : readBit (packPref k xs as) (aStart + k) = false :=
          hpack_read_zero xs as _
            (fun j => by
              have hjlt : j.val + 1 ≤ n := by have := j.isLt; omega
              have hmul : (j.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B hjlt
              have h1 : j.val * B + B = (j.val + 1) * B := by ring
              omega)
            (fun j => by have := j.isLt; omega)
        have hcl_anc : ∀ t < B - 1, readBit (packPref k xs as) (ancStart + t) = false :=
          fun t ht => hpack_read_zero xs as _
            (fun j => by
              have hjlt : j.val + 1 ≤ n := by have := j.isLt; omega
              have hmul : (j.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B hjlt
              have h1 : j.val * B + B = (j.val + 1) * B := by ring
              omega)
            (fun j => by have := j.isLt; omega)
        have hg := eval_groverBlockCodes_ket (ℓ := ℓ) ik O_bool (packPref k xs as)
          hcl_pref hcl_blk hcl_a hcl_anc
        rw [hg]
        refine Finset.sum_congr rfl fun xk _ => Finset.sum_congr rfl fun ak _ => ?_
        congr 1; congr 1
        refine funext_readBit fun q => ?_
        by_cases hqa : q = aStart + k
        · subst hqa
          rw [readBit_of_lt _ haW, Function.update_self]
          have h2 := hpack_read_a hk (Fin.snoc xs xk) (Fin.snoc as ak) (Fin.last k)
          simpa [Fin.snoc_last] using h2.symm
        · by_cases hqb : xStart + k * B ≤ q ∧ q < xStart + k * B + B
          · have hqW : q < W := by omega
            rw [readBit_of_lt _ hqW, Function.update_of_ne (fun h => hqa (congrArg Fin.val h)),
              glue_blockEmb_apply, dite_eq_left hqb]
            have h2 := hpack_read_blk hk (Fin.snoc xs xk) (Fin.snoc as ak)
              (Fin.last k) ⟨q - (xStart + k * B), by omega⟩
            simp only [Fin.val_last, Fin.snoc_last] at h2
            rw [Nat.add_sub_cancel' hqb.1] at h2
            exact h2.symm
          · have hleft : readBit (Function.update
                (glue (blockEmb (xStart + k * B) hbxW) xk (packPref k xs as))
                  ⟨aStart + k, haW⟩ ak) q =
                readBit (packPref k xs as) q := by
              by_cases hqW : q < W
              · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
                  Function.update_of_ne (fun h => hqa (congrArg Fin.val h)),
                  glue_blockEmb_apply, dite_eq_right hqb]
              · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]
            rw [hleft]
            by_cases hex_x : ∃ j : Fin k, xStart + j.val * B ≤ q ∧ q < xStart + j.val * B + B
            · obtain ⟨j, hj⟩ := hex_x
              have h1 := hpack_read_blk (by omega) xs as j ⟨q - (xStart + j.val * B), by omega⟩
              have h2 := hpack_read_blk hk (Fin.snoc xs xk) (Fin.snoc as ak)
                j.castSucc ⟨q - (xStart + j.val * B), by omega⟩
              simp only [Fin.val_castSucc, Fin.snoc_castSucc] at h2
              rw [Nat.add_sub_cancel' hj.1] at h1 h2
              exact h1.trans h2.symm
            · by_cases hex_a : ∃ j : Fin k, q = aStart + j.val
              · obtain ⟨j, hj⟩ := hex_a
                subst hj
                have h1 := hpack_read_a (by omega) xs as j
                have h2 := hpack_read_a hk (Fin.snoc xs xk) (Fin.snoc as ak) j.castSucc
                simp only [Fin.val_castSucc, Fin.snoc_castSucc] at h2
                exact h1.trans h2.symm
              · rw [hpack_read_zero xs as q (fun j hj => hex_x ⟨j, hj⟩) (fun j hj => hex_a ⟨j, hj⟩),
                  hpack_read_zero (Fin.snoc xs xk) (Fin.snoc as ak) q
                    (fun j => Fin.lastCases hqb (fun j' hj' => hex_x ⟨j', hj'⟩) j)
                    (fun j => Fin.lastCases hqa (fun j' hj' => hex_a ⟨j', hj'⟩) j)]
      simp_rw [hstep, Finset.smul_sum, smul_smul]
      let eX : (Fin k → BitString B) × BitString B ≃ (Fin (k + 1) → BitString B) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last k))
          left_inv := fun ⟨xs, xk⟩ => Prod.ext (funext fun j => by simp [Fin.init]) (by simp)
          right_inv := fun f => funext fun j => Fin.lastCases (by simp)
            (fun j' => by simp [Fin.init]) j }
      let eA : (Fin k → Bool) × Bool ≃ (Fin (k + 1) → Bool) :=
        { toFun := fun p => Fin.snoc p.1 p.2
          invFun := fun f => (Fin.init f, f (Fin.last k))
          left_inv := fun ⟨as, ak⟩ => Prod.ext (funext fun j => by simp [Fin.init]) (by simp)
          right_inv := fun f => funext fun j => Fin.lastCases (by simp)
            (fun j' => by simp [Fin.init]) j }
      rw [← eX.sum_comp, Fintype.sum_prod_type]
      simp_rw [← eA.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xs _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xk _ => Finset.sum_congr rfl fun as _ =>
        Finset.sum_congr rfl fun ak _ => ?_
      simp only [eX, eA, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
      rfl
  rw [hind n le_rfl]
  -- Re-index `xs : Fin n → BitString B` to `x : BitString (yzOutBits n)` via `yzBlockUnpack`.
  let eBlk : (Fin n → BitString B) ≃ BitString (yzOutBits n) :=
    { toFun := yzBlockUnpack n
      invFun := yzBlockSlice n
      left_inv := fun xs => funext fun i => yzBlockSlice_yzBlockUnpack n xs i
      right_inv := yzBlockUnpack_yzBlockSlice n }
  rw [← eBlk.sum_comp]
  refine Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun as _ => ?_
  have hslice (i : Fin n) : yzBlockSlice n (eBlk xs) i = xs i :=
    yzBlockSlice_yzBlockUnpack n xs i
  simp_rw [hslice]
  congr 1; congr 1
  refine funext_readBit fun q => ?_
  by_cases hqx : xStart ≤ q ∧ q < aStart
  · have hqW : q < W := by omega
    have hidx : q - xStart < yzOutBits n := by omega
    let p := (yzOutIdxEquiv n).symm ⟨q - xStart, hidx⟩
    have hq_eq : q = xStart + p.1.val * B + p.2.val := by
      have h1 : (⟨q - xStart, hidx⟩ : Fin (yzOutBits n)) = yzOutIdxEquiv n p := by simp [p]
      have h2 := congrArg Fin.val h1
      rw [yzOutIdxEquiv_val] at h2
      dsimp only [B, p] at h2 ⊢
      omega
    have h1 := hpack_read_blk le_rfl xs as p.1 p.2
    rw [← hq_eq] at h1
    rw [h1, readBit_of_lt _ hqW, yzSampPack_x _ _ _ _ _ _ hqx]
    exact (yzBlockUnpack_apply n xs ⟨q - xStart, hidx⟩).symm
  · by_cases hqa : aStart ≤ q ∧ q < uStart
    · have hqW : q < W := by omega
      have hidx : q - aStart < n := by omega
      have h1 := hpack_read_a le_rfl xs as ⟨q - aStart, hidx⟩
      rw [Nat.add_sub_cancel' hqa.1] at h1
      rw [h1, readBit_of_lt _ hqW, yzSampPack_a _ _ _ _ _ _ hqa]
    · rw [hpack_read_zero xs as q
        (fun j => by
          have hmul : (j.val + 1) * B ≤ n * B := Nat.mul_le_mul_right B j.isLt
          have h1 : j.val * B + B = (j.val + 1) * B := by ring
          omega)
        (fun j => by have := j.isLt; omega)]
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW]
        by_cases hqu : uStart ≤ q ∧ q < ancStart
        · rw [yzSampPack_u _ _ _ _ _ _ hqu]; rfl
        · rw [yzSampPack_outside _ _ _ _ _ _ (by dsimp only; omega)]
      · rw [readBit_of_le _ (not_lt.mp hqW)]

/-- Exact closed-form state of `yzQuantumSampler` on `(n, [])` and oracle `O_bool`:
Stage 0 + Stage 1 prepare the product of independent 1-step Grover block states on `(R_x, R_a)`
with clean `R_u = 0`, followed by the oracle-free post-stage unitary `yzPostStageCodes n 0`. -/
theorem yzQuantumSampler_run_eq {n : ℕ} (hn : 1 ≤ n)
    (O_bool : BitString (yzSymBits n) → Bool) :
    yzQuantumSampler.run n [] (fun q _ => O_bool q) (ket Fin.elim0) =
      Circuit.eval (Circuit.ofCodes (yzSampWidth n 0) (yzPostStageCodes n 0))
        (∑ x : BitString (yzOutBits n), ∑ a : Fin n → Bool,
          (∏ i : Fin n, yzGroverBlockAmp n O_bool i (yzBlockSlice n x i) (a i)) •
            ket (yzSampPack n 0 x a 0)) := by
  let W := yzSampWidth n 0
  have hPref := yzSampPrefW_eq n 0
  have hX := yzSampXStart_eq n 0
  have hA := yzSampAStart_eq n 0
  have hU := yzSampUStart_eq n 0
  have hAnc := yzSampAncStart_eq n 0
  have hW := yzSampWidth_eq n 0
  have hpref1 : 2 * n + 1 + 0 ≤ yzSampPrefW n 0 := by rw [hPref]; exact le_max_left _ _
  have hx1 : yzSampPrefW n 0 ≤ yzSampXStart n 0 := by rw [hX]; exact le_max_left _ _
  have hrun := UniformOracleCircuitFamily.run_ket yzQuantumSampler n []
    (fun (q : Fin (yzSymBits n) → Bool) (_ : Fin 1) => O_bool q) Fin.elim0
  refine hrun.trans ?_
  change Cslib.Quantum.Circuit.eval
    (OracleCircuit.toCircuit W (fun q (_ : Fin 1) => O_bool q)
      (yzSamplerInstructionsOf n 0 (yzEncCirc n).code (yzDecCirc n).code))
    (ket (inputState W (encPair encUnary encBits (n, []) ++ List.ofFn Fin.elim0))) = _
  rw [yzSamplerInstructionsOf_eq, OracleCircuit.toCircuit_append, OracleCircuit.toCircuit_append,
    toCircuit_liftCodes, toCircuit_liftCodes, Cslib.Quantum.Circuit.eval_append,
    Cslib.Quantum.Circuit.eval_append]
  have hlen_enc : (encPair encUnary encBits (n, [])).length ≤ W := by
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply,
      List.length_nil]
    omega
  have hclear_cl : IsClassical W (clearPrefixCodes n) := by
    rw [clearPrefixCodes_eq]
    exact isClassical_setBitsCodes (by omega)
  have hzero : classicalRun (clearPrefixCodes n)
      (inputState W (encPair encUnary encBits (n, []) ++ List.ofFn Fin.elim0)) =
      fun _ : Fin W => false := by
    refine funext_readBit fun q => ?_
    rw [clearPrefixCodes_eq, readBit_classicalRun_setBitsCodes (by omega)]
    simp only [List.ofFn_zero, List.append_nil, Nat.zero_le, zero_add, true_and, Nat.sub_zero]
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      simp only [inputState]
      split_ifs with hql
      · exact Bool.xor_self _
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hql), Option.getD_none]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW),
        ite_eq_right (by omega)]
  rw [Circuit.eval_ofCodes_ket hclear_cl, hzero, yzPostStageCodes_eq]
  congr 1
  exact eval_yzStage1_ket 0 hn O_bool

/-! ### 7. Exact basis-state semantics of Stages 2, 3, 4, and 5 -/

/-- The unique-radius-`3 n / 5` good error set for `yzDualCode n`. -/
def yzGoodError (n : ℕ) (e : BitString (yzOutBits n)) : Prop :=
  blockHWBits n e ≤ 3 * n / 5 ∧
    ∀ v ∈ yzDualCode n, v ≠ 0 → 3 * n / 5 < blockHWBits n (e + v)

theorem yzGoodError_iff (n : ℕ) (e : BitString (yzOutBits n)) :
    yzGoodError n e ↔
      blockHWBits n e ≤ 3 * n / 5 ∧
        ∀ v ∈ yzDualCode n, v ≠ 0 → 3 * n / 5 < blockHWBits n (e + v) := by
  rfl

/-- Stage 2 (`H_x`): Fourier transform on `R_x`. -/
theorem eval_yzStage2_ket (n ℓ : ℕ) (x : BitString (yzOutBits n)) (a : Fin n → Bool)
    (u : BitString (yzDualBits n)) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ) (hadamardCodes (yzSampXStart n ℓ) (yzOutBits n)))
      (ket (yzSampPack n ℓ x a u)) =
    ∑ e : BitString (yzOutBits n),
      ((if x ⬝ᵥ e then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzOutBits n)) •
        ket (yzSampPack n ℓ e a u) := by
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hW := yzSampWidth_eq n ℓ
  have hxW : yzSampXStart n ℓ + yzOutBits n ≤ yzSampWidth n ℓ := by omega
  rw [eval_hadamardCodes_ket_any hxW]
  have hcomp : yzSampPack n ℓ x a u ∘ blockEmb (yzSampXStart n ℓ) hxW = x := by
    funext k
    simp only [Function.comp_apply]
    have hx : yzSampXStart n ℓ ≤ (blockEmb (yzSampXStart n ℓ) hxW k).val ∧
        (blockEmb (yzSampXStart n ℓ) hxW k).val < yzSampAStart n ℓ := by
      rw [blockEmb_apply_val]; have := k.isLt; omega
    rw [yzSampPack_x _ _ _ _ _ _ hx]
    congr 1; apply Fin.ext; simp [blockEmb_apply_val]
  rw [hcomp]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1; congr 1
  funext q
  rw [glue_blockEmb_apply]
  by_cases hq : yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ
  · have hq' : yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampXStart n ℓ + yzOutBits n := by omega
    rw [dite_eq_left hq', yzSampPack_x _ _ _ _ _ _ hq]
  · have hq' : ¬(yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampXStart n ℓ + yzOutBits n) := by omega
    rw [dite_eq_right hq']
    by_cases ha : yzSampAStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ
    · rw [yzSampPack_a _ _ _ _ _ _ ha, yzSampPack_a _ _ _ _ _ _ ha]
    · by_cases hu : yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampAncStart n ℓ
      · rw [yzSampPack_u _ _ _ _ _ _ hu, yzSampPack_u _ _ _ _ _ _ hu]
      · have ho : q.val < yzSampXStart n ℓ ∨ yzSampAncStart n ℓ ≤ q.val := by omega
        rw [yzSampPack_outside _ _ _ _ _ _ ho, yzSampPack_outside _ _ _ _ _ _ ho]

/-- Stage 3 (`H_u` followed by reversible dual encoding): maps `|pack e a 0⟩` to
`2^{-K_b/2} ∑_u |pack (e + yzDualEncode n u) a u⟩`. -/
theorem eval_yzStage3_ket (n ℓ : ℕ) (e : BitString (yzOutBits n)) (a : Fin n → Bool) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ)
        (hadamardCodes (yzSampUStart n ℓ) (yzDualBits n) ++
          reversibleXorCodes (yzSampUStart n ℓ) (yzSampXStart n ℓ) (yzSampAncStart n ℓ)
            (yzDualBits n) (yzEncCirc n).code))
      (ket (yzSampPack n ℓ e a 0)) =
    ∑ u : BitString (yzDualBits n),
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzDualBits n)) •
        ket (yzSampPack n ℓ (e + yzDualEncode n u) a u) := by
  let W := yzSampWidth n ℓ
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hAncS := yzSampAncSize_eq n
  have hW := yzSampWidth_eq n ℓ
  have huW : yzSampUStart n ℓ + yzDualBits n ≤ W := by omega
  have henc_len : (yzEncCirc n).code.2.length = yzOutBits n := by simp [Circuit.code]
  have hanc_enc : yzDualBits n + (yzEncCirc n).code.1.length + 1 ≤ yzSampAncSize n := by
    rw [hAncS]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hcl : IsClassical W (reversibleXorCodes (yzSampUStart n ℓ) (yzSampXStart n ℓ)
      (yzSampAncStart n ℓ) (yzDualBits n) (yzEncCirc n).code) :=
    isClassical_reversibleXorCodes (by omega) (by rw [henc_len]; omega) (by omega)
  rw [Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append,
    eval_hadamardCodes_ket_any huW, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hcomp0 : yzSampPack n ℓ e a 0 ∘ blockEmb (yzSampUStart n ℓ) huW = 0 := by
    funext k
    simp only [Function.comp_apply]
    have hu : yzSampUStart n ℓ ≤ (blockEmb (yzSampUStart n ℓ) huW k).val ∧
        (blockEmb (yzSampUStart n ℓ) huW k).val < yzSampAncStart n ℓ := by
      rw [blockEmb_apply_val]; have := k.isLt; omega
    rw [yzSampPack_u _ _ _ _ _ _ hu]
    rfl
  have hdot0 : (0 : BitString (yzDualBits n)) ⬝ᵥ u = false := by
    simp only [dotProduct, Pi.zero_apply, zero_mul, Finset.sum_const_zero]; rfl
  have hglue : glue (blockEmb (yzSampUStart n ℓ) huW) u (yzSampPack n ℓ e a 0) =
      yzSampPack n ℓ e a u := by
    funext q
    rw [glue_blockEmb_apply]
    by_cases hqu : yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampAncStart n ℓ
    · have hqu' : yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ + yzDualBits n := by omega
      rw [dite_eq_left hqu', yzSampPack_u _ _ _ _ _ _ hqu]
    · have hqu' : ¬(yzSampUStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ + yzDualBits n) := by
        omega
      rw [dite_eq_right hqu']
      by_cases hx : yzSampXStart n ℓ ≤ q.val ∧ q.val < yzSampAStart n ℓ
      · rw [yzSampPack_x _ _ _ _ _ _ hx, yzSampPack_x _ _ _ _ _ _ hx]
      · by_cases ha : yzSampAStart n ℓ ≤ q.val ∧ q.val < yzSampUStart n ℓ
        · rw [yzSampPack_a _ _ _ _ _ _ ha, yzSampPack_a _ _ _ _ _ _ ha]
        · have ho : q.val < yzSampXStart n ℓ ∨ yzSampAncStart n ℓ ≤ q.val := by omega
          rw [yzSampPack_outside _ _ _ _ _ _ ho, yzSampPack_outside _ _ _ _ _ _ ho]
  rw [hcomp0, hdot0, hglue]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, map_smul]
  rw [Circuit.eval_ofCodes_ket hcl]
  congr 1; congr 1
  refine funext_readBit fun q => ?_
  have hanc_zero : ∀ t ≤ yzDualBits n + (yzEncCirc n).code.1.length,
      readBit (yzSampPack n ℓ e a u) (yzSampAncStart n ℓ + t) = false := fun t ht => by
    have hlt : yzSampAncStart n ℓ + t < W := by omega
    rw [readBit_of_lt _ hlt, yzSampPack_outside _ _ _ _ _ _ (Or.inr (by dsimp only; omega))]
  rw [readBit_classicalRun_reversibleXorCodes (yzEncCirc n)
    (by omega) (by omega) (Or.inr (by omega)) (by omega)
    (yzSampPack n ℓ e a u) hanc_zero q]
  have hinp : (fun j : Fin (yzDualBits n) => readBit (yzSampPack n ℓ e a u)
      (yzSampUStart n ℓ + j.val)) = u := by
    funext j
    have hlt : yzSampUStart n ℓ + j.val < W := by have := j.isLt; omega
    rw [readBit_of_lt _ hlt, yzSampPack_u _ _ _ _ _ _ (by dsimp only; have := j.isLt; omega)]
    congr 1; apply Fin.ext; simp
  rw [hinp, yzEncCirc_eval]
  by_cases hqx : yzSampXStart n ℓ ≤ q ∧ q < yzSampXStart n ℓ + yzOutBits n
  · rw [dite_eq_left hqx]
    have hqW : q < W := by omega
    have hqx' : yzSampXStart n ℓ ≤ q ∧ q < yzSampAStart n ℓ := by omega
    rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
      yzSampPack_x _ _ _ _ _ _ hqx', yzSampPack_x _ _ _ _ _ _ hqx']
    rfl
  · rw [dite_eq_right hqx]
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      by_cases ha : yzSampAStart n ℓ ≤ q ∧ q < yzSampUStart n ℓ
      · rw [yzSampPack_a _ _ _ _ _ _ ha, yzSampPack_a _ _ _ _ _ _ ha]
      · by_cases hu : yzSampUStart n ℓ ≤ q ∧ q < yzSampAncStart n ℓ
        · rw [yzSampPack_u _ _ _ _ _ _ hu, yzSampPack_u _ _ _ _ _ _ hu]
        · have ho : q < yzSampXStart n ℓ ∨ yzSampAncStart n ℓ ≤ q := by omega
          rw [yzSampPack_outside _ _ _ _ _ _ ho, yzSampPack_outside _ _ _ _ _ _ ho]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]

/-- Stage 4 (reversible dual decoding): on any good error `e` (`yzGoodError n e`), uncomputes
register `R_u` to `0` identically! -/
theorem eval_yzStage4_ket_good {n ℓ : ℕ} (hn : 1 ≤ n)
    (e : BitString (yzOutBits n)) (he : yzGoodError n e)
    (a : Fin n → Bool) (u : BitString (yzDualBits n)) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ)
        (reversibleXorCodes (yzSampXStart n ℓ) (yzSampUStart n ℓ) (yzSampAncStart n ℓ)
          (yzOutBits n) (yzDecCirc n).code))
      (ket (yzSampPack n ℓ (e + yzDualEncode n u) a u)) =
    ket (yzSampPack n ℓ (e + yzDualEncode n u) a 0) := by
  let W := yzSampWidth n ℓ
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hAncS := yzSampAncSize_eq n
  have hW := yzSampWidth_eq n ℓ
  have hdec_len : (yzDecCirc n).code.2.length = yzDualBits n := by simp [Circuit.code]
  have hanc_dec : yzOutBits n + (yzDecCirc n).code.1.length + 1 ≤ yzSampAncSize n := by
    rw [hAncS]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hcl : IsClassical W (reversibleXorCodes (yzSampXStart n ℓ) (yzSampUStart n ℓ)
      (yzSampAncStart n ℓ) (yzOutBits n) (yzDecCirc n).code) :=
    isClassical_reversibleXorCodes (by omega) (by rw [hdec_len]; omega) (by omega)
  rw [Circuit.eval_ofCodes_ket hcl]
  congr 1
  refine funext_readBit fun q => ?_
  have hanc_zero : ∀ t ≤ yzOutBits n + (yzDecCirc n).code.1.length,
      readBit (yzSampPack n ℓ (e + yzDualEncode n u) a u) (yzSampAncStart n ℓ + t) = false :=
    fun t ht => by
      have hlt : yzSampAncStart n ℓ + t < W := by omega
      rw [readBit_of_lt _ hlt, yzSampPack_outside _ _ _ _ _ _ (Or.inr (by dsimp only; omega))]
  rw [readBit_classicalRun_reversibleXorCodes (yzDecCirc n)
    (by omega) (by omega) (Or.inl (by omega)) (by omega)
    (yzSampPack n ℓ (e + yzDualEncode n u) a u) hanc_zero q]
  have hinp : (fun j : Fin (yzOutBits n) =>
      readBit (yzSampPack n ℓ (e + yzDualEncode n u) a u) (yzSampXStart n ℓ + j.val)) =
      yzDualEncode n u + e := by
    funext j
    have hlt : yzSampXStart n ℓ + j.val < W := by have := j.isLt; omega
    rw [readBit_of_lt _ hlt, yzSampPack_x _ _ _ _ _ _ (by dsimp only; have := j.isLt; omega)]
    have hsub : yzSampXStart n ℓ + j.val - yzSampXStart n ℓ = j.val := Nat.add_sub_cancel_left _ _
    simp only [hsub, Fin.eta, Pi.add_apply, Bool.add_eq_xor, Bool.xor_comm]
  rw [hinp, yzDecCirc_eval hn u e he.1 he.2]
  by_cases hqu : yzSampUStart n ℓ ≤ q ∧ q < yzSampUStart n ℓ + yzDualBits n
  · rw [dite_eq_left hqu]
    have hqW : q < W := by omega
    have hqu' : yzSampUStart n ℓ ≤ q ∧ q < yzSampAncStart n ℓ := by omega
    rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
      yzSampPack_u _ _ _ _ _ _ hqu', yzSampPack_u _ _ _ _ _ _ hqu']
    exact Bool.xor_self _
  · rw [dite_eq_right hqu]
    by_cases hqW : q < W
    · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW]
      by_cases hx : yzSampXStart n ℓ ≤ q ∧ q < yzSampAStart n ℓ
      · rw [yzSampPack_x _ _ _ _ _ _ hx, yzSampPack_x _ _ _ _ _ _ hx]
      · by_cases ha : yzSampAStart n ℓ ≤ q ∧ q < yzSampUStart n ℓ
        · rw [yzSampPack_a _ _ _ _ _ _ ha, yzSampPack_a _ _ _ _ _ _ ha]
        · have ho : q < yzSampXStart n ℓ ∨ yzSampAncStart n ℓ ≤ q := by omega
          rw [yzSampPack_outside _ _ _ _ _ _ ho, yzSampPack_outside _ _ _ _ _ _ ho]
    · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]

/-- Stage 5 (`H_x` followed by swapping `R_x` to `[0, yzOutBits n)`): maps `|pack y 0 0⟩` to
`2^{-N/2} ∑_z (-1)^{⟨y, z⟩} |yzSampOutPack n ℓ z⟩`. -/
theorem eval_yzStage5_ket (n ℓ : ℕ) (y : BitString (yzOutBits n)) :
    Circuit.eval
      (Circuit.ofCodes (yzSampWidth n ℓ)
        (hadamardCodes (yzSampXStart n ℓ) (yzOutBits n) ++
          swapBlockCodes 0 (yzSampXStart n ℓ) (yzOutBits n)))
      (ket (yzSampPack n ℓ y (fun _ => false) 0)) =
    ∑ z : BitString (yzOutBits n),
      ((if y ⬝ᵥ z then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (yzOutBits n)) •
        ket (yzSampOutPack n ℓ z) := by
  let W := yzSampWidth n ℓ
  have hX := yzSampXStart_eq n ℓ
  have hA := yzSampAStart_eq n ℓ
  have hU := yzSampUStart_eq n ℓ
  have hAnc := yzSampAncStart_eq n ℓ
  have hW := yzSampWidth_eq n ℓ
  have hx2 : yzOutBits n ≤ yzSampXStart n ℓ := by rw [hX]; exact le_max_right _ _
  have hxW : yzSampXStart n ℓ + yzOutBits n ≤ W := by omega
  have hcl : IsClassical W (swapBlockCodes 0 (yzSampXStart n ℓ) (yzOutBits n)) :=
    isClassical_swapBlockCodes (by omega) hxW
  rw [Circuit.ofCodes_append, Cslib.Quantum.Circuit.eval_append, eval_yzStage2_ket, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, Circuit.eval_ofCodes_ket hcl]
  congr 1; congr 1
  refine funext_readBit fun q => ?_
  rw [readBit_classicalRun_swapBlockCodes (by omega) hxW]
  by_cases hq0 : q < yzOutBits n
  · rw [ite_eq_left (by omega)]
    have hqW : q < W := by omega
    have hqxW : yzSampXStart n ℓ + q < W := by omega
    rw [Nat.sub_zero, readBit_of_lt _ hqxW, readBit_of_lt _ hqW,
      yzSampPack_x _ _ _ _ _ _ (by dsimp only; omega), yzSampOutPack_lt _ _ _ _ hq0]
    congr 1; apply Fin.ext; simp
  · rw [ite_eq_right (by omega)]
    by_cases hqx : yzSampXStart n ℓ ≤ q ∧ q < yzSampXStart n ℓ + yzOutBits n
    · rw [ite_eq_left hqx]
      have hqW : q < W := by omega
      have hsubW : 0 + (q - yzSampXStart n ℓ) < W := by omega
      rw [readBit_of_lt _ hsubW, readBit_of_lt _ hqW,
        yzSampPack_outside _ _ _ _ _ _ (Or.inl (by dsimp only; omega)),
        yzSampOutPack_ge _ _ _ _ (by dsimp only; omega)]
    · rw [ite_eq_right hqx]
      by_cases hqW : q < W
      · rw [readBit_of_lt _ hqW, readBit_of_lt _ hqW,
          yzSampOutPack_ge _ _ _ _ (by dsimp only; omega)]
        by_cases ha : yzSampAStart n ℓ ≤ q ∧ q < yzSampUStart n ℓ
        · rw [yzSampPack_a _ _ _ _ _ _ ha]
        · by_cases hu : yzSampUStart n ℓ ≤ q ∧ q < yzSampAncStart n ℓ
          · rw [yzSampPack_u _ _ _ _ _ _ hu]; rfl
          · rw [yzSampPack_outside _ _ _ _ _ _ (by dsimp only; omega)]
      · rw [readBit_of_le _ (not_lt.mp hqW), readBit_of_le _ (not_lt.mp hqW)]

end Papers.arxiv_2510_03645
