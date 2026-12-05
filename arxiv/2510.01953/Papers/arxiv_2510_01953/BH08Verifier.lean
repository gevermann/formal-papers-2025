module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, Niklas Galke, Konstantinos
   Meichanetzidis, "Formal Framework for Quantum Advantage", arXiv:2510.01953,
   https://arxiv.org/abs/2510.01953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01953.BH08
public import Papers.arxiv_2510_01953.ConstGapBQP
public import Papers.arxiv_2510_01953.UniversalQSim

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Output
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BH08 `QCMA/poly` Verifier Construction

Constructs the polynomial-time uniform quantum circuit family and `QCMA/poly` verifier
deciding `UNSAT` from a greedy cover of hard `OR`-disjunctions (`bh08_greedy_cover`), used in the
proof of **Theorem 5** (`Theorem5.lean`).
-/

public section

namespace Papers.arxiv_2510_01953

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.Quantum Cslib.Complexity
open Cslib.Logic.PL Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM GateCode Finset

/-! ### Section 2: `BH08` `QCMA/poly` Verifier and Soundness/Completeness -/

private lemma one_sub_pow_le_inv_eight {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2) :
    (1 - 2 * δ₀ ^ 2) ^ Nat.ceil (7 / (2 * δ₀ ^ 2)) ≤ 1 / 8 := by
  have hx0 : 0 < 2 * δ₀ ^ 2 := by positivity
  have hx1 : 2 * δ₀ ^ 2 ≤ 1 / 2 := by nlinarith
  set x := 2 * δ₀ ^ 2
  set r := Nat.ceil (7 / x)
  have hprod : (1 - x) * (1 + x) ≤ 1 := by nlinarith [sq_nonneg x]
  have hp : (1 - x) ^ r * (1 + x) ^ r ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) hprod
  have hbern : 1 + (r : ℝ) * x ≤ (1 + x) ^ r := one_add_mul_le_pow (by linarith) r
  have hr : 7 ≤ (r : ℝ) * x := (div_le_iff₀ hx0).mp (Nat.le_ceil _)
  have h8 : (8 : ℝ) ≤ (1 + x) ^ r := by linarith
  calc (1 - x) ^ r ≤ ((1 + x) ^ r)⁻¹ := by
        have h1 : (1 - x) ^ r ≤ 1 / (1 + x) ^ r := (le_div_iff₀ (by positivity)).mpr hp
        simpa [one_div] using h1
    _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h8

private theorem computableInPolyTime_evalListMem_bh08 {α : Type} {enc : α ↪ List Bool}
    (table : List (List Bool)) {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => decide (f a ∈ table)) enc encBool := by
  have hany : ComputableInPolyTime (fun a => table.any fun y => decide (f a = y)) enc encBool :=
    ComputableInPolyTime.anyWithInput (.const table) ((hf.comp (.fst _ _)).decide_eq' (.snd _ _))
  exact hany.of_enc_eq fun a =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by simp [List.any_eq_true]))

private noncomputable def bh08Table (m₀ : ℕ) : List (List Bool) := by
  classical
  exact (allBitsLe m₀).filter fun x => decide (x.length < m₀ ∧ x ∈ encCNF '' UNSAT)

private noncomputable def bh08CircuitFn (m₀ : ℕ) (t : ℕ → ℕ) (N : ℕ) (z : List Bool) :
    List Bool :=
  let m := bh08MOfTotal N
  let padM := bh08PadLen m
  let K := t padM
  let W := max 2 (padM + K)
  let table := bh08Table m₀
  let leftMatch :=
    if decide (m < m₀) then decide (z.take m ∈ table)
    else bh08LeftFlag z m && decide (bh08LeftWord z m = z.take m)
  let active :=
    if decide (m < m₀) then false
    else bh08BranchActive z m
  let P := bh08SlotProg z m (bh08WitI z m) (bh08SlotLen z m (bh08WitI z m))
  let y := encCNF (bh08BranchOrCNF z m)
  let U := parseSimCircuit P y K (max 2 padM) W K
  [leftMatch, active] ++ simQueryInp W K U.2 y

private theorem computableInPolyTime_bh08CircuitFn (m₀ : ℕ) {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => bh08CircuitFn m₀ t p.1 p.2)
      (encPair encUnary encBits) encBits := by
  let encP := encPair encUnary encBits
  have hN : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encP encUnary := .fst _ _
  have hz : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encP encBits := .snd _ _
  have hm : ComputableInPolyTime (fun p : ℕ × List Bool => bh08MOfTotal p.1) encP encUnary :=
    computableInPolyTime_bh08MOfTotal.comp hN
  have hpadM : ComputableInPolyTime (fun p : ℕ × List Bool => bh08PadLen (bh08MOfTotal p.1))
      encP encUnary :=
    (((ComputableInPolyTime.const 128).unary_mul'
      ((ComputableInPolyTime.unary_pow 4).comp (hm.unary_add' (.const 1)))).unary_add'
      (.const 512)).of_enc_eq fun _ => rfl
  have hK : ComputableInPolyTime (fun p : ℕ × List Bool => t (bh08PadLen (bh08MOfTotal p.1)))
      encP encUnary := ht_comp.comp hpadM
  have hW : ComputableInPolyTime (fun p : ℕ × List Bool =>
      max 2 (bh08PadLen (bh08MOfTotal p.1) + t (bh08PadLen (bh08MOfTotal p.1)))) encP encUnary := by
    have hsum := hpadM.unary_add' hK
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
    exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < bh08PadLen (bh08MOfTotal p.1) + t (bh08PadLen (bh08MOfTotal p.1))
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  have hM2 : ComputableInPolyTime (fun p : ℕ × List Bool =>
      max 2 (bh08PadLen (bh08MOfTotal p.1))) encP encUnary := by
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hpadM)
    exact (ComputableInPolyTime.ite' hlt hpadM (.const 2)).of_enc_eq fun p => by
      by_cases h : 2 < bh08PadLen (bh08MOfTotal p.1)
      · simp [h, max_eq_right h.le]
      · simp [h, max_eq_left (Nat.le_of_not_lt h)]
  let table := bh08Table m₀
  have hltm0 : ComputableInPolyTime (fun p : ℕ × List Bool => decide (bh08MOfTotal p.1 < m₀))
      encP encBool := ComputableInPolyTime.unary_lt.comp (hm.prod (.const m₀))
  have hmem_t : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (p.2.take (bh08MOfTotal p.1) ∈ table)) encP encBool :=
    computableInPolyTime_evalListMem_bh08 table (hz.bitsTakeWithInput hm)
  have hlf := computableInPolyTime_bh08LeftFlag.comp (hz.prod hm)
  have hlw := computableInPolyTime_bh08LeftWord.comp (hz.prod hm)
  have hlm_else : ComputableInPolyTime (fun p : ℕ × List Bool =>
      bh08LeftFlag p.2 (bh08MOfTotal p.1) &&
        decide (bh08LeftWord p.2 (bh08MOfTotal p.1) = p.2.take (bh08MOfTotal p.1)))
      encP encBool :=
    ComputableInPolyTime.bool_and.comp (hlf.prod (hlw.decide_eq' (hz.bitsTakeWithInput hm)))
  have hleftMatch := ComputableInPolyTime.ite' hltm0 hmem_t hlm_else
  have hba := computableInPolyTime_bh08BranchActive.comp (hz.prod hm)
  have hactive := ComputableInPolyTime.ite' hltm0 (.const false) hba
  have hpy := computableInPolyTime_bh08BranchProgAndOrCNF.comp (hz.prod hm)
  have hparse := computableInPolyTime_parseSimCircuit hpy.fst' hpy.snd' hK hM2 hW hK
  have hsim := computableInPolyTime_simQueryInp hW hK hparse.snd' hpy.snd'
  have hhead : ComputableInPolyTime (fun p : ℕ × List Bool =>
      [if decide (bh08MOfTotal p.1 < m₀) then decide (p.2.take (bh08MOfTotal p.1) ∈ table)
       else bh08LeftFlag p.2 (bh08MOfTotal p.1) &&
         decide (bh08LeftWord p.2 (bh08MOfTotal p.1) = p.2.take (bh08MOfTotal p.1)),
       if decide (bh08MOfTotal p.1 < m₀) then false
       else bh08BranchActive p.2 (bh08MOfTotal p.1)])
      encP encBits := by
    have hb := (hleftMatch.cons' (hactive.cons' (.const []))).of_enc_eq fun p => rfl
    exact (bits_encList_polyTime encBool).2.comp hb
  exact (ComputableInPolyTime.bitsAppend hhead hsim).of_enc_eq fun _ => rfl

private lemma bh08_adv_drop_slot {m i : ℕ} (hi_le : i ≤ m)
    {progs : List (List Bool)} {leftover : Option (CNF ℕ)}
    (hprogs_len : ∀ P ∈ progs, P.length ≤ m)
    (hleft_len : ∀ ψ, leftover = some ψ → (encCNF ψ).length ≤ m) :
    (bh08EncodeAdv m progs leftover).drop ((1 + m) + i * (2 * m + 1)) =
      bh08SlotBits m (progs[i]?) ++
        ((List.range (m + 1)).drop (i + 1)).flatMap fun r =>
          bh08SlotBits m (progs[r]?) := by
  rw [bh08EncodeAdv_eq]
  have hdrop_lb : ∀ (lb : List Bool), lb.length = 1 + m →
      (lb ++ (List.range (m + 1)).flatMap fun r => bh08SlotBits m (progs[r]?)).drop
        (1 + m + i * (2 * m + 1)) =
      ((List.range (m + 1)).flatMap fun r => bh08SlotBits m (progs[r]?)).drop
        (i * (2 * m + 1)) := fun lb hlb => by
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hlb]; omega), List.nil_append, hlb,
      show 1 + m + i * (2 * m + 1) - (1 + m) = i * (2 * m + 1) by omega]
  rw [hdrop_lb _ (by
    cases hL : leftover with
    | none => simp; omega
    | some ψ => have := hleft_len ψ hL; simp; omega)]
  have htake_eq : List.range (m + 1) =
      List.range i ++ i :: (List.range (m + 1)).drop (i + 1) := by
    have h1 : (List.range (m + 1)).take i = List.range i := by
      rw [List.take_range]
      exact congrArg List.range (Nat.min_eq_left (Nat.le_trans hi_le (Nat.le_succ m)))
    have h2 : (List.range (m + 1)).drop i = i :: (List.range (m + 1)).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [← h1, ← h2, List.take_append_drop]
  conv_lhs => rw [htake_eq, List.flatMap_append, List.flatMap_cons]
  have hpref_len : ((List.range i).flatMap fun r =>
      bh08SlotBits m (progs[r]?)).length = i * (2 * m + 1) := by
    rw [List.length_flatMap]
    have hmap : ((List.range i).map fun r =>
        (bh08SlotBits m (progs[r]?)).length) = List.replicate i (2 * m + 1) := by
      refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_replicate]
      exact length_bh08SlotBits _ fun Q hQ => hprogs_len Q (List.mem_of_getElem? hQ)
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [List.drop_append, List.drop_eq_nil_of_le hpref_len.le, List.nil_append, hpref_len,
    Nat.sub_self, List.drop_zero]

private lemma bh08_slot_read {m i : ℕ} {φ : CNF ℕ} {progs : List (List Bool)}
    {leftover : Option (CNF ℕ)} {w z : List Bool}
    (hz : z = encCNF φ ++ bh08EncodeAdv m progs leftover ++ w)
    (hm : (encCNF φ).length = m) (hi_lt : i < progs.length) (hi_le : i ≤ m)
    (hprogs_len : ∀ Q ∈ progs, Q.length ≤ m)
    (hleft_len : ∀ ψ, leftover = some ψ → (encCNF ψ).length ≤ m) :
    bh08SlotLen z m i = progs[i].length ∧
      bh08SlotProg z m i (bh08SlotLen z m i) = progs[i] := by
  have hadv_len : (bh08EncodeAdv m progs leftover).length = bh08QVal m :=
    length_bh08EncodeAdv hprogs_len hleft_len
  have hi_slot2_le : (1 + m) + i * (2 * m + 1) + (m + 1) ≤
      (bh08EncodeAdv m progs leftover).length := by
    rw [hadv_len, bh08QVal_eq]
    have hm2 : (1 + m) + m * (2 * m + 1) + (m + 1) ≤ 2 * m ^ 2 + 4 * m + 2 := by
      have : m * (2 * m + 1) = 2 * m ^ 2 + m := by ring
      omega
    exact (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le) _) _).trans hm2
  have hi_slot_le : (1 + m) + i * (2 * m + 1) ≤ (bh08EncodeAdv m progs leftover).length :=
    (Nat.le_add_right _ _).trans hi_slot2_le
  have hadv_drop : ∀ k, (encCNF φ ++ bh08EncodeAdv m progs leftover ++ w).drop (m + k) =
      (bh08EncodeAdv m progs leftover ++ w).drop k := fun k => by
    rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by rw [hm]; omega),
      List.nil_append, hm, Nat.add_sub_cancel_left]
  have hslot_off : (bh08EncodeAdv m progs leftover).drop ((1 + m) + i * (2 * m + 1)) =
      bh08SlotBits m (some (progs[i])) ++
        ((List.range (m + 1)).drop (i + 1)).flatMap fun r =>
          bh08SlotBits m (progs[r]?) := by
    rw [bh08_adv_drop_slot hi_le hprogs_len hleft_len, List.getElem?_eq_getElem hi_lt]
  have hlen_pi : progs[i].length ≤ m := hprogs_len _ (List.getElem_mem _)
  have hlen_p : (bitSelector (m + 1) progs[i].length).length = m + 1 :=
    length_bitSelector (Nat.le_trans hlen_pi (Nat.le_add_right m 1))
  have hlen_eq : bh08SlotLen z m i = progs[i].length := by
    rw [bh08SlotLen_eq]
    rw [hz, show m + (1 + m) + i * (2 * m + 1) = m + ((1 + m) + i * (2 * m + 1)) by ring,
      hadv_drop, List.drop_append_of_le_length hi_slot_le, hslot_off, List.append_assoc]
    rw [bh08SlotBits_some]
    rw [List.append_assoc, List.take_append_of_le_length hlen_p.ge,
      List.take_of_length_le hlen_p.le]
    exact count_true_bitSelector (m + 1) _
  refine ⟨hlen_eq, ?_⟩
  rw [hlen_eq]
  rw [bh08SlotProg_eq]
  rw [hz, show m + (1 + m) + i * (2 * m + 1) + (m + 1) =
      m + (((1 + m) + i * (2 * m + 1)) + (m + 1)) by ring,
    hadv_drop, List.drop_append_of_le_length hi_slot2_le, ← List.drop_drop, hslot_off]
  rw [bh08SlotBits_some]
  rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hlen_p.le,
    List.nil_append, hlen_p, Nat.sub_self, List.drop_zero]
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length le_rfl]
  exact List.take_length

theorem bh08_greedy_cover_verifier {m₀ : ℕ} {t : ℕ → ℕ}
    (ht_comp : ComputableInPolyTime t encUnary encUnary)
    {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1 / 2)
    (advSpec : ∀ m : ℕ, m₀ ≤ m →
      ∃ (progs : List (List Bool)) (leftover : Option (CNF ℕ)),
        progs.length ≤ m + 1 ∧
        (∀ P ∈ progs, P.length ≤ m ∧ QuantumLConsistent (encCNF '' SAT) t δ₀ P) ∧
        (∀ φ, leftover = some φ → φ ∈ UNSAT ∧ (encCNF φ).length = m) ∧
        ∀ φ : CNF ℕ, φ ∈ UNSAT → (encCNF φ).length = m →
          leftover = some φ ∨
            ∃ P ∈ progs, ∃ vec : Fin m → CNF ℕ,
              (∀ i, vec i ∈ UNSAT ∧ (encCNF (vec i)).length = m) ∧
              (∃ i, vec i = φ) ∧
              QuantumDecides t δ₀ P (encCNF (orCNF_padded m (List.ofFn vec)))) :
    UNSAT ∈ QCMAPoly encCNF := by
  classical
  let bhM : ℕ → ℕ := bh08MOfTotal
  let padM : ℕ → ℕ := fun N => bh08PadLen (bhM N)
  let bhK : ℕ → ℕ := fun N => t (padM N)
  let bhW : ℕ → ℕ := fun N => max 2 (padM N + bhK N)
  let bhBase : ℕ → ℕ := fun N => scBase (bhW N) (bhK N)
  let r₀ : ℕ := Nat.ceil (7 / (2 * δ₀ ^ 2))
  let bhW0 : ℕ → ℕ := fun N => simQueryWidth (bhW N) (bhK N) r₀
  have hm_poly : ComputableInPolyTime bhM encUnary encUnary := computableInPolyTime_bh08MOfTotal
  have hpadM_poly : ComputableInPolyTime padM encUnary encUnary :=
    (((ComputableInPolyTime.const 128).unary_mul'
      ((ComputableInPolyTime.unary_pow 4).comp (hm_poly.unary_add' (.const 1)))).unary_add'
      (.const 512)).of_enc_eq fun _ => rfl
  have hK_poly : ComputableInPolyTime bhK encUnary encUnary := ht_comp.comp hpadM_poly
  have hW_poly : ComputableInPolyTime bhW encUnary encUnary := by
    have hsum := hpadM_poly.unary_add' hK_poly
    have hlt := ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 2).prod hsum)
    exact (ComputableInPolyTime.ite' hlt hsum (.const 2)).of_enc_eq fun N => by
      by_cases h : 2 < padM N + bhK N
      · simp [bhW, h, max_eq_right h.le]
      · simp [bhW, h, max_eq_left (Nat.le_of_not_lt h)]
  have hBase_poly : ComputableInPolyTime bhBase encUnary encUnary := by
    change ComputableInPolyTime (fun N => bhW N + bhK N * (3 * bhW N + 4)) encUnary encUnary
    exact hW_poly.unary_add' (hK_poly.unary_mul'
      (((ComputableInPolyTime.const 3).unary_mul' hW_poly).unary_add' (.const 4)))
  have hw0_poly : ComputableInPolyTime bhW0 encUnary encUnary :=
    computableInPolyTime_simQueryWidth hW_poly hK_poly (.const r₀)
  let outLen : ℕ → ℕ := fun N => 2 + bhBase N
  have houtLen_poly : ComputableInPolyTime outLen encUnary encUnary :=
    (ComputableInPolyTime.const 2).unary_add' hBase_poly
  obtain ⟨prepCirc, hprepCode, hprepEval⟩ :=
    CircuitValue.exists_uniformCircuitFamily ComputableInPolyTime.id' houtLen_poly
      (computableInPolyTime_bh08CircuitFn m₀ ht_comp)
  let Z : ℕ → ℕ := fun N => N + (prepCirc N).code.1.length
  let revOff : ℕ → ℕ := fun N => N
  let outBuf : ℕ → ℕ := fun N => revOff N + Z N + 1
  let leftBit : ℕ → ℕ := fun N => outBuf N
  let activeBit : ℕ → ℕ := fun N => outBuf N + 1
  let inBuf : ℕ → ℕ := fun N => outBuf N + 2
  let confOff : ℕ → ℕ := fun N => inBuf N + bhBase N
  let ansOff : ℕ → ℕ := fun N => confOff N + bhW0 N
  let tmp1 : ℕ → ℕ := fun N => ansOff N + bhW0 N
  let branchRes : ℕ → ℕ := fun N => tmp1 N + 1
  let resBit : ℕ → ℕ := fun N => branchRes N + 1
  let totalW : ℕ → ℕ := fun N => resBit N + 1
  have hbase_le_w0 : ∀ N, bhBase N ≤ bhW0 N := fun N => by
    have h1 := Nat.le_mul_of_pos_left (simWidth (bhW N) (bhK N)) (show 0 < 2 * r₀ + 1 by omega)
    simp only [bhW0, simQueryWidth_eq, Amplify.width, Amplify.base, bhBase] at *
    exact (scBase_le_simWidth _ _).trans (by omega)
  have hbase_pos : ∀ N, 0 < bhBase N := fun N => by
    dsimp [bhBase, bhW]; rw [scBase_eq]; omega
  have hw0_pos : ∀ N, 0 < bhW0 N := fun N => lt_of_lt_of_le (hbase_pos N) (hbase_le_w0 N)
  let preCodes (N : ℕ) : List GateCode :=
    copyRangeCodes 0 (revOff N) N ++
      (Reversible.codes N (Z N) (prepCirc N).code.1).map (shift (revOff N)) ++
      revBufOutCodes (revOff N) (Z N) (outBuf N) (outLen N) (prepCirc N).code.2
  let confCodes (N : ℕ) : List GateCode :=
    copyRangeCodes (inBuf N) (confOff N) (bhBase N) ++
      parCopiesCodes (confOff N) (bhW0 N) 1 (simConfCodes (bhW N) (bhK N) r₀)
  let ansCodes (N : ℕ) : List GateCode :=
    copyRangeCodes (inBuf N) (ansOff N) (bhBase N) ++
      parCopiesCodes (ansOff N) (bhW0 N) 1 (simAnsCodes (bhW N) (bhK N) r₀)
  let finCodes (N : ℕ) : List GateCode :=
    [(false, tmp1 N, [activeBit N, confOff N]),
     (false, ansOff N, []),
     (false, branchRes N, [tmp1 N, ansOff N]),
     (false, resBit N, [leftBit N]),
     (false, resBit N, [branchRes N]),
     (false, resBit N, [leftBit N, branchRes N])] ++
    swapCodes (resBit N)
  have hZ_poly : ComputableInPolyTime Z encUnary encUnary :=
    ComputableInPolyTime.id'.unary_add'
      ((ComputableInPolyTime.length_list encGate).comp hprepCode.fst')
  have houtBuf_poly : ComputableInPolyTime outBuf encUnary encUnary :=
    (ComputableInPolyTime.id'.unary_add' hZ_poly).unary_add' (.const 1)
  have hconfOff_poly : ComputableInPolyTime confOff encUnary encUnary :=
    (houtBuf_poly.unary_add' (.const 2)).unary_add' hBase_poly
  have hansOff_poly : ComputableInPolyTime ansOff encUnary encUnary :=
    hconfOff_poly.unary_add' hw0_poly
  have htmp1_poly : ComputableInPolyTime tmp1 encUnary encUnary :=
    hansOff_poly.unary_add' hw0_poly
  have hbranchRes_poly : ComputableInPolyTime branchRes encUnary encUnary :=
    htmp1_poly.unary_add' (.const 1)
  have hresBit_poly : ComputableInPolyTime resBit encUnary encUnary :=
    hbranchRes_poly.unary_add' (.const 1)
  let V : UniformCircuitFamily := {
    width := totalW
    gates N := preCodes N ++ confCodes N ++ ansCodes N ++ finCodes N
    computableInPolyTime_width := hresBit_poly.unary_add' (.const 1)
    computableInPolyTime_gates := by
      have hshift : ComputableInPolyTime (fun pr : ℕ × GateCode => shift pr.1 pr.2)
          (encPair encUnary encGateCode) encGateCode := by
        unfold shift; fun_prop
      have hpre1 := computableInPolyTime_copyRangeCodes (.const 0) (.id') (.id')
      have hrev := Reversible.computableInPolyTime_codes (.id') hZ_poly hprepCode.fst'
      have hpre2 := ComputableInPolyTime.mapWithInput hrev
        (hshift.comp ((ComputableInPolyTime.id'.comp (.fst _ _)).prod (.snd _ _)))
      have hpre3 := computableInPolyTime_revBufOutCodes (.id') hZ_poly houtBuf_poly houtLen_poly
        hprepCode.snd'
      have hpre := (hpre1.listAppend' hpre2).listAppend' hpre3
      have hcpC := computableInPolyTime_copyRangeCodes (houtBuf_poly.unary_add' (.const 2))
        hconfOff_poly hBase_poly
      have hpC := computableInPolyTime_parCopiesCodes hconfOff_poly hw0_poly (.const 1)
        (computableInPolyTime_simConfCodes hW_poly hK_poly (.const r₀))
      have hconf := hcpC.listAppend' hpC
      have hcpA := computableInPolyTime_copyRangeCodes (houtBuf_poly.unary_add' (.const 2))
        hansOff_poly hBase_poly
      have hpA := computableInPolyTime_parCopiesCodes hansOff_poly hw0_poly (.const 1)
        (computableInPolyTime_simAnsCodes hW_poly hK_poly (.const r₀))
      have hans := hcpA.listAppend' hpA
      have hfin : ComputableInPolyTime finCodes encUnary (encList encGateCode) := by
        have hf : ComputableInPolyTime (fun _ : ℕ => false) encUnary encBool :=
          ComputableInPolyTime.const false
        have hnilU : ComputableInPolyTime (fun _ : ℕ => ([] : List ℕ))
            encUnary (encList encUnary) := ComputableInPolyTime.const []
        have hnilG : ComputableInPolyTime (fun _ : ℕ => ([] : List GateCode))
            encUnary (encList encGateCode) := ComputableInPolyTime.const []
        have hactB := houtBuf_poly.unary_add' (.const 1)
        have hg1 := hf.prod (htmp1_poly.prod (hactB.cons' (hconfOff_poly.cons' hnilU)))
        have hg2 := hf.prod (hansOff_poly.prod hnilU)
        have hg3 := hf.prod (hbranchRes_poly.prod (htmp1_poly.cons' (hansOff_poly.cons' hnilU)))
        have hg4 := hf.prod (hresBit_poly.prod (houtBuf_poly.cons' hnilU))
        have hg5 := hf.prod (hresBit_poly.prod (hbranchRes_poly.cons' hnilU))
        have hg6 := hf.prod (hresBit_poly.prod (houtBuf_poly.cons' (hbranchRes_poly.cons' hnilU)))
        have h6 := hg1.cons' (hg2.cons' (hg3.cons' (hg4.cons' (hg5.cons' (hg6.cons' hnilG)))))
        have hsw := computableInPolyTime_swapCodes hresBit_poly
        exact (h6.listAppend' hsw).of_enc_eq fun _ => rfl
      exact (((hpre.listAppend' hconf).listAppend' hans).listAppend' hfin).of_enc_eq fun _ =>
        congrArg (encList encGateCode)
          (by simp only [preCodes, confCodes, ansCodes, revOff, inBuf, List.append_assoc])
    le_width N := by
      dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega
    width_pos N := by dsimp [totalW]; omega
    wellFormed N g hg := by
      have hbw := hbase_le_w0 N
      have hwfC : ∀ g' ∈ parCopiesCodes (confOff N) (bhW0 N) 1 (simConfCodes (bhW N) (bhK N) r₀),
          g'.WellFormed (totalW N) :=
        wellFormed_parCopiesCodes (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)
          (wellFormed_simConfCodes (bhW N) (bhK N) r₀)
      have hwfA : ∀ g' ∈ parCopiesCodes (ansOff N) (bhW0 N) 1 (simAnsCodes (bhW N) (bhK N) r₀),
          g'.WellFormed (totalW N) :=
        wellFormed_parCopiesCodes (by dsimp [totalW, resBit, branchRes, tmp1]; omega)
          (wellFormed_simAnsCodes (bhW N) (bhK N) r₀)
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · rcases List.mem_append.mp hg with hg | hg
            · rcases List.mem_append.mp hg with hg | hg
              · exact (isClassical_copyRangeCodes (N := totalW N) (src := 0) (dst := revOff N)
                  (len := N) (Or.inl (by dsimp [revOff]; omega))
                  (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
                        outBuf, revOff, Z]; omega)
                  (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
                        outBuf, revOff, Z]; omega) g hg).2
              · exact (isClassical_revShiftCodes (o := revOff N) (inW := N) (z := Z N)
                  (N := totalW N) le_rfl (by
                    dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf]; omega)
                  g hg).2
            · exact (isClassical_revBufOutCodes (N := totalW N) (rBase := revOff N) (Z := Z N)
                (outBuf := outBuf N) (outLen := outLen N) le_rfl
                (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outLen]; omega)
                g hg).2
          · rcases List.mem_append.mp hg with hg | hg
            · exact (isClassical_copyRangeCodes (N := totalW N) (src := inBuf N) (dst := confOff N)
                (len := bhBase N) (Or.inl le_rfl)
                (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
                (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega) g hg).2
            · exact hwfC g hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (isClassical_copyRangeCodes (N := totalW N) (src := inBuf N) (dst := ansOff N)
              (len := bhBase N) (Or.inl (by dsimp [ansOff, confOff]; omega))
              (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
              (by dsimp [totalW, resBit, branchRes, tmp1]; omega) g hg).2
          · exact hwfA g hg
      · rcases List.mem_append.mp hg with hg | hg
        · have hbp := hbase_pos N
          have hw0p := hw0_pos N
          by_cases h2 : g = (false, ansOff N, [])
          · subst h2; refine ⟨by dsimp [totalW, resBit, branchRes, tmp1]; omega, by simp,
              fun _ hq => by
                rw [List.mem_singleton.mp hq]; dsimp [totalW, resBit, branchRes, tmp1]; omega⟩
          · simp only [List.mem_cons, List.not_mem_nil, or_false, h2, false_or] at hg
            rcases hg with rfl | rfl | rfl | rfl | rfl <;>
              · refine ⟨by simp, ?_, ?_⟩
                · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                    not_false_eq_true, List.nodup_nil, and_self, and_true, not_or]
                  dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf,
                    activeBit, leftBit]; omega
                · intro q hq
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
                  dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf,
                    activeBit, leftBit] at *; omega
        · exact (isClassical_swapCodes (N := totalW N) (a := resBit N)
            (by dsimp [resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega)
            (by dsimp [totalW]; omega) g hg).2
  }
  choose progsFn leftoverFn hprogsFn_len hprogsFn_spec hleftFn_spec hcovFn using
    fun m (hm : m₀ ≤ m) => advSpec m hm
  let adv : ℕ → List Bool := fun m =>
    if hm : m₀ ≤ m then bh08EncodeAdv m (progsFn m hm) (leftoverFn m hm)
    else List.replicate (bh08QVal m) false
  have hAdvLen : ∀ m : ℕ, (adv m).length = bh08Q.eval m := fun m => by
    rw [bh08Q_eval]
    dsimp [adv]
    split_ifs with hm
    · exact length_bh08EncodeAdv (fun P hP => (hprogsFn_spec m hm P hP).1)
        (fun φ hφ => (hleftFn_spec m hm φ hφ).2.le)
    · simp
  refine ⟨bh08P, bh08Q, adv, V, hAdvLen, fun φ => ?_⟩
  set m := (encCNF φ).length
  have hm_total : ∀ w : List Bool, w.length = bh08P.eval m →
      (encCNF φ ++ adv m ++ w).length = bh08TotalLen m := fun w hw => by
    rw [List.length_append, List.length_append, hAdvLen m, hw, bh08Q_eval, bh08P_eval,
      ← bh08TotalLen_eq_sum]
  have hfin_cl : ∀ N, IsClassical (totalW N) (finCodes N) := fun N g hg => by
    rcases List.mem_append.mp hg with hg | hg
    · refine ⟨?_, V.wellFormed N g ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact List.mem_append_right _ (List.mem_append_left _ hg)
    · exact isClassical_swapCodes
        (by dsimp [resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega)
        (by dsimp [totalW]; omega) g hg
  have hfin_eval : ∀ (N : ℕ) (Y : Fin (totalW N) → Bool)
      (_hZero : Y (⟨tmp1 N, by dsimp [totalW, resBit, branchRes]; omega⟩) = false)
      (_hZero2 : Y (⟨branchRes N, by dsimp [totalW, resBit]; omega⟩) = false)
      (_hZero3 : Y (⟨resBit N, by dsimp [totalW]; omega⟩) = false),
      classicalRun (finCodes N) Y ∈ accepting (totalW N) ↔
        (Y (⟨leftBit N, by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
          outBuf, leftBit]; omega⟩) ||
          (Y (⟨activeBit N, by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
            outBuf, activeBit]; omega⟩) &&
           Y (⟨confOff N, by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega⟩) &&
           !Y (⟨ansOff N, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hw0_pos N))
             (by dsimp [totalW, resBit, branchRes, tmp1]; omega)⟩))) = true := by
    intro N Y ht1 hb1 hr1
    have hw0p := hw0_pos N
    set g1 : GateCode := (false, tmp1 N, [activeBit N, confOff N])
    set g2 : GateCode := (false, ansOff N, [])
    set g3 : GateCode := (false, branchRes N, [tmp1 N, ansOff N])
    set g4 : GateCode := (false, resBit N, [leftBit N])
    set g5 : GateCode := (false, resBit N, [branchRes N])
    set g6 : GateCode := (false, resBit N, [leftBit N, branchRes N])
    have hlt_res : resBit N < totalW N := by dsimp [totalW]; omega
    have h0_res : 0 < resBit N := by
      dsimp [resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega
    have hrun : classicalRun (finCodes N) Y =
        classicalRun (swapCodes (resBit N))
          (classicalStep g6 (classicalStep g5 (classicalStep g4
            (classicalStep g3 (classicalStep g2 (classicalStep g1 Y)))))) := by
      simp [finCodes, g1, g2, g3, g4, g5, g6]
    have hmem_acc : ∀ St : Fin (totalW N) → Bool,
        St ∈ accepting (totalW N) ↔ readBit St 0 = true := fun St => by
      rw [mem_accepting (by dsimp [totalW]; omega), readBit_of_lt St (by dsimp [totalW]; omega)]
    rw [hrun, hmem_acc, readBit_classicalRun_swapCodes h0_res hlt_res]
    have read_ne : ∀ (g : GateCode) (St : Fin (totalW N) → Bool) {q : ℕ},
        g.target ≠ q → readBit (classicalStep g St) q = readBit St q := fun g St {q} hne => by
      simp [readBit_classicalStep, Ne.symm hne]
    have hstep_cnot : ∀ (tg : ℕ) (htg : tg < totalW N) (cs : List ℕ) (St : Fin (totalW N) → Bool),
        readBit (classicalStep (false, tg, cs) St) tg =
          (readBit St tg ^^ cs.all fun c => readBit St c) := fun tg htg cs St => by
      simp [readBit_classicalStep, htg]
    have hstep_not : ∀ (tg : ℕ) (htg : tg < totalW N) (St : Fin (totalW N) → Bool),
        readBit (classicalStep (false, tg, []) St) tg = !readBit St tg := fun tg htg St => by
      simp [readBit_classicalStep, htg]
    change readBit (classicalStep g6 _) (resBit N) = true ↔ _
    have hlt_t1 : tmp1 N < totalW N := by dsimp [totalW, resBit, branchRes]; omega
    have hlt_br : branchRes N < totalW N := by dsimp [totalW, resBit]; omega
    have hlt_co : confOff N < totalW N :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw0p)
        (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)
    have hlt_ao : ansOff N < totalW N :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right hw0p)
        (by dsimp [totalW, resBit, branchRes, tmp1]; omega)
    have hlt_lb : leftBit N < totalW N := by
      dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, leftBit]; omega
    have hlt_ac : activeBit N < totalW N := by
      dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, activeBit]; omega
    have hY_t1 : readBit Y (tmp1 N) = false := (readBit_of_lt Y hlt_t1).trans ht1
    have hY_br : readBit Y (branchRes N) = false := (readBit_of_lt Y hlt_br).trans hb1
    have hY_rs : readBit Y (resBit N) = false := (readBit_of_lt Y hlt_res).trans hr1
    set Y1 := classicalStep g1 Y
    have h1_t1 : readBit Y1 (tmp1 N) =
        (readBit Y (activeBit N) && readBit Y (confOff N)) := by
      rw [hstep_cnot (tmp1 N) hlt_t1 _ Y, hY_t1, Bool.false_xor]
      simp [Bool.and_true]
    have h1_ao : readBit Y1 (ansOff N) = readBit Y (ansOff N) :=
      read_ne g1 Y (by dsimp [g1, GateCode.target, tmp1, ansOff]; omega)
    have h1_lb : readBit Y1 (leftBit N) = readBit Y (leftBit N) :=
      read_ne g1 Y (by
        dsimp [g1, GateCode.target, tmp1, ansOff, confOff, inBuf, outBuf, leftBit]; omega)
    have h1_br : readBit Y1 (branchRes N) = false :=
      (read_ne g1 Y (by dsimp [g1, GateCode.target, tmp1, branchRes]; omega)).trans hY_br
    have h1_rs : readBit Y1 (resBit N) = false :=
      (read_ne g1 Y (by dsimp [g1, GateCode.target, tmp1, branchRes, resBit]; omega)).trans hY_rs
    set Y2 := classicalStep g2 Y1
    have h2_ao : readBit Y2 (ansOff N) = !readBit Y (ansOff N) := by
      rw [hstep_not (ansOff N) hlt_ao Y1, h1_ao]
    have h2_t1 : readBit Y2 (tmp1 N) = (readBit Y (activeBit N) && readBit Y (confOff N)) :=
      (read_ne g2 Y1 (by dsimp [g2, GateCode.target, tmp1, ansOff]; omega)).trans h1_t1
    have h2_lb : readBit Y2 (leftBit N) = readBit Y (leftBit N) :=
      (read_ne g2 Y1 (by
        dsimp [g2, GateCode.target, ansOff, confOff, inBuf, outBuf, leftBit]; omega)).trans h1_lb
    have h2_br : readBit Y2 (branchRes N) = false :=
      (read_ne g2 Y1 (by dsimp [g2, GateCode.target, ansOff, tmp1, branchRes]; omega)).trans h1_br
    have h2_rs : readBit Y2 (resBit N) = false :=
      (read_ne g2 Y1
        (by dsimp [g2, GateCode.target, ansOff, tmp1, branchRes, resBit]; omega)).trans h1_rs
    set Y3 := classicalStep g3 Y2
    have h3_br : readBit Y3 (branchRes N) =
        (readBit Y (activeBit N) && readBit Y (confOff N) && !readBit Y (ansOff N)) := by
      rw [hstep_cnot (branchRes N) hlt_br _ Y2, h2_br, Bool.false_xor,
        List.all_cons, List.all_cons, List.all_nil, Bool.and_true, h2_t1, h2_ao]
    have h3_lb : readBit Y3 (leftBit N) = readBit Y (leftBit N) :=
      (read_ne g3 Y2 (by
        dsimp [g3, GateCode.target, branchRes, tmp1, ansOff, confOff, inBuf,
          outBuf, leftBit]; omega)).trans h2_lb
    have h3_rs : readBit Y3 (resBit N) = false :=
      (read_ne g3 Y2 (by dsimp [g3, GateCode.target, branchRes, resBit]; omega)).trans h2_rs
    set Y4 := classicalStep g4 Y3
    have h4_rs : readBit Y4 (resBit N) = readBit Y (leftBit N) := by
      rw [hstep_cnot (resBit N) hlt_res _ Y3, h3_rs, Bool.false_xor, List.all_cons, List.all_nil,
        Bool.and_true, h3_lb]
    have h4_lb : readBit Y4 (leftBit N) = readBit Y (leftBit N) :=
      (read_ne g4 Y3 (by
        dsimp [g4, GateCode.target, resBit, branchRes, tmp1, ansOff, confOff,
          inBuf, outBuf, leftBit]; omega)).trans h3_lb
    have h4_br : readBit Y4 (branchRes N) =
        (readBit Y (activeBit N) && readBit Y (confOff N) && !readBit Y (ansOff N)) :=
      (read_ne g4 Y3 (by dsimp [g4, GateCode.target, resBit, branchRes]; omega)).trans h3_br
    set Y5 := classicalStep g5 Y4
    have h5_rs : readBit Y5 (resBit N) = (readBit Y (leftBit N) ^^ readBit Y4 (branchRes N)) := by
      rw [hstep_cnot (resBit N) hlt_res _ Y4, h4_rs, List.all_cons, List.all_nil, Bool.and_true]
    have h5_lb : readBit Y5 (leftBit N) = readBit Y (leftBit N) :=
      (read_ne g5 Y4 (by
        dsimp [g5, GateCode.target, resBit, branchRes, tmp1, ansOff, confOff,
          inBuf, outBuf, leftBit]; omega)).trans h4_lb
    have h5_br : readBit Y5 (branchRes N) = readBit Y4 (branchRes N) :=
      read_ne g5 Y4 (by dsimp [g5, GateCode.target, resBit, branchRes]; omega)
    rw [hstep_cnot (resBit N) hlt_res _ Y5, h5_rs, List.all_cons, List.all_cons, List.all_nil,
      Bool.and_true, h5_lb, h5_br, h4_br,
      readBit_of_lt Y hlt_lb, readBit_of_lt Y hlt_ac, readBit_of_lt Y hlt_co,
      readBit_of_lt Y hlt_ao]
    cases Y ⟨leftBit N, hlt_lb⟩ <;> cases Y ⟨activeBit N, hlt_ac⟩ <;>
      cases Y ⟨confOff N, hlt_co⟩ <;> cases Y ⟨ansOff N, hlt_ao⟩ <;> simp
  have hpre_cl : ∀ N, IsClassical (totalW N) (preCodes N) := fun N =>
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨
      isClassical_copyRangeCodes (Or.inl (by dsimp [revOff]; omega))
        (by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]
          omega)
        (by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]
          omega),
      isClassical_revShiftCodes le_rfl
        (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf]; omega)⟩,
      isClassical_revBufOutCodes le_rfl
        (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outLen]; omega)⟩
  have hpre_state : ∀ (z : List Bool),
      let N := z.length
      let X0 := inputState (totalW N) z
      let X1 := classicalRun (preCodes N) X0
      (∀ q, confOff N ≤ q → readBit X1 q = false) ∧
      (∀ q < 2 + bhBase N, readBit X1 (outBuf N + q) = (bh08CircuitFn m₀ t N z).getD q false) := by
    intro z N X0 X1
    set X_cp := classicalRun (copyRangeCodes 0 (revOff N) N) X0
    set X_rv := classicalRun ((Reversible.codes N (Z N) (prepCirc N).code.1).map (shift (revOff N)))
      X_cp
    have hcp := readBit_classicalRun_copyRangeCodes (N := totalW N) (src := 0) (dst := revOff N)
      (len := N) (Or.inl (by dsimp [revOff]; omega))
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega)
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, revOff, Z]; omega)
      X0 (fun i hi => readBit_inputState_of_le (by dsimp [revOff]; omega))
    have hrv := readBit_classicalRun_revShiftCodes (o := revOff N) (inW := N) (z := Z N)
      (N := totalW N) le_rfl
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf]; omega)
      (xs := z) rfl
      (fun i hi => by
        rw [hcp.1 i hi, readBit_inputState (by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf,
            revOff, Z]; omega)]
        simp)
      (fun q hq0 hq1 => by
        rw [hcp.2 (revOff N + q) (fun j hj => by omega)]
        exact readBit_inputState_of_le (by dsimp [revOff]; omega))
    have hbf := readBit_classicalRun_revBufOutCodes (N := totalW N) (rBase := revOff N) (Z := Z N)
      (outBuf := outBuf N) (outLen := outLen N) (outs := (prepCirc N).code.2) le_rfl
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outLen]; omega)
      X_rv (fun i hi => by
        dsimp only [X_rv]
        rw [hrv.2 (outBuf N + i) (Or.inr (by dsimp [outBuf]; omega)),
          hcp.2 (outBuf N + i) (fun j hj => by dsimp [outBuf, Z]; omega)]
        exact readBit_inputState_of_le (by dsimp [outBuf, revOff, Z]; omega))
    have hX1_eq : X1 = classicalRun (revBufOutCodes (revOff N) (Z N) (outBuf N) (outLen N)
        (prepCirc N).code.2) X_rv := by
      simp [X1, preCodes, classicalRun_append, X_rv, X_cp]
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [hX1_eq, hbf.2 q (fun i hi => by dsimp [confOff, inBuf, outLen] at *; omega)]
      dsimp only [X_rv]
      rw [hrv.2 q (Or.inr (by dsimp [confOff, inBuf, outBuf] at *; omega)),
        hcp.2 q (fun j hj => by dsimp [confOff, inBuf, outBuf, Z] at *; omega)]
      exact readBit_inputState_of_le (by dsimp [confOff, inBuf, outBuf, revOff, Z] at *; omega)
    · rw [hX1_eq, hbf.1 q hq]
      have hout_lt : (prepCirc N).code.2.getD q 0 < Z N + 1 := by
        have h := ((prepCirc N).outputs ⟨q, by simpa [outLen] using hq⟩).toNat_lt
        rw [show Z N = N + (prepCirc N).code.1.length from rfl,
          Circuits.Circuit.length_code_fst]
        have heq : (prepCirc N).code.2.getD q 0 =
            ((prepCirc N).outputs ⟨q, by simpa [outLen] using hq⟩).toNat := by
          simp [Circuits.Circuit.code, List.getD_eq_getElem?_getD,
            show q < outLen N from hq]
        omega
      have hmin : Reversible.outQubit (Z N) ((prepCirc N).code.2.getD q 0) =
          (prepCirc N).code.2.getD q 0 :=
        Nat.min_eq_right (by omega)
      rw [hmin, hrv.1 _ hout_lt]
      have hev := hprepEval N (fun i => z[i.1]) ⟨q, by simpa [outLen] using hq⟩
      have hlist : List.ofFn (fun i : Fin N => z[i.1]) = z :=
        List.ext_getElem (by simp [N]) fun j _ _ => by simp
      rw [Circuits.Circuit.eval_eq_evalOutput, hlist] at hev
      simpa [Circuits.Circuit.code, List.getD_eq_getElem?_getD,
        show q < outLen N from hq, Circuits.Boolean.evalOutput] using hev
  have htarget_lt_wf : ∀ {w : ℕ} {g : GateCode}, g.WellFormed w → g.target < w := by
    intro w g hwf
    rcases g with ⟨⟨⟩, tg, cs⟩
    · exact hwf.2.2 tg List.mem_cons_self
    · exact hwf.1
  have htarget_ge : ∀ N, ∀ g ∈ confCodes N ++ ansCodes N, confOff N ≤ g.target := fun N g hg => by
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp [GateCode.target]
      · exact target_ge_parCopiesCodes g hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp [GateCode.target, ansOff]; omega
      · exact le_trans (by dsimp [confOff, ansOff]; omega) (target_ge_parCopiesCodes g hg)
  have htarget_lt : ∀ N, ∀ g ∈ confCodes N ++ ansCodes N, g.target < tmp1 N := fun N g hg => by
    have hw0p := hw0_pos N
    have hbw := hbase_le_w0 N
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi' := List.mem_range.mp hi
        simp [GateCode.target, tmp1, ansOff]; omega
      · obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
        have hwf0 := wellFormed_simConfCodes (bhW N) (bhK N) r₀ g₀ hg₀
        have hs0 : s = 0 := by have := List.mem_range.mp hs; omega
        subst hs0
        simp [GateCode.target, GateCode.shift]
        have htg : g₀.target < bhW0 N := htarget_lt_wf hwf0
        dsimp only [GateCode.target] at htg
        dsimp [tmp1, ansOff] at *; omega
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        have hi' := List.mem_range.mp hi
        simp [GateCode.target, tmp1]; omega
      · obtain ⟨s, hs, hg'⟩ := List.mem_flatMap.mp hg
        obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg'
        have hwf0 := wellFormed_simAnsCodes (bhW N) (bhK N) r₀ g₀ hg₀
        have hs0 : s = 0 := by have := List.mem_range.mp hs; omega
        subst hs0
        simp [GateCode.target, GateCode.shift]
        have htg : g₀.target < bhW0 N := htarget_lt_wf hwf0
        dsimp only [GateCode.target] at htg
        dsimp [tmp1] at *; omega
  have hsupport_inv : ∀ (z : List Bool),
      let N := z.length
      let ψ := Circuit.eval (Circuit.ofCodes (totalW N)
        (preCodes N ++ confCodes N ++ ansCodes N)) (ket (inputState (totalW N) z))
      ∀ Y : Fin (totalW N) → Bool, ψ.ofLp Y ≠ 0 →
        Y ⟨leftBit N, by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
          outBuf, leftBit]; omega⟩ = (bh08CircuitFn m₀ t N z).getD 0 false ∧
        Y ⟨activeBit N, by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf,
          outBuf, activeBit]; omega⟩ = (bh08CircuitFn m₀ t N z).getD 1 false ∧
        Y ⟨tmp1 N, by dsimp [totalW, resBit, branchRes]; omega⟩ = false ∧
        Y ⟨branchRes N, by dsimp [totalW, resBit]; omega⟩ = false ∧
        Y ⟨resBit N, by dsimp [totalW]; omega⟩ = false := by
    intro z N ψ Y hYne
    set X1 := classicalRun (preCodes N) (inputState (totalW N) z)
    have hψ_eq : ψ = Circuit.eval (Circuit.ofCodes (totalW N) (confCodes N ++ ansCodes N))
        (ket X1) := by
      dsimp only [ψ]
      rw [List.append_assoc, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.eval_ofCodes_ket (hpre_cl N)]
    obtain ⟨hX1_zero, hX1_out⟩ := hpre_state z
    have hne_fin : ∀ (j : Fin (totalW N)),
        (∀ g ∈ confCodes N ++ ansCodes N, g.target ≠ j.1) → Y j = X1 j := fun j hj => by
      by_contra hne
      exact hYne (hψ_eq ▸ eval_ofCodes_ket_eq_zero_of_target_ne hj hne)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have heq := hne_fin ⟨leftBit N, by
        dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, leftBit]; omega⟩
        fun g hg => by
          have := htarget_ge N g hg; dsimp only; dsimp [confOff, inBuf, outBuf, leftBit] at *
          omega
      rw [heq, ← readBit_fin X1 _, hX1_out 0 (by omega)]
    · have heq := hne_fin ⟨activeBit N, by
        dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, activeBit]; omega⟩
        fun g hg => by
          have := htarget_ge N g hg; dsimp only; dsimp [confOff, inBuf, outBuf, activeBit] at *
          omega
      rw [heq, ← readBit_fin X1 _, hX1_out 1 (by omega)]
    · have heq := hne_fin ⟨tmp1 N, by dsimp [totalW, resBit, branchRes]; omega⟩ fun g hg => by
        have := htarget_lt N g hg; dsimp only; omega
      rw [heq, ← readBit_fin X1 _,
        hX1_zero _ (by dsimp only [N]; dsimp [tmp1, ansOff, confOff]; omega)]
    · have heq := hne_fin ⟨branchRes N, by dsimp [totalW, resBit]; omega⟩ fun g hg => by
        have := htarget_lt N g hg; dsimp only; dsimp [branchRes] at *; omega
      rw [heq, ← readBit_fin X1 _,
        hX1_zero _ (by dsimp only [N]; dsimp [branchRes, tmp1, ansOff, confOff]; omega)]
    · have heq := hne_fin ⟨resBit N, by dsimp [totalW]; omega⟩ fun g hg => by
        have := htarget_lt N g hg; dsimp only; dsimp [resBit, branchRes] at *; omega
      rw [heq, ← readBit_fin X1 _,
        hX1_zero _ (by dsimp only [N]; dsimp [resBit, branchRes, tmp1, ansOff, confOff]; omega)]
  have haccept_eq : ∀ z : List Bool,
      let N := z.length
      V.acceptProb z = measureProb (Circuit.eval (Circuit.ofCodes (totalW N)
        (preCodes N ++ confCodes N ++ ansCodes N)) (ket (inputState (totalW N) z)))
        (univ.filter fun Z : Fin (totalW N) → Bool =>
          classicalRun (finCodes N) Z ∈ accepting (totalW N)) := fun z => by
    dsimp only [UniformCircuitFamily.acceptProb, V, Quantum.acceptProb]
    rw [Circuit.run, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
      Circuit.measureProb_eval_ofCodes (hfin_cl z.length), ← Finset.sum_filter, ← measureProb]
  have hnorm_ψ : ∀ z : List Bool,
      measureProb (Circuit.eval (Circuit.ofCodes (totalW z.length)
        (preCodes z.length ++ confCodes z.length ++ ansCodes z.length))
        (ket (inputState (totalW z.length) z))) univ = 1 := fun z => by
    simp [measureProb_univ, norm_ket]
  have haccept_one_of_left : ∀ z : List Bool,
      (bh08CircuitFn m₀ t z.length z).getD 0 false = true →
      V.acceptProb z = 1 := fun z hleft => by
    rw [haccept_eq z]
    refine le_antisymm (by rw [← hnorm_ψ z]; exact measureProb_mono _ (Finset.subset_univ _)) ?_
    rw [← hnorm_ψ z]
    set N := z.length
    set ψ := Circuit.eval (Circuit.ofCodes (totalW N)
      (preCodes N ++ confCodes N ++ ansCodes N)) (ket (inputState (totalW N) z))
    unfold measureProb
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun Y _ => ?_
    by_cases hnz : ψ.ofLp Y = 0
    · simp [hnz]
    · obtain ⟨hYL, _, ht1, hb1, hr1⟩ := hsupport_inv z Y hnz
      have hYL' : Y ⟨leftBit N, by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff, inBuf, outBuf, leftBit]; omega⟩ =
          true := by
        dsimp only [N] at hleft ⊢; rw [hYL]; exact hleft
      have hfin := (hfin_eval N Y ht1 hb1 hr1).mpr (by simp [hYL'])
      simp [hfin]
  have haccept_zero_of_false : ∀ z : List Bool,
      (bh08CircuitFn m₀ t z.length z).getD 0 false = false →
      (bh08CircuitFn m₀ t z.length z).getD 1 false = false →
      V.acceptProb z = 0 := fun z hleft hact => by
    rw [haccept_eq z]
    unfold measureProb
    set ψ := Circuit.eval (Circuit.ofCodes (totalW z.length)
      (preCodes z.length ++ confCodes z.length ++ ansCodes z.length))
      (ket (inputState (totalW z.length) z))
    refine Finset.sum_eq_zero fun Y hY => ?_
    by_cases hnz : ψ.ofLp Y = 0
    · simp [hnz]
    · obtain ⟨hYL, hYA, ht1, hb1, hr1⟩ := hsupport_inv z Y hnz
      have hfin := (hfin_eval z.length Y ht1 hb1 hr1).mp (Finset.mem_filter.mp hY).2
      simp only [List.getD_eq_getElem?_getD] at hleft hact
      simp [hYL, hYA, hleft, hact] at hfin
  have hconf_and_ans_prob : ∀ (z : List Bool) (goodConf goodAns : Bool) (pConf pAns : ℝ),
      0 ≤ pConf → 0 ≤ pAns →
      (let N := z.length
       let fnOut := bh08CircuitFn m₀ t N z
       let simInp := List.ofFn fun i : Fin (bhBase N) => fnOut.getD (2 + i.1) false
       (pConf ≤ if goodConf then acceptProb (bhW0 N) (simConfCodes (bhW N) (bhK N) r₀) simInp
        else 1 - acceptProb (bhW0 N) (simConfCodes (bhW N) (bhK N) r₀) simInp) →
       (pAns ≤ if goodAns then acceptProb (bhW0 N) (simAnsCodes (bhW N) (bhK N) r₀) simInp
        else 1 - acceptProb (bhW0 N) (simAnsCodes (bhW N) (bhK N) r₀) simInp) →
       pConf * pAns ≤ measureProb (Circuit.eval (Circuit.ofCodes (totalW N)
         (preCodes N ++ confCodes N ++ ansCodes N)) (ket (inputState (totalW N) z)))
         (univ.filter fun Z : Fin (totalW N) → Bool =>
           Z ⟨confOff N, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hw0_pos N))
             (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)⟩ = goodConf ∧
           Z ⟨ansOff N, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hw0_pos N))
             (by dsimp [totalW, resBit, branchRes, tmp1]; omega)⟩ = goodAns)) := by
    intro z goodConf goodAns pConf pAns hpC0 hpA0 N fnOut simInp hpC hpA
    have hbw := hbase_le_w0 N
    have hlt_co : confOff N < totalW N := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (hw0_pos N))
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)
    set X1 := classicalRun (preCodes N) (inputState (totalW N) z)
    obtain ⟨hX1_zero, hX1_out⟩ := hpre_state z
    have hcpC_cl : IsClassical (totalW N) (copyRangeCodes (inBuf N) (confOff N) (bhBase N)) :=
      isClassical_copyRangeCodes (Or.inl (by dsimp [confOff]; omega))
        (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
        (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)
    have hcpC_r := readBit_classicalRun_copyRangeCodes (N := totalW N) (src := inBuf N)
      (dst := confOff N) (len := bhBase N) (Or.inl (by dsimp [confOff]; omega))
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
      (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega) X1
      (fun i hi => by dsimp only [N] at *; exact hX1_zero _ (by dsimp [confOff]; omega))
    set X1C := classicalRun (copyRangeCodes (inBuf N) (confOff N) (bhBase N)) X1
    have hX1C_blk : ∀ s : Fin 1,
        X1C ∘ parBlock (confOff N) (bhW0 N) 1 (totalW N)
          (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega) s =
        inputState (bhW0 N) ((fun _ : Fin 1 => simInp) s) := fun s => by
      funext i
      have hi_lt : confOff N + i.1 < totalW N := by
        dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega
      have hpe : parBlocksEmb (confOff N) (bhW0 N) 1 (totalW N)
          (by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega) (s, i) =
          ⟨confOff N + i.1, hi_lt⟩ :=
        Fin.ext (by
          rw [parBlocksEmb_apply_val, Fin.eq_zero s]; dsimp only
          rw [Fin.val_zero, zero_mul, add_zero])
      rw [Function.comp_apply, parBlock_apply, hpe, ← readBit_of_lt X1C hi_lt]
      dsimp only [Quantum.inputState, simInp]
      by_cases hi : i.1 < bhBase N
      · rw [hcpC_r.1 i.1 hi, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn,
          show inBuf N + i.1 = outBuf z.length + (2 + i.1) from by dsimp [inBuf, N]; omega]
        exact hX1_out (2 + i.1) (by dsimp only [N] at *; omega)
      · rw [hcpC_r.2 (confOff N + i.1) (fun j hj => by omega),
          hX1_zero _ (by dsimp only [N]; dsimp [confOff]; omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
        rfl
    have hc1_par := measureProb_parallel_copies (o := confOff N) (S := 1) (hw := hw0_pos N)
      (hN := by dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega)
      (wellFormed_simConfCodes (bhW N) (bhK N) r₀) X1C (fun _ => simInp) hX1C_blk
      (fun _ => goodConf) (err := 1 - pConf) (fun _ => by linarith)
    set ψ_c := Circuit.eval (Circuit.ofCodes (totalW N) (preCodes N ++ confCodes N))
      (ket (inputState (totalW N) z))
    have hψ_c_eq : ψ_c = Circuit.eval (Circuit.ofCodes (totalW N)
        (parCopiesCodes (confOff N) (bhW0 N) 1 (simConfCodes (bhW N) (bhK N) r₀))) (ket X1C) := by
      dsimp only [ψ_c, confCodes]
      rw [← List.append_assoc, Circuit.ofCodes_append, Quantum.Circuit.eval_append,
        Circuit.ofCodes_append, Quantum.Circuit.eval_append, Circuit.eval_ofCodes_ket (hpre_cl N),
        Circuit.eval_ofCodes_ket hcpC_cl]
    have hsupp_c : ∀ Y : Fin (totalW N) → Bool,
        (∃ j : Fin (totalW N), ansOff N ≤ j.1 ∧ Y j = true) →
        ψ_c.ofLp Y = 0 := fun Y ⟨j, hj, hYt⟩ => by
      rw [hψ_c_eq]
      refine hc1_par.1 Y ⟨j, fun p h => by
        have hp0 : p.1.1 = 0 := by omega
        have hv := congrArg Fin.val h
        rw [parBlocksEmb_apply_val, hp0, zero_mul, add_zero] at hv
        dsimp [ansOff] at hj; omega, ?_⟩
      rw [hYt, ← readBit_fin X1C j]
      dsimp only [X1C]
      rw [hcpC_r.2 j.1 (fun i hi => by dsimp [ansOff] at *; omega),
        hX1_zero j.1 (by dsimp only [N] at *; dsimp [ansOff] at *; omega)]
      exact Bool.false_ne_true.symm
    set S1 : Finset (Fin (totalW N) → Bool) := univ.filter fun Y =>
      Y ⟨confOff N, hlt_co⟩ = goodConf ∧
      (∀ (i : ℕ) (hi : i < bhBase N), Y ⟨inBuf N + i, by
        dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega⟩ = simInp.getD i false) ∧
      (∀ j : Fin (totalW N), ansOff N ≤ j.1 → Y j = false)
    have hp1_c : pConf ≤ measureProb ψ_c S1 := by
      rw [hψ_c_eq]
      refine le_trans (by simp only [Nat.cast_one, one_mul]; linarith)
        (hc1_par.2.trans (measureProb_mono _ ?_))
      intro Y hY
      obtain ⟨hAgree, hG⟩ := (Finset.mem_filter.mp hY).2
      have hW_c : confOff N + 1 * bhW0 N ≤ totalW N := by
        dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
      · rw [show (⟨confOff N, hlt_co⟩ : Fin (totalW N)) =
          parBlock (confOff N) (bhW0 N) 1 (totalW N) hW_c 0 ⟨0, hw0_pos N⟩ from
          Fin.ext (by simp [parBlock_val])]
        exact hG 0
      · intro i hi
        have hi_in : inBuf N + i < totalW N := by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega
        have hne : ∀ p : Fin 1 × Fin (bhW0 N),
            parBlocksEmb (confOff N) (bhW0 N) 1 (totalW N) hW_c p ≠ ⟨inBuf N + i, hi_in⟩ :=
          fun p h => by
            have hv := congrArg Fin.val h
            rw [parBlocksEmb_apply_val, show p.1.1 = 0 by omega, zero_mul, add_zero] at hv
            dsimp [confOff] at *; omega
        rw [hAgree _ hne,
          show X1C _ = readBit X1C (inBuf N + i) from (readBit_fin X1C _).symm,
          hcpC_r.2 (inBuf N + i) (fun j hj => by dsimp [confOff]; omega),
          show inBuf N + i = outBuf z.length + (2 + i) from by dsimp [inBuf, N]; omega,
          hX1_out (2 + i) (by dsimp only [N] at *; omega)]
        dsimp only [simInp]; dsimp only [fnOut, N] at *
        conv_rhs => rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]
      · intro j hj
        have hne : ∀ p : Fin 1 × Fin (bhW0 N),
            parBlocksEmb (confOff N) (bhW0 N) 1 (totalW N) hW_c p ≠ j := fun p h => by
          have hv := congrArg Fin.val h
          rw [parBlocksEmb_apply_val, show p.1.1 = 0 by omega, zero_mul, add_zero] at hv
          dsimp [ansOff] at hj; omega
        rw [hAgree _ hne, show X1C j = readBit X1C j.1 from (readBit_fin X1C _).symm,
          hcpC_r.2 j.1 (fun i hi => by dsimp [ansOff] at *; omega),
          hX1_zero j.1 (by dsimp only [N] at *; dsimp [ansOff] at *; omega)]
    have hma := measureProb_append_zeroAbove (k := ansOff N) (N := totalW N)
      (c1 := preCodes N ++ confCodes N) (c2 := ansCodes N) (X := inputState (totalW N) z)
      hsupp_c (fun g hg => by
        rcases List.mem_append.mp hg with hg | hg
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg; simp [GateCode.target]
        · exact target_ge_parCopiesCodes g hg)
      S1 (fun Y hY j hj => (Finset.mem_filter.mp hY).2.2.2 j hj)
      (fun Z => Z ⟨confOff N, hlt_co⟩ = goodConf ∧
        Z ⟨ansOff N, by dsimp [totalW, resBit, branchRes, tmp1]; omega⟩ = goodAns)
      hp1_c (fun Y hY => by
        obtain ⟨hYC, hYI, hY0⟩ := (Finset.mem_filter.mp hY).2
        have hcpA_cl : IsClassical (totalW N) (copyRangeCodes (inBuf N) (ansOff N) (bhBase N)) :=
          isClassical_copyRangeCodes (Or.inl (by dsimp [confOff, ansOff]; omega))
            (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
            (by dsimp [totalW, resBit, branchRes, tmp1]; omega)
        have hcpA_r := readBit_classicalRun_copyRangeCodes (N := totalW N) (src := inBuf N)
          (dst := ansOff N) (len := bhBase N) (Or.inl (by dsimp [confOff, ansOff]; omega))
          (by dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega)
          (by dsimp [totalW, resBit, branchRes, tmp1]; omega) Y
          (fun i hi => by
            rw [readBit_of_lt _ (by dsimp [totalW, resBit, branchRes, tmp1]; omega)]
            exact hY0 _ (by dsimp only; omega))
        set YA := classicalRun (copyRangeCodes (inBuf N) (ansOff N) (bhBase N)) Y
        have hYA_blk : ∀ s : Fin 1,
            YA ∘ parBlock (ansOff N) (bhW0 N) 1 (totalW N)
              (by dsimp [totalW, resBit, branchRes, tmp1]; omega) s =
            inputState (bhW0 N) ((fun _ : Fin 1 => simInp) s) := fun s => by
          funext i
          have hi_lt : ansOff N + i.1 < totalW N := by
            dsimp [totalW, resBit, branchRes, tmp1]; omega
          have hpe : parBlocksEmb (ansOff N) (bhW0 N) 1 (totalW N)
              (by dsimp [totalW, resBit, branchRes, tmp1]; omega) (s, i) =
              ⟨ansOff N + i.1, hi_lt⟩ :=
            Fin.ext (by
              rw [parBlocksEmb_apply_val, Fin.eq_zero s]; dsimp only
              rw [Fin.val_zero, zero_mul, add_zero])
          rw [Function.comp_apply, parBlock_apply, hpe, ← readBit_of_lt YA hi_lt]
          dsimp only [Quantum.inputState]
          by_cases hi : i.1 < bhBase N
          · rw [hcpA_r.1 i.1 hi, readBit_of_lt Y (by
              dsimp [totalW, resBit, branchRes, tmp1, ansOff, confOff]; omega), hYI i.1 hi]
          · rw [hcpA_r.2 (ansOff N + i.1) (fun j hj => by omega),
              readBit_of_lt Y hi_lt, hY0 _ (by dsimp only; omega), List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (by simp [simInp]; omega)]
            rfl
        have hc2_par := measureProb_parallel_copies (o := ansOff N) (S := 1) (hw := hw0_pos N)
          (hN := by dsimp [totalW, resBit, branchRes, tmp1]; omega)
          (wellFormed_simAnsCodes (bhW N) (bhK N) r₀) YA (fun _ => simInp) hYA_blk
          (fun _ => goodAns) (err := 1 - pAns) (fun _ => by linarith)
        dsimp only [ansCodes]
        rw [Circuit.ofCodes_append, Quantum.Circuit.eval_append,
          Circuit.eval_ofCodes_ket hcpA_cl]
        refine le_trans (by simp only [Nat.cast_one, one_mul]; linarith)
          (hc2_par.2.trans (measureProb_mono _ ?_))
        intro Z hZ
        obtain ⟨hAgree, hG⟩ := (Finset.mem_filter.mp hZ).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · have hW_a : ansOff N + 1 * bhW0 N ≤ totalW N := by
            dsimp [totalW, resBit, branchRes, tmp1]; omega
          have hne : ∀ p : Fin 1 × Fin (bhW0 N),
              parBlocksEmb (ansOff N) (bhW0 N) 1 (totalW N) hW_a p ≠ ⟨confOff N, hlt_co⟩ :=
            fun p h => by
              have hv := congrArg Fin.val h
              rw [parBlocksEmb_apply_val, show p.1.1 = 0 by omega, zero_mul, add_zero] at hv
              dsimp [ansOff] at *; omega
          rw [hAgree _ hne, show YA _ = readBit YA (confOff N) from (readBit_fin YA _).symm,
            hcpA_r.2 (confOff N) (fun j hj => by dsimp [ansOff] at *; omega),
            readBit_of_lt Y hlt_co, hYC]
        · exact (congrArg Z (Fin.ext (by simp [parBlock_val]))).trans (hG 0))
      hpA0
    simpa [List.append_assoc] using hma
  have herr_le : (1 - 2 * δ₀ ^ 2) ^ r₀ ≤ 1 / 8 := one_sub_pow_le_inv_eight hδ0 hδ1
  have hsimInp_eq : ∀ z : List Bool,
      let N := z.length
      let P := bh08SlotProg z (bhM N) (bh08WitI z (bhM N))
        (bh08SlotLen z (bhM N) (bh08WitI z (bhM N)))
      let y := encCNF (bh08BranchOrCNF z (bhM N))
      let U := parseSimCircuit P y (bhK N) (max 2 (padM N)) (bhW N) (bhK N)
      (List.ofFn fun i : Fin (bhBase N) => (bh08CircuitFn m₀ t N z).getD (2 + i.1) false) =
        simQueryInp (bhW N) (bhK N) U.2 y := fun z => by
    dsimp only [bh08CircuitFn]
    set s := simQueryInp (bhW z.length) (bhK z.length) _ _
    have hs : s.length = bhBase z.length := length_simQueryInp _ _ _ _
    refine List.ext_getElem (by simpa using hs.symm) fun i hi₁ hi₂ => ?_
    rw [List.getElem_ofFn, List.getD_append_right _ _ _ _ (by simp)]
    change s.getD (2 + i - 2) false = s[i]
    rw [Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ hi₂]
  have htake_z : ∀ w' : List Bool, (encCNF φ ++ adv m ++ w').take m = encCNF φ := fun _ => by
    rw [List.append_assoc, List.take_append_of_le_length le_rfl, List.take_length]
  have hadv_drop : ∀ k (w' : List Bool), (encCNF φ ++ adv m ++ w').drop (m + k) =
      (adv m ++ w').drop k := fun k _ => by
    rw [List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (show (encCNF φ).length ≤ m + k by dsimp only [m]; omega),
      List.nil_append, show m + k - (encCNF φ).length = k by dsimp only [m]; omega]
  have hadv_drop2 : ∀ r (w' : List Bool), (adv m ++ w').drop (bh08QVal m + r) = w'.drop r :=
    fun r _ => by
      have hadv_len : (adv m).length = bh08QVal m := by simpa [bh08Q_eval] using hAdvLen m
      rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hadv_len]; omega), List.nil_append,
        show bh08QVal m + r - (adv m).length = r by rw [hadv_len]; omega]
  refine ⟨fun hφ => ?_, fun hφ w hw => ?_⟩
  · by_cases hm0 : m < m₀
    · refine ⟨List.replicate (bh08PVal m) false, by simp [bh08P_eval], ?_⟩
      set z := encCNF φ ++ adv m ++ List.replicate (bh08PVal m) false
      have hzlen : z.length = bh08TotalLen m := hm_total _ (by simp)
      have hm_eq : bh08MOfTotal z.length = m := hzlen ▸ bh08MOfTotal_eq m
      have htake : z.take m = encCNF φ := htake_z _
      have hfn0 : (bh08CircuitFn m₀ t z.length z).getD 0 false = true := by
        have hmem : encCNF φ ∈ bh08Table m₀ := List.mem_filter.mpr
          ⟨mem_allBitsLe_of_length_le hm0.le, decide_eq_true ⟨hm0, φ, hφ, rfl⟩⟩
        simp [bh08CircuitFn, hm_eq, hm0, htake, hmem]
      rw [haccept_one_of_left z hfn0]; norm_num
    · have hm_ge : m₀ ≤ m := Nat.le_of_not_lt hm0
      rcases hcovFn m hm_ge φ hφ rfl with hleft | ⟨P, hPm, vec, hvec, ⟨j₀, hj₀⟩, hdec⟩
      · refine ⟨List.replicate (bh08PVal m) false, by simp [bh08P_eval], ?_⟩
        set z := encCNF φ ++ adv m ++ List.replicate (bh08PVal m) false
        have hzlen : z.length = bh08TotalLen m := hm_total _ (by simp)
        have hm_eq : bh08MOfTotal z.length = m := hzlen ▸ bh08MOfTotal_eq m
        have hflag : bh08LeftFlag z m = true := by
          rw [bh08LeftFlag_eq]; dsimp only [z, adv]
          rw [dite_eq_left hm_ge, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [m]),
            show m - (encCNF φ).length = 0 by dsimp only [m]; omega]
          simp [bh08EncodeAdv_eq, hleft]
        have hword : bh08LeftWord z m = encCNF φ := by
          rw [bh08LeftWord_eq]
          rw [show z = encCNF φ ++ adv m ++ List.replicate (bh08PVal m) false from rfl, hadv_drop 1]
          dsimp only [adv]
          rw [dite_eq_left hm_ge]
          simp only [bh08EncodeAdv_eq, hleft, List.drop_one, List.append_assoc, List.cons_append,
            List.tail_cons]
          rw [List.take_append_of_le_length (show m ≤ (encCNF φ).length from le_rfl),
            show m = (encCNF φ).length from rfl, List.take_length]
        have htake : z.take m = encCNF φ := htake_z _
        have hfn0 : (bh08CircuitFn m₀ t z.length z).getD 0 false = true := by
          simp [bh08CircuitFn, hm_eq, hm0, hflag, hword, htake]
        rw [haccept_one_of_left z hfn0]; norm_num
      · obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := List.getElem_of_mem hPm
        have hi₀_le : i₀ ≤ m := by have := hprogsFn_len m hm_ge; omega
        have hj₀_lt : j₀.1 < m := j₀.2
        let w := bh08EncodeWitness m i₀ j₀.1 vec
        have hw_len : w.length = bh08P.eval m := by
          rw [bh08P_eval]; exact length_bh08EncodeWitness hi₀_le hj₀_lt.le fun r => (hvec r).2
        refine ⟨w, hw_len, ?_⟩
        set z := encCNF φ ++ adv m ++ w
        have hzlen : z.length = bh08TotalLen m := hm_total w hw_len
        have hm_eq : bh08MOfTotal z.length = m := hzlen ▸ bh08MOfTotal_eq m
        have hPcons := (hprogsFn_spec m hm_ge P hPm).2
        have hPlen := (hprogsFn_spec m hm_ge P hPm).1
        have hi_eq : bh08WitI z m = i₀ := by
          rw [bh08WitI_eq]
          rw [show z = encCNF φ ++ adv m ++ w from rfl, hadv_drop,
            show bh08QVal m = bh08QVal m + 0 from rfl, hadv_drop2, List.drop_zero]
          dsimp only [w]; rw [bh08EncodeWitness_eq]
          have hlen_i : (bitSelector (m + 1) i₀).length = m + 1 :=
            length_bitSelector (Nat.le_trans hi₀_le (Nat.le_add_right m 1))
          rw [List.append_assoc, List.take_append_of_le_length hlen_i.ge,
            List.take_of_length_le hlen_i.le]
          exact count_true_bitSelector (m + 1) i₀
        have hj_eq : bh08WitJ z m = j₀.1 := by
          rw [bh08WitJ_eq]
          rw [show m + bh08QVal m + (m + 1) = m + (bh08QVal m + (m + 1)) by omega,
            show z = encCNF φ ++ adv m ++ w from rfl, hadv_drop, hadv_drop2]
          dsimp only [w]; rw [bh08EncodeWitness_eq]
          have hlen_i : (bitSelector (m + 1) i₀).length = m + 1 :=
            length_bitSelector (Nat.le_trans hi₀_le (Nat.le_add_right m 1))
          have hlen_j : (bitSelector m j₀.1).length = m := length_bitSelector hj₀_lt.le
          rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le hlen_i.le,
            List.nil_append, hlen_i, Nat.sub_self, List.drop_zero,
            List.take_append_of_le_length hlen_j.ge, List.take_of_length_le hlen_j.le]
          exact count_true_bitSelector m j₀.1
        have hz_eq : z = encCNF φ ++ bh08EncodeAdv m (progsFn m hm_ge) (leftoverFn m hm_ge) ++ w :=
          by dsimp only [z, adv]; rw [dite_eq_left hm_ge]
        have hslot := bh08_slot_read hz_eq rfl hi₀_lt hi₀_le
          (fun Q hQ => (hprogsFn_spec m hm_ge Q hQ).1)
          (fun ψ hL => (hleftFn_spec m hm_ge ψ hL).2.le)
        have hslotLen_eq : bh08SlotLen z m i₀ = P.length := by rw [hslot.1, hi₀_eq]
        have hslotProg_eq : bh08SlotProg z m i₀ P.length = P := by
          rw [← hslotLen_eq, hslot.2, hi₀_eq]
        have hchunk_eq : ∀ r (hr : r < m), bh08Chunk z m r = encCNF (vec ⟨r, hr⟩) := fun r hr => by
          rw [bh08Chunk_eq]
          rw [show m + bh08QVal m + (m + 1) + m + r * m =
              m + (bh08QVal m + ((m + 1) + m + r * m)) by omega,
            show z = encCNF φ ++ adv m ++ w from rfl, hadv_drop, hadv_drop2]
          dsimp only [w]; rw [bh08EncodeWitness_eq]
          have hlen_i : (bitSelector (m + 1) i₀).length = m + 1 :=
            length_bitSelector (Nat.le_trans hi₀_le (Nat.le_add_right m 1))
          have hlen_j : (bitSelector m j₀.1).length = m := length_bitSelector hj₀_lt.le
          rw [List.drop_append,
            List.drop_eq_nil_of_le (by rw [List.length_append, hlen_i, hlen_j]; omega),
            List.nil_append, List.length_append, hlen_i, hlen_j,
            show (m + 1) + m + r * m - ((m + 1) + m) = r * m by omega]
          have hflat_split : ((List.range m).flatMap fun k =>
              if hk : k < m then encCNF (vec ⟨k, hk⟩) else []).drop (r * m) =
              encCNF (vec ⟨r, hr⟩) ++ ((List.range m).drop (r + 1)).flatMap fun k =>
                if hk : k < m then encCNF (vec ⟨k, hk⟩) else [] := by
            have hrng : List.range m = List.range r ++ r :: (List.range m).drop (r + 1) := by
              have h1 : (List.range m).take r = List.range r := by
                rw [List.take_range, Nat.min_eq_left hr.le]
              have h2 : (List.range m).drop r = r :: (List.range m).drop (r + 1) := by
                rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
              rw [← h1, ← h2, List.take_append_drop]
            conv_lhs => rw [hrng, List.flatMap_append, List.flatMap_cons]
            have hpr : ((List.range r).flatMap fun k =>
                if hk : k < m then encCNF (vec ⟨k, hk⟩) else []).length = r * m := by
              rw [List.length_flatMap]
              have hmp : ((List.range r).map fun k =>
                  (if hk : k < m then encCNF (vec ⟨k, hk⟩) else []).length) =
                  List.replicate r m := by
                refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
                have hkm : k < m := by simp at hk₁; omega
                simp [hkm, (hvec ⟨k, hkm⟩).2]
              rw [hmp, List.sum_replicate, smul_eq_mul]
            rw [List.drop_append, List.drop_eq_nil_of_le hpr.le, List.nil_append, hpr,
              Nat.sub_self, List.drop_zero, dite_eq_left hr]
          rw [hflat_split, List.take_append_of_le_length (hvec ⟨r, hr⟩).2.symm.le]
          exact List.take_of_length_le (hvec ⟨r, hr⟩).2.le
        have hact : bh08BranchActive z m = true := by
          rw [bh08BranchActive_eq]; dsimp only
          rw [hi_eq, hj_eq, hslotLen_eq]
          simp only [hi₀_le, hPlen, hj₀_lt, and_self, decide_true, Bool.true_and]
          refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
          · rw [bh08ChunksValid_eq, List.all_eq_true]; intro r hr
            rw [hchunk_eq r (List.mem_range.mp hr), cnfDecoder.decode_enc, decide_eq_true rfl]
          · rw [hchunk_eq j₀.1 hj₀_lt, hj₀, htake_z, decide_eq_true rfl]
        have horCNF_eq : bh08BranchOrCNF z m = orCNF_padded m (List.ofFn vec) := by
          rw [bh08BranchOrCNF_eq]; congr 1
          refine List.ext_getElem (by simp) fun r hr₁ hr₂ => ?_
          have hrm : r < m := by simpa using hr₁
          simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
            hchunk_eq r hrm, cnfDecoder.decode_enc]
        have hfn1 : (bh08CircuitFn m₀ t z.length z).getD 1 false = true := by
          simp [bh08CircuitFn, hm_eq, hm0, hact]
        by_cases hfn0 : (bh08CircuitFn m₀ t z.length z).getD 0 false = true
        · rw [haccept_one_of_left z hfn0]; norm_num
        · have hfn0' : (bh08CircuitFn m₀ t z.length z).getD 0 false = false :=
            Bool.eq_false_iff.mpr hfn0
          set y := encCNF (orCNF_padded m (List.ofFn vec))
          have hy_len : y.length = bh08PadLen m :=
            length_encCNF_orCNF_padded List.length_ofFn fun x hx => by
              obtain ⟨i, _, rfl⟩ := List.mem_ofFn.mp hx; exact (hvec i).2.le
          have hy_unsat : orCNF_padded m (List.ofFn vec) ∈ UNSAT :=
            (mem_UNSAT_orCNF_padded_iff List.length_ofFn).mpr fun i => by
              simp only [List.getElem_ofFn]; exact (hvec i).1
          have hy_nmem : y ∉ encCNF '' SAT := fun ⟨ψ, hψ, heq⟩ =>
            (mem_UNSAT.mp hy_unsat) (encCNF.injective heq ▸ hψ)
          obtain ⟨U_c, ⟨out_c, hout_c, hdec_c, hwf_c⟩, hU_true⟩ := hdec
          obtain ⟨U, ⟨out, hout, hdecU, hwfU⟩, h1, h2⟩ := hPcons y
          have hy_t : t y.length = t (bh08PadLen m) := congrArg t hy_len
          have hUW : U.1 ≤ max 2 (bh08PadLen m + t (bh08PadLen m)) :=
            (le_length_of_decodeQuantumCircuit? hdecU).1.trans
              ((length_mem_condUniversalTMRunFor_le hout).trans
                (by rw [hy_t]; exact (Nat.le_add_left _ _).trans (le_max_right 2 _)))
          have hUK : U.2.length ≤ t (bh08PadLen m) :=
            (le_length_of_decodeQuantumCircuit? hdecU).2.trans
              ((length_mem_condUniversalTMRunFor_le hout).trans hy_t.le)
          have hU_eq_U' : parseSimCircuit P y (t (bh08PadLen m)) (max 2 (bh08PadLen m))
              (max 2 (bh08PadLen m + t (bh08PadLen m))) (t (bh08PadLen m)) = U :=
            parseSimCircuit_eq_of_generates (by rw [← hy_len]; exact ⟨out, hout, hdecU, hwfU⟩)
              hUW hUK
          have hUWc : U_c.1 ≤ max 2 (bh08PadLen m + t (bh08PadLen m)) :=
            (le_length_of_decodeQuantumCircuit? hdec_c).1.trans
              ((length_mem_condUniversalTMRunFor_le hout_c).trans
                (by rw [hy_t]; exact (Nat.le_add_left _ _).trans (le_max_right 2 _)))
          have hUKc : U_c.2.length ≤ t (bh08PadLen m) :=
            (le_length_of_decodeQuantumCircuit? hdec_c).2.trans
              ((length_mem_condUniversalTMRunFor_le hout_c).trans hy_t.le)
          have hUc_eq : parseSimCircuit P y (t (bh08PadLen m)) (max 2 (bh08PadLen m))
              (max 2 (bh08PadLen m + t (bh08PadLen m))) (t (bh08PadLen m)) = U_c :=
            parseSimCircuit_eq_of_generates
              (by rw [← hy_len]; exact ⟨out_c, hout_c, hdec_c, hwf_c⟩) hUWc hUKc
          have hU_conf : 1 / 2 + δ₀ ≤ U.qubitProb y 0 true := by
            rw [← hU_eq_U', hUc_eq]; exact hU_true.le
          have hU_ans : 1 / 2 + δ₀ ≤ U.qubitProb y 1 false := by
            have hc := h2 (by rwa [← hU_eq_U', hUc_eq])
            simp [charBit_eq, hy_nmem] at hc; simpa using hc.le
          have hP_acc_eq : bh08SlotProg z (bhM z.length) (bh08WitI z (bhM z.length))
              (bh08SlotLen z (bhM z.length) (bh08WitI z (bhM z.length))) = P := by
            dsimp only [bhM]; rw [hm_eq, hi_eq, hslotLen_eq, hslotProg_eq]
          have hy_acc_eq : encCNF (bh08BranchOrCNF z (bhM z.length)) = y := by
            dsimp only [bhM]; rw [hm_eq, horCNF_eq]
          have hpad_acc : padM z.length = bh08PadLen m := by dsimp [padM, bhM]; rw [hm_eq]
          have hK_acc : bhK z.length = t (bh08PadLen m) := by dsimp [bhK, padM, bhM]; rw [hm_eq]
          have hW_acc : bhW z.length = max 2 (bh08PadLen m + t (bh08PadLen m)) := by
            dsimp [bhW, padM, bhK, bhM]; rw [hm_eq]
          have hW0_acc : bhW0 z.length = simQueryWidth
              (max 2 (bh08PadLen m + t (bh08PadLen m))) (t (bh08PadLen m)) r₀ := by
            dsimp [bhW0]; rw [hW_acc, hK_acc]
          have hU2 : 2 ≤ U.1 := (le_max_left 2 y.length).trans hwfU.2.1
          have hyU : y.length ≤ U.1 := (le_max_right 2 y.length).trans hwfU.2.1
          have hp_prob := hconf_and_ans_prob z true false (1 - (1 - 2 * δ₀ ^ 2) ^ r₀)
            (1 - (1 - 2 * δ₀ ^ 2) ^ r₀) (by linarith) (by linarith)
            (by rw [ite_eq_left rfl, hsimInp_eq z, hP_acc_eq, hy_acc_eq, hpad_acc, hK_acc,
                  hW_acc, hW0_acc, hU_eq_U']
                exact one_sub_le_acceptProb_simConfCodes hwfU hUW hUK hyU hδ0 hδ1 hU_conf)
            (by rw [ite_eq_right Bool.false_ne_true, hsimInp_eq z, hP_acc_eq, hy_acc_eq,
                  hpad_acc, hK_acc, hW_acc, hW0_acc, hU_eq_U']
                have hans := acceptProb_simAnsCodes_le (r := r₀) hwfU hUW hUK hU2 hyU hδ0 hδ1 hU_ans
                linarith)
          set ψ := Circuit.eval (Circuit.ofCodes (totalW z.length)
            (preCodes z.length ++ confCodes z.length ++ ansCodes z.length))
            (ket (inputState (totalW z.length) z))
          have hco : confOff z.length < totalW z.length := by
            dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega
          have han : ansOff z.length < totalW z.length := by
            dsimp [totalW, resBit, branchRes, tmp1]; omega
          have hsub_fin : measureProb ψ (univ.filter fun Z =>
              Z ⟨confOff z.length, hco⟩ = true ∧ Z ⟨ansOff z.length, han⟩ = false) ≤
              V.acceptProb z := by
            rw [haccept_eq z]; unfold measureProb; rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_le_sum fun Y _ => ?_
            by_cases hnz : ψ.ofLp Y = 0
            · dsimp only [ψ] at hnz ⊢; simp only [List.append_assoc] at hnz ⊢; simp [hnz]
            · by_cases hm : Y ⟨confOff z.length, hco⟩ = true ∧ Y ⟨ansOff z.length, han⟩ = false
              · obtain ⟨_, hYA, ht1, hb1, hr1⟩ := hsupport_inv z Y hnz
                have ha : classicalRun (finCodes z.length) Y ∈ accepting (totalW z.length) := by
                  rw [hfin_eval z.length Y ht1 hb1 hr1, hYA, hfn1, hm.1, hm.2]; simp
                simp only [hm, ↓reduceIte, ha]; dsimp only [ψ]; exact le_rfl
              · simp only [hm, ↓reduceIte]; split_ifs <;> positivity
          exact (by nlinarith only [herr_le] : (2 : ℝ) / 3 ≤ _).trans (hp_prob.trans hsub_fin)
  · set z := encCNF φ ++ adv m ++ w
    have hzlen : z.length = bh08TotalLen m := hm_total w hw
    have hm_eq : bh08MOfTotal z.length = m := hzlen ▸ bh08MOfTotal_eq m
    by_cases hm0 : m < m₀
    · have htake : z.take m = encCNF φ := htake_z _
      have hfn0 : (bh08CircuitFn m₀ t z.length z).getD 0 false = false := by
        simp [bh08CircuitFn, bh08Table, hm_eq, hm0, htake, hφ]
      have hfn1 : (bh08CircuitFn m₀ t z.length z).getD 1 false = false := by
        simp [bh08CircuitFn, hm_eq, hm0]
      rw [haccept_zero_of_false z hfn0 hfn1]; norm_num
    · have hm_ge : m₀ ≤ m := Nat.le_of_not_lt hm0
      have hfn0 : (bh08CircuitFn m₀ t z.length z).getD 0 false = false := by
        dsimp [bh08CircuitFn]
        rw [hm_eq, decide_eq_false hm0, ite_eq_right Bool.false_ne_true]
        by_cases hfl : bh08LeftFlag z m = true
        · rw [bh08LeftFlag_eq] at hfl; dsimp only [z, adv] at hfl
          rw [dite_eq_left hm_ge, List.append_assoc, List.getD_append_right _ _ _ _ (by simp [m]),
            show m - (encCNF φ).length = 0 by dsimp only [m]; omega] at hfl
          cases hL : leftoverFn m hm_ge with
          | none => simp [bh08EncodeAdv_eq, hL] at hfl
          | some ψ =>
            have hψ_spec := hleftFn_spec m hm_ge ψ hL
            have hword : bh08LeftWord z m = encCNF ψ := by
              rw [bh08LeftWord_eq]
              rw [show z = encCNF φ ++ adv m ++ w from rfl, hadv_drop 1]
              dsimp only [adv]; rw [dite_eq_left hm_ge]
              simp only [bh08EncodeAdv_eq, hL, List.drop_one, List.append_assoc, List.cons_append,
                List.tail_cons]
              rw [List.take_append_of_le_length hψ_spec.2.symm.le,
                show m = (encCNF ψ).length from hψ_spec.2.symm, List.take_length]
            have htake : z.take m = encCNF φ := htake_z _
            have hneq : encCNF ψ ≠ encCNF φ := fun h => hφ (encCNF.injective h ▸ hψ_spec.1)
            simp [hword, htake, hneq]
        · simp [Bool.eq_false_iff.mpr hfl]
      by_cases hact : bh08BranchActive z m = true
      · have hfn1 : (bh08CircuitFn m₀ t z.length z).getD 1 false = true := by
          dsimp only [bh08CircuitFn]
          rw [hm_eq, decide_eq_false hm0, ite_eq_right Bool.false_ne_true, hact]; rfl
        rw [bh08BranchActive_eq] at hact
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
        obtain ⟨⟨⟨hi_le, hPlen_le, hj_lt⟩, hchunks⟩, hchunk_j⟩ := hact
        set i := bh08WitI z m
        set j := bh08WitJ z m
        set P_len := bh08SlotLen z m i
        set P := bh08SlotProg z m i P_len
        set y := encCNF (bh08BranchOrCNF z m)
        have hi_le' : i ≤ m := hi_le
        have hPlen_le' : P_len ≤ m := hPlen_le
        have hj_lt' : j < m := hj_lt
        have hadv_len : (adv m).length = bh08QVal m := by simpa [bh08Q_eval] using hAdvLen m
        have hi_slot2_le : (1 + m) + i * (2 * m + 1) + (m + 1) ≤ (adv m).length := by
          rw [hadv_len, bh08QVal_eq]
          have hm2 : (1 + m) + m * (2 * m + 1) + (m + 1) ≤ 2 * m ^ 2 + 4 * m + 2 := by
            have : m * (2 * m + 1) = 2 * m ^ 2 + m := by ring
            omega
          exact (Nat.add_le_add_right
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi_le') _) _).trans hm2
        have hi_slot_le : (1 + m) + i * (2 * m + 1) ≤ (adv m).length :=
          (Nat.le_add_right _ _).trans hi_slot2_le
        have hi_lt_list : i < (progsFn m hm_ge).length := by
          by_contra hi_ge
          have hslot_none : P_len = m + 1 := by
            dsimp only [P_len]; rw [bh08SlotLen_eq]
            rw [show m + (1 + m) + i * (2 * m + 1) = m + ((1 + m) + i * (2 * m + 1)) by ring,
              show z = encCNF φ ++ adv m ++ w from rfl, hadv_drop,
              List.drop_append_of_le_length hi_slot_le]
            dsimp [adv]; rw [dite_eq_left hm_ge]
            rw [bh08_adv_drop_slot hi_le' (fun Q hQ => (hprogsFn_spec m hm_ge Q hQ).1)
              (fun ψ hL => (hleftFn_spec m hm_ge ψ hL).2.le),
              List.getElem?_eq_none (not_lt.mp hi_ge)]
            simp [bh08SlotBits_none]
          omega
        have hP_mem : P ∈ progsFn m hm_ge := by
          have hz_eq : z =
              encCNF φ ++ bh08EncodeAdv m (progsFn m hm_ge) (leftoverFn m hm_ge) ++ w := by
            dsimp only [z, adv]; rw [dite_eq_left hm_ge]
          have hP_slot := bh08_slot_read hz_eq rfl hi_lt_list hi_le'
            (fun Q hQ => (hprogsFn_spec m hm_ge Q hQ).1)
            (fun ψ hL => (hleftFn_spec m hm_ge ψ hL).2.le)
          have hP_eq : P = (progsFn m hm_ge)[i]'hi_lt_list := by
            dsimp only [P, P_len]; exact hP_slot.2
          rw [hP_eq]; exact List.getElem_mem _
        have hP_cons := (hprogsFn_spec m hm_ge P hP_mem).2
        have hy_len : y.length = bh08PadLen m := by
          refine length_encCNF_orCNF_padded (by simp) fun c hc => ?_
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hc
          rw [bh08ChunksValid_eq, List.all_eq_true] at hchunks
          rw [decide_eq_true_eq.mp (hchunks r hr), bh08Chunk_eq]
          exact List.length_take_le _ _
        have hy_sat : bh08BranchOrCNF z m ∈ SAT := by
          refine (mem_SAT_orCNF_padded_iff (by simp)).mpr ⟨⟨j, hj_lt'⟩, ?_⟩
          simp only [List.getElem_map, List.getElem_range]
          have hdecj : cnfDecoder.decode (bh08Chunk z m j) = φ := by
            rw [bh08ChunksValid_eq, List.all_eq_true] at hchunks
            have hj_eq := decide_eq_true_eq.mp (hchunks j (List.mem_range.mpr hj_lt'))
            exact encCNF.injective (hj_eq.trans (hchunk_j.trans (htake_z _)))
          rw [hdecj]; simpa [mem_UNSAT, ← mem_SAT] using hφ
        have hy_mem : y ∈ encCNF '' SAT := ⟨_, hy_sat, rfl⟩
        obtain ⟨U, ⟨out, hout, hdecU, hwfU⟩, h1, h2⟩ := hP_cons y
        have hy_t : t y.length = t (bh08PadLen m) := congrArg t hy_len
        have hUW : U.1 ≤ max 2 (bh08PadLen m + t (bh08PadLen m)) :=
          (le_length_of_decodeQuantumCircuit? hdecU).1.trans
            ((length_mem_condUniversalTMRunFor_le hout).trans
              (by rw [hy_t]; exact (Nat.le_add_left _ _).trans (le_max_right 2 _)))
        have hUK : U.2.length ≤ t (bh08PadLen m) :=
          (le_length_of_decodeQuantumCircuit? hdecU).2.trans
            ((length_mem_condUniversalTMRunFor_le hout).trans hy_t.le)
        have hgenU : GeneratesCircuitWithinFor P y (t (bh08PadLen m)) U
            (max 2 (bh08PadLen m)) := by
          rw [← hy_len]; exact ⟨out, hout, hdecU, hwfU⟩
        have hU_eq_U' : parseSimCircuit P y (t (bh08PadLen m)) (max 2 (bh08PadLen m))
            (max 2 (bh08PadLen m + t (bh08PadLen m))) (t (bh08PadLen m)) = U :=
          parseSimCircuit_eq_of_generates hgenU hUW hUK
        have hpad_acc : padM z.length = bh08PadLen m := by dsimp [padM, bhM]; rw [hm_eq]
        have hK_acc : bhK z.length = t (bh08PadLen m) := by dsimp [bhK, padM, bhM]; rw [hm_eq]
        have hW_acc : bhW z.length = max 2 (bh08PadLen m + t (bh08PadLen m)) := by
          dsimp [bhW, padM, bhK, bhM]; rw [hm_eq]
        have hW0_acc : bhW0 z.length = simQueryWidth
            (max 2 (bh08PadLen m + t (bh08PadLen m))) (t (bh08PadLen m)) r₀ := by
          dsimp [bhW0]; rw [hW_acc, hK_acc]
        have hU2 : 2 ≤ U.1 := (le_max_left 2 y.length).trans hwfU.2.1
        have hyU : y.length ≤ U.1 := (le_max_right 2 y.length).trans hwfU.2.1
        have hP_acc_eq : bh08SlotProg z (bhM z.length) (bh08WitI z (bhM z.length))
            (bh08SlotLen z (bhM z.length) (bh08WitI z (bhM z.length))) = P := by
          dsimp only [bhM]; rw [hm_eq]
        have hy_acc_eq : encCNF (bh08BranchOrCNF z (bhM z.length)) = y := by
          dsimp only [bhM]; rw [hm_eq]
        set ψ := Circuit.eval (Circuit.ofCodes (totalW z.length)
          (preCodes z.length ++ confCodes z.length ++ ansCodes z.length))
          (ket (inputState (totalW z.length) z))
        have haccept_filter : V.acceptProb z = measureProb ψ
            (univ.filter fun Z : Fin (totalW z.length) → Bool =>
              ψ.ofLp Z ≠ 0 ∧
                classicalRun (finCodes z.length) Z ∈ accepting (totalW z.length)) := by
          rw [haccept_eq z]; unfold measureProb; rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun Y _ => ?_
          by_cases hnz : ψ.ofLp Y = 0
          · dsimp only [ψ] at hnz ⊢; simp only [List.append_assoc] at hnz ⊢; simp [hnz]
          · simp only [hnz, ne_eq, not_false_eq_true, true_and]; rfl
        have hmp_union : ∀ {A B : Finset (Fin (totalW z.length) → Bool)},
            Disjoint A B → measureProb ψ (A ∪ B) = measureProb ψ A + measureProb ψ B :=
          fun h => by dsimp only [measureProb]; exact Finset.sum_union h
        have hbound_by_disj : ∀ (Sbad : Finset (Fin (totalW z.length) → Bool)),
            (∀ Y ∈ Sbad, ψ.ofLp Y ≠ 0 →
              classicalRun (finCodes z.length) Y ∉ accepting (totalW z.length)) →
            1 - (1 - 2 * δ₀ ^ 2) ^ r₀ ≤ measureProb ψ Sbad →
            V.acceptProb z ≤ (1 : ℝ) / 3 := fun Sbad hbad_not_acc hSbad => by
          have hdisj_bad : Disjoint (univ.filter fun Z : Fin (totalW z.length) → Bool =>
                ψ.ofLp Z ≠ 0 ∧ classicalRun (finCodes z.length) Z ∈ accepting (totalW z.length))
              Sbad := Finset.disjoint_left.mpr fun Y hY1 hY2 =>
            let ⟨hYnz, hYacc⟩ := (Finset.mem_filter.mp hY1).2; hbad_not_acc Y hY2 hYnz hYacc
          have hsum_le1 : V.acceptProb z + measureProb ψ Sbad ≤ 1 := by
            rw [haccept_filter, ← hnorm_ψ z, ← hmp_union hdisj_bad]
            exact measureProb_mono _ (Finset.subset_univ _)
          linarith only [hsum_le1, hSbad, herr_le]
        let simZ : List Bool := List.ofFn fun idx : Fin (bhBase z.length) =>
          (bh08CircuitFn m₀ t z.length z).getD (2 + idx.1) false
        let pC := acceptProb (bhW0 z.length) (simConfCodes (bhW z.length) (bhK z.length) r₀) simZ
        let pA := acceptProb (bhW0 z.length) (simAnsCodes (bhW z.length) (bhK z.length) r₀) simZ
        have hco : confOff z.length < totalW z.length := by
          dsimp [totalW, resBit, branchRes, tmp1, ansOff]; omega
        have han : ansOff z.length < totalW z.length := by
          dsimp [totalW, resBit, branchRes, tmp1]; omega
        rcases h1 with hconfT | hconfF
        · have hansT : 1 / 2 + δ₀ ≤ U.qubitProb y 1 true := by
            have hc := h2 hconfT; simp [charBit_eq, hy_mem] at hc; simpa using hc.le
          have hans_prob : 1 - (1 - 2 * δ₀ ^ 2) ^ r₀ ≤ pA := by
            dsimp only [pA]; change 1 - _ ≤ acceptProb _ _ (List.ofFn fun idx => _)
            rw [hsimInp_eq z, hP_acc_eq, hy_acc_eq, hpad_acc, hK_acc, hW_acc, hW0_acc, hU_eq_U']
            exact one_sub_le_acceptProb_simAnsCodes hwfU hUW hUK hU2 hyU hδ0 hδ1 hansT
          have hgood1 := hconf_and_ans_prob z true true pC (1 - (1 - 2 * δ₀ ^ 2) ^ r₀)
            (acceptProb_nonneg _ _ _) (by linarith) le_rfl
            (by rw [ite_eq_left rfl]; exact hans_prob)
          have hgood2 := hconf_and_ans_prob z false true (1 - pC) (1 - (1 - 2 * δ₀ ^ 2) ^ r₀)
            (sub_nonneg.mpr (acceptProb_le_one _ _ _)) (by linarith) le_rfl
            (by rw [ite_eq_left rfl]; exact hans_prob)
          set Sbad : Finset (Fin (totalW z.length) → Bool) :=
            univ.filter fun Z => Z ⟨ansOff z.length, han⟩ = true
          have hdisj : Disjoint (univ.filter fun Z : Fin (totalW z.length) → Bool =>
              Z ⟨confOff z.length, hco⟩ = true ∧ Z ⟨ansOff z.length, han⟩ = true)
              (univ.filter fun Z : Fin (totalW z.length) → Bool =>
                Z ⟨confOff z.length, hco⟩ = false ∧ Z ⟨ansOff z.length, han⟩ = true) :=
            Finset.disjoint_filter.mpr fun _ _ ha hb => Bool.false_ne_true (hb.1.symm.trans ha.1)
          have hSbad_eq : Sbad = (univ.filter fun Z => Z ⟨confOff z.length, hco⟩ = true ∧
              Z ⟨ansOff z.length, han⟩ = true) ∪ (univ.filter fun Z =>
              Z ⟨confOff z.length, hco⟩ = false ∧ Z ⟨ansOff z.length, han⟩ = true) := by
            ext Z; simp [Sbad]; cases Z ⟨confOff z.length, hco⟩ <;> simp
          exact hbound_by_disj Sbad (fun Y hY hnz hacc => by
            have hYA_true : Y ⟨ansOff z.length, han⟩ = true := (Finset.mem_filter.mp hY).2
            obtain ⟨hYL, _, ht1, hb1, hr1⟩ := hsupport_inv z Y hnz
            have hfin := (hfin_eval z.length Y ht1 hb1 hr1).mp hacc
            rw [hYL, hfn0, hYA_true] at hfin; simp at hfin)
            (by rw [hSbad_eq, hmp_union hdisj]; linarith)
        · have hconf_le : pC ≤ (1 - 2 * δ₀ ^ 2) ^ r₀ := by
            dsimp only [pC]; change acceptProb _ _ (List.ofFn fun idx => _) ≤ _
            rw [hsimInp_eq z, hP_acc_eq, hy_acc_eq, hpad_acc, hK_acc, hW_acc, hW0_acc, hU_eq_U']
            exact acceptProb_simConfCodes_le hwfU hUW hUK hyU hδ0 hδ1 hconfF.le
          have hgood1 := hconf_and_ans_prob z false true (1 - (1 - 2 * δ₀ ^ 2) ^ r₀) pA
            (by linarith) (acceptProb_nonneg _ _ _)
            (by rw [ite_eq_right Bool.false_ne_true]; linarith) le_rfl
          have hgood2 := hconf_and_ans_prob z false false (1 - (1 - 2 * δ₀ ^ 2) ^ r₀) (1 - pA)
            (by linarith) (sub_nonneg.mpr (acceptProb_le_one _ _ _))
            (by rw [ite_eq_right Bool.false_ne_true]; linarith) le_rfl
          set Sbad : Finset (Fin (totalW z.length) → Bool) :=
            univ.filter fun Z => Z ⟨confOff z.length, hco⟩ = false
          have hdisj : Disjoint (univ.filter fun Z : Fin (totalW z.length) → Bool =>
              Z ⟨confOff z.length, hco⟩ = false ∧ Z ⟨ansOff z.length, han⟩ = true)
              (univ.filter fun Z : Fin (totalW z.length) → Bool =>
                Z ⟨confOff z.length, hco⟩ = false ∧ Z ⟨ansOff z.length, han⟩ = false) :=
            Finset.disjoint_filter.mpr fun _ _ ha hb => Bool.false_ne_true (hb.2.symm.trans ha.2)
          have hSbad_eq : Sbad = (univ.filter fun Z => Z ⟨confOff z.length, hco⟩ = false ∧
              Z ⟨ansOff z.length, han⟩ = true) ∪ (univ.filter fun Z =>
              Z ⟨confOff z.length, hco⟩ = false ∧ Z ⟨ansOff z.length, han⟩ = false) := by
            ext Z; simp [Sbad]; cases Z ⟨ansOff z.length, han⟩ <;> simp
          exact hbound_by_disj Sbad (fun Y hY hnz hacc => by
            have hYC_false : Y ⟨confOff z.length, hco⟩ = false := (Finset.mem_filter.mp hY).2
            obtain ⟨hYL, _, ht1, hb1, hr1⟩ := hsupport_inv z Y hnz
            have hfin := (hfin_eval z.length Y ht1 hb1 hr1).mp hacc
            rw [hYL, hfn0, hYC_false] at hfin; simp at hfin)
            (by rw [hSbad_eq, hmp_union hdisj]; linarith)
      · have hfn1 : (bh08CircuitFn m₀ t z.length z).getD 1 false = false := by
          dsimp only [bh08CircuitFn]
          rw [hm_eq, decide_eq_false hm0, ite_eq_right Bool.false_ne_true,
            Bool.eq_false_iff.mpr hact]; rfl
        rw [haccept_zero_of_false z hfn0 hfn1]; norm_num
end Papers.arxiv_2510_01953
