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

public import Papers.arxiv_2504_19470.LLPYOracleItem1Circuit

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible

/-!
# Exact Zero-Soundness of `llpyQMAVerifier` on `b = false` (Lemma 5.2 Item 1)

This module proves exact zero acceptance probability (`acceptProb = 0` for every quantum witness)
of `llpyQMAVerifier` whenever all Type-1 oracle queries at level `n` return `false`.

## Main results

* `Papers.arxiv_2504_19470.LLPY.llpyQMAVerifier_acceptProb_false`: exact `0` acceptance
  probability for every quantum witness when all Type-1 queries at level `n` return `false`.
-/

public section

namespace Papers.arxiv_2504_19470

namespace LLPY

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Circuits.Boolean Finset

/-- Helper: any gate in `gs` with `ph = false` that never targets qubit `q` (nor queries `q` in an
oracle call) preserves the subspace `{y | y q = false}`. -/
private theorem eval_ofOracleCodes_preserves_bit_false {W : ℕ} (U : QuantumOracle)
    (gs : List UnitaryOracleGateCode) (q : Fin W)
    (hdisj : ∀ g ∈ gs, match g with
      | .gate (ph, _, t, _) => ph = false ∧ t ≠ q.1
      | .oracle _ ctrl qs => ctrl ≠ some q.1 ∧ q.1 ∉ qs)
    {φ : Qubits W} (hφ : ∀ y : Fin W → Bool, y q = true → φ.ofLp y = 0) :
    ∀ y : Fin W → Bool, y q = true → ((ofOracleCodes W U gs).eval φ).ofLp y = 0 := by
  induction gs generalizing φ with
  | nil => simpa [ofOracleCodes_eq_filterMap] using hφ
  | cons g rest ih =>
    have hcons : ofOracleCodes W U (g :: rest) =
        ofOracleCodes W U [g] ++ ofOracleCodes W U rest :=
      List.filterMap_append (l := [g])
    rw [hcons, Circuit.eval_append]
    apply ih (fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg'))
    have hg := hdisj g List.mem_cons_self
    intro y hy
    conv_lhs => rw [← sum_smul_ket φ]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hxq : x q = true
    · rw [hφ x hxq, zero_mul]
    · have hxqf : x q = false := Bool.eq_false_iff.mpr hxq
      have hyx : y ≠ x := fun h => by rw [h, hxqf] at hy; exact Bool.noConfusion hy
      suffices ((ofOracleCodes W U [g]).eval (ket x)).ofLp y = 0 by rw [this, mul_zero]
      have hplaced (pg : PlacedGate W) (hpg : ∀ i, pg.wires i ≠ q) :
          (pg.eval (ket x)).ofLp y = 0 := by
        rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
        have hnot : ¬(∀ j, (¬∃ i, pg.wires i = j) → y j = x j) := fun hag => by
          have h1 := hag q (by rintro ⟨i, hi⟩; exact hpg i hi)
          rw [hy, hxqf] at h1; exact Bool.noConfusion h1
        rw [ite_eq_right hnot]
      cases g with
      | gate pg =>
        rcases pg with ⟨ph, isH, t, cs⟩
        obtain ⟨rfl, htg⟩ := hg
        cases isH with
        | false =>
          have hcl_eq : ofOracleCodes W U [.gate (false, false, t, cs)] =
              Circuit.ofCodes W [(false, t, cs)] :=
            ofOracleCodes_embedClassicalCodes W U [(false, t, cs)]
          rw [hcl_eq]
          by_cases hw : WellFormed W (false, t, cs)
          · have hcl : IsClassical W [(false, t, cs)] := fun c hc => by
              obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, hw⟩
            rw [Circuit.eval_ofCodes_ket hcl x, ket_apply]
            have hneq : y ≠ classicalRun [(false, t, cs)] x := fun h => by
              have hbit := congrArg (fun f : Fin W → Bool => readBit f q.1) h
              rw [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
                readBit_of_lt _ q.2, readBit_of_lt _ q.2, hxqf, hy] at hbit
              simp only [target_mk, show q.1 ≠ t from htg.symm, false_and, decide_false,
                Bool.false_and, Bool.xor_false] at hbit
              exact Bool.noConfusion hbit
            exact ite_eq_right hneq
          · have hnone : GateCode.toPlacedGate? W (false, t, cs) = none := by
              cases hopt : GateCode.toPlacedGate? W (false, t, cs) with
              | none => rfl
              | some pg' =>
                exact absurd ((GateCode.isSome_toPlacedGate?_iff).mp (by simp [hopt])) hw
            simp only [Circuit.ofCodes, List.filterMap_cons, List.filterMap_nil, hnone,
              Circuit.eval_nil, ket_apply]
            exact ite_eq_right hyx
        | true =>
          cases cs with
          | nil =>
            by_cases ht : t < W
            · have hH : GateCode.toPlacedGate? W (true, t, []) =
                  some ⟨1, Gate.hadamard, ⟨![⟨t, ht⟩], fun i j _ => Subsingleton.elim i j⟩⟩ := by
                simp [GateCode.toPlacedGate?, ht]
              simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_gate,
                    PhaseGateCode.toPlacedGate?,
                      hH,
                Circuit.eval_cons, Circuit.eval_nil]
              exact hplaced _ fun i => by
                fin_cases i; intro h; exact htg (congrArg Fin.val h)
            · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_gate,
                    PhaseGateCode.toPlacedGate?,
                GateCode.toPlacedGate?, ht, ↓reduceDIte, Circuit.eval_nil, ket_apply]
              exact ite_eq_right hyx
          | cons c cs' =>
            simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
              UnitaryOracleGateCode.toPlacedGate?_gate,
                  PhaseGateCode.toPlacedGate?,
              GateCode.toPlacedGate?, Circuit.eval_nil, ket_apply]
            exact ite_eq_right hyx
      | oracle kind ctrl qs =>
        cases ctrl with
        | none =>
          by_cases hw : qs.Nodup ∧ ∀ i ∈ qs, i < W
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                  dite_eq_left hw,
                    Circuit.eval_cons,
              Circuit.eval_nil]
            exact hplaced _ fun i h => by
              have hmem : qs[i.1] ∈ qs := List.getElem_mem i.2
              have hval : qs[i.1] = q.1 := congrArg Fin.val h
              exact hg.2 (hval ▸ hmem)
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_oracle_none,
                  dite_eq_right hw,
                    Circuit.eval_nil, ket_apply]
            exact ite_eq_right hyx
        | some c =>
          by_cases hw : (c :: qs).Nodup ∧ ∀ i ∈ c :: qs, i < W
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                  UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left hw,
                    Circuit.eval_cons,
              Circuit.eval_nil]
            exact hplaced _ fun i h => by
              cases i using Fin.cases with
              | zero =>
                have : c = q.1 := congrArg Fin.val h
                exact hg.1 (congrArg some this)
              | succ i' =>
                have hmem : qs[i'.1] ∈ qs := List.getElem_mem i'.2
                have hval : qs[i'.1] = q.1 := congrArg Fin.val h
                exact hg.2 (hval ▸ hmem)
          · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                  UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_right hw,
                    Circuit.eval_nil, ket_apply]
            exact ite_eq_right hyx

private theorem llpyPreGates_disjoint_outPos (n : ℕ) :
    let preGates := llpyStep1LoadR n ++ llpyStep2Grover n ++ llpyStepHadE n ++
      llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n
    ∀ g ∈ preGates, match g with
      | .gate (ph, _, t, _) => ph = false ∧ t ≠ llpyOutPos n
      | .oracle _ ctrl qs => ctrl ≠ some (llpyOutPos n) ∧ llpyOutPos n ∉ qs := by
  intro preGates g hg
  set N := llpyWordBits n
  have hpos :
      llpyEPos n = n ∧ llpyRPos n = n + N ∧ llpyHdrPos n = n + N + n ∧
      llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      llpyOutPos n = llpyCPos n + N ∧ llpyScrPos n = llpyOutPos n + 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [preGates, List.mem_append] at hg
  rcases hg with (((((hg | hg) | hg) | hg) | hg) | hg) | hg
  · simp only [llpyStep1LoadR_eq] at hg
    obtain ⟨j, hj, hg⟩ := List.mem_flatMap.mp hg
    rw [List.mem_range] at hj
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
      rw [List.mem_range] at hk
      split_ifs at hc
      · obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by omega⟩
      · simp at hc
    · simp only [oracleKickbackCodes_eq] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact ⟨rfl, by omega⟩
      · refine ⟨by simp; omega, ?_⟩
        intro hm; obtain ⟨k, hk, heq⟩ := List.mem_map.mp hm
        rw [List.mem_range] at hk; omega
      · exact ⟨rfl, by omega⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
      obtain ⟨k, hk, hc⟩ := List.mem_flatMap.mp hc
      rw [List.mem_range] at hk
      split_ifs at hc
      · obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by omega⟩
      · simp at hc
  · simp only [llpyStep2Grover_eq] at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
    · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      rw [List.mem_range] at hi
      have hbi : i * llpyBlockBits n + llpyBlockBits n ≤ N := by
        have : i + 1 ≤ n := hi; unfold N; simp only [llpyWordBits_eq]; nlinarith
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
          or_false] at hc
        rcases hc with ((((hc | (rfl | hc)) | rfl) | (rfl | hc)) | hc)
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
        · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
  · simp only [llpyStep4PrepDual_eq] at hg
    split_ifs at hg with hn0
    · simp at hg
    · have hspec := llpyDualGenRref_spec (by omega : 1 ≤ n)
      simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hg
        have hpN := hspec.2.2.2.1 p hp; exact ⟨rfl, by omega⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨col, hcol, hc⟩ := List.mem_flatMap.mp hc
        rw [List.mem_range] at hcol
        split_ifs at hc
        · obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by omega⟩
        · simp at hc
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
    · simp only [bitVecGadgetCodes_eq] at hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
      · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
        rw [List.mem_range] at hj
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hc
        rcases hc with (((rfl | hc) | rfl) | hc) | rfl
        · exact ⟨rfl, by omega⟩
        · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
          exact ⟨rfl, by dsimp only [GateCode.shift]; omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
          exact ⟨rfl, by dsimp only [GateCode.shift]; omega⟩
        · exact ⟨rfl, by omega⟩
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hk; exact ⟨rfl, by omega⟩

private theorem llpyMidGates_disjoint_hdrPos (n : ℕ) :
    let midGates := llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
      llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n
    ∀ k < n + 2, ∀ g ∈ midGates, match g with
      | .gate (ph, _, t, _) => ph = false ∧ t ≠ llpyHdrPos n + k
      | .oracle _ ctrl qs => ctrl ≠ some (llpyHdrPos n + k) ∧ llpyHdrPos n + k ∉ qs := by
  intro midGates k hk g hg
  set N := llpyWordBits n
  have hpos :
      llpyEPos n = n ∧ llpyRPos n = n + N ∧ llpyHdrPos n = n + N + n ∧
      llpyDiffPos n = llpyHdrPos n + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      llpyOutPos n = llpyCPos n + N ∧ llpyScrPos n = llpyOutPos n + 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [midGates, List.mem_append] at hg
  rcases hg with ((((hg | hg) | hg) | hg) | hg) | hg
  · simp only [llpyStep2Grover_eq] at hg
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with ((rfl | rfl) | hg) | (rfl | rfl)
    · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
    · obtain ⟨i, hi, hg⟩ := List.mem_flatMap.mp hg
      rw [List.mem_range] at hi
      have hbi : i * llpyBlockBits n + llpyBlockBits n ≤ N := by
        have : i + 1 ≤ n := hi; unfold N; simp only [llpyWordBits_eq]; nlinarith
      simp only [List.mem_append] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        simp only [List.mem_append, List.mem_cons, List.mem_reverse, List.not_mem_nil,
          or_false] at hc
        rcases hc with ((((hc | (rfl | hc)) | rfl) | (rfl | hc)) | hc)
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc
          rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
    · exact ⟨rfl, by omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
  · simp only [llpyStep4PrepDual_eq] at hg
    split_ifs at hg with hn0
    · simp at hg
    · simp only [List.mem_append] at hg
      rcases hg with hg | hg
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hg; exact ⟨rfl, by omega⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
        obtain ⟨r, _, hc⟩ := List.mem_flatMap.mp hc
        obtain ⟨col, _, hc⟩ := List.mem_flatMap.mp hc
        split_ifs at hc
        · obtain rfl := List.mem_singleton.mp hc; exact ⟨rfl, by omega⟩
        · simp at hc
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hg
    simp only [List.mem_append] at hc
    rcases hc with (((hc | hc) | hc) | hc) | hc
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
    · simp only [bitVecGadgetCodes_eq] at hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
      · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
        rw [List.mem_range] at hj
        simp only [List.mem_append, List.mem_singleton, List.mem_reverse] at hc
        rcases hc with (((rfl | hc) | rfl) | hc) | rfl
        · exact ⟨rfl, by omega⟩
        · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
          exact ⟨rfl, by dsimp only [GateCode.shift]; omega⟩
        · exact ⟨rfl, by omega⟩
        · obtain ⟨g', _, rfl⟩ := List.mem_map.mp hc; rcases g' with ⟨_, _, _⟩
          exact ⟨rfl, by dsimp only [GateCode.shift]; omega⟩
        · exact ⟨rfl, by omega⟩
      · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc; exact ⟨rfl, by omega⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; rw [List.mem_range] at hj; exact ⟨rfl, by omega⟩

private theorem eval_llpyStep1LoadR_preserves_hdr_zero (O : ClassicalOracle) (n : ℕ)
    (φ : Qubits (llpyVerifierWidth n))
    (hφ : ∀ y : Fin (llpyVerifierWidth n) → Bool,
      (∃ k < n + 2, readBit y (llpyHdrPos n + k) = true) → φ.ofLp y = 0) :
    ∀ y : Fin (llpyVerifierWidth n) → Bool,
      (∃ k < n + 2, readBit y (llpyHdrPos n + k) = true) →
        ((ofOracleCodes (llpyVerifierWidth n) (classicalPhaseOracle O)
          (llpyStep1LoadR n)).eval φ).ofLp y = 0 := by
  let W := llpyVerifierWidth n
  let hP := llpyHdrPos n
  have hpos :
      llpyRPos n = n + llpyWordBits n ∧ hP = llpyRPos n + n ∧
      llpyDiffPos n = hP + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + llpyWordBits n) ∧
      llpyOutPos n = llpyCPos n + llpyWordBits n ∧
      llpyScrPos n = llpyOutPos n + 1 ∧
      W = llpyScrPos n + (n + 1 + 2 * llpyWordBits n + (llpyDecCode n).1.length + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let iter (j : ℕ) : List UnitaryOracleGateCode :=
    let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
      if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []
    embedClassicalCodes setH ++
      oracleKickbackCodes (llpyRPos n + j) ((List.range (n + 1)).map fun k => hP + k) ++
      embedClassicalCodes setH
  have hiter_ket (j : ℕ) (hj : j < n) (z : Fin W → Bool)
      (hz_hdr : ∀ k < n + 2, readBit z (hP + k) = false) :
      ∀ y : Fin W → Bool, (∃ k < n + 2, readBit y (hP + k) = true) →
        ((ofOracleCodes W (classicalPhaseOracle O) (iter j)).eval (ket z)).ofLp y = 0 := by
    let setH : List GateCode := (List.range (n + 1)).flatMap fun k =>
      if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []
    have hsetH_cl : IsClassical W setH := IsClassical.flatMap fun k hk => by
      rw [List.mem_range] at hk
      split_ifs
      · intro c hc; obtain rfl := List.mem_singleton.mp hc
        exact ⟨rfl, by simp [WellFormed]; omega⟩
      · intro c hc; simp at hc
    have hsetH_run (Z : Fin W → Bool) (p : ℕ) :
        readBit (classicalRun setH Z) p =
          if hP ≤ p ∧ p < hP + (n + 1) ∧ p ≠ hP ∧ p ≠ hP + j + 1 then !readBit Z p
          else readBit Z p := by
      have hread : ∀ g ∈ setH, ∀ g' ∈ setH, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
        obtain ⟨k, _, hc⟩ := List.mem_flatMap.mp hg'
        split_ifs at hc
        · obtain rfl := List.mem_singleton.mp hc; simp
        · simp at hc
      rw [readBit_classicalRun_of_forall_notMem hsetH_cl hread]
      have hfl : ∀ (m : ℕ) (acc : Bool),
          ((List.range m).flatMap fun k =>
            if k ≠ 0 ∧ k ≠ j + 1 then [(false, hP + k, [])] else []).foldl
              (fun b g => b ^^ (decide (p = g.2.1) && g.2.2.all (readBit Z))) acc =
            if hP ≤ p ∧ p < hP + m ∧ p ≠ hP ∧ p ≠ hP + j + 1 then !acc else acc := by
        intro m
        induction m with
        | zero =>
          intro acc
          simp only [List.range_zero, List.flatMap_nil, List.foldl_nil, add_zero,
            show ¬(hP ≤ p ∧ p < hP ∧ p ≠ hP ∧ p ≠ hP + j + 1) by omega, ↓reduceIte]
        | succ m ih =>
          intro acc
          rw [List.range_succ, List.flatMap_append, List.foldl_append, ih]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          by_cases hmcond : m ≠ 0 ∧ m ≠ j + 1
          · rw [ite_eq_left hmcond]
            simp only [List.foldl_cons, List.foldl_nil, List.all_nil, Bool.and_true]
            by_cases hprev : hP ≤ p ∧ p < hP + m ∧ p ≠ hP ∧ p ≠ hP + j + 1
            · rw [ite_eq_left hprev, decide_eq_false (by omega : p ≠ hP + m), Bool.xor_false,
                ite_eq_left (by omega)]
            · rw [ite_eq_right hprev]
              by_cases hpm : p = hP + m
              · subst hpm
                rw [decide_eq_true rfl, Bool.xor_true, ite_eq_left (by omega)]
              · rw [decide_eq_false hpm, Bool.xor_false, ite_eq_right (by omega)]
          · rw [ite_eq_right hmcond, List.foldl_nil]
            by_cases hprev : hP ≤ p ∧ p < hP + m ∧ p ≠ hP ∧ p ≠ hP + j + 1
            · rw [ite_eq_left hprev, ite_eq_left (by omega)]
            · rw [ite_eq_right hprev, ite_eq_right (by omega)]
      exact hfl (n + 1) (readBit Z p)
    have hkick_only (Z : Fin W → Bool) :
        ∃ c0 c1 : ℂ,
          (ofOracleCodes W (classicalPhaseOracle O)
            (oracleKickbackCodes (llpyRPos n + j)
              ((List.range (n + 1)).map fun k => hP + k))).eval (ket Z) =
          c0 • ket (Function.update Z ⟨llpyRPos n + j, by omega⟩ false) +
          c1 • ket (Function.update Z ⟨llpyRPos n + j, by omega⟩ true) := by
      let a := llpyRPos n + j
      have ha_lt : a < W := by omega
      let aFin : Fin W := ⟨a, ha_lt⟩
      let qs1 : List ℕ := (List.range (n + 1)).map fun k => hP + k
      let φk := (ofOracleCodes W (classicalPhaseOracle O) (oracleKickbackCodes a qs1)).eval (ket Z)
      refine ⟨φk.ofLp (Function.update Z aFin false), φk.ofLp (Function.update Z aFin true), ?_⟩
      have hsupp : ∀ w : Fin W → Bool, (∃ q : Fin W, q ≠ aFin ∧ w q ≠ Z q) → φk.ofLp w = 0 := by
        intro w ⟨q, hqa, hne⟩
        have hstep_pres (g : UnitaryOracleGateCode)
            (hg : g = .gate (false, true, a, []) ∨ g = .oracle .fwd (some a) qs1)
            (ψ' : Qubits W) (hψ : ∀ u, u q ≠ Z q → ψ'.ofLp u = 0) :
            ∀ u, u q ≠ Z q →
              ((ofOracleCodes W (classicalPhaseOracle O) [g]).eval ψ').ofLp u = 0 := by
          intro u hu
          conv_lhs => rw [← sum_smul_ket ψ']
          simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero fun v _ => ?_
          by_cases hv : v q ≠ Z q
          · rw [hψ v hv, zero_mul]
          · push Not at hv
            have huv : u q ≠ v q := by rw [hv]; exact hu
            have huv_ne : u ≠ v := fun h => huv (congrFun h q)
            suffices ((ofOracleCodes W (classicalPhaseOracle O) [g]).eval (ket v)).ofLp u = 0 by
              rw [this, mul_zero]
            rcases hg with rfl | rfl
            · have hH : GateCode.toPlacedGate? W (true, a, []) =
                  some ⟨1, Gate.hadamard, ⟨![aFin], fun i j _ => Subsingleton.elim i j⟩⟩ := by
                simp [GateCode.toPlacedGate?, ha_lt, aFin]
              simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                UnitaryOracleGateCode.toPlacedGate?_gate,
                    PhaseGateCode.toPlacedGate?,
                      hH,
                Circuit.eval_cons, Circuit.eval_nil]
              rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
              have hnot : ¬(∀ j, (¬∃ i, (⟨![aFin], fun i j _ => Subsingleton.elim i j⟩ :
                  Fin 1 ↪ Fin W) i = j) → u j = v j) := fun hag =>
                huv (hag q (by rintro ⟨i, hi⟩; fin_cases i; exact hqa hi.symm))
              rw [ite_eq_right hnot]
            · by_cases hw : (a :: qs1).Nodup ∧ ∀ i ∈ a :: qs1, i < W
              · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                      UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_left hw,
                        Circuit.eval_cons,
                  Circuit.eval_nil, OracleOpKind.apply_fwd]
                rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
                dsimp only
                split_ifs with hag
                · have hne' : u ∘ UnitaryOracleGateCode.wireEmb (a :: qs1) hw.1 hw.2 ≠
                      v ∘ UnitaryOracleGateCode.wireEmb (a :: qs1) hw.1 hw.2 := fun h =>
                    huv_ne (funext fun j => by
                      by_cases hj : ∃ i, UnitaryOracleGateCode.wireEmb (a :: qs1) hw.1 hw.2 i = j
                      · obtain ⟨i, rfl⟩ := hj; exact congrFun h i
                      · exact hag j hj)
                  exact (controlledGate_classicalPhaseOracle O qs1.length _ _).trans
                    (ite_eq_right hne')
                · rfl
              · simp only [ofOracleCodes_eq_filterMap, List.filterMap_cons, List.filterMap_nil,
                      UnitaryOracleGateCode.toPlacedGate?_oracle_some, dite_eq_right hw]
                rw [Circuit.eval_nil, ket_apply, ite_eq_right huv_ne]
        have h0 : ∀ u, u q ≠ Z q → (ket Z).ofLp u = 0 := fun u hu => by
          rw [ket_apply, ite_eq_right (fun h => hu (congrFun h q))]
        have hsplit' : oracleKickbackCodes a qs1 =
            [.gate (false, true, a, [])] ++ [.oracle .fwd (some a) qs1] ++
            [.gate (false, true, a, [])] := rfl
        change ((ofOracleCodes W (classicalPhaseOracle O) (oracleKickbackCodes a qs1)).eval
          (ket Z)).ofLp w = 0
        rw [hsplit', ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append,
          Circuit.eval_append]
        exact hstep_pres _ (Or.inl rfl) _
          (hstep_pres _ (Or.inr rfl) _ (hstep_pres _ (Or.inl rfl) _ h0)) w hne
      ext w
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        ket_apply]
      by_cases hall : ∀ q : Fin W, q ≠ aFin → w q = Z q
      · cases hwa : w aFin
        · have hw0 : w = Function.update Z aFin false := by
            funext q; by_cases hq : q = aFin
            · subst hq; simp [hwa]
            · simp [hq, hall q hq]
          have hw1 : w ≠ Function.update Z aFin true := fun h => by
            have := congrFun h aFin; simp [hwa] at this
          rw [ite_eq_left hw0, ite_eq_right hw1, mul_one, mul_zero, add_zero, hw0]
        · have hw1 : w = Function.update Z aFin true := by
            funext q; by_cases hq : q = aFin
            · subst hq; simp [hwa]
            · simp [hq, hall q hq]
          have hw0 : w ≠ Function.update Z aFin false := fun h => by
            have := congrFun h aFin; simp [hwa] at this
          rw [ite_eq_right hw0, ite_eq_left hw1, mul_zero, mul_one, zero_add, hw1]
      · push Not at hall
        have hw0 : w ≠ Function.update Z aFin false := fun h => by
          obtain ⟨q, hqa, hne⟩ := hall
          have := congrFun h q; rw [Function.update_of_ne hqa] at this; exact hne this
        have hw1 : w ≠ Function.update Z aFin true := fun h => by
          obtain ⟨q, hqa, hne⟩ := hall
          have := congrFun h q; rw [Function.update_of_ne hqa] at this; exact hne this
        rw [hsupp w hall, ite_eq_right hw0, ite_eq_right hw1, mul_zero, mul_zero, add_zero]
    intro y ⟨k, hk, hyk⟩
    obtain ⟨c0, c1, hkc⟩ := hkick_only (classicalRun setH z)
    have hev : (ofOracleCodes W (classicalPhaseOracle O) (iter j)).eval (ket z) =
        c0 • ket (classicalRun setH (Function.update (classicalRun setH z)
          ⟨llpyRPos n + j, by omega⟩ false)) +
        c1 • ket (classicalRun setH (Function.update (classicalRun setH z)
          ⟨llpyRPos n + j, by omega⟩ true)) := by
      dsimp only [iter]
      rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
        eval_embedClassicalCodes_ket _ hsetH_cl, hkc, map_add, map_smul, map_smul,
        eval_embedClassicalCodes_ket _ hsetH_cl, eval_embedClassicalCodes_ket _ hsetH_cl]
    rw [hev, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, WithLp.ofLp_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ket_apply, ket_apply]
    have hneq_b (b : Bool) : y ≠ classicalRun setH (Function.update (classicalRun setH z)
        ⟨llpyRPos n + j, by omega⟩ b) := fun heq => by
      have hbit := congrArg (fun f : Fin W → Bool => readBit f (hP + k)) heq
      rw [hsetH_run] at hbit
      have hk_lt : hP + k < W := by omega
      have hupd : readBit (Function.update (classicalRun setH z)
          ⟨llpyRPos n + j, by omega⟩ b) (hP + k) = readBit (classicalRun setH z) (hP + k) := by
        rw [readBit_of_lt _ hk_lt, readBit_of_lt _ hk_lt,
          Function.update_of_ne (fun h => by
            have := congrArg Fin.val h; dsimp only at this; omega)]
      rw [hupd, hsetH_run] at hbit
      split_ifs at hbit
      · rw [Bool.not_not, hz_hdr k hk, hyk] at hbit; exact Bool.noConfusion hbit
      · rw [hz_hdr k hk, hyk] at hbit; exact Bool.noConfusion hbit
    rw [ite_eq_right (hneq_b false), ite_eq_right (hneq_b true), mul_zero, mul_zero, add_zero]
  have hloop (m : ℕ) (hm : m ≤ n) (ψ' : Qubits W)
      (hψ : ∀ y, (∃ k < n + 2, readBit y (hP + k) = true) → ψ'.ofLp y = 0) :
      ∀ y, (∃ k < n + 2, readBit y (hP + k) = true) →
        ((ofOracleCodes W (classicalPhaseOracle O)
          ((List.range m).flatMap iter)).eval ψ').ofLp y = 0 := by
    induction m generalizing ψ' with
    | zero => simpa [ofOracleCodes_eq_filterMap] using hψ
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, ofOracleCodes_append, Circuit.eval_append]
      intro y hy
      set ψ1 := (ofOracleCodes W (classicalPhaseOracle O) ((List.range m).flatMap iter)).eval ψ'
      have hψ1 : ∀ z, (∃ k < n + 2, readBit z (hP + k) = true) → ψ1.ofLp z = 0 :=
        ih (by omega) ψ' hψ
      conv_lhs => rw [← sum_smul_ket ψ1]
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : ∃ k < n + 2, readBit z (hP + k) = true
      · rw [hψ1 z hz, zero_mul]
      · have hzf : ∀ k < n + 2, readBit z (hP + k) = false := fun k hk =>
          Bool.eq_false_iff.mpr fun ht => hz ⟨k, hk, ht⟩
        rw [hiter_ket m (by omega) z hzf y hy, mul_zero]
  exact hloop n le_rfl φ hφ

/-- **Exact zero soundness (`b = false`)**: for any classical oracle `O` that returns `false` on
all Type-1 queries at level `n` (`O (type1Query n v) = false` for every length-`N` string `v`),
`llpyQMAVerifier` accepts with probability **identically `0`** for every quantum witness `ψ`. -/
theorem llpyQMAVerifier_acceptProb_false {O : ClassicalOracle} {n : ℕ}
    (hO : ∀ v : List Bool, v.length = llpyWordBits n → O (type1Query n v) = false)
    {x : List Bool} (hx : x.length = n) (ψ : Qubits (llpyQMAVerifier.witnessLength x.length)) :
    llpyQMAVerifier.acceptProb (classicalPhaseOracle O) x ψ = 0 := by
  subst hx
  let n := x.length
  let W := llpyVerifierWidth n
  let N := llpyWordBits n
  let oP := llpyOutPos n
  let hP := llpyHdrPos n
  let eP := llpyEPos n
  have hpos :
      eP = n ∧ llpyRPos n = n + N ∧ hP = llpyRPos n + n ∧
      llpyDiffPos n = hP + (n + 2) ∧
      llpyMinusQ n = llpyDiffPos n + llpyBlockBits n + 1 ∧
      llpyInPos n = llpyMinusQ n + 1 ∧
      llpyCPos n = llpyInPos n + (n + 1 + N) ∧
      oP = llpyCPos n + N ∧ llpyScrPos n = oP + 1 ∧
      W = llpyScrPos n + (n + 1 + 2 * N + (llpyDecCode n).1.length + 1) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hoP_lt : oP < W := by omega
  have hW_pos : 0 < W := by omega
  let oFin : Fin W := ⟨oP, hoP_lt⟩
  let preGates := llpyStep1LoadR n ++ llpyStep2Grover n ++ llpyStepHadE n ++
    llpyStep4PrepDual n ++ llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n
  let midGates := llpyStep2Grover n ++ llpyStepHadE n ++ llpyStep4PrepDual n ++
    llpyStep5CopyCE n ++ llpyStep6UncompC n ++ llpyStepHadE n
  have hsplit : llpyVerifierGates n = preGates ++ llpyStep8Check n := rfl
  let e : Fin N ↪ Fin W := blockEmb n (llpyQMAVerifier.add_witnessLength_le n)
  let ψ' : Qubits N := ψ
  let φ₀ : Qubits W := embedState e (inputState W x) ψ'
  have hφ₀_oP : ∀ y : Fin W → Bool, y oFin = true → φ₀.ofLp y = 0 := fun y hy => by
    have hnot : ¬AgreeOff e y (inputState W x) := fun hag => by
      have h1 : y oFin = inputState W x oFin := hag oFin fun i hi => by
        have hval : i.1 + n = oP := congrArg Fin.val hi
        have hi2 : i.1 < N := i.2
        omega
      have h2 : inputState W x oFin = false := by
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by dsimp only [oFin]; omega : n ≤ oFin.1)]
      rw [hy, h2] at h1; exact Bool.noConfusion h1
    dsimp only [φ₀]
    rw [embedState_apply, ite_eq_right hnot]
  have hφ₀_hdr : ∀ y : Fin W → Bool, (∃ k < n + 2, readBit y (hP + k) = true) → φ₀.ofLp y = 0 := by
    intro y ⟨k, hk, hyk⟩
    have hlt : hP + k < W := by omega
    have hnot : ¬AgreeOff e y (inputState W x) := fun hag => by
      have h1 : y ⟨hP + k, hlt⟩ = inputState W x ⟨hP + k, hlt⟩ := hag ⟨hP + k, hlt⟩ fun i hi => by
        have hval : i.1 + n = hP + k := congrArg Fin.val hi
        have hi2 : i.1 < N := i.2
        omega
      have h2 : inputState W x ⟨hP + k, hlt⟩ = false := by
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : n ≤ hP + k)]
      rw [readBit_of_lt _ hlt] at hyk
      rw [hyk, h2] at h1; exact Bool.noConfusion h1
    dsimp only [φ₀]
    rw [embedState_apply, ite_eq_right hnot]
  set φPre := (ofOracleCodes W (classicalPhaseOracle O) preGates).eval φ₀
  have hPre_oP : ∀ y : Fin W → Bool, y oFin = true → φPre.ofLp y = 0 :=
    eval_ofOracleCodes_preserves_bit_false (classicalPhaseOracle O) preGates oFin
      (llpyPreGates_disjoint_outPos n) hφ₀_oP
  have hPre_hdr : ∀ y : Fin W → Bool, (∃ k < n + 2, readBit y (hP + k) = true) →
      φPre.ofLp y = 0 := by
    have hpre_eq : preGates = llpyStep1LoadR n ++ midGates := by
      simp [preGates, midGates, List.append_assoc]
    intro y ⟨k, hk, hyk⟩
    have hlt : hP + k < W := by omega
    rw [readBit_of_lt _ hlt] at hyk
    change ((ofOracleCodes W (classicalPhaseOracle O) preGates).eval φ₀).ofLp y = 0
    rw [hpre_eq, ofOracleCodes_append, Circuit.eval_append]
    exact eval_ofOracleCodes_preserves_bit_false (classicalPhaseOracle O) midGates ⟨hP + k, hlt⟩
      (llpyMidGates_disjoint_hdrPos n k hk)
      (fun z hz => eval_llpyStep1LoadR_preserves_hdr_zero O n φ₀ hφ₀_hdr z
        ⟨k, hk, by rwa [readBit_of_lt _ hlt]⟩)
      y hyk
  -- Evaluate Stage 8 on every basis ket `|z⟩` with `z oFin = false` and `hdrPos = 0`.
  have hstep8_zero : ∀ y ∈ accepting W,
      ((ofOracleCodes W (classicalPhaseOracle O) (llpyStep8Check n)).eval φPre).ofLp y = 0 := by
    intro y hy
    conv_lhs => rw [← sum_smul_ket φPre]
    simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hzo : z oFin = true
    · rw [hPre_oP z hzo, zero_mul]
    · by_cases hzh : ∃ k < n + 2, readBit z (hP + k) = true
      · rw [hPre_hdr z hzh, zero_mul]
      · have hzof : z oFin = false := Bool.eq_false_iff.mpr hzo
        have hzhf : ∀ k < n + 2, readBit z (hP + k) = false := fun k hk =>
          Bool.eq_false_iff.mpr fun ht => hzh ⟨k, hk, ht⟩
        let setHdr : List GateCode := (List.range (n + 1)).map fun k => (false, hP + k, [])
        let qs : List ℕ :=
          (List.range (n + 2)).map (fun k => hP + k) ++ (List.range N).map (fun k => eP + k)
        have hsetHdr_cl : IsClassical W setHdr := fun c hc => by
          obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hc; rw [List.mem_range] at hk
          exact ⟨rfl, by simp [WellFormed]; omega⟩
        have hsw_cl : IsClassical W (swapCodes oP) :=
          isClassical_swapCodes (by omega) hoP_lt
        have hsetHdr_run (Z : Fin W → Bool) (p : ℕ) :
            readBit (classicalRun setHdr Z) p =
              if hP ≤ p ∧ p < hP + (n + 1) then !readBit Z p else readBit Z p := by
          have hread : ∀ g ∈ setHdr, ∀ g' ∈ setHdr, g.2.1 ∉ g'.2.2 := fun _ _ g' hg' => by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg'; simp
          rw [readBit_classicalRun_of_forall_notMem hsetHdr_cl hread, List.foldl_map]
          change (List.range (n + 1)).foldl
            (fun b k => b ^^ (decide (p = hP + k) && [].all (readBit Z))) (readBit Z p) = _
          by_cases hp : hP ≤ p ∧ p < hP + (n + 1)
          · rw [ite_eq_left hp]
            have hfold := foldl_xor_range (n + 1) (p - hP)
              (fun k => decide (p = hP + k) && [].all (readBit Z)) (readBit Z p)
              (fun k _ hne => by simp [show p ≠ hP + k by omega])
            rw [hfold, decide_eq_true (by omega : p - hP < n + 1),
              decide_eq_true (by omega : p = hP + (p - hP)), List.all_nil, Bool.and_true,
              Bool.true_and, Bool.xor_true]
          · rw [ite_eq_right hp]
            have hfold := foldl_xor_range (n + 1) (n + 1)
              (fun k => decide (p = hP + k) && [].all (readBit Z)) (readBit Z p)
              (fun k hk _ => by simp [show p ≠ hP + k by omega])
            rw [hfold, decide_eq_false (lt_irrefl _), Bool.false_and, Bool.xor_false]
        set z1 := classicalRun setHdr z
        have hz1_oP : z1 oFin = false := by
          rw [← readBit_of_lt z1 hoP_lt, show z1 = classicalRun setHdr z from rfl, hsetHdr_run,
            ite_eq_right (by omega), readBit_of_lt z hoP_lt, hzof]
        have hq_eq : qs.map (readBit z1) =
            type1Query n ((List.range N).map fun k => readBit z1 (eP + k)) := by
          dsimp only [qs]
          rw [List.map_append, List.map_map, List.map_map]
          have h1 : ((List.range (n + 2)).map (readBit z1 ∘ fun k => hP + k)) =
              true :: (List.replicate n true ++ [false]) := by
            refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
            simp only [List.length_map, List.length_range] at hk1
            simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
            dsimp only [z1]
            rw [hsetHdr_run]
            by_cases hkn : k < n + 1
            · rw [ite_eq_left (by omega), hzhf k hk1, Bool.not_false]
              cases k with
              | zero => rfl
              | succ k' =>
                rw [List.getElem_cons_succ, List.getElem_append_left (by simp; omega),
                  List.getElem_replicate]
            · have hkeq : k = n + 1 := by omega
              subst hkeq
              rw [ite_eq_right (by omega), hzhf (n + 1) (by omega)]
              rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
              simp
          rw [h1]
          simp [type1Query_eq, List.append_assoc]
        have hO_z1 : O (qs.map (readBit z1)) = false := by
          rw [hq_eq]; exact hO _ (by simp [N, n])
        have hkick_eq :
            (ofOracleCodes W (classicalPhaseOracle O) (oracleKickbackCodes oP qs)).eval (ket z1) =
              ket z1 := by
          have h1 := eval_oracleKickbackCodes_ket O (W := W) (a := oP) (qs := qs) hoP_lt
            (fun q hq => by
              simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hq
              rcases hq with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
              · omega
              · omega)
            (by
              rw [List.nodup_cons]
              refine ⟨?_, List.nodup_append.mpr ⟨(List.nodup_range).map fun a b h => by omega,
                (List.nodup_range).map fun a b h => by omega, ?_⟩⟩
              · intro hm
                simp only [qs, List.mem_append, List.mem_map, List.mem_range] at hm
                rcases hm with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
                · omega
                · omega
              · intro a ha b hb
                obtain ⟨k1, hk1, rfl⟩ := List.mem_map.mp ha
                obtain ⟨k2, hk2, rfl⟩ := List.mem_map.mp hb
                rw [List.mem_range] at hk1 hk2
                omega)
            z1 hz1_oP
          rw [h1, hO_z1, Function.update_eq_self_iff.mpr hz1_oP.symm]
        have hfinal : (ofOracleCodes W (classicalPhaseOracle O) (llpyStep8Check n)).eval (ket z) =
            ket (classicalRun (setHdr ++ swapCodes oP) z1) := by
          simp only [llpyStep8Check_eq]
          rw [ofOracleCodes_append, ofOracleCodes_append, Circuit.eval_append, Circuit.eval_append,
            eval_embedClassicalCodes_ket _ hsetHdr_cl]
          change (ofOracleCodes W (classicalPhaseOracle O)
              (embedClassicalCodes (setHdr ++ swapCodes oP))).eval
              ((ofOracleCodes W (classicalPhaseOracle O)
                (oracleKickbackCodes oP qs)).eval (ket z1)) = _
          rw [hkick_eq,
            eval_embedClassicalCodes_ket _ (IsClassical.append.mpr ⟨hsetHdr_cl, hsw_cl⟩)]
        rw [hfinal, ket_apply]
        have hbit0 : readBit (classicalRun (setHdr ++ swapCodes oP) z1) 0 = false := by
          rw [classicalRun_append, readBit_classicalRun_swapCodes (by omega) hoP_lt,
            hsetHdr_run, ite_eq_right (by omega), readBit_of_lt _ hoP_lt, hz1_oP]
        have hneq : y ≠ classicalRun (setHdr ++ swapCodes oP) z1 := fun heq => by
          rw [mem_accepting hW_pos] at hy
          rw [← readBit_of_lt y hW_pos, heq, hbit0] at hy
          exact Bool.noConfusion hy
        rw [ite_eq_right hneq, mul_zero]
  -- Conclude `acceptProb = 0`.
  simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
  change measureProb ((ofOracleCodes W (classicalPhaseOracle O) (llpyVerifierGates n)).eval φ₀)
    (accepting W) = 0
  rw [hsplit, ofOracleCodes_append, Circuit.eval_append, measureProb]
  refine Finset.sum_eq_zero fun y hy => ?_
  rw [hstep8_zero y hy, norm_zero, zero_pow two_ne_zero]

end LLPY

end Papers.arxiv_2504_19470
