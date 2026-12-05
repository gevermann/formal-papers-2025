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

public import Papers.arxiv_2504_19470.DistDefs

import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime
import Papers.arxiv_2504_19470.QMAToPQP
import Papers.arxiv_2504_19470.ReversibleOracleGadgets

/-!
# Section 5.1 Formalization Note: Per-Draw vs. Averaged `QMA^D` Counterexample

This module provides a concrete compiling witness documenting the distinction in Section 5.1 of
Agarwal and Kundu, *Non-Standard Oracles for Bounded-Error Complexity Classes* (`arXiv:2504.19470`)
between per-draw and draw-averaged `QMA^D` acceptance probabilities when applying single-draw
Marriott–Watrous amplification.

## Main results

* `Papers.arxiv_2504_19470.section51_per_draw_mw_counterexample`: exhibits a non-degenerate
  distributional oracle `D` and a uniform verifier `V` whose draw-averaged acceptance probability
  is `1/4 ≤ 1/3`, yet whose per-draw acceptance probability is `1` on a `1/4` fraction of draws,
  preventing any nonnegative per-draw amplification map fixing `1` from suppressing the averaged
  acceptance probability below `1/4`.
-/

public section

namespace Papers.arxiv_2504_19470

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Complexity Finset Turing.MultiTapeTM

/-- **Section 5.1 compiling witness**: there exists a non-degenerate distributional oracle `D`,
a uniform verifier `V` (width `n + 2`, witness length `0`), and a NO-instance input `x = [true]`
whose averaged acceptance probability over `D` is `1/4 ≤ 1/3`, yet on `1/4` of all draws `r` the
per-draw acceptance probability is identically `1`. Consequently, any per-draw amplification map
`f : ℝ → ℝ` satisfying `f 1 = 1` and `∀ p ≥ 0, 0 ≤ f p` (such as Marriott–Watrous amplification
applied to a single draw `D.oracle r`) has `r`-averaged value `≥ 1/4 > 2^{-(q + 2)}`, so the
Section 5.1 `QMA^D ⊆ PQP^D` reduction holds for per-draw `QMA^D`
(`PromiseQMAPerDrawWithDistOracle_subset_PromisePQPPerDrawWithDistOracle` in `QMAToPQP`) rather
than directly by single-draw Marriott–Watrous on averaged `QMA^D`. -/
theorem section51_per_draw_mw_counterexample :
    ∃ (D : DistributionalOracle) (V : UniformUnitaryOracleVerifierFamily),
      -- Non-degeneracy: `D` has `2` random index bits per level and varies across draws.
      (∀ n, D.indexBits n = 2) ∧
      (∃ r₁ r₂ q, D.oracle r₁ q ≠ D.oracle r₂ q) ∧
      -- On `x = [true]`, averaged `QMA^D` acceptance is `1/4 ≤ 1/3`, yet any nonnegative per-draw
      -- amplification map `f` fixing `1` retains average `≥ 1/4`.
      ∀ (ψ : Qubits (V.witnessLength 1)), ‖ψ‖ = 1 →
        D.verifierAcceptProb V [true] ψ = (1 : ℝ) / 4 ∧
        ∀ (f : ℝ → ℝ), (∀ p, 0 ≤ p → 0 ≤ f p) → f 1 = 1 →
          (1 : ℝ) / 4 ≤ D.expectUpTo (V.width 1) fun r =>
            f (V.acceptProb (classicalPhaseOracle (D.oracle r)) [true] ψ) := by
  let D : DistributionalOracle :=
    { indexBits := fun _ => 2
      polyIndexBits := ⟨Polynomial.C 2, fun _ => by simp⟩
      oracle := fun r q => if q = [] then r 0 0 && r 0 1 else false
      local_dep := fun r₁ r₂ q h => by
        by_cases hq : q = []
        · subst hq; simp [h 0 (Nat.zero_le _)]
        · simp [hq] }
  let gatesV (n : ℕ) : List UnitaryOracleGateCode :=
    oracleKickbackCodes (n + 1) [] ++ embedClassicalCodes (swapCodes (n + 1))
  have hwfV (n : ℕ) : ∀ g ∈ gatesV n, g.WellFormed (n + 2) := by
    intro g hg
    unfold gatesV at hg; rw [List.mem_append] at hg
    rcases hg with hg | hg
    · simp only [oracleKickbackCodes_eq] at hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;>
        simp [UnitaryOracleGateCode.wellFormed_gate,
          UnitaryOracleGateCode.wellFormed_oracle_some, PhaseGateCode.WellFormed,
            GateCode.WellFormed]
    · exact wellFormed_embedClassicalCodes (isClassical_swapCodes (by omega) (by omega)) g hg
  have hptV : ComputableInPolyTime gatesV encUnary (encList encUnitaryOracleGateCode) := by
    have hH : ComputableInPolyTime
        (fun n => UnitaryOracleGateCode.gate (false, true, n + 1, []))
        encUnary encUnitaryOracleGateCode :=
      computableInPolyTime_unitaryOracleGateCode_gate (by fun_prop)
    have horc : ComputableInPolyTime
        (fun n => UnitaryOracleGateCode.oracle .fwd (some (n + 1)) [])
        encUnary encUnitaryOracleGateCode := by
      have hpay : ComputableInPolyTime
          (fun n => (OracleOpKind.fwd, some (n + 1), ([] : List ℕ)))
          encUnary encOracleCallPayload :=
        (ComputableInPolyTime.const OracleOpKind.fwd).prod
          (((ComputableInPolyTime.optionSome encUnary).comp
            ComputableInPolyTime.unary_succ).prod (ComputableInPolyTime.const []))
      exact ((ComputableInPolyTime.sumInr encPhaseGateCode encOracleCallPayload).comp
        hpay).of_enc_eq fun _ => rfl
    have hkick : ComputableInPolyTime (fun n => oracleKickbackCodes (n + 1) [])
        encUnary (encList encUnitaryOracleGateCode) := by
      simp only [oracleKickbackCodes_eq]; fun_prop
    have hsw : ComputableInPolyTime (fun n => embedClassicalCodes (swapCodes (n + 1)))
        encUnary (encList encUnitaryOracleGateCode) :=
      computableInPolyTime_embedClassicalCodes (by unfold swapCodes swapWireCodes; fun_prop)
    exact (ComputableInPolyTime.listAppend encUnitaryOracleGateCode).comp (hkick.prod hsw)
  let V : UniformUnitaryOracleVerifierFamily :=
    { width := fun n => n + 2
      witnessLength := fun _ => 0
      gates := gatesV
      le_width := fun n => by omega
      add_witnessLength_le := fun n => by omega
      width_pos := fun n => by omega
      wellFormed := hwfV
      computableInPolyTime_width := by fun_prop
      computableInPolyTime_witnessLength := by fun_prop
      computableInPolyTime_gates := hptV }
  refine ⟨D, V, fun _ => rfl, ?_, fun ψ hψ => ?_⟩
  · refine ⟨fun _ _ => true, fun _ _ => false, [], ?_⟩
    simp [D]
  · have hacc (r : ∀ n, Fin (D.indexBits n) → Bool) :
        V.acceptProb (classicalPhaseOracle (D.oracle r)) [true] ψ =
          if r 0 0 && r 0 1 then 1 else 0 := by
      have hψ_eq : ψ = ψ.ofLp Fin.elim0 • ket Fin.elim0 := by
        conv_lhs => rw [← sum_smul_ket ψ]
        rw [Finset.sum_eq_single Fin.elim0]
        · intro s _ hs; exact absurd (Subsingleton.elim s Fin.elim0) hs
        · intro h; exact absurd (Finset.mem_univ _) h
      have hnorm_c : ‖ψ.ofLp Fin.elim0‖ ^ 2 = 1 := by
        have h1 : ‖ψ‖ ^ 2 = 1 := by rw [hψ, one_pow]
        rw [EuclideanSpace.norm_sq_eq] at h1
        rwa [Finset.sum_eq_single Fin.elim0
          (fun s _ hs => absurd (Subsingleton.elim s Fin.elim0) hs)
          (fun h => absurd (Finset.mem_univ _) h)] at h1
      have hinit : embedState (V.witnessQubits 1) (inputState 3 [true]) ψ =
          ψ.ofLp Fin.elim0 • ket (inputState 3 [true]) := by
        conv_lhs => rw [hψ_eq]
        rw [map_smul, embedState_ket]
        exact congrArg (ψ.ofLp Fin.elim0 • ·) (congrArg ket (funext fun p =>
          glue_of_not _ _ _ fun i => Fin.elim0 i))
      have hsw_cl : IsClassical 3 (swapCodes 2) := isClassical_swapCodes (by omega) (by omega)
      have h0_2 : inputState 3 [true] ⟨2, by omega⟩ = false := by simp [inputState]
      have heval : (ofOracleCodes 3 (classicalPhaseOracle (D.oracle r)) (gatesV 1)).eval
          (embedState (V.witnessQubits 1) (inputState 3 [true]) ψ) =
          ψ.ofLp Fin.elim0 • ket (classicalRun (swapCodes 2)
            (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1))) := by
        rw [hinit, map_smul]
        congr 1
        unfold gatesV
        rw [ofOracleCodes_append, Circuit.eval_append,
          eval_oracleKickbackCodes_ket (D.oracle r) 2 [] (by omega : 2 < 3)
            (fun _ h => by simp at h) (by simp) (inputState 3 [true]) h0_2,
          eval_embedClassicalCodes_ket _ hsw_cl]
        simp [D]
      simp only [UniformUnitaryOracleVerifierFamily.acceptProb_eq]
      change measureProb
          ((ofOracleCodes 3 (classicalPhaseOracle (D.oracle r)) (gatesV 1)).eval
            (embedState (V.witnessQubits 1) (inputState 3 [true]) ψ))
          (accepting 3) = _
      rw [heval, measureProb_smul, hnorm_c, one_mul, measureProb_ket]
      have hmem : classicalRun (swapCodes 2)
          (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1)) ∈ accepting 3 ↔
          (r 0 0 && r 0 1) = true := by
        rw [mem_accepting (by omega : 0 < 3),
          ← readBit_of_lt (classicalRun (swapCodes 2)
            (Function.update (inputState 3 [true]) ⟨2, by omega⟩ (r 0 0 && r 0 1)))
            (by omega : 0 < 3),
          readBit_classicalRun_swapCodes (by omega) (by omega),
          readBit_of_lt _ (by omega : 2 < 3), Function.update_self]
      by_cases hb : (r 0 0 && r 0 1) = true
      · rw [ite_eq_left (hmem.mpr hb), ite_eq_left hb]
      · rw [ite_eq_right (mt hmem.mp hb), ite_eq_right hb]
    let RAll := ∀ m : Fin 4, Fin (D.indexBits m.1) → Bool
    have hcard_R : (Fintype.card RAll : ℝ) = 256 := by
      simp [RAll, D, Fintype.card_bool, Fintype.card_fin]
    let GoodR : Finset RAll := Finset.univ.filter fun r => r 0 0 = true ∧ r 0 1 = true
    have hcard_Good : (GoodR.card : ℝ) = 64 := by
      have hbij : GoodR.card =
          Fintype.card ((Fin 2 → Bool) × (Fin 2 → Bool) × (Fin 2 → Bool)) :=
        Finset.card_bij (fun r _ => (r 1, r 2, r 3))
          (fun _ _ => Finset.mem_univ _)
          (fun r₁ hr₁ r₂ hr₂ heq => by
            obtain ⟨h1, h2, h3⟩ := Prod.mk.inj heq |>.imp id Prod.mk.inj
            have hg1 := (Finset.mem_filter.mp hr₁).2
            have hg2 := (Finset.mem_filter.mp hr₂).2
            funext m b
            fin_cases m
            · fin_cases b
              · exact hg1.1.trans hg2.1.symm
              · exact hg1.2.trans hg2.2.symm
            · exact congrFun h1 b
            · exact congrFun h2 b
            · exact congrFun h3 b)
          (fun ⟨a, b, c⟩ _ =>
            ⟨fun m => match m with
              | ⟨0, _⟩ => fun _ => true | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl⟩, rfl⟩)
      rw [hbij, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin]
      norm_num
    have hpart1 : (∑ r : RAll,
          if D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1 then (1 : ℝ) else 0) /
          (Fintype.card RAll : ℝ) = (1 : ℝ) / 4 := by
      have hfilt : (∑ r : RAll,
            if D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1 then (1 : ℝ) else 0) =
          (GoodR.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact congrArg Nat.cast (congrArg Finset.card (by
          ext r; simp [GoodR, DistributionalOracle.extendPrefix_of_le]))
      rw [hfilt, hcard_Good, hcard_R]; norm_num
    constructor
    · simp only [DistributionalOracle.verifierAcceptProb_eq_expectUpTo,
      DistributionalOracle.expectUpTo_eq_div]
      change (∑ r : RAll,
          V.acceptProb (classicalPhaseOracle (D.oracle (D.extendPrefix 3 r))) [true] ψ) /
          (Fintype.card RAll : ℝ) = 1 / 4
      simp_rw [hacc]
      exact hpart1
    · intro f hf_nn hf1
      simp only [DistributionalOracle.expectUpTo_eq_div]
      change (1 : ℝ) / 4 ≤ (∑ r : RAll, f (V.acceptProb (classicalPhaseOracle
          (D.oracle (D.extendPrefix 3 r))) [true] ψ)) / (Fintype.card RAll : ℝ)
      simp_rw [hacc]
      rw [← hpart1]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r _ => ?_) (Nat.cast_nonneg _)
      by_cases hb : (D.extendPrefix 3 r 0 0 && D.extendPrefix 3 r 0 1) = true
      · rw [ite_eq_left hb, hf1]
      · rw [ite_eq_right hb]; exact hf_nn 0 le_rfl

end Papers.arxiv_2504_19470
