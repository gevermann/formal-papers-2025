module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00680.DescriptiveComplexityFPBSSDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simulating Polynomial-Time Constant-Free BSS Machines in `FFP^0`

This module proves the inclusions `PolyTimeBSSPartialFunc ⊆ FFP0`, `PolyTimeBSSFunc ⊆ FFP0Total`,
and `BP_PR0 ⊆ FP0` for Theorem 4 (`satz:dkt-fuer-prn`) of Meer and Wurm (`arXiv:2502.00680`),
encoding the deterministic computation table of any polynomial-time oracle-free rational BSS machine
by a single iterative fixed point in `FFP^0`.

## Main results

* `Papers.arxiv_2502_00680.PolyTimeBSSPartialFunc_subset_FFP0`: every partial real function
  computable in polynomial time by a constant-free BSS machine is definable in `FFP^0`.
* `Papers.arxiv_2502_00680.PolyTimeBSSFunc_subset_FFP0Total`: total-function specialization.
* `Papers.arxiv_2502_00680.BP_PR0_subset_FP0`: `BP(P_R^0) ⊆ FP^0`.
-/

public section

namespace Papers.arxiv_2502_00680

section SimFP

variable (M : RationalBSSMachine) (m : ℕ)

private theorem eval_instrStepTerm {d : ℕ} {w : List Bool} (hw : 2 ≤ w.length)
    (hRB : M.numRegs + 2 ≤ w.length ^ m) (hfree : M.IsOracleFree)
    (Z : (Fin (simArity m) → Fin w.length) → Option ℝ) (ρ : Fin d → Fin w.length)
    (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d) {k : ℕ} (hk : k < w.length ^ m)
    (_hs : tupleVal (fun i => ρ (vs i)) = k)
    (hZ : ∀ tg' : Fin 2 → Fin w.length, ∀ ix' : Fin m → Fin w.length,
      Z (pack3Fin tg' ix' (fun i => ρ (vs i))) =
        some (bssCfgVal M w k (tupleVal tg') (tupleVal ix')))
    {inst : BSSInstr ℚ} (hinst : M.code[(M.toReal.run ∅ (bitsToReals w) [] k).pc]? = some inst)
    (hhalt : (M.toReal.run ∅ (bitsToReals w) [] k).halted = none) :
    (instrStepTerm m M.code.length tg ix vs inst).eval w (.cons Z .nil) ρ =
      some (bssCfgVal M w (k + 1) (tupleVal fun i => ρ (tg i)) (tupleVal fun i => ρ (ix i))) := by
  have hn : 0 < w.length := by omega
  have h4 : 4 ≤ w.length ^ 2 := by nlinarith
  have hm_pos : 0 < w.length ^ m := Nat.pow_pos hn
  set cfg := M.toReal.run ∅ (bitsToReals w) [] k
  have hhd_lt : cfg.head < w.length ^ m := lt_of_le_of_lt (head_le_step M.toReal ∅ _ [] k) hk
  have hmr : inst.maxReg < M.numRegs := M.maxReg_lt_numRegs (List.mem_of_getElem? hinst)
  have hifree : inst.IsOracleFree := hfree inst (List.mem_of_getElem? hinst)
  have hNext : M.toReal.run ∅ (bitsToReals w) [] (k + 1) = M.toReal.step ∅ cfg := by
    rw [BSSMachine.run_succ]
  have hCodeR : M.toReal.code[cfg.pc]? = some (inst.map ((↑) : ℚ → ℝ)) := by
    rw [BSSMachine.toReal_code_getElem?, hinst, Option.map_some]
  have hTgEv := eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ tg
  have hIxEv := eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ ix
  have hIxLt : tupleVal (fun i => ρ (ix i)) < w.length ^ m := tupleVal_lt _
  have hLookup (c j : ℕ) (hc : c < w.length ^ 2) (hj : j < w.length ^ m)
      (tTag tIdx : FFP0Term [simArity m] d)
      (hT : tTag.eval w (.cons Z .nil) ρ = some (c : ℝ))
      (hI : tIdx.eval w (.cons Z .nil) ρ = some (j : ℝ)) :
      (tLookupZ tTag tIdx vs).eval w (.cons Z .nil) ρ = some (bssCfgVal M w k c j) := by
    refine eval_tLookupZ_some hn Z .nil ρ tTag tIdx vs hc hj hT hI ?_
    rw [hZ, tupleVal_tupleOfVal hn 2 c hc, tupleVal_tupleOfVal hn m j hj]
  have hHdEv : (tLookupZ (.rat 1) (.rat 0) vs).eval w (.cons Z .nil) ρ = some (cfg.head : ℝ) := by
    simpa [cfg] using hLookup 1 0 (by omega) hm_pos (.rat 1) (.rat 0) (by simp) (by simp)
  have hRegEv (r : ℕ) (hr : r < w.length ^ m) :
      (tLookupZ (.rat 2) (.rat (r : ℚ)) vs).eval w (.cons Z .nil) ρ = some (cfg.regs r) := by
    simpa [cfg] using hLookup 2 r (by omega) hr (.rat 2) (.rat (r : ℚ)) (by simp) (by simp)
  have hRegIxEv : (tLookupZ (.rat 2) (tTupleRank ix) vs).eval w (.cons Z .nil) ρ =
      some (cfg.regs (tupleVal fun i => ρ (ix i))) := by
    simpa [cfg] using hLookup 2 (tupleVal fun i => ρ (ix i)) (by omega) hIxLt
      (.rat 2) (tTupleRank ix) (by simp) hIxEv
  have hTapeIxEv : (tLookupZ (.rat 3) (tTupleRank ix) vs).eval w (.cons Z .nil) ρ =
      some (cfg.tape (tupleVal fun i => ρ (ix i))) := by
    simpa [cfg] using hLookup 3 (tupleVal fun i => ρ (ix i)) (by omega) hIxLt
      (.rat 3) (tTupleRank ix) (by simp) hIxEv
  have hCombine (nPC nHd nRg nTp : FFP0Term [simArity m] d) (vPC vHd vRg vTp : ℝ)
      (h1 : nPC.eval w (.cons Z .nil) ρ = some vPC)
      (h2 : nHd.eval w (.cons Z .nil) ρ = some vHd)
      (h3 : nRg.eval w (.cons Z .nil) ρ = some vRg)
      (h4' : nTp.eval w (.cons Z .nil) ρ = some vTp) :
      (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) nPC,
              .mul (tEqReal (tTupleRank tg) (.rat 1)) nHd,
              .mul (tEqReal (tTupleRank tg) (.rat 2)) nRg,
              .mul (tEqReal (tTupleRank tg) (.rat 3)) nTp ]).eval w (.cons Z .nil) ρ =
        some (if tupleVal (fun i => ρ (tg i)) = 0 then vPC
              else if tupleVal (fun i => ρ (tg i)) = 1 then vHd
              else if tupleVal (fun i => ρ (tg i)) = 2 then vRg
              else if tupleVal (fun i => ρ (tg i)) = 3 then vTp
              else 0) := by
    have e0 := eval_tEqReal (vb := 0) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 0) hTgEv (by simp)
    have e1 := eval_tEqReal (vb := 1) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 1) hTgEv (by simp)
    have e2 := eval_tEqReal (vb := 2) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 2) hTgEv (by simp)
    have e3 := eval_tEqReal (vb := 3) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 3) hTgEv (by simp)
    simp only [tSum_cons, tSum_nil, FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_rat,
      Rat.cast_zero, e0, e1, e2, e3, h1, h2, h3, h4', optMul_some_some, optAdd_some_some,
      Option.some.injEq]
    set t := tupleVal fun i => ρ (tg i)
    by_cases ht0 : t = 0
    · rw [ht0]; simp
    · by_cases ht1 : t = 1
      · rw [ht1]; simp
      · by_cases ht2 : t = 2
        · rw [ht2]; simp
        · by_cases ht3 : t = 3
          · rw [ht3]; simp
          · have h0r : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
            have h1r : (t : ℝ) ≠ 1 := by exact_mod_cast ht1
            have h2r : (t : ℝ) ≠ 2 := by exact_mod_cast ht2
            have h3r : (t : ℝ) ≠ 3 := by exact_mod_cast ht3
            simp [ht0, ht1, ht2, ht3, h0r, h1r, h2r, h3r]
  have hUpdReg (dst : ℕ) (val : FFP0Term [simArity m] d) (vv : ℝ)
      (hvv : val.eval w (.cons Z .nil) ρ = some vv) :
      (FFP0Term.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ))) val)
        (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
          (tLookupZ (.rat 2) (tTupleRank ix) vs))).eval w (.cons Z .nil) ρ =
        some (Function.update cfg.regs dst vv (tupleVal fun i => ρ (ix i))) := by
    have he := eval_tEqReal (vb := (dst : ℝ)) w (.cons Z .nil) ρ (tTupleRank ix) (.rat (dst : ℚ))
      hIxEv (by simp)
    simp only [FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_sub, FFP0Term.eval_rat,
      he, hvv, hRegIxEv, Rat.cast_one, optSub_some_some, optMul_some_some, optAdd_some_some,
      Option.some.injEq]
    by_cases h : tupleVal (fun i => ρ (ix i)) = dst
    · rw [h]; simp
    · have hr : ((tupleVal fun i => ρ (ix i) : ℕ) : ℝ) ≠ (dst : ℝ) := by exact_mod_cast h
      simp [hr, Function.update_of_ne h]
  have hCfgEq (vPC vHd vRg vTp : ℝ) (c' : BSSConfig)
      (hc' : M.toReal.run ∅ (bitsToReals w) [] (k + 1) = c')
      (h1 : (bssStateCode M.code.length c' : ℝ) = vPC) (h2 : (c'.head : ℝ) = vHd)
      (h3 : c'.regs (tupleVal fun i => ρ (ix i)) = vRg)
      (h4' : c'.tape (tupleVal fun i => ρ (ix i)) = vTp) :
      (if tupleVal (fun i => ρ (tg i)) = 0 then vPC
       else if tupleVal (fun i => ρ (tg i)) = 1 then vHd
       else if tupleVal (fun i => ρ (tg i)) = 2 then vRg
       else if tupleVal (fun i => ρ (tg i)) = 3 then vTp
       else 0) = bssCfgVal M w (k + 1) (tupleVal fun i => ρ (tg i))
         (tupleVal fun i => ρ (ix i)) := by
    set t := tupleVal fun i => ρ (tg i)
    rcases t with _ | _ | _ | _ | t'
    · simp [hc', h1]
    · simp [hc', h2]
    · simp [hc', h3]
    · simp [hc', h4']
    · rw [bssCfgVal_of_ge_four M w (k + 1) (t' + 4) _ (by omega)]; simp
  cases inst with
  | const dst c next =>
    have hStep := BSSMachine.step_const (A := ∅) hhalt hCodeR
    rw [instrStepTerm_const]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv (hUpdReg dst (.rat c) (c : ℝ) (by simp)) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | copy dst src next =>
    have hsrc : src < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_copy (A := ∅) hhalt hCodeR
    rw [instrStepTerm_copy]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv (hUpdReg dst _ _ (hRegEv src hsrc)) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | add dst a b next =>
    have ha : a < w.length ^ m := by simp at hmr; omega
    have hb : b < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_add (A := ∅) hhalt hCodeR
    rw [instrStepTerm_add]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv
      (hUpdReg dst _ (cfg.regs a + cfg.regs b) (by simp [hRegEv a ha, hRegEv b hb])) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | sub dst a b next =>
    have ha : a < w.length ^ m := by simp at hmr; omega
    have hb : b < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_sub (A := ∅) hhalt hCodeR
    rw [instrStepTerm_sub]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv
      (hUpdReg dst _ (cfg.regs a - cfg.regs b) (by simp [hRegEv a ha, hRegEv b hb])) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | mul dst a b next =>
    have ha : a < w.length ^ m := by simp at hmr; omega
    have hb : b < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_mul (A := ∅) hhalt hCodeR
    rw [instrStepTerm_mul]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv
      (hUpdReg dst _ (cfg.regs a * cfg.regs b) (by simp [hRegEv a ha, hRegEv b hb])) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | div dst a b next =>
    have ha : a < w.length ^ m := by simp at hmr; omega
    have hb : b < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_div (A := ∅) hhalt hCodeR
    have hzB := eval_tIsZero w (.cons Z .nil) ρ _ (hRegEv b hb)
    have hdivEv : (FFP0Term.div (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
        (.add (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)
          (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))).eval w (.cons Z .nil) ρ =
        some (cfg.regs a / (cfg.regs b + if cfg.regs b = 0 then 1 else 0)) := by
      simp only [FFP0Term.eval_div, FFP0Term.eval_add, hRegEv a ha, hRegEv b hb, hzB,
        optAdd_some_some, optDiv_some_some]
      have hne : cfg.regs b + (if cfg.regs b = 0 then (1 : ℝ) else 0) ≠ 0 := by
        split_ifs with h <;> simp [h]
      simp [hne]
    have hPCev : (FFP0Term.add (.mul (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs))
          (.rat ((M.code.length + 2 : ℕ) : ℚ)))
        (.mul (.sub (.rat 1) (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))
          (.rat (min next M.code.length : ℚ)))).eval w (.cons Z .nil) ρ =
        some (if cfg.regs b = 0 then ((M.code.length + 2 : ℕ) : ℝ)
          else ((min next M.code.length : ℕ) : ℝ)) := by
      simp only [FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_sub, FFP0Term.eval_rat,
        hzB, Rat.cast_one, Rat.cast_natCast, Rat.cast_min, Nat.cast_min,
        optSub_some_some, optMul_some_some, optAdd_some_some, Option.some.injEq]
      split_ifs <;> ring
    have hRgev : (FFP0Term.add (.mul (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs))
          (tLookupZ (.rat 2) (tTupleRank ix) vs))
        (.mul (.sub (.rat 1) (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))
          (.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
              (.div (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
                (.add (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)
                  (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))))
            (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
              (tLookupZ (.rat 2) (tTupleRank ix) vs))))).eval w (.cons Z .nil) ρ =
        some (if cfg.regs b = 0 then cfg.regs (tupleVal fun i => ρ (ix i))
          else Function.update cfg.regs dst (cfg.regs a / cfg.regs b)
            (tupleVal fun i => ρ (ix i))) := by
      have hU := hUpdReg dst _ _ hdivEv
      change optAdd
        (optMul ((tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)).eval w (.cons Z .nil) ρ)
          ((tLookupZ (.rat 2) (tTupleRank ix) vs).eval w (.cons Z .nil) ρ))
        (optMul (optSub (some ((1 : ℚ) : ℝ))
            ((tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)).eval w (.cons Z .nil) ρ))
          ((FFP0Term.add (.mul (tEqReal (tTupleRank ix) (.rat (dst : ℚ)))
              (.div (tLookupZ (.rat 2) (.rat (a : ℚ)) vs)
                (.add (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)
                  (tIsZero (tLookupZ (.rat 2) (.rat (b : ℚ)) vs)))))
            (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (.rat (dst : ℚ))))
              (tLookupZ (.rat 2) (tTupleRank ix) vs))).eval w (.cons Z .nil) ρ)) = _
      rw [hzB, hRegIxEv, hU]
      simp only [Rat.cast_one, optSub_some_some, optMul_some_some, optAdd_some_some,
        Option.some.injEq]
      split_ifs with h0
      · ring
      · simp
    rw [instrStepTerm_div]
    rw [hCombine _ _ _ _ _ _ _ _ hPCev hHdEv hRgev hTapeIxEv]
    congr 1
    by_cases h0 : cfg.regs b = 0
    · simp only [h0, ↓reduceIte] at hStep ⊢
      exact hCfgEq _ _ _ _ _ (hNext.trans hStep) (by rw [bssStateCode_of_halted_false rfl])
        rfl rfl rfl
    · simp only [h0, ↓reduceIte] at hStep ⊢
      exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
        (by rw [bssStateCode_of_halted_none (by exact hhalt)])
        rfl rfl rfl
  | load dst next =>
    have hStep := BSSMachine.step_load (A := ∅) hhalt hCodeR
    have hLoadEv : (tLookupZ (.rat 3) (tLookupZ (.rat 1) (.rat 0) vs) vs).eval w
        (.cons Z .nil) ρ = some (cfg.tape cfg.head) := by
      simpa [cfg] using hLookup 3 cfg.head (by omega) hhd_lt
        (.rat 3) (tLookupZ (.rat 1) (.rat 0) vs) (by simp) hHdEv
    rw [instrStepTerm_load]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv (hUpdReg dst _ _ hLoadEv) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | loadWitness dst next =>
    have hStep := BSSMachine.step_loadWitness (A := ∅) hhalt hCodeR
    have hwit : cfg.wit cfg.head = 0 := by
      have h1 := BSSMachine.run_wit M.toReal ∅ (bitsToReals w) [] k
      change cfg.wit = _ at h1
      rw [h1, BSSConfig.init_wit_of_ge _ _ (by simp)]
    rw [instrStepTerm_loadWitness]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv (hUpdReg dst (.rat 0) 0 (by simp)) hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl (by simp [hwit]) rfl
  | store r next =>
    have hr : r < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_store (A := ∅) hhalt hCodeR
    have hTpEv : (FFP0Term.add (.mul (tEqReal (tTupleRank ix) (tLookupZ (.rat 1) (.rat 0) vs))
          (tLookupZ (.rat 2) (.rat (r : ℚ)) vs))
        (.mul (.sub (.rat 1) (tEqReal (tTupleRank ix) (tLookupZ (.rat 1) (.rat 0) vs)))
          (tLookupZ (.rat 3) (tTupleRank ix) vs))).eval w (.cons Z .nil) ρ =
        some (Function.update cfg.tape cfg.head (cfg.regs r)
          (tupleVal fun i => ρ (ix i))) := by
      have he := eval_tEqReal w (.cons Z .nil) ρ (tTupleRank ix) _ hIxEv hHdEv
      simp only [FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_sub, FFP0Term.eval_rat,
        he, hRegEv r hr, hTapeIxEv, Rat.cast_one, optSub_some_some, optMul_some_some,
        optAdd_some_some, Option.some.injEq]
      by_cases h : tupleVal (fun i => ρ (ix i)) = cfg.head
      · rw [h]; simp
      · have hr' : ((tupleVal fun i => ρ (ix i) : ℕ) : ℝ) ≠ (cfg.head : ℝ) := by exact_mod_cast h
        simp [hr', Function.update_of_ne h]
    rw [instrStepTerm_store]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv hRegIxEv hTpEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | moveLeft next =>
    have hStep := BSSMachine.step_moveLeft (A := ∅) hhalt hCodeR
    have hzH := eval_tIsZero w (.cons Z .nil) ρ _ hHdEv
    have hHd' : (FFP0Term.mul (.sub (.rat 1) (tIsZero (tLookupZ (.rat 1) (.rat 0) vs)))
        (.sub (tLookupZ (.rat 1) (.rat 0) vs) (.rat 1))).eval w (.cons Z .nil) ρ =
        some ((cfg.head - 1 : ℕ) : ℝ) := by
      simp only [FFP0Term.eval_mul, FFP0Term.eval_sub, FFP0Term.eval_rat, hzH, hHdEv,
        Rat.cast_one, optSub_some_some, optMul_some_some, Option.some.injEq]
      cases h : cfg.head with
      | zero => simp
      | succ j =>
        have hne : (j : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, hne, ↓reduceIte]
        ring
    rw [instrStepTerm_moveLeft]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHd' hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | moveRight next =>
    have hStep := BSSMachine.step_moveRight (A := ∅) hhalt hCodeR
    have hHd' : (FFP0Term.add (tLookupZ (.rat 1) (.rat 0) vs) (.rat 1)).eval w (.cons Z .nil) ρ =
        some ((cfg.head + 1 : ℕ) : ℝ) := by
      simp [hHdEv]
    rw [instrStepTerm_moveRight]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHd' hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | branchGe r g l =>
    have hr : r < w.length ^ m := by simp at hmr; omega
    have hStep := BSSMachine.step_branchGe (A := ∅) hhalt hCodeR
    have hPC' : (FFP0Term.add (.mul (.sg (tLookupZ (.rat 2) (.rat (r : ℚ)) vs))
          (.rat (min g M.code.length : ℚ)))
        (.mul (.sub (.rat 1) (.sg (tLookupZ (.rat 2) (.rat (r : ℚ)) vs)))
          (.rat (min l M.code.length : ℚ)))).eval w (.cons Z .nil) ρ =
        some (if 0 ≤ cfg.regs r then ((min g M.code.length : ℕ) : ℝ)
          else ((min l M.code.length : ℕ) : ℝ)) := by
      simp only [FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_sub, FFP0Term.eval_sg,
        FFP0Term.eval_rat, hRegEv r hr, Rat.cast_one, Rat.cast_min, Rat.cast_natCast,
        Nat.cast_min, optSg_some, optSub_some_some, optMul_some_some, optAdd_some_some,
        Option.some.injEq]
      by_cases hge : 0 ≤ cfg.regs r
      · simp [hge, realSg_of_nonneg hge]
      · simp [hge, realSg_of_not_nonneg hge]
    rw [instrStepTerm_branchGe]
    rw [hCombine _ _ _ _ _ _ _ _ hPC' hHdEv hRegIxEv hTapeIxEv]
    congr 1
    by_cases hge : 0 ≤ cfg.regs r
    · simp only [hge, ↓reduceIte] at hStep ⊢
      exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
        (by rw [bssStateCode_of_halted_none (by exact hhalt)])
        rfl rfl rfl
    · simp only [hge, ↓reduceIte] at hStep ⊢
      exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
        (by rw [bssStateCode_of_halted_none (by exact hhalt)])
        rfl rfl rfl
  | queryClear next =>
    have hStep := BSSMachine.step_queryClear (A := ∅) hhalt hCodeR
    rw [instrStepTerm_queryClear]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | queryPush _ next =>
    have hStep := BSSMachine.step_queryPush (A := ∅) hhalt hCodeR
    rw [instrStepTerm_queryPush]
    rw [hCombine _ _ _ _ ((min next M.code.length : ℕ) : ℝ) _ _ _
      (by simp [Nat.cast_min]) hHdEv hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_none (by exact hhalt)]) rfl rfl rfl
  | queryOracle _ _ => exact False.elim hifree
  | accept =>
    have hStep := BSSMachine.step_accept (A := ∅) hhalt hCodeR
    rw [instrStepTerm_accept]
    rw [hCombine _ _ _ _ ((M.code.length + 1 : ℕ) : ℝ) _ _ _
      (by simp) hHdEv hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_true rfl]) rfl rfl rfl
  | reject =>
    have hStep := BSSMachine.step_reject (A := ∅) hhalt hCodeR
    rw [instrStepTerm_reject]
    rw [hCombine _ _ _ _ ((M.code.length + 2 : ℕ) : ℝ) _ _ _
      (by simp) hHdEv hRegIxEv hTapeIxEv]
    congr 1
    exact hCfgEq _ _ _ _ _ (hNext.trans hStep)
      (by rw [bssStateCode_of_halted_false rfl]) rfl rfl rfl

private theorem eval_stepValTerm_some {d : ℕ} {w : List Bool} (hw : 2 ≤ w.length)
    (hRB : M.numRegs + 2 ≤ w.length ^ m) (hfree : M.IsOracleFree)
    (Z : (Fin (simArity m) → Fin w.length) → Option ℝ) (ρ : Fin d → Fin w.length)
    (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d) {k : ℕ} (hk : k < w.length ^ m)
    (hs : tupleVal (fun i => ρ (vs i)) = k)
    (hZ : ∀ tg' : Fin 2 → Fin w.length, ∀ ix' : Fin m → Fin w.length,
      Z (pack3Fin tg' ix' (fun i => ρ (vs i))) =
        some (bssCfgVal M w k (tupleVal tg') (tupleVal ix'))) :
    (stepValTerm M m tg ix vs).eval w (.cons Z .nil) ρ =
      some (bssCfgVal M w (k + 1) (tupleVal fun i => ρ (tg i)) (tupleVal fun i => ρ (ix i))) := by
  have hn : 0 < w.length := by omega
  have h4 : 4 ≤ w.length ^ 2 := by nlinarith
  have hm_pos : 0 < w.length ^ m := Nat.pow_pos hn
  set cfg := M.toReal.run ∅ (bitsToReals w) [] k
  let C := M.code.length
  let sc := bssStateCode C cfg
  have hPCEv : (tLookupZ (.rat 0) (.rat 0) vs).eval w (.cons Z .nil) ρ = some (sc : ℝ) := by
    refine eval_tLookupZ_some (c := 0) (j := 0) hn Z .nil ρ (.rat 0) (.rat 0) vs (by omega) hm_pos
      (by simp) (by simp) ?_
    rw [hZ, tupleVal_tupleOfVal hn 2 0 (by omega), tupleVal_tupleOfVal hn m 0 hm_pos]
    simp [cfg, sc, C]
  have hTgEv := eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ tg
  have hIxEv := eval_tTupleRank (γ := [simArity m]) hn (.cons Z .nil) ρ ix
  have hIxLt : tupleVal (fun i => ρ (ix i)) < w.length ^ m := tupleVal_lt _
  have hHdEv : (tLookupZ (.rat 1) (.rat 0) vs).eval w (.cons Z .nil) ρ = some (cfg.head : ℝ) := by
    refine eval_tLookupZ_some (c := 1) (j := 0) hn Z .nil ρ (.rat 1) (.rat 0) vs (by omega) hm_pos
      (by simp) (by simp) ?_
    rw [hZ, tupleVal_tupleOfVal hn 2 1 (by omega), tupleVal_tupleOfVal hn m 0 hm_pos]
    simp [cfg]
  have hRegIxEv : (tLookupZ (.rat 2) (tTupleRank ix) vs).eval w (.cons Z .nil) ρ =
      some (cfg.regs (tupleVal fun i => ρ (ix i))) := by
    refine eval_tLookupZ_some (c := 2) hn Z .nil ρ (.rat 2) (tTupleRank ix) vs (by omega) hIxLt
      (by simp) hIxEv ?_
    rw [hZ, tupleVal_tupleOfVal hn 2 2 (by omega), tupleVal_tupleOfVal hn m _ hIxLt]
    simp [cfg]
  have hTapeIxEv : (tLookupZ (.rat 3) (tTupleRank ix) vs).eval w (.cons Z .nil) ρ =
      some (cfg.tape (tupleVal fun i => ρ (ix i))) := by
    refine eval_tLookupZ_some (c := 3) hn Z .nil ρ (.rat 3) (tTupleRank ix) vs (by omega) hIxLt
      (by simp) hIxEv ?_
    rw [hZ, tupleVal_tupleOfVal hn 2 3 (by omega), tupleVal_tupleOfVal hn m _ hIxLt]
    simp [cfg]
  have hStay (newPC : ℕ) :
      (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (newPC : ℚ)),
              .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
              .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
              .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ]).eval
          w (.cons Z .nil) ρ =
        some (if tupleVal (fun i => ρ (tg i)) = 0 then (newPC : ℝ)
              else if tupleVal (fun i => ρ (tg i)) = 1 then (cfg.head : ℝ)
              else if tupleVal (fun i => ρ (tg i)) = 2 then cfg.regs (tupleVal fun i => ρ (ix i))
              else if tupleVal (fun i => ρ (tg i)) = 3 then cfg.tape (tupleVal fun i => ρ (ix i))
              else 0) := by
    have e0 := eval_tEqReal (vb := 0) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 0) hTgEv (by simp)
    have e1 := eval_tEqReal (vb := 1) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 1) hTgEv (by simp)
    have e2 := eval_tEqReal (vb := 2) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 2) hTgEv (by simp)
    have e3 := eval_tEqReal (vb := 3) w (.cons Z .nil) ρ (tTupleRank tg) (.rat 3) hTgEv (by simp)
    simp only [tSum_cons, tSum_nil, FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_rat,
      Rat.cast_zero, e0, e1, e2, e3, hHdEv, hRegIxEv, hTapeIxEv, optMul_some_some,
      optAdd_some_some, Rat.cast_natCast, Option.some.injEq]
    set t := tupleVal fun i => ρ (tg i)
    by_cases ht0 : t = 0
    · rw [ht0]; simp
    · by_cases ht1 : t = 1
      · rw [ht1]; simp
      · by_cases ht2 : t = 2
        · rw [ht2]; simp
        · by_cases ht3 : t = 3
          · rw [ht3]; simp
          · have h0r : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
            have h1r : (t : ℝ) ≠ 1 := by exact_mod_cast ht1
            have h2r : (t : ℝ) ≠ 2 := by exact_mod_cast ht2
            have h3r : (t : ℝ) ≠ 3 := by exact_mod_cast ht3
            simp [ht0, ht1, ht2, ht3, h0r, h1r, h2r, h3r]
  rw [eval_stepValTerm]
  rw [eval_tGuard_some w (.cons Z .nil) ρ _ _ hPCEv]
  let target := bssCfgVal M w (k + 1) (tupleVal fun i => ρ (tg i)) (tupleVal fun i => ρ (ix i))
  have hCodeBranch (entry : BSSInstr ℚ × ℕ) (hen : entry ∈ M.code.zipIdx) :
      (FFP0Term.mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat (entry.2 : ℚ)))
        (instrStepTerm m C tg ix vs entry.1)).eval w (.cons Z .nil) ρ =
      some (if sc = entry.2 then target else 0) := by
    have hEq := eval_tEqReal (vb := (entry.2 : ℝ)) w (.cons Z .nil) ρ
      (tLookupZ (.rat 0) (.rat 0) vs) (.rat (entry.2 : ℚ)) hPCEv (by simp)
    simp only [FFP0Term.eval_mul, hEq]
    by_cases hsc : sc = entry.2
    · have hget : entry.2 < M.code.length ∧ M.code[entry.2]? = some entry.1 := by
        obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp hen
        simp only [List.length_zipIdx] at hj
        simp only [List.getElem_zipIdx, zero_add] at hjeq
        have hj2 : entry.2 = j := by rw [← hjeq]
        have hj1 : entry.1 = M.code[j]'hj := by rw [← hjeq]
        exact ⟨by omega, by subst hj2; simp [hj, hj1]⟩
      have hHalt : cfg.halted = none := by
        dsimp only [sc] at hsc
        cases hh : cfg.halted with
        | none => rfl
        | some b => cases b with
          | true => rw [bssStateCode_of_halted_true hh] at hsc; omega
          | false => rw [bssStateCode_of_halted_false hh] at hsc; omega
      have hpcEq : cfg.pc = entry.2 := by
        dsimp only [sc] at hsc
        rw [bssStateCode_of_halted_none hHalt] at hsc
        omega
      have hinst : M.code[cfg.pc]? = some entry.1 := by rw [hpcEq]; exact hget.2
      rw [eval_instrStepTerm M m hw hRB hfree Z ρ tg ix vs hk hs hZ hinst hHalt]
      simp [hsc, target]
    · have hne : (sc : ℝ) ≠ (entry.2 : ℝ) := by exact_mod_cast hsc
      simp [hsc, hne]
  have hPreVals : ∀ (cIdx newPC : ℕ),
      (sc = cIdx →
        (if tupleVal (fun i => ρ (tg i)) = 0 then (newPC : ℝ)
         else if tupleVal (fun i => ρ (tg i)) = 1 then (cfg.head : ℝ)
         else if tupleVal (fun i => ρ (tg i)) = 2 then cfg.regs (tupleVal fun i => ρ (ix i))
         else if tupleVal (fun i => ρ (tg i)) = 3 then cfg.tape (tupleVal fun i => ρ (ix i))
         else 0) = target) →
      (FFP0Term.mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat (cIdx : ℚ)))
        (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat (newPC : ℚ)),
                .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
                .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
                .mul (tEqReal (tTupleRank tg) (.rat 3))
                  (tLookupZ (.rat 3) (tTupleRank ix) vs) ])).eval
          w (.cons Z .nil) ρ =
        some (if sc = cIdx then target else 0) := by
    intro cIdx newPC hmatch
    have hEq := eval_tEqReal (vb := (cIdx : ℝ)) w (.cons Z .nil) ρ
      (tLookupZ (.rat 0) (.rat 0) vs) (.rat (cIdx : ℚ)) hPCEv (by simp)
    simp only [FFP0Term.eval_mul, hEq, hStay newPC, optMul_some_some, Option.some.injEq]
    by_cases hsc : sc = cIdx
    · simp [hsc, hmatch hsc]
    · have hne : (sc : ℝ) ≠ (cIdx : ℝ) := by exact_mod_cast hsc
      simp [hsc, hne]
  have hC : sc = C →
      (if tupleVal (fun i => ρ (tg i)) = 0 then ((C + 2 : ℕ) : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 1 then (cfg.head : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 2 then cfg.regs (tupleVal fun i => ρ (ix i))
       else if tupleVal (fun i => ρ (tg i)) = 3 then cfg.tape (tupleVal fun i => ρ (ix i))
       else 0) = target := by
    intro hsc
    have hHalt : cfg.halted = none := by
      dsimp only [sc] at hsc
      cases hh : cfg.halted with
      | none => rfl
      | some b => cases b with
        | true => rw [bssStateCode_of_halted_true hh] at hsc; omega
        | false => rw [bssStateCode_of_halted_false hh] at hsc; omega
    have hge : C ≤ cfg.pc := by
      dsimp only [sc] at hsc; rw [bssStateCode_of_halted_none hHalt] at hsc; omega
    have hnone : M.toReal.code[cfg.pc]? = none :=
      List.getElem?_eq_none (by rw [BSSMachine.toReal_code_length]; exact hge)
    have hStep : M.toReal.run ∅ (bitsToReals w) [] (k + 1) = { cfg with halted := some false } := by
      rw [BSSMachine.run_succ, BSSMachine.step_of_none hHalt hnone]
    dsimp only [target]
    set t := tupleVal fun i => ρ (tg i)
    rcases t with _ | _ | _ | _ | t'
    · simp [hStep, bssStateCode_of_halted_false (cfg := { cfg with halted := some false }) rfl, C]
    · simp [hStep]
    · simp [hStep]
    · simp [hStep]
    · rw [bssCfgVal_of_ge_four M w (k + 1) (t' + 4) _ (by omega)]; simp
  have hC1 : sc = C + 1 →
      (if tupleVal (fun i => ρ (tg i)) = 0 then ((C + 1 : ℕ) : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 1 then (cfg.head : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 2 then cfg.regs (tupleVal fun i => ρ (ix i))
       else if tupleVal (fun i => ρ (tg i)) = 3 then cfg.tape (tupleVal fun i => ρ (ix i))
       else 0) = target := by
    intro hsc
    have hHalt : cfg.halted = some true := by
      dsimp only [sc] at hsc
      cases hh : cfg.halted with
      | none => rw [bssStateCode_of_halted_none hh] at hsc; omega
      | some b => cases b with
        | true => rfl
        | false => rw [bssStateCode_of_halted_false hh] at hsc; omega
    have hStep : M.toReal.run ∅ (bitsToReals w) [] (k + 1) = cfg := by
      rw [BSSMachine.run_succ, BSSMachine.step_of_halted hHalt]
    dsimp only [target]
    set t := tupleVal fun i => ρ (tg i)
    rcases t with _ | _ | _ | _ | t'
    · simp [hStep, bssStateCode_of_halted_true hHalt, C]
    · simp [hStep]
    · simp [hStep]
    · simp [hStep]
    · rw [bssCfgVal_of_ge_four M w (k + 1) (t' + 4) _ (by omega)]; simp
  have hC2 : sc = C + 2 →
      (if tupleVal (fun i => ρ (tg i)) = 0 then ((C + 2 : ℕ) : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 1 then (cfg.head : ℝ)
       else if tupleVal (fun i => ρ (tg i)) = 2 then cfg.regs (tupleVal fun i => ρ (ix i))
       else if tupleVal (fun i => ρ (tg i)) = 3 then cfg.tape (tupleVal fun i => ρ (ix i))
       else 0) = target := by
    intro hsc
    have hHalt : cfg.halted = some false := by
      dsimp only [sc] at hsc
      cases hh : cfg.halted with
      | none => rw [bssStateCode_of_halted_none hh] at hsc; omega
      | some b => cases b with
        | false => rfl
        | true => rw [bssStateCode_of_halted_true hh] at hsc; omega
    have hStep : M.toReal.run ∅ (bitsToReals w) [] (k + 1) = cfg := by
      rw [BSSMachine.run_succ, BSSMachine.step_of_halted hHalt]
    dsimp only [target]
    set t := tupleVal fun i => ρ (tg i)
    rcases t with _ | _ | _ | _ | t'
    · simp [hStep, bssStateCode_of_halted_false hHalt, C]
    · simp [hStep]
    · simp [hStep]
    · simp [hStep]
    · rw [bssCfgVal_of_ge_four M w (k + 1) (t' + 4) _ (by omega)]; simp
  let vals : List ℝ :=
    [ if sc = C then target else 0,
      if sc = C + 1 then target else 0,
      if sc = C + 2 then target else 0 ] ++
    M.code.zipIdx.map fun entry => if sc = entry.2 then target else 0
  have hSumEv : (tSum ([ .mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat (C : ℚ)))
          (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 2 : ℕ) : ℚ)),
                  .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ]),
        .mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat ((C + 1 : ℕ) : ℚ)))
          (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 1 : ℕ) : ℚ)),
                  .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 3)) (tLookupZ (.rat 3) (tTupleRank ix) vs) ]),
        .mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat ((C + 2 : ℕ) : ℚ)))
          (tSum [ .mul (tEqReal (tTupleRank tg) (.rat 0)) (.rat ((C + 2 : ℕ) : ℚ)),
                  .mul (tEqReal (tTupleRank tg) (.rat 1)) (tLookupZ (.rat 1) (.rat 0) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 2)) (tLookupZ (.rat 2) (tTupleRank ix) vs),
                  .mul (tEqReal (tTupleRank tg) (.rat 3))
                    (tLookupZ (.rat 3) (tTupleRank ix) vs) ]) ] ++
      M.code.zipIdx.map fun entry =>
        .mul (tEqReal (tLookupZ (.rat 0) (.rat 0) vs) (.rat (entry.2 : ℚ)))
          (instrStepTerm m C tg ix vs entry.1))).eval w (.cons Z .nil) ρ = some vals.sum := by
    refine eval_tSum w (.cons Z .nil) ρ _ vals (by simp [vals]) fun i hi => ?_
    rcases i with _ | _ | _ | i'
    · simpa [vals] using hPreVals C (C + 2) hC
    · simpa [vals] using hPreVals (C + 1) (C + 1) hC1
    · simpa [vals] using hPreVals (C + 2) (C + 2) hC2
    · have hi' : i' < M.code.zipIdx.length := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_zipIdx] at hi ⊢
        omega
      simpa [vals, List.getElem_cons_succ, hi'] using
        hCodeBranch (M.code.zipIdx[i']'hi') (List.getElem_mem hi')
  rw [hSumEv]
  congr 1
  have hZipSum : (M.code.zipIdx.map fun entry => if sc = entry.2 then target else 0).sum =
      if sc < C then target else 0 := by
    have hmap : (M.code.zipIdx.map fun entry => if sc = entry.2 then target else 0) =
        (List.range C).map fun j => if sc = j then target else 0 := by
      refine List.ext_getElem (by simp [C]) fun j hj1 hj2 => ?_
      simp [List.getElem_zipIdx]
    rw [hmap]
    clear hmap
    induction C with
    | zero => simp
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        ih]
      by_cases h1 : sc < N
      · have h2 : sc ≠ N := by omega
        have h3 : sc < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : sc = N
        · subst h2; simp
        · have h3 : ¬ sc < N + 1 := by omega
          simp [h1, h2, h3]
  have hscLe : sc ≤ C + 2 := Nat.le_of_lt_succ (bssStateCode_lt C cfg)
  simp only [vals, List.cons_append, List.nil_append, List.sum_cons, hZipSum]
  by_cases hlt : sc < C
  · have h1 : sc ≠ C := by omega
    have h2 : sc ≠ C + 1 := by omega
    have h3 : sc ≠ C + 2 := by omega
    simp [hlt, h1, h2, h3, target]
  · have : sc = C ∨ sc = C + 1 ∨ sc = C + 2 := by omega
    rcases this with h | h | h <;> simp [h, target]

private theorem eval_stepValTerm_none {d : ℕ} {w : List Bool} (hw : 2 ≤ w.length)
    (Z : (Fin (simArity m) → Fin w.length) → Option ℝ) (ρ : Fin d → Fin w.length)
    (tg : Fin 2 → Fin d) (ix vs : Fin m → Fin d)
    (hZnone : Z (pack3Fin (tupleOfVal (by omega) 2 0) (tupleOfVal (by omega) m 0)
      (fun i => ρ (vs i))) = none) :
    (stepValTerm M m tg ix vs).eval w (.cons Z .nil) ρ = none := by
  have hn : 0 < w.length := by omega
  have h4 : 4 ≤ w.length ^ 2 := by nlinarith
  have hm_pos : 0 < w.length ^ m := Nat.pow_pos hn
  have hPCNone : (tLookupZ (.rat 0) (.rat 0) vs).eval w (.cons Z .nil) ρ = none :=
    eval_tLookupZ_none (c := 0) (j := 0) hn Z .nil ρ (.rat 0) (.rat 0) vs (by omega) hm_pos
      (by simp) (by simp) hZnone
  rw [eval_stepValTerm]
  exact eval_tGuard_none w (.cons Z .nil) ρ _ _ hPCNone

/-- Main fixed-point simulation invariant: after `k` iterations of `simFPBody`, `Z^{(k)}` agrees
with `bssCfgVal` on all time steps `< k` and is `none` on all time steps `≥ k`. -/
private theorem fpIter_simFPBody_eq {w : List Bool} (hw : 2 ≤ w.length)
    (hRB : M.numRegs + 2 ≤ w.length ^ m) (hfree : M.IsOracleFree) (k : ℕ) :
    ∀ x : Fin (simArity m) → Fin w.length,
      let tg : Fin 2 → Fin w.length :=
        fun i => x ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩
      let ix : Fin m → Fin w.length :=
        fun i => x ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩
      let vt : Fin m → Fin w.length :=
        fun i => x ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩
      fpIter (fun Z y => (simFPBody M m).eval w (.cons Z .nil) (Fin.append Fin.elim0 y)) k x =
        if tupleVal vt < k then some (bssCfgVal M w (tupleVal vt) (tupleVal tg) (tupleVal ix))
        else none := by
  have hn : 0 < w.length := by omega
  let F : ((Fin (simArity m) → Fin w.length) → Option ℝ) →
      (Fin (simArity m) → Fin w.length) → Option ℝ :=
    fun Z y => (simFPBody M m).eval w (.cons Z .nil) (Fin.append Fin.elim0 y)
  induction k with
  | zero => intro x; simp
  | succ k ih =>
    intro x
    let tg : Fin 2 → Fin w.length :=
      fun i => x ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩
    let ix : Fin m → Fin w.length :=
      fun i => x ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩
    let vt : Fin m → Fin w.length :=
      fun i => x ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩
    change optCoalesce (fpIter F k x) (F (fpIter F k) x) =
      if tupleVal vt < k + 1 then some (bssCfgVal M w (tupleVal vt) (tupleVal tg) (tupleVal ix))
      else none
    have hprev := ih x
    change fpIter F k x =
      if tupleVal vt < k then some (bssCfgVal M w (tupleVal vt) (tupleVal tg) (tupleVal ix))
      else none at hprev
    by_cases hlt : tupleVal vt < k
    · have hlt' : tupleVal vt < k + 1 := by omega
      simp only [hlt, ↓reduceIte] at hprev
      simp only [hlt', ↓reduceIte]
      rw [hprev]; rfl
    · simp only [hlt, ↓reduceIte] at hprev
      rw [hprev, optCoalesce_none]
      have htg0 : (fun i : Fin 2 =>
          Fin.append (Fin.elim0 : Fin 0 → Fin w.length) x
            (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i)) = tg := by
        funext i
        have h1 : fpBlock (d := 0 + simArity m) 0 2
            (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0 ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [h1, Fin.append_right]
      have hix0 : (fun i : Fin m =>
          Fin.append (Fin.elim0 : Fin 0 → Fin w.length) x
            (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i)) = ix := by
        funext i
        have h1 : fpBlock (d := 0 + simArity m) 2 m
            (by change 2 + m ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0 ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [h1, Fin.append_right]
      have hvt0 : (fun i : Fin m =>
          Fin.append (Fin.elim0 : Fin 0 → Fin w.length) x
            (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i)) = vt := by
        funext i
        have h1 : fpBlock (d := 0 + simArity m) (2 + m) m
            (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0
              ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [h1, Fin.append_right]
      have hShift (s : Fin m → Fin w.length) :
          (fun i : Fin 2 => Fin.append (Fin.append Fin.elim0 x) s
            (Fin.castAdd m (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i))) = tg ∧
          (fun i : Fin m => Fin.append (Fin.append Fin.elim0 x) s
            (Fin.castAdd m (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i))) = ix ∧
          (fun i : Fin m => Fin.append (Fin.append Fin.elim0 x) s
            (Fin.castAdd m
              (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i))) = vt ∧
          (fun i : Fin m => Fin.append (Fin.append Fin.elim0 x) s
            (fpBlock (0 + simArity m) m le_rfl i)) = s := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · funext i; rw [Fin.append_left]; exact congrFun htg0 i
        · funext i; rw [Fin.append_left]; exact congrFun hix0 i
        · funext i; rw [Fin.append_left]; exact congrFun hvt0 i
        · funext i
          have h1 : fpBlock (d := 0 + simArity m + m) (0 + simArity m) m le_rfl i =
              Fin.natAdd (0 + simArity m) i := by ext; simp
          rw [h1, Fin.append_right]
      by_cases ht0 : tupleVal vt = 0
      · have hk0 : k = 0 := by omega
        subst hk0
        simp only [ht0, Nat.zero_add, Nat.zero_lt_one, ↓reduceIte]
        have hMin : (dfoTupleIsMin
            (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega))).eval w
            (Fin.append Fin.elim0 x) = true := by
          rw [eval_dfoTupleIsMin, hvt0]; exact ht0
        have hInit := eval_initValTerm M m hn (fpIter F 0) (Fin.append Fin.elim0 x)
          (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega))
          (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega))
        rw [htg0, hix0] at hInit
        have hRead0 : (tReadAt m (.chi (dfoTupleSucc (fpBlock (0 + simArity m) m le_rfl)
            (fun i => Fin.castAdd m
              (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i))))
            (stepValTerm M m
              (fun i => Fin.castAdd m (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i))
              (fun i => Fin.castAdd m (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i))
              (fpBlock (0 + simArity m) m le_rfl))).eval w
            (.cons (fpIter F 0) .nil) (Fin.append Fin.elim0 x) = some 0 := by
          refine eval_tReadAt_allZero (Nat.pow_pos hn) _ _ _ _ fun s => ?_
          have hSucc : (dfoTupleSucc (fpBlock (0 + simArity m) m le_rfl)
              (fun i => Fin.castAdd m
                (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i))).eval w
              (Fin.append (Fin.append Fin.elim0 x) s) = false := by
            rw [Bool.eq_false_iff]; intro heq
            rw [eval_dfoTupleSucc, (hShift s).2.2.1, (hShift s).2.2.2] at heq
            omega
          simp only [FFP0Term.eval_chi, hSucc, Bool.false_eq_true, ↓reduceIte]
        change (simFPBody M m).eval w (.cons (fpIter F 0) .nil) (Fin.append Fin.elim0 x) = _
        rw [eval_simFPBody, hMin, hInit, hRead0]
        simp
      · have hMinF : (dfoTupleIsMin
            (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega))).eval w
            (Fin.append Fin.elim0 x) = false := by
          rw [Bool.eq_false_iff]; intro heq
          rw [eval_dfoTupleIsMin, hvt0] at heq; exact ht0 heq
        let s₀ : Fin m → Fin w.length := tupleOfVal hn m (tupleVal vt - 1)
        have hs0_tv : tupleVal s₀ = tupleVal vt - 1 :=
          tupleVal_tupleOfVal hn m (tupleVal vt - 1) (by have := tupleVal_lt vt; omega)
        have hSel (s : Fin m → Fin w.length) :
            (FFP0Term.chi (dfoTupleSucc (fpBlock (0 + simArity m) m le_rfl)
              (fun i => Fin.castAdd m
                (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i)))).eval w
              (.cons (fpIter F k) .nil) (Fin.append (Fin.append Fin.elim0 x) s) =
              some (if s = s₀ then 1 else 0) := by
          simp only [FFP0Term.eval_chi]
          congr 1
          by_cases hs : s = s₀
          · subst hs
            have hT : (dfoTupleSucc (fpBlock (0 + simArity m) m le_rfl)
                (fun i => Fin.castAdd m
                  (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i))).eval w
                (Fin.append (Fin.append Fin.elim0 x) s₀) = true := by
              rw [eval_dfoTupleSucc, (hShift s₀).2.2.1, (hShift s₀).2.2.2, hs0_tv]; omega
            simp only [hT, ↓reduceIte]
          · have hF : (dfoTupleSucc (fpBlock (0 + simArity m) m le_rfl)
                (fun i => Fin.castAdd m
                  (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i))).eval w
                (Fin.append (Fin.append Fin.elim0 x) s) = false := by
              rw [Bool.eq_false_iff]; intro heq
              rw [eval_dfoTupleSucc, (hShift s).2.2.1, (hShift s).2.2.2] at heq
              exact hs (tupleVal_injective (by rw [hs0_tv]; omega))
            simp only [hs, hF, Bool.false_eq_true, ↓reduceIte]
        by_cases hteq : tupleVal vt = k
        · have hlt' : tupleVal vt < k + 1 := by omega
          simp only [hlt', ↓reduceIte]
          have hZAt : ∀ tg' : Fin 2 → Fin w.length, ∀ ix' : Fin m → Fin w.length,
              fpIter F k (pack3Fin tg' ix' (fun i =>
                Fin.append (Fin.append Fin.elim0 x) s₀
                  (fpBlock (0 + simArity m) m le_rfl i))) =
              some (bssCfgVal M w (k - 1) (tupleVal tg') (tupleVal ix')) := by
            intro tg' ix'
            rw [(hShift s₀).2.2.2]
            have hih := ih (pack3Fin tg' ix' s₀)
            have h1 : (fun i : Fin 2 =>
                pack3Fin tg' ix' s₀ ⟨i.val, by have := i.isLt; omega⟩) =
                tg' := by funext i; simp
            have h2 : (fun i : Fin m =>
                pack3Fin tg' ix' s₀
                  ⟨2 + i.val, by have := i.isLt; omega⟩) =
                ix' := by funext i; simp
            have h3 : (fun i : Fin m =>
                pack3Fin tg' ix' s₀
                  ⟨2 + m + i.val, by have := i.isLt; omega⟩) =
                s₀ := by funext i; simp
            dsimp only at hih
            rw [h1, h2, h3, hs0_tv, hteq] at hih
            change fpIter F k (pack3Fin tg' ix' s₀) = _ at hih
            simpa [show k - 1 < k by omega] using hih
          have hStepEv := eval_stepValTerm_some M m hw hRB hfree (fpIter F k)
            (Fin.append (Fin.append Fin.elim0 x) s₀)
            (fun i => Fin.castAdd m (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i))
            (fun i => Fin.castAdd m (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i))
            (fpBlock (0 + simArity m) m le_rfl)
            (k := k - 1) (by have := tupleVal_lt vt; omega)
            (by rw [(hShift s₀).2.2.2, hs0_tv, hteq]) hZAt
          rw [(hShift s₀).1, (hShift s₀).2.1, show k - 1 + 1 = tupleVal vt by omega] at hStepEv
          have hRead := eval_tReadAt_unique w (.cons (fpIter F k) .nil) (Fin.append Fin.elim0 x)
            _ _ s₀ hSel hStepEv
          change (simFPBody M m).eval w (.cons (fpIter F k) .nil) (Fin.append Fin.elim0 x) = _
          rw [eval_simFPBody]
          simp only [hMinF, Bool.false_eq_true, ↓reduceIte, optMul_zero_left]
          rw [hRead, optAdd_zero_left]
        · have hnotlt' : ¬ tupleVal vt < k + 1 := by omega
          simp only [hnotlt', ↓reduceIte]
          have hZnone : fpIter F k (pack3Fin (tupleOfVal hn 2 0) (tupleOfVal hn m 0)
              (fun i => Fin.append (Fin.append Fin.elim0 x) s₀
                (fpBlock (0 + simArity m) m le_rfl i))) = none := by
            rw [(hShift s₀).2.2.2]
            have hih := ih (pack3Fin (tupleOfVal hn 2 0) (tupleOfVal hn m 0) s₀)
            have h3 : (fun i : Fin m =>
                pack3Fin (tupleOfVal hn 2 0) (tupleOfVal hn m 0) s₀
                  ⟨2 + m + i.val, by have := i.isLt; omega⟩) =
                s₀ := by funext i; simp
            dsimp only at hih
            rw [h3, hs0_tv] at hih
            change fpIter F k (pack3Fin (tupleOfVal hn 2 0) (tupleOfVal hn m 0) s₀) = _ at hih
            simpa [show ¬ tupleVal vt - 1 < k by omega] using hih
          have hStepNone := eval_stepValTerm_none M m hw (fpIter F k)
            (Fin.append (Fin.append Fin.elim0 x) s₀)
            (fun i => Fin.castAdd m (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i))
            (fun i => Fin.castAdd m (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i))
            (fpBlock (0 + simArity m) m le_rfl) hZnone
          have hRead := eval_tReadAt_none w (.cons (fpIter F k) .nil) (Fin.append Fin.elim0 x)
            _ _ s₀ (by simpa only [↓reduceIte] using hSel s₀) hStepNone
          change (simFPBody M m).eval w (.cons (fpIter F k) .nil) (Fin.append Fin.elim0 x) = _
          rw [eval_simFPBody]
          simp only [hMinF, Bool.false_eq_true, ↓reduceIte, optMul_zero_left]
          rw [hRead, optAdd_zero_left]

/-- Main closed `FFP^0` term evaluating `M` at time `p.eval |w|` on inputs of length `≥ 2`.
When `boolMode = false`, outputs `M.toReal.outputAt (bitsToReals w) (p.eval w.length)`;
when `boolMode = true`, outputs `some 1` iff `M` accepts and `some 0` otherwise. -/
private def simMainTerm (p : Polynomial ℕ) (boolMode : Bool) : FFP0Term [] 0 :=
  let C := M.code.length
  let vTg : Fin 2 → Fin (0 + simArity m) := fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega)
  let vIx : Fin m → Fin (0 + simArity m) := fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega)
  let vt : Fin m → Fin (0 + simArity m) :=
    fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega)
  let selPC : FFP0Term [] (0 + simArity m) :=
    .mul (.mul (tIsZero (tTupleRank vTg)) (tIsZero (tTupleRank vIx)))
      (tEqReal (tTupleRank vt) (tPoly p tLen))
  let selReg0 : FFP0Term [] (0 + simArity m) :=
    .mul (.mul (tEqReal (tTupleRank vTg) (.rat 2)) (tIsZero (tTupleRank vIx)))
      (tEqReal (tTupleRank vt) (tPoly p tLen))
  let zCall : FFP0Term [] (0 + simArity m) :=
    .fixpoint (simArity m)
      ((simFPBody M m).liftVars
        (fun i => Fin.natAdd (0 + simArity m) (Fin.cast (Nat.zero_add _) i)))
      (fun i => Fin.cast (Nat.zero_add _).symm i)
  let pcAtT : FFP0Term [] 0 := tReadAt (simArity m) selPC zCall
  let reg0AtT : FFP0Term [] 0 := tReadAt (simArity m) selReg0 zCall
  let isAcc : FFP0Term [] 0 := tEqReal pcAtT (.rat ((C + 1 : ℕ) : ℚ))
  if boolMode then isAcc
  else .add (.mul isAcc reg0AtT) (.mul (.sub (.rat 1) isAcc) (.div (.rat 1) (.rat 0)))

private theorem eval_simMainTerm (p : Polynomial ℕ) (boolMode : Bool)
    (hfree : M.IsOracleFree) {w : List Bool} (hw : 2 ≤ w.length)
    (hpB : p.eval w.length + 2 ≤ w.length ^ m) (hRB : M.numRegs + 2 ≤ w.length ^ m) :
    (simMainTerm M m p boolMode).eval w .nil Fin.elim0 =
      if boolMode then
        some (if (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted = some true
          then 1 else 0)
      else M.toReal.outputAt (bitsToReals w) (p.eval w.length) := by
  have hn : 0 < w.length := by omega
  have h4 : 4 ≤ w.length ^ 2 := by nlinarith
  have hm_pos : 0 < w.length ^ m := Nat.pow_pos hn
  have hTlt : p.eval w.length < w.length ^ m := by omega
  have hPowLe : w.length ^ m ≤ w.length ^ simArity m :=
    Nat.pow_le_pow_right hn (by change m ≤ 2 + m + m; omega)
  let zBody : FFP0Term [simArity m] (0 + simArity m + simArity m) :=
    (simFPBody M m).liftVars (fun i => Fin.natAdd (0 + simArity m) (Fin.cast (Nat.zero_add _) i))
  have hzCall (u : Fin (simArity m) → Fin w.length) :
      (FFP0Term.fixpoint (simArity m) zBody (fun i => Fin.cast (Nat.zero_add _).symm i)).eval w
          .nil (Fin.append Fin.elim0 u) =
        some (bssCfgVal M w
          (tupleVal fun i : Fin m =>
            u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩)
          (tupleVal fun i : Fin 2 =>
            u ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩)
          (tupleVal fun i : Fin m =>
            u ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩)) := by
    simp only [FFP0Term.eval_fixpoint, fpFixpoint_apply]
    have hF : (fun Z x => zBody.eval w (.cons Z .nil) (Fin.append (Fin.append Fin.elim0 u) x)) =
        (fun Z x => (simFPBody M m).eval w (.cons Z .nil) (Fin.append Fin.elim0 x)) := by
      funext Z x
      dsimp only [zBody]
      rw [FFP0Term.eval_liftVars]
      congr 1; funext i
      simp only [Function.comp_def, Fin.append_right]
      have h1 : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add _) i) := by ext; simp
      conv_rhs => rw [h1, Fin.append_right]
    rw [hF]
    have hu : (fun i => Fin.append (Fin.elim0 : Fin 0 → Fin w.length) u
        (Fin.cast (Nat.zero_add _).symm i)) = u := by
      funext i; have h1 : Fin.cast (Nat.zero_add _).symm i = Fin.natAdd 0 i := by ext; simp
      rw [h1, Fin.append_right]
    rw [hu, fpIter_simFPBody_eq M m hw hRB hfree (w.length ^ simArity m) u]
    have hlt : tupleVal (fun i : Fin m =>
          u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) <
        w.length ^ simArity m := lt_of_lt_of_le (tupleVal_lt _) hPowLe
    simp [hlt]
  have hReadCfg (tgVal : ℕ) (htg : tgVal < w.length ^ 2) :
      (tReadAt (simArity m)
        (.mul (.mul (tEqReal (tTupleRank (fpBlock (d := 0 + simArity m) 0 2
              (by change 0 + 2 ≤ 0 + (2 + m + m); omega)))
            (.rat (tgVal : ℚ)))
          (tIsZero (tTupleRank (fpBlock (d := 0 + simArity m) 2 m
              (by change 2 + m ≤ 0 + (2 + m + m); omega)))))
          (tEqReal (tTupleRank (fpBlock (d := 0 + simArity m) (2 + m) m
              (by change 2 + m + m ≤ 0 + (2 + m + m); omega)))
            (tPoly p tLen)))
        (.fixpoint (simArity m) zBody (fun i => Fin.cast (Nat.zero_add _).symm i))).eval w .nil
          Fin.elim0 =
        some (bssCfgVal M w (p.eval w.length) tgVal 0) := by
    let u₀ : Fin (simArity m) → Fin w.length :=
      pack3Fin (tupleOfVal hn 2 tgVal) (tupleOfVal hn m 0) (tupleOfVal hn m (p.eval w.length))
    refine eval_tReadAt_unique w .nil Fin.elim0 _ _ u₀ (fun u => ?_) ?_
    · have h1 : (fun i : Fin 2 => Fin.append Fin.elim0 u
            (fpBlock 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i)) =
          fun i => u ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩ := by
        funext i
        have hi : fpBlock (d := 0 + simArity m) 0 2 (by change 0 + 2 ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0 ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [hi, Fin.append_right]
      have h2 : (fun i : Fin m => Fin.append Fin.elim0 u
            (fpBlock 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i)) =
          fun i => u ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩ := by
        funext i
        have hi : fpBlock (d := 0 + simArity m) 2 m (by change 2 + m ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0 ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [hi, Fin.append_right]
      have h3 : (fun i : Fin m => Fin.append Fin.elim0 u
            (fpBlock (2 + m) m (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i)) =
          fun i => u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩ :=
        by
        funext i
        have hi : fpBlock (d := 0 + simArity m) (2 + m) m
            (by change 2 + m + m ≤ 0 + (2 + m + m); omega) i =
            Fin.natAdd 0
              ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩ := by
          ext; simp
        rw [hi, Fin.append_right]
      simp only [FFP0Term.eval_mul]
      rw [eval_tEqReal (vb := (tgVal : ℝ)) w .nil (Fin.append Fin.elim0 u) _ _
            (eval_tTupleRank hn _ _ _) (by simp),
        eval_tIsZero w .nil (Fin.append Fin.elim0 u) _ (eval_tTupleRank hn _ _ _),
        eval_tEqReal w .nil (Fin.append Fin.elim0 u) _ _ (eval_tTupleRank hn _ _ _)
            (eval_tPoly w .nil _ p tLen w.length (eval_tLen hn _ _))]
      simp only [h1, h2, h3, optMul_some_some, Option.some.injEq]
      have hiff : u = u₀ ↔
          ((tupleVal (fun i : Fin 2 =>
              u ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩) : ℝ) = (tgVal : ℝ) ∧
           (tupleVal (fun i : Fin m =>
              u ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩) : ℝ) = 0 ∧
           (tupleVal (fun i : Fin m =>
              u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) : ℝ) =
             ((p.eval w.length : ℕ) : ℝ)) := by
        rw [Nat.cast_inj, Nat.cast_eq_zero, Nat.cast_inj]
        constructor
        · rintro rfl
          have a1 : (fun i : Fin 2 =>
              u₀ ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn 2 tgVal := by funext i; simp [u₀]
          have a2 : (fun i : Fin m =>
              u₀ ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn m 0 := by funext i; simp [u₀]
          have a3 : (fun i : Fin m =>
              u₀ ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn m (p.eval w.length) := by funext i; simp [u₀]
          rw [a1, a2, a3, tupleVal_tupleOfVal hn 2 tgVal htg, tupleVal_tupleOfVal hn m 0 hm_pos,
            tupleVal_tupleOfVal hn m (p.eval w.length) hTlt]
          exact ⟨rfl, rfl, rfl⟩
        · rintro ⟨a1, a2, a3⟩
          have b1 : (fun i : Fin 2 =>
              u ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn 2 tgVal :=
            tupleVal_injective (by rw [a1, tupleVal_tupleOfVal hn 2 tgVal htg])
          have b2 : (fun i : Fin m =>
              u ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn m 0 :=
            tupleVal_injective (by rw [a2, tupleVal_tupleOfVal hn m 0 hm_pos])
          have b3 : (fun i : Fin m =>
              u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) =
              tupleOfVal hn m (p.eval w.length) :=
            tupleVal_injective (by rw [a3, tupleVal_tupleOfVal hn m (p.eval w.length) hTlt])
          funext i
          by_cases h1' : i.val < 2
          · have hIdx : i = ⟨i.val, by change i.val < 2 + m + m; omega⟩ := by ext; rfl
            rw [hIdx]; dsimp only [u₀]
            rw [pack3Fin_apply_lt_two _ _ _ ⟨i.val, h1'⟩]
            exact congrFun b1 ⟨i.val, h1'⟩
          · by_cases h2' : i.val < 2 + m
            · have hj : i.val - 2 < m := by omega
              have hIdx : i = ⟨2 + (i.val - 2), by change 2 + (i.val - 2) < 2 + m + m; omega⟩ := by
                ext; dsimp only; omega
              rw [hIdx]; dsimp only [u₀]
              rw [pack3Fin_apply_two_add _ _ _ ⟨i.val - 2, hj⟩]
              exact congrFun b2 ⟨i.val - 2, hj⟩
            · have hiLt : i.val < 2 + m + m := i.isLt
              have hj : i.val - (2 + m) < m := by omega
              have hIdx : i = ⟨2 + m + (i.val - (2 + m)),
                  by change 2 + m + (i.val - (2 + m)) < 2 + m + m; omega⟩ := by
                ext; dsimp only; omega
              rw [hIdx]; dsimp only [u₀]
              rw [pack3Fin_apply_two_add_m_add _ _ _ ⟨i.val - (2 + m), hj⟩]
              exact congrFun b3 ⟨i.val - (2 + m), hj⟩
      by_cases hu' : u = u₀
      · obtain ⟨a1, a2, a3⟩ := hiff.mp hu'
        subst hu'; simp [a1, a2, a3]
      · by_cases a1 : (tupleVal (fun i : Fin 2 =>
            u ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩) : ℝ) = (tgVal : ℝ)
        · by_cases a2 : (tupleVal (fun i : Fin m =>
              u ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩) : ℝ) = 0
          · have a3 : (tupleVal (fun i : Fin m =>
                u ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) :
                  ℝ) ≠ ((p.eval w.length : ℕ) : ℝ) :=
              fun a3 => hu' (hiff.mpr ⟨a1, a2, a3⟩)
            simp [hu', a1, a2, a3]
          · simp [hu', a1, a2]
        · simp [hu', a1]
    · rw [hzCall u₀]
      have a1 : (fun i : Fin 2 =>
          u₀ ⟨i.val, by change i.val < 2 + m + m; have := i.isLt; omega⟩) =
          tupleOfVal hn 2 tgVal := by funext i; simp [u₀]
      have a2 : (fun i : Fin m =>
          u₀ ⟨2 + i.val, by change 2 + i.val < 2 + m + m; have := i.isLt; omega⟩) =
          tupleOfVal hn m 0 := by funext i; simp [u₀]
      have a3 : (fun i : Fin m =>
          u₀ ⟨2 + m + i.val, by change 2 + m + i.val < 2 + m + m; have := i.isLt; omega⟩) =
          tupleOfVal hn m (p.eval w.length) := by funext i; simp [u₀]
      rw [a1, a2, a3, tupleVal_tupleOfVal hn 2 tgVal htg, tupleVal_tupleOfVal hn m 0 hm_pos,
        tupleVal_tupleOfVal hn m (p.eval w.length) hTlt]
  have hPC : (tReadAt (simArity m)
      (.mul (.mul (tIsZero (tTupleRank (fpBlock (d := 0 + simArity m) 0 2
            (by change 0 + 2 ≤ 0 + (2 + m + m); omega))))
        (tIsZero (tTupleRank (fpBlock (d := 0 + simArity m) 2 m
            (by change 2 + m ≤ 0 + (2 + m + m); omega)))))
        (tEqReal (tTupleRank (fpBlock (d := 0 + simArity m) (2 + m) m
            (by change 2 + m + m ≤ 0 + (2 + m + m); omega)))
          (tPoly p tLen)))
      (.fixpoint (simArity m) zBody (fun i => Fin.cast (Nat.zero_add _).symm i))).eval w .nil
        Fin.elim0 =
      some (bssStateCode M.code.length (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)) : ℝ)
        := by
    have h0 := hReadCfg 0 (by omega)
    rw [bssCfgVal_zero] at h0
    exact h0
  have hReg0 : (tReadAt (simArity m)
      (.mul (.mul (tEqReal (tTupleRank (fpBlock (d := 0 + simArity m) 0 2
            (by change 0 + 2 ≤ 0 + (2 + m + m); omega))) (.rat 2))
        (tIsZero (tTupleRank (fpBlock (d := 0 + simArity m) 2 m
            (by change 2 + m ≤ 0 + (2 + m + m); omega)))))
        (tEqReal (tTupleRank (fpBlock (d := 0 + simArity m) (2 + m) m
            (by change 2 + m + m ≤ 0 + (2 + m + m); omega)))
          (tPoly p tLen)))
      (.fixpoint (simArity m) zBody (fun i => Fin.cast (Nat.zero_add _).symm i))).eval w .nil
        Fin.elim0 =
      some ((M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).regs 0) := by
    simpa using hReadCfg 2 (by omega)
  have hAccIff :
      (bssStateCode M.code.length (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)) : ℝ) =
        ((M.code.length + 1 : ℕ) : ℝ) ↔
      (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted = some true := by
    have hnat : bssStateCode M.code.length (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)) =
        M.code.length + 1 ↔
        (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted = some true := by
      cases hh : (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted with
      | none => rw [bssStateCode_of_halted_none hh]; simp; omega
      | some b => cases b with
        | true => rw [bssStateCode_of_halted_true hh]; simp
        | false => rw [bssStateCode_of_halted_false hh]; simp
    rw [← hnat]; exact_mod_cast Iff.rfl
  unfold simMainTerm
  have hIsAcc := eval_tEqReal (vb := ((M.code.length + 1 : ℕ) : ℝ)) w .nil Fin.elim0 _
    (.rat ((M.code.length + 1 : ℕ) : ℚ)) hPC (by simp)
  dsimp only [zBody] at hIsAcc hReg0
  dsimp only
  cases boolMode with
  | true =>
    simp only [↓reduceIte, hIsAcc, hAccIff]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, FFP0Term.eval_add, FFP0Term.eval_mul,
      FFP0Term.eval_sub, FFP0Term.eval_div, FFP0Term.eval_rat]
    rw [hIsAcc, hReg0]
    simp only [hAccIff]
    cases hh : (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted with
    | none => simp [BSSMachine.outputAt_of_halted_none hh]
    | some b => cases b with
      | true => simp [BSSMachine.outputAt_of_halted_true hh]
      | false => simp [BSSMachine.outputAt_of_halted_false hh]

end SimFP

private def combineSmallAndMain (tEmpty tSingle0 tSingle1 tMain : FFP0Term [] 0) : FFP0Term [] 0 :=
  .add (.mul (.chi dfoIsEmpty) tEmpty)
    (.add (.mul (.chi dfoIsSingle0) tSingle0)
      (.add (.mul (.chi dfoIsSingle1) tSingle1)
        (.mul (.chi dfoHasTwo) tMain)))

private theorem eval_combineSmallAndMain (tEmpty tSingle0 tSingle1 tMain : FFP0Term [] 0)
    (w : List Bool) :
    (combineSmallAndMain tEmpty tSingle0 tSingle1 tMain).eval w .nil Fin.elim0 =
      if w = [] then tEmpty.eval w .nil Fin.elim0
      else if w = [false] then tSingle0.eval w .nil Fin.elim0
      else if w = [true] then tSingle1.eval w .nil Fin.elim0
      else tMain.eval w .nil Fin.elim0 := by
  unfold combineSmallAndMain
  simp only [FFP0Term.eval_add, FFP0Term.eval_mul, FFP0Term.eval_chi]
  by_cases hw : 2 ≤ w.length
  · have hne0 : w ≠ [] := by intro h; subst h; simp only [List.length_nil] at hw; omega
    have hne10 : w ≠ [false] := by
      intro h; subst h; simp only [List.length_cons, List.length_nil] at hw; omega
    have hne11 : w ≠ [true] := by
      intro h; subst h; simp only [List.length_cons, List.length_nil] at hw; omega
    have e0 : (dfoIsEmpty (d := 0)).eval w Fin.elim0 = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_dfoIsEmpty]; exact hne0
    have e10 : (dfoIsSingle0 (d := 0)).eval w Fin.elim0 = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle0]; exact hne10
    have e11 : (dfoIsSingle1 (d := 0)).eval w Fin.elim0 = false := by
      rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle1]; exact hne11
    have e2 : (dfoHasTwo (d := 0)).eval w Fin.elim0 = true := (eval_dfoHasTwo w Fin.elim0).mpr hw
    simp [hne0, hne10, hne11, e0, e10, e11, e2]
  · have hcases : w = [] ∨ w = [false] ∨ w = [true] := by
      cases w with
      | nil => exact Or.inl rfl
      | cons b t =>
        cases t with
        | nil => cases b <;> simp
        | cons _ _ => simp only [List.length_cons] at hw; omega
    rcases hcases with rfl | rfl | rfl
    · have e0 : (dfoIsEmpty (d := 0)).eval [] Fin.elim0 = true :=
        (eval_dfoIsEmpty [] Fin.elim0).mpr rfl
      have e10 : (dfoIsSingle0 (d := 0)).eval [] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle0]; simp
      have e11 : (dfoIsSingle1 (d := 0)).eval [] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle1]; simp
      have e2 : (dfoHasTwo (d := 0)).eval [] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoHasTwo]; simp
      simp [e0, e10, e11, e2]
    · have e0 : (dfoIsEmpty (d := 0)).eval [false] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsEmpty]; simp
      have e10 : (dfoIsSingle0 (d := 0)).eval [false] Fin.elim0 = true :=
        (eval_dfoIsSingle0 [false] Fin.elim0).mpr rfl
      have e11 : (dfoIsSingle1 (d := 0)).eval [false] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle1]; simp
      have e2 : (dfoHasTwo (d := 0)).eval [false] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoHasTwo]; simp
      simp [e0, e10, e11, e2]
    · have e0 : (dfoIsEmpty (d := 0)).eval [true] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsEmpty]; simp
      have e10 : (dfoIsSingle0 (d := 0)).eval [true] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoIsSingle0]; simp
      have e11 : (dfoIsSingle1 (d := 0)).eval [true] Fin.elim0 = true :=
        (eval_dfoIsSingle1 [true] Fin.elim0).mpr rfl
      have e2 : (dfoHasTwo (d := 0)).eval [true] Fin.elim0 = false := by
        rw [Bool.eq_false_iff, ne_eq, eval_dfoHasTwo]; simp
      simp [e0, e10, e11, e2]

private noncomputable def smallOutputTerm (M : RationalBSSMachine) (hfree : M.IsOracleFree)
    (p : Polynomial ℕ) (w : List Bool) :
    {t : FFP0Term [] 0 // ∀ w', t.eval w' .nil Fin.elim0 =
      M.toReal.outputAt (bitsToReals w) (p.eval w.length)} := by
  classical
  cases h : (M.toReal.run ∅ (bitsToReals w) [] (p.eval w.length)).halted with
  | none =>
    exact ⟨.div (.rat 1) (.rat 0), fun _ => by simp [BSSMachine.outputAt_of_halted_none h]⟩
  | some b =>
    cases b with
    | false =>
      exact ⟨.div (.rat 1) (.rat 0), fun _ => by simp [BSSMachine.outputAt_of_halted_false h]⟩
    | true =>
      have hrat := (deterministic_rationalBSS_values_rat M hfree w (p.eval w.length)).1 0
      exact ⟨.rat (Classical.choose hrat), fun _ => by
        simp [BSSMachine.outputAt_of_halted_true h, ← Classical.choose_spec hrat]⟩

/-- **Forward direction of Theorem 4 (`PolyTimeBSSPartialFunc ⊆ FFP0`)**: every partial real
function computable in polynomial time by a constant-free (`ℚ`-constant, oracle-free) BSS machine
is definable in `FFP^0` on ranked discrete `ℝ`-structures. -/
theorem PolyTimeBSSPartialFunc_subset_FFP0 : PolyTimeBSSPartialFunc ⊆ FFP0 := by
  rintro f ⟨M, hfree, p, hM⟩
  obtain ⟨m, _, hBnd⟩ := exists_fp_exp_bound p M.numRegs
  let t0 := (smallOutputTerm M hfree p []).1
  let t10 := (smallOutputTerm M hfree p [false]).1
  let t11 := (smallOutputTerm M hfree p [true]).1
  refine ⟨combineSmallAndMain t0 t10 t11 (simMainTerm M m p false), fun w => ?_⟩
  rw [eval_combineSmallAndMain]
  by_cases hw0 : w = []
  · subst hw0; simp only [↓reduceIte, t0, (smallOutputTerm M hfree p []).2, (hM []).2]
  · by_cases hw10 : w = [false]
    · subst hw10; simp only [hw0, ↓reduceIte, t10, (smallOutputTerm M hfree p [false]).2,
        (hM [false]).2]
    · by_cases hw11 : w = [true]
      · subst hw11; simp only [hw0, hw10, ↓reduceIte, t11, (smallOutputTerm M hfree p [true]).2,
          (hM [true]).2]
      · have hw2 : 2 ≤ w.length := by
          cases w with
          | nil => exact absurd rfl hw0
          | cons b rest =>
            cases rest with
            | nil => cases b <;> simp_all
            | cons _ _ => simp
        obtain ⟨hpB, hRB, _⟩ := hBnd w.length hw2
        simp only [hw0, hw10, hw11, ↓reduceIte]
        rw [eval_simMainTerm M m p false hfree hw2 hpB hRB]
        simp [(hM w).2]

/-- Total-function specialization: every total real function computable in polynomial time by a
constant-free BSS machine is definable in `FFP^0`. -/
theorem PolyTimeBSSFunc_subset_FFP0Total : PolyTimeBSSFunc ⊆ FFP0Total :=
  fun _ hf => PolyTimeBSSPartialFunc_subset_FFP0 hf

/-- **Forward direction of Theorem 4 for decision problems (`BP(P_R^0) ⊆ FP^0`)**: every language in
`BP(P_R^0)` has its characteristic function definable in `FFP^0`. -/
theorem BP_PR0_subset_FP0 : BP_PR0 ⊆ FP0 := by
  classical
  rintro L ⟨M, hfree, p, hM⟩
  obtain ⟨m, _, hBnd⟩ := exists_fp_exp_bound p M.numRegs
  let t0 : FFP0Term [] 0 := if ([] : List Bool) ∈ L then .rat 1 else .rat 0
  let t10 : FFP0Term [] 0 := if [false] ∈ L then .rat 1 else .rat 0
  let t11 : FFP0Term [] 0 := if [true] ∈ L then .rat 1 else .rat 0
  refine ⟨combineSmallAndMain t0 t10 t11 (simMainTerm M m p true), fun w => ?_⟩
  have heval : (combineSmallAndMain t0 t10 t11 (simMainTerm M m p true)).eval w .nil Fin.elim0 =
      some (if w ∈ L then 1 else 0) := by
    rw [eval_combineSmallAndMain]
    by_cases hw0 : w = []
    · subst hw0; simp only [↓reduceIte, t0]; split_ifs <;> simp
    · by_cases hw10 : w = [false]
      · subst hw10; simp only [hw0, ↓reduceIte, t10]; split_ifs <;> simp
      · by_cases hw11 : w = [true]
        · subst hw11; simp only [hw0, hw10, ↓reduceIte, t11]; split_ifs <;> simp
        · have hw2 : 2 ≤ w.length := by
            cases w with
            | nil => exact absurd rfl hw0
            | cons b rest =>
              cases rest with
              | nil => cases b <;> simp_all
              | cons _ _ => simp
          obtain ⟨hpB, hRB, _⟩ := hBnd w.length hw2
          simp only [hw0, hw10, hw11, ↓reduceIte]
          rw [eval_simMainTerm M m p true hfree hw2 hpB hRB]
          simp only [↓reduceIte, Option.some.injEq]
          by_cases hmem : w ∈ L
          · have hacc := (hM w).1 hmem
            rw [BSSMachine.decidesIn_iff] at hacc
            simp [hmem, hacc]
          · have hrej := (hM w).2 hmem
            rw [BSSMachine.decidesIn_iff] at hrej
            simp [hmem, hrej]
  exact ⟨fun hmem => by simpa [hmem] using heval, fun hnot => by simpa [hnot] using heval⟩

end Papers.arxiv_2502_00680
