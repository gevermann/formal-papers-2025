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

public import Papers.arxiv_2502_00680.BSSArithDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness of BSS-to-`QPS⁰` Arithmetization

This module proves soundness (`arithmetizeBSSCore_sound`) of the degree-`≤ 2` BSS arithmetization
defined in `BSSArithDefs`.

## Main results

* `Papers.arxiv_2502_00680.arithmetizeBSSCore_sound`
-/

public section

namespace Papers.arxiv_2502_00680

/-- Configuration-matching invariant at step `t`. -/
@[expose] def MatchesAt (L : ArithLayout) (x : Fin L.numVars → ℝ) (t : ℕ)
    (cfg : BSSConfig) : Prop :=
  (∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0) ∧
  (∀ h < L.H, padVal x (L.vHead t h) = if h = cfg.head then 1 else 0) ∧
  (∀ r < L.R, padVal x (L.vReg t r) = cfg.regs r) ∧
  (∀ j < L.W, padVal x (L.vTape t j) = cfg.tape j) ∧
  (∀ q < L.Q, padVal x (L.vQlen t q) = if q = cfg.qlen then 1 else 0) ∧
  (∀ q < L.Q, padVal x (L.vQtape t q) = cfg.qtape q)

/-! ### Soundness helper lemmas -/

/-- Helper: oracle-query constraints in `stepOraclePolys` force `spec.Matches cfg.currentQuery`. -/
private theorem eval_stepOracle_sound (M : RationalBSSMachine) {L : ArithLayout}
    (hLC : L.C = M.code.length) {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig}
    {spec : StepQuerySpec} (hql_ltQ : cfg.qlen < L.Q)
    (hSt : ∀ s < L.S, padVal x (L.vState t s) = if s = configStateIdx L.C cfg then 1 else 0)
    (hQl : ∀ q < L.Q, padVal x (L.vQlen t q) = if q = cfg.qlen then 1 else 0)
    (hQt : ∀ q < L.Q, padVal x (L.vQtape t q) = cfg.qtape q)
    (hOra_all : ∀ p ∈ stepOraclePolys M L spec t, p.eval x = 0)
    (hh : cfg.halted = none)
    (hcodeR : ∃ nY nN, M.toReal.code[cfg.pc]? = some (.queryOracle nY nN)) :
    spec.Matches cfg.currentQuery := by
  obtain ⟨nY, nN, hcodeR⟩ := hcodeR
  rw [toReal_code_getElem?] at hcodeR
  cases hcode : M.code[cfg.pc]? with
  | none => simp [hcode] at hcodeR
  | some inst =>
    rw [hcode, Option.map_some, Option.some.injEq] at hcodeR
    cases inst with
    | queryOracle nY' nN' =>
      have hOraSum : ∀ (filt : ℕ × BSSInstr ℚ → Option ℕ) (g f : ℕ → ℝ),
          (∀ p, filt p = match p.2 with | .queryOracle _ _ => some p.1 | _ => none) →
          (∀ i, g i = padVal x (L.vState t i) * f i) →
          (((indexedCode M).filterMap filt).map g).sum = f cfg.pc := by
        intro filt g f hfilt hg
        rw [sum_filterMap_eq_sum_map]
        refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
          ((sum_ic_state_mul M hLC hSt fun p =>
            match p.2 with | .queryOracle _ _ => f p.1 | _ => 0).trans ?_)
        · rw [hfilt p]; cases p.2 <;> simp [hg]
        · rw [hh, hcode]
      cases hspec : spec with
      | bitQuery b ans =>
        rw [hspec] at hOra_all
        by_cases hblt : b.length < L.Q
        · rw [stepOraclePolys_bitQuery_lt M L b ans t hblt] at hOra_all
          have hpLen := hOra_all _ List.mem_cons_self
          rw [eval_eq_padVal] at hpLen
          simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
            Rat.cast_neg, one_mul, neg_one_mul] at hpLen
          rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring),
            hOraSum _ _ (fun _ => -(padVal x (L.vQlen t b.length)))
              (fun p => by cases p.2 <;> rfl) (fun _ => by ring),
            hQl b.length hblt] at hpLen
          have hqlen_eq : b.length = cfg.qlen := by
            by_contra hne; rw [ite_eq_right hne] at hpLen; linarith
          rw [StepQuerySpec.matches_bitQuery]
          refine List.ext_getElem (by simp [hqlen_eq]) fun j hj₁ hj₂ => ?_
          have hjlt : j < b.length := by simpa [hqlen_eq] using hj₁
          have hpBit := hOra_all _ (by
            simp only [List.mem_cons, List.mem_map, List.mem_range]
            right; exact ⟨j, hjlt, rfl⟩)
          rw [eval_eq_padVal] at hpBit
          simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
            one_mul] at hpBit
          have hgd : b.getD j false = b[j]'hjlt := by
            simp [List.getD_eq_getElem?_getD, hjlt]
          rw [hOraSum _ _ (fun _ => -(if b[j]'hjlt then (1 : ℝ) else 0))
              (fun p => by cases p.2 <;> rfl)
              (fun _ => by rw [hgd]; split_ifs <;> simp),
            hOraSum _ _ (fun _ => padVal x (L.vQtape t j))
              (fun p => by cases p.2 <;> rfl) (fun _ => rfl),
            hQt j (by omega)] at hpBit
          simp only [BSSConfig.currentQuery_getElem, bitsToReals_getElem]
          linarith
        · rw [stepOraclePolys_bitQuery_ge M L b ans t hblt] at hOra_all
          have hp0 := hOra_all _ List.mem_cons_self
          rw [eval_eq_padVal] at hp0
          simp only [Rat.cast_zero, zero_add, List.map_nil, List.sum_nil, add_zero,
            List.map_map, Function.comp_def, Rat.cast_one, one_mul] at hp0
          rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring)]
            at hp0
          linarith
      | nonBit k =>
        rw [hspec] at hOra_all
        by_cases hklt : k < L.Q
        · rw [stepOraclePolys_nonBit_lt M L k t hklt] at hOra_all
          have hpGt := hOra_all _ List.mem_cons_self
          have hpDiff := hOra_all _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hpInv := hOra_all _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          rw [eval_eq_padVal] at hpGt hpInv
          simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
            Rat.cast_neg, one_mul, neg_one_mul] at hpGt hpInv
          rw [sum_flatMap_eq_sum_map] at hpGt
          have hinner : ∀ i,
              (((List.range L.Q).filter fun q => k < q).map fun q =>
                -(padVal x (L.vState t i)) * padVal x (L.vQlen t q)).sum =
              padVal x (L.vState t i) *
                (-(((List.range L.Q).filter fun q => k < q).map fun q =>
                  padVal x (L.vQlen t q)).sum) := by
            intro i
            induction ((List.range L.Q).filter fun q => k < q) with
            | nil => simp
            | cons q qs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
          rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring),
            hOraSum _ _ (fun _ => -(((List.range L.Q).filter fun q => k < q).map fun q =>
              padVal x (L.vQlen t q)).sum)
              (fun p => by cases p.2 <;> rfl)
              (fun i => by
                have := hinner i
                simpa [List.map_map, Function.comp_def] using this)] at hpGt
          have hcongr : (((List.range L.Q).filter fun q => k < q).map fun q =>
              padVal x (L.vQlen t q)).sum =
              (((List.range L.Q).filter fun q => k < q).map fun q =>
                if q = cfg.qlen then (1 : ℝ) else 0).sum := by
            refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
            exact hQl q (List.mem_range.mp (List.mem_filter.mp hq).1)
          rw [hcongr, list_sum_filter_gt_oneHot hql_ltQ] at hpGt
          have hkl : k < cfg.qlen := by
            by_contra hge; rw [ite_eq_right hge] at hpGt; linarith
          have hdiff := (eval_qpAssign_eq_zero x _ _ _ _).mp hpDiff
          simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            Rat.cast_neg, Rat.cast_one, zero_add, add_zero, one_mul, neg_one_mul] at hdiff
          rw [hQt k hklt] at hdiff
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
            at hpInv
          rw [hOraSum _ _ (fun _ => (-1 : ℝ)) (fun p => by cases p.2 <;> rfl)
            (fun _ => by ring)] at hpInv
          have hne : cfg.qtape k ≠ 0 ∧ cfg.qtape k ≠ 1 := by
            constructor <;> intro heq <;> rw [heq] at hdiff <;>
              (have : padVal x (L.vAux t aNbDiff) = 0 := by linarith;
               rw [this] at hpInv; linarith)
          rw [StepQuerySpec.matches_nonBit]
          refine ⟨by simp [hkl], ?_, ?_⟩
          · rw [BSSConfig.currentQuery_getElem]; exact hne.1
          · rw [BSSConfig.currentQuery_getElem]; exact hne.2
        · rw [stepOraclePolys_nonBit_ge M L k t hklt] at hOra_all
          have hp0 := hOra_all _ List.mem_cons_self
          rw [eval_eq_padVal] at hp0
          simp only [Rat.cast_zero, zero_add, List.map_nil, List.sum_nil, add_zero,
            List.map_map, Function.comp_def, Rat.cast_one, one_mul] at hp0
          rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring)]
            at hp0
          linarith
    | _ => simp at hcodeR

/-- Helper: tape-transition constraints in `stepTapePolys` force next-step tape agreement. -/
private theorem eval_stepTape_sound (M : RationalBSSMachine) {L : ArithLayout}
    {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig} (ans : Bool)
    (hhd_ltH : cfg.head < L.H)
    (hTp : ∀ j < L.W, padVal x (L.vTape t j) = cfg.tape j)
    (hDoSt : ∀ h < L.H, padVal x (L.vDoSt t h) =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.store _ _) => if h = cfg.head then 1 else 0
        | _ => 0)
    (hStoreVal : padVal x (L.vAux t aStoreVal) =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with | some (.store r _) => cfg.regs r | _ => 0)
    (hTap_all : ∀ p ∈ stepTapePolys L t, p.eval x = 0)
    {j : ℕ} (hj : j < L.W) :
    padVal x (L.vTape (t + 1) j) = (M.toReal.stepAns ans cfg).tape j := by
  have hp : ((stepTapePolys L t)[j]'(by rw [stepTapePolys_length]; exact hj)).eval x = 0 :=
    hTap_all _ (List.getElem_mem _)
  rw [stepTapePolys_getElem L t j hj] at hp
  by_cases hjH : j < L.H
  · rw [ite_eq_left hjH] at hp
    have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
    simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hv
    rw [hv, hTp j hj, hDoSt j hjH, hStoreVal]
    cases hh : cfg.halted with
    | some _ => simp [BSSMachine.stepAns_of_halted hh]
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none => simp [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
      | some inst =>
        rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
        cases inst with
        | store r _ => simp only [BSSInstr.map_store]; by_cases hjh : j = cfg.head <;> simp [hjh]
        | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp
        | _ => simp
  · rw [ite_eq_right hjH] at hp
    have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
    simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Rat.cast_one, one_mul] at hv
    rw [hv, hTp j hj]
    have hjne : j ≠ cfg.head := by omega
    cases hh : cfg.halted with
    | some _ => simp [BSSMachine.stepAns_of_halted hh]
    | none =>
      cases hcode : M.code[cfg.pc]? with
      | none => simp [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
      | some inst =>
        rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
        cases inst with
        | store r _ => simp [hjne]
        | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> rfl
        | _ => simp

/-- Helper: query-tape transition constraints in `stepQueryTransPolys` force next-step `qtape`. -/
private theorem eval_stepQtape_sound (M : RationalBSSMachine) {L : ArithLayout}
    {x : Fin L.numVars → ℝ} {t : ℕ} {cfg : BSSConfig} (ans : Bool)
    (hQt : ∀ q < L.Q, padVal x (L.vQtape t q) = cfg.qtape q)
    (hDoPu : ∀ q < L.Q, padVal x (L.vDoPu t q) =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with
        | some (.queryPush _ _) => if q = cfg.qlen then 1 else 0
        | _ => 0)
    (hPushVal : padVal x (L.vAux t aPushVal) =
      match cfg.halted with
      | some _ => 0
      | none => match M.code[cfg.pc]? with | some (.queryPush r _) => cfg.regs r | _ => 0)
    (hQry_all : ∀ p ∈ stepQueryTransPolys M L t, p.eval x = 0)
    {q : ℕ} (hq : q < L.Q) :
    padVal x (L.vQtape (t + 1) q) = (M.toReal.stepAns ans cfg).qtape q := by
  have hp : ((stepQueryTransPolys M L t)[L.Q + q]'(by rw [stepQueryTransPolys_length]; omega)).eval
      x = 0 := hQry_all _ (List.getElem_mem _)
  rw [stepQueryTransPolys_getElem_qtape M L t q hq] at hp
  have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
  simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul] at hv
  rw [hv, hQt q hq, hDoPu q hq, hPushVal]
  cases hh : cfg.halted with
  | some _ => simp [BSSMachine.stepAns_of_halted hh]
  | none =>
    cases hcode : M.code[cfg.pc]? with
    | none => simp [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
    | some inst =>
      rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
      cases inst with
      | queryPush r _ =>
        simp only [BSSInstr.map_queryPush]; by_cases hqq : q = cfg.qlen <;> simp [hqq]
      | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp
      | _ => simp

/-! ### Soundness theorem -/

/-- Soundness direction of `arithmetizeBSSCore`: any real solution matching input `y` induces a
witness `z` under which `M.toReal` accepts `(y, z)` in `T` steps matching `sched`. -/
theorem arithmetizeBSSCore_sound (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) (y : List ℝ) (hy : y.length = n)
    (x : Fin (ArithLayout.of M n T).numVars → ℝ)
    (hinput : ∀ i : Fin n,
      x ⟨(ArithLayout.of M n T).vTape 0 (i.val + 1),
        (ArithLayout.of M n T).vTape_lt (Nat.zero_le T)
          ((ArithLayout.lt_W_iff _ _).mpr (Or.inl (by rw [ArithLayout.of_n]; omega)))⟩ =
        y[i.val]'(by omega))
    (hsol : ∀ p ∈ (arithmetizeBSSCore M n T sched).polys, p.eval x = 0) :
    ∃ z : List ℝ, M.toReal.AcceptsWithSched sched y z T := by
  let L := ArithLayout.of M n T
  have hLC : L.C = M.code.length := rfl
  have hLR : L.R = M.numRegs := rfl
  have hLn : L.n = n := rfl
  have hLT : L.T = T := rfl
  let z : List ℝ := List.ofFn fun h : Fin L.H => padVal x (L.vWit h.val)
  have hwit_eq : ∀ h < L.H, (BSSConfig.init y z).wit h = padVal x (L.vWit h) := by
    intro h hh; rw [BSSConfig.init_wit_apply]; simp [z, hh]
  have hinit_all : ∀ p ∈ initPolys L, p.eval x = 0 := fun p hp =>
    hsol p ((mem_arithmetizeBSSCore_iff M n T sched p).mpr (Or.inl hp))
  have hstep_all : ∀ t < T, ∀ p ∈ stepPolys M L sched t, p.eval x = 0 := fun t ht p hp =>
    hsol p ((mem_arithmetizeBSSCore_iff M n T sched p).mpr (Or.inr (Or.inl ⟨t, ht, hp⟩)))
  have hfinal : (qpConst (L.vState T (L.C + 1)) 1).eval x = 0 :=
    hsol _ ((mem_arithmetizeBSSCore_iff M n T sched _).mpr (Or.inr (Or.inr rfl)))
  have hInv : ∀ t ≤ T,
      MatchesAt L x t (M.toReal.runWithSched sched y z t) ∧
      M.toReal.AllQueriesMatch sched y z t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun k hk => by omega⟩
      · intro s hs
        have hp : qpConst (L.vState 0 s) (if s = clampPC L.C 0 then 1 else 0) ∈ initPolys L :=
          (mem_initPolys_iff L _).mpr (Or.inl ⟨s, hs, rfl⟩)
        have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
        rw [BSSMachine.runWithSched_zero, configStateIdx_of_halted_none (BSSConfig.init_halted y z),
          BSSConfig.init_pc]
        by_cases h0 : s = clampPC L.C 0 <;> simpa [h0] using hv
      · intro h hh
        have hp : qpConst (L.vHead 0 h) (if h = 0 then 1 else 0) ∈ initPolys L :=
          (mem_initPolys_iff L _).mpr (Or.inr (Or.inl ⟨h, hh, rfl⟩))
        have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
        rw [BSSMachine.runWithSched_zero, BSSConfig.init_head]
        by_cases h0 : h = 0 <;> simpa [h0] using hv
      · intro r hr
        have hp : qpConst (L.vReg 0 r) 0 ∈ initPolys L :=
          (mem_initPolys_iff L _).mpr (Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩)))
        have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
        simpa using hv
      · intro j hj
        by_cases hj0 : j = 0
        · subst hj0
          have hp : qpConst (L.vTape 0 0) (L.n : ℚ) ∈ initPolys L :=
            (mem_initPolys_iff L _).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
          have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
          simp [hy, hLn, hv]
        · by_cases hjn : j ≤ n
          · have hlt : j - 1 < n := by omega
            have hidx := hinput ⟨j - 1, hlt⟩
            have hj1 : j - 1 + 1 = j := by omega
            have hv : padVal x (L.vTape 0 j) = y[j - 1]'(by omega) := by
              rw [padVal_of_lt x (L.vTape_lt (Nat.zero_le T) hj)]
              simpa [hj1] using hidx
            rw [BSSMachine.runWithSched_zero, BSSConfig.init_tape_apply]
            simp [hj0, show j - 1 < y.length by omega, hv]
          · have hp : qpConst (L.vTape 0 j) 0 ∈ initPolys L :=
              (mem_initPolys_iff L _).mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, by omega, rfl⟩)))))
            have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
            rw [BSSMachine.runWithSched_zero, BSSConfig.init_tape_apply]
            simp [hj0, show ¬ j - 1 < y.length by omega, hv]
      · intro q hq
        have hp : qpConst (L.vQlen 0 q) (if q = 0 then 1 else 0) ∈ initPolys L :=
          (mem_initPolys_iff L _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hq, rfl⟩))))))
        have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
        rw [BSSMachine.runWithSched_zero, BSSConfig.init_qlen]
        by_cases h0 : q = 0 <;> simpa [h0] using hv
      · intro q hq
        have hp : qpConst (L.vQtape 0 q) 0 ∈ initPolys L :=
          (mem_initPolys_iff L _).mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, rfl⟩))))))
        have hv := (eval_qpConst_eq_zero x _ _).mp (hinit_all _ hp)
        simpa using hv
    | succ t ih =>
      intro ht1
      have ht : t < T := Nat.lt_of_succ_le ht1
      obtain ⟨⟨hSt, hHd, hRg, hTp, hQl, hQt⟩, hQM⟩ := ih (Nat.le_of_lt ht)
      set cfg := M.toReal.runWithSched sched y z t
      let spec := sched.getD t (.nonBit 0)
      have hhd_le : cfg.head ≤ t := (M.toReal.runWithSched_head_and_qlen_le sched y z t).1
      have hql_le : cfg.qlen ≤ t := (M.toReal.runWithSched_head_and_qlen_le sched y z t).2
      have hhd_ltH : cfg.head < L.H := (L.lt_H_iff _).mpr (by omega)
      have hql_ltQ : cfg.qlen < L.Q := (L.lt_Q_iff _).mpr (by omega)
      have hstep := hstep_all t ht
      have hAux_all : ∀ p ∈ stepAuxPolys M L t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr (Or.inl hp))
      have hOra_all : ∀ p ∈ stepOraclePolys M L spec t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr (Or.inr (Or.inl hp)))
      have hSta_all : ∀ p ∈ stepStatePolys M L spec t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr (Or.inr (Or.inr (Or.inl hp))))
      have hHed_all : ∀ p ∈ stepHeadPolys M L t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
      have hReg_all : ∀ p ∈ stepRegPolys M L t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))))
      have hTap_all : ∀ p ∈ stepTapePolys L t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp)))))))
      have hQry_all : ∀ p ∈ stepQueryTransPolys M L t, p.eval x = 0 := fun p hp =>
        hstep p ((mem_stepPolys_iff M L sched t p).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp)))))))
      -- Auxiliary scalars
      have hHeadVal : padVal x (L.vAux t aHeadVal) = cfg.tape cfg.head := by
        have hp : (qpAssign (L.vAux t aHeadVal) 0 []
            ((List.range L.H).map fun h => ((L.vHead t h, L.vTape t h), (1 : ℚ)))).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add,
          List.map_map, Function.comp_def, Rat.cast_one, one_mul] at hv
        rw [hv]
        have hcongr :
            ((List.range L.H).map fun h => padVal x (L.vHead t h) * padVal x (L.vTape t h)).sum =
            ((List.range L.H).map fun h =>
              (if h = cfg.head then (1 : ℝ) else 0) * cfg.tape h).sum := by
          refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
          have hhH : h < L.H := List.mem_range.mp hh
          have hhW : h < L.W := (L.lt_W_iff h).mpr (Or.inr ((L.lt_H_iff h).mp hhH))
          rw [hHd h hhH, hTp h hhW]
        rw [hcongr, list_sum_range_oneHot hhd_ltH cfg.tape]
      have hWitVal : padVal x (L.vAux t aWitVal) = cfg.wit cfg.head := by
        have hp : (qpAssign (L.vAux t aWitVal) 0 []
            ((List.range L.H).map fun h => ((L.vHead t h, L.vWit h), (1 : ℚ)))).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add,
          List.map_map, Function.comp_def, Rat.cast_one, one_mul] at hv
        rw [hv]
        have hcongr :
            ((List.range L.H).map fun h => padVal x (L.vHead t h) * padVal x (L.vWit h)).sum =
            ((List.range L.H).map fun h =>
              (if h = cfg.head then (1 : ℝ) else 0) * padVal x (L.vWit h)).sum := by
          refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
          rw [hHd h (List.mem_range.mp hh)]
        rw [hcongr, list_sum_range_oneHot hhd_ltH (fun h => padVal x (L.vWit h)),
          ← hwit_eq cfg.head hhd_ltH, ← M.toReal.runWithSched_wit sched y z t]
      have hDivDen : padVal x (L.vAux t aDivDen) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.div _ _ b _) => cfg.regs b | _ => 0 := by
        have hp : (qpAssign (L.vAux t aDivDen) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .div _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr (Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .div _ _ b _ => padVal x (L.vReg t b) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | div _ _ b _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_div] at hreg
              exact hRg b (by omega)
            | _ => rfl
      have hDivNum : padVal x (L.vAux t aDivNum) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.div _ a _ _) => cfg.regs a | _ => 0 := by
        have hp : (qpAssign (L.vAux t aDivNum) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .div _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr (Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .div _ a _ _ => padVal x (L.vReg t a) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | div _ a _ _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_div] at hreg
              exact hRg a (by omega)
            | _ => rfl
      have hDivOk_bool := (eval_qpBool_eq_zero x (L.vAux t aDivOk)).mp
        (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr (Or.inr <| Or.inr <| Or.inl rfl)))
      have hDivInv := (eval_qpMulEq_eq_zero x (L.vAux t aDivDen) (L.vAux t aDivInv)
        (L.vAux t aDivOk)).mp (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
          (Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)))
      have hDivCompl := (eval_qpComplMulZero_eq_zero x (L.vAux t aDivOk) (L.vAux t aDivDen)).mp
        (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)))
      have hDivQuot_eq := (eval_qpMulEq_eq_zero x (L.vAux t aDivNum) (L.vAux t aDivInv)
        (L.vAux t aDivQuot)).mp (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)))
      have hDivOk_val : padVal x (L.vAux t aDivOk) =
          if padVal x (L.vAux t aDivDen) = 0 then 0 else 1 := by
        split_ifs with hz
        · rw [hz, zero_mul] at hDivInv; exact hDivInv.symm
        · rcases hDivOk_bool with h0 | h1
          · rw [h0, sub_zero, one_mul] at hDivCompl; exact absurd hDivCompl hz
          · exact h1
      have hDivQuot_val : padVal x (L.vAux t aDivDen) ≠ 0 →
          padVal x (L.vAux t aDivQuot) =
            padVal x (L.vAux t aDivNum) / padVal x (L.vAux t aDivDen) := by
        intro hne
        rw [hDivOk_val, ite_eq_right hne] at hDivInv
        have hinv : padVal x (L.vAux t aDivInv) = (padVal x (L.vAux t aDivDen))⁻¹ := by
          field_simp [hne]; linarith
        rw [← hDivQuot_eq, hinv, div_eq_mul_inv]
      have hMulA : padVal x (L.vAux t aMulA) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.mul _ a _ _) => cfg.regs a | _ => 0 := by
        have hp : (qpAssign (L.vAux t aMulA) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .mul _ a _ _ => some ((L.vState t p.1, L.vReg t a), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .mul _ a _ _ => padVal x (L.vReg t a) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | mul _ a _ _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_mul] at hreg
              exact hRg a (by omega)
            | _ => rfl
      have hMulB : padVal x (L.vAux t aMulB) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.mul _ _ b _) => cfg.regs b | _ => 0 := by
        have hp : (qpAssign (L.vAux t aMulB) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .mul _ _ b _ => some ((L.vState t p.1, L.vReg t b), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .mul _ _ b _ => padVal x (L.vReg t b) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | mul _ _ b _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_mul] at hreg
              exact hRg b (by omega)
            | _ => rfl
      have hMulProd := ((eval_qpMulEq_eq_zero x (L.vAux t aMulA) (L.vAux t aMulB)
        (L.vAux t aMulProd)).mp (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
          (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
            Or.inl rfl)))).symm
      have hStoreVal : padVal x (L.vAux t aStoreVal) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.store r _) => cfg.regs r | _ => 0 := by
        have hp : (qpAssign (L.vAux t aStoreVal) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .store r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .store r _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | store r _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_store] at hreg
              exact hRg r (by omega)
            | _ => rfl
      have hBrVal : padVal x (L.vAux t aBrVal) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.branchGe r _ _) => cfg.regs r | _ => 0 := by
        have hp : (qpAssign (L.vAux t aBrVal) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .branchGe r _ _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .branchGe r _ _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | branchGe r _ _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_branchGe] at hreg
              exact hRg r (by omega)
            | _ => rfl
      have hBrGe_val : padVal x (L.vAux t aBrGe) =
          if 0 ≤ padVal x (L.vAux t aBrVal) then 1 else 0 := by
        have hbool := (eval_qpBool_eq_zero x (L.vAux t aBrGe)).mp
          (hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)))
        have hp1 : (QuadPoly.mk 0 [(L.vAux t aBrVal, -1)]
            [((L.vAux t aBrGe, L.vAux t aBrVal), 2),
              ((L.vAux t aBrSq, L.vAux t aBrSq), -1)]).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        have hp2 : (QuadPoly.mk (-1) [(L.vAux t aBrGe, 1)]
            [((L.vAux t aBrSq, L.vAux t aBrInv), 1)]).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl))
        rw [eval_eq_padVal] at hp1 hp2
        simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero, one_mul, neg_one_mul]
          at hp1 hp2
        have heq1 : (2 * padVal x (L.vAux t aBrGe) - 1) * padVal x (L.vAux t aBrVal) =
            padVal x (L.vAux t aBrSq) ^ 2 := by linarith
        have heq2 : padVal x (L.vAux t aBrSq) * padVal x (L.vAux t aBrInv) =
            1 - padVal x (L.vAux t aBrGe) := by linarith
        split_ifs with hge
        · rcases hbool with h0 | h1
          · rw [h0] at heq1 heq2
            have hsq0 : padVal x (L.vAux t aBrSq) ^ 2 = 0 := by
              linarith [sq_nonneg (padVal x (L.vAux t aBrSq))]
            have hsq : padVal x (L.vAux t aBrSq) = 0 := sq_eq_zero_iff.mp hsq0
            rw [hsq, zero_mul] at heq2; linarith
          · exact h1
        · rcases hbool with h0 | h1
          · exact h0
          · rw [h1] at heq1
            have : 0 ≤ padVal x (L.vAux t aBrVal) := by
              linarith [sq_nonneg (padVal x (L.vAux t aBrSq))]
            exact absurd this hge
      have hPushVal : padVal x (L.vAux t aPushVal) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with | some (.queryPush r _) => cfg.regs r | _ => 0 := by
        have hp : (qpAssign (L.vAux t aPushVal) 0 [] ((indexedCode M).filterMap fun p =>
            match p.2 with
            | .queryPush r _ => some ((L.vState t p.1, L.vReg t r), (1 : ℚ))
            | _ => none)).eval x = 0 :=
          hAux_all _ ((mem_stepAuxPolys_iff M L t _).mpr
            (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inl rfl))
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp hp
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .queryPush r _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | queryPush r _ =>
              have hreg := instr_regs_lt hcode; simp only [BSSInstr.maxReg_queryPush] at hreg
              exact hRg r (by omega)
            | _ => rfl
      have hDivW : ∀ r < L.R, padVal x (L.vDivW t r) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with
            | some (.div d _ b _) => if d = r ∧ cfg.regs b ≠ 0 then 1 else 0
            | _ => 0 := by
        intro r hr
        have hmem : (qpAssign (L.vDivW t r) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .div d _ _ _ => if d = r then some ((L.vState t p.1, L.vAux t aDivOk), (1 : ℚ))
                else none
              | _ => none)) ∈ stepAuxPolys M L t :=
          (mem_stepAuxPolys_iff M L t _).mpr (by
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inl ⟨r, hr, rfl⟩)
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp (hAux_all _ hmem)
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .div d _ _ _ => if d = r then padVal x (L.vAux t aDivOk) else 0 | _ => 0)
          (fun p => by cases p.2 <;> simp; split_ifs <;> simp)]
        cases hh : cfg.halted with
        | some _ => rfl
        | none =>
          cases hcode : M.code[cfg.pc]? with
          | none => rfl
          | some inst =>
            cases inst with
            | div d a b next =>
              rw [hDivOk_val, hDivDen, hh, hcode]
              by_cases hdr : d = r <;> by_cases hb : cfg.regs b = 0 <;> simp [hdr, hb]
            | _ => rfl
      have hDoSt : ∀ h < L.H, padVal x (L.vDoSt t h) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with
            | some (.store _ _) => if h = cfg.head then 1 else 0
            | _ => 0 := by
        intro h hh
        have hmem : (qpAssign (L.vDoSt t h) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .store _ _ => some ((L.vState t p.1, L.vHead t h), (1 : ℚ))
              | _ => none)) ∈ stepAuxPolys M L t :=
          (mem_stepAuxPolys_iff M L t _).mpr (by
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inl ⟨h, hh, rfl⟩)
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp (hAux_all _ hmem)
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .store _ _ => padVal x (L.vHead t h) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases M.code[cfg.pc]? with
          | none => rfl
          | some inst => cases inst with | store _ _ => exact hHd h hh | _ => rfl
      have hDoPu : ∀ q < L.Q, padVal x (L.vDoPu t q) =
          match cfg.halted with
          | some _ => 0
          | none => match M.code[cfg.pc]? with
            | some (.queryPush _ _) => if q = cfg.qlen then 1 else 0
            | _ => 0 := by
        intro q hq
        have hmem : (qpAssign (L.vDoPu t q) 0 []
            ((indexedCode M).filterMap fun p => match p.2 with
              | .queryPush _ _ => some ((L.vState t p.1, L.vQlen t q), (1 : ℚ))
              | _ => none)) ∈ stepAuxPolys M L t :=
          (mem_stepAuxPolys_iff M L t _).mpr (by
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr ⟨q, hq, rfl⟩)
        have hv := (eval_qpAssign_eq_zero x _ _ _ _).mp (hAux_all _ hmem)
        simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add] at hv
        rw [hv, eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
          | .queryPush _ _ => padVal x (L.vQlen t q) | _ => 0) (fun p => by cases p.2 <;> simp)]
        cases cfg.halted with
        | some _ => rfl
        | none =>
          cases M.code[cfg.pc]? with
          | none => rfl
          | some inst => cases inst with | queryPush _ _ => exact hQl q hq | _ => rfl
      -- Oracle query match at step `t`
      have hOra_t : cfg.halted = none →
          (∃ nY nN, M.toReal.code[cfg.pc]? = some (.queryOracle nY nN)) →
          spec.Matches cfg.currentQuery :=
        eval_stepOracle_sound M hLC hql_ltQ hSt hQl hQt hOra_all
      -- Assemble next-step `MatchesAt` using the shared RHS lemmas
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro s hs
        exact (eval_stepState_rhs M hLC spec hSt
          (fun hh d a b next hcode => by rw [hDivOk_val, hDivDen, hh, hcode])
          (fun hh r g l hcode => by rw [hBrGe_val, hBrVal, hh, hcode]) hs).mp
          (hSta_all _ (List.getElem_mem _))
      · intro h hh
        exact (eval_stepHead_rhs M hLC spec.answer ht hhd_le hSt hHd hh).mp
          (hHed_all _ (List.getElem_mem _))
      · intro r hr
        exact (eval_stepReg_rhs M hLC hLR spec.answer hSt hRg hDivW
          (fun hh d a b next hcode hb => by
            have hne : padVal x (L.vAux t aDivDen) ≠ 0 := by rw [hDivDen, hh, hcode]; exact hb
            rw [hDivQuot_val hne, hDivNum, hDivDen, hh, hcode])
          (fun hh d a b next hcode => by rw [hMulProd, hMulA, hMulB, hh, hcode])
          hHeadVal hWitVal hr).mp
          (hReg_all _ (List.getElem_mem _))
      · intro j hj
        exact eval_stepTape_sound M spec.answer hhd_ltH hTp hDoSt hStoreVal hTap_all hj
      · intro q hq
        exact (eval_stepQlen_rhs M hLC spec.answer hSt hQl hq).mp
          (hQry_all _ (List.getElem_mem _))
      · intro q hq
        exact eval_stepQtape_sound M spec.answer hQt hDoPu hPushVal hQry_all hq
      · intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact hQM k hlt
        · exact hOra_t
  obtain ⟨⟨hStT, _, _, _, _, _⟩, hQMT⟩ := hInv T le_rfl
  have hfin := (eval_qpConst_eq_zero x _ _).mp hfinal
  rw [hStT (L.C + 1) ((L.lt_S_iff _).mpr (by omega))] at hfin
  have hidx : L.C + 1 = configStateIdx L.C (M.toReal.runWithSched sched y z T) := by
    by_contra hne; rw [ite_eq_right hne] at hfin; norm_num at hfin
  have hacc : (M.toReal.runWithSched sched y z T).halted = some true := by
    cases hh : (M.toReal.runWithSched sched y z T).halted with
    | none =>
      rw [configStateIdx_of_halted_none hh] at hidx
      have := clampPC_le L.C (M.toReal.runWithSched sched y z T).pc
      omega
    | some b =>
      cases b
      · rw [configStateIdx_of_halted_false hh] at hidx; omega
      · rfl
  exact ⟨z, hQMT, hacc⟩

end Papers.arxiv_2502_00680
