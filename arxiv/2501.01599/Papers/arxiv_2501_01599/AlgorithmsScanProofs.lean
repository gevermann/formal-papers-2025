module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Emmanuel Pazmiño Pullas, Mark
   Siggers, "Reflexive Digraph Reconfiguration by Orientation Strings", arXiv:2501.01599,
   https://arxiv.org/abs/2501.01599. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01599.AlgorithmsIncStep
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Verification of `StreamSpec.toFinTM2` Full Scan Phase

This module proves `auxSpaceS_regs_le`, `inc_all_regs`, and `scan_phase_correct` for
`StreamSpec.toFinTM2`, establishing that scanning an input list `L` of length `m` followed by EOF
leaves all counters encoded in `encodeBinaryNat` in `≤ (5 * numRegs + 2) * (m + 1)` steps and
`≤ numRegs * (Nat.log2 (m + 1) + 1) + 1` auxiliary space.
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

section ScanPhaseProofs

variable {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)

private lemma evalScanPrefix_nil_local (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScanPrefix spec [] st regs = (st, regs) := rfl

private lemma evalScanPrefix_cons_local (a : α) (xs : List α) (st : spec.S)
    (regs : Fin numRegs → ℕ) :
    evalScanPrefix spec (a :: xs) st regs =
      let res := spec.onSym st a
      evalScanPrefix spec xs res.1 (fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

private lemma evalScan_nil_local (st : spec.S) (regs : Fin numRegs → ℕ) :
    evalScan spec [] st regs =
      let res := spec.onEOF st
      (res.1, fun r ↦ if res.2 r then regs r + 1 else regs r) := rfl

omit [Fintype α] in
lemma auxSpaceS_regs_le (S : SStk α numRegs) (regs : Fin numRegs → ℕ)
    (hO : S .output = []) (hC : S .carry = []) (hA : S .tmpA = []) (hB : S .tmpB = [])
    (hR : ∀ r : Fin numRegs, S (.reg r) = encodeBinaryNat (regs r))
    (m : ℕ) (hm : ∀ r : Fin numRegs, regs r ≤ m + 1) :
    auxSpaceS S ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 := by
  change (S .output).length + (S .carry).length + (S .tmpA).length + (S .tmpB).length +
      ∑ r : Fin numRegs, (S (.reg r)).length ≤ _
  rw [hO, hC, hA, hB]
  simp only [List.length_nil, add_zero, zero_add]
  calc ∑ r : Fin numRegs, (S (.reg r)).length
    _ ≤ ∑ _r : Fin numRegs, (Nat.log2 (m + 1) + 1) :=
        Finset.sum_le_sum fun r _ ↦ by rw [hR r]; exact length_encodeBinaryNat_le_of_le (hm r)
    _ = numRegs * (Nat.log2 (m + 1) + 1) := by simp
    _ ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 := Nat.le_succ _

/-- Full increment pass across all `numRegs` registers starting from `regIdx = 0`. -/
lemma inc_all_regs (inScan : Bool) (v : SVar spec)
    (hidx0 : v.regIdx = ⟨0, Nat.zero_lt_succ numRegs⟩)
    (regs : Fin numRegs → ℕ) (S : SStk α numRegs)
    (hRegs : ∀ r : Fin numRegs, S (.reg r) = encodeBinaryNat (regs r))
    (hOut : S .output = []) (hCarry : S .carry = []) (hA : S .tmpA = []) (hB : S .tmpB = [])
    (m : ℕ) (hm : ∀ r : Fin numRegs, regs r ≤ m) :
    let regs' : Fin numRegs → ℕ := fun r ↦ if v.incs r then regs r + 1 else regs r
    let cost := 1 + ∑ r : Fin numRegs,
      (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
    ∃ k ≤ cost, ∃ v',
      (flip bind (streamStep spec))^[k]
          (some ⟨some (if inScan then .scanInc else .eofInc), v, S⟩) =
        some ⟨some (if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩),
          v', fun k ↦ match k with
            | .reg r => encodeBinaryNat (regs' r)
            | j => S j⟩ ∧
      v'.st = v.st ∧ v'.eof = v.eof ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
            (some ⟨some (if inScan then .scanInc else .eofInc), v, S⟩) = some c_t →
        auxSpaceS c_t.stk ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1) := by
  intro regs' cost
  by_cases hnr : 0 < numRegs
  · have hloop : ∀ (j : ℕ) (_hj : j ≤ numRegs) (vj : SVar spec),
        vj.regIdx.val = j → vj.st = v.st → vj.incs = v.incs → vj.eof = v.eof →
        let regPrefix : Fin numRegs → ℕ := fun r ↦
          if r.val < j ∧ v.incs r then regs r + 1 else regs r
        let Sj : SStk α numRegs := fun k ↦ match k with
          | .reg r => encodeBinaryNat (regPrefix r)
          | s => S s
        let remCost := 1 + ∑ r : Fin numRegs,
          if j ≤ r.val then (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
          else 0
        ∃ k ≤ remCost, ∃ v',
          (flip bind (streamStep spec))^[k]
              (some ⟨some (if inScan then .scanInc else .eofInc), vj, Sj⟩) =
            some ⟨some (if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩),
              v', fun k ↦ match k with
                | .reg r => encodeBinaryNat (regs' r)
                | s => S s⟩ ∧
          v'.st = v.st ∧ v'.eof = v.eof ∧
          (∀ t ≤ k, ∀ c_t : SCfg spec,
            (flip bind (streamStep spec))^[t]
                (some ⟨some (if inScan then .scanInc else .eofInc), vj, Sj⟩) = some c_t →
            auxSpaceS c_t.stk ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1) := by
      intro j
      induction hrem : numRegs - j generalizing j with
      | zero =>
        intro hj vj hvj hst hincs heof regPrefix Sj remCost
        have hjEq : j = numRegs := by omega
        have hdone : streamStep spec ⟨some (if inScan then .scanInc else .eofInc), vj, Sj⟩ =
            some ⟨some (if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩),
              vj, Sj⟩ := by
          rw [stream_step_eq]
          cases inScan
          · change some (TM2.stepAux (incDispatchStmt spec false) vj Sj) = _
            rw [incDispatchStmt_of_pos spec false hnr]
            simp [TM2.stepAux, hvj, hjEq]
          · change some (TM2.stepAux (incDispatchStmt spec true) vj Sj) = _
            rw [incDispatchStmt_of_pos spec true hnr]
            simp [TM2.stepAux, hvj, hjEq]
        have hBound : auxSpaceS Sj ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 :=
          auxSpaceS_regs_le Sj regPrefix (by simp [Sj, hOut]) (by simp [Sj, hCarry])
            (by simp [Sj, hA]) (by simp [Sj, hB]) (fun _ ↦ rfl) m fun r ↦ by
            have hr := hm r; dsimp [regPrefix]; split_ifs <;> omega
        obtain ⟨hev1, hsp1⟩ := iterate_stream_one spec hdone hBound hBound
        have hSjEq : Sj = fun k ↦ match k with
            | StreamStack.reg r => encodeBinaryNat (regs' r)
            | s => S s := by
          funext k; cases k with
          | input | output | carry | tmpA | tmpB => rfl
          | reg r => simp [Sj, regPrefix, regs', hjEq]
        refine ⟨1, by simp [remCost], vj, ?_, hst, heof, hsp1⟩
        rw [hev1]
        exact congrArg (fun s : SStk α numRegs ↦ some ({ l := _, var := vj, stk := s } : SCfg spec))
          hSjEq
      | succ d ih =>
        intro hj vj hvj hst hincs heof regPrefix Sj remCost
        have hjlt : j < numRegs := by omega
        have hvjlt : vj.regIdx.val < numRegs := by omega
        let r₀ : Fin numRegs := ⟨vj.regIdx.val, hvjlt⟩
        have hr₀Val : r₀.val = j := hvj
        have hr₀NotLt : ¬ (r₀.val < j) := by omega
        have hregPrefix_r₀ : regPrefix r₀ = regs r₀ := by simp [regPrefix, hr₀NotLt]
        obtain ⟨k1, hk1, v1, hev1, hv1st, hv1incs, hv1eof, hv1idx, hsp1⟩ :=
          inc_step_single spec inScan hnr vj hvjlt regPrefix Sj (fun _ ↦ rfl)
            (by simp [Sj, hOut]) (by simp [Sj, hCarry]) (by simp [Sj, hA]) (by simp [Sj, hB]) m
            fun r ↦ by have hr := hm r; dsimp [regPrefix]; split_ifs <;> omega
        let regPrefixNext : Fin numRegs → ℕ := fun r ↦
          if r.val < j + 1 ∧ v.incs r then regs r + 1 else regs r
        let regs1 : Fin numRegs → ℕ :=
          if vj.incs r₀ then Function.update regPrefix r₀ (regPrefix r₀ + 1) else regPrefix
        change (flip bind (streamStep spec))^[k1] _ =
          some ⟨some (if inScan then .scanInc else .eofInc), v1,
            (fun k ↦ match k with
              | StreamStack.reg r => encodeBinaryNat (regs1 r)
              | j => Sj j : SStk α numRegs)⟩ at hev1
        have hNextEq : (fun k ↦ match k with
            | StreamStack.reg r => encodeBinaryNat (regs1 r)
            | j => Sj j : SStk α numRegs) =
            (fun k ↦ match k with
              | StreamStack.reg r => encodeBinaryNat (regPrefixNext r)
              | s => S s : SStk α numRegs) := by
          funext k; cases k with
          | input | output | carry | tmpA | tmpB => rfl
          | reg r =>
            apply congrArg encodeBinaryNat
            by_cases hr : r = r₀
            · rw [hr]
              have hlt1 : r₀.val < j + 1 := by omega
              dsimp only [regs1, regPrefix, regPrefixNext]
              rw [hincs]
              by_cases hv : v.incs r₀ = true
              · simp [hv, Function.update_self, hlt1, hr₀NotLt]
              · simp [hv, hlt1, hr₀NotLt]
            · have hneVal : r.val ≠ j := fun h ↦ hr (Fin.ext (by omega))
              have hltIff : r.val < j + 1 ↔ r.val < j := by omega
              dsimp only [regs1, regPrefix, regPrefixNext]
              by_cases hv : vj.incs r₀ = true
              · simp [hv, Function.update_of_ne hr, hltIff]
              · simp [hv, hltIff]
        rw [hNextEq] at hev1
        obtain ⟨k2, hk2, v', hev2, hv'st, hv'eof, hsp2⟩ := ih (j + 1) (by omega)
          (by omega) v1 (by simp [hv1idx, hvj]) (hv1st.trans hst) (hv1incs.trans hincs)
          (hv1eof.trans heof)
        obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev2 hsp2
        refine ⟨k1 + k2, ?_, v', hev, hv'st, hv'eof, fun t ht c_t hct ↦ ?_⟩
        · have hCostSum :
              (if vj.incs r₀ then 2 * tzBits (encodeBinaryNat (regPrefix r₀)) + 3 else 1) +
                (1 + ∑ r : Fin numRegs,
                  if j + 1 ≤ r.val then
                    (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
                  else 0) = remCost := by
            dsimp only [remCost]
            rw [hregPrefix_r₀, hincs]
            have hr0In : r₀ ∈ (Finset.univ : Finset (Fin numRegs)) := Finset.mem_univ r₀
            have hsumSplit : (∑ r : Fin numRegs,
                  if j ≤ r.val then
                    (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
                  else 0) =
                (if v.incs r₀ then 2 * tzBits (encodeBinaryNat (regs r₀)) + 3 else 1) +
                  ∑ r : Fin numRegs,
                    if j + 1 ≤ r.val then
                      (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
                    else 0 := by
              rw [← Finset.add_sum_erase Finset.univ _ hr0In]
              simp only [hr₀Val, le_refl, ↓reduceIte]
              congr 1
              rw [← Finset.add_sum_erase Finset.univ (fun r : Fin numRegs ↦
                if j + 1 ≤ r.val then
                  (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
                else 0) hr0In]
              simp only [hr₀Val, show ¬ (j + 1 ≤ j) by omega, ↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hne : r.val ≠ j := fun h ↦ Finset.ne_of_mem_erase hr (Fin.ext (by omega))
              have hge : j + 1 ≤ r.val ↔ j ≤ r.val := by omega
              simp [hge]
            rw [hsumSplit]; omega
          have hk1' : k1 ≤
              (if vj.incs r₀ then 2 * tzBits (encodeBinaryNat (regPrefix r₀)) + 3 else 1) := hk1
          omega
        · have hmax := hsp t ht c_t hct; rwa [max_self] at hmax
    obtain ⟨k, hk, v', hev, hv'st, hv'eof, hsp⟩ := hloop 0 (Nat.zero_le _) v
      (by simp [hidx0]) rfl rfl rfl
    have hS0Eq : (fun k ↦ match k with
        | StreamStack.reg r => encodeBinaryNat (if r.val < 0 ∧ v.incs r then regs r + 1 else regs r)
        | s => S s : SStk α numRegs) = S := by
      funext k; cases k with
      | input | output | carry | tmpA | tmpB => rfl
      | reg r => simp [hRegs r]
    have hRemEq : (1 + ∑ r : Fin numRegs,
        if 0 ≤ r.val then (if v.incs r then 2 * tzBits (encodeBinaryNat (regs r)) + 3 else 1)
        else 0) = cost := by simp [cost]
    rw [hS0Eq] at hev hsp; rw [hRemEq] at hk
    exact ⟨k, hk, v', hev, hv'st, hv'eof, hsp⟩
  · have hnr0 : numRegs = 0 := by omega
    subst hnr0
    have hdone : streamStep spec ⟨some (if inScan then .scanInc else .eofInc), v, S⟩ =
        some ⟨some (if inScan then .scan else .exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩),
          v, S⟩ := by
      rw [stream_step_eq]
      cases inScan
      · change some (TM2.stepAux (incDispatchStmt spec false) v S) = _
        rw [incDispatchStmt_of_zero spec false (by omega)]; simp [TM2.stepAux]
      · change some (TM2.stepAux (incDispatchStmt spec true) v S) = _
        rw [incDispatchStmt_of_zero spec true (by omega)]; simp [TM2.stepAux]
    have hBound : auxSpaceS S ≤ 0 * (Nat.log2 (m + 1) + 1) + 1 :=
      auxSpaceS_regs_le S regs hOut hCarry hA hB hRegs m (fun r ↦ Fin.elim0 r)
    obtain ⟨hev1, hsp1⟩ := iterate_stream_one spec hdone hBound hBound
    refine ⟨1, by simp [cost], v, ?_, rfl, rfl, hsp1⟩
    rw [hev1]
    refine congrArg (fun s ↦ some (TM2.Cfg.mk _ v s)) ?_
    funext k; cases k with
    | input | output | carry | tmpA | tmpB => rfl
    | reg r => exact Fin.elim0 r

private lemma sum_reg_inc_cost_le (xs : List α) (st : spec.S) :
    (∑ j : Fin (xs.length + 1),
      let mid := evalScanPrefix spec (xs.take j.val) st (fun _ ↦ 0)
      let incs := if hj : j.val < xs.length then
        (spec.onSym mid.1 (xs[j.val]'hj)).2 else (spec.onEOF mid.1).2
      ∑ r : Fin numRegs, if incs r then 2 * tzBits (encodeBinaryNat (mid.2 r)) + 3 else 1) ≤
    5 * numRegs * (xs.length + 1) := by
  rw [Finset.sum_comm]
  calc ∑ r : Fin numRegs, ∑ j : Fin (xs.length + 1),
        (let mid := evalScanPrefix spec (xs.take j.val) st (fun _ ↦ 0)
        let incs := if hj : j.val < xs.length then
          (spec.onSym mid.1 (xs[j.val]'hj)).2 else (spec.onEOF mid.1).2
        if incs r then 2 * tzBits (encodeBinaryNat (mid.2 r)) + 3 else 1)
    _ ≤ ∑ _r : Fin numRegs, 5 * (xs.length + 1) := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hSingle : ∀ (ys : List α) (st₀ : spec.S) (c₀ : ℕ) (regs₀ : Fin numRegs → ℕ),
            regs₀ r = c₀ →
            (∑ j : Fin (ys.length + 1),
              if (if hj : j.val < ys.length then
                (spec.onSym (evalScanPrefix spec (ys.take j.val) st₀ regs₀).1
                  (ys[j.val]'hj)).2
                else (spec.onEOF (evalScanPrefix spec (ys.take j.val) st₀ regs₀).1).2) r then
                2 * tzBits (encodeBinaryNat ((evalScanPrefix spec (ys.take j.val) st₀
                  regs₀).2 r)) + 3 else 1) +
            2 * onesBits (encodeBinaryNat ((evalScan spec ys st₀ regs₀).2 r)) ≤
              5 * (ys.length + 1) + 2 * onesBits (encodeBinaryNat c₀) := by
          intro ys
          induction ys with
          | nil =>
            intro st₀ c₀ regs₀ hc₀
            simp only [List.length_nil, Nat.zero_add]
            rw [Fin.sum_univ_one]
            simp only [Fin.val_zero, List.take_zero, evalScanPrefix_nil_local, lt_self_iff_false,
              ↓reduceDIte, evalScan_nil_local, hc₀]
            split_ifs with hInc
            · rw [← incBits_encodeBinaryNat c₀]
              have h1 := onesBits_incBits_add_tzBits (encodeBinaryNat c₀)
              omega
            · omega
          | cons a ys ih =>
            intro st₀ c₀ regs₀ hc₀
            set st₁ := (spec.onSym st₀ a).1
            set inc₀ := (spec.onSym st₀ a).2
            set regs₁ : Fin numRegs → ℕ := fun u ↦ if inc₀ u then regs₀ u + 1 else regs₀ u
            have hTail : (∑ x : Fin (a :: ys).length,
                if (if hj : x.succ.val < (a :: ys).length then
                  (spec.onSym (evalScanPrefix spec ((a :: ys).take x.succ.val) st₀ regs₀).1
                    ((a :: ys)[x.succ.val]'hj)).2
                  else (spec.onEOF (evalScanPrefix spec ((a :: ys).take x.succ.val) st₀
                    regs₀).1).2) r then
                  2 * tzBits (encodeBinaryNat ((evalScanPrefix spec ((a :: ys).take x.succ.val)
                    st₀ regs₀).2 r)) + 3 else 1) =
                (∑ j : Fin (ys.length + 1),
                  if (if hj : j.val < ys.length then
                    (spec.onSym (evalScanPrefix spec (ys.take j.val) st₁ regs₁).1
                      (ys[j.val]'hj)).2
                    else (spec.onEOF (evalScanPrefix spec (ys.take j.val) st₁ regs₁).1).2) r then
                    2 * tzBits (encodeBinaryNat ((evalScanPrefix spec (ys.take j.val) st₁
                      regs₁).2 r)) + 3 else 1) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Fin.val_succ, List.take_succ_cons, evalScanPrefix_cons_local]
              have hlt : j.val + 1 < (a :: ys).length ↔ j.val < ys.length := by
                simp only [List.length_cons]; omega
              by_cases hj : j.val < ys.length
              · have hj1 : j.val + 1 < (a :: ys).length := hlt.mpr hj
                simp [hj, st₁, inc₀, regs₁]
              · have hj1 : ¬ (j.val + 1 < (a :: ys).length) := mt hlt.mp hj
                simp [hj, st₁, inc₀, regs₁]
            rw [Fin.sum_univ_succ, hTail]
            simp only [List.length_cons, Fin.val_zero, List.take_zero, evalScanPrefix_nil_local,
              Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
            have hrec := ih st₁ (if inc₀ r then c₀ + 1 else c₀) regs₁
              (by simp [regs₁, hc₀])
            have hevalEq : evalScan spec (a :: ys) st₀ regs₀ = evalScan spec ys st₁ regs₁ := rfl
            rw [hevalEq]
            by_cases hInc0 : (spec.onSym st₀ a).2 r = true
            · have hInc0' : inc₀ r = true := hInc0
              simp only [hInc0, hInc0', ↓reduceIte, hc₀] at hrec ⊢
              rw [← incBits_encodeBinaryNat c₀] at hrec
              have h1 := onesBits_incBits_add_tzBits (encodeBinaryNat c₀)
              omega
            · have hInc0f : (spec.onSym st₀ a).2 r = false := Bool.eq_false_iff.mpr hInc0
              have hInc0f' : inc₀ r = false := hInc0f
              simp only [hInc0f, hInc0f', Bool.false_eq_true, ↓reduceIte] at hrec ⊢
              omega
        have h0 := hSingle xs st 0 (fun _ ↦ 0) rfl
        have hOnesNil : onesBits [] = 0 := rfl
        simp only [encodeBinaryNat_zero, hOnesNil, mul_zero, add_zero] at h0
        dsimp only
        omega
    _ = 5 * numRegs * (xs.length + 1) := by simp [mul_comm, mul_left_comm]

/-- Complete scan-phase theorem: starting from `streamInitCfg spec L` with `L.length = m`,
`spec.toFinTM2` reaches `.exec 0` with `v.st = (evalScan spec L spec.initS 0).1`,
each register `r` holding `encodeBinaryNat ((evalScan spec L spec.initS 0).2 r)`,
and all other stacks empty, in `≤ (5 * numRegs + 2) * (m + 1)` steps and auxiliary space
`≤ numRegs * (Nat.log2 (m + 1) + 1) + 1`. -/
theorem scan_phase_correct (L : List α) :
    let m := L.length
    let scanRes := evalScan spec L spec.initS (fun _ ↦ 0)
    ∃ k ≤ (5 * numRegs + 2) * (m + 1),
      ∃ v : SVar spec,
      (flip bind (streamStep spec))^[k] (some (streamInitCfg spec L)) =
        some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v,
          fun s ↦ match s with
            | .reg r => encodeBinaryNat (scanRes.2 r)
            | _ => []⟩ ∧
      v.st = scanRes.1 ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t] (some (streamInitCfg spec L)) = some c_t →
        auxSpaceS c_t.stk ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1) := by
  intro m scanRes
  have hprefix : ∀ (j : ℕ) (_hj : j ≤ m),
      let mid := evalScanPrefix spec (L.take j) spec.initS (fun _ ↦ 0)
      let costJ := ∑ i : Fin j,
        let midI := evalScanPrefix spec (L.take i.val) spec.initS (fun _ ↦ 0)
        let incsI := (spec.onSym midI.1 (L[i.val]'(by omega))).2
        2 + ∑ r : Fin numRegs,
          (if incsI r then 2 * tzBits (encodeBinaryNat (midI.2 r)) + 3 else 1)
      ∃ k ≤ costJ, ∃ v : SVar spec,
        (flip bind (streamStep spec))^[k] (some (streamInitCfg spec L)) =
          some ⟨some .scan, v, fun s ↦ match s with
            | .input => L.drop j
            | .reg r => encodeBinaryNat (mid.2 r)
            | _ => []⟩ ∧
        v.st = mid.1 ∧
        (∀ t ≤ k, ∀ c_t : SCfg spec,
          (flip bind (streamStep spec))^[t] (some (streamInitCfg spec L)) = some c_t →
          auxSpaceS c_t.stk ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, by simp, spec.initVar, ?_, rfl, ?_⟩
      · simp only [Function.iterate_zero, id_eq, Option.some.injEq]
        refine congrArg (TM2.Cfg.mk _ _) ?_
        funext s; cases s <;> simp [evalScanPrefix_nil_local, encodeBinaryNat_zero]
      · intro t ht c_t hct
        have ht0 : t = 0 := by omega
        subst ht0
        simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hct
        subst hct
        exact auxSpaceS_regs_le (streamInitCfg spec L).stk (fun _ ↦ 0) rfl rfl rfl rfl
          (fun _ ↦ encodeBinaryNat_zero.symm) m fun _ ↦ Nat.zero_le _
    | succ j ih =>
      intro hj
      obtain ⟨k1, hk1, v1, hev1, hv1st, hsp1⟩ := ih (by omega)
      set mid := evalScanPrefix spec (L.take j) spec.initS (fun _ ↦ 0)
      set a := L[j]'(by omega)
      set S1 : SStk α numRegs := fun s ↦ match s with
        | .input => L.drop j
        | .reg r => encodeBinaryNat (mid.2 r)
        | _ => []
      have hDrop : L.drop j = a :: L.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
      let v1' : SVar spec :=
        { v1 with
          st := (spec.onSym v1.st a).1
          incs := (spec.onSym v1.st a).2
          regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩
          eof := false }
      have hStep1 : streamStep spec ⟨some .scan, v1, S1⟩ =
          some ⟨some .scanInc, v1', Function.update S1 .input (L.drop (j + 1))⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (scanStmt spec) v1 S1) = _
        rw [scanStmt_def]; simp [S1, hDrop, TM2.stepAux, v1']
      have hmid_le : ∀ r : Fin numRegs, mid.2 r ≤ m := fun r ↦ by
        have h1 := evalScanPrefix_le spec (xs := L.take j) (st := spec.initS) (regs := fun _ ↦ 0) r
        simp only [List.length_take] at h1; dsimp [m, mid] at h1 ⊢; omega
      have hB1 : auxSpaceS S1 ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 :=
        auxSpaceS_regs_le S1 mid.2 rfl rfl rfl rfl (fun _ ↦ rfl) m fun r ↦
          (hmid_le r).trans (Nat.le_succ m)
      have hB2 : auxSpaceS (Function.update S1 .input (L.drop (j + 1))) ≤
          numRegs * (Nat.log2 (m + 1) + 1) + 1 :=
        auxSpaceS_regs_le _ mid.2 (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1])
          (fun r ↦ by simp [S1]) m fun r ↦ (hmid_le r).trans (Nat.le_succ m)
      obtain ⟨hStep1', hspStep1⟩ := iterate_stream_one spec hStep1 hB1 hB2
      obtain ⟨k2, hk2, v2, hev2, hv2st, _, hsp2⟩ := inc_all_regs spec true v1' rfl mid.2
        (Function.update S1 .input (L.drop (j + 1))) (fun r ↦ by simp [S1]) (by simp [S1])
        (by simp [S1]) (by simp [S1]) (by simp [S1]) m hmid_le
      obtain ⟨hev12, hsp12⟩ := iterate_stream_seq spec hStep1' hspStep1 hev2 hsp2
      obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev12 hsp12
      have hTakeSucc : evalScanPrefix spec (L.take (j + 1)) spec.initS (fun _ ↦ 0) =
          let res := spec.onSym mid.1 a
          (res.1, fun r ↦ if res.2 r then mid.2 r + 1 else mid.2 r) := by
        clear hsp1 hspStep1 hsp2 hsp12 hsp hev1 hStep1 hStep1' hev2 hev12 hev
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp only [Option.toList_some]
        have hApp : ∀ (xs ys : List α) (st : spec.S) (regs : Fin numRegs → ℕ),
            evalScanPrefix spec (xs ++ ys) st regs =
              let p := evalScanPrefix spec xs st regs; evalScanPrefix spec ys p.1 p.2 := by
          intro xs; induction xs with
          | nil => intro ys st regs; rfl
          | cons x xs ihx => intro ys st regs; simp [evalScanPrefix_cons_local, ihx]
        rw [hApp]; rfl
      have hev' : (flip bind (streamStep spec))^[k1 + (1 + k2)] (some (streamInitCfg spec L)) =
          some ⟨some .scan, v2, fun s ↦ match s with
            | .input => L.drop (j + 1)
            | .reg r => encodeBinaryNat
                ((evalScanPrefix spec (L.take (j + 1)) spec.initS (fun _ ↦ 0)).2 r)
            | _ => []⟩ := by
        rw [hev]; simp only [ite_true]; congr 3
        funext s; cases s with
        | input | output | carry | tmpA | tmpB => simp [S1]
        | reg r => simp [hTakeSucc, hv1st, mid, v1']
      refine ⟨k1 + (1 + k2), ?_, v2, hev', by rw [hv2st, hTakeSucc]; dsimp [v1']; rw [hv1st],
        fun t ht c_t hct ↦ ?_⟩
      · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
        have hv1'incs : v1'.incs = (spec.onSym mid.1 a).2 := by simp [v1', hv1st]
        rw [hv1'incs] at hk2; dsimp only [mid, a] at hk2; dsimp only at hk1 ⊢; omega
      · have hmax := hsp t ht c_t hct; simpa [max_self] using hmax
  obtain ⟨k1, hk1, v1, hev1, hv1st, hsp1⟩ := hprefix m le_rfl
  set mid := evalScanPrefix spec (L.take m) spec.initS (fun _ ↦ 0)
  have hmidEq : mid = evalScanPrefix spec L spec.initS (fun _ ↦ 0) := by
    simp [mid, m, List.take_length]
  have hDropM : L.drop m = [] := by simp [m]
  set S1 : SStk α numRegs := fun s ↦ match s with
    | .input => L.drop m | .reg r => encodeBinaryNat (mid.2 r) | _ => []
  let v1' : SVar spec :=
    { v1 with
      st := (spec.onEOF v1.st).1
      incs := (spec.onEOF v1.st).2
      regIdx := ⟨0, Nat.zero_lt_succ numRegs⟩
      eof := true }
  have hEofStep : streamStep spec ⟨some .scan, v1, S1⟩ =
      some ⟨some .eofInc, v1', Function.update S1 .input []⟩ := by
    rw [stream_step_eq]
    change some (TM2.stepAux (scanStmt spec) v1 S1) = _
    rw [scanStmt_def]; simp [S1, hDropM, TM2.stepAux, v1']
  have hmid_le : ∀ r : Fin numRegs, mid.2 r ≤ m := fun r ↦ by
    have := evalScanPrefix_le spec (xs := L) (st := spec.initS) (regs := fun _ ↦ 0) r
    simpa [hmidEq] using this
  have hB1 : auxSpaceS S1 ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 :=
    auxSpaceS_regs_le S1 mid.2 rfl rfl rfl rfl (fun _ ↦ rfl) m fun r ↦
      (hmid_le r).trans (Nat.le_succ m)
  have hB2 : auxSpaceS (Function.update S1 .input []) ≤ numRegs * (Nat.log2 (m + 1) + 1) + 1 :=
    auxSpaceS_regs_le _ mid.2 (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1])
      (fun r ↦ by simp [S1]) m fun r ↦ (hmid_le r).trans (Nat.le_succ m)
  obtain ⟨hEofStep', hspEof⟩ := iterate_stream_one spec hEofStep hB1 hB2
  obtain ⟨k2, hk2, v2, hev2, hv2st, _, hsp2⟩ := inc_all_regs spec false v1' rfl mid.2
    (Function.update S1 .input [])
    (fun r ↦ by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1]) (by simp [S1])
    m hmid_le
  obtain ⟨hev12, hsp12⟩ := iterate_stream_seq spec hEofStep' hspEof hev2 hsp2
  obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev12 hsp12
  have hScanEq : scanRes =
      let res := spec.onEOF mid.1
      (res.1, fun r ↦ if res.2 r then mid.2 r + 1 else mid.2 r) := by
    have hApp := evalScanPrefix_append spec (xs := L) (ys := []) (st := spec.initS)
      (regs := fun _ ↦ 0)
    simp only [List.append_nil] at hApp
    rw [← hmidEq] at hApp
    exact hApp
  have hev' : (flip bind (streamStep spec))^[k1 + (1 + k2)] (some (streamInitCfg spec L)) =
      some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v2,
        fun s ↦ match s with
          | .reg r => encodeBinaryNat (scanRes.2 r)
          | _ => []⟩ := by
    rw [hev]; simp only [Bool.false_eq_true, ↓reduceIte]; congr 3
    funext s; cases s with
    | input | output | carry | tmpA | tmpB => simp [S1]
    | reg r => simp [v1', hScanEq, hv1st]
  refine ⟨k1 + (1 + k2), ?_, v2, hev', by rw [hv2st]; simp [v1', hv1st, hScanEq],
    fun t ht c_t hct ↦ ?_⟩
  · have hSumTotal := sum_reg_inc_cost_le spec L spec.initS
    rw [Fin.sum_univ_castSucc] at hSumTotal
    have hLast : (∑ r : Fin numRegs, if (if hj : (Fin.last m).val < L.length then
          (spec.onSym (evalScanPrefix spec (L.take (Fin.last m).val) spec.initS (fun _ ↦ 0)).1
            (L[(Fin.last m).val]'hj)).2
          else (spec.onEOF (evalScanPrefix spec (L.take (Fin.last m).val) spec.initS
            (fun _ ↦ 0)).1).2) r then
          2 * tzBits (encodeBinaryNat ((evalScanPrefix spec (L.take (Fin.last m).val) spec.initS
            (fun _ ↦ 0)).2 r)) + 3 else 1) =
        ∑ r : Fin numRegs, if (spec.onEOF mid.1).2 r then
          2 * tzBits (encodeBinaryNat (mid.2 r)) + 3 else 1 := by simp [m, mid]
    have hSplitSum : (∑ i : Fin m,
        let midI := evalScanPrefix spec (L.take i.val) spec.initS (fun _ ↦ 0)
        let incsI := (spec.onSym midI.1 (L[i.val]'(by omega))).2
        2 + ∑ r : Fin numRegs,
          (if incsI r then 2 * tzBits (encodeBinaryNat (midI.2 r)) + 3 else 1)) =
        2 * m + ∑ i : Fin m,
          let midI := evalScanPrefix spec (L.take i.val) spec.initS (fun _ ↦ 0)
          let incsI := (spec.onSym midI.1 (L[i.val]'(by omega))).2
          ∑ r : Fin numRegs,
            (if incsI r then 2 * tzBits (encodeBinaryNat (midI.2 r)) + 3 else 1) := by
      rw [Finset.sum_add_distrib]; simp [Finset.sum_const, mul_comm]
    have hPreSum : (∑ x : Fin m,
        let midI := evalScanPrefix spec (L.take x.castSucc.val) spec.initS (fun _ ↦ 0)
        let incsI := if hj : x.castSucc.val < L.length then
          (spec.onSym midI.1 (L[x.castSucc.val]'hj)).2 else (spec.onEOF midI.1).2
        ∑ r : Fin numRegs, if incsI r then 2 * tzBits (encodeBinaryNat (midI.2 r)) + 3 else 1) =
        ∑ i : Fin m,
          let midI := evalScanPrefix spec (L.take i.val) spec.initS (fun _ ↦ 0)
          let incsI := (spec.onSym midI.1 (L[i.val]'(by omega))).2
          ∑ r : Fin numRegs,
            (if incsI r then 2 * tzBits (encodeBinaryNat (midI.2 r)) + 3 else 1) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hxlt : x.val < L.length := by dsimp [m] at x; exact x.isLt
      simp [hxlt]
    have hv1'incs : v1'.incs = (spec.onEOF mid.1).2 := by simp [v1', hv1st]
    rw [hv1'incs] at hk2; rw [hSplitSum] at hk1
    dsimp only [m] at hk1 hk2 hSplitSum hPreSum hLast hSumTotal ⊢
    rw [hPreSum, hLast] at hSumTotal
    have hComb : k1 + (1 + k2) ≤ 2 * (L.length + 1) + 5 * numRegs * (L.length + 1) := by omega
    have hMul : (5 * numRegs + 2) * (L.length + 1) =
        2 * (L.length + 1) + 5 * numRegs * (L.length + 1) := by ring
    omega
  · have hmax := hsp t ht c_t hct; simpa [max_self] using hmax

end ScanPhaseProofs

end Papers.arxiv_2501_01599
