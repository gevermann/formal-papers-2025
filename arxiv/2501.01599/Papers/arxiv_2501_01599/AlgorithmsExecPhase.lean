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

public import Papers.arxiv_2501_01599.AlgorithmsSubAbsCorrect
public import Papers.arxiv_2501_01599.AlgorithmsMulProofs
public import Papers.arxiv_2501_01599.AlgorithmsCopyEmitProofs
public import Papers.arxiv_2501_01599.AlgorithmsCleanupProofs
import Mathlib.Tactic.Ring

/-!
# Verification of `StreamSpec.toFinTM2` Program Execution Phase

This helper module for `AlgorithmsExecProofs.lean` proves bit-length monotonicity
`length_encodeBinaryNat_mono`, micro-instruction register/output growth invariants
(`exec_phase_prefix`), and full micro-program simulation (`exec_phase_correct`).
-/

@[expose] public section

namespace Papers.arxiv_2501_01599

open Computability Finset Function Turing

/-- Bit-length increase budget of a single `MicroInstr`. -/
def instrBitDelta {S : Type} {numRegs maxRem maxOut : ℕ} :
    MicroInstr S numRegs maxRem maxOut → ℕ
  | .loadConst _ bits _ => bits.length
  | .mulConst _ c _ => Nat.log2 c + 1
  | _ => 0

/-- Total bit-length increase budget across a micro-program `prog`. -/
def progBitDelta {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) : ℕ :=
  (prog.map instrBitDelta).sum

theorem instrBitDelta_loadConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (bits : List Bool) (h : stripTrailingFalse bits = bits) :
    instrBitDelta (S := S) (maxRem := maxRem) (maxOut := maxOut) (.loadConst r bits h) =
      bits.length := rfl

theorem instrBitDelta_subAbs_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r₁ r₂ : Fin numRegs) (hne : r₁ ≠ r₂) (upd : S → Ordering → Ordering → S) :
    instrBitDelta (maxRem := maxRem) (maxOut := maxOut) (.subAbs r₁ r₂ hne upd) = 0 := rfl

theorem instrBitDelta_divConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (d : ℕ) (hd : 0 < d) (hdLe : d ≤ maxRem) (upd : S → ℕ → S) :
    instrBitDelta (maxOut := maxOut) (.divConst r d hd hdLe upd) = 0 := rfl

theorem instrBitDelta_mulConst_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (c : ℕ) (hcLe : c ≤ maxRem) :
    instrBitDelta (S := S) (maxOut := maxOut) (.mulConst r c hcLe) = Nat.log2 c + 1 := rfl

theorem instrBitDelta_copyToOut_def {S : Type} {numRegs maxRem maxOut : ℕ} (r : Fin numRegs) :
    instrBitDelta (S := S) (numRegs := numRegs) (maxRem := maxRem) (maxOut := maxOut)
      (.copyToOut r) = 0 := rfl

theorem instrBitDelta_emitOut_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (bits : S → List Bool) (hLen : ∀ s, (bits s).length ≤ maxOut) :
    instrBitDelta (numRegs := numRegs) (maxRem := maxRem) (.emitOut bits hLen) = 0 := rfl

theorem progBitDelta_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) :
    progBitDelta prog = (prog.map instrBitDelta).sum := rfl

theorem progBitDelta_nil_def {S : Type} {numRegs maxRem maxOut : ℕ} :
    progBitDelta ([] : List (MicroInstr S numRegs maxRem maxOut)) = 0 := rfl

theorem progBitDelta_cons_def {S : Type} {numRegs maxRem maxOut : ℕ}
    (i : MicroInstr S numRegs maxRem maxOut)
    (is : List (MicroInstr S numRegs maxRem maxOut)) :
    progBitDelta (i :: is) = instrBitDelta i + progBitDelta is := rfl

private lemma instrBitDelta_le_progBitDelta {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) (pc : Fin prog.length) :
    instrBitDelta (prog.get pc) ≤ progBitDelta prog := by
  induction prog with
  | nil => exact Fin.elim0 pc
  | cons a as ih =>
    rcases Fin.eq_zero_or_eq_succ pc with rfl | ⟨q, rfl⟩
    · simp [progBitDelta]
    · have := ih q
      change instrBitDelta (as.get q) ≤ progBitDelta (a :: as)
      simp only [progBitDelta, List.map_cons, List.sum_cons] at *
      omega

private lemma evalMicroInstr_loadConst {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (bits : List Bool) (h : stripTrailingFalse bits = bits)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.loadConst r bits h) es =
      { es with regs := Function.update es.regs r (natOfBits bits) } := rfl

private lemma evalMicroInstr_subAbs {S : Type} {numRegs maxRem maxOut : ℕ}
    (r₁ r₂ : Fin numRegs) (hne : r₁ ≠ r₂) (upd : S → Ordering → Ordering → S)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.subAbs r₁ r₂ hne upd) es =
      let diff := max (es.regs r₁) (es.regs r₂) - min (es.regs r₁) (es.regs r₂)
      { es with
        st := upd es.st (compare (es.regs r₁) (es.regs r₂)) (compare diff 1)
        regs := Function.update es.regs r₁ diff } := rfl

private lemma evalMicroInstr_divConst {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (d : ℕ) (hd : 0 < d) (hdLe : d ≤ maxRem) (upd : S → ℕ → S)
    (es : ExecState S numRegs) :
    evalMicroInstr (maxOut := maxOut) (.divConst r d hd hdLe upd) es =
      { es with st := upd es.st (es.regs r % d), regs :=
        Function.update es.regs r (es.regs r / d) } := rfl

private lemma evalMicroInstr_mulConst {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (c : ℕ) (hcLe : c ≤ maxRem) (es : ExecState S numRegs) :
    evalMicroInstr (maxOut := maxOut) (.mulConst r c hcLe) es =
      { es with regs := Function.update es.regs r (es.regs r * c) } := rfl

private lemma evalMicroInstr_copyToOut {S : Type} {numRegs maxRem maxOut : ℕ}
    (r : Fin numRegs) (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (maxOut := maxOut) (.copyToOut r) es =
      { es with out := encodeBinaryNat (es.regs r) ++ es.out } := rfl

private lemma evalMicroInstr_emitOut {S : Type} {numRegs maxRem maxOut : ℕ}
    (bits : S → List Bool) (hLen : ∀ s, (bits s).length ≤ maxOut) (es : ExecState S numRegs) :
    evalMicroInstr (maxRem := maxRem) (.emitOut bits hLen) es =
      { es with out := bits es.st ++ es.out } := rfl

private lemma evalProg_nil {S : Type} {numRegs maxRem maxOut : ℕ}
    (es : ExecState S numRegs) :
    evalProg ([] : List (MicroInstr S numRegs maxRem maxOut)) es = es := rfl

private lemma evalProg_cons {S : Type} {numRegs maxRem maxOut : ℕ}
    (i : MicroInstr S numRegs maxRem maxOut) (is : List (MicroInstr S numRegs maxRem maxOut))
    (es : ExecState S numRegs) :
    evalProg (i :: is) es = evalProg is (evalMicroInstr i es) := rfl

private lemma evalProg_append {S : Type} {numRegs maxRem maxOut : ℕ}
    (p₁ p₂ : List (MicroInstr S numRegs maxRem maxOut)) (es : ExecState S numRegs) :
    evalProg (p₁ ++ p₂) es = evalProg p₂ (evalProg p₁ es) := by
  induction p₁ generalizing es with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, evalProg_cons, ih]

lemma length_encodeBinaryNat_mono {a b : ℕ} (hab : a ≤ b) :
    (encodeBinaryNat a).length ≤ (encodeBinaryNat b).length := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [encodeBinaryNat_zero]
  · have hb : b ≠ 0 := by omega
    have hpow : 2 ^ Nat.log2 b ≤ b := (Nat.le_log2 hb).mp le_rfl
    have hltE := natOfBits_lt_two_pow (encodeBinaryNat b)
    rw [natOfBits_encodeBinaryNat] at hltE
    have hlogB : Nat.log2 b + 1 ≤ (encodeBinaryNat b).length :=
      (Nat.pow_lt_pow_iff_right (by decide)).mp (hpow.trans_lt hltE)
    have hlenA := length_encodeBinaryNat_le_of_le hab
    omega

lemma length_evalMicroInstr_reg {S : Type} {numRegs maxRem maxOut : ℕ}
    (instr : MicroInstr S numRegs maxRem maxOut) (es : ExecState S numRegs) (B : ℕ)
    (hB : ∀ r, (encodeBinaryNat (es.regs r)).length ≤ B)
    (hMul : ∀ r c hc, instr = .mulConst r c hc → 0 < c) :
    ∀ r, (encodeBinaryNat ((evalMicroInstr instr es).regs r)).length ≤ B + instrBitDelta instr := by
  intro r'
  cases instr with
  | loadConst r bits hCanon =>
    rw [evalMicroInstr_loadConst]; dsimp only [instrBitDelta]
    by_cases hr : r' = r
    · subst hr; rw [Function.update_self, ← stripTrailingFalse_eq_encodeBinaryNat, hCanon]
      exact Nat.le_add_left _ _
    · rw [Function.update_of_ne hr]; exact (hB r').trans (Nat.le_add_right _ _)
  | subAbs r₁ r₂ hne upd =>
    rw [evalMicroInstr_subAbs]; dsimp only [instrBitDelta]
    by_cases hr : r' = r₁
    · subst hr; rw [Function.update_self]
      refine (length_encodeBinaryNat_mono (Nat.sub_le _ _)).trans ?_
      rcases le_total (es.regs r') (es.regs r₂) with h | h
      · rw [max_eq_right h]; exact hB r₂
      · rw [max_eq_left h]; exact hB r'
    · rw [Function.update_of_ne hr]; exact hB r'
  | divConst r d hd hdLe upd =>
    rw [evalMicroInstr_divConst]; dsimp only [instrBitDelta]
    by_cases hr : r' = r
    · subst hr; rw [Function.update_self]
      exact (length_encodeBinaryNat_mono (Nat.div_le_self _ _)).trans (hB r')
    · rw [Function.update_of_ne hr]; exact hB r'
  | mulConst r c hcLe =>
    rw [evalMicroInstr_mulConst]; dsimp only [instrBitDelta]
    by_cases hr : r' = r
    · subst hr; rw [Function.update_self]
      have hc : 0 < c := hMul r' c hcLe rfl
      have hmul : (encodeBinaryNat (es.regs r' * c)).length ≤
          (encodeBinaryNat (es.regs r')).length + Nat.log2 c + 1 := by
        rcases eq_or_ne (es.regs r') 0 with h0 | ha
        · simp [h0]
        · have hltA : es.regs r' < 2 ^ (Nat.log2 (es.regs r') + 1) :=
            (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
          have hltC : c < 2 ^ (Nat.log2 c + 1) :=
            (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
          have hm : es.regs r' * c < 2 ^ (Nat.log2 (es.regs r') + Nat.log2 c + 2) := by
            calc es.regs r' * c < 2 ^ (Nat.log2 (es.regs r') + 1) * 2 ^ (Nat.log2 c + 1) :=
                  Nat.mul_lt_mul'' hltA hltC
              _ = 2 ^ (Nat.log2 (es.regs r') + Nat.log2 c + 2) := by rw [← pow_add]; ring_nf
          have hlog : Nat.log2 (es.regs r' * c) ≤ Nat.log2 (es.regs r') + Nat.log2 c + 1 := by
            rcases eq_or_ne (es.regs r' * c) 0 with h0 | hne
            · simp [h0]
            · exact Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr hm)
          have hlenA : Nat.log2 (es.regs r') + 1 ≤ (encodeBinaryNat (es.regs r')).length := by
            have hpow : 2 ^ Nat.log2 (es.regs r') ≤ es.regs r' := (Nat.le_log2 ha).mp le_rfl
            have hltE := natOfBits_lt_two_pow (encodeBinaryNat (es.regs r'))
            rw [natOfBits_encodeBinaryNat] at hltE
            exact (Nat.pow_lt_pow_iff_right (by decide)).mp (hpow.trans_lt hltE)
          have hlenAC := length_encodeBinaryNat_le (es.regs r' * c)
          omega
      have := hB r'; omega
    · rw [Function.update_of_ne hr]; exact (hB r').trans (Nat.le_add_right _ _)
  | copyToOut r => rw [evalMicroInstr_copyToOut]; exact hB r'
  | emitOut bits hLen => rw [evalMicroInstr_emitOut]; exact hB r'

lemma progBitDelta_take_le {S : Type} {numRegs maxRem maxOut : ℕ}
    (prog : List (MicroInstr S numRegs maxRem maxOut)) (j : ℕ) :
    progBitDelta (prog.take j) ≤ progBitDelta prog := by
  dsimp [progBitDelta]
  conv_rhs => rw [← List.take_append_drop j prog]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

lemma exec_phase_prefix {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (hMulPos : ∀ instr ∈ spec.prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c)
    (st₀ : spec.S) (regs₀ : Fin numRegs → ℕ)
    (B₀ : ℕ) (hB₀ : ∀ r, (encodeBinaryNat (regs₀ r)).length ≤ B₀) :
    ∀ j ≤ spec.prog.length,
      let esJ := evalProg (spec.prog.take j) ⟨st₀, regs₀, []⟩
      let B := B₀ + progBitDelta spec.prog
      let SJ : SStk α numRegs := fun s ↦ match s with
        | .reg r => encodeBinaryNat (esJ.regs r)
        | .output => esJ.out
        | _ => []
      (∀ r, (encodeBinaryNat (esJ.regs r)).length ≤ B₀ + progBitDelta (spec.prog.take j)) ∧
      esJ.out.length ≤ j * (B + spec.maxOut) ∧
      auxSpaceS SJ ≤ numRegs * B + j * (B + spec.maxOut) := by
  intro j; induction j with
  | zero =>
    intro _
    have hDelta0 : progBitDelta ([] : List (MicroInstr spec.S numRegs spec.maxRem spec.maxOut)) =
      0 :=
      rfl
    have hEs0 : evalProg (spec.prog.take 0) ⟨st₀, regs₀, []⟩ = ⟨st₀, regs₀, []⟩ := by
      rw [List.take_zero, evalProg_nil]
    dsimp only
    rw [hEs0, List.take_zero, hDelta0, add_zero, zero_mul]
    refine ⟨hB₀, le_rfl, ?_⟩
    have hsp : auxSpaceS ((fun s ↦ match s with
        | .reg r => encodeBinaryNat (regs₀ r) | .output => ([] : List Bool) | _ => []) :
        SStk α numRegs) =
        ∑ r : Fin numRegs, (encodeBinaryNat (regs₀ r)).length := by
      simp [auxSpaceS_def]
    change auxSpaceS ((fun s ↦ match s with
        | .reg r => encodeBinaryNat (regs₀ r) | .output => ([] : List Bool) | _ => []) :
        SStk α numRegs) ≤ _
    rw [hsp]
    calc ∑ r : Fin numRegs, (encodeBinaryNat (regs₀ r)).length
      _ ≤ ∑ _r : Fin numRegs, (B₀ + progBitDelta spec.prog) :=
          Finset.sum_le_sum fun r _ ↦ (hB₀ r).trans (Nat.le_add_right _ _)
      _ = numRegs * (B₀ + progBitDelta spec.prog) := by simp
  | succ j ih =>
    intro hj
    have ihJ := ih (by omega)
    dsimp only at ihJ ⊢
    have hTake : spec.prog.take (j + 1) = spec.prog.take j ++ [spec.prog[j]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    let instr := spec.prog[j]'(by omega)
    let esPrev := evalProg (spec.prog.take j) ⟨st₀, regs₀, []⟩
    let esJ := evalProg (spec.prog.take (j + 1)) ⟨st₀, regs₀, []⟩
    have hEs : esJ = evalMicroInstr instr esPrev := by
      dsimp only [esJ, esPrev]; rw [hTake, evalProg_append, evalProg_cons, evalProg_nil]
    have hBprev : ∀ r, (encodeBinaryNat (esPrev.regs r)).length ≤
        B₀ + progBitDelta (spec.prog.take j) := ihJ.1
    have hOprev : esPrev.out.length ≤ j * ((B₀ + progBitDelta spec.prog) + spec.maxOut) := ihJ.2.1
    have hDelta : progBitDelta (spec.prog.take (j + 1)) =
        progBitDelta (spec.prog.take j) + instrBitDelta instr := by
      dsimp only [progBitDelta]; rw [hTake, List.map_append, List.sum_append]; simp [instr]
    have hMulI : ∀ r c hc, instr = .mulConst r c hc → 0 < c :=
      hMulPos instr (List.getElem_mem (by omega))
    have hRegBound : ∀ r, (encodeBinaryNat (esJ.regs r)).length ≤
        B₀ + progBitDelta (spec.prog.take (j + 1)) := by
      rw [hEs, hDelta, ← add_assoc]
      exact length_evalMicroInstr_reg instr esPrev _ hBprev hMulI
    have hTakeSub : progBitDelta (spec.prog.take (j + 1)) ≤ progBitDelta spec.prog :=
      progBitDelta_take_le spec.prog (j + 1)
    have hTakePrev : progBitDelta (spec.prog.take j) ≤ progBitDelta spec.prog :=
      progBitDelta_take_le spec.prog j
    have hOutBound : esJ.out.length ≤ (j + 1) * ((B₀ + progBitDelta spec.prog) + spec.maxOut) := by
      have hMul : (j + 1) * ((B₀ + progBitDelta spec.prog) + spec.maxOut) =
          j * ((B₀ + progBitDelta spec.prog) + spec.maxOut) +
            ((B₀ + progBitDelta spec.prog) + spec.maxOut) := by ring
      change esJ.out.length ≤ _; rw [hEs]
      cases instr with
      | loadConst r bits h =>
        rw [evalMicroInstr_loadConst]; change esPrev.out.length ≤ _; omega
      | subAbs r₁ r₂ hne upd =>
        rw [evalMicroInstr_subAbs]; change esPrev.out.length ≤ _; omega
      | divConst r d hd hdLe upd =>
        rw [evalMicroInstr_divConst]; change esPrev.out.length ≤ _; omega
      | mulConst r c hcLe =>
        rw [evalMicroInstr_mulConst]; change esPrev.out.length ≤ _; omega
      | copyToOut r =>
        rw [evalMicroInstr_copyToOut]; dsimp only; rw [List.length_append]
        have h1 := hBprev r; omega
      | emitOut bits hLen =>
        rw [evalMicroInstr_emitOut]; dsimp only; rw [List.length_append]
        have h1 := hLen esPrev.st; omega
    refine ⟨hRegBound, hOutBound, ?_⟩
    have hSumNil : auxSpaceS ((fun s ↦ match s with
        | .reg r => encodeBinaryNat (esJ.regs r) | .output => esJ.out | _ => []) :
        SStk α numRegs) =
        esJ.out.length + ∑ r : Fin numRegs, (encodeBinaryNat (esJ.regs r)).length := by
      simp [auxSpaceS_def]
    change auxSpaceS ((fun s ↦ match s with
        | .reg r => encodeBinaryNat (esJ.regs r) | .output => esJ.out | _ => []) :
        SStk α numRegs) ≤ _
    rw [hSumNil]
    have hSumReg : ∑ r : Fin numRegs, (encodeBinaryNat (esJ.regs r)).length ≤
        numRegs * (B₀ + progBitDelta spec.prog) := by
      calc ∑ r : Fin numRegs, (encodeBinaryNat (esJ.regs r)).length
        _ ≤ ∑ _r : Fin numRegs, (B₀ + progBitDelta spec.prog) :=
            Finset.sum_le_sum fun r _ ↦ (hRegBound r).trans (by omega)
        _ = numRegs * (B₀ + progBitDelta spec.prog) := by simp
    omega

lemma exec_phase_correct {α : Type} [Fintype α] {numRegs : ℕ} (spec : StreamSpec α numRegs)
    (hMulPos : ∀ instr ∈ spec.prog, ∀ r c hc, instr = .mulConst r c hc → 0 < c)
    (v₀ : SVar spec) (st₀ : spec.S) (regs₀ : Fin numRegs → ℕ)
    (hSt0 : v₀.st = st₀)
    (S₀ : SStk α numRegs)
    (hS0 : S₀ = fun s ↦ match s with | .reg r => encodeBinaryNat (regs₀ r) | _ => [])
    (B₀ : ℕ) (hB₀ : ∀ r, (encodeBinaryNat (regs₀ r)).length ≤ B₀) :
    let B := B₀ + progBitDelta spec.prog
    let esFin := evalProg spec.prog ⟨st₀, regs₀, []⟩
    let S_fin : SStk α numRegs := fun s ↦ match s with
      | .reg r => encodeBinaryNat (esFin.regs r)
      | .output => esFin.out
      | _ => []
    let T_exec := spec.prog.length * (9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 9) + 1
    let S_exec := numRegs * B + spec.prog.length * (B + spec.maxOut) +
      B + Nat.log2 spec.maxRem + spec.maxOut + 1
    ∃ k ≤ T_exec, ∃ v',
      (flip bind (streamStep spec))^[k]
          (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v₀, S₀⟩) =
        some ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v', S_fin⟩ ∧
      (∀ t ≤ k, ∀ c_t : SCfg spec,
        (flip bind (streamStep spec))^[t]
          (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v₀, S₀⟩) = some c_t →
        auxSpaceS c_t.stk ≤ S_exec) := by
  intro B esFin S_fin T_exec S_exec
  have hprefix := exec_phase_prefix spec hMulPos st₀ regs₀ B₀ hB₀
  have hInd : ∀ (j : ℕ) (hj : j ≤ spec.prog.length),
      let esJ := evalProg (spec.prog.take j) ⟨st₀, regs₀, []⟩
      let SJ : SStk α numRegs := fun s ↦ match s with
        | .reg r => encodeBinaryNat (esJ.regs r)
        | .output => esJ.out
        | _ => []
      ∃ k ≤ j * (9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 9), ∃ v',
        (flip bind (streamStep spec))^[k]
            (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v₀, S₀⟩) =
          some ⟨some (.exec ⟨j, Nat.lt_succ_of_le hj⟩), v', SJ⟩ ∧
        v'.st = esJ.st ∧
        (∀ t ≤ k, ∀ c_t : SCfg spec,
          (flip bind (streamStep spec))^[t]
            (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v₀, S₀⟩) = some c_t →
          auxSpaceS c_t.stk ≤ S_exec) := by
    intro j; induction j with
    | zero =>
      intro _
      refine ⟨0, by simp, v₀, ?_, hSt0, ?_⟩
      · simp only [Function.iterate_zero, id_eq, Option.some.injEq]
        refine congrArg (TM2.Cfg.mk _ v₀) ?_
        funext s; cases s <;> simp [hS0, evalProg_nil]
      · intro t ht c_t hct
        have ht0 : t = 0 := by omega
        subst ht0; simp only [Function.iterate_zero, id_eq, Option.some.injEq] at hct; subst hct
        have hP0 := (hprefix 0 (Nat.zero_le _)).2.2
        have hS0Eq : S₀ = fun s ↦ match s with
            | .reg r => encodeBinaryNat ((evalProg (spec.prog.take 0) ⟨st₀, regs₀, []⟩).regs r)
            | .output => (evalProg (spec.prog.take 0) ⟨st₀, regs₀, []⟩).out
            | _ => [] := by funext s; cases s <;> simp [hS0, evalProg_nil]
        rw [hS0Eq]; dsimp only [S_exec, B]; exact hP0.trans (by omega)
    | succ j ih =>
      intro hj
      obtain ⟨k1, hk1, v1, hev1, hv1st, hsp1⟩ := ih (by omega)
      let pc : Fin spec.prog.length := ⟨j, by omega⟩
      let esPrev := evalProg (spec.prog.take j) ⟨st₀, regs₀, []⟩
      let SPrev : SStk α numRegs := fun s ↦ match s with
        | .reg r => encodeBinaryNat (esPrev.regs r)
        | .output => esPrev.out
        | _ => []
      let esJ := evalProg (spec.prog.take (j + 1)) ⟨st₀, regs₀, []⟩
      let SJ : SStk α numRegs := fun s ↦ match s with
        | .reg r => encodeBinaryNat (esJ.regs r)
        | .output => esJ.out
        | _ => []
      have hInfoPrev := hprefix j (by omega)
      have hBprev : ∀ r, (encodeBinaryNat (esPrev.regs r)).length ≤ B := fun r ↦ by
        have h1 : (encodeBinaryNat (esPrev.regs r)).length ≤
            B₀ + progBitDelta (spec.prog.take j) := hInfoPrev.1 r
        have h2 := progBitDelta_take_le spec.prog j
        dsimp only [B]; omega
      have hSpPrev : auxSpaceS SPrev ≤ numRegs * B + j * (B + spec.maxOut) := hInfoPrev.2.2
      have hJleProg : j * (B + spec.maxOut) ≤ spec.prog.length * (B + spec.maxOut) :=
        Nat.mul_le_mul_right _ (by omega)
      have hSpPrev' : auxSpaceS SPrev ≤ S_exec := by dsimp only [S_exec]; omega
      let v1' : SVar spec := ⟨v1.st, v1.incs, v1.regIdx, v1.eof, .eq, false, false,
        ⟨0, by decide⟩, ⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ spec.maxOut⟩, none, none⟩
      have hInitStep : streamStep spec ⟨some (.exec ⟨j, Nat.lt_succ_of_le (by omega)⟩),
          v1, SPrev⟩ =
          some ⟨some (.execSub pc ⟨0, by decide⟩), v1', SPrev⟩ := by
        rw [stream_step_eq]
        change some (TM2.stepAux (execInitStmt spec ⟨j, Nat.lt_succ_of_le (by omega)⟩)
          v1 SPrev) = _
        rw [execInitStmt_of_lt spec (show (⟨j, Nat.lt_succ_of_le (by omega)⟩ :
          Fin (spec.prog.length + 1)).val < spec.prog.length by dsimp; omega)]
        simp [TM2.stepAux, v1', pc]
      obtain ⟨hevInit, hspInit⟩ := iterate_stream_one spec hInitStep hSpPrev' hSpPrev'
      have hTake : spec.prog.take (j + 1) = spec.prog.take j ++ [spec.prog.get pc] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]; rfl
      have hEs : esJ = evalMicroInstr (spec.prog.get pc) esPrev := by
        dsimp only [esJ, esPrev]; rw [hTake, evalProg_append, evalProg_cons, evalProg_nil]
      have hStepInstr : ∃ k2 ≤ 9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 8, ∃ v2,
          (flip bind (streamStep spec))^[k2]
              (some ⟨some (.execSub pc ⟨0, by decide⟩), v1', SPrev⟩) =
            some ⟨some (.exec ⟨j + 1, Nat.lt_succ_of_le hj⟩), v2, SJ⟩ ∧
          v2.st = esJ.st ∧
          (∀ t ≤ k2, ∀ c_t : SCfg spec,
            (flip bind (streamStep spec))^[t]
              (some ⟨some (.execSub pc ⟨0, by decide⟩), v1', SPrev⟩) = some c_t →
            auxSpaceS c_t.stk ≤ S_exec) := by
        have hnext : nextPC spec pc = .exec ⟨j + 1, Nat.lt_succ_of_le hj⟩ := rfl
        have hv1st' : v1.st = esPrev.st := hv1st
        cases hInstr : spec.prog.get pc with
        | loadConst r bits hCanon =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_loadConst] at hEs'
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_loadConst_correct spec pc r bits
            hCanon hInstr v1' SPrev (esPrev.regs r) rfl
          have hSJ : Function.update SPrev (.reg r) (encodeBinaryNat (natOfBits bits)) = SJ := by
            funext s; cases s with
            | input | output | carry | tmpA | tmpB => simp [SPrev, SJ, hEs']
            | reg r' =>
              by_cases hr : r' = r
              · subst hr; simp [SPrev, SJ, hEs']
              · simp [SPrev, SJ, hEs', hr]
          have hBitsLe : bits.length ≤ B := by
            have hmem := instrBitDelta_le_progBitDelta spec.prog pc
            simp only [hInstr, instrBitDelta] at hmem; dsimp only [B]; omega
          have hBr := hBprev r
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ ?_⟩
          have := hsp2 t ht c_t hct; dsimp only [S_exec] at hSpPrev' ⊢; omega
        | subAbs r₁ r₂ hne upd =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_subAbs] at hEs'
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_subAbs_correct spec pc r₁ r₂ hne upd
            hInstr v1' rfl SPrev (esPrev.regs r₁) (esPrev.regs r₂) rfl rfl rfl rfl rfl
          have hSJ : Function.update SPrev (.reg r₁)
              (encodeBinaryNat (max (esPrev.regs r₁) (esPrev.regs r₂) -
                min (esPrev.regs r₁) (esPrev.regs r₂))) = SJ := by
            funext s; cases s with
            | input | output | carry | tmpA | tmpB => simp [SPrev, SJ, hEs']
            | reg r' =>
              by_cases hr : r' = r₁
              · subst hr; simp [SPrev, SJ, hEs']
              · simp [SPrev, SJ, hEs', hr]
          have hB1 := hBprev r₁; have hB2 := hBprev r₂
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ ?_⟩
          have := hsp2 t ht c_t hct; dsimp only [S_exec] at hSpPrev' ⊢; omega
        | divConst r d hd hdLe upd =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_divConst] at hEs'
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_divConst_correct spec pc r d hd hdLe
            upd hInstr v1' SPrev (esPrev.regs r) rfl rfl
          have hSJ : Function.update SPrev (.reg r) (encodeBinaryNat (esPrev.regs r / d)) = SJ := by
            funext s; cases s with
            | input | output | carry | tmpA | tmpB => simp [SPrev, SJ, hEs']
            | reg r' =>
              by_cases hr : r' = r
              · subst hr; simp [SPrev, SJ, hEs']
              · simp [SPrev, SJ, hEs', hr]
          have hBr := hBprev r
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ (hsp2 t ht c_t hct).trans hSpPrev'⟩
        | mulConst r c hcLe =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_mulConst] at hEs'
          have hc : 0 < c := hMulPos _ (List.get_mem _ _) r c hcLe hInstr
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_mulConst_correct spec pc r c hc hcLe
            hInstr v1' rfl SPrev (esPrev.regs r) rfl rfl
          have hSJ : Function.update SPrev (.reg r) (encodeBinaryNat (esPrev.regs r * c)) = SJ := by
            funext s; cases s with
            | input | output | carry | tmpA | tmpB => simp [SPrev, SJ, hEs']
            | reg r' =>
              by_cases hr : r' = r
              · subst hr; simp [SPrev, SJ, hEs']
              · simp [SPrev, SJ, hEs', hr]
          have hLogLe : Nat.log2 c ≤ Nat.log2 spec.maxRem := by
            rcases eq_or_ne c 0 with h0 | ha
            · simp [h0]
            · exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr
                (((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)).trans_le' hcLe))
          have hBr := hBprev r
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ ?_⟩
          have := hsp2 t ht c_t hct; dsimp only [S_exec] at hSpPrev' ⊢; omega
        | copyToOut r =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_copyToOut] at hEs'
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_copyToOut_correct spec pc r hInstr
            v1' SPrev (esPrev.regs r) rfl rfl
          have hSJ : Function.update SPrev .output
              (encodeBinaryNat (esPrev.regs r) ++ SPrev .output) = SJ := by
            funext s; cases s with
            | input | carry | tmpA | tmpB | reg _ => simp [SPrev, SJ, hEs']
            | output => simp [SPrev, SJ, hEs']
          have hBr := hBprev r
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ ?_⟩
          have := hsp2 t ht c_t hct; dsimp only [S_exec] at hSpPrev' ⊢; omega
        | emitOut bits hLen =>
          have hEs' := hEs
          rw [hInstr, evalMicroInstr_emitOut] at hEs'
          obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := exec_emitOut_correct spec pc bits hLen
            hInstr v1' rfl SPrev
          have hSJ : Function.update SPrev .output (bits v1'.st ++ SPrev .output) = SJ := by
            funext s; cases s with
            | input | carry | tmpA | tmpB | reg _ => simp [SPrev, SJ, hEs']
            | output => simp [SPrev, SJ, hEs', v1', hv1st']
          rw [hnext, hSJ] at hev2
          refine ⟨k2, by omega, v2, hev2, by simp [hv2st, v1', hv1st', hEs'],
            fun t ht c_t hct ↦ ?_⟩
          have := hsp2 t ht c_t hct
          have hMax := hLen v1'.st
          dsimp only [S_exec] at hSpPrev' ⊢; omega
      obtain ⟨k2, hk2, v2, hev2, hv2st, hsp2⟩ := hStepInstr
      obtain ⟨hev12, hsp12⟩ := iterate_stream_seq spec hevInit hspInit hev2 hsp2
      obtain ⟨hev, hsp⟩ := iterate_stream_seq spec hev1 hsp1 hev12 hsp12
      refine ⟨k1 + (1 + k2), ?_, v2, hev, hv2st, fun t ht c_t hct ↦ ?_⟩
      · have hMulStep : (j + 1) * (9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 9) =
            j * (9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 9) +
              (9 * B + 2 * Nat.log2 spec.maxRem + spec.maxOut + 9) := by ring
        omega
      · have hmax := hsp t ht c_t hct; simp only [max_self] at hmax; exact hmax
  obtain ⟨k, hk, v', hev, _, hsp⟩ := hInd spec.prog.length le_rfl
  have hev' : (flip bind (streamStep spec))^[k]
      (some ⟨some (.exec ⟨0, Nat.zero_lt_succ spec.prog.length⟩), v₀, S₀⟩) =
      some ⟨some (.exec ⟨spec.prog.length, Nat.lt_succ_self _⟩), v', S_fin⟩ := by
    rw [hev]; congr 4; funext s; cases s <;> simp [S_fin, esFin]
  exact ⟨k, hk.trans (Nat.le_succ _), v', hev', hsp⟩

end Papers.arxiv_2501_01599
