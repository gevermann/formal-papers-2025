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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_00680.BSSArithSound

/-!
# Completeness and Equivalence of BSS-to-`QPS⁰` Arithmetization

This module completes the bidirectional soundness-and-completeness characterization of
`arithmetizeBSSCore` and `arithmetizeBSS` by constructing the canonical real trace assignment
(`traceAssignment`) and proving `arithmetizeBSSCore_solvable_iff`, `isSolvable_arithmetizeBSS_iff`,
and `isSolvable_arithmetizeBSS_oracleFree_iff`.

## Main results

* `Papers.arxiv_2502_00680.arithmetizeBSSCore_solvable_iff`
* `Papers.arxiv_2502_00680.isSolvable_arithmetizeBSS_iff`
* `Papers.arxiv_2502_00680.isSolvable_arithmetizeBSS_oracleFree_iff`
-/

public section

namespace Papers.arxiv_2502_00680

/-- Build the canonical real assignment for an accepting `T`-step run of `M.toReal` on `(y, z)`. -/
private noncomputable def traceAssignment (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) (y z : List ℝ) :
    Fin (ArithLayout.of M n T).numVars → ℝ := fun idx =>
  let L := ArithLayout.of M n T
  let cfg (t : ℕ) := M.toReal.runWithSched sched y z t
  let divDen (t : ℕ) : ℝ :=
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.div _ _ b _) => (cfg t).regs b
      | _ => 0
  let divNum (t : ℕ) : ℝ :=
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.div _ a _ _) => (cfg t).regs a
      | _ => 0
  let mulA (t : ℕ) : ℝ :=
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.mul _ a _ _) => (cfg t).regs a
      | _ => 0
  let mulB (t : ℕ) : ℝ :=
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.mul _ _ b _) => (cfg t).regs b
      | _ => 0
  let brVal (t : ℕ) : ℝ :=
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.branchGe r _ _) => (cfg t).regs r
      | _ => 0
  let nbDiff (t : ℕ) : ℝ :=
    match sched.getD t (.nonBit 0) with
    | .nonBit k => (cfg t).qtape k * ((cfg t).qtape k - 1)
    | _ => 0
  let i := idx.val
  if i < L.offHead then
    let t := i / L.S; let s := i % L.S
    if s = configStateIdx L.C (cfg t) then 1 else 0
  else if i < L.offReg then
    let d := i - L.offHead; let t := d / L.H; let h := d % L.H
    if h = (cfg t).head then 1 else 0
  else if i < L.offTape then
    let d := i - L.offReg; let t := d / L.R; let r := d % L.R
    (cfg t).regs r
  else if i < L.offQlen then
    let d := i - L.offTape; let t := d / L.W; let j := d % L.W
    (cfg t).tape j
  else if i < L.offQtape then
    let d := i - L.offQlen; let t := d / L.Q; let q := d % L.Q
    if q = (cfg t).qlen then 1 else 0
  else if i < L.offWit then
    let d := i - L.offQtape; let t := d / L.Q; let q := d % L.Q
    (cfg t).qtape q
  else if i < L.offAux then
    let h := i - L.offWit
    (BSSConfig.init y z).wit h
  else if i < L.offDivW then
    let d := i - L.offAux; let t := d / 18; let a := d % 18
    match a with
    | 0 => if divDen t = 0 then 0 else 1
    | 1 => if divDen t = 0 then 0 else (divDen t)⁻¹
    | 2 => divDen t
    | 3 => divNum t
    | 4 => if divDen t = 0 then 0 else divNum t * (divDen t)⁻¹
    | 5 => mulA t
    | 6 => mulB t
    | 7 => mulA t * mulB t
    | 8 => (cfg t).tape (cfg t).head
    | 9 => (cfg t).wit (cfg t).head
    | 10 => match (cfg t).halted with
      | some _ => 0
      | none => match M.code[(cfg t).pc]? with
        | some (.store r _) => (cfg t).regs r | _ => 0
    | 11 => brVal t
    | 12 => if 0 ≤ brVal t then 1 else 0
    | 13 => if 0 ≤ brVal t then Real.sqrt (brVal t) else Real.sqrt (-(brVal t))
    | 14 => if 0 ≤ brVal t then 0 else (Real.sqrt (-(brVal t)))⁻¹
    | 15 => match (cfg t).halted with
      | some _ => 0
      | none => match M.code[(cfg t).pc]? with
        | some (.queryPush r _) => (cfg t).regs r | _ => 0
    | 16 => nbDiff t
    | _ =>
      let isOra : Bool := match (cfg t).halted with
        | some _ => false
        | none => match M.code[(cfg t).pc]? with | some (.queryOracle _ _) => true | _ => false
      if isOra then (nbDiff t)⁻¹ else 0
  else if i < L.offDoSt then
    let d := i - L.offDivW; let t := d / L.R; let r := d % L.R
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.div d' _ b _) => if d' = r ∧ (cfg t).regs b ≠ 0 then 1 else 0
      | _ => 0
  else if i < L.offDoPu then
    let d := i - L.offDoSt; let t := d / L.H; let h := d % L.H
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.store _ _) => if h = (cfg t).head then 1 else 0
      | _ => 0
  else
    let d := i - L.offDoPu; let t := d / L.Q; let q := d % L.Q
    match (cfg t).halted with
    | some _ => 0
    | none => match M.code[(cfg t).pc]? with
      | some (.queryPush _ _) => if q = (cfg t).qlen then 1 else 0
      | _ => 0

/-- Completeness direction of `arithmetizeBSSCore`. -/
private theorem arithmetizeBSSCore_complete (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) (y z : List ℝ) (hy : y.length = n)
    (hacc : M.toReal.AcceptsWithSched sched y z T) :
    let x := traceAssignment M n T sched y z
    (∀ i : Fin n,
      x ⟨(ArithLayout.of M n T).vTape 0 (i.val + 1),
        (ArithLayout.of M n T).vTape_lt (Nat.zero_le T)
          (by rw [ArithLayout.lt_W_iff]; simp only [ArithLayout.of_n]; omega)⟩ =
        y[i.val]'(by omega)) ∧
    ∀ p ∈ (arithmetizeBSSCore M n T sched).polys, p.eval x = 0 := by
  let L := ArithLayout.of M n T
  let x := traceAssignment M n T sched y z
  have hLC : L.C = M.code.length := rfl
  have hLR : L.R = M.numRegs := rfl
  have hLn : L.n = n := rfl
  have hLT : L.T = T := rfl
  have hoff := L.offsets_le
  let cfg (t : ℕ) := M.toReal.runWithSched sched y z t
  -- Block readouts for `padVal x`.
  have hState : ∀ t ≤ T, ∀ s < L.S,
      padVal x (L.vState t s) = if s = configStateIdx L.C (cfg t) then 1 else 0 := by
    intro t ht s hs
    rw [padVal_of_lt x (L.vState_lt ht hs)]
    obtain ⟨hlt, hdiv, hmod⟩ := L.vState_bounds ht hs
    simp only [x, traceAssignment, hlt, ↓reduceIte, L]
    change (if L.vState t s % L.S = configStateIdx L.C (cfg (L.vState t s / L.S))
      then 1 else 0) = _
    rw [hdiv, hmod]
  have hHead : ∀ t ≤ T, ∀ h < L.H,
      padVal x (L.vHead t h) = if h = (cfg t).head then 1 else 0 := by
    intro t ht h hh
    rw [padVal_of_lt x (L.vHead_lt ht hh)]
    obtain ⟨hge, h2, hsub⟩ := L.vHead_bounds ht hh
    have h1 : ¬ L.vHead t h < L.offHead := by omega
    have hdm := div_mod_of_lt hh (t := t)
    simp only [x, traceAssignment, h1, h2, ↓reduceIte, L]
    change (if (L.vHead t h - L.offHead) % L.H = (cfg ((L.vHead t h - L.offHead) / L.H)).head
      then 1 else 0) = _
    rw [hsub, hdm.1, hdm.2]
  have hReg : ∀ t ≤ T, ∀ r < L.R, padVal x (L.vReg t r) = (cfg t).regs r := by
    intro t ht r hr
    rw [padVal_of_lt x (L.vReg_lt ht hr)]
    obtain ⟨hge, h3, hsub⟩ := L.vReg_bounds ht hr
    have h1 : ¬ L.vReg t r < L.offHead := by omega
    have h2 : ¬ L.vReg t r < L.offReg := by omega
    have hdm := div_mod_of_lt hr (t := t)
    simp only [x, traceAssignment, h1, h2, h3, ↓reduceIte, L]
    change (cfg ((L.vReg t r - L.offReg) / L.R)).regs ((L.vReg t r - L.offReg) % L.R) = _
    rw [hsub, hdm.1, hdm.2]
  have hTape : ∀ t ≤ T, ∀ j < L.W, padVal x (L.vTape t j) = (cfg t).tape j := by
    intro t ht j hj
    rw [padVal_of_lt x (L.vTape_lt ht hj)]
    obtain ⟨hge, h4, hsub⟩ := L.vTape_bounds ht hj
    have h1 : ¬ L.vTape t j < L.offHead := by omega
    have h2 : ¬ L.vTape t j < L.offReg := by omega
    have h3 : ¬ L.vTape t j < L.offTape := by omega
    have hdm := div_mod_of_lt hj (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, ↓reduceIte, L]
    change (cfg ((L.vTape t j - L.offTape) / L.W)).tape ((L.vTape t j - L.offTape) % L.W) = _
    rw [hsub, hdm.1, hdm.2]
  have hQlen : ∀ t ≤ T, ∀ q < L.Q,
      padVal x (L.vQlen t q) = if q = (cfg t).qlen then 1 else 0 := by
    intro t ht q hq
    rw [padVal_of_lt x (L.vQlen_lt ht hq)]
    obtain ⟨hge, h5, hsub⟩ := L.vQlen_bounds ht hq
    have h1 : ¬ L.vQlen t q < L.offHead := by omega
    have h2 : ¬ L.vQlen t q < L.offReg := by omega
    have h3 : ¬ L.vQlen t q < L.offTape := by omega
    have h4 : ¬ L.vQlen t q < L.offQlen := by omega
    have hdm := div_mod_of_lt hq (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, ↓reduceIte, L]
    change (if (L.vQlen t q - L.offQlen) % L.Q = (cfg ((L.vQlen t q - L.offQlen) / L.Q)).qlen
      then 1 else 0) = _
    rw [hsub, hdm.1, hdm.2]
  have hQtape : ∀ t ≤ T, ∀ q < L.Q, padVal x (L.vQtape t q) = (cfg t).qtape q := by
    intro t ht q hq
    rw [padVal_of_lt x (L.vQtape_lt ht hq)]
    obtain ⟨hge, h6, hsub⟩ := L.vQtape_bounds ht hq
    have h1 : ¬ L.vQtape t q < L.offHead := by omega
    have h2 : ¬ L.vQtape t q < L.offReg := by omega
    have h3 : ¬ L.vQtape t q < L.offTape := by omega
    have h4 : ¬ L.vQtape t q < L.offQlen := by omega
    have h5 : ¬ L.vQtape t q < L.offQtape := by omega
    have hdm := div_mod_of_lt hq (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, ↓reduceIte, L]
    change (cfg ((L.vQtape t q - L.offQtape) / L.Q)).qtape ((L.vQtape t q - L.offQtape) % L.Q) = _
    rw [hsub, hdm.1, hdm.2]
  have hWit : ∀ h < L.H, padVal x (L.vWit h) = (BSSConfig.init y z).wit h := by
    intro h hh
    rw [padVal_of_lt x (L.vWit_lt hh)]
    obtain ⟨hge, h7, hsub⟩ := L.vWit_bounds hh
    have h1 : ¬ L.vWit h < L.offHead := by omega
    have h2 : ¬ L.vWit h < L.offReg := by omega
    have h3 : ¬ L.vWit h < L.offTape := by omega
    have h4 : ¬ L.vWit h < L.offQlen := by omega
    have h5 : ¬ L.vWit h < L.offQtape := by omega
    have h6 : ¬ L.vWit h < L.offWit := by omega
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, h7, ↓reduceIte, L]
    rw [hsub]
  have hAux_read : ∀ t < T, ∀ a < 18,
      padVal x (L.vAux t a) =
        let divDen : ℝ := match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with | some (.div _ _ b _) => (cfg t).regs b | _ => 0
        let divNum : ℝ := match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.div _ a' _ _) => (cfg t).regs a' | _ => 0
        let mulA : ℝ := match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.mul _ a' _ _) => (cfg t).regs a' | _ => 0
        let mulB : ℝ := match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.mul _ _ b _) => (cfg t).regs b | _ => 0
        let brVal : ℝ := match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.branchGe r _ _) => (cfg t).regs r | _ => 0
        let nbDiff : ℝ := match sched.getD t (.nonBit 0) with
          | .nonBit k => (cfg t).qtape k * ((cfg t).qtape k - 1) | _ => 0
        match a with
        | 0 => if divDen = 0 then 0 else 1
        | 1 => if divDen = 0 then 0 else divDen⁻¹
        | 2 => divDen
        | 3 => divNum
        | 4 => if divDen = 0 then 0 else divNum * divDen⁻¹
        | 5 => mulA
        | 6 => mulB
        | 7 => mulA * mulB
        | 8 => (cfg t).tape (cfg t).head
        | 9 => (cfg t).wit (cfg t).head
        | 10 => match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.store r _) => (cfg t).regs r | _ => 0
        | 11 => brVal
        | 12 => if 0 ≤ brVal then 1 else 0
        | 13 => if 0 ≤ brVal then Real.sqrt brVal else Real.sqrt (-brVal)
        | 14 => if 0 ≤ brVal then 0 else (Real.sqrt (-brVal))⁻¹
        | 15 => match (cfg t).halted with
          | some _ => 0
          | none => match M.code[(cfg t).pc]? with
            | some (.queryPush r _) => (cfg t).regs r | _ => 0
        | 16 => nbDiff
        | _ =>
          let isOra : Bool := match (cfg t).halted with
            | some _ => false
            | none => match M.code[(cfg t).pc]? with
              | some (.queryOracle _ _) => true | _ => false
          if isOra then nbDiff⁻¹ else 0 := by
    intro t ht a ha
    rw [padVal_of_lt x (L.vAux_lt ht ha)]
    obtain ⟨hge, hlt, hsub⟩ := L.vAux_bounds (hLT ▸ ht) ha
    have h1 : ¬ L.vAux t a < L.offHead := by omega
    have h2 : ¬ L.vAux t a < L.offReg := by omega
    have h3 : ¬ L.vAux t a < L.offTape := by omega
    have h4 : ¬ L.vAux t a < L.offQlen := by omega
    have h5 : ¬ L.vAux t a < L.offQtape := by omega
    have h6 : ¬ L.vAux t a < L.offWit := by omega
    have h7 : ¬ L.vAux t a < L.offAux := by omega
    have hdm := div_mod_of_lt ha (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, h7, hlt, ↓reduceIte, L, hsub,
      hdm.1, hdm.2]
    rfl
  have hDivW : ∀ t < T, ∀ r < L.R,
      padVal x (L.vDivW t r) =
        match (cfg t).halted with
        | some _ => 0
        | none => match M.code[(cfg t).pc]? with
          | some (.div d' _ b _) => if d' = r ∧ (cfg t).regs b ≠ 0 then 1 else 0
          | _ => 0 := by
    intro t ht r hr
    rw [padVal_of_lt x (L.vDivW_lt ht hr)]
    obtain ⟨hge, hlt, hsub⟩ := L.vDivW_bounds (hLT ▸ ht) hr
    have h1 : ¬ L.vDivW t r < L.offHead := by omega
    have h2 : ¬ L.vDivW t r < L.offReg := by omega
    have h3 : ¬ L.vDivW t r < L.offTape := by omega
    have h4 : ¬ L.vDivW t r < L.offQlen := by omega
    have h5 : ¬ L.vDivW t r < L.offQtape := by omega
    have h6 : ¬ L.vDivW t r < L.offWit := by omega
    have h7 : ¬ L.vDivW t r < L.offAux := by omega
    have h8 : ¬ L.vDivW t r < L.offDivW := by omega
    have hdm := div_mod_of_lt hr (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, h7, h8, hlt, ↓reduceIte, L, hsub,
      hdm.1, hdm.2]
    rfl
  have hDoSt : ∀ t < T, ∀ h < L.H,
      padVal x (L.vDoSt t h) =
        match (cfg t).halted with
        | some _ => 0
        | none => match M.code[(cfg t).pc]? with
          | some (.store _ _) => if h = (cfg t).head then 1 else 0
          | _ => 0 := by
    intro t ht h hh
    rw [padVal_of_lt x (L.vDoSt_lt ht hh)]
    obtain ⟨hge, hlt, hsub⟩ := L.vDoSt_bounds (hLT ▸ ht) hh
    have h1 : ¬ L.vDoSt t h < L.offHead := by omega
    have h2 : ¬ L.vDoSt t h < L.offReg := by omega
    have h3 : ¬ L.vDoSt t h < L.offTape := by omega
    have h4 : ¬ L.vDoSt t h < L.offQlen := by omega
    have h5 : ¬ L.vDoSt t h < L.offQtape := by omega
    have h6 : ¬ L.vDoSt t h < L.offWit := by omega
    have h7 : ¬ L.vDoSt t h < L.offAux := by omega
    have h8 : ¬ L.vDoSt t h < L.offDivW := by omega
    have h9 : ¬ L.vDoSt t h < L.offDoSt := by omega
    have hdm := div_mod_of_lt hh (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, h7, h8, h9, hlt, ↓reduceIte, L, hsub,
      hdm.1, hdm.2]
    rfl
  have hDoPu : ∀ t < T, ∀ q < L.Q,
      padVal x (L.vDoPu t q) =
        match (cfg t).halted with
        | some _ => 0
        | none => match M.code[(cfg t).pc]? with
          | some (.queryPush _ _) => if q = (cfg t).qlen then 1 else 0
          | _ => 0 := by
    intro t ht q hq
    rw [padVal_of_lt x (L.vDoPu_lt ht hq)]
    obtain ⟨hge, _, hsub⟩ := L.vDoPu_bounds (hLT ▸ ht) hq
    have h1 : ¬ L.vDoPu t q < L.offHead := by omega
    have h2 : ¬ L.vDoPu t q < L.offReg := by omega
    have h3 : ¬ L.vDoPu t q < L.offTape := by omega
    have h4 : ¬ L.vDoPu t q < L.offQlen := by omega
    have h5 : ¬ L.vDoPu t q < L.offQtape := by omega
    have h6 : ¬ L.vDoPu t q < L.offWit := by omega
    have h7 : ¬ L.vDoPu t q < L.offAux := by omega
    have h8 : ¬ L.vDoPu t q < L.offDivW := by omega
    have h9 : ¬ L.vDoPu t q < L.offDoSt := by omega
    have h10 : ¬ L.vDoPu t q < L.offDoPu := by omega
    have hdm := div_mod_of_lt hq (t := t)
    simp only [x, traceAssignment, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, ↓reduceIte, L, hsub,
      hdm.1, hdm.2]
    rfl
  constructor
  · intro i
    have hW : i.val + 1 < L.W := by rw [L.lt_W_iff]; omega
    have hT0 := hTape 0 (Nat.zero_le T) (i.val + 1) hW
    rw [padVal_of_lt x (L.vTape_lt (Nat.zero_le T) hW)] at hT0
    exact hT0.trans (by simp [cfg, BSSConfig.init_tape_apply, hy, i.isLt])
  · intro p hp
    replace hp := (mem_arithmetizeBSSCore_iff M n T sched p).mp hp
    rcases hp with hinit | ⟨t, ht, hstep⟩ | rfl
    · replace hinit := (mem_initPolys_iff L p).mp hinit
      rcases hinit with ⟨s, hs, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨r, hr, rfl⟩ | rfl |
        ⟨j, hj, hnj, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · rw [eval_qpConst_eq_zero, hState 0 (Nat.zero_le T) s hs]
        simp only [cfg, BSSMachine.runWithSched_zero,
          configStateIdx_of_halted_none (BSSConfig.init_halted y z), BSSConfig.init_pc,
          clampPC_of_le (Nat.zero_le _)]
        by_cases hs0 : s = 0 <;> simp [hs0]
      · rw [eval_qpConst_eq_zero, hHead 0 (Nat.zero_le T) h hh]
        simp only [cfg, BSSMachine.runWithSched_zero, BSSConfig.init_head]
        by_cases hh0 : h = 0 <;> simp [hh0]
      · rw [eval_qpConst_eq_zero, hReg 0 (Nat.zero_le T) r hr]
        simp [cfg]
      · rw [eval_qpConst_eq_zero, hTape 0 (Nat.zero_le T) 0 (by rw [L.lt_W_iff]; omega)]
        simp [cfg, BSSConfig.init_tape_apply, hy, hLn]
      · rw [eval_qpConst_eq_zero, hTape 0 (Nat.zero_le T) j hj]
        simp [cfg, BSSConfig.init_tape_apply, show j ≠ 0 by omega,
          show ¬ j - 1 < y.length by omega]
      · rw [eval_qpConst_eq_zero, hQlen 0 (Nat.zero_le T) q hq]
        simp only [cfg, BSSMachine.runWithSched_zero, BSSConfig.init_qlen]
        by_cases hq0 : q = 0 <;> simp [hq0]
      · rw [eval_qpConst_eq_zero, hQtape 0 (Nat.zero_le T) q hq]
        simp [cfg]
    · have ht_le : t ≤ T := Nat.le_of_lt ht
      have ht1_le : t + 1 ≤ T := ht
      have hhd_le : (cfg t).head ≤ t := (M.toReal.runWithSched_head_and_qlen_le sched y z t).1
      have hhd_ltH : (cfg t).head < L.H := by rw [L.lt_H_iff]; omega
      have hql_ltQ : (cfg t).qlen < L.Q := by
        have : (cfg t).qlen ≤ t := (M.toReal.runWithSched_head_and_qlen_le sched y z t).2
        rw [L.lt_Q_iff]; omega
      have hSt := hState t ht_le
      have hHd := hHead t ht_le
      have hRg := hReg t ht_le
      have hTp := hTape t ht_le
      have hQl := hQlen t ht_le
      have hQt := hQtape t ht_le
      set spec := sched.getD t (.nonBit 0)
      replace hstep := (mem_stepPolys_iff M L sched t p).mp hstep
      rcases hstep with haux | hora | hsta | hhed | hreg | htap | hqry
      · -- `stepAuxPolys`
        replace haux := (mem_stepAuxPolys_iff M L t p).mp haux
        rcases haux with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | ⟨r, hr, rfl⟩ | ⟨h, hh, rfl⟩ | ⟨q, hq, rfl⟩
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aDivDen (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .div _ _ b _ => padVal x (L.vReg t b) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | div _ _ b _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_div] at hlt
                exact (hRg b (by omega)).symm
              | _ => rfl
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aDivNum (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .div _ a _ _ => padVal x (L.vReg t a) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | div _ a _ _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_div] at hlt
                exact (hRg a (by omega)).symm
              | _ => rfl
        · rw [eval_qpBool_eq_zero, hAux_read t ht aDivOk (by decide)]
          dsimp only; split_ifs <;> simp
        · rw [eval_qpMulEq_eq_zero]
          let dv : ℝ := match (cfg t).halted with
            | some _ => 0
            | none => match M.code[(cfg t).pc]? with
              | some (.div _ _ b _) => (cfg t).regs b | _ => 0
          have h2 : padVal x (L.vAux t aDivDen) = dv := hAux_read t ht 2 (by decide)
          have h1 : padVal x (L.vAux t aDivInv) = if dv = 0 then 0 else dv⁻¹ :=
            hAux_read t ht 1 (by decide)
          have h0 : padVal x (L.vAux t aDivOk) = if dv = 0 then 0 else 1 :=
            hAux_read t ht 0 (by decide)
          rw [h2, h1, h0]
          by_cases hv : dv = 0 <;> simp [hv]
        · rw [eval_qpComplMulZero_eq_zero, hAux_read t ht aDivOk (by decide),
            hAux_read t ht aDivDen (by decide)]
          dsimp only; split_ifs with hz <;> simp [hz]
        · rw [eval_qpMulEq_eq_zero, hAux_read t ht aDivNum (by decide),
            hAux_read t ht aDivInv (by decide), hAux_read t ht aDivQuot (by decide)]
          dsimp only; split_ifs <;> simp
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aMulA (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .mul _ a _ _ => padVal x (L.vReg t a) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | mul _ a _ _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_mul] at hlt
                exact (hRg a (by omega)).symm
              | _ => rfl
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aMulB (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .mul _ _ b _ => padVal x (L.vReg t b) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | mul _ _ b _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_mul] at hlt
                exact (hRg b (by omega)).symm
              | _ => rfl
        · rw [eval_qpMulEq_eq_zero, hAux_read t ht aMulA (by decide),
            hAux_read t ht aMulB (by decide), hAux_read t ht aMulProd (by decide)]
          rfl
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aHeadVal (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add,
            List.map_map, Function.comp_def, Rat.cast_one, one_mul]
          have hcongr :
              ((List.range L.H).map fun h =>
                padVal x (L.vHead t h) * padVal x (L.vTape t h)).sum =
              ((List.range L.H).map fun h =>
                (if h = (cfg t).head then (1 : ℝ) else 0) * (cfg t).tape h).sum := by
            refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
            have hhH := List.mem_range.mp hh
            have hhW : h < L.W := by rw [L.lt_H_iff] at hhH; rw [L.lt_W_iff]; exact Or.inr hhH
            rw [hHd h hhH, hTp h hhW]
          rw [hcongr, list_sum_range_oneHot hhd_ltH (cfg t).tape]
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aWitVal (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add,
            List.map_map, Function.comp_def, Rat.cast_one, one_mul]
          have hcongr :
              ((List.range L.H).map fun h =>
                padVal x (L.vHead t h) * padVal x (L.vWit h)).sum =
              ((List.range L.H).map fun h =>
                (if h = (cfg t).head then (1 : ℝ) else 0) * (BSSConfig.init y z).wit h).sum := by
            refine congrArg List.sum (List.map_congr_left fun h hh => ?_)
            have hhH := List.mem_range.mp hh
            rw [hHd h hhH, hWit h hhH]
          rw [hcongr, list_sum_range_oneHot hhd_ltH (BSSConfig.init y z).wit,
            M.toReal.runWithSched_wit sched y z t]
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aStoreVal (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .store r _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | store r _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_store] at hlt
                exact (hRg r (by omega)).symm
              | _ => rfl
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aBrVal (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .branchGe r _ _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | branchGe r _ _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_branchGe] at hlt
                exact (hRg r (by omega)).symm
              | _ => rfl
        · rw [eval_qpBool_eq_zero, hAux_read t ht aBrGe (by decide)]
          dsimp only; split_ifs <;> simp
        · rw [eval_eq_padVal]
          simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_one, Rat.cast_ofNat, List.map_cons,
            List.map_nil, List.sum_cons, List.sum_nil, zero_add, add_zero, neg_one_mul]
          let v : ℝ := match (cfg t).halted with
            | some _ => 0
            | none => match M.code[(cfg t).pc]? with
              | some (.branchGe r _ _) => (cfg t).regs r | _ => 0
          have h11 : padVal x (L.vAux t aBrVal) = v := hAux_read t ht 11 (by decide)
          have h12 : padVal x (L.vAux t aBrGe) = if 0 ≤ v then 1 else 0 :=
            hAux_read t ht 12 (by decide)
          have h13 : padVal x (L.vAux t aBrSq) =
              if 0 ≤ v then Real.sqrt v else Real.sqrt (-v) :=
            hAux_read t ht 13 (by decide)
          rw [h11, h12, h13]
          split_ifs with hge
          · have hsq := Real.mul_self_sqrt hge; linarith
          · have hneg : 0 ≤ -v := by linarith
            have hsq := Real.mul_self_sqrt hneg; linarith
        · rw [eval_eq_padVal]
          simp only [Rat.cast_neg, Rat.cast_one, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, one_mul]
          let v : ℝ := match (cfg t).halted with
            | some _ => 0
            | none => match M.code[(cfg t).pc]? with
              | some (.branchGe r _ _) => (cfg t).regs r | _ => 0
          have h12 : padVal x (L.vAux t aBrGe) = if 0 ≤ v then 1 else 0 :=
            hAux_read t ht 12 (by decide)
          have h13 : padVal x (L.vAux t aBrSq) =
              if 0 ≤ v then Real.sqrt v else Real.sqrt (-v) :=
            hAux_read t ht 13 (by decide)
          have h14 : padVal x (L.vAux t aBrInv) =
              if 0 ≤ v then 0 else (Real.sqrt (-v))⁻¹ :=
            hAux_read t ht 14 (by decide)
          rw [h12, h13, h14]
          split_ifs with hge
          · ring
          · have hpos : 0 < -v := by linarith
            have hne : Real.sqrt (-v) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
            rw [mul_inv_cancel₀ hne]; ring
        · rw [eval_qpAssign_eq_zero, hAux_read t ht aPushVal (by decide)]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .queryPush r _ => padVal x (L.vReg t r) | _ => 0) (fun p => by cases p.2 <;> simp)]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | queryPush r _ =>
                have hlt := instr_regs_lt hcode; simp only [BSSInstr.maxReg_queryPush] at hlt
                exact (hRg r (by omega)).symm
              | _ => rfl
        · rw [eval_qpAssign_eq_zero, hDivW t ht r hr]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .div d _ _ _ => if d = r then padVal x (L.vAux t aDivOk) else 0 | _ => 0)
            (fun p => by cases p.2 <;> simp; split_ifs <;> simp),
            hAux_read t ht aDivOk (by decide)]
          cases hh : (cfg t).halted with
          | some _ => rfl
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none => rfl
            | some inst =>
              cases inst with
              | div d _ b _ =>
                dsimp only; by_cases hdr : d = r <;> by_cases hb : (cfg t).regs b = 0 <;>
                  simp [hdr, hb]
              | _ => rfl
        · rw [eval_qpAssign_eq_zero, hDoSt t ht h hh]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .store _ _ => padVal x (L.vHead t h) | _ => 0) (fun p => by cases p.2 <;> simp),
            hHd h hh]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases M.code[(cfg t).pc]? with
            | none => rfl
            | some inst => cases inst <;> rfl
        · rw [eval_qpAssign_eq_zero, hDoPu t ht q hq]
          simp only [Rat.cast_zero, List.map_nil, List.sum_nil, add_zero, zero_add]
          rw [eval_ic_quad_sum M hLC hSt _ (fun inst => match inst with
            | .queryPush _ _ => padVal x (L.vQlen t q) | _ => 0) (fun p => by cases p.2 <;> simp),
            hQl q hq]
          cases (cfg t).halted with
          | some _ => rfl
          | none =>
            cases M.code[(cfg t).pc]? with
            | none => rfl
            | some inst => cases inst <;> rfl
      · -- `stepOraclePolys`
        have hOraSum : ∀ (filt : ℕ × BSSInstr ℚ → Option ℕ) (g f : ℕ → ℝ),
            (∀ p, filt p = match p.2 with | .queryOracle _ _ => some p.1 | _ => none) →
            (∀ i, g i = padVal x (L.vState t i) * f i) →
            (((indexedCode M).filterMap filt).map g).sum =
            match (cfg t).halted with
            | some _ => 0
            | none => match M.code[(cfg t).pc]? with
              | some (.queryOracle _ _) => f (cfg t).pc | _ => 0 := by
          intro filt g f hfilt hg
          rw [sum_filterMap_eq_sum_map]
          refine (congrArg List.sum (List.map_congr_left fun p _ => ?_)).trans
            ((sum_ic_state_mul M hLC hSt fun p =>
              match p.2 with | .queryOracle _ _ => f p.1 | _ => 0).trans ?_)
          · rw [hfilt p]; cases p.2 <;> simp [hg]
          · cases (cfg t).halted with
            | some _ => rfl
            | none =>
              cases M.code[(cfg t).pc]? with
              | none => rfl
              | some inst => cases inst <;> rfl
        have hIsOra_match :
            (cfg t).halted = none →
            (∃ nY nN, M.code[(cfg t).pc]? = some (.queryOracle nY nN)) →
            spec.Matches (cfg t).currentQuery := by
          intro hh ⟨nY, nN, hcode⟩
          exact hacc.1 t ht hh ⟨nY, nN, by rw [toReal_code_getElem?, hcode]; rfl⟩
        change p ∈ stepOraclePolys M L spec t at hora
        cases hspec : spec with
        | bitQuery b ans =>
          rw [hspec] at hora
          by_cases hblt : b.length < L.Q
          · rw [stepOraclePolys_bitQuery_lt M L b ans t hblt] at hora
            dsimp only at hora
            simp only [List.mem_cons, List.mem_map, List.mem_range] at hora
            rcases hora with rfl | ⟨j, hj, rfl⟩
            · rw [eval_eq_padVal]
              simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
                Rat.cast_neg, one_mul, neg_one_mul]
              rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring),
                hOraSum _ _ (fun _ => -(padVal x (L.vQlen t b.length)))
                  (fun p => by cases p.2 <;> rfl) (fun _ => by ring),
                hQl b.length hblt]
              cases hh : (cfg t).halted with
              | some _ => simp
              | none =>
                cases hcode : M.code[(cfg t).pc]? with
                | none => simp
                | some inst =>
                  cases inst with
                  | queryOracle nY nN =>
                    have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                    rw [hspec, StepQuerySpec.matches_bitQuery] at hm
                    have hlen : b.length = (cfg t).qlen := by
                      have := congrArg List.length hm
                      simpa [BSSConfig.currentQuery_length, length_bitsToReals] using this.symm
                    simp [hlen]
                  | _ => simp
            · rw [eval_eq_padVal]
              simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
                one_mul]
              have hgd : b.getD j false = b[j]'hj := by simp [List.getD_eq_getElem?_getD, hj]
              rw [hOraSum _ _ (fun _ => -(if b[j]'hj then (1 : ℝ) else 0))
                  (fun p => by cases p.2 <;> rfl)
                  (fun _ => by rw [hgd]; split_ifs <;> simp; ring),
                hOraSum _ _ (fun _ => padVal x (L.vQtape t j))
                  (fun p => by cases p.2 <;> rfl) (fun _ => rfl),
                hQt j (by omega)]
              cases hh : (cfg t).halted with
              | some _ => simp
              | none =>
                cases hcode : M.code[(cfg t).pc]? with
                | none => simp
                | some inst =>
                  cases inst with
                  | queryOracle nY nN =>
                    have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                    rw [hspec, StepQuerySpec.matches_bitQuery] at hm
                    have hlen : (cfg t).qlen = b.length := by
                      have := congrArg List.length hm
                      simpa [BSSConfig.currentQuery_length, length_bitsToReals] using this
                    have hj1 : j < (cfg t).currentQuery.length := by
                      rw [BSSConfig.currentQuery_length]; omega
                    have hj2 : j < (bitsToReals b).length := by
                      rw [length_bitsToReals]; exact hj
                    have helem := congrArg (fun l : List ℝ => l[j]?) hm
                    rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
                      BSSConfig.currentQuery_getElem (cfg t) hj1,
                      bitsToReals_getElem b hj2] at helem
                    have hev := Option.some.inj helem
                    linarith
                  | _ => simp
          · rw [stepOraclePolys_bitQuery_ge M L b ans t (by omega)] at hora
            simp only [List.mem_singleton] at hora; subst hora
            rw [eval_eq_padVal]
            simp only [Rat.cast_zero, zero_add, List.map_nil, List.sum_nil, add_zero,
              List.map_map, Function.comp_def, Rat.cast_one, one_mul]
            rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring)]
            cases hh : (cfg t).halted with
            | some _ => rfl
            | none =>
              cases hcode : M.code[(cfg t).pc]? with
              | none => rfl
              | some inst =>
                cases inst with
                | queryOracle nY nN =>
                  have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                  rw [hspec, StepQuerySpec.matches_bitQuery] at hm
                  have hlen : (cfg t).qlen = b.length := by
                    have := congrArg List.length hm
                    simpa [BSSConfig.currentQuery_length, length_bitsToReals] using this
                  omega
                | _ => rfl
        | nonBit k =>
          rw [hspec] at hora
          by_cases hklt : k < L.Q
          · rw [stepOraclePolys_nonBit_lt M L k t hklt] at hora
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hora
            rcases hora with rfl | rfl | rfl
            · rw [eval_eq_padVal]
              simp only [Rat.cast_zero, zero_add, List.map_map, Function.comp_def, Rat.cast_one,
                one_mul]
              rw [sum_flatMap_eq_sum_map]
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
                    simpa [List.map_map, Function.comp_def] using this)]
              cases hh : (cfg t).halted with
              | some _ => simp
              | none =>
                cases hcode : M.code[(cfg t).pc]? with
                | none => simp
                | some inst =>
                  cases inst with
                  | queryOracle nY nN =>
                    have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                    rw [hspec, StepQuerySpec.matches_nonBit] at hm
                    have hkl : k < (cfg t).qlen := by
                      simpa [BSSConfig.currentQuery_length] using hm.1
                    have hcongr : (((List.range L.Q).filter fun q => k < q).map fun q =>
                        padVal x (L.vQlen t q)).sum =
                        (((List.range L.Q).filter fun q => k < q).map fun q =>
                          if q = (cfg t).qlen then (1 : ℝ) else 0).sum := by
                      refine congrArg List.sum (List.map_congr_left fun q hq => ?_)
                      exact hQl q (List.mem_range.mp (List.mem_filter.mp hq).1)
                    rw [hcongr, list_sum_filter_gt_oneHot hql_ltQ, ite_eq_left hkl]; ring
                  | _ => simp
            · rw [eval_qpAssign_eq_zero, show L.vAux t aNbDiff = L.vAux t 16 from rfl,
                hAux_read t ht 16 (by decide)]
              simp only [Rat.cast_zero, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, Rat.cast_neg, Rat.cast_one, zero_add, add_zero, one_mul, neg_one_mul]
              rw [hQt k hklt, show sched.getD t (.nonBit 0) = .nonBit k from hspec]; ring
            · rw [eval_eq_padVal]
              simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
                List.sum_nil, add_zero, Rat.cast_one, one_mul, List.map_map, Function.comp_def,
                Rat.cast_neg, neg_one_mul]
              rw [hOraSum _ _ (fun _ => (-1 : ℝ)) (fun p => by cases p.2 <;> rfl)
                (fun _ => by ring),
                show L.vAux t aNbDiff = L.vAux t 16 from rfl,
                show L.vAux t aNbInv = L.vAux t 17 from rfl,
                hAux_read t ht 16 (by decide), hAux_read t ht 17 (by decide)]
              dsimp only
              cases hh : (cfg t).halted with
              | some _ => simp
              | none =>
                cases hcode : M.code[(cfg t).pc]? with
                | none => simp
                | some inst =>
                  cases inst with
                  | queryOracle nY nN =>
                    have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                    rw [hspec, StepQuerySpec.matches_nonBit] at hm
                    obtain ⟨hkq, hne0, hne1⟩ := hm
                    rw [BSSConfig.currentQuery_getElem (cfg t) hkq] at hne0 hne1
                    have hne : (cfg t).qtape k * ((cfg t).qtape k - 1) ≠ 0 :=
                      mul_ne_zero hne0 (sub_ne_zero.mpr hne1)
                    rw [show sched.getD t (.nonBit 0) = .nonBit k from hspec]
                    simp only [↓reduceIte]
                    rw [mul_inv_cancel₀ hne]; ring
                  | _ => simp
          · rw [stepOraclePolys_nonBit_ge M L k t (by omega)] at hora
            simp only [List.mem_singleton] at hora; subst hora
            rw [eval_eq_padVal]
            simp only [Rat.cast_zero, zero_add, List.map_nil, List.sum_nil, add_zero,
              List.map_map, Function.comp_def, Rat.cast_one, one_mul]
            rw [hOraSum _ _ (fun _ => 1) (fun p => by cases p.2 <;> rfl) (fun _ => by ring)]
            cases hh : (cfg t).halted with
            | some _ => rfl
            | none =>
              cases hcode : M.code[(cfg t).pc]? with
              | none => rfl
              | some inst =>
                cases inst with
                | queryOracle nY nN =>
                  have hm := hIsOra_match hh ⟨nY, nN, hcode⟩
                  rw [hspec, StepQuerySpec.matches_nonBit] at hm
                  have hkq : k < (cfg t).qlen := by
                    simpa [BSSConfig.currentQuery_length] using hm.1
                  omega
                | _ => rfl
      · -- `stepStatePolys` via shared `eval_stepState_rhs`
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hsta
        rw [stepStatePolys_length] at hs
        exact (eval_stepState_rhs M hLC spec hSt
          (fun hh d a b next hcode => by
            rw [hAux_read t ht aDivOk (by decide)]; dsimp only; rw [hh, hcode]; rfl)
          (fun hh r g l hcode => by
            rw [hAux_read t ht aBrGe (by decide)]; dsimp only; rw [hh, hcode]; rfl) hs).mpr
          (hState (t + 1) ht1_le s hs)
      · -- `stepHeadPolys` via shared `eval_stepHead_rhs`
        obtain ⟨h, hh, rfl⟩ := List.mem_iff_getElem.mp hhed
        rw [stepHeadPolys_length] at hh
        exact (eval_stepHead_rhs M hLC spec.answer ht hhd_le hSt hHd hh).mpr
          (hHead (t + 1) ht1_le h hh)
      · -- `stepRegPolys` via shared `eval_stepReg_rhs`
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hreg
        rw [stepRegPolys_length] at hr
        exact (eval_stepReg_rhs M hLC hLR spec.answer hSt hRg (hDivW t ht)
          (fun hh d a b next hcode hb => by
            rw [hAux_read t ht aDivQuot (by decide)]; dsimp only; rw [hh, hcode]
            simp [hb, div_eq_mul_inv])
          (fun hh d a b next hcode => by
            rw [hAux_read t ht aMulProd (by decide)]; dsimp only; rw [hh, hcode]; rfl)
          (hAux_read t ht aHeadVal (by decide))
          (hAux_read t ht aWitVal (by decide)) hr).mpr
          (hReg (t + 1) ht1_le r hr)
      · -- `stepTapePolys`
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp htap
        rw [stepTapePolys_length] at hj
        rw [stepTapePolys_getElem L t j hj]
        by_cases hjH : j < L.H
        · rw [ite_eq_left hjH, eval_qpAssign_eq_zero]
          change padVal x (L.vTape (t + 1) j) = _
          simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul]
          rw [hTape (t + 1) ht1_le j hj, hTp j hj, hDoSt t ht j hjH,
            hAux_read t ht aStoreVal (by decide)]
          dsimp only [cfg]; rw [BSSMachine.runWithSched_succ]
          cases hh : (cfg t).halted with
          | some _ =>
            rw [BSSMachine.stepAns_of_halted hh]; simp [cfg]
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none =>
              rw [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
              simp [cfg]
            | some inst =>
              rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
              cases inst with
              | store r _ =>
                simp only [BSSInstr.map_store]
                by_cases hjh : j = (cfg t).head <;> simp [cfg, hjh]
              | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp [cfg]
              | _ => simp [cfg]
        · rw [ite_eq_right hjH, eval_qpAssign_eq_zero]
          change padVal x (L.vTape (t + 1) j) = _
          simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, Rat.cast_one, one_mul]
          rw [hTape (t + 1) ht1_le j hj, hTp j hj]
          have hjne : j ≠ (cfg t).head := by omega
          dsimp only [cfg] at hjne ⊢; rw [BSSMachine.runWithSched_succ]
          cases hh : (cfg t).halted with
          | some _ => rw [BSSMachine.stepAns_of_halted hh]
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none =>
              rw [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
            | some inst =>
              rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
              cases inst with
              | store r _ =>
                simp only [BSSInstr.map_store]; exact Function.update_of_ne hjne _ _
              | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> rfl
              | _ => simp [cfg]
      · -- `stepQueryTransPolys`
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqry
        have hlenQ : (stepQueryTransPolys M L t).length = L.Q + L.Q :=
          stepQueryTransPolys_length M L t
        by_cases hkl : k < L.Q
        · exact (eval_stepQlen_rhs M hLC spec.answer hSt hQl hkl).mpr
            (hQlen (t + 1) ht1_le k hkl)
        · let q := k - L.Q
          have hq : q < L.Q := by omega
          have hkq : k = L.Q + q := by omega
          have hpEq : (stepQueryTransPolys M L t)[k]'hk =
              qpAssign (L.vQtape (t + 1) q) 0 [(L.vQtape t q, 1)]
                [((L.vDoPu t q, L.vQtape t q), -1), ((L.vDoPu t q, L.vAux t aPushVal), 1)] := by
            simpa [hkq] using stepQueryTransPolys_getElem_qtape M L t q hq
          rw [hpEq, eval_qpAssign_eq_zero]
          change padVal x (L.vQtape (t + 1) q) = _
          simp only [Rat.cast_zero, zero_add, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, Rat.cast_one, Rat.cast_neg, one_mul, neg_one_mul]
          rw [hQtape (t + 1) ht1_le q hq, hQt q hq, hDoPu t ht q hq,
            hAux_read t ht aPushVal (by decide)]
          dsimp only [cfg]; rw [BSSMachine.runWithSched_succ]
          cases hh : (cfg t).halted with
          | some _ => rw [BSSMachine.stepAns_of_halted hh]; simp [cfg]
          | none =>
            cases hcode : M.code[(cfg t).pc]? with
            | none =>
              rw [BSSMachine.stepAns_of_none hh (by rw [toReal_code_getElem?, hcode]; rfl)]
              simp [cfg]
            | some inst =>
              rw [BSSMachine.stepAns_of_some hh (by rw [toReal_code_getElem?, hcode]; rfl)]
              cases inst with
              | queryPush r _ =>
                simp only [BSSInstr.map_queryPush]
                by_cases hqq : q = (cfg t).qlen <;> simp [cfg, hqq]
              | div _ _ _ _ => simp only [BSSInstr.map_div]; split_ifs <;> simp [cfg]
              | _ => simp [cfg]
    · rw [eval_qpConst_eq_zero, hState T le_rfl (L.C + 1) (by rw [L.lt_S_iff]; omega)]
      simp [cfg, configStateIdx_of_halted_true hacc.2]

/-! ### Main equivalence theorems -/

/-- **Main core arithmetization theorem**: for any real input `y` of length `n`,
`arithmetizeBSSCore` admits a real root whose initial input coordinates equal `y` iff there exists
a real witness `z` such that `M.toReal` accepts `(y, z)` within `T` steps matching `sched`. -/
theorem arithmetizeBSSCore_solvable_iff (M : RationalBSSMachine) (n T : ℕ)
    (sched : List StepQuerySpec) (y : List ℝ) (hy : y.length = n) :
    (∃ x : Fin (ArithLayout.of M n T).numVars → ℝ,
      (∀ i : Fin n,
        x ⟨(ArithLayout.of M n T).vTape 0 (i.val + 1),
          (ArithLayout.of M n T).vTape_lt (Nat.zero_le T)
            (by rw [ArithLayout.lt_W_iff]; simp only [ArithLayout.of_n]; omega)⟩ =
          y[i.val]'(by omega)) ∧
      ∀ p ∈ (arithmetizeBSSCore M n T sched).polys, p.eval x = 0) ↔
    ∃ z : List ℝ, M.toReal.AcceptsWithSched sched y z T := by
  constructor
  · rintro ⟨x, hinput, hsol⟩
    exact arithmetizeBSSCore_sound M n T sched y hy x hinput hsol
  · rintro ⟨z, hacc⟩
    exact ⟨traceAssignment M n T sched y z, arithmetizeBSSCore_complete M n T sched y z hy hacc⟩

/-- **Scheduled BSS arithmetization theorem**: `arithmetizeBSS M w T sched` is real-solvable iff
there exists a real witness `z` such that `M.toReal` accepts `(bitsToReals w, z)` in `T` steps
matching `sched`. -/
theorem isSolvable_arithmetizeBSS_iff (M : RationalBSSMachine) (w : List Bool) (T : ℕ)
    (sched : List StepQuerySpec) :
    (arithmetizeBSS M w T sched).IsSolvable ↔
      ∃ z : List ℝ, M.toReal.AcceptsWithSched sched (bitsToReals w) z T := by
  rw [← arithmetizeBSSCore_solvable_iff M w.length T sched (bitsToReals w) (length_bitsToReals w),
    QPSInstance.isSolvable_iff]
  change (∃ x : Fin (ArithLayout.of M w.length T).numVars → ℝ,
      ∀ p ∈ (arithmetizeBSS M w T sched).polys, p.eval x = 0) ↔ _
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, fun i => ?_, fun p hp =>
      hx p ((mem_arithmetizeBSS_iff M w T sched p).mpr (Or.inl hp))⟩
    have hpi : qpConst ((ArithLayout.of M w.length T).vTape 0 (i.val + 1))
        (if w.getD i.val false then 1 else 0) ∈ (arithmetizeBSS M w T sched).polys :=
      (mem_arithmetizeBSS_iff M w T sched _).mpr (Or.inr ⟨i.val, i.isLt, rfl⟩)
    have hW : i.val + 1 < (ArithLayout.of M w.length T).W := by
      rw [ArithLayout.lt_W_iff]; simp only [ArithLayout.of_n]; omega
    have h0T : 0 ≤ (ArithLayout.of M w.length T).T := Nat.zero_le _
    have hv := (eval_qpConst_eq_zero x _ _).mp (hx _ hpi)
    rw [padVal_of_lt x ((ArithLayout.of M w.length T).vTape_lt h0T hW)] at hv
    have hgd : w.getD i.val false = w[i.val] := by simp [List.getD_eq_getElem?_getD, i.isLt]
    rw [hgd] at hv
    have hi' : i.val < (bitsToReals w).length := by rw [length_bitsToReals]; exact i.isLt
    exact hv.trans (by rw [bitsToReals_getElem w hi']; split_ifs <;> simp)
  · rintro ⟨x, hinput, hcore⟩
    refine ⟨x, fun p hp => ?_⟩
    replace hp := (mem_arithmetizeBSS_iff M w T sched p).mp hp
    rcases hp with hp | ⟨i, hi, rfl⟩
    · exact hcore p hp
    · have hW : i + 1 < (ArithLayout.of M w.length T).W := by
        rw [ArithLayout.lt_W_iff]; simp only [ArithLayout.of_n]; omega
      have h0T : 0 ≤ (ArithLayout.of M w.length T).T := Nat.zero_le _
      rw [eval_qpConst_eq_zero,
        padVal_of_lt x ((ArithLayout.of M w.length T).vTape_lt h0T hW), hinput ⟨i, hi⟩]
      have hgd : w.getD i false = w[i] := by simp [List.getD_eq_getElem?_getD, hi]
      rw [hgd]
      have hi' : i < (bitsToReals w).length := by rw [length_bitsToReals]; exact hi
      rw [bitsToReals_getElem w hi']
      split_ifs <;> simp

/-- **Oracle-free BSS arithmetization theorem**: for an oracle-free `RationalBSSMachine`,
`arithmetizeBSS M w T []` is real-solvable iff `M.toReal` accepts `(bitsToReals w, z)` in `T`
steps for some real witness `z`. -/
theorem isSolvable_arithmetizeBSS_oracleFree_iff {M : RationalBSSMachine}
    (hfree : M.IsOracleFree) (w : List Bool) (T : ℕ) :
    (arithmetizeBSS M w T []).IsSolvable ↔
      ∃ z : List ℝ, M.toReal.AcceptsIn ∅ (bitsToReals w) z T := by
  rw [isSolvable_arithmetizeBSS_iff]
  refine exists_congr fun z => ?_
  exact acceptsWithSched_iff_acceptsIn_of_isOracleFree (M.isOracleFree_toReal hfree) ∅ []
    (bitsToReals w) z T

end Papers.arxiv_2502_00680
