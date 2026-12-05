module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.CatalyticComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Catalytic Search Complexity Classes and Implicit-Query Compilers

Defines native catalytic search classes (`CLPSearch`, `CLSearch`, `CLPSearchWithOracle`,
`CLSearchWithOracle`) where a catalytic machine on every initial catalytic tape `τ` restores `τ`
and outputs either `encOption encOut (some b)` with `R a b` when `∃ b, R a b`, or
`encOption encOut none` when no solution exists (`search.tex:48-56`, `oracle.tex:267`). Provides
high-level compilation and black-box oracle-elimination theorems from
`CatalyticImplicitOracleMachine`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Native Catalytic Search Classes (`CLPSearch`, `CLSearch`, Oracle Variants) -/

/-- Predicate that a bitstring `out` is a valid search output for target predicate `P : β → Prop`
under `encOption encOut`: `encOption encOut (some b)` with `P b` if `∃ b, P b`, else
`encOption encOut none`. -/
@[expose] noncomputable def ValidSearchOutput {β : Type*} (encOut : β ↪ List Bool) (P : β → Prop)
    (out : List Bool) : Prop :=
  let _ := Classical.propDecidable
  if ∃ b, P b then ∃ b, P b ∧ out = encOption encOut (some b)
  else out = encOption encOut none

/-- Native oracle-free `CatalyticTM` solving search predicate `P` catalytically on `input`: for
every initial catalytic tape `τ`, `M` halts within `t` steps, restores `τ`, uses `≤ s` work space,
and emits a valid search output for `P`. -/
@[expose] def CatalyticTM.SolvesSearchCatalytically {k : ℕ} {State β : Type*}
    (M : CatalyticTM k State) (encOut : β ↪ List Bool) (P : β → Prop)
    (input : List Bool) (catLen t s : ℕ) : Prop :=
  ∀ τ : Fin catLen → Bool,
    (M.run input τ t).tapes.state = none ∧
    ValidSearchOutput encOut P (M.run input τ t).tapes.output ∧
    (M.run input τ t).catTape = τ ∧
    M.workSpace (M.initCfg input τ) t ≤ s

/-- Native `CatalyticOracleTM` solving search predicate `P` catalytically with oracle `A`. -/
@[expose] def CatalyticOracleTM.SolvesSearchCatalyticallyWithOracle {k : ℕ} {State β : Type*}
    (A : Set (List Bool)) (M : CatalyticOracleTM k State) (encOut : β ↪ List Bool) (P : β → Prop)
    (input : List Bool) (catLen t s : ℕ) : Prop :=
  ∀ τ : Fin catLen → Bool,
    (M.run A input τ t).base.tapes.state = none ∧
    ValidSearchOutput encOut P (M.run A input τ t).base.tapes.output ∧
    (M.run A input τ t).base.catTape = τ ∧
    M.workSpace A (M.initCfg input τ) t ≤ s

theorem CatalyticOracleTM.toCatalyticTM_solvesSearch {k : ℕ} {State β : Type*}
    {encOut : β ↪ List Bool} {P : β → Prop} {input : List Bool} {catLen t s : ℕ}
    {M : CatalyticOracleTM k State} (hfree : M.IsOracleFree)
    (h : M.SolvesSearchCatalyticallyWithOracle ∅ encOut P input catLen t s) :
    M.toCatalyticTM.SolvesSearchCatalytically encOut P input catLen t s := by
  intro τ
  obtain ⟨hhalt, hout, hcat, hspace⟩ := h τ
  have hinit : M.toCatalyticTM.initCfg input τ = (M.initCfg input τ).base := rfl
  have hrun : M.toCatalyticTM.run input τ t = (M.run ∅ input τ t).base := by
    unfold run; dsimp only [CatalyticTM.run_eq]; rw [hinit]; exact runFrom_toCatalyticTM ∅ hfree _ t
  refine ⟨hrun ▸ hhalt, hrun ▸ hout, hrun ▸ hcat, ?_⟩
  rw [hinit, workSpace_toCatalyticTM ∅ hfree]; exact hspace

/-- Search relations solvable in simultaneous polynomial time, `O(log n)` work space, and
polynomial catalytic space (`CLP` search, `search.tex:397-401`). -/
@[expose] def CLPSearch {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pt pc : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticTM k State) (ct₁ ct₂ cs₁ cs₂ cc₁ cc₂ : ℕ),
    ∀ a, M.SolvesSearchCatalytically encOut (R a) (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (ct₁ * pt.eval (enc a).length + ct₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)

/-- Search relations solvable in catalytic logspace (`CL` search, `search.tex:125-133`). -/
@[expose] def CLSearch {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticTM k State) (cs₁ cs₂ cc₁ cc₂ : ℕ) (t : α → ℕ),
    ∀ a, M.SolvesSearchCatalytically encOut (R a) (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂) (t a)
      (cs₁ * Nat.log2 (enc a).length + cs₂)

/-- Search relations solvable in `CLP^A`. -/
@[expose] def CLPSearchWithOracle (A : Set (List Bool)) {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pt pc : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticOracleTM k State) (ct₁ ct₂ cs₁ cs₂ cc₁ cc₂ : ℕ),
    ∀ a, M.SolvesSearchCatalyticallyWithOracle A encOut (R a) (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂)
      (ct₁ * pt.eval (enc a).length + ct₂)
      (cs₁ * Nat.log2 (enc a).length + cs₂)

/-- Search relations solvable in `CL^A`. -/
@[expose] def CLSearchWithOracle (A : Set (List Bool)) {α β : Type} (R : α → β → Prop)
    (enc : α ↪ List Bool) (encOut : β ↪ List Bool) : Prop :=
  ∃ (pc : Polynomial ℕ) (k : ℕ) (State : Type) (_ : Finite State)
    (M : CatalyticOracleTM k State) (cs₁ cs₂ cc₁ cc₂ : ℕ) (t : α → ℕ),
    ∀ a, M.SolvesSearchCatalyticallyWithOracle A encOut (R a) (enc a)
      (cc₁ * pc.eval (enc a).length + cc₂) (t a)
      (cs₁ * Nat.log2 (enc a).length + cs₂)

theorem CLPSearch.toCLSearch {α β : Type} {R : α → β → Prop}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} (h : CLPSearch R enc encOut) :
    CLSearch R enc encOut := by
  obtain ⟨pt, pc, k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  exact ⟨pc, k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, fun a => ct₁ * pt.eval (enc a).length + ct₂, hM⟩

theorem CLPSearchWithOracle.toCLSearchWithOracle {A : Set (List Bool)} {α β : Type}
    {R : α → β → Prop} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    (h : CLPSearchWithOracle A R enc encOut) : CLSearchWithOracle A R enc encOut := by
  obtain ⟨pt, pc, k, State, hfin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  exact ⟨pc, k, State, hfin, M, cs₁, cs₂, cc₁, cc₂, fun a => ct₁ * pt.eval (enc a).length + ct₂, hM⟩

/-! ### 2. Implicit-Query Compilers & Black-Box Oracle Elimination for Search Problems -/

private theorem search_log2_evalPoly_le (p : Polynomial ℕ) :
    ∃ c : ℕ, ∀ n, Nat.log2 (p.eval n) + 1 ≤ c * (Nat.log2 n + 1) := by
  have hbound : ∃ A D : ℕ, ∀ n, p.eval n ≤ A * (n + 1) ^ D := by
    refine ⟨p.sum (fun _ c => c) + 1, p.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ p.support, p.coeff i * n ^ i
        ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ p.natDegree := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) (Polynomial.le_natDegree_of_mem_supp i hi))
      _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
      _ ≤ (p.sum (fun _ c => c) + 1) * (n + 1) ^ p.natDegree :=
          Nat.mul_le_mul_right _ (by simp [Polynomial.sum])
  obtain ⟨A, D, hAD⟩ := hbound
  refine ⟨Nat.size A + 2 * D + 2, fun n => ?_⟩
  have h1 := length_encNat_le_of_le_mul_pow (hAD n)
  have h2 := log2_succ_le_length_encNat (p.eval n)
  have h3 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n)).length + 1 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    by_cases h0 : p.eval n = 0
    · simp [h0]
    · have hlt : p.eval n + 1 < 2 ^ ((p.eval n).size + 1) := by
        have := Nat.lt_size_self (p.eval n); rw [pow_succ]; omega
      exact Nat.size_le.mpr hlt
  nlinarith

private theorem poly_mono_eval (p : Polynomial ℕ) {x y : ℕ} (hxy : x ≤ y) :
    p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy i)

private theorem two_pow_mul_log2_le_poly (K : ℕ) :
    ∃ p : Polynomial ℕ, ∀ n, 2 ^ (K * (Nat.log2 n + 1)) ≤ p.eval n := by
  refine ⟨Polynomial.C (2 ^ K) * (Polynomial.X + Polynomial.C 1) ^ K, fun n => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X]
  rw [Nat.mul_add, mul_one, pow_add, mul_comm (2 ^ (K * Nat.log2 n))]
  refine Nat.mul_le_mul_left (2 ^ K) ?_
  rw [mul_comm K, pow_mul]
  have hbase : 2 ^ Nat.log2 n ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · decide
    · exact (Nat.log2_self_le hpos.ne').trans (Nat.le_succ n)
  exact Nat.pow_le_pow_left hbase K

namespace CatalyticImplicitOracleMachine

/-- Compile an implicit-query machine into `CLPSearchWithOracle`. -/
theorem compile_CLPSearchWithOracle {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {R : α → β → Prop}
    (M : CatalyticImplicitOracleMachine σ ρ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (pCat pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (pCat.eval (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        ValidSearchOutput encOut (R a) (M.run A (qWord a) (enc a) τ T).output ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (pCat.eval (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length))) :
    CLPSearchWithOracle A R enc encOut := by
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := search_log2_evalPoly_le pQlen
  let cStot := 8 * (cS + cQ) + 16
  let pTimeSim := pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) + Polynomial.C 1)
  obtain ⟨K, St, hFin, TM, C, D, _, hcomp⟩ := M.toOracleQM.compile_core true hact hnxt hht
  obtain ⟨pExp, hpExp⟩ := two_pow_mul_log2_le_poly (D * (cStot + 1))
  let pOut : Polynomial ℕ := (pTimeSim + Polynomial.C 1) *
    (pExp + (pPos + Polynomial.C 1) * Polynomial.C (C * (cStot + 1)) *
        (Polynomial.X + Polynomial.C 1)
      + Polynomial.C C * Polynomial.X + pCat + Polynomial.C C)
  refine ⟨pOut, pCat, K, St, hFin, TM, 1, 0, C * cStot, C * (cStot + 1), 1, 0, fun a τ => ?_⟩
  have hcatEq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
  let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
  obtain ⟨T, hT, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a τ'
  obtain ⟨Tsim, hTsim, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toOracleQM_simulates A (qWord a) (enc a) τ' (fun j hj h => (hQl j hj h).2)
      hh hpre hS hOp (fun j hj h => (hQl j hj h).1)
  have hTsim_le : Tsim ≤ pTimeSim.eval (enc a).length := by
    have hev : pTimeSim.eval (enc a).length =
        pTime.eval (enc a).length *
          ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) + 1) := by
      simp [pTimeSim]
    rw [hev]; exact hTsim.trans (Nat.mul_le_mul_right _ hT)
  have hsLen' : ∀ j ≤ Tsim, (encSimOracleSt encS encR
      (M.toOracleQM.run A (enc a) τ' j).state).length ≤ cStot * (Nat.log2 (enc a).length + 1) :=
    fun j hj => by
      have h1 := hsLen j hj; have h2 := hcQ (enc a).length; rw [max_self] at h1
      dsimp only [cStot]; nlinarith
  obtain ⟨steps, hsteps, htmH, htmO, htmC, htmW⟩ := hcomp A (enc a) (pCat.eval (enc a).length) τ'
    Tsim (cStot * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)
    (Or.inl rfl) hsH hsPre hsLen' hsPos
  have hsteps_le : steps ≤ 1 * pOut.eval (enc a).length + 0 := by
    have hpow : 2 ^ (D * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        pExp.eval (enc a).length :=
      (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans (hpExp (enc a).length)
    have hlog : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have hlin : (pPos.eval (enc a).length + 1) * (C * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPos.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by
      have h1 : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * (cStot + 1) * ((enc a).length + 1) := by
        calc C * (cStot * (Nat.log2 (enc a).length + 1) + 1)
            ≤ C * ((cStot + 1) * ((enc a).length + 1)) := Nat.mul_le_mul_left C (by nlinarith)
          _ = C * (cStot + 1) * ((enc a).length + 1) := by ring
      calc (pPos.eval (enc a).length + 1) * (C * (cStot * (Nat.log2 (enc a).length + 1) + 1))
          ≤ (pPos.eval (enc a).length + 1) * (C * (cStot + 1) * ((enc a).length + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = (pPos.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by ring
    have hev : 1 * pOut.eval (enc a).length + 0 = (pTimeSim.eval (enc a).length + 1) *
        (pExp.eval (enc a).length +
          (pPos.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) +
          C * (enc a).length + pCat.eval (enc a).length + C) := by simp [pOut]
    rw [hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
  have htrans : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length) (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.state = none ∧
      ValidSearchOutput encOut (R a)
        (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.output ∧
      (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace A (TM.initCfg (enc a) τ0) (1 * pOut.eval (enc a).length + 0) ≤
        C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run A (enc a) τ' (1 * pOut.eval (enc a).length + 0) = TM.run A (enc a) τ' steps :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le htmH
    refine ⟨heq.symm ▸ htmH, ?_, heq.symm ▸ (htmC.trans (hsC.trans hcat)), ?_⟩
    · rw [heq, htmO, hsO]; exact hout
    · rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le htmH]
      exact htmW.trans hws_le
  exact htrans hcatEq τ fun _ => rfl

/-- Compile an implicit-query machine into `CLSearchWithOracle`. -/
theorem compile_CLSearchWithOracle {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {R : α → β → Prop}
    (M : CatalyticImplicitOracleMachine σ ρ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (pCat pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (pCat.eval (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T : ℕ,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        ValidSearchOutput encOut (R a) (M.run A (qWord a) (enc a) τ T).output ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (pCat.eval (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length))) :
    CLSearchWithOracle A R enc encOut := by
  classical
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := search_log2_evalPoly_le pQlen
  let cStot := 8 * (cS + cQ) + 16
  obtain ⟨K, St, hFin, TM, C, _, _, hcomp⟩ := M.toOracleQM.compile_core true hact hnxt hht
  have hsteps_ex : ∀ a : α, ∃ t_a : ℕ,
      TM.SolvesSearchCatalyticallyWithOracle A encOut (R a) (enc a)
        (1 * pCat.eval (enc a).length + 0) t_a
        (C * cStot * Nat.log2 (enc a).length + C * (cStot + 1)) := by
    intro a
    have hcatEq : 1 * pCat.eval (enc a).length + 0 = pCat.eval (enc a).length := by omega
    have hper : ∀ τ : Fin (1 * pCat.eval (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run A (enc a) τ s_τ).base.tapes.state = none ∧
          ValidSearchOutput encOut (R a) (TM.run A (enc a) τ s_τ).base.tapes.output ∧
          (TM.run A (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace A (TM.initCfg (enc a) τ) s_τ ≤
            C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
      intro τ
      let τ' : Fin (pCat.eval (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a τ'
      obtain ⟨Tsim, _, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
        M.toOracleQM_simulates A (qWord a) (enc a) τ' (fun j hj h => (hQl j hj h).2)
          hh hpre hS hOp (fun j hj h => (hQl j hj h).1)
      have hsLen' : ∀ j ≤ Tsim, (encSimOracleSt encS encR
          (M.toOracleQM.run A (enc a) τ' j).state).length ≤ cStot * (Nat.log2 (enc a).length + 1) :=
        fun j hj => by
          have h1 := hsLen j hj; have h2 := hcQ (enc a).length; rw [max_self] at h1
          dsimp only [cStot]; nlinarith
      obtain ⟨steps, _, htmH, htmO, htmC, htmW⟩ := hcomp A (enc a) (pCat.eval (enc a).length) τ'
        Tsim (cStot * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)
        (Or.inl rfl) hsH hsPre hsLen' hsPos
      have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = pCat.eval (enc a).length) (τ0 : Fin cLen → Bool),
          (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ, (TM.run A (enc a) τ0 s_τ).base.tapes.state = none ∧
            ValidSearchOutput encOut (R a) (TM.run A (enc a) τ0 s_τ).base.tapes.output ∧
            (TM.run A (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace A (TM.initCfg (enc a) τ0) s_τ ≤
              C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        exact ⟨steps, htmH, (htmO.trans hsO).symm ▸ hout, htmC.trans (hsC.trans hcat),
          htmW.trans hws_le⟩
      exact htrans hcatEq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run A (enc a) τ (Finset.univ.sup s_fn) = TM.run A (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨pCat, K, St, hFin, TM, C * cStot, C * (cStot + 1), 1, 0, t_fn, ht_fn⟩

/-- **Black-box `CLP` oracle elimination for search problems**: if `M` solves search relation `R`
with read-only implicit queries to `A ∈ CLP encBits` in polynomial outer time, logspace, and
polynomial catalytic space, then `CLPSearch R enc encOut` (no oracle!). -/
theorem compile_elim_CLPSearch {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {R : α → β → Prop}
    (M : CatalyticImplicitOracleMachine σ ρ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (pCat pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (pCat.eval (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        ValidSearchOutput encOut (R a) (M.run A (qWord a) (enc a) τ T).output ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (pCat.eval (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)))
    (hA : A ∈ CLP encBits) :
    CLPSearch R enc encOut := by
  classical
  obtain ⟨decA, ⟨ptIn, pcIn, kIn, StateIn, hFinIn, M_in, ct1, ct2, cs1, cs2, cc1, cc2, hMin⟩,
    hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => pCat.eval n
  let cIn : ℕ → ℕ := fun m => cc1 * pcIn.eval m + cc2
  have hidNat : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_evalPoly pCat hidNat
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1)
        (ComputableInSpace.budget_evalPoly pcIn hidNat))
      (ComputableInSpace.budget_const cc2)
  obtain ⟨hact, hnxt, hht⟩ := M.toElimQM_parts_inSpace M_in eIn c1Fn cIn hstepOp hnext hhalted
    hqInit hqAct hqNext hqHalt hqOut hc1S hcInS
  let pC2 : Polynomial ℕ := Polynomial.C cc1 * pcIn.comp pQlen + Polynomial.C cc2
  let pCatTot : Polynomial ℕ := pCat + pC2
  let pTIn : Polynomial ℕ := Polynomial.C ct1 * ptIn.comp pQlen + Polynomial.C ct2
  let pTimeTot : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) +
    pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) +
      (pTIn + Polynomial.C 1) * (pTq + Polynomial.C 5) + Polynomial.C 2)
  let pPosTot : Polynomial ℕ := pPos + Polynomial.X + pCatTot
  obtain ⟨cQ, hcQ⟩ := search_log2_evalPoly_le pQlen
  obtain ⟨cSum, hcSum⟩ := search_log2_evalPoly_le (Polynomial.X + pCat + pQlen + pC2)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  obtain ⟨K, St, hFin, TM, C, D, hfree_fn, hcomp⟩ :=
    (M.toElimQM M_in eIn c1Fn cIn).compile_core false hact hnxt hht
  have hfree : TM.IsOracleFree := hfree_fn rfl
  obtain ⟨pExp, hpExp⟩ := two_pow_mul_log2_le_poly (D * (cStot + 1))
  let pOut : Polynomial ℕ := (pTimeTot + Polynomial.C 1) *
    (pExp + (pPosTot + Polynomial.C 1) * Polynomial.C (C * (cStot + 1)) *
        (Polynomial.X + Polynomial.C 1) +
      Polynomial.C C * Polynomial.X + pCatTot + Polynomial.C C)
  refine ⟨pOut, pCatTot, K, St, hFin, TM.toCatalyticTM, 1, 0, C * cStot, C * (cStot + 1), 1, 0,
    fun a => TM.toCatalyticTM_solvesSearch hfree fun τ => ?_⟩
  have hcatEq : 1 * pCatTot.eval (enc a).length + 0 =
      c1Fn (enc a).length + pC2.eval (enc a).length := by simp [pCatTot, c1Fn]
  let τ' : Fin (c1Fn (enc a).length + pC2.eval (enc a).length) → Bool :=
    fun i => τ ⟨i.val, by omega⟩
  obtain ⟨T, hT, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a (catPrefix τ')
  have hQfull : ∀ j < T, M.stepOp (M.run A (qWord a) (enc a) (catPrefix τ') j).state = none →
      let qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
        (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
      qj.length ≤ pQlen.eval (enc a).length ∧ cIn qj.length ≤ pC2.eval (enc a).length ∧
      M_in.ComputesCatalytically qj (cIn qj.length) (encBool (decide (qj ∈ A)))
        (pTIn.eval (enc a).length) (cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2) := by
    intro j hj hnone
    have hql := (hQl j hj hnone).1
    set qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
      (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
    have hc2l : cIn qj.length ≤ pC2.eval (enc a).length := by
      simp only [cIn, pC2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_mono_eval pcIn hql)) _
    have htl : ct1 * ptIn.eval qj.length + ct2 ≤ pTIn.eval (enc a).length := by
      simp only [pTIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_mono_eval ptIn hql)) _
    have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
        cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 := by
      have h1 := ComputableInSpace.nat_log2_mono hql
      have h2 := hcQ (enc a).length
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hdec : decA qj = decide (qj ∈ A) := by cases h : decA qj <;> simp [hdecA, h]
    refine ⟨hql, hc2l, ?_⟩
    have hm := hMin qj
    simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
    exact hm.mono htl hsl
  obtain ⟨Tsim, hTsim, hsOf, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
      (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
  have hTle : Tsim ≤ pTimeTot.eval (enc a).length := by
    have hev : pTimeTot.eval (enc a).length = ((enc a).length + 1) +
        pTime.eval (enc a).length *
          ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) +
            (pTIn.eval (enc a).length + 1) * (pTq.eval (enc a).length + 5) + 2) := by
      simp [pTimeTot]
    rw [hev]; exact hTsim.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) _)
  have hsLen' : ∀ j ≤ Tsim, (encSimElimSt encS encR nSt
      ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).length ≤
      cStot * (Nat.log2 (enc a).length + 1) := fun j hj => by
    have h1 := hsLen j hj; have h2 := hcSum (enc a).length
    have hev : (Polynomial.X + pCat + pQlen + pC2).eval (enc a).length =
        (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length +
          pC2.eval (enc a).length := by simp [c1Fn]
    rw [hev] at h2; dsimp only [cStot]; nlinarith
  have hsPos' : ∀ j < Tsim, ((M.toElimQM M_in eIn c1Fn cIn).action
      ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).scanPos ≤
      pPosTot.eval (enc a).length := fun j hj => by
    have h1 := hsPos j hj
    have hev : pPosTot.eval (enc a).length = pPos.eval (enc a).length + (enc a).length +
        (c1Fn (enc a).length + pC2.eval (enc a).length) := by simp [pPosTot, pCatTot, c1Fn]
    rw [hev]; exact h1.trans (max_le (max_le (by omega) (by omega)) (by omega))
  obtain ⟨steps, hsteps, htmH, htmO, htmC, htmW⟩ := hcomp ∅ (enc a)
    (c1Fn (enc a).length + pC2.eval (enc a).length) τ' Tsim
    (cStot * (Nat.log2 (enc a).length + 1)) (pPosTot.eval (enc a).length)
    (Or.inr hsOf) hsH hsPre hsLen' hsPos'
  have hsteps_le : steps ≤ 1 * pOut.eval (enc a).length + 0 := by
    have hpow : 2 ^ (D * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        pExp.eval (enc a).length :=
      (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans (hpExp (enc a).length)
    have hlog : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have hlin : (pPosTot.eval (enc a).length + 1) *
          (C * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by
      have h1 : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * (cStot + 1) * ((enc a).length + 1) := by
        calc C * (cStot * (Nat.log2 (enc a).length + 1) + 1)
            ≤ C * ((cStot + 1) * ((enc a).length + 1)) := Nat.mul_le_mul_left C (by nlinarith)
          _ = C * (cStot + 1) * ((enc a).length + 1) := by ring
      calc (pPosTot.eval (enc a).length + 1) * (C * (cStot * (Nat.log2 (enc a).length + 1) + 1))
          ≤ (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1) * ((enc a).length + 1)) :=
            Nat.mul_le_mul_left _ h1
        _ = (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by ring
    have hev : 1 * pOut.eval (enc a).length + 0 = (pTimeTot.eval (enc a).length + 1) *
        (pExp.eval (enc a).length +
          (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) +
          C * (enc a).length + (c1Fn (enc a).length + pC2.eval (enc a).length) + C) := by
      simp [pOut, pCatTot, c1Fn]
    rw [hev]; exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
  have htrans : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + pC2.eval (enc a).length)
      (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.state = none ∧
      ValidSearchOutput encOut (R a)
        (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.output ∧
      (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace ∅ (TM.initCfg (enc a) τ0) (1 * pOut.eval (enc a).length + 0) ≤
        C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run ∅ (enc a) τ' (1 * pOut.eval (enc a).length + 0) = TM.run ∅ (enc a) τ' steps :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le htmH
    have hcatRest : (TM.run ∅ (enc a) τ' steps).base.catTape = τ' := by
      rw [htmC, hsC, hcat]; exact catSplice_prefix_slice τ'
    refine ⟨heq.symm ▸ htmH, ?_, heq.symm ▸ hcatRest, ?_⟩
    · rw [heq, htmO, hsO]; exact hout
    · rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le htmH]
      exact htmW.trans hws_le
  exact htrans hcatEq τ fun _ => rfl

/-- **Black-box `CL` oracle elimination for search problems** (`cor:srch`, `search.tex:252-297`).
-/
theorem compile_elim_CLSearch {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {R : α → β → Prop}
    (M : CatalyticImplicitOracleMachine σ ρ)
    (hstepOp : ComputableInSpace M.stepOp encS (encOption encCatOp) fun s => (encS s).length)
    (hnext : ComputableInSpace M.next (encPair encS (encOption encBool)) encS
      fun p => (encPair encS (encOption encBool) p).length)
    (hhalted : ComputableInSpace M.halted encS encBool fun s => (encS s).length)
    (hqInit : ComputableInSpace M.qInit (encPair encS encNat) encR
      fun p => (encPair encS encNat p).length)
    (hqAct : ComputableInSpace M.qMachine.action encR encCatOp fun r => (encR r).length)
    (hqNext : ComputableInSpace M.qMachine.next (encPair encR (encOption encBool)) encR
      fun p => (encPair encR (encOption encBool) p).length)
    (hqHalt : ComputableInSpace M.qMachine.halted encR encBool fun r => (encR r).length)
    (hqOut : ComputableInSpace M.qOut encR (encOption encBool) fun r => (encR r).length)
    (pCat pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (pCat.eval (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (pCat.eval (enc a).length) → Bool),
      ∃ T : ℕ,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        ValidSearchOutput encOut (R a) (M.run A (qWord a) (enc a) τ T).output ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (pCat.eval (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)))
    (hA : A ∈ CL encBits) :
    CLSearch R enc encOut := by
  classical
  obtain ⟨decA, ⟨pcIn, kIn, StateIn, hFinIn, M_in, cs1, cs2, cc1, cc2, tInFn, hMin⟩, hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => pCat.eval n
  let cIn : ℕ → ℕ := fun m => cc1 * pcIn.eval m + cc2
  have hidNat : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_evalPoly pCat hidNat
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1)
        (ComputableInSpace.budget_evalPoly pcIn hidNat))
      (ComputableInSpace.budget_const cc2)
  obtain ⟨hact, hnxt, hht⟩ := M.toElimQM_parts_inSpace M_in eIn c1Fn cIn hstepOp hnext hhalted
    hqInit hqAct hqNext hqHalt hqOut hc1S hcInS
  let pC2 : Polynomial ℕ := Polynomial.C cc1 * pcIn.comp pQlen + Polynomial.C cc2
  let pCatTot : Polynomial ℕ := pCat + pC2
  obtain ⟨cQ, hcQ⟩ := search_log2_evalPoly_le pQlen
  obtain ⟨cSum, hcSum⟩ := search_log2_evalPoly_le (Polynomial.X + pCat + pQlen + pC2)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  obtain ⟨K, St, hFin, TM, C, _, hfree_fn, hcomp⟩ :=
    (M.toElimQM M_in eIn c1Fn cIn).compile_core false hact hnxt hht
  have hfree : TM.IsOracleFree := hfree_fn rfl
  have hsteps_ex : ∀ a : α, ∃ t_a : ℕ,
      TM.toCatalyticTM.SolvesSearchCatalytically encOut (R a) (enc a)
        (1 * pCatTot.eval (enc a).length + 0) t_a
        (C * cStot * Nat.log2 (enc a).length + C * (cStot + 1)) := by
    intro a
    have hcatEq : 1 * pCatTot.eval (enc a).length + 0 =
        c1Fn (enc a).length + pC2.eval (enc a).length := by simp [pCatTot, c1Fn]
    have hper : ∀ τ : Fin (1 * pCatTot.eval (enc a).length + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run ∅ (enc a) τ s_τ).base.tapes.state = none ∧
          ValidSearchOutput encOut (R a) (TM.run ∅ (enc a) τ s_τ).base.tapes.output ∧
          (TM.run ∅ (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace ∅ (TM.initCfg (enc a) τ) s_τ ≤
            C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
      intro τ
      let τ' : Fin (c1Fn (enc a).length + pC2.eval (enc a).length) → Bool :=
        fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a (catPrefix τ')
      let tInMax := (Finset.range T).sup fun j =>
        tInFn (qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
          (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape)
      have hQfull : ∀ j < T, M.stepOp (M.run A (qWord a) (enc a) (catPrefix τ') j).state = none →
          let qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
            (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
          qj.length ≤ pQlen.eval (enc a).length ∧ cIn qj.length ≤ pC2.eval (enc a).length ∧
          M_in.ComputesCatalytically qj (cIn qj.length) (encBool (decide (qj ∈ A)))
            tInMax (cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2) := by
        intro j hj hnone
        have hql := (hQl j hj hnone).1
        set qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
          (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
        have hc2l : cIn qj.length ≤ pC2.eval (enc a).length := by
          simp only [cIn, pC2, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_comp]
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_mono_eval pcIn hql)) _
        have htl : tInFn qj ≤ tInMax :=
          Finset.le_sup (f := fun j => tInFn (qWord a
            (M.run A (qWord a) (enc a) (catPrefix τ') j).state
            (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape)) (Finset.mem_range.mpr hj)
        have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
            cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 := by
          have h1 := ComputableInSpace.nat_log2_mono hql; have h2 := hcQ (enc a).length
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        have hdec : decA qj = decide (qj ∈ A) := by cases h : decA qj <;> simp [hdecA, h]
        refine ⟨hql, hc2l, ?_⟩
        have hm := hMin qj
        simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
        exact hm.mono htl hsl
      obtain ⟨Tsim, _, hsOf, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
        M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
          (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
      have hsLen' : ∀ j ≤ Tsim, (encSimElimSt encS encR nSt
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).length ≤
          cStot * (Nat.log2 (enc a).length + 1) := fun j hj => by
        have h1 := hsLen j hj; have h2 := hcSum (enc a).length
        have hev : (Polynomial.X + pCat + pQlen + pC2).eval (enc a).length =
            (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length +
              pC2.eval (enc a).length := by simp [c1Fn]
        rw [hev] at h2; dsimp only [cStot]; nlinarith
      obtain ⟨steps, _, htmH, htmO, htmC, htmW⟩ := hcomp ∅ (enc a)
        (c1Fn (enc a).length + pC2.eval (enc a).length) τ' Tsim
        (cStot * (Nat.log2 (enc a).length + 1))
        (max (max (pPos.eval (enc a).length) (enc a).length)
          (c1Fn (enc a).length + pC2.eval (enc a).length))
        (Or.inr hsOf) hsH hsPre hsLen' hsPos
      have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + pC2.eval (enc a).length)
          (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ, (TM.run ∅ (enc a) τ0 s_τ).base.tapes.state = none ∧
            ValidSearchOutput encOut (R a) (TM.run ∅ (enc a) τ0 s_τ).base.tapes.output ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace ∅ (TM.initCfg (enc a) τ0) s_τ ≤
              C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        have hcatRest : (TM.run ∅ (enc a) τ' steps).base.catTape = τ' := by
          rw [htmC, hsC, hcat]; exact catSplice_prefix_slice τ'
        exact ⟨steps, htmH, (htmO.trans hsO).symm ▸ hout, hcatRest, htmW.trans hws_le⟩
      exact htrans hcatEq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, TM.toCatalyticTM_solvesSearch hfree fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run ∅ (enc a) τ (Finset.univ.sup s_fn) = TM.run ∅ (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨pCatTot, K, St, hFin, TM.toCatalyticTM, C * cStot, C * (cStot + 1), 1, 0, t_fn, ht_fn⟩

end CatalyticImplicitOracleMachine

/-! ### Semantic API Lemmas -/

theorem ValidSearchOutput_eq {β : Type*} (encOut : β ↪ List Bool) (P : β → Prop)
    (out : List Bool) :
    ValidSearchOutput encOut P out =
      let _ := Classical.propDecidable
      if ∃ b, P b then ∃ b, P b ∧ out = encOption encOut (some b)
      else out = encOption encOut none := rfl

end Papers.arxiv_2512_09374
