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

public import Papers.arxiv_2512_09374.CatalyticHashCompress
public import Papers.arxiv_2512_09374.CatalyticComposition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hash-Compression Implicit `CTISP^A` Compiler, Constructible `α` Schedules, and Query Codec

This module provides:

* `CatalyticImplicitOracleMachine.compile_CTISPFunWithOracle_polyTime` and
  `CTISPFunWithOracle.of_affine_cat`: compiles implicit-query catalytic machines with arbitrary
  polynomial-bounded catalytic space `cB n` into `CTISPFunWithOracle`.
* `IsConstructibleLogAlpha`, `isConstructibleLogAlpha_zero`, `ratLogAlpha`,
  `isConstructibleLogAlpha_of_rat`, and `hashComp_constructible_scaling`: simultaneous
  poly-time/linear-space constructible shift-scale schedules `ΔFn n = Θ((log₂ n + 1)^α)` for all
  rational `α ∈ [0, 1/2]` (and arbitrary constructible real `α ∈ [0, 1/2]`).
* `HCHdr`, `encHCHdr`, `encodeHashWord`, `encodeHashList`, `hashCompQuery`, `decodeHashWord`,
  `decodeHashList`, and `hashCompQuery_injective`: fixed-width virtual query codec.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

/-! ### 1. Polynomial-Time `CTISP^A` Compiler for Implicit-Query Machines -/

section ImplicitCTISP

private theorem log2_evalPoly_le_hc (p : Polynomial ℕ) :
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

/-- Rescale the catalytic-space function of `CTISPFunWithOracle` by an affine factor. -/
theorem CTISPFunWithOracle.of_affine_cat {A : Set (List Bool)} {α β : Type} {f : α → β}
    {enc : α ↪ List Bool} {encOut : β ↪ List Bool} {t s cBase : ℕ → ℕ} {a₁ a₂ : ℕ}
    (h : CTISPFunWithOracle A f enc encOut t s (fun n => a₁ * cBase n + a₂)) :
    CTISPFunWithOracle A f enc encOut t s cBase := by
  obtain ⟨k, State, hFin, M, ct₁, ct₂, cs₁, cs₂, cc₁, cc₂, hM⟩ := h
  refine ⟨k, State, hFin, M, ct₁, ct₂, cs₁, cs₂, cc₁ * a₁, cc₁ * a₂ + cc₂, fun a => ?_⟩
  have heq : cc₁ * (a₁ * cBase (enc a).length + a₂) + cc₂ =
      cc₁ * a₁ * cBase (enc a).length + (cc₁ * a₂ + cc₂) := by ring
  simpa only [heq] using hM a

/-- Compile an implicit-query catalytic machine running in polynomial outer time, `O(log n)`
workspace, and arbitrary polynomially bounded catalytic space `cB n` into
`∃ pOut, CTISPFunWithOracle A f enc encOut (fun n => pOut.eval n) Nat.log2 cB`. -/
theorem CatalyticImplicitOracleMachine.compile_CTISPFunWithOracle_polyTime
    {α β σ ρ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
    {cB : ℕ → ℕ} (M : CatalyticImplicitOracleMachine σ ρ)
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
    (pCatBound pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (hcB_le : ∀ n, cB n ≤ pCatBound.eval n)
    (qWord : ∀ a : α, σ → (Fin (cB (enc a).length) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (cB (enc a).length) → Bool),
      ∃ T ≤ pTime.eval (enc a).length,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (cB (enc a).length) ∧ op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length))) :
    ∃ pOut : Polynomial ℕ,
      CTISPFunWithOracle A f enc encOut (fun n => pOut.eval n) Nat.log2 cB := by
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le_hc pQlen
  let pTimeSim := pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) + Polynomial.C 1)
  let cStot := 8 * (cS + cQ) + 16
  obtain ⟨K, State, hFin, TM, C, D, _, hcomp⟩ := M.toOracleQM.compile_core true hact hnxt hht
  let E := D * (cStot + 1)
  let pPow : Polynomial ℕ := Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E
  let pOut : Polynomial ℕ := (pTimeSim + Polynomial.C 1) *
    (pPow + (pPos + Polynomial.C 1) * Polynomial.C (C * (cStot + 1)) *
      (Polynomial.X + Polynomial.C 1) + Polynomial.C C * Polynomial.X + pCatBound + Polynomial.C C)
  have hpow : ∀ n, 2 ^ (D * (cStot * (Nat.log2 n + 1) + 1)) ≤ pPow.eval n := fun n => by
    have hexp : D * (cStot * (Nat.log2 n + 1) + 1) ≤ E * (Nat.log2 n + 1) := by dsimp [E]; nlinarith
    have hp : 2 ^ Nat.log2 n ≤ n + 1 := by
      by_cases h0 : n = 0
      · simp [h0]
      · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
    have hev : pPow.eval n = 2 ^ E * (n + 1) ^ E := by simp [pPow]
    rw [hev]
    calc 2 ^ (D * (cStot * (Nat.log2 n + 1) + 1))
        ≤ 2 ^ (E * (Nat.log2 n + 1)) := Nat.pow_le_pow_right two_pos hexp
      _ = (2 * 2 ^ Nat.log2 n) ^ E := by rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
      _ ≤ (2 * (n + 1)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp) E
      _ = 2 ^ E * (n + 1) ^ E := mul_pow 2 (n + 1) E
  refine ⟨pOut, K, State, hFin, TM, 1, 0, C * cStot, C * (cStot + 1), 1, 0, fun a τ => ?_⟩
  have hcatEq : 1 * cB (enc a).length + 0 = cB (enc a).length := by omega
  let τ' : Fin (cB (enc a).length) → Bool := fun i => τ ⟨i.val, by omega⟩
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
      (M.toOracleQM.run A (enc a) τ' j).state).length ≤
      cStot * (Nat.log2 (enc a).length + 1) := fun j hj => by
    have h1 := hsLen j hj
    have h2 := hcQ (enc a).length
    rw [max_self] at h1
    dsimp only [cStot]; nlinarith
  obtain ⟨steps, hsteps, htmH, htmO, htmC, htmW⟩ := hcomp A (enc a) (cB (enc a).length) τ'
    Tsim (cStot * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)
    (Or.inl rfl) hsH hsPre hsLen' hsPos
  have hsteps_le : steps ≤ 1 * pOut.eval (enc a).length + 0 := by
    have h1 := hpow (enc a).length
    have hlog_le : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have h2 : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
        C * (cStot + 1) * ((enc a).length + 1) := by
      have h2a : cStot * (Nat.log2 (enc a).length + 1) + 1 ≤
          (cStot + 1) * ((enc a).length + 1) := by nlinarith
      exact (Nat.mul_le_mul_left C h2a).trans (by rw [Nat.mul_assoc])
    have h3 : (pPos.eval (enc a).length + 1) *
        (C * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPos.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have h4 := hcB_le (enc a).length
    have hev : pOut.eval (enc a).length = (pTimeSim.eval (enc a).length + 1) *
        (pPow.eval (enc a).length + (pPos.eval (enc a).length + 1) * (C * (cStot + 1)) *
          ((enc a).length + 1) + C * (enc a).length + pCatBound.eval (enc a).length + C) := by
      simp [pOut]
    rw [one_mul, add_zero, hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
  have hcast : ∀ {cLen : ℕ} (hEq : cLen = cB (enc a).length) (τ0 : Fin cLen → Bool),
      (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.state = none ∧
      (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.output = encOut (f a) ∧
      (TM.run A (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace A (TM.initCfg (enc a) τ0) (1 * pOut.eval (enc a).length + 0) ≤
        C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run A (enc a) τ' (1 * pOut.eval (enc a).length + 0) =
        TM.run A (enc a) τ' steps :=
      TM.runFrom_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le htmH
    refine ⟨heq.symm ▸ htmH, heq.symm ▸ (htmO.trans (hsO.trans hout)),
      heq.symm ▸ (htmC.trans (hsC.trans hcat)), ?_⟩
    rw [TM.workSpace_eq_of_halted A (TM.initCfg (enc a) τ') hsteps_le htmH]
    exact htmW.trans hws_le
  exact hcast hcatEq τ fun _ => rfl

end ImplicitCTISP

/-! ### 2. Constructible `(log₂ n + 1)^α` Shift-Scale Schedules -/

section ConstructibleAlpha

/-- A shift-scale schedule `ΔFn : ℕ → ℕ` is constructible for exponent `α : ℝ` if
`1 ≤ ΔFn n`, `⌈(log₂ n + 1)^α⌉₊ ≤ ΔFn n ≤ c_f * ⌈(log₂ n + 1)^α⌉₊`, and `ΔFn` is computable in
simultaneous polynomial time and linear space in binary input length. -/
@[expose] def IsConstructibleLogAlpha (α : ℝ) (ΔFn : ℕ → ℕ) : Prop :=
  (∀ n, 1 ≤ ΔFn n) ∧
  (∃ c_f : ℕ, 1 ≤ c_f ∧ ∀ n,
    ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊ ≤ ΔFn n ∧
    ΔFn n ≤ c_f * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊) ∧
  (∃ d_f : ℕ, ComputableInO ΔFn encNat encNat
    (fun n => ((encNat n).length + 1) ^ d_f) (fun n => (encNat n).length + 1))

theorem IsConstructibleLogAlpha.inSpace {α : ℝ} {ΔFn : ℕ → ℕ}
    (h : IsConstructibleLogAlpha α ΔFn) :
    ComputableInSpace ΔFn encNat encNat (fun n => (encNat n).length + 1) := by
  obtain ⟨_, _, _, hO⟩ := h
  exact ComputableInSpace.of_inO hO

theorem isConstructibleLogAlpha_zero : IsConstructibleLogAlpha 0 (fun _ => 1) := by
  refine ⟨fun _ => le_rfl, ⟨1, le_rfl, fun n => ?_⟩, ⟨1, ?_⟩⟩
  · simp [Real.rpow_zero]
  · refine (ComputableInO.const (encIn := encNat) (encMid := encNat) 1).mono 4
      (fun n => by simp only [pow_one, encNat_apply]; omega)
      (fun n => by simp only [encNat_apply]; omega)

private theorem natSize_le_self_hc (n : ℕ) : n.size ≤ n :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem natSize_eq_log2_succ {n : ℕ} (hn : 1 ≤ n) : n.size = Nat.log2 n + 1 := by
  have h1 : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have hle : n.size ≤ Nat.log2 n + 1 := Nat.size_le.mpr h2
  have hge : Nat.log2 n + 1 ≤ n.size := by
    by_contra hlt
    push Not at hlt
    have hlt2 : n < 2 ^ n.size := Nat.lt_size_self n
    have hpow : 2 ^ n.size ≤ 2 ^ Nat.log2 n := Nat.pow_le_pow_right two_pos (by omega)
    omega
  omega

private theorem log2_succ_eq_max_size (n : ℕ) : Nat.log2 n + 1 = max 1 n.size := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [natSize_eq_log2_succ (by omega)]; omega

private theorem encNat_len_le_of_le_hc {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  exact Nat.size_le_size h

private theorem encNat_len_add_le_hc (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right two_pos (Nat.le_add_right ..)
  have h2 : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right two_pos (Nat.le_add_left ..)
  rw [pow_succ]; omega

private theorem encNat_len_mul_le_hc (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  rw [encNat_apply, encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len,
    Nat.size_eq_bits_len]
  refine Nat.size_le.mpr ?_
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem encNat_len_pow_le_hc (a k : ℕ) :
    (encNat (a ^ k)).length ≤ k * (encNat a).length + 1 := by
  induction k with
  | zero => simp [encNat_apply]
  | succ k ih =>
    rw [pow_succ]
    have hm := encNat_len_mul_le_hc (a ^ k) a
    rw [Nat.add_mul, one_mul]; omega

private theorem log2Succ_inO :
    ComputableInO (fun n : ℕ => Nat.log2 n + 1) encNat encNat
      (fun n => ((encNat n).length + 1) ^ 3) (fun n => (encNat n).length + 1) := by
  have hstep : ComputableInO (fun p : ℕ × Bool => p.1 + 1) (encPair encNat encBool) encNat
      (fun p => ((encPair encNat encBool p).length + 1) ^ 2)
      (fun p => (encPair encNat encBool p).length + 1) := by
    have h1 := ComputableInO.natAdd.comp
      ((ComputableInO.fst encNat encBool).prod (ComputableInO.const (encMid := encNat) 1))
    refine h1.mono 16 (fun p => ?_) (fun p => ?_)
    · have h1c : (encNat 1).length = 1 := by decide
      set K := (encPair encNat encBool p).length + 1
      have hKdef : K = 2 * (encNat p.1).length + 3 := by
        dsimp only [K]; simp only [length_encPair, encBool_apply, List.length_singleton]
      have hlin : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
      have hsq : (2 * (encNat p.1).length + 1 + 1 + 1) ^ 2 ≤ K ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      simp only [length_encPair, encBool_apply, List.length_singleton, h1c]
      omega
    · simp only [length_encPair, encBool_apply, List.length_singleton,
        show (encNat 1).length = 1 by decide]
      omega
  have hfold_eq : ∀ (l : List Bool) (acc : ℕ), l.foldl (fun a _ => a + 1) acc = acc + l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons _ xs ih => intro acc; simp [ih]; omega
  have hbits : ComputableInO (fun n : ℕ => n.bits) encNat encBits
      (fun n => (encNat n).length + 1) (fun n => (encNat n).length + 1) :=
    (ComputableInO.of_eq (f := fun n : ℕ => n.bits) (encIn := encNat) (encMid := encBits)
      fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)
  have hfold := ComputableInO.foldl (encIn := encNat) (encA := encBool) (encL := encBits)
    (encB := encNat) (list := fun n => n.bits) (init := fun _ => 0) (step := fun a _ => a + 1)
    hbits (ComputableInO.const 0) hstep
    (R := fun n => 16 * ((encNat n).length + 1) ^ 2)
    (Q := fun n => 4 * ((encNat n).length + 1))
    (B := fun n => (encNat n).length + 1)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
        List.length_singleton]
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc i
      have hbn : n.bits.length = (encNat n).length := rfl
      have h1 : 2 * (encNat i).length + 1 + 1 + 1 ≤ 4 * ((encNat n).length + 1) := by omega
      calc _ ≤ (4 * ((encNat n).length + 1)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 16 * ((encNat n).length + 1) ^ 2 := by rw [mul_pow]; norm_num)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi.le, length_encPair, encBool_apply,
        List.length_singleton]
      dsimp only
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc i
      have hbn : n.bits.length = (encNat n).length := rfl
      omega)
    (fun n i hi => by
      rw [hfold_eq, zero_add, List.length_take_of_le hi]
      have hlen : (encNat i).length ≤ i := by
        rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc i
      have hbn : n.bits.length = (encNat n).length := rfl
      omega)
  have hsz : ComputableInO (fun n : ℕ => n.size) encNat encNat
      (fun n => ((encNat n).length + 1) ^ 3) (fun n => (encNat n).length + 1) := by
    refine (hfold.mono 64 (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => ?_
    · have hbn : n.bits.length = (encNat n).length := rfl
      set L := (encNat n).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
      have hL3 : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right hL1 (by omega)
      simp only [encBits_apply, hbn]
      have hmul : L * (16 * L ^ 2 + L + (encNat n).length) ≤ 18 * L ^ 3 := by
        calc L * (16 * L ^ 2 + L + (encNat n).length)
            ≤ L * (16 * L ^ 2 + L ^ 2 + L ^ 2) := Nat.mul_le_mul_left L (by omega)
          _ = 18 * L ^ 3 := by ring
      change L + (encNat n).length + L * (16 * L ^ 2 + L + (encNat n).length) ≤ 64 * (L ^ 3 + 1)
      omega
    · have hbn : n.bits.length = (encNat n).length := rfl
      simp only [encBits_apply, hbn]; omega
    · rw [hfold_eq, zero_add, Nat.size_eq_bits_len]
  have hz := ComputableInO.natIsZero' hsz
  have hres := hz.ite (ComputableInO.const (encMid := encNat) 1) hsz
  refine (hres.mono 8 (fun n => ?_) (fun n => ?_)).of_enc_eq fun n => ?_
  · have hle : (encNat n.size).length ≤ (encNat n).length :=
      encNat_len_le_of_le_hc (natSize_le_self_hc n)
    have hL1 : (encNat n).length + 1 ≤ ((encNat n).length + 1) ^ 3 :=
      Nat.le_self_pow (by decide) _
    split_ifs <;> omega
  · have hle : (encNat n.size).length ≤ (encNat n).length :=
      encNat_len_le_of_le_hc (natSize_le_self_hc n)
    split_ifs <;> omega
  · rw [log2_succ_eq_max_size]
    by_cases h0 : n.size = 0
    · simp [h0]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact congrArg encNat (max_eq_right (Nat.one_le_iff_ne_zero.mpr h0))

private theorem natPow_const_inO (k : ℕ) :
    ComputableInO (fun a : ℕ => a ^ k) encNat encNat
      (fun a => ((encNat a).length + 1) ^ 3) (fun a => (encNat a).length + 1) := by
  induction k with
  | zero =>
    refine (ComputableInO.const (encIn := encNat) (encMid := encNat) 1).mono 4
      (fun a => by
        have h1 : (encNat a).length + 1 ≤ ((encNat a).length + 1) ^ 3 :=
          Nat.le_self_pow (by decide) _
        omega)
      (fun _ => by omega)
  | succ k ih =>
    have hid : ComputableInO (id : ℕ → ℕ) encNat encNat
        (fun a => (encNat a).length + 1) (fun a => (encNat a).length + 1) :=
      (ComputableInO.of_eq fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)
    have hmul := ComputableInO.natMul.comp (ih.prod hid)
    refine (hmul.mono (64 * (k + 2) ^ 3) (fun a => ?_) (fun a => ?_)).of_enc_eq fun a => ?_
    · have hp := encNat_len_pow_le_hc a k
      set L := (encNat a).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hlin : L ≤ L ^ 3 := Nat.le_self_pow (by decide) L
      have h1 : (encNat (a ^ k)).length ≤ k * L + 1 :=
        hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.le_succ _)) 1)
      have h2 : (encPair encNat encNat (a ^ k, a)).length + 1 ≤ (2 * k + 4) * L := by
        rw [length_encPair]
        have h3 : (encNat a).length + 1 = L := rfl
        have h4 : 3 ≤ 3 * L := by omega
        linarith
      have hcube : ((encPair encNat encNat (a ^ k, a)).length + 1) ^ 3 ≤
          (2 * k + 4) ^ 3 * L ^ 3 := by
        calc _ ≤ ((2 * k + 4) * L) ^ 3 := Nat.pow_le_pow_left h2 3
          _ = (2 * k + 4) ^ 3 * L ^ 3 := mul_pow ..
      have hk3 : (2 * k + 4) ^ 3 = 8 * (k + 2) ^ 3 := by ring
      have hcube2 : ((encPair encNat encNat (a ^ k, a)).length + 1) ^ 3 ≤
          8 * (k + 2) ^ 3 * L ^ 3 := hk3 ▸ hcube
      have hk1 : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hL3_le : L ^ 3 ≤ (k + 2) ^ 3 * L ^ 3 := Nat.le_mul_of_pos_left _ hk1
      have hmul_rhs : 64 * (k + 2) ^ 3 * (L ^ 3 + 1) =
          64 * ((k + 2) ^ 3 * L ^ 3) + 64 * (k + 2) ^ 3 := by ring
      simp only [id_eq]
      change L ^ 3 + L + ((encPair encNat encNat (a ^ k, a)).length + 1) ^ 3 ≤
        64 * (k + 2) ^ 3 * (L ^ 3 + 1)
      rw [hmul_rhs, Nat.mul_assoc 8] at *
      omega
    · have hp := encNat_len_pow_le_hc a k
      set L := (encNat a).length + 1
      have hk1 : 1 ≤ (k + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      have hk_le : k + 2 ≤ (k + 2) ^ 3 := Nat.le_self_pow (by decide) _
      have h1 : (encNat (a ^ k)).length ≤ k * L + 1 :=
        hp.trans (Nat.add_le_add_right (Nat.mul_le_mul_left k (Nat.le_succ _)) 1)
      have h2 : (encPair encNat encNat (a ^ k, a)).length + 1 ≤ (2 * k + 4) * L := by
        rw [length_encPair]
        have h3 : (encNat a).length + 1 = L := rfl
        have h4 : 3 ≤ 3 * L := by omega
        linarith
      have h3 : (2 * k + 4) * L ≤ 2 * ((k + 2) ^ 3 * L) := by
        have : 2 * k + 4 ≤ 2 * (k + 2) ^ 3 := by omega
        calc (2 * k + 4) * L ≤ 2 * (k + 2) ^ 3 * L := Nat.mul_le_mul_right L this
          _ = 2 * ((k + 2) ^ 3 * L) := Nat.mul_assoc ..
      have hL_le : L ≤ (k + 2) ^ 3 * L := Nat.le_mul_of_pos_left L hk1
      have hmul_rhs : 64 * (k + 2) ^ 3 * (L + 1) =
          64 * ((k + 2) ^ 3 * L) + 64 * (k + 2) ^ 3 := by ring
      simp only [id_eq]
      change L + L + ((encPair encNat encNat (a ^ k, a)).length + 1) ≤
        64 * (k + 2) ^ 3 * (L + 1)
      rw [hmul_rhs]; omega
    · simp [pow_succ]

/-- Computable step finding `⌈(Nat.log2 n + 1)^(p/q)⌉₊` via `L` iterations from `d = 1`. -/
@[expose] def ratLogAlphaStep (p q : ℕ) (st : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if st.1 ^ p ≤ st.2 ^ q then st else (st.1, st.2 + 1)

/-- Computable exact ceiling `⌈(Nat.log2 n + 1)^(p/q)⌉₊` for `2 * p ≤ q` and `1 ≤ q`. -/
@[expose] def ratLogAlpha (p q n : ℕ) : ℕ :=
  (n.bits.foldl (ratLogAlphaStep p q) (Nat.log2 n + 1, 1)).2

private theorem ratLogAlphaStep_foldl_eq (p q L : ℕ) (hL : 1 ≤ L) (hLp : L ^ p ≤ L ^ q) :
    ∀ (l : List Bool) (d : ℕ), 1 ≤ d → d ≤ L →
      (∀ x, 1 ≤ x → x < d → ¬ L ^ p ≤ x ^ q) →
      (l.foldl (ratLogAlphaStep p q) (L, d)).1 = L ∧
      (∀ d', d ≤ d' → d' ≤ d + l.length → L ^ p ≤ d' ^ q →
        (∀ x, 1 ≤ x → x < d' → ¬ L ^ p ≤ x ^ q) →
        (l.foldl (ratLogAlphaStep p q) (L, d)).2 = d') := by
  intro l
  induction l with
  | nil =>
    intro d hd1 hdL hmin
    refine ⟨rfl, fun d' hd1' hd2' _ _ => by
      simp only [List.foldl_nil, List.length_nil, add_zero] at hd2' ⊢; omega⟩
  | cons _ xs ih =>
    intro d hd1 hdL hmin
    simp only [List.foldl_cons]
    unfold ratLogAlphaStep
    split_ifs with hfit
    · have hih := ih d hd1 hdL hmin
      refine ⟨hih.1, fun d' hd1' _ hfit' hmin' => ?_⟩
      have hd_eq : d' = d := by
        by_contra hne
        exact hmin' d hd1 (by omega) hfit
      rcases hd_eq with rfl
      exact hih.2 d' le_rfl (Nat.le_add_right ..) hfit hmin
    · have hdlt : d < L := by
        by_contra hge
        have : d = L := by omega
        subst this; exact hfit hLp
      have hmin1 : ∀ x, 1 ≤ x → x < d + 1 → ¬ L ^ p ≤ x ^ q := fun x hx1 hx2 => by
        by_cases hlt : x < d
        · exact hmin x hx1 hlt
        · have : x = d := by omega
          subst this; exact hfit
      have hih := ih (d + 1) (by omega) (by omega) hmin1
      refine ⟨hih.1, fun d' hd1' hd2' hfit' hmin' => ?_⟩
      have hdne : d' ≠ d := fun heq => hfit (heq ▸ hfit')
      exact hih.2 d' (by omega) (by simp only [List.length_cons] at hd2'; omega) hfit' hmin'

private theorem ratLogAlpha_eq_ceil {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (n : ℕ) :
    ratLogAlpha α.num.toNat α.den n = ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (α : ℝ)⌉₊ := by
  set p := α.num.toNat
  set q := α.den
  set L := Nat.log2 n + 1
  have hqpos : 0 < q := α.pos
  have hnum_nn : 0 ≤ α.num := Rat.num_nonneg.mpr hα0
  have hp_cast : (p : ℝ) = (α.num : ℝ) := by
    have : (p : ℤ) = α.num := Int.toNat_of_nonneg hnum_nn
    exact_mod_cast this
  have hαR : (α : ℝ) = (p : ℝ) / (q : ℝ) := by
    rw [Rat.cast_def, hp_cast]
  have hpq : p ≤ q := by
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
    have h1 : (α : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hα1
    norm_num at h1
    rw [hαR] at h1
    have h2 : (p : ℝ) ≤ (q : ℝ) := by
      have := (div_le_iff₀ hqR).mp h1; linarith
    exact_mod_cast h2
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLp : L ^ p ≤ L ^ q := Nat.pow_le_pow_right hL1 hpq
  have hiff : ∀ d : ℕ, ⌈(L : ℝ) ^ (α : ℝ)⌉₊ ≤ d ↔ L ^ p ≤ d ^ q := by
    intro d
    rw [Nat.ceil_le, hαR]
    have hLposR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    have hrpow_nn : (0 : ℝ) ≤ (L : ℝ) ^ ((p : ℝ) / (q : ℝ)) := by positivity
    have hd_nn : (0 : ℝ) ≤ (d : ℝ) := by positivity
    have hpow_eq : ((L : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q = (L : ℝ) ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLposR.le]
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hqpos.ne'
      rw [div_mul_cancel₀ _ hqne, Real.rpow_natCast]
    constructor
    · intro h
      have h1 : ((L : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ (d : ℝ) ^ q :=
        pow_le_pow_left₀ hrpow_nn h q
      rw [hpow_eq] at h1
      exact_mod_cast h1
    · intro h
      have h1 : ((L : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q ≤ (d : ℝ) ^ q := by
        rw [hpow_eq]; exact_mod_cast h
      by_contra hlt
      push Not at hlt
      have h2 : (d : ℝ) ^ q < ((L : ℝ) ^ ((p : ℝ) / (q : ℝ))) ^ q :=
        pow_lt_pow_left₀ hlt hd_nn hqpos.ne'
      linarith
  set c := ⌈(L : ℝ) ^ (α : ℝ)⌉₊
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) < (L : ℝ) ^ (α : ℝ) := by positivity
    exact Nat.ceil_pos.mpr this
  have hcL : c ≤ L := (hiff L).mpr hLp
  have hcFit : L ^ p ≤ c ^ q := (hiff c).mp le_rfl
  have hcMin : ∀ x, 1 ≤ x → x < c → ¬ L ^ p ≤ x ^ q := fun x _ hxc hfit =>
    absurd ((hiff x).mpr hfit) (by omega)
  unfold ratLogAlpha
  by_cases hn : n = 0
  · subst hn
    have hL_eq : L = 1 := rfl
    have hc_eq : c = 1 := by omega
    simp [hc_eq]
  · have hlen : n.bits.length = L := by
      rw [Nat.size_eq_bits_len, natSize_eq_log2_succ (by omega)]
    exact (ratLogAlphaStep_foldl_eq p q L hL1 hLp n.bits 1 le_rfl hL1 (fun _ _ h => by omega)).2
      c hc1 (by omega) hcFit hcMin

/-- Every rational exponent `α ∈ [0, 1/2]` admits a simultaneous `O((len+1)^4)`-time,
`O(len+1)`-space constructible shift-scale schedule `ratLogAlpha α.num.toNat α.den`. -/
theorem isConstructibleLogAlpha_of_rat {α : ℚ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    IsConstructibleLogAlpha (α : ℝ) (ratLogAlpha α.num.toNat α.den) := by
  set p := α.num.toNat
  set q := α.den
  have hval : ∀ n, ratLogAlpha p q n = ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ (α : ℝ)⌉₊ :=
    ratLogAlpha_eq_ceil hα0 hα1
  refine ⟨fun n => ?_, ⟨1, le_rfl, fun n => ?_⟩, ⟨4, ?_⟩⟩
  · rw [hval n]
    have : (0 : ℝ) < ((Nat.log2 n + 1 : ℕ) : ℝ) ^ (α : ℝ) := by positivity
    exact Nat.ceil_pos.mpr this
  · rw [hval n, one_mul]; exact ⟨le_rfl, le_rfl⟩
  · let encS := encPair encNat encNat
    let encA := encPair encS encBool
    have hst := ComputableInO.fst encS encBool
    have hL := (ComputableInO.fst encNat encNat).comp_linear hst
    have hd := (ComputableInO.snd encNat encNat).comp_linear hst
    have hLp := (natPow_const_inO p).comp hL
    have hdq := (natPow_const_inO q).comp hd
    have hle := ComputableInDegree.natLe.inO_one.comp (hLp.prod hdq)
    have hd1 := ComputableInO.natAdd.comp (hd.prod (ComputableInO.const (encMid := encNat) 1))
    have hstepRaw := hle.ite hst (hL.prod hd1)
    have hstep : ComputableInO (fun a : (ℕ × ℕ) × Bool => ratLogAlphaStep p q a.1 a.2)
        encA encS (fun a => ((encA a).length + 1) ^ 3) (fun a => (encA a).length + 1) := by
      refine (hstepRaw.mono (256 * (p + q + 4) ^ 2) (fun a => ?_) (fun a => ?_)).of_enc_eq
        fun a => ?_
      · rcases a with ⟨⟨Lv, dv⟩, bit⟩
        set K := (encA ((Lv, dv), bit)).length + 1
        have hKdef : K = 2 * (2 * (encNat Lv).length + 1 + (encNat dv).length) + 3 := by
          dsimp only [K, encA, encS]
          simp only [length_encPair, encBool_apply, List.length_singleton]
        have hK1 : 1 ≤ K := Nat.succ_pos _
        have hK_le_cube : K ≤ K ^ 3 := Nat.le_self_pow (by decide) K
        have hKsq_le_cube : K ^ 2 ≤ K ^ 3 := Nat.pow_le_pow_right hK1 (by omega)
        have hLpL := encNat_len_pow_le_hc Lv p
        have hdqL := encNat_len_pow_le_hc dv q
        have hd1L := encNat_len_add_le_hc dv 1
        have h1c : (encNat 1).length = 1 := by decide
        have hL_le : (encNat Lv).length + 1 ≤ K := by omega
        have hd_le : (encNat dv).length + 1 ≤ K := by omega
        have hLcube : ((encNat Lv).length + 1) ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hL_le 3
        have hdcube : ((encNat dv).length + 1) ^ 3 ≤ K ^ 3 := Nat.pow_le_pow_left hd_le 3
        have hd1_sq : (2 * (encNat dv).length + 1 + 1 + 1) ^ 2 ≤ K ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hLpK : (encNat (Lv ^ p)).length ≤ (p + q + 4) * K :=
          hLpL.trans (by
            have : p * (encNat Lv).length ≤ p * K := Nat.mul_le_mul_left p (by omega)
            have : 1 ≤ 4 * K := by omega
            have : (p + q + 4) * K = p * K + q * K + 4 * K := by ring
            omega)
        have hdqK : (encNat (dv ^ q)).length ≤ (p + q + 4) * K :=
          hdqL.trans (by
            have : q * (encNat dv).length ≤ q * K := Nat.mul_le_mul_left q (by omega)
            have : 1 ≤ 4 * K := by omega
            have : (p + q + 4) * K = p * K + q * K + 4 * K := by ring
            omega)
        have hC1 : 1 ≤ (p + q + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hC_le : p + q + 4 ≤ (p + q + 4) ^ 2 := Nat.le_self_pow two_ne_zero _
        have hCK : (p + q + 4) * K ≤ (p + q + 4) ^ 2 * K ^ 3 :=
          Nat.mul_le_mul hC_le hK_le_cube
        have hK3_le : K ^ 3 ≤ (p + q + 4) ^ 2 * K ^ 3 := Nat.le_mul_of_pos_left _ hC1
        have hrhs : 256 * (p + q + 4) ^ 2 * (K ^ 3 + 1) =
            256 * ((p + q + 4) ^ 2 * K ^ 3) + 256 * (p + q + 4) ^ 2 := by ring
        dsimp only [encA, encS]
        simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton, h1c]
        change _ ≤ 256 * (p + q + 4) ^ 2 * (K ^ 3 + 1)
        rw [hrhs]
        split_ifs <;> omega
      · rcases a with ⟨⟨Lv, dv⟩, bit⟩
        set K := (encA ((Lv, dv), bit)).length + 1
        have hKdef : K = 2 * (2 * (encNat Lv).length + 1 + (encNat dv).length) + 3 := by
          dsimp only [K, encA, encS]
          simp only [length_encPair, encBool_apply, List.length_singleton]
        have hLpL := encNat_len_pow_le_hc Lv p
        have hdqL := encNat_len_pow_le_hc dv q
        have hd1L := encNat_len_add_le_hc dv 1
        have h1c : (encNat 1).length = 1 := by decide
        have hLpK : (encNat (Lv ^ p)).length ≤ (p + q + 4) * K :=
          hLpL.trans (by
            have : p * (encNat Lv).length ≤ p * K := Nat.mul_le_mul_left p (by omega)
            have : 1 ≤ 4 * K := by omega
            have : (p + q + 4) * K = p * K + q * K + 4 * K := by ring
            omega)
        have hdqK : (encNat (dv ^ q)).length ≤ (p + q + 4) * K :=
          hdqL.trans (by
            have : q * (encNat dv).length ≤ q * K := Nat.mul_le_mul_left q (by omega)
            have : 1 ≤ 4 * K := by omega
            have : (p + q + 4) * K = p * K + q * K + 4 * K := by ring
            omega)
        have hC1 : 1 ≤ (p + q + 4) ^ 2 := Nat.one_le_pow _ _ (by omega)
        have hC_le : p + q + 4 ≤ (p + q + 4) ^ 2 := Nat.le_self_pow two_ne_zero _
        have hCK : (p + q + 4) * K ≤ (p + q + 4) ^ 2 * K := Nat.mul_le_mul_right K hC_le
        have hK_le : K ≤ (p + q + 4) ^ 2 * K := Nat.le_mul_of_pos_left K hC1
        have hrhs : 256 * (p + q + 4) ^ 2 * (K + 1) =
            256 * ((p + q + 4) ^ 2 * K) + 256 * (p + q + 4) ^ 2 := by ring
        dsimp only [encA, encS]
        simp only [Function.comp_apply, length_encPair, encBool_apply, List.length_singleton, h1c]
        change _ ≤ 256 * (p + q + 4) ^ 2 * (K + 1)
        rw [hrhs]
        split_ifs <;> omega
      · rcases a with ⟨⟨Lv, dv⟩, bit⟩
        unfold ratLogAlphaStep
        by_cases h : Lv ^ p ≤ dv ^ q <;> simp [h]
    have hbits : ComputableInO (fun n : ℕ => n.bits) encNat encBits
        (fun n => (encNat n).length + 1) (fun n => (encNat n).length + 1) :=
      (ComputableInO.of_eq (f := fun n : ℕ => n.bits) (encIn := encNat) (encMid := encBits)
        fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)
    have hinit : ComputableInO (fun n : ℕ => (Nat.log2 n + 1, 1)) encNat encS
        (fun n => ((encNat n).length + 1) ^ 3) (fun n => (encNat n).length + 1) :=
      (log2Succ_inO.prod (ComputableInO.const (encMid := encNat) 1)).mono 4
        (fun n => by
          have h2 : (encNat n).length + 1 ≤ ((encNat n).length + 1) ^ 3 :=
            Nat.le_self_pow (by decide) _
          omega)
        (fun n => by omega)
    have hinv : ∀ (L : ℕ) (l : List Bool) (d : ℕ),
        (l.foldl (ratLogAlphaStep p q) (L, d)).1 = L ∧
        (l.foldl (ratLogAlphaStep p q) (L, d)).2 ≤ d + l.length := by
      intro L l
      induction l with
      | nil => intro d; exact ⟨rfl, le_rfl⟩
      | cons _ xs ih =>
        intro d
        simp only [List.foldl_cons, List.length_cons]
        unfold ratLogAlphaStep
        split_ifs
        · exact ⟨(ih d).1, (ih d).2.trans (by omega)⟩
        · exact ⟨(ih (d + 1)).1, (ih (d + 1)).2.trans (by omega)⟩
    have hfold := ComputableInO.foldl (encIn := encNat) (encA := encBool) (encL := encBits)
      (encB := encS) (list := fun n => n.bits) (init := fun n => (Nat.log2 n + 1, 1))
      (step := ratLogAlphaStep p q) hbits hinit hstep
      (R := fun n => 4096 * ((encNat n).length + 1) ^ 3)
      (Q := fun n => 16 * ((encNat n).length + 1))
      (B := fun n => 16 * ((encNat n).length + 1))
      (fun n i hi => by
        have hv := hinv (Nat.log2 n + 1) (n.bits.take i) 1
        have hlen1 : (encNat (Nat.log2 n + 1)).length ≤ (encNat n).length + 1 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact (natSize_le_self_hc _).trans (by rw [log2_succ_eq_max_size]; omega)
        have hlen2 : (encNat ((n.bits.take i).foldl (ratLogAlphaStep p q)
            (Nat.log2 n + 1, 1)).2).length ≤ (encNat n).length + 1 := by
          have hle : ((n.bits.take i).foldl (ratLogAlphaStep p q) (Nat.log2 n + 1, 1)).2 ≤
              (encNat n).length + 1 := by
            have := hv.2; rw [List.length_take_of_le hi.le] at this
            have hbn : n.bits.length = (encNat n).length := rfl
            omega
          exact (encNat_len_le_of_le_hc hle).trans (by
            rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc _)
        dsimp only [encA, encS]
        rw [length_encPair, length_encPair, hv.1, encBool_apply, List.length_singleton]
        have h1 : 2 * (2 * (encNat (Nat.log2 n + 1)).length + 1 +
            (encNat ((n.bits.take i).foldl (ratLogAlphaStep p q) (Nat.log2 n + 1, 1)).2).length) +
            1 + 1 + 1 ≤ 16 * ((encNat n).length + 1) := by omega
        calc _ ≤ (16 * ((encNat n).length + 1)) ^ 3 := Nat.pow_le_pow_left h1 3
          _ = 4096 * ((encNat n).length + 1) ^ 3 := by rw [mul_pow]; norm_num)
      (fun n i hi => by
        have hv := hinv (Nat.log2 n + 1) (n.bits.take i) 1
        have hlen1 : (encNat (Nat.log2 n + 1)).length ≤ (encNat n).length + 1 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact (natSize_le_self_hc _).trans (by rw [log2_succ_eq_max_size]; omega)
        have hlen2 : (encNat ((n.bits.take i).foldl (ratLogAlphaStep p q)
            (Nat.log2 n + 1, 1)).2).length ≤ (encNat n).length + 1 := by
          have hle : ((n.bits.take i).foldl (ratLogAlphaStep p q) (Nat.log2 n + 1, 1)).2 ≤
              (encNat n).length + 1 := by
            have := hv.2; rw [List.length_take_of_le hi.le] at this
            have hbn : n.bits.length = (encNat n).length := rfl
            omega
          exact (encNat_len_le_of_le_hc hle).trans (by
            rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc _)
        dsimp only [encA, encS]
        rw [length_encPair, length_encPair, hv.1, encBool_apply, List.length_singleton]
        dsimp only; omega)
      (fun n i hi => by
        have hv := hinv (Nat.log2 n + 1) (n.bits.take i) 1
        have hlen1 : (encNat (Nat.log2 n + 1)).length ≤ (encNat n).length + 1 := by
          rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
          exact (natSize_le_self_hc _).trans (by rw [log2_succ_eq_max_size]; omega)
        have hlen2 : (encNat ((n.bits.take i).foldl (ratLogAlphaStep p q)
            (Nat.log2 n + 1, 1)).2).length ≤ (encNat n).length + 1 := by
          have hle : ((n.bits.take i).foldl (ratLogAlphaStep p q) (Nat.log2 n + 1, 1)).2 ≤
              (encNat n).length + 1 := by
            have := hv.2; rw [List.length_take_of_le hi] at this
            have hbn : n.bits.length = (encNat n).length := rfl
            omega
          exact (encNat_len_le_of_le_hc hle).trans (by
            rw [encNat_apply, Nat.size_eq_bits_len]; exact natSize_le_self_hc _)
        dsimp only [encS]
        rw [length_encPair, hv.1]; omega)
    have hproj := (ComputableInO.snd encNat encNat).comp_linear hfold
    refine hproj.mono 16384 (fun n => ?_) (fun n => ?_)
    · have hbn : n.bits.length = (encNat n).length := rfl
      set L := (encNat n).length + 1
      have hL1 : 1 ≤ L := Nat.succ_pos _
      have hL_le4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
      have hL3_le4 : L ^ 3 ≤ L ^ 4 := Nat.pow_le_pow_right hL1 (by omega)
      simp only [encBits_apply, hbn]
      have hmul : L * (4096 * L ^ 3 + 16 * L + (encNat n).length) ≤ 4113 * L ^ 4 := by
        have hL_le3 : L ≤ L ^ 3 := Nat.le_self_pow (by decide) L
        calc L * (4096 * L ^ 3 + 16 * L + (encNat n).length)
            ≤ L * (4096 * L ^ 3 + 16 * L ^ 3 + L ^ 3) := Nat.mul_le_mul_left L (by omega)
          _ = 4113 * L ^ 4 := by ring
      change L + L ^ 3 + L * (4096 * L ^ 3 + 16 * L + (encNat n).length) ≤ 16384 * (L ^ 4 + 1)
      omega
    · have hbn : n.bits.length = (encNat n).length := rfl
      simp only [encBits_apply, hbn]; omega

/-- **Uniform scaling bounds under any constructible shift-scale schedule `ΔFn`**:
setting `L = log₂ n + 1`, `b = c * L`, `s = L`, `Δ = min ℓ (ΔFn n)`, `q = (ℓ + Δ - 1) / Δ`,
`t = (c + 1) * q` yields exact free-space capacity `q * b = (t - q) * s`, `t = O(log n)`,
`t * b ≤ (c + 1) * c * (dL + 1) * log2MinusAlpha α n`, and
`Δ * L ≤ 2 * c_f * log1PlusAlpha α n`. -/
theorem hashComp_constructible_scaling {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2)
    {ΔFn : ℕ → ℕ} {c_f c dL n ℓ : ℕ}
    (hΔ_ge : ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊ ≤ ΔFn n)
    (hΔ_le : ΔFn n ≤ c_f * ⌈((Nat.log2 n + 1 : ℕ) : ℝ) ^ α⌉₊)
    (hc : 2 ≤ c) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ dL * (Nat.log2 n + 1)) :
    let L := Nat.log2 n + 1
    let b := c * L
    let s := L
    let Δ := min ℓ (ΔFn n)
    let q := (ℓ + Δ - 1) / Δ
    let t := (c + 1) * q
    0 < s ∧ s < b ∧ 1 ≤ Δ ∧ Δ ≤ ℓ ∧ 1 ≤ q ∧ q ≤ ℓ ∧ ℓ ≤ q * Δ ∧
    q * b ≤ (t - q) * s ∧
    t ≤ (c + 1) * dL * L ∧
    t * b ≤ (c + 1) * c * (dL + 1) * log2MinusAlpha α n ∧
    Δ * L ≤ 2 * c_f * log1PlusAlpha α n := by
  intro L b s Δ q t
  have hL1 : 1 ≤ L := Nat.succ_pos _
  have hLr : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hLposR : (0 : ℝ) < (L : ℝ) := by positivity
  have hceil_pos : 1 ≤ ⌈(L : ℝ) ^ α⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have hΔ1 : 1 ≤ Δ := le_min hℓ1 (hceil_pos.trans hΔ_ge)
  have hΔℓ : Δ ≤ ℓ := min_le_left _ _
  have hq1 : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hqℓ : q ≤ ℓ := by
    have hmul : ℓ ≤ Δ * ℓ := Nat.le_mul_of_pos_left ℓ hΔ1
    exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)
  have hℓqΔ : ℓ ≤ q * Δ := by
    have h1 : ℓ + Δ - 1 < Δ * (q + 1) := Nat.lt_mul_div_succ (ℓ + Δ - 1) (by omega)
    rw [mul_add, mul_one, Nat.mul_comm Δ q] at h1; omega
  have hfree : q * b ≤ (t - q) * s := by
    have hsub : t - q = c * q := by
      dsimp only [t]; rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    rw [hsub]; dsimp only [b, s]; rw [Nat.mul_comm c q, Nat.mul_assoc]
  have ht_le : t ≤ (c + 1) * dL * L := by
    calc (c + 1) * q ≤ (c + 1) * ℓ := Nat.mul_le_mul_left _ hqℓ
      _ ≤ (c + 1) * (dL * L) := Nat.mul_le_mul_left _ hℓ
      _ = (c + 1) * dL * L := (Nat.mul_assoc ..).symm
  have hqL : q * L ≤ (dL + 1) * log2MinusAlpha α n := by
    by_cases hcase : ℓ ≤ ΔFn n
    · have hΔeq : Δ = ℓ := min_eq_left hcase
      have hqeq : q = 1 := by
        dsimp only [q]; rw [hΔeq]
        have : ℓ + ℓ - 1 = ℓ * 1 + (ℓ - 1) := by omega
        rw [this, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hqeq, one_mul]
      calc L ≤ log2MinusAlpha α n := le_log2MinusAlpha (by linarith) n
        _ ≤ (dL + 1) * log2MinusAlpha α n := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · have hΔeq : Δ = ΔFn n := min_eq_right (by omega)
      have hΔR : (L : ℝ) ^ α ≤ (Δ : ℝ) := by
        rw [hΔeq]
        exact (Nat.le_ceil _).trans (by exact_mod_cast hΔ_ge)
      have hq_le : q ≤ ℓ / Δ + 1 := by
        dsimp only [q]
        calc (ℓ + Δ - 1) / Δ ≤ (ℓ + Δ) / Δ := Nat.div_le_div_right (by omega)
          _ = ℓ / Δ + 1 := Nat.add_div_right ℓ (by omega)
      have hΔposR : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast hΔ1
      have hdivR : ((ℓ / Δ : ℕ) : ℝ) ≤ (ℓ : ℝ) / (Δ : ℝ) := by
        rw [le_div_iff₀ hΔposR]; exact_mod_cast Nat.div_mul_le_self ℓ Δ
      have hL2 : (L : ℝ) ^ α * (L : ℝ) ^ (2 - α) = (L : ℝ) * (L : ℝ) := by
        rw [← Real.rpow_add hLposR, show α + (2 - α) = (2 : ℝ) by ring,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
      have hdivL : (ℓ : ℝ) / (Δ : ℝ) * (L : ℝ) ≤ (dL : ℝ) * (L : ℝ) ^ (2 - α) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hΔposR]
        have hℓR : (ℓ : ℝ) ≤ (dL : ℝ) * (L : ℝ) := by exact_mod_cast hℓ
        calc (ℓ : ℝ) * (L : ℝ) ≤ (dL : ℝ) * ((L : ℝ) * (L : ℝ)) := by nlinarith
          _ = (dL : ℝ) * ((L : ℝ) ^ α * (L : ℝ) ^ (2 - α)) := by rw [hL2]
          _ ≤ (dL : ℝ) * ((Δ : ℝ) * (L : ℝ) ^ (2 - α)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right hΔR (by positivity)
          _ = (dL : ℝ) * (L : ℝ) ^ (2 - α) * (Δ : ℝ) := by ring
      have hL_le_2a : (L : ℝ) ≤ (L : ℝ) ^ (2 - α) := by
        calc (L : ℝ) = (L : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (L : ℝ) ^ (2 - α) := Real.rpow_le_rpow_of_exponent_le hLr (by linarith)
      have hceil2 : (L : ℝ) ^ (2 - α) ≤ (log2MinusAlpha α n : ℝ) := Nat.le_ceil _
      have hR : ((q * L : ℕ) : ℝ) ≤ (((dL + 1) * log2MinusAlpha α n : ℕ) : ℝ) := by
        have h1 : ((q * L : ℕ) : ℝ) ≤ (((ℓ / Δ + 1 : ℕ) : ℝ) * (L : ℝ)) := by
          exact_mod_cast Nat.mul_le_mul_right L hq_le
        push_cast at h1 ⊢
        nlinarith
      exact_mod_cast hR
  have htb : t * b ≤ (c + 1) * c * (dL + 1) * log2MinusAlpha α n := by
    have : t * b = (c + 1) * c * (q * L) := by dsimp only [t, b]; ring
    rw [this, Nat.mul_assoc ((c + 1) * c)]
    exact Nat.mul_le_mul_left _ hqL
  have hΔL : Δ * L ≤ 2 * c_f * log1PlusAlpha α n := by
    have hΔ1' : Δ ≤ c_f * ⌈(L : ℝ) ^ α⌉₊ := (min_le_right _ _).trans hΔ_le
    have h1a : (1 : ℝ) ≤ (L : ℝ) ^ α := by
      calc (1 : ℝ) = (L : ℝ) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ ≤ (L : ℝ) ^ α := Real.rpow_le_rpow_of_exponent_le hLr hα0
    have hceil_lt : (⌈(L : ℝ) ^ α⌉₊ : ℝ) ≤ 2 * (L : ℝ) ^ α := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (L : ℝ) ^ α by positivity)
      linarith
    have hmulR : (L : ℝ) ^ α * (L : ℝ) = (L : ℝ) ^ (1 + α) := by
      rw [show (1 + α : ℝ) = α + 1 by ring, Real.rpow_add hLposR, Real.rpow_one]
    have hceil1a : (L : ℝ) ^ (1 + α) ≤ (log1PlusAlpha α n : ℝ) := Nat.le_ceil _
    have hR : ((Δ * L : ℕ) : ℝ) ≤ ((2 * c_f * log1PlusAlpha α n : ℕ) : ℝ) := by
      have h1 : ((Δ * L : ℕ) : ℝ) ≤ ((c_f * ⌈(L : ℝ) ^ α⌉₊ : ℕ) : ℝ) * (L : ℝ) := by
        exact_mod_cast Nat.mul_le_mul_right L hΔ1'
      push_cast at h1 ⊢
      have h2 : (c_f : ℝ) * (⌈(L : ℝ) ^ α⌉₊ : ℝ) * (L : ℝ) ≤
          (c_f : ℝ) * (2 * (L : ℝ) ^ α) * (L : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hceil_lt (by positivity))
          (by positivity)
      have h3 : (c_f : ℝ) * (2 * (L : ℝ) ^ α) * (L : ℝ) = 2 * (c_f : ℝ) * (L : ℝ) ^ (1 + α) := by
        rw [← hmulR]; ring
      have h4 : 2 * (c_f : ℝ) * (L : ℝ) ^ (1 + α) ≤ 2 * (c_f : ℝ) * (log1PlusAlpha α n : ℝ) :=
        mul_le_mul_of_nonneg_left hceil1a (by positivity)
      linarith
    exact_mod_cast hR
  exact ⟨hL1, by dsimp only [s, b]; nlinarith, hΔ1, hΔℓ, hq1, hqℓ, hℓqΔ, hfree, ht_le, htb, hΔL⟩

end ConstructibleAlpha

/-! ### 3. Fixed-Width Virtual Query Encoding (`hashCompQuery`) -/

section QueryCodec

/-- Header tuple `(isEval, n, Δ, b, m, cand)` for a `hashCompQuery`. -/
abbrev HCHdr := Bool × ℕ × ℕ × ℕ × ℕ × ℕ

/-- Canonical framed encoding of `HCHdr`. -/
@[expose] def encHCHdr : HCHdr ↪ List Bool :=
  encPair encBool (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat))))

/-- Fixed-width `b`-bit LSB-first encoding of a hash seed `h : ℕ`. -/
@[expose] def encodeHashWord (b h : ℕ) : List Bool :=
  (List.range b).map h.testBit

/-- Fixed-width concatenation of a list of `b`-bit hash seeds. -/
@[expose] def encodeHashList (b : ℕ) (hs : List ℕ) : List Bool :=
  hs.flatMap (encodeHashWord b)

/-- Unified virtual query word passed from `hashCompMachine` to the `WeightCheck`/`WeightEval`
oracle (`isEval = false` for `WeightCheck`, `isEval = true` for `WeightEval`). -/
@[expose] def hashCompQuery (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ)
    (cand : ℕ) : List Bool :=
  encPair encHCHdr encBits ((isEval, x.length, Δ, b, hs.length, cand), x ++ encodeHashList b hs)

/-- LSB-first decoder of a `b`-bit word. -/
@[expose] def decodeHashWord (w : List Bool) : ℕ :=
  (w.zipIdx).foldl (fun acc p => if p.1 then acc + 2 ^ p.2 else acc) 0

/-- Chunked decoder of `m` fixed-width `b`-bit hash words from a flat bitstring. -/
@[expose] def decodeHashList : ℕ → ℕ → List Bool → List ℕ
  | 0, _, _ => []
  | m + 1, b, w => decodeHashWord (w.take b) :: decodeHashList m b (w.drop b)

@[simp]
theorem length_encodeHashWord (b h : ℕ) : (encodeHashWord b h).length = b := by
  simp [encodeHashWord]

theorem length_encodeHashList (b : ℕ) (hs : List ℕ) :
    (encodeHashList b hs).length = hs.length * b := by
  induction hs with
  | nil => simp [encodeHashList]
  | cons h rest ih =>
    simp only [encodeHashList, List.flatMap_cons, List.length_append, length_encodeHashWord,
      List.length_cons, Nat.add_mul, one_mul]
    unfold encodeHashList at ih; omega

theorem getElem?_encodeHashWord {b h j : ℕ} (hj : j < b) :
    (encodeHashWord b h)[j]? = some (h.testBit j) := by
  simp [encodeHashWord, hj]

theorem getElem?_encodeHashList {b : ℕ} {hs : List ℕ} {j : ℕ}
    (hb : 0 < b) (hj : j < hs.length * b) :
    (encodeHashList b hs)[j]? = some ((hs.getD (j / b) 0).testBit (j % b)) := by
  induction hs generalizing j with
  | nil => simp at hj
  | cons h rest ih =>
    simp only [encodeHashList, List.flatMap_cons]
    by_cases hjb : j < b
    · rw [List.getElem?_append_left (by simpa using hjb), getElem?_encodeHashWord hjb]
      simp [Nat.div_eq_of_lt hjb, Nat.mod_eq_of_lt hjb]
    · have hge : b ≤ j := Nat.le_of_not_lt hjb
      rw [List.getElem?_append_right (by simpa using hge), length_encodeHashWord]
      have hlt : j - b < rest.length * b := by
        simp only [List.length_cons, Nat.add_mul, one_mul] at hj; omega
      have hrec := ih hlt
      unfold encodeHashList at hrec
      have hdiv : j / b = (j - b) / b + 1 := by
        conv_lhs => rw [show j = (j - b) + b by omega]
        exact Nat.add_div_right (j - b) hb
      have hmod : j % b = (j - b) % b := by
        conv_lhs => rw [show j = (j - b) + b by omega]
        exact Nat.add_mod_right (j - b) b
      rw [hrec, hdiv, hmod]; rfl

theorem decodeHashWord_eq_sum (w : List Bool) :
    decodeHashWord w =
      ∑ j ∈ (Finset.range w.length).filter (fun j => w.getD j false), 2 ^ j := by
  unfold decodeHashWord
  have hgen : ∀ (l : List Bool) (k acc : ℕ),
      (l.zipIdx k).foldl (fun a p => if p.1 then a + 2 ^ p.2 else a) acc =
        acc + ∑ j ∈ (Finset.range l.length).filter (fun j => l.getD j false), 2 ^ (k + j) := by
    intro l
    induction l with
    | nil => intro k acc; simp
    | cons x xs ih =>
      intro k acc
      rw [List.zipIdx_cons, List.foldl_cons, ih (k + 1)]
      have hrange : (Finset.range (xs.length + 1)).filter (fun j => (x :: xs).getD j false) =
          (if x then {0} else ∅) ∪
            ((Finset.range xs.length).filter (fun j => xs.getD j false)).image (· + 1) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
        cases j with
        | zero => cases x <;> simp
        | succ j =>
          simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, Nat.add_lt_add_iff_right]
          cases x <;> simp
      rw [List.length_cons, hrange, Finset.sum_union (by
        cases x <;> simp [Finset.disjoint_left])]
      rw [Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
      have hshift : ∑ j ∈ (Finset.range xs.length).filter (fun j => xs.getD j false),
          2 ^ (k + 1 + j) =
          ∑ j ∈ (Finset.range xs.length).filter (fun j => xs.getD j false),
          2 ^ (k + (j + 1)) :=
        Finset.sum_congr rfl fun j _ => by ring_nf
      rw [hshift]
      cases x <;> simp; omega
  simpa using hgen w 0 0

private theorem sum_pow_two_testBit_eq {b h : ℕ} (hh : h < 2 ^ b) :
    ∑ j ∈ (Finset.range b).filter (fun j => h.testBit j), 2 ^ j = h := by
  induction b generalizing h with
  | zero => simp at hh; simp [hh]
  | succ b ih =>
    have hdiv : h / 2 < 2 ^ b := by rw [pow_succ'] at hh; omega
    have hrec := ih hdiv
    have hsplit : (Finset.range (b + 1)).filter (fun j => h.testBit j) =
        (if h.testBit 0 then {0} else ∅) ∪
          ((Finset.range b).filter (fun j => (h / 2).testBit j)).image (· + 1) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
      cases j with
      | zero => cases h.testBit 0 <;> simp
      | succ j =>
        rw [Nat.testBit_succ]
        cases h.testBit 0 <;> simp
    rw [hsplit, Finset.sum_union (by cases h.testBit 0 <;> simp [Finset.disjoint_left]),
      Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
    have hsum2 : ∑ x ∈ (Finset.range b).filter (fun j => (h / 2).testBit j), 2 ^ (x + 1) =
        2 * ∑ x ∈ (Finset.range b).filter (fun j => (h / 2).testBit j), 2 ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
    rw [hsum2, hrec]
    have hbit0 : h.testBit 0 = decide (h % 2 = 1) := by simp [Nat.testBit_zero]
    rw [hbit0]
    by_cases hm : h % 2 = 1 <;> simp [hm] <;> omega

theorem decodeHashWord_encodeHashWord {b h : ℕ} (hh : h < 2 ^ b) :
    decodeHashWord (encodeHashWord b h) = h := by
  rw [decodeHashWord_eq_sum, length_encodeHashWord]
  have hfilt : (Finset.range b).filter (fun j => (encodeHashWord b h).getD j false) =
      (Finset.range b).filter (fun j => h.testBit j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
    intro hj
    rw [List.getD_eq_getElem?_getD, getElem?_encodeHashWord hj]
    rfl
  rw [hfilt]
  exact sum_pow_two_testBit_eq hh

theorem decodeHashList_encodeHashList {b : ℕ} {hs : List ℕ} (hbound : ∀ h ∈ hs, h < 2 ^ b) :
    decodeHashList hs.length b (encodeHashList b hs) = hs := by
  induction hs with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.length_cons, decodeHashList, encodeHashList, List.flatMap_cons]
    have htake : (encodeHashWord b h ++ rest.flatMap (encodeHashWord b)).take b =
        encodeHashWord b h := by
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have hdrop : (encodeHashWord b h ++ rest.flatMap (encodeHashWord b)).drop b =
        rest.flatMap (encodeHashWord b) := by
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.nil_append]
    rw [htake, hdrop, decodeHashWord_encodeHashWord (hbound h (List.mem_cons_self ..))]
    exact congrArg (h :: ·) (ih fun x hx => hbound x (List.mem_cons_of_mem h hx))

theorem hashCompQuery_injective {isEval₁ isEval₂ : Bool} {x₁ x₂ : List Bool}
    {Δ₁ Δ₂ b₁ b₂ cand₁ cand₂ : ℕ} {hs₁ hs₂ : List ℕ}
    (hb₁ : ∀ h ∈ hs₁, h < 2 ^ b₁) (hb₂ : ∀ h ∈ hs₂, h < 2 ^ b₂)
    (heq : hashCompQuery isEval₁ x₁ Δ₁ b₁ hs₁ cand₁ =
      hashCompQuery isEval₂ x₂ Δ₂ b₂ hs₂ cand₂) :
    isEval₁ = isEval₂ ∧ x₁ = x₂ ∧ Δ₁ = Δ₂ ∧ b₁ = b₂ ∧ hs₁ = hs₂ ∧ cand₁ = cand₂ := by
  unfold hashCompQuery at heq
  have hp := (encPair encHCHdr encBits).injective heq
  have h1 : (isEval₁, x₁.length, Δ₁, b₁, hs₁.length, cand₁) =
      (isEval₂, x₂.length, Δ₂, b₂, hs₂.length, cand₂) := congrArg Prod.fst hp
  have h2 : x₁ ++ encodeHashList b₁ hs₁ = x₂ ++ encodeHashList b₂ hs₂ := congrArg Prod.snd hp
  simp only [Prod.mk.injEq] at h1
  obtain ⟨rfl, hxlen, rfl, rfl, hslen, rfl⟩ := h1
  have hx : x₁ = x₂ := by
    have := congrArg (List.take x₁.length) h2
    rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl, hxlen,
      List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl] at this
    exact this
  subst hx
  have hrest : encodeHashList b₁ hs₁ = encodeHashList b₁ hs₂ := List.append_cancel_left h2
  have hhs : hs₁ = hs₂ := by
    calc hs₁ = decodeHashList hs₁.length b₁ (encodeHashList b₁ hs₁) :=
          (decodeHashList_encodeHashList hb₁).symm
      _ = decodeHashList hs₂.length b₁ (encodeHashList b₁ hs₂) := by rw [hslen, hrest]
      _ = hs₂ := decodeHashList_encodeHashList hb₂
  exact ⟨rfl, rfl, rfl, rfl, hhs, rfl⟩

end QueryCodec

/-! ### Semantic API Lemmas -/

theorem encHCHdr_eq :
    encHCHdr =
      encPair encBool (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) :=
  rfl

theorem encodeHashWord_eq (b h : ℕ) : encodeHashWord b h = (List.range b).map h.testBit := rfl

theorem encodeHashList_eq (b : ℕ) (hs : List ℕ) :
    encodeHashList b hs = hs.flatMap (encodeHashWord b) := rfl

theorem hashCompQuery_eq (isEval : Bool) (x : List Bool) (Δ b : ℕ) (hs : List ℕ) (cand : ℕ) :
    hashCompQuery isEval x Δ b hs cand =
      encPair encHCHdr encBits
        ((isEval, x.length, Δ, b, hs.length, cand), x ++ encodeHashList b hs) := rfl

theorem decodeHashWord_eq (w : List Bool) :
    decodeHashWord w =
      (w.zipIdx).foldl (fun acc p => if p.1 then acc + 2 ^ p.2 else acc) 0 := rfl

end Papers.arxiv_2512_09374
