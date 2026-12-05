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

public import Papers.arxiv_2512_09374.CatalyticCompositionElim
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Black-Box Catalytic Composition Theorems (`CLP`, `CL`, `CTISP`, `CSPACE`)

High-level oracle compilation and black-box oracle-elimination theorems for read-only
implicit-query catalytic machines (`search.tex:252-297`, `log2.tex:163-182`, `circuit.tex:184-191`).
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib.Complexity

namespace CatalyticImplicitOracleMachine

/-! ### High-Level Composition Theorems (`CL`/`CLP`/`CTISP`/`CSPACE`) -/

private theorem log2_evalPoly_le (p : Polynomial ℕ) :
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
      _ ≤ (p.sum (fun _ c => c) + 1) * (n + 1) ^ p.natDegree := by
          exact Nat.mul_le_mul_right _ (by simp [Polynomial.sum])
  obtain ⟨A, D, hAD⟩ := hbound
  refine ⟨Nat.size A + 2 * D + 2, fun n => ?_⟩
  have h1 := length_encNat_le_of_le_mul_pow (hAD n)
  have h2 := log2_succ_le_length_encNat (p.eval n)
  have h3 : (encNat (p.eval n + 1)).length ≤ (encNat (p.eval n)).length + 1 := by
    rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len]
    by_cases h0 : p.eval n = 0
    · simp [h0]
    · have hlt : p.eval n + 1 < 2 ^ ((p.eval n).size + 1) := by
        have := Nat.lt_size_self (p.eval n)
        rw [pow_succ]; omega
      exact (Nat.size_le.mpr hlt)
  nlinarith

/-- Compile an implicit-query machine into `CLPFunWithOracle` (`CLP^A`). -/
theorem compile_CLPFunWithOracle {α β σ ρ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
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
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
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
    CLPFunWithOracle A f enc encOut := by
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  let pTimeSim := pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) + Polynomial.C 1)
  refine M.toOracleQM.compile_CLPFunWithOracle hact hnxt hht pCat pTimeSim pPos
    (8 * (cS + cQ) + 16) fun a τ => ?_
  obtain ⟨T, hT, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a τ
  obtain ⟨Tsim, hTsim, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toOracleQM_simulates A (qWord a) (enc a) τ (fun j hj h => (hQl j hj h).2)
      hh hpre hS hOp (fun j hj h => (hQl j hj h).1)
  have hTm : Tsim ≤ pTimeSim.eval (enc a).length := by
    have hev : pTimeSim.eval (enc a).length =
        pTime.eval (enc a).length *
          ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) + 1) := by
      simp [pTimeSim]
    rw [hev]; exact hTsim.trans (Nat.mul_le_mul_right _ hT)
  refine ⟨Tsim, hTm, hsH, hsPre, hsO.trans hout, hsC.trans hcat, fun j hj => ?_, hsPos⟩
  have h1 := hsLen j hj
  have h2 := hcQ (enc a).length
  rw [max_self] at h1
  nlinarith

/-- Compile an implicit-query machine into `CLFunWithOracle` (`CL^A`). -/
theorem compile_CLFunWithOracle {α β σ ρ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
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
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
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
    CLFunWithOracle A f enc encOut := by
  obtain ⟨hact, hnxt, hht⟩ := M.toOracleQM_parts_inSpace hstepOp hnext hhalted hqInit hqAct hqNext
    hqHalt hqOut
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  refine M.toOracleQM.compile_CLFunWithOracle hact hnxt hht pCat (8 * (cS + cQ) + 16) fun a τ => ?_
  obtain ⟨T, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a τ
  obtain ⟨Tsim, _, hsH, hsPre, hsO, hsC, hsLen, _⟩ :=
    M.toOracleQM_simulates A (qWord a) (enc a) τ (fun j hj h => (hQl j hj h).2)
      hh hpre hS hOp (fun j hj h => (hQl j hj h).1)
  refine ⟨Tsim, hsH, hsPre, hsO.trans hout, hsC.trans hcat, fun j hj => ?_⟩
  have h1 := hsLen j hj
  have h2 := hcQ (enc a).length
  rw [max_self] at h1
  nlinarith

private theorem idNat_inSpace :
    ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
  ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)

private theorem poly_eval_mono (p : Polynomial ℕ) {x y : ℕ} (hxy : x ≤ y) :
    p.eval x ≤ p.eval y := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxy i)

/-- **Black-box `CLP` oracle elimination**: if `M` solves `f` with read-only implicit queries to
`A ∈ CLP encBits` in polynomial outer time, logspace, and polynomial catalytic space, then
`f ∈ CLPFun` (no oracle!). -/
theorem compile_elim_CLPFun {α β σ ρ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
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
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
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
    CLPFun f enc encOut := by
  classical
  obtain ⟨decA, ⟨ptIn, pcIn, kIn, StateIn, hFinIn, M_in, ct1, ct2, cs1, cs2, cc1, cc2, hMin⟩,
    hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => pCat.eval n
  let cIn : ℕ → ℕ := fun m => cc1 * pcIn.eval m + cc2
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_evalPoly pCat idNat_inSpace
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1)
        (ComputableInSpace.budget_evalPoly pcIn idNat_inSpace))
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
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  obtain ⟨cSum, hcSum⟩ := log2_evalPoly_le (Polynomial.X + pCat + pQlen + pC2)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  refine (M.toElimQM M_in eIn c1Fn cIn).compile_CLPFun hact hnxt hht pCatTot pTimeTot pPosTot
    cStot fun a τ => ?_
  have hcatEq : pCatTot.eval (enc a).length =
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
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_eval_mono pcIn hql)) _
    have htl : ct1 * ptIn.eval qj.length + ct2 ≤ pTIn.eval (enc a).length := by
      simp only [pTIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_eval_mono ptIn hql)) _
    have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
        cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 := by
      have h1 := ComputableInSpace.nat_log2_mono hql
      have h2 := hcQ (enc a).length
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hdec : decA qj = decide (qj ∈ A) := by
      cases h : decA qj <;> simp [hdecA, h]
    refine ⟨hql, hc2l, ?_⟩
    have hm := hMin qj
    simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
    exact hm.mono htl hsl
  obtain ⟨Tsim, hTsim, hsOf, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
      (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
  have hcast : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + pC2.eval (enc a).length)
      (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      ∃ T' ≤ pTimeTot.eval (enc a).length,
        (∀ j < T', ((M.toElimQM M_in eIn c1Fn cIn).action
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state).IsOracleFree) ∧
        (M.toElimQM M_in eIn c1Fn cIn).halted
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').state = true ∧
        (∀ j < T', (M.toElimQM M_in eIn c1Fn cIn).halted
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state = false) ∧
        ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').output = encOut (f a) ∧
        ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').catTape = τ0 ∧
        (∀ j ≤ T', (encSimElimSt encS encR nSt
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state).length ≤
            cStot * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T', ((M.toElimQM M_in eIn c1Fn cIn).action
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state).scanPos ≤
            pPosTot.eval (enc a).length) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have hTle : Tsim ≤ pTimeTot.eval (enc a).length := by
      have hev : pTimeTot.eval (enc a).length = ((enc a).length + 1) +
          pTime.eval (enc a).length *
            ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) +
              (pTIn.eval (enc a).length + 1) * (pTq.eval (enc a).length + 5) + 2) := by
        simp [pTimeTot]
      rw [hev]; exact hTsim.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) _)
    refine ⟨Tsim, hTle, hsOf, hsH, hsPre, hsO.trans hout, ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [hsC, hcat]; exact catSplice_prefix_slice τ'
    · have h1 := hsLen j hj
      have h2 := hcSum (enc a).length
      have hev : (Polynomial.X + pCat + pQlen + pC2).eval (enc a).length =
          (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length +
            pC2.eval (enc a).length := by simp [c1Fn]
      rw [hev] at h2
      dsimp only [cStot]
      nlinarith
    · have h1 := hsPos j hj
      have hev : pPosTot.eval (enc a).length =
          pPos.eval (enc a).length + (enc a).length +
            (c1Fn (enc a).length + pC2.eval (enc a).length) := by
        simp [pPosTot, pCatTot, c1Fn]
      rw [hev]
      exact h1.trans (max_le (max_le (by omega) (by omega)) (by omega))
  exact hcast hcatEq τ fun _ => rfl

/-- **Black-box `CL` oracle elimination**: if `M` solves `f` with read-only implicit queries to
`A ∈ CL encBits` in logspace and polynomial catalytic space, then `f ∈ CLFun` (no oracle!). -/
theorem compile_elim_CLFun {α β σ ρ : Type} {enc : α ↪ List Bool} {encOut : β ↪ List Bool}
    {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool} {A : Set (List Bool)} {f : α → β}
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
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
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
    CLFun f enc encOut := by
  classical
  obtain ⟨decA, ⟨pcIn, kIn, StateIn, hFinIn, M_in, cs1, cs2, cc1, cc2, tInFn, hMin⟩, hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => pCat.eval n
  let cIn : ℕ → ℕ := fun m => cc1 * pcIn.eval m + cc2
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_evalPoly pCat idNat_inSpace
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1)
        (ComputableInSpace.budget_evalPoly pcIn idNat_inSpace))
      (ComputableInSpace.budget_const cc2)
  obtain ⟨hact, hnxt, hht⟩ := M.toElimQM_parts_inSpace M_in eIn c1Fn cIn hstepOp hnext hhalted
    hqInit hqAct hqNext hqHalt hqOut hc1S hcInS
  let pC2 : Polynomial ℕ := Polynomial.C cc1 * pcIn.comp pQlen + Polynomial.C cc2
  let pCatTot : Polynomial ℕ := pCat + pC2
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  obtain ⟨cSum, hcSum⟩ := log2_evalPoly_le (Polynomial.X + pCat + pQlen + pC2)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  refine (M.toElimQM M_in eIn c1Fn cIn).compile_CLFun hact hnxt hht pCatTot cStot fun a τ => ?_
  have hcatEq : pCatTot.eval (enc a).length =
      c1Fn (enc a).length + pC2.eval (enc a).length := by simp [pCatTot, c1Fn]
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
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_eval_mono pcIn hql)) _
    have htl : tInFn qj ≤ tInMax :=
      Finset.le_sup (f := fun j => tInFn (qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
        (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape)) (Finset.mem_range.mpr hj)
    have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
        cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 := by
      have h1 := ComputableInSpace.nat_log2_mono hql
      have h2 := hcQ (enc a).length
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hdec : decA qj = decide (qj ∈ A) := by
      cases h : decA qj <;> simp [hdecA, h]
    refine ⟨hql, hc2l, ?_⟩
    have hm := hMin qj
    simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
    exact hm.mono htl hsl
  obtain ⟨Tsim, _, hsOf, hsH, hsPre, hsO, hsC, hsLen, _⟩ :=
    M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
      (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
  have hcast : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + pC2.eval (enc a).length)
      (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      ∃ T' : ℕ,
        (∀ j < T', ((M.toElimQM M_in eIn c1Fn cIn).action
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state).IsOracleFree) ∧
        (M.toElimQM M_in eIn c1Fn cIn).halted
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').state = true ∧
        (∀ j < T', (M.toElimQM M_in eIn c1Fn cIn).halted
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state = false) ∧
        ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').output = encOut (f a) ∧
        ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 T').catTape = τ0 ∧
        (∀ j ≤ T', (encSimElimSt encS encR nSt
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ0 j).state).length ≤
            cStot * (Nat.log2 (enc a).length + 1)) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    refine ⟨Tsim, hsOf, hsH, hsPre, hsO.trans hout, ?_, fun j hj => ?_⟩
    · rw [hsC, hcat]; exact catSplice_prefix_slice τ'
    · have h1 := hsLen j hj
      have h2 := hcSum (enc a).length
      have hev : (Polynomial.X + pCat + pQlen + pC2).eval (enc a).length =
          (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length +
            pC2.eval (enc a).length := by simp [c1Fn]
      rw [hev] at h2
      dsimp only [cStot]
      nlinarith
  exact hcast hcatEq τ fun _ => rfl

/-- **Black-box `CTISP[poly, log, log²]` oracle elimination** (for `cor:nl` part 1 and
`circuit.tex` Corollary). -/
theorem compile_elim_CTISPFun_log2_sq {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {f : α → β}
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
    (c1A c1B : ℕ) (pTime pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) → Bool),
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
          op.IsOuterAllowed (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) ∧
          op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)))
    (hA : ∃ ptIn : Polynomial ℕ,
      A ∈ CTISP encBits (fun n => ptIn.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) :
    ∃ ptOut : Polynomial ℕ,
      CTISPFun f enc encOut (fun n => ptOut.eval n) Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2) := by
  classical
  obtain ⟨ptIn, decA, ⟨kIn, StateIn, hFinIn, M_in, ct1, ct2, cs1, cs2, cc1, cc2, hMin⟩, hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => c1A * (Nat.log2 n + 1) ^ 2 + c1B
  let cIn : ℕ → ℕ := fun m => cc1 * (Nat.log2 m + 1) ^ 2 + cc2
  have hlog2S := ComputableInSpace.budget_natLog2 idNat_inSpace
  have hlog2Sq := ComputableInSpace.budget_natPow (ComputableInSpace.budget_natSucc hlog2S) 2
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const c1A) hlog2Sq)
      (ComputableInSpace.budget_const c1B)
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1) hlog2Sq)
      (ComputableInSpace.budget_const cc2)
  obtain ⟨hact, hnxt, hht⟩ := M.toElimQM_parts_inSpace M_in eIn c1Fn cIn hstepOp hnext hhalted
    hqInit hqAct hqNext hqHalt hqOut hc1S hcInS
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  let c2Max : ℕ → ℕ := fun n => cc1 * (cQ * (Nat.log2 n + 1)) ^ 2 + cc2
  let cTot : ℕ → ℕ := fun n => c1Fn n + c2Max n
  have hcTot_le : ∀ n, cTot n ≤ (c1A + cc1 * cQ ^ 2 + c1B + cc2) * (Nat.log2 n + 1) ^ 2 := by
    intro n
    have hsq1 : 1 ≤ (Nat.log2 n + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hmul : (cQ * (Nat.log2 n + 1)) ^ 2 = cQ ^ 2 * (Nat.log2 n + 1) ^ 2 := mul_pow ..
    dsimp only [cTot, c1Fn, c2Max]; rw [hmul]; nlinarith
  have hcTot_poly : ∀ n, cTot n ≤ (c1A + cc1 * cQ ^ 2 + c1B + cc2) * (n + 1) ^ 2 := fun n =>
    (hcTot_le n).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (by have := Nat.log2_le_self n; omega) 2))
  let pCtot : Polynomial ℕ := Polynomial.C (c1A + cc1 * cQ ^ 2 + c1B + cc2) *
    (Polynomial.X + Polynomial.C 1) ^ 2
  obtain ⟨cSum, hcSum⟩ := log2_evalPoly_le (Polynomial.X + pCtot + pQlen)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  let pTIn : Polynomial ℕ := Polynomial.C ct1 * ptIn.comp pQlen + Polynomial.C ct2
  let pTimeSim : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) +
    pTime * ((pQlen + Polynomial.C 1) * (pTq + Polynomial.C 1) +
      (pTIn + Polynomial.C 1) * (pTq + Polynomial.C 5) + Polynomial.C 2)
  let pPosTot : Polynomial ℕ := pPos + Polynomial.X + pCtot
  -- Compile with `compile_core false` and bound time polynomially!
  obtain ⟨K, St, hFin, TM, C, D, hfree_fn, hcomp⟩ :=
    (M.toElimQM M_in eIn c1Fn cIn).compile_core false hact hnxt hht
  have hfree : TM.IsOracleFree := hfree_fn rfl
  -- Bound `2 ^ (D * (cStot * (Nat.log2 n + 1) + 1))` by a polynomial `pPow`:
  have hpowPoly : ∃ pPow : Polynomial ℕ, ∀ n,
      2 ^ (D * (cStot * (Nat.log2 n + 1) + 1)) ≤ pPow.eval n := by
    let E := D * (cStot + 1)
    refine ⟨Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E, fun n => ?_⟩
    have hexp : D * (cStot * (Nat.log2 n + 1) + 1) ≤ E * (Nat.log2 n + 1) := by dsimp [E]; nlinarith
    have hp : 2 ^ Nat.log2 n ≤ n + 1 := by
      by_cases h0 : n = 0
      · simp [h0]
      · exact (Nat.log2_self_le h0).trans (Nat.le_succ n)
    have hev : (Polynomial.C (2 ^ E) * (Polynomial.X + Polynomial.C 1) ^ E).eval n =
        2 ^ E * (n + 1) ^ E := by simp
    rw [hev]
    calc 2 ^ (D * (cStot * (Nat.log2 n + 1) + 1))
        ≤ 2 ^ (E * (Nat.log2 n + 1)) := Nat.pow_le_pow_right (by norm_num) hexp
      _ = (2 * 2 ^ Nat.log2 n) ^ E := by rw [Nat.mul_comm, pow_mul, pow_succ', mul_comm]
      _ ≤ (2 * (n + 1)) ^ E := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hp) E
      _ = 2 ^ E * (n + 1) ^ E := mul_pow 2 (n + 1) E
  obtain ⟨pPow, hpPow⟩ := hpowPoly
  let ccTot := c1A + cc1 * cQ ^ 2 + c1B + cc2
  let pOut : Polynomial ℕ := (pTimeSim + Polynomial.C 1) *
    (pPow + (pPosTot + Polynomial.C 1) * Polynomial.C (C * (cStot + 1)) *
      (Polynomial.X + Polynomial.C 1) + Polynomial.C C * Polynomial.X + pCtot + Polynomial.C C)
  refine ⟨pOut, K, St, hFin, TM.toCatalyticTM, 1, 0, C * cStot, C * (cStot + 1), ccTot, 0,
    fun a => TM.toCatalyticTM_computes hfree fun τ => ?_⟩
  -- Use `c2Actual := ccTot * (Nat.log2 n + 1)^2 - c1Fn n ≥ c2Max n`!
  have hc1_le : c1Fn (enc a).length ≤ ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
    have := hcTot_le (enc a).length; dsimp only [cTot, ccTot] at this ⊢; omega
  let c2Act := (ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0) - c1Fn (enc a).length
  have hc2_ge : c2Max (enc a).length ≤ c2Act := by
    have := hcTot_le (enc a).length; dsimp only [cTot, ccTot, c2Act] at this ⊢; omega
  have hcatEq : ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0 = c1Fn (enc a).length + c2Act := by
    omega
  let τ' : Fin (c1Fn (enc a).length + c2Act) → Bool := fun i => τ ⟨i.val, by dsimp only; omega⟩
  obtain ⟨T, hT, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a (catPrefix τ')
  have hQfull : ∀ j < T, M.stepOp (M.run A (qWord a) (enc a) (catPrefix τ') j).state = none →
      let qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
        (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
      qj.length ≤ pQlen.eval (enc a).length ∧ cIn qj.length ≤ c2Act ∧
      M_in.ComputesCatalytically qj (cIn qj.length) (encBool (decide (qj ∈ A)))
        (pTIn.eval (enc a).length) (cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2) := by
    intro j hj hnone
    have hql := (hQl j hj hnone).1
    set qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
      (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
    have hlogq : Nat.log2 qj.length + 1 ≤ cQ * (Nat.log2 (enc a).length + 1) :=
      (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono hql) 1).trans (hcQ (enc a).length)
    have hc2l : cIn qj.length ≤ c2Act :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlogq 2)) _).trans hc2_ge
    have htl : ct1 * ptIn.eval qj.length + ct2 ≤ pTIn.eval (enc a).length := by
      simp only [pTIn, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (poly_eval_mono ptIn hql)) _
    have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
        cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    have hdec : decA qj = decide (qj ∈ A) := by cases h : decA qj <;> simp [hdecA, h]
    refine ⟨hql, hc2l, ?_⟩
    have hm := hMin qj
    simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
    exact hm.mono htl hsl
  obtain ⟨Tsim, hTsim, hsOf, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
    M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
      (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
  have hsum_le : (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length + c2Act ≤
      (Polynomial.X + pCtot + pQlen).eval (enc a).length := by
    have hcp : c1Fn (enc a).length + c2Act ≤ pCtot.eval (enc a).length := by
      have hev : pCtot.eval (enc a).length = ccTot * ((enc a).length + 1) ^ 2 := by
        simp [pCtot, ccTot]
      rw [← hcatEq, add_zero, hev]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.log2_le_self (enc a).length; omega) 2)
    have hev : (Polynomial.X + pCtot + pQlen).eval (enc a).length =
        (enc a).length + pCtot.eval (enc a).length + pQlen.eval (enc a).length := by simp
    omega
  have hsLen' : ∀ j ≤ Tsim, (encSimElimSt encS encR nSt
      ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).length ≤
      cStot * (Nat.log2 (enc a).length + 1) := fun j hj => by
    have h1 := hsLen j hj
    have h2 := (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono hsum_le) 1).trans
      (hcSum (enc a).length)
    dsimp only [cStot]; nlinarith
  have hsPos' : ∀ j < Tsim, ((M.toElimQM M_in eIn c1Fn cIn).action
      ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).scanPos ≤
      pPosTot.eval (enc a).length := fun j hj => by
    have h1 := hsPos j hj
    have hcp : c1Fn (enc a).length + c2Act ≤ pCtot.eval (enc a).length := by
      have hev : pCtot.eval (enc a).length = ccTot * ((enc a).length + 1) ^ 2 := by
        simp [pCtot, ccTot]
      rw [← hcatEq, add_zero, hev]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.log2_le_self (enc a).length; omega) 2)
    have hev : pPosTot.eval (enc a).length =
        pPos.eval (enc a).length + (enc a).length + pCtot.eval (enc a).length := by simp [pPosTot]
    rw [hev]; exact h1.trans (max_le (max_le (by omega) (by omega)) (by omega))
  obtain ⟨steps, hsteps, htmH, htmO, htmC, htmW⟩ := hcomp ∅ (enc a) (c1Fn (enc a).length + c2Act) τ'
    Tsim (cStot * (Nat.log2 (enc a).length + 1)) (pPosTot.eval (enc a).length) (Or.inr hsOf)
    hsH hsPre hsLen' hsPos'
  have hsteps_le : steps ≤ 1 * pOut.eval (enc a).length + 0 := by
    have hTle : Tsim ≤ pTimeSim.eval (enc a).length := by
      have hev : pTimeSim.eval (enc a).length = ((enc a).length + 1) +
          pTime.eval (enc a).length *
            ((pQlen.eval (enc a).length + 1) * (pTq.eval (enc a).length + 1) +
              (pTIn.eval (enc a).length + 1) * (pTq.eval (enc a).length + 5) + 2) := by
        simp [pTimeSim]
      rw [hev]; exact hTsim.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hT) _)
    have hcp : c1Fn (enc a).length + c2Act ≤ pCtot.eval (enc a).length := by
      have hev : pCtot.eval (enc a).length = ccTot * ((enc a).length + 1) ^ 2 := by
        simp [pCtot, ccTot]
      rw [← hcatEq, add_zero, hev]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (by have := Nat.log2_le_self (enc a).length; omega) 2)
    have h1 := hpPow (enc a).length
    have hlog_le : Nat.log2 (enc a).length + 1 ≤ (enc a).length + 1 := by
      have := Nat.log2_le_self (enc a).length; omega
    have h2 : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
        C * (cStot + 1) * ((enc a).length + 1) := by
      have h2a : cStot * (Nat.log2 (enc a).length + 1) + 1 ≤
        (cStot + 1) * ((enc a).length + 1) := by
        nlinarith
      exact (Nat.mul_le_mul_left C h2a).trans (by rw [Nat.mul_assoc])
    have h3 : (pPosTot.eval (enc a).length + 1) *
        (C * (cStot * (Nat.log2 (enc a).length + 1) + 1)) ≤
        (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1)) * ((enc a).length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2
    have hev : pOut.eval (enc a).length = (pTimeSim.eval (enc a).length + 1) *
        (pPow.eval (enc a).length + (pPosTot.eval (enc a).length + 1) * (C * (cStot + 1)) *
          ((enc a).length + 1) + C * (enc a).length + pCtot.eval (enc a).length + C) := by
      simp [pOut]
    rw [one_mul, add_zero, hev]
    exact hsteps.trans (Nat.mul_le_mul (by omega) (by omega))
  have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
      C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
  have hfin_mono : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + c2Act)
      (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
      (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.state = none ∧
      (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.tapes.output = encOut (f a) ∧
      (TM.run ∅ (enc a) τ0 (1 * pOut.eval (enc a).length + 0)).base.catTape = τ0 ∧
      TM.workSpace ∅ (TM.initCfg (enc a) τ0) (1 * pOut.eval (enc a).length + 0) ≤
        C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
    intro cLen hEq τ0 hτ0
    subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
    have heq : TM.run ∅ (enc a) τ' (1 * pOut.eval (enc a).length + 0) =
        TM.run ∅ (enc a) τ' steps :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le htmH
    have hcatRest : (TM.run ∅ (enc a) τ' steps).base.catTape = τ' := by
      rw [htmC, hsC, hcat]; exact catSplice_prefix_slice τ'
    refine ⟨heq.symm ▸ htmH, heq.symm ▸ (htmO.trans (hsO.trans hout)),
      heq.symm ▸ hcatRest, ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ') hsteps_le htmH]
    exact htmW.trans hws_le
  exact hfin_mono hcatEq τ fun _ => rfl

/-- **Black-box `CSPACE[log, log²]` oracle elimination** (for `cor:nl` part 2 and
`circuit.tex` Corollary). -/
theorem compile_elim_CSPACEFun_log2_sq {α β σ ρ : Type} {enc : α ↪ List Bool}
    {encOut : β ↪ List Bool} {encS : σ ↪ List Bool} {encR : ρ ↪ List Bool}
    {A : Set (List Bool)} {f : α → β}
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
    (c1A c1B : ℕ) (pQlen pTq pPos : Polynomial ℕ) (cS : ℕ)
    (qWord : ∀ a : α, σ → (Fin (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) → Bool) → List Bool)
    (hrun : ∀ (a : α) (τ : Fin (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) → Bool),
      ∃ T : ℕ,
        M.halted (M.run A (qWord a) (enc a) τ T).state = true ∧
        (∀ j < T, M.halted (M.run A (qWord a) (enc a) τ j).state = false) ∧
        (M.run A (qWord a) (enc a) τ T).output = encOut (f a) ∧
        (M.run A (qWord a) (enc a) τ T).catTape = τ ∧
        (∀ j ≤ T, (encS (M.run A (qWord a) (enc a) τ j).state).length ≤
            cS * (Nat.log2 (enc a).length + 1) ∧
          (encR (M.qInit ((M.run A (qWord a) (enc a) τ j).state, 0))).length ≤
            cS * (Nat.log2 (enc a).length + 1)) ∧
        (∀ j < T, ∀ op, M.stepOp (M.run A (qWord a) (enc a) τ j).state = some op →
          op.IsOuterAllowed (c1A * (Nat.log2 (enc a).length + 1) ^ 2 + c1B) ∧
          op.scanPos ≤ pPos.eval (enc a).length) ∧
        (∀ j < T, M.stepOp (M.run A (qWord a) (enc a) τ j).state = none →
          (qWord a (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape).length ≤ pQlen.eval (enc a).length ∧
          M.QReaderSpecAt encR (enc a) (qWord a) (M.run A (qWord a) (enc a) τ j).state
            (M.run A (qWord a) (enc a) τ j).catTape (pTq.eval (enc a).length)
            (cS * (Nat.log2 (enc a).length + 1)) (pPos.eval (enc a).length)))
    (hA : A ∈ CSPACE encBits Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2)) :
    CSPACEFun f enc encOut Nat.log2 (fun n => (Nat.log2 n + 1) ^ 2) := by
  classical
  obtain ⟨decA, ⟨kIn, StateIn, hFinIn, M_in, cs1, cs2, cc1, cc2, tInFn, hMin⟩, hdecA⟩ := hA
  have : Finite StateIn := hFinIn
  let nSt := Nat.card StateIn
  let eIn : StateIn ≃ Fin nSt := Finite.equivFin StateIn
  let c1Fn : ℕ → ℕ := fun n => c1A * (Nat.log2 n + 1) ^ 2 + c1B
  let cIn : ℕ → ℕ := fun m => cc1 * (Nat.log2 m + 1) ^ 2 + cc2
  have hidNat : ComputableInSpace (id : ℕ → ℕ) encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.of_inO (ComputableInO.of_eq fun _ => rfl)
  have hlog2S := ComputableInSpace.budget_natLog2 hidNat
  have hlog2Sq := ComputableInSpace.budget_natPow (ComputableInSpace.budget_natSucc hlog2S) 2
  have hc1S : ComputableInSpace c1Fn encNat encNat (fun n => (encNat n).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const c1A) hlog2Sq)
      (ComputableInSpace.budget_const c1B)
  have hcInS : ComputableInSpace cIn encNat encNat (fun m => (encNat m).length) :=
    ComputableInSpace.budget_natAdd
      (ComputableInSpace.budget_natMul (ComputableInSpace.budget_const cc1) hlog2Sq)
      (ComputableInSpace.budget_const cc2)
  obtain ⟨hact, hnxt, hht⟩ := M.toElimQM_parts_inSpace M_in eIn c1Fn cIn hstepOp hnext hhalted
    hqInit hqAct hqNext hqHalt hqOut hc1S hcInS
  obtain ⟨cQ, hcQ⟩ := log2_evalPoly_le pQlen
  let ccTot := c1A + cc1 * cQ ^ 2 + c1B + cc2
  let c2Max : ℕ → ℕ := fun n => cc1 * (cQ * (Nat.log2 n + 1)) ^ 2 + cc2
  have hcTot_le : ∀ n, c1Fn n + c2Max n ≤ ccTot * (Nat.log2 n + 1) ^ 2 := fun n => by
    have hsq1 : 1 ≤ (Nat.log2 n + 1) ^ 2 := by
      rw [sq]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have hmul : (cQ * (Nat.log2 n + 1)) ^ 2 = cQ ^ 2 * (Nat.log2 n + 1) ^ 2 := mul_pow ..
    dsimp only [c1Fn, c2Max, ccTot]; rw [hmul]; nlinarith
  let pCtot : Polynomial ℕ := Polynomial.C ccTot * (Polynomial.X + Polynomial.C 1) ^ 2
  obtain ⟨cSum, hcSum⟩ := log2_evalPoly_le (Polynomial.X + pCtot + pQlen)
  let cStot := 60 * cS + 60 * cSum + 40 * (cs1 * cQ + cs2) + 20 * kIn + 20 * (Nat.log2 nSt + 1) +
    120
  obtain ⟨K, St, hFin, TM, C, _, hfree_fn, hcomp⟩ :=
    (M.toElimQM M_in eIn c1Fn cIn).compile_core false hact hnxt hht
  have hfree : TM.IsOracleFree := hfree_fn rfl
  have hsteps_ex : ∀ a : α, ∃ t_a : ℕ,
      TM.toCatalyticTM.ComputesCatalytically (enc a)
        (ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0) (encOut (f a)) t_a
        (C * cStot * Nat.log2 (enc a).length + C * (cStot + 1)) := by
    intro a
    have hc1_le : c1Fn (enc a).length ≤ ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0 := by
      have := hcTot_le (enc a).length; omega
    let c2Act := (ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0) - c1Fn (enc a).length
    have hc2_ge : c2Max (enc a).length ≤ c2Act := by have := hcTot_le (enc a).length; omega
    have hcatEq : ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0 = c1Fn (enc a).length + c2Act := by
      omega
    have hper : ∀ τ : Fin (ccTot * (Nat.log2 (enc a).length + 1) ^ 2 + 0) → Bool,
        ∃ s_τ : ℕ,
          (TM.run ∅ (enc a) τ s_τ).base.tapes.state = none ∧
          (TM.run ∅ (enc a) τ s_τ).base.tapes.output = encOut (f a) ∧
          (TM.run ∅ (enc a) τ s_τ).base.catTape = τ ∧
          TM.workSpace ∅ (TM.initCfg (enc a) τ) s_τ ≤
            C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
      intro τ
      let τ' : Fin (c1Fn (enc a).length + c2Act) → Bool := fun i => τ ⟨i.val, by omega⟩
      obtain ⟨T, hh, hpre, hout, hcat, hS, hOp, hQl⟩ := hrun a (catPrefix τ')
      let tInMax := (Finset.range T).sup fun j =>
        tInFn (qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
          (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape)
      have hQfull : ∀ j < T, M.stepOp (M.run A (qWord a) (enc a) (catPrefix τ') j).state = none →
          let qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
            (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
          qj.length ≤ pQlen.eval (enc a).length ∧ cIn qj.length ≤ c2Act ∧
          M_in.ComputesCatalytically qj (cIn qj.length) (encBool (decide (qj ∈ A)))
            tInMax (cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2) := by
        intro j hj hnone
        have hql := (hQl j hj hnone).1
        set qj := qWord a (M.run A (qWord a) (enc a) (catPrefix τ') j).state
          (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape
        have hlogq : Nat.log2 qj.length + 1 ≤ cQ * (Nat.log2 (enc a).length + 1) :=
          (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono hql) 1).trans (hcQ (enc a).length)
        have hc2l : cIn qj.length ≤ c2Act :=
          (Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left hlogq 2)) _).trans hc2_ge
        have htl : tInFn qj ≤ tInMax :=
          Finset.le_sup (f := fun j => tInFn (qWord a
            (M.run A (qWord a) (enc a) (catPrefix τ') j).state
            (M.run A (qWord a) (enc a) (catPrefix τ') j).catTape)) (Finset.mem_range.mpr hj)
        have hsl : cs1 * Nat.log2 qj.length + cs2 ≤
            cs1 * (cQ * (Nat.log2 (enc a).length + 1)) + cs2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
        have hdec : decA qj = decide (qj ∈ A) := by cases h : decA qj <;> simp [hdecA, h]
        refine ⟨hql, hc2l, ?_⟩
        have hm := hMin qj
        simp only [encBits, Function.Embedding.refl_apply, hdec] at hm
        exact hm.mono htl hsl
      obtain ⟨Tsim, _, hsOf, hsH, hsPre, hsO, hsC, hsLen, hsPos⟩ :=
        M.toElimQM_simulates M_in eIn c1Fn cIn A (enc a) (qWord a) τ'
          (fun j hj h => (hQl j hj h).2) hh hpre hS hOp hQfull
      have hsum_le : (enc a).length + c1Fn (enc a).length + pQlen.eval (enc a).length + c2Act ≤
          (Polynomial.X + pCtot + pQlen).eval (enc a).length := by
        have hcp : c1Fn (enc a).length + c2Act ≤ pCtot.eval (enc a).length := by
          have hev : pCtot.eval (enc a).length = ccTot * ((enc a).length + 1) ^ 2 := by
            simp [pCtot, ccTot]
          rw [← hcatEq, add_zero, hev]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (by have := Nat.log2_le_self (enc a).length; omega) 2)
        have hev : (Polynomial.X + pCtot + pQlen).eval (enc a).length =
            (enc a).length + pCtot.eval (enc a).length + pQlen.eval (enc a).length := by simp
        omega
      have hsLen' : ∀ j ≤ Tsim, (encSimElimSt encS encR nSt
          ((M.toElimQM M_in eIn c1Fn cIn).run ∅ (enc a) τ' j).state).length ≤
          cStot * (Nat.log2 (enc a).length + 1) := fun j hj => by
        have h1 := hsLen j hj
        have h2 := (Nat.add_le_add_right (ComputableInSpace.nat_log2_mono hsum_le) 1).trans
          (hcSum (enc a).length)
        dsimp only [cStot]; nlinarith
      obtain ⟨steps, _, htmH, htmO, htmC, htmW⟩ := hcomp ∅ (enc a) (c1Fn (enc a).length + c2Act) τ'
        Tsim (cStot * (Nat.log2 (enc a).length + 1))
        (max (max (pPos.eval (enc a).length) (enc a).length) (c1Fn (enc a).length + c2Act))
        (Or.inr hsOf) hsH hsPre hsLen' hsPos
      have hws_le : C * (cStot * (Nat.log2 (enc a).length + 1) + 1) ≤
          C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by ring_nf; omega
      have htrans : ∀ {cLen : ℕ} (hEq : cLen = c1Fn (enc a).length + c2Act)
          (τ0 : Fin cLen → Bool), (∀ i, τ0 i = τ' ⟨i.val, hEq ▸ i.isLt⟩) →
          ∃ s_τ : ℕ,
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.state = none ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.tapes.output = encOut (f a) ∧
            (TM.run ∅ (enc a) τ0 s_τ).base.catTape = τ0 ∧
            TM.workSpace ∅ (TM.initCfg (enc a) τ0) s_τ ≤
              C * cStot * Nat.log2 (enc a).length + C * (cStot + 1) := by
        intro cLen hEq τ0 hτ0
        subst hEq; have hτeq : τ0 = τ' := funext hτ0; subst hτeq
        have hcatRest : (TM.run ∅ (enc a) τ' steps).base.catTape = τ' := by
          rw [htmC, hsC, hcat]; exact catSplice_prefix_slice τ'
        exact ⟨steps, htmH, htmO.trans (hsO.trans hout), hcatRest, htmW.trans hws_le⟩
      exact htrans hcatEq τ fun _ => rfl
    choose s_fn hs_h hs_o hs_c hs_w using hper
    refine ⟨Finset.univ.sup s_fn, TM.toCatalyticTM_computes hfree fun τ => ?_⟩
    have hle : s_fn τ ≤ Finset.univ.sup s_fn := Finset.le_sup (Finset.mem_univ τ)
    have heq : TM.run ∅ (enc a) τ (Finset.univ.sup s_fn) = TM.run ∅ (enc a) τ (s_fn τ) :=
      TM.runFrom_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)
    refine ⟨heq.symm ▸ hs_h τ, heq.symm ▸ hs_o τ, heq.symm ▸ hs_c τ, ?_⟩
    rw [TM.workSpace_eq_of_halted ∅ (TM.initCfg (enc a) τ) hle (hs_h τ)]
    exact hs_w τ
  choose t_fn ht_fn using hsteps_ex
  exact ⟨K, St, hFin, TM.toCatalyticTM, C * cStot, C * (cStot + 1), ccTot, 0, t_fn, ht_fn⟩

end CatalyticImplicitOracleMachine

end Papers.arxiv_2512_09374
