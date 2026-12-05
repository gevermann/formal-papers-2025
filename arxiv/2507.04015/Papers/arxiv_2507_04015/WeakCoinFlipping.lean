module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.EPG
public import Papers.arxiv_2507_04015.PartyWire

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Unbalanced and Balanced Quantum Weak Coin Flipping

Compiles any valid Explicit Point Game (`exists_epg`) via `exists_moveUnitary` and `PartyWire`
into a finite-round `CFProtocol` with explicit Kitaev dual SDP certificates, proving
`exists_unbalanced_wcf` and `exists_balanced_wcf` unconditionally under standard Lean axioms.
-/

namespace Papers.arxiv_2507_04015

open scoped BigOperators Kronecker ComplexOrder MatrixOrder
open Matrix Cslib.Quantum

/-! ### Part 2: EPG-to-WCF Protocol Compilation (`exists_unbalanced_wcf`) -/

/-- Computational basis projector onto a single basis state `w₀`. -/
private noncomputable def basisProj {ι : Type*} [DecidableEq ι] (w₀ : ι) : Matrix ι ι ℂ :=
  Matrix.diagonal (fun w => if w = w₀ then 1 else 0)

/-- 3-outcome computational basis POVM on `PartyWire M N` (`some false` = `w₀`, `some true` = `w₁`,
`none` = complement). -/
private noncomputable def cfPartyPOVM {M N : ℕ} {w₀ w₁ : PartyWire M N} (hne : w₀ ≠ w₁) :
    POVM (Option Bool) (PartyWire M N) where
  effect
    | some false => basisProj w₀
    | some true => basisProj w₁
    | none => Matrix.diagonal (fun w => if w = w₀ ∨ w = w₁ then 0 else 1)
  posSemidef o := by
    cases o with
    | none =>
      exact posSemidef_diagonal_ofReal (d := fun w => if w = w₀ ∨ w = w₁ then 0 else 1)
        (fun w => by split_ifs <;> norm_num) |> fun h => by
          convert h using 1; ext a b; simp only [Matrix.diagonal_apply]
          by_cases hab : a = b
          · subst hab; split_ifs <;> simp
          · simp [hab]
    | some b =>
      cases b
      · exact posSemidef_diagonal_ofReal (d := fun w => if w = w₀ then 1 else 0)
          (fun w => by split_ifs <;> norm_num) |> fun h => by
            convert h using 1; ext a b; simp only [basisProj, Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab; split_ifs <;> simp
            · simp [hab]
      · exact posSemidef_diagonal_ofReal (d := fun w => if w = w₁ then 1 else 0)
          (fun w => by split_ifs <;> norm_num) |> fun h => by
            convert h using 1; ext a b; simp only [basisProj, Matrix.diagonal_apply]
            by_cases hab : a = b
            · subst hab; split_ifs <;> simp
            · simp [hab]
  sum_effect := by
    have hsum : (∑ o : Option Bool,
        match o with
        | some false => basisProj w₀
        | some true => basisProj w₁
        | none => Matrix.diagonal (fun w => if w = w₀ ∨ w = w₁ then 0 else 1)) = 1 := by
      rw [Fintype.sum_option, Fintype.sum_bool]
      ext a b
      simp only [Matrix.add_apply, basisProj, Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp only [ite_true]
        by_cases h0 : a = w₀
        · subst h0; simp [hne]
        · by_cases h1 : a = w₁
          · subst h1; simp [h0]
          · simp [h0, h1]
      · simp [hab]
    exact hsum

/-- Standard basis ket `|w₀⟩` in `EuclideanSpace ℂ ι`. -/
private noncomputable def stdKet {ι : Type*} [DecidableEq ι] (w₀ : ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun w => if w = w₀ then 1 else 0)

private lemma norm_stdKet {ι : Type*} [Fintype ι] [DecidableEq ι] (w₀ : ι) :
    ‖stdKet w₀‖ = 1 := by
  have hsq : ‖stdKet w₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_eq_single w₀]
    · simp [stdKet]
    · intro w _ hw; simp [stdKet, hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hnn : 0 ≤ ‖stdKet w₀‖ := norm_nonneg _
  nlinarith

/-- Joint protocol state `stateOf μ = ∑ x y, √(μ x y) |(.inl y)_A, 0_M, (.inl x)_B⟩` (Alice holds
the `y`-coordinate, Bob holds the `x`-coordinate). -/
private noncomputable def stateOf {M N : ℕ} (μ : Fin M → Fin M → ℝ) :
    EuclideanSpace ℂ (PartyWire M N × (MsgWire M × PartyWire M N)) :=
  WithLp.toLp 2 fun p =>
    match p with
    | (.inl y, (m, .inl x)) => if m = 0 then (Real.sqrt (μ x y) : ℂ) else 0
    | _ => 0

/-- Given a valid EPG on grid `T` transforming `initDist z iδ i1` into `pointDist ix iy`, compile
it into a `z`-complete `CFProtocol` with `P_{A,0} ≤ T ix + N δ` and `P_{B,1} ≤ T iy + N δ`. -/
private lemma compile_epg_to_wcf {M : ℕ} {T : Fin M → ℝ} (hT_pos : ∀ r, 0 < T r)
    {z δ : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hδ : 0 < δ)
    {iδ i1 ix iy : Fin M} (hiδ_ne_i1 : iδ ≠ i1) (hi1_ge1 : 1 ≤ T i1)
    (steps : List (EPGStep M))
    (hval : ValidEPGSteps T (initDist z iδ i1) steps)
    (happ : applySteps T (initDist z iδ i1) steps = pointDist ix iy) :
    ∃ P : CFProtocol,
      IsCFComplete z P ∧
      cfAliceCheatingProb P false ≤ T ix + (steps.length : ℝ) * δ ∧
      cfBobCheatingProb P true ≤ T iy + (steps.length : ℝ) * δ := by
  let N : ℕ := steps.length
  let μ_epg : ℕ → Fin M → Fin M → ℝ := fun r => applySteps T (initDist z iδ i1) (steps.take r)
  have hμ_step : ∀ (r : ℕ) (hr : r < N),
      IsValidMove T (steps[r]'hr).move ∧
      (∀ i j, 0 ≤ μ_epg r i j) ∧
      (∀ i j, 0 ≤ μ_epg (r + 1) i j) ∧
      (∀ i j, μ_epg (r + 1) i j = μ_epg r i j + stepDelta T (steps[r]'hr) i j) := by
    have hinit_nn : ∀ i j, 0 ≤ initDist z iδ i1 i j := fun i j => by
      dsimp only [initDist_apply]
      have h1 : 0 ≤ if i = iδ ∧ j = i1 then 1 - z else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if i = i1 ∧ j = iδ then z else 0 := by split_ifs <;> linarith
      linarith
    have hgen : ∀ (L : List (EPGStep M)) (μ0 : Fin M → Fin M → ℝ),
        (∀ i j, 0 ≤ μ0 i j) → ValidEPGSteps T μ0 L →
        ∀ (r : ℕ) (hr : r < L.length),
          IsValidMove T (L[r]'hr).move ∧
          (∀ i j, 0 ≤ applySteps T μ0 (L.take r) i j) ∧
          (∀ i j, 0 ≤ applySteps T μ0 (L.take (r + 1)) i j) ∧
          (∀ i j, applySteps T μ0 (L.take (r + 1)) i j =
            applySteps T μ0 (L.take r) i j + stepDelta T (L[r]'hr) i j) := by
      intro L
      induction L with
      | nil => intro _ _ _ r hr; simp at hr
      | cons s rest ih =>
        intro μ0 hμ0 hv r hr
        cases r with
        | zero =>
          refine ⟨hv.1, hμ0, hv.2.1, fun i j => rfl⟩
        | succ r' =>
          have hr' : r' < rest.length := by simpa using hr
          simpa [applySteps_cons] using ih _ hv.2.1 hv.2.2 r' hr'
    exact hgen steps (initDist z iδ i1) hinit_nn hval
  -- Protocol-time reversed step `s_t = steps[N - 1 - t]` and distributions `protoDist t`
  let protoDist : ℕ → Fin M → Fin M → ℝ := fun t => μ_epg (N - t)
  let stepAt : Fin N → EPGStep M := fun t => steps[N - 1 - t.1]'(by omega)
  let M_big : ℝ := 1 + (∑ r : Fin M, (T r + (N : ℝ) * δ + δ)) +
    ∑ t : Fin N, max 0 (moveMReq T (stepAt t).move (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ)
  have hMbig_pos : 0 ≤ M_big := by
    dsimp only [M_big]
    have h1 : 0 ≤ ∑ r : Fin M, (T r + (N : ℝ) * δ + δ) :=
      Finset.sum_nonneg (fun r _ => by linarith [hT_pos r, mul_nonneg (Nat.cast_nonneg N) hδ.le])
    have h2 : 0 ≤ ∑ t : Fin N,
        max 0 (moveMReq T (stepAt t).move (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ) :=
      Finset.sum_nonneg (fun _ _ => le_max_left _ _)
    linarith
  -- Choose the exact interlacing unitary `V_t` for every step `t : Fin N`
  have hV_ex : ∀ t : Fin N, ∃ V : Matrix (LocalWire M) (LocalWire M) ℂ,
      V ∈ unitaryGroup (LocalWire M) ℂ ∧
      (∀ (x y : Fin M),
        let slicePrev : Fin M → ℝ := fun r =>
          if (stepAt t).isHoriz then protoDist (t.1 + 1) r (stepAt t).line
          else protoDist (t.1 + 1) (stepAt t).line r
        V *ᵥ branchAmp (fun r => slicePrev r + moveDelta1D T (stepAt t).move r) =
          branchAmp slicePrev) ∧
      (Matrix.diagonal (fun w =>
          (localDiagNext T (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ M_big w : ℂ)) -
        Vᴴ * Matrix.diagonal (fun w =>
          (localDiagPrev T (((N - 1 - t.1 : ℕ) : ℝ) * δ) M_big w : ℂ)) * V).PosSemidef := by
    intro t
    have hidx : N - 1 - t.1 < N := by omega
    obtain ⟨hvm, hnn_prev, hnn_next, hdiff⟩ := hμ_step (N - 1 - t.1) hidx
    have heq_sub : N - (t.1 + 1) = N - 1 - t.1 := by omega
    have heq_succ : (N - 1 - t.1) + 1 = N - t.1 := by omega
    let slicePrev : Fin M → ℝ := fun r =>
      if (stepAt t).isHoriz then protoDist (t.1 + 1) r (stepAt t).line
      else protoDist (t.1 + 1) (stepAt t).line r
    have hsp_nn : ∀ r, 0 ≤ slicePrev r := fun r => by
      dsimp only [slicePrev, protoDist]; rw [heq_sub]
      split_ifs <;> exact hnn_prev _ _
    have hsn_nn : ∀ r, 0 ≤ slicePrev r + moveDelta1D T (stepAt t).move r := fun r => by
      dsimp only [slicePrev, protoDist]; rw [heq_sub]
      cases hh : (stepAt t).isHoriz with
      | true =>
        simp only [ite_true]
        have h1 := hdiff r (stepAt t).line
        rw [stepDelta_eq] at h1; dsimp only [stepAt] at hh h1
        rw [hh] at h1; simp only [ite_true] at h1
        rw [← h1]; exact hnn_next _ _
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h1 := hdiff (stepAt t).line r
        rw [stepDelta_eq] at h1; dsimp only [stepAt] at hh h1
        rw [hh] at h1; simp only [Bool.false_eq_true, ite_false, ite_true] at h1
        rw [← h1]; exact hnn_next _ _
    have hMreq_le : moveMReq T (stepAt t).move (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ ≤ M_big := by
      dsimp only [M_big]
      have h1 : 0 ≤ ∑ r : Fin M, (T r + (N : ℝ) * δ + δ) :=
        Finset.sum_nonneg (fun r _ => by linarith [hT_pos r, mul_nonneg (Nat.cast_nonneg N) hδ.le])
      have h2 : max 0 (moveMReq T (stepAt t).move (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ) ≤
          ∑ t' : Fin N, max 0 (moveMReq T (stepAt t').move (((N - 1 - t'.1 : ℕ) : ℝ) * δ) δ) :=
        Finset.single_le_sum
          (f := fun t' : Fin N =>
            max 0 (moveMReq T (stepAt t').move (((N - 1 - t'.1 : ℕ) : ℝ) * δ) δ))
          (fun _ _ => le_max_left _ _) (Finset.mem_univ t)
      have h3 := le_max_right 0 (moveMReq T (stepAt t).move (((N - 1 - t.1 : ℕ) : ℝ) * δ) δ)
      linarith
    obtain ⟨V, hVu, hVv, hVp⟩ := exists_moveUnitary hT_pos hvm hsp_nn hsn_nn
      (mul_nonneg (Nat.cast_nonneg _) hδ.le) hδ hMreq_le
    exact ⟨V, hVu, fun _ _ => hVv, hVp⟩
  choose Vstep hV_unit hV_vec hV_psd using hV_ex
  -- Define `2 * N + 1`-round unitaries `uA`, `uB`
  let uA : Fin (2 * N + 1) → Matrix (PartyWire M N × MsgWire M) (PartyWire M N × MsgWire M) ℂ :=
    fun r =>
      if h0 : r.1 = 0 then 1
      else
        let t : Fin N := ⟨(r.1 - 1) / 2, by omega⟩
        if (r.1 - 1) % 2 = 0 then
          if (stepAt t).isHoriz then permMat copyPermA else 1
        else
          if (stepAt t).isHoriz then permMat copyPermA.symm
          else ctrlMoveA (stepAt t).line (liftWire t (Vstep t))
  let uB : Fin (2 * N + 1) → Matrix (MsgWire M × PartyWire M N) (MsgWire M × PartyWire M N) ℂ :=
    fun r =>
      if h0 : r.1 = 0 then 1
      else
        let t : Fin N := ⟨(r.1 - 1) / 2, by omega⟩
        if (r.1 - 1) % 2 = 0 then
          if (stepAt t).isHoriz then ctrlMoveB (stepAt t).line (liftWire t (Vstep t))
          else permMat copyPermB
        else
          if (stepAt t).isHoriz then 1 else permMat copyPermB.symm
  have huA_mem : ∀ r, uA r ∈ unitaryGroup (PartyWire M N × MsgWire M) ℂ := fun r => by
    dsimp only [uA]; split_ifs
    · exact one_mem _
    · exact permMat_mem_unitaryGroup _
    · exact one_mem _
    · exact permMat_mem_unitaryGroup _
    · exact ctrlMoveA_mem_unitaryGroup _ (liftWire_mem_unitaryGroup _ (hV_unit _))
  have huB_mem : ∀ r, uB r ∈ unitaryGroup (MsgWire M × PartyWire M N) ℂ := fun r => by
    dsimp only [uB]; split_ifs
    · exact one_mem _
    · exact ctrlMoveB_mem_unitaryGroup _ (liftWire_mem_unitaryGroup _ (hV_unit _))
    · exact permMat_mem_unitaryGroup _
    · exact one_mem _
    · exact permMat_mem_unitaryGroup _
  have hneA : (Sum.inl iδ : PartyWire M N) ≠ Sum.inl i1 := fun h => hiδ_ne_i1 (Sum.inl.inj h)
  have hneB : (Sum.inl i1 : PartyWire M N) ≠ Sum.inl iδ := hneA.symm
  let P : CFProtocol :=
    { A := PartyWire M N
      M := MsgWire M
      B := PartyWire M N
      rounds := 2 * N + 1
      initA := stdKet (.inl iy)
      initM := stdKet 0
      initB := stdKet (.inl ix)
      initA_norm := norm_stdKet _
      initM_norm := norm_stdKet _
      initB_norm := norm_stdKet _
      unitaryA := uA
      unitaryB := uB
      unitaryA_mem := huA_mem
      unitaryB_mem := huB_mem
      measA := cfPartyPOVM hneA
      measB := cfPartyPOVM hneB }
  -- Honest state evolution invariant: after `2 * t + 1` rounds, state is `stateOf (protoDist t)`
  have hstate_inv : ∀ (t : ℕ) (ht : t ≤ N),
      runRounds (2 * t + 1)
        (fun i => uA ⟨i.1, by omega⟩) (fun i => uB ⟨i.1, by omega⟩)
        (prodState (stdKet (.inl iy)) (prodState (stdKet 0) (stdKet (.inl ix)))) =
      stateOf (protoDist t) := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [runRounds_cast (show 2 * 0 + 1 = 1 from rfl), runRounds_succ, runRounds_zero]
      have huA0 : uA ⟨0, by omega⟩ = 1 := by simp [uA]
      have huB0 : uB ⟨0, by omega⟩ = 1 := by simp [uB]
      change applyMat (liftB (uB ⟨0, by omega⟩))
        (applyMat (liftA (uA ⟨0, by omega⟩)) _) = _
      rw [huA0, huB0, liftA_one, liftB_one,
        @applyMat_one _ _ (fun a b => instDecidableEqProd a b),
        @applyMat_one _ _ (fun a b => instDecidableEqProd a b)]
      ext ⟨wa, m, wb⟩
      simp only [prodState_apply, stdKet, stateOf, protoDist, Nat.sub_zero, μ_epg, N,
        List.take_length, happ, pointDist_apply]
      rcases wa with y | _ | _ <;> rcases wb with x | _ | _ <;>
        simp only [reduceCtorEq, ite_false, mul_zero, zero_mul]
      by_cases hy : y = iy <;> by_cases hm : m = 0 <;> by_cases hx : x = ix <;>
        simp [hy, hm, hx]
    | succ t ih =>
      intro ht
      have ht_lt : t < N := by omega
      let tf : Fin N := ⟨t, ht_lt⟩
      have hidx : N - 1 - t < N := by omega
      obtain ⟨_, hnn_prev, hnn_next, hdiff⟩ := hμ_step (N - 1 - t) hidx
      have hsub1 : N - (t + 1) = N - 1 - t := by omega
      have hsub0 : N - t = (N - 1 - t) + 1 := by omega
      have hstep_eq : ∀ x y, protoDist t x y =
          protoDist (t + 1) x y + stepDelta T (stepAt tf) x y := fun x y => by
        dsimp only [protoDist, stepAt, tf]; rw [hsub0, hsub1]; exact hdiff x y
      have h2t : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by omega
      rw [runRounds_cast h2t, runRounds_succ, runRounds_succ]
      have hprev_st : runRounds (2 * t + 1)
          (fun i => uA ⟨i.1, by omega⟩) (fun i => uB ⟨i.1, by omega⟩)
          (prodState (stdKet (.inl iy)) (prodState (stdKet 0) (stdKet (.inl ix)))) =
          stateOf (protoDist t) := ih (by omega)
      change applyMat (liftB (uB ⟨2 * t + 2, by omega⟩))
        (applyMat (liftA (uA ⟨2 * t + 2, by omega⟩))
          (applyMat (liftB (uB ⟨2 * t + 1, by omega⟩))
            (applyMat (liftA (uA ⟨2 * t + 1, by omega⟩))
              (runRounds (2 * t + 1) (fun i => uA ⟨i.1, by omega⟩) (fun i => uB ⟨i.1, by omega⟩)
                (prodState (stdKet (.inl iy)) (prodState (stdKet 0) (stdKet (.inl ix)))))))) =
        stateOf (protoDist (t + 1))
      rw [hprev_st]
      have hdiv2 : (2 * t + 1) / 2 = t := by omega
      have hmod2 : (2 * t + 1) % 2 = 1 := by omega
      have htf2 : (⟨(2 * t + 1) / 2, by omega⟩ : Fin N) = tf := Fin.ext hdiv2
      cases hhor : (stepAt tf).isHoriz with
      | true =>
        have hA1 : uA ⟨2 * t + 1, by omega⟩ = permMat copyPermA := by
          dsimp only [uA]; simp [tf, hhor]
        have hB1 : uB ⟨2 * t + 1, by omega⟩ =
            ctrlMoveB (stepAt tf).line (liftWire tf (Vstep tf)) := by
          dsimp only [uB]; simp [tf, hhor]
        have hA2 : uA ⟨2 * t + 2, by omega⟩ = permMat copyPermA.symm := by
          dsimp only [uA]; simp [hmod2, htf2, hhor]
        have hB2 : uB ⟨2 * t + 2, by omega⟩ = 1 := by
          dsimp only [uB]; simp [hmod2, htf2, hhor]
        rw [hA1, hB1, hA2, hB2, liftB_one,
          @applyMat_one _ _ (fun a b => instDecidableEqProd a b)]
        have hstep1 : applyMat (liftA (permMat copyPermA)) (stateOf (protoDist t)) =
            WithLp.toLp 2 (fun p : PartyWire M N × (MsgWire M × PartyWire M N) =>
              match p with
              | (.inl y, (m, .inl x)) => if m = y.succ then (Real.sqrt (protoDist t x y) : ℂ) else 0
              | _ => 0) := by
          ext ⟨wa, m, wb⟩
          simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftA_apply]
          have hcol : ∀ (a' : PartyWire M N) (m' : MsgWire M),
              (∑ b' : PartyWire M N, (if wb = b' then permMat copyPermA (wa, m) (a', m') else 0) *
                (stateOf (protoDist t)).ofLp (a', m', b')) =
              permMat copyPermA (wa, m) (a', m') * (stateOf (protoDist t)).ofLp (a', m', wb) :=
            fun a' m' => by
              rw [Finset.sum_eq_single wb]
              · simp
              · intro b' _ hb'; simp [Ne.symm hb']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp_rw [hcol]
          rw [← Fintype.sum_prod_type']
          change (permMat copyPermA *ᵥ
            fun p => (stateOf (protoDist t)).ofLp (p.1, p.2, wb)) (wa, m) = _
          rw [permMat_apply_vec]
          simp only [copyPermA_symm_apply, stateOf]
          rcases wa with y | _ | _ <;> rcases wb with x | _ | _ <;> simp [wireCoord_inl,
            sub_eq_zero]
        have hstep2 : applyMat (liftB (ctrlMoveB (stepAt tf).line (liftWire tf (Vstep tf))))
              (applyMat (liftA (permMat copyPermA)) (stateOf (protoDist t))) =
            WithLp.toLp 2 (fun p : PartyWire M N × (MsgWire M × PartyWire M N) =>
              match p with
              | (.inl y, (m, .inl x)) =>
                  if m = y.succ then (Real.sqrt (protoDist (t + 1) x y) : ℂ) else 0
              | _ => 0) := by
          rw [hstep1]
          ext ⟨wa, m, wb⟩
          simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftB_apply]
          rw [Finset.sum_eq_single wa]
          · simp only [ite_true]
            rcases wa with y | ca | sba
            · simp only [ctrlMoveB_apply]
              rw [Finset.sum_eq_single m]
              · simp only [ite_true]
                by_cases hmy : m = y.succ
                · subst hmy
                  by_cases hln : (stepAt tf).line = y
                  · have hcond : ∀ b' : PartyWire M N,
                        (if y.succ = (stepAt tf).line.succ then liftWire tf (Vstep tf) wb b'
                          else if wb = b' then 1 else 0) = liftWire tf (Vstep tf) wb b' :=
                      fun _ => by simp only [hln, ↓reduceIte]
                    refine Eq.trans (Finset.sum_congr rfl fun b' _ =>
                      congrArg (· * _) (hcond b')) ?_
                    have hv := liftWire_mulVec_branch tf (hV_vec tf ix iy)
                    simp only [hhor, ↓reduceIte, hln] at hv
                    have hrow := congr_fun hv wb
                    simp only [mulVec, dotProduct] at hrow
                    rw [show tf.1 = t from rfl] at hrow
                    have hmatch : (∑ b' : PartyWire M N,
                        liftWire tf (Vstep tf) wb b' *
                          match b' with
                          | .inl x => (Real.sqrt (protoDist t x y) : ℂ)
                          | .inr _ => 0) =
                        ∑ b' : PartyWire M N,
                          liftWire tf (Vstep tf) wb b' *
                            match b' with
                            | .inl x => (Real.sqrt (protoDist (t + 1) x y +
                                moveDelta1D T (stepAt tf).move x) : ℂ)
                            | .inr _ => 0 :=
                      Finset.sum_congr rfl (fun b' _ => by
                        rcases b' with x | _ | _
                        · congr 1
                          have hs := hstep_eq x y
                          rw [stepDelta_eq] at hs; rw [hhor] at hs; simp only [hln,
                            ↓reduceIte] at hs
                          dsimp only; rw [hs]
                        · rfl
                        · rfl)
                    have hlhs : (∑ b' : PartyWire M N, liftWire tf (Vstep tf) wb b' *
                        match ((Sum.inl y : PartyWire M N), (y.succ, b')) with
                        | (.inl y', (m', .inl x)) =>
                            if m' = y'.succ then (Real.sqrt (protoDist t x y') : ℂ) else 0
                        | _ => 0) =
                        ∑ b' : PartyWire M N, liftWire tf (Vstep tf) wb b' *
                          match b' with
                          | .inl x => (Real.sqrt (protoDist t x y) : ℂ)
                          | .inr _ => 0 :=
                      Finset.sum_congr rfl (fun b' _ => by rcases b' with x | _ | _ <;> simp)
                    refine Eq.trans (hlhs.trans (hmatch.trans hrow)) ?_
                    rcases wb with x | _ | _ <;> simp
                  · have hne : y.succ ≠ (stepAt tf).line.succ :=
                      fun h => hln (Fin.succ_injective _ h).symm
                    have hcond : ∀ b' : PartyWire M N,
                        (if y.succ = (stepAt tf).line.succ then liftWire tf (Vstep tf) wb b'
                          else if wb = b' then 1 else 0) = if wb = b' then 1 else 0 :=
                      fun _ => by simp only [hne, ↓reduceIte]
                    refine Eq.trans (Finset.sum_congr rfl fun b' _ =>
                      congrArg (· * _) (hcond b')) ?_
                    rw [Finset.sum_eq_single wb]
                    · simp only [ite_true, one_mul]
                      rcases wb with x | _ | _
                      · have hs := hstep_eq x y
                        rw [stepDelta_eq] at hs; rw [hhor] at hs
                        simp only [↓reduceIte, Ne.symm hln, add_zero] at hs
                        simp [hs]
                      · rfl
                      · rfl
                    · intro b' _ hb'; simp [Ne.symm hb']
                    · intro hm; exact (hm (Finset.mem_univ _)).elim
                · have hrhs : (match ((Sum.inl y : PartyWire M N), (m, wb)) with
                      | (.inl y', (m', .inl x)) =>
                          if m' = y'.succ then (Real.sqrt (protoDist (t + 1) x y') : ℂ) else 0
                      | _ => 0) = 0 := by rcases wb with x | _ | _ <;> simp [hmy]
                  exact Eq.trans (Finset.sum_eq_zero fun (b' : PartyWire M N) _ => by
                    rcases b' with x | _ | _ <;> simp [hmy]) hrhs.symm
              · intro m' _ hm'; exact Finset.sum_eq_zero (fun b' _ => by simp [Ne.symm hm'])
              · intro hm'; exact (hm' (Finset.mem_univ _)).elim
            · exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by simp))
            · exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by simp))
          · intro a' _ ha'
            exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by
              simp [Ne.symm ha']))
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        rw [hstep2]
        ext ⟨wa, m, wb⟩
        simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftA_apply]
        have hcol : ∀ (a' : PartyWire M N) (m' : MsgWire M) (F : PartyWire M N → ℂ),
            (∑ b' : PartyWire M N,
              (if wb = b' then permMat copyPermA.symm (wa, m) (a', m') else 0) * F b') =
            permMat copyPermA.symm (wa, m) (a', m') * F wb := fun a' m' F => by
          rw [Finset.sum_eq_single wb]
          · simp
          · intro b' _ hb'; simp [Ne.symm hb']
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp_rw [hcol]
        rw [← Fintype.sum_prod_type']
        change (permMat copyPermA.symm *ᵥ fun p : PartyWire M N × MsgWire M =>
          match (p.1, (p.2, wb)) with
          | (.inl y, (m', .inl x)) =>
              if m' = y.succ then (Real.sqrt (protoDist (t + 1) x y) : ℂ) else 0
          | _ => 0) (wa, m) = _
        rw [permMat_apply_vec]
        simp only [Equiv.symm_symm, copyPermA_apply, stateOf]
        rcases wa with y | _ | _ <;> rcases wb with x | _ | _ <;> simp [wireCoord_inl]
      | false =>
        have hA1 : uA ⟨2 * t + 1, by omega⟩ = 1 := by
          dsimp only [uA]; simp [tf, hhor]
        have hB1 : uB ⟨2 * t + 1, by omega⟩ = permMat copyPermB := by
          dsimp only [uB]; simp [tf, hhor]
        have hA2 : uA ⟨2 * t + 2, by omega⟩ =
            ctrlMoveA (stepAt tf).line (liftWire tf (Vstep tf)) := by
          dsimp only [uA]; simp [hmod2, htf2, hhor]
        have hB2 : uB ⟨2 * t + 2, by omega⟩ = permMat copyPermB.symm := by
          dsimp only [uB]; simp [hmod2, htf2, hhor]
        rw [hA1, hB1, hA2, hB2, liftA_one,
          @applyMat_one _ _ (fun a b => instDecidableEqProd a b)]
        have hstep1 : applyMat (liftB (permMat copyPermB)) (stateOf (protoDist t)) =
            WithLp.toLp 2 (fun p : PartyWire M N × (MsgWire M × PartyWire M N) =>
              match p with
              | (.inl y, (m, .inl x)) => if m = x.succ then (Real.sqrt (protoDist t x y) : ℂ) else 0
              | _ => 0) := by
          ext ⟨wa, m, wb⟩
          simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftB_apply]
          rw [Finset.sum_eq_single wa]
          · simp only [ite_true]
            rw [← Fintype.sum_prod_type']
            change (permMat copyPermB *ᵥ fun p => (stateOf (protoDist t)).ofLp (wa, p)) (m, wb) = _
            rw [permMat_apply_vec]
            simp only [copyPermB_symm_apply, stateOf]
            rcases wa with y | _ | _ <;> rcases wb with x | _ | _ <;> simp [wireCoord_inl,
              sub_eq_zero]
          · intro a' _ ha'
            exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by
              simp [Ne.symm ha']))
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hstep2 : applyMat (liftA (ctrlMoveA (stepAt tf).line (liftWire tf (Vstep tf))))
              (applyMat (liftB (permMat copyPermB)) (stateOf (protoDist t))) =
            WithLp.toLp 2 (fun p : PartyWire M N × (MsgWire M × PartyWire M N) =>
              match p with
              | (.inl y, (m, .inl x)) =>
                  if m = x.succ then (Real.sqrt (protoDist (t + 1) x y) : ℂ) else 0
              | _ => 0) := by
          rw [hstep1]
          ext ⟨wa, m, wb⟩
          simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftA_apply]
          have hcol : ∀ (a' : PartyWire M N) (m' : MsgWire M) (F : PartyWire M N → ℂ),
              (∑ b' : PartyWire M N,
                (if wb = b' then
                    ctrlMoveA (stepAt tf).line (liftWire tf (Vstep tf)) (wa, m) (a', m')
                  else 0) * F b') =
              ctrlMoveA (stepAt tf).line (liftWire tf (Vstep tf)) (wa, m) (a', m') * F wb :=
            fun a' m' F => by
              rw [Finset.sum_eq_single wb]
              · simp
              · intro b' _ hb'; simp [Ne.symm hb']
              · intro hm; exact (hm (Finset.mem_univ _)).elim
          simp_rw [hcol]
          rcases wb with x | cb | sbb
          · rw [Finset.sum_comm, Finset.sum_eq_single m]
            · simp only [ctrlMoveA_apply, ite_true]
              by_cases hmx : m = x.succ
              · subst hmx
                by_cases hln : (stepAt tf).line = x
                · have hcond : ∀ a' : PartyWire M N,
                      (if x.succ = (stepAt tf).line.succ then liftWire tf (Vstep tf) wa a'
                        else if wa = a' then 1 else 0) = liftWire tf (Vstep tf) wa a' :=
                    fun _ => by simp only [hln, ↓reduceIte]
                  refine Eq.trans (Finset.sum_congr rfl fun a' _ =>
                    congrArg (· * _) (hcond a')) ?_
                  have hv := liftWire_mulVec_branch tf (hV_vec tf ix iy)
                  simp only [hhor, Bool.false_eq_true, ↓reduceIte, hln] at hv
                  have hrow := congr_fun hv wa
                  simp only [mulVec, dotProduct] at hrow
                  rw [show tf.1 = t from rfl] at hrow
                  have hmatch : (∑ a' : PartyWire M N,
                      liftWire tf (Vstep tf) wa a' *
                        match a' with
                        | .inl y => (Real.sqrt (protoDist t x y) : ℂ)
                        | .inr _ => 0) =
                      ∑ a' : PartyWire M N,
                        liftWire tf (Vstep tf) wa a' *
                          match a' with
                          | .inl y => (Real.sqrt (protoDist (t + 1) x y +
                              moveDelta1D T (stepAt tf).move y) : ℂ)
                          | .inr _ => 0 :=
                    Finset.sum_congr rfl (fun a' _ => by
                      rcases a' with y | _ | _
                      · congr 1
                        have hs := hstep_eq x y
                        rw [stepDelta_eq] at hs; rw [hhor] at hs
                        simp only [Bool.false_eq_true, ↓reduceIte, hln] at hs
                        dsimp only; rw [hs]
                      · rfl
                      · rfl)
                  have hlhs : (∑ a' : PartyWire M N, liftWire tf (Vstep tf) wa a' *
                      match (a', (x.succ, (Sum.inl x : PartyWire M N))) with
                      | (.inl y, (m', .inl x')) =>
                          if m' = x'.succ then (Real.sqrt (protoDist t x' y) : ℂ) else 0
                      | _ => 0) =
                      ∑ a' : PartyWire M N, liftWire tf (Vstep tf) wa a' *
                        match a' with
                        | .inl y => (Real.sqrt (protoDist t x y) : ℂ)
                        | .inr _ => 0 :=
                    Finset.sum_congr rfl (fun a' _ => by rcases a' with y | _ | _ <;> simp)
                  refine Eq.trans (hlhs.trans (hmatch.trans hrow)) ?_
                  rcases wa with y | _ | _ <;> simp
                · have hne : x.succ ≠ (stepAt tf).line.succ :=
                    fun h => hln (Fin.succ_injective _ h).symm
                  have hcond : ∀ a' : PartyWire M N,
                      (if x.succ = (stepAt tf).line.succ then liftWire tf (Vstep tf) wa a'
                        else if wa = a' then 1 else 0) = if wa = a' then 1 else 0 :=
                    fun _ => by simp only [hne, ↓reduceIte]
                  refine Eq.trans (Finset.sum_congr rfl fun a' _ =>
                    congrArg (· * _) (hcond a')) ?_
                  rw [Finset.sum_eq_single wa]
                  · simp only [ite_true, one_mul]
                    rcases wa with y | _ | _
                    · have hs := hstep_eq x y
                      rw [stepDelta_eq] at hs; rw [hhor] at hs
                      simp only [Bool.false_eq_true, ↓reduceIte, Ne.symm hln, add_zero] at hs
                      simp [hs]
                    · rfl
                    · rfl
                  · intro a' _ ha'; simp [Ne.symm ha']
                  · intro hm; exact (hm (Finset.mem_univ _)).elim
              · have hrhs : (match (wa, (m, (Sum.inl x : PartyWire M N))) with
                    | (.inl y, (m', .inl x')) =>
                        if m' = x'.succ then (Real.sqrt (protoDist (t + 1) x' y) : ℂ) else 0
                    | _ => 0) = 0 := by rcases wa with y | _ | _ <;> simp [hmx]
                exact Eq.trans (Finset.sum_eq_zero fun (a' : PartyWire M N) _ => by
                  rcases a' with y | _ | _ <;> simp [hmx]) hrhs.symm
            · intro m' _ hm'
              exact Finset.sum_eq_zero (fun a' _ => by simp [ctrlMoveA_apply, Ne.symm hm'])
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · refine Eq.trans (Finset.sum_eq_zero fun (a' : PartyWire M N) _ =>
              Finset.sum_eq_zero fun m' _ => by rcases a' with _ | _ | _ <;> simp) ?_
            rcases wa with _ | _ | _ <;> rfl
          · refine Eq.trans (Finset.sum_eq_zero fun (a' : PartyWire M N) _ =>
              Finset.sum_eq_zero fun m' _ => by rcases a' with _ | _ | _ <;> simp) ?_
            rcases wa with _ | _ | _ <;> rfl
        rw [hstep2]
        ext ⟨wa, m, wb⟩
        simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, liftB_apply]
        rw [Finset.sum_eq_single wa]
        · simp only [ite_true]
          rw [← Fintype.sum_prod_type']
          change (permMat copyPermB.symm *ᵥ fun p : MsgWire M × PartyWire M N =>
            match (wa, p) with
            | (.inl y, (m', .inl x)) =>
                if m' = x.succ then (Real.sqrt (protoDist (t + 1) x y) : ℂ) else 0
            | _ => 0) (m, wb) = _
          rw [permMat_apply_vec]
          simp only [Equiv.symm_symm, copyPermB_apply,
            stateOf]
          rcases wa with y | _ | _ <;> rcases wb with x | _ | _ <;> simp [wireCoord_inl]
        · intro a' _ ha'
          exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by
            simp [Ne.symm ha']))
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
  -- 1. Prove `IsCFComplete z P`
  have hfin_state : P.finalState = stateOf (initDist z iδ i1) := by
    have h := hstate_inv N le_rfl
    have hinit_eq : protoDist N = initDist z iδ i1 := by
      dsimp only [protoDist, μ_epg]; simp [applySteps_nil]
    rw [hinit_eq] at h
    rw [P.finalState_eq, P.initState_eq]
    exact h
  have hcomplete : IsCFComplete z P := by
    have hprob_basis : ∀ (wa0 wb0 : PartyWire M N) (oa ob : Option Bool),
        P.measA.effect oa = basisProj wa0 → P.measB.effect ob = basisProj wb0 →
        P.honestProb oa ob = ∑ m : MsgWire M, ‖P.finalState.ofLp (wa0, m, wb0)‖ ^ 2 := by
      intro wa0 wb0 oa ob hA hB
      rw [P.honestProb_eq, jointProb_eq_densityProb]
      dsimp only [POVM.densityProb]
      rw [jointPOVM_effect, hA, hB]
      change ((basisProj wa0 ⊗ₖ ((1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ basisProj wb0)) *
          pureState P.finalState).trace.re = _
      rw [trace_mul_pureState_sdp]
      have hquad : star P.finalState.ofLp ⬝ᵥ
          ((basisProj wa0 ⊗ₖ ((1 : Matrix (MsgWire M) _ ℂ) ⊗ₖ basisProj wb0)) *ᵥ
            P.finalState.ofLp) =
          ((∑ m : MsgWire M, ‖P.finalState.ofLp (wa0, m, wb0)‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, kroneckerMap_apply,
          basisProj, Matrix.diagonal_apply, Matrix.one_apply, Complex.ofReal_sum]
        rw [Finset.sum_eq_single wa0]
        · refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [Finset.sum_eq_single wb0]
          · rw [Finset.sum_eq_single wa0]
            · rw [Finset.sum_eq_single m]
              · rw [Finset.sum_eq_single wb0]
                · simp only [ite_true, mul_one, one_mul, Complex.star_def]
                  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
                · intro b' _ hb'; simp [Ne.symm hb']
                · intro hm'; exact (hm' (Finset.mem_univ _)).elim
              · intro m' _ hm'; exact Finset.sum_eq_zero (fun b' _ => by simp [Ne.symm hm'])
              · intro hm'; exact (hm' (Finset.mem_univ _)).elim
            · intro a' _ ha'
              exact Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun b' _ => by
                simp [Ne.symm ha']))
            · intro hm'; exact (hm' (Finset.mem_univ _)).elim
          · intro b _ hb
            have h0 : (∑ a' : PartyWire M N, ∑ m' : MsgWire M, ∑ b' : PartyWire M N,
                ((if wa0 = a' then if wa0 = wa0 then (1 : ℂ) else 0 else 0) *
                  ((if m = m' then 1 else 0) *
                    if b = b' then if b = wb0 then 1 else 0 else 0)) *
                  P.finalState.ofLp (a', m', b')) = 0 :=
              Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ =>
                Finset.sum_eq_zero (fun _ _ => by simp [hb])))
            rw [h0, mul_zero]
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · intro a _ ha
          refine Finset.sum_eq_zero (fun m _ => Finset.sum_eq_zero (fun b _ => ?_))
          have h0 : (∑ a' : PartyWire M N, ∑ m' : MsgWire M, ∑ b' : PartyWire M N,
              ((if a = a' then if a = wa0 then (1 : ℂ) else 0 else 0) *
                ((if m = m' then 1 else 0) *
                  if b = b' then if b = wb0 then 1 else 0 else 0)) *
                P.finalState.ofLp (a', m', b')) = 0 :=
            Finset.sum_eq_zero (fun _ _ => Finset.sum_eq_zero (fun _ _ =>
              Finset.sum_eq_zero (fun _ _ => by simp [ha])))
          rw [h0, mul_zero]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hquad, Complex.ofReal_re]
    constructor
    · rw [hprob_basis (.inl iδ) (.inl i1) (some false) (some false) rfl rfl, hfin_state]
      rw [Finset.sum_eq_single (0 : MsgWire M)]
      · simp only [stateOf, ite_true, initDist_apply, hiδ_ne_i1, hiδ_ne_i1.symm, and_self,
          ite_false, zero_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hz0.le]
      · intro m _ hm; simp [stateOf, hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [hprob_basis (.inl i1) (.inl iδ) (some true) (some true) rfl rfl, hfin_state]
      rw [Finset.sum_eq_single (0 : MsgWire M)]
      · simp only [stateOf, ite_true, initDist_apply, hiδ_ne_i1, hiδ_ne_i1.symm, and_self,
          ite_false, add_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_pos.mpr hz1).le]
      · intro m _ hm; simp [stateOf, hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- 2. Construct `KitaevDualAlice` certificate bounding `cfAliceCheatingProb P false`
  let zIdx : Fin (2 * N + 2) → ℕ := fun k =>
    if k.1 = 0 then 0
    else
      let t : ℕ := (k.1 - 1) / 2
      if (k.1 - 1) % 2 = 0 then t
      else if ht : t < N then if (stepAt ⟨t, ht⟩).isHoriz then t + 1 else t else N
  let D_A : KitaevDualAlice P (P.measB.effect (some false)) :=
    { Z := fun k => Matrix.diagonal (fun w => (partyDiag T N δ M_big (zIdx k) w : ℂ))
      posSemidef := fun k =>
        posSemidef_diagonal_ofReal (partyDiag_nonneg hT_pos hδ.le hMbig_pos _)
      final_ge := by
        have hlast : zIdx (Fin.last (2 * N + 1)) = N := by
          dsimp only [zIdx]; rw [Fin.val_last]; simp
        rw [hlast]
        have hmeas : P.measB.effect (some false) =
            Matrix.diagonal (fun w =>
              ((if w = (Sum.inl i1 : PartyWire M N) then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
          ext w₁ w₂; simp only [P, cfPartyPOVM, basisProj, Matrix.diagonal_apply]
          by_cases h12 : w₁ = w₂
          · subst h12; by_cases hw : w₁ = Sum.inl i1 <;> simp [hw]
          · simp [h12]
        rw [hmeas]
        exact posSemidef_sub_diagonal (fun w => by
          by_cases hw : w = (Sum.inl i1 : PartyWire M N)
          · subst hw; simp only [ite_true, partyDiag_inl, Nat.sub_self, Nat.cast_zero, zero_mul,
              add_zero]; exact hi1_ge1
          · simp only [hw, ite_false]; exact partyDiag_nonneg hT_pos hδ.le hMbig_pos N w)
      step_ge := fun r => by
        dsimp only [P, uB]
        have hr_lt : r.1 < 2 * N + 1 := r.2
        by_cases h0 : r.1 = 0
        · simp only [h0, ↓reduceDIte, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          have hz0' : zIdx r.castSucc = 0 := by dsimp only [zIdx]; rw [Fin.val_castSucc]; simp [h0]
          have hz1' : zIdx r.succ = 0 := by dsimp only [zIdx]; rw [Fin.val_succ]; simp [h0]
          rw [hz0', hz1', sub_self]; exact PosSemidef.zero
        · simp only [h0, ↓reduceDIte]
          let t : Fin N := ⟨(r.1 - 1) / 2, by omega⟩
          by_cases hmod : (r.1 - 1) % 2 = 0
          · simp only [hmod, ↓reduceIte]
            have hzL : zIdx r.castSucc = t.1 := by
              dsimp only [zIdx, t]; rw [Fin.val_castSucc]; simp [h0, hmod]
            have hzR : zIdx r.succ = if (stepAt t).isHoriz then t.1 + 1 else t.1 := by
              dsimp only [zIdx, t]; rw [Fin.val_succ]
              have hdiv : r.1 / 2 = (r.1 - 1) / 2 := by omega
              have hmd : r.1 % 2 = 1 := by omega
              have hlt : r.1 / 2 < N := by omega
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hmd, hlt, ↓reduceDIte]
              have hfin : (⟨r.1 / 2, hlt⟩ : Fin N) = ⟨(r.1 - 1) / 2, by omega⟩ := Fin.ext hdiv
              rw [hfin, hdiv]
            rw [hzL, hzR]
            cases hhor : (stepAt t).isHoriz with
            | true =>
              simp only [ite_true]
              exact ctrlMoveB_psd (stepAt t).line
                (partyDiag_antitone hδ.le hMbig_pos (Nat.le_succ t.1))
                (liftWire_psd hMbig_pos t (hV_psd t))
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              rw [copyPermB_conj_diag copyPermB (fun _ => rfl), sub_self]
              exact PosSemidef.zero
          · simp only [hmod, ↓reduceIte]
            have hzL : zIdx r.castSucc = if (stepAt t).isHoriz then t.1 + 1 else t.1 := by
              dsimp only [zIdx, t]; rw [Fin.val_castSucc]
              have hlt : (r.1 - 1) / 2 < N := by omega
              simp only [h0, ↓reduceIte, hmod, hlt, ↓reduceDIte]
            have hzR : zIdx r.succ = t.1 + 1 := by
              dsimp only [zIdx, t]; rw [Fin.val_succ]
              have hdiv : r.1 / 2 = (r.1 - 1) / 2 + 1 := by omega
              have hmd : r.1 % 2 = 0 := by omega
              simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hmd, hdiv]
            rw [hzL, hzR]
            cases hhor : (stepAt t).isHoriz with
            | true =>
              simp only [ite_true, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, sub_self]
              exact PosSemidef.zero
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              rw [copyPermB_conj_diag copyPermB.symm (fun _ => rfl)]
              have hdiff : ((1 : Matrix (MsgWire M) (MsgWire M) ℂ) ⊗ₖ
                    Matrix.diagonal (fun w => (partyDiag T N δ M_big t.1 w : ℂ))) -
                  ((1 : Matrix (MsgWire M) (MsgWire M) ℂ) ⊗ₖ
                    Matrix.diagonal (fun w => (partyDiag T N δ M_big (t.1 + 1) w : ℂ))) =
                  (1 : Matrix (MsgWire M) (MsgWire M) ℂ) ⊗ₖ
                    (Matrix.diagonal (fun w => (partyDiag T N δ M_big t.1 w : ℂ)) -
                      Matrix.diagonal (fun w => (partyDiag T N δ M_big (t.1 + 1) w : ℂ))) := by
                ext ⟨m₁, w₁⟩ ⟨m₂, w₂⟩
                simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply]
                by_cases hm : m₁ = m₂ <;> simp [hm]
              rw [hdiff]
              exact PosSemidef.one.kronecker
                (posSemidef_sub_diagonal (partyDiag_antitone hδ.le hMbig_pos (Nat.le_succ t.1))) }
  have hDA_obj : D_A.obj = T ix + (N : ℝ) * δ := by
    dsimp only [KitaevDualAlice.obj_eq, D_A, P]
    rw [trace_mul_pureState_sdp]
    have hz0' : zIdx 0 = 0 := by simp [zIdx]
    rw [hz0']
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply, stdKet]
    rw [Finset.sum_eq_single (.inl ix)]
    · simp [partyDiag_inl]
    · intro w _ hw; simp [hw]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- 3. Construct `KitaevDualBob` certificate bounding `cfBobCheatingProb P true`
  let wIdx : Fin (2 * N + 1) → ℕ := fun k => k.1 / 2
  let D_B : KitaevDualBob P (P.measA.effect (some true)) :=
    { W := fun k => Matrix.diagonal (fun w => (partyDiag T N δ M_big (wIdx k) w : ℂ))
      posSemidef := fun k =>
        posSemidef_diagonal_ofReal (partyDiag_nonneg hT_pos hδ.le hMbig_pos _)
      final_ge := fun _ => by
        have hlast : wIdx ⟨2 * N + 1 - 1, by omega⟩ = N := by dsimp only [wIdx]; omega
        rw [hlast]
        have hmeas : P.measA.effect (some true) =
            Matrix.diagonal (fun w =>
              ((if w = (Sum.inl i1 : PartyWire M N) then (1 : ℝ) else 0 : ℝ) : ℂ)) := by
          ext w₁ w₂; simp only [P, cfPartyPOVM, basisProj, Matrix.diagonal_apply]
          by_cases h12 : w₁ = w₂
          · subst h12; by_cases hw : w₁ = Sum.inl i1 <;> simp [hw]
          · simp [h12]
        rw [hmeas]
        exact posSemidef_sub_diagonal (fun w => by
          by_cases hw : w = (Sum.inl i1 : PartyWire M N)
          · subst hw; simp only [ite_true, partyDiag_inl, Nat.sub_self, Nat.cast_zero, zero_mul,
              add_zero]; exact hi1_ge1
          · simp only [hw, ite_false]; exact partyDiag_nonneg hT_pos hδ.le hMbig_pos N w)
      step_ge := fun i hi => by
        dsimp only [P, uA]
        have hi_lt : i + 1 < 2 * N + 1 := hi
        have hne0 : i + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        let t : Fin N := ⟨i / 2, by omega⟩
        have hdiv : (i + 1 - 1) / 2 = i / 2 := by omega
        have hmd_eq : (i + 1 - 1) % 2 = i % 2 := by omega
        have hwL : wIdx ⟨i, Nat.lt_of_succ_lt hi⟩ = t.1 := rfl
        by_cases hmod : i % 2 = 0
        · have hwR : wIdx ⟨i + 1, hi⟩ = t.1 := by dsimp only [wIdx, t]; omega
          rw [hwL, hwR]
          simp only [hmd_eq, hmod, ↓reduceIte]
          cases hhor : (stepAt t).isHoriz with
          | true =>
            have hstep_eq' : (stepAt ⟨(i + 1 - 1) / 2, by omega⟩).isHoriz = true := by
              simpa [t, hdiv] using hhor
            simp only [hstep_eq', ↓reduceIte]
            rw [copyPermA_conj_diag copyPermA (fun _ => rfl), sub_self]
            exact PosSemidef.zero
          | false =>
            have hstep_eq' : (stepAt ⟨(i + 1 - 1) / 2, by omega⟩).isHoriz = false := by
              simpa [t, hdiv] using hhor
            simp only [hstep_eq', Bool.false_eq_true, ↓reduceIte, conjTranspose_one, Matrix.one_mul,
              Matrix.mul_one, sub_self]
            exact PosSemidef.zero
        · have hwR : wIdx ⟨i + 1, hi⟩ = t.1 + 1 := by dsimp only [wIdx, t]; omega
          rw [hwL, hwR]
          simp only [hmd_eq, hmod, ↓reduceIte]
          have htf_eq : (⟨(i + 1 - 1) / 2, by omega⟩ : Fin N) = t := Fin.ext hdiv
          simp only [htf_eq]
          cases hhor : (stepAt t).isHoriz with
          | true =>
            simp only [↓reduceIte]
            rw [copyPermA_conj_diag copyPermA.symm (fun _ => rfl)]
            have hdiff : (Matrix.diagonal (fun w => (partyDiag T N δ M_big t.1 w : ℂ)) ⊗ₖ
                  (1 : Matrix (MsgWire M) (MsgWire M) ℂ)) -
                (Matrix.diagonal (fun w => (partyDiag T N δ M_big (t.1 + 1) w : ℂ)) ⊗ₖ
                  (1 : Matrix (MsgWire M) (MsgWire M) ℂ)) =
                (Matrix.diagonal (fun w => (partyDiag T N δ M_big t.1 w : ℂ)) -
                  Matrix.diagonal (fun w => (partyDiag T N δ M_big (t.1 + 1) w : ℂ))) ⊗ₖ
                  (1 : Matrix (MsgWire M) (MsgWire M) ℂ) := by
              ext ⟨w₁, m₁⟩ ⟨w₂, m₂⟩
              simp only [Matrix.sub_apply, kroneckerMap_apply, Matrix.one_apply]
              by_cases hm : m₁ = m₂ <;> simp [hm]
            rw [hdiff]
            exact (posSemidef_sub_diagonal
              (partyDiag_antitone hδ.le hMbig_pos (Nat.le_succ t.1))).kronecker PosSemidef.one
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ctrlMoveA_psd (stepAt t).line
              (partyDiag_antitone hδ.le hMbig_pos (Nat.le_succ t.1))
              (liftWire_psd hMbig_pos t (hV_psd t)) }
  have hDB_obj : D_B.obj = T iy + (N : ℝ) * δ := by
    dsimp only [KitaevDualBob.obj_eq, D_B, P]
    have hpos : 0 < 2 * N + 1 := by omega
    simp only [hpos, ↓reduceDIte]
    have huA0 : uA ⟨0, hpos⟩ = 1 := by simp [uA]
    have hw0 : wIdx ⟨0, hpos⟩ = 0 := by simp [wIdx]
    rw [huA0, applyMat_one, hw0, trace_mul_pureState_sdp]
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Pi.star_apply, kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.one_apply, prodState_apply, stdKet]
    rw [Finset.sum_eq_single (.inl iy)]
    · rw [Finset.sum_eq_single (0 : MsgWire M)]
      · rw [Finset.sum_eq_single (.inl iy)]
        · rw [Finset.sum_eq_single (0 : MsgWire M)]
          · simp [partyDiag_inl]
          · intro m' _ hm'; simp [Ne.symm hm']
          · intro hm'; exact (hm' (Finset.mem_univ _)).elim
        · intro a' _ ha'; exact Finset.sum_eq_zero (fun m' _ => by simp [Ne.symm ha'])
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      · intro m _ hm; simp [hm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ ha; exact Finset.sum_eq_zero (fun m _ => by simp [ha])
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  refine ⟨P, hcomplete, ?_, ?_⟩
  · exact cfAliceCheatingProb_le (fun S => hDA_obj ▸ aliceCheatBobMarg_le_dualObj D_A S)
  · exact cfBobCheatingProb_le (fun S => hDB_obj ▸ bobCheatAliceMarg_le_dualObj D_B S)

/-! ### Main Theorems: Optimal Unbalanced & Balanced Quantum Weak Coin Flipping -/

public section

/-- **Mochon / Chailloux–Kerenidis Optimal Unbalanced Weak Coin Flipping**:
for every target bias `z ∈ (0, 1)` and tolerance `ε > 0`, there exists a `z`-complete finite-round
quantum coin flipping protocol `P : CFProtocol` (`P.honestProb (some false) (some false) = z` and
`P.honestProb (some true) (some true) = 1 - z`) such that dishonest Alice cannot force `HEADS`
(`false`) with probability exceeding `z + ε` and dishonest Bob cannot force `TAILS` (`true`) with
probability exceeding `1 - z + ε` (`main.tex:255-261`). -/
theorem exists_unbalanced_wcf {z ε : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hε : 0 < ε) :
    ∃ P : CFProtocol,
      IsCFComplete z P ∧
      cfAliceCheatingProb P false ≤ z + ε ∧
      cfBobCheatingProb P true ≤ 1 - z + ε := by
  obtain ⟨k, _, T, hT_mono, hT_pos, iδ, i1, ix, iy, hiδ, hi1, hix, hiy, steps, hval, happ⟩ :=
    exists_epg hz0 hz1 hε
  let δ : ℝ := ε / (4 * ((steps.length + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hiδ_ne_i1 : iδ ≠ i1 := fun h => by
    have := hT_pos iδ; rw [h] at hi1; linarith
  have hi1_ge1 : 1 ≤ T i1 := by linarith [hT_pos iδ]
  obtain ⟨P, hcomp, hA, hB⟩ :=
    compile_epg_to_wcf hT_pos hz0 hz1 hδ hiδ_ne_i1 hi1_ge1 steps hval happ
  have hNδ : (steps.length : ℝ) * δ ≤ ε / 4 := by
    dsimp only [δ]
    have hpos : (0 : ℝ) < ((steps.length + 1 : ℕ) : ℝ) := by positivity
    have hle : (steps.length : ℝ) ≤ ((steps.length + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hdiv : (steps.length : ℝ) * (ε / (4 * ((steps.length + 1 : ℕ) : ℝ))) =
        ((steps.length : ℝ) / ((steps.length + 1 : ℕ) : ℝ)) * (ε / 4) := by
      field_simp [hpos.ne']
    rw [hdiv]
    have hfrac : (steps.length : ℝ) / ((steps.length + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hpos).mpr hle
    nlinarith
  exact ⟨P, hcomp, by linarith, by linarith⟩

/-- **Mochon Optimal Balanced Weak Coin Flipping**: specialization of `exists_unbalanced_wcf` at
`z = 1 / 2`. -/
theorem exists_balanced_wcf {ε : ℝ} (hε : 0 < ε) :
    ∃ P : CFProtocol,
      IsBalancedCFComplete P ∧
      cfAliceCheatingProb P false ≤ 1 / 2 + ε ∧
      cfBobCheatingProb P true ≤ 1 / 2 + ε := by
  obtain ⟨P, hcomp, hA, hB⟩ := exists_unbalanced_wcf (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) hε
  exact ⟨P, hcomp, hA, by linarith⟩

end

end Papers.arxiv_2507_04015
