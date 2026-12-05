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

public import Papers.arxiv_2507_04015.BalancingCompose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Branch Dishonest-Bob Bounds for `composeBalanceROT`

Proves the single-branch dishonest-Bob bounds (`bobBranchFalse_le` and `bobBranchTrue_le`) for
the balanced composition protocol `composeBalanceROT W P₁ P₂` (helper module for
`BalancingBob.lean`).

## Main results

* `bobBranchFalse_le`: dishonest-Bob bound on the `some false` (`P₁`) branch.
* `bobBranchTrue_le`: dishonest-Bob bound on the `some true` (`P₂`) branch.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Reusable Single-Branch Cheating-Bob Bound -/

/-- Regroup `((A × M) × (MSpec × M))` so `(A × M)` (Alice + active message) is on the left. -/
private def eAP (A M MSpec : Type) : ((A × M) × (MSpec × M)) ≃ (A × M) × (M × MSpec) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun q := ((q.1.1, q.2.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup `((A × M) × (MSpec × M))` so `(M × M)` (Alice's clean copy and message) is on the
left for swapping. -/
private def eSwap (A M MSpec : Type) : ((A × M) × (MSpec × M)) ≃ (M × M) × (A × MSpec) where
  toFun p := ((p.1.2, p.2.2), (p.1.1, p.2.1))
  invFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Regroup `(M × ((M × MSpec) × Anc))` so `((MSpec × M) × Anc)` is on the left and Alice's
swapped-in clean register `M` is spectator on the right. -/
private def eBSpec1 (M MSpec Anc : Type) :
    (M × ((M × MSpec) × Anc)) ≃ ((MSpec × M) × Anc) × M where
  toFun p := (((p.2.1.2, p.1), p.2.2), p.2.1.1)
  invFun q := (q.1.1.2, ((q.2, q.1.1.1), q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-branch cheating-Bob bound: running `pad` Bob-only rounds followed by `P`'s Alice
unitaries (with a clean-message swap at `j = 0`) starting from `P.initA ⊗ P.initM ⊗ χ₀` cannot
exceed `‖χ₀‖^2 * rotBobCheatingProb P`. -/
private theorem branch_bob_le {MSpec Anc : Type} [Fintype MSpec] [DecidableEq MSpec]
    [Fintype Anc] [DecidableEq Anc]
    (P : ROTProtocol) (pad : ℕ)
    (χ₀ : EuclideanSpace ℂ ((MSpec × P.M) × Anc))
    (uB : Fin (pad + P.rounds) → Matrix ((MSpec × P.M) × Anc) ((MSpec × P.M) × Anc) ℂ)
    (huB : ∀ r, uB r ∈ unitaryGroup ((MSpec × P.M) × Anc) ℂ)
    (measB : POVM Bool Anc) :
    let uA : Fin (pad + P.rounds) →
        Matrix ((P.A × P.M) × (MSpec × P.M)) ((P.A × P.M) × (MSpec × P.M)) ℂ :=
      fun r => if h : pad ≤ r.1 then
        let j : Fin P.rounds := ⟨r.1 - pad, by omega⟩
        let Uj := embedUnitary (eAP P.A P.M MSpec) (P.unitaryA j)
        if j.1 = 0 then Uj * embedUnitary (eSwap P.A P.M MSpec) (swapUnitary P.M) else Uj
      else 1
    let ψf := runRounds (pad + P.rounds) uA uB
      (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
        P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χ₀.ofLp p.2)
    (∑ a : Option Bool,
      jointProb (M := MSpec × P.M) (povmTensorId P.measA) measB ψf a (assertBit a)) ≤
      ‖χ₀‖ ^ 2 * rotBobCheatingProb P := by
  intro uA ψf
  -- First `pad` rounds leave `P.initA ⊗ P.initM` untouched and apply Bob unitaries to `χ₀`
  have hpad : ∀ (k : ℕ) (hk : k ≤ pad),
      ∃ χk : EuclideanSpace ℂ ((MSpec × P.M) × Anc),
        ‖χk‖ = ‖χ₀‖ ∧
        runRounds k (fun i => uA ⟨i.1, by omega⟩) (fun i => uB ⟨i.1, by omega⟩)
          (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
            P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χ₀.ofLp p.2) =
        WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χk.ofLp p.2 := by
    intro k
    induction k with
    | zero => intro _; exact ⟨χ₀, rfl, by rw [runRounds_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨χk, hnorm, hst⟩ := ih (by omega)
      refine ⟨applyMat (uB ⟨k, by omega⟩) χk, ?_, ?_⟩
      · rw [norm_applyMat (huB _), hnorm]
      · rw [runRounds_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hst]
        have huA_one : uA ⟨k, by omega⟩ = 1 := by
          dsimp only [uA]; simp [show ¬ pad ≤ k by omega]
        rw [huA_one, liftA_one, applyMat_one]
        ext ⟨⟨a, mA⟩, m, b'⟩
        rw [applyMat_liftB_apply]
        simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ms _ => Finset.sum_congr rfl fun mp _ =>
          Finset.sum_congr rfl fun b'' _ => by ring
  obtain ⟨χ_pre, hχ_norm, hχ_st⟩ := hpad pad le_rfl
  let uA_sub (j : Fin P.rounds) :
      Matrix ((P.A × P.M) × (MSpec × P.M)) ((P.A × P.M) × (MSpec × P.M)) ℂ :=
    let Uj := embedUnitary (eAP P.A P.M MSpec) (P.unitaryA j)
    if j.1 = 0 then Uj * embedUnitary (eSwap P.A P.M MSpec) (swapUnitary P.M) else Uj
  have hψf_eq : ψf =
      runRounds P.rounds uA_sub (fun j => uB ⟨pad + j.1, by omega⟩)
        (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χ_pre.ofLp p.2) := by
    dsimp only [ψf]
    rw [runRounds_add pad P.rounds uA uB, hχ_st]
    congr 1
    funext j
    dsimp only [uA, uA_sub]
    have hge : pad ≤ pad + j.1 := Nat.le_add_right pad j.1
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  by_cases h0 : ‖χ_pre‖ = 0
  · have hχ0 : χ_pre = 0 := norm_eq_zero.mp h0
    have hψ0 : ψf = 0 := by
      rw [hψf_eq]
      have hinit0 : (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χ_pre.ofLp p.2) = (0 : ℂ) •
          (WithLp.toLp 2 fun _ : (P.A × P.M) × ((MSpec × P.M) × Anc) => (0 : ℂ)) := by
        ext p; simp [hχ0]
      rw [hinit0, runRounds_smul, zero_smul]
    have hzero : ∀ a : Option Bool,
        jointProb (M := MSpec × P.M) (povmTensorId P.measA) measB ψf a (assertBit a) = 0 := by
      intro a; rw [hψ0, jointProb_eq_densityProb, POVM.densityProb]
      have : pureState (0 : EuclideanSpace ℂ ((P.A × P.M) × ((MSpec × P.M) × Anc))) = 0 := by
        ext i j; simp [pureState_apply]
      simp [this]
    simp [hzero, hχ_norm.symm.trans h0]
  · have hpos : 0 < ‖χ_pre‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let w : EuclideanSpace ℂ ((MSpec × P.M) × Anc) := ((‖χ_pre‖⁻¹ : ℝ) : ℂ) • χ_pre
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ h0]
    have hscale : (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * χ_pre.ofLp p.2) =
        (‖χ_pre‖ : ℂ) • (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * w.ofLp p.2) := by
      ext ⟨⟨a, mA⟩, m, b'⟩
      simp only [w, PiLp.smul_apply, smul_eq_mul]
      have hinv : (‖χ_pre‖ : ℂ) * ((‖χ_pre‖⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one]
      calc P.initA.ofLp a * P.initM.ofLp mA * χ_pre.ofLp (m, b')
          = 1 * (P.initA.ofLp a * P.initM.ofLp mA * χ_pre.ofLp (m, b')) := (one_mul _).symm
        _ = (‖χ_pre‖ : ℂ) * ((‖χ_pre‖⁻¹ : ℝ) : ℂ) *
              (P.initA.ofLp a * P.initM.ofLp mA * χ_pre.ofLp (m, b')) := by rw [hinv]
        _ = _ := by ring
    let ψ_unit := runRounds P.rounds uA_sub (fun j => uB ⟨pad + j.1, by omega⟩)
      (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
        P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * w.ofLp p.2)
    have hψf_scale : ψf = (‖χ_pre‖ : ℂ) • ψ_unit := by
      rw [hψf_eq, hscale, runRounds_smul]
    rw [hψf_scale]
    simp_rw [jointProb_smul]
    rw [← Finset.mul_sum, hχ_norm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases hR0 : P.rounds = 0
    · -- `P.rounds = 0`: Alice's `P.initA` is completely unentangled from Bob
      have hst_unit : ψ_unit = WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
          P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * w.ofLp p.2 := by
        dsimp only [ψ_unit]
        rw [runRounds_cast hR0, runRounds_zero]
      let qA (a : Option Bool) : ℝ := (P.measA.effect a * pureState P.initA).trace.re
      let qB (b : Bool) : ℝ :=
        (((1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) ⊗ₖ measB.effect b) * pureState w).trace.re
      have hnormM := sum_ofLp_mul_star_eq_one P.initM_norm
      have hj_fac : ∀ (a : Option Bool) (b : Bool),
          jointProb (M := MSpec × P.M) (povmTensorId P.measA) measB ψ_unit a b = qA a * qB b := by
        intro a b
        rw [jointProb_povmTensorId_eq_sum_re, hst_unit]
        have htr : (∑ a₁ : P.A, ∑ a₂ : P.A, ∑ mA : P.M, ∑ m : MSpec × P.M,
              ∑ b₁ : Anc, ∑ b₂ : Anc,
                P.measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
                  ((P.initA.ofLp a₂ * P.initM.ofLp mA * w.ofLp (m, b₂)) *
                    star (P.initA.ofLp a₁ * P.initM.ofLp mA * w.ofLp (m, b₁)))) =
            (P.measA.effect a * pureState P.initA).trace *
              (((1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) ⊗ₖ measB.effect b) *
                pureState w).trace := by
          have hfac : ∀ a₁ a₂ mA m b₁ b₂,
              P.measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
                ((P.initA.ofLp a₂ * P.initM.ofLp mA * w.ofLp (m, b₂)) *
                  star (P.initA.ofLp a₁ * P.initM.ofLp mA * w.ofLp (m, b₁))) =
              (P.measA.effect a a₁ a₂ * (P.initA.ofLp a₂ * star (P.initA.ofLp a₁))) *
                (P.initM.ofLp mA * star (P.initM.ofLp mA)) *
                (measB.effect b b₁ b₂ * (w.ofLp (m, b₂) * star (w.ofLp (m, b₁)))) := by
            intro a₁ a₂ mA m b₁ b₂; simp only [star_mul]; ring
          simp_rw [hfac, ← Finset.mul_sum]
          simp_rw [← Finset.sum_mul]
          simp_rw [← Finset.mul_sum, hnormM, mul_one]
          congr 1
          · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
          · symm
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              kroneckerMap_apply, Matrix.one_apply, pureState_apply]
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single m₁]
            · simp
            · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
        have hA_im : (P.measA.effect a * pureState P.initA).trace.im = 0 :=
          trace_mul_posSemidef_im_zero (P.measA.posSemidef a) (posSemidef_pureState P.initA)
        have hB_im : (((1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) ⊗ₖ measB.effect b) *
            pureState w).trace.im = 0 :=
          trace_mul_posSemidef_im_zero (PosSemidef.one.kronecker (measB.posSemidef b))
            (posSemidef_pureState w)
        rw [htr, Complex.mul_re, hA_im, hB_im]; ring
      have hqB_nn : ∀ b : Bool, 0 ≤ qB b := fun b =>
        trace_mul_posSemidef_re_nonneg_sdp (PosSemidef.one.kronecker (measB.posSemidef b))
          (posSemidef_pureState w)
      have hqB_sum : qB true + qB false = 1 := by
        dsimp only [qB]
        rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.kronecker_add]
        have hs : measB.effect true + measB.effect false = 1 := by
          have := measB.sum_effect; rwa [Fintype.sum_bool] at this
        rw [hs, one_kronecker_one, Matrix.one_mul, trace_pureState, hw_norm]; norm_num
      have hqA_bound : ∀ g₀ : Bool,
          (∑ a : Option Bool, if assertBit a = g₀ then qA a else 0) ≤ rotBobCheatingProb P := by
        intro g₀
        let S₀ := CheatingBob.honestWithPOVM P (POVM.const g₀)
        have hS₀ : rotBobSuccessProb P S₀ =
            ∑ a : Option Bool, if assertBit a = g₀ then qA a else 0 := by
          rw [rotBobSuccessProb_eq]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [P.bobCheatProb_honestWithPOVM, P.finalState_eq, P.initState_eq,
            runRounds_cast hR0, runRounds_zero]
          by_cases ha : assertBit a = g₀
          · simp only [ha, ↓reduceIte]
            have hsingle : jointProb (M := P.M) P.measA (POVM.const g₀)
                  (prodState P.initA (prodState P.initM P.initB)) a g₀ =
                ∑ b : Bool, jointProb (M := P.M) P.measA (POVM.const g₀)
                  (prodState P.initA (prodState P.initM P.initB)) a b := by
              symm
              rw [Finset.sum_eq_single g₀]
              · intro b _ hne
                rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
                simp [POVM.const, hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hsingle, sum_jointProb_right,
              partialTraceRight_pureState_prodState P.initA (prodState P.initM P.initB)
                (by rw [norm_prodState, P.initM_norm, P.initB_norm, mul_one])]
          · simp only [ha, ↓reduceIte]
            rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
            simp [POVM.const, ha]
        exact hS₀ ▸ rotBobSuccessProb_le_cheatingProb P S₀
      simp_rw [hj_fac]
      rw [Fintype.sum_option, Fintype.sum_bool]
      simp only [assertBit_some, assertBit_none]
      have htrue := hqA_bound true
      have hfalse := hqA_bound false
      rw [Fintype.sum_option, Fintype.sum_bool] at htrue hfalse
      simp only [assertBit_some, assertBit_none, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        add_zero,
        zero_add] at htrue hfalse
      by_cases hcmp : qA (some true) + qA (some false) ≤ qA none
      · calc qA none * qB true + (qA (some true) * qB false + qA (some false) * qB false)
            = qA none * qB true + (qA (some true) + qA (some false)) * qB false := by ring
          _ ≤ qA none * qB true + qA none * qB false := by nlinarith [hqB_nn false]
          _ = (qB true + qB false) * qA none := by ring
          _ = qA none := by rw [hqB_sum, one_mul]
          _ ≤ rotBobCheatingProb P := htrue
      · calc qA none * qB true + (qA (some true) * qB false + qA (some false) * qB false)
            = qA none * qB true + (qA (some true) + qA (some false)) * qB false := by ring
          _ ≤ (qA (some true) + qA (some false)) * qB true +
              (qA (some true) + qA (some false)) * qB false := by nlinarith [hqB_nn true]
          _ = (qB true + qB false) * (qA (some true) + qA (some false)) := by ring
          _ = qA (some true) + qA (some false) := by rw [hqB_sum, one_mul]
          _ ≤ rotBobCheatingProb P := hfalse
    · -- `P.rounds > 0`: Alice's clean-message swap at `j = 0` places `w` directly into `S₁.initB`!
      have hRpos : 0 < P.rounds := Nat.pos_of_ne_zero hR0
      let B₁' := (P.M × MSpec) × Anc
      let initB₁ : EuclideanSpace ℂ B₁' := WithLp.toLp 2 fun q => w.ofLp ((q.1.2, q.1.1), q.2)
      have hinitB₁_norm : ‖initB₁‖ = 1 := by
        let eW : B₁' ≃ ((MSpec × P.M) × Anc) :=
          { toFun := fun q => ((q.1.2, q.1.1), q.2)
            invFun := fun p => ((p.1.2, p.1.1), p.2)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hsq : ‖initB₁‖ ^ 2 = ‖w‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, initB₁]
          exact eW.sum_comp (fun x => ‖w.ofLp x‖ ^ 2)
        rw [hw_norm, one_pow] at hsq
        nlinarith [norm_nonneg initB₁]
      let uB₁ (j : Fin P.rounds) : Matrix (P.M × B₁') (P.M × B₁') ℂ :=
        embedUnitary (eBSpec1 P.M MSpec Anc) (uB ⟨pad + j.1, by omega⟩)
      have huB₁ : ∀ j, uB₁ j ∈ unitaryGroup (P.M × B₁') ℂ := fun j =>
        embedUnitary_mem_unitaryGroup _ (huB _)
      let S₁ : CheatingBob P Bool :=
        CheatingBob.ofFintype P B₁' initB₁ hinitB₁_norm uB₁ huB₁
          (povmIdTensor (Spec := P.M × MSpec) measB)
      let st₁ (k : ℕ) (hk : k ≤ P.rounds) : EuclideanSpace ℂ (P.A × (P.M × B₁')) :=
        runRounds k (fun j => P.unitaryA ⟨j.1, by omega⟩) (fun j => uB₁ ⟨j.1, by omega⟩)
          (prodState P.initA (prodState P.initM initB₁))
      let st₀ (k : ℕ) (hk : k ≤ P.rounds) :
          EuclideanSpace ℂ ((P.A × P.M) × ((MSpec × P.M) × Anc)) :=
        runRounds k (fun j => uA_sub ⟨j.1, by omega⟩) (fun j => uB ⟨pad + j.1, by omega⟩)
          (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
            P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * w.ofLp p.2)
      have hst_match : ∀ (k : ℕ) (hk : k ≤ P.rounds), 1 ≤ k →
          ∀ (a : P.A) (mA : P.M) (ms : MSpec) (m : P.M) (b' : Anc),
            (st₁ k hk).ofLp (a, (m, ((mA, ms), b'))) =
              (st₀ k hk).ofLp ((a, mA), ((ms, m), b')) := by
        intro k
        induction k with
        | zero => intro _ h1; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            intro a mA ms m b'
            dsimp only [st₁, st₀]
            rw [runRounds_succ, runRounds_zero, runRounds_succ, runRounds_zero]
            have h0eq : uA_sub ⟨0, by omega⟩ =
                embedUnitary (eAP P.A P.M MSpec) (P.unitaryA ⟨0, by omega⟩) *
                  embedUnitary (eSwap P.A P.M MSpec) (swapUnitary P.M) := by
              simp [uA_sub]
            simp only [Fin.val_last, h0eq, liftA_mul, applyMat_mul]
            have hswap_st : applyMat (liftA (embedUnitary (eSwap P.A P.M MSpec) (swapUnitary P.M)))
                (WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
                  P.initA.ofLp p.1.1 * P.initM.ofLp p.1.2 * w.ofLp p.2) =
                WithLp.toLp 2 fun p : (P.A × P.M) × ((MSpec × P.M) × Anc) =>
                  P.initA.ofLp p.1.1 * P.initM.ofLp p.2.1.2 * w.ofLp ((p.2.1.1, p.1.2), p.2.2) := by
              ext ⟨⟨a₀, mA₀⟩, ⟨ms₀, m₀⟩, b₀⟩
              rw [applyMat_liftA_embedUnitary]
              simp only [eSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
              rw [Finset.sum_eq_single m₀]
              · rw [Finset.sum_eq_single mA₀]
                · simp [swapUnitary_apply]
                · intro z _ hne; simp [swapUnitary_apply, Ne.symm hne]
                · intro hm; exact absurd (Finset.mem_univ _) hm
              · intro z _ hne
                exact Finset.sum_eq_zero fun _ _ => by simp [swapUnitary_apply, Ne.symm hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            rw [hswap_st, applyMat_liftB_embedUnitary, applyMat_liftB_apply]
            simp only [eBSpec1, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ms' _ => Finset.sum_congr rfl fun m' _ =>
              Finset.sum_congr rfl fun b'' _ => ?_
            congr 1
            rw [applyMat_liftA_apply, applyMat_liftA_embedUnitary]
            simp only [eAP, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type,
              prodState_apply, initB₁]
            refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun m'' _ => by ring
          · have hk1 : 1 ≤ k := by omega
            intro a mA ms m b'
            dsimp only [st₁, st₀]
            rw [runRounds_succ, runRounds_succ]
            simp only [Fin.val_castSucc, Fin.val_last]
            have hneq : uA_sub ⟨k, by omega⟩ =
                embedUnitary (eAP P.A P.M MSpec) (P.unitaryA ⟨k, by omega⟩) := by
              simp [uA_sub, hk0]
            rw [hneq, applyMat_liftB_embedUnitary, applyMat_liftB_apply]
            simp only [eBSpec1, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun ms' _ => Finset.sum_congr rfl fun m' _ =>
              Finset.sum_congr rfl fun b'' _ => ?_
            congr 1
            rw [applyMat_liftA_apply, applyMat_liftA_embedUnitary]
            simp only [eAP, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun m'' _ => ?_
            congr 1
            have hrec := ih (by omega) hk1 a'' mA ms' m'' b''
            dsimp only [st₁, st₀, uB₁, eBSpec1] at hrec
            exact hrec
      have hprob_eq : ∀ (a : Option Bool) (b : Bool),
          jointProb (M := MSpec × P.M) (povmTensorId P.measA) measB ψ_unit a b =
            P.bobCheatProb S₁ a b := by
        intro a b
        rw [P.bobCheatProb_ofFintype, jointProb_povmTensorId_eq_sum_re,
          jointProb_povmIdTensor_eq_sum_re]
        congr 1
        have hst1_eq : runRounds P.rounds P.unitaryA uB₁
            (prodState P.initA (prodState P.initM initB₁)) = st₁ P.rounds le_rfl := rfl
        have hst0_eq : ψ_unit = st₀ P.rounds le_rfl := rfl
        rw [hst1_eq, hst0_eq]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        let e3 : (P.M × MSpec × P.M) ≃ (P.M × P.M × MSpec) :=
          { toFun := fun ⟨mA, ms, m⟩ => ⟨m, mA, ms⟩
            invFun := fun ⟨m, mA, ms⟩ => ⟨mA, ms, m⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hrew := e3.symm.sum_comp (fun q : P.M × MSpec × P.M =>
          ∑ b₁ : Anc, ∑ b₂ : Anc, P.measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
            ((st₀ P.rounds le_rfl).ofLp ((a₂, q.1), ((q.2.1, q.2.2), b₂)) *
              star ((st₀ P.rounds le_rfl).ofLp ((a₁, q.1), ((q.2.1, q.2.2), b₁)))))
        simp only [Fintype.sum_prod_type, e3, Equiv.coe_fn_symm_mk] at hrew
        rw [← hrew]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun mA _ =>
          Finset.sum_congr rfl fun ms _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hst_match P.rounds le_rfl hRpos, hst_match P.rounds le_rfl hRpos]
      have hsum_eq : (∑ a : Option Bool,
            jointProb (M := MSpec × P.M) (povmTensorId P.measA) measB ψ_unit a (assertBit a)) =
          rotBobSuccessProb P S₁ := by
        rw [rotBobSuccessProb_eq]
        exact Finset.sum_congr rfl fun a _ => hprob_eq a (assertBit a)
      exact hsum_eq ▸ rotBobSuccessProb_le_cheatingProb P S₁

/-- Alice's sub-protocol register `(P₁.A × P₁.M) × (P₂.A × P₂.M)` on a fixed coin branch. -/
abbrev BobSubA (P₁ P₂ : ROTProtocol) := (P₁.A × P₁.M) × (P₂.A × P₂.M)

theorem sum_bobSubA {P₁ P₂ : ROTProtocol} {α : Type*} [AddCommMonoid α]
    (f : BobSubA P₁ P₂ → α) :
    (∑ p : BobSubA P₁ P₂, f p) =
      ∑ a₁ : P₁.A, ∑ m1A : P₁.M, ∑ a₂ : P₂.A, ∑ m2A : P₂.M, f ((a₁, m1A), (a₂, m2A)) := by
  simp only [BobSubA, Fintype.sum_prod_type]

/-- Equivalence exposing `(P₁.A × P₁.M)` on Alice's fixed-branch register `BobSubA × BalM`. -/
@[expose] def bobSliceEquiv1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BobSubA P₁ P₂ × BalM W P₁ P₂) ≃
      (P₁.A × P₁.M) × (P₁.M × ((P₂.A × P₂.M) × (W.M × P₂.M))) where
  toFun p := ((p.1.1.1, p.2.m1), (p.1.1.2, (p.1.2, (p.2.wM, p.2.m2))))
  invFun q := (((q.1.1, q.2.1), q.2.2.1), ⟨q.2.2.2.1, q.1.2, q.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem bobSliceEquiv1_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (p : BobSubA P₁ P₂ × BalM W P₁ P₂) :
    bobSliceEquiv1 W P₁ P₂ p = ((p.1.1.1, p.2.m1), (p.1.1.2, (p.1.2, (p.2.wM, p.2.m2)))) := rfl

theorem bobSliceEquiv1_symm_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (q) :
    (bobSliceEquiv1 W P₁ P₂).symm q =
      (((q.1.1, q.2.1), q.2.2.1), ⟨q.2.2.2.1, q.1.2, q.2.2.2.2⟩) := rfl

/-- Equivalence exposing `(m1A, m1)` for Alice's `P₁.M` refresh swap on `BobSubA × BalM`. -/
@[expose] def bobSliceSwap1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BobSubA P₁ P₂ × BalM W P₁ P₂) ≃
      (P₁.M × P₁.M) × (P₁.A × ((P₂.A × P₂.M) × (W.M × P₂.M))) where
  toFun p := ((p.1.1.2, p.2.m1), (p.1.1.1, (p.1.2, (p.2.wM, p.2.m2))))
  invFun q := (((q.2.1, q.1.1), q.2.2.1), ⟨q.2.2.2.1, q.1.2, q.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem bobSliceSwap1_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (p : BobSubA P₁ P₂ × BalM W P₁ P₂) :
    bobSliceSwap1 W P₁ P₂ p = ((p.1.1.2, p.2.m1), (p.1.1.1, (p.1.2, (p.2.wM, p.2.m2)))) := rfl

theorem bobSliceSwap1_symm_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (q) :
    (bobSliceSwap1 W P₁ P₂).symm q =
      (((q.2.1, q.1.1), q.2.2.1), ⟨q.2.2.2.1, q.1.2, q.2.2.2.2⟩) := rfl

/-- Equivalence exposing `(P₂.A × P₂.M)` on Alice's fixed-branch register `BobSubA × BalM`. -/
@[expose] def bobSliceEquiv2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BobSubA P₁ P₂ × BalM W P₁ P₂) ≃
      (P₂.A × P₂.M) × (P₂.M × ((P₁.A × P₁.M) × (W.M × P₁.M))) where
  toFun p := ((p.1.2.1, p.2.m2), (p.1.2.2, (p.1.1, (p.2.wM, p.2.m1))))
  invFun q := ((q.2.2.1, (q.1.1, q.2.1)), ⟨q.2.2.2.1, q.2.2.2.2, q.1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem bobSliceEquiv2_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (p : BobSubA P₁ P₂ × BalM W P₁ P₂) :
    bobSliceEquiv2 W P₁ P₂ p = ((p.1.2.1, p.2.m2), (p.1.2.2, (p.1.1, (p.2.wM, p.2.m1)))) := rfl

theorem bobSliceEquiv2_symm_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (q) :
    (bobSliceEquiv2 W P₁ P₂).symm q =
      ((q.2.2.1, (q.1.1, q.2.1)), ⟨q.2.2.2.1, q.2.2.2.2, q.1.2⟩) := rfl

/-- Equivalence exposing `(m2A, m2)` for Alice's `P₂.M` refresh swap on `BobSubA × BalM`. -/
@[expose] def bobSliceSwap2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BobSubA P₁ P₂ × BalM W P₁ P₂) ≃
      (P₂.M × P₂.M) × (P₂.A × ((P₁.A × P₁.M) × (W.M × P₁.M))) where
  toFun p := ((p.1.2.2, p.2.m2), (p.1.2.1, (p.1.1, (p.2.wM, p.2.m1))))
  invFun q := ((q.2.2.1, (q.2.1, q.1.1)), ⟨q.2.2.2.1, q.2.2.2.2, q.1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem bobSliceSwap2_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (p : BobSubA P₁ P₂ × BalM W P₁ P₂) :
    bobSliceSwap2 W P₁ P₂ p = ((p.1.2.2, p.2.m2), (p.1.2.1, (p.1.1, (p.2.wM, p.2.m1)))) := rfl

theorem bobSliceSwap2_symm_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (q) :
    (bobSliceSwap2 W P₁ P₂).symm q =
      ((q.2.2.1, (q.2.1, q.1.1)), ⟨q.2.2.2.1, q.2.2.2.2, q.1.2⟩) := rfl

/-- Alice's round unitary restricted to a fixed coin-outcome branch `ca : Option Bool`. -/
@[expose] noncomputable def bobSliceA (W : CFProtocol) (P₁ P₂ : ROTProtocol) (ca : Option Bool)
    (t : Fin (max P₁.rounds P₂.rounds)) :
    Matrix (BobSubA P₁ P₂ × BalM W P₁ P₂) (BobSubA P₁ P₂ × BalM W P₁ P₂) ℂ :=
  let r := W.rounds + 1 + t.1
  match ca with
  | some false =>
      if h1 : balStart1 W P₁ P₂ ≤ r then
        let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂,
          by dsimp only [balStart1_eq, r] at h1 ⊢; omega⟩
        let Uj := @embedUnitary _ _ _ (Classical.decEq _) (bobSliceEquiv1 W P₁ P₂) (P₁.unitaryA j)
        if j.1 = 0 then
          Uj * @embedUnitary _ _ _ (Classical.decEq _) (bobSliceSwap1 W P₁ P₂) (swapUnitary P₁.M)
        else Uj
      else 1
  | some true =>
      if h2 : balStart2 W P₁ P₂ ≤ r then
        let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂,
          by dsimp only [balStart2_eq, r] at h2 ⊢; omega⟩
        let Uk := @embedUnitary _ _ _ (Classical.decEq _) (bobSliceEquiv2 W P₁ P₂) (P₂.unitaryA k)
        if k.1 = 0 then
          Uk * @embedUnitary _ _ _ (Classical.decEq _) (bobSliceSwap2 W P₁ P₂) (swapUnitary P₂.M)
        else Uk
      else 1
  | none => 1

/-- Branch state evolved for `t ≤ max P₁.rounds P₂.rounds` sub-protocol rounds from Bob's branch
state `χ`. -/
@[expose] noncomputable def bobBranchState (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (χ : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc))
    (uB_sub : Fin (max P₁.rounds P₂.rounds) →
      Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ)
    (ca : Option Bool) (t : ℕ) (ht : t ≤ max P₁.rounds P₂.rounds) :
    EuclideanSpace ℂ (BobSubA P₁ P₂ × (BalM W P₁ P₂ × Anc)) :=
  runRounds t
    (fun j => bobSliceA W P₁ P₂ ca ⟨j.1, by omega⟩)
    (fun j => uB_sub ⟨j.1, by omega⟩)
    (WithLp.toLp 2 fun p : BobSubA P₁ P₂ × (BalM W P₁ P₂ × Anc) =>
      χ.ofLp p.2 *
        P₁.initA.ofLp p.1.1.1 * P₂.initA.ofLp p.1.2.1 *
        P₁.initM.ofLp p.1.1.2 * P₂.initM.ofLp p.1.2.2)

theorem bobSliceA_some_false (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (t : Fin (max P₁.rounds P₂.rounds)) :
    bobSliceA W P₁ P₂ (some false) t =
      let r := W.rounds + 1 + t.1
      if h1 : balStart1 W P₁ P₂ ≤ r then
        let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂,
          by rw [balStart1_eq] at h1 ⊢; omega⟩
        let Uj := @embedUnitary _ _ _ (Classical.decEq _) (bobSliceEquiv1 W P₁ P₂) (P₁.unitaryA j)
        if j.1 = 0 then
          Uj * @embedUnitary _ _ _ (Classical.decEq _) (bobSliceSwap1 W P₁ P₂) (swapUnitary P₁.M)
        else Uj
      else 1 := rfl

theorem bobSliceA_some_true (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (t : Fin (max P₁.rounds P₂.rounds)) :
    bobSliceA W P₁ P₂ (some true) t =
      let r := W.rounds + 1 + t.1
      if h2 : balStart2 W P₁ P₂ ≤ r then
        let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂,
          by rw [balStart2_eq] at h2 ⊢; omega⟩
        let Uk := @embedUnitary _ _ _ (Classical.decEq _) (bobSliceEquiv2 W P₁ P₂) (P₂.unitaryA k)
        if k.1 = 0 then
          Uk * @embedUnitary _ _ _ (Classical.decEq _) (bobSliceSwap2 W P₁ P₂) (swapUnitary P₂.M)
        else Uk
      else 1 := rfl

theorem bobSliceA_none (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (t : Fin (max P₁.rounds P₂.rounds)) :
    bobSliceA W P₁ P₂ none t = 1 := rfl

theorem bobBranchState_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (χ : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc))
    (uB_sub : Fin (max P₁.rounds P₂.rounds) →
      Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ)
    (ca : Option Bool) (t : ℕ) (ht : t ≤ max P₁.rounds P₂.rounds) :
    bobBranchState W P₁ P₂ χ uB_sub ca t ht =
      runRounds t
        (fun j => bobSliceA W P₁ P₂ ca ⟨j.1, by omega⟩)
        (fun j => uB_sub ⟨j.1, by omega⟩)
        (WithLp.toLp 2 fun p : BobSubA P₁ P₂ × (BalM W P₁ P₂ × Anc) =>
          χ.ofLp p.2 *
            P₁.initA.ofLp p.1.1.1 * P₂.initA.ofLp p.1.2.1 *
            P₁.initM.ofLp p.1.1.2 * P₂.initM.ofLp p.1.2.2) := rfl

/-- Dishonest-Bob bound on the `some false` branch (`P₁` executed). -/
theorem bobBranchFalse_le (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (χ : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc))
    (uB_sub : Fin (max P₁.rounds P₂.rounds) →
      Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ)
    (huB_sub : ∀ j, uB_sub j ∈ unitaryGroup (BalM W P₁ P₂ × Anc) ℂ)
    (measB : POVM Bool Anc) :
    (∑ a : Option Bool,
      (∑ a₁₁ : P₁.A, ∑ a₁₂ : P₁.A, ∑ m1A : P₁.M, ∑ a₂ : P₂.A, ∑ m2A : P₂.M,
        ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
          P₁.measA.effect a a₁₁ a₁₂ * measB.effect (assertBit a) b₁ b₂ *
            ((bobBranchState W P₁ P₂ χ uB_sub (some false) (max P₁.rounds P₂.rounds) le_rfl).ofLp
                (((a₁₂, m1A), (a₂, m2A)), m, b₂) *
              star ((bobBranchState W P₁ P₂ χ uB_sub (some false) (max P₁.rounds P₂.rounds)
                le_rfl).ofLp (((a₁₁, m1A), (a₂, m2A)), m, b₁)))).re) ≤
      ‖χ‖ ^ 2 * rotBobCheatingProb P₁ := by
  let R_sub := max P₁.rounds P₂.rounds
  let pad₁ := R_sub - P₁.rounds
  have hR₁ : pad₁ + P₁.rounds = R_sub := by dsimp only [pad₁, R_sub]; omega
  let eM₁ : BalM W P₁ P₂ ≃ (W.M × P₂.M) × P₁.M :=
    { toFun := fun m => ((m.wM, m.m2), m.m1)
      invFun := fun q => ⟨q.1.1, q.2, q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eMB₁ : (BalM W P₁ P₂ × Anc) ≃ (((W.M × P₂.M) × P₁.M) × Anc) :=
    eM₁.prodCongr (Equiv.refl Anc)
  let χ₀ : EuclideanSpace ℂ (((W.M × P₂.M) × P₁.M) × Anc) :=
    WithLp.toLp 2 fun x => χ.ofLp (eMB₁.symm x)
  have hχ₀_norm : ‖χ₀‖ ^ 2 = ‖χ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, χ₀]
    exact eMB₁.symm.sum_comp (fun x => ‖χ.ofLp x‖ ^ 2)
  let uB₁ (j : Fin (pad₁ + P₁.rounds)) :
      Matrix (((W.M × P₂.M) × P₁.M) × Anc) (((W.M × P₂.M) × P₁.M) × Anc) ℂ :=
    (uB_sub ⟨j.1, by omega⟩).reindex eMB₁ eMB₁
  have huB₁ : ∀ j, uB₁ j ∈ unitaryGroup (((W.M × P₂.M) × P₁.M) × Anc) ℂ :=
    fun j => reindex_mem_unitaryGroup _ (huB_sub _)
  let uA₁ (j : Fin (pad₁ + P₁.rounds)) :
      Matrix ((P₁.A × P₁.M) × ((W.M × P₂.M) × P₁.M))
        ((P₁.A × P₁.M) × ((W.M × P₂.M) × P₁.M)) ℂ :=
    if h : pad₁ ≤ j.1 then
      let i : Fin P₁.rounds := ⟨j.1 - pad₁, by omega⟩
      let Ui := embedUnitary (eAP P₁.A P₁.M (W.M × P₂.M)) (P₁.unitaryA i)
      if i.1 = 0 then Ui * embedUnitary (eSwap P₁.A P₁.M (W.M × P₂.M)) (swapUnitary P₁.M)
      else Ui
    else 1
  let ψ₁_st (t : ℕ) (ht : t ≤ pad₁ + P₁.rounds) :=
    runRounds t (fun j => uA₁ ⟨j.1, by omega⟩) (fun j => uB₁ ⟨j.1, by omega⟩)
      (WithLp.toLp 2 fun p : (P₁.A × P₁.M) × (((W.M × P₂.M) × P₁.M) × Anc) =>
        P₁.initA.ofLp p.1.1 * P₁.initM.ofLp p.1.2 * χ₀.ofLp p.2)
  have hmatch₁ : ∀ (t : ℕ) (ht : t ≤ R_sub) (a₁ : P₁.A) (m1A : P₁.M)
      (a₂ : P₂.A) (m2A : P₂.M) (m : BalM W P₁ P₂) (b' : Anc),
      (bobBranchState W P₁ P₂ χ uB_sub (some false) t ht).ofLp (((a₁, m1A), (a₂, m2A)), m, b') =
        (ψ₁_st t (by omega)).ofLp ((a₁, m1A), (eM₁ m, b')) *
          P₂.initA.ofLp a₂ * P₂.initM.ofLp m2A := by
    intro t
    induction t with
    | zero =>
      intro ht a₁ m1A a₂ m2A m b'
      dsimp only [bobBranchState, ψ₁_st]
      rw [runRounds_zero, runRounds_zero]
      simp only [χ₀, eMB₁, eM₁, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
        Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply]
      ring
    | succ t ih =>
      intro ht a₁ m1A a₂ m2A m b'
      dsimp only [bobBranchState, ψ₁_st]
      rw [runRounds_succ, runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [applyMat_liftB_apply, applyMat_liftB_apply]
      simp_rw [Finset.sum_mul]
      rw [← eM₁.sum_comp]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b'' _ => ?_
      simp only [uB₁, reindex_apply, submatrix_apply, eMB₁, Equiv.prodCongr_symm,
        Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
        Prod.map_apply]
      have hstepA :
          (applyMat (liftA (bobSliceA W P₁ P₂ (some false) ⟨t, by omega⟩))
            (bobBranchState W P₁ P₂ χ uB_sub (some false) t (by omega))).ofLp
              (((a₁, m1A), (a₂, m2A)), m', b'') =
          (applyMat (liftA (uA₁ ⟨t, by omega⟩)) (ψ₁_st t (by omega))).ofLp
            ((a₁, m1A), (eM₁ m', b'')) * P₂.initA.ofLp a₂ * P₂.initM.ofLp m2A := by
        dsimp only [bobSliceA, uA₁]
        by_cases h1 : pad₁ ≤ t
        · have h1' : balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart1_eq, pad₁, R_sub] at h1 ⊢; omega
          have hval_eq : W.rounds + 1 + t - balStart1 W P₁ P₂ = t - pad₁ := by
            dsimp only [balStart1_eq, pad₁, R_sub]; omega
          simp only [h1, h1', hval_eq, ↓reduceDIte]
          split_ifs with h0
          · rw [liftA_mul, applyMat_mul, liftA_mul, applyMat_mul,
              @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
              applyMat_liftA_embedUnitary]
            simp only [bobSliceEquiv1, eAP, eM₁, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun m₁' _ => ?_
            have hsw :
                (applyMat (liftA (@embedUnitary _ _ _ (Classical.decEq _)
                    (bobSliceSwap1 W P₁ P₂) (swapUnitary P₁.M)))
                  (bobBranchState W P₁ P₂ χ uB_sub (some false) t (by omega))).ofLp
                  (((a₁', m1A), (a₂, m2A)), ⟨m'.wM, m₁', m'.m2⟩, b'') =
                (applyMat (liftA (embedUnitary (eSwap P₁.A P₁.M (W.M × P₂.M)) (swapUnitary P₁.M)))
                  (ψ₁_st t (by omega))).ofLp
                  ((a₁', m1A), (((m'.wM, m'.m2), m₁'), b'')) *
                    P₂.initA.ofLp a₂ * P₂.initM.ofLp m2A := by
              rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
                applyMat_liftA_embedUnitary]
              simp only [bobSliceSwap1, eSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m1A' _ => Finset.sum_congr rfl fun m₁'' _ => ?_
              rw [ih (by omega)]; simp only [eM₁, Equiv.coe_fn_mk]; ring
            rw [hsw]; ring
          · rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
              applyMat_liftA_embedUnitary]
            simp only [bobSliceEquiv1, eAP, eM₁, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁' _ => Finset.sum_congr rfl fun m₁' _ => ?_
            rw [ih (by omega)]; simp only [eM₁, Equiv.coe_fn_mk]; ring
        · have h1' : ¬ balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart1_eq, pad₁, R_sub] at h1 ⊢; omega
          simp only [h1, h1', ↓reduceDIte, liftA_one, applyMat_one]
          exact ih (by omega) a₁ m1A a₂ m2A m' b''
      exact (congrArg (uB_sub ⟨t, by omega⟩ (m, b') (m', b'') * ·) hstepA).trans
        ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm))
  have hbr_eq : ∀ (a : Option Bool) (b : Bool),
      (∑ a₁₁ : P₁.A, ∑ a₁₂ : P₁.A, ∑ m1A : P₁.M, ∑ a₂ : P₂.A, ∑ m2A : P₂.M,
        ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
          P₁.measA.effect a a₁₁ a₁₂ * measB.effect b b₁ b₂ *
            ((bobBranchState W P₁ P₂ χ uB_sub (some false) R_sub le_rfl).ofLp
                (((a₁₂, m1A), (a₂, m2A)), m, b₂) *
              star ((bobBranchState W P₁ P₂ χ uB_sub (some false) R_sub le_rfl).ofLp
                (((a₁₁, m1A), (a₂, m2A)), m, b₁)))).re =
        jointProb (M := (W.M × P₂.M) × P₁.M) (povmTensorId P₁.measA) measB
          (ψ₁_st (pad₁ + P₁.rounds) le_rfl) a b := by
    intro a b
    rw [jointProb_povmTensorId_eq_sum_re]
    congr 1
    have hnormA2 := sum_ofLp_mul_star_eq_one P₂.initA_norm
    have hnormM2 := sum_ofLp_mul_star_eq_one P₂.initM_norm
    have heq_st : ψ₁_st R_sub (by omega) = ψ₁_st (pad₁ + P₁.rounds) le_rfl := by
      dsimp only [ψ₁_st]; rw [runRounds_cast hR₁.symm]; rfl
    refine Finset.sum_congr rfl fun a₁₁ _ => Finset.sum_congr rfl fun a₁₂ _ =>
      Finset.sum_congr rfl fun m1A _ => ?_
    have hfac : ∀ a₂ m2A m b₁ b₂,
        P₁.measA.effect a a₁₁ a₁₂ * measB.effect b b₁ b₂ *
          ((bobBranchState W P₁ P₂ χ uB_sub (some false) R_sub le_rfl).ofLp
              (((a₁₂, m1A), (a₂, m2A)), m, b₂) *
            star ((bobBranchState W P₁ P₂ χ uB_sub (some false) R_sub le_rfl).ofLp
              (((a₁₁, m1A), (a₂, m2A)), m, b₁))) =
        (P₂.initA.ofLp a₂ * star (P₂.initA.ofLp a₂)) *
          (P₂.initM.ofLp m2A * star (P₂.initM.ofLp m2A)) *
          (P₁.measA.effect a a₁₁ a₁₂ * measB.effect b b₁ b₂ *
            ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp ((a₁₂, m1A), (eM₁ m, b₂)) *
              star ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp ((a₁₁, m1A), (eM₁ m, b₁))))) := by
      intro a₂ m2A m b₁ b₂
      rw [hmatch₁ R_sub le_rfl, hmatch₁ R_sub le_rfl, heq_st, star_mul, star_mul]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, hnormM2, mul_one, hnormA2, one_mul]
    exact eM₁.sum_comp (fun x => ∑ b₁ : Anc, ∑ b₂ : Anc,
      P₁.measA.effect a a₁₁ a₁₂ * measB.effect b b₁ b₂ *
        ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp ((a₁₂, m1A), (x, b₂)) *
          star ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp ((a₁₁, m1A), (x, b₁)))))
  rw [Finset.sum_congr rfl fun a _ => hbr_eq a (assertBit a)]
  rw [← hχ₀_norm]
  exact branch_bob_le P₁ pad₁ χ₀ uB₁ huB₁ measB

/-- Dishonest-Bob bound on the `some true` branch (`P₂` executed). -/
theorem bobBranchTrue_le (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    {Anc : Type} [Fintype Anc] [DecidableEq Anc]
    (χ : EuclideanSpace ℂ (BalM W P₁ P₂ × Anc))
    (uB_sub : Fin (max P₁.rounds P₂.rounds) →
      Matrix (BalM W P₁ P₂ × Anc) (BalM W P₁ P₂ × Anc) ℂ)
    (huB_sub : ∀ j, uB_sub j ∈ unitaryGroup (BalM W P₁ P₂ × Anc) ℂ)
    (measB : POVM Bool Anc) :
    (∑ a : Option Bool,
      (∑ a₁ : P₁.A, ∑ m1A : P₁.M, ∑ a₂₁ : P₂.A, ∑ a₂₂ : P₂.A, ∑ m2A : P₂.M,
        ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
          P₂.measA.effect a a₂₁ a₂₂ * measB.effect (assertBit a) b₁ b₂ *
            ((bobBranchState W P₁ P₂ χ uB_sub (some true) (max P₁.rounds P₂.rounds) le_rfl).ofLp
                (((a₁, m1A), (a₂₂, m2A)), m, b₂) *
              star ((bobBranchState W P₁ P₂ χ uB_sub (some true) (max P₁.rounds P₂.rounds)
                le_rfl).ofLp (((a₁, m1A), (a₂₁, m2A)), m, b₁)))).re) ≤
      ‖χ‖ ^ 2 * rotBobCheatingProb P₂ := by
  let R_sub := max P₁.rounds P₂.rounds
  let pad₂ := R_sub - P₂.rounds
  have hR₂ : pad₂ + P₂.rounds = R_sub := by dsimp only [pad₂, R_sub]; omega
  let eM₂ : BalM W P₁ P₂ ≃ (W.M × P₁.M) × P₂.M :=
    { toFun := fun m => ((m.wM, m.m1), m.m2)
      invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eMB₂ : (BalM W P₁ P₂ × Anc) ≃ (((W.M × P₁.M) × P₂.M) × Anc) :=
    eM₂.prodCongr (Equiv.refl Anc)
  let χ₀ : EuclideanSpace ℂ (((W.M × P₁.M) × P₂.M) × Anc) :=
    WithLp.toLp 2 fun x => χ.ofLp (eMB₂.symm x)
  have hχ₀_norm : ‖χ₀‖ ^ 2 = ‖χ‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, χ₀]
    exact eMB₂.symm.sum_comp (fun x => ‖χ.ofLp x‖ ^ 2)
  let uB₂ (j : Fin (pad₂ + P₂.rounds)) :
      Matrix (((W.M × P₁.M) × P₂.M) × Anc) (((W.M × P₁.M) × P₂.M) × Anc) ℂ :=
    (uB_sub ⟨j.1, by omega⟩).reindex eMB₂ eMB₂
  have huB₂ : ∀ j, uB₂ j ∈ unitaryGroup (((W.M × P₁.M) × P₂.M) × Anc) ℂ :=
    fun j => reindex_mem_unitaryGroup _ (huB_sub _)
  let uA₂ (j : Fin (pad₂ + P₂.rounds)) :
      Matrix ((P₂.A × P₂.M) × ((W.M × P₁.M) × P₂.M))
        ((P₂.A × P₂.M) × ((W.M × P₁.M) × P₂.M)) ℂ :=
    if h : pad₂ ≤ j.1 then
      let k : Fin P₂.rounds := ⟨j.1 - pad₂, by omega⟩
      let Uk := embedUnitary (eAP P₂.A P₂.M (W.M × P₁.M)) (P₂.unitaryA k)
      if k.1 = 0 then Uk * embedUnitary (eSwap P₂.A P₂.M (W.M × P₁.M)) (swapUnitary P₂.M)
      else Uk
    else 1
  let ψ₂_st (t : ℕ) (ht : t ≤ pad₂ + P₂.rounds) :=
    runRounds t (fun j => uA₂ ⟨j.1, by omega⟩) (fun j => uB₂ ⟨j.1, by omega⟩)
      (WithLp.toLp 2 fun p : (P₂.A × P₂.M) × (((W.M × P₁.M) × P₂.M) × Anc) =>
        P₂.initA.ofLp p.1.1 * P₂.initM.ofLp p.1.2 * χ₀.ofLp p.2)
  have hmatch₂ : ∀ (t : ℕ) (ht : t ≤ R_sub) (a₁ : P₁.A) (m1A : P₁.M)
      (a₂ : P₂.A) (m2A : P₂.M) (m : BalM W P₁ P₂) (b' : Anc),
      (bobBranchState W P₁ P₂ χ uB_sub (some true) t ht).ofLp (((a₁, m1A), (a₂, m2A)), m, b') =
        (ψ₂_st t (by omega)).ofLp ((a₂, m2A), (eM₂ m, b')) *
          P₁.initA.ofLp a₁ * P₁.initM.ofLp m1A := by
    intro t
    induction t with
    | zero =>
      intro ht a₁ m1A a₂ m2A m b'
      dsimp only [bobBranchState, ψ₂_st]
      rw [runRounds_zero, runRounds_zero]
      simp only [χ₀, eMB₂, eM₂, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
        Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply]
      ring
    | succ t ih =>
      intro ht a₁ m1A a₂ m2A m b'
      dsimp only [bobBranchState, ψ₂_st]
      rw [runRounds_succ, runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [applyMat_liftB_apply, applyMat_liftB_apply]
      simp_rw [Finset.sum_mul]
      rw [← eM₂.sum_comp]
      refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun b'' _ => ?_
      simp only [uB₂, reindex_apply, submatrix_apply, eMB₂, Equiv.prodCongr_symm,
        Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
        Prod.map_apply]
      have hstepA :
          (applyMat (liftA (bobSliceA W P₁ P₂ (some true) ⟨t, by omega⟩))
            (bobBranchState W P₁ P₂ χ uB_sub (some true) t (by omega))).ofLp
              (((a₁, m1A), (a₂, m2A)), m', b'') =
          (applyMat (liftA (uA₂ ⟨t, by omega⟩)) (ψ₂_st t (by omega))).ofLp
            ((a₂, m2A), (eM₂ m', b'')) * P₁.initA.ofLp a₁ * P₁.initM.ofLp m1A := by
        dsimp only [bobSliceA, uA₂]
        by_cases h2 : pad₂ ≤ t
        · have h2' : balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart2_eq, pad₂, R_sub] at h2 ⊢; omega
          have hval_eq : W.rounds + 1 + t - balStart2 W P₁ P₂ = t - pad₂ := by
            dsimp only [balStart2_eq, pad₂, R_sub]; omega
          simp only [h2, h2', hval_eq, ↓reduceDIte]
          split_ifs with h0
          · rw [liftA_mul, applyMat_mul, liftA_mul, applyMat_mul,
              @applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
              applyMat_liftA_embedUnitary]
            simp only [bobSliceEquiv2, eAP, eM₂, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₂' _ => Finset.sum_congr rfl fun m₂' _ => ?_
            have hsw :
                (applyMat (liftA (@embedUnitary _ _ _ (Classical.decEq _)
                    (bobSliceSwap2 W P₁ P₂) (swapUnitary P₂.M)))
                  (bobBranchState W P₁ P₂ χ uB_sub (some true) t (by omega))).ofLp
                  (((a₁, m1A), (a₂', m2A)), ⟨m'.wM, m'.m1, m₂'⟩, b'') =
                (applyMat (liftA (embedUnitary (eSwap P₂.A P₂.M (W.M × P₁.M)) (swapUnitary P₂.M)))
                  (ψ₂_st t (by omega))).ofLp
                  ((a₂', m2A), (((m'.wM, m'.m1), m₂'), b'')) *
                    P₁.initA.ofLp a₁ * P₁.initM.ofLp m1A := by
              rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
                applyMat_liftA_embedUnitary]
              simp only [bobSliceSwap2, eSwap, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
                Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m2A' _ => Finset.sum_congr rfl fun m₂'' _ => ?_
              rw [ih (by omega)]; simp only [eM₂, Equiv.coe_fn_mk]; ring
            rw [hsw]; ring
          · rw [@applyMat_liftA_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
              applyMat_liftA_embedUnitary]
            simp only [bobSliceEquiv2, eAP, eM₂, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type]
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₂' _ => Finset.sum_congr rfl fun m₂' _ => ?_
            rw [ih (by omega)]; simp only [eM₂, Equiv.coe_fn_mk]; ring
        · have h2' : ¬ balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart2_eq, pad₂, R_sub] at h2 ⊢; omega
          simp only [h2, h2', ↓reduceDIte, liftA_one, applyMat_one]
          exact ih (by omega) a₁ m1A a₂ m2A m' b''
      exact (congrArg (uB_sub ⟨t, by omega⟩ (m, b') (m', b'') * ·) hstepA).trans
        ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (mul_assoc _ _ _).symm))
  have hbr_eq : ∀ (a : Option Bool) (b : Bool),
      (∑ a₁ : P₁.A, ∑ m1A : P₁.M, ∑ a₂₁ : P₂.A, ∑ a₂₂ : P₂.A, ∑ m2A : P₂.M,
        ∑ m : BalM W P₁ P₂, ∑ b₁ : Anc, ∑ b₂ : Anc,
          P₂.measA.effect a a₂₁ a₂₂ * measB.effect b b₁ b₂ *
            ((bobBranchState W P₁ P₂ χ uB_sub (some true) R_sub le_rfl).ofLp
                (((a₁, m1A), (a₂₂, m2A)), m, b₂) *
              star ((bobBranchState W P₁ P₂ χ uB_sub (some true) R_sub le_rfl).ofLp
                (((a₁, m1A), (a₂₁, m2A)), m, b₁)))).re =
        jointProb (M := (W.M × P₁.M) × P₂.M) (povmTensorId P₂.measA) measB
          (ψ₂_st (pad₂ + P₂.rounds) le_rfl) a b := by
    intro a b
    rw [jointProb_povmTensorId_eq_sum_re]
    congr 1
    have hnormA1 := sum_ofLp_mul_star_eq_one P₁.initA_norm
    have hnormM1 := sum_ofLp_mul_star_eq_one P₁.initM_norm
    have heq_st : ψ₂_st R_sub (by omega) = ψ₂_st (pad₂ + P₂.rounds) le_rfl := by
      dsimp only [ψ₂_st]; rw [runRounds_cast hR₂.symm]; rfl
    have hfac : ∀ a₁ m1A a₂₁ a₂₂ m2A m b₁ b₂,
        P₂.measA.effect a a₂₁ a₂₂ * measB.effect b b₁ b₂ *
          ((bobBranchState W P₁ P₂ χ uB_sub (some true) R_sub le_rfl).ofLp
              (((a₁, m1A), (a₂₂, m2A)), m, b₂) *
            star ((bobBranchState W P₁ P₂ χ uB_sub (some true) R_sub le_rfl).ofLp
              (((a₁, m1A), (a₂₁, m2A)), m, b₁))) =
        (P₁.initA.ofLp a₁ * star (P₁.initA.ofLp a₁)) *
          (P₁.initM.ofLp m1A * star (P₁.initM.ofLp m1A)) *
          (P₂.measA.effect a a₂₁ a₂₂ * measB.effect b b₁ b₂ *
            ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp ((a₂₂, m2A), (eM₂ m, b₂)) *
              star ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp ((a₂₁, m2A), (eM₂ m, b₁))))) := by
      intro a₁ m1A a₂₁ a₂₂ m2A m b₁ b₂
      rw [hmatch₂ R_sub le_rfl, hmatch₂ R_sub le_rfl, heq_st, star_mul, star_mul]; ring
    simp_rw [hfac, ← Finset.mul_sum]
    simp_rw [← Finset.sum_mul]
    simp_rw [← Finset.mul_sum, hnormM1, mul_one, hnormA1, one_mul]
    refine Finset.sum_congr rfl fun a₂₁ _ => Finset.sum_congr rfl fun a₂₂ _ =>
      Finset.sum_congr rfl fun m2A _ => eM₂.sum_comp (fun x => ∑ b₁ : Anc, ∑ b₂ : Anc,
        P₂.measA.effect a a₂₁ a₂₂ * measB.effect b b₁ b₂ *
          ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp ((a₂₂, m2A), (x, b₂)) *
            star ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp ((a₂₁, m2A), (x, b₁)))))
  rw [Finset.sum_congr rfl fun a _ => hbr_eq a (assertBit a)]
  rw [← hχ₀_norm]
  exact branch_bob_le P₂ pad₂ χ₀ uB₂ huB₂ measB

end Papers.arxiv_2507_04015
