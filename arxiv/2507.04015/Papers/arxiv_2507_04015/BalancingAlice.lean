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
# Dishonest-Alice Security of the Balanced Composition Protocol (`composeBalanceROT`)

Proves the dishonest-Alice upper bound for `composeBalanceROT W P₁ P₂` (part of Lemma 1.2,
`lemma:balancing`, `main.tex:235-265`): assuming `P₂` is complete and `P_A^*(P₂) ≤ P_A^*(P₁)`,
`P_A^*(composeBalanceROT W P₁ P₂) ≤ P_{A,0}(W) P_A^*(P₁) + (1 - P_{A,0}(W)) P_A^*(P₂)`.

## Main results

* `composeBalanceROT_aliceCheatingProb_le`: dishonest-Alice upper bound on `composeBalanceROT`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Reusable Single-Branch Cheating-Alice Bound -/

/-- Equivalence moving a spectator message register `MSpec` to the right of `(P.M × P.B)`. -/
private def eBSpec (MSpec B M : Type) : ((MSpec × M) × B) ≃ (M × B) × MSpec where
  toFun p := ((p.1.2, p.2), p.1.1)
  invFun q := ((q.2, q.1.1), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence regrouping `(Anc × (MSpec × M))` as `((Anc × MSpec) × M)`. -/
private def eASpec (Anc MSpec M : Type) : (Anc × (MSpec × M)) ≃ ((Anc × MSpec) × M) where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun q := (q.1.1, (q.1.2, q.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Single-branch cheating-Alice bound: running `pad` Alice-only rounds followed by `P`'s Bob
unitaries on `P.M × P.B` (with spectator message register `MSpec`) starting from `φ₀ ⊗ P.initB`
cannot exceed `‖φ₀‖^2 * rotAliceCheatingProb P`. -/
private theorem branch_alice_le {Anc MSpec : Type} [Fintype Anc] [DecidableEq Anc]
    [Fintype MSpec] [DecidableEq MSpec]
    (P : ROTProtocol) (pad : ℕ)
    (φ₀ : EuclideanSpace ℂ (Anc × (MSpec × P.M)))
    (uA : Fin (pad + P.rounds) → Matrix (Anc × (MSpec × P.M)) (Anc × (MSpec × P.M)) ℂ)
    (huA : ∀ r, uA r ∈ unitaryGroup (Anc × (MSpec × P.M)) ℂ)
    (measA : POVM Bool Anc) :
    let uB : Fin (pad + P.rounds) → Matrix ((MSpec × P.M) × P.B) ((MSpec × P.M) × P.B) ℂ :=
      fun r => if h : pad ≤ r.1 then
        embedUnitary (eBSpec MSpec P.B P.M) (P.unitaryB ⟨r.1 - pad, by omega⟩)
      else 1
    let ψf := runRounds (pad + P.rounds) uA uB
      (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) => φ₀.ofLp (p.1,
        p.2.1) * P.initB.ofLp p.2.2)
    (∑ b : Bool, jointProb (M := MSpec × P.M) measA P.measB ψf b b) ≤
      ‖φ₀‖ ^ 2 * rotAliceCheatingProb P := by
  intro uB ψf
  -- First `pad` rounds leave `P.initB` untouched and apply Alice unitaries to `φ₀`
  have hpad : ∀ (k : ℕ) (hk : k ≤ pad),
      ∃ φk : EuclideanSpace ℂ (Anc × (MSpec × P.M)),
        ‖φk‖ = ‖φ₀‖ ∧
        runRounds k (fun i => uA ⟨i.1, by omega⟩) (fun i => uB ⟨i.1, by omega⟩)
          (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
            φ₀.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2) =
        WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          φk.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2 := by
    intro k
    induction k with
    | zero =>
      intro _; exact ⟨φ₀, rfl, by rw [runRounds_zero]⟩
    | succ k ih =>
      intro hk
      obtain ⟨φk, hnorm, hst⟩ := ih (by omega)
      refine ⟨applyMat (uA ⟨k, by omega⟩) φk, ?_, ?_⟩
      · rw [norm_applyMat (huA _), hnorm]
      · rw [runRounds_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hst]
        have huB_one : uB ⟨k, by omega⟩ = 1 := by
          dsimp only [uB]; simp [show ¬ pad ≤ k by omega]
        rw [huB_one, liftB_one, applyMat_one]
        ext ⟨a', m, b⟩
        rw [applyMat_liftA_apply]
        simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun ms _ =>
          Finset.sum_congr rfl fun mp _ => by ring
  obtain ⟨φ_pre, hφ_norm, hφ_st⟩ := hpad pad le_rfl
  have hψf_eq : ψf =
      runRounds P.rounds
        (fun j => uA ⟨pad + j.1, by omega⟩)
        (fun j => embedUnitary (eBSpec MSpec P.B P.M) (P.unitaryB j))
        (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          φ_pre.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2) := by
    dsimp only [ψf]
    rw [runRounds_add pad P.rounds uA uB, hφ_st]
    congr 1
    funext j
    dsimp only [uB]
    have hge : pad ≤ pad + j.1 := Nat.le_add_right pad j.1
    simp only [hge, ↓reduceDIte, Nat.add_sub_cancel_left]
  by_cases h0 : ‖φ_pre‖ = 0
  · have hφ0 : φ_pre = 0 := norm_eq_zero.mp h0
    have hψ0 : ψf = 0 := by
      rw [hψf_eq]
      have hinit0 : (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          φ_pre.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2) = (0 : ℂ) •
          (WithLp.toLp 2 fun _ : Anc × ((MSpec × P.M) × P.B) => (0 : ℂ)) := by
        ext p; simp [hφ0]
      rw [hinit0, runRounds_smul, zero_smul]
    have hzero : ∀ b : Bool, jointProb (M := MSpec × P.M) measA P.measB ψf b b = 0 := by
      intro b; rw [hψ0, jointProb_eq_densityProb, POVM.densityProb]
      have : pureState (0 : EuclideanSpace ℂ (Anc × ((MSpec × P.M) × P.B))) = 0 := by
        ext i j; simp [pureState_apply]
      simp [this]
    simp [hzero, hφ_norm.symm.trans h0]
  · have hpos : 0 < ‖φ_pre‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    let v : EuclideanSpace ℂ (Anc × (MSpec × P.M)) := ((‖φ_pre‖⁻¹ : ℝ) : ℂ) • φ_pre
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
        inv_mul_cancel₀ h0]
    have hscale : (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          φ_pre.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2) =
        (‖φ_pre‖ : ℂ) • (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          v.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2) := by
      ext ⟨a', m, b⟩
      simp only [v, PiLp.smul_apply, smul_eq_mul]
      have hne : (‖φ_pre‖ : ℂ) ≠ 0 := by exact_mod_cast h0
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one,
        one_mul]
    let ψ_unit := runRounds P.rounds
      (fun j => uA ⟨pad + j.1, by omega⟩)
      (fun j => embedUnitary (eBSpec MSpec P.B P.M) (P.unitaryB j))
      (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
        v.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2)
    have hψf_scale : ψf = (‖φ_pre‖ : ℂ) • ψ_unit := by
      rw [hψf_eq, hscale, runRounds_smul]
    rw [hψf_scale]
    simp_rw [jointProb_smul]
    rw [← Finset.mul_sum, hφ_norm]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    by_cases hR0 : P.rounds = 0
    · -- `P.rounds = 0`: Bob's state `P.initB` is completely unentangled from Alice
      have hst_unit : ψ_unit = WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
          v.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2 := by
        dsimp only [ψ_unit]
        rw [runRounds_cast hR0, runRounds_zero]
      let qA (b : Bool) : ℝ :=
        ((measA.effect b ⊗ₖ (1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ)) * pureState v).trace.re
      let qB (b : Bool) : ℝ := (P.measB.effect b * pureState P.initB).trace.re
      have hj_fac : ∀ b : Bool,
          jointProb (M := MSpec × P.M) measA P.measB ψ_unit b b = qA b * qB b := by
        intro b
        rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect, hst_unit]
        have htr : ((measA.effect b ⊗ₖ ((1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) ⊗ₖ
              P.measB.effect b)) *
            pureState (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
              v.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2)).trace =
            ((measA.effect b ⊗ₖ (1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ)) * pureState v).trace *
              (P.measB.effect b * pureState P.initB).trace := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
            kroneckerMap_apply, pureState_apply, star_mul]
          have h1 : ∀ a₁ m₁ b₁ a₂ m₂ b₂,
              measA.effect b a₁ a₂ *
                  ((1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) m₁ m₂ * P.measB.effect b b₁ b₂) *
                (v.ofLp (a₂, m₂) * P.initB.ofLp b₂ *
                  (star (P.initB.ofLp b₁) * star (v.ofLp (a₁, m₁)))) =
              (measA.effect b a₁ a₂ * (1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) m₁ m₂ *
                (v.ofLp (a₂, m₂) * star (v.ofLp (a₁, m₁)))) *
              (P.measB.effect b b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁))) :=
            fun _ _ _ _ _ _ => by ring
          simp_rw [h1]
          have hpull : ∀ (f1 : Anc → MSpec × P.M → Anc → MSpec × P.M → ℂ)
              (f2 : P.B → P.B → ℂ),
              (∑ a₁, ∑ m₁, ∑ b₁, ∑ a₂, ∑ m₂, ∑ b₂, f1 a₁ m₁ a₂ m₂ * f2 b₁ b₂) =
              (∑ a₁, ∑ m₁, ∑ a₂, ∑ m₂, f1 a₁ m₁ a₂ m₂) * (∑ b₁, ∑ b₂, f2 b₁ b₂) := by
            intro f1 f2
            have hi : ∀ a₁ m₁ b₁,
                (∑ a₂, ∑ m₂, ∑ b₂, f1 a₁ m₁ a₂ m₂ * f2 b₁ b₂) =
                (∑ a₂, ∑ m₂, f1 a₁ m₁ a₂ m₂) * (∑ b₂, f2 b₁ b₂) := by
              intro a₁ m₁ b₁
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            simp_rw [hi, ← Finset.mul_sum, ← Finset.sum_mul]
          simpa only [Fintype.sum_prod_type] using hpull
            (fun a₁ m₁ a₂ m₂ => measA.effect b a₁ a₂ *
              (1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ) m₁ m₂ *
              (v.ofLp (a₂, m₂) * star (v.ofLp (a₁, m₁))))
            (fun b₁ b₂ => P.measB.effect b b₁ b₂ * (P.initB.ofLp b₂ * star (P.initB.ofLp b₁)))
        have hA_im : ((measA.effect b ⊗ₖ (1 : Matrix (MSpec × P.M) (MSpec × P.M) ℂ)) *
            pureState v).trace.im = 0 :=
          trace_mul_posSemidef_im_zero ((measA.posSemidef b).kronecker PosSemidef.one)
            (posSemidef_pureState v)
        have hB_im : (P.measB.effect b * pureState P.initB).trace.im = 0 :=
          trace_mul_posSemidef_im_zero (P.measB.posSemidef b) (posSemidef_pureState P.initB)
        rw [htr, Complex.mul_re, hA_im, hB_im]; ring
      have hqA_nn : ∀ b : Bool, 0 ≤ qA b := fun b =>
        trace_mul_posSemidef_re_nonneg_sdp ((measA.posSemidef b).kronecker PosSemidef.one)
          (posSemidef_pureState v)
      have hqA_sum : qA true + qA false = 1 := by
        dsimp only [qA]
        rw [← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker]
        have hs : measA.effect true + measA.effect false = 1 := by
          have := measA.sum_effect; rwa [Fintype.sum_bool] at this
        rw [hs, one_kronecker_one, Matrix.one_mul, trace_pureState, hv_norm]; norm_num
      have hqB_le : ∀ b₀ : Bool, qB b₀ ≤ rotAliceCheatingProb P := by
        intro b₀
        let S₀ := CheatingAlice.honestWithPOVM P (POVM.const b₀)
        have hS₀ : rotAliceSuccessProb P S₀ = qB b₀ := by
          rw [rotAliceSuccessProb_eq, Fintype.sum_bool]
          have hprob : ∀ y : Bool,
              P.aliceCheatProb S₀ y y = if y = b₀ then qB b₀ else 0 := by
            intro y
            rw [P.aliceCheatProb_honestWithPOVM, P.finalState_eq, P.initState_eq,
              runRounds_cast hR0, runRounds_zero, jointProb_eq_densityProb, POVM.densityProb,
              jointPOVM_effect]
            have heff : (POVM.const b₀ : POVM Bool P.A).effect y = if y = b₀ then 1 else 0 := by
              by_cases hy : y = b₀
              · subst hy; simp [POVM.const]
              · simp [POVM.const, hy]
            rw [heff]
            by_cases hy : y = b₀
            · subst hy
              simp only [↓reduceIte, trace_one_kronecker_mul,
                partialTraceLeft_pureState_prodState P.initA P.initA_norm,
                partialTraceLeft_pureState_prodState P.initM P.initM_norm]
              rfl
            · simp [hy]
          rw [hprob true, hprob false]
          cases b₀ <;> simp
        exact hS₀ ▸ rotAliceSuccessProb_le_cheatingProb P S₀
      simp_rw [hj_fac]
      rw [Fintype.sum_bool]
      by_cases hcmp : qB false ≤ qB true
      · calc qA true * qB true + qA false * qB false
            ≤ qA true * qB true + qA false * qB true := by nlinarith [hqA_nn false]
          _ = (qA true + qA false) * qB true := by ring
          _ = qB true := by rw [hqA_sum, one_mul]
          _ ≤ rotAliceCheatingProb P := hqB_le true
      · calc qA true * qB true + qA false * qB false
            ≤ qA true * qB false + qA false * qB false := by nlinarith [hqA_nn true]
          _ = (qA true + qA false) * qB false := by ring
          _ = qB false := by rw [hqA_sum, one_mul]
          _ ≤ rotAliceCheatingProb P := hqB_le false
    · -- `P.rounds > 0`: prepare `v` in round 0 via `exists_unitary_map_vec`
      have hRpos : 0 < P.rounds := Nat.pos_of_ne_zero hR0
      have hne_AM : Nonempty (Anc × MSpec) := by
        by_contra h
        have : IsEmpty (Anc × (MSpec × P.M)) :=
          ⟨fun p => h ⟨(p.1, p.2.1)⟩⟩
        have : ‖v‖ = 0 := by rw [show v = 0 from Subsingleton.elim _ _]; simp
        linarith
      obtain ⟨am₀⟩ := hne_AM
      let initA₁ : EuclideanSpace ℂ (Anc × MSpec) := basisKet am₀
      have hinitA₁_norm : ‖initA₁‖ = 1 := norm_basisKet am₀
      let v' : EuclideanSpace ℂ ((Anc × MSpec) × P.M) :=
        WithLp.toLp 2 fun q => v.ofLp ((eASpec Anc MSpec P.M).symm q)
      have hv'_norm : ‖v'‖ = 1 := by
        have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
          simp only [EuclideanSpace.norm_sq_eq, v']
          exact (eASpec Anc MSpec P.M).symm.sum_comp (fun x => ‖v.ofLp x‖ ^ 2)
        rw [hv_norm, one_pow] at hsq
        nlinarith [norm_nonneg v']
      have hprod_norm : ‖prodState initA₁ P.initM‖ = 1 := by
        rw [norm_prodState, hinitA₁_norm, P.initM_norm, mul_one]
      obtain ⟨Vprep, hVprep_u, hVprep_map⟩ := exists_unitary_map_vec hprod_norm hv'_norm
      let uA_re (j : Fin P.rounds) : Matrix ((Anc × MSpec) × P.M) ((Anc × MSpec) × P.M) ℂ :=
        (uA ⟨pad + j.1, by omega⟩).reindex (eASpec Anc MSpec P.M) (eASpec Anc MSpec P.M)
      have huA_re : ∀ j, uA_re j ∈ unitaryGroup ((Anc × MSpec) × P.M) ℂ :=
        fun j => reindex_mem_unitaryGroup _ (huA _)
      let uA₁ (j : Fin P.rounds) : Matrix ((Anc × MSpec) × P.M) ((Anc × MSpec) × P.M) ℂ :=
        if j.1 = 0 then uA_re j * Vprep else uA_re j
      have huA₁ : ∀ j, uA₁ j ∈ unitaryGroup ((Anc × MSpec) × P.M) ℂ := fun j => by
        dsimp only [uA₁]; split_ifs
        · exact Submonoid.mul_mem _ (huA_re j) hVprep_u
        · exact huA_re j
      let S₁ : CheatingAlice P Bool :=
        CheatingAlice.ofFintype P (Anc × MSpec) initA₁ hinitA₁_norm uA₁ huA₁ (povmTensorId measA)
      -- Show the final state of `S₁` matches `ψ_unit` up to reindexing `(Anc × MSpec) × (P.M ×
      -- P.B)`
      let st₁ (k : ℕ) (hk : k ≤ P.rounds) : EuclideanSpace ℂ ((Anc × MSpec) × (P.M × P.B)) :=
        runRounds k (fun j => uA₁ ⟨j.1, by omega⟩) (fun j => P.unitaryB ⟨j.1, by omega⟩)
          (prodState initA₁ (prodState P.initM P.initB))
      let st₀ (k : ℕ) (hk : k ≤ P.rounds) : EuclideanSpace ℂ (Anc × ((MSpec × P.M) × P.B)) :=
        runRounds k (fun j => uA ⟨pad + j.1, by omega⟩)
          (fun j => embedUnitary (eBSpec MSpec P.B P.M) (P.unitaryB ⟨j.1, by omega⟩))
          (WithLp.toLp 2 fun p : Anc × ((MSpec × P.M) × P.B) =>
            v.ofLp (p.1, p.2.1) * P.initB.ofLp p.2.2)
      have hst_match : ∀ (k : ℕ) (hk : k ≤ P.rounds), 1 ≤ k →
          ∀ (a' : Anc) (ms : MSpec) (mp : P.M) (b : P.B),
            (st₁ k hk).ofLp ((a', ms), (mp, b)) = (st₀ k hk).ofLp (a', ((ms, mp), b)) := by
        intro k
        induction k with
        | zero => intro _ h1; omega
        | succ k ih =>
          intro hk _
          by_cases hk0 : k = 0
          · subst hk0
            intro a' ms mp b
            dsimp only [st₁, st₀]
            rw [runRounds_succ, runRounds_zero, runRounds_succ, runRounds_zero]
            have h0eq : uA₁ ⟨0, by omega⟩ = uA_re ⟨0, by omega⟩ * Vprep := by simp [uA₁]
            simp only [Fin.val_last, h0eq, liftA_mul, applyMat_mul]
            have hprep : applyMat (liftA Vprep) (prodState initA₁ (prodState P.initM P.initB)) =
                WithLp.toLp 2 fun q : (Anc × MSpec) × (P.M × P.B) =>
                  v'.ofLp (q.1, q.2.1) * P.initB.ofLp q.2.2 := by
              ext ⟨am, mp', b'⟩
              rw [applyMat_liftA_apply]
              have hrow := congrFun (congrArg WithLp.ofLp hVprep_map) (am, mp')
              simp only [applyMat_apply, mulVec, dotProduct, Fintype.sum_prod_type, prodState_apply]
                at hrow ⊢
              rw [← hrow, Finset.sum_mul]
              refine Finset.sum_congr rfl fun am' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ms'' _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun mp'' _ => by ring
            rw [hprep, applyMat_liftB_apply, applyMat_liftB_embedUnitary]
            simp only [eBSpec, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun mp' _ => Finset.sum_congr rfl fun b' _ => ?_
            congr 1
            rw [applyMat_liftA_apply, applyMat_liftA_apply]
            simp only [uA_re, reindex_apply, submatrix_apply, eASpec, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type, v']
          · have hk1 : 1 ≤ k := by omega
            intro a' ms mp b
            dsimp only [st₁, st₀]
            rw [runRounds_succ, runRounds_succ]
            simp only [Fin.val_castSucc, Fin.val_last]
            have hneq : uA₁ ⟨k, by omega⟩ = uA_re ⟨k, by omega⟩ := by simp [uA₁, hk0]
            rw [hneq, applyMat_liftB_apply, applyMat_liftB_embedUnitary]
            simp only [eBSpec, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun mp' _ => Finset.sum_congr rfl fun b' _ => ?_
            congr 1
            rw [applyMat_liftA_apply, applyMat_liftA_apply]
            simp only [uA_re, reindex_apply, submatrix_apply, eASpec, Equiv.coe_fn_symm_mk,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun ms'' _ =>
              Finset.sum_congr rfl fun mp'' _ => ?_
            rw [ih (by omega) hk1]; dsimp only [st₀, eBSpec]
      have hprob_eq : ∀ b : Bool,
          jointProb (M := MSpec × P.M) measA P.measB ψ_unit b b = P.aliceCheatProb S₁ b b := by
        intro b
        rw [P.aliceCheatProb_ofFintype, jointProb_eq_densityProb, jointProb_eq_densityProb,
          POVM.densityProb, POVM.densityProb, jointPOVM_effect, jointPOVM_effect]
        congr 1
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, povmTensorId_effect, pureState_apply]
        have hcol0 : ∀ (a₁ : Anc) (ms₁ : MSpec) (mp₁ : P.M) (b₁ : P.B) (a₂ : Anc),
            (∑ ms₂ : MSpec, ∑ mp₂ : P.M, ∑ b₂ : P.B,
              measA.effect b a₁ a₂ *
                  ((if (ms₁, mp₁) = (ms₂, mp₂) then (1 : ℂ) else 0) * P.measB.effect b b₁ b₂) *
                (ψ_unit.ofLp (a₂, ((ms₂, mp₂), b₂)) * star (ψ_unit.ofLp (a₁, ((ms₁, mp₁), b₁))))) =
            ∑ b₂ : P.B, measA.effect b a₁ a₂ * P.measB.effect b b₁ b₂ *
              (ψ_unit.ofLp (a₂, ((ms₁, mp₁), b₂)) * star (ψ_unit.ofLp (a₁, ((ms₁, mp₁), b₁)))) := by
          intro a₁ ms₁ mp₁ b₁ a₂
          rw [Finset.sum_eq_single ms₁]
          · rw [Finset.sum_eq_single mp₁]
            · simp
            · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hcol1 : ∀ (a₁ : Anc) (ms₁ : MSpec) (mp₁ : P.M) (b₁ : P.B) (a₂ : Anc),
            (∑ ms₂ : MSpec, ∑ mp₂ : P.M, ∑ b₂ : P.B,
              (measA.effect b a₁ a₂ * if ms₁ = ms₂ then (1 : ℂ) else 0) *
                  ((if mp₁ = mp₂ then 1 else 0) * P.measB.effect b b₁ b₂) *
                ((st₁ P.rounds le_rfl).ofLp ((a₂, ms₂), (mp₂, b₂)) *
                  star ((st₁ P.rounds le_rfl).ofLp ((a₁, ms₁), (mp₁, b₁))))) =
            ∑ b₂ : P.B, measA.effect b a₁ a₂ * P.measB.effect b b₁ b₂ *
              ((st₁ P.rounds le_rfl).ofLp ((a₂, ms₁), (mp₁, b₂)) *
                star ((st₁ P.rounds le_rfl).ofLp ((a₁, ms₁), (mp₁, b₁)))) := by
          intro a₁ ms₁ mp₁ b₁ a₂
          rw [Finset.sum_eq_single ms₁]
          · rw [Finset.sum_eq_single mp₁]
            · simp
            · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z _ hne
            exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hst1_eq : runRounds P.rounds uA₁ P.unitaryB
            (prodState initA₁ (prodState P.initM P.initB)) = st₁ P.rounds le_rfl := rfl
        have hst0_eq : ψ_unit = st₀ P.rounds le_rfl := rfl
        rw [hst1_eq]
        simp_rw [hcol0, hcol1, hst0_eq]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun ms₁ _ =>
          Finset.sum_congr rfl fun mp₁ _ => Finset.sum_congr rfl fun b₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [hst_match P.rounds le_rfl hRpos, hst_match P.rounds le_rfl hRpos]
      have hsum_eq : (∑ b : Bool, jointProb (M := MSpec × P.M) measA P.measB ψ_unit b b) =
          rotAliceSuccessProb P S₁ := by
        rw [rotAliceSuccessProb_eq]
        exact Finset.sum_congr rfl fun b _ => hprob_eq b
      exact hsum_eq ▸ rotAliceSuccessProb_le_cheatingProb P S₁

/-! ### Main Dishonest-Alice Security Bound on `composeBalanceROT` -/

/-- Dishonest-Alice upper bound on `composeBalanceROT W P₁ P₂`: whenever `P₂` is complete and
`P_A^*(P₂) ≤ P_A^*(P₁)`, dishonest Alice's optimal success probability satisfies
`P_A^*(composeBalanceROT W P₁ P₂) ≤ P_{A,0}(W) P_A^*(P₁) + (1 - P_{A,0}(W)) P_A^*(P₂)`. -/
theorem composeBalanceROT_aliceCheatingProb_le {W : CFProtocol} {P₁ P₂ : ROTProtocol}
    (hP₂ : IsROTComplete P₂)
    (hA : rotAliceCheatingProb P₂ ≤ rotAliceCheatingProb P₁) :
    rotAliceCheatingProb (composeBalanceROT W P₁ P₂) ≤
      cfAliceCheatingProb W false * rotAliceCheatingProb P₁ +
        (1 - cfAliceCheatingProb W false) * rotAliceCheatingProb P₂ := by
  refine rotAliceCheatingProb_le fun S => ?_
  let Q := composeBalanceROT W P₁ P₂
  let Anc := Fin (S.ancDim + 1)
  let R := balRounds W P₁ P₂
  let R_sub := max P₁.rounds P₂.rounds
  let uA_S (r : Fin (balRounds W P₁ P₂)) : Matrix (Anc × BalM W P₁ P₂) (Anc × BalM W P₁ P₂) ℂ :=
    S.unitaryA r
  have huA_S : ∀ r, uA_S r ∈ unitaryGroup (Anc × BalM W P₁ P₂) ℂ := fun r => S.unitaryA_mem r
  let init := prodState S.initA (prodState (balInitM W P₁ P₂) (balInitB W P₁ P₂))
  -- 1. Build truncated cheating-Alice strategy `S_W : CheatingAlice W Unit` for Phase 1
  let eAW : ((Anc × (P₁.M × P₂.M)) × W.M) ≃ (Anc × BalM W P₁ P₂) :=
    { toFun := fun p => (p.1.1, ⟨p.2, p.1.2.1, p.1.2.2⟩)
      invFun := fun q => ((q.1, (q.2.m1, q.2.m2)), q.2.wM)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let initA_W : EuclideanSpace ℂ (Anc × (P₁.M × P₂.M)) :=
    prodState S.initA (prodState P₁.initM P₂.initM)
  have hinitA_W : ‖initA_W‖ = 1 := by
    simp [initA_W, norm_prodState, S.initA_norm, P₁.initM_norm, P₂.initM_norm]
  let uA_W (r : Fin W.rounds) :
      Matrix ((Anc × (P₁.M × P₂.M)) × W.M) ((Anc × (P₁.M × P₂.M)) × W.M) ℂ :=
    (uA_S ⟨r.1, by dsimp only [balRounds_eq]; omega⟩).reindex
      eAW.symm eAW.symm
  have huA_W : ∀ r, uA_W r ∈ unitaryGroup ((Anc × (P₁.M × P₂.M)) × W.M) ℂ :=
    fun r => reindex_mem_unitaryGroup _ (huA_S _)
  let S_W : CheatingAlice W Unit :=
    CheatingAlice.ofFintype W (Anc × (P₁.M × P₂.M)) initA_W hinitA_W uA_W huA_W (POVM.const ())
  let ψ_W := runRounds W.rounds uA_W W.unitaryB (prodState initA_W (prodState W.initM W.initB))
  -- Phase 1 invariant: Bob's `cB, b₁, b₂` stay in `none, P₁.initB, P₂.initB`
  have hphase1 : ∀ (k : ℕ) (hk : k ≤ W.rounds),
      runRounds k (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : Anc × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        (runRounds k (fun i => uA_W ⟨i.1, by omega⟩) (fun i => W.unitaryB ⟨i.1, by omega⟩)
          (prodState initA_W (prodState W.initM W.initB))).ofLp
            ((p.1, (p.2.1.m1, p.2.1.m2)), p.2.1.wM, p.2.2.wB) *
        (basisKet (none : Option Bool)).ofLp p.2.2.cB *
        P₁.initB.ofLp p.2.2.b1 * P₂.initB.ofLp p.2.2.b2 := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [runRounds_zero, runRounds_zero]
      ext ⟨a', m, b⟩
      simp only [init, initA_W, prodState_apply, balInitM_apply, balInitB_apply]
      ring
    | succ k ih =>
      intro hk
      rw [runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have hlt : k < W.rounds := by omega
      have hB : balUnitaryB W P₁ P₂ ⟨k, by dsimp only [balRounds_eq]; omega⟩ =
          @embedUnitary _ _ _ (Classical.decEq _) (equivBW W P₁ P₂) (W.unitaryB ⟨k, hlt⟩) := by
        rw [balUnitaryB_eq]; simp [hlt]
      rw [hB]
      ext ⟨a', m, b⟩
      rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
      simp_rw [applyMat_liftA_apply]
      rw [runRounds_succ, applyMat_liftB_apply]
      simp_rw [applyMat_liftA_apply]
      simp only [equivBW_apply, equivBW_symm_apply,
        Fintype.sum_prod_type,
        Fin.val_castSucc, Fin.val_last]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun wm' _ => Finset.sum_congr rfl fun wb' _ => ?_
      have hmul : ∀ (U S c1 c2 c3 : ℂ), U * S * c1 * c2 * c3 = U * (S * (c1 * c2 * c3)) :=
        fun _ _ _ _ _ => by ring
      rw [hmul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a'' _ => ?_
      rw [sum_balM]
      have hsw : ∀ F : W.M → P₁.M → P₂.M → ℂ,
          (∑ wm'', ∑ m₁'', ∑ m₂'', F wm'' m₁'' m₂'') =
          ∑ m₁'', ∑ m₂'', ∑ wm'', F wm'' m₁'' m₂'' := by
        intro F
        calc (∑ wm'', ∑ m₁'', ∑ m₂'', F wm'' m₁'' m₂'')
            = ∑ m₁'', ∑ wm'', ∑ m₂'', F wm'' m₁'' m₂'' := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₁'' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂'' _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun wm'' _ => ?_
      simp only [uA_W, reindex_apply, submatrix_apply, eAW, Equiv.symm_symm, Equiv.coe_fn_mk]
      ring
  -- 2. Phase 2: Alice applies `S.unitaryA W.rounds`, Bob applies `povmDilationUnitary W.measB none`
  let Umid := uA_S ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩
  have hUmid_u : Umid ∈ unitaryGroup (Anc × BalM W P₁ P₂) ℂ := huA_S _
  let φ₁' (a' : Anc) (m : BalM W P₁ P₂) (wb : W.B) : ℂ :=
    ∑ a'' : Anc, ∑ m' : BalM W P₁ P₂,
      Umid (a', m) (a'', m') * ψ_W.ofLp ((a'', (m'.m1, m'.m2)), m'.wM, wb)
  let φ₂ (wb : W.B) (cb : Option Bool) : EuclideanSpace ℂ (Anc × BalM W P₁ P₂) :=
    WithLp.toLp 2 fun p =>
      ∑ wb' : W.B, povmDilationUnitary W.measB none (wb, cb) (wb', none) * φ₁' p.1 p.2 wb'
  have hphase2 :
      runRounds (W.rounds + 1)
        (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init =
      WithLp.toLp 2 fun p : Anc × (BalM W P₁ P₂ × BalB W P₁ P₂) =>
        (φ₂ p.2.2.wB p.2.2.cB).ofLp (p.1, p.2.1) *
          P₁.initB.ofLp p.2.2.b1 * P₂.initB.ofLp p.2.2.b2 := by
    rw [runRounds_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hphase1 W.rounds le_rfl]
    have hB : balUnitaryB W P₁ P₂ ⟨W.rounds, by dsimp only [balRounds_eq]; omega⟩ =
        @embedUnitary _ _ _ (Classical.decEq _) (equivBDil W P₁ P₂)
          (povmDilationUnitary W.measB none) := by
      rw [balUnitaryB_eq]; simp
    rw [hB]
    ext ⟨a', m, b⟩
    rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
    simp_rw [applyMat_liftA_apply]
    simp only [equivBDil_apply, equivBDil_symm_apply,
      Fintype.sum_prod_type]
    have hcol : ∀ wb' : W.B,
        (∑ cb' : Option Bool,
          povmDilationUnitary W.measB none (b.wB, b.cB) (wb', cb') *
            ∑ a'' : Anc, ∑ m' : BalM W P₁ P₂,
              Umid (a', m) (a'', m') *
                (ψ_W.ofLp ((a'', (m'.m1, m'.m2)), m'.wM, wb') *
                  (basisKet (none : Option Bool)).ofLp cb' *
                  P₁.initB.ofLp b.b1 * P₂.initB.ofLp b.b2)) =
        povmDilationUnitary W.measB none (b.wB, b.cB) (wb', none) *
          φ₁' a' m wb' * P₁.initB.ofLp b.b1 * P₂.initB.ofLp b.b2 := by
      intro wb'
      rw [Finset.sum_eq_single (none : Option Bool)]
      · simp only [basisKet_apply, ↓reduceIte, mul_one, φ₁']
        have hmul : ∀ (P S c1 c2 : ℂ), P * S * c1 * c2 = P * (S * (c1 * c2)) :=
          fun _ _ _ _ => by ring
        rw [hmul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a'' _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m' _ => by ring
      · intro z _ hne
        have h0 : (basisKet (none : Option Bool)).ofLp z = 0 := by simp [basisKet_apply, hne]
        simp [h0]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    dsimp only [φ₂]
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun wb' _ => hcol wb'
  -- Branch probabilities `p wb cb = ‖φ₂ wb cb‖^2`
  let p (wb : W.B) (cb : Option Bool) : ℝ := ‖φ₂ wb cb‖ ^ 2
  have hp_nn : ∀ wb cb, 0 ≤ p wb cb := fun _ _ => sq_nonneg _
  have hp_sum : (∑ cb : Option Bool, ∑ wb : W.B, p wb cb) = 1 := by
    have hnorm2 : ‖runRounds (W.rounds + 1)
        (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init‖ = 1 := by
      rw [norm_runRounds _ _ _ (fun i => huA_S _) (fun i => balUnitaryB_mem W P₁ P₂ _)]
      simp [init, norm_prodState, S.initA_norm, balInitM_norm, balInitB_norm]
    have hsq : ‖runRounds (W.rounds + 1)
        (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init‖ ^ 2 =
          1 := by
      rw [hnorm2, one_pow]
    rw [hphase2, EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fintype.sum_prod_type] at hsq
    simp_rw [sum_balB] at hsq
    have hnormB1 : ∑ b₁ : P₁.B, ‖P₁.initB.ofLp b₁‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, P₁.initB_norm, one_pow]
    have hnormB2 : ∑ b₂ : P₂.B, ‖P₂.initB.ofLp b₂‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, P₂.initB_norm, one_pow]
    have hsimp : (∑ a' : Anc, ∑ m : BalM W P₁ P₂, ∑ wb : W.B, ∑ cb : Option Bool,
          ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
            ‖(φ₂ wb cb).ofLp (a', m) * P₁.initB.ofLp b₁ * P₂.initB.ofLp b₂‖ ^ 2) =
        ∑ cb : Option Bool, ∑ wb : W.B, p wb cb := by
      simp only [norm_mul, mul_pow, ← Finset.mul_sum, hnormB2, hnormB1, mul_one]
      let e : (Anc × BalM W P₁ P₂ × W.B × Option Bool) ≃
          (Option Bool × W.B × Anc × BalM W P₁ P₂) :=
        { toFun := fun ⟨a', m, wb, cb⟩ => ⟨cb, wb, a', m⟩
          invFun := fun ⟨cb, wb, a', m⟩ => ⟨a', m, wb, cb⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hrew := e.symm.sum_comp (fun q : Anc × BalM W P₁ P₂ × W.B × Option Bool =>
        ‖(φ₂ q.2.2.1 q.2.2.2).ofLp (q.1, q.2.1)‖ ^ 2)
      simp only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk] at hrew
      rw [← hrew]
      refine Finset.sum_congr rfl fun cb _ => Finset.sum_congr rfl fun wb _ => ?_
      simp only [p, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    rw [← hsimp, hsq]
  have hp0_le : (∑ wb : W.B, p wb (some false)) ≤ cfAliceCheatingProb W false := by
    have heq : (∑ wb : W.B, p wb (some false)) = W.aliceCheatBobMarg S_W (some false) := by
      have hmarg : W.aliceCheatBobMarg S_W (some false) =
          (((1 : Matrix W.M W.M ℂ) ⊗ₖ W.measB.effect (some false)) *
            partialTraceLeft (pureState ψ_W)).trace.re := by
        rw [W.aliceCheatBobMarg_eq]
        dsimp only [S_W]
        simp_rw [W.aliceCheatProb_ofFintype]
        exact sum_jointProb_left (POVM.const ()) W.measB ψ_W (some false)
      rw [hmarg]
      have htr_W : (((1 : Matrix W.M W.M ℂ) ⊗ₖ W.measB.effect (some false)) *
            partialTraceLeft (pureState ψ_W)).trace =
          ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect (some false) wb₂ wb₁ *
            ∑ a' : Anc, ∑ m : BalM W P₁ P₂,
              ψ_W.ofLp ((a', (m.m1, m.m2)), m.wM, wb₁) *
                star (ψ_W.ofLp ((a', (m.m1, m.m2)), m.wM, wb₂)) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply, pureState_apply]
        have hcm : ∀ wm₂ wb₂,
            (∑ wm₁ : W.M, ∑ wb₁ : W.B,
              ((if wm₂ = wm₁ then (1 : ℂ) else 0) * W.measB.effect (some false) wb₂ wb₁) *
                ∑ a' : Anc, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                  ψ_W.ofLp ((a', (m₁, m₂)), wm₁, wb₁) *
                    star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂))) =
            ∑ wb₁ : W.B, W.measB.effect (some false) wb₂ wb₁ *
              ∑ a' : Anc, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₁) *
                  star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂)) := by
          intro wm₂ wb₂
          rw [Finset.sum_eq_single wm₂]
          · simp
          · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcm]
        have hswap : (∑ wm₂ : W.M, ∑ wb₂ : W.B, ∑ wb₁ : W.B,
              W.measB.effect (some false) wb₂ wb₁ *
                ∑ a' : Anc, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                  ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₁) *
                    star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂))) =
            ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect (some false) wb₂ wb₁ *
              ∑ a' : Anc, ∑ wm₂ : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₁) *
                  star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂)) := by
          rw [Finset.sum_comm]
          have h1 : ∀ wb₂ : W.B,
              (∑ wm₂ : W.M, ∑ wb₁ : W.B, W.measB.effect (some false) wb₂ wb₁ *
                ∑ a' : Anc, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                  ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₁) *
                    star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂))) =
              ∑ wb₁ : W.B, W.measB.effect (some false) wb₂ wb₁ *
                ∑ a' : Anc, ∑ wm₂ : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M,
                  ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₁) *
                    star (ψ_W.ofLp ((a', (m₁, m₂)), wm₂, wb₂)) := by
            intro wb₂
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun wb₁ _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
          simp_rw [h1]
          rw [Finset.sum_comm]
        rw [hswap]
        refine Finset.sum_congr rfl fun wb₁ _ => Finset.sum_congr rfl fun wb₂ _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [sum_balM]
      rw [htr_W]
      have hunit_cancel : ∀ wb₁ wb₂ : W.B,
          (∑ a' : Anc, ∑ m : BalM W P₁ P₂, φ₁' a' m wb₁ * star (φ₁' a' m wb₂)) =
          ∑ a' : Anc, ∑ m : BalM W P₁ P₂,
            ψ_W.ofLp ((a', (m.m1, m.m2)), m.wM, wb₁) *
              star (ψ_W.ofLp ((a', (m.m1, m.m2)), m.wM, wb₂)) := by
        intro wb₁ wb₂
        have hUU : Umidᴴ * Umid = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmid_u
        simp only [φ₁', star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [← Fintype.sum_prod_type']
        simp only [Prod.mk.eta]
        have hre : (∑ p : Anc × BalM W P₁ P₂, ∑ a₂ : Anc, ∑ m₂ : BalM W P₁ P₂,
              ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂,
                Umid p (a₁, m₁) * ψ_W.ofLp ((a₁, (m₁.m1, m₁.m2)), m₁.wM, wb₁) *
                  (star (ψ_W.ofLp ((a₂, (m₂.m1, m₂.m2)), m₂.wM, wb₂)) * star (Umid p (a₂, m₂)))) =
            ∑ a₂ : Anc, ∑ m₂ : BalM W P₁ P₂, ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂,
              (Umidᴴ * Umid) (a₂, m₂) (a₁, m₁) *
                (ψ_W.ofLp ((a₁, (m₁.m1, m₁.m2)), m₁.wM, wb₁) *
                  star (ψ_W.ofLp ((a₂, (m₂.m1, m₂.m2)), m₂.wM, wb₂))) := by
          simp_rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          refine Finset.sum_congr rfl fun p _ => by ring
        rw [hre, hUU]
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.sum_eq_single a₂]
        · rw [Finset.sum_eq_single m₂]
          · simp
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [← hunit_cancel, p, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hsw2 : (∑ a' : Anc, ∑ wb : W.B, ∑ m : BalM W P₁ P₂,
            ‖(φ₂ wb (some false)).ofLp (a', m)‖ ^ 2) =
          ∑ a' : Anc, ∑ m : BalM W P₁ P₂, ∑ wb : W.B,
            ‖(φ₂ wb (some false)).ofLp (a', m)‖ ^ 2 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      rw [hsw2]
      have hterm : ∀ a' m,
          (∑ wb : W.B, ‖(φ₂ wb (some false)).ofLp (a', m)‖ ^ 2) =
          (∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect (some false) wb₂ wb₁ *
            (φ₁' a' m wb₁ * star (φ₁' a' m wb₂))).re := fun a' m =>
        sum_povmDilation_norm_sq W.measB none (some false) (fun wb' => φ₁' a' m wb')
      simp_rw [hterm, ← Complex.re_sum]
      congr 1
      have hsw3 : ∀ a' : Anc,
          (∑ m : BalM W P₁ P₂, ∑ wb₁ : W.B, ∑ wb₂ : W.B,
            W.measB.effect (some false) wb₂ wb₁ * (φ₁' a' m wb₁ * star (φ₁' a' m wb₂))) =
          ∑ wb₁ : W.B, ∑ wb₂ : W.B, W.measB.effect (some false) wb₂ wb₁ *
            ∑ m : BalM W P₁ P₂, φ₁' a' m wb₁ * star (φ₁' a' m wb₂) := by
        intro a'
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun wb₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun wb₂ _ => ?_
        rw [← Finset.mul_sum]
      simp_rw [hsw3]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wb₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun wb₂ _ => ?_
      rw [← Finset.mul_sum]
    rw [heq]
    exact aliceCheatBobMarg_le_cfAliceCheatingProb W S_W false
  -- 3. Phase 3 & 4 branch evolution: block-diagonal in `(wb, cb)`
  let sliceB (cb : Option Bool) (t : Fin R_sub) :
      Matrix (BalM W P₁ P₂ × (P₁.B × P₂.B)) (BalM W P₁ P₂ × (P₁.B × P₂.B)) ℂ :=
    let r := W.rounds + 1 + t.1
    match cb with
    | some false =>
        if h1 : balStart1 W P₁ P₂ ≤ r then
          let e₁ : (BalM W P₁ P₂ × (P₁.B × P₂.B)) ≃ (P₁.M × P₁.B) × ((W.M × P₂.M) × P₂.B) :=
            { toFun := fun p => ((p.1.m1, p.2.1), ((p.1.wM, p.1.m2), p.2.2))
              invFun := fun q => (⟨q.2.1.1, q.1.1, q.2.1.2⟩, (q.1.2, q.2.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          @embedUnitary _ _ _ (Classical.decEq _) e₁
            (P₁.unitaryB ⟨r -
              balStart1 W P₁ P₂, by dsimp only [balStart1_eq, r, R_sub] at h1 ⊢; omega⟩)
        else 1
    | some true =>
        if h2 : balStart2 W P₁ P₂ ≤ r then
          let e₂ : (BalM W P₁ P₂ × (P₁.B × P₂.B)) ≃ (P₂.M × P₂.B) × ((W.M × P₁.M) × P₁.B) :=
            { toFun := fun p => ((p.1.m2, p.2.2), ((p.1.wM, p.1.m1), p.2.1))
              invFun := fun q => (⟨q.2.1.1, q.2.1.2, q.1.1⟩, (q.2.2, q.1.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          @embedUnitary _ _ _ (Classical.decEq _) e₂
            (P₂.unitaryB ⟨r -
              balStart2 W P₁ P₂, by dsimp only [balStart2_eq, r, R_sub] at h2 ⊢; omega⟩)
        else 1
    | none => 1
  let brState (wb : W.B) (cb : Option Bool) (t : ℕ) (ht : t ≤ R_sub) :
      EuclideanSpace ℂ (Anc × (BalM W P₁ P₂ × (P₁.B × P₂.B))) :=
    runRounds t
      (fun j => uA_S ⟨W.rounds + 1 +
        j.1, by dsimp only [balRounds_eq]; omega⟩)
      (fun j => sliceB cb ⟨j.1, by omega⟩)
      (WithLp.toLp 2 fun p : Anc × (BalM W P₁ P₂ × (P₁.B × P₂.B)) =>
        (φ₂ wb cb).ofLp (p.1, p.2.1) * P₁.initB.ofLp p.2.2.1 * P₂.initB.ofLp p.2.2.2)
  have hphase3 : ∀ (t : ℕ) (ht : t ≤ R_sub)
      (a' : Anc) (m : BalM W P₁ P₂) (wb : W.B) (cb : Option Bool) (b₁ : P₁.B) (b₂ : P₂.B),
      (runRounds (W.rounds + 1 + t)
        (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
        (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init).ofLp
          (a', m, ⟨wb, cb, b₁, b₂⟩) =
      (brState wb cb t ht).ofLp (a', m, (b₁, b₂)) := by
    intro t
    induction t with
    | zero =>
      intro ht a' m wb cb b₁ b₂
      dsimp only [brState]
      rw [runRounds_cast (Nat.add_zero (W.rounds + 1)), runRounds_zero]
      have h2eq : runRounds (W.rounds + 1)
          (fun i => uA_S ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; simp only [Fin.val_cast]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂ ⟨(i.cast (Nat.add_zero _).symm).1,
            by dsimp only [balRounds_eq]; simp only [Fin.val_cast]; omega⟩) init =
        runRounds (W.rounds + 1)
          (fun i => uA_S ⟨i.1, by dsimp only [balRounds_eq]; omega⟩)
          (fun i => balUnitaryB W P₁ P₂ ⟨i.1, by dsimp only [balRounds_eq]; omega⟩) init := rfl
      rw [h2eq, hphase2]
    | succ t ih =>
      intro ht a' m wb cb b₁ b₂
      dsimp only [brState]
      rw [runRounds_cast (Nat.add_assoc (W.rounds + 1) t 1).symm, runRounds_succ, runRounds_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      set r := W.rounds + 1 + t
      have hr_gt : ¬ r < W.rounds := by omega
      have hr_ne : r ≠ W.rounds := by omega
      have hr_lt : r < balRounds W P₁ P₂ := by dsimp only [balRounds_eq, r, R_sub]; omega
      have hB : balUnitaryB W P₁ P₂ ⟨r, hr_lt⟩ = balStepB1 W P₁ P₂ r * balStepB2 W P₁ P₂ r := by
        rw [balUnitaryB_eq]; simp [hr_gt, hr_ne]
      have hidx : ((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1 =
          r := rfl
      rw [show (⟨((Fin.last (W.rounds + 1 + t)).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
            _⟩ : Fin (balRounds W P₁ P₂)) = ⟨r, hr_lt⟩ from Fin.ext hidx]
      rw [hB, liftB_mul, applyMat_mul]
      -- Show `balStepB1 * balStepB2` matches `sliceB cb ⟨t, _⟩` on `(wb, cb)`
      have hA_match : ∀ (a₀ : Anc) (m₀ : BalM W P₁ P₂) (b₁₀ : P₁.B) (b₂₀ : P₂.B),
          (applyMat (liftA (uA_S ⟨r, hr_lt⟩))
            (runRounds (W.rounds + 1 + t)
              (fun i => uA_S ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
                by dsimp only [balRounds_eq]
                   simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩)
              (fun i => balUnitaryB W P₁ P₂
                ⟨((i.castSucc).cast (Nat.add_assoc (W.rounds + 1) t 1).symm).1,
                  by dsimp only [balRounds_eq]
                     simp only [Fin.val_cast, Fin.val_castSucc]; omega⟩) init)).ofLp (a₀, m₀, ⟨wb,
                       cb,
                     b₁₀, b₂₀⟩) =
          (applyMat (liftA (uA_S ⟨r, hr_lt⟩))
            (brState wb cb t (by omega))).ofLp (a₀, m₀, (b₁₀, b₂₀)) := by
        intro a₀ m₀ b₁₀ b₂₀
        rw [applyMat_liftA_apply, applyMat_liftA_apply]
        refine Finset.sum_congr rfl fun a'' _ => Finset.sum_congr rfl fun m'' _ => ?_
        congr 1
        exact ih (by omega) a'' m'' wb cb b₁₀ b₂₀
      cases cb with
      | none =>
        have hB1 : ∀ ψ : EuclideanSpace ℂ (Anc × (BalM W P₁ P₂ × BalB W P₁ P₂)),
            (applyMat (liftB (balStepB1 W P₁ P₂ r)) ψ).ofLp (a', m, ⟨wb, none, b₁, b₂⟩) =
              ψ.ofLp (a', m, ⟨wb, none, b₁, b₂⟩) := by
          intro ψ; rw [balStepB1_eq]; split_ifs with h1
          · rw [applyMat_liftB_ctrlEmbed]; simp [equivBP1_apply]
          · rw [liftB_one, applyMat_one]
        have hB2 : ∀ ψ : EuclideanSpace ℂ (Anc × (BalM W P₁ P₂ × BalB W P₁ P₂)),
            (applyMat (liftB (balStepB2 W P₁ P₂ r)) ψ).ofLp (a', m, ⟨wb, none, b₁, b₂⟩) =
              ψ.ofLp (a', m, ⟨wb, none, b₁, b₂⟩) := by
          intro ψ; rw [balStepB2_eq]; split_ifs with h2
          · rw [applyMat_liftB_ctrlEmbed]; simp [equivBP2_apply]
          · rw [liftB_one, applyMat_one]
        rw [hB1, hB2, hA_match]
        dsimp only [sliceB]; rw [liftB_one, applyMat_one]
      | some c =>
        cases c with
        | false =>
          have hB2 : ∀ ψ : EuclideanSpace ℂ (Anc × (BalM W P₁ P₂ × BalB W P₁ P₂)),
              ∀ m₀ b₁₀ b₂₀,
              (applyMat (liftB (balStepB2 W P₁ P₂ r)) ψ).ofLp (a', m₀, ⟨wb, some false, b₁₀, b₂₀⟩) =
                ψ.ofLp (a', m₀, ⟨wb, some false, b₁₀, b₂₀⟩) := by
            intro ψ m₀ b₁₀ b₂₀; rw [balStepB2_eq]; split_ifs with h2
            · rw [applyMat_liftB_ctrlEmbed]; simp [equivBP2_apply]
            · rw [liftB_one, applyMat_one]
          rw [balStepB1_eq]
          dsimp only [sliceB]
          by_cases h1 : balStart1 W P₁ P₂ ≤ r
          · have h1_s : balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := h1
            simp only [h1, h1_s, hr_lt, and_self, ↓reduceDIte]
            rw [applyMat_liftB_ctrlEmbed,
              @applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
            simp only [equivBP1_apply, equivBP1_symm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ↓reduceIte,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m₁' _ => Finset.sum_congr rfl fun b₁' _ => ?_
            congr 1
            rw [hB2, hA_match]
          · have h1_s : ¬ balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := h1
            simp only [h1, h1_s, false_and, ↓reduceDIte, liftB_one, applyMat_one]
            rw [hB2, hA_match]
        | true =>
          have hB1 : ∀ ψ : EuclideanSpace ℂ (Anc × (BalM W P₁ P₂ × BalB W P₁ P₂)),
              (applyMat (liftB (balStepB1 W P₁ P₂ r)) ψ).ofLp (a', m, ⟨wb, some true, b₁, b₂⟩) =
                ψ.ofLp (a', m, ⟨wb, some true, b₁, b₂⟩) := by
            intro ψ; rw [balStepB1_eq]; split_ifs with h1
            · rw [applyMat_liftB_ctrlEmbed]; simp [equivBP1_apply]
            · rw [liftB_one, applyMat_one]
          rw [hB1]
          rw [balStepB2_eq]
          dsimp only [sliceB]
          by_cases h2 : balStart2 W P₁ P₂ ≤ r
          · have h2_s : balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := h2
            simp only [h2, h2_s, hr_lt, and_self, ↓reduceDIte]
            rw [applyMat_liftB_ctrlEmbed,
              @applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _)]
            simp only [equivBP2_apply, equivBP2_symm_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
              ↓reduceIte,
              Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun m₂' _ => Finset.sum_congr rfl fun b₂' _ => ?_
            congr 1
            rw [hA_match]
          · have h2_s : ¬ balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := h2
            simp only [h2, h2_s, false_and, ↓reduceDIte, liftB_one, applyMat_one]
            rw [hA_match]
  -- 4. Decompose `rotAliceSuccessProb Q S` over `(cb, wb)` and bound each branch
  let branchC (wb : W.B) (cb : Option Bool) (b : Bool) : ℂ :=
    match cb with
    | some false =>
        ∑ a₁ : Anc, ∑ a₂ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₁₂ : P₁.B, ∑ b₂ : P₂.B,
          S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
            ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m, (b₁₂, b₂)) *
              star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m, (b₁₁, b₂))))
    | some true =>
        ∑ a₁ : Anc, ∑ a₂ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ b₂₂ : P₂.B,
          S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
            ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m, (b₁, b₂₂)) *
              star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m, (b₁, b₂₁))))
    | none =>
        ∑ a₁ : Anc, ∑ a₂ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
          S.measA.effect b a₁ a₂ * (2⁻¹ : ℂ) *
            ((brState wb none R_sub le_rfl).ofLp (a₂, m, (b₁, b₂)) *
              star ((brState wb none R_sub le_rfl).ofLp (a₁, m, (b₁, b₂))))
  let branchProb (wb : W.B) (cb : Option Bool) (b : Bool) : ℝ := (branchC wb cb b).re
  have hdecomp : ∀ b : Bool,
      Q.aliceCheatProb S b b = ∑ cb : Option Bool, ∑ wb : W.B, branchProb wb cb b := by
    intro b
    rw [Q.aliceCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
    have hfin_eq : ∀ a' m wb cb b₁ b₂,
        (Q.aliceCheatState S).ofLp (a', m, ⟨wb, cb, b₁, b₂⟩) =
          (brState wb cb R_sub le_rfl).ofLp (a', m, (b₁, b₂)) := by
      intro a' m wb cb b₁ b₂
      rw [Q.aliceCheatState_eq]
      exact hphase3 R_sub le_rfl a' m wb cb b₁ b₂
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, pureState_apply]
    simp_rw [branchProb, ← Complex.re_sum]
    congr 1
    change (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ bb₁ : BalB W P₁ P₂, ∑ a₂ : Anc,
        ∑ m₂ : BalM W P₁ P₂, ∑ bb₂ : BalB W P₁ P₂,
          S.measA.effect b a₁ a₂ *
              ((if m₁ = m₂ then (1 : ℂ) else 0) * (balMeasB W P₁ P₂).effect b bb₁ bb₂) *
            ((Q.aliceCheatState S).ofLp (a₂, m₂, bb₂) *
              star ((Q.aliceCheatState S).ofLp (a₁, m₁, bb₁)))) = _
    have hcm : ∀ (a₁ : Anc) (m₁ : BalM W P₁ P₂) (bb₁ : BalB W P₁ P₂) (a₂ : Anc),
        (∑ m₂ : BalM W P₁ P₂, ∑ bb₂ : BalB W P₁ P₂,
          S.measA.effect b a₁ a₂ *
              ((if m₁ = m₂ then (1 : ℂ) else 0) * (balMeasB W P₁ P₂).effect b bb₁ bb₂) *
            ((Q.aliceCheatState S).ofLp (a₂, m₂, bb₂) *
              star ((Q.aliceCheatState S).ofLp (a₁, m₁, bb₁)))) =
        ∑ bb₂ : BalB W P₁ P₂,
          S.measA.effect b a₁ a₂ * (balMeasB W P₁ P₂).effect b bb₁ bb₂ *
            ((Q.aliceCheatState S).ofLp (a₂, m₁, bb₂) *
              star ((Q.aliceCheatState S).ofLp (a₁, m₁, bb₁))) := by
      intro a₁ m₁ bb₁ a₂
      rw [Finset.sum_eq_single m₁]
      · simp
      · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcm]
    have hsumB :
        (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ bb₁ : BalB W P₁ P₂, ∑ a₂ : Anc, ∑ bb₂ : BalB W P₁ P₂,
          S.measA.effect b a₁ a₂ * (balMeasB W P₁ P₂).effect b bb₁ bb₂ *
            ((Q.aliceCheatState S).ofLp (a₂, m₁, bb₂) *
              star ((Q.aliceCheatState S).ofLp (a₁, m₁, bb₁)))) =
        ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ wb : W.B, ∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
          ∑ a₂ : Anc, ∑ wb₂ : W.B, ∑ cb₂ : Option Bool, ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
            S.measA.effect b a₁ a₂ *
              (balMeasB W P₁ P₂).effect b ⟨wb, cb, b₁, b₂⟩ ⟨wb₂, cb₂, b₁₂, b₂₂⟩ *
              ((Q.aliceCheatState S).ofLp (a₂, m₁, ⟨wb₂, cb₂, b₁₂, b₂₂⟩) *
                star ((Q.aliceCheatState S).ofLp (a₁, m₁, ⟨wb, cb, b₁, b₂⟩))) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [sum_balB]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => sum_balB _
    rw [hsumB]
    -- Reorder sums to pull `cb` and `wb` outside
    let fOut : Anc → BalM W P₁ P₂ → W.B → Option Bool → P₁.B → P₂.B → ℂ :=
      fun a₁ m₁ wb cb b₁ b₂ =>
        ∑ a₂ : Anc, ∑ wb₂ : W.B, ∑ cb₂ : Option Bool, ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
          S.measA.effect b a₁ a₂ *
            (balMeasB W P₁ P₂).effect b ⟨wb, cb, b₁, b₂⟩ ⟨wb₂, cb₂, b₁₂, b₂₂⟩ *
            ((Q.aliceCheatState S).ofLp (a₂, m₁, ⟨wb₂, cb₂, b₁₂, b₂₂⟩) *
              star ((Q.aliceCheatState S).ofLp (a₁, m₁, ⟨wb, cb, b₁, b₂⟩)))
    let eOut : (Anc × BalM W P₁ P₂ × W.B × Option Bool × P₁.B × P₂.B) ≃
        (Option Bool × W.B × Anc × BalM W P₁ P₂ × P₁.B × P₂.B) :=
      { toFun := fun ⟨a₁, m₁, wb, cb, b₁, b₂⟩ => ⟨cb, wb, a₁, m₁, b₁, b₂⟩
        invFun := fun ⟨cb, wb, a₁, m₁, b₁, b₂⟩ => ⟨a₁, m₁, wb, cb, b₁, b₂⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hrew := eOut.symm.sum_comp (fun q : Anc × BalM W P₁ P₂ × W.B × Option Bool × P₁.B × P₂.B =>
      fOut q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
    simp only [Fintype.sum_prod_type, eOut, Equiv.coe_fn_symm_mk] at hrew
    change (∑ a₁, ∑ m₁, ∑ wb, ∑ cb, ∑ b₁, ∑ b₂, fOut a₁ m₁ wb cb b₁ b₂) = _
    rw [← hrew]
    dsimp only [fOut]
    refine Finset.sum_congr rfl fun cb _ => Finset.sum_congr rfl fun wb _ => ?_
    have hcb_coll :
        (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
          ∑ wb₂ : W.B, ∑ cb₂ : Option Bool, ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
            S.measA.effect b a₁ a₂ *
              (balMeasB W P₁ P₂).effect b ⟨wb, cb, b₁₁, b₂₁⟩ ⟨wb₂, cb₂, b₁₂, b₂₂⟩ *
              ((Q.aliceCheatState S).ofLp (a₂, m₁, ⟨wb₂, cb₂, b₁₂, b₂₂⟩) *
                star ((Q.aliceCheatState S).ofLp (a₁, m₁, ⟨wb, cb, b₁₁, b₂₁⟩)))) =
        ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
          ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
            S.measA.effect b a₁ a₂ *
              (balMeasB W P₁ P₂).effect b ⟨wb, cb, b₁₁, b₂₁⟩ ⟨wb, cb, b₁₂, b₂₂⟩ *
              ((brState wb cb R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₂)) *
                star ((brState wb cb R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁)))) := by
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
        Finset.sum_congr rfl fun b₁₁ _ => Finset.sum_congr rfl fun b₂₁ _ =>
        Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single wb]
      · rw [Finset.sum_eq_single cb]
        · refine Finset.sum_congr rfl fun b₁₂ _ => Finset.sum_congr rfl fun b₂₂ _ => ?_
          congr 1
          exact congrArg₂ (· * star ·) (hfin_eq a₂ m₁ wb cb b₁₂ b₂₂) (hfin_eq a₁ m₁ wb cb b₁₁ b₂₁)
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
            simp [balMeasB_effect_apply, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [balMeasB_effect_apply, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hcb_coll]
    cases cb with
    | none =>
      have hcol :
          (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
            ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
              S.measA.effect b a₁ a₂ *
                (balMeasB W P₁ P₂).effect b ⟨wb, none, b₁₁, b₂₁⟩ ⟨wb, none, b₁₂, b₂₂⟩ *
                ((brState wb none R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₂)) *
                  star ((brState wb none R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁))))) =
          ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
            S.measA.effect b a₁ a₂ * (2⁻¹ : ℂ) *
              ((brState wb none R_sub le_rfl).ofLp (a₂, m₁, (b₁₁, b₂₁)) *
                star ((brState wb none R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁)))) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
          Finset.sum_congr rfl fun b₁₁ _ => Finset.sum_congr rfl fun b₂₁ _ =>
          Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b₁₁]
        · rw [Finset.sum_eq_single b₂₁]
          · simp [balMeasB_effect_apply]
          · intro z _ hne; simp [balMeasB_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [balMeasB_effect_apply,
          Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hcol]
      let eN : (Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc) ≃
          (Anc × Anc × BalM W P₁ P₂ × P₁.B × P₂.B) :=
        { toFun := fun ⟨a₁, m₁, b₁, b₂, a₂⟩ => ⟨a₁, a₂, m₁, b₁, b₂⟩
          invFun := fun ⟨a₁, a₂, m₁, b₁, b₂⟩ => ⟨a₁, m₁, b₁, b₂, a₂⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let fN : Anc → BalM W P₁ P₂ → P₁.B → P₂.B → Anc → ℂ := fun a₁ m₁ b₁ b₂ a₂ =>
        S.measA.effect b a₁ a₂ * (2⁻¹ : ℂ) *
          ((brState wb none R_sub le_rfl).ofLp (a₂, m₁, (b₁, b₂)) *
            star ((brState wb none R_sub le_rfl).ofLp (a₁, m₁, (b₁, b₂))))
      have hrewN := eN.symm.sum_comp (fun q : Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc =>
        fN q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      simp only [Fintype.sum_prod_type, eN, Equiv.coe_fn_symm_mk] at hrewN
      exact hrewN.symm
    | some c =>
      cases c with
      | false =>
        have hcol :
            (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
              ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
                S.measA.effect b a₁ a₂ *
                  (balMeasB W P₁ P₂).effect b ⟨wb, some false, b₁₁, b₂₁⟩
                    ⟨wb, some false, b₁₂, b₂₂⟩ *
                  ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₂)) *
                    star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁))))) =
            ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
              ∑ b₁₂ : P₁.B, S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
                ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₁)) *
                  star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁)))) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun b₁₁ _ => Finset.sum_congr rfl fun b₂₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₁₂ _ => ?_
          rw [Finset.sum_eq_single b₂₁]
          · simp [balMeasB_effect_apply]
          · intro z _ hne; simp [balMeasB_effect_apply, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hcol]
        let eF : (Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc × P₁.B) ≃
            (Anc × Anc × BalM W P₁ P₂ × P₁.B × P₁.B × P₂.B) :=
          { toFun := fun ⟨a₁, m₁, b₁₁, b₂₁, a₂, b₁₂⟩ => ⟨a₁, a₂, m₁, b₁₁, b₁₂, b₂₁⟩
            invFun := fun ⟨a₁, a₂, m₁, b₁₁, b₁₂, b₂₁⟩ => ⟨a₁, m₁, b₁₁, b₂₁, a₂, b₁₂⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let fF : Anc → BalM W P₁ P₂ → P₁.B → P₂.B → Anc → P₁.B → ℂ := fun a₁ m₁ b₁₁ b₂₁ a₂ b₁₂ =>
          S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
            ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₁)) *
              star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁))))
        have hrewF := eF.symm.sum_comp (fun q : Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc × P₁.B =>
          fF q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
        simp only [Fintype.sum_prod_type, eF, Equiv.coe_fn_symm_mk] at hrewF
        exact hrewF.symm
      | true =>
        have hcol :
            (∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
              ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
                S.measA.effect b a₁ a₂ *
                  (balMeasB W P₁ P₂).effect b ⟨wb, some true, b₁₁, b₂₁⟩
                    ⟨wb, some true, b₁₂, b₂₂⟩ *
                  ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m₁, (b₁₂, b₂₂)) *
                    star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁))))) =
            ∑ a₁ : Anc, ∑ m₁ : BalM W P₁ P₂, ∑ b₁₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ a₂ : Anc,
              ∑ b₂₂ : P₂.B, S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
                ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m₁, (b₁₁, b₂₂)) *
                  star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁)))) := by
          refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun m₁ _ =>
            Finset.sum_congr rfl fun b₁₁ _ => Finset.sum_congr rfl fun b₂₁ _ =>
            Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b₁₁]
          · simp [balMeasB_effect_apply]
          · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [balMeasB_effect_apply,
            Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hcol]
        let eT : (Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc × P₂.B) ≃
            (Anc × Anc × BalM W P₁ P₂ × P₁.B × P₂.B × P₂.B) :=
          { toFun := fun ⟨a₁, m₁, b₁₁, b₂₁, a₂, b₂₂⟩ => ⟨a₁, a₂, m₁, b₁₁, b₂₁, b₂₂⟩
            invFun := fun ⟨a₁, a₂, m₁, b₁₁, b₂₁, b₂₂⟩ => ⟨a₁, m₁, b₁₁, b₂₁, a₂, b₂₂⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        let fT : Anc → BalM W P₁ P₂ → P₁.B → P₂.B → Anc → P₂.B → ℂ := fun a₁ m₁ b₁₁ b₂₁ a₂ b₂₂ =>
          S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
            ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m₁, (b₁₁, b₂₂)) *
              star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m₁, (b₁₁, b₂₁))))
        have hrewT := eT.symm.sum_comp (fun q : Anc × BalM W P₁ P₂ × P₁.B × P₂.B × Anc × P₂.B =>
          fT q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2)
        simp only [Fintype.sum_prod_type, eT, Equiv.coe_fn_symm_mk] at hrewT
        exact hrewT.symm
  -- 5. Bound each branch: `none`, `some false`, `some true`
  have hbr_none : ∀ wb : W.B,
      (∑ b : Bool, branchProb wb none b) ≤ p wb none * rotAliceCheatingProb P₂ := by
    intro wb
    have hsum_eff : S.measA.effect true + S.measA.effect false = 1 := by
      have := S.measA.sum_effect; rwa [Fintype.sum_bool] at this
    have hnorm_br : ‖brState wb none R_sub le_rfl‖ ^ 2 = p wb none := by
      dsimp only [brState]
      rw [norm_runRounds _ _ _ (fun j => huA_S _) (fun _ => Submonoid.one_mem _),
        EuclideanSpace.norm_sq_eq]
      simp only [Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum]
      have hB1 : ∑ b₁ : P₁.B, ‖P₁.initB.ofLp b₁‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, P₁.initB_norm, one_pow]
      have hB2 : ∑ b₂ : P₂.B, ‖P₂.initB.ofLp b₂‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, P₂.initB_norm, one_pow]
      simp_rw [hB2, mul_one, ← Finset.mul_sum, hB1, mul_one]
      simp only [p, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hval : (∑ b : Bool, branchProb wb none b) = (1 / 2) * p wb none := by
      rw [Fintype.sum_bool]
      dsimp only [branchProb, branchC]
      rw [← Complex.add_re]
      have hcomb :
          (∑ a₁ : Anc, ∑ a₂ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
            S.measA.effect true a₁ a₂ * (2⁻¹ : ℂ) *
              ((brState wb none R_sub le_rfl).ofLp (a₂, m, (b₁, b₂)) *
                star ((brState wb none R_sub le_rfl).ofLp (a₁, m, (b₁, b₂))))) +
          (∑ a₁ : Anc, ∑ a₂ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
            S.measA.effect false a₁ a₂ * (2⁻¹ : ℂ) *
              ((brState wb none R_sub le_rfl).ofLp (a₂, m, (b₁, b₂)) *
                star ((brState wb none R_sub le_rfl).ofLp (a₁, m, (b₁, b₂))))) =
          (2⁻¹ : ℂ) * ((‖brState wb none R_sub le_rfl‖ ^ 2 : ℝ) : ℂ) := by
        simp_rw [← Finset.sum_add_distrib]
        have hstep : ∀ a₁ a₂ (x : ℂ),
            S.measA.effect true a₁ a₂ * (2⁻¹ : ℂ) * x + S.measA.effect false a₁ a₂ * (2⁻¹ : ℂ) * x =
            (2⁻¹ : ℂ) * ((S.measA.effect true + S.measA.effect false) a₁ a₂ * x) :=
          fun _ _ _ => by simp only [Matrix.add_apply]; ring
        simp_rw [hstep, hsum_eff, Matrix.one_apply, ← Finset.mul_sum]
        congr 1
        trans (∑ a₁ : Anc, ∑ m : BalM W P₁ P₂, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B,
            ((‖(brState wb none R_sub le_rfl).ofLp (a₁, m, (b₁, b₂))‖ ^ 2 : ℝ) : ℂ))
        · refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single a₁]
          · simp only [↓reduceIte, one_mul]
            exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun b₁ _ =>
              Finset.sum_congr rfl fun b₂ _ => by
                rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Complex.ofReal_sum]
      rw [hcomb, hnorm_br, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; norm_num
    rw [hval]
    have hP2_ge : (1 / 2 : ℝ) ≤ rotAliceCheatingProb P₂ :=
      le_trans (by norm_num) (rotAliceCheatingProb_ge_three_fourths hP₂)
    nlinarith [hp_nn wb none]
  have hbr_false : ∀ wb : W.B,
      (∑ b : Bool, branchProb wb (some false) b) ≤ p wb (some false) * rotAliceCheatingProb P₁ := by
    intro wb
    let pad₁ := R_sub - P₁.rounds
    have hR₁ : pad₁ + P₁.rounds = R_sub := by dsimp only [pad₁, R_sub]; omega
    let eM₁ : BalM W P₁ P₂ ≃ (W.M × P₂.M) × P₁.M :=
      { toFun := fun m => ((m.wM, m.m2), m.m1)
        invFun := fun q => ⟨q.1.1, q.2, q.1.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eAM₁ : (Anc × BalM W P₁ P₂) ≃ (Anc × ((W.M × P₂.M) × P₁.M)) :=
      (Equiv.refl Anc).prodCongr eM₁
    let φ₀ : EuclideanSpace ℂ (Anc × ((W.M × P₂.M) × P₁.M)) :=
      WithLp.toLp 2 fun q => (φ₂ wb (some false)).ofLp (eAM₁.symm q)
    have hφ₀_norm : ‖φ₀‖ ^ 2 = p wb (some false) := by
      simp only [p, EuclideanSpace.norm_sq_eq, φ₀]
      exact eAM₁.symm.sum_comp (fun x => ‖(φ₂ wb (some false)).ofLp x‖ ^ 2)
    let uA₁ (j : Fin (pad₁ + P₁.rounds)) :
        Matrix (Anc × ((W.M × P₂.M) × P₁.M)) (Anc × ((W.M × P₂.M) × P₁.M)) ℂ :=
      (uA_S ⟨W.rounds + 1 + j.1, by dsimp only [balRounds_eq]; omega⟩).reindex
        eAM₁ eAM₁
    have huA₁ : ∀ j, uA₁ j ∈ unitaryGroup (Anc × ((W.M × P₂.M) × P₁.M)) ℂ :=
      fun j => reindex_mem_unitaryGroup _ (huA_S _)
    let uB₁ (j : Fin (pad₁ + P₁.rounds)) :
        Matrix (((W.M × P₂.M) × P₁.M) × P₁.B) (((W.M × P₂.M) × P₁.M) × P₁.B) ℂ :=
      if h : pad₁ ≤ j.1 then
        embedUnitary (eBSpec (W.M × P₂.M) P₁.B P₁.M) (P₁.unitaryB ⟨j.1 - pad₁, by omega⟩)
      else 1
    let ψ₁_st (t : ℕ) (ht : t ≤ pad₁ + P₁.rounds) :=
      runRounds t (fun j => uA₁ ⟨j.1, by omega⟩) (fun j => uB₁ ⟨j.1, by omega⟩)
        (WithLp.toLp 2 fun q : Anc × (((W.M × P₂.M) × P₁.M) × P₁.B) =>
          φ₀.ofLp (q.1, q.2.1) * P₁.initB.ofLp q.2.2)
    have hmatch₁ : ∀ (t : ℕ) (ht : t ≤ R_sub) (a' : Anc) (m : BalM W P₁ P₂) (b₁ : P₁.B) (b₂ : P₂.B),
        (brState wb (some false) t ht).ofLp (a', m, (b₁, b₂)) =
          (ψ₁_st t (by omega)).ofLp (a', (eM₁ m, b₁)) * P₂.initB.ofLp b₂ := by
      intro t
      induction t with
      | zero =>
        intro ht a' m b₁ b₂
        dsimp only [brState, ψ₁_st]
        rw [runRounds_zero, runRounds_zero]
        simp [φ₀, eAM₁, eM₁]
      | succ t ih =>
        intro ht a' m b₁ b₂
        dsimp only [brState, ψ₁_st]
        rw [runRounds_succ, runRounds_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hstepA : ∀ (a₀ : Anc) (m₀ : BalM W P₁ P₂) (b₁₀ : P₁.B) (b₂₀ : P₂.B),
            (applyMat (liftA (uA_S ⟨W.rounds + 1 + t,
                by dsimp only [balRounds_eq]; omega⟩))
              (brState wb (some false) t (by omega))).ofLp (a₀, m₀, (b₁₀, b₂₀)) =
            (applyMat (liftA (uA₁ ⟨t, by omega⟩)) (ψ₁_st t (by omega))).ofLp
              (a₀, (eM₁ m₀, b₁₀)) * P₂.initB.ofLp b₂₀ := by
          intro a₀ m₀ b₁₀ b₂₀
          rw [applyMat_liftA_apply, applyMat_liftA_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          rw [Finset.sum_mul, ← eM₁.sum_comp]
          refine Finset.sum_congr rfl fun m'' _ => ?_
          simp only [uA₁, reindex_apply, submatrix_apply, eAM₁, Equiv.prodCongr_symm,
            Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
            Prod.map_apply]
          rw [ih (by omega), mul_assoc]
        dsimp only [sliceB, uB₁]
        by_cases h1 : pad₁ ≤ t
        · have h1' : balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart1_eq, pad₁, R_sub] at h1 ⊢; omega
          simp only [h1, h1', ↓reduceDIte]
          rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
            applyMat_liftB_embedUnitary]
          simp only [eBSpec, eM₁, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₁' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁' _ => ?_
          have hidx_eq : (⟨W.rounds + 1 + t - balStart1 W P₁ P₂,
                by dsimp only [balStart1_eq, R_sub]; omega⟩ : Fin P₁.rounds) =
              ⟨t - pad₁, by omega⟩ := Fin.ext (by dsimp only [balStart1_eq, pad₁, R_sub]; omega)
          rw [hidx_eq, hstepA, mul_assoc]
          rfl
        · have h1' : ¬ balStart1 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart1_eq, pad₁, R_sub] at h1 ⊢; omega
          simp only [h1, h1', ↓reduceDIte, liftB_one, applyMat_one]
          exact hstepA a' m b₁ b₂
    have hbr_eq : ∀ b : Bool,
        branchProb wb (some false) b =
          jointProb (M := (W.M × P₂.M) × P₁.M) S.measA P₁.measB (ψ₁_st (pad₁ + P₁.rounds) le_rfl)
            b b := by
      intro b
      dsimp only [branchProb, branchC]
      rw [jointProb_eq_sum_re]
      congr 1
      have hnormB2 : ∑ b₂ : P₂.B, P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂) = 1 := by
        have h1 : ∀ b₂ : P₂.B, P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂) =
            ((‖P₂.initB.ofLp b₂‖ ^ 2 : ℝ) : ℂ) := fun b₂ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, P₂.initB_norm, one_pow,
          Complex.ofReal_one]
      have hlhs : ∀ a₁ a₂ m b₁₁ b₁₂,
          (∑ b₂ : P₂.B,
            S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
              ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m, (b₁₂, b₂)) *
                star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m, (b₁₁, b₂))))) =
          S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
            ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₂, (eM₁ m, b₁₂)) *
              star ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₁, (eM₁ m, b₁₁)))) := by
        intro a₁ a₂ m b₁₁ b₁₂
        have hfac : ∀ b₂ : P₂.B,
            S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
              ((brState wb (some false) R_sub le_rfl).ofLp (a₂, m, (b₁₂, b₂)) *
                star ((brState wb (some false) R_sub le_rfl).ofLp (a₁, m, (b₁₁, b₂)))) =
            (P₂.initB.ofLp b₂ * star (P₂.initB.ofLp b₂)) *
            (S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
              ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₂, (eM₁ m, b₁₂)) *
                star ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₁, (eM₁ m, b₁₁))))) := by
          intro b₂
          rw [hmatch₁ R_sub le_rfl, hmatch₁ R_sub le_rfl]
          have heq_st : ψ₁_st R_sub (by omega) = ψ₁_st (pad₁ + P₁.rounds) le_rfl := by
            dsimp only [ψ₁_st]; rw [runRounds_cast hR₁.symm]; rfl
          rw [heq_st, star_mul]; ring
        simp_rw [hfac, ← Finset.sum_mul, hnormB2, one_mul]
      simp_rw [hlhs]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      exact eM₁.sum_comp (fun x => ∑ b₁₁ : P₁.B, ∑ b₁₂ : P₁.B,
        S.measA.effect b a₁ a₂ * P₁.measB.effect b b₁₁ b₁₂ *
          ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₂, (x, b₁₂)) *
            star ((ψ₁_st (pad₁ + P₁.rounds) le_rfl).ofLp (a₁, (x, b₁₁)))))
    simp_rw [hbr_eq]
    rw [← hφ₀_norm]
    exact branch_alice_le P₁ pad₁ φ₀ uA₁ huA₁ S.measA
  have hbr_true : ∀ wb : W.B,
      (∑ b : Bool, branchProb wb (some true) b) ≤ p wb (some true) * rotAliceCheatingProb P₂ := by
    intro wb
    let pad₂ := R_sub - P₂.rounds
    have hR₂ : pad₂ + P₂.rounds = R_sub := by dsimp only [pad₂, R_sub]; omega
    let eM₂ : BalM W P₁ P₂ ≃ (W.M × P₁.M) × P₂.M :=
      { toFun := fun m => ((m.wM, m.m1), m.m2)
        invFun := fun q => ⟨q.1.1, q.1.2, q.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let eAM₂ : (Anc × BalM W P₁ P₂) ≃ (Anc × ((W.M × P₁.M) × P₂.M)) :=
      (Equiv.refl Anc).prodCongr eM₂
    let φ₀ : EuclideanSpace ℂ (Anc × ((W.M × P₁.M) × P₂.M)) :=
      WithLp.toLp 2 fun q => (φ₂ wb (some true)).ofLp (eAM₂.symm q)
    have hφ₀_norm : ‖φ₀‖ ^ 2 = p wb (some true) := by
      simp only [p, EuclideanSpace.norm_sq_eq, φ₀]
      exact eAM₂.symm.sum_comp (fun x => ‖(φ₂ wb (some true)).ofLp x‖ ^ 2)
    let uA₂ (j : Fin (pad₂ + P₂.rounds)) :
        Matrix (Anc × ((W.M × P₁.M) × P₂.M)) (Anc × ((W.M × P₁.M) × P₂.M)) ℂ :=
      (uA_S ⟨W.rounds + 1 + j.1, by dsimp only [balRounds_eq]; omega⟩).reindex
        eAM₂ eAM₂
    have huA₂ : ∀ j, uA₂ j ∈ unitaryGroup (Anc × ((W.M × P₁.M) × P₂.M)) ℂ :=
      fun j => reindex_mem_unitaryGroup _ (huA_S _)
    let uB₂ (j : Fin (pad₂ + P₂.rounds)) :
        Matrix (((W.M × P₁.M) × P₂.M) × P₂.B) (((W.M × P₁.M) × P₂.M) × P₂.B) ℂ :=
      if h : pad₂ ≤ j.1 then
        embedUnitary (eBSpec (W.M × P₁.M) P₂.B P₂.M) (P₂.unitaryB ⟨j.1 - pad₂, by omega⟩)
      else 1
    let ψ₂_st (t : ℕ) (ht : t ≤ pad₂ + P₂.rounds) :=
      runRounds t (fun j => uA₂ ⟨j.1, by omega⟩) (fun j => uB₂ ⟨j.1, by omega⟩)
        (WithLp.toLp 2 fun q : Anc × (((W.M × P₁.M) × P₂.M) × P₂.B) =>
          φ₀.ofLp (q.1, q.2.1) * P₂.initB.ofLp q.2.2)
    have hmatch₂ : ∀ (t : ℕ) (ht : t ≤ R_sub) (a' : Anc) (m : BalM W P₁ P₂) (b₁ : P₁.B) (b₂ : P₂.B),
        (brState wb (some true) t ht).ofLp (a', m, (b₁, b₂)) =
          (ψ₂_st t (by omega)).ofLp (a', (eM₂ m, b₂)) * P₁.initB.ofLp b₁ := by
      intro t
      induction t with
      | zero =>
        intro ht a' m b₁ b₂
        dsimp only [brState, ψ₂_st]
        rw [runRounds_zero, runRounds_zero]
        simp only [φ₀, eAM₂, eM₂, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
          Equiv.refl_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_apply]
        ring
      | succ t ih =>
        intro ht a' m b₁ b₂
        dsimp only [brState, ψ₂_st]
        rw [runRounds_succ, runRounds_succ]
        simp only [Fin.val_castSucc, Fin.val_last]
        have hstepA : ∀ (a₀ : Anc) (m₀ : BalM W P₁ P₂) (b₁₀ : P₁.B) (b₂₀ : P₂.B),
            (applyMat (liftA (uA_S ⟨W.rounds + 1 + t,
                by dsimp only [balRounds_eq]; omega⟩))
              (brState wb (some true) t (by omega))).ofLp (a₀, m₀, (b₁₀, b₂₀)) =
            (applyMat (liftA (uA₂ ⟨t, by omega⟩)) (ψ₂_st t (by omega))).ofLp
              (a₀, (eM₂ m₀, b₂₀)) * P₁.initB.ofLp b₁₀ := by
          intro a₀ m₀ b₁₀ b₂₀
          rw [applyMat_liftA_apply, applyMat_liftA_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a'' _ => ?_
          rw [Finset.sum_mul, ← eM₂.sum_comp]
          refine Finset.sum_congr rfl fun m'' _ => ?_
          simp only [uA₂, reindex_apply, submatrix_apply, eAM₂, Equiv.prodCongr_symm,
            Equiv.refl_symm, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.symm_apply_apply,
            Prod.map_apply]
          rw [ih (by omega), mul_assoc]
        dsimp only [sliceB, uB₂]
        by_cases h2 : pad₂ ≤ t
        · have h2' : balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart2_eq, pad₂, R_sub] at h2 ⊢; omega
          simp only [h2, h2', ↓reduceDIte]
          rw [@applyMat_liftB_embedUnitary _ _ _ _ _ _ _ _ _ _ _ (Classical.decEq _),
            applyMat_liftB_embedUnitary]
          simp only [eBSpec, eM₂, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m₂' _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₂' _ => ?_
          have hidx_eq : (⟨W.rounds + 1 + t - balStart2 W P₁ P₂,
                by dsimp only [balStart2_eq, R_sub]; omega⟩ : Fin P₂.rounds) =
              ⟨t - pad₂, by omega⟩ := Fin.ext (by dsimp only [balStart2_eq, pad₂, R_sub]; omega)
          rw [hidx_eq, hstepA, mul_assoc]
          rfl
        · have h2' : ¬ balStart2 W P₁ P₂ ≤ W.rounds + 1 + t := by
            dsimp only [balStart2_eq, pad₂, R_sub] at h2 ⊢; omega
          simp only [h2, h2', ↓reduceDIte, liftB_one, applyMat_one]
          exact hstepA a' m b₁ b₂
    have hbr_eq : ∀ b : Bool,
        branchProb wb (some true) b =
          jointProb (M := (W.M × P₁.M) × P₂.M) S.measA P₂.measB (ψ₂_st (pad₂ + P₂.rounds) le_rfl)
            b b := by
      intro b
      dsimp only [branchProb, branchC]
      rw [jointProb_eq_sum_re]
      congr 1
      have hnormB1 : ∑ b₁ : P₁.B, P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁) = 1 := by
        have h1 : ∀ b₁ : P₁.B, P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁) =
            ((‖P₁.initB.ofLp b₁‖ ^ 2 : ℝ) : ℂ) := fun b₁ => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp_rw [h1, ← Complex.ofReal_sum, ← EuclideanSpace.norm_sq_eq, P₁.initB_norm, one_pow,
          Complex.ofReal_one]
      have hlhs : ∀ a₁ a₂ m,
          (∑ b₁ : P₁.B, ∑ b₂₁ : P₂.B, ∑ b₂₂ : P₂.B,
            S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
              ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m, (b₁, b₂₂)) *
                star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m, (b₁, b₂₁))))) =
          ∑ b₂₁ : P₂.B, ∑ b₂₂ : P₂.B, S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
            ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₂, (eM₂ m, b₂₂)) *
              star ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₁, (eM₂ m, b₂₁)))) := by
        intro a₁ a₂ m
        have hfac : ∀ b₁ b₂₁ b₂₂,
            S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
              ((brState wb (some true) R_sub le_rfl).ofLp (a₂, m, (b₁, b₂₂)) *
                star ((brState wb (some true) R_sub le_rfl).ofLp (a₁, m, (b₁, b₂₁)))) =
            (P₁.initB.ofLp b₁ * star (P₁.initB.ofLp b₁)) *
            (S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
              ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₂, (eM₂ m, b₂₂)) *
                star ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₁, (eM₂ m, b₂₁))))) := by
          intro b₁ b₂₁ b₂₂
          rw [hmatch₂ R_sub le_rfl, hmatch₂ R_sub le_rfl]
          have heq_st : ψ₂_st R_sub (by omega) = ψ₂_st (pad₂ + P₂.rounds) le_rfl := by
            dsimp only [ψ₂_st]; rw [runRounds_cast hR₂.symm]; rfl
          rw [heq_st, star_mul]; ring
        simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, hnormB1, one_mul]
      simp_rw [hlhs]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      exact eM₂.sum_comp (fun x => ∑ b₂₁ : P₂.B, ∑ b₂₂ : P₂.B,
        S.measA.effect b a₁ a₂ * P₂.measB.effect b b₂₁ b₂₂ *
          ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₂, (x, b₂₂)) *
            star ((ψ₂_st (pad₂ + P₂.rounds) le_rfl).ofLp (a₁, (x, b₂₁)))))
    simp_rw [hbr_eq]
    rw [← hφ₀_norm]
    exact branch_alice_le P₂ pad₂ φ₀ uA₂ huA₂ S.measA
  -- 6. Combine the three branches with `p0 ≤ cfAliceCheatingProb W false` and `P_A2 ≤ P_A1`
  rw [rotAliceSuccessProb_eq]
  change (∑ b : Bool, Q.aliceCheatProb S b b) ≤ _
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  have hswB : ∀ cb : Option Bool,
      (∑ b : Bool, ∑ wb : W.B, branchProb wb cb b) =
      ∑ wb : W.B, ∑ b : Bool, branchProb wb cb b := fun _ => Finset.sum_comm
  simp_rw [hswB]
  rw [Fintype.sum_option, Fintype.sum_bool]
  have hsumN : (∑ wb : W.B, ∑ b : Bool, branchProb wb none b) ≤
      (∑ wb : W.B, p wb none) * rotAliceCheatingProb P₂ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wb _ => hbr_none wb
  have hsumF : (∑ wb : W.B, ∑ b : Bool, branchProb wb (some false) b) ≤
      (∑ wb : W.B, p wb (some false)) * rotAliceCheatingProb P₁ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wb _ => hbr_false wb
  have hsumT : (∑ wb : W.B, ∑ b : Bool, branchProb wb (some true) b) ≤
      (∑ wb : W.B, p wb (some true)) * rotAliceCheatingProb P₂ := by
    rw [Finset.sum_mul]; exact Finset.sum_le_sum fun wb _ => hbr_true wb
  rw [Fintype.sum_option, Fintype.sum_bool] at hp_sum
  have hmul : (∑ wb : W.B, p wb (some false)) *
        (rotAliceCheatingProb P₁ - rotAliceCheatingProb P₂) ≤
      cfAliceCheatingProb W false * (rotAliceCheatingProb P₁ - rotAliceCheatingProb P₂) :=
    mul_le_mul_of_nonneg_right hp0_le (sub_nonneg.mpr hA)
  calc (∑ wb : W.B, ∑ b : Bool, branchProb wb none b) +
        ((∑ wb : W.B, ∑ b : Bool, branchProb wb (some true) b) +
          (∑ wb : W.B, ∑ b : Bool, branchProb wb (some false) b))
      ≤ (∑ wb : W.B, p wb none) * rotAliceCheatingProb P₂ +
        ((∑ wb : W.B, p wb (some true)) * rotAliceCheatingProb P₂ +
          (∑ wb : W.B, p wb (some false)) * rotAliceCheatingProb P₁) := by linarith
    _ = ((∑ wb : W.B, p wb none) + ((∑ wb : W.B, p wb (some true)) +
          (∑ wb : W.B, p wb (some false)))) * rotAliceCheatingProb P₂ +
        (∑ wb : W.B, p wb (some false)) *
          (rotAliceCheatingProb P₁ - rotAliceCheatingProb P₂) := by ring
    _ = rotAliceCheatingProb P₂ +
        (∑ wb : W.B, p wb (some false)) *
          (rotAliceCheatingProb P₁ - rotAliceCheatingProb P₂) := by rw [hp_sum, one_mul]
    _ ≤ rotAliceCheatingProb P₂ +
        cfAliceCheatingProb W false * (rotAliceCheatingProb P₁ - rotAliceCheatingProb P₂) := by
          linarith
    _ = cfAliceCheatingProb W false * rotAliceCheatingProb P₁ +
        (1 - cfAliceCheatingProb W false) * rotAliceCheatingProb P₂ := by ring

end Papers.arxiv_2507_04015
