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


public import Papers.arxiv_2507_04015.ProtocolCKS

/-!
# Protocol 3: Cheating Alice Security Analysis (Appendix B, Lemma B.1)

Proves Lemma B.1 (`main.tex:711-778`) from Andersson, Bansal, Peat, Sikora, and Wu,
*"Quantum protocols for Rabin oblivious transfer"* (`arXiv:2507.04015`):

* `protocolReductionFromCKS_aliceCheatingProb`: `P_A^* = cos²(π/8) = (2 + √2)/4`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-- Lemma B.1 (`main.tex:711-778`): Dishonest Alice's optimal cheating probability in Protocol 3
is `P_A^* = cos²(π/8) = (2 + √2)/4`. -/
theorem protocolReductionFromCKS_aliceCheatingProb :
    rotAliceCheatingProb protocolReductionFromCKS = Real.cos (Real.pi / 8) ^ 2 := by
  rw [cos_sq_pi_div_eight]
  apply le_antisymm
  · refine rotAliceCheatingProb_le fun S => ?_
    -- State on `A' × M` after Alice's Round-0 unitary.
    let ψ₀ : EuclideanSpace ℂ (Fin (S.ancDim + 1) × (Fin 3 × Bool)) :=
      applyMat (S.unitaryA 0) (prodState S.initA (basisKet ((0 : Fin 3), false)))
    have hnorm0 : ‖ψ₀‖ = 1 := by
      rw [norm_applyMat (S.unitaryA_mem 0), norm_prodState, S.initA_norm, norm_basisKet, mul_one]
    -- Conditional states on `A' × M` right after Bob's Round-0 unitary `U_B 0`.
    let φ : Bool → Bool → Bool → EuclideanSpace ℂ (Fin (S.ancDim + 1) × (Fin 3 × Bool)) :=
      fun y z p => WithLp.toLp 2 fun am =>
        cksPhase am.2.1 y z p * ψ₀.ofLp (am.1, (am.2.1, xor am.2.2 p))
    -- Decompose `ψ₀` by qutrit value `q ∈ {0, 1, 2}` (with `mP` flipped by `p`).
    let w : Bool → Fin 3 → EuclideanSpace ℂ (Fin (S.ancDim + 1) × (Fin 3 × Bool)) :=
      fun p q => WithLp.toLp 2 fun am =>
        if am.2.1 = q then ψ₀.ofLp (am.1, (am.2.1, xor am.2.2 p)) else 0
    have hnorm_w : ∀ p : Bool, ‖w p 0‖ ^ 2 + ‖w p 1‖ ^ 2 + ‖w p 2‖ ^ 2 = 1 := by
      intro p
      have hsq : ∀ q : Fin 3, ‖w p q‖ ^ 2 =
          ∑ a' : Fin (S.ancDim + 1), ∑ mP : Bool, ‖ψ₀.ofLp (a', (q, xor mP p))‖ ^ 2 := by
        intro q
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_prod_type, w]
        refine Finset.sum_congr rfl fun a' _ => ?_
        have h1 : ∀ q' : Fin 3,
            (∑ mP : Bool, ‖if q' = q then ψ₀.ofLp (a', (q', xor mP p)) else 0‖ ^ 2) =
            if q' = q then ∑ mP : Bool, ‖ψ₀.ofLp (a', (q, xor mP p))‖ ^ 2 else 0 := by
          intro q'
          by_cases hq : q' = q
          · subst hq; simp
          · simp [hq]
        simp_rw [h1]
        simp [Finset.sum_ite_eq']
      rw [hsq 0, hsq 1, hsq 2]
      have hsum3 :
          (∑ a' : Fin (S.ancDim + 1), ∑ mP : Bool, ‖ψ₀.ofLp (a', (0, xor mP p))‖ ^ 2) +
          (∑ a' : Fin (S.ancDim + 1), ∑ mP : Bool, ‖ψ₀.ofLp (a', (1, xor mP p))‖ ^ 2) +
          (∑ a' : Fin (S.ancDim + 1), ∑ mP : Bool, ‖ψ₀.ofLp (a', (2, xor mP p))‖ ^ 2) =
          ∑ a' : Fin (S.ancDim + 1), ∑ q : Fin 3, ∑ mP : Bool,
            ‖ψ₀.ofLp (a', (q, xor mP p))‖ ^ 2 := by
        simp only [Fin.sum_univ_three, Finset.sum_add_distrib]
      rw [hsum3]
      have hxor_sum : ∀ (a' : Fin (S.ancDim + 1)) (q : Fin 3),
          ∑ mP : Bool, ‖ψ₀.ofLp (a', (q, xor mP p))‖ ^ 2 =
          ∑ mP : Bool, ‖ψ₀.ofLp (a', (q, mP))‖ ^ 2 := by
        intro a' q
        cases p <;> simp [add_comm]
      simp_rw [hxor_sum]
      have hsum_norm : (∑ a' : Fin (S.ancDim + 1), ∑ q : Fin 3, ∑ mP : Bool,
          ‖ψ₀.ofLp (a', (q, mP))‖ ^ 2) = ‖ψ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fintype.sum_prod_type]
      rw [hsum_norm, hnorm0, one_pow]
    have hnorm_w_indep : ∀ q : Fin 3, ‖w true q‖ ^ 2 = ‖w false q‖ ^ 2 := by
      intro q
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, w]
      refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun q' _ => ?_
      simp [add_comm]
    -- Effective POVM `E_g = U_{A,1}ᴴ (S.measA.effect g ⊗ I_M) U_{A,1}` on `A' × M`.
    let E : Bool → Matrix (Fin (S.ancDim + 1) × (Fin 3 × Bool))
        (Fin (S.ancDim + 1) × (Fin 3 × Bool)) ℂ := fun g =>
      (S.unitaryA 1)ᴴ * (S.measA.effect g ⊗ₖ (1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ)) *
        S.unitaryA 1
    have hE_psd : ∀ g : Bool, (E g).PosSemidef := fun g =>
      ((S.measA.posSemidef g).kronecker PosSemidef.one).conjTranspose_mul_mul_same (S.unitaryA 1)
    have hE_sum : E false + E true = 1 := by
      dsimp only [E]
      rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.add_kronecker]
      have hs := S.measA.sum_effect
      rw [Fintype.sum_bool] at hs
      rw [add_comm (S.measA.effect false), hs, one_kronecker_one, Matrix.mul_one]
      exact mem_unitaryGroup_iff'.mp (S.unitaryA_mem 1)
    -- Express the final state in terms of `applyMat (S.unitaryA 1) (φ y z p)`.
    have hstate : ∀ (a' : Fin (S.ancDim + 1)) (mQ : Fin 3) (mP y z p : Bool),
        (protocolReductionFromCKS.aliceCheatState S).ofLp (a', (mQ, mP), (y, z, p)) =
          ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (applyMat (S.unitaryA 1) (φ y z p)).ofLp (a', (mQ,
            mP)) := by
      intro a' mQ mP y z p
      have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
      have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
      have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
      rw [TwoPartyProtocol.aliceCheatState_eq]
      dsimp only [protocolReductionFromCKS_rounds, protocolReductionFromCKS_initA,
        protocolReductionFromCKS_initM, protocolReductionFromCKS_initB,
          protocolReductionFromCKS_unitaryA, protocolReductionFromCKS_unitaryB,
            protocolReductionFromCKS_measA, protocolReductionFromCKS_measB]
      rw [runRounds_succ, runRounds_succ, runRounds_zero]
      simp only [h1, h0', h0, ↓reduceIte, liftB_one, applyMat_one]
      have hstep0 : ∀ (a₁ : Fin (S.ancDim + 1)) (q₁ : Fin 3) (m₁ y₁ z₁ p₁ : Bool),
          (applyMat (liftA (S.unitaryA 0))
            (prodState S.initA (prodState (basisKet ((0 : Fin 3), false)) cksInitB))).ofLp
            (a₁, (q₁, m₁), (y₁, z₁, p₁)) =
          ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ψ₀.ofLp (a₁, (q₁, m₁)) := by
        intro a₁ q₁ m₁ y₁ z₁ p₁
        simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, prodState_apply, cksInitB_apply,
          Fintype.sum_prod_type]
        have hb : ∀ (a₂ : Fin (S.ancDim + 1)) (q₂ : Fin 3) (m₂ : Bool),
            (∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
              (if (y₁, z₁, p₁) = (y₂, z₂, p₂) then S.unitaryA 0 (a₁, (q₁, m₁)) (a₂, (q₂, m₂))
                else 0) *
              (S.initA.ofLp a₂ * ((basisKet ((0 : Fin 3), false)).ofLp (q₂, m₂) *
                ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹))) =
            ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (S.unitaryA 0 (a₁, (q₁, m₁)) (a₂, (q₂, m₂)) *
                (S.initA.ofLp a₂ * (basisKet ((0 : Fin 3), false)).ofLp (q₂, m₂))) := by
          intro a₂ q₂ m₂
          have htriple : ∑ b₂ : Bool × (Bool × Bool),
              (if (y₁, z₁, p₁) = b₂ then S.unitaryA 0 (a₁, (q₁, m₁)) (a₂, (q₂, m₂)) else 0) *
              (S.initA.ofLp a₂ * ((basisKet ((0 : Fin 3), false)).ofLp (q₂, m₂) *
                ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹)) =
              ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                (S.unitaryA 0 (a₁, (q₁, m₁)) (a₂, (q₂, m₂)) *
                  (S.initA.ofLp a₂ * (basisKet ((0 : Fin 3), false)).ofLp (q₂, m₂))) := by
            simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
            ring
          simpa only [Fintype.sum_prod_type] using htriple
        simp_rw [hb, ← Finset.mul_sum]
        congr 1
        simp only [ψ₀, applyMat_apply, mulVec, dotProduct, prodState_apply, Fintype.sum_prod_type]
      set ψMid := applyMat (liftB cksBobUnitary)
        (applyMat (liftA (S.unitaryA 0))
          (prodState S.initA (prodState (basisKet ((0 : Fin 3), false)) cksInitB)))
      simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, Fintype.sum_prod_type]
      have hb2 : ∀ (a₂ : Fin (S.ancDim + 1)) (q₂ : Fin 3) (m₂ : Bool),
          (∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
            (if (y, z, p) = (y₂, z₂, p₂) then S.unitaryA 1 (a', (mQ, mP)) (a₂, (q₂, m₂))
              else 0) * ψMid.ofLp (a₂, (q₂, m₂), (y₂, z₂, p₂))) =
          ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (S.unitaryA 1 (a', (mQ, mP)) (a₂, (q₂, m₂)) * (φ y z p).ofLp (a₂, (q₂, m₂))) := by
        intro a₂ q₂ m₂
        have htriple : ∑ b₂ : Bool × (Bool × Bool),
            (if (y, z, p) = b₂ then S.unitaryA 1 (a', (mQ, mP)) (a₂, (q₂, m₂)) else 0) *
            ψMid.ofLp (a₂, (q₂, m₂), b₂) =
            S.unitaryA 1 (a', (mQ, mP)) (a₂, (q₂, m₂)) * ψMid.ofLp (a₂, (q₂, m₂), (y, z, p)) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [Fintype.sum_prod_type] at htriple
        rw [htriple]
        dsimp only [ψMid]
        rw [applyMat_liftB_cksBobUnitary, hstep0]
        simp only [φ]
        ring
      trans (∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
          ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (S.unitaryA 1 (a', (mQ, mP)) (a₂, (q₂, m₂)) * (φ y z p).ofLp (a₂, (q₂, m₂))))
      · exact Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun q₂ _ =>
          Finset.sum_congr rfl fun m₂ _ => hb2 a₂ q₂ m₂
      simp_rw [← Finset.mul_sum]
    -- Express `aliceCheatProb S y y` as `(1/8) ∑ z, ∑ p, ⟨φ y z p, E y (φ y z p)⟩`.
    have hprob : ∀ y : Bool, protocolReductionFromCKS.aliceCheatProb S y y =
        (1 / 8) * ∑ p : Bool, ∑ z : Bool, (star (φ y z p).ofLp ⬝ᵥ (E y *ᵥ (φ y z p).ofLp)).re := by
      intro y
      rw [TwoPartyProtocol.aliceCheatProb_eq, jointProb_eq_densityProb, POVM.densityProb,
        jointPOVM_effect]
      have h8 : ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
        (8⁻¹ : ℂ) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul]
        have h2 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
          have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
          linarith
        rw [h2]
        norm_num
      have htr : ((S.measA.effect y ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
            protocolReductionFromCKS.measB.effect y)) *
          pureState (protocolReductionFromCKS.aliceCheatState S)).trace =
          (8⁻¹ : ℂ) * ∑ p : Bool, ∑ z : Bool, star (φ y z p).ofLp ⬝ᵥ (E y *ᵥ (φ y z p).ofLp) := by
        have hflat1 : ∀ g : (Fin (S.ancDim + 1) × (Fin 3 × Bool) × (Bool × (Bool × Bool))) → ℂ,
            (∑ i, g i) = ∑ a₁ : Fin (S.ancDim + 1), ∑ q₁ : Fin 3, ∑ m₁ : Bool,
              ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool, g (a₁, (q₁, m₁), (y₁, z₁, p₁)) := fun g => by
          simp only [Fintype.sum_prod_type]
        have hstep : ∀ (a₁ : Fin (S.ancDim + 1)) (q₁ : Fin 3) (m₁ y₁ z₁ p₁ : Bool),
            (∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
              ∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
                (S.measA.effect y a₁ a₂ * ((if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0) *
                  (if (y₁, z₁, p₁) = (y₂, z₂, p₂) ∧ y₁ = y then 1 else 0))) *
                (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (applyMat (S.unitaryA 1) (φ y₂ z₂ p₂)).ofLp (a₂, (q₂, m₂)) *
                  star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₁, (q₁, m₁))))) =
            if y₁ = y then
              (8⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                (S.measA.effect y a₁ a₂ * (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                  star ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₁, (q₁, m₁))))
            else 0 := by
          intro a₁ q₁ m₁ y₁ z₁ p₁
          by_cases hy : y₁ = y
          · subst hy
            simp only [and_true, ite_true]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m₂ _ => ?_
            have htriple : ∑ b₂ : Bool × (Bool × Bool),
                (S.measA.effect y₁ a₁ a₂ * ((if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0) *
                  (if (y₁, z₁, p₁) = b₂ then 1 else 0))) *
                (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (applyMat (S.unitaryA 1) (φ b₂.1 b₂.2.1 b₂.2.2)).ofLp (a₂, (q₂, m₂)) *
                  star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                    (applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₁, (q₁, m₁)))) =
                (8⁻¹ : ℂ) * ((S.measA.effect y₁ a₁ a₂ *
                  (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                  ((applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                    star ((applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₁, (q₁, m₁))))) := by
              have hc : ∀ b₂ : Bool × (Bool × Bool),
                  (S.measA.effect y₁ a₁ a₂ * ((if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0) *
                    (if (y₁, z₁, p₁) = b₂ then 1 else 0))) *
                  (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                      (applyMat (S.unitaryA 1) (φ b₂.1 b₂.2.1 b₂.2.2)).ofLp (a₂, (q₂, m₂)) *
                    star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
                      (applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₁, (q₁, m₁)))) =
                  if b₂ = (y₁, z₁, p₁) then
                    (8⁻¹ : ℂ) * ((S.measA.effect y₁ a₁ a₂ *
                      (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                      ((applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                        star ((applyMat (S.unitaryA 1) (φ y₁ z₁ p₁)).ofLp (a₁, (q₁, m₁)))))
                  else 0 := by
                intro b₂
                by_cases hb : b₂ = (y₁, z₁, p₁)
                · subst hb
                  simp only [ite_true, mul_one, star_mul]
                  rw [← h8]; ring
                · have hb' : (y₁, z₁, p₁) ≠ b₂ := Ne.symm hb
                  simp [hb, hb']
              simp_rw [hc]
              simp [Finset.sum_ite_eq']
            simpa only [Fintype.sum_prod_type] using htriple
          · simp [hy]
        have hdiag : ∀ i : Fin (S.ancDim + 1) × (Fin 3 × Bool) × (Bool × (Bool × Bool)),
            (((S.measA.effect y ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
              protocolReductionFromCKS.measB.effect y)) *
              pureState (protocolReductionFromCKS.aliceCheatState S)).diag i) =
            if i.2.2.1 = y then
              (8⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                (S.measA.effect y i.1 a₂ * (if (i.2.1.1, i.2.1.2) = (q₂, m₂) then (1 : ℂ) else 0)) *
                ((applyMat (S.unitaryA 1) (φ y i.2.2.2.1 i.2.2.2.2)).ofLp (a₂, (q₂, m₂)) *
                  star ((applyMat (S.unitaryA 1) (φ y i.2.2.2.1 i.2.2.2.2)).ofLp
                    (i.1, (i.2.1.1, i.2.1.2))))
            else 0 := by
          intro ⟨a₁, ⟨q₁, m₁⟩, ⟨y₁, z₁, p₁⟩⟩
          rw [Matrix.diag_apply, Matrix.mul_apply, hflat1]
          simp only [kroneckerMap_apply, Matrix.one_apply, pureState_apply,
            povm_basis_map_effect, hstate]
          exact hstep a₁ q₁ m₁ y₁ z₁ p₁
        rw [Matrix.trace, Finset.sum_congr rfl fun i _ => hdiag i, hflat1]
        have hdrop_y : ∀ (a₁ : Fin (S.ancDim + 1)) (q₁ : Fin 3) (m₁ : Bool),
            (∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
              if y₁ = y then
                (8⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                  (S.measA.effect y a₁ a₂ * (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                  ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                    star ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₁, (q₁, m₁))))
              else 0) =
            (8⁻¹ : ℂ) * ∑ p₁ : Bool, ∑ z₁ : Bool,
              ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                (S.measA.effect y a₁ a₂ * (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                  star ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₁, (q₁, m₁)))) := by
          intro a₁ q₁ m₁
          have h1 : ∀ y₁ : Bool,
              (∑ z₁ : Bool, ∑ p₁ : Bool,
                if y₁ = y then
                  (8⁻¹ : ℂ) * ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                    (S.measA.effect y a₁ a₂ * (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                    ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                      star ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₁, (q₁, m₁))))
                else 0) =
              if y₁ = y then
                (8⁻¹ : ℂ) * ∑ p₁ : Bool, ∑ z₁ : Bool,
                  ∑ a₂ : Fin (S.ancDim + 1), ∑ q₂ : Fin 3, ∑ m₂ : Bool,
                    (S.measA.effect y a₁ a₂ * (if (q₁, m₁) = (q₂, m₂) then (1 : ℂ) else 0)) *
                    ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₂, (q₂, m₂)) *
                      star ((applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp (a₁, (q₁, m₁))))
              else 0 := by
            intro y₁
            by_cases hy : y₁ = y
            · subst hy
              simp only [ite_true]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.mul_sum]
            · simp [hy]
          simp_rw [h1]
          simp [Finset.sum_ite_eq']
        simp_rw [hdrop_y, ← Finset.mul_sum]
        congr 1
        have hswap : ∀ f : Fin (S.ancDim + 1) → Fin 3 → Bool → Bool → Bool → ℂ,
            (∑ a₁, ∑ q₁, ∑ m₁, ∑ p₁, ∑ z₁, f a₁ q₁ m₁ p₁ z₁) =
            ∑ p₁, ∑ z₁, ∑ a₁, ∑ q₁, ∑ m₁, f a₁ q₁ m₁ p₁ z₁ := by
          intro f
          trans (∑ a₁, ∑ q₁, ∑ p₁, ∑ z₁, ∑ m₁, f a₁ q₁ m₁ p₁ z₁)
          · refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            trans (∑ p₁, ∑ m₁, ∑ z₁, f a₁ q₁ m₁ p₁ z₁)
            · exact Finset.sum_comm
            · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
          · trans (∑ a₁, ∑ p₁, ∑ z₁, ∑ q₁, ∑ m₁, f a₁ q₁ m₁ p₁ z₁)
            · refine Finset.sum_congr rfl fun a₁ _ => ?_
              trans (∑ p₁, ∑ q₁, ∑ z₁, ∑ m₁, f a₁ q₁ m₁ p₁ z₁)
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
            · trans (∑ p₁, ∑ a₁, ∑ z₁, ∑ q₁, ∑ m₁, f a₁ q₁ m₁ p₁ z₁)
              · exact Finset.sum_comm
              · exact Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun z₁ _ => ?_
        -- Relate `Tr((S.measA y ⊗ I_M) |U_1 φ⟩⟨U_1 φ|)` to `⟨φ, E y φ⟩`.
        have hE_eq :
            star (φ y z₁ p₁).ofLp ⬝ᵥ (E y *ᵥ (φ y z₁ p₁).ofLp) =
            star (applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp ⬝ᵥ
              ((S.measA.effect y ⊗ₖ (1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ)) *ᵥ
                (applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp) := by
          have happ : (applyMat (S.unitaryA 1) (φ y z₁ p₁)).ofLp =
              S.unitaryA 1 *ᵥ (φ y z₁ p₁).ofLp := funext (applyMat_apply _ _)
          rw [happ]
          dsimp only [E]
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (S.unitaryA 1),
            ← Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [hE_eq]
        simp only [dotProduct, mulVec, Pi.star_apply, kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun q₁ _ =>
          Finset.sum_congr rfl fun m₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => by ring
      rw [htr]
      simp only [Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.inv_im, Complex.re_sum]
      ring
    -- Expand `φ y z p` in terms of `w p 0, w p 1, w p 2`!
    have hphi_decomp : ∀ y z p : Bool,
        (φ y z p).ofLp =
          (if (if p then z else y) then (-1 : ℂ) else 1) • (w p 0).ofLp +
          (if (if p then y else z) then (-1 : ℂ) else 1) • (w p 1).ofLp +
          (w p 2).ofLp := by
      intro y z p
      funext ⟨a', q, mP⟩
      simp only [φ, w, cksPhase_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases q <;> simp
    -- For any fixed `p`, compute the `z`-averaged quadratic form!
    have hquad_p : ∀ (p : Bool),
        (1 / 4) * ∑ y : Bool, ∑ z : Bool, (star (φ y z p).ofLp ⬝ᵥ (E y *ᵥ (φ y z p).ofLp)).re =
        1 / 2 + (star (if p then w p 1 else w p 0).ofLp ⬝ᵥ
          ((E false - E true) *ᵥ (w p 2).ofLp)).re := by
      intro p
      have hbilin : ∀ (M : Matrix (Fin (S.ancDim + 1) × (Fin 3 × Bool))
            (Fin (S.ancDim + 1) × (Fin 3 × Bool)) ℂ)
          (hM : M.PosSemidef) (s₀ s₁ : ℂ) (hs₀ : star s₀ = s₀) (hs₁ : star s₁ = s₁)
          (hs₀2 : s₀ * s₀ = 1) (hs₁2 : s₁ * s₁ = 1),
          (star (s₀ • (w p 0).ofLp + s₁ • (w p 1).ofLp + (w p 2).ofLp) ⬝ᵥ
            (M *ᵥ (s₀ • (w p 0).ofLp + s₁ • (w p 1).ofLp + (w p 2).ofLp))) =
          (star (w p 0).ofLp ⬝ᵥ (M *ᵥ (w p 0).ofLp)) +
          (star (w p 1).ofLp ⬝ᵥ (M *ᵥ (w p 1).ofLp)) +
          (star (w p 2).ofLp ⬝ᵥ (M *ᵥ (w p 2).ofLp)) +
          (s₀ * s₁) * (star (w p 0).ofLp ⬝ᵥ (M *ᵥ (w p 1).ofLp) +
            star (w p 1).ofLp ⬝ᵥ (M *ᵥ (w p 0).ofLp)) +
          s₀ * (star (w p 0).ofLp ⬝ᵥ (M *ᵥ (w p 2).ofLp) +
            star (w p 2).ofLp ⬝ᵥ (M *ᵥ (w p 0).ofLp)) +
          s₁ * (star (w p 1).ofLp ⬝ᵥ (M *ᵥ (w p 2).ofLp) +
            star (w p 2).ofLp ⬝ᵥ (M *ᵥ (w p 1).ofLp)) := by
        intro M _ s₀ s₁ hs₀ hs₁ hs₀2 hs₁2
        simp only [mulVec_add, mulVec_smul, star_add, star_smul, hs₀, hs₁,
          dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
        linear_combination
          (star (w p 0).ofLp ⬝ᵥ (M *ᵥ (w p 0).ofLp)) * hs₀2 +
          (star (w p 1).ofLp ⬝ᵥ (M *ᵥ (w p 1).ofLp)) * hs₁2
      have hre_sym : ∀ (g : Bool) (u v : EuclideanSpace ℂ (Fin (S.ancDim + 1) × (Fin 3 × Bool))),
          (star u.ofLp ⬝ᵥ (E g *ᵥ v.ofLp) + star v.ofLp ⬝ᵥ (E g *ᵥ u.ofLp)).re =
          2 * (star u.ofLp ⬝ᵥ (E g *ᵥ v.ofLp)).re := by
        intro g u v
        have hh : star v.ofLp ⬝ᵥ (E g *ᵥ u.ofLp) = star (star u.ofLp ⬝ᵥ (E g *ᵥ v.ofLp)) := by
          simp only [dotProduct, mulVec, star_sum, star_mul, Pi.star_apply, star_star,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hsym : star (E g i j) = E g j i := by
            have h := congrFun (congrFun (hE_psd g).isHermitian j) i
            simpa only [conjTranspose_apply] using h
          rw [hsym]; ring
        rw [hh, Complex.add_re, Complex.star_def, Complex.conj_re]
        ring
      have hsum_diag : ∀ q : Fin 3,
          (star (w p q).ofLp ⬝ᵥ (E false *ᵥ (w p q).ofLp)).re +
          (star (w p q).ofLp ⬝ᵥ (E true *ᵥ (w p q).ofLp)).re = ‖w p q‖ ^ 2 := by
        intro q
        rw [← Complex.add_re, ← dotProduct_add, ← add_mulVec, hE_sum, one_mulVec,
          EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
          Complex.ofReal_re]
      simp_rw [Fintype.sum_bool, hphi_decomp]
      have hsign_mul : ((-1 : ℂ) * (-1) = 1) ∧ ((-1 : ℂ) * 1 = -1) ∧ ((1 : ℂ) * (-1) = -1) ∧
          ((1 : ℂ) * 1 = 1) := by norm_num
      cases p
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbilin (E true) (hE_psd true) (-1) (-1) (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E true) (hE_psd true) (-1) 1 (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E false) (hE_psd false) 1 (-1) (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E false) (hE_psd false) 1 1 (by simp) (by simp) (by norm_num) (by norm_num)]
        simp only [hsign_mul.1, hsign_mul.2.1, hsign_mul.2.2.1, hsign_mul.2.2.2, neg_one_mul,
          one_mul, Complex.add_re, Complex.neg_re, hre_sym]
        have hdiff : (star (w false 0).ofLp ⬝ᵥ ((E false - E true) *ᵥ (w false 2).ofLp)).re =
            (star (w false 0).ofLp ⬝ᵥ (E false *ᵥ (w false 2).ofLp)).re -
            (star (w false 0).ofLp ⬝ᵥ (E true *ᵥ (w false 2).ofLp)).re := by
          rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
        rw [hdiff]
        have h0 := hsum_diag 0
        have h1 := hsum_diag 1
        have h2 := hsum_diag 2
        have htot := hnorm_w false
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hbilin (E true) (hE_psd true) (-1) (-1) (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E true) (hE_psd true) 1 (-1) (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E false) (hE_psd false) (-1) 1 (by simp) (by simp) (by norm_num) (by norm_num),
          hbilin (E false) (hE_psd false) 1 1 (by simp) (by simp) (by norm_num) (by norm_num)]
        simp only [hsign_mul.1, hsign_mul.2.1, hsign_mul.2.2.1, hsign_mul.2.2.2, neg_one_mul,
          one_mul, Complex.add_re, Complex.neg_re, hre_sym]
        have hdiff : (star (w true 1).ofLp ⬝ᵥ ((E false - E true) *ᵥ (w true 2).ofLp)).re =
            (star (w true 1).ofLp ⬝ᵥ (E false *ᵥ (w true 2).ofLp)).re -
            (star (w true 1).ofLp ⬝ᵥ (E true *ᵥ (w true 2).ofLp)).re := by
          rw [sub_mulVec, dotProduct_sub, Complex.sub_re]
        rw [hdiff]
        have h0 := hsum_diag 0
        have h1 := hsum_diag 1
        have h2 := hsum_diag 2
        have htot := hnorm_w true
        linarith
    -- Combine `p = false` and `p = true` using `two_re_inner_povm_diff_le` with `t = (√2)^(-1/2)`!
    let t : ℝ := (Real.sqrt (Real.sqrt 2))⁻¹
    have ht_pos : 0 < t := inv_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by norm_num)))
    have ht_inv_sq : t⁻¹ ^ 2 = Real.sqrt 2 := by
      dsimp only [t]; rw [inv_inv]; exact Real.sq_sqrt (Real.sqrt_nonneg 2)
    have ht_sq : t ^ 2 = Real.sqrt 2 / 2 := by
      dsimp only [t]; rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]
      have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp
      exact (Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)).symm
    have hbd0 := two_re_inner_povm_diff_le (hE_psd false) (hE_psd true) hE_sum
      (w false 2) (w false 0) ht_pos
    have hbd1 := two_re_inner_povm_diff_le (hE_psd false) (hE_psd true) hE_sum
      (w true 2) (w true 1) ht_pos
    rw [ht_sq, ht_inv_sq] at hbd0 hbd1
    rw [rotAliceSuccessProb_eq, Fintype.sum_bool, hprob true, hprob false]
    have hq0 := hquad_p false
    have hq1 := hquad_p true
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at hq0 hq1 ⊢
    have hsum_p0 := hnorm_w false
    have h1eq := hnorm_w_indep 1
    have h2eq := hnorm_w_indep 2
    rw [h1eq, h2eq] at hbd1
    have hsum_sq2 : Real.sqrt 2 * ‖w false 0‖ ^ 2 + Real.sqrt 2 * ‖w false 1‖ ^ 2 +
        Real.sqrt 2 * ‖w false 2‖ ^ 2 = Real.sqrt 2 := by
      rw [← mul_add, ← mul_add, hsum_p0, mul_one]
    linarith
  · -- Achievability: Alice sends `(1/2)|0⟩ + (1/2)|1⟩ + (1/√2)|2⟩` and measures in the
    -- `(1/√2)(|p⟩ ± |2⟩)` basis after learning `p` (`main.tex:776`).
    let A' := Fin 3 × Bool
    let initA' : EuclideanSpace ℂ A' := WithLp.toLp 2 fun qm =>
      if qm.2 = false then
        if qm.1 = 0 ∨ qm.1 = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0
    have hinitA' : ‖initA'‖ = 1 := by
      have hsq : ‖initA'‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [Fin.sum_univ_three, Fintype.sum_bool, initA', Bool.true_eq_false, ↓reduceIte,
          norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add]
        have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        have hhalf : ‖(2⁻¹ : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
        simp only [Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, ↓reduceIte, h2, hhalf]
        norm_num
      nlinarith [norm_nonneg initA']
    -- Projectors `P₀(p) = |v_{+}(p)⟩⟨v_{+}(p)|` where `|v_{+}(p)⟩ = (|p⟩ + |2⟩) / √2`.
    let vPlus : Bool → EuclideanSpace ℂ (Fin 3) := fun p => WithLp.toLp 2 fun q =>
      if q = boolToQutrit p ∨ q = 2 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    have hnorm_vPlus : ∀ p : Bool, ‖vPlus p‖ = 1 := by
      intro p
      have hsq : ‖vPlus p‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [vPlus]
        have hinv : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
            inv_pow, Real.sq_sqrt (by norm_num)]
          norm_num
        cases p with
        | false =>
          simp only [boolToQutrit_false, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
            ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), hinv]
          norm_num
        | true =>
          simp only [boolToQutrit_true, Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
            ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0), hinv]
          norm_num
      nlinarith [norm_nonneg (vPlus p)]
    have hproj_sq : ∀ p : Bool, pureState (vPlus p) * pureState (vPlus p) =
      pureState (vPlus p) := by
      intro p
      ext i j
      simp only [Matrix.mul_apply, pureState_apply]
      have hinner : (∑ k : Fin 3, ((vPlus p).ofLp i * star ((vPlus p).ofLp k)) *
            ((vPlus p).ofLp k * star ((vPlus p).ofLp j))) =
          ((vPlus p).ofLp i * star ((vPlus p).ofLp j)) *
            ∑ k : Fin 3, (vPlus p).ofLp k * star ((vPlus p).ofLp k) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [hinner]
      have h1 : ∑ k : Fin 3, (vPlus p).ofLp k * star ((vPlus p).ofLp k) = 1 := by
        have h := congrArg Complex.ofReal (by rw [hnorm_vPlus p]; norm_num : ‖vPlus p‖ ^ 2 = 1)
        rw [EuclideanSpace.norm_sq_eq] at h
        push_cast at h
        convert h using 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.mul_conj']
      rw [h1, mul_one]
    let measA' : POVM Bool A' :=
      { effect g := Matrix.of fun r c =>
          if r.2 = c.2 then
            if g = false then pureState (vPlus r.2) r.1 c.1
            else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus r.2)) r.1 c.1
          else 0
        posSemidef g := by
          let P : Matrix A' A' ℂ := Matrix.of fun r c =>
            if r.2 = c.2 then
              if g = false then pureState (vPlus r.2) r.1 c.1
              else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus r.2)) r.1 c.1
            else 0
          have hP : P = Pᴴ * P := by
            ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
            simp only [Matrix.mul_apply, conjTranspose_apply, P, of_apply]
            rw [Fintype.sum_prod_type]
            by_cases hp : p₁ = p₂
            · subst hp
              simp only [ite_true]
              have hc : ∀ (q : Fin 3) (p : Bool),
                  star (if p = p₁ then
                    if g = false then pureState (vPlus p) q q₁
                    else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p)) q q₁ else 0) *
                  (if p = p₁ then
                    if g = false then pureState (vPlus p) q q₂
                    else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p)) q q₂ else 0) =
                  if p = p₁ then
                    (if g = false then pureState (vPlus p₁) q₁ q
                      else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q₁ q) *
                    (if g = false then pureState (vPlus p₁) q q₂
                      else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q q₂)
                  else 0 := by
                intro q p
                by_cases h : p = p₁
                · subst h
                  cases g
                  · simp only [ite_true, pureState_apply, star_mul, star_star]
                  · simp only [Bool.true_eq_false, ite_false, ite_true, Matrix.sub_apply,
                      Matrix.one_apply, pureState_apply, star_sub, apply_ite star, star_one,
                      star_zero, star_mul, star_star]
                    by_cases hq : q = q₁
                    · subst hq; simp only [ite_true]
                    · have hq' : q₁ ≠ q := Ne.symm hq
                      simp only [hq, hq', ite_false]
                · simp [h]
              rw [Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => hc q p]
              have hcol : ∀ q : Fin 3,
                  (∑ p : Bool, if p = p₁ then
                    (if g = false then pureState (vPlus p₁) q₁ q
                      else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q₁ q) *
                    (if g = false then pureState (vPlus p₁) q q₂
                      else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q q₂)
                    else 0) =
                  (if g = false then pureState (vPlus p₁) q₁ q
                    else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q₁ q) *
                  (if g = false then pureState (vPlus p₁) q q₂
                    else ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) q q₂) := by
                intro q; simp [Finset.sum_ite_eq']
              rw [Finset.sum_congr rfl fun q _ => hcol q]
              cases g
              · simp only [ite_true]
                exact (congrFun (congrFun (hproj_sq p₁) q₁) q₂).symm
              · simp only [Bool.true_eq_false, ite_false]
                have hsq : ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) *
                    ((1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁)) =
                    (1 : Matrix (Fin 3) (Fin 3) ℂ) - pureState (vPlus p₁) := by
                  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul,
                    Matrix.one_mul, Matrix.mul_one, hproj_sq, sub_self, sub_zero]
                exact (congrFun (congrFun hsq q₁) q₂).symm
            · simp only [hp, ite_false]
              symm
              refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun p _ => ?_
              by_cases h1 : p = p₁
              · subst h1; simp [hp]
              · simp [h1]
          change P.PosSemidef
          rw [hP]
          exact Matrix.posSemidef_conjTranspose_mul_self P
        sum_effect := by
          rw [Fintype.sum_bool]
          ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
          simp only [Matrix.add_apply, of_apply, Matrix.sub_apply, Matrix.one_apply,
            Bool.true_eq_false, ite_false, ite_true]
          by_cases hp : p₁ = p₂
          · subst hp
            by_cases hq : q₁ = q₂
            · subst hq; simp
            · have hne : (q₁, p₁) ≠ (q₂, p₁) := fun heq => hq (Prod.mk.inj heq).1
              simp [hq, hne]
          · have hne : (q₁, p₁) ≠ (q₂, p₂) := fun heq => hp (Prod.mk.inj heq).2
            simp [hp, hne] }
    let S := CheatingAlice.ofFintype protocolReductionFromCKS A' initA' hinitA'
      (fun _ => permUnitary (Equiv.prodComm A' (Fin 3 × Bool)))
      (fun _ => permUnitary_mem_unitaryGroup _) measA'
    have hS : rotAliceSuccessProb protocolReductionFromCKS S = (2 + Real.sqrt 2) / 4 := by
      have hst : ∀ (qA : Fin 3) (pA : Bool) (qM : Fin 3) (mP y z p : Bool),
          (runRounds 2 (fun _ => permUnitary (Equiv.prodComm A' (Fin 3 × Bool)))
            protocolReductionFromCKS.unitaryB
            (prodState initA' (prodState (basisKet ((0 : Fin 3), false)) cksInitB))).ofLp
            ((qA, pA), (qM, mP), (y, z, p)) =
          if qM = 0 ∧ mP = false ∧ pA = p then
            ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * cksPhase qA y z p *
              (if qA = 0 ∨ qA = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
          else 0 := by
        intro qA pA qM mP y z p
        have h0 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
        have h1 : (Fin.last 1 : Fin 2) = 1 := rfl
        have h0' : ((Fin.last 0 : Fin 1).castSucc : Fin 2) = 0 := rfl
        rw [runRounds_succ, runRounds_succ, runRounds_zero]
        dsimp only [protocolReductionFromCKS_rounds, protocolReductionFromCKS_initA,
          protocolReductionFromCKS_initM, protocolReductionFromCKS_initB,
            protocolReductionFromCKS_unitaryA, protocolReductionFromCKS_unitaryB,
              protocolReductionFromCKS_measA, protocolReductionFromCKS_measB]
        simp only [h1, h0', h0, ↓reduceIte, liftB_one, applyMat_one]
        rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_cksBobUnitary,
          applyMat_liftA_permUnitary_apply]
        simp only [Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, prodState_apply,
          initA', basisKet_apply, cksInitB_apply]
        by_cases hc : qM = 0 ∧ mP = false ∧ pA = p
        · rcases hc with ⟨rfl, rfl, rfl⟩
          have hxor : xor pA pA = false := by cases pA <;> rfl
          simp only [hxor, and_self, ite_true, one_mul]
          ring
        · simp only [hc, ite_false]
          have hnot : ¬ (xor pA p = false ∧ (qM, mP) = (0, false)) := by
            rintro ⟨hxor, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            have hp : pA = p := by cases pA <;> cases p <;> simp_all
            exact hc ⟨rfl, rfl, hp⟩
          by_cases hxor : xor pA p = false
          · have hne : (qM, mP) ≠ (0, false) := fun heq => hnot ⟨hxor, heq⟩
            simp [hxor, hne]
          · simp [hxor]
      have hterm : ∀ y : Bool,
          protocolReductionFromCKS.aliceCheatProb S y y =
            if y then (5 + 2 * Real.sqrt 2) / 16 else (3 + 2 * Real.sqrt 2) / 16 := by
        intro y
        rw [TwoPartyProtocol.aliceCheatProb_ofFintype]
        rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
        have h8 : ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
            (8⁻¹ : ℂ) := by
          rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul]
          have h2 : (2 * Real.sqrt 2) * (2 * Real.sqrt 2) = 8 := by
            have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
            linarith
          rw [h2]; norm_num
        set ψ := runRounds 2 (fun _ => permUnitary (Equiv.prodComm A' (Fin 3 × Bool)))
          protocolReductionFromCKS.unitaryB
          (prodState initA' (prodState (basisKet ((0 : Fin 3), false)) cksInitB))
        have htr : ((measA'.effect y ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
              protocolReductionFromCKS.measB.effect y)) * pureState ψ).trace =
            (8⁻¹ : ℂ) * ∑ z : Bool, ∑ p : Bool,
              ∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
                measA'.effect y (q₁, p) (q₂, p) *
                  (cksPhase q₂ y z p *
                    (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                  star (cksPhase q₁ y z p *
                    (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by
          have hflat2 : ∀ g : (A' × (Fin 3 × Bool) × (Bool × (Bool × Bool))) → ℂ,
              (∑ i, g i) = ∑ q₁ : Fin 3, ∑ pA₁ : Bool, ∑ qM₁ : Fin 3, ∑ mP₁ : Bool,
                ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                  g ((q₁, pA₁), (qM₁, mP₁), (y₁, z₁, p₁)) := fun g => by
            simp only [A', Fintype.sum_prod_type]
          have hinner : ∀ (q₁ : Fin 3) (pA₁ : Bool) (qM₁ : Fin 3) (mP₁ y₁ z₁ p₁ : Bool),
              (∑ q₂ : Fin 3, ∑ pA₂ : Bool, ∑ qM₂ : Fin 3, ∑ mP₂ : Bool,
                ∑ y₂ : Bool, ∑ z₂ : Bool, ∑ p₂ : Bool,
                  (measA'.effect y (q₁, pA₁) (q₂, pA₂) *
                    ((if (qM₁, mP₁) = (qM₂, mP₂) then (1 : ℂ) else 0) *
                      (if (y₁, z₁, p₁) = (y₂, z₂, p₂) ∧ y₁ = y then 1 else 0))) *
                  ((if qM₂ = 0 ∧ mP₂ = false ∧ pA₂ = p₂ then
                      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * cksPhase q₂ y₂ z₂ p₂ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
                    else 0) *
                    star (if qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ then
                      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * cksPhase q₁ y₁ z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
                    else 0))) =
              if qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y then
                (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                  measA'.effect y (q₁, p₁) (q₂, p₁) *
                    (cksPhase q₂ y z₁ p₁ *
                      (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                    star (cksPhase q₁ y z₁ p₁ *
                      (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
              else 0 := by
            intro q₁ pA₁ qM₁ mP₁ y₁ z₁ p₁
            by_cases hc : qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y
            · rcases hc with ⟨hqm, hmp, hpA, hy1⟩
              subst hqm; subst hmp; subst pA₁; subst y₁
              simp only [and_self, and_true, ite_true]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₂ _ => ?_
              have hpA2 : ∀ (pA₂ : Bool) (qM₂ : Fin 3) (mP₂ y₂ z₂ p₂ : Bool),
                  (measA'.effect y (q₁, p₁) (q₂, pA₂) *
                    ((if (0, false) = (qM₂, mP₂) then (1 : ℂ) else 0) *
                      (if (y, z₁, p₁) = (y₂, z₂, p₂) then 1 else 0))) *
                  ((if qM₂ = 0 ∧ mP₂ = false ∧ pA₂ = p₂ then
                      ((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * cksPhase q₂ y₂ z₂ p₂ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
                    else 0) *
                    star (((2 * Real.sqrt 2 : ℝ) : ℂ)⁻¹ * cksPhase q₁ y z₁ p₁ *
                      (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))) =
                  if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ ∧ p₂ = p₁ then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂ qM₂ mP₂ y₂ z₂ p₂
                by_cases h2 : pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ ∧ p₂ = p₁
                · rcases h2 with ⟨hpA2, hqm2, hmp2, hy2, hz2, hp2⟩
                  subst pA₂; subst hqm2; subst hmp2; subst y₂; subst z₂; subst p₂
                  simp only [and_self, ite_true, mul_one, star_mul]
                  rw [← h8]; ring
                · simp only [h2, ite_false]
                  have hnot : ¬ ((0, false) = (qM₂, mP₂) ∧ (y, z₁, p₁) = (y₂, z₂, p₂) ∧
                      pA₂ = p₂) := by
                    rintro ⟨h1, h2a, h3⟩
                    rcases Prod.mk.inj h1 with ⟨h1a, h1b⟩
                    rcases Prod.mk.inj h2a with ⟨h2b, h2c⟩
                    rcases Prod.mk.inj h2c with ⟨h2d, h2e⟩
                    exact h2 ⟨h3.trans h2e.symm, h1a.symm, h1b.symm, h2b.symm, h2d.symm, h2e.symm⟩
                  by_cases h1 : (0, false) = (qM₂, mP₂)
                  · by_cases h2a : (y, z₁, p₁) = (y₂, z₂, p₂)
                    · have h3 : pA₂ ≠ p₂ := fun h3 => hnot ⟨h1, h2a, h3⟩
                      simp [h3]
                    · simp [h2a]
                  · simp [h1]
              rw [Finset.sum_congr rfl fun pA₂ _ => Finset.sum_congr rfl fun qM₂ _ =>
                Finset.sum_congr rfl fun mP₂ _ => Finset.sum_congr rfl fun y₂ _ =>
                Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun p₂ _ =>
                hpA2 pA₂ qM₂ mP₂ y₂ z₂ p₂]
              have hc1 : ∀ (pA₂ : Bool) (qM₂ : Fin 3) (mP₂ y₂ z₂ : Bool),
                  (∑ p₂ : Bool, if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ ∧ p₂ = p₁
                    then (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                    else 0) =
                  if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂ qM₂ mP₂ y₂ z₂
                by_cases h : pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁
                · simp [h, Finset.sum_ite_eq']
                · simp only [h, ite_false]
                  refine Finset.sum_eq_zero fun p₂ _ => ?_
                  have h' : ¬ (pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ ∧ p₂ = p₁) :=
                    fun ⟨a, b, c, d, e, _⟩ => h ⟨a, b, c, d, e⟩
                  simp [h']
              rw [Finset.sum_congr rfl fun pA₂ _ => Finset.sum_congr rfl fun qM₂ _ =>
                Finset.sum_congr rfl fun mP₂ _ => Finset.sum_congr rfl fun y₂ _ =>
                Finset.sum_congr rfl fun z₂ _ => hc1 pA₂ qM₂ mP₂ y₂ z₂]
              have hc2 : ∀ (pA₂ : Bool) (qM₂ : Fin 3) (mP₂ y₂ : Bool),
                  (∑ z₂ : Bool, if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁ then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                    else 0) =
                  if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂ qM₂ mP₂ y₂
                by_cases h : pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y
                · simp [h, Finset.sum_ite_eq']
                · simp only [h, ite_false]
                  refine Finset.sum_eq_zero fun z₂ _ => ?_
                  have h' : ¬ (pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y ∧ z₂ = z₁) :=
                    fun ⟨a, b, c, d, _⟩ => h ⟨a, b, c, d⟩
                  simp [h']
              rw [Finset.sum_congr rfl fun pA₂ _ => Finset.sum_congr rfl fun qM₂ _ =>
                Finset.sum_congr rfl fun mP₂ _ => Finset.sum_congr rfl fun y₂ _ =>
                hc2 pA₂ qM₂ mP₂ y₂]
              have hc3 : ∀ (pA₂ : Bool) (qM₂ : Fin 3) (mP₂ : Bool),
                  (∑ y₂ : Bool, if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                    else 0) =
                  if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂ qM₂ mP₂
                by_cases h : pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false
                · simp [h, Finset.sum_ite_eq']
                · simp only [h, ite_false]
                  refine Finset.sum_eq_zero fun y₂ _ => ?_
                  have h' : ¬ (pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false ∧ y₂ = y) :=
                    fun ⟨a, b, c, _⟩ => h ⟨a, b, c⟩
                  simp [h']
              rw [Finset.sum_congr rfl fun pA₂ _ => Finset.sum_congr rfl fun qM₂ _ =>
                Finset.sum_congr rfl fun mP₂ _ => hc3 pA₂ qM₂ mP₂]
              have hc4 : ∀ (pA₂ : Bool) (qM₂ : Fin 3),
                  (∑ mP₂ : Bool, if pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                    else 0) =
                  if pA₂ = p₁ ∧ qM₂ = 0 then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂ qM₂
                by_cases h : pA₂ = p₁ ∧ qM₂ = 0
                · simp [h, Finset.sum_ite_eq']
                · simp only [h, ite_false]
                  refine Finset.sum_eq_zero fun mP₂ _ => ?_
                  have h' : ¬ (pA₂ = p₁ ∧ qM₂ = 0 ∧ mP₂ = false) :=
                    fun ⟨a, b, _⟩ => h ⟨a, b⟩
                  simp [h']
              rw [Finset.sum_congr rfl fun pA₂ _ => Finset.sum_congr rfl fun qM₂ _ => hc4 pA₂ qM₂]
              have hc5 : ∀ pA₂ : Bool,
                  (∑ qM₂ : Fin 3, if pA₂ = p₁ ∧ qM₂ = 0 then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                    else 0) =
                  if pA₂ = p₁ then
                    (8⁻¹ : ℂ) * (measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
                  else 0 := by
                intro pA₂
                by_cases h : pA₂ = p₁
                · simp [h, Finset.sum_ite_eq']
                · simp [h]
              rw [Finset.sum_congr rfl fun pA₂ _ => hc5 pA₂]
              simp [Finset.sum_ite_eq']
            · simp only [hc, ite_false]
              refine Finset.sum_eq_zero fun q₂ _ => Finset.sum_eq_zero fun pA₂ _ =>
                Finset.sum_eq_zero fun qM₂ _ => Finset.sum_eq_zero fun mP₂ _ =>
                Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun z₂ _ =>
                Finset.sum_eq_zero fun p₂ _ => ?_
              by_cases h1 : qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁
              · have hy : y₁ ≠ y := fun hy => hc ⟨h1.1, h1.2.1, h1.2.2, hy⟩
                simp [hy]
              · simp [h1]
          have hdiag2 : ∀ i : A' × (Fin 3 × Bool) × (Bool × (Bool × Bool)),
              (((measA'.effect y ⊗ₖ ((1 : Matrix (Fin 3 × Bool) (Fin 3 × Bool) ℂ) ⊗ₖ
                protocolReductionFromCKS.measB.effect y)) * pureState ψ).diag i) =
              if i.2.1.1 = 0 ∧ i.2.1.2 = false ∧ i.1.2 = i.2.2.2.2 ∧ i.2.2.1 = y then
                (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                  measA'.effect y (i.1.1, i.2.2.2.2) (q₂, i.2.2.2.2) *
                    (cksPhase q₂ y i.2.2.2.1 i.2.2.2.2 *
                      (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                    star (cksPhase i.1.1 y i.2.2.2.1 i.2.2.2.2 *
                      (if i.1.1 = 0 ∨ i.1.1 = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
              else 0 := by
            intro ⟨⟨q₁, pA₁⟩, ⟨qM₁, mP₁⟩, ⟨y₁, z₁, p₁⟩⟩
            rw [Matrix.diag_apply, Matrix.mul_apply, hflat2]
            simp only [kroneckerMap_apply, Matrix.one_apply, pureState_apply,
              povm_basis_map_effect, ψ, hst]
            exact hinner q₁ pA₁ qM₁ mP₁ y₁ z₁ p₁
          rw [Matrix.trace, Finset.sum_congr rfl fun i _ => hdiag2 i, hflat2]
          have houter : ∀ q₁ : Fin 3,
              (∑ pA₁ : Bool, ∑ qM₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                if qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y then
                  (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                    measA'.effect y (q₁, p₁) (q₂, p₁) *
                      (cksPhase q₂ y z₁ p₁ *
                        (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                      star (cksPhase q₁ y z₁ p₁ *
                        (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                else 0) =
              (8⁻¹ : ℂ) * ∑ z₁ : Bool, ∑ p₁ : Bool, ∑ q₂ : Fin 3,
                measA'.effect y (q₁, p₁) (q₂, p₁) *
                  (cksPhase q₂ y z₁ p₁ *
                    (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                  star (cksPhase q₁ y z₁ p₁ *
                    (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by
            intro q₁
            have ha : ∀ pA₁ : Bool,
                (∑ qM₁ : Fin 3, ∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                  if qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y then
                    (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                      measA'.effect y (q₁, p₁) (q₂, p₁) *
                        (cksPhase q₂ y z₁ p₁ *
                          (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                        star (cksPhase q₁ y z₁ p₁ *
                          (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                  else 0) =
                ∑ z₁ : Bool, (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                  measA'.effect y (q₁, pA₁) (q₂, pA₁) *
                    (cksPhase q₂ y z₁ pA₁ *
                      (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                    star (cksPhase q₁ y z₁ pA₁ *
                      (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) := by
              intro pA₁
              have h1 : ∀ qM₁ : Fin 3,
                  (∑ mP₁ : Bool, ∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                    if qM₁ = 0 ∧ mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y then
                      (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                        measA'.effect y (q₁, p₁) (q₂, p₁) *
                          (cksPhase q₂ y z₁ p₁ *
                            (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                          star (cksPhase q₁ y z₁ p₁ *
                            (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                    else 0) =
                  if qM₁ = 0 then
                    ∑ z₁ : Bool, (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                      measA'.effect y (q₁, pA₁) (q₂, pA₁) *
                        (cksPhase q₂ y z₁ pA₁ *
                          (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                        star (cksPhase q₁ y z₁ pA₁ *
                          (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                  else 0 := by
                intro qM₁
                by_cases hq : qM₁ = 0
                · subst hq
                  simp only [true_and, ite_true]
                  have hmP : ∀ mP₁ : Bool,
                      (∑ y₁ : Bool, ∑ z₁ : Bool, ∑ p₁ : Bool,
                        if mP₁ = false ∧ pA₁ = p₁ ∧ y₁ = y then
                          (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                            measA'.effect y (q₁, p₁) (q₂, p₁) *
                              (cksPhase q₂ y z₁ p₁ *
                                (if q₂ = 0 ∨ q₂ =
                                  1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                              star (cksPhase q₁ y z₁ p₁ *
                                (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                        else 0) =
                      if mP₁ = false then
                        ∑ z₁ : Bool, (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                          measA'.effect y (q₁, pA₁) (q₂, pA₁) *
                            (cksPhase q₂ y z₁ pA₁ *
                              (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                            star (cksPhase q₁ y z₁ pA₁ *
                              (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                      else 0 := by
                    intro mP₁
                    cases mP₁
                    · simp only [true_and, ite_true]
                      have hy : ∀ y₁ : Bool,
                          (∑ z₁ : Bool, ∑ p₁ : Bool,
                            if pA₁ = p₁ ∧ y₁ = y then
                              (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                                measA'.effect y (q₁, p₁) (q₂, p₁) *
                                  (cksPhase q₂ y z₁ p₁ *
                                    (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ)
                                      else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                                  star (cksPhase q₁ y z₁ p₁ *
                                    (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ)
                                      else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                            else 0) =
                          if y₁ = y then
                            ∑ z₁ : Bool, (8⁻¹ : ℂ) * ∑ q₂ : Fin 3,
                              measA'.effect y (q₁, pA₁) (q₂, pA₁) *
                                (cksPhase q₂ y z₁ pA₁ *
                                  (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ)
                                    else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                                star (cksPhase q₁ y z₁ pA₁ *
                                  (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ)
                                    else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))
                          else 0 := by
                        intro y₁
                        by_cases hy1 : y₁ = y
                        · subst hy1
                          simp only [and_true, ite_true]
                          refine Finset.sum_congr rfl fun z₁ _ => ?_
                          simp [Finset.sum_ite_eq]
                        · simp [hy1]
                      simp_rw [hy]
                      simp [Finset.sum_ite_eq']
                    · simp
                  simp_rw [hmP]; simp
                · simp [hq]
              simp_rw [h1]; simp [Finset.sum_ite_eq']
            simp_rw [ha]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun z₁ _ => ?_
            rw [Finset.mul_sum]
          simp_rw [houter, ← Finset.mul_sum]
          congr 1
          trans (∑ z₁ : Bool, ∑ q₁ : Fin 3, ∑ p₁ : Bool, ∑ q₂ : Fin 3,
            measA'.effect y (q₁, p₁) (q₂, p₁) *
              (cksPhase q₂ y z₁ p₁ *
                (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
              star (cksPhase q₁ y z₁ p₁ *
                (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)))
          · exact Finset.sum_comm
          · exact Finset.sum_congr rfl fun z₁ _ => Finset.sum_comm
        rw [htr]
        have hval : ∀ (z p : Bool),
            (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
              measA'.effect y (q₁, p) (q₂, p) *
                (cksPhase q₂ y z p *
                  (if q₂ = 0 ∨ q₂ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)) *
                star (cksPhase q₁ y z p *
                  (if q₁ = 0 ∨ q₁ = 1 then (2⁻¹ : ℂ) else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹))) =
            ((if y then 5 + 2 * Real.sqrt 2 else 3 + 2 * Real.sqrt 2 : ℝ) : ℂ) / 8 := by
          intro z p
          have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
            exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
          have hsq3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
            rw [pow_succ, hsq2]
          have hsq4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
            have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
            rw [h4, hsq2]; norm_num
          have hinv_eq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
            have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
            field_simp
            exact hsq2.symm
          have hst_div : star (((Real.sqrt 2 : ℝ) : ℂ) / 2) = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
            rw [star_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat]
          have hsc : ∀ c : Fin 3 → ℂ,
              (∑ q₁ : Fin 3, ∑ q₂ : Fin 3,
                measA'.effect y (q₁, p) (q₂, p) * c q₂ * star (c q₁)) =
              if y = false then
                (∑ q : Fin 3, star ((vPlus p).ofLp q) * c q) *
                  star (∑ q : Fin 3, star ((vPlus p).ofLp q) * c q)
              else
                (∑ q : Fin 3, c q * star (c q)) -
                  (∑ q : Fin 3, star ((vPlus p).ofLp q) * c q) *
                    star (∑ q : Fin 3, star ((vPlus p).ofLp q) * c q) := by
            intro c
            cases y
            · simp only [measA', of_apply, pureState_apply, ite_true, star_sum, star_mul,
                star_star, Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
            · simp only [measA', of_apply, Matrix.sub_apply, Matrix.one_apply, pureState_apply,
                Bool.true_eq_false, ite_false, ite_true, sub_mul, Finset.sum_sub_distrib,
                star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun q₁ _ => ?_
                have hq : ∀ q₂ : Fin 3,
                    (if q₁ = q₂ then (1 : ℂ) else 0) * c q₂ * star (c q₁) =
                    if q₂ = q₁ then c q₁ * star (c q₁) else 0 := by
                  intro q₂
                  by_cases h : q₂ = q₁
                  · subst h; simp
                  · have h' : q₁ ≠ q₂ := Ne.symm h; simp [h, h']
                simp_rw [hq]; simp [Finset.sum_ite_eq']
              · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => by ring
          rw [hsc]
          have hst_half : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
          simp only [Fin.sum_univ_three, vPlus, cksPhase_apply]
          cases y
          · cases z <;> cases p <;>
              (simp only [boolToQutrit_false, boolToQutrit_true, Fin.isValue, Fin.reduceEq,
                 Bool.false_eq_true, or_self, or_true, or_false, ↓reduceIte, zero_mul, one_mul,
                 neg_mul, mul_neg, add_zero, zero_add, star_zero, star_neg, star_add,
                 star_mul, hinv_eq, hst_div, hst_half, Complex.ofReal_add, Complex.ofReal_mul,
                 Complex.ofReal_ofNat];
               ring_nf; rw [hsq3, hsq4, hsq2]; ring)
          · cases z <;> cases p <;>
              (simp only [boolToQutrit_false, boolToQutrit_true, Fin.isValue, Fin.reduceEq,
                 Bool.false_eq_true, Bool.true_eq_false, or_self, or_true, or_false, ↓reduceIte,
                 zero_mul, one_mul, neg_mul, mul_neg, add_zero, zero_add, star_zero, star_neg,
                 star_add, star_mul, hinv_eq, hst_div, hst_half, Complex.ofReal_add,
                 Complex.ofReal_mul, Complex.ofReal_ofNat];
               ring_nf; rw [hsq3, hsq4, hsq2]; ring)
        simp_rw [hval]
        cases y <;>
          (simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Complex.mul_re,
            Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.inv_re,
            Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat, Complex.inv_im,
            Complex.ofReal_im, Complex.div_ofNat_im, Complex.add_im];
            ring)
      rw [rotAliceSuccessProb_eq, Fintype.sum_bool, hterm true, hterm false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
    exact hS ▸ rotAliceSuccessProb_le_cheatingProb protocolReductionFromCKS S


end Papers.arxiv_2507_04015
