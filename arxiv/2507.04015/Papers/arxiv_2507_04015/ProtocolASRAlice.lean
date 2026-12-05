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

public import Papers.arxiv_2507_04015.ProtocolASRAliceUpper

/-!
# Cheating Alice Analysis for Protocol 4 (Theorem C.1)

Proves Theorem C.1 (`main.tex:795-814`): for every `N ≥ 2`, the optimal cheating probability of a
dishonest Alice in Protocol 4 (`protocolASR N hN`) is exactly `(2 + √2) / 4 = cos²(π/8)`,
combining the general upper bound from `ProtocolASRAliceUpper.lean` with an explicit Helstrom
achieving strategy.

## Main results

* `protocolASR_aliceCheatingProb_ge`: `(2 + √2) / 4 ≤ rotAliceCheatingProb (protocolASR N hN)`.
* `protocolASR_aliceCheatingProb`: Theorem C.1 (`P_A^* = (2 + √2)/4` for all `N ≥ 2`).
* `protocolASR_aliceCheatingProb_cos`: Theorem C.1 in trigonometric form (`P_A^* = cos²(π/8)`).
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-- Lower bound of Theorem C.1 (`main.tex:795-814`): for every `N ≥ 2`, cheating Alice achieves
success probability `(2 + √2) / 4` via the single-copy Helstrom measurement on site `j₀`. -/
theorem protocolASR_aliceCheatingProb_ge (N : ℕ) (hN : 2 ≤ N) :
    (2 + Real.sqrt 2) / 4 ≤ rotAliceCheatingProb (protocolASR N hN) := by
  classical
  let _ : DecidableEq (ASRA N) := (protocolASR N hN).decEqA
  let _ : DecidableEq (ASRMsg N) := (protocolASR N hN).decEqM
  let _ : DecidableEq (ASRB N) := (protocolASR N hN).decEqB
  -- Achievability: Alice keeps `QReg N` in Round 1 (leaving `sr = defaultSR N hN`),
  -- stores `p_{j₀}` in Round 2, and performs the single-copy Helstrom measurement on site `j₀`.
  let sr0 := defaultSR N hN
  let j0 : Fin N := untestedIndex sr0.1 sr0.2
  let A' := QReg N × Bool
  let swapQ : (A' × ASRMsg N) ≃ (A' × ASRMsg N) :=
    { toFun := fun ⟨⟨qA, pA⟩, ⟨qM, sr, xp⟩⟩ => ((qM, pA), (qA, sr, xp))
      invFun := fun ⟨⟨qA, pA⟩, ⟨qM, sr, xp⟩⟩ => ((qM, pA), (qA, sr, xp))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => rfl }
  let copyP : (A' × ASRMsg N) ≃ (A' × ASRMsg N) :=
    { toFun := fun ⟨⟨qA, pA⟩, ⟨qM, sr, xS, pM⟩⟩ => ((qA, xor pA pM), (qM, sr, xS, pM))
      invFun := fun ⟨⟨qA, pA⟩, ⟨qM, sr, xS, pM⟩⟩ => ((qA, xor pA pM), (qM, sr, xS, pM))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩ => by simp }
  let sitePOVM (p : Bool) (g : Bool) : Matrix QubitPair QubitPair ℂ :=
    if g then (1 : Matrix QubitPair QubitPair ℂ) - pureState (asrAliceOptKet p)
    else pureState (asrAliceOptKet p)
  have hsite_psd : ∀ p g, (sitePOVM p g).PosSemidef := by
    intro p g
    cases g
    · exact posSemidef_pureState _
    · let ψ := asrAliceOptKet p
      have hsq : pureState ψ * pureState ψ = pureState ψ := by
        ext u v; simp only [Matrix.mul_apply, pureState_apply]
        have h1 : (∑ k : QubitPair,
              (ψ.ofLp u * star (ψ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp v))) =
            (ψ.ofLp u * star (ψ.ofLp v)) * ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have hn : ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) = 1 := by
          have hn0 : ‖ψ‖ ^ 2 = 1 := by rw [norm_asrAliceOptKet p, one_pow]
          have hC := congrArg Complex.ofReal hn0
          rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
          convert hC using 1
          refine Finset.sum_congr rfl fun k _ => by rw [Complex.star_def, Complex.mul_conj']
        rw [hn, mul_one]
      have hsub : (1 : Matrix QubitPair QubitPair ℂ) - pureState ψ =
          ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ)ᴴ *
            ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (posSemidef_pureState ψ).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq, sub_self,
          sub_zero]
      dsimp only [sitePOVM, ite_true]
      rw [hsub]
      exact Matrix.posSemidef_conjTranspose_mul_self _
  let qEff (p g : Bool) : Matrix (QReg N) (QReg N) ℂ :=
    tensorMat fun i => if i = j0 then sitePOVM p g else 1
  let measA' : POVM Bool A' :=
    { effect := fun g => Matrix.of fun a₁ a₂ => if a₁.2 = a₂.2 then qEff a₁.2 g a₁.1 a₂.1 else 0
      posSemidef := fun g => by
        have hblk : (Matrix.of fun a₁ a₂ : A' =>
              if a₁.2 = a₂.2 then qEff a₁.2 g a₁.1 a₂.1 else 0) =
            ∑ p : Bool, (qEff p g ⊗ₖ pureState (basisKet p)) := by
          ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
          simp only [Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
            basisKet_apply]
          by_cases hp : p₁ = p₂
          · subst hp; simp only [ite_true]
            symm
            rw [Finset.sum_eq_single p₁]
            · simp
            · intro p _ hne; simp [Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hp, ite_false]; symm
            refine Finset.sum_eq_zero fun p _ => ?_
            by_cases h1 : p₁ = p
            · subst h1; simp [Ne.symm hp]
            · simp [h1]
        rw [hblk]
        refine Matrix.posSemidef_sum Finset.univ fun p _ => ?_
        refine (tensorMat_posSemidef fun i => ?_).kronecker (posSemidef_pureState _)
        split_ifs
        · exact hsite_psd p g
        · exact PosSemidef.one
      sum_effect := by
        ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
        simp only [Matrix.sum_apply, Fintype.sum_bool, Matrix.of_apply, Matrix.one_apply]
        by_cases hp : p₁ = p₂
        · subst hp; simp only [ite_true, Prod.mk.injEq, and_true]
          have hq1 : qEff p₁ true + qEff p₁ false = 1 := by
            dsimp only [qEff]
            have hupd : ∀ g, (fun i => if i = j0 then sitePOVM p₁ g else 1) =
                Function.update (fun _ : Fin N => (1 : Matrix QubitPair QubitPair ℂ)) j0
                  (sitePOVM p₁ g) := fun g => by
              funext i; by_cases h : i = j0 <;> simp [h]
            rw [hupd true, hupd false, ← tensorMat_update_add]
            have hs : sitePOVM p₁ true + sitePOVM p₁ false = 1 := by
              simp [sitePOVM]
            rw [hs]
            convert tensorMat_one N using 2
            funext i; by_cases h : i = j0 <;> simp [h]
          have h := congrFun (congrFun hq1 q₁) q₂
          simpa only [Matrix.add_apply, Matrix.one_apply] using h
        · have hne : (q₁, p₁) ≠ (q₂, p₂) := fun h => hp (Prod.mk.inj h).2
          simp [hp, hne] }
  let uA' : Fin 3 → Matrix (A' × ASRMsg N) (A' × ASRMsg N) ℂ := fun r =>
    if r = 0 then 1 else if r = 1 then permUnitary swapQ else permUnitary copyP
  have huA' : ∀ r, uA' r ∈ unitaryGroup (A' × ASRMsg N) ℂ := fun r => by
    by_cases h0 : r = 0
    · simp only [uA', h0, ite_true]; exact one_mem _
    · by_cases h1 : r = 1
      · subst h1; simp only [uA', show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
        exact permUnitary_mem_unitaryGroup swapQ
      · simp only [uA', h0, h1, ite_false]; exact permUnitary_mem_unitaryGroup copyP
  let initA' : EuclideanSpace ℂ A' := basisKet (fun _ => (false, false), false)
  let S := CheatingAlice.ofFintype (protocolASR N hN) A' initA' (norm_basisKet _) uA' huA' measA'
  have hS : rotAliceSuccessProb (protocolASR N hN) S = (2 + Real.sqrt 2) / 4 := by
    set ψf : EuclideanSpace ℂ (A' × (ASRMsg N × ASRB N)) :=
      runRounds 3 uA' (protocolASR N hN).unitaryB
        (prodState initA' (prodState (protocolASR N hN).initM (protocolASR N hN).initB))
    have hψf : ∀ (qA : QReg N) (pA : Bool) (m : ASRMsg N) (b : ASRB N),
        ψf.ofLp ((qA, pA), m, b) =
          if pA = b.2.2.1 j0 ∧
             m = (fun _ => (false, false), sr0,
               (fun k => b.2.1 (testedIndex sr0.1 k), b.2.2.1 j0)) ∧
             b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = sr0 then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (prodKet (fun i => asrPsi (b.2.1 i))).ofLp qA
          else 0 := by
      intro qA pA ⟨qM, srM, xSM, pM⟩ ⟨qB, xB, pB, srB⟩
      dsimp only [ψf]
      change (runRounds 3 uA'
          (fun r => if r = 0 then permUnitary (asrBobEquiv0 N)
            else if r = 1 then permUnitary (asrBobEquiv1 N hN) else 1)
          (prodState initA'
            (prodState (basisKet (defaultASRMsg N hN)) (asrInitB N hN)))).ofLp
          ((qA, pA), (qM, srM, xSM, pM), (qB, xB, pB, srB)) = _
      rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
      have h20 : (Fin.last 2 : Fin 3) ≠ 0 := by decide
      have h21 : (Fin.last 2 : Fin 3) ≠ 1 := by decide
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
      have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
      have huA0 : uA' 0 = 1 := by simp [uA']
      have huA1 : uA' 1 = permUnitary swapQ := by simp [uA', h10]
      have huA2 : uA' (Fin.last 2) = permUnitary copyP := by simp [uA']
      simp only [h11, h00, h20, h21, h10, huA0, huA1, huA2, ↓reduceIte, liftA_one, liftB_one,
        applyMat_one]
      rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
        applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
      simp only [copyP, asrBobEquiv1_symm_apply, swapQ,
        asrBobEquiv0_symm_apply, Equiv.coe_fn_symm_mk,
        prodState_apply, initA', basisKet_apply, defaultASRMsg_eq, asrInitB_apply, prodKet_apply]
      have hbx : ∀ a b : Bool, xor a b = false ↔ a = b := by
        intro a b; cases a <;> cases b <;> decide
      have hx0 : ∀ a b : TestAnn N, xorTestAnn a b = (fun _ => (false, false)) ↔ a = b := by
        intro a b
        constructor
        · intro h; funext k
          have hk := congrFun h k
          simp only [xorTestAnn_apply, Prod.mk.injEq, hbx] at hk
          exact Prod.ext hk.1 hk.2
        · intro h; subst h; funext k; simp [xorTestAnn_apply]
      have hsw : ∀ u v : TestSubset N × UntestedIdx N,
          Equiv.swap (defaultSR N hN) u v = defaultSR N hN ↔ v = u := by
        intro u v
        constructor
        · intro h; have := congrArg (Equiv.swap (defaultSR N hN) u) h; simpa using this
        · intro h; subst h; simp
      by_cases hc : pA = pB j0 ∧
          (qM, srM, xSM, pM) = (fun _ => (false, false), sr0,
            fun k => xB (testedIndex sr0.1 k), pB j0) ∧
          qB = (fun _ => (false, false)) ∧ srB = sr0
      · rcases hc with ⟨hpA, hm, hqB, hsrB⟩
        rcases Prod.mk.inj hm with ⟨hqM, hm'⟩
        rcases Prod.mk.inj hm' with ⟨hsrM, hm''⟩
        rcases Prod.mk.inj hm'' with ⟨hxSM, hpM⟩
        subst hpA hqM hsrM hxSM hpM hqB hsrB
        simp [sr0, j0, hx0]
      · simp only [hc, ite_false]
        by_cases h1 : qM = (fun _ => (false, false)) ∧ xor pA pM = false
        · by_cases h2 : qB = (fun _ => (false, false)) ∧ srM = sr0 ∧
              xorTestAnn xSM (fun k => xB (testedIndex srM.1 k)) = (fun _ => (false, false)) ∧
              xor pM (pB (untestedIndex srM.1 srM.2)) = false
          · by_cases h3 : Equiv.swap (defaultSR N hN) srM srB = defaultSR N hN
            · exfalso
              rcases h1 with ⟨hqM, hp1⟩
              rcases h2 with ⟨hqB, hsrM, hx1, hp2⟩
              have hsrB : srB = srM := (hsw srM srB).mp h3
              subst hsrM
              have hpM : pM = pB j0 := (hbx _ _).mp hp2
              have hpA : pA = pM := (hbx _ _).mp hp1
              have hxS : xSM = fun k => xB (testedIndex sr0.1 k) := (hx0 _ _).mp hx1
              exact hc ⟨hpA.trans hpM, Prod.ext hqM (Prod.ext rfl (Prod.ext hxS hpM)), hqB, hsrB⟩
            · simp [h3]
          · have h2' : ¬ (qB, srM, xorTestAnn xSM (fun k => xB (testedIndex srM.1 k)),
                xor pM (pB (untestedIndex srM.1 srM.2))) =
                (fun _ => (false, false), defaultSR N hN, fun _ => (false, false), false) := by
              intro heq
              rcases Prod.mk.inj heq with ⟨a, b⟩
              rcases Prod.mk.inj b with ⟨c, d⟩
              rcases Prod.mk.inj d with ⟨e, f⟩
              exact h2 ⟨a, c, e, f⟩
            simp [h2']
        · have h1' : ¬ (qM, xor pA pM) = (fun _ => (false, false), false) := by
            intro heq; rcases Prod.mk.inj heq with ⟨a, b⟩; exact h1 ⟨a, b⟩
          simp [h1']
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
    have hc8 : ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt h8pos)]
    have hprob_y : ∀ y : Bool,
        (protocolASR N hN).aliceCheatProb S y y =
          ((8 : ℝ) ^ N)⁻¹ *
            ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
              if selectBit (x j0) (p j0) = y then
                (star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM (p j0) y *ᵥ (asrPsi (x j0)).ofLp)).re
              else 0 := by
      intro y
      have hSprob : (protocolASR N hN).aliceCheatProb S y y =
          jointProb measA' (asrMeasB N) ψf y y :=
        TwoPartyProtocol.aliceCheatProb_ofFintype (protocolASR N hN) A' initA'
          (norm_basisKet _) uA' huA' measA' y y
      rw [hSprob, jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect,
        trace_mul_pureState]
      dsimp only
      have hmeasB : ∀ b₁ b₂ : ASRB N,
          (asrMeasB N).effect y b₁ b₂ =
            if b₁ = b₂ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then 1 else 0 :=
        fun b₁ b₂ => by
          rw [asrMeasB_eq]
          exact @povm_basis_map_effect (ASRB N) Bool _ (Classical.decEq _) _ _ _ y b₁ b₂
      have hfac : ∀ (x : Fin N → Bool × Bool) (pj : Bool),
          star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
            (qEff pj y *ᵥ (prodKet (fun i => asrPsi (x i))).ofLp) =
          star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM pj y *ᵥ (asrPsi (x j0)).ofLp) := by
        intro x pj
        have hprod : ∀ M : Fin N → Matrix QubitPair QubitPair ℂ,
            star (prodKet (fun i => asrPsi (x i))).ofLp ⬝ᵥ
              (tensorMat M *ᵥ (prodKet (fun i => asrPsi (x i))).ofLp) =
            ∏ i : Fin N, star (asrPsi (x i)).ofLp ⬝ᵥ (M i *ᵥ (asrPsi (x i)).ofLp) := by
          intro M
          simp only [dotProduct, mulVec, tensorMat_apply, prodKet_apply, Pi.star_apply, star_prod]
          have h1 : ∀ q₁ : QReg N,
              (∏ i : Fin N, star ((asrPsi (x i)).ofLp (q₁ i))) *
                ∑ q₂ : QReg N, (∏ i : Fin N, M i (q₁ i) (q₂ i)) *
                  ∏ i : Fin N, (asrPsi (x i)).ofLp (q₂ i) =
              ∏ i : Fin N, star ((asrPsi (x i)).ofLp (q₁ i)) *
                ∑ b : QubitPair, M i (q₁ i) b * (asrPsi (x i)).ofLp b := by
            intro q₁; rw [Finset.prod_mul_distrib]; congr 1; rw [Fintype.prod_sum]
            refine Finset.sum_congr rfl fun q₂ _ => Finset.prod_mul_distrib.symm
          simp_rw [h1]
          exact (Fintype.prod_sum (fun i a =>
            star ((asrPsi (x i)).ofLp a) * ∑ b : QubitPair, M i a b * (asrPsi (x i)).ofLp b)).symm
        rw [hprod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j0)]
        simp only [ite_true]
        have hrest : ∏ i ∈ Finset.univ.erase j0,
            star (asrPsi (x i)).ofLp ⬝ᵥ
              ((if i = j0 then sitePOVM pj y else 1) *ᵥ (asrPsi (x i)).ofLp) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have hne : i ≠ j0 := Finset.ne_of_mem_erase hi
          simp only [hne, ite_false, Matrix.one_mulVec]
          have hC := congrArg Complex.ofReal
            (by rw [norm_asrPsi (x i), one_pow] : ‖asrPsi (x i)‖ ^ 2 = 1)
          rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
          convert hC using 1
          simp only [dotProduct, Pi.star_apply]
          refine Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.conj_mul']
        rw [hrest, mul_one]
      -- Direct trace computation using `hψf`!
      let e : (A' × (ASRMsg N × ASRB N)) ≃
          (((Fin N → Bool × Bool) × (Fin N → Bool) × QReg N) ×
            (Bool × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N))) :=
        { toFun := fun ⟨⟨qA, pA⟩, m, ⟨qB, x, p, srB⟩⟩ => ((x, p, qA), (pA, m, qB, srB))
          invFun := fun ⟨⟨x, p, qA⟩, ⟨pA, m, qB, srB⟩⟩ => ((qA, pA), m, (qB, x, p, srB))
          left_inv := fun ⟨⟨_, _⟩, _, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
      have hmv : ∀ (qA : QReg N) (pA : Bool) (m : ASRMsg N) (b : ASRB N),
          ((measA'.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
            (asrMeasB N).effect y)) *ᵥ ψf.ofLp) ((qA, pA), m, b) =
          if pA = b.2.2.1 j0 ∧
             m = (fun _ => (false, false), sr0,
               (fun k => b.2.1 (testedIndex sr0.1 k), b.2.2.1 j0)) ∧
             b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = sr0 ∧
             selectBit (b.2.1 j0) (b.2.2.1 j0) = y then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
              (qEff pA y *ᵥ (prodKet (fun i => asrPsi (b.2.1 i))).ofLp) qA
          else 0 := by
        intro qA pA m b
        simp only [mulVec, dotProduct]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ a₂ : A',
            (∑ mb₂ : ASRMsg N × ASRB N,
              (measA'.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
                (asrMeasB N).effect y)) ((qA, pA), m, b) (a₂, mb₂) *
              ψf.ofLp (a₂, mb₂)) =
            if a₂.2 = pA ∧ selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              qEff pA y qA a₂.1 * ψf.ofLp (a₂, m, b)
            else 0 := by
          intro a₂
          by_cases h : a₂.2 = pA ∧ selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
              (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y
          · rcases h with ⟨hp, hs⟩
            simp only [hp, hs, and_self, ite_true]
            rw [Finset.sum_eq_single (m, b)]
            · simp only [kroneckerMap_apply, measA', Matrix.of_apply, Matrix.one_apply, ite_true]
              rw [hmeasB b b]; simp [hp, hs]
            · intro ⟨m₂, b₂⟩ _ hne
              simp only [kroneckerMap_apply, Matrix.one_apply]
              rw [hmeasB b b₂]
              by_cases hm : m = m₂
              · have hb : b ≠ b₂ := fun hb => hne (Prod.ext hm.symm hb.symm)
                simp [hm, hb]
              · simp [hm]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [h, ite_false]
            refine Finset.sum_eq_zero fun mb₂ _ => ?_
            simp only [kroneckerMap_apply, measA', Matrix.of_apply, Matrix.one_apply]
            rw [hmeasB b mb₂.2]
            by_cases hp : pA = a₂.2
            · have hs : selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                  (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) ≠ y :=
                fun hs => h ⟨hp.symm, hs⟩
              simp [hs]
            · simp [hp]
        trans (∑ a₂ : A',
            if a₂.2 = pA ∧ selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
              qEff pA y qA a₂.1 * ψf.ofLp (a₂, m, b)
            else 0)
        · exact Finset.sum_congr rfl fun a₂ _ => h1 a₂
        rw [Fintype.sum_prod_type]
        by_cases hs : selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
            (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y
        · have hcol : ∀ q₂ : QReg N,
              (∑ p₂ : Bool,
                if p₂ = pA ∧ selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
                    (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) = y then
                  qEff pA y qA q₂ * ψf.ofLp ((q₂, p₂), m, b)
                else 0) = qEff pA y qA q₂ * ψf.ofLp ((q₂, pA), m, b) := by
            intro q₂
            rw [Finset.sum_eq_single pA]
            · simp [hs]
            · intro p₂ _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          trans (∑ q₂ : QReg N, qEff pA y qA q₂ * ψf.ofLp ((q₂, pA), m, b))
          · exact Finset.sum_congr rfl fun q₂ _ => hcol q₂
          simp_rw [hψf]
          by_cases hc : pA = b.2.2.1 j0 ∧
              m = (fun _ => (false, false), sr0,
                (fun k => b.2.1 (testedIndex sr0.1 k), b.2.2.1 j0)) ∧
              b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = sr0
          · rcases hc with ⟨h1, h2, h3, h4⟩
            have hs0 : selectBit (b.2.1 j0) (b.2.2.1 j0) = y := by
              simpa [j0, h4] using hs
            simp only [h1, h2, h3, h4, hs0, and_self, ite_true, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q₂ _ => by ring
          · have hc' : ¬ (pA = b.2.2.1 j0 ∧
                m = (fun _ => (false, false), sr0,
                  (fun k => b.2.1 (testedIndex sr0.1 k), b.2.2.1 j0)) ∧
                b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = sr0 ∧
                selectBit (b.2.1 j0) (b.2.2.1 j0) = y) :=
              fun ⟨a, b, c, d, _⟩ => hc ⟨a, b, c, d⟩
            simp [hc, hc']
        · have hc' : ¬ (pA = b.2.2.1 j0 ∧
              m = (fun _ => (false, false), sr0,
                (fun k => b.2.1 (testedIndex sr0.1 k), b.2.2.1 j0)) ∧
              b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = sr0 ∧
              selectBit (b.2.1 j0) (b.2.2.1 j0) = y) := by
            rintro ⟨_, _, _, h4, h5⟩
            exact hs (by simpa [j0, h4] using h5)
          simp [hs, hc']
      have htr : star ψf.ofLp ⬝ᵥ
          ((measA'.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
            (asrMeasB N).effect y)) *ᵥ ψf.ofLp) =
          (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
            ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
              if selectBit (x j0) (p j0) = y then
                star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM (p j0) y *ᵥ (asrPsi (x j0)).ofLp)
              else 0 := by
        simp only [dotProduct, Pi.star_apply]
        trans (∑ z, star (ψf.ofLp (e.symm z)) *
            ((measA'.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
              (asrMeasB N).effect y)) *ᵥ ψf.ofLp) (e.symm z))
        · exact (Equiv.sum_comp e.symm _).symm
        rw [Fintype.sum_prod_type]
        have hfix : ∀ u : (Fin N → Bool × Bool) × (Fin N → Bool) × QReg N,
            (∑ v : Bool × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N),
              star (ψf.ofLp (e.symm (u, v))) *
                ((measA'.effect y ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
                  (asrMeasB N).effect y)) *ᵥ ψf.ofLp) (e.symm (u, v))) =
            if selectBit (u.1 j0) (u.2.1 j0) = y then
              (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
                (star ((prodKet (fun i => asrPsi (u.1 i))).ofLp u.2.2) *
                  (qEff (u.2.1 j0) y *ᵥ (prodKet (fun i => asrPsi (u.1 i))).ofLp) u.2.2)
            else 0 := by
          intro ⟨x, p, qA⟩
          let v₀ : Bool × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N) :=
            (p j0, (fun _ => (false, false), sr0, (fun k => x (testedIndex sr0.1 k), p j0)),
              fun _ => (false, false), sr0)
          by_cases hs : selectBit (x j0) (p j0) = y
          · simp only [hs, ite_true]
            rw [Finset.sum_eq_single v₀]
            · simp only [e, Equiv.coe_fn_symm_mk]
              rw [hψf, hmv]
              simp only [v₀, hs, and_self, ite_true, star_mul]
              calc star ((prodKet fun i => asrPsi (x i)).ofLp qA) *
                    star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                    (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                      (qEff (p j0) y *ᵥ (prodKet fun i => asrPsi (x i)).ofLp) qA)
                  = ((((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) *
                      star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹)) *
                    (star ((prodKet fun i => asrPsi (x i)).ofLp qA) *
                      (qEff (p j0) y *ᵥ (prodKet fun i => asrPsi (x i)).ofLp) qA) := by ring
                _ = _ := by rw [hc8]
            · intro ⟨v1, v2, v3, v4⟩ _ hne
              simp only [e, Equiv.coe_fn_symm_mk]
              rw [hψf]
              have h1 : ¬ (v1 = v₀.1 ∧ v2 = v₀.2.1 ∧ v3 = v₀.2.2.1 ∧ v4 = v₀.2.2.2) := by
                rintro ⟨a, b, c, d⟩; exact hne (Prod.ext a (Prod.ext b (Prod.ext c d)))
              simp [h1, v₀]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · simp only [hs, ite_false]
            refine Finset.sum_eq_zero fun ⟨v1, v2, v3, v4⟩ _ => ?_
            simp only [e, Equiv.coe_fn_symm_mk]
            rw [hmv]; simp [hs]
        trans (∑ u : (Fin N → Bool × Bool) × (Fin N → Bool) × QReg N,
            if selectBit (u.1 j0) (u.2.1 j0) = y then
              (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ *
                (star ((prodKet (fun i => asrPsi (u.1 i))).ofLp u.2.2) *
                  (qEff (u.2.1 j0) y *ᵥ (prodKet (fun i => asrPsi (u.1 i))).ofLp) u.2.2)
            else 0)
        · exact Finset.sum_congr rfl fun u _ => hfix u
        rw [Fintype.sum_prod_type (α₁ := Fin N → Bool × Bool)]
        simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hs : selectBit (x j0) (p j0) = y
        · simp only [hs, ite_true, ← Finset.mul_sum]
          congr 1
          simpa only [dotProduct, Pi.star_apply] using hfac x (p j0)
        · simp [hs]
      rw [htr, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [rotAliceSuccessProb_eq, Fintype.sum_bool, hprob_y true, hprob_y false, ← mul_add]
    have hcomb :
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x j0) (p j0) = true then
            (star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM (p j0) true *ᵥ (asrPsi (x j0)).ofLp)).re
          else 0) +
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x j0) (p j0) = false then
            (star (asrPsi (x j0)).ofLp ⬝ᵥ (sitePOVM (p j0) false *ᵥ (asrPsi (x j0)).ofLp)).re
          else 0) =
        ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          (star (asrPsi (x j0)).ofLp ⬝ᵥ
            (sitePOVM (p j0) (selectBit (x j0) (p j0)) *ᵥ (asrPsi (x j0)).ofLp)).re := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
      cases selectBit (x j0) (p j0) <;> simp
    rw [hcomb]
    let eX := splitFinFun (α := Bool × Bool) j0
    let eP := splitFinFun (α := Bool) j0
    rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
    have hstep : ∀ xRest : { i : Fin N // i ≠ j0 } → Bool × Bool,
        (∑ c : Bool × Bool, ∑ p : Fin N → Bool,
          (star (asrPsi (eX.symm (xRest, c) j0)).ofLp ⬝ᵥ
            (sitePOVM (p j0) (selectBit (eX.symm (xRest, c) j0) (p j0)) *ᵥ
              (asrPsi (eX.symm (xRest, c) j0)).ofLp)).re) =
        (2 : ℝ) ^ (N - 1) * (2 * (2 + Real.sqrt 2)) := by
      intro xRest
      have hxJ : ∀ c : Bool × Bool, eX.symm (xRest, c) j0 = c := fun c => by
        simp [eX, splitFinFun_symm_apply]
      simp_rw [hxJ]
      have hpSplit : ∀ c : Bool × Bool,
          (∑ p : Fin N → Bool,
            (star (asrPsi c).ofLp ⬝ᵥ
              (sitePOVM (p j0) (selectBit c (p j0)) *ᵥ (asrPsi c).ofLp)).re) =
          ∑ _pRest : { i : Fin N // i ≠ j0 } → Bool, ∑ pj : Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (sitePOVM pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re := by
        intro c
        rw [← Equiv.sum_comp eP.symm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pRest _ => Finset.sum_congr rfl fun pj _ => ?_
        have hpJ : eP.symm (pRest, pj) j0 = pj := by
          simp [eP, splitFinFun_symm_apply]
        rw [hpJ]
      simp_rw [hpSplit]
      rw [Finset.sum_comm]
      have hinner :
          (∑ c : Bool × Bool, ∑ pj : Bool,
            (star (asrPsi c).ofLp ⬝ᵥ (sitePOVM pj (selectBit c pj) *ᵥ (asrPsi c).ofLp)).re) =
          2 * (2 + Real.sqrt 2) := by
        rw [Finset.sum_comm, Fintype.sum_bool]
        dsimp only [sitePOVM]
        rw [asrAliceOpt_avg_prob true, asrAliceOpt_avg_prob false]
        ring
      simp_rw [hinner]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin, nsmul_eq_mul]
      push_cast; rfl
    simp_rw [hstep]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
      nsmul_eq_mul]
    have h4 : (2 * 2 : ℕ) = 4 := rfl
    rw [h4]; push_cast
    have h8split : (8 : ℝ) ^ N = 8 * (4 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (N - 1) := by
      have hN1 : N = (N - 1) + 1 := by omega
      conv_lhs => rw [hN1, pow_succ]
      rw [show (8 : ℝ) ^ (N - 1) = (4 : ℝ) ^ (N - 1) * (2 : ℝ) ^ (N - 1) by
        rw [← mul_pow]; norm_num]
      ring
    rw [h8split]
    have h4ne : (4 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    have h2ne : (2 : ℝ) ^ (N - 1) ≠ 0 := by positivity
    field_simp
    ring
  exact hS ▸ rotAliceSuccessProb_le_cheatingProb (protocolASR N hN) S


/-- Theorem C.1 (`main.tex:795-814`): for every `N ≥ 2`, the optimal cheating probability of a
dishonest Alice in Protocol 4 (`protocolASR N hN`) is `(2 + √2) / 4`. -/
theorem protocolASR_aliceCheatingProb (N : ℕ) (hN : 2 ≤ N) :
    rotAliceCheatingProb (protocolASR N hN) = (2 + Real.sqrt 2) / 4 :=
  le_antisymm (protocolASR_aliceCheatingProb_le N hN) (protocolASR_aliceCheatingProb_ge N hN)

/-- Theorem C.1 in trigonometric form (`main.tex:503`): `P_A^* = cos²(π/8)` for all `N ≥ 2`. -/
theorem protocolASR_aliceCheatingProb_cos (N : ℕ) (hN : 2 ≤ N) :
    rotAliceCheatingProb (protocolASR N hN) = Real.cos (Real.pi / 8) ^ 2 := by
  rw [protocolASR_aliceCheatingProb N hN, cos_sq_pi_div_eight]

end Papers.arxiv_2507_04015
