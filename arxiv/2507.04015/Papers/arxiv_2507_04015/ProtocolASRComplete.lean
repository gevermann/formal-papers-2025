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

public import Papers.arxiv_2507_04015.ProtocolASR

/-!
# Honest Completeness of Protocol 4 (`main.tex:497`)

Proves the closed-form final state `protocolASR_finalState_apply` and honest completeness
`protocolASR_complete` of Protocol 4 (`protocolASR N hN`, `N ≥ 2`).

## Main results

* `protocolASR_finalState_apply`: closed-form honest final state amplitude of `protocolASR N hN`.
* `protocolASR_complete`: Protocol 4 is a complete Rabin oblivious transfer protocol.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Completeness of Protocol 4 (`main.tex:497`) -/

/-- Closed-form expression for the honest final state of Protocol 4. -/
theorem protocolASR_finalState_apply (N : ℕ) (hN : 2 ≤ N)
    (a : ASRA N) (m : ASRMsg N) (b : ASRB N) :
    (protocolASR N hN).finalState.ofLp (a, m, b) =
      if a.2.2.1 = (fun k => b.2.1 (testedIndex a.2.1.1 k),
          b.2.2.1 (untestedIndex a.2.1.1 a.2.1.2)) ∧
         m = (fun _ => (false, false), a.2.1, (fun _ => (false, false), false)) ∧
         b.1 = (fun _ => (false, false)) ∧
         b.2.2.2 = a.2.1 then
        ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
          (prodKet (fun i => asrPsi (b.2.1 i))).ofLp a.1
      else 0 := by
  let _ : DecidableEq (ASRA N) := Classical.decEq _
  let _ : DecidableEq (ASRMsg N) := Classical.decEq _
  let _ : DecidableEq (ASRB N) := Classical.decEq _
  rw [TwoPartyProtocol.finalState_eq, TwoPartyProtocol.initState_eq]
  change (runRounds 3
      (fun r => if r = 0 then 1 else if r = 1 then permUnitary (asrAliceEquiv1 N hN)
        else permUnitary (asrAliceEquiv2 N))
      (fun r => if r = 0 then permUnitary (asrBobEquiv0 N)
        else if r = 1 then permUnitary (asrBobEquiv1 N hN) else 1)
      (prodState (asrInitA N hN)
        (prodState (basisKet (defaultASRMsg N hN)) (asrInitB N hN)))).ofLp (a, m, b) = _
  rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
  have h20 : (Fin.last 2 : Fin 3) ≠ 0 := by decide
  have h21 : (Fin.last 2 : Fin 3) ≠ 1 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
  have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
  simp only [h11, h00, h20, h21, h10, ↓reduceIte, liftB_one, liftA_one, applyMat_one]
  rw [applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply,
    applyMat_liftA_permUnitary_apply, applyMat_liftB_permUnitary_apply]
  rcases a with ⟨qA, srA, ⟨xSA, pA⟩, cA⟩
  rcases m with ⟨qM, srM, ⟨xSM, pM⟩⟩
  rcases b with ⟨qB, xB, pB, srB⟩
  simp only [asrAliceEquiv2_symm_apply,
    asrBobEquiv1_symm_apply, asrAliceEquiv1_symm_apply,
      asrBobEquiv0_symm_apply,
    prodState_apply, asrInitA_apply, asrInitB_apply, basisKet_apply, defaultASRMsg_eq,
      prodKet_apply]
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
  by_cases hcond : (xSA, pA) = (fun k => xB (testedIndex srA.1 k),
        pB (untestedIndex srA.1 srA.2)) ∧
      (qM, srM, xSM, pM) = ((fun _ => (false, false)), srA, (fun _ => (false, false)), false) ∧
      qB = (fun _ => (false, false)) ∧ srB = srA
  · rcases hcond with ⟨h1, h2, h3, h4⟩
    rcases Prod.mk.inj h1 with ⟨hx, hp⟩
    rcases Prod.mk.inj h2 with ⟨hqM, h2'⟩
    rcases Prod.mk.inj h2' with ⟨hsrM, h2''⟩
    rcases Prod.mk.inj h2'' with ⟨hxSM, hpM⟩
    subst hx hp hqM hsrM hxSM hpM h3 h4
    simp only [hx0, and_self, ite_true, Bool.xor_self, Equiv.swap_apply_right, Prod.mk.injEq]
    ring
  · simp only [hcond, ite_false]
    by_cases hA : qM = (fun _ => (false, false)) ∧ (xSM, pM) = ((fun _ => (false, false)), false)
    · by_cases hM : qB = (fun _ => (false, false)) ∧
          Equiv.swap (defaultSR N hN) srA srM = defaultSR N hN ∧
          (xorTestAnn xSA (fun k => xB (testedIndex srM.1 k)),
            xor pA (pB (untestedIndex srM.1 srM.2))) = ((fun _ => (false, false)), false)
      · by_cases hB : Equiv.swap (defaultSR N hN) srM srB = defaultSR N hN
        · exfalso
          rcases hA with ⟨hqM, hxm⟩
          rcases Prod.mk.inj hxm with ⟨hxSM, hpM⟩
          rcases hM with ⟨hqB, hsr1, hxp⟩
          rcases Prod.mk.inj hxp with ⟨hx1, hp1⟩
          have hsrM : srM = srA := (hsw srA srM).mp hsr1
          have hsrB : srB = srM := (hsw srM srB).mp hB
          subst hsrM
          exact hcond ⟨Prod.ext ((hx0 _ _).mp hx1) ((hbx _ _).mp hp1),
            Prod.ext hqM (Prod.ext rfl (Prod.ext hxSM hpM)), hqB, hsrB⟩
        · simp [hB]
      · have hM' : ¬ (qB, Equiv.swap (defaultSR N hN) srA srM,
            xorTestAnn xSA (fun k => xB (testedIndex srM.1 k)),
            xor pA (pB (untestedIndex srM.1 srM.2))) =
            (fun _ => (false, false), defaultSR N hN, fun _ => (false, false), false) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          rcases Prod.mk.inj h2 with ⟨h3, h4⟩
          exact hM ⟨h1, h3, h4⟩
        simp [hM']
    · by_cases hqM : qM = (fun _ => (false, false))
      · by_cases hxSM : xSM = (fun _ => (false, false))
        · have hpM : pM ≠ false := fun hp => hA ⟨hqM, Prod.ext hxSM hp⟩
          simp [hpM]
        · simp [hxSM]
      · simp [hqM]

/-- Protocol 4 is a complete Rabin oblivious transfer protocol (`main.tex:497`). -/
theorem protocolASR_complete (N : ℕ) (hN : 2 ≤ N) : IsROTComplete (protocolASR N hN) := by
  have hprob : ∀ (oA : Option Bool) (y : Bool),
      (protocolASR N hN).honestProb oA y =
        match oA with
        | none => 1 / 4
        | some g => if g = y then 1 / 4 else 0 := by
    intro oA y
    let val : ℂ := match oA with
      | none => (2⁻¹ : ℂ)
      | some g => if g = y then (2⁻¹ : ℂ) else 0
    rw [TwoPartyProtocol.honestProb_eq, jointProb_eq_densityProb, POVM.densityProb,
      jointPOVM_effect, trace_mul_pureState]
    dsimp only
    have hcard_pos : (0 : ℝ) < 2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
      have := card_testSubset_prod_pos N hN; positivity
    have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
    have hcA : ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹) =
        ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt hcard_pos)]
    have hcB : ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
        star (((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹) = (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (le_of_lt h8pos)]
    -- Per-branch expectation on `QReg N`.
    have hbranch_exp : ∀ (sr : TestSubset N × UntestedIdx N) (cA : Bool)
        (x : Fin N → Bool × Bool) (p : Fin N → Bool),
        let xp : TestAnn N × Bool :=
          (fun k => x (testedIndex sr.1 k), p (untestedIndex sr.1 sr.2))
        let ψ := prodKet (fun i => asrPsi (x i))
        star ψ.ofLp ⬝ᵥ (asrBranchEffect sr xp cA oA *ᵥ ψ.ofLp) =
          match oA with
          | none => (2⁻¹ : ℂ)
          | some g => if g = selectBit (x (untestedIndex sr.1 sr.2))
              (p (untestedIndex sr.1 sr.2)) then (2⁻¹ : ℂ) else 0 := by
      intro sr cA x p
      dsimp only
      let xp : TestAnn N × Bool :=
        (fun k => x (testedIndex sr.1 k), p (untestedIndex sr.1 sr.2))
      let ψ := prodKet (fun i => asrPsi (x i))
      have hfac : ∀ M : Fin N → Matrix QubitPair QubitPair ℂ,
          star ψ.ofLp ⬝ᵥ (tensorMat M *ᵥ ψ.ofLp) =
            ∏ i : Fin N, star (asrPsi (x i)).ofLp ⬝ᵥ (M i *ᵥ (asrPsi (x i)).ofLp) := by
        intro M
        simp only [dotProduct, mulVec, tensorMat_apply, ψ, prodKet_apply, Pi.star_apply, star_prod]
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
      have hnorm_psi : ∀ i : Fin N,
          star (asrPsi (x i)).ofLp ⬝ᵥ ((1 : Matrix QubitPair QubitPair ℂ) *ᵥ (asrPsi (x i)).ofLp) =
            1 := by
        intro i; rw [Matrix.one_mulVec]
        have hC := congrArg Complex.ofReal
          (by rw [norm_asrPsi (x i), one_pow] : ‖asrPsi (x i)‖ ^ 2 = 1)
        rw [EuclideanSpace.norm_sq_eq] at hC; push_cast at hC
        convert hC using 1
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun b _ => by rw [Complex.star_def, Complex.conj_mul']
      have hself_proj : ∀ (i : Fin N) (h : i ∈ sr.1.1),
          star (asrPsi (x i)).ofLp ⬝ᵥ
            (pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩))) *ᵥ
              (asrPsi (x i)).ofLp) = 1 := by
        intro i h
        have hidx : testedIndex sr.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩) = i := by
          dsimp only [testedIndex_eq]
          exact congrArg Subtype.val ((sr.1.1.orderIsoOfFin sr.1.2).apply_symm_apply ⟨i, h⟩)
        have hxeq : xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩) = x i := by
          dsimp only [xp]; rw [hidx]
        rw [hxeq]
        have hinner :
            star (asrPsi (x i)).ofLp ⬝ᵥ (pureState (asrPsi (x i)) *ᵥ (asrPsi (x i)).ofLp) =
            (star (asrPsi (x i)).ofLp ⬝ᵥ (asrPsi (x i)).ofLp) *
              star (star (asrPsi (x i)).ofLp ⬝ᵥ (asrPsi (x i)).ofLp) := by
          simp only [dotProduct, mulVec, pureState_apply, star_sum, star_mul, Pi.star_apply,
            star_star, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        rw [hinner]
        have h1 : star (asrPsi (x i)).ofLp ⬝ᵥ (asrPsi (x i)).ofLp = 1 := by
          simpa [Matrix.one_mulVec] using hnorm_psi i
        rw [h1, star_one, mul_one]
      have hpass1 : star ψ.ofLp ⬝ᵥ (asrTestPassProj sr.1 xp.1 *ᵥ ψ.ofLp) = 1 := by
        rw [asrTestPassProj_eq, hfac]
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases h : i ∈ sr.1.1
        · simp only [h, ↓reduceDIte]; exact hself_proj i h
        · simp only [h, ↓reduceDIte]; exact hnorm_psi i
      have habort0 : star ψ.ofLp ⬝ᵥ
          (((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1) *ᵥ ψ.ofLp) = 0 := by
        rw [sub_mulVec, dotProduct_sub, hpass1, ← tensorMat_one N, hfac,
          Finset.prod_eq_one (fun i _ => hnorm_psi i), sub_self]
      rw [asrBranchEffect_eq, add_mulVec, dotProduct_add]
      have hsec : star ψ.ofLp ⬝ᵥ
          ((if (oA = some false ∧ cA = false) ∨ (oA = none ∧ cA = true) then
            (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1 else 0) *ᵥ
            ψ.ofLp) = 0 := by
        split_ifs
        · exact habort0
        · simp
      rw [hsec, add_zero, asrPassAndSite_eq, hfac]
      have hj : ∀ i ∈ Finset.univ.erase (untestedIndex sr.1 sr.2),
          star (asrPsi (x i)).ofLp ⬝ᵥ
            ((if h : i ∈ sr.1.1 then
                pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
              else if i = untestedIndex sr.1 sr.2 then asrSiteEffect xp.2 oA else 1) *ᵥ
              (asrPsi (x i)).ofLp) = 1 := by
        intro i hi
        have hne : i ≠ untestedIndex sr.1 sr.2 := Finset.ne_of_mem_erase hi
        by_cases h1 : i ∈ sr.1.1
        · simp only [h1, ↓reduceDIte]; exact hself_proj i h1
        · simp only [h1, hne, ↓reduceDIte, ite_false]; exact hnorm_psi i
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (untestedIndex sr.1 sr.2)),
        Finset.prod_eq_one hj, mul_one]
      simp only [untestedIndex_notMem sr.1 sr.2, ↓reduceDIte, ite_true]
      let j := untestedIndex sr.1 sr.2
      cases oA with
      | none =>
        simp only [asrSiteEffect_none, add_mulVec, dotProduct_add,
          asrZXProj_expect_asrPsi]
        have h1 : xor false (!xp.2) = !xp.2 := by simp
        have h2 : xor true xp.2 = !xp.2 := by cases xp.2 <;> rfl
        rw [h1, h2]
        cases selectBit (x j) (!xp.2) <;> norm_num
      | some g =>
        simp only [asrSiteEffect_some, asrZXProj_expect_asrPsi]
        have hx : xor g (xor g xp.2) = xp.2 := by cases g <;> cases xp.2 <;> rfl
        rw [hx]
        dsimp only [j, xp]
        by_cases hgy : g = selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2))
        · simp [hgy]
        · simp [hgy, Ne.symm hgy]
    -- Apply `(measA ⊗ 1 ⊗ measB) *ᵥ finalState` entrywise: diagonal in `a.2`, `m`, `b`.
    let C : ℂ := ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
      (((8 : ℝ) ^ N : ℝ) : ℂ)⁻¹
    let sC : ℂ :=
      ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹
    have hsC : sC * star sC = C := by
      dsimp only [sC, C]; rw [star_mul, ← hcA, ← hcB]; ring
    let _ : DecidableEq (ASRA N) := Classical.decEq _
    let _ : DecidableEq (ASRMsg N) := Classical.decEq _
    let _ : DecidableEq (ASRB N) := Classical.decEq _
    let measB : POVM Bool (ASRB N) := asrMeasB N
    let ψfin : EuclideanSpace ℂ (ASRA N × ASRMsg N × ASRB N) := (protocolASR N hN).finalState
    have hmulVec : ∀ (a : ASRA N) (m : ASRMsg N) (b : ASRB N),
        (((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect y)) *ᵥ
          ψfin.ofLp) (a, m, b) =
        if a.2.2.1 = (fun k => b.2.1 (testedIndex a.2.1.1 k),
              b.2.2.1 (untestedIndex a.2.1.1 a.2.1.2)) ∧
           m = (fun _ => (false, false), a.2.1, (fun _ => (false, false), false)) ∧
           b.1 = (fun _ => (false, false)) ∧ b.2.2.2 = a.2.1 ∧
           selectBit (b.2.1 (untestedIndex a.2.1.1 a.2.1.2))
             (b.2.2.1 (untestedIndex a.2.1.1 a.2.1.2)) = y then
          sC * (asrBranchEffect a.2.1 a.2.2.1 a.2.2.2 oA *ᵥ
            (prodKet (fun i => asrPsi (b.2.1 i))).ofLp) a.1
        else 0 := by
      intro ⟨q₁, c₁⟩ m₁ b₁
      have hmeasA : ∀ a₁ a₂ : ASRA N,
          (asrMeasA N).effect oA a₁ a₂ =
            if a₁.2 = a₂.2 then asrBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1 else 0 :=
        fun a₁ a₂ => by
          by_cases h : a₁.2 = a₂.2 <;> simp [asrMeasA_effect_apply, h]
      have hmeasB : ∀ b₁ b₂ : ASRB N,
          measB.effect y b₁ b₂ =
            if b₁ = b₂ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then 1 else 0 :=
        fun b₁ b₂ => by
          dsimp only [measB]
          rw [asrMeasB_eq, povm_basis_map_effect]
      simp only [mulVec, dotProduct]
      rw [Fintype.sum_prod_type]
      have hterm : ∀ a₂ : ASRA N,
          (∑ mb₂ : ASRMsg N × ASRB N,
            ((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect y))
              ((q₁, c₁), m₁, b₁) (a₂, mb₂) *
            ψfin.ofLp (a₂, mb₂)) =
          if a₂.2 = c₁ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then
            asrBranchEffect c₁.1 c₁.2.1 c₁.2.2 oA q₁ a₂.1 *
              ψfin.ofLp (a₂, m₁, b₁)
          else 0 := by
        intro a₂
        by_cases h : a₂.2 = c₁ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
            (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y
        · rcases h with ⟨hc, hsel⟩
          simp only [hc, hsel, and_self, ite_true]
          rw [Finset.sum_eq_single (m₁, b₁)]
          · simp only [kroneckerMap_apply, Matrix.one_apply, ite_true]
            rw [hmeasA (q₁, c₁) a₂, hmeasB b₁ b₁]
            simp [hc.symm, hsel]
          · intro ⟨m₂, b₂⟩ _ hm
            have hm' : ¬ (m₁ = m₂ ∧ b₁ = b₂) := fun ⟨a, b⟩ => hm (Prod.ext a.symm b.symm)
            simp only [kroneckerMap_apply, Matrix.one_apply]
            rw [hmeasB b₁ b₂]
            by_cases h1 : m₁ = m₂
            · have h2 : b₁ ≠ b₂ := fun h2 => hm' ⟨h1, h2⟩
              simp [h2]
            · simp [h1]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [h, ite_false]
          refine Finset.sum_eq_zero fun mb₂ _ => ?_
          simp only [kroneckerMap_apply, Matrix.one_apply]
          rw [hmeasA (q₁, c₁) a₂, hmeasB b₁ mb₂.2]
          by_cases hc : c₁ = a₂.2
          · have hsel : selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
                (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) ≠ y :=
              fun hs => h ⟨hc.symm, hs⟩
            simp [hsel]
          · simp [hc]
      trans (∑ a₂ : ASRA N,
          if a₂.2 = c₁ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then
            asrBranchEffect c₁.1 c₁.2.1 c₁.2.2 oA q₁ a₂.1 *
              ψfin.ofLp (a₂, m₁, b₁)
          else 0)
      · exact Finset.sum_congr rfl fun a₂ _ => hterm a₂
      rw [Fintype.sum_prod_type]
      have hcollapse : (∑ q₂ : QReg N, ∑ c₂,
            if c₂ = c₁ ∧ selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
                (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then
              asrBranchEffect c₁.1 c₁.2.1 c₁.2.2 oA q₁ q₂ *
                ψfin.ofLp ((q₂, c₂), m₁, b₁)
            else 0) =
          if selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y then
            ∑ q₂ : QReg N, asrBranchEffect c₁.1 c₁.2.1 c₁.2.2 oA q₁ q₂ *
              ψfin.ofLp ((q₂, c₁), m₁, b₁)
          else 0 := by
        by_cases hsel : selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
            (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) = y
        · simp only [hsel, and_true, ite_true]
          refine Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.sum_eq_single c₁]
          · simp
          · intro c₂ _ hne; simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp [hsel]
      rw [hcollapse]
      have hst_app : ∀ q₂ : QReg N,
          ψfin.ofLp ((q₂, c₁), m₁, b₁) =
            if c₁.2.1 = (fun k => b₁.2.1 (testedIndex c₁.1.1 k),
                b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) ∧
               m₁ = (fun _ => (false, false), c₁.1, (fun _ => (false, false), false)) ∧
               b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = c₁.1 then
              sC * (prodKet (fun i => asrPsi (b₁.2.1 i))).ofLp q₂
            else 0 := fun q₂ => by
        rw [show ψfin.ofLp ((q₂, c₁), m₁, b₁) =
            (protocolASR N hN).finalState.ofLp ((q₂, c₁), m₁, b₁) from rfl,
          protocolASR_finalState_apply N hN (q₂, c₁) m₁ b₁]
        congr 1
      simp_rw [hst_app]
      by_cases hcond : c₁.2.1 = (fun k => b₁.2.1 (testedIndex c₁.1.1 k),
            b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) ∧
          m₁ = (fun _ => (false, false), c₁.1, (fun _ => (false, false), false)) ∧
          b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = c₁.1 ∧
          selectBit (b₁.2.1 (untestedIndex c₁.1.1 c₁.1.2))
            (b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) = y
      · rcases hcond with ⟨h1, h2, h3, h4, h5⟩
        have hcond4 : c₁.2.1 = (fun k => b₁.2.1 (testedIndex c₁.1.1 k),
            b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) ∧
            m₁ = (fun _ => (false, false), c₁.1, (fun _ => (false, false), false)) ∧
            b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = c₁.1 := ⟨h1, h2, h3, h4⟩
        have hcond5 : c₁.2.1 = (fun k => b₁.2.1 (testedIndex c₁.1.1 k),
            b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) ∧
            m₁ = (fun _ => (false, false), c₁.1, (fun _ => (false, false), false)) ∧
            b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = c₁.1 ∧
            selectBit (b₁.2.1 (untestedIndex c₁.1.1 c₁.1.2))
              (b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) = y := ⟨h1, h2, h3, h4, h5⟩
        simp only [hcond4, hcond5, and_self, ite_true, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q₂ _ => by ring
      · simp only [hcond, ite_false]
        by_cases h1 : c₁.2.1 = (fun k => b₁.2.1 (testedIndex c₁.1.1 k),
              b₁.2.2.1 (untestedIndex c₁.1.1 c₁.1.2)) ∧
            m₁ = (fun _ => (false, false), c₁.1, (fun _ => (false, false), false)) ∧
            b₁.1 = (fun _ => (false, false)) ∧ b₁.2.2.2 = c₁.1
        · have h5 : selectBit (b₁.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2))
              (b₁.2.2.1 (untestedIndex b₁.2.2.2.1 b₁.2.2.2.2)) ≠ y := by
            rw [h1.2.2.2]; exact fun h5 => hcond ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h5⟩
          simp [h5]
        · simp [h1]
    -- Reindex the outer dot product to sum over `(sr, cA, x, p)` and `q₁`.
    have htr : star ψfin.ofLp ⬝ᵥ
        (((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect y)) *ᵥ
          ψfin.ofLp) =
        C * ∑ sr : TestSubset N × UntestedIdx N, ∑ _cA : Bool,
          ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
              val
            else 0 := by
      let e : (ASRA N × (ASRMsg N × ASRB N)) ≃
          (((TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool × Bool) × (Fin N → Bool) ×
            QReg N) × ((TestAnn N × Bool) × ASRMsg N × QReg N ×
            (TestSubset N × UntestedIdx N))) :=
        { toFun := fun ⟨⟨q₁, sr, xp, cA⟩, m, ⟨qB, x, p, srB⟩⟩ =>
            ((sr, cA, x, p, q₁), (xp, m, qB, srB))
          invFun := fun ⟨⟨sr, cA, x, p, q₁⟩, ⟨xp, m, qB, srB⟩⟩ =>
            ((q₁, sr, xp, cA), m, (qB, x, p, srB))
          left_inv := fun ⟨⟨_, _, _, _⟩, _, ⟨_, _, _, _⟩⟩ => rfl
          right_inv := fun ⟨⟨_, _, _, _, _⟩, ⟨_, _, _, _⟩⟩ => rfl }
      simp only [dotProduct, Pi.star_apply]
      trans (∑ z : ((TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool × Bool) ×
            (Fin N → Bool) × QReg N) × ((TestAnn N × Bool) × ASRMsg N × QReg N ×
            (TestSubset N × UntestedIdx N)),
          star (ψfin.ofLp (e.symm z)) *
            (((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
              measB.effect y)) *ᵥ ψfin.ofLp) (e.symm z))
      · exact (Equiv.sum_comp e.symm _).symm
      rw [Fintype.sum_prod_type]
      have hfix : ∀ u : (TestSubset N × UntestedIdx N) × Bool × (Fin N → Bool × Bool) ×
            (Fin N → Bool) × QReg N,
          (∑ v : (TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N),
            star (ψfin.ofLp (e.symm (u, v))) *
              (((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ
                measB.effect y)) *ᵥ ψfin.ofLp) (e.symm (u, v))) =
          if selectBit (u.2.2.1 (untestedIndex u.1.1 u.1.2))
              (u.2.2.2.1 (untestedIndex u.1.1 u.1.2)) = y then
            C * (star ((prodKet (fun k => asrPsi (u.2.2.1 k))).ofLp u.2.2.2.2) *
              (asrBranchEffect u.1 (fun k => u.2.2.1 (testedIndex u.1.1 k),
                u.2.2.2.1 (untestedIndex u.1.1 u.1.2)) u.2.1 oA *ᵥ
                (prodKet (fun k => asrPsi (u.2.2.1 k))).ofLp) u.2.2.2.2)
          else 0 := by
        intro ⟨sr, cA, x, p, q₁⟩
        let v₀ : (TestAnn N × Bool) × ASRMsg N × QReg N × (TestSubset N × UntestedIdx N) :=
          ((fun k => x (testedIndex sr.1 k), p (untestedIndex sr.1 sr.2)),
           (fun _ => (false, false), sr, (fun _ => (false, false), false)),
           (fun _ => (false, false)), sr)
        by_cases hsel : selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y
        · simp only [hsel, ite_true]
          rw [Finset.sum_eq_single v₀]
          · simp only [e, Equiv.coe_fn_symm_mk]
            rw [show ψfin.ofLp ((q₁, sr, v₀.1, cA), v₀.2.1, (v₀.2.2.1, x, p, v₀.2.2.2)) = _ from
                protocolASR_finalState_apply N hN (q₁, sr, v₀.1, cA) v₀.2.1
                  (v₀.2.2.1, x, p, v₀.2.2.2),
              hmulVec (q₁, sr, v₀.1, cA) v₀.2.1 (v₀.2.2.1, x, p, v₀.2.2.2)]
            have h4 : v₀.1 = (fun k => x (testedIndex sr.1 k), p (untestedIndex sr.1 sr.2)) ∧
                v₀.2.1 = (fun _ => (false, false), sr, (fun _ => (false, false), false)) ∧
                v₀.2.2.1 = (fun _ => (false, false)) ∧ v₀.2.2.2 = sr := ⟨rfl, rfl, rfl, rfl⟩
            have h5 : v₀.1 = (fun k => x (testedIndex sr.1 k), p (untestedIndex sr.1 sr.2)) ∧
                v₀.2.1 = (fun _ => (false, false), sr, (fun _ => (false, false), false)) ∧
                v₀.2.2.1 = (fun _ => (false, false)) ∧ v₀.2.2.2 = sr ∧
                selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y :=
              ⟨rfl, rfl, rfl, rfl, hsel⟩
            simp only [h4, h5, and_self, ite_true, star_mul]
            calc star ((prodKet fun i => asrPsi (x i)).ofLp q₁) *
                  (star ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ *
                    star ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                      ℝ) : ℂ)⁻¹) *
                  (sC * (asrBranchEffect sr (fun k => x (testedIndex sr.1 k),
                    p (untestedIndex sr.1 sr.2)) cA oA *ᵥ
                    (prodKet fun i => asrPsi (x i)).ofLp) q₁)
                = (sC * star sC) * (star ((prodKet fun i => asrPsi (x i)).ofLp q₁) *
                    (asrBranchEffect sr (fun k => x (testedIndex sr.1 k),
                      p (untestedIndex sr.1 sr.2)) cA oA *ᵥ
                      (prodKet fun i => asrPsi (x i)).ofLp) q₁) := by
                  dsimp only [sC]; rw [star_mul]; ring
              _ = _ := by rw [hsC]
          · intro ⟨v1, v2, v3, v4⟩ _ hvne
            simp only [e, Equiv.coe_fn_symm_mk]
            rw [show ψfin.ofLp ((q₁, sr, v1, cA), v2, (v3, x, p, v4)) = _ from
                protocolASR_finalState_apply N hN (q₁, sr, v1, cA) v2 (v3, x, p, v4)]
            have h1 : ¬ (v1 = v₀.1 ∧ v2 = v₀.2.1 ∧ v3 = v₀.2.2.1 ∧ v4 = v₀.2.2.2) := by
              rintro ⟨h1, h2, h3, h4⟩
              exact hvne (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
            simp [h1, v₀]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · simp only [hsel, ite_false]
          refine Finset.sum_eq_zero fun ⟨v1, v2, v3, v4⟩ _ => ?_
          simp only [e, Equiv.coe_fn_symm_mk]
          rw [hmulVec (q₁, sr, v1, cA) v2 (v3, x, p, v4)]
          simp [hsel]
      rw [Finset.sum_congr rfl fun u _ => hfix u]
      rw [Fintype.sum_prod_type (α₁ := TestSubset N × UntestedIdx N)]
      simp_rw [Fintype.sum_prod_type (α₁ := Bool),
        Fintype.sum_prod_type (α₁ := Fin N → Bool × Bool),
        Fintype.sum_prod_type (α₁ := Fin N → Bool)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun sr _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun cA _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hsel : selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y
      · simp only [hsel, ite_true, ← Finset.mul_sum]
        congr 1
        have hb := hbranch_exp sr cA x p
        dsimp only at hb
        simpa only [dotProduct, Pi.star_apply, hsel] using hb
      · simp [hsel]
    change (star ψfin.ofLp ⬝ᵥ
      (((asrMeasA N).effect oA ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect y)) *ᵥ
        ψfin.ofLp)).re = _
    rw [htr]
    -- Count how many `(x, p)` satisfy `selectBit (x j) (p j) = y`: exactly `8^N / 2`.
    have hcount : ∀ sr : TestSubset N × UntestedIdx N,
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
            (1 : ℂ) else 0) = (((8 : ℝ) ^ N : ℝ) : ℂ) / 2 := by
      intro sr
      let j := untestedIndex sr.1 sr.2
      let flipX : (Fin N → Bool × Bool) ≃ (Fin N → Bool × Bool) :=
        { toFun := fun x => Function.update x j (!(x j).1, !(x j).2)
          invFun := fun x => Function.update x j (!(x j).1, !(x j).2)
          left_inv := fun x => by
            funext i; by_cases hi : i = j
            · subst hi; simp
            · simp [hi]
          right_inv := fun x => by
            funext i; by_cases hi : i = j
            · subst hi; simp
            · simp [hi] }
      have hsym : (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x j) (p j) = y then (1 : ℂ) else 0) =
          (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x j) (p j) = !y then (1 : ℂ) else 0) := by
        rw [← Equiv.sum_comp flipX]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
        have hfl : selectBit (flipX x j) (p j) = !selectBit (x j) (p j) := by
          simp only [flipX, Equiv.coe_fn_mk, Function.update_self, selectBit_eq]
          cases p j <;> rfl
        rw [hfl]; cases selectBit (x j) (p j) <;> cases y <;> simp
      have htot : (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x j) (p j) = y then (1 : ℂ) else 0) +
          (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x j) (p j) = !y then (1 : ℂ) else 0) = (((8 : ℝ) ^ N : ℝ) : ℂ) := by
        rw [← Finset.sum_add_distrib]
        have h1 : ∀ x : Fin N → Bool × Bool,
            ((∑ p : Fin N → Bool, if selectBit (x j) (p j) = y then (1 : ℂ) else 0) +
              (∑ p : Fin N → Bool, if selectBit (x j) (p j) = !y then (1 : ℂ) else 0)) =
            ((2 : ℕ) ^ N : ℂ) := by
          intro x; rw [← Finset.sum_add_distrib]
          have h2 : ∀ p : Fin N → Bool,
              ((if selectBit (x j) (p j) = y then (1 : ℂ) else 0) +
                (if selectBit (x j) (p j) = !y then (1 : ℂ) else 0)) = 1 := by
            intro p; cases selectBit (x j) (p j) <;> cases y <;> simp
          rw [Finset.sum_congr rfl fun p _ => h2 p]
          simp
        rw [Finset.sum_congr rfl fun x _ => h1 x]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rw [← mul_pow]; norm_num
      rw [← hsym] at htot
      linear_combination htot / 2
    have hpull : ∀ sr : TestSubset N × UntestedIdx N,
        (∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
          if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
            val else 0) = val * ((((8 : ℝ) ^ N : ℝ) : ℂ) / 2) := by
      intro sr; rw [← hcount sr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hsum_eq : (∑ sr : TestSubset N × UntestedIdx N, ∑ _cA : Bool,
          ∑ x : Fin N → Bool × Bool, ∑ p : Fin N → Bool,
            if selectBit (x (untestedIndex sr.1 sr.2)) (p (untestedIndex sr.1 sr.2)) = y then
              val else 0) =
        ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ) *
          (val * ((((8 : ℝ) ^ N : ℝ) : ℂ) / 2)) := by
      simp_rw [hpull]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul,
        Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast]
      ring
    rw [hsum_eq]
    have hne1 : ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt hcard_pos
    have hne2 : (((8 : ℝ) ^ N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt h8pos
    have hsimp : C * (((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ) *
          (val * ((((8 : ℝ) ^ N : ℝ) : ℂ) / 2))) = val / 2 := by
      dsimp only [C]; field_simp
    rw [hsimp]
    dsimp only [val]
    cases oA with
    | none => norm_num
    | some g =>
      by_cases h : g = y
      · subst h; simp only [ite_true]; norm_num
      · simp [h]
  refine ⟨fun y => ?_, fun y => ?_⟩
  · simpa using hprob (some y) y
  · simpa using hprob none y

end Papers.arxiv_2507_04015
