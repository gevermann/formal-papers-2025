module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.AlmostSureConvergence

import TauCeti.Analysis.Calculus.Gradient

/-!
# Finite-Time Identification of Active and Inactive Constraints

Strict complementarity assumption `AssumptionRegII` (Assumption 5.4), clock-averaged stochastic
gradient convergence (Lemma C.1), and finite-time identification of both active and inactive
polyhedral constraints for `(θ_n, μ_n)` (Proposition 5.5) (`arXiv:2504.03560`, Section 5.2 and
Appendix C) under standard Lean axioms.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2504_03560
attribute [local simp] activeMatrix_apply toEuclideanLin_activeMatrix_apply activeRhs_apply
  inactiveMatrix_apply inactiveRhs_apply mem_polyhedron_iff mem_activeFinset_iff
  mem_inactiveFinset_iff mem_activeNullspace_iff activeProjector_comp_self
  activeProjector_apply_idem activeProjector_comp_adjoint_activeMatrix
  toEuclideanLin_activeProjectorMatrix expectedObj_apply stochGrad_apply hessianLin_apply
  toEuclideanLin_hessianMatrix rmSAIter_zero rmSAIter_succ prSAIter_zero prSAIter_succ
  ndaAvg_apply ndaProxObj_apply ndaStep_univ ndaIter_zero ndaIter_succ projHessian_apply
  toEuclideanLin_projHessianPseudoInvMatrix rnISStochGrad_apply paramISStochGrad_apply
  expTiltCgf_apply expTiltRatio_apply expTiltMeasure_apply_eq nqeObj_apply isVarLoss_apply
  isVarObj_apply isVarStochGrad_apply ofLp_jointVec jointFst_apply jointSnd_apply
  jointFst_jointVec jointSnd_jointVec jointVec_jointFst_jointSnd jointVec_zero jointVec_add
  jointVec_neg jointVec_sub jointVec_smul inner_jointVec norm_jointVec_sq jointEquiv_apply
  jointEquiv_symm_apply mem_jointSet_iff jointVec_mem_jointSet_iff coupledGSeq_apply
  coupledHSeq_apply coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ
  coupledNDAMu_succ ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  ndaConj_apply ndaLyapunov_apply

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "toLin " M:1024 => Matrix.toEuclideanLin M

variable {p s r q m : ℕ}

/-! ### 1. Regularity Assumptions II (`Assumption 5.4`) -/

/-- Strict complementarity qualifications for both `θStar ∈ Θ` and `μStar ∈ ℳ`
(`arXiv:2504.03560`, Assumption 5.4 / Reg. II). -/
structure AssumptionRegII (A : Mat p s) (b : Fin p → ℝ) (C : Mat q m) (d : Fin q → ℝ)
    (ℙ₀ : Measure (EucV r)) (f : EucV s → ℝ) (G : EucV s → EucV r → EucV s)
    (ℓ : EucV r → EucV m → ℝ) (θStar : EucV s) (μStar : EucV m) : Prop where
  /-- Strict complementarity `-∇f(θ*) = A_a*ᵀ λ₁` with `λ₁ > 0`. -/
  strict_comp_theta : ∃ lam₁ : ↥(activeFinset A b θStar) → ℝ,
    (∀ j, 0 < lam₁ j) ∧ -gradient f θStar = toLin (activeMatrix A b θStar).transpose (toLp 2 lam₁)
  /-- Strict complementarity `-∇_μ v(θ*, μ*) = C_a*ᵀ λ₂` with `λ₂ > 0`. -/
  strict_comp_mu : ∃ lam₂ : ↥(activeFinset C d μStar) → ℝ,
    (∀ j, 0 < lam₂ j) ∧
      -gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar =
        toLin (activeMatrix C d μStar).transpose (toLp 2 lam₂)

theorem assumptionRegII_iff {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ}
    {ℙ₀ : Measure (EucV r)} {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s}
    {ℓ : EucV r → EucV m → ℝ} {θStar : EucV s} {μStar : EucV m} :
    AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar ↔
      (∃ lam₁ : ↥(activeFinset A b θStar) → ℝ,
        (∀ j, 0 < lam₁ j) ∧
          -gradient f θStar = toLin (activeMatrix A b θStar).transpose (toLp 2 lam₁)) ∧
      (∃ lam₂ : ↥(activeFinset C d μStar) → ℝ,
        (∀ j, 0 < lam₂ j) ∧
          -gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar =
            toLin (activeMatrix C d μStar).transpose (toLp 2 lam₂)) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-! ### 2. Clock-Averaged Stochastic Gradient Convergence (`Lemma C.1`) -/

/-- **Lemma C.1 (`arXiv:2504.03560`)**: almost-sure convergence of the step-size-weighted average
of `(G_k, H_k)` to `(∇f(θ*), ∇_μ v(θ*, μ*))`. -/
theorem lemma_conv_gradients {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hReg : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let gStar := jointVec (gradient f θStar) (gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (ndaStepClock α γ (n + 1))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • jointVec (G_seq k ω) (H_seq k ω))
      atTop (𝓝 gStar)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (ndaStepClock α γ (n + 1))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • G_seq k ω)
      atTop (𝓝 (gradient f θStar))) ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ (ndaStepClock α γ (n + 1))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • H_seq k ω)
      atTop (𝓝 (gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar))) := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set G_seq := coupledGSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  let gStar := jointVec (gradient f θStar) (gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
  have hnoise := (lemma_noise_convergence hα hγ₁ hγ₂ hθ₀ hμ₀ hF hIS hG_meas hℓ_meas hmean hAdapt).1
  have herr := lemma_gradients_error_bound hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hReg hG_meas hℓ_meas
    hmean hAdapt
  have hb_pos (n : ℕ) : 0 < ndaStepClock α γ (n + 1) := ndaStepClock_succ_pos hα γ n
  have hb_top : Tendsto (fun n ↦ ndaStepClock α γ (n + 1)) atTop atTop :=
    (tendsto_ndaStepClock_atTop hα hγ₂).comp (tendsto_add_atTop_nat 1)
  have hsqrt_inv : Tendsto (fun n ↦ (√(ndaStepClock α γ (n + 1)))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hb_top).inv_tendsto_atTop
  have hjoint : ∀ᵐ ω ∂P, Tendsto (fun n ↦ (ndaStepClock α γ (n + 1))⁻¹ •
      ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • jointVec (G_seq k ω) (H_seq k ω))
      atTop (𝓝 gStar) := by
    filter_upwards [hnoise, herr] with ω hM_lim ⟨C_bd, hE_bd⟩
    let M_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
      jointVec (G_seq k ω - gradient f (θ_seq k ω))
        (H_seq k ω - gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω))
    let E_sum (n : ℕ) := ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) •
      jointVec (gradient f (θ_seq k ω) - gradient f θStar)
        (gradient (isVarObj A b ℙ₀ G ℓ (θ_seq k ω)) (μ_seq k ω) -
          gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar)
    have hsplit (n : ℕ) : (ndaStepClock α γ (n + 1))⁻¹ •
        ∑ k ∈ Finset.range (n + 1), ndaStepSize α γ (k + 1) • jointVec (G_seq k ω) (H_seq k ω) -
          gStar =
        (√(ndaStepClock α γ (n + 1)))⁻¹ • ((√(ndaStepClock α γ (n + 1)))⁻¹ • M_sum n) +
          (ndaStepClock α γ (n + 1))⁻¹ • E_sum n := by
      have hbp := hb_pos n
      have hsum_eq : ∑ k ∈ Finset.range (n + 1),
          ndaStepSize α γ (k + 1) • jointVec (G_seq k ω) (H_seq k ω) =
          M_sum n + E_sum n + ndaStepClock α γ (n + 1) • gStar := by
        dsimp only [M_sum, E_sum, gStar]; rw [ndaStepClock_def, Finset.sum_smul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← smul_add, ← smul_add, ← jointVec_add, ← jointVec_add]; congr 2 <;> abel
      rw [hsum_eq, smul_add, smul_add, inv_smul_smul₀ hbp.ne', add_sub_cancel_right, smul_smul,
        ← mul_inv, Real.mul_self_sqrt hbp.le]
    have hE_lim : Tendsto (fun n ↦ (ndaStepClock α γ (n + 1))⁻¹ • E_sum n) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero
        (g := fun n ↦ √(max C_bd 0) * (√(ndaStepClock α γ (n + 1)))⁻¹)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa only [mul_zero] using hsqrt_inv.const_mul _))
      have hbp := hb_pos n
      have h2 := Real.sqrt_le_sqrt ((hE_bd n).trans
        (mul_le_mul_of_nonneg_right (le_max_left C_bd 0) hbp.le))
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (le_max_right C_bd 0)] at h2
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hbp.le)]
      refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hbp.le)).trans_eq ?_
      change (ndaStepClock α γ (n + 1))⁻¹ * (√(max C_bd 0) * √(ndaStepClock α γ (n + 1))) =
        √(max C_bd 0) * (√(ndaStepClock α γ (n + 1)))⁻¹
      have hsq_ne : √(ndaStepClock α γ (n + 1)) ≠ 0 := (Real.sqrt_pos.mpr hbp).ne'
      nth_rw 1 [← Real.mul_self_sqrt hbp.le]; rw [mul_inv_rev]
      calc (√(ndaStepClock α γ (n + 1)))⁻¹ * (√(ndaStepClock α γ (n + 1)))⁻¹ *
          (√(max C_bd 0) * √(ndaStepClock α γ (n + 1)))
        _ = √(max C_bd 0) * (√(ndaStepClock α γ (n + 1)))⁻¹ *
            ((√(ndaStepClock α γ (n + 1)))⁻¹ * √(ndaStepClock α γ (n + 1))) := by ring
        _ = √(max C_bd 0) * (√(ndaStepClock α γ (n + 1)))⁻¹ := by
            rw [inv_mul_cancel₀ hsq_ne, mul_one]
    rw [← tendsto_sub_nhds_zero_iff]
    refine Tendsto.congr (fun n ↦ (hsplit n).symm) ?_
    simpa only [smul_zero, add_zero] using (hsqrt_inv.smul hM_lim).add hE_lim
  refine ⟨hjoint, hjoint.mono fun ω hω ↦ ?_, hjoint.mono fun ω hω ↦ ?_⟩
  · have hf := (continuous_jointFst.tendsto gStar).comp hω
    simp only [gStar, jointFst_jointVec] at hf
    refine hf.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [← jointVec_smul]; rw [← jointVec_sum, ← jointVec_smul, jointFst_jointVec]
  · have hs := (continuous_jointSnd.tendsto gStar).comp hω
    simp only [gStar, jointSnd_jointVec] at hs
    refine hs.congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [← jointVec_smul]; rw [← jointVec_sum, ← jointVec_smul, jointSnd_jointVec]

/-! ### 3. Proposition 5.5: Finite-Time Identification of Active and Inactive Constraints -/

/-- **Proposition 5.5 (`arXiv:2504.03560`)**: under `AssumptionSO`, `IsParametricISFamily`,
`AssumptionIS`, `AssumptionRegI`, `AssumptionRegII`, and `IsAdaptiveISSampling` with step sizes
`α_n = α / n^γ` (`α > 0`, `1 / 2 < γ ≤ 1`), almost surely there exists a finite index `N` such
that for all `n ≥ N`, both `θ_n` and `μ_n` satisfy the exact active equalities and strict inactive
inequalities of `θ*` and `μ*`. -/
theorem prop_fin_time_ident {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Mat p s} {b : Fin p → ℝ} {C : Mat q m} {d : Fin q → ℝ} {U_ℳ : Set (EucV m)}
    {ℙ₀ : Measure (EucV r)} [IsProbabilityMeasure ℙ₀] {ℙ_IS : EucV m → Measure (EucV r)}
    {f : EucV s → ℝ} {G : EucV s → EucV r → EucV s} {ℓ : EucV r → EucV m → ℝ}
    {θStar : EucV s} {μStar : EucV m} {G_M H_M α γ : ℝ}
    (hα : 0 < α) (hγ₁ : 1 / 2 < γ) (hγ₂ : γ ≤ 1)
    {θ₀ : EucV s} (hθ₀ : θ₀ ∈ polyhedron A b) {μ₀ : EucV m} (hμ₀ : μ₀ ∈ polyhedron C d)
    {X_IS X_nom : ℕ → Ω → EucV r}
    (hSO : AssumptionSO A b f θStar)
    (hF : IsParametricISFamily (polyhedron C d) ℙ₀ ℙ_IS ℓ)
    (hIS : AssumptionIS A b C d U_ℳ ℙ₀ G ℓ θStar μStar G_M H_M)
    (hRegI : AssumptionRegI A b C d ℙ₀ f G ℓ θStar μStar)
    (hRegII : AssumptionRegII A b C d ℙ₀ f G ℓ θStar μStar)
    (hG_meas : Measurable (Function.uncurry G)) (hℓ_meas : Measurable (Function.uncurry ℓ))
    (hmean : ∀ θ ∈ polyhedron A b, ∫ x, G θ x ∂ℙ₀ = gradient f θ)
    (hAdapt : IsAdaptiveISSampling ℱ P ℙ₀ ℙ_IS
      (coupledNDAMu A b C d G ℓ (fun k ↦ ndaStepSize α γ (k + 1)) X_IS X_nom θ₀ μ₀)
      X_IS X_nom) :
    let α_seq := fun k ↦ ndaStepSize α γ (k + 1)
    let θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    let μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
    ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      (∀ j ∈ activeFinset A b θStar, (A *ᵥ (θ_seq n ω).ofLp) j = b j) ∧
      (∀ j ∈ inactiveFinset A b θStar, (A *ᵥ (θ_seq n ω).ofLp) j < b j) ∧
      activeFinset A b (θ_seq n ω) = activeFinset A b θStar ∧
      inactiveFinset A b (θ_seq n ω) = inactiveFinset A b θStar ∧
      (∀ j ∈ activeFinset C d μStar, (C *ᵥ (μ_seq n ω).ofLp) j = d j) ∧
      (∀ j ∈ inactiveFinset C d μStar, (C *ᵥ (μ_seq n ω).ofLp) j < d j) ∧
      activeFinset C d (μ_seq n ω) = activeFinset C d μStar ∧
      inactiveFinset C d (μ_seq n ω) = inactiveFinset C d μStar := by
  dsimp only
  let α_seq : ℕ → ℝ := fun k ↦ ndaStepSize α γ (k + 1)
  set θ_seq := coupledNDATheta A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set μ_seq := coupledNDAMu A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  set H_seq := coupledHSeq A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀
  have hμ_mem (k : ℕ) := coupledNDAMu_mem A b C d G ℓ α_seq X_IS X_nom θ₀ μ₀ hμ₀ k
  have hb1 := (coupledNDATheta_lemma_as_conv_theta hα hγ₁ hγ₂ hθ₀ hμ₀ hF hIS hRegI hSO.convexOn
    (fun θ hθ ↦ (hSO.differentiableAt_of_mem hθ).hasGradientAt) hSO.mem_polyhedron hSO.isBounded
    hG_meas hℓ_meas hmean hAdapt).2.2.2.2
  have hconv_z := (thm_as_conv hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hG_meas hℓ_meas hmean hAdapt).1
  have hconv_H := (lemma_conv_gradients hα hγ₁ hγ₂ hθ₀ hμ₀ hSO hF hIS hRegI hG_meas hℓ_meas
    hmean hAdapt).2.2
  obtain ⟨lam₂, hlam₂, hstat₂⟩ := hRegII.strict_comp_mu
  have hb_pos (n : ℕ) : 0 < ndaStepClock α γ (n + 1) := ndaStepClock_succ_pos hα γ n
  have hb_top : Tendsto (fun n ↦ ndaStepClock α γ (n + 1)) atTop atTop :=
    (tendsto_ndaStepClock_atTop hα hγ₂).comp (tendsto_add_atTop_nat 1)
  filter_upwards [hb1, hconv_z, hconv_H] with ω ⟨N₁, hN₁⟩ hz_lim hH_lim
  have hμ_lim : Tendsto (fun n ↦ μ_seq n ω) atTop (𝓝 μStar) :=
    (continuous_snd.tendsto _).comp hz_lim
  let Sμ (n : ℕ) := ∑ k ∈ Finset.range n, ndaStepSize α γ (k + 1) • H_seq k ω
  let δ (n : ℕ) := (ndaStepClock α γ (n + 1))⁻¹
  let w (n : ℕ) := δ n • Sμ (n + 1) - gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar
  have hw_lim : Tendsto w atTop (𝓝 0) := tendsto_sub_nhds_zero_iff.mpr hH_lim
  have hc_mv (u : EucV m) (j : ↥(activeFinset C d μStar)) :
      (activeMatrix C d μStar *ᵥ u.ofLp) j = (C *ᵥ u.ofLp) j.1 := by
    simp [Matrix.mulVec, dotProduct]
  have hi_mv (u : EucV m) (j : ↥(inactiveFinset C d μStar)) :
      (inactiveMatrix C d μStar *ᵥ u.ofLp) j = (C *ᵥ u.ofLp) j.1 := by
    simp [Matrix.mulVec, dotProduct]
  have hμ_succ_eq (n : ℕ) : μ_seq (n + 1) ω = ndaStep (polyhedron C d) μ₀ (Sμ (n + 1)) := by
    dsimp only [μ_seq, Sμ]; rw [coupledNDAMu_succ]
  have hμ_opt (n : ℕ) (z : EucV m)
      (hz_a : ∀ j : ↥(activeFinset C d μStar), (activeMatrix C d μStar *ᵥ z.ofLp) j ≤ d j.1)
      (hz_i : ∀ j : ↥(inactiveFinset C d μStar), (inactiveMatrix C d μStar *ᵥ z.ofLp) j ≤ d j.1) :
      ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar, μ_seq (n + 1) ω⟫ +
          ⟪w n, μ_seq (n + 1) ω⟫ + (δ n / 2) * ‖μ_seq (n + 1) ω - μ₀‖ ^ 2 ≤
        ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar, z⟫ +
          ⟪w n, z⟫ + (δ n / 2) * ‖z - μ₀‖ ^ 2 := by
    have hz_mem : z ∈ polyhedron C d := mem_polyhedron_iff.mpr fun j ↦ by
      rcases eq_or_lt_of_le (mem_polyhedron_iff.mp hIS.mem_polyhedron j) with h | h
      · exact (hc_mv z ⟨j, mem_activeFinset_iff.mpr h⟩).symm.trans_le
          (hz_a ⟨j, mem_activeFinset_iff.mpr h⟩)
      · exact (hi_mv z ⟨j, mem_inactiveFinset_iff.mpr h⟩).symm.trans_le
          (hz_i ⟨j, mem_inactiveFinset_iff.mpr h⟩)
    have hmin := isMinOn_ndaProxObj_ndaStep ⟨μ₀, hμ₀⟩ (isClosed_polyhedron C d)
      (convex_polyhedron C d) μ₀ (Sμ (n + 1)) hz_mem
    simp only [ndaProxObj_apply] at hmin; rw [← hμ_succ_eq n] at hmin
    have hLHS (y : EucV m) :
        (ndaStepClock α γ (n + 1))⁻¹ * (⟪Sμ (n + 1), y⟫ + (1 / 2 : ℝ) * ‖y - μ₀‖ ^ 2) =
          ⟪gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar, y⟫ + ⟪w n, y⟫ +
            (δ n / 2) * ‖y - μ₀‖ ^ 2 := by
      have hw_add : gradient (isVarObj A b ℙ₀ G ℓ θStar) μStar + w n =
          (ndaStepClock α γ (n + 1))⁻¹ • Sμ (n + 1) := by dsimp only [w, δ]; abel
      rw [mul_add, ← real_inner_smul_left, ← hw_add, inner_add_left]; ring
    have hmin' := mul_le_mul_of_nonneg_left hmin (inv_pos.mpr (hb_pos n)).le
    rwa [hLHS (μ_seq (n + 1) ω), hLHS z] at hmin'
  obtain ⟨N₂, hN₂⟩ := duchi_active_constraint_identification
    (fun j ↦ (hc_mv μStar j).trans (mem_activeFinset_iff.mp j.2))
    (fun j ↦ (hi_mv μStar j).trans_lt (mem_inactiveFinset_iff.mp j.2)) hlam₂
    (neg_eq_iff_eq_neg.mp hstat₂) (fun n ↦ inv_pos.mpr (hb_pos n))
    (fun n ↦ ⟨fun j ↦ (hc_mv _ j).trans_le (mem_polyhedron_iff.mp (hμ_mem (n + 1) ω) j.1),
      fun j ↦ (hi_mv _ j).trans_le (mem_polyhedron_iff.mp (hμ_mem (n + 1) ω) j.1)⟩)
    hμ_opt hb_top.inv_tendsto_atTop hw_lim (hμ_lim.comp (tendsto_add_atTop_nat 1))
  refine ⟨max N₁ (N₂ + 1), fun n hn ↦ ?_⟩
  obtain ⟨hθ_a, hθ_i⟩ := hN₁ n ((le_max_left _ _).trans hn)
  have hn2 : N₂ ≤ n - 1 := by have := (le_max_right N₁ (N₂ + 1)).trans hn; omega
  obtain ⟨hμ1, hμ2⟩ := hN₂ (n - 1) hn2
  rw [show n - 1 + 1 = n by have := (le_max_right N₁ (N₂ + 1)).trans hn; omega] at hμ1 hμ2
  have hμ_act (j : Fin q) (hj : j ∈ activeFinset C d μStar) :
      (C *ᵥ (μ_seq n ω).ofLp) j = d j := (hc_mv (μ_seq n ω) ⟨j, hj⟩).symm.trans (hμ1 ⟨j, hj⟩)
  have hμ_inact (j : Fin q) (hj : j ∈ inactiveFinset C d μStar) :
      (C *ᵥ (μ_seq n ω).ofLp) j < d j := (hi_mv (μ_seq n ω) ⟨j, hj⟩).symm.trans_lt (hμ2 ⟨j, hj⟩)
  obtain ⟨hμ_fa, hμ_fi⟩ := activeFinset_eq_of_active_inactive hIS.mem_polyhedron hμ_act hμ_inact
  exact ⟨fun j hj ↦ mem_activeFinset_iff.mp (hθ_a ▸ hj),
    fun j hj ↦ mem_inactiveFinset_iff.mp (hθ_i ▸ hj),
    hθ_a, hθ_i, hμ_act, hμ_inact, hμ_fa, hμ_fi⟩

end Papers.arxiv_2504_03560
