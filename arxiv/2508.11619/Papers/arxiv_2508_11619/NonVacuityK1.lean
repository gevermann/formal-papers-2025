module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialing Han, Yu-Ning Li, "Approximate
   Factor Model with S-vine Copula Structure", arXiv:2508.11619 (v1),
   https://arxiv.org/abs/2508.11619v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11619.NonVacuityProcess

import Mathlib.Probability.Independence.InfinitePi

/-!
# Primary `K = 1` Non-Vacuity Witness (`arxiv-2508.11619`)

This module constructs the concrete `K = 1, p = 1` approximate factor model witness
`exists_nontrivial_joint_model_k1` jointly satisfying `IsMarkovianSVineModel` (`Definition 1` /
`\label{as1}`), `Assumption1`, `Assumption2`, `Assumption3`, the spherical rotation identity
(`eq. (C.2)`), and the asymptotic rate regime
$T^{4/\delta_\varepsilon + 1} \ll N \ll \exp(T^{1/5})$.
-/

public section

noncomputable section

open scoped BigOperators Topology Matrix Interval ENNReal
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2508_11619

/-! ### 1. Concrete `SVine 1 1` Window Structure -/

private def preVine11 : PreVine (ℤ × Fin 1) 1 where
  verts0 := windowVerts 1 1
  edges
    | ⟨0, _⟩ => {s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))}

private def svine11 : SVine 1 1 where
  vine := preVine11
  verts0_eq := rfl
  isRVine := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (windowVerts 1 1).card = 1 + 1; rw [card_windowVerts]
    · intro k e he; fin_cases k
      simp only [preVine11, Finset.mem_singleton] at he; subst he; simp [Sym2.mk_isDiag_iff]
    · intro k e he u hu; fin_cases k
      change e ∈ ({s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))} : Finset _) at he
      rw [Finset.mem_singleton] at he; subst he
      dsimp only; rw [PreVine.verts_zero]; change u ∈ windowVerts 1 1
      rw [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> rw [mem_windowVerts_one_iff] <;> norm_num
    · intro k; fin_cases k
      have hw0 : ((0 : ℤ), (0 : Fin 1)) ∈ preVine11.verts 0 := by
        rw [PreVine.verts_zero]; change _ ∈ windowVerts 1 1; rw [mem_windowVerts_one_iff]; left; rfl
      have hw1 : ((1 : ℤ), (0 : Fin 1)) ∈ preVine11.verts 0 := by
        rw [PreVine.verts_zero]; change _ ∈ windowVerts 1 1
        rw [mem_windowVerts_one_iff]; right; rfl
      let v0 : ↥(preVine11.verts 0) := ⟨(0, 0), hw0⟩
      let v1 : ↥(preVine11.verts 0) := ⟨(1, 0), hw1⟩
      let idx : ↥(preVine11.verts 0) → Fin 2 := fun v ↦ if v.1.1 = 0 then 0 else 1
      let inv : Fin 2 → ↥(preVine11.verts 0) := fun i ↦ if i = 0 then v0 else v1
      have hv_cases (v : ↥(preVine11.verts 0)) : v = v0 ∨ v = v1 := by
        rcases v with ⟨⟨t, j⟩, hv⟩
        change (t, j) ∈ preVine11.verts 0 at hv; rw [PreVine.verts_zero] at hv
        have ht := (mem_windowVerts_one_iff (t, j)).mp hv
        fin_cases j; rcases ht with rfl | rfl <;> [left; right] <;> rfl
      let eqv : ↥(preVine11.verts 0) ≃ Fin 2 :=
        ⟨idx, inv, fun v ↦ by rcases hv_cases v with rfl | rfl <;> rfl,
          fun i ↦ by fin_cases i <;> rfl⟩
      have heqv (v : ↥(preVine11.verts 0)) : eqv v = idx v := rfl
      have hiso : (preVine11.levelGraph 0) ≃g SimpleGraph.pathGraph 2 :=
        ⟨eqv, fun {a b} ↦ by
          rw [PreVine.levelGraph_adj, SimpleGraph.pathGraph_adj, heqv, heqv]
          rcases hv_cases a with rfl | rfl <;> rcases hv_cases b with rfl | rfl <;>
            simp [idx, v0, v1, preVine11]⟩
      exact (SimpleGraph.Iso.isTree_iff hiso).mpr (SimpleGraph.isTree_pathGraph_add_one 1)
    · intro k hk; omega
  transInv := by
    rw [isWindowTranslationInvariant_def]
    intro k e he τ hτ; fin_cases k
    change e ∈ ({s(((0 : ℤ), (0 : Fin 1)), ((1 : ℤ), (0 : Fin 1)))} : Finset _) at he
    rw [Finset.mem_singleton] at he; subst he
    have hm0 : shiftVertex τ (0, (0 : Fin 1)) ∈
        completeUnion 1 (timeShiftNode τ s((0, (0 : Fin 1)), (1, (0 : Fin 1)))) :=
      shiftVertex_mem_completeUnion_shift (by rw [completeUnion_succ, completeUnion_zero]; simp)
    have hm1 : shiftVertex τ (1, (0 : Fin 1)) ∈
        completeUnion 1 (timeShiftNode τ s((0, (0 : Fin 1)), (1, (0 : Fin 1)))) :=
      shiftVertex_mem_completeUnion_shift (by rw [completeUnion_succ, completeUnion_zero]; simp)
    have h0 := (mem_windowVerts_one_iff _).mp (hτ _ hm0)
    have h1 := (mem_windowVerts_one_iff _).mp (hτ _ hm1)
    rw [shiftVertex_apply] at h0 h1
    have hτ0 : τ = 0 := by omega
    subst hτ0; rw [timeShiftNode_zero_lag]; exact Finset.mem_singleton_self _

/-! ### 2. `K = 1` Joint Model Witness (`exists_nontrivial_joint_model_k1`) -/

private abbrev Omega1 : Type :=
  ℤ → (ℝ × (ℕ → Bool))

private def mu1 : Measure Omega1 :=
  omegaProdMeasure nuBump

private lemma isProbabilityMeasure_mu1 : IsProbabilityMeasure mu1 :=
  let _ := isProbabilityMeasure_nuBump
  isProbabilityMeasure_omegaProdMeasure nuBump

private def model1 : ApproxFactorProcess Omega1 1 where
  F t ω := ![(ω t).1]
  loadings _ _ := 1
  eps t i ω := boolRad ((ω t).2 i)

private lemma model1_F_meas (t : ℤ) (j : Fin 1) : Measurable (fun ω ↦ model1.F t ω j) := by
  fin_cases j; dsimp [model1]; fun_prop

private lemma model1_map_F_eval (t : ℤ) :
    mu1.map (fun ω ↦ model1.F t ω 0) = nuBump := by
  have := isProbabilityMeasure_nuBump; have := isProbabilityMeasure_nuBoolSeq
  dsimp only [mu1]; rw [omegaProdMeasure_def]
  change (Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq)).map (Prod.fst ∘ fun ω ↦ ω t) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply t), Measure.infinitePi_map_eval]; simp

private lemma model1_proj_map (h : Fin 1 → ℝ) (hh : vecNorm h = 1) :
    mu1.map (fun ω ↦ ∑ k : Fin 1, h k * model1.F 1 ω k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (rhoBump x)) := by
  have hh0 : h 0 = 1 ∨ h 0 = -1 := by
    simp only [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs] at hh
    exact (abs_eq (by norm_num)).mp hh
  rw [show (fun ω ↦ ∑ k : Fin 1, h k * model1.F 1 ω k) = fun ω ↦ h 0 * model1.F 1 ω 0 from
    funext fun _ ↦ by simp]
  rcases hh0 with h1 | hm1
  · simp only [h1, one_mul]; exact (model1_map_F_eval 1).trans nuBump_def
  · simp only [hm1, neg_one_mul]
    rw [show (fun ω ↦ -model1.F 1 ω 0) = Neg.neg ∘ (fun ω ↦ model1.F 1 ω 0) from rfl,
      ← Measure.map_map measurable_neg (model1_F_meas 1 0), model1_map_F_eval 1, nuBump_map_neg]
    exact nuBump_def

private lemma model1_assumption1 :
    Assumption1 mu1 model1 (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (Matrix.diagonal ![1 / 9]) (fun _ ↦ rhoBump) 4 := by
  have := isProbabilityMeasure_mu1; have := isProbabilityMeasure_nuBump
  have := isProbabilityMeasure_nuBoolSeq
  have hmu1 : mu1 = Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq) :=
    omegaProdMeasure_def nuBump
  have hstat := stationary_and_betaMixing_of_infinitePi (nuBump.prod nuBoolSeq)
    (fun (p : ℝ × (ℕ → Bool)) ↦ (![p.1], fun i ↦ boolRad (p.2 i)))
    (Measurable.prodMk (measurable_pi_iff.mpr fun j ↦ by fin_cases j; exact measurable_fst)
      (measurable_pi_iff.mpr fun i ↦
        measurable_boolRad.comp ((measurable_pi_apply i).comp measurable_snd)))
  refine
    { F_meas := fun t ↦ measurable_pi_iff.mpr (model1_F_meas t)
      eps_meas := fun t i ↦ measurable_boolRad_coord t i
      stationary := hmu1 ▸ hstat.1
      beta_mixing := hmu1 ▸ hstat.2
      sigmaL_posDef := Matrix.PosDef.one
      lam_rate := ⟨0, le_rfl, fun N hN ↦ ?_⟩
      lam_unif_bound := ⟨1, by norm_num, fun _ ↦ by
        simp [model1, vecNorm_apply, vecSqNorm_apply]⟩
      sigmaF_posDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num
      sigmaF_eq := fun j k ↦ ?_
      eps_mean_zero := fun t i ↦ boolRad_mean_zero nuBump t i
      eps_F_uncorr := fun t i k ↦ by
        fin_cases k
        exact boolRad_F_uncorr nuBump id measurable_id
          ((integrable_const 1).mono' measurable_id.aestronglyMeasurable nuBump_ae_abs_le_one)
          t i
      subgauss_moments := ?_
      deltaEps_gt_two := by norm_num
      lam_eps_moment := boolRad_lam_eps_moment nuBump model1.loadings (B := 1) (by norm_num)
        fun _ k ↦ by fin_cases k; simp [model1]
      eps_quad_moment := boolRad_quad_moment nuBump
      pop_eigs_distinct := fun hHerm i j hij ↦ by fin_cases i; fin_cases j; simp at hij
      proj_density_nonneg := fun _ _ ↦ rhoBump_nonneg
      proj_density_eq := model1_proj_map
      proj_supp_bounded := ⟨1, fun _ _ ↦ closure_minimal support_rhoBump_subset isClosed_Icc⟩
      proj_sup_pos := ⟨35 / 32, by norm_num, fun _ _ ↦ ⟨0, subset_closure
        (by simp [rhoBump_apply]), by norm_num [rhoBump_apply]⟩⟩
      proj_deriv_bounded := ⟨105 / 16, fun _ _ ↦
        ⟨contDiff_rhoBump.of_le (by norm_num), fun x _ ↦ abs_deriv_rhoBump_le x⟩⟩
      proj_log_moment := ?_ }
  · have hcov : sampleLoadingsCov model1.loadings N = 1 := by
      ext j k; fin_cases j; fin_cases k
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [sampleLoadingsCov_def, Matrix.smul_apply, Matrix.sum_apply]
      simp [model1, outerProd_apply, smul_eq_mul, hNr]
    rw [hcov, sub_self, Matrix.spectralNorm_zero, zero_mul]
  · fin_cases j; fin_cases k
    change (1 / 9 : ℝ) = cov[fun ω ↦ model1.F 1 ω 0, fun ω ↦ model1.F 1 ω 0; mu1]
    have hmem : MemLp (fun ω ↦ model1.F 1 ω 0) 2 mu1 :=
      MemLp.of_bound (model1_F_meas 1 0).aestronglyMeasurable 1
        (ae_of_ae_map (model1_F_meas 1 0).aemeasurable
          (by rw [model1_map_F_eval 1]; exact nuBump_ae_abs_le_one))
    rw [covariance_eq_sub hmem hmem]
    have hm1 : ∫ ω, model1.F 1 ω 0 ∂mu1 = 0 := by
      change ∫ ω, id (model1.F 1 ω 0) ∂mu1 = 0
      rw [← integral_map (model1_F_meas 1 0).aemeasurable measurable_id.aestronglyMeasurable,
        model1_map_F_eval 1]
      simpa using integral_id_nuBump
    have hm2 : ∫ ω, model1.F 1 ω 0 * model1.F 1 ω 0 ∂mu1 = 1 / 9 := by
      rw [show (fun ω ↦ model1.F 1 ω 0 * model1.F 1 ω 0) =
        fun ω ↦ (model1.F 1 ω 0) ^ 2 from funext fun _ ↦ by ring]
      change ∫ ω, (fun x : ℝ ↦ x ^ 2) (model1.F 1 ω 0) ∂mu1 = 1 / 9
      rw [← integral_map (model1_F_meas 1 0).aemeasurable
        (continuous_pow 2).measurable.aestronglyMeasurable, model1_map_F_eval 1, integral_sq_nuBump]
    simp [hm1, hm2]
  · refine ⟨1, Real.exp 1, by norm_num, ?_, fun t i ↦ ?_⟩
    · simp_rw [vecSqNorm_apply, Fin.sum_univ_one]
      refine (integrable_const (Real.exp 1)).mono'
        ((Real.measurable_exp.comp
          (measurable_const.mul ((model1_F_meas 1 0).pow_const 2))).aestronglyMeasurable) ?_
      have hae : ∀ᵐ ω ∂mu1, |model1.F 1 ω 0| ≤ 1 := ae_of_ae_map (model1_F_meas 1 0).aemeasurable
        (by rw [model1_map_F_eval 1]; exact nuBump_ae_abs_le_one)
      filter_upwards [hae] with ω hω
      simpa [Real.norm_eq_abs] using Real.exp_le_exp.mpr ((sq_le_one_iff_abs_le_one _).mpr hω)
    · have h1 : (fun ω ↦ Real.exp (1 * (model1.eps t i ω) ^ 2)) = fun _ ↦ Real.exp 1 := by
        ext ω; dsimp [model1]; cases (ω t).2 i <;> simp [boolRad_apply]
      rw [h1]; exact ⟨integrable_const _, by simp⟩
  · refine ⟨1, 32, by norm_num, fun h hh ↦ ?_⟩
    have hZ_meas : Measurable (fun ω ↦ ∑ k : Fin 1, h k * model1.F 1 ω k) :=
      Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (model1_F_meas 1 k)
    simpa using proj_log_moment_of_density hZ_meas continuous_rhoBump.measurable rhoBump_nonneg
      (fun x ↦ (rhoBump_le x).trans (by norm_num)) (by norm_num)
      (fun _ hx ↦ rhoBump_eq_zero_of_one_lt_abs hx)
      ((model1_proj_map h hh).trans rfl)

/-- Concrete `K = 1, p = 1` non-vacuity witness jointly satisfying `IsMarkovianSVineModel`
(`Definition 1`), `Assumption1`, `Assumption2`, `Assumption3`, the spherical rotation identity
(`eq. (C.2)`), and `T^{4/δ_ε + 1} ≪ N ≪ exp(T^{1/5})`. -/
theorem exists_nontrivial_joint_model_k1 :
    ∃ (Ω PC : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ)
      (_ : NormedAddCommGroup PC) (_ : NormedSpace ℝ PC)
      (M : ApproxFactorProcess Ω 1) (SigmaL SigmaF : Matrix (Fin 1) (Fin 1) ℝ)
      (gProj : (Fin 1 → ℝ) → ℝ → ℝ) (deltaEps : ℝ)
      (S : SVine 1 1) (C : VineCopulaFamily (ℤ × Fin 1) S.vine)
      (T N : ℕ → ℕ) (W : ℝ → ℝ) (b : ℕ → ℝ)
      (v0 : Fin 1 → ℝ) (U0 : Matrix (Fin 1) (Fin 1) ℝ)
      (ThetaH : Set (Fin 1 → Fin (1 - 1) → ℝ)) (ThetaC : Set PC)
      (thetaStar : (Fin 1 → Fin (1 - 1) → ℝ) × PC)
      (G : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ)
      (phi : (Fin 1 → Fin (1 - 1) → ℝ) × PC →
        ((Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ → ℝ) →
        (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ)
      (psi : (Fin 1 → Fin (1 - 1) → ℝ) → Fin 1 → ℝ),
      Nontrivial Ω ∧ IsProbabilityMeasure μ ∧
      IsMarkovianSVineModel μ 1 1 M.F S C ∧
      Assumption1 μ M SigmaL SigmaF gProj deltaEps ∧
      Assumption2 atTop T W b ∧
      U0ᵀ * popGramMat SigmaL SigmaF * U0 = limitEigMat v0 ∧
      U0 * U0ᵀ = 1 ∧ U0ᵀ * U0 = 1 ∧
      (∀ i : Fin 1, 0 < v0 i) ∧
      sphericalRotMatrix 1 thetaStar.1 = 1 ∧
      Assumption3 μ M.F (rotMatrix0 SigmaL v0 U0) ThetaH ThetaC thetaStar G phi psi ∧
      IsMuchLess atTop (fun m ↦ (T m : ℝ) ^ (4 / deltaEps + 1)) (fun m ↦ (N m : ℝ)) ∧
      IsMuchLess atTop (fun m ↦ (N m : ℝ)) (fun m ↦ Real.exp ((T m : ℝ) ^ (1 / 5 : ℝ))) := by
  have := isProbabilityMeasure_mu1; have := isProbabilityMeasure_nuBump
  let PH₁ : Type := Fin 1 → Fin (1 - 1) → ℝ
  have : CompactSpace PH₁ := inferInstanceAs (CompactSpace (Fin 1 → Fin 0 → ℝ))
  have : Subsingleton PH₁ := inferInstanceAs (Subsingleton (Fin 1 → Fin 0 → ℝ))
  let SigmaL₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let SigmaF₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![1 / 9]
  let v0₁ : Fin 1 → ℝ := ![1 / 9]
  let U0₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let R0₁ : Matrix (Fin 1) (Fin 1) ℝ := rotMatrix0 SigmaL₁ v0₁ U0₁
  let G₁ : PH₁ → Fin 1 → ℝ → ℝ := fun _ _ x ↦ cdf nuBump (x / 3)
  let phi₁ : PH₁ × ℝ → (PH₁ → Fin 1 → ℝ → ℝ) → (Fin 2 → Fin 1 → ℝ) → Fin 1 → ℝ :=
    fun θ ν x _ ↦ θ.2 + (ν θ.1 0 0 - G₁ θ.1 0 0) + x 0 0
  let psi₁ : PH₁ → Fin 1 → ℝ := fun _ _ ↦ 0
  let C₁ : VineCopulaFamily (ℤ × Fin 1) svine11.vine :=
    ⟨fun _ _ _ ↦ Copula.indep, fun _ _ _ ↦ Copula.swap_indep.symm⟩
  have hcov : Matrix.covSqrt SigmaL₁ = 1 :=
    ((Matrix.PosSemidef.one.eq_covSqrt_iff Matrix.PosSemidef.one).mpr (Matrix.one_mul 1)).symm
  refine ⟨Omega1, ℝ, inferInstance, mu1, isProbabilityMeasure_mu1, inferInstance, inferInstance,
    model1, SigmaL₁, SigmaF₁, (fun _ ↦ rhoBump), 4, svine11, C₁,
    TSeq, NSeq, rhoBump, bSeq, v0₁, U0₁, Set.univ, Set.Icc (-1) 1, (0, 0), G₁, phi₁, psi₁,
    ?_, isProbabilityMeasure_mu1, ?_, model1_assumption1, assumption2_witness,
    ?_, by simp [U0₁], by simp [U0₁], fun i ↦ by fin_cases i; norm_num [v0₁],
    ?_, ?_, rates_isMuchLess.1, rates_isMuchLess.2⟩
  · refine ⟨⟨fun _ ↦ (0, fun _ ↦ false), fun _ ↦ (1, fun _ ↦ false), fun h ↦ ?_⟩⟩
    have h0 : (0 : ℝ) = 1 := congrArg (fun f ↦ (f 0).1) h
    norm_num at h0
  · refine isMarkovianSVineModel_indep mu1 1 1 model1.F model1_F_meas ?_ (fun t j ↦ ?_) svine11
    · have hind : iIndepFun (fun (t : ℤ) (ω : Omega1) ↦ model1.F t ω 0) mu1 := by
        have hmu1 : mu1 = Measure.infinitePi (fun _ : ℤ ↦ nuBump.prod nuBoolSeq) :=
          omegaProdMeasure_def nuBump
        rw [hmu1]
        have := isProbabilityMeasure_nuBoolSeq
        exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ nuBump.prod nuBoolSeq)
          (X := fun _ (p : ℝ × (ℕ → Bool)) ↦ p.1) (fun _ ↦ measurable_fst)
      exact (hind.precomp (f := fun (t : ℤ) ω ↦ model1.F t ω 0)
        (g := fun v : ℤ × Fin 1 ↦ v.1) fun ⟨_, j₁⟩ ⟨_, j₂⟩ h ↦ by
          fin_cases j₁; fin_cases j₂; exact Prod.ext h rfl).congr
        fun ⟨_, j⟩ ↦ Filter.Eventually.of_forall fun _ ↦ by fin_cases j; rfl
    · fin_cases j; dsimp; rw [model1_map_F_eval t]; exact nullSingletonClass_nuBump
  · ext i j; fin_cases i; fin_cases j
    simp [popGramMat_def, hcov, SigmaF₁, limitEigMat_def, v0₁, U0₁]
  · ext r i; fin_cases r; fin_cases i; simp [sphericalRotMatrix_apply, sphericalUnitVec_def]
  · have hR0 : rotMatrix0 SigmaL₁ v0₁ U0₁ = !![3] := by
      ext i j; fin_cases i; fin_cases j
      have hsq : (Real.sqrt (1 / 9 : ℝ))⁻¹ = 3 := by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
      simpa [rotMatrix0_def, hcov, v0₁, U0₁] using hsq
    have hmeanF : ∫ ω, model1.F 1 ω 0 ∂mu1 = 0 := by
      change ∫ ω, id (model1.F 1 ω 0) ∂mu1 = 0
      rw [← integral_map (model1_F_meas 1 0).aemeasurable measurable_id.aestronglyMeasurable,
        model1_map_F_eval 1]
      simpa using integral_id_nuBump
    have hF_int : Integrable (fun ω ↦ model1.F 1 ω 0) mu1 :=
      (integrable_const 1).mono' (model1_F_meas 1 0).aestronglyMeasurable
        (ae_of_ae_map (model1_F_meas 1 0).aemeasurable
          (by rw [model1_map_F_eval 1]; exact nuBump_ae_abs_le_one))
    let Lθ : (PH₁ × ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.snd ℝ PH₁ ℝ
    let Lx : (Fin 2 → Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
      ContinuousLinearMap.pi fun _ ↦
        { toFun := fun x ↦ x 0 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          cont := (continuous_apply (0 : Fin 1)).comp (continuous_apply (0 : Fin 2)) }
    let Lz : ((PH₁ × ℝ) × (Fin 2 → Fin 1 → ℝ)) →L[ℝ] (Fin 1 → ℝ) :=
      Lθ.comp (ContinuousLinearMap.fst ℝ (PH₁ × ℝ) (Fin 2 → Fin 1 → ℝ)) +
        Lx.comp (ContinuousLinearMap.snd ℝ (PH₁ × ℝ) (Fin 2 → Fin 1 → ℝ))
    have hphi_eq_θ (ν : PH₁ → Fin 1 → ℝ → ℝ) (x : Fin 2 → Fin 1 → ℝ) :
        (fun θ' : PH₁ × ℝ ↦ phi₁ θ' ν x) =
          fun θ' ↦ Lθ θ' + (fun _ : Fin 1 ↦ (ν 0 0 0 - G₁ 0 0 0) + x 0 0) := by
      ext θ' j
      change θ'.2 + (ν θ'.1 0 0 - G₁ θ'.1 0 0) + x 0 0 =
        θ'.2 + ((ν 0 0 0 - G₁ 0 0 0) + x 0 0)
      rw [Subsingleton.elim θ'.1 0, add_assoc]
    have hphi_fderiv_θ (ν : PH₁ → Fin 1 → ℝ → ℝ) (x : Fin 2 → Fin 1 → ℝ) (θ : PH₁ × ℝ) :
        DifferentiableAt ℝ (fun θ' : PH₁ × ℝ ↦ phi₁ θ' ν x) θ ∧
          fderiv ℝ (fun θ' : PH₁ × ℝ ↦ phi₁ θ' ν x) θ = Lθ := by
      rw [hphi_eq_θ ν x]
      exact ⟨Lθ.differentiableAt.add_const _, by rw [fderiv_add_const]; exact Lθ.fderiv⟩
    have hphi_fderiv_x (θ : PH₁ × ℝ) (x : Fin 2 → Fin 1 → ℝ) :
        fderiv ℝ (fun x' : Fin 2 → Fin 1 → ℝ ↦ phi₁ θ G₁ x') x = Lx := by
      have heq : (fun x' : Fin 2 → Fin 1 → ℝ ↦ phi₁ θ G₁ x') =
          fun x' ↦ (fun _ : Fin 1 ↦ θ.2) + Lx x' := by
        ext x' j
        change θ.2 + (G₁ θ.1 0 0 - G₁ θ.1 0 0) + x' 0 0 = θ.2 + x' 0 0
        rw [sub_self, add_zero]
      rw [heq, fderiv_const_add]; exact Lx.fderiv
    refine
      { thetaH_compact := isCompact_univ
        thetaC_compact := isCompact_Icc
        thetaStar_interior := by
          rw [interior_prod_eq, interior_univ, interior_Icc]; exact ⟨trivial, by norm_num⟩
        score_zero_at_star := fun j ↦ by
          fin_cases j
          have heq : (fun ω : Omega1 ↦ phi₁ (0, 0) G₁
              (fun s k ↦ ∑ l : Fin 1, R0₁ k l * model1.F ((s.1 : ℤ) + 1) ω l) 0 + psi₁ 0 0) =
              fun ω ↦ 3 * model1.F 1 ω 0 := by ext ω; simp [phi₁, psi₁, R0₁, hR0]
          rw [heq, integral_const_mul, hmeanF, mul_zero]
        identifiable := fun ε hε ↦ ⟨ε, hε, fun θ _ hnorm ↦ ?_⟩
        phi_contDiff := by
          have heq : (fun z : (PH₁ × ℝ) × (Fin 2 → Fin 1 → ℝ) ↦ phi₁ z.1 G₁ z.2) =
              fun z ↦ Lz z := by
            ext z j
            change z.1.2 + (G₁ z.1.1 0 0 - G₁ z.1.1 0 0) + z.2 0 0 = z.1.2 + z.2 0 0
            rw [sub_self, add_zero]
          rw [heq]; exact Lz.contDiff
        phi_envelope := ⟨fun ω ↦ 1 + 3 * |model1.F 1 ω 0|,
          (integrable_const 1).add (hF_int.abs.const_mul 3), fun θ hθ ω ↦ ?_⟩
        phi_theta_deriv_envelope := ⟨fun _ ↦ ‖Lθ‖, integrable_const _, fun θ _ ω ↦ by
          let xω : Fin 2 → Fin 1 → ℝ := fun s k ↦
            ∑ l : Fin 1, rotMatrix0 SigmaL₁ v0₁ U0₁ k l * model1.F ((s.1 : ℤ) + 1) ω l
          exact (congrArg norm (hphi_fderiv_θ G₁ xω θ).2).le⟩
        phi_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ supDiff hs ω ↦ ?_⟩
        phi_mixed_deriv_differentiable := fun x ↦ by
          rw [show (fun θ : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₁ θ G₁ x') x) = fun _ ↦ Lx from
            funext fun θ ↦ hphi_fderiv_x θ x]
          exact differentiable_const Lx
        phi_mixed_deriv_continuous := fun θ _ ↦ by
          have hconst : (fun x : Fin 2 → Fin 1 → ℝ ↦
              fderiv ℝ (fun θ' : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₁ θ' G₁ x') x) θ) =
              fun _ ↦ 0 := funext fun x ↦ by
            have hLx : (fun θ' : PH₁ × ℝ ↦ fderiv ℝ (fun x' ↦ phi₁ θ' G₁ x') x) =
                fun _ ↦ Lx := funext fun θ' ↦ hphi_fderiv_x θ' x
            rw [hLx, fderiv_const_apply]
          rw [hconst]
          exact continuous_const
        phi_spatial_lip := ⟨1, by norm_num, 1, by norm_num, fun θ _ ν _ x y ↦ ?_⟩
        phi_theta_deriv_nuisance_lip := ⟨1, by norm_num, fun _ ↦ 1, integrable_const _,
          fun θ _ ν₁ ν₂ _ _ _ _ supDiff derivDiff hs hd ω ↦ ?_⟩ }
    · have hPH : θ.1 - (0 : PH₁) = 0 := Subsingleton.elim _ _
      have hC : ε < |θ.2| := by simpa [Prod.norm_def, hPH, Real.norm_eq_abs] using hnorm
      have hint : (fun j : Fin 1 ↦ ∫ ω, (phi₁ θ G₁
          (fun s k ↦ ∑ l : Fin 1, R0₁ k l * model1.F ((s.1 : ℤ) + 1) ω l) j +
          psi₁ θ.1 j) ∂mu1) = fun _ ↦ θ.2 := by
        ext j; fin_cases j
        have heq : (fun ω ↦ phi₁ θ G₁
            (fun s k ↦ ∑ l : Fin 1, R0₁ k l * model1.F ((s.1 : ℤ) + 1) ω l) 0 + psi₁ θ.1 0) =
            fun ω ↦ θ.2 + 3 * model1.F 1 ω 0 := by ext ω; simp [phi₁, psi₁, R0₁, hR0]
        rw [heq, integral_add (integrable_const _) (hF_int.const_mul 3), integral_const,
          integral_const_mul, hmeanF, mul_zero, add_zero]
        simp
      rw [hint, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      exact hC.le
    · have hC : |θ.2| ≤ 1 := abs_le.mpr hθ.2
      have hR00 : R0₁ 0 0 = 3 := by simp [R0₁, hR0]
      have hsum : (∑ l : Fin 1, R0₁ 0 l * model1.F (((0 : Fin 2).1 : ℤ) + 1) ω l) =
          3 * model1.F 1 ω 0 := by rw [Fin.sum_univ_one, hR00]; rfl
      rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs]
      dsimp only [phi₁]
      rw [hsum, sub_self, add_zero]
      calc |θ.2 + 3 * model1.F 1 ω 0| ≤ |θ.2| + |3 * model1.F 1 ω 0| := abs_add_le _ _
        _ ≤ 1 + 3 * |model1.F 1 ω 0| := by
            gcongr; rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    · have hd : ∀ a : ℝ, (θ.2 + (ν₁ θ.1 0 0 - G₁ θ.1 0 0) + a) -
          (θ.2 + (ν₂ θ.1 0 0 - G₁ θ.1 0 0) + a) = ν₁ θ.1 0 0 - ν₂ θ.1 0 0 := fun _ ↦ by ring
      rw [vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, one_mul]
      dsimp only [phi₁]
      rw [hd]
      exact hs θ.1 0 0
    · simp only [phi₁, vecNorm_apply, vecSqNorm_apply, Fin.sum_univ_one,
        Real.sqrt_sq_eq_abs, one_mul]
      have hd : (θ.2 + (ν θ.1 0 0 - G₁ θ.1 0 0) + x 0 0) -
          (θ.2 + (ν θ.1 0 0 - G₁ θ.1 0 0) + y 0 0) = x 0 0 - y 0 0 := by ring
      rw [hd, ← Real.sqrt_sq_eq_abs]; refine Real.sqrt_le_sqrt ?_
      simpa [vecSqNorm_apply] using
        Finset.single_le_sum (f := fun s : Fin 2 ↦ (x s 0 - y s 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    · let xω : Fin 2 → Fin 1 → ℝ := fun s k ↦
        ∑ l : Fin 1, rotMatrix0 SigmaL₁ v0₁ U0₁ k l * model1.F ((s.1 : ℤ) + 1) ω l
      refine ⟨(hphi_fderiv_θ ν₁ xω θ).1, (hphi_fderiv_θ ν₂ xω θ).1, ?_⟩
      rw [(hphi_fderiv_θ ν₁ xω θ).2, (hphi_fderiv_θ ν₂ xω θ).2, sub_self, norm_zero, one_mul]
      exact add_nonneg ((abs_nonneg _).trans (hs 0 0 0)) ((norm_nonneg _).trans (hd 0 0 0))

end Papers.arxiv_2508_11619
