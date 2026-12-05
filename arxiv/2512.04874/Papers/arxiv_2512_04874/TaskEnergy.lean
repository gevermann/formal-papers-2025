module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Shorting Dynamics and
   Structured Kernel Regularization", arXiv:2512.04874 (v1), https://arxiv.org/abs/2512.04874.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04874.FiniteSampleKRR

import PaperLib.Analysis.OperatorIdeal.FiniteRank

/-!
# Task-Driven Effect Designs, Feature Covariance, and Task Energy

Sections 5.1–5.2 of James Tian, *Shorting Dynamics and Structured Kernel Regularization*
(`arXiv:2512.04874v1`, `skernel.tex:911-1019`, `\label{sec:5}`, `\label{lem:5-1}`):
- `section EffectDesigns`: `starProjection_mem_effectInterval`, `shortingSeq_starProjection_succ`,
  `shortingLimit_starProjection`, `smul_starProjection_mem_effectInterval`,
  `shortingSeq_smul_starProjection`, `tendsto_inner_shortingSeq_smul_starProjection_zero`,
  `shortingLimit_smul_starProjection`.
- `section EmpiricalCovariance`: `empiricalFeatureCov` (`Σ_X`), positivity, trace-class, and
  finite-rank bounds (`empiricalFeatureCov_nuclearENorm_lt_top_of_diag`,
  `hasFiniteRange_empiricalFeatureCov`).
- `section EnergyDecomposition` (Lemma 5.1): `conjugatedTaskOp` (`B_n`), `taskEnergy` (`E_n`),
  `taskEnergy_sub_succ`, `taskEnergy_succ_le`, `taskEnergy_antitone`, `taskEnergy_rankOne_step`.
-/
public section
noncomputable section
open Filter Topology InnerProductSpace
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace Matrix NNReal
namespace Papers.arxiv_2512_04874

/-! ### 1. Task-driven effect designs: nuisance-space projections and feature covariance -/

section EffectDesigns

variable {𝕜 ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]

private lemma isSelfAdjoint_subProjection (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection] :
    IsSelfAdjoint V.starProjection := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun x y ↦ ?_
  have h1 : ⟪V.starProjection x, y - V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x)
      (V.sub_starProjection_mem_orthogonal y)
  have h2 : ⟪x - V.starProjection x, V.starProjection y⟫_𝕜 = 0 :=
    Submodule.inner_left_of_mem_orthogonal (V.starProjection_apply_mem y)
      (V.sub_starProjection_mem_orthogonal x)
  rw [inner_sub_right, sub_eq_zero] at h1
  rw [inner_sub_left, sub_eq_zero] at h2
  exact h1.trans h2.symm

private lemma isStarProjection_subProjection (V : Submodule 𝕜 ℋ)
    [V.HasOrthogonalProjection] :
    IsStarProjection V.starProjection :=
  ⟨V.isIdempotentElem_starProjection, isSelfAdjoint_subProjection V⟩

private lemma starProjection_nonneg (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection] :
    0 ≤ V.starProjection :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr
    (ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_subProjection V))

private lemma starProjection_le_one (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] :
    U.starProjection ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have hsub : (1 : ℋ →L[𝕜] ℋ) - U.starProjection = (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
    ext x
    exact sub_eq_of_eq_add' (U.starProjection_add_starProjection_orthogonal x).symm
  rw [hsub]
  exact ContinuousLinearMap.IsPositive.of_isStarProjection
    (isStarProjection_subProjection (Uᗮ : Submodule 𝕜 ℋ))

omit [CompleteSpace ℋ] in
private lemma starProjection_eq_zero_of_orthogonal (V : Submodule 𝕜 ℋ)
    [V.HasOrthogonalProjection] {x : ℋ} (hx : x ∈ Vᗮ) : V.starProjection x = 0 := by
  rw [Submodule.starProjection_apply, V.orthogonalProjectionOnto_eq_zero_iff.mpr hx,
    Submodule.coe_zero]

omit [CompleteSpace ℋ] in
private lemma starProjection_comp_orthogonal_eq_zero (U : Submodule 𝕜 ℋ)
    [U.HasOrthogonalProjection] :
    U.starProjection ∘L (Uᗮ : Submodule 𝕜 ℋ).starProjection = 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  exact starProjection_eq_zero_of_orthogonal U ((Uᗮ : Submodule 𝕜 ℋ).starProjection_apply_mem x)

omit [CompleteSpace ℋ] in
private lemma orthogonal_comp_starProjection_eq_zero (U : Submodule 𝕜 ℋ)
    [U.HasOrthogonalProjection] :
    (Uᗮ : Submodule 𝕜 ℋ).starProjection ∘L U.starProjection = 0 := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, zero_apply]
  exact starProjection_eq_zero_of_orthogonal (Uᗮ : Submodule 𝕜 ℋ)
    (U.le_orthogonal_orthogonal (U.starProjection_apply_mem x))

omit [CompleteSpace ℋ] in
private lemma starProjection_apply_self (V : Submodule 𝕜 ℋ) [V.HasOrthogonalProjection]
    (x : ℋ) : V.starProjection (V.starProjection x) = V.starProjection x :=
  congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) V.isIdempotentElem_starProjection.eq

/-- Any orthogonal projection `U.starProjection` is a valid shorting effect `0 ≤ P_U ≤ 1`. -/
theorem starProjection_mem_effectInterval (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] :
    0 ≤ U.starProjection ∧ U.starProjection ≤ 1 :=
  ⟨starProjection_nonneg U, starProjection_le_one U⟩

/-- Any scalar-damped orthogonal projection `(c : 𝕜) • U.starProjection` with `0 ≤ c ≤ 1` is a
valid shorting effect `0 ≤ c • P_U ≤ 1`. -/
theorem smul_starProjection_mem_effectInterval (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection]
    {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    0 ≤ (c : 𝕜) • U.starProjection ∧ (c : 𝕜) • U.starProjection ≤ 1 := by
  refine ⟨smul_nonneg (RCLike.ofReal_nonneg.mpr hc0) (starProjection_nonneg U), ?_⟩
  have h1 : (c : 𝕜) • U.starProjection ≤ (1 : 𝕜) • U.starProjection := by
    rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
    have hsub : (1 : 𝕜) • U.starProjection - (c : 𝕜) • U.starProjection =
        ((1 - c : ℝ) : 𝕜) • U.starProjection := by
      ext x
      simp [sub_smul]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [hsub]
      exact (IsSelfAdjoint.of_nonneg (RCLike.ofReal_nonneg.mpr (sub_nonneg.mpr hc1))).smul
        (isSelfAdjoint_subProjection U)
    · rw [hsub, ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
        RCLike.conj_ofReal, RCLike.re_ofReal_mul]
      exact mul_nonneg (sub_nonneg.mpr hc1)
        ((ContinuousLinearMap.nonneg_iff_isPositive.mp
          (starProjection_nonneg U)).re_inner_nonneg_left x)
  rw [one_smul] at h1
  exact h1.trans (starProjection_le_one U)

omit [CompleteSpace ℋ] in
/-- Subspace support condition `c • P_U = P_U ∘L (c • P_U) ∘L P_U` for any scalar `c`. -/
theorem smul_starProjection_comp_eq (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] (c : 𝕜) :
    c • U.starProjection = U.starProjection ∘L (c • U.starProjection) ∘L U.starProjection := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, starProjection_apply_self]

/-- Closed-form trajectory for scheduled nuisance shorting `T_n = (c_n : 𝕜) • P_U` (`0 ≤ c_n ≤ 1`):
`R_n = (∏ k ∈ Finset.range n, (1 - c (k + 1))) • P_U + P_{Uᗮ}`. -/
theorem shortingSeq_smul_starProjection (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection]
    (c : ℕ → ℝ) (hc : ∀ n ≥ 1, 0 ≤ c n ∧ c n ≤ 1) :
    ∀ n : ℕ,
      shortingSeq (fun k ↦ (c k : 𝕜) • U.starProjection) n =
        ((∏ k ∈ Finset.range n, (1 - c (k + 1))) : 𝕜) • U.starProjection +
          (Uᗮ : Submodule 𝕜 ℋ).starProjection
  | 0 => by
    ext x
    simp
  | n + 1 => by
    set T : ℕ → ℋ →L[𝕜] ℋ := fun k ↦ (c k : 𝕜) • U.starProjection
    have hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1 := fun k hk ↦
      smul_starProjection_mem_effectInterval U (hc k hk).1 (hc k hk).2
    set α : ℝ := ∏ k ∈ Finset.range n, (1 - c (k + 1))
    have hα0 : 0 ≤ α := Finset.prod_nonneg fun k _ ↦
      sub_nonneg.mpr (hc (k + 1) (Nat.succ_pos k)).2
    have hRn : shortingSeq T n = (α : 𝕜) • U.starProjection +
        (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
      have h := shortingSeq_smul_starProjection U c hc n
      simpa [T, α] using h
    set Porth : ℋ →L[𝕜] ℋ := (Uᗮ : Submodule 𝕜 ℋ).starProjection
    set S : ℋ →L[𝕜] ℋ := (Real.sqrt α : 𝕜) • U.starProjection + Porth
    have hS0 : 0 ≤ S := add_nonneg
      (smul_nonneg (RCLike.ofReal_nonneg.mpr (Real.sqrt_nonneg α)) (starProjection_nonneg U))
      (starProjection_nonneg (Uᗮ : Submodule 𝕜 ℋ))
    have hS_sq : S ∘L S = shortingSeq T n := by
      rw [hRn]
      ext x
      have h12 : U.starProjection (Porth x) = 0 :=
        congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) (starProjection_comp_orthogonal_eq_zero U)
      have h21 : Porth (U.starProjection x) = 0 :=
        congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) (orthogonal_comp_starProjection_eq_zero U)
      have h11 : U.starProjection (U.starProjection x) = U.starProjection x :=
        starProjection_apply_self U x
      have h22 : Porth (Porth x) = Porth x :=
        starProjection_apply_self (Uᗮ : Submodule 𝕜 ℋ) x
      simp only [S, ContinuousLinearMap.comp_apply, add_apply, smul_apply, map_add, map_smul,
        h11, h12, h21, h22, smul_zero, add_zero, zero_add]
      rw [smul_smul, ← RCLike.ofReal_mul, Real.mul_self_sqrt hα0]
    have hsqrt : (shortingSeq T n).posSqrt = S :=
      ((ContinuousLinearMap.eq_posSqrt_iff (shortingSeq_nonneg T hT n)).mpr ⟨hS0, hS_sq⟩).symm
    rw [shortingSeq_succ, shortingStep_def, hsqrt]
    ext x
    have h12 : U.starProjection (Porth x) = 0 :=
      congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) (starProjection_comp_orthogonal_eq_zero U)
    have h21 : Porth (U.starProjection x) = 0 :=
      congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L x) (orthogonal_comp_starProjection_eq_zero U)
    have h11 : U.starProjection (U.starProjection x) = U.starProjection x :=
      starProjection_apply_self U x
    have h22 : Porth (Porth x) = Porth x :=
      starProjection_apply_self (Uᗮ : Submodule 𝕜 ℋ) x
    simp only [T, S, ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, add_apply,
      smul_apply, map_sub, map_add, map_smul, h11, h12, h21, h22, smul_zero, sub_zero, add_zero,
      zero_add]
    have hcoef : (Real.sqrt α * Real.sqrt α - (Real.sqrt α * c (n + 1)) * Real.sqrt α : ℝ) =
        ∏ k ∈ Finset.range (n + 1), (1 - c (k + 1)) := by
      rw [Finset.prod_range_succ]
      change Real.sqrt α * Real.sqrt α - (Real.sqrt α * c (n + 1)) * Real.sqrt α =
        α * (1 - c (n + 1))
      calc Real.sqrt α * Real.sqrt α - (Real.sqrt α * c (n + 1)) * Real.sqrt α
          = (Real.sqrt α * Real.sqrt α) * (1 - c (n + 1)) := by ring
        _ = α * (1 - c (n + 1)) := by rw [Real.mul_self_sqrt hα0]
    rw [smul_sub, smul_smul, smul_smul, smul_smul, ← sub_smul, ← RCLike.ofReal_mul,
      ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_sub, hcoef]
    push_cast
    rfl

/-- Exhaustion criterion for scheduled nuisance shorting `T_n = (c_n : 𝕜) • P_U`: if
`∏ k ∈ Finset.range n, (1 - c (k + 1)) → 0`, then `⟪x, R_n x⟫_𝕜 → 0` for all `x ∈ U`. -/
theorem tendsto_inner_shortingSeq_smul_starProjection_zero
    (U : Submodule 𝕜 ℋ) [CompleteSpace U] (c : ℕ → ℝ) (hc : ∀ n ≥ 1, 0 ≤ c n ∧ c n ≤ 1)
    (hprod : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - c (k + 1))) atTop (𝓝 0))
    {x : ℋ} (hx : x ∈ U) :
    Tendsto (fun n ↦ ⟪x, shortingSeq (fun k ↦ (c k : 𝕜) • U.starProjection) n x⟫_𝕜)
      atTop (𝓝 0) := by
  have hrew : (fun n ↦ ⟪x, shortingSeq (fun k ↦ (c k : 𝕜) • U.starProjection) n x⟫_𝕜) =
      fun n ↦ ((∏ k ∈ Finset.range n, (1 - c (k + 1))) : 𝕜) * ⟪x, x⟫_𝕜 := by
    ext n
    rw [shortingSeq_smul_starProjection U c hc n]
    have hPx : U.starProjection x = x := U.starProjection_eq_self_iff.mpr hx
    have hPox : (Uᗮ : Submodule 𝕜 ℋ).starProjection x = 0 := by
      simp [Submodule.starProjection_apply,
        (Uᗮ : Submodule 𝕜 ℋ).orthogonalProjectionOnto_eq_zero_iff.mpr
          (U.le_orthogonal_orthogonal hx)]
    simp [hPx, hPox, inner_smul_right]
  rw [hrew]
  simpa using ((RCLike.ofRealCLM.continuous.tendsto _).comp hprod).mul_const ⟪x, x⟫_𝕜

/-- Strong limit `R_∞ = P_{Uᗮ}` for scheduled nuisance shorting `T_n = (c_n : 𝕜) • P_U` whenever
`∏ k ∈ Finset.range n, (1 - c (k + 1)) → 0`. -/
theorem shortingLimit_smul_starProjection
    (U : Submodule 𝕜 ℋ) [CompleteSpace U] (c : ℕ → ℝ) (hc : ∀ n ≥ 1, 0 ≤ c n ∧ c n ≤ 1)
    (hprod : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, (1 - c (k + 1))) atTop (𝓝 0)) :
    shortingLimit (fun k ↦ (c k : 𝕜) • U.starProjection)
        (fun n hn ↦ smul_starProjection_mem_effectInterval U (hc n hn).1 (hc n hn).2) =
      (Uᗮ : Submodule 𝕜 ℋ).starProjection :=
  shortingLimit_eq_starProjection_orthogonal U (fun k ↦ (c k : 𝕜) • U.starProjection)
    (fun n hn ↦ smul_starProjection_mem_effectInterval U (hc n hn).1 (hc n hn).2)
    (fun n _ ↦ smul_starProjection_comp_eq U (c n : 𝕜))
    (fun _ hx ↦ tendsto_inner_shortingSeq_smul_starProjection_zero U c hc hprod hx)

/-- Exact closed-form trajectory `R_n = P_{Uᗮ}` (`n ≥ 1`) for pure projection shorting
`T_n = P_U`. -/
theorem shortingSeq_starProjection_succ (U : Submodule 𝕜 ℋ) [U.HasOrthogonalProjection] (n : ℕ) :
    shortingSeq (fun _ ↦ U.starProjection) (n + 1) = (Uᗮ : Submodule 𝕜 ℋ).starProjection := by
  have h := shortingSeq_smul_starProjection U (fun _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (n + 1)
  simpa [Finset.prod_range_succ] using h

/-- Exhaustion `⟪x, shortingSeq (fun _ ↦ U.starProjection) n x⟫_𝕜 → 0` for all `x ∈ U`. -/
theorem tendsto_inner_shortingSeq_starProjection_zero (U : Submodule 𝕜 ℋ)
    [CompleteSpace U] {x : ℋ} (hx : x ∈ U) :
    Tendsto (fun n ↦ ⟪x, shortingSeq (fun _ ↦ U.starProjection) n x⟫_𝕜) atTop (𝓝 0) := by
  have hprod : Tendsto (fun n : ℕ ↦ ∏ _k ∈ Finset.range n, (1 - (1 : ℝ))) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦
      Finset.prod_eq_zero (Finset.mem_range.mpr hn) (sub_self (1 : ℝ))
  simpa using tendsto_inner_shortingSeq_smul_starProjection_zero U (fun _ ↦ 1)
    (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) hprod hx

/-- Strong limit `R_∞ = P_{Uᗮ}` for pure projection shorting `T_n = P_U`. -/
theorem shortingLimit_starProjection (U : Submodule 𝕜 ℋ) [CompleteSpace U] :
    shortingLimit (fun _ ↦ U.starProjection) (fun _ _ ↦ starProjection_mem_effectInterval U) =
      (Uᗮ : Submodule 𝕜 ℋ).starProjection :=
  shortingLimit_eq_starProjection_orthogonal U (fun _ ↦ U.starProjection)
    (fun _ _ ↦ starProjection_mem_effectInterval U)
    (fun _ _ ↦ by simpa using smul_starProjection_comp_eq U (1 : 𝕜))
    (fun _ hx ↦ tendsto_inner_shortingSeq_starProjection_zero U hx)

end EffectDesigns

section EmpiricalCovariance

variable {𝕜 S H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Empirical feature covariance operator `Σ_X = (1 / m) ∑_{i=1}^m V(s_i) ∘L V(s_i)†` on
`RKHS.OfKernel K`. -/
@[expose] def empiricalFeatureCov (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K :=
  (((m : ℝ)⁻¹ : 𝕜)) • ∑ i : Fin m,
    RKHS.canonicalFeatureMap K (s i) ∘L (RKHS.canonicalFeatureMap K (s i)).adjoint

/-- Definitional unfolding of `empiricalFeatureCov`. -/
theorem empiricalFeatureCov_def (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    empiricalFeatureCov K s =
      (((m : ℝ)⁻¹ : 𝕜)) • ∑ i : Fin m,
        RKHS.canonicalFeatureMap K (s i) ∘L (RKHS.canonicalFeatureMap K (s i)).adjoint := rfl

/-- Pointwise evaluation of `empiricalFeatureCov`. -/
@[simp]
theorem empiricalFeatureCov_apply (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) (x : RKHS.OfKernel K) :
    empiricalFeatureCov K s x =
      (((m : ℝ)⁻¹ : 𝕜)) • ∑ i : Fin m,
        RKHS.canonicalFeatureMap K (s i) ((RKHS.canonicalFeatureMap K (s i)).adjoint x) := by
  simp [empiricalFeatureCov_def]

/-- Factorization `Σ_X = (1 / m) V_X ∘L V_X†` in terms of `samplingOp`. -/
theorem empiricalFeatureCov_eq_samplingOp (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    empiricalFeatureCov K s =
      (((m : ℝ)⁻¹ : 𝕜)) • (samplingOp K s ∘L (samplingOp K s).adjoint) := by
  ext x
  simp only [empiricalFeatureCov_apply, smul_apply, ContinuousLinearMap.comp_apply,
    samplingOp_apply, samplingOp_adjoint_apply]

/-- Positivity of the empirical feature covariance operator: `0 ≤ empiricalFeatureCov K s`. -/
theorem empiricalFeatureCov_nonneg (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) :
    0 ≤ empiricalFeatureCov K s := by
  rw [empiricalFeatureCov_eq_samplingOp]
  refine smul_nonneg (by positivity) ?_
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 := ContinuousLinearMap.isPositive_one.adjoint_conj (samplingOp K s).adjoint
  rwa [ContinuousLinearMap.adjoint_adjoint] at h1

/-- Trace-class membership of `empiricalFeatureCov K s` on an arbitrary complete Hilbert space `H`
whenever each diagonal kernel evaluation `K (s i) (s i)` has finite nuclear gauge. -/
theorem empiricalFeatureCov_nuclearENorm_lt_top_of_diag
    (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    {m : ℕ} (s : Fin m → S) (hdiag : ∀ i : Fin m, (K (s i) (s i)).nuclearENorm < ∞) :
    (empiricalFeatureCov K s).nuclearENorm < ∞ := by
  let b := (exists_hilbertBasis 𝕜 H).choose_spec.choose
  have hmem : empiricalFeatureCov K s ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge
        (RKHS.OfKernel K) (RKHS.OfKernel K)).finiteSubmodule := by
    rw [empiricalFeatureCov_def]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    set Vi := RKHS.canonicalFeatureMap K (s i)
    have hK_mem : K (s i) (s i) ∈
        ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge H H).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact hdiag i
    have hsum : Summable fun j ↦ RCLike.re ⟪b j, K (s i) (s i) (b j)⟫_𝕜 :=
      ContinuousLinearMap.summable_re_inner_of_mem_traceClass hK_mem b
    have hsq : Summable fun j ↦ ‖Vi (b j)‖ ^ 2 := by
      refine hsum.congr fun j ↦ ?_
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
      have hadj : K (s i) (s i) (b j) = Vi.adjoint (Vi (b j)) :=
        congrArg (fun L : H →L[𝕜] H ↦ L (b j))
          (RKHS.canonicalFeatureMap_adjoint_comp K (s i) (s i)).symm
      rw [hadj, ContinuousLinearMap.adjoint_inner_right]
    have hVi : Vi.IsHilbertSchmidt :=
      (Vi.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
        ((Vi.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsq)
    exact hVi.comp_mem_traceClass hVi.adjoint
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem

/-- Finite-rank property of `empiricalFeatureCov K s` whenever `H` is finite-dimensional. -/
theorem hasFiniteRange_empiricalFeatureCov (K : Matrix S S (H →L[𝕜] H)) [Fact K.PosSemidef]
    [FiniteDimensional 𝕜 H] {m : ℕ} (s : Fin m → S) :
    ((empiricalFeatureCov K s : RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K) :
      RKHS.OfKernel K →ₗ[𝕜] RKHS.OfKernel K).HasFiniteRange := by
  have hfin_dom : FiniteDimensional 𝕜 (SampleSpace H m) :=
    Module.Finite.equiv (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin m ↦ H)).symm.toLinearEquiv
  have hV_fin : ((samplingOp K s : SampleSpace H m →L[𝕜] RKHS.OfKernel K) :
      SampleSpace H m →ₗ[𝕜] RKHS.OfKernel K).HasFiniteRange := by
    rw [LinearMap.hasFiniteRange_iff_range, LinearMap.range_eq_map]
    exact (@Module.Finite.fg_top 𝕜 (SampleSpace H m) _ _ _ hfin_dom).map _
  rw [empiricalFeatureCov_eq_samplingOp, LinearMap.hasFiniteRange_iff_range]
  have hsub : LinearMap.range (((((m : ℝ)⁻¹ : 𝕜) • (samplingOp K s ∘L (samplingOp K s).adjoint) :
      RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)) : RKHS.OfKernel K →ₗ[𝕜] RKHS.OfKernel K) ≤
      LinearMap.range ((samplingOp K s : SampleSpace H m →L[𝕜] RKHS.OfKernel K) :
        SampleSpace H m →ₗ[𝕜] RKHS.OfKernel K) := by
    rintro _ ⟨x, rfl⟩
    refine ⟨((m : ℝ)⁻¹ : 𝕜) • ((samplingOp K s).adjoint x), ?_⟩
    simp
  have hfin_range : FiniteDimensional 𝕜 (LinearMap.range
      ((samplingOp K s : SampleSpace H m →L[𝕜] RKHS.OfKernel K) :
        SampleSpace H m →ₗ[𝕜] RKHS.OfKernel K)) :=
    Module.Finite.iff_fg.mpr hV_fin
  have hfin_sub : FiniteDimensional 𝕜 (LinearMap.range
      (((((m : ℝ)⁻¹ : 𝕜) • (samplingOp K s ∘L (samplingOp K s).adjoint) :
        RKHS.OfKernel K →L[𝕜] RKHS.OfKernel K)) : RKHS.OfKernel K →ₗ[𝕜] RKHS.OfKernel K)) :=
    Submodule.finiteDimensional_of_le hsub
  exact (Submodule.fg_top _).mp (@Module.Finite.fg_top 𝕜 _ _ _ _ hfin_sub)

end EmpiricalCovariance

/-! ### 2. Shorting-based task energy decomposition -/

section EnergyDecomposition

variable {𝕜 ℋ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup ℋ] [InnerProductSpace 𝕜 ℋ] [CompleteSpace ℋ]

/-- Conjugated task operator `B_n = R_n^{1/2} ∘L B ∘L R_n^{1/2}`. -/
@[expose] def conjugatedTaskOp (B : ℋ →L[𝕜] ℋ) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    ℋ →L[𝕜] ℋ :=
  (shortingSeq T n).posSqrt ∘L B ∘L (shortingSeq T n).posSqrt

/-- Definitional unfolding of `conjugatedTaskOp`. -/
theorem conjugatedTaskOp_def (B : ℋ →L[𝕜] ℋ) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    conjugatedTaskOp B T n =
      (shortingSeq T n).posSqrt ∘L B ∘L (shortingSeq T n).posSqrt := rfl

/-- Pointwise evaluation of `conjugatedTaskOp`. -/
@[simp]
theorem conjugatedTaskOp_apply (B : ℋ →L[𝕜] ℋ) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) (x : ℋ) :
    conjugatedTaskOp B T n x =
      (shortingSeq T n).posSqrt (B ((shortingSeq T n).posSqrt x)) := rfl

/-- Positivity of `B_n = R_n^{1/2} ∘L B ∘L R_n^{1/2}` whenever `0 ≤ B`. -/
theorem conjugatedTaskOp_nonneg {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    0 ≤ conjugatedTaskOp B T n := by
  rw [conjugatedTaskOp_def, ContinuousLinearMap.nonneg_iff_isPositive]
  have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp hB).adjoint_conj
    (shortingSeq T n).posSqrt
  rwa [ContinuousLinearMap.adjoint_posSqrt] at h1

/-- Self-adjointness of `B_n = R_n^{1/2} ∘L B ∘L R_n^{1/2}` whenever `0 ≤ B`. -/
theorem isSelfAdjoint_conjugatedTaskOp {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    IsSelfAdjoint (conjugatedTaskOp B T n) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (conjugatedTaskOp_nonneg hB T n)).isSelfAdjoint

/-- Task energy `E_n = RCLike.re (R_n^{1/2} B R_n^{1/2}).operatorTrace`. -/
@[expose] def taskEnergy (B : ℋ →L[𝕜] ℋ) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) : ℝ :=
  RCLike.re (conjugatedTaskOp B T n).operatorTrace

/-- Definitional unfolding of `taskEnergy`. -/
theorem taskEnergy_def (B : ℋ →L[𝕜] ℋ) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    taskEnergy B T n = RCLike.re (conjugatedTaskOp B T n).operatorTrace := rfl

/-- Nonnegativity of `taskEnergy B T n` whenever `0 ≤ B`. -/
theorem taskEnergy_nonneg {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B) (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    0 ≤ taskEnergy B T n :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (conjugatedTaskOp_nonneg hB T n)).re_operatorTrace_nonneg

/-- Any finite-rank continuous endomorphism on a complete Hilbert space belongs to the trace-class
ideal and has finite nuclear gauge. -/
theorem hasFiniteRange_nuclearENorm_lt_top {A : ℋ →L[𝕜] ℋ}
    (hA : (A : ℋ →ₗ[𝕜] ℋ).HasFiniteRange) :
    A.nuclearENorm < ∞ := by
  obtain ⟨k, v, f, _, _, rfl⟩ := ContinuousLinearMap.exists_eq_sum_smulRight_of_hasFiniteRange hA
  have hmem : (∑ i : Fin k, (f i).smulRight (v i)) ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge ℋ ℋ).finiteSubmodule := by
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass, ContinuousLinearMap.nuclearENorm_smulRight]
    exact ENNReal.mul_lt_top eNorm_lt_top eNorm_lt_top
  rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem

/-- If `B` has finite nuclear gauge (`B.nuclearENorm < ∞`), then `B_n = R_n^{1/2} B R_n^{1/2}`
has finite nuclear gauge for every `n : ℕ`. -/
theorem conjugatedTaskOp_nuclearENorm_lt_top {B : ℋ →L[𝕜] ℋ} (hB_tc : B.nuclearENorm < ∞)
    (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ) :
    (conjugatedTaskOp B T n).nuclearENorm < ∞ := by
  have hR : (B ∘L (shortingSeq T n).posSqrt).nuclearENorm < ∞ := by
    have hmem := ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top hB_tc
      (shortingSeq T n).posSqrt
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem
  have hL := ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hR
    (shortingSeq T n).posSqrt
  rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, ← ContinuousLinearMap.comp_assoc] at hL
  exact hL

private lemma isHilbertSchmidt_shortingSeq_posSqrt_comp
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    ((shortingSeq T n).posSqrt ∘L B.posSqrt).IsHilbertSchmidt := by
  set X : ℋ →L[𝕜] ℋ := B.posSqrt ∘L (shortingSeq T n).posSqrt
  let b := (exists_hilbertBasis 𝕜 ℋ).choose_spec.choose
  have hBn_mem : conjugatedTaskOp B T n ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge ℋ ℋ).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hsum : Summable fun i ↦ RCLike.re ⟪b i, conjugatedTaskOp B T n (b i)⟫_𝕜 :=
    ContinuousLinearMap.summable_re_inner_of_mem_traceClass hBn_mem b
  have hsq : Summable fun i ↦ ‖X (b i)‖ ^ 2 := by
    refine hsum.congr fun i ↦ ?_
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), conjugatedTaskOp_apply]
    change RCLike.re ⟪b i, (shortingSeq T n).posSqrt (B ((shortingSeq T n).posSqrt (b i)))⟫_𝕜 =
      RCLike.re ⟪B.posSqrt ((shortingSeq T n).posSqrt (b i)),
        B.posSqrt ((shortingSeq T n).posSqrt (b i))⟫_𝕜
    have h1 : ⟪b i, (shortingSeq T n).posSqrt (B ((shortingSeq T n).posSqrt (b i)))⟫_𝕜 =
        ⟪(shortingSeq T n).posSqrt (b i), B ((shortingSeq T n).posSqrt (b i))⟫_𝕜 := by
      have hadj := ContinuousLinearMap.adjoint_inner_right (shortingSeq T n).posSqrt (b i)
        (B ((shortingSeq T n).posSqrt (b i)))
      rw [ContinuousLinearMap.adjoint_posSqrt] at hadj
      exact hadj
    have h2 : ⟪(shortingSeq T n).posSqrt (b i), B ((shortingSeq T n).posSqrt (b i))⟫_𝕜 =
        ⟪B.posSqrt ((shortingSeq T n).posSqrt (b i)),
          B.posSqrt ((shortingSeq T n).posSqrt (b i))⟫_𝕜 := by
      have hBB : B ((shortingSeq T n).posSqrt (b i)) =
          B.posSqrt (B.posSqrt ((shortingSeq T n).posSqrt (b i))) :=
        congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L ((shortingSeq T n).posSqrt (b i)))
          (ContinuousLinearMap.posSqrt_comp_posSqrt hB).symm
      rw [hBB]
      have hadj := ContinuousLinearMap.adjoint_inner_right B.posSqrt
        ((shortingSeq T n).posSqrt (b i)) (B.posSqrt ((shortingSeq T n).posSqrt (b i)))
      rw [ContinuousLinearMap.adjoint_posSqrt] at hadj
      exact hadj
    rw [h1, h2]
  have hX : X.IsHilbertSchmidt :=
    (X.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
      ((X.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hsq)
  have hXadj : X.adjoint = (shortingSeq T n).posSqrt ∘L B.posSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt]
  simpa [hXadj] using hX.adjoint

private lemma norm_sq_posSqrt_comp_posSqrt {B : ℋ →L[𝕜] ℋ} (T : ℕ → ℋ →L[𝕜] ℋ)
    (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (m : ℕ) (v : ℋ) :
    ‖((shortingSeq T m).posSqrt ∘L B.posSqrt) v‖ ^ 2 =
      RCLike.re ⟪B.posSqrt v, shortingSeq T m (B.posSqrt v)⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ContinuousLinearMap.comp_apply]
  have hRR : shortingSeq T m (B.posSqrt v) =
      (shortingSeq T m).posSqrt ((shortingSeq T m).posSqrt (B.posSqrt v)) :=
    congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L (B.posSqrt v))
      (ContinuousLinearMap.posSqrt_comp_posSqrt (shortingSeq_nonneg T hT m)).symm
  have hadj := ContinuousLinearMap.adjoint_inner_right (shortingSeq T m).posSqrt (B.posSqrt v)
    ((shortingSeq T m).posSqrt (B.posSqrt v))
  rw [ContinuousLinearMap.adjoint_posSqrt] at hadj
  rw [hRR, hadj]

private lemma isHilbertSchmidt_succ_posSqrt_comp
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    ((shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt).IsHilbertSchmidt := by
  have hZn : ((shortingSeq T n).posSqrt ∘L B.posSqrt).IsHilbertSchmidt :=
    isHilbertSchmidt_shortingSeq_posSqrt_comp hB T n hBn
  set Zn1 : ℋ →L[𝕜] ℋ := (shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt
  let b := (exists_hilbertBasis 𝕜 ℋ).choose_spec.choose
  have hZn_sq : Summable fun i ↦ ‖((shortingSeq T n).posSqrt ∘L B.posSqrt) (b i)‖ ^ 2 :=
    (((shortingSeq T n).posSqrt ∘L B.posSqrt).hilbertSchmidtEnergy_ne_top_iff_summable b).mp
      ((((shortingSeq T n).posSqrt ∘L B.posSqrt).isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
        b).mp hZn)
  have hle (i : (exists_hilbertBasis 𝕜 ℋ).choose) :
      ‖Zn1 (b i)‖ ^ 2 ≤ ‖((shortingSeq T n).posSqrt ∘L B.posSqrt) (b i)‖ ^ 2 := by
    rw [norm_sq_posSqrt_comp_posSqrt T hT (n + 1) (b i),
      norm_sq_posSqrt_comp_posSqrt T hT n (b i)]
    have hpos : 0 ≤ RCLike.re ⟪B.posSqrt (b i),
        (shortingSeq T n - shortingSeq T (n + 1)) (B.posSqrt (b i))⟫_𝕜 :=
      (ContinuousLinearMap.le_def.mp (shortingSeq_succ_le T hT n)).re_inner_nonneg_right
        (B.posSqrt (b i))
    rw [sub_apply, inner_sub_right, map_sub, sub_nonneg] at hpos
    exact hpos
  have hZn1_sq : Summable fun i ↦ ‖Zn1 (b i)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hZn_sq
  exact (Zn1.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top b).mpr
    ((Zn1.hilbertSchmidtEnergy_ne_top_iff_summable b).mpr hZn1_sq)

/-- Trace-class permanence across shorting steps: if `(conjugatedTaskOp B T n).nuclearENorm < ∞`,
then `(conjugatedTaskOp B T (n + 1)).nuclearENorm < ∞`. -/
theorem conjugatedTaskOp_succ_nuclearENorm_lt_top
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    (conjugatedTaskOp B T (n + 1)).nuclearENorm < ∞ := by
  have hZn1 := isHilbertSchmidt_succ_posSqrt_comp hB T hT n hBn
  have hmem := hZn1.comp_mem_traceClass hZn1.adjoint
  have heq : ((shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt) ∘L
      ((shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt).adjoint = conjugatedTaskOp B T (n + 1) := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt]
    calc ((shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt) ∘L
          (B.posSqrt ∘L (shortingSeq T (n + 1)).posSqrt)
        = (shortingSeq T (n + 1)).posSqrt ∘L (B.posSqrt ∘L B.posSqrt) ∘L
            (shortingSeq T (n + 1)).posSqrt := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = conjugatedTaskOp B T (n + 1) := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hB, conjugatedTaskOp_def]
  rw [heq, TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass] at hmem
  exact hmem

/-- Operator trace identity: whenever `(conjugatedTaskOp B T n).nuclearENorm < ∞`,
`(B_n).operatorTrace - (B_{n+1}).operatorTrace = (B_n ∘L T_{n+1}).operatorTrace`. -/
theorem operatorTrace_conjugatedTaskOp_sub_succ
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    (conjugatedTaskOp B T n).operatorTrace - (conjugatedTaskOp B T (n + 1)).operatorTrace =
      (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace := by
  set Zn : ℋ →L[𝕜] ℋ := (shortingSeq T n).posSqrt ∘L B.posSqrt
  set Zn1 : ℋ →L[𝕜] ℋ := (shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt
  have hZn : Zn.IsHilbertSchmidt := isHilbertSchmidt_shortingSeq_posSqrt_comp hB T n hBn
  have hZn1 : Zn1.IsHilbertSchmidt := isHilbertSchmidt_succ_posSqrt_comp hB T hT n hBn
  have hZn_adj : Zn.adjoint = B.posSqrt ∘L (shortingSeq T n).posSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt]
  have hZn1_adj : Zn1.adjoint = B.posSqrt ∘L (shortingSeq T (n + 1)).posSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt]
  have hBn_eq : Zn ∘L Zn.adjoint = conjugatedTaskOp B T n := by
    rw [hZn_adj]
    calc ((shortingSeq T n).posSqrt ∘L B.posSqrt) ∘L (B.posSqrt ∘L (shortingSeq T n).posSqrt)
        = (shortingSeq T n).posSqrt ∘L (B.posSqrt ∘L B.posSqrt) ∘L (shortingSeq T n).posSqrt := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = conjugatedTaskOp B T n := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hB, conjugatedTaskOp_def]
  have hBn1_eq : Zn1 ∘L Zn1.adjoint = conjugatedTaskOp B T (n + 1) := by
    rw [hZn1_adj]
    calc ((shortingSeq T (n + 1)).posSqrt ∘L B.posSqrt) ∘L
          (B.posSqrt ∘L (shortingSeq T (n + 1)).posSqrt)
        = (shortingSeq T (n + 1)).posSqrt ∘L (B.posSqrt ∘L B.posSqrt) ∘L
            (shortingSeq T (n + 1)).posSqrt := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = conjugatedTaskOp B T (n + 1) := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hB, conjugatedTaskOp_def]
  have htr_n : (conjugatedTaskOp B T n).operatorTrace = (Zn.adjoint ∘L Zn).operatorTrace := by
    rw [← hBn_eq]
    exact hZn.operatorTrace_comp_comm hZn.adjoint
  have htr_n1 : (conjugatedTaskOp B T (n + 1)).operatorTrace =
      (Zn1.adjoint ∘L Zn1).operatorTrace := by
    rw [← hBn1_eq]
    exact hZn1.operatorTrace_comp_comm hZn1.adjoint
  have htr_step : (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace =
      ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).operatorTrace := by
    have hcomm := (hZn.adjoint.comp_right (T (n + 1))).operatorTrace_comp_comm hZn
    calc (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace
        = ((Zn ∘L Zn.adjoint) ∘L T (n + 1)).operatorTrace := by rw [hBn_eq]
      _ = (Zn ∘L (Zn.adjoint ∘L T (n + 1))).operatorTrace := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).operatorTrace := hcomm.symm
  have hop_add : Zn.adjoint ∘L Zn = Zn1.adjoint ∘L Zn1 + (Zn.adjoint ∘L T (n + 1)) ∘L Zn := by
    ext v
    have hsub := congrArg (fun L : ℋ →L[𝕜] ℋ ↦ L (B.posSqrt v)) (shortingSeq_sub_succ T hT n)
    have hRn : shortingSeq T n (B.posSqrt v) =
        shortingSeq T (n + 1) (B.posSqrt v) + shortingResidualOp T n (B.posSqrt v) := by
      rw [sub_apply] at hsub
      exact eq_add_of_sub_eq' hsub
    calc (Zn.adjoint ∘L Zn) v
        = B.posSqrt (((shortingSeq T n).posSqrt ∘L (shortingSeq T n).posSqrt) (B.posSqrt v)) := by
          simp only [Zn, hZn_adj, ContinuousLinearMap.comp_apply]
      _ = B.posSqrt (shortingSeq T n (B.posSqrt v)) := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt (shortingSeq_nonneg T hT n)]
      _ = B.posSqrt (shortingSeq T (n + 1) (B.posSqrt v) +
            shortingResidualOp T n (B.posSqrt v)) := by rw [hRn]
      _ = B.posSqrt (shortingSeq T (n + 1) (B.posSqrt v)) +
            B.posSqrt (shortingResidualOp T n (B.posSqrt v)) := map_add _ _ _
      _ = B.posSqrt (((shortingSeq T (n + 1)).posSqrt ∘L
            (shortingSeq T (n + 1)).posSqrt) (B.posSqrt v)) +
            B.posSqrt (shortingResidualOp T n (B.posSqrt v)) := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt (shortingSeq_nonneg T hT (n + 1))]
      _ = (Zn1.adjoint ∘L Zn1 + (Zn.adjoint ∘L T (n + 1)) ∘L Zn) v := by
          simp [Zn, Zn1, hZn_adj, hZn1_adj]
  have hm1 : Zn1.adjoint ∘L Zn1 ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge ℋ ℋ).finiteSubmodule :=
    hZn1.adjoint.comp_mem_traceClass hZn1
  have hm2 : (Zn.adjoint ∘L T (n + 1)) ∘L Zn ∈
      ((TauCeti.OperatorIdealFamily.traceClass 𝕜).operatorGauge ℋ ℋ).finiteSubmodule :=
    (hZn.adjoint.comp_right (T (n + 1))).comp_mem_traceClass hZn
  have htr_add : (Zn.adjoint ∘L Zn).operatorTrace =
      (Zn1.adjoint ∘L Zn1).operatorTrace + ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).operatorTrace := by
    rw [hop_add]
    exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hm1 hm2
  rw [htr_n, htr_n1, htr_step, htr_add, add_sub_cancel_left]

/-- Exact per-step task energy drop: whenever `(conjugatedTaskOp B T n).nuclearENorm < ∞`,
`E_n - E_{n+1} = RCLike.re (B_n ∘L T_{n+1}).operatorTrace`. -/
theorem taskEnergy_sub_succ
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    taskEnergy B T n - taskEnergy B T (n + 1) =
      RCLike.re (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace := by
  rw [taskEnergy_def, taskEnergy_def, ← map_sub,
    operatorTrace_conjugatedTaskOp_sub_succ hB T hT n hBn]

/-- Nonnegativity of the per-step task energy drop: whenever
`(conjugatedTaskOp B T n).nuclearENorm < ∞`, `0 ≤ RCLike.re (B_n ∘L T_{n+1}).operatorTrace`. -/
theorem re_operatorTrace_conjugatedTaskOp_comp_nonneg
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    0 ≤ RCLike.re (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace := by
  set Zn : ℋ →L[𝕜] ℋ := (shortingSeq T n).posSqrt ∘L B.posSqrt
  have hZn : Zn.IsHilbertSchmidt := isHilbertSchmidt_shortingSeq_posSqrt_comp hB T n hBn
  have hZn_adj : Zn.adjoint = B.posSqrt ∘L (shortingSeq T n).posSqrt := by
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_posSqrt,
      ContinuousLinearMap.adjoint_posSqrt]
  have hBn_eq : Zn ∘L Zn.adjoint = conjugatedTaskOp B T n := by
    rw [hZn_adj]
    calc ((shortingSeq T n).posSqrt ∘L B.posSqrt) ∘L (B.posSqrt ∘L (shortingSeq T n).posSqrt)
        = (shortingSeq T n).posSqrt ∘L (B.posSqrt ∘L B.posSqrt) ∘L (shortingSeq T n).posSqrt := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = conjugatedTaskOp B T n := by
          rw [ContinuousLinearMap.posSqrt_comp_posSqrt hB, conjugatedTaskOp_def]
  have htr_step : (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace =
      ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).operatorTrace := by
    have hcomm := (hZn.adjoint.comp_right (T (n + 1))).operatorTrace_comp_comm hZn
    calc (conjugatedTaskOp B T n ∘L T (n + 1)).operatorTrace
        = ((Zn ∘L Zn.adjoint) ∘L T (n + 1)).operatorTrace := by rw [hBn_eq]
      _ = (Zn ∘L (Zn.adjoint ∘L T (n + 1))).operatorTrace := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).operatorTrace := hcomm.symm
  have hpos : ((Zn.adjoint ∘L T (n + 1)) ∘L Zn).IsPositive := by
    have h1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
      (hT (n + 1) (Nat.succ_pos n)).1).adjoint_conj Zn
    simpa only [ContinuousLinearMap.comp_assoc] using h1
  rw [htr_step]
  exact hpos.re_operatorTrace_nonneg

/-- Stepwise monotonicity of task energy: whenever `(conjugatedTaskOp B T n).nuclearENorm < ∞`,
`taskEnergy B T (n + 1) ≤ taskEnergy B T n`. -/
theorem taskEnergy_succ_le
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) :
    taskEnergy B T (n + 1) ≤ taskEnergy B T n := by
  have hdiff := taskEnergy_sub_succ hB T hT n hBn
  have hnn := re_operatorTrace_conjugatedTaskOp_comp_nonneg hB T hT n hBn
  linarith

/-- Full antitone trajectory of `taskEnergy B T` whenever `B` is trace class (`B.nuclearENorm < ∞`).
-/
theorem taskEnergy_antitone
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B) (hB_tc : B.nuclearENorm < ∞)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) :
    Antitone (taskEnergy B T) :=
  antitone_nat_of_succ_le fun n ↦
    taskEnergy_succ_le hB T hT n (conjugatedTaskOp_nuclearENorm_lt_top hB_tc T n)

/-- Rank-one energy reduction: when `T (n + 1) = rankOne 𝕜 w w` and
`(conjugatedTaskOp B T n).nuclearENorm < ∞`, `E_n - E_{n+1} = RCLike.re ⟪w, B_n w⟫_𝕜`. -/
theorem taskEnergy_rankOne_step
    {B : ℋ →L[𝕜] ℋ} (hB : 0 ≤ B)
    (T : ℕ → ℋ →L[𝕜] ℋ) (hT : ∀ k ≥ 1, 0 ≤ T k ∧ T k ≤ 1) (n : ℕ)
    (hBn : (conjugatedTaskOp B T n).nuclearENorm < ∞) (w : ℋ)
    (hT1 : T (n + 1) = InnerProductSpace.rankOne 𝕜 w w) :
    taskEnergy B T n - taskEnergy B T (n + 1) =
      RCLike.re ⟪w, conjugatedTaskOp B T n w⟫_𝕜 := by
  rw [taskEnergy_sub_succ hB T hT n hBn, hT1,
    ContinuousLinearMap.re_operatorTrace_comp_rankOne]

end EnergyDecomposition

end Papers.arxiv_2512_04874

end
