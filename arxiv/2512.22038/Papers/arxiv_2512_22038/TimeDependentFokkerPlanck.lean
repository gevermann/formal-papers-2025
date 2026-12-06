module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038v1,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22038.ContinuousTimeLimit

/-!
# Time-Dependent and Distribution-Dependent Fokker–Planck Gaussian Closure

Generalization of the continuous-time Ornstein–Uhlenbeck Gaussian closure in
`Papers.arxiv_2512_22038.ContinuousTimeLimit` to time-dependent and distribution-dependent rating
diffusion `Σ(μ_t)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations (`Papers.arxiv_2512_22038.MeanFieldRating`)

* `ouTimeDepDuhamelCov`, `ouTimeDepCov`, `ouTimeDepTransitionMeasure`: time-inhomogeneous OU
  Duhamel covariance, covariance flow, and transition measure for `σ_X : ℝ → ℝ`.
* `hasDerivAt_ouTimeDepCov`, `ouTimeDepTransitionMeasure_multivariateGaussian`: exact Lyapunov ODE
  and measure-level Gaussian closure for time-varying rating diffusion.
* `hasDerivAt_bivariateGaussianDensity_of_lyapunov`,
  `hasDerivAt_bivariateGaussianDensity_ouTimeDep`,
  `hasDerivAt_bivariateGaussianDensity_mckeanVlasov`: pointwise Fokker–Planck PDE closure for any
  Lyapunov-ODE covariance trajectory, for time-dependent OU diffusion, and for the nonlinear
  McKean–Vlasov system (Eq. (30), Proposition A.2).
* `exists_mckeanVlasov_gaussian_pde_witness`,
  `exists_ouTimeDep_nonconst_gaussian_pde_witness`: non-degenerate joint-hypothesis witnesses.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2512_22038.MeanFieldRating

/-! ### 1. Time-Dependent Ornstein–Uhlenbeck Duhamel Covariance and Flow -/

section TimeDependentOU

/-- Time-inhomogeneous Duhamel covariance integral for rating diffusion schedule `σ_X : ℝ → ℝ`. -/
noncomputable def ouTimeDepDuhamelCov (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (t • ouRatingDrift θ κ) *
    (∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ (σ_X u) *
      (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ) *
    (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ

/-- Unfolding identity for `ouTimeDepDuhamelCov`. -/
theorem ouTimeDepDuhamelCov_def (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ) :
    ouTimeDepDuhamelCov θ σ_ρ κ σ_X t =
      NormedSpace.exp (t • ouRatingDrift θ κ) *
        (∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ (σ_X u) *
          (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ) *
        (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ := by rfl

/-- Time-inhomogeneous Ornstein–Uhlenbeck covariance matrix evolving from `S₀`. -/
noncomputable def ouTimeDepCov (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ * (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ +
    ouTimeDepDuhamelCov θ σ_ρ κ σ_X t

/-- Unfolding identity for `ouTimeDepCov`. -/
theorem ouTimeDepCov_def (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ouTimeDepCov θ σ_ρ κ σ_X S₀ t =
      NormedSpace.exp (t • ouRatingDrift θ κ) * S₀ * (NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ +
        ouTimeDepDuhamelCov θ σ_ρ κ σ_X t := by rfl

/-- Time-inhomogeneous Ornstein–Uhlenbeck transition operator on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ouTimeDepTransitionMeasure (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (μ.map (Matrix.toEuclideanLin (NormedSpace.exp (t • ouRatingDrift θ κ)))) ∗
    multivariateGaussian 0 (ouTimeDepDuhamelCov θ σ_ρ κ σ_X t)

/-- Unfolding identity for `ouTimeDepTransitionMeasure`. -/
theorem ouTimeDepTransitionMeasure_def (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    ouTimeDepTransitionMeasure θ σ_ρ κ σ_X t μ =
      (μ.map (Matrix.toEuclideanLin (NormedSpace.exp (t • ouRatingDrift θ κ)))) ∗
        multivariateGaussian 0 (ouTimeDepDuhamelCov θ σ_ρ κ σ_X t) := by rfl

/-- At `t = 0`, the time-dependent Duhamel covariance vanishes. -/
@[simp, grind =] theorem ouTimeDepDuhamelCov_zero (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) :
    ouTimeDepDuhamelCov θ σ_ρ κ σ_X 0 = 0 := by
  simp [ouTimeDepDuhamelCov_def, NormedSpace.exp_zero]

/-- At `t = 0`, `ouTimeDepCov` reduces to the initial covariance `S₀`. -/
@[simp, grind =] theorem ouTimeDepCov_zero (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) :
    ouTimeDepCov θ σ_ρ κ σ_X S₀ 0 = S₀ := by
  simp [ouTimeDepCov_def, NormedSpace.exp_zero]

private noncomputable def entryCLM (i j : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def quadFormCLM (v : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun M ↦ v ⬝ᵥ (M *ᵥ v)
     map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
     map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply] } :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

private noncomputable def conjCLM (E : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  ({ toFun := fun M ↦ E * M * Eᵀ
     map_add' := fun M N ↦ by rw [Matrix.mul_add, Matrix.add_mul]
     map_smul' := fun c M ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] } :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ).toContinuousLinearMap

private theorem continuous_ouRatingDiff {σ_ρ : ℝ} {σ_X : ℝ → ℝ} (hσ : Continuous σ_X) :
    Continuous (fun u : ℝ ↦ ouRatingDiff σ_ρ (σ_X u)) := by
  have hsum : ∀ u : ℝ, ouRatingDiff σ_ρ (σ_X u) =
      σ_ρ ^ 2 • Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) +
        (σ_X u) ^ 2 • Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : ℝ) := fun u ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ouRatingDiff_apply, Matrix.single]
  simp_rw [hsum]
  exact continuous_const.add ((hσ.pow 2).smul continuous_const)

private theorem continuous_timeDep_integrand (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ} (hσ : Continuous σ_X) :
    Continuous (fun u : ℝ ↦ NormedSpace.exp (-u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ (σ_X u) *
      (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ) := by
  have hE : Continuous (fun u : ℝ ↦ NormedSpace.exp (-u • ouRatingDrift θ κ)) :=
    (differentiable_exp_smul_const ℝ (-ouRatingDrift θ κ)).continuous.congr fun u ↦ by
      rw [smul_neg, neg_smul]
  have hET : Continuous (fun u : ℝ ↦ (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ) :=
    (differentiable_exp_smul_const ℝ (-(ouRatingDrift θ κ)ᵀ)).continuous.congr fun u ↦ by
      rw [smul_neg, ← Matrix.transpose_smul, ← Matrix.transpose_neg, ← Matrix.exp_transpose,
        neg_smul]
  exact (hE.mul (continuous_ouRatingDiff hσ)).mul hET

private theorem integral_timeDep_isSymm (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, NormedSpace.exp (-u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ (σ_X u) *
      (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ).IsSymm := by
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    NormedSpace.exp (-u • ouRatingDrift θ κ) * ouRatingDiff σ_ρ (σ_X u) *
      (NormedSpace.exp (-u • ouRatingDrift θ κ))ᵀ
  by_cases hInt : IntervalIntegrable g volume 0 t
  · let T := (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℝ ℝ).toLinearMap.toContinuousLinearMap
    change T (∫ u in (0 : ℝ)..t, g u) = _
    rw [← T.intervalIntegral_comp_comm hInt]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    change (g u)ᵀ = g u
    simp only [g, Matrix.transpose_mul, Matrix.transpose_transpose,
      (ouRatingDiff_isSymm σ_ρ (σ_X u)).eq, Matrix.mul_assoc]
  · rw [intervalIntegral.integral_undef hInt]; exact Matrix.isSymm_zero

/-- For a constant rating diffusion `σ_X ≡ σ₀`, `ouTimeDepDuhamelCov` coincides with
`Matrix.duhamelCov (-ouRatingDrift θ κ) (ouRatingDiff σ_ρ σ₀) t`. -/
theorem ouTimeDepDuhamelCov_const (θ σ_ρ κ σ₀ t : ℝ) :
    ouTimeDepDuhamelCov θ σ_ρ κ (fun _ ↦ σ₀) t =
      Matrix.duhamelCov (-(ouRatingDrift θ κ)) (ouRatingDiff σ_ρ σ₀) t := by
  let A := ouRatingDrift θ κ; let E := NormedSpace.exp (t • A)
  rw [ouTimeDepDuhamelCov_def, Matrix.duhamelCov_def]
  change conjCLM E (∫ u in (0 : ℝ)..t, _) = _
  rw [← (conjCLM E).intervalIntegral_comp_comm
    ((continuous_timeDep_integrand θ σ_ρ κ continuous_const).intervalIntegrable 0 t)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  change E * (NormedSpace.exp (-u • A) * ouRatingDiff σ_ρ σ₀ *
      (NormedSpace.exp (-u • A))ᵀ) * Eᵀ = _
  have hcomm : Commute (t • A) (-u • A) := ((Commute.refl A).smul_left t).smul_right (-u)
  have hprod : E * NormedSpace.exp (-u • A) = NormedSpace.exp ((u - t) • (-A)) := by
    dsimp only [E]
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, smul_neg, ← neg_smul]
    congr 1; ring_nf
  have hprodT : (NormedSpace.exp (-u • A))ᵀ * Eᵀ = NormedSpace.exp ((u - t) • (-A)ᵀ) := by
    rw [← Matrix.transpose_mul, hprod, ← Matrix.exp_transpose, Matrix.transpose_smul]
  calc E * (NormedSpace.exp (-u • A) * ouRatingDiff σ_ρ σ₀ * (NormedSpace.exp (-u • A))ᵀ) * Eᵀ
      = (E * NormedSpace.exp (-u • A)) * ouRatingDiff σ_ρ σ₀ *
          ((NormedSpace.exp (-u • A))ᵀ * Eᵀ) := by simp only [Matrix.mul_assoc]
    _ = NormedSpace.exp ((u - t) • (-A)) * ouRatingDiff σ_ρ σ₀ *
          NormedSpace.exp ((u - t) • (-A)ᵀ) := by rw [hprod, hprodT]

/-- For constant rating diffusion `σ_X ≡ σ₀`, `ouTimeDepCov` coincides with `ouCov`. -/
theorem ouTimeDepCov_const (θ σ_ρ κ σ₀ : ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ouTimeDepCov θ σ_ρ κ (fun _ ↦ σ₀) S₀ t = ouCov θ σ_ρ κ σ₀ S₀ t := by
  rw [ouTimeDepCov_def, ouTimeDepDuhamelCov_const, ouCov_def]

/-- Symmetry of `ouTimeDepDuhamelCov` for every diffusion schedule `σ_X` and time `t`. -/
theorem ouTimeDepDuhamelCov_isSymm (θ σ_ρ κ : ℝ) (σ_X : ℝ → ℝ) (t : ℝ) :
    (ouTimeDepDuhamelCov θ σ_ρ κ σ_X t).IsSymm := by
  rw [ouTimeDepDuhamelCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (integral_timeDep_isSymm θ σ_ρ κ σ_X t).eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of `ouTimeDepDuhamelCov` for continuous `σ_X` and `t ≥ 0`. -/
theorem ouTimeDepDuhamelCov_posSemidef (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ} (hσ : Continuous σ_X)
    {t : ℝ} (ht : 0 ≤ t) : (ouTimeDepDuhamelCov θ σ_ρ κ σ_X t).PosSemidef := by
  let A := ouRatingDrift θ κ; let E := NormedSpace.exp (t • A)
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    NormedSpace.exp (-u • A) * ouRatingDiff σ_ρ (σ_X u) * (NormedSpace.exp (-u • A))ᵀ
  have hInt : IntervalIntegrable g volume 0 t :=
    (continuous_timeDep_integrand θ σ_ρ κ hσ).intervalIntegrable 0 t
  have hJ_psd : (∫ u in (0 : ℝ)..t, g u).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨integral_timeDep_isSymm θ σ_ρ κ σ_X t, fun v ↦ ?_⟩
    rw [star_trivial]
    change 0 ≤ quadFormCLM v (∫ u in (0 : ℝ)..t, g u)
    rw [← (quadFormCLM v).intervalIntegral_comp_comm hInt]
    refine intervalIntegral.integral_nonneg ht fun u _ ↦ ?_
    change 0 ≤ v ⬝ᵥ ((NormedSpace.exp (-u • A) * ouRatingDiff σ_ρ (σ_X u) *
      (NormedSpace.exp (-u • A))ᵀ) *ᵥ v)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
    simpa only [star_trivial] using (ouRatingDiff_posSemidef σ_ρ (σ_X u)).dotProduct_mulVec_nonneg
      ((NormedSpace.exp (-u • A))ᵀ *ᵥ v)
  rw [ouTimeDepDuhamelCov_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hJ_psd.mul_mul_conjTranspose_same E

/-- Positive semidefiniteness of `ouTimeDepCov` for continuous `σ_X`, `S₀.PosSemidef`, `t ≥ 0`. -/
theorem ouTimeDepCov_posSemidef (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ} (hσ : Continuous σ_X)
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (ouTimeDepCov θ σ_ρ κ σ_X S₀ t).PosSemidef := by
  rw [ouTimeDepCov_def]
  exact Matrix.PosSemidef.add (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS₀.mul_mul_conjTranspose_same (NormedSpace.exp (t • ouRatingDrift θ κ)))
    (ouTimeDepDuhamelCov_posSemidef θ σ_ρ κ hσ ht)

/-- Positive definiteness of `ouTimeDepCov` for continuous `σ_X`, `S₀.PosDef`, `t ≥ 0`. -/
theorem ouTimeDepCov_posDef {θ σ_ρ κ : ℝ} {σ_X : ℝ → ℝ} (hσ : Continuous σ_X)
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (ouTimeDepCov θ σ_ρ κ σ_X S₀ t).PosDef := by
  rw [ouTimeDepCov_def]
  have hdet_t : ((NormedSpace.exp (t • ouRatingDrift θ κ))ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp (t • ouRatingDrift θ κ))).ne_zero
  refine Matrix.PosDef.add_posSemidef (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial S₀, hS₀.isHermitian.eq, Matrix.mul_assoc],
    fun v hv ↦ by
      rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, ← Matrix.mulVec_mulVec]
      simpa only [star_trivial] using hS₀.dotProduct_mulVec_pos
        (fun h0 ↦ hv (Matrix.eq_zero_of_mulVec_eq_zero hdet_t h0))⟩)
    (ouTimeDepDuhamelCov_posSemidef θ σ_ρ κ hσ ht)

/-- Exact Lyapunov ODE derivative of `ouTimeDepCov` for any continuous `σ_X : ℝ → ℝ`. -/
theorem hasDerivAt_ouTimeDepCov (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ} (hσ : Continuous σ_X)
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    HasDerivAt (ouTimeDepCov θ σ_ρ κ σ_X S₀)
      (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (ouTimeDepCov θ σ_ρ κ σ_X S₀ t) +
        ouRatingDiff σ_ρ (σ_X t)) t := by
  let A := ouRatingDrift θ κ
  let E : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ NormedSpace.exp (s • A)
  let g : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun u ↦
    NormedSpace.exp (-u • A) * ouRatingDiff σ_ρ (σ_X u) * (NormedSpace.exp (-u • A))ᵀ
  let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hE : HasDerivAt E (A * E t) t := hasDerivAt_exp_smul_const' A t
  have hET : HasDerivAt (fun s : ℝ ↦ (E s)ᵀ) ((E t)ᵀ * Aᵀ) t :=
    ((hasDerivAt_exp_smul_const Aᵀ t).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      rw [← Matrix.exp_transpose, Matrix.transpose_smul])).congr_deriv
      (by rw [← Matrix.exp_transpose, Matrix.transpose_smul])
  have hg_cont : Continuous g := continuous_timeDep_integrand θ σ_ρ κ hσ
  have hJ : HasDerivAt J (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  have hSJ : HasDerivAt (fun s ↦ S₀ + J s) (g t) t := hJ.const_add S₀
  have hfact : ∀ s, ouTimeDepCov θ σ_ρ κ σ_X S₀ s = E s * (S₀ + J s) * (E s)ᵀ := fun s ↦ by
    rw [ouTimeDepCov_def, ouTimeDepDuhamelCov_def, Matrix.mul_add, Matrix.add_mul]
  have hEE : E t * NormedSpace.exp (-t • A) = 1 := by
    dsimp only [E]
    rw [← Matrix.exp_add_of_commute _ _ (by simp [Commute, SemiconjBy]), ← add_smul,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  have hEET : (NormedSpace.exp (-t • A))ᵀ * (E t)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, hEE, Matrix.transpose_one]
  refine (((hE.mul hSJ).mul hET).congr_of_eventuallyEq
    (Eventually.of_forall hfact)).congr_deriv ?_
  rw [hfact t, Matrix.generalLyapunovMap_apply]
  have hmid : E t * g t * (E t)ᵀ = ouRatingDiff σ_ρ (σ_X t) := by
    calc E t * g t * (E t)ᵀ
        = (E t * NormedSpace.exp (-t • A)) * ouRatingDiff σ_ρ (σ_X t) *
            ((NormedSpace.exp (-t • A))ᵀ * (E t)ᵀ) := by simp only [g, Matrix.mul_assoc]
      _ = ouRatingDiff σ_ρ (σ_X t) := by rw [hEE, hEET, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.add_mul, hmid]; dsimp only [A, Pi.mul_apply]; simp only [Matrix.mul_assoc]; abel

end TimeDependentOU

/-! ### 2. Measure-Level Gaussian Closure for Time-Inhomogeneous Diffusion -/

section MeasureClosure

/-- Measure-level Gaussian closure under the time-inhomogeneous OU transition operator. -/
theorem ouTimeDepTransitionMeasure_multivariateGaussian (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ}
    (hσ : Continuous σ_X) (m₀ : EuclideanSpace ℝ (Fin 2))
    {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ouTimeDepTransitionMeasure θ σ_ρ κ σ_X t (multivariateGaussian m₀ S₀) =
      multivariateGaussian (WithLp.toLp 2 (ouMean θ κ m₀.ofLp t))
        (ouTimeDepCov θ σ_ρ κ σ_X S₀ t) := by
  let E := NormedSpace.exp (t • ouRatingDrift θ κ)
  have hDt := ouTimeDepDuhamelCov_posSemidef θ σ_ρ κ hσ ht
  have hSt := ouTimeDepCov_posSemidef θ σ_ρ κ hσ hS₀ ht
  rw [ouTimeDepTransitionMeasure_def]
  rw [show (multivariateGaussian m₀ S₀).map (Matrix.toEuclideanLin E) =
      multivariateGaussian (WithLp.toLp 2 (ouMean θ κ m₀.ofLp t)) (E * S₀ * Eᵀ) by
    simpa only [add_zero, show E.toEuclideanLin m₀ = WithLp.toLp 2 (ouMean θ κ m₀.ofLp t) by
      ext i
      have h : (E.toEuclideanLin m₀).ofLp = E *ᵥ m₀.ofLp := by
        simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) E m₀
      rw [ouMean_def]; exact congrFun h i] using
      TauCeti.Probability.map_affine_multivariateGaussian m₀ hS₀ E 0]
  refine Measure.ext_of_charFun ?_; ext ξ
  rw [charFun_conv, charFun_multivariateGaussian (by simpa only
      [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same E),
    charFun_multivariateGaussian hDt, charFun_multivariateGaussian hSt, ← Complex.exp_add]
  congr 1; simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  push_cast [← (show ξ.ofLp ⬝ᵥ ((E * S₀ * Eᵀ) *ᵥ ξ.ofLp) +
      ξ.ofLp ⬝ᵥ (ouTimeDepDuhamelCov θ σ_ρ κ σ_X t *ᵥ ξ.ofLp) =
      ξ.ofLp ⬝ᵥ (ouTimeDepCov θ σ_ρ κ σ_X S₀ t *ᵥ ξ.ofLp) by
    rw [ouTimeDepCov_def, Matrix.add_mulVec, dotProduct_add])]; ring

end MeasureClosure

/-! ### 3. General Lyapunov-ODE and McKean–Vlasov Fokker–Planck PDE Closure -/

section FokkerPlanckClosure

private theorem differentiableAt_bivariateGaussianDensity_params
    (m₀ : Fin 2 → ℝ) {S₀ : Matrix (Fin 2) (Fin 2) ℝ} (hS₀ : S₀.PosDef) (ρ x : ℝ) :
    DifferentiableAt ℝ
      (fun p : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ ↦ bivariateGaussianDensity p.1 p.2 ρ x)
      (m₀, S₀) := by
  let P := (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ
  let p₀ : P := (m₀, S₀)
  have hS_entry : ∀ i j : Fin 2, DifferentiableAt ℝ (fun p : P ↦ p.2 i j) p₀ := fun i j ↦
    (entryCLM i j).differentiableAt.comp p₀ differentiableAt_snd
  have hdet : DifferentiableAt ℝ (fun p : P ↦ p.2.det) p₀ :=
    (((hS_entry 0 0).mul (hS_entry 1 1)).sub
      ((hS_entry 0 1).mul (hS_entry 1 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ Matrix.det_fin_two p.2)
  have hsqrt_inv : DifferentiableAt ℝ (fun p : P ↦ (Real.sqrt p.2.det)⁻¹) p₀ :=
    (hdet.sqrt hS₀.det_pos.ne').inv (Real.sqrt_pos.mpr hS₀.det_pos).ne'
  obtain ⟨u, hu⟩ := hS₀.isUnit
  have hinv : DifferentiableAt ℝ (fun p : P ↦ p.2⁻¹) p₀ := by
    have hrinv_at : DifferentiableAt ℝ Ring.inverse S₀ :=
      hu ▸ (hasFDerivAt_ringInverse (𝕜 := ℝ) u).differentiableAt
    have hrinv : DifferentiableAt ℝ (Ring.inverse ∘ Prod.snd) p₀ :=
      hrinv_at.comp p₀ (differentiableAt_snd (𝕜 := ℝ))
    exact hrinv.congr_of_eventuallyEq
      (Eventually.of_forall fun p ↦ Matrix.nonsing_inv_eq_ringInverse p.2)
  have hinv_e : ∀ i j : Fin 2, DifferentiableAt ℝ (fun p : P ↦ p.2⁻¹ i j) p₀ := fun i j ↦
    (entryCLM i j).differentiableAt.comp p₀ hinv
  have hy_e : ∀ i : Fin 2, DifferentiableAt ℝ (fun p : P ↦ (![ρ, x] - p.1) i) p₀ := fun i ↦
    (differentiableAt_const (![ρ, x] i)).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).differentiableAt.comp
        p₀ differentiableAt_fst)
  have hQ : DifferentiableAt ℝ
      (fun p : P ↦ (![ρ, x] - p.1) ⬝ᵥ (p.2⁻¹ *ᵥ (![ρ, x] - p.1))) p₀ := by
    have hsum : DifferentiableAt ℝ
        (fun p : P ↦
          ∑ i : Fin 2, ∑ j : Fin 2, (![ρ, x] - p.1) i * (p.2⁻¹ i j * (![ρ, x] - p.1) j)) p₀ :=
      DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun j _ ↦
        (hy_e i).mul ((hinv_e i j).mul (hy_e j))
    exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum])
  simp only [bivariateGaussianDensity_def]
  exact ((hsqrt_inv.const_mul (2 * Real.pi)⁻¹).mul ((hQ.const_mul (-(1 / 2 : ℝ))).exp))

/-- General Lyapunov-ODE to Fokker–Planck PDE closure for any differentiable mean and
positive-definite covariance trajectory satisfying the instantaneous moment ODEs at time `t`. -/
theorem hasDerivAt_bivariateGaussianDensity_of_lyapunov {θ σ_ρ κ σ_t : ℝ}
    {m : ℝ → Fin 2 → ℝ} {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hm : HasDerivAt m (ouRatingDrift θ κ *ᵥ m t) t)
    (hS : HasDerivAt S
      (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (S t) + ouRatingDiff σ_ρ σ_t) t)
    (hS_pos : (S t).PosDef) (ρ x : ℝ) :
    HasDerivAt (fun s ↦ bivariateGaussianDensity (m s) (S s) ρ x)
      (fokkerPlanckRhs θ σ_ρ κ σ_t (bivariateGaussianDensity (m t) (S t)) ρ x) t := by
  let Φ : (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun p ↦ bivariateGaussianDensity p.1 p.2 ρ x
  let v := (ouRatingDrift θ κ *ᵥ m t,
    Matrix.generalLyapunovMap (ouRatingDrift θ κ) (S t) + ouRatingDiff σ_ρ σ_t)
  have hΦ : HasFDerivAt Φ (fderiv ℝ Φ (m t, S t)) (m t, S t) :=
    (differentiableAt_bivariateGaussianDensity_params (m t) hS_pos ρ x).hasFDerivAt
  have hγ₁ : HasDerivAt (fun s ↦ (m s, S s)) v t :=
    (hm.hasFDerivAt.prodMk hS.hasFDerivAt).hasDerivAt.congr_deriv (by simp [v])
  have h1 : HasDerivAt (Φ ∘ fun s ↦ (m s, S s)) (fderiv ℝ Φ (m t, S t) v) t :=
    hΦ.comp_hasDerivAt t hγ₁
  have hγ₂ : HasDerivAt (fun s ↦ (ouMean θ κ (m t) s, ouCov θ σ_ρ κ σ_t (S t) s)) v 0 := by
    simpa only [ouMean_zero, ouCov_zero] using
      ((hasDerivAt_ouMean θ κ (m t) 0).hasFDerivAt.prodMk
        (hasDerivAt_ouCov θ σ_ρ κ σ_t (S t) 0).hasFDerivAt).hasDerivAt.congr_deriv
        (by simp [v, ouMean_zero, ouCov_zero])
  have h2 : HasDerivAt (Φ ∘ fun s ↦ (ouMean θ κ (m t) s, ouCov θ σ_ρ κ σ_t (S t) s))
      (fderiv ℝ Φ (m t, S t) v) 0 :=
    hΦ.comp_hasDerivAt_of_eq 0 hγ₂ (by simp only [ouMean_zero, ouCov_zero])
  have h3 : HasDerivAt (Φ ∘ fun s ↦ (ouMean θ κ (m t) s, ouCov θ σ_ρ κ σ_t (S t) s))
      (fokkerPlanckRhs θ σ_ρ κ σ_t (bivariateGaussianDensity (m t) (S t)) ρ x) 0 := by
    simpa only [Φ, Function.comp_def, ouMean_zero, ouCov_zero] using
      hasDerivAt_bivariateGaussianDensity_ou θ σ_ρ κ σ_t (m t) hS_pos (t := 0) le_rfl ρ x
  have h1' : HasDerivAt (fun s ↦ bivariateGaussianDensity (m s) (S s) ρ x)
      (fderiv ℝ Φ (m t, S t) v) t := h1
  exact (h2.unique h3) ▸ h1'

/-- Exact Fokker–Planck PDE Gaussian closure for any continuous time-dependent rating diffusion
schedule `σ_X : ℝ → ℝ`. -/
theorem hasDerivAt_bivariateGaussianDensity_ouTimeDep (θ σ_ρ κ : ℝ) {σ_X : ℝ → ℝ}
    (hσ : Continuous σ_X) (m₀ : Fin 2 → ℝ) {S₀ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₀ : S₀.PosDef) {t : ℝ} (ht : 0 ≤ t) (ρ x : ℝ) :
    let f := fun s u v ↦
      bivariateGaussianDensity (ouMean θ κ m₀ s) (ouTimeDepCov θ σ_ρ κ σ_X S₀ s) u v
    HasDerivAt (fun s ↦ f s ρ x) (fokkerPlanckRhs θ σ_ρ κ (σ_X t) (f t) ρ x) t :=
  hasDerivAt_bivariateGaussianDensity_of_lyapunov (hasDerivAt_ouMean θ κ m₀ t)
    (hasDerivAt_ouTimeDepCov θ σ_ρ κ hσ S₀ t) (ouTimeDepCov_posDef hσ hS₀ ht) ρ x

/-- Distribution-dependent McKean–Vlasov Fokker–Planck PDE Gaussian closure: any positive-definite
covariance trajectory `S` solving the self-consistent McKean–Vlasov covariance ODE with
nonnegative `selfConsistentDiffSq` yields an exact bivariate Gaussian solution of the nonlinear
Fokker–Planck PDE with rating diffusion `Σ(μ_t) = √(selfConsistentDiffSq σ_M κ (η t) (S t))`. -/
theorem hasDerivAt_bivariateGaussianDensity_mckeanVlasov {θ σ_ρ κ σ_M : ℝ} {η : ℝ → ℝ}
    (m₀ : Fin 2 → ℝ) {S : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ}
    (hS : HasDerivAt S
      (Matrix.generalLyapunovMap (ouRatingDrift θ κ) (S t) +
        ouRatingDiff σ_ρ (Real.sqrt (selfConsistentDiffSq σ_M κ (η t) (S t)))) t)
    (hS_pos : (S t).PosDef) (hdiff : 0 ≤ selfConsistentDiffSq σ_M κ (η t) (S t)) (ρ x : ℝ) :
    let f := fun s u v ↦ bivariateGaussianDensity (ouMean θ κ m₀ s) (S s) u v
    let sig_t := Real.sqrt (selfConsistentDiffSq σ_M κ (η t) (S t))
    sig_t ^ 2 = selfConsistentDiffSq σ_M κ (η t) (S t) ∧
      HasDerivAt (fun s ↦ f s ρ x) (fokkerPlanckRhs θ σ_ρ κ sig_t (f t) ρ x) t :=
  ⟨Real.sq_sqrt hdiff,
    hasDerivAt_bivariateGaussianDensity_of_lyapunov (hasDerivAt_ouMean θ κ m₀ t) hS hS_pos ρ x⟩

end FokkerPlanckClosure

/-! ### 4. Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- Non-degenerate witness showing all hypotheses of
`hasDerivAt_bivariateGaussianDensity_mckeanVlasov` are jointly satisfied at
`θ = 1, κ = 1, σ_ρ = √2, σ_M = 1, η ≡ 0`. -/
theorem exists_mckeanVlasov_gaussian_pde_witness :
    ∃ S : ℝ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ t, (S t).PosDef) ∧
      (∀ t, S t 0 0 = 1) ∧
      (∀ t, 0 < selfConsistentDiffSq 1 1 ((fun _ : ℝ ↦ (0 : ℝ)) t) (S t)) ∧
      (∀ t, HasDerivAt S
        (Matrix.generalLyapunovMap (ouRatingDrift 1 1) (S t) +
          ouRatingDiff (Real.sqrt 2)
            (Real.sqrt (selfConsistentDiffSq 1 1 ((fun _ : ℝ ↦ (0 : ℝ)) t) (S t)))) t) ∧
      (∀ (m₀ : Fin 2 → ℝ) (t ρ x : ℝ),
        let f := fun s u v ↦ bivariateGaussianDensity (ouMean 1 1 m₀ s) (S s) u v
        HasDerivAt (fun s ↦ f s ρ x)
          (fokkerPlanckRhs 1 (Real.sqrt 2) 1
            (Real.sqrt (selfConsistentDiffSq 1 1 ((fun _ : ℝ ↦ (0 : ℝ)) t) (S t)))
            (f t) ρ x) t) := by
  obtain ⟨⟨S₀, σ₀⟩, ⟨hS₀_pos, h00, hσ₀_pos, hsig, hlyap⟩, _⟩ :=
    unique_selfConsistent_ouStationaryCov (θ := 1) (σ_ρ := Real.sqrt 2) (κ := 1) (σ_M := 1)
      (η := 0) one_pos one_pos one_pos ⟨le_rfl, zero_lt_one⟩
      (by rw [Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  have hdiff_pos : 0 < selfConsistentDiffSq 1 1 0 S₀ := hsig ▸ sq_pos_of_pos hσ₀_pos
  have hsqrt_eq : Real.sqrt (selfConsistentDiffSq 1 1 0 S₀) = σ₀ := by
    rw [← hsig, Real.sqrt_sq hσ₀_pos.le]
  have hode : ∀ t : ℝ, HasDerivAt (fun _ : ℝ ↦ S₀)
      (Matrix.generalLyapunovMap (ouRatingDrift 1 1) S₀ +
        ouRatingDiff (Real.sqrt 2) (Real.sqrt (selfConsistentDiffSq 1 1 0 S₀))) t := fun t ↦ by
    rw [hsqrt_eq, hlyap]; exact hasDerivAt_const t S₀
  refine ⟨fun _ ↦ S₀, fun _ ↦ hS₀_pos, fun _ ↦ h00, fun _ ↦ hdiff_pos, hode, fun m₀ t ρ x ↦ ?_⟩
  exact (hasDerivAt_bivariateGaussianDensity_mckeanVlasov (η := fun _ ↦ 0) m₀ (hode t)
    hS₀_pos hdiff_pos.le ρ x).2

/-- Non-degenerate witness for `hasDerivAt_bivariateGaussianDensity_ouTimeDep` with genuinely
non-constant rating diffusion `σ_X t = 1 + t ^ 2`. -/
theorem exists_ouTimeDep_nonconst_gaussian_pde_witness :
    ∃ (σ_X : ℝ → ℝ) (S₀ : Matrix (Fin 2) (Fin 2) ℝ),
      Continuous σ_X ∧ σ_X 0 ≠ σ_X 1 ∧ S₀.PosDef ∧
      (∀ (m₀ : Fin 2 → ℝ) {t : ℝ}, 0 ≤ t → ∀ ρ x : ℝ,
        let f := fun s u v ↦
          bivariateGaussianDensity (ouMean 1 1 m₀ s) (ouTimeDepCov 1 1 1 σ_X S₀ s) u v
        HasDerivAt (fun s ↦ f s ρ x) (fokkerPlanckRhs 1 1 1 (σ_X t) (f t) ρ x) t) :=
  ⟨fun t ↦ 1 + t ^ 2, 1, by fun_prop, by norm_num, Matrix.PosDef.one,
    fun m₀ {_} ht ρ x ↦ hasDerivAt_bivariateGaussianDensity_ouTimeDep 1 1 1 (by fun_prop)
      m₀ Matrix.PosDef.one ht ρ x⟩

end Witnesses

end Papers.arxiv_2512_22038.MeanFieldRating
