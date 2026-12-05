module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longyu Wu, Ji Shu, "Limiting behavior of
   inertial manifolds for stochastic differential equations driven by non-Gaussian Levy noise",
   arXiv:2511.18461, https://arxiv.org/abs/2511.18461. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_18461.ManifoldConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Joint Non-Vacuity Witness on Infinite-Dimensional $\ell^2(\mathbb{N}, \mathbb{R})$

This module constructs a concrete infinite-dimensional model on $H = \ell^2(\mathbb{N}, \mathbb{R})$
with Dirichlet-Laplacian spectrum $\lambda_k = (k + 1)^2$, fractional power exponent
$\sigma = 1/2$, spectral splitting $N = 1$, contraction parameter $\mu = 1/2$, and genuinely
nonlinear $C^1$ global-Lipschitz drift
$F(u) = \frac{1}{100} \arctan(\langle e_0, u \rangle)\, e_0$.

It proves that all standing hypotheses of `arXiv:2511.18461v1` hold jointly on this model
(`DiscretePositiveOperator`, `IsNonlinearDrift`, `ContDiff ℝ 1 F`, `HasSpectralGap`) and
simultaneously instantiates Theorems 3.1, 4.1, 4.2, 4.3, and 4.4.

## Main declarations

- `dirichletLaplacianOp`: concrete `DiscretePositiveOperator ℓ²(ℕ, ℝ)` with $\lambda_k = (k+1)^2$.
- `dirichletNonlinearDrift`: genuinely nonlinear $C^1$ drift
  $F : H^{1/2} \to \ell^2(\mathbb{N}, \mathbb{R})$.
- `isNonlinearDrift_dirichlet`, `contDiff_dirichletNonlinearDrift`, `hasSpectralGap_dirichlet`:
  verification of Hypotheses 2.1, 2.2, $C^1$ regularity, and spectral gap `(3-4.2)`.
- `joint_nonvacuity_theorems`: joint instantiation of Theorems 3.1, 4.1, 4.2, 4.3, and 4.4 on the
  concrete infinite-dimensional nonlinear model.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace lp

namespace Papers.arxiv_2511_18461

/-! ### 1. Infinite-Dimensional Dirichlet-Laplacian Operator on $\ell^2(\mathbb{N}, \mathbb{R})$ -/

section DirichletModel

/-- Standard Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{R})$. -/
abbrev ModelHilbert : Type := ℓ²(ℕ, ℝ)

/-- Canonical orthonormal Hilbert basis of $\ell^2(\mathbb{N}, \mathbb{R})$. -/
noncomputable def modelBasis : HilbertBasis ℕ ℝ ModelHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ ModelHilbert)

lemma modelBasis_repr (x : ModelHilbert) : modelBasis.repr x = x := by rfl

/-- Concrete positive operator with discrete Dirichlet-Laplacian spectrum $\lambda_k = (k + 1)^2$
on $H = \ell^2(\mathbb{N}, \mathbb{R})$ (Hypothesis 2.1). -/
noncomputable def dirichletLaplacianOp : DiscretePositiveOperator ModelHilbert where
  basis := modelBasis
  eig k := ((k : ℝ) + 1) ^ 2
  eig_pos k := by positivity
  eig_mono := fun m n hmn ↦ by
    have h1 : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact pow_le_pow_left₀ (by positivity) h1 2
  eig_tendsto := by
    have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1

@[simp] lemma dirichletLaplacianOp_eig (k : ℕ) :
    dirichletLaplacianOp.eig k = ((k : ℝ) + 1) ^ 2 := by rfl

@[simp] lemma dirichletLaplacianOp_basis :
    dirichletLaplacianOp.basis = modelBasis := by rfl

/-- The model Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$ is infinite-dimensional. -/
theorem not_finiteDimensional_modelHilbert : ¬ FiniteDimensional ℝ ModelHilbert := by
  intro hfin
  have hli : LinearIndependent ℝ (⇑modelBasis) := modelBasis.orthonormal.linearIndependent
  have hle : Cardinal.aleph0 ≤ Module.rank ℝ ModelHilbert := by
    simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
  exact not_le_of_gt (Module.rank_lt_aleph0 ℝ ModelHilbert) hle

/-! ### 2. Genuinely Nonlinear $C^1$ Global-Lipschitz Drift (Hypothesis 2.2) -/

/-- Continuous linear 0-th coordinate functional $u \mapsto \langle e_0, u \rangle$ on
$H^{1/2} = D(A^{1/2})$. -/
noncomputable def dirichletCoord0 :
    FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2) →L[ℝ] ℝ :=
  (innerSL ℝ (modelBasis 0)).comp (inclH dirichletLaplacianOp (by norm_num : (0 : ℝ) ≤ 1 / 2))

lemma dirichletCoord0_apply (u : FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2)) :
    dirichletCoord0 u = inner ℝ (modelBasis 0) u.val := by
  simp [dirichletCoord0, inclH_val]

private lemma norm_dirichletCoord0_le
    (u : FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2)) :
    |dirichletCoord0 u| ≤ ‖u‖ := by
  have h0 : ‖modelBasis 0‖ = 1 := modelBasis.orthonormal.1 0
  have hincl := norm_inclH_le dirichletLaplacianOp (by norm_num : (0 : ℝ) ≤ 1 / 2) u
  have heig0 : (dirichletLaplacianOp.eig 0) ^ (-((1 : ℝ) / 2)) = 1 := by
    simp [dirichletLaplacianOp_eig]
  rw [heig0, one_mul, inclH_val] at hincl
  calc |dirichletCoord0 u| = ‖inner ℝ (modelBasis 0) u.val‖ := by
        rw [dirichletCoord0_apply, Real.norm_eq_abs]
    _ ≤ ‖modelBasis 0‖ * ‖u.val‖ := norm_inner_le_norm _ _
    _ = ‖u.val‖ := by rw [h0, one_mul]
    _ ≤ ‖u‖ := hincl

/-- Genuinely nonlinear $C^1$ global-Lipschitz drift
$F(u) = \frac{1}{100} \arctan(\langle e_0, u \rangle)\, e_0 : H^{1/2} \to H$. -/
noncomputable def dirichletNonlinearDrift :
    FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2) → ModelHilbert :=
  fun u ↦ ((1 : ℝ) / 100 * Real.arctan (dirichletCoord0 u)) • modelBasis 0

lemma dirichletNonlinearDrift_def (u : FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2)) :
    dirichletNonlinearDrift u =
      ((1 : ℝ) / 100 * Real.arctan (dirichletCoord0 u)) • modelBasis 0 := by rfl

private lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt Real.arctan (1 / (1 + t ^ 2)) Set.univ t :=
    fun t _ ↦ (Real.hasDerivAt_arctan t).hasDerivWithinAt
  have hbd : ∀ t ∈ (Set.univ : Set ℝ), ‖1 / (1 + t ^ 2)‖ ≤ (1 : ℝ) := fun t _ ↦ by
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
  simpa [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd trivial trivial

/-- Verification of Hypothesis 2.2 (`IsNonlinearDrift`) with $\sigma = 1/2$ and $L = 1/100$. -/
theorem isNonlinearDrift_dirichlet :
    IsNonlinearDrift dirichletLaplacianOp ((1 : ℝ) / 2)
      dirichletNonlinearDrift ((1 : ℝ) / 100) where
  σ_nonneg := by norm_num
  σ_lt_one := by norm_num
  L_pos := by norm_num
  map_zero := by simp [dirichletNonlinearDrift_def]
  lipschitz u₁ u₂ := by
    have h0 : ‖modelBasis 0‖ = 1 := modelBasis.orthonormal.1 0
    rw [dirichletNonlinearDrift_def, dirichletNonlinearDrift_def, ← sub_smul, norm_smul, h0,
      mul_one, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc |Real.arctan (dirichletCoord0 u₁) - Real.arctan (dirichletCoord0 u₂)|
        ≤ |dirichletCoord0 u₁ - dirichletCoord0 u₂| := abs_arctan_sub_le _ _
      _ = |dirichletCoord0 (u₁ - u₂)| := by rw [map_sub]
      _ ≤ ‖u₁ - u₂‖ := norm_dirichletCoord0_le (u₁ - u₂)

/-- Smoothness $F \in C^1(H^{1/2}, H)$ required for $C^1$ inertial manifolds (Theorems 4.1–4.4). -/
theorem contDiff_dirichletNonlinearDrift : ContDiff ℝ 1 dirichletNonlinearDrift := by
  have h1 : ContDiff ℝ 1 (fun u ↦ (1 : ℝ) / 100 * Real.arctan (dirichletCoord0 u)) :=
    contDiff_const.mul (dirichletCoord0.contDiff.arctan)
  exact h1.smul contDiff_const

/-- `dirichletNonlinearDrift` is genuinely nonlinear (fails homogeneity on `basisFrac ... 0`). -/
theorem dirichletNonlinearDrift_not_linear :
    ∃ u : FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2),
      dirichletNonlinearDrift (2 • u) ≠ 2 • dirichletNonlinearDrift u := by
  let u₀ := basisFrac dirichletLaplacianOp ((1 : ℝ) / 2) 0
  refine ⟨u₀, fun h ↦ ?_⟩
  have hc1 : dirichletCoord0 u₀ = 1 := by
    rw [dirichletCoord0_apply, val_basisFrac, dirichletLaplacianOp_basis,
      real_inner_self_eq_norm_sq, modelBasis.orthonormal.1 0, one_pow]
  have hc2 : dirichletCoord0 ((2 : ℕ) • u₀) = 2 := by
    rw [show (2 : ℕ) • u₀ = (2 : ℝ) • u₀ by rw [two_smul, two_smul], map_smul, smul_eq_mul,
      hc1, mul_one]
  have hproj := congrArg (inner ℝ (modelBasis 0)) h
  simp only [dirichletNonlinearDrift_def, hc1, hc2, inner_smul_right,
    real_inner_self_eq_norm_sq, modelBasis.orthonormal.1 0, one_pow, mul_one,
    show (2 : ℕ) • ((1 / 100 * Real.arctan 1) • modelBasis 0) =
      (2 * (1 / 100 * Real.arctan 1)) • modelBasis 0 by rw [two_smul, ← add_smul]; ring_nf] at hproj
  have hlt : Real.arctan 2 < 2 * Real.arctan 1 := by
    rw [Real.arctan_one]
    linarith [Real.arctan_lt_pi_div_two 2]
  linarith

/-! ### 3. Verification of the Spectral Gap Condition `(3-4.2)` -/

/-- Verification of the spectral gap condition `(3-4.2)` (`HasSpectralGap`) at $N = 1$,
$\sigma = 1/2$, $L = 1/100$, $\mu = 1/2$. -/
theorem hasSpectralGap_dirichlet :
    HasSpectralGap dirichletLaplacianOp ((1 : ℝ) / 2) ((1 : ℝ) / 100) ((1 : ℝ) / 2) 1 where
  N_pos := le_rfl
  μ_mem := by norm_num
  eig_lt := by simp [dirichletLaplacianOp_eig]; norm_num
  gap_ge := by
    simp only [Nat.sub_self, dirichletLaplacianOp_eig, Nat.cast_zero, zero_add, one_pow,
      Nat.cast_one]
    have h4 : (((1 : ℝ) + 1) ^ 2) = 4 := by norm_num
    rw [h4]
    have h1 : (1 : ℝ) ^ ((1 : ℝ) / 2) = 1 := Real.one_rpow _
    have h4r : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h1, h4r, hsub, Real.Gamma_one_half_eq]
    have hpi : Real.sqrt Real.pi < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith [Real.pi_lt_four]
    have hhalf : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have h3 : (4 - 1 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
      rw [show (4 - 1 : ℝ) = 3 by norm_num, ← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hprod : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi * (4 - 1 : ℝ) ^ ((1 : ℝ) / 2) ≤
        1 * 2 * 2 := by
      have h12 : ((1 : ℝ) / 2) ^ ((1 : ℝ) / 2) * Real.sqrt Real.pi ≤ 1 * 2 :=
        mul_le_mul hhalf hpi.le (Real.sqrt_nonneg _) zero_le_one
      exact mul_le_mul h12 h3 (Real.rpow_nonneg (by norm_num) _) (by norm_num)
    linarith

/-! ### 4. Joint Instantiation of Theorems 3.1 and 4.1–4.4 -/

/-- Joint non-vacuity theorem: all hypotheses and conclusions of Theorems 3.1, 4.1, 4.2, 4.3, and
4.4 hold simultaneously on the infinite-dimensional Dirichlet-Laplacian model with genuinely
nonlinear $C^1$ drift `dirichletNonlinearDrift`. -/
theorem joint_nonvacuity_theorems {T α : ℝ} (hT : 0 < T) (hα1 : 1 < α) (hα2 : α < 2)
    (x : FractionalPowerSpace dirichletLaplacianOp ((1 : ℝ) / 2))
    (ξ : lowModeSubspace dirichletLaplacianOp ((1 : ℝ) / 2) 1) :
    -- Infinite-dimensionality and genuine nonlinearity
    (¬ FiniteDimensional ℝ ModelHilbert) ∧
    (∃ u, dirichletNonlinearDrift (2 • u) ≠ 2 • dirichletNonlinearDrift u) ∧
    -- Theorem 3.1 (uniform and Skorokhod J_1 convergence in probability)
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ sSup ((fun t : ℝ ↦
        ‖sdeSolLevy dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift β
            (Real.toNNReal t) ωπ x -
          sdeSolBrownian dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift
            (Real.toNNReal t) ωπ x‖) '' Set.Icc 0 T))
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) ∧
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ if hβ : 1 < β ∧ β < 2 then skorokhodJ1DistIcc hT
        (sdeSolLevyCadlag isNonlinearDrift_dirichlet T hβ.1 hβ.2 ωπ x)
        (sdeSolBrownianCadlag isNonlinearDrift_dirichlet T ωπ x) else 0)
      (𝓝[<] 2) (0 : LevySampleSpace → ℝ) ∧
    -- Theorem 4.1 (C^1 inertial manifolds for Lévy systems (3-2.4) and (3-1.2))
    IsC1InertialManifold (levyShift α)
      (mildSolLevy dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift α)
      (manifoldLevy dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet
        hα1 hα2) ∧
    IsC1InertialManifold (levyShift α)
      (sdeSolLevy dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift α)
      (conjManifoldLevy dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet
        hα1 hα2) ∧
    -- Theorem 4.2 (C^1 inertial manifolds for Brownian systems (3-2.5) and (3-1.3))
    IsC1InertialManifold brownianShift
      (mildSolBrownian dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift)
      (manifoldBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet) ∧
    IsC1InertialManifold brownianShift
      (sdeSolBrownian dirichletLaplacianOp ((1 : ℝ) / 2) dirichletNonlinearDrift)
      (conjManifoldBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
        hasSpectralGap_dirichlet) ∧
    -- Theorem 4.3 (convergence in probability of ψ^α and D_ξ ψ^α)
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ if hβ : 1 < β ∧ β < 2 then
        psiLevy dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet
          hβ.1 hβ.2 ωπ ξ else 0)
      (𝓝[<] 2)
      (fun ωπ ↦ psiBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
        hasSpectralGap_dirichlet ωπ ξ) ∧
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ if hβ : 1 < β ∧ β < 2 then
        fderiv ℝ (psiLevy dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet
          hβ.1 hβ.2 ωπ) ξ else 0)
      (𝓝[<] 2)
      (fun ωπ ↦ fderiv ℝ (psiBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
        hasSpectralGap_dirichlet ωπ) ξ) ∧
    -- Theorem 4.4 (convergence in probability of conjugated ψ̃^α and D_ξ ψ̃^α)
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ if hβ : 1 < β ∧ β < 2 then
        conjPsiLevy dirichletLaplacianOp isNonlinearDrift_dirichlet hasSpectralGap_dirichlet
          hβ.1 hβ.2 ωπ ξ else 0)
      (𝓝[<] 2)
      (fun ωπ ↦ conjPsiBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
        hasSpectralGap_dirichlet ωπ ξ) ∧
    TendstoInMeasure levyProbMeasure
      (fun β ωπ ↦ if hβ : 1 < β ∧ β < 2 then
        fderiv ℝ (conjPsiLevy dirichletLaplacianOp isNonlinearDrift_dirichlet
          hasSpectralGap_dirichlet hβ.1 hβ.2 ωπ) ξ else 0)
      (𝓝[<] 2)
      (fun ωπ ↦ fderiv ℝ (conjPsiBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
        hasSpectralGap_dirichlet ωπ) ξ) :=
  ⟨not_finiteDimensional_modelHilbert,
   dirichletNonlinearDrift_not_linear,
   tendstoInMeasure_sup_sdeSolLevy_sub_sdeSolBrownian isNonlinearDrift_dirichlet hT x,
   tendstoInMeasure_skorokhodJ1DistIcc_sdeSol isNonlinearDrift_dirichlet hT x,
   isC1InertialManifold_manifoldLevy dirichletLaplacianOp isNonlinearDrift_dirichlet
     hasSpectralGap_dirichlet contDiff_dirichletNonlinearDrift hα1 hα2,
   isC1InertialManifold_conjManifoldLevy dirichletLaplacianOp isNonlinearDrift_dirichlet
     hasSpectralGap_dirichlet contDiff_dirichletNonlinearDrift hα1 hα2,
   isC1InertialManifold_manifoldBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
     hasSpectralGap_dirichlet contDiff_dirichletNonlinearDrift,
   isC1InertialManifold_conjManifoldBrownian dirichletLaplacianOp isNonlinearDrift_dirichlet
     hasSpectralGap_dirichlet contDiff_dirichletNonlinearDrift,
   tendstoInMeasure_psiLevy isNonlinearDrift_dirichlet hasSpectralGap_dirichlet ξ,
   tendstoInMeasure_fderiv_psiLevy isNonlinearDrift_dirichlet contDiff_dirichletNonlinearDrift
     hasSpectralGap_dirichlet ξ,
   tendstoInMeasure_conjPsiLevy isNonlinearDrift_dirichlet hasSpectralGap_dirichlet ξ,
   tendstoInMeasure_fderiv_conjPsiLevy isNonlinearDrift_dirichlet contDiff_dirichletNonlinearDrift
     hasSpectralGap_dirichlet ξ⟩

end DirichletModel

end Papers.arxiv_2511_18461
