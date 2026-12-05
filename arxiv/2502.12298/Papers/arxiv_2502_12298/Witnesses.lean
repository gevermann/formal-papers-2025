module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Ranganath, Mukesh Singhal, Roummel
   Marcia, "Symmetric Rank-One Quasi-Newton Methods for Deep Learning Using Cubic
   Regularization", arXiv:2502.12298, https://arxiv.org/abs/2502.12298v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2502_12298.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Intended-Domain Non-Vacuity Witnesses (`arXiv:2502.12298`)

Instantiates all standing assumptions, spectral factorizations, bounded Algorithm 1 trajectories,
deterministic convergence (`Theorem 2.2`, `Corollary 2.3`), and stochastic minibatch convergence
(`Theorem 2.4`) simultaneously on a concrete non-convex, non-quadratic `Fin 2` empirical risk
problem (`sampleLoss`) with indefinite L-SR1 Hessian approximations (`diag (-1) (1 / 2)`):

- `sampleLoss`: `N = 2` empirical risk on `EuclideanSpace ℝ (Fin 2)` with
  `empiricalRisk sampleLoss θ = Real.sin (θ 0) + (1 / 4) * (θ 0) ^ 2 + (1 / 2) * (θ 1) ^ 2`.
- `sample_empiricalRisk_assumptions`: `IsObjC1`, `IsObjBddBelow`, `LipschitzWith 2` gradient (hence
  `SubseqGradEquicont`), `∇ f (π/2, 1) ≠ 0`, negative BFGS curvature `(y ⬝ᵥ s < 0)` between
  `(π/2, 0)` and `(π, 0)`, and simultaneous SR1 acceptance (`sr1Accept`).
- `sample_aligned_complement_fin3`: non-vacuous `Fin 3` (`k = 1`, `n - k = 2`, column `j = 1`)
  realization of `exists_orthonormal_complement_aligned` with non-diagonal orthogonal complement.
- `sample_end_to_end_trajectory`: concrete recursive indefinite L-SR1 trajectory starting at
  `θ₀ = (π/2, 1)` where `∇ f(θ₀) ≠ 0`, holding `θ₀` during the incomplete-batch warm-up `k < 2`
  and evolving via `arcsLsr1Step` and `arcsLsr1TrialStep` for full-batch indices `k ≥ 2`,
  satisfying **A1**–**A4** with strict minibatch growth `1 → 2` and
  `Tendsto (fun k ↦ ‖∇ f (θ k)‖) atTop (𝓝 0)`.

## Main declarations

- `sampleLoss`, `sampleLoss_def`, `sample_empiricalRisk_eq`, `sample_empiricalRisk_gradient`,
  `sample_empiricalRisk_assumptions`, `sample_aligned_complement_fin3`,
  `sample_end_to_end_trajectory`
-/

public section

namespace Papers.arxiv_2502_12298

open Filter Matrix Optimization PaperLib.Optimization ProbabilityTheory
open scoped Topology

/-- Concrete non-convex `N = 2` loss components over `EuclideanSpace ℝ (Fin 2)` combining
non-quadratic trigonometric and quadratic terms. -/
noncomputable def sampleLoss (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if i = 0 then Real.sin (θ 0) + (1 / 4 : ℝ) * θ 0 ^ 2
  else Real.sin (θ 0) + (1 / 4 : ℝ) * θ 0 ^ 2 + θ 1 ^ 2

/-- Definitional unfolding of `sampleLoss`. -/
theorem sampleLoss_def (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    sampleLoss i θ =
      if i = 0 then Real.sin (θ 0) + (1 / 4 : ℝ) * θ 0 ^ 2
      else Real.sin (θ 0) + (1 / 4 : ℝ) * θ 0 ^ 2 + θ 1 ^ 2 := by
  rfl

/-- Closed form for the empirical risk `empiricalRisk sampleLoss`. -/
theorem sample_empiricalRisk_eq (θ : EuclideanSpace ℝ (Fin 2)) :
    empiricalRisk sampleLoss θ =
      Real.sin (θ 0) + (1 / 4 : ℝ) * θ 0 ^ 2 + (1 / 2 : ℝ) * θ 1 ^ 2 := by
  rw [empiricalRisk_apply, Fin.sum_univ_two]
  simp [sampleLoss_def]
  ring

/-- Differentiability of each individual component loss `sampleLoss i`. -/
theorem sampleLoss_differentiableAt (i : Fin 2) (θ : EuclideanSpace ℝ (Fin 2)) :
    DifferentiableAt ℝ (sampleLoss i) θ := by
  have h0 : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (z 0) + (1 / 4 : ℝ) * z 0 ^ 2) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable.sin).add
      ((Differentiable.pow (EuclideanSpace.proj (𝕜 := ℝ) 0).differentiable 2).const_mul _)
  have h1 : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (z 0) + (1 / 4 : ℝ) * z 0 ^ 2 + z 1 ^ 2) :=
    h0.add (Differentiable.pow (EuclideanSpace.proj (𝕜 := ℝ) 1).differentiable 2)
  fin_cases i
  · exact h0 θ
  · exact h1 θ

/-- Exact gradient formula for `empiricalRisk sampleLoss`. -/
theorem sample_empiricalRisk_gradient (θ : EuclideanSpace ℝ (Fin 2)) :
    gradient (empiricalRisk sampleLoss) θ =
      WithLp.toLp 2 ![Real.cos (θ 0) + (1 / 2 : ℝ) * θ 0, θ 1] := by
  have heq : empiricalRisk sampleLoss = fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (z 0) + (1 / 4 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2 := by
    ext z; exact sample_empiricalRisk_eq z
  have hp0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1)
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt
  have hs0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 0))
      (Real.cos (θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ := by
    convert (Real.hasDerivAt_sin (θ 0)).comp_hasFDerivAt θ hp0 using 1
    ext v; simp
  have hq0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 4 : ℝ) * z 0 ^ 2)
      (((1 / 2 : ℝ) * θ 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) θ := by
    convert (hp0.pow 2).const_smul (1 / 4 : ℝ) using 1
    ext v; simp; ring
  have hq1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * z 1 ^ 2)
      ((θ 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) θ := by
    convert (hp1.pow 2).const_smul (1 / 2 : ℝ) using 1
    ext v; simp; ring
  have hgrad : HasGradientAt (empiricalRisk sampleLoss)
      (WithLp.toLp 2 ![Real.cos (θ 0) + (1 / 2 : ℝ) * θ 0, θ 1]) θ := by
    rw [heq, hasGradientAt_iff_hasFDerivAt]
    convert (hs0.add hq0).add hq1 using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp
    ring
  exact hgrad.gradient

/-- Standing properties of `empiricalRisk sampleLoss`: `C¹` smoothness (`IsObjC1`), boundedness
below by `-1` (`IsObjBddBelow`), global Lipschitz gradient with constant `2` (implying
`SubseqGradEquicont` for any sequence), non-stationarity at `(π / 2, 1)`, negative BFGS secant
curvature `(y ⬝ᵥ s < 0)` between `(π / 2, 0)` and `(π, 0)`, and simultaneous SR1 denominator
acceptance from `(1 / 2) • I₂`. -/
theorem sample_empiricalRisk_assumptions :
    IsObjC1 (empiricalRisk sampleLoss) ∧
    IsObjBddBelow (empiricalRisk sampleLoss) ∧
    LipschitzWith 2 (gradient (empiricalRisk sampleLoss)) ∧
    gradient (empiricalRisk sampleLoss) (WithLp.toLp 2 ![Real.pi / 2, 1]) ≠ 0 ∧
    (let θa := WithLp.toLp 2 ![Real.pi / 2, 0];
     let θb := WithLp.toLp 2 ![Real.pi, 0];
     let s := (θb - θa).ofLp;
     let y := (gradient (empiricalRisk sampleLoss) θb -
       gradient (empiricalRisk sampleLoss) θa).ofLp;
     y ⬝ᵥ s < 0 ∧ sr1Accept (1 / 2) ((1 / 2 : ℝ) • 1) s y) := by
  have heq : empiricalRisk sampleLoss = fun z : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (z 0) + (1 / 4 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2 := by
    ext z; exact sample_empiricalRisk_eq z
  have hC1 : IsObjC1 (empiricalRisk sampleLoss) := by
    rw [isObjC1_iff, heq]
    have hp0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff
    have hp1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff
    exact ((hp0.sin).add (contDiff_const.mul (hp0.pow 2))).add (contDiff_const.mul (hp1.pow 2))
  have hBdd : IsObjBddBelow (empiricalRisk sampleLoss) := by
    rw [isObjBddBelow_iff]
    refine ⟨-1, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [sample_empiricalRisk_eq]
    have hsin : -1 ≤ Real.sin (z 0) := Real.neg_one_le_sin (z 0)
    have hq : 0 ≤ (1 / 4 : ℝ) * z 0 ^ 2 + (1 / 2 : ℝ) * z 1 ^ 2 := by positivity
    linarith
  have hLip : LipschitzWith 2 (gradient (empiricalRisk sampleLoss)) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, sample_empiricalRisk_gradient, sample_empiricalRisk_gradient]
    have hcos : |Real.cos (x 0) - Real.cos (y 0)| ≤ |x 0 - y 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (x 0) (y 0)
    have h0 : |(Real.cos (x 0) + (1 / 2 : ℝ) * x 0) -
        (Real.cos (y 0) + (1 / 2 : ℝ) * y 0)| ≤ (3 / 2 : ℝ) * |x 0 - y 0| := by
      calc |(Real.cos (x 0) + (1 / 2 : ℝ) * x 0) - (Real.cos (y 0) + (1 / 2 : ℝ) * y 0)|
          = |(Real.cos (x 0) - Real.cos (y 0)) + (1 / 2 : ℝ) * (x 0 - y 0)| := by ring_nf
        _ ≤ |Real.cos (x 0) - Real.cos (y 0)| + |(1 / 2 : ℝ) * (x 0 - y 0)| := abs_add_le _ _
        _ ≤ |x 0 - y 0| + (1 / 2 : ℝ) * |x 0 - y 0| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ = (3 / 2 : ℝ) * |x 0 - y 0| := by ring
    have hsq_le : ‖WithLp.toLp 2 ![Real.cos (x 0) + (1 / 2 : ℝ) * x 0, x 1] -
        WithLp.toLp 2 ![Real.cos (y 0) + (1 / 2 : ℝ) * y 0, y 1]‖ ^ 2 ≤
        ((2 : ℝ) * ‖x - y‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
        sq_abs]
      have h0sq : ((Real.cos (x 0) + (1 / 2 : ℝ) * x 0) -
          (Real.cos (y 0) + (1 / 2 : ℝ) * y 0)) ^ 2 ≤ (9 / 4 : ℝ) * (x 0 - y 0) ^ 2 := by
        calc ((Real.cos (x 0) + (1 / 2 : ℝ) * x 0) -
              (Real.cos (y 0) + (1 / 2 : ℝ) * y 0)) ^ 2
            = |(Real.cos (x 0) + (1 / 2 : ℝ) * x 0) -
                (Real.cos (y 0) + (1 / 2 : ℝ) * y 0)| ^ 2 := (sq_abs _).symm
          _ ≤ ((3 / 2 : ℝ) * |x 0 - y 0|) ^ 2 := by
              exact pow_le_pow_left₀ (abs_nonneg _) h0 2
          _ = (9 / 4 : ℝ) * (x 0 - y 0) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
      have hx0 : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
      have hx1 : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by norm_num)
      (mul_nonneg (by norm_num) (norm_nonneg _)) (by simpa using hsq_le)
  have hne0 : gradient (empiricalRisk sampleLoss) (WithLp.toLp 2 ![Real.pi / 2, 1]) ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    rw [sample_empiricalRisk_gradient] at h1
    norm_num at h1
  refine ⟨hC1, hBdd, hLip, hne0, ?_⟩
  dsimp only
  let θa := WithLp.toLp 2 ![Real.pi / 2, 0]
  let θb := WithLp.toLp 2 ![Real.pi, 0]
  let s := (θb - θa).ofLp
  let y := (gradient (empiricalRisk sampleLoss) θb -
    gradient (empiricalRisk sampleLoss) θa).ofLp
  have hs_eq : s = ![Real.pi / 2, 0] := by
    ext i; fin_cases i
    · simp [s, θa, θb]; ring
    · simp [s, θa, θb]
  have hy_eq : y = ![Real.pi / 4 - 1, 0] := by
    ext i; fin_cases i
    · dsimp [y]; rw [sample_empiricalRisk_gradient, sample_empiricalRisk_gradient]
      simp [θa, θb, Real.cos_pi, Real.cos_pi_div_two]; ring
    · dsimp [y]; rw [sample_empiricalRisk_gradient, sample_empiricalRisk_gradient]; simp [θa, θb]
  have hpi_gt : 0 < Real.pi / 2 := half_pos Real.pi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hy0_neg : Real.pi / 4 - 1 < 0 := by linarith
  have hys_neg : y ⬝ᵥ s < 0 := by
    rw [hs_eq, hy_eq, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    exact mul_neg_of_neg_of_pos hy0_neg hpi_gt
  have hr_eq : sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) s y = ![-1, 0] := by
    ext i; fin_cases i
    · simp only [sr1Residual_apply, hs_eq, hy_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]
      dsimp; ring
    · simp [sr1Residual_apply, hs_eq, hy_eq, Matrix.smul_mulVec]
  have hs_norm : ‖WithLp.toLp 2 s‖ = Real.pi / 2 := by
    rw [hs_eq, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, hpi_gt.le]
  have hr_norm : ‖WithLp.toLp 2 (sr1Residual ((1 / 2 : ℝ) • 1) s y)‖ = 1 := by
    rw [hr_eq, PiLp.norm_eq_of_L2, Fin.sum_univ_two]; norm_num
  have hdot : s ⬝ᵥ sr1Residual ((1 / 2 : ℝ) • 1) s y = -(Real.pi / 2) := by
    rw [hr_eq, hs_eq, dotProduct, Fin.sum_univ_two]; simp
  refine ⟨hys_neg, ?_⟩
  rw [sr1Accept_iff, hs_norm, hr_norm, hdot, abs_neg, abs_of_pos hpi_gt]
  linarith

/-- Non-vacuous `Fin 3` (`k = 1`, `n - k = 2`) instantiation of
`exists_orthonormal_complement_aligned`, witnessing the aligned complement property
`(U_perp col 1) ⬝ᵥ g = 0` at `j = 1 > 0` without forming `U_perp` explicitly in the step. -/
theorem sample_aligned_complement_fin3 :
    let U_par : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0;
    let g : Fin 3 → ℝ := ![2, 3, 4];
    ∃ (U_perp : Matrix (Fin 3) (Fin (3 - 1)) ℝ) (U : Matrix (Fin 3) (Fin 3) ℝ),
      U_perpᵀ * U_perp = 1 ∧
      U_parᵀ * U_perp = 0 ∧
      Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧
      U_par = U.submatrix id (Fin.castLE (by omega : 1 ≤ 3)) ∧
      U_perp = U.submatrix id (fun j ↦ ⟨1 + j.1, by omega⟩) ∧
      U_par * U_parᵀ + U_perp * U_perpᵀ = 1 ∧
      (fun r ↦ U_perp r ⟨1, by omega⟩) ⬝ᵥ g = 0 := by
  let U_par : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let g : Fin 3 → ℝ := ![2, 3, 4]
  have hUpar : U_parᵀ * U_par = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U_par, Matrix.mul_apply]
  obtain ⟨U_perp, U, h1, h2, h3, h4, h5, h6, h7, hAlign⟩ :=
    exists_orthonormal_complement_aligned (by omega : 1 ≤ 3) U_par hUpar g
  exact ⟨U_perp, U, h1, h2, h3, h4, h5, h6, h7, hAlign ⟨1, by omega⟩ (by simp)⟩

/-- End-to-end non-vacuous indefinite L-SR1 execution (`δ = 1 / 2`, `B_{k+1} = diag(-1, 1/2)`) on
the non-convex `N = 2` empirical risk `empiricalRisk sampleLoss` starting from `(π / 2, 1)`:
verifies window acceptance (`sr1WindowAccepted`), partial spectral factorization,
`IsStochasticBatchSchedule` (`batch 0 = batch 1 = {0}`, `batch (k + 2) = univ`),
`arcsLsr1TrialStep`, `arcsLsr1Step` transitions for full-batch indices `k ≥ 2`, and
`Tendsto (fun k ↦ ‖gradient (empiricalRisk sampleLoss) (θ k)‖) atTop (𝓝 0)`. -/
theorem sample_end_to_end_trajectory :
    ∃ (θ s : ℕ → EuclideanSpace ℝ (Fin 2)) (μ : ℕ → ℝ) (batch : ℕ → Finset (Fin 2))
      (sPair yPair : ℕ → Fin 2 → ℝ) (U_par : ∀ k, Matrix (Fin 2) (Fin (min 1 k)) ℝ)
      (U : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (lam_hat : ∀ k, Fin (min 1 k) → ℝ),
      θ 0 = WithLp.toLp 2 ![Real.pi / 2, 1] ∧
      gradient (empiricalRisk sampleLoss) (θ 0) ≠ 0 ∧
      (∀ k, sr1WindowAccepted (1 / 4) (1 / 4) ((1 / 2 : ℝ) • 1)
        (lsr1WindowPairs sPair yPair 1 k)) ∧
      (∀ k, (U k)ᵀ * U k = 1) ∧
      (∀ k, lsr1ApproxMatrix ((1 / 2 : ℝ) • 1) sPair yPair 1 k =
        U_par k * Matrix.diagonal (lam_hat k) * (U_par k)ᵀ + (1 / 2 : ℝ) • 1) ∧
      (∀ k, 0 < k → lsr1ApproxMatrix ((1 / 2 : ℝ) • 1) sPair yPair 1 k =
        Matrix.diagonal ![-1, 1 / 2]) ∧
      IsStochasticBatchSchedule (empiricalRisk sampleLoss) θ batch 0 2 (1 / 4) ∧
      (∀ k, s k = arcsLsr1TrialStep (U_par k) (gradient (empiricalRisk sampleLoss) (θ k))
        (lam_hat k) (1 / 2) (μ k)) ∧
      (∀ k, batch k = Finset.univ → (θ (k + 1), μ (k + 1)) =
        arcsLsr1Step (empiricalRisk sampleLoss)
          (lsr1ApproxMatrix ((1 / 2 : ℝ) • 1) sPair yPair 1 k)
          (U k) (1 / 4) (1 / 2) 1 2 (θ k) (s k) (μ k)) ∧
      Tendsto (fun k ↦ ‖gradient (empiricalRisk sampleLoss) (θ k)‖) atTop (𝓝 0) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := empiricalRisk sampleLoss
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.pi / 2, 1]
  let sPair : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]
  let yPair : ℕ → Fin 2 → ℝ := fun _ ↦ ![-1, 0]
  let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun k ↦ lsr1ApproxMatrix ((1 / 2 : ℝ) • 1) sPair yPair 1 k
  let U : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have hmn : ∀ k, min 1 k ≤ 2 := fun k ↦ by omega
  let U_par : ∀ k, Matrix (Fin 2) (Fin (min 1 k)) ℝ :=
    fun k ↦ (U k).submatrix id (Fin.castLE (hmn k))
  let U_perp : ∀ k, Matrix (Fin 2) (Fin (2 - min 1 k)) ℝ :=
    fun k ↦ (U k).submatrix id (fun j ↦ ⟨min 1 k + j.1, by omega⟩)
  let lam_hat : ∀ k, Fin (min 1 k) → ℝ := fun _ _ ↦ -3 / 2
  have hB_pos : ∀ k, 0 < k → B k = Matrix.diagonal ![-1, 1 / 2] := fun k hk ↦ by
    cases k with
    | zero => exact absurd hk (Nat.lt_irrefl 0)
    | succ k =>
      dsimp [B]
      rw [lsr1ApproxMatrix_def, lsr1WindowPairs_def]
      have hmin : min 1 (k + 1) = 1 := by omega
      simp only [hmin, List.range_one, List.map_singleton, sr1Window_cons, sr1Window_nil]
      have hr : sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (sPair k) (yPair k) =
          ![-3 / 2, 0] := by
        ext i; fin_cases i
        · simp [sr1Residual_apply, sPair, yPair, Matrix.smul_mulVec]; norm_num
        · simp [sr1Residual_apply, sPair, yPair, Matrix.smul_mulVec]
      have hdot : sPair k ⬝ᵥ
          sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (sPair k) (yPair k) =
          -3 / 2 := by
        rw [hr, dotProduct, Fin.sum_univ_two]; simp [sPair]
      have hs_const : sPair (k + 1 - 1 + 0) = sPair k := rfl
      have hy_const : yPair (k + 1 - 1 + 0) = yPair k := rfl
      rw [hs_const, hy_const]
      ext i j
      fin_cases i <;> fin_cases j <;>
        rw [sr1Update_apply, hdot, hr] <;> norm_num
  have hWindow : ∀ k, sr1WindowAccepted (1 / 4) (1 / 4) ((1 / 2 : ℝ) • 1)
      (lsr1WindowPairs sPair yPair 1 k) := fun k ↦ by
    cases k with
    | zero => simp [sr1WindowAccepted_nil]
    | succ k =>
      rw [lsr1WindowPairs_def]
      have hmin : min 1 (k + 1) = 1 := by omega
      simp only [hmin, List.range_one, List.map_singleton, sr1WindowAccepted_cons,
        sr1WindowAccepted_nil, and_true]
      have hs_const : sPair (k + 1 - 1 + 0) = sPair k := rfl
      have hy_const : yPair (k + 1 - 1 + 0) = yPair k := rfl
      rw [hs_const, hy_const]
      have hr : sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (sPair k) (yPair k) =
          ![-3 / 2, 0] := by
        ext i; fin_cases i
        · simp [sr1Residual_apply, sPair, yPair, Matrix.smul_mulVec]; norm_num
        · simp [sr1Residual_apply, sPair, yPair, Matrix.smul_mulVec]
      have hs_norm : ‖WithLp.toLp 2 (sPair k)‖ = 1 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [sPair]
      have hr_norm : ‖WithLp.toLp 2
          (sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (sPair k) (yPair k))‖ =
          3 / 2 := by
        rw [hr, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        rw [show (-3 / 2 : ℝ) ^ 2 + 0 ^ 2 = (3 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hdot : sPair k ⬝ᵥ
          sr1Residual ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) (sPair k) (yPair k) =
          -3 / 2 := by
        rw [hr, dotProduct, Fin.sum_univ_two]; simp [sPair]
      rw [sr1Accept_iff, hs_norm, hr_norm, hdot]
      norm_num
  have hB_fact : ∀ k, B k = U_par k * Matrix.diagonal (lam_hat k) * (U_par k)ᵀ + (1 / 2 : ℝ) • 1 :=
    fun k ↦ by
    cases k with
    | zero =>
      dsimp [B]
      rw [lsr1ApproxMatrix_zero]
      ext i j; simp [Matrix.mul_apply]
    | succ k =>
      rw [hB_pos (k + 1) (Nat.succ_pos k)]
      have h0_eq : (Fin.castLE (hmn (k + 1)) ⟨0, by omega⟩ : Fin 2) = 0 := by ext; simp
      have hid0 : ∀ r : Fin 2, U_par (k + 1) r ⟨0, by omega⟩ = if r = 0 then 1 else 0 := fun r ↦ by
        dsimp only [U_par, U]
        rw [Matrix.submatrix_apply, id_eq, h0_eq]
        fin_cases r <;> simp [Matrix.one_apply]
      have hsum_k : ∀ φ : Fin (min 1 (k + 1)) → ℝ,
          (∑ x : Fin (min 1 (k + 1)), φ x) = φ ⟨0, by omega⟩ := fun φ ↦ by
        refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin (min 1 (k + 1))) ?_ ?_
        · intro x _ hx
          exfalso; apply hx; ext; omega
        · intro hm; exact absurd (Finset.mem_univ _) hm
      ext i j
      rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_assoc,
        Matrix.mul_apply, hsum_k, Matrix.mul_apply, hsum_k]
      simp only [Matrix.diagonal_apply, Matrix.transpose_apply, hid0, lam_hat]
      fin_cases i <;> fin_cases j <;> norm_num
  let stepFn : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) := fun k x mu ↦
    arcsLsr1TrialStep (U_par k) (gradient f x) (lam_hat k) (1 / 2) mu
  let nextPair : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun k p ↦
    if k < 2 then (θ₀, p.2)
    else arcsLsr1Step f (B k) (U k) (1 / 4) (1 / 2) 1 2 p.1 (stepFn k p.1 p.2) p.2
  let iter : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ := Nat.rec (θ₀, 1) nextPair
  let θ : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ (iter k).1
  let μ : ℕ → ℝ := fun k ↦ (iter k).2
  let s : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ stepFn k (θ k) (μ k)
  let batch : ℕ → Finset (Fin 2) := fun k ↦ if k < 2 then {0} else Finset.univ
  obtain ⟨hA1, hA2, hLip, hne0, _⟩ := sample_empiricalRisk_assumptions
  have hA3 : SubseqGradEquicont f θ := subseqGradEquicont_of_lipschitz hLip θ
  have hA4 : IsStochasticBatchSchedule f θ batch 0 2 (1 / 4) := by
    rw [isStochasticBatchSchedule_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ ?_, fun k ↦ ?_, fun ℓ hlt _ ↦ ?_⟩
    · dsimp [batch]; split_ifs
      · exact Finset.singleton_nonempty 0
      · exact Finset.univ_nonempty
    · dsimp [batch]
      by_cases hk : k < 2 <;> by_cases hk1 : k + 1 < 2 <;> simp [hk, hk1]
      omega
    · cases ℓ with
      | zero => simp [batch]
      | succ ℓ =>
        have hge : ¬(0 + (ℓ + 1) * 2 < 2) := by omega
        have hbat : batch (0 + (ℓ + 1) * 2) = Finset.univ := ite_eq_right (fun h ↦ absurd h hge)
        rw [hbat, Finset.card_univ] at hlt
        exact absurd hlt (lt_irrefl _)
  have hμ_pos : ∀ k, 0 < μ k := by
    intro k
    induction k with
    | zero => norm_num [μ, iter]
    | succ k ih =>
      change 0 < (nextPair k (iter k)).2
      dsimp only [nextPair]
      split_ifs
      · exact ih
      · exact arcsLsr1Step_mu_pos f (B k) (U k) (by norm_num) (by norm_num) _ _ ih
  have hU_orth : ∀ k, (U k)ᵀ * U k = 1 := fun _ ↦ by simp [U]
  have htend : Tendsto (fun k ↦ ‖gradient f (θ k)‖) atTop (𝓝 0) := by
    refine thm_stochastic_arcs_lsr1_tendsto_zero sampleLoss_differentiableAt hA1 hA2 (s := s)
      hA4 hA3 (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 4)
      (δ := fun _ ↦ (1 / 2 : ℝ)) (δ_max := 1) (fun _ ↦ by norm_num)
      sPair yPair 1 hWindow hU_orth (η₁ := 1 / 4) (η₂ := 1 / 2) (γ₁ := 1) (γ₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hμ_pos (fun k hbk t _ ↦ ?_) (fun k hbk ↦ ?_)
    · have hk2 : ¬(k < 2) := by
        intro hk
        have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
        dsimp only [batch] at hbk
        rw [ite_eq_left hk] at hbk
        exact absurd hbk hne
      have hk_pos : 0 < k := by omega
      have hbg : batchGradient sampleLoss (batch k) (θ k) = gradient f (θ k) := by
        rw [hbk]
        exact batchGradient_univ_eq_gradient_empiricalRisk fun i ↦
          sampleLoss_differentiableAt i (θ k)
      rw [hbg]
      dsimp only [s, stepFn]
      rw [arcsLsr1TrialStep_ofLp]
      have hAlign_k : ∀ j : Fin (2 - min 1 k), 0 < (j : ℕ) →
          (fun r ↦ U_perp k r j) ⬝ᵥ (gradient f (θ k)).ofLp = 0 := fun j hj ↦ by
        have hsz : 2 - min 1 k = 1 := by omega
        omega
      exact cubicPracticalStep_isMin (hmn k) rfl rfl (hU_orth k) hAlign_k (hB_fact k)
        (by norm_num) (hμ_pos k) 0 (-t • (gradient f (θ k)).ofLp)
    · have hk2 : ¬(k < 2) := by
        intro hk
        have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
        dsimp only [batch] at hbk
        rw [ite_eq_left hk] at hbk
        exact absurd hbk hne
      change nextPair k (iter k) = _
      dsimp only [nextPair]
      exact ite_eq_right (fun hlt ↦ absurd hlt hk2)
  refine ⟨θ, s, μ, batch, sPair, yPair, U_par, U, lam_hat, rfl, hne0, hWindow, hU_orth, hB_fact,
    hB_pos, hA4, fun _ ↦ rfl, fun k hbk ↦ ?_, htend⟩
  have hk2 : ¬(k < 2) := by
    intro hk
    have hne : ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    dsimp only [batch] at hbk
    rw [ite_eq_left hk] at hbk
    exact absurd hbk hne
  change nextPair k (iter k) = _
  dsimp only [nextPair]
  exact ite_eq_right (fun hlt ↦ absurd hlt hk2)

end Papers.arxiv_2502_12298
