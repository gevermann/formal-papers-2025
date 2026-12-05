module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "On the solvability of
   some systems of quadratic integral equations in dimensions two and three", arXiv:2506.15069
   (v1), https://arxiv.org/abs/2506.15069v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original author is implied. See
   Papers/arxiv_2506_15069/README.md.
-/

public import Papers.arxiv_2506_15069.Existence

/-!
# Quadratic Integral Systems in Dimensions Two and Three: Continuity in the Nonlinearity

Establishes Lipschitz stability of the perturbed fixed point and of the resulting cumulative
solution in `H²(ℝᵈ, ℝᴺ)` (`d = 2, 3`) with respect to variations of the nonlinear vector function
`g` in the `C¹(I, ℝᴺ)` norm for Vitali Vougalter, *On the solvability of some systems of quadratic
integral equations in dimensions two and three* (`arXiv:2506.15069v1`,
`int23sf.tex`).

## Main declarations

* Auxiliary-operator nonlinearity-difference identities and `H²` bounds:
  `quadraticAuxMap_apply_sub_nonlinearity`,
  `norm_quadraticAuxMap_apply_sub_nonlinearity_le_mul`,
  `norm_kernelConvCLM_nemytskii_sub_nonlinearity_le`,
  `norm_kernelConvCLM_nemytskii_add_sub_nonlinearity_le`,
  `norm_quadraticAuxMap_apply_sub_nonlinearity_le`,
  `norm_quadraticAuxMap_sub_nonlinearity_le`.
* Perturbed fixed-point difference bounds:
  `sub_eq_quadraticAuxMap_sub_add_sub`,
  `one_sub_contractionSigma_mul_norm_sub_le`,
  `norm_sub_le_div_one_sub_contractionSigma`,
  `norm_perturbedFixedPoint_sub_le_div_one_sub`.
* Cumulative-solution Lipschitz continuity, restriction congruence, and pointwise `L^∞` corollary:
  `contractionSigma_div_two_mul_one_sub_mul`,
  `norm_add_sub_add_le_of_isPerturbedIntegralSolution`,
  `norm_perturbedFixedPoint_sub_le`,
  `norm_cumulativeSolution_sub_le`,
  `perturbedFixedPoint_congr_eqOn`,
  `cumulativeSolution_congr_eqOn`,
  `norm_sobolevVecEval_cumulativeSolution_sub_le`.

## Source correspondence

* `int23sf.tex` (Section 1, lines 327–359; Section 3,
  lines 624–765):
  * Theorem 1.4 (`\label{u12}`, Eqs. 1.26, 1.27):
    `contractionSigma_div_two_mul_one_sub_mul`,
    `norm_add_sub_add_le_of_isPerturbedIntegralSolution`,
    `norm_perturbedFixedPoint_sub_le`,
    `norm_cumulativeSolution_sub_le`,
    `perturbedFixedPoint_congr_eqOn`,
    `cumulativeSolution_congr_eqOn`,
    `norm_sobolevVecEval_cumulativeSolution_sub_le`.
  * `\label{up1up2}`, `\label{up1mup2}` (Eqs. 3.1, 3.2):
    `sub_eq_quadraticAuxMap_sub_add_sub`.
  * `\label{up1mup2n}`, `\label{sigma}` (Eqs. 3.3, 3.4, 3.5):
    `one_sub_contractionSigma_mul_norm_sub_le`.
  * `\label{12}`, `\label{rup2}` (Eqs. 3.6, 3.7, 3.8):
    `quadraticAuxMap_apply_sub_nonlinearity`.
  * `\label{rup2n}` (Eq. 3.9):
    `norm_quadraticAuxMap_apply_sub_nonlinearity_le_mul`.
  * `\label{kg1g2u0up2nh}` (Eq. 3.11):
    `norm_kernelConvCLM_nemytskii_sub_nonlinearity_le`,
    `norm_kernelConvCLM_nemytskii_add_sub_nonlinearity_le`.
  * `\label{rup2h1r}` (Eq. 3.13):
    `norm_quadraticAuxMap_apply_sub_nonlinearity_le`,
    `norm_quadraticAuxMap_sub_nonlinearity_le`.
  * `\label{p1p2}` (Eq. 3.14):
    `norm_sub_le_div_one_sub_contractionSigma`,
    `norm_perturbedFixedPoint_sub_le_div_one_sub`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15069

open TauCeti
open scoped ContDiff

/-! ### 1. Nonlinearity-Difference Identities and `H²` Estimates -/

section NonlinearityDifferenceBounds

variable {d N : ℕ}

/-- Componentwise nonlinearity-difference identity for `quadraticAuxMap`: at a fixed perturbation
`v`, `(t_{g₁} v)_m - (t_{g₂} v)_m` equals
`[T_m (u_{0,m} + v_m)] · (K_m ⋆ (g_{1,m}(u₀ + v) - g_{2,m}(u₀ + v)))` in `SobolevH2 d`. -/
theorem quadraticAuxMap_apply_sub_nonlinearity (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N)
    (g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    quadraticAuxMap hd T K hK u₀ g₁ v m - quadraticAuxMap hd T K hK u₀ g₂ v m =
      sobolevH2Mul hd (T m (u₀ m + v m))
        (RealFracSobolev.kernelConvCLM (hK m)
          (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
            nemytskiiComponentL2 hd g₂ (u₀ + v) m)) := by
  rw [quadraticAuxMap_apply, quadraticAuxMap_apply, ← sobolevH2Mul_sub_right, ← map_sub]

/-- Componentwise Sobolev algebra bound on `(t_{g₁} v)_m - (t_{g₂} v)_m` in `SobolevH2 d`. -/
theorem norm_quadraticAuxMap_apply_sub_nonlinearity_le_mul (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N)
    (g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g₁ v m - quadraticAuxMap hd T K hK u₀ g₂ v m‖ ≤
      sobolevConstCa hd * ‖T m (u₀ m + v m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m)
          (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
            nemytskiiComponentL2 hd g₂ (u₀ + v) m)‖ := by
  rw [quadraticAuxMap_apply_sub_nonlinearity]
  exact norm_sobolevH2Mul_le hd _ _

/-- `H²(ℝᵈ)` kernel-convolution bound on the Nemytskii nonlinearity difference
`g_{1,m}(u₀ + v) - g_{2,m}(u₀ + v)` in terms of its `L²(ℝᵈ)` norm. -/
theorem norm_kernelConvCLM_nemytskii_sub_nonlinearity_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N)
    (g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m)
        (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
          nemytskiiComponentL2 hd g₂ (u₀ + v) m)‖ ≤
      laplacianL1Norm (K m) *
        ‖nemytskiiComponentL2 hd g₁ (u₀ + v) m -
          nemytskiiComponentL2 hd g₂ (u₀ + v) m‖ :=
  norm_kernelConvH2_le (hK m) _

/-- `H²(ℝᵈ)` bound on `K_m ⋆ (g_{1,m}(u₀ + v) - g_{2,m}(u₀ + v))` in terms of
`c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂)` for `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`). -/
theorem norm_kernelConvCLM_nemytskii_add_sub_nonlinearity_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ContDiffOn ℝ 1 g₁ (targetBallI hd u₀))
    (hg₂ : ContDiffOn ℝ 1 g₂ (targetBallI hd u₀))
    (hg₁0 : ∀ m : Fin N, g₁ 0 m = 0) (hg₂0 : ∀ m : Fin N, g₂ 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m)
        (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
          nemytskiiComponentL2 hd g₂ (u₀ + v) m)‖ ≤
      laplacianL1Norm (K m) *
        (c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * (‖u₀‖ + 1)) :=
  (norm_kernelConvCLM_nemytskii_sub_nonlinearity_le hd hK u₀ g₁ g₂ v m).trans
    (mul_le_mul_of_nonneg_left
      (norm_nemytskiiComponentL2_sub_le hd hg₁ hg₂ hg₁0 hg₂0 hρ hv m)
      (laplacianL1Norm_nonneg (K m)))

/-- Componentwise `H²(ℝᵈ)` nonlinearity-difference bound on `quadraticAuxMap`: for `C¹`
nonlinearities `g₁, g₂` on `targetBallI hd u₀` vanishing at `0` and `v ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`), `‖(t_{g₁} v)_m - (t_{g₂} v)_m‖` is bounded by
`c_a (‖u₀‖ + 1)² ‖g₁ - g₂‖_{C¹(I, ℝᴺ)} ‖T_m‖ ‖K_m‖_{W̃^{2,1}(ℝᵈ)}`. -/
theorem norm_quadraticAuxMap_apply_sub_nonlinearity_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ContDiffOn ℝ 1 g₁ (targetBallI hd u₀))
    (hg₂ : ContDiffOn ℝ 1 g₂ (targetBallI hd u₀))
    (hg₁0 : ∀ m : Fin N, g₁ 0 m = 0) (hg₂0 : ∀ m : Fin N, g₂ 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g₁ v m - quadraticAuxMap hd T K hK u₀ g₂ v m‖ ≤
      sobolevConstCa hd * (‖u₀‖ + 1) ^ 2 *
        c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * ‖T m‖ * laplacianL1Norm (K m) := by
  have h1 := norm_op_add_le_of_mem_sobolevClosedBall T u₀ hρ hv m
  have h2 :=
    norm_kernelConvCLM_nemytskii_add_sub_nonlinearity_le hd hK hg₁ hg₂ hg₁0 hg₂0 hρ hv m
  have hprod :
      ‖T m (u₀ m + v m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m)
          (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
            nemytskiiComponentL2 hd g₂ (u₀ + v) m)‖ ≤
      (‖T m‖ * (‖u₀‖ + 1)) *
        (laplacianL1Norm (K m) *
          (c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * (‖u₀‖ + 1))) :=
    mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (norm_nonneg (T m)) (by linarith [norm_nonneg u₀]))
  calc ‖quadraticAuxMap hd T K hK u₀ g₁ v m - quadraticAuxMap hd T K hK u₀ g₂ v m‖
      ≤ sobolevConstCa hd *
          (‖T m (u₀ m + v m)‖ *
            ‖RealFracSobolev.kernelConvCLM (hK m)
              (nemytskiiComponentL2 hd g₁ (u₀ + v) m -
                nemytskiiComponentL2 hd g₂ (u₀ + v) m)‖) := by
        rw [← mul_assoc]
        exact norm_quadraticAuxMap_apply_sub_nonlinearity_le_mul hd T hK u₀ g₁ g₂ v m
    _ ≤ sobolevConstCa hd *
          ((‖T m‖ * (‖u₀‖ + 1)) *
            (laplacianL1Norm (K m) *
              (c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * (‖u₀‖ + 1)))) :=
        mul_le_mul_of_nonneg_left hprod (sobolevConstCa_nonneg hd)
    _ = sobolevConstCa hd * (‖u₀‖ + 1) ^ 2 *
          c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) * ‖T m‖ * laplacianL1Norm (K m) := by
        ring

/-- Vector `H²(ℝᵈ, ℝᴺ)` nonlinearity-difference bound on `quadraticAuxMap`: for `C¹`
nonlinearities `g₁, g₂` on `targetBallI hd u₀` vanishing at `0` and `v ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`), `‖t_{g₁} v - t_{g₂} v‖ ≤ c_a Q (‖u₀‖ + 1)² ‖g₁ - g₂‖_{C¹(I, ℝᴺ)}`. -/
theorem norm_quadraticAuxMap_sub_nonlinearity_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₁ : ContDiffOn ℝ 1 g₁ (targetBallI hd u₀))
    (hg₂ : ContDiffOn ℝ 1 g₂ (targetBallI hd u₀))
    (hg₁0 : ∀ m : Fin N, g₁ 0 m = 0) (hg₂0 : ∀ m : Fin N, g₂ 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) :
    ‖quadraticAuxMap hd T K hK u₀ g₁ v - quadraticAuxMap hd T K hK u₀ g₂ v‖ ≤
      sobolevConstCa hd * kernelOperatorConstQ T K * (‖u₀‖ + 1) ^ 2 *
        c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) := by
  have hC : 0 ≤ sobolevConstCa hd * (‖u₀‖ + 1) ^ 2 *
      c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) :=
    mul_nonneg (mul_nonneg (sobolevConstCa_nonneg hd) (sq_nonneg (‖u₀‖ + 1)))
      (c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
        (uniqueDiffOn_targetBallI hd u₀) (hg₁.sub hg₂))
  have hvec := norm_sobolevH2Vec_le_mul_kernelOperatorConstQ hC fun m ↦ by
    rw [PiLp.sub_apply]
    exact norm_quadraticAuxMap_apply_sub_nonlinearity_le hd T hK hg₁ hg₂ hg₁0 hg₂0 hρ hv m
  refine hvec.trans_eq ?_
  ring

end NonlinearityDifferenceBounds

/-! ### 2. Fixed-Point Difference and Perturbed-Solution Stability -/

section PerturbedSolutionStability

variable {d N : ℕ}

/-- Algebraic decomposition of the difference `u_{p,1} - u_{p,2}` between perturbed solutions for
`g₁` and `g₂` into `(t_{g₁} u_{p,1} - t_{g₁} u_{p,2}) + (t_{g₁} u_{p,2} - t_{g₂} u_{p,2})`. -/
theorem sub_eq_quadraticAuxMap_sub_add_sub (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N)
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {u_p₁ u_p₂ : SobolevH2Vec d N}
    (hsol₁ : IsPerturbedIntegralSolution hd T K hK u₀ g₁ u_p₁)
    (hsol₂ : IsPerturbedIntegralSolution hd T K hK u₀ g₂ u_p₂) :
    u_p₁ - u_p₂ =
      (quadraticAuxMap hd T K hK u₀ g₁ u_p₁ - quadraticAuxMap hd T K hK u₀ g₁ u_p₂) +
        (quadraticAuxMap hd T K hK u₀ g₁ u_p₂ - quadraticAuxMap hd T K hK u₀ g₂ u_p₂) := by
  rw [hsol₁.fixedPt, hsol₂.fixedPt, sub_add_sub_cancel]

/-- Fundamental stability estimate `(1 - σ) ‖u_{p,1} - u_{p,2}‖ ≤ ‖t_{g₁} u_{p,2} - t_{g₂} u_{p,2}‖`
for perturbed solutions `u_{p,1}, u_{p,2} ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`) when
`g₁ ∈ c1BallDM (targetBallI hd u₀) M` and `g₁(0) = 0`. -/
theorem one_sub_contractionSigma_mul_norm_sub_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg₁ : g₁ ∈ c1BallDM (targetBallI hd u₀) M) (hg₁0 : ∀ m : Fin N, g₁ 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {u_p₁ u_p₂ : SobolevH2Vec d N}
    (hb₁ : u_p₁ ∈ sobolevClosedBall d N ρ) (hb₂ : u_p₂ ∈ sobolevClosedBall d N ρ)
    (hsol₁ : IsPerturbedIntegralSolution hd T K hK u₀ g₁ u_p₁)
    (hsol₂ : IsPerturbedIntegralSolution hd T K hK u₀ g₂ u_p₂) :
    (1 - contractionSigma hd T K u₀ M) * ‖u_p₁ - u_p₂‖ ≤
      ‖quadraticAuxMap hd T K hK u₀ g₁ u_p₂ - quadraticAuxMap hd T K hK u₀ g₂ u_p₂‖ := by
  have htri : ‖u_p₁ - u_p₂‖ ≤
      ‖quadraticAuxMap hd T K hK u₀ g₁ u_p₁ - quadraticAuxMap hd T K hK u₀ g₁ u_p₂‖ +
        ‖quadraticAuxMap hd T K hK u₀ g₁ u_p₂ - quadraticAuxMap hd T K hK u₀ g₂ u_p₂‖ := by
    conv_lhs => rw [sub_eq_quadraticAuxMap_sub_add_sub hd T hK u₀ hsol₁ hsol₂]
    exact norm_add_le _ _
  have hlip := norm_quadraticAuxMap_sub_le hd T hK hg₁ hg₁0 hρ hb₁ hb₂
  linarith

/-- Perturbed-solution Lipschitz stability bound in `c_a / (1 - σ)` form: for perturbed solutions
`u_{p,1}, u_{p,2} ∈ sobolevClosedBall d N ρ` associated with admissible nonlinearities `g₁, g₂`,
`‖u_{p,1} - u_{p,2}‖ ≤ (c_a / (1 - σ)) (‖u₀‖ + 1)² Q ‖g₁ - g₂‖_{C¹(I, ℝᴺ)}`. -/
theorem norm_sub_le_div_one_sub_contractionSigma (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    {u_p₁ u_p₂ : SobolevH2Vec d N}
    (hb₁ : u_p₁ ∈ sobolevClosedBall d N ρ) (hb₂ : u_p₂ ∈ sobolevClosedBall d N ρ)
    (hsol₁ : IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g₁ u_p₁)
    (hsol₂ : IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g₂ u_p₂) :
    ‖u_p₁ - u_p₂‖ ≤
      sobolevConstCa hd / (1 - contractionSigma hd T K u₀ M) * (‖u₀‖ + 1) ^ 2 *
        kernelOperatorConstQ T K * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) := by
  have h1sub_pos : 0 < 1 - contractionSigma hd T K u₀ M :=
    sub_pos.mpr (contractionSigma_lt_one_of_le_half_rho hd hT hg₁.bound_pos hρ hrub)
  have hmul :
      (1 - contractionSigma hd T K u₀ M) * ‖u_p₁ - u_p₂‖ ≤
        sobolevConstCa hd * kernelOperatorConstQ T K * (‖u₀‖ + 1) ^ 2 *
          c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) :=
    (one_sub_contractionSigma_mul_norm_sub_le hd T hT.memLaplacianL1 hg₁.mem_c1BallDM
      hg₁.apply_zero hρ hb₁ hb₂ hsol₁ hsol₂).trans
      (norm_quadraticAuxMap_sub_nonlinearity_le hd T hT.memLaplacianL1 hg₁.contDiffOn
        hg₂.contDiffOn hg₁.apply_zero hg₂.apply_zero hρ hb₂)
  have hdiv :
      ‖u_p₁ - u_p₂‖ ≤
        (sobolevConstCa hd * kernelOperatorConstQ T K * (‖u₀‖ + 1) ^ 2 *
          c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂)) /
            (1 - contractionSigma hd T K u₀ M) := by
    rwa [le_div_iff₀' h1sub_pos]
  refine hdiv.trans_eq ?_
  ring

/-- Specialization of `norm_sub_le_div_one_sub_contractionSigma` to the canonical fixed points
`perturbedFixedPoint hd hT hg₁ hρ hrub` and `perturbedFixedPoint hd hT hg₂ hρ hrub`. -/
theorem norm_perturbedFixedPoint_sub_le_div_one_sub (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ‖perturbedFixedPoint hd hT hg₁ hρ hrub - perturbedFixedPoint hd hT hg₂ hρ hrub‖ ≤
      sobolevConstCa hd / (1 - contractionSigma hd T K u₀ M) * (‖u₀‖ + 1) ^ 2 *
        kernelOperatorConstQ T K * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) :=
  norm_sub_le_div_one_sub_contractionSigma hd hT hg₁ hg₂ hρ hrub
    (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₁ hρ hrub)
    (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₂ hρ hrub)
    (isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg₁ hρ hrub)
    (isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg₂ hρ hrub)

end PerturbedSolutionStability

/-! ### 3. Cumulative-Solution Continuity with Respect to `g` -/

section CumulativeSolutionContinuity

variable {d N : ℕ}

/-- Algebraic identity equating `(σ / (2 M (1 - σ))) (‖u₀‖ + 1)` and
`(c_a / (1 - σ)) (‖u₀‖ + 1)² Q` whenever `M ≠ 0`. -/
theorem contractionSigma_div_two_mul_one_sub_mul (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (u₀ : SobolevH2Vec d N) {M : ℝ} (hM : M ≠ 0) :
    contractionSigma hd T K u₀ M /
        (2 * M * (1 - contractionSigma hd T K u₀ M)) * (‖u₀‖ + 1) =
      sobolevConstCa hd / (1 - contractionSigma hd T K u₀ M) * (‖u₀‖ + 1) ^ 2 *
        kernelOperatorConstQ T K := by
  have h2M : 2 * M ≠ 0 := mul_ne_zero two_ne_zero hM
  calc contractionSigma hd T K u₀ M /
          (2 * M * (1 - contractionSigma hd T K u₀ M)) * (‖u₀‖ + 1)
      = ((2 * M) * (sobolevConstCa hd * kernelOperatorConstQ T K * (‖u₀‖ + 1))) /
          ((2 * M) * (1 - contractionSigma hd T K u₀ M)) * (‖u₀‖ + 1) := by
        rw [contractionSigma_def]
        ring
    _ = (sobolevConstCa hd * kernelOperatorConstQ T K * (‖u₀‖ + 1)) /
          (1 - contractionSigma hd T K u₀ M) * (‖u₀‖ + 1) := by
        rw [mul_div_mul_left _ _ h2M]
    _ = sobolevConstCa hd / (1 - contractionSigma hd T K u₀ M) * (‖u₀‖ + 1) ^ 2 *
          kernelOperatorConstQ T K := by
        ring

/-- Lipschitz continuity in `H²(ℝᵈ, ℝᴺ)` of the cumulative solutions `u_j = u₀ + u_{p,j}` with
respect to the nonlinearity `g_j` in the `C¹(I, ℝᴺ)` norm, stated universally over perturbed
solutions `u_{p,1}, u_{p,2} ∈ sobolevClosedBall d N ρ`. -/
theorem norm_add_sub_add_le_of_isPerturbedIntegralSolution (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    {u_p₁ u_p₂ : SobolevH2Vec d N}
    (hb₁ : u_p₁ ∈ sobolevClosedBall d N ρ) (hb₂ : u_p₂ ∈ sobolevClosedBall d N ρ)
    (hsol₁ : IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g₁ u_p₁)
    (hsol₂ : IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g₂ u_p₂) :
    ‖(u₀ + u_p₁) - (u₀ + u_p₂)‖ ≤
      contractionSigma hd T K u₀ M / (2 * M * (1 - contractionSigma hd T K u₀ M)) *
        (‖u₀‖ + 1) * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) := by
  rw [add_sub_add_left_eq_sub,
    contractionSigma_div_two_mul_one_sub_mul hd T K u₀ hg₁.bound_pos.ne']
  exact norm_sub_le_div_one_sub_contractionSigma hd hT hg₁ hg₂ hρ hrub hb₁ hb₂ hsol₁ hsol₂

/-- `H²(ℝᵈ, ℝᴺ)` Lipschitz stability of `perturbedFixedPoint` with respect to the nonlinearity `g`
in the `(σ / (2 M (1 - σ))) (‖u₀‖ + 1)` normalization. -/
theorem norm_perturbedFixedPoint_sub_le (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ‖perturbedFixedPoint hd hT hg₁ hρ hrub - perturbedFixedPoint hd hT hg₂ hρ hrub‖ ≤
      contractionSigma hd T K u₀ M / (2 * M * (1 - contractionSigma hd T K u₀ M)) *
        (‖u₀‖ + 1) * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) := by
  rw [contractionSigma_div_two_mul_one_sub_mul hd T K u₀ hg₁.bound_pos.ne']
  exact norm_perturbedFixedPoint_sub_le_div_one_sub hd hT hg₁ hg₂ hρ hrub

/-- `H²(ℝᵈ, ℝᴺ)` Lipschitz continuity of the canonical cumulative solution `cumulativeSolution`
with respect to the nonlinearity `g` in the `C¹(I, ℝᴺ)` norm. -/
theorem norm_cumulativeSolution_sub_le (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ‖cumulativeSolution hd hT hg₁ hρ hrub - cumulativeSolution hd hT hg₂ hρ hrub‖ ≤
      contractionSigma hd T K u₀ M / (2 * M * (1 - contractionSigma hd T K u₀ M)) *
        (‖u₀‖ + 1) * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂) := by
  rw [cumulativeSolution_def, cumulativeSolution_def]
  exact norm_add_sub_add_le_of_isPerturbedIntegralSolution hd hT hg₁ hg₂ hρ hrub
    (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₁ hρ hrub)
    (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₂ hρ hrub)
    (isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg₁ hρ hrub)
    (isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg₂ hρ hrub)

/-- `perturbedFixedPoint` depends only on the restriction of the nonlinearity `g` to
`targetBallI hd u₀`. -/
theorem perturbedFixedPoint_congr_eqOn (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (h : Set.EqOn g₁ g₂ (targetBallI hd u₀)) :
    perturbedFixedPoint hd hT hg₁ hρ hrub = perturbedFixedPoint hd hT hg₂ hρ hrub := by
  have hmem := perturbedFixedPoint_mem_sobolevClosedBall hd hT hg₁ hρ hrub
  refine (eq_perturbedFixedPoint_iff hd hT hg₂ hρ hrub).mpr
    ⟨hmem, isPerturbedIntegralSolution_iff.mpr
      ⟨memLp_comp_sobolevVecEval hd hg₂.contDiffOn hg₂.apply_zero hρ hmem, ?_⟩⟩
  rw [← quadraticAuxMap_congr_eqOn hd T K hT.memLaplacianL1 u₀ h hρ hmem]
  exact quadraticAuxMap_perturbedFixedPoint hd hT hg₁ hρ hrub

/-- `cumulativeSolution` depends only on the restriction of the nonlinearity `g` to
`targetBallI hd u₀`. -/
theorem cumulativeSolution_congr_eqOn (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (h : Set.EqOn g₁ g₂ (targetBallI hd u₀)) :
    cumulativeSolution hd hT hg₁ hρ hrub = cumulativeSolution hd hT hg₂ hρ hrub := by
  rw [cumulativeSolution_def, cumulativeSolution_def,
    perturbedFixedPoint_congr_eqOn hd hT hg₁ hg₂ hρ hrub h]

/-- Uniform pointwise `ℝᴺ` stability bound across `x ∈ ℝᵈ` for the continuous representatives of
`cumulativeSolution` associated with two admissible nonlinearities `g₁, g₂`. -/
theorem norm_sobolevVecEval_cumulativeSolution_sub_le (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg₁ : IsAdmissibleNonlinearity hd u₀ M g₁)
    (hg₂ : IsAdmissibleNonlinearity hd u₀ M g₂)
    (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevVecEval hd (cumulativeSolution hd hT hg₁ hρ hrub) x -
        sobolevVecEval hd (cumulativeSolution hd hT hg₂ hρ hrub) x‖ ≤
      sobolevConstCe hd *
        (contractionSigma hd T K u₀ M / (2 * M * (1 - contractionSigma hd T K u₀ M)) *
          (‖u₀‖ + 1) * c1BallVecNorm (targetBallI hd u₀) (g₁ - g₂)) := by
  rw [← sobolevVecEval_sub]
  exact (norm_sobolevVecEval_le hd _ x).trans
    (mul_le_mul_of_nonneg_left (norm_cumulativeSolution_sub_le hd hT hg₁ hg₂ hρ hrub)
      (sobolevConstCe_nonneg hd))

end CumulativeSolutionContinuity

end Papers.arxiv_2506_15069
