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

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2506_15069.Nonlinearity

/-!
# Quadratic Integral Systems in Dimensions Two and Three: Perturbed Existence and Uniqueness

Establishes forward invariance and strict Banach contractivity of the auxiliary operator
`quadraticAuxMap` on the closed Sobolev ball `sobolevClosedBall`, constructs the unique perturbed
fixed-point solution in `H²(ℝᵈ, ℝᴺ)` (`d = 2, 3`), and derives the resulting nontrivial cumulative
solution of the full quadratic integral system for Vitali Vougalter,
*On the solvability of some systems of quadratic integral equations in dimensions two and three*
(`arXiv:2506.15069v1`, `int23sf.tex`).

## Main declarations

* Strict positivity of the ball radius from the smallness condition:
  `rho_pos_of_rub`.
* Self-map component, kernel-convolution, and ball forward-invariance estimates:
  `norm_quadraticAuxMap_apply_le_mul`, `norm_op_add_le_of_mem_sobolevClosedBall`,
  `norm_toLp_kernelConvCLM_nemytskii_le`, `norm_laplacianCLM_kernelConvCLM_nemytskii_le`,
  `norm_kernelConvCLM_nemytskii_le`, `norm_kernelConvCLM_nemytskii_add_le`,
  `norm_quadraticAuxMap_apply_le`, `norm_quadraticAuxMap_le`,
  `mapsTo_quadraticAuxMap_sobolevClosedBall`.
* Algebraic difference decomposition and Lipschitz contraction estimates on `B_ρ`:
  `quadraticAuxMap_apply_sub`, `norm_quadraticAuxMap_apply_sub_le_add`, `norm_op_sub_le`,
  `norm_kernelConvCLM_nemytskii_sub_le`, `norm_kernelConvCLM_nemytskii_add_sub_le`,
  `norm_quadraticAuxMap_apply_sub_le`, `norm_quadraticAuxMap_sub_le`,
  `norm_quadraticAuxMap_sub_le_of_isAdmissibleNonlinearity`.
* Strict contraction, canonical perturbed fixed point, unique perturbative solvability, and
  nontrivial cumulative solution:
  `contractingWith_quadraticAuxMap`, `perturbedFixedPoint`,
  `perturbedFixedPoint_mem_sobolevClosedBall`, `norm_perturbedFixedPoint_le`,
  `isFixedPt_perturbedFixedPoint`, `quadraticAuxMap_perturbedFixedPoint`,
  `isPerturbedIntegralSolution_perturbedFixedPoint`, `sobolevVecEval_perturbedFixedPoint_eq`,
  `eq_perturbedFixedPoint_iff`, `tendsto_iterate_quadraticAuxMap_perturbedFixedPoint`,
  `existsUnique_perturbedIntegralSolution_in_ball`,
  `existsUnique_pointwise_perturbedSolution_in_ball`, `cumulativeSolution`,
  `sobolevVecEval_cumulativeSolution_mem_targetBallI`,
  `isQuadraticIntegralSolution_cumulativeSolution`, `sobolevVecEval_cumulativeSolution_eq`,
  `cumulativeSolution_ne_zero`, `exists_sobolevVecEval_cumulativeSolution_ne_zero`.

## Source correspondence

* `int23sf.tex` (Section 1, lines 305–332; Section 2,
  lines 369–614):
  * `\label{rub}` (Eq. 1.24): `rho_pos_of_rub`.
  * Theorem 1.3 (existence, strict contractivity, and uniqueness of the perturbed solution in
    `B_ρ`): `mapsTo_quadraticAuxMap_sobolevClosedBall`, `contractingWith_quadraticAuxMap`,
    `perturbedFixedPoint`, `perturbedFixedPoint_mem_sobolevClosedBall`,
    `isFixedPt_perturbedFixedPoint`, `isPerturbedIntegralSolution_perturbedFixedPoint`,
    `eq_perturbedFixedPoint_iff`, `tendsto_iterate_quadraticAuxMap_perturbedFixedPoint`,
    `existsUnique_perturbedIntegralSolution_in_ball`,
    `existsUnique_pointwise_perturbedSolution_in_ball`.
  * Post-Theorem 1.3 cumulative solution and nontriviality remark (`\label{p}`,
    lines 319–322 and 612): `cumulativeSolution`,
    `isQuadraticIntegralSolution_cumulativeSolution`, `sobolevVecEval_cumulativeSolution_eq`,
    `cumulativeSolution_ne_zero`, `exists_sobolevVecEval_cumulativeSolution_ne_zero`.
  * `\label{auxub}` (Eq. 2.1): `norm_quadraticAuxMap_apply_le_mul`.
  * `\label{tov}`, `\label{tu0v2h1}` (Eqs. 2.2, 2.20):
    `norm_op_add_le_of_mem_sobolevClosedBall`.
  * `\label{kgvl2ub}`, `\label{kgv1intl2h1}`
    (Eqs. 2.3, 2.4, 2.5, 2.18): `norm_toLp_kernelConvCLM_nemytskii_le`,
    `norm_laplacianCLM_kernelConvCLM_nemytskii_le`, `norm_kernelConvCLM_nemytskii_le`,
    `norm_kernelConvCLM_nemytskii_add_le`.
  * `\label{ur}`, `\label{urvf}` (Eqs. 2.11, 2.12):
    `norm_quadraticAuxMap_apply_le`, `norm_quadraticAuxMap_le`.
  * `\label{u1mu2}`, `\label{u1mu2hin}` (Eqs. 2.15, 2.16):
    `quadraticAuxMap_apply_sub`, `norm_quadraticAuxMap_apply_sub_le_add`.
  * `\label{tv1mtv2}` (Eq. 2.17): `norm_op_sub_le`.
  * `\label{catv12km}` (Eq. 2.19): `norm_quadraticAuxMap_apply_sub_le`.
  * `\label{kgu0v12l2h1}` (Eq. 2.21): `norm_kernelConvCLM_nemytskii_sub_le`,
    `norm_kernelConvCLM_nemytskii_add_sub_le`.
  * `\label{u12v12h1}`, `\label{tgv12}` (Eqs. 2.25, 2.26):
    `norm_quadraticAuxMap_sub_le`, `norm_quadraticAuxMap_sub_le_of_isAdmissibleNonlinearity`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_15069

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff NNReal Topology

/-! ### 1. Ball-Radius Positivity and Auxiliary Self-Map Bounds -/

section SelfMapBounds

variable {d N : ℕ}

private lemma nonneg_of_mem_c1BallDM (hd : d = 2 ∨ d = 3) {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) : 0 ≤ M := by
  obtain ⟨hg_diff, hg_le⟩ := mem_c1BallDM_iff.mp hg
  exact (c1BallVecNorm_nonneg (nonempty_targetBallI hd u₀) (isCompact_targetBallI hd u₀)
    (uniqueDiffOn_targetBallI hd u₀) hg_diff).trans hg_le

/-- Strict positivity `0 < ρ` deduced directly from the smallness bound
`c_a M (‖u₀‖ + 1)² Q ≤ ρ / 2` under admissible kernel-operator data and an admissible
nonlinearity. -/
theorem rho_pos_of_rub (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M ρ : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    0 < ρ := by
  have hsq : 0 < (‖u₀‖ + 1) ^ 2 := sq_pos_of_pos (by linarith [norm_nonneg u₀])
  have hlhs : 0 < sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K :=
    mul_pos (mul_pos (mul_pos (sobolevConstCa_pos hd) hg.bound_pos) hsq)
      hT.kernelOperatorConstQ_pos
  linarith

/-- Componentwise Sobolev algebra bound on `quadraticAuxMap`:
`‖(t_g v)_m‖_{H²(ℝᵈ)} ≤ c_a ‖T_m (u_{0,m} + v_m)‖_{H²(ℝᵈ)} ‖K_m ⋆ g_m(u₀ + v)‖_{H²(ℝᵈ)}`. -/
theorem norm_quadraticAuxMap_apply_le_mul (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g v m‖ ≤
      sobolevConstCa hd * ‖T m (u₀ m + v m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)‖ := by
  rw [quadraticAuxMap_apply]
  exact norm_sobolevH2Mul_le hd _ _

/-- Operator bound `‖T_m (u_{0,m} + v_m)‖ ≤ ‖T_m‖ (‖u₀‖ + 1)` for `v ∈ sobolevClosedBall d N ρ`
with `ρ ≤ 1`. -/
theorem norm_op_add_le_of_mem_sobolevClosedBall
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (u₀ : SobolevH2Vec d N) {ρ : ℝ} (hρ : ρ ≤ 1)
    {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖T m (u₀ m + v m)‖ ≤ ‖T m‖ * (‖u₀‖ + 1) :=
  ((T m).le_opNorm (u₀ m + v m)).trans
    (mul_le_mul_of_nonneg_left (norm_apply_add_le_norm_add_one u₀ hρ hv m) (norm_nonneg (T m)))

/-- Young `L²(ℝᵈ)` bound on the kernel convolution of `nemytskiiComponentL2 hd g (u₀ + v) m`:
`‖(K_m ⋆ g_m(u₀ + v)).toLp‖_{L²(ℝᵈ)} ≤ (∫ |K_m|) ‖g_m(u₀ + v)‖_{L²(ℝᵈ)}`. -/
theorem norm_toLp_kernelConvCLM_nemytskii_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖(RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)).toLp‖ ≤
      (∫ x, |K m x|) * ‖nemytskiiComponentL2 hd g (u₀ + v) m‖ := by
  rw [RealFracSobolev.toLp_kernelConvCLM]
  exact norm_convolutionLp_two_le (K m) (nemytskiiComponentL2 hd g (u₀ + v) m)

/-- Weak-Laplacian `L²(ℝᵈ)` bound on the kernel convolution of
`nemytskiiComponentL2 hd g (u₀ + v) m`:
`‖Δ (K_m ⋆ g_m(u₀ + v))‖_{L²(ℝᵈ)} ≤ ‖weakLaplacianL1 (K_m)‖_{L¹(ℝᵈ)} ‖g_m(u₀ + v)‖_{L²(ℝᵈ)}`. -/
theorem norm_laplacianCLM_kernelConvCLM_nemytskii_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖RealFracSobolev.laplacianCLM
        (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m))‖ ≤
      ‖weakLaplacianL1 (K m)‖ * ‖nemytskiiComponentL2 hd g (u₀ + v) m‖ :=
  norm_laplacianCLM_kernelConvH2_le (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)

/-- Combined `H²(ℝᵈ)` norm bound on the kernel convolution of
`nemytskiiComponentL2 hd g (u₀ + v) m`:
`‖K_m ⋆ g_m(u₀ + v)‖_{H²(ℝᵈ)} ≤ ‖K_m‖_{W̃^{2,1}(ℝᵈ)} ‖g_m(u₀ + v)‖_{L²(ℝᵈ)}`. -/
theorem norm_kernelConvCLM_nemytskii_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v : SobolevH2Vec d N) (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)‖ ≤
      laplacianL1Norm (K m) * ‖nemytskiiComponentL2 hd g (u₀ + v) m‖ :=
  norm_kernelConvH2_le (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)

/-- Explicit `H²(ℝᵈ)` bound `‖K_m ⋆ g_m(u₀ + v)‖ ≤ ‖K_m‖_{W̃^{2,1}(ℝᵈ)} (M (‖u₀‖ + 1))` for
`g ∈ c1BallDM (targetBallI hd u₀) M` with `g(0) = 0` and `v ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`). -/
theorem norm_kernelConvCLM_nemytskii_add_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)‖ ≤
      laplacianL1Norm (K m) * (M * (‖u₀‖ + 1)) :=
  (norm_kernelConvCLM_nemytskii_le hd hK u₀ g v m).trans
    (mul_le_mul_of_nonneg_left
      (norm_nemytskiiComponentL2_add_le_of_mem_c1BallDM hd hg hg0 hρ hv m)
      (laplacianL1Norm_nonneg (K m)))

/-- Componentwise `H²(ℝᵈ)` bound on `quadraticAuxMap`: for `g ∈ c1BallDM (targetBallI hd u₀) M`
with `g(0) = 0` and `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`),
`‖(t_g v)_m‖ ≤ c_a M (‖u₀‖ + 1)² ‖T_m‖ ‖K_m‖_{W̃^{2,1}(ℝᵈ)}`. -/
theorem norm_quadraticAuxMap_apply_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ)
    (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g v m‖ ≤
      sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * ‖T m‖ * laplacianL1Norm (K m) := by
  have h1 := norm_op_add_le_of_mem_sobolevClosedBall T u₀ hρ hv m
  have h2 := norm_kernelConvCLM_nemytskii_add_le hd hK hg hg0 hρ hv m
  have hprod :
      ‖T m (u₀ m + v m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)‖ ≤
      (‖T m‖ * (‖u₀‖ + 1)) * (laplacianL1Norm (K m) * (M * (‖u₀‖ + 1))) :=
    mul_le_mul h1 h2 (norm_nonneg _)
      (mul_nonneg (norm_nonneg (T m)) (by linarith [norm_nonneg u₀]))
  calc ‖quadraticAuxMap hd T K hK u₀ g v m‖
      ≤ sobolevConstCa hd * (‖T m (u₀ m + v m)‖ *
          ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v) m)‖) := by
        rw [← mul_assoc]
        exact norm_quadraticAuxMap_apply_le_mul hd T hK u₀ g v m
    _ ≤ sobolevConstCa hd *
          ((‖T m‖ * (‖u₀‖ + 1)) * (laplacianL1Norm (K m) * (M * (‖u₀‖ + 1)))) :=
        mul_le_mul_of_nonneg_left hprod (sobolevConstCa_nonneg hd)
    _ = sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * ‖T m‖ * laplacianL1Norm (K m) := by ring

/-- Vector `H²(ℝᵈ, ℝᴺ)` norm bound on `quadraticAuxMap`: for `g ∈ c1BallDM (targetBallI hd u₀) M`
with `g(0) = 0` and `v ∈ sobolevClosedBall d N ρ` (`ρ ≤ 1`),
`‖t_g v‖ ≤ c_a M (‖u₀‖ + 1)² Q`. -/
theorem norm_quadraticAuxMap_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v : SobolevH2Vec d N} (hv : v ∈ sobolevClosedBall d N ρ) :
    ‖quadraticAuxMap hd T K hK u₀ g v‖ ≤
      sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K :=
  norm_sobolevH2Vec_le_mul_kernelOperatorConstQ
    (mul_nonneg (mul_nonneg (sobolevConstCa_nonneg hd) (nonneg_of_mem_c1BallDM hd hg))
      (sq_nonneg (‖u₀‖ + 1)))
    fun m ↦ norm_quadraticAuxMap_apply_le hd T hK hg hg0 hρ hv m

/-- Forward invariance `Set.MapsTo` of `quadraticAuxMap` on `sobolevClosedBall d N ρ` under
admissible data, `ρ ≤ 1`, and `c_a M (‖u₀‖ + 1)² Q ≤ ρ / 2`. -/
theorem mapsTo_quadraticAuxMap_sobolevClosedBall (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    Set.MapsTo (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
      (sobolevClosedBall d N ρ) (sobolevClosedBall d N ρ) := by
  have hρ_pos : 0 < ρ := rho_pos_of_rub hd hT hg hrub
  intro v hv
  rw [mem_sobolevClosedBall_iff]
  have hle :=
    norm_quadraticAuxMap_le hd T hT.memLaplacianL1 hg.mem_c1BallDM hg.apply_zero hρ hv
  linarith

end SelfMapBounds

/-! ### 2. Difference Decomposition and Contraction Estimates on `B_ρ` -/

section ContractionBounds

variable {d N : ℕ}

/-- Componentwise algebraic difference identity for `quadraticAuxMap` in `SobolevH2 d`, splitting
`(t_g v₁)_m - (t_g v₂)_m` into `[T_m v_{1,m} - T_m v_{2,m}] · (K_m ⋆ g_m(u₀ + v₁))` plus
`[T_m (u_{0,m} + v_{2,m})] · (K_m ⋆ (g_m(u₀ + v₁) - g_m(u₀ + v₂)))`. -/
theorem quadraticAuxMap_apply_sub (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v₁ v₂ : SobolevH2Vec d N) (m : Fin N) :
    quadraticAuxMap hd T K hK u₀ g v₁ m - quadraticAuxMap hd T K hK u₀ g v₂ m =
      sobolevH2Mul hd (T m (v₁ m) - T m (v₂ m))
          (RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v₁) m)) +
        sobolevH2Mul hd (T m (u₀ m + v₂ m))
          (RealFracSobolev.kernelConvCLM (hK m)
            (nemytskiiComponentL2 hd g (u₀ + v₁) m -
              nemytskiiComponentL2 hd g (u₀ + v₂) m)) := by
  have hT_sub : T m (u₀ m + v₁ m) - T m (u₀ m + v₂ m) = T m (v₁ m) - T m (v₂ m) := by
    rw [map_add, map_add, add_sub_add_left_eq_sub]
  rw [quadraticAuxMap_apply, quadraticAuxMap_apply, ← hT_sub, map_sub, sobolevH2Mul_sub_left,
    sobolevH2Mul_sub_right, sub_add_sub_cancel]

/-- Componentwise `H²(ℝᵈ)` norm bound on `(t_g v₁)_m - (t_g v₂)_m` via the triangle inequality
and Sobolev Banach-algebra submultiplicativity. -/
theorem norm_quadraticAuxMap_apply_sub_le_add (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v₁ v₂ : SobolevH2Vec d N) (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g v₁ m - quadraticAuxMap hd T K hK u₀ g v₂ m‖ ≤
      sobolevConstCa hd * ‖T m (v₁ m) - T m (v₂ m)‖ *
          ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v₁) m)‖ +
        sobolevConstCa hd * ‖T m (u₀ m + v₂ m)‖ *
          ‖RealFracSobolev.kernelConvCLM (hK m)
            (nemytskiiComponentL2 hd g (u₀ + v₁) m -
              nemytskiiComponentL2 hd g (u₀ + v₂) m)‖ := by
  rw [quadraticAuxMap_apply_sub]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sobolevH2Mul_le hd _ _) (norm_sobolevH2Mul_le hd _ _))

/-- Operator difference bound `‖T_m v_{1,m} - T_m v_{2,m}‖ ≤ ‖T_m‖ ‖v₁ - v₂‖`. -/
theorem norm_op_sub_le (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    (v₁ v₂ : SobolevH2Vec d N) (m : Fin N) :
    ‖T m (v₁ m) - T m (v₂ m)‖ ≤ ‖T m‖ * ‖v₁ - v₂‖ := by
  rw [← map_sub]
  calc ‖T m (v₁ m - v₂ m)‖ ≤ ‖T m‖ * ‖(v₁ - v₂) m‖ := by
        rw [PiLp.sub_apply]
        exact (T m).le_opNorm _
    _ ≤ ‖T m‖ * ‖v₁ - v₂‖ :=
        mul_le_mul_of_nonneg_left (norm_apply_le_sobolevH2Vec (v₁ - v₂) m) (norm_nonneg (T m))

/-- `H²(ℝᵈ)` kernel-convolution bound on `g_m(u₀ + v₁) - g_m(u₀ + v₂)` in terms of its `L²(ℝᵈ)`
norm. -/
theorem norm_kernelConvCLM_nemytskii_sub_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    (u₀ : SobolevH2Vec d N) (g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (v₁ v₂ : SobolevH2Vec d N) (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m)
        (nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m)‖ ≤
      laplacianL1Norm (K m) *
        ‖nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m‖ :=
  norm_kernelConvH2_le (hK m) _

/-- `H²(ℝᵈ)` Lipschitz bound on `K_m ⋆ (g_m(u₀ + v₁) - g_m(u₀ + v₂))` for
`g ∈ c1BallDM (targetBallI hd u₀) M`, `g(0) = 0`, and `v₁, v₂ ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`). -/
theorem norm_kernelConvCLM_nemytskii_add_sub_le (hd : d = 2 ∨ d = 3)
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖RealFracSobolev.kernelConvCLM (hK m)
        (nemytskiiComponentL2 hd g (u₀ + v₁) m - nemytskiiComponentL2 hd g (u₀ + v₂) m)‖ ≤
      laplacianL1Norm (K m) * (M * ‖v₁ - v₂‖) :=
  (norm_kernelConvCLM_nemytskii_sub_le hd hK u₀ g v₁ v₂ m).trans
    (mul_le_mul_of_nonneg_left
      (norm_nemytskiiComponentL2_add_sub_le_of_mem_c1BallDM hd hg hg0 hρ hv₁ hv₂ m)
      (laplacianL1Norm_nonneg (K m)))

/-- Componentwise `H²(ℝᵈ)` Lipschitz estimate on `quadraticAuxMap`: for
`g ∈ c1BallDM (targetBallI hd u₀) M`, `g(0) = 0`, and `v₁, v₂ ∈ sobolevClosedBall d N ρ`
(`ρ ≤ 1`), `‖(t_g v₁)_m - (t_g v₂)_m‖ ≤ 2 c_a M (‖u₀‖ + 1) ‖v₁ - v₂‖ ‖T_m‖ ‖K_m‖_{W̃^{2,1}(ℝᵈ)}`. -/
theorem norm_quadraticAuxMap_apply_sub_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) (m : Fin N) :
    ‖quadraticAuxMap hd T K hK u₀ g v₁ m - quadraticAuxMap hd T K hK u₀ g v₂ m‖ ≤
      2 * sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ * ‖T m‖ * laplacianL1Norm (K m) := by
  have hterm1 :
      sobolevConstCa hd * ‖T m (v₁ m) - T m (v₂ m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v₁) m)‖ ≤
      sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ * ‖T m‖ * laplacianL1Norm (K m) := by
    calc sobolevConstCa hd * ‖T m (v₁ m) - T m (v₂ m)‖ *
          ‖RealFracSobolev.kernelConvCLM (hK m) (nemytskiiComponentL2 hd g (u₀ + v₁) m)‖
        ≤ sobolevConstCa hd *
            ((‖T m‖ * ‖v₁ - v₂‖) * (laplacianL1Norm (K m) * (M * (‖u₀‖ + 1)))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_op_sub_le T v₁ v₂ m)
              (norm_kernelConvCLM_nemytskii_add_le hd hK hg hg0 hρ hv₁ m)
              (norm_nonneg _) (mul_nonneg (norm_nonneg (T m)) (norm_nonneg (v₁ - v₂))))
            (sobolevConstCa_nonneg hd)
      _ = sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ * ‖T m‖ * laplacianL1Norm (K m) := by
          ring
  have hterm2 :
      sobolevConstCa hd * ‖T m (u₀ m + v₂ m)‖ *
        ‖RealFracSobolev.kernelConvCLM (hK m)
          (nemytskiiComponentL2 hd g (u₀ + v₁) m -
            nemytskiiComponentL2 hd g (u₀ + v₂) m)‖ ≤
      sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ * ‖T m‖ * laplacianL1Norm (K m) := by
    calc sobolevConstCa hd * ‖T m (u₀ m + v₂ m)‖ *
          ‖RealFracSobolev.kernelConvCLM (hK m)
            (nemytskiiComponentL2 hd g (u₀ + v₁) m -
              nemytskiiComponentL2 hd g (u₀ + v₂) m)‖
        ≤ sobolevConstCa hd *
            ((‖T m‖ * (‖u₀‖ + 1)) * (laplacianL1Norm (K m) * (M * ‖v₁ - v₂‖))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (norm_op_add_le_of_mem_sobolevClosedBall T u₀ hρ hv₂ m)
              (norm_kernelConvCLM_nemytskii_add_sub_le hd hK hg hg0 hρ hv₁ hv₂ m)
              (norm_nonneg _)
              (mul_nonneg (norm_nonneg (T m)) (by linarith [norm_nonneg u₀])))
            (sobolevConstCa_nonneg hd)
      _ = sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ * ‖T m‖ * laplacianL1Norm (K m) := by
          ring
  refine (norm_quadraticAuxMap_apply_sub_le_add hd T hK u₀ g v₁ v₂ m).trans ?_
  linarith

/-- Vector `H²(ℝᵈ, ℝᴺ)` Lipschitz contraction bound `‖t_g v₁ - t_g v₂‖ ≤ σ ‖v₁ - v₂‖` on
`sobolevClosedBall d N ρ` (`ρ ≤ 1`) for `g ∈ c1BallDM (targetBallI hd u₀) M` with `g(0) = 0`. -/
theorem norm_quadraticAuxMap_sub_le (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : g ∈ c1BallDM (targetBallI hd u₀) M) (hg0 : ∀ m : Fin N, g 0 m = 0)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) :
    ‖quadraticAuxMap hd T K hK u₀ g v₁ - quadraticAuxMap hd T K hK u₀ g v₂‖ ≤
      contractionSigma hd T K u₀ M * ‖v₁ - v₂‖ := by
  have hC : 0 ≤ 2 * sobolevConstCa hd * M * (‖u₀‖ + 1) * ‖v₁ - v₂‖ :=
    mul_nonneg
      (mul_nonneg
        (mul_nonneg (mul_nonneg zero_le_two (sobolevConstCa_nonneg hd))
          (nonneg_of_mem_c1BallDM hd hg))
        (by linarith [norm_nonneg u₀]))
      (norm_nonneg (v₁ - v₂))
  have hvec := norm_sobolevH2Vec_le_mul_kernelOperatorConstQ hC fun m ↦ by
    rw [PiLp.sub_apply]
    exact norm_quadraticAuxMap_apply_sub_le hd T hK hg hg0 hρ hv₁ hv₂ m
  refine hvec.trans_eq ?_
  rw [contractionSigma_def]
  ring

/-- Vector `H²(ℝᵈ, ℝᴺ)` Lipschitz contraction bound `‖t_g v₁ - t_g v₂‖ ≤ σ ‖v₁ - v₂‖` on
`sobolevClosedBall d N ρ` (`ρ ≤ 1`) for an admissible nonlinearity `g`. -/
theorem norm_quadraticAuxMap_sub_le_of_isAdmissibleNonlinearity (hd : d = 2 ∨ d = 3)
    (T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d))
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ m, MemLaplacianL1 (K m))
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hg : IsAdmissibleNonlinearity hd u₀ M g)
    {ρ : ℝ} (hρ : ρ ≤ 1) {v₁ v₂ : SobolevH2Vec d N}
    (hv₁ : v₁ ∈ sobolevClosedBall d N ρ) (hv₂ : v₂ ∈ sobolevClosedBall d N ρ) :
    ‖quadraticAuxMap hd T K hK u₀ g v₁ - quadraticAuxMap hd T K hK u₀ g v₂‖ ≤
      contractionSigma hd T K u₀ M * ‖v₁ - v₂‖ :=
  norm_quadraticAuxMap_sub_le hd T hK hg.mem_c1BallDM hg.apply_zero hρ hv₁ hv₂

end ContractionBounds

/-! ### 3. Banach Contraction, Perturbed Fixed Point, and Cumulative Solution -/

section FixedPointExistence

variable {d N : ℕ}

/-- Strict Banach contractivity of the restricted self-map `t_g : B_ρ → B_ρ` with contraction
factor `Real.toNNReal (contractionSigma hd T K u₀ M) < 1`. -/
theorem contractingWith_quadraticAuxMap (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ContractingWith (Real.toNNReal (contractionSigma hd T K u₀ M))
      ((mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub).restrict
        (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
        (sobolevClosedBall d N ρ) (sobolevClosedBall d N ρ)) := by
  have hσ_pos : 0 < contractionSigma hd T K u₀ M := contractionSigma_pos hd hg.bound_pos hT
  have hσ_lt : contractionSigma hd T K u₀ M < 1 :=
    contractionSigma_lt_one_of_le_half_rho hd hT hg.bound_pos hρ hrub
  refine ⟨Real.toNNReal_lt_one.mpr hσ_lt, LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hσ_pos.le, Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact norm_quadraticAuxMap_sub_le_of_isAdmissibleNonlinearity hd T hT.memLaplacianL1 hg hρ
    v₁.2 v₂.2

/-- Canonical unique fixed point `u_p ∈ sobolevClosedBall d N ρ` of `quadraticAuxMap` obtained by
the Banach contraction principle starting from `0 ∈ sobolevClosedBall d N ρ`. -/
def perturbedFixedPoint (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    SobolevH2Vec d N :=
  ContractingWith.efixedPoint'
    (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
    (isComplete_sobolevClosedBall d N ρ)
    (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
    (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
    0
    (zero_mem_sobolevClosedBall (rho_pos_of_rub hd hT hg hrub).le)
    (edist_ne_top 0 _)

/-- Definitional formula for `perturbedFixedPoint`. -/
theorem perturbedFixedPoint_def (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    perturbedFixedPoint hd hT hg hρ hrub =
      ContractingWith.efixedPoint'
        (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
        (isComplete_sobolevClosedBall d N ρ)
        (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
        (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
        0
        (zero_mem_sobolevClosedBall (rho_pos_of_rub hd hT hg hrub).le)
        (edist_ne_top 0 _) := by rfl

/-- The canonical fixed point `perturbedFixedPoint` belongs to `sobolevClosedBall d N ρ`. -/
theorem perturbedFixedPoint_mem_sobolevClosedBall (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    perturbedFixedPoint hd hT hg hρ hrub ∈ sobolevClosedBall d N ρ :=
  ContractingWith.efixedPoint_mem' (isComplete_sobolevClosedBall d N ρ)
    (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
    (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
    (zero_mem_sobolevClosedBall (rho_pos_of_rub hd hT hg hrub).le) (edist_ne_top 0 _)

/-- Norm bound `‖perturbedFixedPoint hd hT hg hρ hrub‖ ≤ ρ`. -/
theorem norm_perturbedFixedPoint_le (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ‖perturbedFixedPoint hd hT hg hρ hrub‖ ≤ ρ :=
  mem_sobolevClosedBall_iff.mp (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub)

/-- `perturbedFixedPoint` is a fixed point of `quadraticAuxMap`. -/
theorem isFixedPt_perturbedFixedPoint (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    IsFixedPt (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
      (perturbedFixedPoint hd hT hg hρ hrub) :=
  ContractingWith.efixedPoint_isFixedPt' (isComplete_sobolevClosedBall d N ρ)
    (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
    (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
    (zero_mem_sobolevClosedBall (rho_pos_of_rub hd hT hg hrub).le) (edist_ne_top 0 _)

/-- Fixed-point equation `t_g u_p = u_p` for `perturbedFixedPoint`. -/
theorem quadraticAuxMap_perturbedFixedPoint (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g (perturbedFixedPoint hd hT hg hρ hrub) =
      perturbedFixedPoint hd hT hg hρ hrub :=
  (isFixedPt_perturbedFixedPoint hd hT hg hρ hrub).eq

/-- `perturbedFixedPoint` solves the perturbative quadratic integral system
`IsPerturbedIntegralSolution`. -/
theorem isPerturbedIntegralSolution_perturbedFixedPoint (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g
      (perturbedFixedPoint hd hT hg hρ hrub) :=
  isPerturbedIntegralSolution_iff.mpr
    ⟨memLp_comp_sobolevVecEval hd hg.contDiffOn hg.apply_zero hρ
      (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub),
     quadraticAuxMap_perturbedFixedPoint hd hT hg hρ hrub⟩

/-- Pointwise everywhere perturbative integral equation on `ℝᵈ` satisfied by
`perturbedFixedPoint`. -/
theorem sobolevVecEval_perturbedFixedPoint_eq (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (m : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (perturbedFixedPoint hd hT hg hρ hrub) x m =
      sobolevH2Eval hd (T m (u₀ m + perturbedFixedPoint hd hT hg hρ hrub m)) x *
        ∫ y : EuclideanSpace ℝ (Fin d),
          K m (x - y) *
            g (sobolevVecEval hd (u₀ + perturbedFixedPoint hd hT hg hρ hrub) y) m :=
  (isPerturbedIntegralSolution_iff_pointwise hd T K hT.memLaplacianL1 u₀ hg.contDiffOn
    hg.apply_zero hρ (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub)).mp
    (isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg hρ hrub) m x

/-- Uniqueness characterization of `perturbedFixedPoint`: a vector function `u_p` equals
`perturbedFixedPoint` if and only if `u_p ∈ sobolevClosedBall d N ρ` and `u_p` solves
`IsPerturbedIntegralSolution`. -/
theorem eq_perturbedFixedPoint_iff (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    {u_p : SobolevH2Vec d N} :
    u_p = perturbedFixedPoint hd hT hg hρ hrub ↔
      u_p ∈ sobolevClosedBall d N ρ ∧
        IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g u_p := by
  constructor
  · rintro rfl
    exact ⟨perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub,
      isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg hρ hrub⟩
  · rintro ⟨hmem, hsol⟩
    let fB := (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub).restrict
      (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
      (sobolevClosedBall d N ρ) (sobolevClosedBall d N ρ)
    have hfp₁ : IsFixedPt fB ⟨u_p, hmem⟩ :=
      Subtype.ext hsol.fixedPt
    have hfp₂ : IsFixedPt fB
        ⟨perturbedFixedPoint hd hT hg hρ hrub,
          perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub⟩ :=
      Subtype.ext (quadraticAuxMap_perturbedFixedPoint hd hT hg hρ hrub)
    exact congrArg Subtype.val
      ((contractingWith_quadraticAuxMap hd hT hg hρ hrub).fixedPoint_unique' hfp₁ hfp₂)

/-- Banach Picard-iterate convergence `(t_g)^[n] v₀ → perturbedFixedPoint` in `SobolevH2Vec d N`
for every initial vector function `v₀ ∈ sobolevClosedBall d N ρ`. -/
theorem tendsto_iterate_quadraticAuxMap_perturbedFixedPoint (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    {v₀ : SobolevH2Vec d N} (hv₀ : v₀ ∈ sobolevClosedBall d N ρ) :
    Tendsto (fun n : ℕ ↦ (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)^[n] v₀)
      atTop (𝓝 (perturbedFixedPoint hd hT hg hρ hrub)) := by
  have hmem_efp :
      ContractingWith.efixedPoint'
        (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
        (isComplete_sobolevClosedBall d N ρ)
        (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
        (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
        v₀ hv₀ (edist_ne_top v₀ _) ∈ sobolevClosedBall d N ρ :=
    ContractingWith.efixedPoint_mem' (isComplete_sobolevClosedBall d N ρ)
      (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
      (contractingWith_quadraticAuxMap hd hT hg hρ hrub) hv₀ (edist_ne_top v₀ _)
  have heq :
      ContractingWith.efixedPoint'
        (quadraticAuxMap hd T K hT.memLaplacianL1 u₀ g)
        (isComplete_sobolevClosedBall d N ρ)
        (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
        (contractingWith_quadraticAuxMap hd hT hg hρ hrub)
        v₀ hv₀ (edist_ne_top v₀ _) =
      perturbedFixedPoint hd hT hg hρ hrub := by
    refine (eq_perturbedFixedPoint_iff hd hT hg hρ hrub).mpr ⟨hmem_efp, ?_⟩
    exact isPerturbedIntegralSolution_iff.mpr
      ⟨memLp_comp_sobolevVecEval hd hg.contDiffOn hg.apply_zero hρ hmem_efp,
       (ContractingWith.efixedPoint_isFixedPt' (isComplete_sobolevClosedBall d N ρ)
         (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
         (contractingWith_quadraticAuxMap hd hT hg hρ hrub) hv₀ (edist_ne_top v₀ _)).eq⟩
  rw [← heq]
  exact ContractingWith.tendsto_iterate_efixedPoint' (isComplete_sobolevClosedBall d N ρ)
    (mapsTo_quadraticAuxMap_sobolevClosedBall hd hT hg hρ hrub)
    (contractingWith_quadraticAuxMap hd hT hg hρ hrub) hv₀ (edist_ne_top v₀ _)

/-- Existence and uniqueness of a solution `u_p ∈ sobolevClosedBall d N ρ` to the perturbative
quadratic integral system `IsPerturbedIntegralSolution` in dimensions `d = 2` and `d = 3`. -/
theorem existsUnique_perturbedIntegralSolution_in_ball (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ∃! u_p : SobolevH2Vec d N, u_p ∈ sobolevClosedBall d N ρ ∧
      IsPerturbedIntegralSolution hd T K hT.memLaplacianL1 u₀ g u_p :=
  ⟨perturbedFixedPoint hd hT hg hρ hrub,
    (eq_perturbedFixedPoint_iff hd hT hg hρ hrub).mp rfl,
    fun _ h ↦ (eq_perturbedFixedPoint_iff hd hT hg hρ hrub).mpr h⟩

/-- Pointwise everywhere formulation of existence and uniqueness for the perturbative quadratic
integral system on `ℝᵈ` inside `sobolevClosedBall d N ρ` (`d = 2, 3`). -/
theorem existsUnique_pointwise_perturbedSolution_in_ball (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ∃! u_p : SobolevH2Vec d N, u_p ∈ sobolevClosedBall d N ρ ∧
      ∀ (m : Fin N) (x : EuclideanSpace ℝ (Fin d)),
        sobolevVecEval hd u_p x m = sobolevH2Eval hd (T m (u₀ m + u_p m)) x *
          ∫ y : EuclideanSpace ℝ (Fin d),
            K m (x - y) * g (sobolevVecEval hd (u₀ + u_p) y) m := by
  refine (existsUnique_congr fun u_p ↦ and_congr_right fun hup ↦ ?_).mp
    (existsUnique_perturbedIntegralSolution_in_ball hd hT hg hρ hrub)
  exact isPerturbedIntegralSolution_iff_pointwise hd T K hT.memLaplacianL1 u₀ hg.contDiffOn
    hg.apply_zero hρ hup

/-- Canonical cumulative solution `u = u₀ + u_p` in `SobolevH2Vec d N` associated with the unique
perturbed fixed point `u_p = perturbedFixedPoint hd hT hg hρ hrub`. -/
def cumulativeSolution (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    SobolevH2Vec d N :=
  u₀ + perturbedFixedPoint hd hT hg hρ hrub

/-- Definitional formula for `cumulativeSolution`. -/
theorem cumulativeSolution_def (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    cumulativeSolution hd hT hg hρ hrub = u₀ + perturbedFixedPoint hd hT hg hρ hrub := by rfl

/-- Pointwise target-ball containment `sobolevVecEval hd (cumulativeSolution ...) x ∈ targetBallI`
across all `x ∈ ℝᵈ`. -/
theorem sobolevVecEval_cumulativeSolution_mem_targetBallI (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (cumulativeSolution hd hT hg hρ hrub) x ∈ targetBallI hd u₀ := by
  rw [cumulativeSolution_def]
  exact sobolevVecEval_add_mem_targetBallI hd u₀ hρ
    (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub) x

/-- The cumulative vector function `u₀ + u_p` solves the full quadratic integral system
`IsQuadraticIntegralSolution`. -/
theorem isQuadraticIntegralSolution_cumulativeSolution (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    IsQuadraticIntegralSolution hd T K hT.memLaplacianL1 u₀ g
      (cumulativeSolution hd hT hg hρ hrub) := by
  rw [cumulativeSolution_def, isQuadraticIntegralSolution_add_iff_isPerturbedIntegralSolution]
  exact isPerturbedIntegralSolution_perturbedFixedPoint hd hT hg hρ hrub

/-- Pointwise everywhere quadratic integral equation on `ℝᵈ` satisfied by `cumulativeSolution`:
`u_m(x) = u_{0,m}(x) + [T_m u_m](x) ∫_{ℝᵈ} K_m(x - y) g_m(u(y)) dy`. -/
theorem sobolevVecEval_cumulativeSolution_eq (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2)
    (m : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    sobolevVecEval hd (cumulativeSolution hd hT hg hρ hrub) x m =
      sobolevVecEval hd u₀ x m +
        sobolevH2Eval hd (T m (cumulativeSolution hd hT hg hρ hrub m)) x *
          ∫ y : EuclideanSpace ℝ (Fin d),
            K m (x - y) *
              g (sobolevVecEval hd (cumulativeSolution hd hT hg hρ hrub) y) m := by
  have hsol := isQuadraticIntegralSolution_cumulativeSolution hd hT hg hρ hrub
  rw [cumulativeSolution_def] at hsol ⊢
  exact (isQuadraticIntegralSolution_add_iff_pointwise hd T K hT.memLaplacianL1 u₀ hg.contDiffOn
    hg.apply_zero hρ (perturbedFixedPoint_mem_sobolevClosedBall hd hT hg hρ hrub)).mp hsol m x

/-- Nontriviality `cumulativeSolution hd hT hg hρ hrub ≠ 0` in `SobolevH2Vec d N`. -/
theorem cumulativeSolution_ne_zero (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    cumulativeSolution hd hT hg hρ hrub ≠ 0 :=
  (isQuadraticIntegralSolution_cumulativeSolution hd hT hg hρ hrub).ne_zero hT.exists_u0_ne_zero

/-- Pointwise nontriviality of `cumulativeSolution`: its continuous representative is nonzero at
some point `x ∈ ℝᵈ`. -/
theorem exists_sobolevVecEval_cumulativeSolution_ne_zero (hd : d = 2 ∨ d = 3)
    {T : Fin N → (SobolevH2 d →L[ℝ] SobolevH2 d)}
    {K : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {u₀ : SobolevH2Vec d N} {M : ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {ρ : ℝ}
    (hT : IsAdmissibleKernelOperator K u₀ T)
    (hg : IsAdmissibleNonlinearity hd u₀ M g) (hρ : ρ ≤ 1)
    (hrub : sobolevConstCa hd * M * (‖u₀‖ + 1) ^ 2 * kernelOperatorConstQ T K ≤ ρ / 2) :
    ∃ x : EuclideanSpace ℝ (Fin d),
      sobolevVecEval hd (cumulativeSolution hd hT hg hρ hrub) x ≠ 0 :=
  (sobolevVec_ne_zero_iff_exists_sobolevVecEval_ne_zero hd _).mp
    (cumulativeSolution_ne_zero hd hT hg hρ hrub)

end FixedPointExistence

end Papers.arxiv_2506_15069
