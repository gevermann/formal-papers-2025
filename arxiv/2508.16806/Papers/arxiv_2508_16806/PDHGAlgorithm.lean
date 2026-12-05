module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xiyan Hu, Titus Parker, Connor Phillips, Yifa Yu, "Accelerating a Linear Programming Algorithm on
AMD GPUs", arXiv:2508.16806 (v1), https://arxiv.org/abs/2508.16806v1. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2508_16806.LPFormulation

/-!
# Primal-Dual Hybrid Gradient Algorithm, Step-Size Geometry, and Termination Criteria

Lean 4 formalization of Chapter 2, Sections 2.3, 2.3.1, 2.3.2 (`\label{sec:term}`,
`\eqref{term1}`–`\eqref{term3}`), and the weighted KKT residual metric of Section 2.4.2 from
Xiyan Hu, Titus Parker, Connor Phillips, and Yifa Yu,
*Accelerating a Linear Programming Algorithm on AMD GPUs* (`arXiv:2508.16806v1`,
`chapter2.tex`).

## Main declarations

- **LP PDHG iteration (§2.3)**: `lpPdhgStep`, `lpPdhgSeq`,
  `lpPdhgStep_mem_box`, `lpPdhgStep_eq_self_iff_isPrimalDualOptimal`, and
  `lpPdhgStepPlusSign` (recording the printed `+K` sign formula for counterexample verification).
- **Step-size re-parameterization, omega norm, and power iteration (§2.3.1)**: `tauOf`,
  `sigmaOf`, `tauOfNNReal`, `sigmaOfNNReal`,
  `tauOf_mul_sigmaOf`, `tauOf_mul_sigmaOf_mul_sq_lt_one_iff`,
  `tauOf_mul_sigmaOf_mul_sq_lt_one_iff_lt_inv`, `omegaNorm`, `omegaNorm_sq`,
  `omegaNorm_eq_zero_iff`, `omegaNorm_smul`, `omegaNorm_add_le`, `powerIterStep`,
  `powerIterStep_smul_of_pos`, `iterate_powerIterStep_eq_unit_of_pos`, `spectralNormEstimate`,
  `spectralNormEstimate_eq_unnormalized_of_pos`, `spectralNormEstimate_allOnes_eq`,
  `spectralNormEstimate_le_opNorm`, `spectralNormEstimate_mono`.
- **Termination criteria and KKT error (§2.3.2 `\label{sec:term}`, §2.4.2 `\label{sec:restart}`)**:
  `dualConeLower`, `dualConeUpper`, `dualMultiplierProj`, `primalInfeasVec`, `primalResidualSq`,
  `primalResidualNorm`, `dualResidualVec`, `dualityGapResidual`, `SatisfiesRelativeKKT`,
  `kktError`, `kktError_eq_zero_iff_isPrimalDualOptimal`,
  `satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal`,
  `satisfiesRelativeKKT_of_isPrimalDualOptimal`.
- **Two-dimensional witnesses and sign counterexample**: `fin2MixedLP_opNorm_sq_le_six`,
  `fin2_lpPdhgStep_fixed_witness`, `fin2MixedLP_plusSignStep_not_fixed`,
  `exists_fin2_kktError_zero_outside_box`, `exists_fin2_kktError_zero_outside_primalBox`.

## Source correspondence

Anchored to `arXiv:2508.16806v1` (`chapter2.tex`):
- **§2.3**: `lpPdhgStep`, `lpPdhgSeq`,
  `lpPdhgStep_mem_box`, `lpPdhgStep_eq_self_iff_isPrimalDualOptimal`, `lpPdhgStepPlusSign`.
- **§2.3.1**: `tauOf`, `sigmaOf`, `tauOfNNReal`, `sigmaOfNNReal`,
  `tauOf_mul_sigmaOf_mul_sq_lt_one_iff`, `omegaNorm`, `omegaNorm_add_le`, `powerIterStep`,
  `powerIterStep_smul_of_pos`, `iterate_powerIterStep_eq_unit_of_pos`, `spectralNormEstimate`,
  `spectralNormEstimate_eq_unnormalized_of_pos`, `spectralNormEstimate_allOnes_eq`,
  `spectralNormEstimate_le_opNorm`, `spectralNormEstimate_mono`.
- **§2.3.2 & §2.4.2 (`\label{sec:term}`, `\eqref{term1}`–`\eqref{term3}`)**:
  `dualMultiplierProj`, `primalInfeasVec`, `primalResidualSq`, `primalResidualNorm`,
  `dualResidualVec`, `dualityGapResidual`, `SatisfiesRelativeKKT`, `kktError`,
  `kktError_eq_zero_iff_isPrimalDualOptimal`,
  `satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal`,
  `satisfiesRelativeKKT_of_isPrimalDualOptimal`.

## Implementation notes

- In `powerIterStep` and `spectralNormEstimate`, zero vectors map to `0`
  and the initial vector `b₀` is unit-normalized before iteration so `spectralNormEstimate K 0 b₀`
  is bounded by `‖K‖` for arbitrary `b₀`; for `1 ≤ N`, `iterate_powerIterStep_eq_unit_of_pos`,
  `spectralNormEstimate_eq_unnormalized_of_pos`, and `spectralNormEstimate_allOnes_eq` show exact
  agreement with unnormalized power iteration from `b₀` and from the all-ones vector.

## Formalization notes

- **§2.3, Algorithm 1 (`\label{alg:PDHG_alg}`, `chapter2.tex` lines 94–96)**: With `K = (G; A)` as
  defined in §2.2 line 53, Algorithm 1 prints `x^{t+1} ← proj_X(x^n - τ(c + Kᵀ y^n))` and
  `y^{t+1} ← proj_Y(y^n + σ(q + K x̄^{n+1}))`, whereas §2.4.4 Algorithm 5 and Appendices C–D
  derive `c - K'ᵀ y^n` and `q - K' x̄^{n+1}` for `K' = (G; A)` (`K = -K'`). Theorem
  `fin2MixedLP_plusSignStep_not_fixed` shows on `fin2MixedLP` at `τ = σ = 1/4` (`τ σ ‖K'‖² < 1`)
  that the unique optimal primal-dual pair is not a fixed point of `lpPdhgStepPlusSign`, while
  `lpPdhgStep_eq_self_iff_isPrimalDualOptimal` proves exact fixed-point optimality for `lpPdhgStep`.
- **§2.3.2 (`\label{sec:term}`, `chapter2.tex` line 135)**: The text states that the relative
  KKT residuals vanish if and only if `(x, y)` is an optimal primal-dual solution, whereas box
  membership `(x, y) ∈ P.primalBox × P.dualBox` is also required
  (`kktError_eq_zero_iff_isPrimalDualOptimal`,
  `satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal`), as witnessed by
  `exists_fin2_kktError_zero_outside_box` and `exists_fin2_kktError_zero_outside_primalBox`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2508_16806

/-! ### Section 2.3: LP PDHG Iteration, Box Membership, and Fixed Points -/

section LPPDHG

variable {m₁ m₂ n : ℕ}

/-- Single extrapolated LP PDHG step with `K' = P.stackedMatrix`:
`x⁺ = proj_X (z.1 - τ • (c - K'ᵀ z.2))`, `xBar = x⁺ + θ • (x⁺ - z.1)`,
`y⁺ = proj_Y (z.2 + σ • (q - K' xBar))`. -/
def lpPdhgStep (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  let K' := matrixToEuclideanCLM P.stackedMatrix
  let xPlus := BoxProjection.extendedEuclideanBoxProj P.l P.u
    (z.1 - (τ : ℝ) • (P.c - K'.adjoint z.2))
  let xBar := xPlus + θ • (xPlus - z.1)
  let yPlus := BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
    (z.2 + (σ : ℝ) • (P.rhs - K' xBar))
  (xPlus, yPlus)

theorem lpPdhgStep_def (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpPdhgStep P τ σ θ z =
      (BoxProjection.extendedEuclideanBoxProj P.l P.u
          (z.1 - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint z.2)),
        BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
          (z.2 + (σ : ℝ) • (P.rhs - matrixToEuclideanCLM P.stackedMatrix
            (BoxProjection.extendedEuclideanBoxProj P.l P.u
              (z.1 - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint z.2)) +
              θ • (BoxProjection.extendedEuclideanBoxProj P.l P.u
                (z.1 - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint z.2)) -
                z.1))))) := rfl

@[simp, grind =] theorem lpPdhgStep_fst (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (lpPdhgStep P τ σ θ z).1 = BoxProjection.extendedEuclideanBoxProj P.l P.u
      (z.1 - (τ : ℝ) • (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint z.2)) := rfl

@[simp, grind =] theorem lpPdhgStep_snd (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (lpPdhgStep P τ σ θ z).2 =
      BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
        (z.2 + (σ : ℝ) • (P.rhs - matrixToEuclideanCLM P.stackedMatrix
          ((lpPdhgStep P τ σ θ z).1 + θ • ((lpPdhgStep P τ σ θ z).1 - z.1)))) := rfl

/-- Variant LP PDHG step with `+K'ᵀ y` and `+K' xBar` (`c + K'ᵀ y` and `q + K' xBar` for
`K' = P.stackedMatrix`), contrasting with the saddle-point coupling sign in `lpPdhgStep`. -/
def lpPdhgStepPlusSign (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  let K' := matrixToEuclideanCLM P.stackedMatrix
  let xPlus := BoxProjection.extendedEuclideanBoxProj P.l P.u
    (z.1 - (τ : ℝ) • (P.c + K'.adjoint z.2))
  let xBar := xPlus + θ • (xPlus - z.1)
  let yPlus := BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
    (z.2 + (σ : ℝ) • (P.rhs + K' xBar))
  (xPlus, yPlus)

/-- Iterate sequence generated by `lpPdhgStep` from initial iterate `z₀`. -/
def lpPdhgSeq (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) :=
  (lpPdhgStep P τ σ θ)^[k] z₀

theorem lpPdhgSeq_def (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) :
    lpPdhgSeq P τ σ θ z₀ k = (lpPdhgStep P τ σ θ)^[k] z₀ := rfl

@[simp, grind =] theorem lpPdhgSeq_zero (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpPdhgSeq P τ σ θ z₀ 0 = z₀ := rfl

@[simp, grind =] theorem lpPdhgSeq_succ (P : GeneralLP m₁ m₂ n) (τ σ : ℝ≥0) (θ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (k : ℕ) :
    lpPdhgSeq P τ σ θ z₀ (k + 1) = lpPdhgStep P τ σ θ (lpPdhgSeq P τ σ θ z₀ k) :=
  Function.iterate_succ_apply' (lpPdhgStep P τ σ θ) k z₀

/-- Box membership invariance for one step of `lpPdhgStep`. -/
theorem lpPdhgStep_mem_box {P : GeneralLP m₁ m₂ n} (hBox : BoxProjection.IsExtendedBox P.l P.u)
    (τ σ : ℝ≥0) (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    (lpPdhgStep P τ σ θ z).1 ∈ P.primalBox ∧ (lpPdhgStep P τ σ θ z).2 ∈ P.dualBox :=
  ⟨by rw [lpPdhgStep_fst, P.primalBox_def]; exact BoxProjection.extendedEuclideanBoxProj_mem hBox _,
   by rw [lpPdhgStep_snd, P.dualBox_def]
      exact BoxProjection.extendedEuclideanBoxProj_mem P.isExtendedBox_dualBox _⟩

/-- Every positive-index iterate of `lpPdhgSeq` belongs to `P.primalBox × P.dualBox`. -/
theorem lpPdhgSeq_mem_box_of_pos {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) (τ σ : ℝ≥0) (θ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) {k : ℕ} (hk : 0 < k) :
    (lpPdhgSeq P τ σ θ z₀ k).1 ∈ P.primalBox ∧ (lpPdhgSeq P τ σ θ z₀ k).2 ∈ P.dualBox := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [lpPdhgSeq_succ]
  exact lpPdhgStep_mem_box hBox τ σ θ _

/-- Fixed-point characterization of `lpPdhgStep`: for `0 < τ`, `0 < σ`, any `θ : ℝ`, and valid
extended box `P.l, P.u`, `lpPdhgStep P τ σ θ (x, y) = (x, y)` iff
`IsPrimalDualOptimal P x y (P.c - K'ᵀ y)`. -/
theorem lpPdhgStep_eq_self_iff_isPrimalDualOptimal {P : GeneralLP m₁ m₂ n}
    (hBox : BoxProjection.IsExtendedBox P.l P.u) {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    lpPdhgStep P τ σ θ (x, y) = (x, y) ↔
      IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  set K' := matrixToEuclideanCLM P.stackedMatrix
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hx_iff :
      BoxProjection.extendedEuclideanBoxProj P.l P.u (x - (τ : ℝ) • (P.c - K'.adjoint y)) = x ↔
        x ∈ P.primalBox ∧ ∀ x' ∈ P.primalBox, lpLagrangian P x y ≤ lpLagrangian P x' y := by
    rw [eq_comm, BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection hBox]
    have hproj := GameTheory.eq_hilbertProjection_iff
      (BoxProjection.nonempty_extendedBox_iff.mpr hBox)
      (BoxProjection.isClosed_extendedBox P.l P.u).isComplete
      (BoxProjection.convex_extendedBox P.l P.u)
      (z := x - (τ : ℝ) • (P.c - K'.adjoint y)) (p := x)
    refine hproj.trans (and_congr (by rw [P.primalBox_def]) (forall₂_congr fun x' _ ↦ ?_))
    have hL : lpLagrangian P x' y - lpLagrangian P x y =
        inner ℝ (P.c - K'.adjoint y) (x' - x) := by
      rw [lpLagrangian_eq_add_inner_sub_adjoint, lpLagrangian_eq_add_inner_sub_adjoint,
        inner_sub_right]; ring
    rw [show (x - (τ : ℝ) • (P.c - K'.adjoint y)) - x = -((τ : ℝ) • (P.c - K'.adjoint y)) by abel,
      inner_neg_left, real_inner_smul_left, neg_nonpos, ← hL]
    exact ⟨fun h ↦ sub_nonneg.mp (nonneg_of_mul_nonneg_right h hτ_pos),
      fun h ↦ mul_nonneg hτ_pos.le (sub_nonneg.mpr h)⟩
  have hy_iff :
      BoxProjection.extendedEuclideanBoxProj P.dualLower P.dualUpper
          (y + (σ : ℝ) • (P.rhs - K' x)) = y ↔
        y ∈ P.dualBox ∧ ∀ y' ∈ P.dualBox, lpLagrangian P x y' ≤ lpLagrangian P x y := by
    rw [eq_comm,
      BoxProjection.extendedEuclideanBoxProj_eq_hilbertProjection P.isExtendedBox_dualBox]
    have hproj := GameTheory.eq_hilbertProjection_iff
      (BoxProjection.nonempty_extendedBox_iff.mpr P.isExtendedBox_dualBox)
      (BoxProjection.isClosed_extendedBox P.dualLower P.dualUpper).isComplete
      (BoxProjection.convex_extendedBox P.dualLower P.dualUpper)
      (z := y + (σ : ℝ) • (P.rhs - K' x)) (p := y)
    refine hproj.trans (and_congr (by rw [P.dualBox_def]) (forall₂_congr fun y' _ ↦ ?_))
    have hL : lpLagrangian P x y' - lpLagrangian P x y = inner ℝ (P.rhs - K' x) (y' - y) := by
      rw [lpLagrangian_def, lpLagrangian_def]
      change ⟪P.c, x⟫_ℝ - ⟪y', K' x - P.rhs⟫_ℝ - (⟪P.c, x⟫_ℝ - ⟪y, K' x - P.rhs⟫_ℝ) =
        ⟪P.rhs - K' x, y' - y⟫_ℝ
      rw [inner_sub_right (P.rhs - K' x) y' y, show P.rhs - K' x = -(K' x - P.rhs) by abel,
        inner_neg_left, inner_neg_left, real_inner_comm y' (K' x - P.rhs),
        real_inner_comm y (K' x - P.rhs)]
      ring
    rw [show (y + (σ : ℝ) • (P.rhs - K' x)) - y = (σ : ℝ) • (P.rhs - K' x) by abel,
      real_inner_smul_left, ← hL]
    exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hσ_pos),
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hσ_pos.le (sub_nonpos.mpr h)⟩
  rw [isPrimalDualOptimal_iff_isLagrangianSaddlePoint, isLagrangianSaddlePoint_iff,
    Prod.ext_iff, lpPdhgStep_fst, lpPdhgStep_snd]
  constructor
  · rintro ⟨hx_eq, hy_eq⟩
    have hx_eq' : BoxProjection.extendedEuclideanBoxProj P.l P.u
        (x - (τ : ℝ) • (P.c - K'.adjoint y)) = x := hx_eq
    have hfst : (lpPdhgStep P τ σ θ (x, y)).1 = x := by rw [lpPdhgStep_fst]; exact hx_eq'
    rw [hfst, sub_self, smul_zero, add_zero] at hy_eq
    obtain ⟨hx_box, hx_min⟩ := hx_iff.mp hx_eq'
    obtain ⟨hy_box, hy_max⟩ := hy_iff.mp hy_eq
    exact ⟨hx_box, hy_box, fun x' hx' y' hy' ↦ ⟨hy_max y' hy', hx_min x' hx'⟩⟩
  · rintro ⟨hx_box, hy_box, hsaddle⟩
    have hx_eq := hx_iff.mpr ⟨hx_box, fun x' hx' ↦ (hsaddle x' hx' y hy_box).2⟩
    have hy_eq := hy_iff.mpr ⟨hy_box, fun y' hy' ↦ (hsaddle x hx_box y' hy').1⟩
    refine ⟨hx_eq, ?_⟩
    have hfst : (lpPdhgStep P τ σ θ (x, y)).1 = x := by rw [lpPdhgStep_fst]; exact hx_eq
    rw [hfst, sub_self, smul_zero, add_zero]
    exact hy_eq

end LPPDHG

/-! ### Section 2.3.1: Step-Size Re-parameterization, Omega Norm, and Power Iteration -/

section StepSizeAndOmegaNorm

/-- Primal step size `τ = η / ω` parameterized by step scale `η` and primal weight `ω`. -/
def tauOf (η ω : ℝ) : ℝ := η / ω

/-- Dual step size `σ = η * ω` parameterized by step scale `η` and primal weight `ω`. -/
def sigmaOf (η ω : ℝ) : ℝ := η * ω

/-- `NNReal`-valued primal step size `τ = η / ω`. -/
def tauOfNNReal (η ω : ℝ≥0) : ℝ≥0 := η / ω

/-- `NNReal`-valued dual step size `σ = η * ω`. -/
def sigmaOfNNReal (η ω : ℝ≥0) : ℝ≥0 := η * ω

theorem tauOf_def (η ω : ℝ) : tauOf η ω = η / ω := rfl
theorem sigmaOf_def (η ω : ℝ) : sigmaOf η ω = η * ω := rfl

/-- Product cancellation `tauOf η ω * sigmaOf η ω = η ^ 2` for `ω ≠ 0`. -/
theorem tauOf_mul_sigmaOf {η ω : ℝ} (hω : ω ≠ 0) : tauOf η ω * sigmaOf η ω = η ^ 2 := by
  rw [tauOf_def, sigmaOf_def]; field_simp [hω]

/-- Step-size condition `τ σ ‖M‖² < 1 ↔ η ‖M‖ < 1` for `0 < η` and `0 < ω`. -/
theorem tauOf_mul_sigmaOf_mul_sq_lt_one_iff {E : Type*} [SeminormedAddCommGroup E] (M : E)
    {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    tauOf η ω * sigmaOf η ω * ‖M‖ ^ 2 < 1 ↔ η * ‖M‖ < 1 := by
  rw [tauOf_mul_sigmaOf hω.ne', show η ^ 2 * ‖M‖ ^ 2 = (η * ‖M‖) ^ 2 by ring]
  have hnonneg : 0 ≤ η * ‖M‖ := mul_nonneg hη.le (norm_nonneg M)
  exact ⟨fun hsq ↦ by nlinarith [sq_nonneg (η * ‖M‖ - 1)], fun hlt ↦ by nlinarith⟩

/-- For nonzero `M`, `tauOf η ω * sigmaOf η ω * ‖M‖² < 1 ↔ η < 1 / ‖M‖`. -/
theorem tauOf_mul_sigmaOf_mul_sq_lt_one_iff_lt_inv {E : Type*} [NormedAddCommGroup E] {M : E}
    (hM : M ≠ 0) {η ω : ℝ} (hη : 0 < η) (hω : 0 < ω) :
    tauOf η ω * sigmaOf η ω * ‖M‖ ^ 2 < 1 ↔ η < 1 / ‖M‖ := by
  rw [tauOf_mul_sigmaOf_mul_sq_lt_one_iff M hη hω, lt_div_iff₀ (norm_pos_iff.mpr hM)]

/-- Weighted primal-dual omega norm `‖(x, y)‖_ω := √(ω ‖x‖² + ‖y‖² / ω)`. -/
def omegaNorm {m₁ m₂ n : ℕ} (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  Real.sqrt (ω * ‖x‖ ^ 2 + ‖y‖ ^ 2 / ω)

theorem omegaNorm_def {m₁ m₂ n : ℕ} (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    omegaNorm ω x y = Real.sqrt (ω * ‖x‖ ^ 2 + ‖y‖ ^ 2 / ω) := rfl

/-- Nonnegativity of `omegaNorm`. -/
theorem omegaNorm_nonneg {m₁ m₂ n : ℕ} (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : 0 ≤ omegaNorm ω x y := Real.sqrt_nonneg _

/-- Squared omega norm identity `omegaNorm ω x y ^ 2 = ω ‖x‖² + ‖y‖² / ω` for `0 ≤ ω`. -/
theorem omegaNorm_sq {m₁ m₂ n : ℕ} {ω : ℝ} (hω : 0 ≤ ω) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    omegaNorm ω x y ^ 2 = ω * ‖x‖ ^ 2 + ‖y‖ ^ 2 / ω := Real.sq_sqrt (by positivity)

/-- Definiteness of `omegaNorm` for `0 < ω`: `omegaNorm ω x y = 0 ↔ x = 0 ∧ y = 0`. -/
theorem omegaNorm_eq_zero_iff {m₁ m₂ n : ℕ} {ω : ℝ} (hω : 0 < ω) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    omegaNorm ω x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hz
    have hsq : ω * ‖x‖ ^ 2 + ‖y‖ ^ 2 / ω = 0 := by
      rw [← omegaNorm_sq hω.le x y, hz]; norm_num
    have hx0 : ‖x‖ ^ 2 = 0 := by nlinarith [div_nonneg (sq_nonneg ‖y‖) hω.le]
    have hy0 : ‖y‖ ^ 2 / ω = 0 := by nlinarith [mul_nonneg hω.le (sq_nonneg ‖x‖)]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp hx0),
      norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hy0).resolve_right hω.ne'))⟩
  · rintro ⟨rfl, rfl⟩; simp [omegaNorm_def]

/-- Positive homogeneity `omegaNorm ω (r • x) (r • y) = |r| * omegaNorm ω x y`. -/
theorem omegaNorm_smul {m₁ m₂ n : ℕ} (ω r : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    omegaNorm ω (r • x) (r • y) = |r| * omegaNorm ω x y := by
  rw [omegaNorm_def, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    show ω * (r ^ 2 * ‖x‖ ^ 2) + r ^ 2 * ‖y‖ ^ 2 / ω =
      r ^ 2 * (ω * ‖x‖ ^ 2 + ‖y‖ ^ 2 / ω) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]; rfl

/-- Triangle inequality for `omegaNorm` when `0 < ω`. -/
theorem omegaNorm_add_le {m₁ m₂ n : ℕ} {ω : ℝ} (hω : 0 < ω)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) (y₁ y₂ : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    omegaNorm ω (x₁ + x₂) (y₁ + y₂) ≤ omegaNorm ω x₁ y₁ + omegaNorm ω x₂ y₂ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (omegaNorm_nonneg _ _ _) (omegaNorm_nonneg _ _ _))
  rw [omegaNorm_sq hω.le, add_sq, omegaNorm_sq hω.le, omegaNorm_sq hω.le]
  have hx_tri : ‖x₁ + x₂‖ ^ 2 ≤ (‖x₁‖ + ‖x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x₁ x₂) 2
  have hy_tri : ‖y₁ + y₂‖ ^ 2 ≤ (‖y₁‖ + ‖y₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le y₁ y₂) 2
  have hcs_sq : (ω * (‖x₁‖ * ‖x₂‖) + (‖y₁‖ * ‖y₂‖) / ω) ^ 2 ≤
      (omegaNorm ω x₁ y₁ * omegaNorm ω x₂ y₂) ^ 2 := by
    rw [mul_pow, omegaNorm_sq hω.le, omegaNorm_sq hω.le]
    have hdiff : (ω * ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 / ω) * (ω * ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2 / ω) -
        (ω * (‖x₁‖ * ‖x₂‖) + ‖y₁‖ * ‖y₂‖ / ω) ^ 2 =
        (‖x₁‖ * ‖y₂‖ - ‖x₂‖ * ‖y₁‖) ^ 2 := by field_simp [hω.ne']; ring
    linarith [sq_nonneg (‖x₁‖ * ‖y₂‖ - ‖x₂‖ * ‖y₁‖)]
  have hcs := le_of_sq_le_sq hcs_sq (mul_nonneg (omegaNorm_nonneg _ _ _) (omegaNorm_nonneg _ _ _))
  have hx_mul := mul_le_mul_of_nonneg_left hx_tri hω.le
  have hy_div := div_le_div_of_nonneg_right hy_tri hω.le
  have hexp : ω * (‖x₁‖ + ‖x₂‖) ^ 2 + (‖y₁‖ + ‖y₂‖) ^ 2 / ω =
      (ω * ‖x₁‖ ^ 2 + ‖y₁‖ ^ 2 / ω) + 2 * (ω * (‖x₁‖ * ‖x₂‖) + ‖y₁‖ * ‖y₂‖ / ω) +
        (ω * ‖x₂‖ ^ 2 + ‖y₂‖ ^ 2 / ω) := by ring
  linarith

end StepSizeAndOmegaNorm

section PowerIteration

/-- One normalized power-iteration step `b ↦ Kᵀ (K b) / ‖Kᵀ (K b)‖₂`, returning `0` when
`Kᵀ (K b) = 0`. -/
def powerIterStep {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin c)) : EuclideanSpace ℝ (Fin c) :=
  let v := K.adjoint (K b)
  if v = 0 then 0 else (‖v‖⁻¹) • v

theorem powerIterStep_def {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin c)) :
    powerIterStep K b = let v := K.adjoint (K b); if v = 0 then 0 else (‖v‖⁻¹) • v := rfl

/-- Norm of `powerIterStep K b` is at most `1`. -/
theorem norm_powerIterStep_le_one {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (b : EuclideanSpace ℝ (Fin c)) : ‖powerIterStep K b‖ ≤ 1 := by
  rw [powerIterStep_def]; dsimp only; split_ifs with hv
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Spectral norm estimate `‖K b_N‖₂` after `N` power-iteration steps starting from unit-normalized
`b₀`. -/
def spectralNormEstimate {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r)) (N : ℕ)
    (b₀ : EuclideanSpace ℝ (Fin c)) : ℝ :=
  let bInit := if b₀ = 0 then 0 else (‖b₀‖⁻¹) • b₀
  ‖K ((powerIterStep K)^[N] bInit)‖

theorem spectralNormEstimate_def {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r)) (N : ℕ)
    (b₀ : EuclideanSpace ℝ (Fin c)) :
    spectralNormEstimate K N b₀ =
      ‖K ((powerIterStep K)^[N] (if b₀ = 0 then 0 else (‖b₀‖⁻¹) • b₀))‖ := rfl

private lemma norm_unit_init_le_one {c : ℕ} (b₀ : EuclideanSpace ℝ (Fin c)) :
    ‖if b₀ = 0 then (0 : EuclideanSpace ℝ (Fin c)) else (‖b₀‖⁻¹) • b₀‖ ≤ 1 := by
  split_ifs with h0
  · simp
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]

private lemma norm_iterate_powerIterStep_le_one {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {b : EuclideanSpace ℝ (Fin c)} (hb : ‖b‖ ≤ 1) (N : ℕ) :
    ‖(powerIterStep K)^[N] b‖ ≤ 1 := by
  cases N with
  | zero => exact hb
  | succ k => rw [Function.iterate_succ_apply']; exact norm_powerIterStep_le_one K _

/-- Every power-iteration spectral norm estimate is bounded above by the operator norm `‖K‖`. -/
theorem spectralNormEstimate_le_opNorm {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r)) (N : ℕ)
    (b₀ : EuclideanSpace ℝ (Fin c)) : spectralNormEstimate K N b₀ ≤ ‖K‖ :=
  (K.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg K)
    (norm_iterate_powerIterStep_le_one K (norm_unit_init_le_one b₀) N))

private lemma norm_apply_le_norm_apply_powerIterStep {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {b : EuclideanSpace ℝ (Fin c)} (hb : ‖b‖ ≤ 1) :
    ‖K b‖ ≤ ‖K (powerIterStep K b)‖ := by
  set v := K.adjoint (K b)
  by_cases hv : v = 0
  · have hKb_sq : ‖K b‖ ^ 2 = 0 := by
      calc ‖K b‖ ^ 2 = inner ℝ (K b) (K b) := (real_inner_self_eq_norm_sq (K b)).symm
        _ = inner ℝ b v := (ContinuousLinearMap.adjoint_inner_right K b (K b)).symm
        _ = 0 := by rw [hv, inner_zero_right]
    rw [sq_eq_zero_iff.mp hKb_sq]; exact norm_nonneg _
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hKb_le_v : ‖K b‖ ^ 2 ≤ ‖v‖ := by
      calc ‖K b‖ ^ 2 = inner ℝ (K b) (K b) := (real_inner_self_eq_norm_sq (K b)).symm
        _ = inner ℝ b v := (ContinuousLinearMap.adjoint_inner_right K b (K b)).symm
        _ ≤ ‖b‖ * ‖v‖ := real_inner_le_norm b v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    have hv_sq_le : ‖v‖ ^ 2 ≤ ‖K v‖ * ‖K b‖ := by
      calc ‖v‖ ^ 2 = inner ℝ v (K.adjoint (K b)) := (real_inner_self_eq_norm_sq v).symm
        _ = inner ℝ (K v) (K b) := ContinuousLinearMap.adjoint_inner_right K v (K b)
        _ ≤ ‖K v‖ * ‖K b‖ := real_inner_le_norm _ _
    have hstep_eq : K (powerIterStep K b) = (‖v‖⁻¹) • K v := by
      rw [powerIterStep_def]; dsimp only; split_ifs with hv0
      · exact (hv hv0).elim
      · rw [map_smul]
    rw [hstep_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      ← mul_le_mul_iff_right₀ hv_pos]
    have hmul : ‖v‖ * ‖K b‖ ≤ (‖v‖⁻¹ * ‖K v‖) * ‖v‖ := by
      by_cases hKb : ‖K b‖ = 0
      · rw [hKb, mul_zero]; positivity
      · have hKb_pos : 0 < ‖K b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hKb)
        have h2 : ‖v‖ ≤ ‖K v‖ * ‖K b‖ / ‖v‖ := (le_div_iff₀ hv_pos).mpr (by nlinarith)
        calc ‖v‖ * ‖K b‖ ≤ (‖K v‖ * ‖K b‖ / ‖v‖) * ‖K b‖ :=
              mul_le_mul_of_nonneg_right h2 hKb_pos.le
          _ = ‖K v‖ * (‖K b‖ ^ 2 / ‖v‖) := by ring
          _ ≤ ‖K v‖ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hv_pos).mpr hKb_le_v)
              (norm_nonneg _)
          _ = (‖v‖⁻¹ * ‖K v‖) * ‖v‖ := by field_simp [hv_pos.ne']
    linarith [mul_comm ‖K b‖ ‖v‖]

/-- Monotonicity of `spectralNormEstimate K N b₀` in the iteration count `N`. -/
theorem spectralNormEstimate_mono {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    (b₀ : EuclideanSpace ℝ (Fin c)) :
    Monotone (fun N ↦ spectralNormEstimate K N b₀) :=
  monotone_nat_of_le_succ fun N ↦ by
    rw [spectralNormEstimate_def, spectralNormEstimate_def, Function.iterate_succ_apply']
    exact norm_apply_le_norm_apply_powerIterStep K
      (norm_iterate_powerIterStep_le_one K (norm_unit_init_le_one b₀) N)

/-- Positive scale invariance of a single normalized power-iteration step:
`powerIterStep K (a • b) = powerIterStep K b` for `0 < a`. -/
theorem powerIterStep_smul_of_pos {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {a : ℝ} (ha : 0 < a) (b : EuclideanSpace ℝ (Fin c)) :
    powerIterStep K (a • b) = powerIterStep K b := by
  rw [powerIterStep_def, powerIterStep_def]
  dsimp only
  have hv_smul : K.adjoint (K (a • b)) = a • K.adjoint (K b) := by
    rw [map_smul, map_smul]
  rw [hv_smul]
  set v := K.adjoint (K b)
  by_cases hv : v = 0
  · simp [hv]
  · have hav : a • v ≠ 0 := smul_ne_zero ha.ne' hv
    rw [ite_eq_right_iff.mpr (fun h ↦ (hav h).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hv h).elim),
      norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_inv, smul_smul]
    congr 1
    rw [mul_comm a⁻¹ ‖v‖⁻¹, mul_assoc, inv_mul_cancel₀ ha.ne', mul_one]

/-- For `1 ≤ N`, `N` power-iteration steps starting from `b₀` agree with `N` steps starting from
the unit-normalized vector `if b₀ = 0 then 0 else (‖b₀‖⁻¹) • b₀`. -/
theorem iterate_powerIterStep_eq_unit_of_pos {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {N : ℕ} (hN : 1 ≤ N) (b₀ : EuclideanSpace ℝ (Fin c)) :
    (powerIterStep K)^[N] b₀ =
      (powerIterStep K)^[N] (if b₀ = 0 then 0 else (‖b₀‖⁻¹) • b₀) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
  congr 1
  by_cases hb : b₀ = 0
  · simp [hb]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hb h).elim)]
    exact (powerIterStep_smul_of_pos K (inv_pos.mpr (norm_pos_iff.mpr hb)) b₀).symm

/-- For `1 ≤ N`, the unnormalized power-iteration norm `‖K ((powerIterStep K)^[N] b₀)‖` equals
`spectralNormEstimate K N b₀`. -/
theorem spectralNormEstimate_eq_unnormalized_of_pos {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {N : ℕ} (hN : 1 ≤ N) (b₀ : EuclideanSpace ℝ (Fin c)) :
    ‖K ((powerIterStep K)^[N] b₀)‖ = spectralNormEstimate K N b₀ := by
  rw [spectralNormEstimate_def, iterate_powerIterStep_eq_unit_of_pos K hN b₀]

/-- Starting from the unnormalized all-ones vector `ones = (1, …, 1)ᵀ` for `1 ≤ N` iterations
(Algorithm 2 `SpectralNormEstimate(K, N_{iter})`), `‖K ((powerIterStep K)^[N] ones)‖` equals
`spectralNormEstimate K N ones` and is bounded above by `‖K‖`. -/
theorem spectralNormEstimate_allOnes_eq {r c : ℕ}
    (K : EuclideanSpace ℝ (Fin c) →L[ℝ] EuclideanSpace ℝ (Fin r))
    {N : ℕ} (hN : 1 ≤ N) :
    let ones : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ‖K ((powerIterStep K)^[N] ones)‖ = spectralNormEstimate K N ones ∧
      ‖K ((powerIterStep K)^[N] ones)‖ ≤ ‖K‖ := by
  let ones : EuclideanSpace ℝ (Fin c) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have heq := spectralNormEstimate_eq_unnormalized_of_pos K hN ones
  exact ⟨heq, heq.trans_le (spectralNormEstimate_le_opNorm K N ones)⟩

end PowerIteration

/-! ### Sections 2.3.2 & 2.4.2: Termination Criteria, KKT Error, and Zero-Residual Optimality -/

section TerminationAndKKT

variable {m₁ m₂ n : ℕ}

/-- Lower extended-real bound defining the dual cone `Λ_i` associated to `(l_i, u_i)`. -/
def dualConeLower {ι : Type*} (l u : ι → EReal) (i : ι) : EReal :=
  match l i, u i with
  | ⊥, ⊤ => (0 : EReal)
  | ⊥, (_ : ℝ) => ⊥
  | (_ : ℝ), ⊤ => (0 : EReal)
  | _, _ => ⊥

/-- Upper extended-real bound defining the dual cone `Λ_i` associated to `(l_i, u_i)`. -/
def dualConeUpper {ι : Type*} (l u : ι → EReal) (i : ι) : EReal :=
  match l i, u i with
  | ⊥, ⊤ => (0 : EReal)
  | ⊥, (_ : ℝ) => (0 : EReal)
  | (_ : ℝ), ⊤ => ⊤
  | _, _ => ⊤

/-- The dual-cone bounds `(dualConeLower l u, dualConeUpper l u)` always form an extended box. -/
theorem isExtendedBox_dualCone {ι : Type*} (l u : ι → EReal) :
    BoxProjection.IsExtendedBox (dualConeLower l u) (dualConeUpper l u) := by
  intro i; dsimp only [dualConeLower, dualConeUpper]
  cases l i <;> cases u i <;> refine ⟨?_, ?_, ?_⟩
  all_goals first | exact le_top | exact bot_le | exact le_rfl | exact bot_ne_top |
    exact top_ne_bot | exact EReal.coe_ne_top 0 | exact EReal.coe_ne_bot 0

/-- Exact identification of `dualConeSet l u i` with `extendedScalarInterval`. -/
theorem dualConeSet_eq_extendedScalarInterval {ι : Type*} (l u : ι → EReal) (i : ι) :
    dualConeSet l u i =
      BoxProjection.extendedScalarInterval (dualConeLower l u i) (dualConeUpper l u i) := by
  rw [dualConeSet_def]; dsimp only [dualConeLower, dualConeUpper]
  cases l i <;> cases u i
  all_goals first
    | (change Set.univ = BoxProjection.extendedScalarInterval ⊥ ⊤
       rw [BoxProjection.extendedScalarInterval_bot_top_eq_univ])
    | (change Set.Iic 0 = BoxProjection.extendedScalarInterval ⊥ (0 : EReal)
       rw [← EReal.coe_zero, BoxProjection.extendedScalarInterval_bot_coe_eq_Iic])
    | (change ({0} : Set ℝ) =
         BoxProjection.extendedScalarInterval ((0 : ℝ) : EReal) ((0 : ℝ) : EReal)
       rw [BoxProjection.extendedScalarInterval_coe_coe_eq_Icc, Set.Icc_self])
    | (change Set.Ici 0 = BoxProjection.extendedScalarInterval (0 : EReal) ⊤
       rw [← EReal.coe_zero, BoxProjection.extendedScalarInterval_coe_top_eq_Ici])

/-- Canonical dual multiplier projection `λ(y) = proj_Λ(c - K'ᵀ y)`. -/
def dualMultiplierProj (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) :=
  BoxProjection.extendedEuclideanBoxProj (dualConeLower P.l P.u) (dualConeUpper P.l P.u)
    (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y)

theorem dualMultiplierProj_def (P : GeneralLP m₁ m₂ n)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    dualMultiplierProj P y =
      BoxProjection.extendedEuclideanBoxProj (dualConeLower P.l P.u) (dualConeUpper P.l P.u)
        (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := rfl

/-- Every coordinate of `dualMultiplierProj P y` lies in `dualConeSet P.l P.u i`. -/
theorem dualMultiplierProj_mem_dualCone (P : GeneralLP m₁ m₂ n)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (i : Fin n) :
    dualMultiplierProj P y i ∈ dualConeSet P.l P.u i := by
  rw [dualConeSet_eq_extendedScalarInterval, dualMultiplierProj_def]
  exact BoxProjection.extendedEuclideanBoxProj_mem (isExtendedBox_dualCone P.l P.u) _ i

/-- `dualMultiplierProj P y` equals `c - K'ᵀ y` iff every coordinate already lies in `Λ_i`. -/
theorem dualMultiplierProj_eq_sub_adjoint_iff (P : GeneralLP m₁ m₂ n)
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    dualMultiplierProj P y = P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y ↔
      ∀ i, (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) i ∈
        dualConeSet P.l P.u i :=
  ⟨fun heq i ↦ heq ▸ dualMultiplierProj_mem_dualCone P y i, fun hmem ↦ by
    rw [dualMultiplierProj_def]
    exact BoxProjection.extendedEuclideanBoxProj_eq_self fun i ↦
      (dualConeSet_eq_extendedScalarInterval P.l P.u i) ▸ hmem i⟩

/-- Primal infeasibility vector `(A x - b, [h - G x]⁺)`. -/
def primalInfeasVec (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m₂ ⊕ Fin m₁) :=
  sumCombine (matrixToEuclideanCLM P.A x - P.b) (posPart (P.h - matrixToEuclideanCLM P.G x))

/-- Squared Euclidean norm `‖A x - b‖² + ‖[h - G x]⁺‖²` of the primal residual. -/
def primalResidualSq (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖matrixToEuclideanCLM P.A x - P.b‖ ^ 2 + ‖posPart (P.h - matrixToEuclideanCLM P.G x)‖ ^ 2

theorem primalResidualSq_def (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    primalResidualSq P x =
      ‖matrixToEuclideanCLM P.A x - P.b‖ ^ 2 + ‖posPart (P.h - matrixToEuclideanCLM P.G x)‖ ^ 2 :=
  rfl

/-- Primal residual Euclidean norm `‖(A x - b, [h - G x]⁺)‖₂`. -/
def primalResidualNorm (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖primalInfeasVec P x‖

theorem primalResidualNorm_sq (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    primalResidualNorm P x ^ 2 = primalResidualSq P x := by
  rw [primalResidualNorm, primalInfeasVec, primalResidualSq_def,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
  simp only [sumCombine_apply_inl, sumCombine_apply_inr]

theorem primalResidualNorm_eq_sqrt (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    primalResidualNorm P x = Real.sqrt (primalResidualSq P x) := by
  rw [← primalResidualNorm_sq, primalResidualNorm, Real.sqrt_sq (norm_nonneg _)]

/-- Vanishing of `primalResidualSq P x` characterizes satisfaction of `G x ≥ h` and `A x = b`. -/
theorem primalResidualSq_eq_zero_iff (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n)) :
    primalResidualSq P x = 0 ↔
      (∀ i, P.h i ≤ (matrixToEuclideanCLM P.G x) i) ∧ matrixToEuclideanCLM P.A x = P.b := by
  rw [primalResidualSq_def]
  constructor
  · intro hz
    have hA_sq : ‖matrixToEuclideanCLM P.A x - P.b‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖posPart (P.h - matrixToEuclideanCLM P.G x)‖]
    have hG_sq : ‖posPart (P.h - matrixToEuclideanCLM P.G x)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖matrixToEuclideanCLM P.A x - P.b‖]
    refine ⟨fun i ↦ ?_, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hA_sq))⟩
    have hi := congrArg (fun v ↦ v i) (norm_eq_zero.mp (sq_eq_zero_iff.mp hG_sq))
    rwa [posPart_apply, PiLp.zero_apply, PiLp.sub_apply, max_eq_left_iff, sub_nonpos] at hi
  · rintro ⟨hG, hA⟩
    have hG0 : posPart (P.h - matrixToEuclideanCLM P.G x) = 0 := by
      ext i
      rw [posPart_apply, PiLp.sub_apply, PiLp.zero_apply, max_eq_left (sub_nonpos.mpr (hG i))]
    rw [hA, sub_self, norm_zero, hG0, norm_zero]; norm_num

/-- Dual residual vector `c - K'ᵀ y - proj_Λ(c - K'ᵀ y)`. -/
def dualResidualVec (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    EuclideanSpace ℝ (Fin n) :=
  P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y - dualMultiplierProj P y

theorem dualResidualVec_def (P : GeneralLP m₁ m₂ n) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    dualResidualVec P y =
      P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y - dualMultiplierProj P y := rfl

/-- Absolute duality-gap residual `|qᵀ y + lᵀ λ⁺ + uᵀ λ⁻ - cᵀ x|`. -/
def dualityGapResidual (P : GeneralLP m₁ m₂ n) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  |dualObj P y (dualMultiplierProj P y) - primalObj P x|

/-- Relative KKT termination criteria on duality gap, primal feasibility, and dual feasibility
at tolerance `eps`. -/
def SatisfiesRelativeKKT (P : GeneralLP m₁ m₂ n) (eps : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : Prop :=
  dualityGapResidual P x y ≤
      eps * (1 + |dualObj P y (dualMultiplierProj P y)| + |primalObj P x|) ∧
    primalResidualNorm P x ≤ eps * (1 + ‖P.rhs‖) ∧
    ‖dualResidualVec P y‖ ≤ eps * (1 + ‖P.c‖)

@[simp, grind =]
theorem satisfiesRelativeKKT_iff {P : GeneralLP m₁ m₂ n} {eps : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    SatisfiesRelativeKKT P eps x y ↔
      dualityGapResidual P x y ≤
          eps * (1 + |dualObj P y (dualMultiplierProj P y)| + |primalObj P x|) ∧
        primalResidualNorm P x ≤ eps * (1 + ‖P.rhs‖) ∧
        ‖dualResidualVec P y‖ ≤ eps * (1 + ‖P.c‖) := Iff.rfl

/-- Weighted KKT error metric `KKT_ω(x, y)`:
`√(ω² ‖(Ax - b, [h - Gx]⁺)‖² + ω⁻² ‖c - K'ᵀ y - λ‖² + (qᵀ y + lᵀ λ⁺ + uᵀ λ⁻ - cᵀ x)²)`. -/
def kktError (P : GeneralLP m₁ m₂ n) (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : ℝ :=
  Real.sqrt (ω ^ 2 * primalResidualSq P x + (ω ^ 2)⁻¹ * ‖dualResidualVec P y‖ ^ 2 +
    (dualObj P y (dualMultiplierProj P y) - primalObj P x) ^ 2)

theorem kktError_def (P : GeneralLP m₁ m₂ n) (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :
    kktError P ω x y =
      Real.sqrt (ω ^ 2 * primalResidualSq P x + (ω ^ 2)⁻¹ * ‖dualResidualVec P y‖ ^ 2 +
        (dualObj P y (dualMultiplierProj P y) - primalObj P x) ^ 2) := rfl

/-- Nonnegativity of `kktError`. -/
theorem kktError_nonneg (P : GeneralLP m₁ m₂ n) (ω : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) : 0 ≤ kktError P ω x y := Real.sqrt_nonneg _

/-- **Zero-Residual Optimality Theorem for `kktError`**: for `(x, y) ∈ P.primalBox × P.dualBox`
and `0 < ω`, `kktError P ω x y = 0 ↔ IsPrimalDualOptimal P x y (P.c - K'ᵀ y)`. -/
theorem kktError_eq_zero_iff_isPrimalDualOptimal {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx_box : x ∈ P.primalBox) (hy_box : y ∈ P.dualBox) {ω : ℝ} (hω : 0 < ω) :
    kktError P ω x y = 0 ↔
      IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  have hω2_pos : 0 < ω ^ 2 := sq_pos_of_pos hω
  have hprim_nn : 0 ≤ primalResidualSq P x := by rw [primalResidualSq_def]; positivity
  constructor
  · intro hz
    have ht1 : 0 ≤ ω ^ 2 * primalResidualSq P x := mul_nonneg hω2_pos.le hprim_nn
    have ht2 : 0 ≤ (ω ^ 2)⁻¹ * ‖dualResidualVec P y‖ ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hω2_pos.le) (sq_nonneg _)
    have ht3 : 0 ≤ (dualObj P y (dualMultiplierProj P y) - primalObj P x) ^ 2 := sq_nonneg _
    have hsq : ω ^ 2 * primalResidualSq P x + (ω ^ 2)⁻¹ * ‖dualResidualVec P y‖ ^ 2 +
        (dualObj P y (dualMultiplierProj P y) - primalObj P x) ^ 2 = 0 := by
      rw [kktError_def] at hz
      exact (Real.sqrt_eq_zero (by linarith)).mp hz
    have hp0 := (mul_eq_zero.mp (by linarith : ω ^ 2 * primalResidualSq P x = 0)).resolve_left
      hω2_pos.ne'
    have hd0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : (ω ^ 2)⁻¹ * ‖dualResidualVec P y‖ ^ 2 = 0)).resolve_left
      (inv_ne_zero hω2_pos.ne')))
    have hgap0 := sq_eq_zero_iff.mp
      (by linarith : (dualObj P y (dualMultiplierProj P y) - primalObj P x) ^ 2 = 0)
    obtain ⟨hG, hA⟩ := (primalResidualSq_eq_zero_iff P x).mp hp0
    have hlam_eq : dualMultiplierProj P y =
        P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y := by
      rw [dualResidualVec_def, sub_eq_zero] at hd0; exact hd0.symm
    exact isPrimalDualOptimal_of_eq ⟨hG, hA, hx_box⟩
      ⟨rfl, hy_box, (dualMultiplierProj_eq_sub_adjoint_iff P y).mp hlam_eq⟩
      (by rw [← hlam_eq]; linarith)
  · intro hopt
    obtain ⟨hx_feas, hy_feas, heq⟩ := isPrimalDualOptimal_iff_feasible_and_eq.mp hopt
    have hlam_eq := (dualMultiplierProj_eq_sub_adjoint_iff P y).mpr hy_feas.2.2
    rw [kktError_def, (primalResidualSq_eq_zero_iff P x).mpr ⟨hx_feas.1, hx_feas.2.1⟩,
      dualResidualVec_def, hlam_eq, sub_self, heq]
    simp

/-- **Zero-Tolerance Relative KKT Optimality Theorem**: for `(x, y) ∈ P.primalBox × P.dualBox`,
`SatisfiesRelativeKKT P 0 x y ↔ IsPrimalDualOptimal P x y (P.c - K'ᵀ y)`. -/
theorem satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    (hx_box : x ∈ P.primalBox) (hy_box : y ∈ P.dualBox) :
    SatisfiesRelativeKKT P 0 x y ↔
      IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  rw [← kktError_eq_zero_iff_isPrimalDualOptimal hx_box hy_box zero_lt_one,
    satisfiesRelativeKKT_iff, kktError_def]
  simp only [zero_mul, dualityGapResidual, abs_nonpos_iff, norm_le_zero_iff, one_pow,
    one_mul, inv_one]
  constructor
  · rintro ⟨hgap, hprim, hdual⟩
    have hpsq : primalResidualSq P x = 0 := by
      rw [← primalResidualNorm_sq, le_antisymm hprim (norm_nonneg _)]; norm_num
    rw [hpsq, hdual, hgap]; simp
  · intro hkkt
    have hkkt1 := (kktError_eq_zero_iff_isPrimalDualOptimal hx_box hy_box zero_lt_one).mp
      (by simpa [kktError_def] using hkkt)
    obtain ⟨hx_feas, hy_feas, heq⟩ := isPrimalDualOptimal_iff_feasible_and_eq.mp hkkt1
    have hp0 := (primalResidualSq_eq_zero_iff P x).mpr ⟨hx_feas.1, hx_feas.2.1⟩
    have hlam_eq := (dualMultiplierProj_eq_sub_adjoint_iff P y).mpr hy_feas.2.2
    refine ⟨by rw [hlam_eq, heq, sub_self], by rw [primalResidualNorm_eq_sqrt, hp0, Real.sqrt_zero],
      by rw [dualResidualVec_def, hlam_eq, sub_self]⟩

/-- Every primal-dual optimal solution `(x, y, c - K'ᵀ y)` satisfies
`SatisfiesRelativeKKT P eps x y` for any `0 ≤ eps`. -/
theorem satisfiesRelativeKKT_of_isPrimalDualOptimal {P : GeneralLP m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {eps : ℝ} (heps : 0 ≤ eps)
    (hopt : IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y)) :
    SatisfiesRelativeKKT P eps x y := by
  have h0 := (satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal
    hopt.1.1.2.2 hopt.2.1.1.2.1).mpr hopt
  rw [satisfiesRelativeKKT_iff] at h0 ⊢
  simp only [zero_mul] at h0
  refine ⟨le_trans h0.1 (mul_nonneg heps (by positivity)),
    le_trans h0.2.1 (mul_nonneg heps (by positivity)),
    le_trans h0.2.2 (mul_nonneg heps (by positivity))⟩

end TerminationAndKKT

/-! ### Concrete Two-Dimensional Witnesses and Algorithm 1 Sign Counterexample -/

section Witnesses

private lemma fin2MixedLP_G : fin2MixedLP.G = Matrix.of ![![1, 2]] := rfl
private lemma fin2MixedLP_A : fin2MixedLP.A = Matrix.of ![![1, -1]] := rfl
private lemma fin2MixedLP_c : fin2MixedLP.c = !₂[4, -1] := rfl
private lemma fin2MixedLP_h : fin2MixedLP.h = !₂[3] := rfl
private lemma fin2MixedLP_b : fin2MixedLP.b = !₂[0] := rfl

/-- Explicit spectral-norm bound `‖K'‖² ≤ 6` for `fin2MixedLP` (`G = [1, 2]`, `A = [1, -1]`). -/
theorem fin2MixedLP_opNorm_sq_le_six :
    ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ ^ 2 ≤ 6 := by
  set K' := matrixToEuclideanCLM fin2MixedLP.stackedMatrix
  have hle : ‖K'‖ ≤ Real.sqrt 6 := by
    refine ContinuousLinearMap.opNorm_le_bound K' (Real.sqrt_nonneg 6) fun v ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg v))
    rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton]
    have h0 : K' v (.inl 0) = v 0 + 2 * v 1 := by
      rw [← sumLeft_apply, fin2MixedLP.sumLeft_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      change 1 * v 0 + 2 * v 1 = v 0 + 2 * v 1; ring
    have h1 : K' v (.inr 0) = v 0 - v 1 := by
      rw [← sumRight_apply, fin2MixedLP.sumRight_matrixToEuclideanCLM_stackedMatrix,
        matrixToEuclideanCLM_apply, Fin.sum_univ_two]
      change 1 * v 0 + (-1) * v 1 = v 0 - v 1; ring
    rw [h0, h1]
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 - v 1)]
  calc ‖K'‖ ^ 2 ≤ (Real.sqrt 6) ^ 2 := pow_le_pow_left₀ (norm_nonneg K') hle 2
    _ = 6 := Real.sq_sqrt (by norm_num)

/-- Fixed-point witness on `fin2MixedLP`: `lpPdhgStep` fixes the primal-dual optimal point
`((1, 1), (1/2, 2))`, preserves box membership, and yields `kktError = 0` and
`SatisfiesRelativeKKT P 0`. -/
theorem fin2_lpPdhgStep_fixed_witness :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      lpPdhgStep fin2MixedLP 1 1 1 (x, y) = (x, y) ∧
      x ∈ fin2MixedLP.primalBox ∧ y ∈ fin2MixedLP.dualBox ∧
      kktError fin2MixedLP 1 x y = 0 ∧ SatisfiesRelativeKKT fin2MixedLP 0 x y := by
  obtain ⟨x, y, lam, hopt, _, _, _, _, _⟩ := exists_fin2_primalDualOptimal
  have hopt' : IsPrimalDualOptimal fin2MixedLP x y
      (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) :=
    hopt.2.1.1.1 ▸ hopt
  exact ⟨x, y,
    (lpPdhgStep_eq_self_iff_isPrimalDualOptimal isExtendedBox_fin2MixedLP
      zero_lt_one zero_lt_one 1 x y).mpr hopt',
    hopt.1.1.2.2, hopt.2.1.1.2.1,
    (kktError_eq_zero_iff_isPrimalDualOptimal hopt.1.1.2.2 hopt.2.1.1.2.1 zero_lt_one).mpr hopt',
    (satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal hopt.1.1.2.2 hopt.2.1.1.2.1).mpr hopt'⟩

/-- Sign-discrepancy witness on `fin2MixedLP`: with convergent step sizes `τ = σ = 1/4`
(`τ σ ‖K'‖² < 1`), the unique primal-dual optimal point `(x*, y*) = ((1, 1), (1/2, 2))` is fixed
by `lpPdhgStep` but moved by `lpPdhgStepPlusSign`. -/
theorem fin2MixedLP_plusSignStep_not_fixed :
    let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      sumCombine (!₂[(1 : ℝ) / 2] : EuclideanSpace ℝ (Fin 1)) (!₂[2] : EuclideanSpace ℝ (Fin 1))
    let τ : ℝ≥0 := (1 : ℝ≥0) / 4
    let σ : ℝ≥0 := (1 : ℝ≥0) / 4
    IsLagrangianSaddlePoint fin2MixedLP x y ∧
      (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ ^ 2 < 1 ∧
      lpPdhgStep fin2MixedLP τ σ 1 (x, y) = (x, y) ∧
      lpPdhgStepPlusSign fin2MixedLP τ σ 1 (x, y) ≠ (x, y) := by
  intro x y τ σ
  have hτ : (0 : ℝ≥0) < τ := by dsimp [τ]; norm_num
  have hσ : (0 : ℝ≥0) < σ := by dsimp [σ]; norm_num
  have hsad : IsLagrangianSaddlePoint fin2MixedLP x y := by
    have hx_feas : IsPrimalFeasible fin2MixedLP x := by
      refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
      · fin_cases i; simp [fin2MixedLP_G, fin2MixedLP_h, x]; norm_num
      · ext j; fin_cases j; simp [fin2MixedLP_A, fin2MixedLP_b, x]
      · fin_cases i
        · exact ⟨le_rfl, le_top⟩
        · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp [x])⟩
    let lam : EuclideanSpace ℝ (Fin 2) := !₂[(3 : ℝ) / 2, 0]
    have hlam_eq : lam =
        fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y := by
      rw [fin2MixedLP.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM,
        adjoint_matrixToEuclideanCLM]
      ext i; fin_cases i <;> simp [fin2MixedLP_c, fin2MixedLP_G, fin2MixedLP_A, lam, y] <;> norm_num
    have hy_box : y ∈ fin2MixedLP.dualBox := by
      rw [fin2MixedLP.mem_dualBox_iff]; intro i; fin_cases i; simp [y]
    have hlam_cone : ∀ i, lam i ∈ dualConeSet fin2MixedLP.l fin2MixedLP.u i := fun i ↦ by
      rw [mem_dualConeSet_iff_of_ne (isExtendedBox_fin2MixedLP i).2.1
        (isExtendedBox_fin2MixedLP i).2.2]
      fin_cases i
      · exact ⟨fun _ hb ↦ absurd hb (EReal.coe_ne_bot 1),
          fun hn _ ↦ by simp [lam] at hn; norm_num at hn⟩
      · exact ⟨fun hp _ ↦ by simp [lam] at hp, fun _ ht ↦ absurd ht (EReal.coe_ne_top 4)⟩
    have hprimal : primalObj fin2MixedLP x = 3 := by
      simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_two, Fin.isValue, fin2MixedLP_c, x]; norm_num
    have hterm0 : dualBoundTerm (fin2MixedLP.l 0) (fin2MixedLP.u 0) (lam 0) = (3 : ℝ) / 2 := by
      change dualBoundTerm ((1 : ℝ) : EReal) ⊤ ((3 : ℝ) / 2) = 3 / 2
      rw [dualBoundTerm_coe_top_of_nonneg (by norm_num)]; norm_num
    have hdual : dualObj fin2MixedLP y lam = 3 := by
      rw [dualObj_def, Fin.sum_univ_two, hterm0,
        show dualBoundTerm (fin2MixedLP.l 1) (fin2MixedLP.u 1) (lam 1) = 0 by simp [lam]]
      have hinn : inner ℝ fin2MixedLP.rhs y = (3 : ℝ) / 2 := by
        rw [inner_sum_eq_add, fin2MixedLP.sumLeft_rhs, fin2MixedLP.sumRight_rhs]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumLeft_apply, sumRight_apply,
          sumCombine_apply_inl, sumCombine_apply_inr, fin2MixedLP_h, fin2MixedLP_b, y]; norm_num
      rw [hinn]; norm_num
    exact isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mp
      (hlam_eq ▸ isPrimalDualOptimal_of_eq hx_feas ⟨hlam_eq, hy_box, hlam_cone⟩
        (hprimal.trans hdual.symm))
  have hstep : (τ : ℝ) * (σ : ℝ) * ‖matrixToEuclideanCLM fin2MixedLP.stackedMatrix‖ ^ 2 < 1 := by
    have hcoe : (τ : ℝ) * (σ : ℝ) = 1 / 16 := by simp [τ, σ]; norm_num
    rw [hcoe]; linarith [fin2MixedLP_opNorm_sq_le_six]
  have hfix : lpPdhgStep fin2MixedLP τ σ 1 (x, y) = (x, y) :=
    (lpPdhgStep_eq_self_iff_isPrimalDualOptimal isExtendedBox_fin2MixedLP hτ hσ 1 x y).mpr
      (isPrimalDualOptimal_iff_isLagrangianSaddlePoint.mpr hsad)
  refine ⟨hsad, hstep, hfix, fun hplus ↦ ?_⟩
  have h1 := congrArg (fun p ↦ p.1 1) hplus
  dsimp only [lpPdhgStepPlusSign] at h1
  rw [BoxProjection.extendedEuclideanBoxProj_apply] at h1
  have hadj1 : ((matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) 1 = -1 := by
    rw [fin2MixedLP.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM,
      adjoint_matrixToEuclideanCLM]
    simp [fin2MixedLP_G, fin2MixedLP_A, y]; norm_num
  have hval : (x - (τ : ℝ) • (fin2MixedLP.c +
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y)) 1 = (3 : ℝ) / 2 := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hadj1]
    change (1 : ℝ) - (1 / 4 : ℝ) * (-1 + -1) = 3 / 2
    norm_num
  change BoxProjection.extendedScalarBoxProj ⊥ ((4 : ℝ) : EReal)
    ((x - (τ : ℝ) • (fin2MixedLP.c +
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y)) 1) = x 1 at h1
  rw [hval, BoxProjection.extendedScalarBoxProj_bot_coe, min_eq_left (by norm_num),
    show x 1 = 1 from rfl] at h1
  norm_num at h1

/-- Negative witness on `fin2MixedLP` showing why `y ∈ P.dualBox` cannot be omitted from
`kktError_eq_zero_iff_isPrimalDualOptimal` and `satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal`:
at `x = (1, 1) ∈ P.primalBox` and `y = (-1, -1) ∉ P.dualBox`, `kktError P 1 x y = 0` and
`SatisfiesRelativeKKT P 0 x y`, yet `(x, y)` is not primal-dual optimal. -/
theorem exists_fin2_kktError_zero_outside_box :
    ∃ (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      x ∈ fin2MixedLP.primalBox ∧ y ∉ fin2MixedLP.dualBox ∧ y (.inl 0) < 0 ∧
      kktError fin2MixedLP 1 x y = 0 ∧ SatisfiesRelativeKKT fin2MixedLP 0 x y ∧
      ¬ IsPrimalDualOptimal fin2MixedLP x y
        (fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[-1] : EuclideanSpace ℝ (Fin 1)) (!₂[-1] : EuclideanSpace ℝ (Fin 1))
  have hx_box : x ∈ fin2MixedLP.primalBox := fun i ↦ by
    fin_cases i
    · exact ⟨le_rfl, le_top⟩
    · exact ⟨bot_le, EReal.coe_le_coe_iff.mpr (by simp [x])⟩
  have hy_neg : y (.inl 0) < 0 := by simp [y]
  have hy_not_box : y ∉ fin2MixedLP.dualBox := fun hmem ↦
    not_le_of_gt hy_neg (fin2MixedLP.mem_dualBox_iff.mp hmem 0)
  have hp0 : primalResidualSq fin2MixedLP x = 0 :=
    (primalResidualSq_eq_zero_iff fin2MixedLP x).mpr
      ⟨fun i ↦ by fin_cases i; simp [fin2MixedLP_G, fin2MixedLP_h, x]; norm_num,
       by ext j; fin_cases j; simp [fin2MixedLP_A, fin2MixedLP_b, x]⟩
  have hadj : fin2MixedLP.c - (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y =
      !₂[6, 0] := by
    rw [fin2MixedLP.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM,
      adjoint_matrixToEuclideanCLM]
    ext i; fin_cases i <;> simp [fin2MixedLP_c, fin2MixedLP_G, fin2MixedLP_A, y] <;> norm_num
  have hlam_cone : ∀ i, (fin2MixedLP.c -
      (matrixToEuclideanCLM fin2MixedLP.stackedMatrix).adjoint y) i ∈
      dualConeSet fin2MixedLP.l fin2MixedLP.u i := fun i ↦ by
    rw [hadj, mem_dualConeSet_iff_of_ne (isExtendedBox_fin2MixedLP i).2.1
      (isExtendedBox_fin2MixedLP i).2.2]
    fin_cases i
    · exact ⟨fun _ hb ↦ absurd hb (EReal.coe_ne_bot 1), fun hn _ ↦ by simp at hn; norm_num at hn⟩
    · exact ⟨fun hp _ ↦ by simp at hp, fun _ ht ↦ absurd ht (EReal.coe_ne_top 4)⟩
  have hlam_proj : dualMultiplierProj fin2MixedLP y = !₂[6, 0] :=
    ((dualMultiplierProj_eq_sub_adjoint_iff fin2MixedLP y).mpr hlam_cone).trans hadj
  have hd0 : dualResidualVec fin2MixedLP y = 0 := by
    rw [dualResidualVec_def, hadj, hlam_proj, sub_self]
  have hprimal : primalObj fin2MixedLP x = 3 := by
    simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Fin.isValue, fin2MixedLP_c, x]; norm_num
  have hdual : dualObj fin2MixedLP y (dualMultiplierProj fin2MixedLP y) = 3 := by
    have hterm0 : dualBoundTerm (fin2MixedLP.l 0) (fin2MixedLP.u 0)
        (dualMultiplierProj fin2MixedLP y 0) = 6 := by
      rw [hlam_proj]
      change dualBoundTerm ((1 : ℝ) : EReal) ⊤ 6 = 6
      rw [dualBoundTerm_coe_top_of_nonneg (by norm_num)]; norm_num
    have hterm1 : dualBoundTerm (fin2MixedLP.l 1) (fin2MixedLP.u 1)
        (dualMultiplierProj fin2MixedLP y 1) = 0 := by
      rw [hlam_proj]; simp
    have hinn : inner ℝ fin2MixedLP.rhs y = -3 := by
      rw [inner_sum_eq_add, fin2MixedLP.sumLeft_rhs, fin2MixedLP.sumRight_rhs]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, sumLeft_apply, sumRight_apply,
        sumCombine_apply_inl, sumCombine_apply_inr, fin2MixedLP_h, fin2MixedLP_b, y]; norm_num
    rw [dualObj_def, Fin.sum_univ_two, hterm0, hterm1, hinn]; norm_num
  have hkkt1 : kktError fin2MixedLP 1 x y = 0 := by
    rw [kktError_def, hp0, hd0, hdual, hprimal]; simp
  have hrel0 : SatisfiesRelativeKKT fin2MixedLP 0 x y := by
    rw [satisfiesRelativeKKT_iff, dualityGapResidual, hdual, hprimal, primalResidualNorm_eq_sqrt,
      hp0, hd0]
    simp
  refine ⟨x, y, hx_box, hy_not_box, hy_neg, hkkt1, hrel0, fun hopt ↦
    hy_not_box hopt.2.1.1.2.1⟩

/-- Negative witness on an explicit `GeneralLP 1 1 2` (with valid `IsExtendedBox` and a
primal-dual optimal solution) showing why `x ∈ P.primalBox` cannot be omitted from
`kktError_eq_zero_iff_isPrimalDualOptimal` and `satisfiesRelativeKKT_zero_iff_isPrimalDualOptimal`:
at `x = (1, 2) ∉ P.primalBox` and `y = (1, 0) ∈ P.dualBox`, `kktError P 1 x y = 0` and
`SatisfiesRelativeKKT P 0 x y`, yet `(x, y)` is not primal-dual optimal. -/
theorem exists_fin2_kktError_zero_outside_primalBox :
    ∃ (P : GeneralLP 1 1 2) (x : EuclideanSpace ℝ (Fin 2))
      (y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)),
      BoxProjection.IsExtendedBox P.l P.u ∧
      (∃ xStar yStar lamStar, IsPrimalDualOptimal P xStar yStar lamStar) ∧
      x ∉ P.primalBox ∧ y ∈ P.dualBox ∧
      kktError P 1 x y = 0 ∧ SatisfiesRelativeKKT P 0 x y ∧
      ¬ IsPrimalDualOptimal P x y (P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y) := by
  let P : GeneralLP 1 1 2 :=
    { G := Matrix.of ![![1, 0]]
      A := Matrix.of ![![0, 0]]
      c := !₂[1, -1]
      h := !₂[0]
      b := !₂[0]
      l := ![⊥, ⊥]
      u := ![⊤, ((1 : ℝ) : EReal)] }
  have hBox : BoxProjection.IsExtendedBox P.l P.u := fun i ↦ by
    fin_cases i
    · exact ⟨bot_le, bot_ne_top, top_ne_bot⟩
    · exact ⟨bot_le, bot_ne_top, EReal.coe_ne_bot 1⟩
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let y : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
    sumCombine (!₂[1] : EuclideanSpace ℝ (Fin 1)) (!₂[0] : EuclideanSpace ℝ (Fin 1))
  let lam : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  have hy_box : y ∈ P.dualBox := by
    rw [P.mem_dualBox_iff]; intro i; fin_cases i; simp [y]
  have hadj : P.c - (matrixToEuclideanCLM P.stackedMatrix).adjoint y = lam := by
    rw [P.adjoint_stackedMatrix_apply, adjoint_matrixToEuclideanCLM, adjoint_matrixToEuclideanCLM]
    ext i; fin_cases i <;> simp [P, lam, y]
  have hlam_cone : ∀ i, lam i ∈ dualConeSet P.l P.u i := fun i ↦ by
    rw [mem_dualConeSet_iff_of_ne (hBox i).2.1 (hBox i).2.2]
    fin_cases i
    · exact ⟨fun hp _ ↦ by simp [lam] at hp, fun hn _ ↦ by simp [lam] at hn⟩
    · exact ⟨fun hp _ ↦ by simp [lam] at hp; norm_num at hp,
        fun _ ht ↦ absurd ht (EReal.coe_ne_top 1)⟩
  have hxStar_feas : IsPrimalFeasible P xStar := by
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · fin_cases i; simp [P, xStar]
    · ext j; fin_cases j; simp [P, xStar]
    · fin_cases i
      · exact ⟨bot_le, le_top⟩
      · exact ⟨bot_le, le_rfl⟩
  have hxStar_obj : primalObj P xStar = -1 := by
    simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Fin.isValue, P, xStar]; norm_num
  have hdual_obj : dualObj P y lam = -1 := by
    have hterm0 : dualBoundTerm (P.l 0) (P.u 0) (lam 0) = 0 := by simp [lam]
    have hterm1 : dualBoundTerm (P.l 1) (P.u 1) (lam 1) = -1 := by
      change dualBoundTerm ⊥ ((1 : ℝ) : EReal) (-1) = -1
      rw [dualBoundTerm_bot_coe_of_nonpos (by norm_num)]; norm_num
    have hinn : inner ℝ P.rhs y = 0 := by
      rw [inner_sum_eq_add, P.sumLeft_rhs, P.sumRight_rhs]
      simp [PiLp.inner_apply, P, y]
    rw [dualObj_def, Fin.sum_univ_two, hterm0, hterm1, hinn]; norm_num
  have hoptStar : IsPrimalDualOptimal P xStar y lam :=
    isPrimalDualOptimal_of_eq hxStar_feas ⟨hadj.symm, hy_box, hlam_cone⟩
      (hxStar_obj.trans hdual_obj.symm)
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 2]
  have hx_not_box : x ∉ P.primalBox := fun hmem ↦ by
    have h1 : ((2 : ℝ) : EReal) ≤ ((1 : ℝ) : EReal) := (hmem 1).2
    rw [EReal.coe_le_coe_iff] at h1; norm_num at h1
  have hp0 : primalResidualSq P x = 0 :=
    (primalResidualSq_eq_zero_iff P x).mpr
      ⟨fun i ↦ by fin_cases i; simp [P, x], by ext j; fin_cases j; simp [P, x]⟩
  have hlam_proj : dualMultiplierProj P y = lam :=
    ((dualMultiplierProj_eq_sub_adjoint_iff P y).mpr (hadj ▸ hlam_cone)).trans hadj
  have hd0 : dualResidualVec P y = 0 := by
    rw [dualResidualVec_def, hadj, hlam_proj, sub_self]
  have hx_obj : primalObj P x = -1 := by
    simp only [primalObj_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Fin.sum_univ_two, Fin.isValue, P, x]; norm_num
  have hkkt1 : kktError P 1 x y = 0 := by
    rw [kktError_def, hp0, hd0, hlam_proj, hdual_obj, hx_obj]; simp
  have hrel0 : SatisfiesRelativeKKT P 0 x y := by
    rw [satisfiesRelativeKKT_iff, dualityGapResidual, hlam_proj, hdual_obj, hx_obj,
      primalResidualNorm_eq_sqrt, hp0, hd0]
    simp
  exact ⟨P, x, y, hBox, ⟨xStar, y, lam, hoptStar⟩, hx_not_box, hy_box, hkkt1, hrel0,
    fun hopt ↦ hx_not_box hopt.1.1.2.2⟩

end Witnesses

end Papers.arxiv_2508_16806

end
