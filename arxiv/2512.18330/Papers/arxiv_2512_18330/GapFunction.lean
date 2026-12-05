module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tatiana Tatarenko and Lucas Wey Hacker, "Learning Generalized Nash Equilibria in Non-Monotone Games
with Quadratic Costs", arXiv:2512.18330 (v1), https://arxiv.org/abs/2512.18330. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2512_18330/README.md. -/

public import Papers.arxiv_2512_18330.Game

/-!
# Primal-Dual Gap Function, Polyak--Łojasiewicz Inequality, and Orthogonal Splitting

This module formalizes the second half of Section 2 of Tatiana Tatarenko and Lucas Wey Hacker,
*"Learning Generalized Nash Equilibria in Non-Monotone Games with Quadratic Costs"*
(`arXiv:2512.18330v1`): the local and global primal-dual gap functions (`\eqref{eq:DOP}`,
`\eqref{eq:2p}`, `\eqref{eq:sum}`), the stacked least-squares representation `F(z) = ‖G z + e‖^2`
(`\eqref{eq:F}`), the exact gap gradient and Hessian, Lipschitz smoothness, the
Polyak--Łojasiewicz inequality (`\eqref{eq:PL}`, `\eqref{eq:mu}`), deterministic first-order PL
linear convergence, and the orthogonal range/kernel splitting of the gap
Hessian.

## Main declarations

- `Papers.arxiv_2512_18330.QuadraticGNEGame.localGradSq`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localConstraintSq`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localGap`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap`.
- `Papers.arxiv_2512_18330.QuadraticGNEGame.stackedMatrix`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.stackedOffset`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_eq_norm_sq_stacked`.
- `Papers.arxiv_2512_18330.QuadraticGNEGame.gapGrad`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gapHessian`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_lipschitz_smooth`.
- `Papers.arxiv_2512_18330.QuadraticGNEGame.muF`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_polyakLojasiewicz`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_gd_step_le`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_gd_iterate_le_pow`.
- `Papers.arxiv_2512_18330.QuadraticGNEGame.orthogonal_range_gapHessian`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.starProjection_range_add_ker_gapHessian`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.starProjection_range_comm_gapHessian`.

## Source correspondence

Anchored to `main.tex`:

- `\eqref{eq:DOP}`, `\eqref{eq:2p}`, `\eqref{eq:sum}`, `\eqref{eq:F}`:
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localGradSq`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localConstraintSq`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localGap`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_eq_norm_sq_stacked`.
- `\eqref{eq:PL}`, `\eqref{eq:mu}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.muF`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_polyakLojasiewicz`.
- `\label{rem:1oa}`: `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_gd_step_le`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.gap_gd_iterate_le_pow`.
- `\eqref{eq:Delta1}`, `\eqref{eq:nab_h}`:
  `Papers.arxiv_2512_18330.QuadraticGNEGame.localConstraintSq_add_sub_sub`,
  `Papers.arxiv_2512_18330.QuadraticGNEGame.playerBlock_primalPart_gapGrad_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix InnerProductSpace Filter Topology
open scoped RealInnerProductSpace BigOperators Gradient Topology

namespace Papers.arxiv_2512_18330

private theorem inner_toEuclideanLin_transpose {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) (x : EuclideanSpace ℝ β)
    (y : EuclideanSpace ℝ α) : ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, Mᵀ.toEuclideanLin y⟫_ℝ := by
  have hct : Mᵀ = Mᴴ := by ext; simp
  rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact (LinearMap.adjoint_inner_right M.toEuclideanLin x y).symm

private theorem inner_toEuclideanLin_right {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix α β ℝ) (y : EuclideanSpace ℝ α)
    (x : EuclideanSpace ℝ β) : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪Mᵀ.toEuclideanLin y, x⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_transpose, real_inner_comm]

private theorem hasGradientAt_of_quadratic_remainder {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {g x : E} {C : ℝ}
    (hrem : ∀ h : E, |f (x + h) - f x - ⟪g, h⟫_ℝ| ≤ C * ‖h‖ ^ 2) : HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have h1 : (fun h : E ↦ f (x + h) - f x - ⟪g, h⟫_ℝ) =O[𝓝 0] (fun h : E ↦ ‖h‖ ^ 2) :=
    Asymptotics.IsBigO.of_bound C <| Filter.Eventually.of_forall fun h ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using hrem h
  exact h1.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)

namespace QuadraticGNEGame

section GapSection

variable {n d : ℕ} {m : Fin n → ℕ} (Γ : QuadraticGNEGame n d m)

/-! ### Local Objectives, Primal-Dual Gap Function, and Stacked System -/

/-- Player `i`'s squared stationarity residual `h_i(x, λ^i) = ‖∇_{x^i} L_i(x, λ^i)‖^2`
(`\eqref{eq:2p}`). -/
noncomputable def localGradSq (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) : ℝ := ‖Γ.gradLagrangianBlock i x lam_i‖ ^ 2

theorem localGradSq_def (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.localGradSq i x lam_i = ‖Γ.gradLagrangianBlock i x lam_i‖ ^ 2 := rfl

/-- Player `i`'s squared constraint violation `c_i(x) = ‖A_i x - b_i‖^2` (`\eqref{eq:2p}`). -/
noncomputable def localConstraintSq (i : Fin n) (x : ActionSpace n d) : ℝ :=
  ‖Γ.constraintResidual i x‖ ^ 2

theorem localConstraintSq_def (i : Fin n) (x : ActionSpace n d) :
    Γ.localConstraintSq i x = ‖Γ.constraintResidual i x‖ ^ 2 := rfl

/-- Player `i`'s local gap contribution `f_i(x, λ^i) = h_i(x, λ^i) + c_i(x)` (`\eqref{eq:DOP}`). -/
noncomputable def localGap (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) : ℝ := Γ.localGradSq i x lam_i + Γ.localConstraintSq i x

theorem localGap_def (i : Fin n) (x : ActionSpace n d)
    (lam_i : EuclideanSpace ℝ (Fin (m i))) :
    Γ.localGap i x lam_i = Γ.localGradSq i x lam_i + Γ.localConstraintSq i x := rfl

/-- Global primal-dual gap function `F(z) = ∑_i f_i(x, λ^i)`
(`\eqref{eq:DOP}`, `\eqref{eq:sum}`). -/
noncomputable def gap (z : PrimalDualSpace n d m) : ℝ :=
  ∑ i : Fin n, Γ.localGap i (primalPart z) (dualBlock (dualPart z) i)

theorem gap_def (z : PrimalDualSpace n d m) :
    Γ.gap z = ∑ i : Fin n, Γ.localGap i (primalPart z) (dualBlock (dualPart z) i) := rfl

/-- Nonnegativity of the gap function `F(z) ≥ 0`. -/
theorem gap_nonneg (z : PrimalDualSpace n d m) : 0 ≤ Γ.gap z :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Vanishing of `gap` characterizes KKT primal-dual pairs. -/
theorem gap_eq_zero_iff_isKKT (z : PrimalDualSpace n d m) :
    Γ.gap z = 0 ↔ Γ.IsKKT (primalPart z) (dualPart z) := by
  have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ Γ.localGap i (primalPart z) (dualBlock (dualPart z) i) :=
    fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [gap_def, Finset.sum_eq_zero_iff_of_nonneg hnn, isKKT_def]
  refine forall_congr' fun i ↦ ?_
  simp only [Finset.mem_univ, forall_true_left, localGap_def, localGradSq_def,
    localConstraintSq_def]
  constructor
  · intro h
    have h1 : ‖Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i)‖,
        sq_nonneg ‖Γ.constraintResidual i (primalPart z)‖]
    have h2 : ‖Γ.constraintResidual i (primalPart z)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i)‖,
        sq_nonneg ‖Γ.constraintResidual i (primalPart z)‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- Under `IsStandingGame`, `x` is a GNE if and only if `gap (mkPrimalDual x lam) = 0` for some
dual multiplier `lam`. -/
theorem isGNE_iff_exists_gap_eq_zero (hStand : Γ.IsStandingGame) (x : ActionSpace n d) :
    Γ.IsGNE x ↔ ∃ lam : DualSpace m, Γ.gap (mkPrimalDual x lam) = 0 := by
  rw [Γ.isGNE_iff_exists_isKKT hStand]
  refine exists_congr fun lam ↦ ?_
  rw [Γ.gap_eq_zero_iff_isKKT, primalPart_mkPrimalDual, dualPart_mkPrimalDual]

/-- Exact two-point symmetric difference identity for the squared constraint violation
`c_i(x) = ‖A_i x - b_i‖^2` (`\eqref{eq:Delta1}`): for `σ ≠ 0`,
`(c_i(x + σ η) - c_i(x - σ η)) / (2 σ) = ⟨2 A_i^T (A_i x - b_i), η⟩`. -/
theorem localConstraintSq_add_sub_sub (i : Fin n) (x η : ActionSpace n d) {σ : ℝ} (hσ : σ ≠ 0) :
    (Γ.localConstraintSq i (x + σ • η) - Γ.localConstraintSq i (x - σ • η)) / (2 * σ) =
      ⟪(2 : ℝ) • (Γ.A i)ᵀ.toEuclideanLin (Γ.constraintResidual i x), η⟫_ℝ := by
  let r₀ := Γ.constraintResidual i x
  let v := (Γ.A i).toEuclideanLin η
  have hpos : Γ.constraintResidual i (x + σ • η) = r₀ + σ • v := by
    simp only [r₀, v, constraintResidual_def, map_add, map_smul]; abel
  have hneg : Γ.constraintResidual i (x - σ • η) = r₀ - σ • v := by
    simp only [r₀, v, constraintResidual_def, map_sub, map_smul]; abel
  have hsq1 : ‖r₀ + σ • v‖ ^ 2 = ‖r₀‖ ^ 2 + 2 * σ * ⟪r₀, v⟫_ℝ + σ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
  have hsq2 : ‖r₀ - σ • v‖ ^ 2 = ‖r₀‖ ^ 2 - 2 * σ * ⟪r₀, v⟫_ℝ + σ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]; ring
  have hadj : ⟪(2 : ℝ) • (Γ.A i)ᵀ.toEuclideanLin r₀, η⟫_ℝ = 2 * ⟪r₀, v⟫_ℝ := by
    rw [inner_smul_left, RCLike.conj_to_real, ← inner_toEuclideanLin_right]
  rw [localConstraintSq_def, localConstraintSq_def, hpos, hneg, hsq1, hsq2, hadj]
  have hdiff : (‖r₀‖ ^ 2 + 2 * σ * ⟪r₀, v⟫_ℝ + σ ^ 2 * ‖v‖ ^ 2) -
      (‖r₀‖ ^ 2 - 2 * σ * ⟪r₀, v⟫_ℝ + σ ^ 2 * ‖v‖ ^ 2) = (2 * σ) * (2 * ⟪r₀, v⟫_ℝ) := by ring
  rw [hdiff, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hσ)]

/-- Stacked linear system matrix `G` (`\eqref{eq:F}`) with top blocks `[H_stk, A_blk^T]` and bottom
blocks `[A_stk, 0]`. -/
noncomputable def stackedMatrix :
    Matrix ((Fin n × Fin d) ⊕ (Σ i : Fin n, Fin (m i)))
      ((Fin n × Fin d) ⊕ (Σ i : Fin n, Fin (m i))) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | Sum.inl (i, a), Sum.inl p => Γ.H i a p
    | Sum.inl (i, a), Sum.inr ⟨j, l⟩ => if h : j = i then Γ.A i (h ▸ l) (i, a) else 0
    | Sum.inr ⟨i, l⟩, Sum.inl p => Γ.A i l p
    | Sum.inr _, Sum.inr _ => 0

theorem stackedMatrix_def :
    Γ.stackedMatrix =
      Matrix.of fun row col ↦
        match row, col with
        | Sum.inl (i, a), Sum.inl p => Γ.H i a p
        | Sum.inl (i, a), Sum.inr ⟨j, l⟩ => if h : j = i then Γ.A i (h ▸ l) (i, a) else 0
        | Sum.inr ⟨i, l⟩, Sum.inl p => Γ.A i l p
        | Sum.inr _, Sum.inr _ => 0 := rfl

/-- Stacked affine offset vector `e = [r_stk, -b_stk]` (`\eqref{eq:F}`). -/
noncomputable def stackedOffset : PrimalDualSpace n d m :=
  mkPrimalDual (WithLp.toLp 2 fun p ↦ Γ.r p.1 p) (WithLp.toLp 2 fun q ↦ -Γ.b q.1 q.2)

theorem stackedOffset_def :
    Γ.stackedOffset =
      mkPrimalDual (WithLp.toLp 2 fun p ↦ Γ.r p.1 p)
        (WithLp.toLp 2 fun q ↦ -Γ.b q.1 q.2) := rfl

/-- Primal block `i` of `G z + e` equals `∇_{x^i} L_i(x, λ^i)`. -/
theorem playerBlock_primalPart_stacked_eq (z : PrimalDualSpace n d m) (i : Fin n) :
    playerBlock (primalPart (Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset)) i =
      Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i) := by
  ext a
  simp only [playerBlock_apply, primalPart_add, PiLp.add_apply, primalPart_apply,
    Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_sigma, stackedMatrix_def, Matrix.of_apply, stackedOffset_def, mkPrimalDual_inl,
    gradLagrangianBlock_def, gradCostBlock_def, Matrix.transpose_apply, blockA_apply]
  have hdual_sum :
      (∑ x : Fin n, ∑ y : Fin (m x),
        (if h : x = i then Γ.A i (h ▸ y) (i, a) else 0) * z (Sum.inr ⟨x, y⟩)) =
      ∑ l : Fin (m i), Γ.A i l (i, a) * z (Sum.inr ⟨i, l⟩) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdual_sum]; simp only [dualBlock_apply, dualPart_apply]; ring

/-- Dual block `i` of `G z + e` equals `A_i x - b_i`. -/
theorem dualBlock_dualPart_stacked_eq (z : PrimalDualSpace n d m) (i : Fin n) :
    dualBlock (dualPart (Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset)) i =
      Γ.constraintResidual i (primalPart z) := by
  ext l
  simp only [dualBlock_apply, dualPart_add, PiLp.add_apply, dualPart_apply, Matrix.ofLp_toLpLin,
    Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, stackedMatrix_def,
    Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero, stackedOffset_def,
    mkPrimalDual_inr, constraintResidual_def, PiLp.sub_apply, primalPart_apply]
  ring

/-- Stacked least-squares identity `F(z) = ‖G z + e‖^2` (`\eqref{eq:F}`). -/
theorem gap_eq_norm_sq_stacked (z : PrimalDualSpace n d m) :
    Γ.gap z = ‖Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset‖ ^ 2 := by
  set w := Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset
  rw [← mkPrimalDual_primalPart_dualPart w, norm_sq_mkPrimalDual,
    norm_sq_actionSpace_eq_sum_playerBlock, norm_sq_dualSpace_eq_sum_dualBlock,
    ← Finset.sum_add_distrib, gap_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localGap_def, localGradSq_def, localConstraintSq_def,
    Γ.playerBlock_primalPart_stacked_eq z i, Γ.dualBlock_dualPart_stacked_eq z i]

/-! ### Gap Gradient, Hessian, Block Formulas, PL Inequality, and Orthogonal Splitting -/

/-- Hessian matrix `H = 2 G^T G` of the quadratic gap function `F(z) = ‖G z + e‖^2`. -/
noncomputable def gapHessian :
    Matrix ((Fin n × Fin d) ⊕ (Σ i : Fin n, Fin (m i)))
      ((Fin n × Fin d) ⊕ (Σ i : Fin n, Fin (m i))) ℝ :=
  (2 : ℝ) • (Γ.stackedMatrixᵀ * Γ.stackedMatrix)

theorem gapHessian_def : Γ.gapHessian = (2 : ℝ) • (Γ.stackedMatrixᵀ * Γ.stackedMatrix) := rfl

/-- Exact gradient `∇ F(z) = 2 G^T (G z + e)` of the gap function `F`. -/
noncomputable def gapGrad (z : PrimalDualSpace n d m) : PrimalDualSpace n d m :=
  (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin (Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset)

theorem gapGrad_def (z : PrimalDualSpace n d m) :
    Γ.gapGrad z =
      (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin
        (Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset) := rfl

theorem gapGrad_eq_gapHessian_add (z : PrimalDualSpace n d m) :
    Γ.gapGrad z =
      Γ.gapHessian.toEuclideanLin z +
        (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin Γ.stackedOffset := by
  simp [gapGrad_def, gapHessian_def, smul_add]

theorem gapGrad_sub_gapGrad (z₁ z₂ : PrimalDualSpace n d m) :
    Γ.gapGrad z₁ - Γ.gapGrad z₂ = Γ.gapHessian.toEuclideanLin (z₁ - z₂) := by
  rw [gapGrad_eq_gapHessian_add, gapGrad_eq_gapHessian_add, add_sub_add_right_eq_sub, ← map_sub]

/-- Exact second-order expansion `F(z + v) = F(z) + ⟨∇ F(z), v⟩ + ‖G v‖^2`. -/
theorem gap_add_eq (z v : PrimalDualSpace n d m) :
    Γ.gap (z + v) =
      Γ.gap z + ⟪Γ.gapGrad z, v⟫_ℝ + ‖Γ.stackedMatrix.toEuclideanLin v‖ ^ 2 := by
  rw [gap_eq_norm_sq_stacked, gap_eq_norm_sq_stacked, map_add, add_right_comm _ _ Γ.stackedOffset,
    norm_add_sq_real]
  have hadj : 2 * ⟪Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset,
      Γ.stackedMatrix.toEuclideanLin v⟫_ℝ = ⟪Γ.gapGrad z, v⟫_ℝ := by
    rw [gapGrad_def, inner_smul_left, RCLike.conj_to_real, ← inner_toEuclideanLin_right]
  linarith

/-- `F` has Euclidean gradient `gapGrad z` at every `z`. -/
theorem hasGradientAt_gap (z : PrimalDualSpace n d m) :
    HasGradientAt Γ.gap (Γ.gapGrad z) z := by
  let G := Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap
  refine hasGradientAt_of_quadratic_remainder (C := ‖G‖ ^ 2) fun v ↦ ?_
  have hexp := Γ.gap_add_eq z v
  have hdiff : Γ.gap (z + v) - Γ.gap z - ⟪Γ.gapGrad z, v⟫_ℝ = ‖G v‖ ^ 2 := by
    change _ = ‖Γ.stackedMatrix.toEuclideanLin v‖ ^ 2; linarith
  rw [hdiff, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm v) 2

/-- Global Lipschitz smoothness upper bound for `gap` with explicit constant `L_F = 2 ‖G‖^2`. -/
theorem gap_lipschitz_smooth (z v : PrimalDualSpace n d m) :
    let LF := 2 * ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap‖ ^ 2
    Γ.gap (z + v) ≤ Γ.gap z + ⟪Γ.gapGrad z, v⟫_ℝ + (LF / 2) * ‖v‖ ^ 2 ∧
      ‖Γ.gapGrad (z + v) - Γ.gapGrad z‖ ≤ LF * ‖v‖ := by
  let G := Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap
  let Gt := Γ.stackedMatrixᵀ.toEuclideanLin.toContinuousLinearMap
  have hadj_norm : ‖Gt‖ = ‖G‖ := by
    have hct : Γ.stackedMatrixᵀ = Γ.stackedMatrixᴴ := by ext; simp
    have hlin : Γ.stackedMatrixᵀ.toEuclideanLin = Γ.stackedMatrix.toEuclideanLin.adjoint := by
      rw [hct, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have heq : Gt = G.adjoint := by
      apply ContinuousLinearMap.ext; intro x
      exact congr_fun (congr_arg DFunLike.coe hlin) x
    rw [heq, ContinuousLinearMap.adjoint.norm_map]
  constructor
  · rw [Γ.gap_add_eq z v]
    have hGv : ‖G v‖ ^ 2 ≤ ‖G‖ ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm v) 2
    change Γ.gap z + ⟪Γ.gapGrad z, v⟫_ℝ + ‖G v‖ ^ 2 ≤
      Γ.gap z + ⟪Γ.gapGrad z, v⟫_ℝ + (2 * ‖G‖ ^ 2 / 2) * ‖v‖ ^ 2
    linarith
  · have hsub : Γ.gapGrad (z + v) - Γ.gapGrad z = (2 : ℝ) • Gt (G v) := by
      rw [Γ.gapGrad_sub_gapGrad (z + v) z, add_sub_cancel_left]
      simp [gapHessian_def, Gt, G]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      2 * ‖Gt (G v)‖ ≤ 2 * (‖Gt‖ * ‖G v‖) :=
        mul_le_mul_of_nonneg_left (Gt.le_opNorm (G v)) (by norm_num)
      _ ≤ 2 * (‖G‖ * (‖G‖ * ‖v‖)) := by
        rw [hadj_norm]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg G)) (by norm_num)
      _ = (2 * ‖G‖ ^ 2) * ‖v‖ := by ring

/-- Explicit primal formula for `∇_x F(z)`. -/
theorem primalPart_gapGrad_eq (z : PrimalDualSpace n d m) :
    primalPart (Γ.gapGrad z) =
      (2 : ℝ) • ∑ j : Fin n,
        ((Γ.H j)ᵀ.toEuclideanLin (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j))
          + (Γ.A j)ᵀ.toEuclideanLin (Γ.constraintResidual j (primalPart z))) := by
  apply ext_inner_right ℝ; intro v
  let w := Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset
  have h1 : ⟪primalPart (Γ.gapGrad z), v⟫_ℝ =
      2 * ⟪w, Γ.stackedMatrix.toEuclideanLin (mkPrimalDual v 0)⟫_ℝ := by
    have hmk : ⟪primalPart (Γ.gapGrad z), v⟫_ℝ = ⟪Γ.gapGrad z, mkPrimalDual v 0⟫_ℝ := by
      conv_rhs => rw [← mkPrimalDual_primalPart_dualPart (Γ.gapGrad z), inner_mkPrimalDual,
        inner_zero_right, add_zero]
    rw [hmk, gapGrad_def, inner_smul_left, RCLike.conj_to_real, ← inner_toEuclideanLin_right]
  rw [h1]
  let u := Γ.stackedMatrix.toEuclideanLin (mkPrimalDual v 0)
  have hu_top : ∀ j : Fin n, playerBlock (primalPart u) j = (Γ.H j).toEuclideanLin v := by
    intro j; ext a
    simp [u, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, stackedMatrix_def]
  have hu_bot : ∀ j : Fin n, dualBlock (dualPart u) j = (Γ.A j).toEuclideanLin v := by
    intro j; ext l
    simp [u, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, stackedMatrix_def]
  change 2 * ⟪w, u⟫_ℝ = _
  rw [← mkPrimalDual_primalPart_dualPart w, ← mkPrimalDual_primalPart_dualPart u,
    inner_mkPrimalDual, inner_actionSpace_eq_sum_playerBlock,
    inner_dualSpace_eq_sum_dualBlock, ← Finset.sum_add_distrib, inner_smul_left,
    RCLike.conj_to_real, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Γ.playerBlock_primalPart_stacked_eq z j, Γ.dualBlock_dualPart_stacked_eq z j,
    hu_top j, hu_bot j, inner_add_left, inner_toEuclideanLin_right, inner_toEuclideanLin_right]

/-- Explicit player-block formula for `∇_{x^i} F(z)` (`\eqref{eq:nab_h}`). -/
theorem playerBlock_primalPart_gapGrad_eq (z : PrimalDualSpace n d m) (i : Fin n) :
    playerBlock (primalPart (Γ.gapGrad z)) i =
      (2 : ℝ) • ∑ j : Fin n,
        (playerBlock
          ((Γ.H j)ᵀ.toEuclideanLin
            (Γ.gradLagrangianBlock j (primalPart z) (dualBlock (dualPart z) j))) i +
        playerBlock ((Γ.A j)ᵀ.toEuclideanLin (Γ.constraintResidual j (primalPart z))) i) := by
  rw [Γ.primalPart_gapGrad_eq z, playerBlock_smul, ← playerBlockLM_apply, map_sum]
  simp [playerBlockLM_apply]

/-- Explicit dual block formula `∇_{λ^i} F(z) = 2 A_{i(i,:)} ∇_{x^i} L_i(x, λ^i)`. -/
theorem dualBlock_dualPart_gapGrad_eq (z : PrimalDualSpace n d m) (i : Fin n) :
    dualBlock (dualPart (Γ.gapGrad z)) i =
      (2 : ℝ) • (Γ.blockA i).toEuclideanLin
        (Γ.gradLagrangianBlock i (primalPart z) (dualBlock (dualPart z) i)) := by
  apply ext_inner_right ℝ; intro mu_i
  let mu : DualSpace m := mkDualSpace fun j ↦ if h : j = i then h ▸ mu_i else 0
  let w := Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset
  have h1 : ⟪dualBlock (dualPart (Γ.gapGrad z)) i, mu_i⟫_ℝ =
      2 * ⟪w, Γ.stackedMatrix.toEuclideanLin (mkPrimalDual 0 mu)⟫_ℝ := by
    have hmu : ⟪dualPart (Γ.gapGrad z), mu⟫_ℝ =
        ⟪dualBlock (dualPart (Γ.gapGrad z)) i, mu_i⟫_ℝ := by
      rw [inner_dualSpace_eq_sum_dualBlock, Finset.sum_eq_single i]
      · simp [mu]
      · intro j _ hj; simp [mu, hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hmk : ⟪dualPart (Γ.gapGrad z), mu⟫_ℝ = ⟪Γ.gapGrad z, mkPrimalDual 0 mu⟫_ℝ := by
      conv_rhs => rw [← mkPrimalDual_primalPart_dualPart (Γ.gapGrad z), inner_mkPrimalDual,
        inner_zero_right, zero_add]
    rw [← hmu, hmk, gapGrad_def, inner_smul_left, RCLike.conj_to_real,
      ← inner_toEuclideanLin_right]
  rw [h1]
  let u := Γ.stackedMatrix.toEuclideanLin (mkPrimalDual 0 mu)
  have hu_bot : dualPart u = 0 := by
    ext ⟨j, l⟩
    simp [u, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, stackedMatrix_def]
  have hu_top_same : playerBlock (primalPart u) i = (Γ.blockA i)ᵀ.toEuclideanLin mu_i := by
    ext a
    simp only [u, playerBlock_apply, primalPart_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, stackedMatrix_def,
      Matrix.of_apply, mkPrimalDual_inl, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, mkPrimalDual_inr, Matrix.transpose_apply, blockA_apply]
    rw [Finset.sum_eq_single i]
    · simp [mu]
    · intro k _ hk; simp [hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hu_top_ne : ∀ j : Fin n, j ≠ i → playerBlock (primalPart u) j = 0 := by
    intro j hj; ext a
    simp only [u, playerBlock_apply, primalPart_apply, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma, stackedMatrix_def,
      Matrix.of_apply, mkPrimalDual_inl, PiLp.zero_apply, mul_zero, Finset.sum_const_zero,
      zero_add, mkPrimalDual_inr]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    by_cases hkj : k = j
    · subst hkj; simp [mu, hj]
    · simp [hkj]
  change 2 * ⟪w, u⟫_ℝ = _
  rw [← mkPrimalDual_primalPart_dualPart w, ← mkPrimalDual_primalPart_dualPart u, hu_bot,
    inner_mkPrimalDual, inner_zero_right, add_zero, inner_actionSpace_eq_sum_playerBlock,
    Finset.sum_eq_single i]
  · rw [Γ.playerBlock_primalPart_stacked_eq z i, hu_top_same, inner_smul_left,
      RCLike.conj_to_real, inner_toEuclideanLin_transpose]
  · intro j _ hj; rw [hu_top_ne j hj, inner_zero_right]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Polyak--Łojasiewicz modulus `μ_F = 2 (σ_min^+(G))^2` (`\eqref{eq:mu}`). -/
noncomputable def muF : ℝ := 2 * (smallestPosSingularValue Γ.stackedMatrix) ^ 2

theorem muF_def : Γ.muF = 2 * (smallestPosSingularValue Γ.stackedMatrix) ^ 2 := rfl

theorem muF_nonneg : 0 ≤ Γ.muF := by rw [muF_def]; positivity

theorem muF_pos_of_stackedMatrix_ne_zero (hG : Γ.stackedMatrix ≠ 0) : 0 < Γ.muF := by
  rw [muF_def]
  exact mul_pos two_pos (sq_pos_of_pos (smallestPosSingularValue_pos_of_ne_zero hG))

theorem isSymm_gapHessian : Γ.gapHessian.IsSymm := by
  rw [gapHessian_def]; ext i j; simp [Matrix.mul_apply, mul_comm]

theorem isSymmetric_gapHessian : Γ.gapHessian.toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr Γ.isSymm_gapHessian)

/-- Quadratic form identity `⟪u, H u⟫ = 2 ‖G u‖^2` for `H = 2 G^T G`. -/
theorem inner_gapHessian_eq_two_mul_norm_sq (u : PrimalDualSpace n d m) :
    ⟪u, Γ.gapHessian.toEuclideanLin u⟫_ℝ = 2 * ‖Γ.stackedMatrix.toEuclideanLin u‖ ^ 2 := by
  have happ : Γ.gapHessian.toEuclideanLin u =
      (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin (Γ.stackedMatrix.toEuclideanLin u) := by
    simp [gapHessian_def]
  rw [happ, inner_smul_right, ← inner_toEuclideanLin_transpose, real_inner_self_eq_norm_sq]

/-- Equality of kernels `ker(H) = ker(G)` for `H = 2 G^T G`. -/
theorem ker_gapHessian_eq_ker_stackedMatrix :
    LinearMap.ker Γ.gapHessian.toEuclideanLin = LinearMap.ker Γ.stackedMatrix.toEuclideanLin := by
  ext v; simp only [LinearMap.mem_ker]
  constructor
  · intro hv
    have h0 : ⟪v, Γ.gapHessian.toEuclideanLin v⟫_ℝ = 0 := by rw [hv, inner_zero_right]
    rw [Γ.inner_gapHessian_eq_two_mul_norm_sq] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  · intro hv; simp [gapHessian_def, hv]

/-- Invariance of `gap` under translations along `ker(gapHessian)`. -/
theorem gap_add_mem_ker (z : PrimalDualSpace n d m) {v : PrimalDualSpace n d m}
    (hv : v ∈ LinearMap.ker Γ.gapHessian.toEuclideanLin) : Γ.gap (z + v) = Γ.gap z := by
  have hGv : Γ.stackedMatrix.toEuclideanLin v = 0 :=
    LinearMap.mem_ker.mp (Γ.ker_gapHessian_eq_ker_stackedMatrix ▸ hv)
  have hadj : ⟪Γ.gapGrad z, v⟫_ℝ = 0 := by
    rw [gapGrad_def, inner_smul_left, RCLike.conj_to_real, ← inner_toEuclideanLin_right,
      hGv, inner_zero_right, mul_zero]
  rw [Γ.gap_add_eq z v, hadj, hGv, norm_zero, sq, mul_zero, add_zero, add_zero]

/-- Spectral coercivity of `gapHessian` on `range(gapHessian)`:
for every `u ∈ range(H)`, `μ_F ‖u‖^2 ≤ ⟪u, H u⟫`. -/
theorem inner_gapHessian_ge_muF_mul_norm_sq_of_mem_range {u : PrimalDualSpace n d m}
    (hu : u ∈ LinearMap.range Γ.gapHessian.toEuclideanLin) :
    Γ.muF * ‖u‖ ^ 2 ≤ ⟪u, Γ.gapHessian.toEuclideanLin u⟫_ℝ := by
  obtain ⟨y, rfl⟩ := hu
  let w := Γ.stackedMatrix.toEuclideanLin y
  have hspec := norm_sq_transpose_mul_ge_of_mem_range Γ.stackedMatrix ⟨y, rfl⟩
  rw [Γ.inner_gapHessian_eq_two_mul_norm_sq]
  set u₀ := Γ.gapHessian.toEuclideanLin y
  have hu0_eq : u₀ = (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin w := by simp [u₀, gapHessian_def, w]
  have hGt_norm : ‖Γ.stackedMatrixᵀ.toEuclideanLin w‖ ^ 2 = (1 / 4 : ℝ) * ‖u₀‖ ^ 2 := by
    rw [hu0_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hinner_u0 : ‖u₀‖ ^ 2 = 2 * ⟪Γ.stackedMatrix.toEuclideanLin u₀, w⟫_ℝ := by
    calc
      ‖u₀‖ ^ 2 = ⟪u₀, u₀⟫_ℝ := (real_inner_self_eq_norm_sq u₀).symm
      _ = ⟪u₀, (2 : ℝ) • Γ.stackedMatrixᵀ.toEuclideanLin w⟫_ℝ := by rw [← hu0_eq]
      _ = 2 * ⟪Γ.stackedMatrix.toEuclideanLin u₀, w⟫_ℝ := by
        rw [inner_smul_right, ← inner_toEuclideanLin_transpose]
  have hcs : ‖u₀‖ ^ 2 ≤ 2 * (‖Γ.stackedMatrix.toEuclideanLin u₀‖ * ‖w‖) := by
    rw [hinner_u0]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _)) (by norm_num)
  rw [muF_def]
  by_cases hu0 : ‖u₀‖ = 0
  · simp [hu0]
  · have hu0_pos : 0 < ‖u₀‖ ^ 2 := sq_pos_of_ne_zero hu0
    have hcs_sq : ‖u₀‖ ^ 4 ≤ 4 * ‖Γ.stackedMatrix.toEuclideanLin u₀‖ ^ 2 * ‖w‖ ^ 2 := by
      have hmul := mul_self_le_mul_self (sq_nonneg ‖u₀‖) hcs
      linarith [show ‖u₀‖ ^ 2 * ‖u₀‖ ^ 2 = ‖u₀‖ ^ 4 by ring,
        show 2 * (‖Γ.stackedMatrix.toEuclideanLin u₀‖ * ‖w‖) *
          (2 * (‖Γ.stackedMatrix.toEuclideanLin u₀‖ * ‖w‖)) =
          4 * ‖Γ.stackedMatrix.toEuclideanLin u₀‖ ^ 2 * ‖w‖ ^ 2 by ring]
    rw [hGt_norm] at hspec
    nlinarith [sq_nonneg (smallestPosSingularValue Γ.stackedMatrix),
      sq_nonneg ‖Γ.stackedMatrix.toEuclideanLin u₀‖]

/-- **Polyak--Łojasiewicz inequality** (`\eqref{eq:PL}`, `\eqref{eq:mu}`):
if `Γ.IsStandingGame` and `Γ.HasGNE`, then `2 μ_F F(z) ≤ ‖∇ F(z)‖^2` for all `z`. -/
theorem gap_polyakLojasiewicz (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE)
    (z : PrimalDualSpace n d m) : 2 * Γ.muF * Γ.gap z ≤ ‖Γ.gapGrad z‖ ^ 2 := by
  obtain ⟨x_star, hx_star⟩ := hExist
  obtain ⟨lam_star, hgap_star⟩ := (Γ.isGNE_iff_exists_gap_eq_zero hStand x_star).mp hx_star
  let z_star := mkPrimalDual x_star lam_star
  have hGz_star : Γ.stackedMatrix.toEuclideanLin z_star + Γ.stackedOffset = 0 := by
    rw [Γ.gap_eq_norm_sq_stacked] at hgap_star
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hgap_star)
  have he_eq : Γ.stackedOffset = -Γ.stackedMatrix.toEuclideanLin z_star :=
    eq_neg_of_add_eq_zero_right hGz_star
  let w := Γ.stackedMatrix.toEuclideanLin (z - z_star)
  have hw_eq : Γ.stackedMatrix.toEuclideanLin z + Γ.stackedOffset = w := by
    simp [w, he_eq, sub_eq_add_neg]
  have hspec := norm_sq_transpose_mul_ge_of_mem_range Γ.stackedMatrix ⟨z - z_star, rfl⟩
  rw [Γ.gap_eq_norm_sq_stacked z, gapGrad_def, hw_eq, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, muF_def]
  linarith

/-- One-step linear contraction of `gap` under exact first-order gradient descent
`z ↦ z - γ • ∇F(z)`. -/
theorem gap_gd_step_le (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγL : γ * (2 * ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ≤ 1)
    (z : PrimalDualSpace n d m) :
    Γ.gap (z - γ • Γ.gapGrad z) ≤ (1 - Γ.muF * γ) * Γ.gap z := by
  set LF := 2 * ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap‖ ^ 2
  have hsmooth := (Γ.gap_lipschitz_smooth z (-(γ • Γ.gapGrad z))).1
  change Γ.gap (z + -(γ • Γ.gapGrad z)) ≤
    Γ.gap z + ⟪Γ.gapGrad z, -(γ • Γ.gapGrad z)⟫_ℝ + (LF / 2) * ‖-(γ • Γ.gapGrad z)‖ ^ 2 at hsmooth
  rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ0, mul_pow] at hsmooth
  have hquad : (LF / 2) * (γ ^ 2 * ‖Γ.gapGrad z‖ ^ 2) ≤ (1 / 2 : ℝ) * (γ * ‖Γ.gapGrad z‖ ^ 2) := by
    have hmul : (γ * LF) * (γ * ‖Γ.gapGrad z‖ ^ 2) ≤ 1 * (γ * ‖Γ.gapGrad z‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hγL (mul_nonneg hγ0 (sq_nonneg _))
    linarith [show (LF / 2) * (γ ^ 2 * ‖Γ.gapGrad z‖ ^ 2) =
      (1 / 2 : ℝ) * ((γ * LF) * (γ * ‖Γ.gapGrad z‖ ^ 2)) by ring]
  have hPL := Γ.gap_polyakLojasiewicz hStand hExist z
  have hstep : 2 * Γ.muF * γ * Γ.gap z ≤ γ * ‖Γ.gapGrad z‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hPL hγ0
    linarith [show γ * (2 * Γ.muF * Γ.gap z) = 2 * Γ.muF * γ * Γ.gap z by ring]
  linarith [show (1 - Γ.muF * γ) * Γ.gap z =
    Γ.gap z - (1 / 2 : ℝ) * (2 * Γ.muF * γ * Γ.gap z) by ring]

/-- Geometric (linear) convergence of exact first-order gradient descent `z_{t+1} = z_t - γ ∇F(z_t)`
on the PL objective `gap`. -/
theorem gap_gd_iterate_le_pow (hStand : Γ.IsStandingGame) (hExist : Γ.HasGNE)
    {γ : ℝ} (hγ0 : 0 ≤ γ)
    (hγL : γ * (2 * ‖Γ.stackedMatrix.toEuclideanLin.toContinuousLinearMap‖ ^ 2) ≤ 1)
    (hmuγ : Γ.muF * γ ≤ 1) (z₀ : PrimalDualSpace n d m) (t : ℕ) :
    Γ.gap ((fun z ↦ z - γ • Γ.gapGrad z)^[t] z₀) ≤ (1 - Γ.muF * γ) ^ t * Γ.gap z₀ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (Γ.gap_gd_step_le hStand hExist hγ0 hγL _).trans
      (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hmuγ))

/-- Orthogonal complement of `range(gapHessian)` equals `ker(gapHessian)`. -/
theorem orthogonal_range_gapHessian :
    (LinearMap.range Γ.gapHessian.toEuclideanLin)ᗮ = LinearMap.ker Γ.gapHessian.toEuclideanLin := by
  rw [LinearMap.orthogonal_range]
  have hadj : Γ.gapHessian.toEuclideanLin.adjoint = Γ.gapHessian.toEuclideanLin :=
    (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp Γ.isSymmetric_gapHessian
  rw [hadj]

/-- Orthogonal projections onto `range(gapHessian)` and `ker(gapHessian)` sum to `id`. -/
theorem starProjection_range_add_ker_gapHessian :
    (LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection +
      (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection =
      ContinuousLinearMap.id ℝ (PrimalDualSpace n d m) := by
  rw [← Γ.orthogonal_range_gapHessian, Submodule.starProjection_orthogonal]; ext z; simp

theorem starProjection_range_add_ker_gapHessian_apply (z : PrimalDualSpace n d m) :
    (LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection z +
      (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection z = z := by
  simpa using ContinuousLinearMap.ext_iff.mp Γ.starProjection_range_add_ker_gapHessian z

@[simp] theorem starProjection_ker_gapHessian_apply_gapHessian (z : PrimalDualSpace n d m) :
    (LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection
      (Γ.gapHessian.toEuclideanLin z) = 0 := by
  have hmem : Γ.gapHessian.toEuclideanLin z ∈ LinearMap.range Γ.gapHessian.toEuclideanLin :=
    ⟨z, rfl⟩
  rw [← Γ.orthogonal_range_gapHessian, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]

@[simp] theorem gapHessian_apply_starProjection_ker (z : PrimalDualSpace n d m) :
    Γ.gapHessian.toEuclideanLin
      ((LinearMap.ker Γ.gapHessian.toEuclideanLin).starProjection z) = 0 :=
  LinearMap.mem_ker.mp (Submodule.starProjection_apply_mem _ z)

/-- The orthogonal projection onto `range(gapHessian)` commutes with `gapHessian`. -/
theorem starProjection_range_comm_gapHessian (z : PrimalDualSpace n d m) :
    (LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection
        (Γ.gapHessian.toEuclideanLin z) =
      Γ.gapHessian.toEuclideanLin
        ((LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection z) := by
  have hmem : Γ.gapHessian.toEuclideanLin z ∈ LinearMap.range Γ.gapHessian.toEuclideanLin :=
    ⟨z, rfl⟩
  have lhs : (LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection
      (Γ.gapHessian.toEuclideanLin z) = Γ.gapHessian.toEuclideanLin z :=
    Submodule.starProjection_eq_self_iff.mpr hmem
  have rhs : Γ.gapHessian.toEuclideanLin z =
      Γ.gapHessian.toEuclideanLin
        ((LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection z) := by
    conv_lhs => rw [← Γ.starProjection_range_add_ker_gapHessian_apply z]
    rw [map_add, Γ.gapHessian_apply_starProjection_ker z, add_zero]
  exact lhs.trans rhs

@[simp] theorem gapHessian_apply_starProjection_range (z : PrimalDualSpace n d m) :
    Γ.gapHessian.toEuclideanLin
      ((LinearMap.range Γ.gapHessian.toEuclideanLin).starProjection z) =
      Γ.gapHessian.toEuclideanLin z := by
  have hmem : Γ.gapHessian.toEuclideanLin z ∈ LinearMap.range Γ.gapHessian.toEuclideanLin :=
    ⟨z, rfl⟩
  rw [← Γ.starProjection_range_comm_gapHessian, Submodule.starProjection_eq_self_iff.mpr hmem]

end GapSection

end QuadraticGNEGame

end Papers.arxiv_2512_18330
