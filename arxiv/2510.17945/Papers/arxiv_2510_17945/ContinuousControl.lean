module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Andric, "An Exact Quantile-Energy
   Equality for Terminal Halfspaces in Linear-Gaussian Control with a Discrete-Time Companion,
   KL/Schrodinger Links, and High-Precision Validation", arXiv:2510.17945 (v1),
   https://arxiv.org/abs/2510.17945v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17945.Setup

/-!
# Continuous-Time Quantile-Energy Equality for Terminal Halfspaces

This module formalizes the main continuous-time quantile-energy equality, singular-$M$ handling,
Appendix A derivation, Section 7 extensions, and Section 2.2 worked 2D drone altitude gate
example from `arXiv:2510.17945v1` under standard Lean axioms:
1. Matched-filter controls (`matchedFilterBeta`, `matchedFilterControl`,
   `pseudoMatchedFilterControl`) and the closed-form minimal energy formula
   (`minControlEnergyFormula`).
2. Appendix A Cauchy-Schwarz inequality in the $M$-metric
   (`sq_directionalMeanShift_le_pseudoControllabilityGramian`,
   `sq_directionalMeanShift_le_controllabilityGramian`).
3. Section 3 main quantile-energy equality and constructive matched-filter attainment in both
   nonsingular-$M$ (`isLeast_controlEnergy_terminalHalfspace`,
   `sInf_controlEnergy_terminalHalfspace_eq`) and singular-$M$ Moore-Penrose forms
   (`isLeast_controlEnergy_terminalHalfspace_singular`,
   `sInf_controlEnergy_terminalHalfspace_singular_eq`).
4. Section 7 edge cases ($p_1 = p_0$, $w^\top W_c^{M^+} w = 0$ infeasibility,
   $p_1 \to 0^+, 1^-$ asymptotic divergence and unit-ratio equivalence, and random initial
   conditions $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$).
5. Section 2.2 worked 2D drone altitude gate double-integrator example (`droneA`, `droneB`,
   `droneSigma`, `droneW`, `droneW11`, closed-form Gramians, exact SNR evaluations, and
   non-vacuous instantiation `drone_isLeast_controlEnergy_terminalHalfspace`).

## Main declarations

* `Papers.arxiv_2510_17945.matchedFilterBeta`
* `Papers.arxiv_2510_17945.matchedFilterControl`
* `Papers.arxiv_2510_17945.pseudoMatchedFilterControl`
* `Papers.arxiv_2510_17945.minControlEnergyFormula`
* `Papers.arxiv_2510_17945.sq_directionalMeanShift_le_pseudoControllabilityGramian`
* `Papers.arxiv_2510_17945.isLeast_controlEnergy_terminalHalfspace`
* `Papers.arxiv_2510_17945.isLeast_controlEnergy_terminalHalfspace_singular`
* `Papers.arxiv_2510_17945.sInf_controlEnergy_terminalHalfspace_eq`
* `Papers.arxiv_2510_17945.terminalHalfspaceProb_eq_baseline_of_gramian_quadForm_eq_zero`
* `Papers.arxiv_2510_17945.conv_map_multivariateGaussian_randomInitial`
* `Papers.arxiv_2510_17945.drone_isLeast_controlEnergy_terminalHalfspace`

## Source correspondence

* Section 2.2 (Worked 2D drone example): `droneA`, `droneB`, `droneSigma`, `droneW`, `droneW11`,
  `ltiTerminalCovariance_drone_eq`, `ltiControllabilityGramian_drone_eq`,
  `reachabilitySNR_drone_T_one_droneW`, `reachabilitySNR_drone_T_one_w11`,
  `drone_isLeast_controlEnergy_terminalHalfspace`.
* Section 3: `minControlEnergyFormula`,
  `matchedFilterControl`, `pseudoMatchedFilterControl`, `isLeast_controlEnergy_terminalHalfspace`,
  `isLeast_controlEnergy_terminalHalfspace_singular`, `sInf_controlEnergy_terminalHalfspace_eq`,
  `sInf_controlEnergy_terminalHalfspace_singular_eq`.
* Section 7 & Appendix A: `sq_directionalMeanShift_le_pseudoControllabilityGramian`,
  `terminalHalfspaceProb_eq_baseline_of_gramian_quadForm_eq_zero`,
  `tendsto_minControlEnergyFormula_nhdsGT_zero`, `tendsto_minControlEnergyFormula_nhdsLT_one`,
  `tendsto_minControlEnergyFormula_ratio_nhdsGT_zero`,
  `tendsto_minControlEnergyFormula_ratio_nhdsLT_one`,
  `conv_map_multivariateGaussian_randomInitial`.

## Formalization Notes

* In Section 2.2 ("Numerical example (drone altitude gate)", `arXiv:2510.17945v1` lines 82–88),
  for $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$,
  $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$, $\Sigma = \sigma^2 I_2$, and $T = 1$, the exact
  Gramians are $V_1 = \sigma^2 \begin{bmatrix} 4/3 & 1/2 \\ 1/2 & 1 \end{bmatrix}$ and
  $W_c^M = \sigma^2 \begin{bmatrix} 1/3 & 1/2 \\ 1/2 & 1 \end{bmatrix}$. For $w = [1, 0]^\top$,
  $R_1^2(w) = (1/3) / (4/3) = 1/4 = 0.25$ (`reachabilitySNR_drone_T_one_droneW`), whereas the
  unnormalized direction $w_{11} = [1, 1]^\top$ gives $R_1^2(w_{11}) = 7/10 = 0.7$
  (`reachabilitySNR_drone_T_one_w11`). See `README.md#formalization-notes`.
* In Section 7 ("Random initial conditions", `arXiv:2510.17945v1` line 216), when $X_0$ is random
  with covariance $\Sigma_0$ and independent of $W$, the terminal covariance is
  $\Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top + V_T$ (`conv_map_multivariateGaussian_randomInitial`),
  which equals $V_T$ if and only if $\Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top = 0$. See
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real Matrix TauCeti.Real
open scoped Topology NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2510_17945

/-! ## Section 4: Main Quantile-Energy Equality, Singular-$M$ Remark, and Appendix A -/

section MainEquality
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The matched-filter gain
  $\beta = (\Phi^{-1}(p_1) - \Phi^{-1}(p_0)) \sqrt{w^\top V_T w} / (w^\top W_c w)$. -/
def matchedFilterBeta (VT Wc : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) : ℝ :=
  (stdNormalQuantile p₁ - stdNormalQuantile p₀) * √⟪w, VT.toEuclideanLin w⟫ /
    ⟪w, Wc.toEuclideanLin w⟫

/-- Unfolding lemma for `matchedFilterBeta`. -/
theorem matchedFilterBeta_def (VT Wc : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) :
    matchedFilterBeta VT Wc w p₀ p₁ =
      (stdNormalQuantile p₁ - stdNormalQuantile p₀) * √⟪w, VT.toEuclideanLin w⟫ /
        ⟪w, Wc.toEuclideanLin w⟫ := rfl

/-- The matched-filter control law $u^*(s) = \beta M^{-1} B^\top \Psi(T, s)^\top w$. -/
def matchedFilterControl (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (s : ℝ) : EuclideanSpace ℝ m :=
  matchedFilterBeta VT (controllabilityGramian Ψ B M T) w p₀ p₁ •
    (M⁻¹ * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w

/-- Unfolding lemma for `matchedFilterControl`. -/
theorem matchedFilterControl_def (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (s : ℝ) :
    matchedFilterControl Ψ B M VT T w p₀ p₁ s =
      matchedFilterBeta VT (controllabilityGramian Ψ B M T) w p₀ p₁ •
        (M⁻¹ * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w := rfl

/-- The Moore-Penrose matched-filter control law $u^+(s) = \beta M^+ B^\top \Psi(T, s)^\top w$. -/
def pseudoMatchedFilterControl (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (s : ℝ) : EuclideanSpace ℝ m :=
  matchedFilterBeta VT (pseudoControllabilityGramian Ψ B M T) w p₀ p₁ •
    (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w

/-- Unfolding lemma for `pseudoMatchedFilterControl`. -/
theorem pseudoMatchedFilterControl_def (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ)
    (M : Matrix m m ℝ) (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (s : ℝ) :
    pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁ s =
      matchedFilterBeta VT (pseudoControllabilityGramian Ψ B M T) w p₀ p₁ •
        (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w := rfl

/-- When $M$ is nonsingular, `pseudoMatchedFilterControl` coincides with `matchedFilterControl`. -/
theorem pseudoMatchedFilterControl_eq_matchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ} (hM : IsUnit M.det)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) :
    pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁ = matchedFilterControl Ψ B M VT T w p₀ p₁ := by
  ext s i
  rw [pseudoMatchedFilterControl, matchedFilterControl,
    pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hM T,
    moorePenrosePseudoInv_eq_inv hM]

/-- The closed-form minimal control energy formula
  $E_{\min} = (\Phi^{-1}(p_1) - \Phi^{-1}(p_0))^2 / (2 R_T^2(w))$. -/
def minControlEnergyFormula (Wc VT : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) : ℝ :=
  (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 / (2 * reachabilitySNR Wc VT w)

/-- Unfolding lemma for `minControlEnergyFormula`. -/
theorem minControlEnergyFormula_def (Wc VT : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) :
    minControlEnergyFormula Wc VT w p₀ p₁ =
      (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 / (2 * reachabilitySNR Wc VT w) := rfl

/-! ### Appendix A: Cauchy-Schwarz Inequality in the $M$-Metric -/

omit [Fintype m] [DecidableEq m] in
/-- Action of a continuous matrix-valued function on a constant Euclidean vector is continuous. -/
private theorem continuous_toEuclideanLin_apply_const
    {F : ℝ → Matrix m n ℝ} (hF : Continuous F) (v : EuclideanSpace ℝ n) :
    Continuous (fun s ↦ (F s).toEuclideanLin v) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).comp_continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun s ↦ ∑ j : n, F s i j * v.ofLp j)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hF)).mul continuous_const)

omit [Fintype m] [DecidableEq m] in
/-- Action of a continuous matrix-valued function on a continuous Euclidean vector function. -/
private theorem continuous_toEuclideanLin_apply
    {F : ℝ → Matrix m n ℝ} (hF : Continuous F) {u : ℝ → EuclideanSpace ℝ n} (hu : Continuous u) :
    Continuous (fun s ↦ (F s).toEuclideanLin (u s)) := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : m ↦ ℝ)).comp_continuous_iff]
  refine continuous_pi fun i ↦ ?_
  change Continuous (fun s ↦ ∑ j : n, F s i j * (u s).ofLp j)
  exact continuous_finsetSum Finset.univ fun j _ ↦
    (((continuous_apply j).comp ((continuous_apply i).comp hF)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hu))

omit [DecidableEq n] in
/-- If `s ↦ Ψ T s` is continuous and `u` is integrable on `[0, T]`, then the state-response
  integrand `s ↦ (Ψ T s * B).toEuclideanLin (u s)` is interval-integrable on `0..T`. -/
private theorem intervalIntegrable_response_of_integrableOn
    {Ψ : ℝ → ℝ → Matrix n n ℝ} (B : Matrix n m ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hΨ : Continuous (fun s ↦ Ψ T s)) {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T)) :
    IntervalIntegrable (fun s ↦ (Ψ T s * B).toEuclideanLin (u s)) volume 0 T := by
  have hu_int : IntervalIntegrable u volume 0 T := by
    rw [intervalIntegrable_iff, uIoc_of_le hT]; exact hu.mono_set Ioc_subset_Icc_self
  have hdecomp : (fun s ↦ (Ψ T s * B).toEuclideanLin (u s)) =
      ∑ j : m, fun s ↦ (EuclideanSpace.proj j (u s)) •
        (Ψ T s * B).toEuclideanLin (EuclideanSpace.basisFun m ℝ j) := by
    ext s i; conv_lhs => rw [← (EuclideanSpace.basisFun m ℝ).sum_repr (u s)]
    rw [map_sum, Finset.sum_apply]; simp [EuclideanSpace.basisFun_repr]
  rw [hdecomp]
  apply IntervalIntegrable.sum; intro j _
  have h1 : IntervalIntegrable (fun s ↦ EuclideanSpace.proj j (u s)) volume 0 T :=
    ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hu_int.1,
     (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hu_int.2⟩
  have h2 : Continuous (fun s ↦ (Ψ T s * B).toEuclideanLin (EuclideanSpace.basisFun m ℝ j)) :=
    continuous_toEuclideanLin_apply_const (by fun_prop) (EuclideanSpace.basisFun m ℝ j)
  exact h1.smul_continuousOn h2.continuousOn

omit [Fintype n] [DecidableEq n] in
/-- Pointwise quadratic expansion in a positive-semidefinite matrix metric $M$. -/
private theorem two_mul_inner_le_of_posSemidef
    {M : Matrix m m ℝ} (hM : M.PosSemidef) (x y : EuclideanSpace ℝ m) (t : ℝ) :
    2 * t * ⟪y, M.toEuclideanLin x⟫ ≤
      ⟪x, M.toEuclideanLin x⟫ + t ^ 2 * ⟪y, M.toEuclideanLin y⟫ := by
  have hsymm : M.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  have hnonneg : 0 ≤ ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ := by
    have hinner : ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ =
        star (x - t • y).ofLp ⬝ᵥ (M *ᵥ (x - t • y).ofLp) :=
      Matrix.inner_toEuclideanCLM M (x - t • y) (x - t • y)
    rw [hinner]; exact hM.dotProduct_mulVec_nonneg (x - t • y).ofLp
  have hexp : ⟪x - t • y, M.toEuclideanLin (x - t • y)⟫ =
      ⟪x, M.toEuclideanLin x⟫ - 2 * t * ⟪y, M.toEuclideanLin x⟫ +
        t ^ 2 * ⟪y, M.toEuclideanLin y⟫ := by
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have hxy : ⟪x, M.toEuclideanLin y⟫ = ⟪y, M.toEuclideanLin x⟫ := by
      rw [← hsymm x y, real_inner_comm]
    rw [hxy]; ring
  linarith

/-- Pointwise adjoint identity for $k(s) = M^+ B^\top \Psi(T, s)^\top w$ under $B M^+ M = B$. -/
private theorem inner_matchedFilterKernel_mul_eq
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (hBM : B * moorePenrosePseudoInv M * M = B)
    (T s : ℝ) (w : EuclideanSpace ℝ n) (v : EuclideanSpace ℝ m) :
    ⟪(moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w, M.toEuclideanLin v⟫ =
      ⟪w, (Ψ T s * B).toEuclideanLin v⟫ := by
  have hMp : (moorePenrosePseudoInv M).IsSymm := isSymm_moorePenrosePseudoInv hMsymm
  have htrans : (Ψ T s * B * moorePenrosePseudoInv M)ᵀ =
      moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ := by
    simp only [Matrix.transpose_mul, hMp.eq, Matrix.mul_assoc]
  have hadj : (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin =
      (Ψ T s * B * moorePenrosePseudoInv M).toEuclideanLin.adjoint := by
    rw [← htrans, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rw [hadj, LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, ← toEuclideanLin_mul]
  have hmat : Ψ T s * B * moorePenrosePseudoInv M * M = Ψ T s * B := by
    calc Ψ T s * B * moorePenrosePseudoInv M * M =
          Ψ T s * (B * moorePenrosePseudoInv M * M) := by simp only [Matrix.mul_assoc]
      _ = Ψ T s * B := by rw [hBM]
  rw [hmat]

/-- Pointwise norm-squared identity for $k(s) = M^+ B^\top \Psi(T, s)^\top w$. -/
private theorem inner_matchedFilterKernel_self_eq
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (T s : ℝ) (w : EuclideanSpace ℝ n) :
    ⟪(moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w,
      M.toEuclideanLin ((moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w)⟫ =
      ⟪w, (Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w⟫ := by
  have hMp : (moorePenrosePseudoInv M).IsSymm := isSymm_moorePenrosePseudoInv hMsymm
  have htrans : (Ψ T s * B * moorePenrosePseudoInv M)ᵀ =
      moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ := by
    simp only [Matrix.transpose_mul, hMp.eq, Matrix.mul_assoc]
  have hadj : (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin =
      (Ψ T s * B * moorePenrosePseudoInv M).toEuclideanLin.adjoint := by
    rw [← htrans, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  nth_rw 1 [hadj]
  rw [LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul, ← toEuclideanLin_mul]
  have hmat : Ψ T s * B * moorePenrosePseudoInv M * M * (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) =
      Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ := by
    calc Ψ T s * B * moorePenrosePseudoInv M * M * (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) =
          Ψ T s * B * (moorePenrosePseudoInv M * M * moorePenrosePseudoInv M) *
            Bᵀ * (Ψ T s)ᵀ := by simp only [Matrix.mul_assoc]
      _ = Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ := by
        rw [moorePenrosePseudoInv_mul_moorePenrosePseudoInv]
  rw [hmat]

/-- **Cauchy-Schwarz inequality in the $M$-metric** (general singular-$M$ form):
  $\delta(u)^2 \le 2 E(u) \, \langle w, W_c^{M^+} w \rangle$. -/
theorem sq_directionalMeanShift_le_pseudoControllabilityGramian
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (w : EuclideanSpace ℝ n) {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T)) :
    (directionalMeanShift Ψ B T w u) ^ 2 ≤ 2 * controlEnergy M T u *
        ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ := by
  have hMsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let k : ℝ → EuclideanSpace ℝ m :=
    fun s ↦ (moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w
  have hresp : IntervalIntegrable (fun s ↦ (Ψ T s * B).toEuclideanLin (u s)) volume 0 T :=
    intervalIntegrable_response_of_integrableOn B hT hΨ hu
  have hdelta_int : IntervalIntegrable (fun s ↦ ⟪w, (Ψ T s * B).toEuclideanLin (u s)⟫) volume 0 T :=
    ⟨(innerSL ℝ w).integrable_comp hresp.1, (innerSL ℝ w).integrable_comp hresp.2⟩
  have hcomm : directionalMeanShift Ψ B T w u =
      ∫ s in (0 : ℝ)..T, ⟪w, (Ψ T s * B).toEuclideanLin (u s)⟫ :=
    ((innerSL ℝ w).intervalIntegral_comp_comm hresp).symm
  have hdelta_eq : directionalMeanShift Ψ B T w u =
      ∫ s in (0 : ℝ)..T, ⟪k s, M.toEuclideanLin (u s)⟫ := by
    rw [hcomm]; exact intervalIntegral.integral_congr fun s _ ↦
      (inner_matchedFilterKernel_mul_eq Ψ B hMsymm hBM T s w (u s)).symm
  have hku_int : IntervalIntegrable (fun s ↦ ⟪k s, M.toEuclideanLin (u s)⟫) volume 0 T := by
    convert hdelta_int using 1; ext s
    exact inner_matchedFilterKernel_mul_eq Ψ B hMsymm hBM T s w (u s)
  have huM_int : IntervalIntegrable (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) volume 0 T := by
    rw [intervalIntegrable_iff, uIoc_of_le hT]; exact huM.mono_set Ioc_subset_Icc_self
  have hgram_cont : Continuous
      (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  have hgram_int := intervalIntegrable_matrix_entries_of_continuous hgram_cont 0 T
  have hkk_eq : ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ =
      ∫ s in (0 : ℝ)..T, ⟪k s, M.toEuclideanLin (k s)⟫ := by
    rw [pseudoControllabilityGramian_def, inner_matrixIntervalIntegral hgram_int w w]
    exact intervalIntegral.integral_congr fun s _ ↦
      (inner_matchedFilterKernel_self_eq Ψ B hMsymm T s w).symm
  have hkk_cont : Continuous (fun s ↦ ⟪k s, M.toEuclideanLin (k s)⟫) := by
    have hk_cont : Continuous k := continuous_toEuclideanLin_apply_const (by fun_prop) w
    exact Continuous.inner hk_cont (continuous_toEuclideanLin_apply continuous_const hk_cont)
  have hkk_int : IntervalIntegrable (fun s ↦ ⟪k s, M.toEuclideanLin (k s)⟫) volume 0 T :=
    hkk_cont.intervalIntegrable 0 T
  let δ := directionalMeanShift Ψ B T w u
  let E2 := 2 * controlEnergy M T u
  let W := ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫
  have hE2 : E2 = ∫ s in (0 : ℝ)..T, ⟪u s, M.toEuclideanLin (u s)⟫ := by
    simp [E2, controlEnergy_def]
  have hquad : ∀ t : ℝ, 2 * t * δ ≤ E2 + t ^ 2 * W := fun t ↦ by
    dsimp only [δ, W]
    rw [hdelta_eq, hE2, hkk_eq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add huM_int (hkk_int.const_mul (t ^ 2))]
    exact intervalIntegral.integral_mono_on hT (hku_int.const_mul (2 * t))
      (huM_int.add (hkk_int.const_mul (t ^ 2))) fun s _ ↦
        two_mul_inner_le_of_posSemidef hM (u s) (k s) t
  have hW_nonneg : 0 ≤ W := by
    dsimp only [W]; rw [hkk_eq]
    refine intervalIntegral.integral_nonneg hT fun s _ ↦ ?_
    have hinner : ⟪k s, M.toEuclideanLin (k s)⟫ =
        star (k s).ofLp ⬝ᵥ (M *ᵥ (k s).ofLp) := Matrix.inner_toEuclideanCLM M (k s) (k s)
    rw [hinner]; exact hM.dotProduct_mulVec_nonneg (k s).ofLp
  rcases eq_or_lt_of_le hW_nonneg with hW0 | hWpos
  · have hδ0 : δ = 0 := by
      by_contra hδ
      have h := hquad ((E2 + 1) / (2 * δ))
      rw [← hW0, mul_zero, add_zero] at h
      have hcancel : 2 * ((E2 + 1) / (2 * δ)) * δ = E2 + 1 := by field_simp [hδ]
      linarith
    simp [δ, W, hδ0, ← hW0]
  · have h := hquad (δ / W)
    have h1 : 2 * (δ / W) * δ = 2 * (δ ^ 2 / W) := by ring
    have h2 : (δ / W) ^ 2 * W = δ ^ 2 / W := by field_simp [hWpos.ne']
    exact (div_le_iff₀ hWpos).mp (by linarith)

/-- **Cauchy-Schwarz inequality in the $M$-metric** (nonsingular $M \succ 0$ specialization). -/
theorem sq_directionalMeanShift_le_controllabilityGramian
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (w : EuclideanSpace ℝ n) {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T)) :
    (directionalMeanShift Ψ B T w u) ^ 2 ≤ 2 * controlEnergy M T u *
        ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫ := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hBM : B * moorePenrosePseudoInv M * M = B := by
    rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T]
  exact sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM.posSemidef hBM hT hΨ w hu huM

/-! ### Constructive Matched-Filter Attainment and Main Quantile-Energy Equality -/

/-- Continuity of the Moore-Penrose matched-filter control when $s \mapsto \Psi(T, s)$ is
  continuous. -/
@[fun_prop] theorem continuous_pseudoMatchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hΨ : Continuous (fun s ↦ Ψ T s)) :
    Continuous (pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁) := by
  unfold pseudoMatchedFilterControl
  have hmat : Continuous (fun s ↦ moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  exact Continuous.const_smul (continuous_toEuclideanLin_apply_const hmat w)
    (matchedFilterBeta VT (pseudoControllabilityGramian Ψ B M T) w p₀ p₁)

/-- Continuity of the nonsingular matched-filter control when $s \mapsto \Psi(T, s)$ is
  continuous. -/
@[fun_prop] theorem continuous_matchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hΨ : Continuous (fun s ↦ Ψ T s)) : Continuous (matchedFilterControl Ψ B M VT T w p₀ p₁) := by
  unfold matchedFilterControl
  have hmat : Continuous (fun s ↦ M⁻¹ * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  exact Continuous.const_smul (continuous_toEuclideanLin_apply_const hmat w)
    (matchedFilterBeta VT (controllabilityGramian Ψ B M T) w p₀ p₁)

/-- The directional mean shift produced by the Moore-Penrose matched-filter control. -/
theorem directionalMeanShift_pseudoMatchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ)
    (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hΨ : Continuous (fun s ↦ Ψ T s))
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) :
    directionalMeanShift Ψ B T w (pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁) =
      (stdNormalQuantile p₁ - stdNormalQuantile p₀) * √⟪w, VT.toEuclideanLin w⟫ := by
  let u := pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁
  let β := matchedFilterBeta VT (pseudoControllabilityGramian Ψ B M T) w p₀ p₁
  have hcont_resp : Continuous (fun s ↦ (Ψ T s * B).toEuclideanLin (u s)) :=
    continuous_toEuclideanLin_apply (by fun_prop)
      (continuous_pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁ hΨ)
  have hgram_cont : Continuous
      (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  have hcomm : directionalMeanShift Ψ B T w u =
      ∫ s in (0 : ℝ)..T, ⟪w, (Ψ T s * B).toEuclideanLin (u s)⟫ :=
    ((innerSL ℝ w).intervalIntegral_comp_comm (hcont_resp.intervalIntegrable 0 T)).symm
  change directionalMeanShift Ψ B T w u = _; rw [hcomm]
  have hpoint : ∀ s, ⟪w, (Ψ T s * B).toEuclideanLin (u s)⟫ =
      β * ⟪w, (Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w⟫ :=
    fun s ↦ by
      simp only [u, pseudoMatchedFilterControl, map_smul, inner_smul_right,
        ← LinearMap.comp_apply, ← toEuclideanLin_mul]; congr 2; simp only [Matrix.mul_assoc]
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul,
    ← inner_matrixIntervalIntegral
      (intervalIntegrable_matrix_entries_of_continuous hgram_cont 0 T) w w,
    ← pseudoControllabilityGramian_def]
  simp only [β, matchedFilterBeta]; exact div_mul_cancel₀ _ hwW.ne'

/-- The Moore-Penrose matched-filter control achieves target terminal probability $p_1$. -/
theorem terminalHalfspaceProb_pseudoMatchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) (M : Matrix m m ℝ)
    (T : ℝ) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hΨ : Continuous (fun s ↦ Ψ T s)) (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) (hp₁ : p₁ ∈ Ioo 0 1) :
    terminalHalfspaceProb Ψ B S T x₀ w a
      (pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w
        (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) = p₁ := by
  rw [terminalHalfspaceProb_eq_iff_directionalMeanShift_eq Ψ B S T x₀ w a _ hV hwV hp₁]
  exact directionalMeanShift_pseudoMatchedFilterControl Ψ B M
    (terminalCovariance Ψ S T) T w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁ hΨ hwW

/-- The quadratic control energy of the Moore-Penrose matched-filter control equals $E_{\min}$. -/
theorem controlEnergy_pseudoMatchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hMsymm : M.IsSymm) (VT : Matrix n n ℝ) (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ)
    (hΨ : Continuous (fun s ↦ Ψ T s)) (hwV : 0 < ⟪w, VT.toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) :
    controlEnergy M T (pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁) =
      minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T) VT w p₀ p₁ := by
  let Wc := pseudoControllabilityGramian Ψ B M T
  let β := matchedFilterBeta VT Wc w p₀ p₁
  have hgram_cont : Continuous
      (fun s ↦ Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ) := by fun_prop
  have hpoint : ∀ s, ⟪pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁ s,
        M.toEuclideanLin (pseudoMatchedFilterControl Ψ B M VT T w p₀ p₁ s)⟫ =
      β ^ 2 * ⟪w, (Ψ T s * B * moorePenrosePseudoInv M * Bᵀ * (Ψ T s)ᵀ).toEuclideanLin w⟫ :=
    fun s ↦ by
      simp only [pseudoMatchedFilterControl, map_smul, inner_smul_left, inner_smul_right,
        conj_trivial, inner_matchedFilterKernel_self_eq Ψ B hMsymm T s w]; ring
  rw [controlEnergy_def]; simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul,
    ← inner_matrixIntervalIntegral
      (intervalIntegrable_matrix_entries_of_continuous hgram_cont 0 T) w w]
  change (1 / 2) * (β ^ 2 * ⟪w, Wc.toEuclideanLin w⟫) = minControlEnergyFormula Wc VT w p₀ p₁
  simp only [β, matchedFilterBeta, minControlEnergyFormula, reachabilitySNR_def]
  have hsqrt : (√⟪w, VT.toEuclideanLin w⟫) ^ 2 = ⟪w, VT.toEuclideanLin w⟫ := Real.sq_sqrt hwV.le
  have hW_ne : ⟪w, Wc.toEuclideanLin w⟫ ≠ 0 := hwW.ne'
  have hV_ne : ⟪w, VT.toEuclideanLin w⟫ ≠ 0 := hwV.ne'
  rw [div_pow, mul_pow, hsqrt]; field_simp [hW_ne, hV_ne]

/-- **Lower bound of the quantile-energy equality (singular-$M$ form)**. -/
theorem minControlEnergyFormula_le_controlEnergy_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hprob : terminalHalfspaceProb Ψ B S T x₀ w a u = p₁) :
    minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁ ≤
      controlEnergy M T u := by
  have hshift := (terminalHalfspaceProb_eq_iff_directionalMeanShift_eq
    Ψ B S T x₀ w a u hV hwV hp₁).mp hprob
  have hcs := sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w hu huM
  rw [hshift, mul_pow, Real.sq_sqrt hwV.le] at hcs
  rw [minControlEnergyFormula, reachabilitySNR_def]
  have hsnr_pos : 0 < 2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫) := by positivity
  rw [div_le_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile (terminalHalfspaceProb Ψ B S T x₀ w a 0)) ^ 2 =
        (stdNormalQuantile p₁ - stdNormalQuantile (terminalHalfspaceProb Ψ B S T x₀ w a 0)) ^ 2 *
          ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ /
          ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ := by
        rw [mul_div_cancel_right₀ _ hwV.ne']
    _ ≤ 2 * controlEnergy M T u * ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫ := by gcongr
    _ = controlEnergy M T u * (2 * (⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)) := by ring

omit [Fintype n] [DecidableEq n] in
/-- When $M \succ 0$, $B M^+ M = B$. -/
private theorem mul_moorePenrosePseudoInv_mul_of_posDef (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) : B * moorePenrosePseudoInv M * M = B := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [moorePenrosePseudoInv_eq_inv hdet, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- **Lower bound of the quantile-energy equality (Theorem 1 nonsingular-$M$ form)**. -/
theorem minControlEnergyFormula_le_controlEnergy
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T))
    (hprob : terminalHalfspaceProb Ψ B S T x₀ w a u = p₁) :
    minControlEnergyFormula (controllabilityGramian Ψ B M T)
      (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁ ≤
      controlEnergy M T u := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T] at hwW ⊢
  exact minControlEnergyFormula_le_controlEnergy_singular Ψ B S hM.posSemidef
    (mul_moorePenrosePseudoInv_mul_of_posDef B hM) hT hΨ x₀ w a hp₁ hV hwV hwW hu huM hprob

/-- The nonsingular matched-filter control $u^*$ achieves target probability $p_1$. -/
theorem terminalHalfspaceProb_matchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M.det) (T : ℝ) (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ}
    (hΨ : Continuous (fun s ↦ Ψ T s)) (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) (hp₁ : p₁ ∈ Ioo 0 1) :
    terminalHalfspaceProb Ψ B S T x₀ w a (matchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w
        (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) = p₁ := by
  rw [← pseudoMatchedFilterControl_eq_matchedFilterControl Ψ B hM]
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hM T] at hwW
  exact terminalHalfspaceProb_pseudoMatchedFilterControl Ψ B S M T x₀ w a hΨ hV hwV hwW hp₁

/-- The quadratic control energy of the nonsingular matched-filter control $u^*$ equals
  $E_{\min}$. -/
theorem controlEnergy_matchedFilterControl
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : IsUnit M.det) (hMsymm : M.IsSymm) (VT : Matrix n n ℝ) (T : ℝ)
    (w : EuclideanSpace ℝ n) (p₀ p₁ : ℝ) (hΨ : Continuous (fun s ↦ Ψ T s))
    (hwV : 0 < ⟪w, VT.toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) :
    controlEnergy M T (matchedFilterControl Ψ B M VT T w p₀ p₁) =
      minControlEnergyFormula (controllabilityGramian Ψ B M T) VT w p₀ p₁ := by
  rw [← pseudoMatchedFilterControl_eq_matchedFilterControl Ψ B hM,
    ← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hM T]
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hM T] at hwW
  exact controlEnergy_pseudoMatchedFilterControl Ψ B hMsymm VT T w p₀ p₁ hΨ hwV hwW

/-- **Exact quantile-energy minimum for terminal halfspaces (Remark 1 singular-$M$ form)**. -/
theorem isLeast_controlEnergy_terminalHalfspace_singular
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) : IsLeast
      (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m | IntegrableOn u (Icc 0 T) ∧
          IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁})
      (minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) := by
  let p₀ := terminalHalfspaceProb Ψ B S T x₀ w a 0
  let u_star := pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w p₀ p₁
  have hu_cont : Continuous u_star :=
    continuous_pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w p₀ p₁ hΨ
  have huM_cont : Continuous (fun s ↦ ⟪u_star s, M.toEuclideanLin (u_star s)⟫) :=
    Continuous.inner hu_cont (continuous_toEuclideanLin_apply continuous_const hu_cont)
  refine ⟨⟨u_star, ⟨hu_cont.continuousOn.integrableOn_Icc, huM_cont.continuousOn.integrableOn_Icc,
    terminalHalfspaceProb_pseudoMatchedFilterControl Ψ B S M T x₀ w a hΨ hV hwV hwW hp₁⟩,
    controlEnergy_pseudoMatchedFilterControl Ψ B
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) (terminalCovariance Ψ S T) T w p₀ p₁
      hΨ hwV hwW⟩, ?_⟩
  rintro _ ⟨u, ⟨hu, huM, hprob⟩, rfl⟩
  exact minControlEnergyFormula_le_controlEnergy_singular Ψ B S hM hBM hT hΨ x₀ w a hp₁ hV
    hwV hwW hu huM hprob

/-- **Infimum form of the quantile-energy equality (Remark 1 singular-$M$ form)**. -/
theorem sInf_controlEnergy_terminalHalfspace_singular_eq
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) :
    sInf (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m | IntegrableOn u (Icc 0 T) ∧
          IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁}) =
      minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁ :=
  (isLeast_controlEnergy_terminalHalfspace_singular Ψ B S hM hBM hT hΨ x₀ w a hp₁ hV hwV
    hwW).csInf_eq

/-- **Exact quantile-energy minimum for terminal halfspaces (Theorem 1 nonsingular-$M$ form)**. -/
theorem isLeast_controlEnergy_terminalHalfspace
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) : IsLeast
      (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m | IntegrableOn u (Icc 0 T) ∧
          IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁})
      (minControlEnergyFormula (controllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T] at hwW ⊢
  exact isLeast_controlEnergy_terminalHalfspace_singular Ψ B S hM.posSemidef
    (mul_moorePenrosePseudoInv_mul_of_posDef B hM) hT hΨ x₀ w a hp₁ hV hwV hwW

/-- **Infimum form of the quantile-energy equality (Theorem 1 nonsingular-$M$ form)**. -/
theorem sInf_controlEnergy_terminalHalfspace_eq
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) : sInf (controlEnergy M T ''
        {u : ℝ → EuclideanSpace ℝ m | IntegrableOn u (Icc 0 T) ∧
          IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁}) =
      minControlEnergyFormula (controllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁ :=
  (isLeast_controlEnergy_terminalHalfspace Ψ B S hM hT hΨ x₀ w a hp₁ hV hwV hwW).csInf_eq

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- Any $u \in L^2([0, T]; \mathbb{R}^m)$ is integrable on $[0, T]$. -/
theorem integrableOn_of_memLp_two {T : ℝ} {u : ℝ → EuclideanSpace ℝ m}
    (hu : MemLp u 2 (volume.restrict (Icc 0 T))) : IntegrableOn u (Icc 0 T) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp [Real.volume_Icc]⟩
  exact memLp_one_iff_integrable.mp (hu.mono_exponent (by norm_num : (1 : ENNReal) ≤ 2))

omit [Fintype n] [DecidableEq n] [DecidableEq m] in
/-- Any continuous function is in $L^2([0, T]; \mathbb{R}^m)$. -/
private theorem memLp_two_Icc_of_continuous {T : ℝ} {u : ℝ → EuclideanSpace ℝ m}
    (hu : Continuous u) : MemLp u 2 (volume.restrict (Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp [Real.volume_Icc]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  exact MemLp.of_bound hu.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hC))

omit [Fintype n] [DecidableEq n] in
/-- For any $u \in L^2([0, T]; \mathbb{R}^m)$ and matrix $M$, the quadratic integrand
  $s \mapsto \langle u_s, M u_s \rangle$ is integrable on $[0, T]$. -/
theorem integrableOn_quadForm_of_memLp_two (M : Matrix m m ℝ) {T : ℝ}
    {u : ℝ → EuclideanSpace ℝ m} (hu : MemLp u 2 (volume.restrict (Icc 0 T))) :
    IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T) := by
  let L : EuclideanSpace ℝ m →L[ℝ] EuclideanSpace ℝ m := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  have hprod : Integrable (fun s ↦ ‖L‖ * (‖u s‖ * ‖u s‖)) (volume.restrict (Icc 0 T)) :=
    (hu.norm.integrable_mul hu.norm).const_mul ‖L‖
  refine hprod.mono' ?_ (Filter.Eventually.of_forall fun s ↦ ?_)
  · exact hu.aestronglyMeasurable.inner
      (L.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  · rw [Real.norm_eq_abs]
    calc |⟪u s, M.toEuclideanLin (u s)⟫| ≤ ‖u s‖ * ‖L (u s)‖ :=
          abs_real_inner_le_norm (u s) (L (u s))
      _ ≤ ‖u s‖ * (‖L‖ * ‖u s‖) :=
          mul_le_mul_of_nonneg_left (L.le_opNorm (u s)) (norm_nonneg _)
      _ = ‖L‖ * (‖u s‖ * ‖u s‖) := by ring

/-- **Theorem 1 (general $L^2([0, T]; \mathbb{R}^m)$ admissible set, Remark 1 singular-$M$
  form)**. -/
theorem isLeast_controlEnergy_terminalHalfspace_singular_memLp
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫) : IsLeast
      (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m |
          MemLp u 2 (volume.restrict (Icc 0 T)) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁})
      (minControlEnergyFormula (pseudoControllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) := by
  let p₀ := terminalHalfspaceProb Ψ B S T x₀ w a 0
  let u_star := pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w p₀ p₁
  have hu_cont : Continuous u_star :=
    continuous_pseudoMatchedFilterControl Ψ B M (terminalCovariance Ψ S T) T w p₀ p₁ hΨ
  refine ⟨⟨u_star, ⟨memLp_two_Icc_of_continuous hu_cont,
    terminalHalfspaceProb_pseudoMatchedFilterControl Ψ B S M T x₀ w a hΨ hV hwV hwW hp₁⟩,
    controlEnergy_pseudoMatchedFilterControl Ψ B
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) (terminalCovariance Ψ S T) T w p₀ p₁
      hΨ hwV hwW⟩, ?_⟩
  rintro _ ⟨u, ⟨hu, hprob⟩, rfl⟩
  exact minControlEnergyFormula_le_controlEnergy_singular Ψ B S hM hBM hT hΨ x₀ w a hp₁ hV
    hwV hwW (integrableOn_of_memLp_two hu) (integrableOn_quadForm_of_memLp_two M hu) hprob

/-- **Theorem 1 (general $L^2([0, T]; \mathbb{R}^m)$ admissible set, nonsingular-$M$ form)**. -/
theorem isLeast_controlEnergy_terminalHalfspace_memLp
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) : IsLeast
      (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m |
          MemLp u 2 (volume.restrict (Icc 0 T)) ∧
          terminalHalfspaceProb Ψ B S T x₀ w a u = p₁})
      (minControlEnergyFormula (controllabilityGramian Ψ B M T)
        (terminalCovariance Ψ S T) w (terminalHalfspaceProb Ψ B S T x₀ w a 0) p₁) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  rw [← pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T] at hwW ⊢
  exact isLeast_controlEnergy_terminalHalfspace_singular_memLp Ψ B S hM.posSemidef
    (mul_moorePenrosePseudoInv_mul_of_posDef B hM) hT hΨ x₀ w a hp₁ hV hwV hwW

/-- **Theorem 1 (exact-hypothesis LTI specialization on $u \in L^2([0, T]; \mathbb{R}^m)$)**:
  assuming only $\Sigma \succ 0$, $M = B^\top \Sigma^{-1} B \succ 0$, $T > 0$, $w \ne 0$,
  $p_1 \in (0, 1)$, and $w^\top W_c^M w > 0$, derives continuity of $\Psi$, $V_T \succ 0$, and
  $w^\top V_T w > 0$ automatically. -/
theorem isLeast_controlEnergy_terminalHalfspace_lti_memLp
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    (hM : (effortMatrix B S).PosDef) {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ n)
    {w : EuclideanSpace ℝ n} (hw : w ≠ 0) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hwW : 0 < ⟪w, (ltiControllabilityGramian A B (effortMatrix B S) T).toEuclideanLin w⟫) :
    IsLeast
      (controlEnergy (effortMatrix B S) T '' {u : ℝ → EuclideanSpace ℝ m |
          MemLp u 2 (volume.restrict (Icc 0 T)) ∧
          terminalHalfspaceProb (ltiTransition A) B S T x₀ w a u = p₁})
      (minControlEnergyFormula
        (ltiControllabilityGramian A B (effortMatrix B S) T)
        (ltiTerminalCovariance A S T) w
        (terminalHalfspaceProb (ltiTransition A) B S T x₀ w a 0) p₁) := by
  have hVpos : (ltiTerminalCovariance A S T).PosDef := posDef_ltiTerminalCovariance A hS hT
  have hw_ne : w.ofLp ≠ 0 := fun h ↦ hw (by ext i; exact congrFun h i)
  have hwV : 0 < ⟪w, (ltiTerminalCovariance A S T).toEuclideanLin w⟫ := by
    have hinner : ⟪w, (ltiTerminalCovariance A S T).toEuclideanLin w⟫ =
        star w.ofLp ⬝ᵥ ((ltiTerminalCovariance A S T) *ᵥ w.ofLp) :=
      Matrix.inner_toEuclideanCLM _ w w
    rw [hinner]; exact hVpos.dotProduct_mulVec_pos hw_ne
  exact isLeast_controlEnergy_terminalHalfspace_memLp (ltiTransition A) B S hM hT.le
    (continuous_ltiTransition A T) x₀ w a hp₁ hVpos.posSemidef hwV hwW

/-- **Remark 1 (exact-hypothesis LTI singular-$M$ specialization on
  $u \in L^2([0, T]; \mathbb{R}^m)$)**: holds for any $B$ without requiring
  $M = B^\top \Sigma^{-1} B$ to be invertible. -/
theorem isLeast_controlEnergy_terminalHalfspace_lti_singular_memLp
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S : Matrix n n ℝ} (hS : S.PosDef)
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ n) {w : EuclideanSpace ℝ n} (hw : w ≠ 0)
    (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hwW : 0 < ⟪w, (ltiPseudoControllabilityGramian A B (effortMatrix B S) T).toEuclideanLin w⟫) :
    IsLeast
      (controlEnergy (effortMatrix B S) T '' {u : ℝ → EuclideanSpace ℝ m |
          MemLp u 2 (volume.restrict (Icc 0 T)) ∧
          terminalHalfspaceProb (ltiTransition A) B S T x₀ w a u = p₁})
      (minControlEnergyFormula
        (ltiPseudoControllabilityGramian A B (effortMatrix B S) T)
        (ltiTerminalCovariance A S T) w
        (terminalHalfspaceProb (ltiTransition A) B S T x₀ w a 0) p₁) := by
  have hVpos : (ltiTerminalCovariance A S T).PosDef := posDef_ltiTerminalCovariance A hS hT
  have hw_ne : w.ofLp ≠ 0 := fun h ↦ hw (by ext i; exact congrFun h i)
  have hwV : 0 < ⟪w, (ltiTerminalCovariance A S T).toEuclideanLin w⟫ := by
    have hinner : ⟪w, (ltiTerminalCovariance A S T).toEuclideanLin w⟫ =
        star w.ofLp ⬝ᵥ ((ltiTerminalCovariance A S T) *ᵥ w.ofLp) :=
      Matrix.inner_toEuclideanCLM _ w w
    rw [hinner]; exact hVpos.dotProduct_mulVec_pos hw_ne
  exact isLeast_controlEnergy_terminalHalfspace_singular_memLp (ltiTransition A) B S
    (posSemidef_effortMatrix B hS.posSemidef) (mul_moorePenrosePseudoInv_mul_effortMatrix B hS)
    hT.le (continuous_ltiTransition A T) x₀ w a hp₁ hVpos.posSemidef hwV hwW

end MainEquality

/-! ## Section 5: Edge Cases, Extensions, and 2D Drone Altitude Gate Worked Example -/

section EdgeCasesAndExtensions
variable {n m : Type*}

/-- When $p_1 = p_0$, the minimal control energy formula vanishes. -/
@[simp, grind =] theorem minControlEnergyFormula_self [Fintype n] [DecidableEq n]
    (Wc VT : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ : ℝ) :
    minControlEnergyFormula Wc VT w p₀ p₀ = 0 := by simp [minControlEnergyFormula]

/-- When $p_1 = p_0$, the matched-filter gain $\beta$ vanishes. -/
@[simp, grind =] theorem matchedFilterBeta_self [Fintype n] [DecidableEq n]
    (VT Wc : Matrix n n ℝ) (w : EuclideanSpace ℝ n) (p₀ : ℝ) :
    matchedFilterBeta VT Wc w p₀ p₀ = 0 := by simp [matchedFilterBeta]

/-- When $p_1 = p_0$, the matched-filter control is identically zero. -/
@[simp, grind =] theorem matchedFilterControl_self
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (VT : Matrix n n ℝ)
    (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ : ℝ) :
    matchedFilterControl Ψ B M VT T w p₀ p₀ = 0 := by ext s i; simp [matchedFilterControl]

/-- When $p_1 = p_0$, the Moore-Penrose matched-filter control is identically zero. -/
@[simp, grind =] theorem pseudoMatchedFilterControl_self
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (M : Matrix m m ℝ) (VT : Matrix n n ℝ)
    (T : ℝ) (w : EuclideanSpace ℝ n) (p₀ : ℝ) :
    pseudoMatchedFilterControl Ψ B M VT T w p₀ p₀ = 0 := by
  ext s i; simp [pseudoMatchedFilterControl]

/-- If $\langle w, W_c w \rangle = 0$, the reachability SNR vanishes: $R_T^2(w) = 0$. -/
theorem reachabilitySNR_eq_zero_of_gramian_quadForm_eq_zero [Fintype n] [DecidableEq n]
    {Wc : Matrix n n ℝ} (VT : Matrix n n ℝ) {w : EuclideanSpace ℝ n}
    (hwW : ⟪w, Wc.toEuclideanLin w⟫ = 0) : reachabilitySNR Wc VT w = 0 := by
  simp [reachabilitySNR_def, hwW]

/-- If $\langle w, W_c^{M^+} w \rangle = 0$, every square-integrable control produces
  $\delta(u) = 0$. -/
theorem directionalMeanShift_eq_zero_of_gramian_quadForm_eq_zero
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s)) {w : EuclideanSpace ℝ n}
    (hwW : ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ = 0)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T)) :
    directionalMeanShift Ψ B T w u = 0 := by
  have hcs := sq_directionalMeanShift_le_pseudoControllabilityGramian Ψ B hM hBM hT hΨ w hu huM
  rw [hwW, mul_zero] at hcs; exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))

/-- **Infeasibility of nontrivial probability shifts when $w^\top W_c^{M^+} w = 0$**. -/
theorem terminalHalfspaceProb_eq_baseline_of_gramian_quadForm_eq_zero
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosSemidef) (hBM : B * moorePenrosePseudoInv M * M = B)
    {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (x₀ w : EuclideanSpace ℝ n) (a : ℝ) (hV : (terminalCovariance Ψ S T).PosSemidef)
    (hwV : 0 < ⟪w, (terminalCovariance Ψ S T).toEuclideanLin w⟫)
    (hwW : ⟪w, (pseudoControllabilityGramian Ψ B M T).toEuclideanLin w⟫ = 0)
    {u : ℝ → EuclideanSpace ℝ m} (hu : IntegrableOn u (Icc 0 T))
    (huM : IntegrableOn (fun s ↦ ⟪u s, M.toEuclideanLin (u s)⟫) (Icc 0 T)) :
    terminalHalfspaceProb Ψ B S T x₀ w a u = terminalHalfspaceProb Ψ B S T x₀ w a 0 := by
  rw [terminalHalfspaceProb_eq_stdNormalCdf Ψ B S T x₀ w a u hV hwV,
    terminalHalfspaceProb_eq_stdNormalCdf Ψ B S T x₀ w a 0 hV hwV,
    directionalMeanShift_eq_zero_of_gramian_quadForm_eq_zero Ψ B hM hBM hT hΨ hwW hu huM,
    directionalMeanShift_zero]

/-- As $p_1 \to 0^+$, the minimal control energy $E_{\min}(p_1)$ diverges to $+\infty$. -/
theorem tendsto_minControlEnergyFormula_nhdsGT_zero [Fintype n] [DecidableEq n]
    {Wc VT : Matrix n n ℝ} {w : EuclideanSpace ℝ n} (p₀ : ℝ) (hsnr : 0 < reachabilitySNR Wc VT w) :
    Tendsto (fun p₁ ↦ minControlEnergyFormula Wc VT w p₀ p₁) (𝓝[>] 0) atTop := by
  have hsub : Tendsto (fun p₁ ↦ stdNormalQuantile p₁ - stdNormalQuantile p₀) (𝓝[>] 0) atBot :=
    tendsto_atBot_add_const_right _ (-stdNormalQuantile p₀) tendsto_stdNormalQuantile_nhdsGT_zero
  have hneg : Tendsto (fun p₁ ↦ -(stdNormalQuantile p₁ - stdNormalQuantile p₀)) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp hsub
  have hsq : Tendsto (fun p₁ ↦ (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2)
      (𝓝[>] 0) atTop := by
    convert (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hneg using 1
    ext p₁; exact (neg_sq _).symm
  exact hsq.atTop_div_const (by positivity)

/-- As $p_1 \to 1^-$, the minimal control energy $E_{\min}(p_1)$ diverges to $+\infty$. -/
theorem tendsto_minControlEnergyFormula_nhdsLT_one [Fintype n] [DecidableEq n]
    {Wc VT : Matrix n n ℝ} {w : EuclideanSpace ℝ n} (p₀ : ℝ) (hsnr : 0 < reachabilitySNR Wc VT w) :
    Tendsto (fun p₁ ↦ minControlEnergyFormula Wc VT w p₀ p₁) (𝓝[<] 1) atTop := by
  have hsub : Tendsto (fun p₁ ↦ stdNormalQuantile p₁ - stdNormalQuantile p₀) (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ (-stdNormalQuantile p₀) tendsto_stdNormalQuantile_nhdsLT_one
  have hsq : Tendsto (fun p₁ ↦ (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2) (𝓝[<] 1) atTop :=
    (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hsub
  exact hsq.atTop_div_const (by positivity)

/-- Asymptotic unit ratio $E_{\min}(p_1) / ((\Phi^{-1}(p_1))^2 / (2 R_T^2(w))) \to 1$ as
  $p_1 \to 0^+$. -/
theorem tendsto_minControlEnergyFormula_ratio_nhdsGT_zero [Fintype n] [DecidableEq n]
    {Wc VT : Matrix n n ℝ} {w : EuclideanSpace ℝ n} (p₀ : ℝ) (hsnr : reachabilitySNR Wc VT w ≠ 0) :
    Tendsto (fun p₁ ↦ minControlEnergyFormula Wc VT w p₀ p₁ /
        ((stdNormalQuantile p₁) ^ 2 / (2 * reachabilitySNR Wc VT w))) (𝓝[>] 0) (𝓝 1) := by
  have h2snr : 2 * reachabilitySNR Wc VT w ≠ 0 := mul_ne_zero two_ne_zero hsnr
  have hinv : Tendsto (fun p₁ ↦ (stdNormalQuantile p₁)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atBot_zero.comp tendsto_stdNormalQuantile_nhdsGT_zero
  have hquot : Tendsto (fun p₁ ↦ 1 - stdNormalQuantile p₀ * (stdNormalQuantile p₁)⁻¹)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (stdNormalQuantile p₀))
  have hsq : Tendsto (fun p₁ ↦ (1 - stdNormalQuantile p₀ * (stdNormalQuantile p₁)⁻¹) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by simpa using hquot.pow 2
  refine hsq.congr' ?_
  filter_upwards [tendsto_stdNormalQuantile_nhdsGT_zero.eventually_lt_atBot 0] with p₁ hp₁
  have hq_ne : stdNormalQuantile p₁ ≠ 0 := hp₁.ne
  simp only [minControlEnergyFormula]; rw [div_div_div_cancel_right₀ h2snr]; field_simp [hq_ne]

/-- Asymptotic unit ratio $E_{\min}(p_1) / ((\Phi^{-1}(p_1))^2 / (2 R_T^2(w))) \to 1$ as
  $p_1 \to 1^-$. -/
theorem tendsto_minControlEnergyFormula_ratio_nhdsLT_one [Fintype n] [DecidableEq n]
    {Wc VT : Matrix n n ℝ} {w : EuclideanSpace ℝ n} (p₀ : ℝ) (hsnr : reachabilitySNR Wc VT w ≠ 0) :
    Tendsto (fun p₁ ↦ minControlEnergyFormula Wc VT w p₀ p₁ /
        ((stdNormalQuantile p₁) ^ 2 / (2 * reachabilitySNR Wc VT w))) (𝓝[<] 1) (𝓝 1) := by
  have h2snr : 2 * reachabilitySNR Wc VT w ≠ 0 := mul_ne_zero two_ne_zero hsnr
  have hinv : Tendsto (fun p₁ ↦ (stdNormalQuantile p₁)⁻¹) (𝓝[<] 1) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_stdNormalQuantile_nhdsLT_one
  have hquot : Tendsto (fun p₁ ↦ 1 - stdNormalQuantile p₀ * (stdNormalQuantile p₁)⁻¹)
      (𝓝[<] 1) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hinv.const_mul (stdNormalQuantile p₀))
  have hsq : Tendsto (fun p₁ ↦ (1 - stdNormalQuantile p₀ * (stdNormalQuantile p₁)⁻¹) ^ 2)
      (𝓝[<] 1) (𝓝 1) := by simpa using hquot.pow 2
  refine hsq.congr' ?_
  filter_upwards [tendsto_stdNormalQuantile_nhdsLT_one.eventually_gt_atTop 0] with p₁ hp₁
  have hq_ne : stdNormalQuantile p₁ ≠ 0 := hp₁.ne'
  simp only [minControlEnergyFormula]; rw [div_div_div_cancel_right₀ h2snr]; field_simp [hq_ne]

/-- Terminal state covariance $V_{T,\mathrm{rand}} = \Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top + V_T$. -/
def randomInitialTerminalCovariance [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (S₀ S : Matrix n n ℝ) (T : ℝ) : Matrix n n ℝ :=
  Ψ T 0 * S₀ * (Ψ T 0)ᵀ + terminalCovariance Ψ S T

/-- Unfolding lemma for `randomInitialTerminalCovariance`. -/
theorem randomInitialTerminalCovariance_def [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (S₀ S : Matrix n n ℝ) (T : ℝ) :
    randomInitialTerminalCovariance Ψ S₀ S T =
      Ψ T 0 * S₀ * (Ψ T 0)ᵀ + terminalCovariance Ψ S T := rfl

/-- When $\Sigma_0 = 0$, `randomInitialTerminalCovariance` reduces to $V_T$. -/
@[simp, grind =] theorem randomInitialTerminalCovariance_zero_left [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (S : Matrix n n ℝ) (T : ℝ) :
    randomInitialTerminalCovariance Ψ 0 S T = terminalCovariance Ψ S T := by
  simp [randomInitialTerminalCovariance]

/-- If $\Sigma_0, \Sigma \succeq 0$, $s \mapsto \Psi(T, s)$ is continuous, and $0 \le T$,
  `randomInitialTerminalCovariance` is PSD. -/
theorem posSemidef_randomInitialTerminalCovariance [Fintype n]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) {S₀ S : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) (hS : S.PosSemidef) {T : ℝ} (hT : 0 ≤ T)
    (hΨ : Continuous (fun s ↦ Ψ T s)) :
    (randomInitialTerminalCovariance Ψ S₀ S T).PosSemidef := by
  refine Matrix.PosSemidef.add ?_ (posSemidef_terminalCovariance Ψ hS hT hΨ)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS₀.mul_mul_conjTranspose_same (Ψ T 0)

/-- Terminal Gaussian law under random initial state $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$
  independent of the process noise. -/
theorem conv_map_multivariateGaussian_randomInitial
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ S : Matrix n n ℝ)
    (T : ℝ) (m₀ : EuclideanSpace ℝ n) (u : ℝ → EuclideanSpace ℝ m)
    (hS₀ : S₀.PosSemidef) (hV : (terminalCovariance Ψ S T).PosSemidef) :
    ((multivariateGaussian m₀ S₀).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Ψ T 0))) ∗
      multivariateGaussian (terminalMeanShift Ψ B T u) (terminalCovariance Ψ S T) =
      multivariateGaussian ((Ψ T 0).toEuclideanLin m₀ + terminalMeanShift Ψ B T u)
        (randomInitialTerminalCovariance Ψ S₀ S T) := by
  have hΨ₀ : (Ψ T 0 * S₀ * (Ψ T 0)ᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS₀.mul_mul_conjTranspose_same (Ψ T 0)
  have hVrand : (randomInitialTerminalCovariance Ψ S₀ S T).PosSemidef := hΨ₀.add hV
  apply Measure.ext_of_charFun; ext t
  rw [charFun_conv, charFun_multivariateGaussian hV, charFun_multivariateGaussian hVrand]
  have hadj : ((Ψ T 0)ᵀ).toEuclideanLin = (Ψ T 0).toEuclideanLin.adjoint := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hmap_cf : charFun
      ((multivariateGaussian m₀ S₀).map (Matrix.toEuclideanCLM (𝕜 := ℝ) (Ψ T 0))) t =
      charFun (multivariateGaussian m₀ S₀) (((Ψ T 0)ᵀ).toEuclideanLin t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr with x; change Complex.exp (⟪(Ψ T 0).toEuclideanLin x, t⟫ * Complex.I) = _
    rw [hadj, LinearMap.adjoint_inner_right]
  rw [hmap_cf, charFun_multivariateGaussian hS₀, ← Complex.exp_add]; congr 1
  have hmean : ⟪((Ψ T 0)ᵀ).toEuclideanLin t, m₀⟫ = ⟪t, (Ψ T 0).toEuclideanLin m₀⟫ := by
    rw [hadj, LinearMap.adjoint_inner_left]
  have hquad : (((Ψ T 0)ᵀ).toEuclideanLin t).ofLp ⬝ᵥ (S₀ *ᵥ (((Ψ T 0)ᵀ).toEuclideanLin t).ofLp) =
      t.ofLp ⬝ᵥ ((Ψ T 0 * S₀ * (Ψ T 0)ᵀ) *ᵥ t.ofLp) := by
    change ((Ψ T 0)ᵀ *ᵥ t.ofLp) ⬝ᵥ (S₀ *ᵥ ((Ψ T 0)ᵀ *ᵥ t.ofLp)) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec t.ofLp (Ψ T 0),
      ← Matrix.mulVec_transpose]
  rw [hmean, hquad, inner_add_right]
  simp only [randomInitialTerminalCovariance, Matrix.add_mulVec, dotProduct_add,
    Complex.ofReal_add]; ring

/-- Terminal halfspace probability under random initial state $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$
  independent of the process noise. -/
def randomInitialTerminalHalfspaceProb [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ S : Matrix n n ℝ)
    (T : ℝ) (m₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m) : ℝ :=
  (multivariateGaussian ((Ψ T 0).toEuclideanLin m₀ + terminalMeanShift Ψ B T u)
    (randomInitialTerminalCovariance Ψ S₀ S T)).real (terminalHalfspace w a)

/-- Closed-form quantile equivalence for random initial state $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$
  with terminal covariance $V_{T,\mathrm{rand}} = \Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top + V_T$. -/
theorem randomInitialTerminalHalfspaceProb_eq_iff_directionalMeanShift_eq
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ S : Matrix n n ℝ) (T : ℝ)
    (m₀ w : EuclideanSpace ℝ n) (a : ℝ) (u : ℝ → EuclideanSpace ℝ m) {p₁ : ℝ}
    (hVrand : (randomInitialTerminalCovariance Ψ S₀ S T).PosSemidef)
    (hwV : 0 < ⟪w, (randomInitialTerminalCovariance Ψ S₀ S T).toEuclideanLin w⟫)
    (hp₁ : p₁ ∈ Ioo 0 1) :
    randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a u = p₁ ↔
      directionalMeanShift Ψ B T w u =
        (stdNormalQuantile p₁ -
          stdNormalQuantile (randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a 0)) *
          √⟪w, (randomInitialTerminalCovariance Ψ S₀ S T).toEuclideanLin w⟫ := by
  let Vrand := randomInitialTerminalCovariance Ψ S₀ S T
  have hcdf : ∀ v : ℝ → EuclideanSpace ℝ m,
      randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a v = stdNormalCdf
        ((⟪w, (Ψ T 0).toEuclideanLin m₀⟫ + directionalMeanShift Ψ B T w v - a) /
          √⟪w, Vrand.toEuclideanLin w⟫) := fun v ↦ by
    let mv := (Ψ T 0).toEuclideanLin m₀ + terminalMeanShift Ψ B T v
    let s2 : ℝ≥0 := (⟪w, Vrand.toEuclideanLin w⟫).toNNReal
    have hs2 : s2 ≠ 0 := by simp only [s2, ne_eq, Real.toNNReal_eq_zero, not_le]; exact hwV
    have hs2_coe : (s2 : ℝ) = ⟪w, Vrand.toEuclideanLin w⟫ := Real.coe_toNNReal _ hwV.le
    have hmap : ((multivariateGaussian mv Vrand).map (fun x ↦ ⟪w, x⟫)).real (Ici a) =
        randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a v := by
      rw [randomInitialTerminalHalfspaceProb,
        MeasureTheory.map_measureReal_apply (by fun_prop) measurableSet_Ici]; rfl
    rw [← hmap, TauCeti.Probability.map_inner_multivariateGaussian mv w hVrand]
    have : NullSingletonClass (gaussianReal ⟪w, mv⟫ s2) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (μ := ⟪w, mv⟫) hs2
    rw [measureReal_congr Ioi_ae_eq_Ici.symm, Measure.measureReal_Ioi_eq_one_sub_cdf,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ hs2, hs2_coe, ← stdNormalCdf_def,
      ← stdNormalCdf_neg]
    congr 1; simp only [mv, inner_add_right, directionalMeanShift_def]; ring
  have hsqrt : (√⟪w, Vrand.toEuclideanLin w⟫ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hwV).ne'
  rw [hcdf u, hcdf 0, directionalMeanShift_zero, add_zero, stdNormalQuantile_stdNormalCdf]
  constructor
  · intro h; have hq := congrArg stdNormalQuantile h
    rw [stdNormalQuantile_stdNormalCdf] at hq; rw [← hq]; field_simp [hsqrt]; ring
  · intro h; rw [← stdNormalCdf_stdNormalQuantile hp₁]; congr 1; rw [h]; field_simp [hsqrt]; ring

/-- **Repaired Section 7 quantile-energy equality for random initial conditions**
  $X_0 \sim \mathcal{N}(m_0, \Sigma_0)$: replacing $V_T$ with
  $V_{T,\mathrm{rand}} = \Psi(T, 0) \Sigma_0 \Psi(T, 0)^\top + V_T$ in the reachability SNR
  yields the exact minimum control energy. -/
theorem isLeast_controlEnergy_terminalHalfspace_randomInitial
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (Ψ : ℝ → ℝ → Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ S : Matrix n n ℝ) {M : Matrix m m ℝ}
    (hM : M.PosDef) {T : ℝ} (hT : 0 ≤ T) (hΨ : Continuous (fun s ↦ Ψ T s))
    (m₀ w : EuclideanSpace ℝ n) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1)
    (hVrand : (randomInitialTerminalCovariance Ψ S₀ S T).PosSemidef)
    (hwV : 0 < ⟪w, (randomInitialTerminalCovariance Ψ S₀ S T).toEuclideanLin w⟫)
    (hwW : 0 < ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫) : IsLeast
      (controlEnergy M T '' {u : ℝ → EuclideanSpace ℝ m |
          MemLp u 2 (volume.restrict (Icc 0 T)) ∧
          randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a u = p₁})
      (minControlEnergyFormula (controllabilityGramian Ψ B M T)
        (randomInitialTerminalCovariance Ψ S₀ S T) w
        (randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a 0) p₁) := by
  let Vrand := randomInitialTerminalCovariance Ψ S₀ S T
  let p₀ := randomInitialTerminalHalfspaceProb Ψ B S₀ S T m₀ w a 0
  let u_star := matchedFilterControl Ψ B M Vrand T w p₀ p₁
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hu_cont : Continuous u_star := continuous_matchedFilterControl Ψ B M Vrand T w p₀ p₁ hΨ
  have hu_memLp : MemLp u_star 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_Icc_of_continuous hu_cont
  have hshift_star : directionalMeanShift Ψ B T w u_star =
      (stdNormalQuantile p₁ - stdNormalQuantile p₀) * √⟪w, Vrand.toEuclideanLin w⟫ := by
    have h1 := directionalMeanShift_pseudoMatchedFilterControl Ψ B M Vrand T w p₀ p₁ hΨ
      (by rwa [pseudoControllabilityGramian_eq_controllabilityGramian Ψ B hdet T])
    rwa [pseudoMatchedFilterControl_eq_matchedFilterControl Ψ B hdet] at h1
  refine ⟨⟨u_star, ⟨hu_memLp,
    (randomInitialTerminalHalfspaceProb_eq_iff_directionalMeanShift_eq Ψ B S₀ S T m₀ w a u_star
      hVrand hwV hp₁).mpr hshift_star⟩,
    controlEnergy_matchedFilterControl Ψ B hdet
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian) Vrand T w p₀ p₁ hΨ hwV hwW⟩, ?_⟩
  rintro _ ⟨u, ⟨hu, hprob⟩, rfl⟩
  have hshift := (randomInitialTerminalHalfspaceProb_eq_iff_directionalMeanShift_eq
    Ψ B S₀ S T m₀ w a u hVrand hwV hp₁).mp hprob
  have hcs := sq_directionalMeanShift_le_controllabilityGramian Ψ B hM hT hΨ w
    (integrableOn_of_memLp_two hu) (integrableOn_quadForm_of_memLp_two M hu)
  rw [hshift, mul_pow, Real.sq_sqrt hwV.le] at hcs
  rw [minControlEnergyFormula, reachabilitySNR_def]
  have hsnr_pos : 0 < 2 * (⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
      ⟪w, Vrand.toEuclideanLin w⟫) := by positivity
  rw [div_le_iff₀ hsnr_pos]
  calc (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 =
        (stdNormalQuantile p₁ - stdNormalQuantile p₀) ^ 2 * ⟪w, Vrand.toEuclideanLin w⟫ /
          ⟪w, Vrand.toEuclideanLin w⟫ := by rw [mul_div_cancel_right₀ _ hwV.ne']
    _ ≤ 2 * controlEnergy M T u * ⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, Vrand.toEuclideanLin w⟫ := by gcongr
    _ = controlEnergy M T u * (2 * (⟪w, (controllabilityGramian Ψ B M T).toEuclideanLin w⟫ /
          ⟪w, Vrand.toEuclideanLin w⟫)) := by ring

end EdgeCasesAndExtensions

/-! ### Section 2.2 Worked Example: 2D Drone Altitude Gate Double Integrator -/

section DroneWorkedExample

/-- The 2D double-integrator drift matrix $A = \begin{bmatrix} 0 & 1 \\ 0 & 0 \end{bmatrix}$. -/
def droneA : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0]]

/-- The 2D double-integrator control input matrix $B = \begin{bmatrix} 0 \\ 1 \end{bmatrix}$. -/
def droneB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]

/-- The isotropic 2D noise covariance matrix $\Sigma(\sigma) = \sigma^2 I_2$. -/
def droneSigma (σ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := (σ ^ 2) • 1

/-- The altitude projection normal $w = \begin{bmatrix} 1 \\ 0 \end{bmatrix}$. -/
def droneW : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- The combined altitude-velocity direction $w_{11} = \begin{bmatrix} 1 \\ 1 \end{bmatrix}$. -/
def droneW11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

/-- The double-integrator drift matrix is nilpotent of index $2$: $A^2 = 0$. -/
@[simp, grind =] theorem droneA_mul_droneA : droneA * droneA = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [droneA, Matrix.mul_apply, Fin.sum_univ_two]

/-- All powers $A^k$ for $k \ge 2$ vanish for the double-integrator matrix. -/
private theorem droneA_pow_add_two (k : ℕ) : droneA ^ (k + 2) = 0 := by
  rw [pow_add, sq, droneA_mul_droneA, mul_zero]

/-- Closed-form matrix exponential $\Psi(T, s) = \exp((T - s) A) = I + (T - s) A$. -/
theorem ltiTransition_droneA (T s : ℝ) : ltiTransition droneA T s = 1 + (T - s) • droneA := by
  rw [ltiTransition_def, NormedSpace.exp_eq_tsum ℝ]; dsimp only
  rw [tsum_eq_sum (s := {0, 1})]
  · simp [Finset.sum_pair zero_ne_one]
  · intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [smul_pow, droneA_pow_add_two, smul_zero, smul_zero]

/-- For $\sigma \ne 0$, the drone noise covariance $\Sigma(\sigma) = \sigma^2 I_2$ is PD. -/
theorem posDef_droneSigma {σ : ℝ} (hσ : σ ≠ 0) : (droneSigma σ).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- Inverse of a scalar multiple of the identity matrix. -/
private theorem inv_smul_one {k : Type*} [Fintype k] [DecidableEq k] (c : ℝ) :
    (c • (1 : Matrix k k ℝ))⁻¹ = c⁻¹ • (1 : Matrix k k ℝ) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · exact Matrix.inv_eq_right_inv
      (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, mul_one])

/-- The drone effort matrix $M = B^\top \Sigma(\sigma)^{-1} B$ equals $(\sigma^2)^{-1} I_1$. -/
theorem effortMatrix_drone_eq (σ : ℝ) :
    effortMatrix droneB (droneSigma σ) = (σ ^ 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  simp [effortMatrix_def, droneSigma, inv_smul_one, droneB, Matrix.mul_apply, Fin.sum_univ_two]

/-- The inverse of the drone effort matrix equals $\sigma^2 I_1$. -/
theorem inv_effortMatrix_drone_eq (σ : ℝ) :
    (effortMatrix droneB (droneSigma σ))⁻¹ = (σ ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  rw [effortMatrix_drone_eq, inv_smul_one, inv_inv]

/-- For $\sigma \ne 0$, the drone effort matrix $M = B^\top \Sigma(\sigma)^{-1} B$ is PD. -/
theorem posDef_effortMatrix_drone {σ : ℝ} (hσ : σ ≠ 0) :
    (effortMatrix droneB (droneSigma σ)).PosDef := by
  rw [effortMatrix_drone_eq]; exact Matrix.PosDef.one.smul (inv_pos.mpr (sq_pos_of_ne_zero hσ))

/-- Elementary polynomial integral $\int_0^T (T - s) \, ds = T^2 / 2$. -/
private theorem integral_sub_self (T : ℝ) : (∫ s in (0 : ℝ)..T, (T - s)) = T ^ 2 / 2 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x) T (a := 0) (b := T)
  simpa [sub_self] using h

/-- Elementary polynomial integral $\int_0^T (T - s)^2 \, ds = T^3 / 3$. -/
private theorem integral_sub_self_sq (T : ℝ) : (∫ s in (0 : ℝ)..T, (T - s) ^ 2) = T ^ 3 / 3 := by
  have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ 2) T (a := 0) (b := T)
  rw [sub_self, integral_pow] at h; linarith

/-- Closed-form terminal noise covariance matrix for the 2D drone double integrator. -/
theorem ltiTerminalCovariance_drone_eq (σ T : ℝ) : ltiTerminalCovariance droneA (droneSigma σ) T =
      (σ ^ 2) • Matrix.of ![![T + T ^ 3 / 3, T ^ 2 / 2], ![T ^ 2 / 2, T]] := by
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ ltiTransition droneA T s * droneSigma σ * (ltiTransition droneA T s)ᵀ
  have hF_eq : ∀ s, F s =
      Matrix.of ![![σ ^ 2 * (1 + (T - s) ^ 2), σ ^ 2 * (T - s)],
        ![σ ^ 2 * (T - s), σ ^ 2]] := fun s ↦ by
    dsimp only [F]; rw [ltiTransition_droneA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [droneA, droneSigma, Matrix.mul_apply, Fin.sum_univ_two]; ring
  ext i j
  rw [ltiTerminalCovariance_def, terminalCovariance_def, matrixIntervalIntegral_apply]
  change (∫ s in (0 : ℝ)..T, F s i j) = _
  simp_rw [hF_eq]
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have h2 : IntervalIntegrable (fun s : ℝ ↦ (T - s) ^ 2) volume 0 T :=
    (by fun_prop : Continuous fun s : ℝ ↦ (T - s) ^ 2).intervalIntegrable 0 T
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, integral_sub_self_sq]
    ring
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_sub_self]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_sub_self]
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, intervalIntegral.integral_const]; ring

/-- Closed-form $M$-weighted controllability Gramian for the 2D drone double integrator. -/
theorem ltiControllabilityGramian_drone_eq (σ T : ℝ) :
    ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) T =
      (σ ^ 2) • Matrix.of ![![T ^ 3 / 3, T ^ 2 / 2], ![T ^ 2 / 2, T]] := by
  let M := effortMatrix droneB (droneSigma σ)
  let F : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun s ↦ ltiTransition droneA T s * droneB * M⁻¹ * droneBᵀ * (ltiTransition droneA T s)ᵀ
  have hF_eq : ∀ s, F s =
      Matrix.of ![![σ ^ 2 * (T - s) ^ 2, σ ^ 2 * (T - s)],
        ![σ ^ 2 * (T - s), σ ^ 2]] := fun s ↦ by
    dsimp only [F, M]; rw [inv_effortMatrix_drone_eq, ltiTransition_droneA]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [droneA, droneB, Matrix.mul_apply, Fin.sum_univ_two]; ring
  ext i j
  rw [ltiControllabilityGramian_def, controllabilityGramian_def, matrixIntervalIntegral_apply]
  change (∫ s in (0 : ℝ)..T, F s i j) = _
  simp_rw [hF_eq]
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_sub_self_sq]
  · simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_sub_self]
  · simp only [Fin.mk_one, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_sub_self]
  · simp only [Fin.mk_one, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, intervalIntegral.integral_const]; ring

/-- Helper computing the Euclidean quadratic form of a $2 \times 2$ matrix. -/
private theorem inner_fin2_toEuclideanLin (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, A.toEuclideanLin v⟫ =
      v.ofLp 0 * (A 0 0 * v.ofLp 0 + A 0 1 * v.ofLp 1) +
        v.ofLp 1 * (A 1 0 * v.ofLp 0 + A 1 1 * v.ofLp 1) := by
  have h : ⟪v, A.toEuclideanLin v⟫ = star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) :=
    Matrix.inner_toEuclideanCLM A v v
  rw [h]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]

/-- The directional controllability quadratic form along $w = [1, 0]^\top$ equals
  $\sigma^2 T^3 / 3$. -/
theorem drone_controllabilityGramian_quadForm (σ T : ℝ) : ⟪droneW,
      (ltiControllabilityGramian droneA droneB
        (effortMatrix droneB (droneSigma σ)) T).toEuclideanLin droneW⟫ = σ ^ 2 * (T ^ 3 / 3) := by
  rw [inner_fin2_toEuclideanLin, ltiControllabilityGramian_drone_eq]; simp [droneW]

/-- The directional terminal noise variance along $w = [1, 0]^\top$ equals
  $\sigma^2 (T + T^3 / 3)$. -/
theorem drone_terminalCovariance_quadForm (σ T : ℝ) :
    ⟪droneW, (ltiTerminalCovariance droneA (droneSigma σ) T).toEuclideanLin droneW⟫ =
      σ ^ 2 * (T + T ^ 3 / 3) := by
  rw [inner_fin2_toEuclideanLin, ltiTerminalCovariance_drone_eq]; simp [droneW]

/-- At unit horizon $T = 1$ and $\sigma \ne 0$, the reachability SNR along $w = [1, 0]^\top$ is
  $1 / 4$. -/
theorem reachabilitySNR_drone_T_one_droneW {σ : ℝ} (hσ : σ ≠ 0) : reachabilitySNR
      (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1)
      (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW = 1 / 4 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [reachabilitySNR_def, drone_controllabilityGramian_quadForm, drone_terminalCovariance_quadForm]
  field_simp [hσ2]; ring

/-- At unit horizon $T = 1$ and $\sigma \ne 0$, the reachability SNR along
  $w_{11} = [1, 1]^\top$ is $7 / 10$. -/
theorem reachabilitySNR_drone_T_one_w11 {σ : ℝ} (hσ : σ ≠ 0) : reachabilitySNR
      (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1)
      (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW11 = 7 / 10 := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [reachabilitySNR_def, inner_fin2_toEuclideanLin, inner_fin2_toEuclideanLin,
    ltiControllabilityGramian_drone_eq, ltiTerminalCovariance_drone_eq]
  simp only [droneW11, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul]
  field_simp [hσ2]; ring

/-- At unit horizon $T = 1$ and $\sigma \ne 0$, the reachability SNR along $w = [1, 0]^\top$ is
  $1 / 4 = 0.25$, and in particular does not equal $7 / 10 = 0.7$. -/
theorem reachabilitySNR_drone_T_one_droneW_ne_seven_tenths {σ : ℝ} (hσ : σ ≠ 0) :
    reachabilitySNR
      (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) 1)
      (ltiTerminalCovariance droneA (droneSigma σ) 1) droneW ≠ 7 / 10 := by
  rw [reachabilitySNR_drone_T_one_droneW hσ]
  norm_num

/-- When the initial covariance $\Sigma_0 = I_2 \succ 0$ is non-degenerate, the terminal
  covariance under random initial condition $\Psi(1, 0) \Sigma_0 \Psi(1, 0)^\top + V_1$ strictly
  differs from $V_1$. -/
theorem randomInitialTerminalCovariance_drone_ne_terminalCovariance (σ : ℝ) :
    randomInitialTerminalCovariance (ltiTransition droneA) (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (droneSigma σ) 1 ≠
      terminalCovariance (ltiTransition droneA) (droneSigma σ) 1 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
  have hΨ : (ltiTransition droneA 1 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ) *
      (ltiTransition droneA 1 0)ᵀ) 1 1 = 1 := by
    rw [ltiTransition_droneA]
    simp [droneA, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [randomInitialTerminalCovariance_def, Matrix.add_apply, hΨ] at h00
  linarith

/-- Concrete instantiation of the quantile-energy equality on the 2D drone altitude gate system. -/
theorem drone_isLeast_controlEnergy_terminalHalfspace {σ T : ℝ} (hσ : σ ≠ 0) (hT : 0 < T)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (a : ℝ) {p₁ : ℝ} (hp₁ : p₁ ∈ Ioo 0 1) : IsLeast
      (controlEnergy (effortMatrix droneB (droneSigma σ)) T '' {u : ℝ → EuclideanSpace ℝ (Fin 1) |
          IntegrableOn u (Icc 0 T) ∧ IntegrableOn
            (fun s ↦ ⟪u s, (effortMatrix droneB (droneSigma σ)).toEuclideanLin (u s)⟫) (Icc 0 T) ∧
          terminalHalfspaceProb (ltiTransition droneA) droneB (droneSigma σ) T x₀ droneW a u = p₁})
      (minControlEnergyFormula
        (ltiControllabilityGramian droneA droneB (effortMatrix droneB (droneSigma σ)) T)
        (ltiTerminalCovariance droneA (droneSigma σ) T) droneW
        (terminalHalfspaceProb (ltiTransition droneA) droneB (droneSigma σ) T x₀ droneW a 0)
        p₁) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hwV : 0 < ⟪droneW,
      (terminalCovariance (ltiTransition droneA) (droneSigma σ) T).toEuclideanLin droneW⟫ := by
    change 0 < ⟪droneW, (ltiTerminalCovariance droneA (droneSigma σ) T).toEuclideanLin droneW⟫
    rw [drone_terminalCovariance_quadForm]; positivity
  have hwW : 0 < ⟪droneW, (controllabilityGramian (ltiTransition droneA) droneB
        (effortMatrix droneB (droneSigma σ)) T).toEuclideanLin droneW⟫ := by
    change 0 < ⟪droneW, (ltiControllabilityGramian droneA droneB
        (effortMatrix droneB (droneSigma σ)) T).toEuclideanLin droneW⟫
    rw [drone_controllabilityGramian_quadForm]; positivity
  exact isLeast_controlEnergy_terminalHalfspace (ltiTransition droneA) droneB (droneSigma σ)
    (posDef_effortMatrix_drone hσ) hT.le (continuous_ltiTransition droneA T) x₀ droneW a hp₁
    (posSemidef_terminalCovariance (ltiTransition droneA) (posDef_droneSigma hσ).posSemidef hT.le
      (continuous_ltiTransition droneA T))
    hwV hwW

end DroneWorkedExample

end Papers.arxiv_2510_17945
