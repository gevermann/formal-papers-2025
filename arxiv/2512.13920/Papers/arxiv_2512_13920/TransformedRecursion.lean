module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyuan Cai, Sulaiman A. Alghunaim, Ali H.
   Sayed, "DAMA: A Unified Accelerated Approach for Decentralized Nonconvex Minimax
   Optimization-Part I: Algorithm Development and Results", arXiv:2512.13920,
   https://arxiv.org/abs/2512.13920. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13920.NetworkSpectrum
public import Papers.arxiv_2512_13920.TransitionJordan
public import Papers.arxiv_2512_13920.PrimalDualDescent

/-!
# Fundamental Linear Transformation and Coupled Error Recursion

Auxiliary block variables, reparameterized primal-dual recursions, spectral block projections,
**Lemma 2 (Transformed error recursion)**, consensus/estimator-deviation identities, and
pointwise/telescoped coupled-error bounds for **DAMA** (`arXiv:2512.13920v1`, Section 3.2 and
Appendix A.2).

## Main declarations

* `auxZx`, `auxZy`, `damaTrajectory_x_eq_sub_auxZx`, `damaTrajectory_y_eq_sub_auxZy`,
  `auxZx_damaTrajectory_succ`, `auxZy_damaTrajectory_succ`,
  `reparameterized_recursion_iff_damaTrajectory`: auxiliary block variables `𝒵_{x,i}, 𝒵_{y,i}` and
  exact equivalence between the primal-dual DAMA trajectory and the reparameterized recursion.
* `invModeDiagBx`, `invModeDiagBy`, `coupledErrorX`, `coupledErrorY`: inverse mode-`B` diagonal
  matrices `Λ̂_{b_x}⁻¹, Λ̂_{b_y}⁻¹` and scaled coupled error vectors `ê_{x,i}, ê_{y,i}`.
* `centroid_damaTrajectory_x_succ`, `centroid_damaTrajectory_y_succ`,
  `centroid_damaTrajectory_x_succ_gradErr`, `centroid_damaTrajectory_y_succ_gradErr`,
  `coupledErrorX_damaTrajectory_succ`, `coupledErrorY_damaTrajectory_succ`,
  `transformed_error_recursion`: **Lemma 2** and Appendix A.2 transformed recursions.
* `norm_scaled_coupledError_sq`, `norm_UHatBlock_transpose_xy_sq`, `centroid_auxZx`,
  `centroid_auxZy`, `norm_invModeDiagB_auxZ_sq_le`: consensus disagreement and scaled estimator
  deviation identities and bounds.
* `sampleInitDisagreement`, `consensus_error_le_coupledError_sq`, `coupledError_init_sq_le`,
  `coupledError_step_sq_le`, `step_increment_norm_sq_le`,
  `sum_consensus_and_increment_of_coupled_error`: per-sample initial disagreement and coupled-error
  contraction and telescoping bounds for Theorem 1.

## Source correspondence

* `arXiv:2512.13920v1` (`Part_I_Arxiv.tex`, Section 3.2 lines 1161–1187 and 1490–1618, and
  Appendix A.2 lines 2539–3060): `\eqref{main:ZxExpression}`–`\eqref{main:zy_update_rule}`,
  `\eqref{main:eq:x_finalrecursion}`–`\eqref{main:tranform:def_couplederror}`,
  `\eqref{dev_avg_Q}`, `\eqref{dev_avg}`, `\eqref{appendix:x_update_rule}`–
  `\eqref{appendix:zy_update_rule}`, and `\eqref{eq:x_finalrecursion}`–
  `\eqref{eq:ey_finalrecursion}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_13920

open scoped Matrix RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Auxiliary Block Variables & Reparameterized Recursion -/

/-- Auxiliary primal block variable `𝒵_{x,i} = μ_x 𝒜_x ℳ_{x,i} + ℬ_x 𝒟_{x,i} - ℬ_x² 𝒳_i`
(`\eqref{main:ZxExpression}`, `\eqref{proof:ZxExpression}`). -/
def auxZx {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx : ℝ)
    (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) : BlockVec K d₁ :=
  μx • matAct M.matAx Mx + matAct M.matBx s.dx - matAct (M.matBx ^ 2) s.x

/-- Defining formula for `auxZx`. -/
theorem auxZx_def {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μx : ℝ)
    (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) :
    auxZx M μx s Mx = μx • matAct M.matAx Mx + matAct M.matBx s.dx - matAct (M.matBx ^ 2) s.x := by
  rfl

/-- Auxiliary dual block variable `𝒵_{y,i} = -μ_y 𝒜_y ℳ_{y,i} + ℬ_y 𝒟_{y,i} - ℬ_y² 𝒴_i`
(`\eqref{main:ZyExpression}`). -/
def auxZy {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μy : ℝ)
    (s : PrimalDualState K d₁ d₂) (My : BlockVec K d₂) : BlockVec K d₂ :=
  -(μy • matAct M.matAy My) + matAct M.matBy s.dy - matAct (M.matBy ^ 2) s.y

/-- Defining formula for `auxZy`. -/
theorem auxZy_def {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂) (μy : ℝ)
    (s : PrimalDualState K d₁ d₂) (My : BlockVec K d₂) :
    auxZy M μy s My =
      -(μy • matAct M.matAy My) + matAct M.matBy s.dy - matAct (M.matBy ^ 2) s.y := by
  rfl

/-- Reparameterized primal iterate update `𝒳_{i+1} = (𝒜_x 𝒞_x - ℬ_x²) 𝒳_i - 𝒵_{x,i}`
(`\eqref{main:x_update_rule}`, `\eqref{appendix:x_update_rule}`). -/
theorem damaTrajectory_x_eq_sub_auxZx {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).x =
      matAct (M.matAx * M.matCx - M.matBx ^ 2) (damaTrajectory M μx μy init Mx My i).x -
        auxZx M μx (damaTrajectory M μx μy init Mx My i) (Mx i) := by
  simp only [damaTrajectory_succ, damaPrimalDualStep_x, auxZx_def, matAct_sub, matAct_smul,
    matAct_sub_left, matAct_mul]
  abel

/-- Reparameterized dual iterate update `𝒴_{i+1} = (𝒜_y 𝒞_y - ℬ_y²) 𝒴_i - 𝒵_{y,i}`
(`\eqref{main:y_update_rule}`, `\eqref{appendix:y_update_rule}`). -/
theorem damaTrajectory_y_eq_sub_auxZy {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    (damaTrajectory M μx μy init Mx My (i + 1)).y =
      matAct (M.matAy * M.matCy - M.matBy ^ 2) (damaTrajectory M μx μy init Mx My i).y -
        auxZy M μy (damaTrajectory M μx μy init Mx My i) (My i) := by
  simp only [damaTrajectory_succ, damaPrimalDualStep_y, auxZy_def, matAct_add, matAct_smul,
    matAct_sub_left, matAct_mul]
  abel

/-- Reparameterized auxiliary `x`-recursion
`𝒵_{x,i+1} = 𝒵_{x,i} + ℬ_x² 𝒳_i + μ_x 𝒜_x (ℳ_{x,i+1} - ℳ_{x,i})`
(`\eqref{main:zx_update_rule}`, `\eqref{appendix:zx_update_rule}`). -/
theorem auxZx_damaTrajectory_succ {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    auxZx M μx (damaTrajectory M μx μy init Mx My (i + 1)) (Mx (i + 1)) =
      auxZx M μx (damaTrajectory M μx μy init Mx My i) (Mx i) +
        matAct (M.matBx ^ 2) (damaTrajectory M μx μy init Mx My i).x +
        μx • matAct M.matAx (Mx (i + 1) - Mx i) := by
  simp only [auxZx_def, damaTrajectory_dx_succ, sq, matAct_add, matAct_sub, smul_sub, matAct_mul]
  abel

/-- Reparameterized auxiliary `y`-recursion
`𝒵_{y,i+1} = 𝒵_{y,i} + ℬ_y² 𝒴_i - μ_y 𝒜_y (ℳ_{y,i+1} - ℳ_{y,i})`
(`\eqref{main:zy_update_rule}`, `\eqref{appendix:zy_update_rule}`). -/
theorem auxZy_damaTrajectory_succ {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    auxZy M μy (damaTrajectory M μx μy init Mx My (i + 1)) (My (i + 1)) =
      auxZy M μy (damaTrajectory M μx μy init Mx My i) (My i) +
        matAct (M.matBy ^ 2) (damaTrajectory M μx μy init Mx My i).y -
        μy • matAct M.matAy (My (i + 1) - My i) := by
  simp only [auxZy_def, damaTrajectory_dy_succ, sq, matAct_add, matAct_sub, smul_sub, matAct_mul]
  abel

/-- Two-way equivalence between the reparameterized recursion
`\eqref{main:x_update_rule}`–`\eqref{main:zy_update_rule}` and `damaTrajectory` initialized at
`(init.x, init.y, auxZx M μx init (Mx 0), auxZy M μy init (My 0))`. -/
theorem reparameterized_recursion_iff_damaTrajectory {K d₁ d₂ : ℕ}
    (M : CombinationMatrices K d₁ d₂) (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂)
    (X : ℕ → BlockVec K d₁) (Y : ℕ → BlockVec K d₂)
    (Zx : ℕ → BlockVec K d₁) (Zy : ℕ → BlockVec K d₂) :
    ((X 0 = init.x ∧ Y 0 = init.y ∧
        Zx 0 = auxZx M μx init (Mx 0) ∧ Zy 0 = auxZy M μy init (My 0)) ∧
      ∀ i : ℕ,
        X (i + 1) = matAct (M.matAx * M.matCx - M.matBx ^ 2) (X i) - Zx i ∧
        Y (i + 1) = matAct (M.matAy * M.matCy - M.matBy ^ 2) (Y i) - Zy i ∧
        Zx (i + 1) = Zx i + matAct (M.matBx ^ 2) (X i) +
          μx • matAct M.matAx (Mx (i + 1) - Mx i) ∧
        Zy (i + 1) = Zy i + matAct (M.matBy ^ 2) (Y i) -
          μy • matAct M.matAy (My (i + 1) - My i)) ↔
      ∀ i : ℕ,
        X i = (damaTrajectory M μx μy init Mx My i).x ∧
        Y i = (damaTrajectory M μx μy init Mx My i).y ∧
        Zx i = auxZx M μx (damaTrajectory M μx μy init Mx My i) (Mx i) ∧
        Zy i = auxZy M μy (damaTrajectory M μx μy init Mx My i) (My i) := by
  constructor
  · rintro ⟨⟨hX0, hY0, hZx0, hZy0⟩, hstep⟩ i
    induction i with
    | zero => simp [hX0, hY0, hZx0, hZy0]
    | succ i ih =>
      obtain ⟨ihX, ihY, ihZx, ihZy⟩ := ih
      obtain ⟨hsX, hsY, hsZx, hsZy⟩ := hstep i
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsX, ihX, ihZx, ← damaTrajectory_x_eq_sub_auxZx]
      · rw [hsY, ihY, ihZy, ← damaTrajectory_y_eq_sub_auxZy]
      · rw [hsZx, ihX, ihZx, ← auxZx_damaTrajectory_succ]
      · rw [hsZy, ihY, ihZy, ← auxZy_damaTrajectory_succ]
  · intro h
    refine ⟨?_, fun i ↦ ?_⟩
    · simpa using h 0
    · obtain ⟨hXi, hYi, hZxi, hZyi⟩ := h i
      obtain ⟨hX1, hY1, hZx1, hZy1⟩ := h (i + 1)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hX1, hXi, hZxi, damaTrajectory_x_eq_sub_auxZx]
      · rw [hY1, hYi, hZyi, damaTrajectory_y_eq_sub_auxZy]
      · rw [hZx1, hXi, hZxi, auxZx_damaTrajectory_succ]
      · rw [hZy1, hYi, hZyi, auxZy_damaTrajectory_succ]

/-! ### 2. Inverse Mode-`B` Diagonal & Coupled Error Vectors -/

/-- Inverse mode-diagonal matrix `Λ̂_{b_x}⁻¹ = diag{λ_{b_x,m}⁻¹} ⊗ I_{d_1}`. -/
def invModeDiagBx {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : ReducedBlockMat K d₁ :=
  modeDiagMat (fun m ↦ (modeLamBx W M m)⁻¹) d₁

/-- Defining formula for `invModeDiagBx`. -/
theorem invModeDiagBx_def {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) :
    invModeDiagBx W M = modeDiagMat (fun m ↦ (modeLamBx W M m)⁻¹) d₁ := by
  rfl

/-- Inverse mode-diagonal matrix `Λ̂_{b_y}⁻¹ = diag{λ_{b_y,m}⁻¹} ⊗ I_{d_2}`. -/
def invModeDiagBy {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) : ReducedBlockMat K d₂ :=
  modeDiagMat (fun m ↦ (modeLamBy W M m)⁻¹) d₂

/-- Defining formula for `invModeDiagBy`. -/
theorem invModeDiagBy_def {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂) :
    invModeDiagBy W M = modeDiagMat (fun m ↦ (modeLamBy W M m)⁻¹) d₂ := by
  rfl

/-- Scaled primal coupled error vector
`ê_x = τ_x⁻¹ Q̂_x⁻¹ col{𝒰̂_xᵀ 𝒳, Λ̂_{b_x}⁻¹ 𝒰̂_xᵀ 𝒵_x} ∈ ℝ^{2(K - 1)d_1}`
(`\eqref{main:tranform:def_couplederror}`, `\eqref{proof:tranform:def_couplederror}`). -/
def coupledErrorX {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (τx : ℝ) (X Zx : BlockVec K d₁) : EuclideanSpace ℝ (Fin 2 × (Fin (K - 1) × Fin d₁)) :=
  τx⁻¹ • matAct Sx.QHatInv
    (stackTwoVec (matAct (UHatBlock W d₁)ᵀ X)
      (matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ Zx)))

/-- Defining formula for `coupledErrorX`. -/
theorem coupledErrorX_def {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (τx : ℝ) (X Zx : BlockVec K d₁) :
    coupledErrorX W M Sx τx X Zx =
      τx⁻¹ • matAct Sx.QHatInv
        (stackTwoVec (matAct (UHatBlock W d₁)ᵀ X)
          (matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ Zx))) := by
  rfl

/-- Scaled dual coupled error vector
`ê_y = τ_y⁻¹ Q̂_y⁻¹ col{𝒰̂_yᵀ 𝒴, Λ̂_{b_y}⁻¹ 𝒰̂_yᵀ 𝒵_y} ∈ ℝ^{2(K - 1)d_2}`
(`\eqref{main:tranform:def_couplederror}`, `\eqref{proof:tranform:def_couplederror}`). -/
def coupledErrorY {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂)
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (τy : ℝ) (Y Zy : BlockVec K d₂) : EuclideanSpace ℝ (Fin 2 × (Fin (K - 1) × Fin d₂)) :=
  τy⁻¹ • matAct Sy.QHatInv
    (stackTwoVec (matAct (UHatBlock W d₂)ᵀ Y)
      (matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ Zy)))

/-- Defining formula for `coupledErrorY`. -/
theorem coupledErrorY_def {K d₁ d₂ : ℕ} (W : Matrix (Fin K) (Fin K) ℝ)
    (M : CombinationMatrices K d₁ d₂)
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (τy : ℝ) (Y Zy : BlockVec K d₂) :
    coupledErrorY W M Sy τy Y Zy =
      τy⁻¹ • matAct Sy.QHatInv
        (stackTwoVec (matAct (UHatBlock W d₂)ᵀ Y)
          (matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ Zy))) := by
  rfl

/-! ### 3. Lemma 2 (Transformed Error Recursion) & Appendix A.2 -/

private lemma modeDiagMat_sub {m : ℕ} (lam₁ lam₂ : Fin m → ℝ) (d : ℕ) :
    modeDiagMat lam₁ d - modeDiagMat lam₂ d = modeDiagMat (fun i ↦ lam₁ i - lam₂ i) d := by
  rw [modeDiagMat_def, modeDiagMat_def, modeDiagMat_def, Matrix.diagonal_sub]

private lemma coupledError_step_core {K d : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {A B C : BlockMat K d} {la lc lb : Fin (K - 1) → ℝ}
    (S : TransitionSimilarity la lc lb (d := d))
    (hlb : ∀ m : Fin (K - 1), lb m ≠ 0)
    (hUA : (UHatBlock W d)ᵀ * A = modeDiagMat la d * (UHatBlock W d)ᵀ)
    (hUC : (UHatBlock W d)ᵀ * C = modeDiagMat lc d * (UHatBlock W d)ᵀ)
    (hUB2 : (UHatBlock W d)ᵀ * B ^ 2 = modeDiagMat (fun m ↦ lb m ^ 2) d * (UHatBlock W d)ᵀ)
    {τ c : ℝ} {X X' Z Z' M_curr M_next : BlockVec K d}
    (hX' : X' = matAct (A * C - B ^ 2) X - Z)
    (hZ' : Z' = Z + matAct (B ^ 2) X + c • matAct A (M_next - M_curr)) :
    let invLb := modeDiagMat (fun m ↦ (lb m)⁻¹) d
    τ⁻¹ • matAct S.QHatInv
        (stackTwoVec (matAct (UHatBlock W d)ᵀ X') (matAct invLb (matAct (UHatBlock W d)ᵀ Z'))) =
      matAct S.T (τ⁻¹ • matAct S.QHatInv
        (stackTwoVec (matAct (UHatBlock W d)ᵀ X) (matAct invLb (matAct (UHatBlock W d)ᵀ Z)))) -
        (c / τ) • matAct S.QHatInv (stackTwoVec 0 (matAct invLb
          (matAct (modeDiagMat la d) (matAct (UHatBlock W d)ᵀ (M_curr - M_next))))) := by
  intro invLb
  set u := matAct (UHatBlock W d)ᵀ X
  set v := matAct invLb (matAct (UHatBlock W d)ᵀ Z)
  have hLb_inv : modeDiagMat lb d * invLb = 1 := by
    rw [modeDiagMat_mul, show (fun m ↦ lb m * (lb m)⁻¹) = fun _ ↦ (1 : ℝ) from
      funext fun m ↦ mul_inv_cancel₀ (hlb m), modeDiagMat_one]
  have hinv_Lb2 : invLb * modeDiagMat (fun m ↦ lb m ^ 2) d = modeDiagMat lb d := by
    rw [modeDiagMat_mul]; congr 1; ext m; rw [sq, ← mul_assoc, inv_mul_cancel₀ (hlb m), one_mul]
  have hU_ACB : (UHatBlock W d)ᵀ * (A * C - B ^ 2) =
      modeDiagMat (fun m ↦ la m * lc m - lb m ^ 2) d * (UHatBlock W d)ᵀ := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, hUA, Matrix.mul_assoc, hUC, hUB2, ← Matrix.mul_assoc,
      ← Matrix.sub_mul, modeDiagMat_mul, modeDiagMat_sub]
  have htop : matAct (UHatBlock W d)ᵀ X' =
      matAct (modeDiagMat (fun m ↦ la m * lc m - lb m ^ 2) d) u -
        matAct (modeDiagMat lb d) v := by
    rw [hX', matAct_sub, ← matAct_mul, hU_ACB, matAct_mul]
    have hZ_eq : matAct (UHatBlock W d)ᵀ Z = matAct (modeDiagMat lb d) v := by
      dsimp only [v]; rw [← matAct_mul, hLb_inv, matAct_one]
    rw [hZ_eq]
  have hbot : matAct invLb (matAct (UHatBlock W d)ᵀ Z') =
      (matAct (modeDiagMat lb d) u + v) -
        c • matAct invLb
          (matAct (modeDiagMat la d) (matAct (UHatBlock W d)ᵀ (M_curr - M_next))) := by
    rw [hZ', matAct_add, matAct_add, matAct_smul, matAct_add, ← matAct_mul (UHatBlock W d)ᵀ, hUB2,
      matAct_mul, ← matAct_mul (UHatBlock W d)ᵀ, hUA, matAct_mul, matAct_add,
      matAct_smul, ← matAct_mul invLb (modeDiagMat _ d), hinv_Lb2]
    have hdiff : M_next - M_curr = -(M_curr - M_next) := by abel
    rw [hdiff, matAct_neg, matAct_neg, matAct_neg, smul_neg]
    abel
  have hstack : stackTwoVec (matAct (UHatBlock W d)ᵀ X')
        (matAct invLb (matAct (UHatBlock W d)ᵀ Z')) =
      matAct (transitionMat la lc lb d) (stackTwoVec u v) -
        c • stackTwoVec 0 (matAct invLb
          (matAct (modeDiagMat la d) (matAct (UHatBlock W d)ᵀ (M_curr - M_next)))) := by
    rw [htop, hbot, matAct_transitionMat_stackTwoVec,
      ← modeDiagMat_def (fun m ↦ la m * lc m - lb m ^ 2) d, ← modeDiagMat_def lb d,
      ← stackTwoVec_smul, ← stackTwoVec_sub, smul_zero, sub_zero]
  rw [hstack, matAct_sub, matAct_smul, S.matAct_qHatInv_transitionMat, smul_sub, ← matAct_smul S.T,
    smul_smul, show τ⁻¹ * c = c / τ by ring]

/-- Primal centroid update `x_{c,i+1} = x_{c,i} - μ_x m^x_{c,i}` along `damaTrajectory`
(`\eqref{main:eq:x_finalrecursion}`, `\eqref{appendix:mx_centroid}`). -/
theorem centroid_damaTrajectory_x_succ {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    centroid (damaTrajectory M μx μy init Mx My (i + 1)).x =
      centroid (damaTrajectory M μx μy init Mx My i).x - μx • centroid (Mx i) := by
  rw [damaTrajectory_succ, damaPrimalDualStep_x, centroid_sub, centroid_matAct_matAx hM,
    centroid_matAct_matBx hM, sub_zero, centroid_sub, centroid_matAct_matCx hM, centroid_smul]

/-- Dual centroid update `y_{c,i+1} = y_{c,i} + μ_y m^y_{c,i}` along `damaTrajectory`
(`\eqref{main:eq:y_finalrecursion}`, `\eqref{appendix:my_centroid}`). -/
theorem centroid_damaTrajectory_y_succ {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    centroid (damaTrajectory M μx μy init Mx My (i + 1)).y =
      centroid (damaTrajectory M μx μy init Mx My i).y + μy • centroid (My i) := by
  rw [damaTrajectory_succ, damaPrimalDualStep_y, centroid_sub, centroid_matAct_matAy hM,
    centroid_matAct_matBy hM, sub_zero, centroid_add, centroid_matAct_matCy hM, centroid_smul]

/-- Appendix A.2 primal centroid recursion decomposed into `centroid (stackedGradX ...)` and
`centroidGradErrX` (`\eqref{eq:x_finalrecursion}`). -/
theorem centroid_damaTrajectory_x_succ_gradErr {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (gradXJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₁)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    centroid (traj (i + 1)).x =
      centroid (traj i).x -
        μx • (centroid (stackedGradX gradXJ (traj i).x (traj i).y) +
          centroidGradErrX gradXJ (Mx i) (traj i).x (traj i).y) := by
  dsimp only
  rw [centroid_damaTrajectory_x_succ hM,
    centroid_eq_add_centroidGradErrX gradXJ (Mx i)
      (damaTrajectory M μx μy init Mx My i).x (damaTrajectory M μx μy init Mx My i).y]

/-- Appendix A.2 dual centroid recursion decomposed into `centroid (stackedGradY ...)` and
`centroidGradErrY` (`\eqref{eq:y_finalrecursion}`). -/
theorem centroid_damaTrajectory_y_succ_gradErr {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (gradYJ : Fin K → LocalVec d₁ → LocalVec d₂ → LocalVec d₂)
    (μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    centroid (traj (i + 1)).y =
      centroid (traj i).y +
        μy • (centroid (stackedGradY gradYJ (traj i).x (traj i).y) +
          centroidGradErrY gradYJ (My i) (traj i).x (traj i).y) := by
  dsimp only
  rw [centroid_damaTrajectory_y_succ hM,
    centroid_eq_add_centroidGradErrY gradYJ (My i)
      (damaTrajectory M μx μy init Mx My i).x (damaTrajectory M μx μy init Mx My i).y]

/-- Transformed primal coupled-error recursion (`\eqref{main:eq:ex_finalrecursion}`,
`\eqref{eq:ex_finalrecursion}`). -/
theorem coupledErrorX_damaTrajectory_succ {K d₁ d₂ : ℕ} [NeZero d₁]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (τx μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    coupledErrorX W M Sx τx (traj (i + 1)).x (auxZx M μx (traj (i + 1)) (Mx (i + 1))) =
      matAct Sx.T (coupledErrorX W M Sx τx (traj i).x (auxZx M μx (traj i) (Mx i))) -
        (μx / τx) • matAct Sx.QHatInv (stackTwoVec 0
          (matAct (invModeDiagBx W M) (matAct (modeDiagMat (modeLamAx W M) d₁)
            (matAct (UHatBlock W d₁)ᵀ (Mx i - Mx (i + 1)))))) := by
  dsimp only
  rw [coupledErrorX_def, coupledErrorX_def, invModeDiagBx_def]
  exact coupledError_step_core Sx (modeLamBx_ne_zero hM) (UHatBlock_transpose_mul_matAx hM)
    (UHatBlock_transpose_mul_matCx hM) (UHatBlock_transpose_mul_matBx_sq hM)
    (damaTrajectory_x_eq_sub_auxZx M μx μy init Mx My i)
    (auxZx_damaTrajectory_succ M μx μy init Mx My i)

/-- Transformed dual coupled-error recursion (`\eqref{main:eq:ey_finalrecursion}`,
`\eqref{eq:ey_finalrecursion}`). -/
theorem coupledErrorY_damaTrajectory_succ {K d₁ d₂ : ℕ} [NeZero d₂]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (τy μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    coupledErrorY W M Sy τy (traj (i + 1)).y (auxZy M μy (traj (i + 1)) (My (i + 1))) =
      matAct Sy.T (coupledErrorY W M Sy τy (traj i).y (auxZy M μy (traj i) (My i))) +
        (μy / τy) • matAct Sy.QHatInv (stackTwoVec 0
          (matAct (invModeDiagBy W M) (matAct (modeDiagMat (modeLamAy W M) d₂)
            (matAct (UHatBlock W d₂)ᵀ (My i - My (i + 1)))))) := by
  dsimp only
  rw [coupledErrorY_def, coupledErrorY_def, invModeDiagBy_def]
  have hZy : auxZy M μy (damaTrajectory M μx μy init Mx My (i + 1)) (My (i + 1)) =
      auxZy M μy (damaTrajectory M μx μy init Mx My i) (My i) +
        matAct (M.matBy ^ 2) (damaTrajectory M μx μy init Mx My i).y +
        (-μy) • matAct M.matAy (My (i + 1) - My i) := by
    rw [neg_smul, ← sub_eq_add_neg]; exact auxZy_damaTrajectory_succ M μx μy init Mx My i
  have hcore := coupledError_step_core Sy (modeLamBy_ne_zero hM) (UHatBlock_transpose_mul_matAy hM)
    (UHatBlock_transpose_mul_matCy hM) (UHatBlock_transpose_mul_matBy_sq hM)
    (damaTrajectory_y_eq_sub_auxZy M μx μy init Mx My i) hZy (τ := τy)
  simpa only [neg_div, neg_smul, sub_neg_eq_add] using hcore

/-- **Lemma 2 (Transformed error recursion)** (`\label{main:eq:x_finalrecursion}`–
`\label{main:eq:ey_finalrecursion}`): under Assumption 4 (`CombinationMatrixAssumption`), packages
the joint centroid and scaled coupled-error recursions along `damaTrajectory`. -/
theorem transformed_error_recursion {K d₁ d₂ : ℕ} [NeZero d₁] [NeZero d₂]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (τx τy μx μy : ℝ) (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    centroid (traj (i + 1)).x = centroid (traj i).x - μx • centroid (Mx i) ∧
      centroid (traj (i + 1)).y = centroid (traj i).y + μy • centroid (My i) ∧
      coupledErrorX W M Sx τx (traj (i + 1)).x (auxZx M μx (traj (i + 1)) (Mx (i + 1))) =
        matAct Sx.T (coupledErrorX W M Sx τx (traj i).x (auxZx M μx (traj i) (Mx i))) -
          (μx / τx) • matAct Sx.QHatInv (stackTwoVec 0
            (matAct (invModeDiagBx W M) (matAct (modeDiagMat (modeLamAx W M) d₁)
              (matAct (UHatBlock W d₁)ᵀ (Mx i - Mx (i + 1)))))) ∧
      coupledErrorY W M Sy τy (traj (i + 1)).y (auxZy M μy (traj (i + 1)) (My (i + 1))) =
        matAct Sy.T (coupledErrorY W M Sy τy (traj i).y (auxZy M μy (traj i) (My i))) +
          (μy / τy) • matAct Sy.QHatInv (stackTwoVec 0
            (matAct (invModeDiagBy W M) (matAct (modeDiagMat (modeLamAy W M) d₂)
              (matAct (UHatBlock W d₂)ᵀ (My i - My (i + 1)))))) :=
  ⟨centroid_damaTrajectory_x_succ hM μx μy init Mx My i,
    centroid_damaTrajectory_y_succ hM μx μy init Mx My i,
    coupledErrorX_damaTrajectory_succ hM Sx τx μx μy init Mx My i,
    coupledErrorY_damaTrajectory_succ hM Sy τy μx μy init Mx My i⟩

/-! ### 4. Consensus & Scaled Estimator Deviation Identities (`\eqref{dev_avg_Q}`–`1603`) -/

/-- Exact squared-norm decomposition of `τ_x Q̂_x ê_x` and `τ_y Q̂_y ê_y` for `τ_x ≠ 0`, `τ_y ≠ 0`
(`\eqref{dev_avg_Q}`). -/
theorem norm_scaled_coupledError_sq {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂}
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    {τx τy : ℝ} (hτx : τx ≠ 0) (hτy : τy ≠ 0)
    (X Zx : BlockVec K d₁) (Y Zy : BlockVec K d₂) :
    ‖τx • matAct Sx.QHat (coupledErrorX W M Sx τx X Zx)‖ ^ 2 +
        ‖τy • matAct Sy.QHat (coupledErrorY W M Sy τy Y Zy)‖ ^ 2 =
      ‖matAct (UHatBlock W d₁)ᵀ X‖ ^ 2 + ‖matAct (UHatBlock W d₂)ᵀ Y‖ ^ 2 +
        ‖matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ Zx)‖ ^ 2 +
        ‖matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ Zy)‖ ^ 2 := by
  rw [coupledErrorX_def, coupledErrorY_def, matAct_smul, matAct_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hτx, mul_inv_cancel₀ hτy, one_smul, one_smul, Sx.matAct_qHat_qHatInv,
    Sy.matAct_qHat_qHatInv, norm_stackTwoVec_sq, norm_stackTwoVec_sq]
  ring

/-- Non-consensus projection squared-norm identity
`‖𝒰̂_xᵀ 𝒳‖² + ‖𝒰̂_yᵀ 𝒴‖² = ‖𝒳 - 𝟙_K ⊗ x_c‖² + ‖𝒴 - 𝟙_K ⊗ y_c‖²` (`\eqref{dev_avg}`). -/
theorem norm_UHatBlock_transpose_xy_sq {K d₁ d₂ : ℕ} [NeZero K]
    {W : Matrix (Fin K) (Fin K) ℝ} (hW : IsValidMixingMatrix W)
    (X : BlockVec K d₁) (Y : BlockVec K d₂) :
    ‖matAct (UHatBlock W d₁)ᵀ X‖ ^ 2 + ‖matAct (UHatBlock W d₂)ᵀ Y‖ ^ 2 =
      ‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2 := by
  rw [norm_matAct_UHatBlock_transpose_sq hW X, norm_matAct_UHatBlock_transpose_sq hW Y]

/-- Centroid identity `centroid (auxZx M μx s Mx) = μx • centroid Mx` under Assumption 4
(lines 1591–1608). -/
theorem centroid_auxZx {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (μx : ℝ) (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) :
    centroid (auxZx M μx s Mx) = μx • centroid Mx := by
  rw [auxZx_def, sq, matAct_mul, centroid_sub, centroid_add, centroid_smul,
    centroid_matAct_matAx hM, centroid_matAct_matBx hM, centroid_matAct_matBx hM, add_zero,
    sub_zero]

/-- Centroid identity `centroid (auxZy M μy s My) = -(μy • centroid My)` under Assumption 4
(lines 1591–1608). -/
theorem centroid_auxZy {K d₁ d₂ : ℕ} {W : Matrix (Fin K) (Fin K) ℝ}
    {M : CombinationMatrices K d₁ d₂} (hM : CombinationMatrixAssumption W M)
    (μy : ℝ) (s : PrimalDualState K d₁ d₂) (My : BlockVec K d₂) :
    centroid (auxZy M μy s My) = -(μy • centroid My) := by
  rw [auxZy_def, sq, matAct_mul, centroid_sub, centroid_add, centroid_neg, centroid_smul,
    centroid_matAct_matAy hM, centroid_matAct_matBy hM, centroid_matAct_matBy hM, add_zero,
    sub_zero]

/-- Scaled estimator deviation bound bounding `‖Λ̂_{b_x}⁻¹ 𝒰̂_xᵀ 𝒵_x‖² + ‖Λ̂_{b_y}⁻¹ 𝒰̂_yᵀ 𝒵_y‖²`
by `‖Λ̂_{b_x}⁻¹‖² ‖𝒵_x - μ_x (𝟙_K ⊗ m^x_c)‖² + ‖Λ̂_{b_y}⁻¹‖² ‖𝒵_y - μ_y (-𝟙_K ⊗ m^y_c)‖²`
(lines 1576–1603). -/
theorem norm_invModeDiagB_auxZ_sq_le {K d₁ d₂ : ℕ} [NeZero K]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M) (μx μy : ℝ)
    (s : PrimalDualState K d₁ d₂) (Mx : BlockVec K d₁) (My : BlockVec K d₂) :
    ‖matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ (auxZx M μx s Mx))‖ ^ 2 +
        ‖matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ (auxZy M μy s My))‖ ^ 2 ≤
      ‖invModeDiagBx W M‖ ^ 2 * ‖auxZx M μx s Mx - μx • consensusVec K (centroid Mx)‖ ^ 2 +
        ‖invModeDiagBy W M‖ ^ 2 *
          ‖auxZy M μy s My - μy • (-consensusVec K (centroid My))‖ ^ 2 := by
  have hW := ((combinationMatrixAssumption_iff W M).mp hM).1
  have hx : ‖matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ (auxZx M μx s Mx))‖ ^ 2 ≤
      ‖invModeDiagBx W M‖ ^ 2 * ‖auxZx M μx s Mx - μx • consensusVec K (centroid Mx)‖ ^ 2 := by
    calc ‖matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ (auxZx M μx s Mx))‖ ^ 2
        ≤ (‖invModeDiagBx W M‖ * ‖matAct (UHatBlock W d₁)ᵀ (auxZx M μx s Mx)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_matAct_le _ _) 2
      _ = ‖invModeDiagBx W M‖ ^ 2 * ‖auxZx M μx s Mx - μx • consensusVec K (centroid Mx)‖ ^ 2 := by
          rw [mul_pow, norm_matAct_UHatBlock_transpose_sq hW, centroid_auxZx hM, consensusVec_smul]
  have hy : ‖matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ (auxZy M μy s My))‖ ^ 2 ≤
      ‖invModeDiagBy W M‖ ^ 2 *
        ‖auxZy M μy s My - μy • (-consensusVec K (centroid My))‖ ^ 2 := by
    calc ‖matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ (auxZy M μy s My))‖ ^ 2
        ≤ (‖invModeDiagBy W M‖ * ‖matAct (UHatBlock W d₂)ᵀ (auxZy M μy s My)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_matAct_le _ _) 2
      _ = ‖invModeDiagBy W M‖ ^ 2 *
            ‖auxZy M μy s My - μy • (-consensusVec K (centroid My))‖ ^ 2 := by
          rw [mul_pow, norm_matAct_UHatBlock_transpose_sq hW, centroid_auxZy hM, consensusVec_neg,
            consensusVec_smul, smul_neg]
  exact add_le_add hx hy

/-! ### 5. Pointwise & Telescoped Coupled-Error Bounds for Theorem 1 (`τ_x = τ_y = 1`) -/

/-- Deterministic per-sample initial gradient disagreement
`K⁻¹ (‖(𝒜_x - K⁻¹ (𝟙_K 𝟙_Kᵀ ⊗ I_{d_1})) ℳ_{x,0}‖² + ‖(𝒜_y - K⁻¹ (𝟙_K 𝟙_Kᵀ ⊗ I_{d_2})) ℳ_{y,0}‖²)`
whose expectation defines `ζ₀²` in Theorem 1. -/
def sampleInitDisagreement {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (Mx₀ : BlockVec K d₁) (My₀ : BlockVec K d₂) : ℝ :=
  (K : ℝ)⁻¹ *
    (‖matAct (M.matAx - consensusMat K d₁) Mx₀‖ ^ 2 +
      ‖matAct (M.matAy - consensusMat K d₂) My₀‖ ^ 2)

/-- Defining formula for `sampleInitDisagreement`. -/
theorem sampleInitDisagreement_def {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (Mx₀ : BlockVec K d₁) (My₀ : BlockVec K d₂) :
    sampleInitDisagreement M Mx₀ My₀ =
      (K : ℝ)⁻¹ *
        (‖matAct (M.matAx - consensusMat K d₁) Mx₀‖ ^ 2 +
          ‖matAct (M.matAy - consensusMat K d₂) My₀‖ ^ 2) := by
  rfl

/-- Nonnegativity `0 ≤ sampleInitDisagreement M Mx₀ My₀`. -/
theorem sampleInitDisagreement_nonneg {K d₁ d₂ : ℕ} (M : CombinationMatrices K d₁ d₂)
    (Mx₀ : BlockVec K d₁) (My₀ : BlockVec K d₂) :
    0 ≤ sampleInitDisagreement M Mx₀ My₀ := by
  rw [sampleInitDisagreement_def]; positivity

private lemma norm_matAct_sq_le_of_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Q : Matrix ι ι ℝ} {qSq : ℝ} (hQ : ‖Q‖ ^ 2 ≤ qSq) (v : EuclideanSpace ℝ ι) :
    ‖matAct Q v‖ ^ 2 ≤ qSq * ‖v‖ ^ 2 := by
  calc ‖matAct Q v‖ ^ 2 ≤ (‖Q‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_matAct_le Q v) 2
    _ = ‖Q‖ ^ 2 * ‖v‖ ^ 2 := mul_pow _ _ 2
    _ ≤ qSq * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hQ (sq_nonneg _)

/-- Bounds network consensus disagreement `‖𝒳 - 𝟙_K ⊗ x_c‖² + ‖𝒴 - 𝟙_K ⊗ y_c‖²` by
`max{‖Q̂_x‖², ‖Q̂_y‖²}` times the unscaled (`τ_x = τ_y = 1`) squared coupled error. -/
theorem consensus_error_le_coupledError_sq {K d₁ d₂ : ℕ} [NeZero K]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (X Zx : BlockVec K d₁) (Y Zy : BlockVec K d₂) :
    ‖X - consensusVec K (centroid X)‖ ^ 2 + ‖Y - consensusVec K (centroid Y)‖ ^ 2 ≤
      max (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2) *
        (‖coupledErrorX W M Sx 1 X Zx‖ ^ 2 + ‖coupledErrorY W M Sy 1 Y Zy‖ ^ 2) := by
  have hW := ((combinationMatrixAssumption_iff W M).mp hM).1
  have hid := norm_scaled_coupledError_sq Sx Sy one_ne_zero one_ne_zero X Zx Y Zy
  simp only [one_smul, norm_UHatBlock_transpose_xy_sq hW X Y] at hid
  linarith [hid, sq_nonneg ‖matAct (invModeDiagBx W M) (matAct (UHatBlock W d₁)ᵀ Zx)‖,
    sq_nonneg ‖matAct (invModeDiagBy W M) (matAct (UHatBlock W d₂)ᵀ Zy)‖,
    norm_matAct_sq_le_of_sq_le (le_max_left (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2))
      (coupledErrorX W M Sx 1 X Zx),
    norm_matAct_sq_le_of_sq_le (le_max_right (‖Sx.QHat‖ ^ 2) (‖Sy.QHat‖ ^ 2))
      (coupledErrorY W M Sy 1 Y Zy)]

private lemma norm_smul_qHatInv_stackZero_sq_le {K d : ℕ}
    {QInv : Matrix (Fin 2 × (Fin (K - 1) × Fin d)) (Fin 2 × (Fin (K - 1) × Fin d)) ℝ}
    {invLb : ReducedBlockMat K d} {qInvSq invB μ_ub c : ℝ}
    (hq : ‖QInv‖ ^ 2 ≤ qInvSq) (hq_nn : 0 ≤ qInvSq)
    (hB : ‖invLb‖ ^ 2 ≤ invB) (hc : c ^ 2 ≤ μ_ub ^ 2) (v : ReducedBlockVec K d) :
    ‖c • matAct QInv (stackTwoVec 0 (matAct invLb v))‖ ^ 2 ≤
      qInvSq * invB * μ_ub ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 := norm_matAct_sq_le_of_sq_le hq (stackTwoVec (0 : ReducedBlockVec K d) (matAct invLb v))
  rw [norm_stackTwoVec_sq, norm_zero, zero_pow two_ne_zero, zero_add] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (norm_matAct_sq_le_of_sq_le hB v) hq_nn)
  calc c ^ 2 * ‖matAct QInv (stackTwoVec 0 (matAct invLb v))‖ ^ 2
      ≤ μ_ub ^ 2 * (qInvSq * (invB * ‖v‖ ^ 2)) :=
        mul_le_mul hc h2 (sq_nonneg _) (sq_nonneg _)
    _ = qInvSq * invB * μ_ub ^ 2 * ‖v‖ ^ 2 := by ring

/-- Initial coupled-error bound at `i = 0` under consensus primal initialization (`𝒳_0, 𝒴_0` in
consensus) and zero dual initialization (`𝒟_{x,0} = 0`, `𝒟_{y,0} = 0`), with `0 ≤ μ_x ≤ μ_y`. -/
theorem coupledError_init_sq_le {K d₁ d₂ : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    {init : PrimalDualState K d₁ d₂} (hX0 : IsInConsensus init.x) (hY0 : IsInConsensus init.y)
    (hDx0 : init.dx = 0) (hDy0 : init.dy = 0) {μx μy : ℝ} (hμx_nn : 0 ≤ μx) (hμxy : μx ≤ μy)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) :
    (K : ℝ)⁻¹ *
        (‖coupledErrorX W M Sx 1 init.x (auxZx M μx init (Mx 0))‖ ^ 2 +
          ‖coupledErrorY W M Sy 1 init.y (auxZy M μy init (My 0))‖ ^ 2) ≤
      max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2) * invLamMinBSq W M * μy ^ 2 *
        sampleInitDisagreement M (Mx 0) (My 0) := by
  have hM' := (combinationMatrixAssumption_iff W M).mp hM
  have hW := hM'.1; have hNull := hM'.2.2.2.2.2.2.1
  set qInvSq : ℝ := max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2)
  have hqInv_nn : 0 ≤ qInvSq := (sq_nonneg _).trans (le_max_left _ _)
  have hBx_le : ‖invModeDiagBx W M‖ ^ 2 ≤ invLamMinBSq W M := by
    rw [invModeDiagBx_def]; exact norm_modeDiagMat_inv_modeLamBx_sq_le hM
  have hBy_le : ‖invModeDiagBy W M‖ ^ 2 ≤ invLamMinBSq W M := by
    rw [invModeDiagBy_def]; exact norm_modeDiagMat_inv_modeLamBy_sq_le hM
  have hUX0 : matAct (UHatBlock W d₁)ᵀ init.x = 0 := by
    rw [(isInConsensus_iff_eq_consensusVec_centroid init.x).mp hX0,
      matAct_UHatBlock_transpose_consensusVec hW]
  have hUY0 : matAct (UHatBlock W d₂)ᵀ init.y = 0 := by
    rw [(isInConsensus_iff_eq_consensusVec_centroid init.y).mp hY0,
      matAct_UHatBlock_transpose_consensusVec hW]
  have hZx0 : auxZx M μx init (Mx 0) = μx • matAct M.matAx (Mx 0) := by
    rw [auxZx_def, hDx0, sq, matAct_mul, ((hasConsensusNullspace_iff M.matBx).mp hNull.1 _).mpr hX0,
      matAct_zero_right, add_zero, sub_zero]
  have hZy0 : auxZy M μy init (My 0) = (-μy) • matAct M.matAy (My 0) := by
    rw [auxZy_def, hDy0, sq, matAct_mul, ((hasConsensusNullspace_iff M.matBy).mp hNull.2 _).mpr hY0,
      matAct_zero_right, add_zero, sub_zero, neg_smul]
  have hx : ‖coupledErrorX W M Sx 1 init.x (auxZx M μx init (Mx 0))‖ ^ 2 ≤
      qInvSq * invLamMinBSq W M * μy ^ 2 * ‖matAct (M.matAx - consensusMat K d₁) (Mx 0)‖ ^ 2 := by
    rw [coupledErrorX_def, inv_one, one_smul, hUX0, hZx0, matAct_smul, matAct_smul,
      ← smul_zero μx, stackTwoVec_smul, matAct_smul]
    simpa only [norm_matAct_UHatBlock_transpose_sq hW, centroid_matAct_matAx hM,
      ← matAct_consensusMat, ← matAct_sub_left] using
      norm_smul_qHatInv_stackZero_sq_le (le_max_left _ _) hqInv_nn hBx_le
        (pow_le_pow_left₀ hμx_nn hμxy 2) (matAct (UHatBlock W d₁)ᵀ (matAct M.matAx (Mx 0)))
  have hy : ‖coupledErrorY W M Sy 1 init.y (auxZy M μy init (My 0))‖ ^ 2 ≤
      qInvSq * invLamMinBSq W M * μy ^ 2 * ‖matAct (M.matAy - consensusMat K d₂) (My 0)‖ ^ 2 := by
    rw [coupledErrorY_def, inv_one, one_smul, hUY0, hZy0, matAct_smul, matAct_smul,
      ← smul_zero (-μy), stackTwoVec_smul, matAct_smul]
    simpa only [norm_matAct_UHatBlock_transpose_sq hW, centroid_matAct_matAy hM,
      ← matAct_consensusMat, ← matAct_sub_left] using
      norm_smul_qHatInv_stackZero_sq_le (le_max_right _ _) hqInv_nn hBy_le
        (by rw [neg_sq]) (matAct (UHatBlock W d₂)ᵀ (matAct M.matAy (My 0)))
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hx hy) (inv_nonneg.mpr (Nat.cast_nonneg K))
  rw [sampleInitDisagreement_def]; linarith [hsum]

/-- One-step geometric Young contraction bound on the unscaled (`τ_x = τ_y = 1`) joint squared
coupled error when `ρ = max ‖Sx.T‖ ‖Sy.T‖ < 1` and `0 ≤ μ_x ≤ μ_y`. -/
theorem coupledError_step_sq_le {K d₁ d₂ : ℕ} [NeZero K] [NeZero d₁] [NeZero d₂]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M)
    (Sx : TransitionSimilarity (modeLamAx W M) (modeLamCx W M) (modeLamBx W M) (d := d₁))
    (Sy : TransitionSimilarity (modeLamAy W M) (modeLamCy W M) (modeLamBy W M) (d := d₂))
    (hρ : max ‖Sx.T‖ ‖Sy.T‖ < 1) {μx μy : ℝ} (hμx_nn : 0 ≤ μx) (hμxy : μx ≤ μy)
    (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let ρ : ℝ := max ‖Sx.T‖ ‖Sy.T‖
    let traj := damaTrajectory M μx μy init Mx My
    ‖coupledErrorX W M Sx 1 (traj (i + 1)).x (auxZx M μx (traj (i + 1)) (Mx (i + 1)))‖ ^ 2 +
        ‖coupledErrorY W M Sy 1 (traj (i + 1)).y (auxZy M μy (traj (i + 1)) (My (i + 1)))‖ ^ 2 ≤
      ((1 + ρ) / 2) *
          (‖coupledErrorX W M Sx 1 (traj i).x (auxZx M μx (traj i) (Mx i))‖ ^ 2 +
            ‖coupledErrorY W M Sy 1 (traj i).y (auxZy M μy (traj i) (My i))‖ ^ 2) +
        (2 / (1 - ρ)) * max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2) *
          invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 *
          (‖Mx (i + 1) - Mx i‖ ^ 2 + ‖My (i + 1) - My i‖ ^ 2) := by
  dsimp only
  set ρ : ℝ := max ‖Sx.T‖ ‖Sy.T‖
  set traj := damaTrajectory M μx μy init Mx My
  set qInvSq : ℝ := max (‖Sx.QHatInv‖ ^ 2) (‖Sy.QHatInv‖ ^ 2)
  have hW := ((combinationMatrixAssumption_iff W M).mp hM).1
  have hρ_nn : 0 ≤ ρ := (norm_nonneg Sx.T).trans (le_max_left _ _)
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ
  have hqInv_nn : 0 ≤ qInvSq := (sq_nonneg _).trans (le_max_left _ _)
  have hInvB_nn : 0 ≤ invLamMinBSq W M :=
    (sq_nonneg _).trans (norm_modeDiagMat_inv_modeLamBx_sq_le hM)
  have hBx_le : ‖invModeDiagBx W M‖ ^ 2 ≤ invLamMinBSq W M := by
    rw [invModeDiagBx_def]; exact norm_modeDiagMat_inv_modeLamBx_sq_le hM
  have hBy_le : ‖invModeDiagBy W M‖ ^ 2 ≤ invLamMinBSq W M := by
    rw [invModeDiagBy_def]; exact norm_modeDiagMat_inv_modeLamBy_sq_le hM
  set ux := matAct (modeDiagMat (modeLamAx W M) d₁) (matAct (UHatBlock W d₁)ᵀ (Mx i - Mx (i + 1)))
  set uy := matAct (modeDiagMat (modeLamAy W M) d₂) (matAct (UHatBlock W d₂)ᵀ (My i - My (i + 1)))
  have hUx : ‖matAct (UHatBlock W d₁)ᵀ (Mx i - Mx (i + 1))‖ ^ 2 ≤ ‖Mx (i + 1) - Mx i‖ ^ 2 := by
    rw [norm_sub_rev (Mx (i + 1)) (Mx i)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_matAct_UHatBlock_transpose_le hW _) 2
  have hUy : ‖matAct (UHatBlock W d₂)ᵀ (My i - My (i + 1))‖ ^ 2 ≤ ‖My (i + 1) - My i‖ ^ 2 := by
    rw [norm_sub_rev (My (i + 1)) (My i)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_matAct_UHatBlock_transpose_le hW _) 2
  have hux_sq : ‖ux‖ ^ 2 ≤ lamMaxA W M ^ 2 * ‖Mx (i + 1) - Mx i‖ ^ 2 :=
    (norm_matAct_sq_le_of_sq_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_modeDiagMat_modeLamAx_le W M) 2) _).trans
      (mul_le_mul_of_nonneg_left hUx (sq_nonneg _))
  have huy_sq : ‖uy‖ ^ 2 ≤ lamMaxA W M ^ 2 * ‖My (i + 1) - My i‖ ^ 2 :=
    (norm_matAct_sq_le_of_sq_le
      (pow_le_pow_left₀ (norm_nonneg _) (norm_modeDiagMat_modeLamAy_le W M) 2) _).trans
      (mul_le_mul_of_nonneg_left hUy (sq_nonneg _))
  have hvx_sq : ‖-((μx / 1) • matAct Sx.QHatInv (stackTwoVec 0 (matAct (invModeDiagBx W M) ux)))‖ ^
        2 ≤ qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 * ‖Mx (i + 1) - Mx i‖ ^ 2 := by
    rw [div_one, ← neg_smul]
    exact (norm_smul_qHatInv_stackZero_sq_le (μ_ub := μy) (le_max_left _ _) hqInv_nn hBx_le
      (by rw [neg_sq]; exact pow_le_pow_left₀ hμx_nn hμxy 2) ux).trans
      ((mul_le_mul_of_nonneg_left hux_sq (by positivity)).trans_eq (by ring))
  have hvy_sq : ‖(μy / 1) • matAct Sy.QHatInv (stackTwoVec 0 (matAct (invModeDiagBy W M) uy))‖ ^
        2 ≤ qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 * ‖My (i + 1) - My i‖ ^ 2 := by
    rw [div_one]
    exact (norm_smul_qHatInv_stackZero_sq_le (le_max_right _ _) hqInv_nn hBy_le le_rfl uy).trans
      ((mul_le_mul_of_nonneg_left huy_sq (by positivity)).trans_eq (by ring))
  have hex := coupledErrorX_damaTrajectory_succ hM Sx 1 μx μy init Mx My i
  have hey := coupledErrorY_damaTrajectory_succ hM Sy 1 μx μy init Mx My i
  dsimp only at hex hey
  have hx_step : ‖coupledErrorX W M Sx 1 (traj (i + 1)).x
        (auxZx M μx (traj (i + 1)) (Mx (i + 1)))‖ ^ 2 ≤
      ((1 + ρ) / 2) * ‖coupledErrorX W M Sx 1 (traj i).x (auxZx M μx (traj i) (Mx i))‖ ^ 2 +
        (2 / (1 - ρ)) * (qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 *
          ‖Mx (i + 1) - Mx i‖ ^ 2) := by
    rw [hex, sub_eq_add_neg]
    exact (norm_matAct_add_sq_le Sx.T hρ_nn hρ (le_max_left _ _) _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvx_sq (by positivity)))
  have hy_step : ‖coupledErrorY W M Sy 1 (traj (i + 1)).y
        (auxZy M μy (traj (i + 1)) (My (i + 1)))‖ ^ 2 ≤
      ((1 + ρ) / 2) * ‖coupledErrorY W M Sy 1 (traj i).y (auxZy M μy (traj i) (My i))‖ ^ 2 +
        (2 / (1 - ρ)) * (qInvSq * invLamMinBSq W M * lamMaxA W M ^ 2 * μy ^ 2 *
          ‖My (i + 1) - My i‖ ^ 2) := by
    rw [hey]
    exact (norm_matAct_add_sq_le Sy.T hρ_nn hρ (le_max_right _ _) _ _).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hvy_sq (by positivity)))
  linarith [hx_step, hy_step]

private lemma block_increment_sq_le {K d : ℕ} [NeZero K] (X₁ X₀ : BlockVec K d) :
    ‖X₁ - X₀‖ ^ 2 ≤ (K : ℝ) * ‖centroid X₁ - centroid X₀‖ ^ 2 +
      2 * ‖X₁ - consensusVec K (centroid X₁)‖ ^ 2 +
      2 * ‖X₀ - consensusVec K (centroid X₀)‖ ^ 2 := by
  rw [norm_sq_eq_consensus_add_disagreement (X₁ - X₀), centroid_sub, consensusVec_sub,
    show (X₁ - X₀) - (consensusVec K (centroid X₁) - consensusVec K (centroid X₀)) =
      (X₁ - consensusVec K (centroid X₁)) - (X₀ - consensusVec K (centroid X₀)) by abel]
  set u := X₁ - consensusVec K (centroid X₁); set v := X₀ - consensusVec K (centroid X₀)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
  nlinarith only [hsq, sq_nonneg (‖u‖ - ‖v‖)]

/-- Orthogonal consensus-disagreement bound on the network-averaged squared iterate increment
`K⁻¹ (‖𝒳_{i+1} - 𝒳_i‖² + ‖𝒴_{i+1} - 𝒴_i‖²)` along `damaTrajectory`. -/
theorem step_increment_norm_sq_le {K d₁ d₂ : ℕ} [NeZero K]
    {W : Matrix (Fin K) (Fin K) ℝ} {M : CombinationMatrices K d₁ d₂}
    (hM : CombinationMatrixAssumption W M) (μx μy : ℝ)
    (init : PrimalDualState K d₁ d₂)
    (Mx : ℕ → BlockVec K d₁) (My : ℕ → BlockVec K d₂) (i : ℕ) :
    let traj := damaTrajectory M μx μy init Mx My
    (K : ℝ)⁻¹ * (‖(traj (i + 1)).x - (traj i).x‖ ^ 2 + ‖(traj (i + 1)).y - (traj i).y‖ ^ 2) ≤
      (μx ^ 2 * ‖centroid (Mx i)‖ ^ 2 + μy ^ 2 * ‖centroid (My i)‖ ^ 2) +
        2 * ((K : ℝ)⁻¹ *
          (‖(traj (i + 1)).x - consensusVec K (centroid (traj (i + 1)).x)‖ ^ 2 +
            ‖(traj (i + 1)).y - consensusVec K (centroid (traj (i + 1)).y)‖ ^ 2)) +
        2 * ((K : ℝ)⁻¹ *
          (‖(traj i).x - consensusVec K (centroid (traj i).x)‖ ^ 2 +
            ‖(traj i).y - consensusVec K (centroid (traj i).y)‖ ^ 2)) := by
  dsimp only
  set traj := damaTrajectory M μx μy init Mx My
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  have hx := block_increment_sq_le (traj (i + 1)).x (traj i).x
  have hy := block_increment_sq_le (traj (i + 1)).y (traj i).y
  have hx_c : ‖centroid (traj (i + 1)).x - centroid (traj i).x‖ ^ 2 =
      μx ^ 2 * ‖centroid (Mx i)‖ ^ 2 := by
    rw [centroid_damaTrajectory_x_succ hM, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hy_c : ‖centroid (traj (i + 1)).y - centroid (traj i).y‖ ^ 2 =
      μy ^ 2 * ‖centroid (My i)‖ ^ 2 := by
    rw [centroid_damaTrajectory_y_succ hM, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hx_c] at hx; rw [hy_c] at hy
  have hmul := mul_le_mul_of_nonneg_left (add_le_add hx hy) (inv_nonneg.mpr (Nat.cast_nonneg K))
  have hrhs : (K : ℝ)⁻¹ * (((K : ℝ) * (μx ^ 2 * ‖centroid (Mx i)‖ ^ 2) +
          2 * ‖(traj (i + 1)).x - consensusVec K (centroid (traj (i + 1)).x)‖ ^ 2 +
          2 * ‖(traj i).x - consensusVec K (centroid (traj i).x)‖ ^ 2) +
        ((K : ℝ) * (μy ^ 2 * ‖centroid (My i)‖ ^ 2) +
          2 * ‖(traj (i + 1)).y - consensusVec K (centroid (traj (i + 1)).y)‖ ^ 2 +
          2 * ‖(traj i).y - consensusVec K (centroid (traj i).y)‖ ^ 2)) =
      (μx ^ 2 * ‖centroid (Mx i)‖ ^ 2 + μy ^ 2 * ‖centroid (My i)‖ ^ 2) +
        2 * ((K : ℝ)⁻¹ *
          (‖(traj (i + 1)).x - consensusVec K (centroid (traj (i + 1)).x)‖ ^ 2 +
            ‖(traj (i + 1)).y - consensusVec K (centroid (traj (i + 1)).y)‖ ^ 2)) +
        2 * ((K : ℝ)⁻¹ *
          (‖(traj i).x - consensusVec K (centroid (traj i).x)‖ ^ 2 +
            ‖(traj i).y - consensusVec K (centroid (traj i).y)‖ ^ 2)) := by
    field_simp [hK]; ring
  linarith [hmul, hrhs]

/-- **`T`-step telescoped consensus and iterate-increment bounds from coupled-error contraction**:
telescopes a coupled-error sequence `E` satisfying `E (i + 1) ≤ ((1 + ρ) / 2) * E i + ...` into
explicit finite-horizon bounds on `∑ C i` and `∑ ΔXY i`. -/
theorem sum_consensus_and_increment_of_coupled_error {ρ qSq qInvSq invLamMinB lamA μy ζ₀Sq : ℝ}
    (hρ_nn : 0 ≤ ρ) (hρ_lt : ρ < 1) (hqSq : 0 ≤ qSq) (hqInvSq : 0 ≤ qInvSq)
    (hInvB : 0 ≤ invLamMinB) (hζ₀ : 0 ≤ ζ₀Sq)
    {C E D McSq ΔXY : ℕ → ℝ} {T : ℕ}
    (hE_nn : ∀ i ≤ T, 0 ≤ E i)
    (hCE : ∀ i ≤ T, C i ≤ qSq * E i)
    (hE0 : E 0 ≤ qInvSq * invLamMinB * μy ^ 2 * ζ₀Sq)
    (hE_step : ∀ i < T,
      E (i + 1) ≤ ((1 + ρ) / 2) * E i +
        (2 / (1 - ρ)) * qInvSq * invLamMinB * lamA ^ 2 * μy ^ 2 * D i)
    (hΔ_step : ∀ i < T, ΔXY i ≤ McSq i + 2 * C (i + 1) + 2 * C i) :
    (∑ i ∈ Finset.range T, C i ≤
      qSq * qInvSq * (2 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
        qSq * qInvSq * (4 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i) ∧
    (∑ i ∈ Finset.range T, ΔXY i ≤
      ∑ i ∈ Finset.range T, McSq i +
        qSq * qInvSq * (8 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
        qSq * qInvSq * (16 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  set cD : ℝ := qInvSq * invLamMinB * lamA ^ 2 * μy ^ 2
  set E₀_ub : ℝ := qInvSq * invLamMinB * μy ^ 2 * ζ₀Sq
  set sumD : ℝ := cD * ∑ i ∈ Finset.range T, D i
  have hE₀_ub_nn : 0 ≤ E₀_ub :=
    mul_nonneg (mul_nonneg (mul_nonneg hqInvSq hInvB) (sq_nonneg μy)) hζ₀
  have hstep_w : ∀ i < T, E (i + 1) ≤ ((1 + ρ) / 2) * E i + (2 / (1 - ρ)) * (cD * D i) :=
    fun i hi ↦ by dsimp only [cD]; linarith [hE_step i hi]
  have hsumE := sum_geom_contraction_le hρ_lt (hE_nn T le_rfl) hstep_w
  have hsumE_succ := sum_geom_contraction_succ_le hρ_nn hρ_lt (hE_nn T le_rfl) hstep_w
  rw [← Finset.mul_sum] at hsumE hsumE_succ
  change _ ≤ _ + (4 / (1 - ρ) ^ 2) * sumD at hsumE hsumE_succ
  have hE0_mul1 : (2 / (1 - ρ)) * E 0 ≤ (2 / (1 - ρ)) * E₀_ub :=
    mul_le_mul_of_nonneg_left hE0 (by positivity)
  have hE0_mul2 : ((1 + ρ) / (1 - ρ)) * E 0 ≤ ((1 + ρ) / (1 - ρ)) * E₀_ub :=
    mul_le_mul_of_nonneg_left hE0 (by positivity)
  have hsumC_le : ∑ i ∈ Finset.range T, C i ≤ qSq * ∑ i ∈ Finset.range T, E i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ hCE i (Nat.le_of_lt (Finset.mem_range.mp hi))
  have hpart1 : ∑ i ∈ Finset.range T, C i ≤
      qSq * qInvSq * (2 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
        qSq * qInvSq * (4 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i := by
    have hmul := mul_le_mul_of_nonneg_left (hsumE.trans (add_le_add hE0_mul1 le_rfl)) hqSq
    have hrhs : qSq * ((2 / (1 - ρ)) * E₀_ub + (4 / (1 - ρ) ^ 2) * sumD) =
        qSq * qInvSq * (2 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
          qSq * qInvSq * (4 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
            ∑ i ∈ Finset.range T, D i := by dsimp only [E₀_ub, sumD, cD]; ring
    linarith [hsumC_le, hmul, hrhs]
  have hsumΔ_le : ∑ i ∈ Finset.range T, ΔXY i ≤
      ∑ i ∈ Finset.range T, McSq i +
        qSq * (2 * ∑ i ∈ Finset.range T, E (i + 1) + 2 * ∑ i ∈ Finset.range T, E i) := by
    have hpt : ∀ i ∈ Finset.range T, ΔXY i ≤ McSq i + 2 * (qSq * E (i + 1)) + 2 * (qSq * E i) :=
      fun i hi ↦ by
        have hiT : i < T := Finset.mem_range.mp hi
        linarith [hΔ_step i hiT, hCE (i + 1) hiT, hCE i (Nat.le_of_lt hiT)]
    have hsum := Finset.sum_le_sum hpt
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    linarith [hsum]
  have hcoeff_le : 2 * (((1 + ρ) / (1 - ρ)) * E₀_ub) + 2 * ((2 / (1 - ρ)) * E₀_ub) ≤
      (8 / (1 - ρ)) * E₀_ub := by
    rw [show 2 * (((1 + ρ) / (1 - ρ)) * E₀_ub) + 2 * ((2 / (1 - ρ)) * E₀_ub) =
      ((6 + 2 * ρ) / (1 - ρ)) * E₀_ub by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) h1mρ.le) hE₀_ub_nn
  have hsumD_eq : 2 * ((4 / (1 - ρ) ^ 2) * sumD) + 2 * ((4 / (1 - ρ) ^ 2) * sumD) =
      (16 / (1 - ρ) ^ 2) * sumD := by ring
  have hpart2 : ∑ i ∈ Finset.range T, ΔXY i ≤
      ∑ i ∈ Finset.range T, McSq i +
        qSq * qInvSq * (8 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
        qSq * qInvSq * (16 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
          ∑ i ∈ Finset.range T, D i := by
    have hcombE : 2 * ∑ i ∈ Finset.range T, E (i + 1) + 2 * ∑ i ∈ Finset.range T, E i ≤
        (8 / (1 - ρ)) * E₀_ub + (16 / (1 - ρ) ^ 2) * sumD := by
      linarith [hsumE, hsumE_succ, hE0_mul1, hE0_mul2, hcoeff_le, hsumD_eq]
    have hmul := mul_le_mul_of_nonneg_left hcombE hqSq
    have hrhs : qSq * ((8 / (1 - ρ)) * E₀_ub + (16 / (1 - ρ) ^ 2) * sumD) =
        qSq * qInvSq * (8 / (1 - ρ)) * invLamMinB * μy ^ 2 * ζ₀Sq +
          qSq * qInvSq * (16 / (1 - ρ) ^ 2) * invLamMinB * lamA ^ 2 * μy ^ 2 *
            ∑ i ∈ Finset.range T, D i := by dsimp only [E₀_ub, sumD, cD]; ring
    linarith [hsumΔ_le, hmul, hrhs]
  exact ⟨hpart1, hpart2⟩

end

end Papers.arxiv_2512_13920
