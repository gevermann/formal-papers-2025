module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18865.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Exact and Classical Inexact Krylov Solvers for Weighted Data-Fitting Problems

Formalizes the exact preconditioned CGLS/LSQR solvers and the classical inexact Krylov solvers
(DAP, DPA, PDA, and DAP-LSMR), conservativity analysis, and spectral-norm gradient inexactness
bounds from `arXiv:2510.18865v1` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2510.18865».weightedQuadFunctional_sub_toEuclideanLin`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_eq_quad_of_isSymm`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_eq_half_energyNorm_sq`,
  `Papers.«arxiv-2510.18865».weightedQuadFunctional_whiteNoise`.
- `Papers.«arxiv-2510.18865».precondCGLS_LSQR_tfae`,
  `Papers.«arxiv-2510.18865».posDef_projectedNormalMatrix`,
  `Papers.«arxiv-2510.18865».existsUnique_precondCGLS_LSQR`,
  `Papers.«arxiv-2510.18865».IsPrecondGKBidiag.cgls_iff_bidiagNormalEq`,
  `Papers.«arxiv-2510.18865».isPrecondGKBidiag_of_isWeightedOrthonormalCols`,
  `Papers.«arxiv-2510.18865».exists_isFlexibleGK1_const_spd_ne_transpose_firstCols`.
- `Papers.«arxiv-2510.18865».inexactDAP_tfae`,
  `Papers.«arxiv-2510.18865».IsInexactGK.exactNormalEq_sub_eq`,
  `Papers.«arxiv-2510.18865».IsFlexibleGK1.projectedRHS_eq_initialPrec`,
  `Papers.«arxiv-2510.18865».inexactPDA_isObliqueResUpdate_iff`,
  `Papers.«arxiv-2510.18865».inexactDAPLSMR_tfae`,
  `Papers.«arxiv-2510.18865».exists_dap_lt_norm_inexactGrad_daplsmr`.
- `Papers.«arxiv-2510.18865».gradient_sub_inexactGrad_eq`,
  `Papers.«arxiv-2510.18865».norm_gradient_sub_inexactGrad_le`,
  `Papers.«arxiv-2510.18865».norm_gradient_sub_inexactGrad_le_opNorm_mul`,
  `Papers.«arxiv-2510.18865».exists_hasGradientAt_inexactGrad_iff_isSymm`,
  `Papers.«arxiv-2510.18865».exists_isInexactGK_rhs_ne_lastPrec`,
  `Papers.«arxiv-2510.18865».exists_isFlexibleGK1_inexactGrad_not_conservative`.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  Section `\label{sect:new_solvers}`, Subsection `\label{sect:PCGLS_PLSQR}`, Subsection
  `\label{sect: inexact1}`, Table `\label{tab:meth_summary}` (rows 1–6), equations
  `\label{eq: LS}`, `\label{eq: LSR}`, `\label{eq: FitPb}`, `\label{eq: g}`,
  `\label{eq:NE1_Galerkin}`, `\label{eq:NE1_PetrovGalerkin}`, `\label{eq: pGKB}`,
  `\label{eq: gk_exact}`, `\label{eq:inexact_gradient}`, `\label{def:xsubspinex}`,
  `\label{eq:NE1_Galerkin_inexact}`, `\label{iCGLS}`, `\label{eq:projrhs}`,
  `\label{eq:projected_classic}`, `\label{eq:NE2_Galerkin_inexact}`, `\label{eq: projNEgk}`,
  `\label{eq:LSMR_inexact}`, `\label{eq:bound1}`, and Remarks `\label{rem:DAvsAD}` and
  `\label{rem: iLSMR}`.

## Formalization notes

1. Eq. (3.5) requires $R^{-1}$-orthonormality of $U_{k+1}$ (or $R^{-1} = I$),
   rather than Euclidean-orthonormal `IsFlexibleGK1` with general constant SPD $R^{-1}$
   (`isPrecondGKBidiag_of_isWeightedOrthonormalCols`,
   `exists_isFlexibleGK1_const_spd_ne_transpose_firstCols`).
2. The intermediate DPA/PDA displayed equations before dropping $\widehat{E}_{k+1}$ omit the
   right-hand-side perturbation $-V_k^\top (\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0$
   (`IsInexactGK.exactNormalEq_sub_eq`, `exists_isInexactGK_rhs_ne_lastPrec`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2510_18865
open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace MatrixOrder

section Helpers
private lemma tfae_four {p₁ p₂ p₃ p₄ : Prop} (h12 : p₁ ↔ p₂) (h31 : p₃ ↔ p₁) (h41 : p₄ ↔ p₁) :
    List.TFAE [p₁, p₂, p₃, p₄] := by
  tfae_have 1 ↔ 2 := h12; tfae_have 3 ↔ 1 := h31; tfae_have 4 ↔ 1 := h41; tfae_finish

private lemma tfae_cgls {p₁ p₂ p₃ p₄ p₅ p₆ p₇ : Prop} (h14 : p₁ ↔ p₄) (h42 : p₄ ↔ p₂)
    (h63 : p₆ ↔ p₃) (h51 : p₅ ↔ p₁) (h61 : p₆ ↔ p₁) (h71 : p₇ ↔ p₁) :
    List.TFAE [p₁, p₂, p₃, p₄, p₅, p₆, p₇] := by
  tfae_have 1 ↔ 4 := h14; tfae_have 4 ↔ 2 := h42; tfae_have 6 ↔ 3 := h63
  tfae_have 5 ↔ 1 := h51; tfae_have 6 ↔ 1 := h61; tfae_have 7 ↔ 1 := h71; tfae_finish

section LinHelpers
variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
omit [Fintype I] [DecidableEq I] in
private lemma toEuclideanLin_mul_apply (A : Matrix I J ℝ) (B : Matrix J K ℝ)
    (v : EuclideanSpace ℝ K) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  apply WithLp.ofLp_injective 2; ext i; simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec]
private lemma inner_toEuclideanLin_left (B : Matrix I J ℝ) (u : EuclideanSpace ℝ I)
    (v : EuclideanSpace ℝ J) : ⟪u, B.toEuclideanLin v⟫_ℝ = ⟪Bᵀ.toEuclideanLin u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp [toEuclideanLin, toLpLin_apply, dotProduct_mulVec, vecMul_transpose]
private lemma inner_toEuclideanLin_right (B : Matrix I J ℝ) (u : EuclideanSpace ℝ J)
    (v : EuclideanSpace ℝ I) : ⟪B.toEuclideanLin u, v⟫_ℝ = ⟪u, Bᵀ.toEuclideanLin v⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_left, real_inner_comm]
omit [DecidableEq I] in
private lemma inner_isUnitaryCols_toEuclideanLin {V : Matrix I J ℝ} (hV : V.IsUnitaryCols)
    (a b : EuclideanSpace ℝ J) : ⟪V.toEuclideanLin a, V.toEuclideanLin b⟫_ℝ = ⟪a, b⟫_ℝ := by
  classical
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hV
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hVtV]; simp [toEuclideanLin]
omit [DecidableEq I] in
private lemma norm_isUnitaryCols_toEuclideanLin {V : Matrix I J ℝ} (hV : V.IsUnitaryCols)
    (a : EuclideanSpace ℝ J) : ‖V.toEuclideanLin a‖ = ‖a‖ := by
  have hsq : ‖V.toEuclideanLin a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_isUnitaryCols_toEuclideanLin hV]
  nlinarith [norm_nonneg (V.toEuclideanLin a), norm_nonneg a]
omit [Fintype I] [DecidableEq I] in
private lemma isObliqueResUpdate_colRange_iff (Wmat : Matrix J J ℝ) (Vk : Matrix J K ℝ)
    (rInit : EuclideanSpace ℝ J) (s : EuclideanSpace ℝ K) :
    IsObliqueResUpdate ((colRange Vk).map Wmat.toEuclideanLin) (colRange Vk) rInit
        (Wmat.toEuclideanLin (Vk.toEuclideanLin s)) ↔
      ∀ z ∈ colRange Vk, ⟪Wmat.toEuclideanLin (Vk.toEuclideanLin s) - rInit, z⟫_ℝ = 0 := by
  rw [isObliqueResUpdate_iff,
    and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩))]
  refine forall₂_congr fun z _ ↦ ?_; rw [show rInit - Wmat.toEuclideanLin (Vk.toEuclideanLin s) =
    -(Wmat.toEuclideanLin (Vk.toEuclideanLin s) - rInit) by abel, inner_neg_left, neg_eq_zero]
omit [DecidableEq I] in
private lemma isObliqueResUpdate_map_iff (Wmat Vmat : Matrix I J ℝ) (Vk : Matrix J K ℝ)
    (rInit : EuclideanSpace ℝ I) (s : EuclideanSpace ℝ K) :
    IsObliqueResUpdate ((colRange Vk).map Wmat.toEuclideanLin)
        ((colRange Vk).map Vmat.toEuclideanLin) rInit
        (Wmat.toEuclideanLin (Vk.toEuclideanLin s)) ↔
      ∀ z ∈ colRange Vk,
        ⟪rInit - Wmat.toEuclideanLin (Vk.toEuclideanLin s), Vmat.toEuclideanLin z⟫_ℝ = 0 := by
  rw [isObliqueResUpdate_iff,
    and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩))]
  exact ⟨fun h z hz ↦ h _ (Submodule.mem_map_of_mem hz),
    by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩
omit [DecidableEq I] in
private lemma isMinimalResUpdate_map_iff (Wmat : Matrix I J ℝ) (Vk : Matrix J K ℝ)
    (rInit : EuclideanSpace ℝ I) (s : EuclideanSpace ℝ K) :
    IsMinimalResUpdate ((colRange Vk).map Wmat.toEuclideanLin) rInit
        (Wmat.toEuclideanLin (Vk.toEuclideanLin s)) ↔
      ∀ s', ‖rInit - Wmat.toEuclideanLin (Vk.toEuclideanLin s)‖ ≤
        ‖rInit - Wmat.toEuclideanLin (Vk.toEuclideanLin s')‖ := by
  rw [isMinimalResUpdate_iff,
    and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩))]
  refine ⟨fun h s' ↦ h _ (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s', rfl⟩)), ?_⟩
  rintro h _ ⟨z, hz, rfl⟩; rcases mem_colRange_iff.mp hz with ⟨s', rfl⟩; exact h s'
open scoped Matrix.Norms.L2Operator in
omit [DecidableEq I] [Fintype K] [DecidableEq K] in
private lemma norm_toEuclideanLin_le_l2_opNorm (B : Matrix I J ℝ) (x : EuclideanSpace ℝ J) :
    ‖B.toEuclideanLin x‖ ≤ ‖B‖ * ‖x‖ := by
  have h : B.toEuclideanLin x = (EuclideanSpace.equiv I ℝ).symm (B *ᵥ x.ofLp) := rfl
  rw [h]; exact B.l2_opNorm_mulVec x
end LinHelpers

private lemma toEuclideanLin_single_zero {k : ℕ} (T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ)
    (hT : ∀ i, i ≠ 0 → T i 0 = 0) :
    T.toEuclideanLin (EuclideanSpace.single 0 1) = T 0 0 • EuclideanSpace.single 0 1 := by
  rw [toEuclideanLin_single_eq_colVec]; apply WithLp.ofLp_injective 2; ext i
  by_cases hi : i = 0
  · subst hi; simp [colVec_ofLp_apply]
  · simp [colVec_ofLp_apply, hT i hi, EuclideanSpace.single, hi]
private lemma firstCols_transpose_mul_single_zero {I : Type*} [Fintype I] {k : ℕ} [NeZero k]
    {V : Matrix I (Fin (k + 1)) ℝ} (hV : V.IsUnitaryCols) :
    (V.firstColsᵀ * V).toEuclideanLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  rw [show V.firstColsᵀ * V = firstRows (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) by
    simpa using firstCols_transpose_mul_eq_firstRows hV
      (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ), toEuclideanLin_single_eq_colVec]
  apply WithLp.ofLp_injective 2; ext i; rw [colVec_ofLp_apply, firstRows_apply]
  by_cases hi : i = 0
  · subst hi; rw [show (0 : Fin k).castSucc = (0 : Fin (k + 1)) from Fin.ext (by simp)]; simp
  · have hi' : i.castSucc ≠ (0 : Fin (k + 1)) :=
      fun h ↦ hi (Fin.ext (by simpa using congr_arg Fin.val h))
    simp [EuclideanSpace.single, hi, hi']
private lemma isRectUpperHessenberg_fin2 (M : Matrix (Fin 2) (Fin 1) ℝ) : M.IsRectUpperHessenberg :=
  Matrix.isRectUpperHessenberg_iff.mpr fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h
private lemma blockTriangular_fin2 (a b d : ℝ) :
    (Matrix.of ![![a, b], ![0, d]] : Matrix (Fin 2) (Fin 2) ℝ).BlockTriangular id :=
  fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp at h ⊢
private lemma rot34_props :
    let u₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let U₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    ‖u₀‖ = 5 ∧ ‖u₀‖ • colVec U₀ 0 = u₀ ∧ U₀.IsUnitaryCols ∧ U₀ * U₀ᵀ = 1 := by
  intro u₀ U₀
  have hn : ‖u₀‖ = 5 := by
    have hsq : ‖u₀‖ ^ 2 = 25 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [u₀, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg u₀]
  refine ⟨hn, ?_, ?_, ?_⟩
  · apply WithLp.ofLp_injective 2; ext i; rw [hn]
    fin_cases i <;> simp [U₀, u₀, colVec_ofLp_apply] <;> norm_num
  · rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; ext i j
    fin_cases i <;> fin_cases j <;> simp [U₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
end Helpers

/-! ### 1. Problem reformulation and exact functional `g(x)` -/

section ExactFunctional
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Initial-guess shift identity relating $r_0 = b - A x_0$ to the shifted argument $x_0 + x$. -/
theorem weightedQuadFunctional_sub_toEuclideanLin (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (b : EuclideanSpace ℝ m) (x₀ x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W (b - A.toEuclideanLin x₀) x =
      weightedQuadFunctional A W b (x₀ + x) := by
  rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply, map_add,
    show A.toEuclideanLin x - (b - A.toEuclideanLin x₀) =
      A.toEuclideanLin x₀ + A.toEuclideanLin x - b by abel]

/-- Setting $x_0 = 0$ in the initial-guess shift formulation recovers the unshifted objective. -/
theorem weightedQuadFunctional_sub_zero (A : Matrix m n ℝ) (W : Matrix m m ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W (b - A.toEuclideanLin 0) x = weightedQuadFunctional A W b x := by
  rw [weightedQuadFunctional_sub_toEuclideanLin, zero_add]

/-- Expanded quadratic-linear-constant form of `weightedQuadFunctional` for symmetric `W`. -/
theorem weightedQuadFunctional_eq_quad_of_isSymm (A : Matrix m n ℝ) {W : Matrix m m ℝ}
    (hW : W.IsSymm) (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W r₀ x = (1 / 2 : ℝ) * (⟪x, (Aᵀ * W * A).toEuclideanLin x⟫_ℝ -
      2 * ⟪x, (Aᵀ * W).toEuclideanLin r₀⟫_ℝ + ⟪r₀, W.toEuclideanLin r₀⟫_ℝ) := by
  rw [weightedQuadFunctional_apply, map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : ⟪A.toEuclideanLin x, W.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Aᵀ * W * A).toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_right A, ← toEuclideanLin_mul_apply Aᵀ W,
      ← toEuclideanLin_mul_apply (Aᵀ * W) A]
  have h2 : ⟪A.toEuclideanLin x, W.toEuclideanLin r₀⟫_ℝ = ⟪x, (Aᵀ * W).toEuclideanLin r₀⟫_ℝ := by
    rw [inner_toEuclideanLin_right A, ← toEuclideanLin_mul_apply Aᵀ W]
  have h3 : ⟪r₀, W.toEuclideanLin (A.toEuclideanLin x)⟫_ℝ =
      ⟪x, (Aᵀ * W).toEuclideanLin r₀⟫_ℝ := by
    rw [inner_toEuclideanLin_left, hW.eq, real_inner_comm, h2]
  rw [h1, h2, h3]; ring

/-- Energy-norm representation $g_W(x) = \frac{1}{2}\|A x - r_0\|_W^2$ when $W \ge 0$. -/
theorem weightedQuadFunctional_eq_half_energyNorm_sq (A : Matrix m n ℝ) {W : Matrix m m ℝ}
    (hW : W.PosSemidef) (r₀ : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A W r₀ x = (1 / 2 : ℝ) * W.energyNorm (A.toEuclideanLin x - r₀) ^ 2 := by
  rw [weightedQuadFunctional_apply, ← Matrix.weightedInner_def,
    Matrix.weightedInner_self_eq_energyNorm_sq hW]; rfl

/-- Gaussian white-noise reduction ($R = \sigma^2 I$, $\sigma \neq 0$) to ordinary least squares. -/
theorem weightedQuadFunctional_whiteNoise (A : Matrix m n ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    weightedQuadFunctional A (((σ ^ 2 : ℝ) • (1 : Matrix m m ℝ))⁻¹) b x =
        (σ ^ 2)⁻¹ * ((1 / 2 : ℝ) * ‖A.toEuclideanLin x - b‖ ^ 2) ∧
      ((∀ y, weightedQuadFunctional A (((σ ^ 2 : ℝ) • (1 : Matrix m m ℝ))⁻¹) b x ≤
          weightedQuadFunctional A (((σ ^ 2 : ℝ) • (1 : Matrix m m ℝ))⁻¹) b y) ↔
        A.IsLeastSquaresSol b x) := by
  let S : Matrix m m ℝ := (σ ^ 2 : ℝ) • 1
  have hdet : IsUnit S.det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact IsUnit.pow _ (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hσ))
  have hInv : S⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix m m ℝ) := by
    have hmul : S * ((σ ^ 2)⁻¹ • (1 : Matrix m m ℝ)) = 1 := by
      dsimp only [S]; rw [smul_mul_smul_comm, mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_mul, one_smul]
    simpa [Matrix.nonsing_inv_mul _ hdet] using (congr_arg (S⁻¹ * ·) hmul).symm
  have hF (z) : weightedQuadFunctional A S⁻¹ b z =
      (σ ^ 2)⁻¹ * ((1 / 2 : ℝ) * ‖A.toEuclideanLin z - b‖ ^ 2) := by
    rw [weightedQuadFunctional_apply, hInv, map_smul, LinearMap.smul_apply,
      show (1 : Matrix m m ℝ).toEuclideanLin (A.toEuclideanLin z - b) = A.toEuclideanLin z - b by
        simp [toEuclideanLin], inner_smul_right, real_inner_self_eq_norm_sq]; ring
  refine ⟨hF x, ?_⟩; rw [Matrix.isLeastSquaresSol_iff]; refine forall_congr' fun y ↦ ?_
  rw [hF x, hF y, mul_le_mul_iff_right₀ (inv_pos.mpr (sq_pos_of_ne_zero hσ))]
  constructor <;> intro h <;>
    nlinarith [norm_nonneg (A.toEuclideanLin x - b), norm_nonneg (A.toEuclideanLin y - b)]
end ExactFunctional

/-! ### 2. Preconditioned CGLS and LSQR (`Section 3.1`, Table 1 rows 1–2) -/

section PrecondCGLSLSQR
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Seven-way equivalence of preconditioned CGLS and LSQR over $\mathcal{R}(V_k)$ for SPD
$R^{-1}$. -/
theorem precondCGLS_LSQR_tfae {k : ℕ} (A : Matrix m n ℝ) {Rinv : Matrix m m ℝ}
    (hRinv : Rinv.PosDef) (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ)
    (s : EuclideanSpace ℝ (Fin k)) :
    List.TFAE
      [∀ z ∈ colRange Vk,
          ⟪gradient (weightedQuadFunctional A Rinv r₀) (Vk.toEuclideanLin s), z⟫_ℝ = 0,
       (Vkᵀ * Aᵀ * Rinv * A * Vk).toEuclideanLin s = (Vkᵀ * Aᵀ * Rinv).toEuclideanLin r₀,
       ∀ s', restrictedQuadFunctional A Rinv r₀ Vk s ≤ restrictedQuadFunctional A Rinv r₀ Vk s',
       gradient (restrictedQuadFunctional A Rinv r₀ Vk) s = 0,
       IsObliqueResUpdate ((colRange Vk).map (Aᵀ * Rinv * A).toEuclideanLin) (colRange Vk)
         ((Aᵀ * Rinv).toEuclideanLin r₀) ((Aᵀ * Rinv * A).toEuclideanLin (Vk.toEuclideanLin s)),
       IsMinimalResUpdate ((colRange Vk).map (CFC.sqrt Rinv * A).toEuclideanLin)
         ((CFC.sqrt Rinv).toEuclideanLin r₀)
         ((CFC.sqrt Rinv * A).toEuclideanLin (Vk.toEuclideanLin s)),
       ∀ w ∈ (colRange Vk).map A.toEuclideanLin,
         Rinv.weightedInner w (r₀ - A.toEuclideanLin (Vk.toEuclideanLin s)) = 0] := by
  have hSymm : Rinv.IsSymm := Matrix.isHermitian_iff_isSymm.mp hRinv.isHermitian
  let P := CFC.sqrt Rinv; let xk := Vk.toEuclideanLin s
  have hPS : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Rinv)).isHermitian
  have hPtP : Pᵀ * P = Rinv := by simpa [P, hPS.eq] using hRinv.posSemidef.sqrt_mul_transpose_sqrt
  have hQuad (t) : restrictedQuadFunctional A Rinv r₀ Vk t =
      (1 / 2 : ℝ) * ‖P.toEuclideanLin r₀ - (P * A).toEuclideanLin (Vk.toEuclideanLin t)‖ ^ 2 := by
    rw [restrictedQuadFunctional_apply, weightedQuadFunctional_apply, ← hPtP,
      toEuclideanLin_mul_apply Pᵀ P, ← inner_toEuclideanLin_right P, real_inner_self_eq_norm_sq,
      map_sub, ← toEuclideanLin_mul_apply P A, norm_sub_rev]
  have hW (z) : Rinv.weightedInner (A.toEuclideanLin z) (r₀ - A.toEuclideanLin xk) =
      -⟪gradient (weightedQuadFunctional A Rinv r₀) xk, z⟫_ℝ := by
    rw [Matrix.weightedInner_def, inner_toEuclideanLin_right A, ← toEuclideanLin_mul_apply Aᵀ Rinv,
      real_inner_comm, gradient_weightedQuadFunctional_of_isSymm A hSymm,
      show r₀ - A.toEuclideanLin xk = -(A.toEuclideanLin xk - r₀) by abel, map_neg, inner_neg_left]
  refine tfae_cgls ?_ ?_ ?_ ?_ ?_ ?_
  · rw [orthog_colRange_iff, gradient_weightedQuadFunctional_of_isSymm A hSymm,
      gradient_restrictedQuadFunctional_of_isSymm A hSymm, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc]
  · rw [gradient_restrictedQuadFunctional_of_isSymm A hSymm, map_sub, sub_eq_zero,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [isMinimalResUpdate_map_iff]; refine forall_congr' fun s' ↦ ?_; rw [hQuad s, hQuad s']
    constructor <;> intro h <;> nlinarith [norm_nonneg (P.toEuclideanLin r₀ -
      (P * A).toEuclideanLin xk),
      norm_nonneg (P.toEuclideanLin r₀ - (P * A).toEuclideanLin (Vk.toEuclideanLin s'))]
  · rw [isObliqueResUpdate_colRange_iff]; refine forall₂_congr fun z _ ↦ ?_
    rw [gradient_weightedQuadFunctional_of_isSymm A hSymm, map_sub,
      ← toEuclideanLin_mul_apply (Aᵀ * Rinv) A]
  · rw [isMinimalResUpdate_iff_isObliqueResUpdate_self, isObliqueResUpdate_map_iff]
    refine forall₂_congr fun z _ ↦ ?_
    rw [toEuclideanLin_mul_apply P A, toEuclideanLin_mul_apply P A, ← map_sub,
      inner_toEuclideanLin_left P, ← toEuclideanLin_mul_apply Pᵀ P, hPtP,
      real_inner_comm (A.toEuclideanLin z), ← Matrix.weightedInner_def, hW z, neg_eq_zero]
  · refine ⟨fun h z hz ↦ ?_, by rintro h _ ⟨z, hz, rfl⟩; rw [hW z, h z hz, neg_zero]⟩
    have hz0 := h (A.toEuclideanLin z) (Submodule.mem_map_of_mem hz)
    rwa [hW z, neg_eq_zero] at hz0

omit [DecidableEq m] [DecidableEq n] in
/-- Positive definiteness of $V_k^\top A^\top R^{-1} A V_k$ under full column rank of `A * Vk`. -/
theorem posDef_projectedNormalMatrix {k : ℕ} (A : Matrix m n ℝ) {Rinv : Matrix m m ℝ}
    (hRinv : Rinv.PosDef) (Vk : Matrix n (Fin k) ℝ) (hInj : Function.Injective (A * Vk).mulVec) :
    (Vkᵀ * Aᵀ * Rinv * A * Vk).PosDef := by
  simpa [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.mul_assoc] using
    hRinv.conjTranspose_mul_mul_same hInj

/-- Unique solvability of preconditioned CGLS and LSQR when `A * Vk` has full column rank. -/
theorem existsUnique_precondCGLS_LSQR {k : ℕ} (A : Matrix m n ℝ) {Rinv : Matrix m m ℝ}
    (hRinv : Rinv.PosDef) (r₀ : EuclideanSpace ℝ m) (Vk : Matrix n (Fin k) ℝ)
    (hInj : Function.Injective (A * Vk).mulVec) :
    ∃! s : EuclideanSpace ℝ (Fin k), ∀ z ∈ colRange Vk,
      ⟪gradient (weightedQuadFunctional A Rinv r₀) (Vk.toEuclideanLin s), z⟫_ℝ = 0 := by
  have hEq : ∀ s, (∀ z ∈ colRange Vk,
      ⟪gradient (weightedQuadFunctional A Rinv r₀) (Vk.toEuclideanLin s), z⟫_ℝ = 0) ↔
      (Vkᵀ * Aᵀ * Rinv * A * Vk).toEuclideanLin s = (Vkᵀ * Aᵀ * Rinv).toEuclideanLin r₀ :=
    fun s ↦ (precondCGLS_LSQR_tfae A hRinv r₀ Vk s).out 1 2
  simp_rw [hEq]; let M := Vkᵀ * Aᵀ * Rinv * A * Vk; let rhs := (Vkᵀ * Aᵀ * Rinv).toEuclideanLin r₀
  have hDet := M.isUnit_iff_isUnit_det.mp (posDef_projectedNormalMatrix A hRinv Vk hInj).isUnit
  have h1 (u) : (1 : Matrix (Fin k) (Fin k) ℝ).toEuclideanLin u = u := by simp [toEuclideanLin]
  refine ⟨M⁻¹.toEuclideanLin rhs, ?_, fun s hs ↦ ?_⟩
  · change M.toEuclideanLin (M⁻¹.toEuclideanLin rhs) = rhs
    rw [← toEuclideanLin_mul_apply M M⁻¹, Matrix.mul_nonsing_inv M hDet, h1]
  · have h := congr_arg M⁻¹.toEuclideanLin hs
    rwa [← toEuclideanLin_mul_apply M⁻¹ M, Matrix.nonsing_inv_mul M hDet, h1] at h

section PrecondGKBidiag
variable {k : ℕ} {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {β : ℝ} {Rinv : Matrix m m ℝ}
  {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
  {B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

omit [DecidableEq m] [DecidableEq n] in
/-- Under `IsPrecondGKBidiag`, $V_k^\top A^\top R^{-1} A V_k = B_{k+1,k}^\top B_{k+1,k}$. -/
theorem IsPrecondGKBidiag.projectedNormalMatrix_eq (hGK : IsPrecondGKBidiag A r₀ β Rinv U V B) :
    V.firstColsᵀ * Aᵀ * Rinv * A * V.firstCols = B.firstColsᵀ * B.firstCols := by
  rcases (isPrecondGKBidiag_def A r₀ β Rinv U V B).mp hGK with ⟨_, hV, _, hAV, hATU⟩
  rw [show V.firstColsᵀ * Aᵀ * Rinv * A * V.firstCols =
      V.firstColsᵀ * ((Aᵀ * Rinv) * (A * V.firstCols)) by simp [Matrix.mul_assoc],
    hAV, ← Matrix.mul_assoc (Aᵀ * Rinv) U, hATU, Matrix.mul_assoc V,
    firstCols_transpose_mul_eq_firstRows hV]
  ext i j; simp [firstRows_apply, Matrix.firstCols_apply, Matrix.mul_apply]

omit [DecidableEq n] in
/-- Under `IsPrecondGKBidiag`, $V_k^\top A^\top R^{-1} r_0 = ([B_{k+1}]_{1,1} \beta) e_1$. -/
theorem IsPrecondGKBidiag.projectedRHS_eq [NeZero k] (hGK : IsPrecondGKBidiag A r₀ β Rinv U V B) :
    (V.firstColsᵀ * Aᵀ * Rinv).toEuclideanLin r₀ = (B 0 0 * β) • EuclideanSpace.single 0 1 := by
  classical
  rcases (isPrecondGKBidiag_def A r₀ β Rinv U V B).mp hGK with ⟨hr₀, hV, hB, _, hATU⟩
  have hBT : ∀ i, i ≠ 0 → Bᵀ i 0 = 0 := fun i hi ↦
    Matrix.isLowerBidiagonal_iff.mp hB 0 i ⟨Ne.symm (Fin.val_ne_of_ne hi), by simp⟩
  rw [← hr₀, ← toEuclideanLin_single_eq_colVec U 0, map_smul, ← toEuclideanLin_mul_apply,
    show V.firstColsᵀ * Aᵀ * Rinv * U = V.firstColsᵀ * (Aᵀ * Rinv * U) by simp [Matrix.mul_assoc],
    hATU, ← Matrix.mul_assoc, toEuclideanLin_mul_apply _ Bᵀ, toEuclideanLin_single_zero Bᵀ hBT,
    map_smul, firstCols_transpose_mul_single_zero hV, smul_smul, mul_comm β]; rfl

/-- Under `IsPrecondGKBidiag` and SPD `Rinv`, CGLS/LSQR reduces to
$B_{k+1,k}^\top B_{k+1,k} s = ([B_{k+1}]_{1,1} \beta) e_1$. -/
theorem IsPrecondGKBidiag.cgls_iff_bidiagNormalEq [NeZero k] (hRinv : Rinv.PosDef)
    (hGK : IsPrecondGKBidiag A r₀ β Rinv U V B) (s : EuclideanSpace ℝ (Fin k)) :
    (∀ z ∈ colRange V.firstCols,
        ⟪gradient (weightedQuadFunctional A Rinv r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0) ↔
      (B.firstColsᵀ * B.firstCols).toEuclideanLin s =
        (B 0 0 * β) • EuclideanSpace.single 0 1 := by
  have h12 : (∀ z ∈ colRange V.firstCols,
      ⟪gradient (weightedQuadFunctional A Rinv r₀) (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0) ↔
      (V.firstColsᵀ * Aᵀ * Rinv * A * V.firstCols).toEuclideanLin s =
        (V.firstColsᵀ * Aᵀ * Rinv).toEuclideanLin r₀ :=
    (precondCGLS_LSQR_tfae A hRinv r₀ V.firstCols s).out 1 2
  rw [h12, hGK.projectedNormalMatrix_eq, hGK.projectedRHS_eq]
end PrecondGKBidiag

omit [DecidableEq m] [DecidableEq n] in
/-- For symmetric $R^{-1}$ and $R^{-1}$-orthonormal $U_{k+1}$, Golub-Kahan relations imply lower
bidiagonal $T_{k+1}^\top$, $M_k = (T_{k+1}^\top)_{k+1,k}$, and `IsPrecondGKBidiag`. -/
theorem isPrecondGKBidiag_of_isWeightedOrthonormalCols {k : ℕ} (A : Matrix m n ℝ)
    (r₀ : EuclideanSpace ℝ m) (β : ℝ) {Rinv : Matrix m m ℝ} (hSymm : Rinv.IsSymm)
    {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hr₀ : β • colVec U 0 = r₀) (hU : Rinv.IsWeightedOrthonormalCols U) (hV : V.IsUnitaryCols)
    (hM : M.IsRectUpperHessenberg) (hT : T.BlockTriangular id)
    (hAV : A * V.firstCols = U * M) (hATU : Aᵀ * Rinv * U = V * T) :
    Tᵀ.IsLowerBidiagonal ∧ M = Tᵀ.firstCols ∧ IsPrecondGKBidiag A r₀ β Rinv U V Tᵀ := by
  have hUtRU : Uᵀ * Rinv * U = 1 := by
    simpa [Matrix.isWeightedOrthonormalCols_def, conjTranspose_eq_transpose_of_trivial] using hU
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hV
  have hURinvA : Uᵀ * Rinv * A = Tᵀ * Vᵀ := by
    simpa [Matrix.transpose_mul, hSymm.eq, Matrix.mul_assoc] using congr_arg Matrix.transpose hATU
  have hMeq : M = Tᵀ.firstCols := by
    have h1 : (Uᵀ * Rinv) * (A * V.firstCols) = M := by
      rw [hAV, ← Matrix.mul_assoc (Uᵀ * Rinv) U M, hUtRU, Matrix.one_mul]
    rw [← h1, ← Matrix.mul_assoc (Uᵀ * Rinv) A V.firstCols, hURinvA, Matrix.mul_assoc]; ext i j
    have hcol (l) : (Vᵀ * V.firstCols) l j = if l = j.castSucc then 1 else 0 := by
      simpa [Matrix.mul_apply, Matrix.firstCols_apply, Matrix.one_apply] using
        congr_fun (congr_fun hVtV l) j.castSucc
    simp [Matrix.mul_apply, hcol, Matrix.firstCols_apply]
  have hBidiag : Tᵀ.IsLowerBidiagonal := Matrix.isLowerBidiagonal_iff.mpr fun i j hij ↦ by
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
    · exact hT (show id i < id j from Fin.lt_def.mpr hlt)
    · exact False.elim (hij.1 heq)
    · let j' : Fin k := ⟨j.1, by omega⟩
      rw [← (show j'.castSucc = j by ext; rfl), ← Matrix.firstCols_apply Tᵀ i j', ← hMeq]
      exact Matrix.isRectUpperHessenberg_iff.mp hM i j' (by change (j : ℕ) + 1 < (i : ℕ); omega)
  exact ⟨hBidiag, hMeq, (isPrecondGKBidiag_def A r₀ β Rinv U V Tᵀ).mpr
    ⟨hr₀, hV, hBidiag, by rw [hAV, hMeq], by rw [Matrix.transpose_transpose, hATU]⟩⟩

omit [DecidableEq n] in
/-- Unpreconditioned (`Rinv = fun _ ↦ 1`) `IsFlexibleGK1` yields `IsPrecondGKBidiag`. -/
theorem IsFlexibleGK1.isPrecondGKBidiag_one {k : ℕ} {A : Matrix m n ℝ}
    {r₀ : EuclideanSpace ℝ m} {U : Matrix m (Fin (k + 1)) ℝ} {V : Matrix n (Fin (k + 1)) ℝ}
    {M : Matrix (Fin (k + 1)) (Fin k) ℝ} {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}
    (hGK : IsFlexibleGK1 A r₀ (fun _ ↦ (1 : Matrix m m ℝ)) U V M T) :
    Tᵀ.IsLowerBidiagonal ∧ M = Tᵀ.firstCols ∧ IsPrecondGKBidiag A r₀ ‖r₀‖ 1 U V Tᵀ := by
  rcases (isFlexibleGK1_def A r₀ _ U V M T).mp hGK with ⟨hr₀, hU, hV, hM, hT, hAV, hATU⟩
  have hU1 : (1 : Matrix m m ℝ).IsWeightedOrthonormalCols U := by
    simpa [Matrix.isWeightedOrthonormalCols_def, Matrix.isUnitaryCols_iff] using hU
  have hP : precondCols (fun _ ↦ (1 : Matrix m m ℝ)) U = U := by ext i j; simp [precondCols_apply]
  rw [hP] at hATU
  exact isPrecondGKBidiag_of_isWeightedOrthonormalCols A r₀ ‖r₀‖ Matrix.isSymm_one hr₀ hU1 hV hM
    hT hAV (by simpa using hATU)

/-- Counterexample on `Fin 2`: Euclidean-orthonormal `IsFlexibleGK1` with constant diagonal SPD
`Rinv = diagonal ![1, 4]`, `A = 1`, and `uHat = ![3, 4]` satisfies `M ≠ Tᵀ.firstCols` and admits
no matrix `B` satisfying `IsPrecondGKBidiag`. -/
theorem exists_isFlexibleGK1_const_spd_ne_transpose_firstCols :
    let Rinv₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let uHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    Rinv₀.PosDef ∧ ∃ (U V : Matrix (Fin 2) (Fin 2) ℝ) (M : Matrix (Fin 2) (Fin 1) ℝ)
      (T : Matrix (Fin 2) (Fin 2) ℝ),
      IsFlexibleGK1 (1 : Matrix (Fin 2) (Fin 2) ℝ) uHat (fun _ ↦ Rinv₀) U V M T ∧
        M ≠ Tᵀ.firstCols ∧
        ¬ ∃ B : Matrix (Fin 2) (Fin 2) ℝ,
            IsPrecondGKBidiag (1 : Matrix (Fin 2) (Fin 2) ℝ) uHat ‖uHat‖ Rinv₀ U V B := by
  intro Rinv₀ uHat; rcases rot34_props with ⟨_, huCol, hU, hUUt⟩
  refine ⟨Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num, ?_⟩
  let s : ℝ := Real.sqrt 265; have hs_sq : s ^ 2 = 265 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / s, -16 / s], ![16 / s, 3 / s]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![53 / s, 36 / s], ![0, 20 / s]]
  have hV : V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> linarith [hs_sq]
  have hATY : (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * precondCols (fun _ ↦ Rinv₀) U = V * T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rinv₀, U, V, T, precondCols_apply,
      Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp <;> linarith [hs_sq]
  have hNe : Uᵀ * V.firstCols ≠ Tᵀ.firstCols := by
    intro hEq; have h00 := congr_fun (congr_fun hEq 0) 0
    simp only [U, V, T, Matrix.mul_apply, Matrix.transpose_apply, Matrix.firstCols_apply,
      Fin.sum_univ_two, Fin.castSucc_zero, of_apply, cons_val_zero, cons_val_one,
      cons_val_fin_one] at h00
    have hbad : (73 : ℝ) = 265 := by field_simp at h00; linarith
    norm_num at hbad
  refine ⟨U, V, Uᵀ * V.firstCols, T, (isFlexibleGK1_def _ _ _ _ _ _ _).mpr
    ⟨huCol, hU, hV, isRectUpperHessenberg_fin2 _, blockTriangular_fin2 _ _ _,
      by rw [← Matrix.mul_assoc, hUUt, Matrix.one_mul], hATY⟩, hNe, ?_⟩
  rintro ⟨B, hB⟩
  rcases (isPrecondGKBidiag_def _ _ _ _ _ _ _).mp hB with ⟨_, _, _, h1V, h1TU⟩
  have hUtU : Uᵀ * U = 1 := by
    have hU' : U.IsUnitaryCols := hU
    rwa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] at hU'
  have hVtV : Vᵀ * V = 1 := by
    simpa [Matrix.isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial] using hV
  have hP : precondCols (fun _ ↦ Rinv₀) U = Rinv₀ * U := by
    ext i j; simp [precondCols_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hBT : Bᵀ = T := by
    have hEq : V * Bᵀ = V * T := by rw [← h1TU, Matrix.mul_assoc, ← hP, hATY]
    simpa [← Matrix.mul_assoc, hVtV] using congr_arg (Vᵀ * ·) hEq
  have hBF : B.firstCols = Uᵀ * V.firstCols := by
    simpa [← Matrix.mul_assoc, hUtU] using (congr_arg (Uᵀ * ·) h1V).symm
  exact hNe (hBF.symm.trans (by rw [← hBT, Matrix.transpose_transpose]))
end PrecondCGLSLSQR

/-! ### 3. Classical inexact solvers: DAP, DPA, PDA, DAP-LSMR, Remark 2, and bounds -/

section ClassicalInexactSolvers
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

section InexactGK
variable {k : ℕ} {A : Matrix m n ℝ} {r₀ : EuclideanSpace ℝ m} {Rlast : Matrix m m ℝ}
  {Rinv : Fin (k + 1) → Matrix m m ℝ} {U : Matrix m (Fin (k + 1)) ℝ}
  {V : Matrix n (Fin (k + 1)) ℝ} {M : Matrix (Fin (k + 1)) (Fin k) ℝ}
  {T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ}

omit [DecidableEq m] [DecidableEq n] in
/-- Under `IsInexactGK`, $V_k^\top (A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} A V_k =
T_{k,k+1} M_k$. -/
theorem IsInexactGK.projectedInexactMatrix_eq (hGK : IsInexactGK A r₀ Rlast Rinv U V M T) :
    V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
        Rinv (Fin.last k) * A * V.firstCols = firstRows T * M := by
  rcases (isInexactGK_def A r₀ Rlast Rinv U V M T).mp hGK with ⟨_, _, hV, _, _, hAV, hAEU⟩
  rw [show V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) *
      A * V.firstCols = V.firstColsᵀ * (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
        Rinv (Fin.last k)) * (A * V.firstCols)) by simp [Matrix.mul_assoc],
    hAV, ← Matrix.mul_assoc _ U M, hAEU, Matrix.mul_assoc V T M,
    firstCols_transpose_mul_eq_firstRows hV]
  ext i j; simp [firstRows_apply, Matrix.mul_apply]

omit [DecidableEq n] in
/-- Under `IsInexactGK`, $(A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0 =
(\|r_0\|_2 t_{1,1}) v_1$. -/
theorem IsInexactGK.inexactRHS_eq (hGK : IsInexactGK A r₀ Rlast Rinv U V M T) :
    ((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin r₀ =
      V.toEuclideanLin ((‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1) := by
  classical
  rcases (isInexactGK_def A r₀ Rlast Rinv U V M T).mp hGK with ⟨hr₀, _, _, _, hT, _, hAEU⟩
  have hT0 : ∀ i, i ≠ 0 → T i 0 = 0 := fun i hi ↦
    hT (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)))
  conv_lhs => rw [← hr₀]
  rw [← toEuclideanLin_single_eq_colVec U 0, map_smul, ← toEuclideanLin_mul_apply, hAEU,
    toEuclideanLin_mul_apply V T, toEuclideanLin_single_zero T hT0, ← map_smul, smul_smul]

omit [DecidableEq n] in
/-- Under `IsInexactGK`, $V_k^\top (A + \mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} r_0 =
(\|r_0\|_2 t_{1,1}) e_1$. -/
theorem IsInexactGK.projectedInexactRHS_eq [NeZero k]
    (hGK : IsInexactGK A r₀ Rlast Rinv U V M T) :
    (V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
        Rinv (Fin.last k)).toEuclideanLin r₀ = (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by
  classical
  rcases (isInexactGK_def A r₀ Rlast Rinv U V M T).mp hGK with ⟨_, _, hV, _, _, _, _⟩
  rw [Matrix.mul_assoc V.firstColsᵀ, toEuclideanLin_mul_apply, hGK.inexactRHS_eq,
    ← toEuclideanLin_mul_apply, map_smul, firstCols_transpose_mul_single_zero hV]

/-- Four-way equivalence for the classical inexact DAP solver under `IsInexactGK`. -/
theorem inexactDAP_tfae [NeZero k] (hGK : IsInexactGK A r₀ Rlast Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    List.TFAE
      [∀ z ∈ colRange V.firstCols,
          ⟪inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0,
       (V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
          Rinv (Fin.last k) * A * V.firstCols).toEuclideanLin s =
         (V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
          Rinv (Fin.last k)).toEuclideanLin r₀,
       IsClassicalProjectedSol r₀ M T s,
       IsObliqueResUpdate
         ((colRange V.firstCols).map
           (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin))
         (colRange V.firstCols)
         (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin r₀)
         (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
           (V.firstCols.toEuclideanLin s))] := by
  let AEkT := (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)
  have h12 : (∀ z ∈ colRange V.firstCols,
      ⟪inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s), z⟫_ℝ = 0) ↔
      (V.firstColsᵀ * AEkT * A * V.firstCols).toEuclideanLin s =
        (V.firstColsᵀ * AEkT).toEuclideanLin r₀ := by
    rw [orthog_colRange_iff, inexactGrad_apply, ← toEuclideanLin_mul_apply, map_sub, sub_eq_zero,
      ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
  have hM : V.firstColsᵀ * AEkT = V.firstColsᵀ * (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ *
      Rinv (Fin.last k) := (Matrix.mul_assoc _ _ _).symm
  rw [hM] at h12; refine tfae_four h12 ?_ ?_
  · rw [h12, hGK.projectedInexactMatrix_eq, hGK.projectedInexactRHS_eq, isClassicalProjectedSol_def]
  · rw [isObliqueResUpdate_colRange_iff]; refine forall₂_congr fun z _ ↦ ?_
    rw [inexactGrad_apply, map_sub, ← toEuclideanLin_mul_apply _ A]

/-- Exact perturbation decomposition of $V_k^\top A^\top R_{k+1}^{-1} (A V_k s - r_0)$ under
`IsInexactGK`. -/
theorem IsInexactGK.exactNormalEq_sub_eq [NeZero k] (hGK : IsInexactGK A r₀ Rlast Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    let E := inexactPerturbMatrix A Rlast Rinv U
    (V.firstColsᵀ * Aᵀ * Rinv (Fin.last k)).toEuclideanLin
        (A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀) =
      (firstRows T * M - V.firstColsᵀ * Eᵀ * Rinv (Fin.last k) * A * V.firstCols).toEuclideanLin
        s - ((‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 -
        (V.firstColsᵀ * Eᵀ * Rinv (Fin.last k)).toEuclideanLin r₀) ∧
      ((V.firstColsᵀ * Aᵀ * Rinv (Fin.last k)).toEuclideanLin
          (A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀) = 0 ↔
        (firstRows T * M - V.firstColsᵀ * Eᵀ * Rinv (Fin.last k) * A *
            V.firstCols).toEuclideanLin s =
          (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 -
            (V.firstColsᵀ * Eᵀ * Rinv (Fin.last k)).toEuclideanLin r₀) := by
  intro E; let Rk := Rinv (Fin.last k)
  let lhs := (V.firstColsᵀ * Aᵀ * Rk).toEuclideanLin
    (A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀)
  let rhs₁ := (firstRows T * M - V.firstColsᵀ * Eᵀ * Rk * A * V.firstCols).toEuclideanLin s
  let rhs₂ := (‖r₀‖ * T 0 0) • EuclideanSpace.single (0 : Fin k) (1 : ℝ) -
    (V.firstColsᵀ * Eᵀ * Rk).toEuclideanLin r₀
  have hId : lhs = rhs₁ - rhs₂ := by
    dsimp only [lhs, rhs₁, rhs₂]; rw [map_sub, ← toEuclideanLin_mul_apply _ A,
      ← toEuclideanLin_mul_apply _ V.firstCols, show V.firstColsᵀ * Aᵀ * Rk =
        V.firstColsᵀ * (A + E)ᵀ * Rk - V.firstColsᵀ * Eᵀ * Rk by
        rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul, add_sub_cancel_right]]
    simp only [Matrix.sub_mul, map_sub, LinearMap.sub_apply]
    rw [show V.firstColsᵀ * (A + E)ᵀ * Rk * A * V.firstCols = firstRows T * M from
        hGK.projectedInexactMatrix_eq,
      show (V.firstColsᵀ * (A + E)ᵀ * Rk).toEuclideanLin r₀ =
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 from hGK.projectedInexactRHS_eq]
  exact ⟨hId, by change lhs = 0 ↔ rhs₁ = rhs₂; rw [hId, sub_eq_zero]⟩

omit [DecidableEq n] in
/-- Initial-preconditioner right-hand-side identity under `IsFlexibleGK1`. -/
theorem IsFlexibleGK1.projectedRHS_eq_initialPrec [NeZero k]
    (hGK : IsFlexibleGK1 A r₀ Rinv U V M T) :
    (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 =
      (V.firstColsᵀ * Aᵀ * Rinv 0).toEuclideanLin r₀ := by
  classical
  rcases (isFlexibleGK1_def A r₀ Rinv U V M T).mp hGK with ⟨hr₀, _, hV, _, hT, _, hATU⟩
  have hT0 : ∀ i, i ≠ 0 → T i 0 = 0 := fun i hi ↦
    hT (Fin.lt_def.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h)))
  conv_rhs => rw [← hr₀]
  rw [map_smul, toEuclideanLin_mul_apply (V.firstColsᵀ * Aᵀ) (Rinv 0),
    ← colVec_precondCols Rinv U 0, ← toEuclideanLin_single_eq_colVec (precondCols Rinv U) 0,
    ← toEuclideanLin_mul_apply, Matrix.mul_assoc V.firstColsᵀ Aᵀ, hATU, ← Matrix.mul_assoc,
    toEuclideanLin_mul_apply _ T, toEuclideanLin_single_zero T hT0, map_smul,
    firstCols_transpose_mul_single_zero hV, smul_smul]

/-- Oblique projection characterizations of PDA in Euclidean and $R_{k+1}^{-1}$-weighted inner
products. -/
theorem inexactPDA_isObliqueResUpdate_iff [NeZero k] (hPosDef : (Rinv (Fin.last k)).PosDef)
    (hGK : IsInexactGK A r₀ Rlast Rinv U V M T) (s : EuclideanSpace ℝ (Fin k)) :
    let P := CFC.sqrt (Rinv (Fin.last k))
    (IsClassicalProjectedSol r₀ M T s ↔
        IsObliqueResUpdate ((colRange V.firstCols).map (P * A).toEuclideanLin)
          ((colRange V.firstCols).map
            (P * (A + inexactPerturbMatrix A Rlast Rinv U)).toEuclideanLin)
          (P.toEuclideanLin r₀) ((P * A).toEuclideanLin (V.firstCols.toEuclideanLin s))) ∧
      (IsClassicalProjectedSol r₀ M T s ↔
        ∀ w ∈ (colRange V.firstCols).map
            (A + inexactPerturbMatrix A Rlast Rinv U).toEuclideanLin,
          (Rinv (Fin.last k)).weightedInner w
            (r₀ - A.toEuclideanLin (V.firstCols.toEuclideanLin s)) = 0) := by
  intro P; let Ahat := A + inexactPerturbMatrix A Rlast Rinv U
  let xk := V.firstCols.toEuclideanLin s
  have hPS : P.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Rinv (Fin.last k)))).isHermitian
  have hPtP : Pᵀ * P = Rinv (Fin.last k) := by
    simpa [P, hPS.eq] using hPosDef.posSemidef.sqrt_mul_transpose_sqrt
  have hDAP : IsClassicalProjectedSol r₀ M T s ↔
      ∀ z ∈ colRange V.firstCols, ⟪inexactGrad A Rlast Rinv U r₀ xk, z⟫_ℝ = 0 :=
    (inexactDAP_tfae hGK s).out 3 1
  have hW (z) : (Rinv (Fin.last k)).weightedInner (Ahat.toEuclideanLin z)
      (r₀ - A.toEuclideanLin xk) = -⟪inexactGrad A Rlast Rinv U r₀ xk, z⟫_ℝ := by
    rw [Matrix.weightedInner_def, inner_toEuclideanLin_right Ahat,
      ← toEuclideanLin_mul_apply Ahatᵀ (Rinv (Fin.last k)), real_inner_comm,
      show r₀ - A.toEuclideanLin xk = -(A.toEuclideanLin xk - r₀) by abel,
      map_neg, inner_neg_left, inexactGrad_apply]
  rw [hDAP]; refine ⟨?_, ?_, fun h z hz ↦ ?_⟩
  · rw [isObliqueResUpdate_map_iff]; refine forall₂_congr fun z _ ↦ ?_
    rw [toEuclideanLin_mul_apply P A, toEuclideanLin_mul_apply P Ahat, ← map_sub,
      inner_toEuclideanLin_left P, ← toEuclideanLin_mul_apply Pᵀ P, hPtP,
      real_inner_comm (Ahat.toEuclideanLin z), ← Matrix.weightedInner_def, hW z, neg_eq_zero]
  · rintro h _ ⟨z, hz, rfl⟩; change (Rinv (Fin.last k)).weightedInner (Ahat.toEuclideanLin z) _ = 0
    rw [hW z, h z hz, neg_zero]
  · have hz0 := h (Ahat.toEuclideanLin z) (Submodule.mem_map_of_mem hz)
    rwa [hW z, neg_eq_zero] at hz0

/-- Isometric $V_{k+1}$-representation of `inexactGrad` along $V_k s$ under `IsInexactGK`. -/
theorem IsInexactGK.inexactGrad_eq_and_norm (hGK : IsInexactGK A r₀ Rlast Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s) =
      V.toEuclideanLin ((T * M).toEuclideanLin s - (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1) ∧
      ‖inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s)‖ =
        ‖(T * M).toEuclideanLin s - (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1‖ := by
  rcases (isInexactGK_def A r₀ Rlast Rinv U V M T).mp hGK with ⟨_, _, hV, _, _, hAV, hAEU⟩
  have hVec : inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s) =
      V.toEuclideanLin ((T * M).toEuclideanLin s - (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1) := by
    rw [inexactGrad_apply, map_sub, hGK.inexactRHS_eq, ← toEuclideanLin_mul_apply _ A,
      ← toEuclideanLin_mul_apply _ V.firstCols,
      show (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A * V.firstCols =
        V * (T * M) by rw [Matrix.mul_assoc _ A, hAV, ← Matrix.mul_assoc _ U, hAEU,
          Matrix.mul_assoc], toEuclideanLin_mul_apply V (T * M), ← map_sub]
  exact ⟨hVec, by rw [hVec, norm_isUnitaryCols_toEuclideanLin hV]⟩

/-- Four-way equivalence for DAP-LSMR under `IsInexactGK`. -/
theorem inexactDAPLSMR_tfae (hGK : IsInexactGK A r₀ Rlast Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    List.TFAE
      [∀ w ∈ (colRange V.firstCols).map
          (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin),
          ⟪inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s), w⟫_ℝ = 0,
       IsDAPLSMRProjectedSol r₀ M T s,
       IsMinimalResUpdate
         ((colRange V.firstCols).map
           (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin))
         (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k)).toEuclideanLin r₀)
         (((A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).toEuclideanLin
           (V.firstCols.toEuclideanLin s)),
       ∀ s', ‖inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s)‖ ≤
         ‖inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s')‖] := by
  rcases (isInexactGK_def A r₀ Rlast Rinv U V M T).mp hGK with ⟨_, _, hV, _, _, hAV, hAEU⟩
  let AEkT := (A + inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k); let whAEk := AEkT * A
  let gHat (t) := inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin t)
  have hLanczos : whAEk * V.firstCols = V * (T * M) := by
    dsimp only [whAEk, AEkT]; rw [Matrix.mul_assoc _ A, hAV, ← Matrix.mul_assoc _ U, hAEU,
      Matrix.mul_assoc]
  have h31 : IsMinimalResUpdate ((colRange V.firstCols).map whAEk.toEuclideanLin)
      (AEkT.toEuclideanLin r₀) (whAEk.toEuclideanLin (V.firstCols.toEuclideanLin s)) ↔
      ∀ w ∈ (colRange V.firstCols).map whAEk.toEuclideanLin, ⟪gHat s, w⟫_ℝ = 0 := by
    rw [isMinimalResUpdate_iff_isObliqueResUpdate_self, isObliqueResUpdate_iff,
      and_iff_right (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨s, rfl⟩))]
    refine forall₂_congr fun w _ ↦ ?_; dsimp only [gHat]
    rw [inexactGrad_apply, map_sub, ← toEuclideanLin_mul_apply AEkT A,
      show AEkT.toEuclideanLin r₀ - whAEk.toEuclideanLin (V.firstCols.toEuclideanLin s) =
        -(whAEk.toEuclideanLin (V.firstCols.toEuclideanLin s) - AEkT.toEuclideanLin r₀) by abel,
      inner_neg_left, neg_eq_zero]
  refine tfae_four ?_ h31 ?_
  · rw [isDAPLSMRProjectedSol_def]
    have hInner (c) : ⟪gHat s, whAEk.toEuclideanLin (V.firstCols.toEuclideanLin c)⟫_ℝ =
        ⟪((T * M)ᵀ * (T * M)).toEuclideanLin s -
          (‖r₀‖ * T 0 0) • (T * M)ᵀ.toEuclideanLin (EuclideanSpace.single 0 1), c⟫_ℝ := by
      dsimp only [gHat]; rw [(hGK.inexactGrad_eq_and_norm s).1,
        ← toEuclideanLin_mul_apply whAEk V.firstCols, hLanczos, toEuclideanLin_mul_apply V (T * M),
        inner_isUnitaryCols_toEuclideanLin hV, inner_toEuclideanLin_left, map_sub, map_smul,
        ← toEuclideanLin_mul_apply]
    refine ⟨fun horth ↦ ?_, fun hEq ↦ ?_⟩
    · rw [← sub_eq_zero]; apply ext_inner_right ℝ; intro c; rw [inner_zero_left, ← hInner c]
      exact horth _ (Submodule.mem_map_of_mem (mem_colRange_iff.mpr ⟨c, rfl⟩))
    · rintro _ ⟨z, hz, rfl⟩; rcases mem_colRange_iff.mp hz with ⟨c, rfl⟩
      rw [hInner c, hEq, sub_self, inner_zero_left]
  · rw [← h31, isMinimalResUpdate_map_iff]; apply Iff.symm; refine forall_congr' fun s' ↦ ?_
    have hN (t) : ‖AEkT.toEuclideanLin r₀ - whAEk.toEuclideanLin (V.firstCols.toEuclideanLin t)‖ =
        ‖gHat t‖ := by
      dsimp only [gHat]; rw [inexactGrad_apply, map_sub, ← toEuclideanLin_mul_apply AEkT A,
        norm_sub_rev]
    rw [hN s, hN s']

/-- Exact difference between $\nabla g^{(k)}(V_k s)$ and `inexactGrad` under `IsFlexibleGK1`. -/
theorem gradient_sub_inexactGrad_eq (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hGK : IsFlexibleGK1 A r₀ Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    gradient (weightedQuadFunctional A (Rinv (Fin.last k)) r₀) (V.firstCols.toEuclideanLin s) -
        inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s) =
      -(Aᵀ * precondCols (precErrorMatrix Rinv) U * M).toEuclideanLin s +
        (Aᵀ * precErrorMatrix Rinv 0).toEuclideanLin r₀ := by
  rcases (isFlexibleGK1_def A r₀ Rinv U V M T).mp hGK with ⟨hr₀, hU, _, _, _, hAV, _⟩
  let E := inexactPerturbMatrix A Rlast Rinv U; let xk := V.firstCols.toEuclideanLin s
  let Pagg := aggPrecMatrix (precErrorMatrix Rinv) U
  have hET : Eᵀ * Rinv (Fin.last k) = Aᵀ * Pagg := by
    rw [inexactPerturbMatrix_transpose_mul A hRlast hSymm hInv U, ← aggPrecMatrix_def]
  have hDiff : gradient (weightedQuadFunctional A (Rinv (Fin.last k)) r₀) xk -
      inexactGrad A Rlast Rinv U r₀ xk =
      -((Eᵀ * Rinv (Fin.last k)).toEuclideanLin (A.toEuclideanLin xk)) +
        (Eᵀ * Rinv (Fin.last k)).toEuclideanLin r₀ := by
    rw [gradient_weightedQuadFunctional_of_isSymm A (hSymm (Fin.last k)), inexactGrad_apply,
      show (A + E)ᵀ * Rinv (Fin.last k) = Aᵀ * Rinv (Fin.last k) + Eᵀ * Rinv (Fin.last k) by
        rw [Matrix.transpose_add, Matrix.add_mul]]
    simp only [map_add, map_sub, LinearMap.add_apply]; abel
  rw [hDiff, hET]; congr 1
  · congr 1; rw [← toEuclideanLin_mul_apply _ A, ← toEuclideanLin_mul_apply _ V.firstCols,
      Matrix.mul_assoc _ A V.firstCols, hAV, ← Matrix.mul_assoc (Aᵀ * Pagg) U M,
      Matrix.mul_assoc Aᵀ Pagg U, aggPrecMatrix_mul_eq_precondCols (precErrorMatrix Rinv) hU]
  · rw [← hr₀, ← toEuclideanLin_single_eq_colVec U 0, map_smul, ← toEuclideanLin_mul_apply,
      Matrix.mul_assoc Aᵀ Pagg U, aggPrecMatrix_mul_eq_precondCols (precErrorMatrix Rinv) hU,
      toEuclideanLin_mul_apply Aᵀ (precondCols (precErrorMatrix Rinv) U),
      toEuclideanLin_single_eq_colVec _ 0, colVec_precondCols (precErrorMatrix Rinv) U 0,
      ← toEuclideanLin_mul_apply, ← map_smul, toEuclideanLin_single_eq_colVec U 0]

open scoped Matrix.Norms.L2Operator in
/-- Spectral-norm bound on $\nabla g^{(k)}(V_k s) - \widehat{\nabla g^{(k)}}(V_k s)$. -/
theorem norm_gradient_sub_inexactGrad_le (hRlast : Rlast.IsSymm) (hSymm : ∀ i, (Rinv i).IsSymm)
    (hInv : Rlast * Rinv (Fin.last k) = 1) (hGK : IsFlexibleGK1 A r₀ Rinv U V M T)
    (s : EuclideanSpace ℝ (Fin k)) :
    ‖gradient (weightedQuadFunctional A (Rinv (Fin.last k)) r₀) (V.firstCols.toEuclideanLin s) -
        inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s)‖ ≤
      ‖(Aᵀ * precErrorMatrix Rinv 0).toEuclideanLin r₀‖ +
        ∑ i : Fin (k + 1), ‖Aᵀ * precErrorMatrix Rinv i‖ * |(M.toEuclideanLin s).ofLp i| := by
  rcases (isFlexibleGK1_def A r₀ Rinv U V M T).mp hGK with ⟨_, hU, _, _, _, _, _⟩
  rw [gradient_sub_inexactGrad_eq hRlast hSymm hInv hGK s]; let sBar := M.toEuclideanLin s
  have hsBar : sBar = ∑ i : Fin (k + 1), sBar.ofLp i • EuclideanSpace.single i 1 := by
    apply WithLp.ofLp_injective 2; ext j; rw [WithLp.ofLp_sum]
    simp [EuclideanSpace.single, Pi.single_apply]
  have hSumVec : (Aᵀ * precondCols (precErrorMatrix Rinv) U * M).toEuclideanLin s =
      ∑ i : Fin (k + 1), sBar.ofLp i •
        (Aᵀ * precErrorMatrix Rinv i).toEuclideanLin (colVec U i) := by
    rw [toEuclideanLin_mul_apply _ M, show M.toEuclideanLin s = sBar from rfl]
    conv_lhs => rw [hsBar]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, toEuclideanLin_mul_apply, toEuclideanLin_single_eq_colVec, colVec_precondCols,
      ← toEuclideanLin_mul_apply]
  refine (norm_add_le _ _).trans ?_; rw [norm_neg, hSumVec, add_comm]
  refine add_le_add_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)) _
  rw [norm_smul, Real.norm_eq_abs, mul_comm]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hop := norm_toEuclideanLin_le_l2_opNorm (Aᵀ * precErrorMatrix Rinv i) (colVec U i)
  rwa [norm_colVec_eq_one_of_isUnitaryCols hU i, mul_one] at hop

open scoped Matrix.Norms.L2Operator in
/-- Factored-$\|A^\top\|_2$ spectral-norm bound on gradient inexactness. -/
theorem norm_gradient_sub_inexactGrad_le_opNorm_mul (hRlast : Rlast.IsSymm)
    (hSymm : ∀ i, (Rinv i).IsSymm) (hInv : Rlast * Rinv (Fin.last k) = 1)
    (hGK : IsFlexibleGK1 A r₀ Rinv U V M T) (s : EuclideanSpace ℝ (Fin k)) :
    ‖gradient (weightedQuadFunctional A (Rinv (Fin.last k)) r₀) (V.firstCols.toEuclideanLin s) -
        inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin s)‖ ≤
      ‖Aᵀ‖ * ‖(precErrorMatrix Rinv 0).toEuclideanLin r₀‖ +
        ∑ i : Fin (k + 1), ‖Aᵀ‖ * ‖precErrorMatrix Rinv i‖ * |(M.toEuclideanLin s).ofLp i| := by
  refine (norm_gradient_sub_inexactGrad_le hRlast hSymm hInv hGK s).trans (add_le_add ?_ ?_)
  · rw [toEuclideanLin_mul_apply Aᵀ (precErrorMatrix Rinv 0)]
    exact norm_toEuclideanLin_le_l2_opNorm Aᵀ _
  · exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul Aᵀ (precErrorMatrix Rinv i)) (abs_nonneg _)
end InexactGK

/-- For symmetric $R_{k+1}^{-1}$, `inexactGrad` is conservative on $\mathbb{R}^n$ if and only if
$(\mathcal{E}_{k+1}^{(k)})^\top R_{k+1}^{-1} A$ is symmetric. -/
theorem exists_hasGradientAt_inexactGrad_iff_isSymm {k : ℕ} (A : Matrix m n ℝ)
    (Rlast : Matrix m m ℝ) (Rinv : Fin (k + 1) → Matrix m m ℝ)
    (hSymm : (Rinv (Fin.last k)).IsSymm) (U : Matrix m (Fin (k + 1)) ℝ)
    (r₀ : EuclideanSpace ℝ m) :
    (∃ gHat : EuclideanSpace ℝ n → ℝ,
        ∀ x, HasGradientAt gHat (inexactGrad A Rlast Rinv U r₀ x) x) ↔
      ((inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last k) * A).IsSymm := by
  let E := inexactPerturbMatrix A Rlast Rinv U; let B := (A + E)ᵀ * Rinv (Fin.last k) * A
  let BLin := B.toEuclideanLin; let c := ((A + E)ᵀ * Rinv (Fin.last k)).toEuclideanLin r₀
  have hGrad (x) : inexactGrad A Rlast Rinv U r₀ x = BLin x - c := by
    rw [inexactGrad_apply, map_sub, ← toEuclideanLin_mul_apply]
  have hAtWA : (Aᵀ * Rinv (Fin.last k) * A).IsSymm := by
    change (Aᵀ * Rinv (Fin.last k) * A)ᵀ = _
    simp [Matrix.transpose_mul, hSymm.eq, Matrix.mul_assoc]
  rw [← (show B.IsSymm ↔ (Eᵀ * Rinv (Fin.last k) * A).IsSymm by
    rw [show B = Aᵀ * Rinv (Fin.last k) * A + Eᵀ * Rinv (Fin.last k) * A by
      dsimp only [B]; rw [Matrix.transpose_add, Matrix.add_mul, Matrix.add_mul]]
    exact ⟨fun h ↦ by simpa using h.sub hAtWA, fun h ↦ hAtWA.add h⟩)]
  constructor
  · rintro ⟨gHat, hg⟩
    have hQuad (x v : EuclideanSpace ℝ n) :
        gHat (x + v) = gHat x + ⟪BLin x - c, v⟫_ℝ + (1 / 2 : ℝ) * ⟪BLin v, v⟫_ℝ := by
      let φ (t : ℝ) :=
        gHat (x + t • v) - (gHat x + t * ⟪BLin x - c, v⟫_ℝ + (t ^ 2 / 2) * ⟪BLin v, v⟫_ℝ)
      have hφ (t : ℝ) : HasDerivAt φ 0 t := by
        have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add x
        have hg_t : HasFDerivAt gHat (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)
            (BLin (x + t • v) - c)) (x + t • v) := by
          have h1 := hg (x + t • v); rwa [hGrad, hasGradientAt_iff_hasFDerivAt] at h1
        have hcomp := hg_t.comp_hasDerivAt t hγ
        simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply] at hcomp
        have hp1 : HasDerivAt (fun s : ℝ ↦ gHat x + s * ⟪BLin x - c, v⟫_ℝ) ⟪BLin x - c, v⟫_ℝ t := by
          simpa using ((hasDerivAt_id t).mul_const _).const_add (gHat x)
        have hp2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * ⟪BLin v, v⟫_ℝ) (t * ⟪BLin v, v⟫_ℝ) t :=
          (by convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring :
            HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t).mul_const _
        refine (hcomp.sub (hp1.add hp2)).congr_deriv ?_
        rw [map_add, map_smul, show BLin x + t • BLin v - c = (BLin x - c) + t • BLin v by abel,
          inner_add_left, inner_smul_left]; simp only [conj_trivial]; ring
      have hc := is_const_of_deriv_eq_zero (fun t ↦ (hφ t).differentiableAt)
        (fun t ↦ (hφ t).deriv) 1 0
      rw [show φ 0 = 0 by simp [φ]] at hc; dsimp only [φ] at hc
      rw [one_smul, one_mul, one_pow] at hc; linarith
    have hSymmI (u v) : ⟪BLin u, v⟫_ℝ = ⟪BLin v, u⟫_ℝ := by
      have hu := hQuad 0 u; have hv := hQuad 0 v; have hvu := hQuad v u
      rw [zero_add, map_zero, zero_sub] at hu hv; rw [add_comm v u] at hvu
      have hEq := (hQuad u v).symm.trans hvu
      rw [hu, hv, inner_sub_left, inner_sub_left, inner_neg_left, inner_neg_left] at hEq; linarith
    ext i j; have hij := hSymmI (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [toEuclideanLin_single_eq_colVec, toEuclideanLin_single_eq_colVec] at hij
    have hE (a b : n) : ⟪colVec B a, EuclideanSpace.single b 1⟫_ℝ = B b a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, EuclideanSpace.single]
    rw [Matrix.transpose_apply, ← hE i j, ← hE j i]; exact hij
  · intro hB
    refine ⟨weightedQuadFunctional (1 : Matrix n n ℝ) B 0 - fun y ↦ ⟪c, y⟫_ℝ, fun x ↦ ?_⟩
    rw [hGrad, hasGradientAt_iff_hasFDerivAt]
    have hq := hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_weightedQuadFunctional (1 : Matrix n n ℝ) B 0 x)
    rw [symmPart_eq_self hB, Matrix.transpose_one, Matrix.one_mul,
      show (1 : Matrix n n ℝ).toEuclideanLin x - 0 = x by simp [toEuclideanLin]] at hq
    exact (hq.sub (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) c).hasFDerivAt).congr_fderiv
      (by ext dx; simp [BLin])

private lemma fin2_igk_witness :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![Matrix.diagonal ![1, 1], Matrix.diagonal ![1, 2]]
    let Rlast : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
    let r₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 5, -4 / 5], ![4 / 5, 3 / 5]]
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 12 / 25], ![0, 34 / 25]]
    let s : EuclideanSpace ℝ (Fin 1) := (5 : ℝ) • EuclideanSpace.single 0 1
    (∀ i, (Rinv i).PosDef) ∧ Rlast * Rinv (Fin.last 1) = 1 ∧
      IsFlexibleGK1 A₀ r₀ Rinv U U M T ∧ IsInexactGK A₀ r₀ Rlast Rinv U U M T ∧
      ¬ ((inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ * Rinv (Fin.last 1) * A₀).IsSymm ∧
      (U.firstColsᵀ * A₀ᵀ * Rinv (Fin.last 1)).toEuclideanLin r₀ ≠
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 ∧
      (U.firstColsᵀ * A₀ᵀ * Rinv (Fin.last 1)).toEuclideanLin
        (A₀.toEuclideanLin (U.firstCols.toEuclideanLin s) - r₀) = 0 ∧
      (firstRows T * M - U.firstColsᵀ * (inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ *
          Rinv (Fin.last 1) * A₀ * U.firstCols).toEuclideanLin s ≠
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by
  intro A₀ Rinv Rlast r₀ U M T s; rcases rot34_props with ⟨hr₀_norm, hr₀_col, hU, _⟩
  have hAV : A₀ * U.firstCols = U * M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, U, M, Matrix.firstCols_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have hPD : ∀ i, (Rinv i).PosDef := fun i ↦ by
    fin_cases i <;> exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  have hInv : Rlast * Rinv (Fin.last 1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Rlast, Rinv, Fin.last]
  have hFGK : IsFlexibleGK1 A₀ r₀ Rinv U U M T := by
    refine (isFlexibleGK1_def _ _ _ _ _ _ _).mpr ⟨hr₀_col, hU, hU,
      isRectUpperHessenberg_fin2 M, blockTriangular_fin2 _ _ _, hAV, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, Rinv, U, T, precondCols_apply,
      Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hET : (inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ * Rinv (Fin.last 1) =
      A₀ᵀ * ∑ i : Fin 2,
        precErrorMatrix Rinv i * Matrix.vecMulVec (fun r ↦ U r i) (fun s ↦ U s i) :=
    inexactPerturbMatrix_transpose_mul A₀ (Matrix.isSymm_diagonal _)
      (fun i ↦ Matrix.isHermitian_iff_isSymm.mp (hPD i).isHermitian) hInv U
  have hIGK : IsInexactGK A₀ r₀ Rlast Rinv U U M T := by
    refine (isInexactGK_def _ _ _ _ _ _ _ _).mpr ⟨hr₀_col, hU, hU,
      isRectUpperHessenberg_fin2 M, blockTriangular_fin2 _ _ _, hAV, ?_⟩
    rw [Matrix.transpose_add, Matrix.add_mul, hET]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A₀, Rinv, U, T, Fin.last, precErrorMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hNotSymm : ¬ ((inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ * Rinv (Fin.last 1) * A₀).IsSymm := by
    intro hS; rw [hET] at hS
    have h01 := congr_fun (congr_fun hS 0) 1
    rw [Matrix.transpose_apply] at h01
    simp [A₀, Rinv, U, Fin.last, precErrorMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] at h01
    norm_num at h01
  have hs_eq : A₀.toEuclideanLin (U.firstCols.toEuclideanLin s) = r₀ := by
    have hc : colVec U.firstCols 0 = colVec U 0 := by
      apply WithLp.ofLp_injective 2; ext i; simp [colVec_ofLp_apply, Matrix.firstCols_apply]
    rw [map_smul, map_smul, toEuclideanLin_single_eq_colVec, hc, ← map_smul, ← hr₀_norm, hr₀_col]
    simp [A₀, r₀, toEuclideanLin]
  have hSol : (U.firstColsᵀ * A₀ᵀ * Rinv (Fin.last 1)).toEuclideanLin
      (A₀.toEuclideanLin (U.firstCols.toEuclideanLin s) - r₀) = 0 := by
    rw [hs_eq, sub_self, map_zero]
  have hRhsNe : (U.firstColsᵀ * A₀ᵀ * Rinv (Fin.last 1)).toEuclideanLin r₀ ≠
      (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by
    intro hEq; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hEq
    rw [hr₀_norm] at h0
    simp only [A₀, Rinv, r₀, U, T, Fin.last, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Matrix.mul_apply, Matrix.firstCols_apply, Matrix.transpose_apply, Matrix.one_apply,
      Fin.sum_univ_two, EuclideanSpace.single, WithLp.ofLp_smul, Pi.smul_apply] at h0
    norm_num at h0
  refine ⟨hPD, hInv, hFGK, hIGK, hNotSymm, hRhsNe, hSol, fun hL ↦ hRhsNe ?_⟩
  have h1 := (hIGK.exactNormalEq_sub_eq s).2.mp hSol; rw [hL] at h1
  rw [← hIGK.projectedInexactRHS_eq, show U.firstColsᵀ *
      (A₀ + inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ * Rinv (Fin.last 1) =
      U.firstColsᵀ * A₀ᵀ * Rinv (Fin.last 1) +
        U.firstColsᵀ * (inexactPerturbMatrix A₀ Rlast Rinv U)ᵀ * Rinv (Fin.last 1) by
      rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul],
    map_add, LinearMap.add_apply, sub_eq_self.mp h1.symm, add_zero]

/-- Counterexample on `Fin 2` with diagonal SPD $R_1^{-1} \neq R_2^{-1}$:
$V_k^\top A^\top R_{k+1}^{-1} r_0 \neq (\|r_0\|_2 t_{1,1}) e_1$ and the unperturbed RHS fails. -/
theorem exists_isInexactGK_rhs_ne_lastPrec :
    ∃ (A Rlast : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
      (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 1) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
      (s : EuclideanSpace ℝ (Fin 1)),
      (∀ i, (Rinv i).PosDef) ∧ Rlast * Rinv (Fin.last 1) = 1 ∧
      IsFlexibleGK1 A r₀ Rinv U V M T ∧ IsInexactGK A r₀ Rlast Rinv U V M T ∧
      (V.firstColsᵀ * Aᵀ * Rinv (Fin.last 1)).toEuclideanLin r₀ ≠
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 ∧
      (V.firstColsᵀ * Aᵀ * Rinv (Fin.last 1)).toEuclideanLin
        (A.toEuclideanLin (V.firstCols.toEuclideanLin s) - r₀) = 0 ∧
      (firstRows T * M - V.firstColsᵀ * (inexactPerturbMatrix A Rlast Rinv U)ᵀ *
          Rinv (Fin.last 1) * A * V.firstCols).toEuclideanLin s ≠
        (‖r₀‖ * T 0 0) • EuclideanSpace.single 0 1 := by
  rcases fin2_igk_witness with ⟨hPD, hInv, hFGK, hIGK, _, hRhsNe, hSol, hLhsNe⟩
  exact ⟨_, _, _, _, _, _, _, _, _, hPD, hInv, hFGK, hIGK, hRhsNe, hSol, hLhsNe⟩

/-- Rational `Fin 2` flexible/inexact Golub-Kahan witness with diagonal SPD preconditioners for
which $(\mathcal{E}_2^{(1)})^\top R_2^{-1} A$ is non-symmetric and `inexactGrad` is not
conservative. -/
theorem exists_isFlexibleGK1_inexactGrad_not_conservative :
    ∃ (A Rlast : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
      (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 1) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ i, (Rinv i).PosDef) ∧ Rlast * Rinv (Fin.last 1) = 1 ∧
      IsFlexibleGK1 A r₀ Rinv U V M T ∧ IsInexactGK A r₀ Rlast Rinv U V M T ∧
      ¬ ((inexactPerturbMatrix A Rlast Rinv U)ᵀ * Rinv (Fin.last 1) * A).IsSymm ∧
      ¬ ∃ gHat : EuclideanSpace ℝ (Fin 2) → ℝ,
          ∀ x, HasGradientAt gHat (inexactGrad A Rlast Rinv U r₀ x) x := by
  rcases fin2_igk_witness with ⟨hPD, hInv, hFGK, hIGK, hNotSymm, _, _, _⟩
  have hSymm2 := Matrix.isHermitian_iff_isSymm.mp (hPD (Fin.last 1)).isHermitian
  exact ⟨_, _, _, _, _, _, _, _, hPD, hInv, hFGK, hIGK, hNotSymm,
    by rwa [exists_hasGradientAt_inexactGrad_iff_isSymm _ _ _ hSymm2 _ _]⟩

/-- Rational `Fin 2` witness with diagonal SPD preconditioners $R_1^{-1} \neq R_2^{-1}$ where the
DAP/DPA/PDA iterate has strictly larger inexact normal-equation residual norm than DAP-LSMR. -/
theorem exists_dap_lt_norm_inexactGrad_daplsmr :
    ∃ (A Rlast : Matrix (Fin 2) (Fin 2) ℝ) (r₀ : EuclideanSpace ℝ (Fin 2))
      (Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ)
      (M : Matrix (Fin 2) (Fin 1) ℝ) (T : Matrix (Fin 2) (Fin 2) ℝ)
      (sDAP sLSMR : EuclideanSpace ℝ (Fin 1)),
      (∀ i, (Rinv i).PosDef) ∧ Rlast * Rinv (Fin.last 1) = 1 ∧ Rinv 0 ≠ Rinv 1 ∧
      IsInexactGK A r₀ Rlast Rinv U V M T ∧
      IsClassicalProjectedSol r₀ M T sDAP ∧
      IsDAPLSMRProjectedSol r₀ M T sLSMR ∧
      ‖inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin sLSMR)‖ <
        ‖inexactGrad A Rlast Rinv U r₀ (V.firstCols.toEuclideanLin sDAP)‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![1, 1]]
  let Rinv : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![Matrix.diagonal ![1, 1], Matrix.diagonal ![1, 2]]
  let Rlast : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 1 / 2]
  let r₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let T : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 2]]
  let sDAP : EuclideanSpace ℝ (Fin 1) := (1 / 3 : ℝ) • EuclideanSpace.single 0 1
  let sLSMR : EuclideanSpace ℝ (Fin 1) := (3 / 13 : ℝ) • EuclideanSpace.single 0 1
  have hr₀_norm : ‖r₀‖ = 1 := by simp [r₀]
  have hUnit : (1 : Matrix (Fin 2) (Fin 2) ℝ).IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; simp
  have hIGK : IsInexactGK A r₀ Rlast Rinv 1 1 M T := by
    refine (isInexactGK_def _ _ _ _ _ _ _ _).mpr ⟨?_, hUnit, hUnit,
      isRectUpperHessenberg_fin2 M, blockTriangular_fin2 _ _ _, ?_, ?_⟩
    · rw [hr₀_norm, one_smul]; apply WithLp.ofLp_injective 2; ext i
      fin_cases i <;> simp [r₀, colVec_ofLp_apply, EuclideanSpace.single]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, M, Matrix.mul_apply, Matrix.firstCols_apply, Matrix.one_apply]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Rlast, Rinv, T, Fin.last, inexactPerturbMatrix_def, precErrorMatrix_def,
          Matrix.vecMulVec_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨A, Rlast, r₀, Rinv, 1, 1, M, T, sDAP, sLSMR, ?_, ?_, ?_, hIGK, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> exact Matrix.PosDef.diagonal fun j ↦ by fin_cases j <;> norm_num
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Rlast, Rinv, Fin.last]
  · intro hEq; have h11 := congr_fun (congr_fun hEq 1) 1; simp [Rinv] at h11
  · rw [isClassicalProjectedSol_def, hr₀_norm]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [sDAP, M, T, firstRows_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.single]
    norm_num
  · rw [isDAPLSMRProjectedSol_def, hr₀_norm]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [sLSMR, M, T, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Fin.sum_univ_two, EuclideanSpace.single]
    norm_num
  · rw [(hIGK.inexactGrad_eq_and_norm sLSMR).2, (hIGK.inexactGrad_eq_and_norm sDAP).2, hr₀_norm]
    have hsq : ‖(T * M).toEuclideanLin sLSMR - (1 * T 0 0) • EuclideanSpace.single 0 1‖ ^ 2 <
        ‖(T * M).toEuclideanLin sDAP - (1 * T 0 0) • EuclideanSpace.single 0 1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [sLSMR, sDAP, T, M, toEuclideanLin, toLpLin_apply, Fin.sum_univ_two,
        EuclideanSpace.single]
      norm_num
    nlinarith [norm_nonneg ((T * M).toEuclideanLin sLSMR -
        (1 * T 0 0) • EuclideanSpace.single 0 1),
      norm_nonneg ((T * M).toEuclideanLin sDAP - (1 * T 0 0) • EuclideanSpace.single 0 1)]

end ClassicalInexactSolvers
end Papers.arxiv_2510_18865
