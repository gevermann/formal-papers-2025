module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Kinch, Benjamin Shaffer, Elizabeth
   Armstrong, Michael Meehan, John Hewson, Nathaniel Trask, "Structure-Preserving Digital Twins
   via Conditional Neural Whitney Forms", arXiv:2508.06981 (v1),
   https://arxiv.org/abs/2508.06981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2508_06981.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Contraction Well-Posedness, Discrete Hodge Laplacian, and Poincaré Bounds (`arXiv:2508.06981v1`)

Formalization of Section 2.3 ("Well-posedness of learned physics") of Kinch, Shaffer, Armstrong,
Meehan, Hewson, and Trask (`arXiv:2508.06981v1`), proving contraction well-posedness for
nonlinearly perturbed linear systems, Loewner and operator-norm inverse bounds under Poincaré-like
coercivity, mixed Poisson Galerkin identities and discrete Hodge 0-Laplacian solvability modulo
constants, Moore–Penrose pseudoinverse Loewner bounds, null-space stabilization, and concrete
unit-interval $P_1$/Whitney counterexamples and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2508_06981.gustafssonIterMap`, `isFixedPt_gustafssonIterMap_iff`,
  `norm_gustafssonIterMap_sub_le`, `contractingWith_gustafssonIterMap`,
  `gustafsson_existsUnique_solution`, `gustafsson_existsUnique_solution_of_lipschitzWith`,
  `tendsto_iterate_gustafssonIterMap`: contraction well-posedness of
  $\mathbf{A}x + \epsilon \mathbf{F}(x) = b$ (`gustythm`, `wellposedprob`).
- `isUnit_of_isPoincareCoercive`, `posDef_and_smul_one_le_of_poincare`,
  `loewner_inv_le_of_poincare`, `opNorm_inv_le_of_poincare`, `inner_inv_le_of_poincare`,
  `tauParam_le_of_poincare`, `poincare_existsUnique_solution`: coercivity corollary via Loewner
  monotonicity and Cauchy–Schwarz (`overview.tex` lines 144–155).
- `OrientedPair`, `expandW1_graphGradMat_eq_two_smul_expandGradW0`,
  `expandW1_orientedPair_eq_expandGradW0`, `whitney_first_bilinear_identity`,
  `whitney_second_bilinear_identity`, `mixedPoisson_reduces_to_hodgeLaplacian`: Whitney gradient
  expansions, bilinear identities, and mixed Poisson Galerkin reduction (`overview.tex`
  lines 159–172).
- `posSemidef_hodgeLaplacian0`, `not_posDef_hodgeLaplacian0_oriented`,
  `ker_orientedGraphGradMat_of_connected`, `hodgeLaplacian0_solvable_iff`,
  `hodgeLaplacian0_sub_eq_const_of_eq`, `hodgeLaplacian0_existsUnique_zeroMean_solution`,
  `exists_poincare_constant_hodgeLaplacian0`: spectral, null-space, compatibility, uniqueness
  modulo constants, and zero-mean Poincaré inequality for `hodgeLaplacian0`.
- `hermitianPseudoInverse_le_of_poincare_on_range`, `posDef_and_poincare_add_smul_mass`,
  `meanStabilizer`, `posDef_hodgeLaplacian0_add_meanStabilizer`: pseudoinverse Loewner bound
  $\mathbf{A}^\dagger \le C_p I$ and null-space stabilization (`overview.tex` Remark,
  lines 173–175).
- `unitInterval_antisymmFlux_and_secondIdentity_counterexample`,
  `unitInterval_hodgeLaplacian_errata_and_sharp_poincare`,
  `unitInterval_stabilized_nonlinear_wellPosed_witness`: concrete $L^2([0, 1])$ $P_1$/Whitney
  counterexamples (`README.md#formalization-notes`) and joint non-vacuity witness.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_06981

open Matrix Filter
open scoped BigOperators Topology MatrixOrder Matrix.Norms.L2Operator InnerProductSpace NNReal

/-! ### 1. Contraction Well-Posedness of Perturbed Nonlinear Systems (`gustythm`) -/

section ContractionWellPosedness

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Fixed-point Picard iteration map $x \mapsto \mathbf{A}^{-1}(b - \epsilon \mathbf{F}(x))$ for
the perturbed nonlinear system $\mathbf{A}x + \epsilon \mathbf{F}(x) = b$ (`wellposedprob`,
`overview.tex` eq. 6). -/
def gustafssonIterMap (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n)
    (b x : EuclideanSpace ℝ n) : EuclideanSpace ℝ n :=
  A⁻¹.toEuclideanLin (b - eps • F x)

@[simp, grind =]
lemma gustafssonIterMap_apply (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (b x : EuclideanSpace ℝ n) :
    gustafssonIterMap A eps F b x = A⁻¹.toEuclideanLin (b - eps • F x) := by
  rw [gustafssonIterMap]

lemma gustafssonIterMap_def (A : Matrix n n ℝ) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (b : EuclideanSpace ℝ n) :
    gustafssonIterMap A eps F b = fun x ↦ A⁻¹.toEuclideanLin (b - eps • F x) := by
  ext x; rw [gustafssonIterMap]

private lemma toEuclideanLin_mul_apply
    (M N : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_inv_cancel_left {A : Matrix n n ℝ} (hA : IsUnit A)
    (x : EuclideanSpace ℝ n) : A⁻¹.toEuclideanLin (A.toEuclideanLin x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_inv_cancel_right {A : Matrix n n ℝ} (hA : IsUnit A)
    (y : EuclideanSpace ℝ n) : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA)]
  simp [Matrix.toEuclideanLin]

private lemma inner_toEuclideanLin_eq_dot_aux (M : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ (M *ᵥ y.ofLp) := by
  simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM M x y

private lemma dotProduct_symm_mulVec_comm {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (u v : ι → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq]

private lemma inner_symm_toEuclideanLin_comm_aux {M : Matrix n n ℝ} (hSymm : M.IsSymm)
    (x y : EuclideanSpace ℝ n) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = ⟪M.toEuclideanLin x, y⟫_ℝ := by
  rw [real_inner_comm y (M.toEuclideanLin x), inner_toEuclideanLin_eq_dot_aux,
    inner_toEuclideanLin_eq_dot_aux, dotProduct_symm_mulVec_comm hSymm, dotProduct_comm]

private lemma norm_toEuclideanLin_apply_le {m : Type*} [Fintype m]
    (M : Matrix m n ℝ) (x : EuclideanSpace ℝ n) : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.le_opNorm
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M) x

private lemma l2_opNorm_le_of_bound {m : Type*} [Fintype m] (M : Matrix m n ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x : EuclideanSpace ℝ n, ‖M.toEuclideanLin x‖ ≤ C * ‖x‖) : ‖M‖ ≤ C := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound
    ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap M)
    hC h

/-- For an invertible matrix $\mathbf{A}$, fixed points of `gustafssonIterMap` coincide with
solutions of $\mathbf{A}x + \epsilon \mathbf{F}(x) = b$. -/
theorem isFixedPt_gustafssonIterMap_iff {A : Matrix n n ℝ} (hA : IsUnit A) (eps : ℝ)
    (F : EuclideanSpace ℝ n → EuclideanSpace ℝ n) (b x : EuclideanSpace ℝ n) :
    Function.IsFixedPt (gustafssonIterMap A eps F b) x ↔ perturbedLinearLHS A eps F x = b := by
  rw [Function.IsFixedPt, gustafssonIterMap_apply, perturbedLinearLHS_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h1 := congrArg A.toEuclideanLin hx
    rw [toEuclideanLin_inv_cancel_right hA] at h1
    rw [← h1, sub_add_cancel]
  · rw [(eq_sub_iff_add_eq.mpr hx).symm, toEuclideanLin_inv_cancel_left hA]

/-- Euclidean Lipschitz bound for `gustafssonIterMap` with constant
$\tau = \epsilon C_L \|\mathbf{A}^{-1}\|_2$. -/
theorem norm_gustafssonIterMap_sub_le {A : Matrix n n ℝ} {eps CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (heps : 0 ≤ eps)
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖)
    (b x y : EuclideanSpace ℝ n) :
    ‖gustafssonIterMap A eps F b x - gustafssonIterMap A eps F b y‖ ≤
      tauParam A eps CL * ‖x - y‖ := by
  rw [gustafssonIterMap_apply, gustafssonIterMap_apply, tauParam_apply]
  have hsub : A⁻¹.toEuclideanLin (b - eps • F x) - A⁻¹.toEuclideanLin (b - eps • F y) =
      eps • A⁻¹.toEuclideanLin (F y - F x) := by
    rw [← map_sub, show (b - eps • F x) - (b - eps • F y) = eps • (F y - F x) by
      rw [sub_sub_sub_cancel_left, ← smul_sub], map_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg heps]
  calc eps * ‖A⁻¹.toEuclideanLin (F y - F x)‖
      ≤ eps * (‖A⁻¹‖ * ‖F y - F x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le A⁻¹ _) heps
    _ = (eps * ‖A⁻¹‖) * ‖F x - F y‖ := by rw [norm_sub_rev]; ring
    _ ≤ (eps * ‖A⁻¹‖) * (CL * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hLip x y) (mul_nonneg heps (norm_nonneg A⁻¹))
    _ = eps * CL * ‖A⁻¹‖ * ‖x - y‖ := by ring

/-- When $\epsilon \ge 0$, $C_L \ge 0$, and $\tau = \epsilon C_L \|\mathbf{A}^{-1}\|_2 < 1$,
`gustafssonIterMap` is a strict contraction on `EuclideanSpace ℝ n`. -/
theorem contractingWith_gustafssonIterMap {A : Matrix n n ℝ} {eps CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n} (heps : 0 ≤ eps) (hCL : 0 ≤ CL)
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖)
    (htau : tauParam A eps CL < 1) (b : EuclideanSpace ℝ n) :
    ContractingWith
      ⟨tauParam A eps CL, by
        rw [tauParam_apply]; exact mul_nonneg (mul_nonneg heps hCL) (norm_nonneg A⁻¹)⟩
      (gustafssonIterMap A eps F b) := by
  refine ⟨htau, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_gustafssonIterMap_sub_le heps hLip b x y

omit [DecidableEq n] in
private lemma nonneg_lipschitz_const_of_nonempty [Nonempty n] {CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖) : 0 ≤ CL := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let e₀ : EuclideanSpace ℝ n := EuclideanSpace.single i₀ (1 : ℝ)
  have h0 := hLip e₀ 0
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  rw [sub_zero, he₀, mul_one] at h0
  exact (norm_nonneg _).trans h0

/-- Contraction well-posedness theorem for perturbed nonlinear systems (`gustythm`,
`overview.tex` lines 132–140): if $\mathbf{A}$ is invertible, $\epsilon > 0$, $\mathbf{F}$ is
$C_L$-Lipschitz in the Euclidean norm, and $\tau = \epsilon C_L \|\mathbf{A}^{-1}\|_2 < 1$, then
$\mathbf{A}x + \epsilon \mathbf{F}(x) = b$ admits a unique solution for every right-hand side
$b$. -/
theorem gustafsson_existsUnique_solution {A : Matrix n n ℝ} {eps CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA : IsUnit A) (heps : 0 < eps)
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖)
    (htau : tauParam A eps CL < 1) (b : EuclideanSpace ℝ n) :
    ∃! x : EuclideanSpace ℝ n, perturbedLinearLHS A eps F x = b := by
  by_cases hne : Nonempty n
  · have : Nonempty n := hne
    have hc := contractingWith_gustafssonIterMap heps.le
      (nonneg_lipschitz_const_of_nonempty hLip) hLip htau b
    let xStar := ContractingWith.fixedPoint (gustafssonIterMap A eps F b) hc
    exact ⟨xStar, (isFixedPt_gustafssonIterMap_iff hA eps F b xStar).mp hc.fixedPoint_isFixedPt,
      fun y hy ↦ hc.fixedPoint_unique ((isFixedPt_gustafssonIterMap_iff hA eps F b y).mpr hy)⟩
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩

/-- `LipschitzWith` formulation of `gustafsson_existsUnique_solution`. -/
theorem gustafsson_existsUnique_solution_of_lipschitzWith {A : Matrix n n ℝ} {eps : ℝ} {CL : ℝ≥0}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA : IsUnit A) (heps : 0 < eps) (hLip : LipschitzWith CL F)
    (htau : tauParam A eps CL < 1) (b : EuclideanSpace ℝ n) :
    ∃! x : EuclideanSpace ℝ n, perturbedLinearLHS A eps F x = b :=
  gustafsson_existsUnique_solution hA heps
    (fun x y ↦ by simpa [dist_eq_norm] using hLip.dist_le_mul x y) htau b

/-- Picard iterates of `gustafssonIterMap` from any initial guess $x_0$ converge to a solution of
$\mathbf{A}x + \epsilon \mathbf{F}(x) = b$ whenever $\tau < 1$. -/
theorem tendsto_iterate_gustafssonIterMap {A : Matrix n n ℝ} {eps CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (hA : IsUnit A) (heps : 0 ≤ eps) (hCL : 0 ≤ CL)
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖)
    (htau : tauParam A eps CL < 1) (b x₀ : EuclideanSpace ℝ n) :
    ∃ xStar : EuclideanSpace ℝ n,
      perturbedLinearLHS A eps F xStar = b ∧
        Tendsto (fun k ↦ (gustafssonIterMap A eps F b)^[k] x₀) atTop (𝓝 xStar) := by
  have hc := contractingWith_gustafssonIterMap heps hCL hLip htau b
  let xStar := ContractingWith.fixedPoint (gustafssonIterMap A eps F b) hc
  exact ⟨xStar, (isFixedPt_gustafssonIterMap_iff hA eps F b xStar).mp hc.fixedPoint_isFixedPt,
    hc.tendsto_iterate_fixedPoint x₀⟩

end ContractionWellPosedness

/-! ### 2. Poincaré-like Coercivity, Loewner Inverse Bound, and Solvability (`overview.tex` §2.3) -/

section PoincareCoercivity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Any square matrix $\mathbf{A}$ satisfying the Poincaré-like coercivity inequality
$\|x\|_2^2 \le C_p \langle x, \mathbf{A}x \rangle$ has trivial kernel and is therefore
invertible. -/
theorem isUnit_of_isPoincareCoercive {A : Matrix n n ℝ} {Cp : ℝ}
    (hP : IsPoincareCoercive A Cp) : IsUnit A := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hsub : A *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 (u - v)
  have hAx : A.toEuclideanLin x = 0 :=
    WithLp.ofLp_injective 2 (funext fun i ↦ by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrFun hsub i)
  have h0 : ‖x‖ ^ 2 ≤ 0 := by simpa [hAx] using isPoincareCoercive_iff.mp hP x
  have hx : x = 0 := norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg x]) (norm_nonneg x))
  exact sub_eq_zero.mp (congrArg WithLp.ofLp hx)

private lemma le_iff_forall_inner_toEuclideanLin_le_aux {M N : Matrix n n ℝ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    M ≤ N ↔ ∀ x : EuclideanSpace ℝ n, ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ⟪x, N.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ x ↦ ?_, fun h ↦ ⟨hN.sub hM, fun x ↦ ?_⟩⟩
  · have h0 := hpos x.ofLp
    rw [star_trivial, ← inner_toEuclideanLin_eq_dot_aux, map_sub, LinearMap.sub_apply,
      inner_sub_right] at h0
    linarith
  · have h0 := h (WithLp.toLp 2 x)
    rw [star_trivial]
    have heq : x ⬝ᵥ ((N - M) *ᵥ x) =
        ⟪WithLp.toLp 2 x, N.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ -
          ⟪WithLp.toLp 2 x, M.toEuclideanLin (WithLp.toLp 2 x)⟫_ℝ := by
      rw [← inner_sub_right, ← LinearMap.sub_apply, ← map_sub, inner_toEuclideanLin_eq_dot_aux]
    linarith

/-- Symmetric Poincaré-like coercivity with $C_p > 0$ implies $\mathbf{A}$ is symmetric positive
definite and satisfies the lower Loewner bound $C_p^{-1} I \le \mathbf{A}$ (`overview.tex`
line 153). -/
theorem posDef_and_smul_one_le_of_poincare {A : Matrix n n ℝ} {Cp : ℝ}
    (hSymm : A.IsSymm) (hCp : 0 < Cp) (hP : IsPoincareCoercive A Cp) :
    A.PosDef ∧ Cp⁻¹ • (1 : Matrix n n ℝ) ≤ A := by
  have hHerm : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hPD : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun {x} hx ↦ ?_⟩
    let xE : EuclideanSpace ℝ n := WithLp.toLp 2 x
    have hpos : 0 < ‖xE‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (congrArg WithLp.ofLp h0))
    have hp := isPoincareCoercive_iff.mp hP xE
    rw [inner_toEuclideanLin_eq_dot_aux] at hp
    rw [star_trivial]
    exact pos_of_mul_pos_right (hpos.trans_le hp) hCp.le
  have hLoewner : Cp⁻¹ • (1 : Matrix n n ℝ) ≤ A := by
    rw [le_iff_forall_inner_toEuclideanLin_le_aux
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
        Matrix.transpose_one]) hHerm]
    intro x
    have h1 : ⟪x, (Cp⁻¹ • (1 : Matrix n n ℝ)).toEuclideanLin x⟫_ℝ = Cp⁻¹ * ‖x‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]; simp [Matrix.toEuclideanLin]
    rw [h1, inv_mul_le_iff₀ hCp]
    exact isPoincareCoercive_iff.mp hP x
  exact ⟨hPD, hLoewner⟩

/-- Loewner-order inverse bound $\mathbf{A}^{-1} \le C_p I$ for symmetric matrices satisfying
Poincaré-like coercivity (`overview.tex` line 153). -/
theorem loewner_inv_le_of_poincare {A : Matrix n n ℝ} {Cp : ℝ}
    (hSymm : A.IsSymm) (hCp : 0 < Cp) (hP : IsPoincareCoercive A Cp) :
    A⁻¹ ≤ Cp • (1 : Matrix n n ℝ) := by
  obtain ⟨_, hle⟩ := posDef_and_smul_one_le_of_poincare hSymm hCp hP
  have hinv := Matrix.PosDef.inv_le_inv (Matrix.PosDef.smul Matrix.PosDef.one (inv_pos.mpr hCp)) hle
  have hsmulInv : (Cp⁻¹ • (1 : Matrix n n ℝ))⁻¹ = Cp • (1 : Matrix n n ℝ) :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hCp.ne', one_mul, one_smul])
  rwa [hsmulInv] at hinv

/-- Operator-norm bound $\|\mathbf{A}^{-1}\|_2 \le C_p$ for any (not necessarily symmetric)
matrix satisfying Poincaré-like coercivity with $C_p \ge 0$ (`overview.tex` line 154). -/
theorem opNorm_inv_le_of_poincare {A : Matrix n n ℝ} {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : IsPoincareCoercive A Cp) : ‖A⁻¹‖ ≤ Cp := by
  have hA : IsUnit A := isUnit_of_isPoincareCoercive hP
  refine l2_opNorm_le_of_bound A⁻¹ hCp fun z ↦ ?_
  let x := A⁻¹.toEuclideanLin z
  have hp := isPoincareCoercive_iff.mp hP x
  rw [toEuclideanLin_inv_cancel_right hA z] at hp
  have hcs : Cp * ⟪x, z⟫_ℝ ≤ Cp * (‖x‖ * ‖z‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm x z) hCp
  have hsq : ‖x‖ ^ 2 ≤ (Cp * ‖z‖) * ‖x‖ := by linarith
  by_cases hx : ‖x‖ = 0
  · rw [hx]; exact mul_nonneg hCp (norm_nonneg z)
  · exact le_of_mul_le_mul_right (by simpa [sq] using hsq)
      (lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx))

/-- Quadratic inverse bound $\langle x, \mathbf{A}^{-1} x \rangle \le C_p \|x\|_2^2$ for any
matrix satisfying Poincaré-like coercivity with $C_p \ge 0$. -/
theorem inner_inv_le_of_poincare {A : Matrix n n ℝ} {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : IsPoincareCoercive A Cp) (x : EuclideanSpace ℝ n) :
    ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ ≤ Cp * ‖x‖ ^ 2 := by
  calc ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ
      ≤ ‖x‖ * ‖A⁻¹.toEuclideanLin x‖ := real_inner_le_norm x _
    _ ≤ ‖x‖ * (‖A⁻¹‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le A⁻¹ x) (norm_nonneg x)
    _ ≤ ‖x‖ * (Cp * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (opNorm_inv_le_of_poincare hCp hP) (norm_nonneg x))
          (norm_nonneg x)
    _ = Cp * ‖x‖ ^ 2 := by ring

/-- Contraction factor bound $\tau \le \epsilon C_p C_L$ under Poincaré-like coercivity
(`overview.tex` line 149). -/
theorem tauParam_le_of_poincare {A : Matrix n n ℝ} {eps Cp CL : ℝ}
    (heps : 0 ≤ eps) (hCp : 0 ≤ Cp) (hCL : 0 ≤ CL) (hP : IsPoincareCoercive A Cp) :
    tauParam A eps CL ≤ eps * Cp * CL := by
  rw [tauParam_apply]
  calc eps * CL * ‖A⁻¹‖
      ≤ eps * CL * Cp :=
        mul_le_mul_of_nonneg_left (opNorm_inv_le_of_poincare hCp hP) (mul_nonneg heps hCL)
    _ = eps * Cp * CL := by ring

/-- Corollary to Gustafsson's theorem (`overview.tex` lines 144–150): if $\mathbf{A}$ satisfies
$\|x\|_2^2 \le C_p x^\top \mathbf{A} x$ with $C_p \ge 0$, $\epsilon > 0$, $\mathbf{F}$ is
$C_L$-Lipschitz, and $\epsilon C_p C_L < 1$, then $\mathbf{A}x + \epsilon \mathbf{F}(x) = b$ has a
unique solution for every $b$. -/
theorem poincare_existsUnique_solution {A : Matrix n n ℝ} {eps Cp CL : ℝ}
    {F : EuclideanSpace ℝ n → EuclideanSpace ℝ n}
    (heps : 0 < eps) (hCp : 0 ≤ Cp) (hP : IsPoincareCoercive A Cp)
    (hLip : ∀ x y : EuclideanSpace ℝ n, ‖F x - F y‖ ≤ CL * ‖x - y‖)
    (hsmall : eps * Cp * CL < 1) (b : EuclideanSpace ℝ n) :
    ∃! x : EuclideanSpace ℝ n, perturbedLinearLHS A eps F x = b := by
  by_cases hne : Nonempty n
  · have : Nonempty n := hne
    have htau : tauParam A eps CL < 1 :=
      (tauParam_le_of_poincare heps.le hCp (nonneg_lipschitz_const_of_nonempty hLip) hP).trans_lt
        hsmall
    exact gustafsson_existsUnique_solution (isUnit_of_isPoincareCoercive hP)
      heps hLip htau b
  · have : IsEmpty n := not_nonempty_iff.mp hne
    exact ⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩

end PoincareCoercivity

/-! ### 3. Mixed Poisson System, Discrete Hodge Laplacian, and Pseudoinverse Bounds
(`overview.tex` §2.3, lines 159–175) -/

section DiscreteHodgeLaplacian

/-- Strictly ordered vertex pairs $\{e \in \iota \times \iota \mid e_1 < e_2\}$ indexing a
canonical orientation of every unordered pair of distinct basis indices. -/
abbrev OrientedPair (ι : Type*) [LT ι] : Type _ :=
  {e : ι × ι // e.1 < e.2}

/-- Matrix-vector action of the full ordered-pair graph gradient matrix `graphGradMat` agrees with
`graphGrad`. -/
@[simp]
theorem graphGradMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (uHat : ι → ℝ) :
    graphGradMat ι *ᵥ uHat = graphGrad uHat := by
  ext e; rw [Matrix.mulVec, dotProduct, graphGrad_apply]
  simp [graphGradMat_apply, sub_mul, Finset.sum_sub_distrib]

/-- Matrix-vector action of `orientedGraphGradMat` evaluates edgewise differences
$\hat{u}_{e_2} - \hat{u}_{e_1}$. -/
@[simp]
theorem orientedGraphGradMat_mulVec_apply {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (endpoints : E → ι × ι) (uHat : ι → ℝ) (e : E) :
    (orientedGraphGradMat endpoints *ᵥ uHat) e =
      uHat (endpoints e).2 - uHat (endpoints e).1 := by
  rw [Matrix.mulVec, dotProduct]; simp [orientedGraphGradMat_apply, sub_mul, Finset.sum_sub_distrib]

/-- Constant node vectors lie in the kernel of `orientedGraphGradMat`. -/
@[simp]
theorem orientedGraphGradMat_mulVec_const {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (endpoints : E → ι × ι) (c : ℝ) :
    orientedGraphGradMat endpoints *ᵥ Function.const ι c = 0 := by
  ext e; simp [orientedGraphGradMat_mulVec_apply]

/-- Constant node vectors have zero `graphGrad`. -/
@[simp]
theorem graphGrad_const {ι : Type*} (c : ℝ) :
    graphGrad (Function.const ι c) = 0 := by
  ext e; simp [graphGrad_apply]

/-- Constant node vectors lie in the kernel of `graphGradMat`. -/
theorem graphGradMat_mulVec_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    graphGradMat ι *ᵥ Function.const ι c = 0 := by
  rw [graphGradMat_mulVec, graphGrad_const]

/-- The divergence operator $\delta_E^\top$ maps every edge flux vector into the orthogonal
complement of constant node vectors: $\mathbf{1}^\top (\delta_E^\top w) = 0$. -/
theorem dotProduct_one_transpose_orientedGraphGradMat_mulVec
    {ι E : Type*} [Fintype ι] [DecidableEq ι] [Fintype E]
    (endpoints : E → ι × ι) (w : E → ℝ) :
    (1 : ι → ℝ) ⬝ᵥ ((orientedGraphGradMat endpoints)ᵀ *ᵥ w) = 0 := by
  have h1 : (1 : ι → ℝ) = Function.const ι (1 : ℝ) := rfl
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, h1,
    orientedGraphGradMat_mulVec_const, zero_dotProduct]

private lemma whitneyGen1_swap_aux {ι X V : Type*} [AddCommGroup V] [Module ℝ V]
    (lam : ι → X → ℝ) (grad : ι → X → V) (i j : ι) (x : X) :
    whitneyGen1 lam grad j i x = -whitneyGen1 lam grad i j x := by
  rw [whitneyGen1_apply, whitneyGen1_apply, neg_sub]

private lemma sum_whitneyGen1_left_aux {ι X V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ k : ι, lam k x = 1) (hgrad : ∑ k : ι, grad k x = 0) (j : ι) :
    ∑ k : ι, whitneyGen1 lam grad k j x = grad j x := by
  simp_rw [whitneyGen1_apply, Finset.sum_sub_distrib, ← Finset.sum_smul, ← Finset.smul_sum,
    hlam, hgrad, one_smul, smul_zero, sub_zero]

private lemma sum_whitneyGen1_right_aux {ι X V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    {lam : ι → X → ℝ} {grad : ι → X → V} {x : X}
    (hlam : ∑ k : ι, lam k x = 1) (hgrad : ∑ k : ι, grad k x = 0) (k : ι) :
    ∑ j : ι, whitneyGen1 lam grad k j x = -grad k x := by
  simp_rw [whitneyGen1_swap_aux lam grad _ k x, Finset.sum_neg_distrib,
    sum_whitneyGen1_left_aux hlam hgrad k]

/-- Pointwise gradient expansion over all ordered pairs $\iota \times \iota$: summing
$(\delta \hat{u})_{(k, j)} \psi^1_{kj}(x)$ over all ordered pairs yields twice
$\sum_j \hat{u}_j \nabla\lambda_j(x)$ (`overview.tex` line 171). -/
theorem expandW1_graphGradMat_eq_two_smul_expandGradW0
    {ι X V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {s : Set X} {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn s lam) (hGrad : HasZeroGradSum s grad)
    (uHat : ι → ℝ) {x : X} (hx : x ∈ s) :
    expandW1 (fun e : ι × ι ↦ whitneyGen1 lam grad e.1 e.2) (graphGradMat ι *ᵥ uHat) x =
      (2 : ℝ) • expandGradW0 grad uHat x := by
  have hlam : ∑ k : ι, lam k x = 1 := (isPartitionOfUnityOn_iff.mp hPOU).2 x hx
  have hgrad0 : ∑ k : ι, grad k x = 0 := hasZeroGradSum_iff.mp hGrad x hx
  have hval : (∑ e : ι × ι, ((graphGradMat ι *ᵥ uHat) e • whitneyGen1 lam grad e.1 e.2) x) =
      (2 : ℝ) • expandGradW0 grad uHat x := by
    rw [graphGradMat_mulVec, Fintype.sum_prod_type]
    simp_rw [Pi.smul_apply, graphGrad_apply, sub_smul, Finset.sum_sub_distrib]
    have hfirst : (∑ k : ι, ∑ j : ι, uHat j • whitneyGen1 lam grad k j x) =
        expandGradW0 grad uHat x := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.smul_sum, sum_whitneyGen1_left_aux hlam hgrad0, expandGradW0_apply]
    have hsecond : (∑ k : ι, ∑ j : ι, uHat k • whitneyGen1 lam grad k j x) =
        -expandGradW0 grad uHat x := by
      simp_rw [← Finset.smul_sum, sum_whitneyGen1_right_aux hlam hgrad0, smul_neg,
        Finset.sum_neg_distrib, expandGradW0_apply]
    rw [hfirst, hsecond, sub_neg_eq_add, two_smul]
  simpa [expandW1_def, Finset.sum_apply] using hval

/-- Pointwise gradient expansion over canonically oriented edges `OrientedPair ι`: for any
partition of unity with zero-sum gradients, $\sum_{k < j} (\hat{u}_j - \hat{u}_k) \psi^1_{kj}(x)
= \sum_j \hat{u}_j \nabla\lambda_j(x)$ without any $1/2$ factor (`overview.tex` line 171). -/
theorem expandW1_orientedPair_eq_expandGradW0
    {ι X V : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module ℝ V]
    {s : Set X} {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn s lam) (hGrad : HasZeroGradSum s grad)
    (uHat : ι → ℝ) {x : X} (hx : x ∈ s) :
    expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2)
        (orientedGraphGradMat Subtype.val *ᵥ uHat) x =
      expandGradW0 grad uHat x := by
  let f : ι × ι → V := fun p ↦ (uHat p.2 - uHat p.1) • whitneyGen1 lam grad p.1 p.2 x
  have hlt_eq : (∑ e : OrientedPair ι, f e.1) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p := by
    simpa using (Finset.sum_subtype (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2)
      (fun _ ↦ by simp) f).symm
  have hgt_eq : (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1), f p) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 < p.2), f p :=
    Finset.sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun p hp ↦ ⟨p.swap,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp,
        Prod.swap_swap p⟩)
      (fun p _ ↦ by
        dsimp [f]; rw [whitneyGen1_swap_aux lam grad p.1 p.2 x, smul_neg, ← neg_smul, neg_sub])
  have hnotlt : (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬ p.1 < p.2), f p) =
      ∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.2 < p.1), f p := by
    symm
    refine Finset.sum_subset (fun p hp ↦ ?_) (fun p hp hnot ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact not_lt_of_gt hp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hnot
      have heq : p.1 = p.2 := le_antisymm (not_lt.mp hnot) (not_lt.mp hp)
      simp [f, heq]
  have hdouble : (2 : ℝ) • (∑ e : OrientedPair ι, f e.1) = ∑ p : ι × ι, f p := by
    rw [two_smul, hlt_eq,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι ↦ p.1 < p.2) f,
      hnotlt, hgt_eq]
  have hfull := expandW1_graphGradMat_eq_two_smul_expandGradW0 hPOU hGrad uHat hx
  rw [expandW1_def, Finset.sum_apply, graphGradMat_mulVec] at hfull
  simp_rw [Pi.smul_apply, graphGrad_apply] at hfull
  have heq2 : (2 : ℝ) • expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2)
      (orientedGraphGradMat Subtype.val *ᵥ uHat) x = (2 : ℝ) • expandGradW0 grad uHat x := by
    rw [expandW1_def, Finset.sum_apply]
    simp_rw [Pi.smul_apply, orientedGraphGradMat_mulVec_apply]
    exact hdouble.trans hfull
  simpa [inv_smul_smul₀ (two_ne_zero' ℝ)] using congrArg ((2 : ℝ)⁻¹ • ·) heq2

/-- Bilinear pairing identity on 1-form expansions: $(v, w) = \hat{v}^\top \mathbf{M}_1 \hat{w}$. -/
theorem ip1_expandW1_eq_dotProduct {E W : Type*} [Fintype E] [AddCommGroup W] [Module ℝ W]
    (ip1 : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (psi1 : E → W) (vHat wHat : E → ℝ) :
    ip1 (expandW1 psi1 vHat) (expandW1 psi1 wHat) = vHat ⬝ᵥ (massMatrix1 ip1 psi1 *ᵥ wHat) := by
  rw [expandW1_def, expandW1_def, map_sum ip1, LinearMap.sum_apply]
  simp only [map_smul ip1, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Matrix.mulVec, dotProduct, massMatrix1_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear pairing identity on 0-form expansions under a symmetric inner product `ip0`:
$(f, q) = \hat{q}^\top \mathbf{M}_0 \hat{f}$. -/
theorem ip0_expandW0_eq_dotProduct {ι X : Type*} [Fintype ι]
    (ip0 : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ) (hsymm : ∀ a b, ip0 a b = ip0 b a)
    (lam : ι → X → ℝ) (fHat qHat : ι → ℝ) :
    ip0 (expandW0 lam fHat) (expandW0 lam qHat) = qHat ⬝ᵥ (massMatrix0 ip0 lam *ᵥ fHat) := by
  rw [hsymm, expandW0_def, expandW0_def, map_sum ip0, LinearMap.sum_apply]
  simp only [map_smul ip0, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Matrix.mulVec, dotProduct, massMatrix0_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First Whitney bilinear identity (`overview.tex` line 161):
$(v, \nabla u) = \hat{v}^\top \mathbf{M}_1 \delta \hat{u}$ on `OrientedPair ι`. -/
theorem whitney_first_bilinear_identity
    {ι X V : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module ℝ V]
    (ip1 : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ) {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn Set.univ lam) (hGrad : HasZeroGradSum Set.univ grad)
    (vHat : OrientedPair ι → ℝ) (uHat : ι → ℝ) :
    let psi1 : OrientedPair ι → (X → V) := fun e ↦ whitneyGen1 lam grad e.1.1 e.1.2
    let delta : Matrix (OrientedPair ι) ι ℝ := orientedGraphGradMat Subtype.val
    ip1 (expandW1 psi1 vHat) (expandGradW0 grad uHat) =
      vHat ⬝ᵥ (massMatrix1 ip1 psi1 *ᵥ (delta *ᵥ uHat)) := by
  intro psi1 delta
  have hgrad_eq : expandGradW0 grad uHat = expandW1 psi1 (delta *ᵥ uHat) :=
    funext fun x ↦ (expandW1_orientedPair_eq_expandGradW0 hPOU hGrad uHat (Set.mem_univ x)).symm
  rw [hgrad_eq]; exact ip1_expandW1_eq_dotProduct ip1 psi1 vHat (delta *ᵥ uHat)

/-- Repaired second (adjoint) Whitney bilinear identity (`overview.tex` line 162; see
`README.md#formalization-notes`): under a symmetric 1-form inner product, $+(J, \nabla q) =
\hat{q}^\top \delta^\top \mathbf{M}_1 \hat{J}$. -/
theorem whitney_second_bilinear_identity
    {ι X V : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module ℝ V]
    (ip1 : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ) (hsymm : ∀ a b, ip1 a b = ip1 b a)
    {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn Set.univ lam) (hGrad : HasZeroGradSum Set.univ grad)
    (JHat : OrientedPair ι → ℝ) (qHat : ι → ℝ) :
    let psi1 : OrientedPair ι → (X → V) := fun e ↦ whitneyGen1 lam grad e.1.1 e.1.2
    let delta : Matrix (OrientedPair ι) ι ℝ := orientedGraphGradMat Subtype.val
    ip1 (expandW1 psi1 JHat) (expandGradW0 grad qHat) =
      qHat ⬝ᵥ (deltaᵀ *ᵥ (massMatrix1 ip1 psi1 *ᵥ JHat)) := by
  intro psi1 delta
  rw [whitney_first_bilinear_identity ip1 hPOU hGrad JHat qHat]
  have hM1Symm : (massMatrix1 ip1 psi1).IsSymm := by ext e₁ e₂; simp [massMatrix1_apply, hsymm]
  rw [dotProduct_symm_mulVec_comm hM1Symm, dotProduct_comm, Matrix.dotProduct_mulVec qHat deltaᵀ,
    Matrix.vecMul_transpose]

/-- Ordered-pair version of the first bilinear identity on `graphGradMat ι` with the canonical
$1/2$ unordered-edge weight (`overview.tex` line 161 & line 171). -/
theorem whitney_orderedPair_first_bilinear_identity
    {ι X V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (ip1 : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ) {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn Set.univ lam) (hGrad : HasZeroGradSum Set.univ grad)
    (vHat : ι × ι → ℝ) (uHat : ι → ℝ) :
    let psi1 : ι × ι → (X → V) := fun e ↦ whitneyGen1 lam grad e.1 e.2
    ip1 (expandW1 psi1 vHat) (expandGradW0 grad uHat) =
      vHat ⬝ᵥ (((1 / 2 : ℝ) • massMatrix1 ip1 psi1) *ᵥ (graphGradMat ι *ᵥ uHat)) := by
  intro psi1
  have hgrad2 : (2 : ℝ) • expandGradW0 grad uHat = expandW1 psi1 (graphGradMat ι *ᵥ uHat) :=
    funext fun x ↦ (expandW1_graphGradMat_eq_two_smul_expandGradW0 hPOU hGrad uHat
      (Set.mem_univ x)).symm
  have hgrad_eq : expandGradW0 grad uHat = (1 / 2 : ℝ) • expandW1 psi1 (graphGradMat ι *ᵥ uHat) :=
    by rw [← hgrad2, smul_smul]; norm_num
  rw [hgrad_eq, map_smul, smul_eq_mul, ip1_expandW1_eq_dotProduct, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]

/-- Mixed Galerkin Poisson reduction (`overview.tex` lines 163–167): combining the constitutive
flux equation $(J, v) + (\nabla u, v) = 0$ with the homogeneous-Neumann weak conservation balance
$(J, \nabla q) = -(f, q)$ (`overview.tex` line 120 with $J \cdot \hat{n}|_{\partial\Omega} = 0$)
yields the discrete Hodge 0-Laplacian system $\mathbf{L}\hat{u} = \mathbf{M}_0 \hat{f}$. -/
theorem mixedPoisson_reduces_to_hodgeLaplacian
    {ι X V : Type*} [Fintype ι] [LinearOrder ι] [AddCommGroup V] [Module ℝ V]
    (ip0 : (X → ℝ) →ₗ[ℝ] (X → ℝ) →ₗ[ℝ] ℝ) (ip1 : (X → V) →ₗ[ℝ] (X → V) →ₗ[ℝ] ℝ)
    (hsymm0 : ∀ a b, ip0 a b = ip0 b a) (hsymm1 : ∀ a b, ip1 a b = ip1 b a)
    {lam : ι → X → ℝ} {grad : ι → X → V}
    (hPOU : IsPartitionOfUnityOn Set.univ lam) (hGrad : HasZeroGradSum Set.univ grad)
    {uHat fHat : ι → ℝ} {JHat : OrientedPair ι → ℝ}
    (hFlux : ∀ vHat : OrientedPair ι → ℝ,
      ip1 (expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2) JHat)
          (expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2) vHat) +
        ip1 (expandGradW0 grad uHat)
          (expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2) vHat) = 0)
    (hDiv : ∀ qHat : ι → ℝ,
      ip1 (expandW1 (fun e : OrientedPair ι ↦ whitneyGen1 lam grad e.1.1 e.1.2) JHat)
          (expandGradW0 grad qHat) = -ip0 (expandW0 lam fHat) (expandW0 lam qHat)) :
    let psi1 : OrientedPair ι → (X → V) := fun e ↦ whitneyGen1 lam grad e.1.1 e.1.2
    let delta : Matrix (OrientedPair ι) ι ℝ := orientedGraphGradMat Subtype.val
    hodgeLaplacian0 delta (massMatrix1 ip1 psi1) *ᵥ uHat = massMatrix0 ip0 lam *ᵥ fHat := by
  intro psi1 delta
  have hFluxVec : massMatrix1 ip1 psi1 *ᵥ JHat + massMatrix1 ip1 psi1 *ᵥ (delta *ᵥ uHat) = 0 := by
    ext e
    have hv := hFlux (Pi.single e 1)
    rw [hsymm1 (expandGradW0 grad uHat),
      whitney_first_bilinear_identity ip1 hPOU hGrad (Pi.single e 1) uHat,
      hsymm1 (expandW1 psi1 JHat),
      ip1_expandW1_eq_dotProduct ip1 psi1 (Pi.single e 1) JHat, ← dotProduct_add] at hv
    simpa using hv
  have hM1J : massMatrix1 ip1 psi1 *ᵥ JHat = -(massMatrix1 ip1 psi1 *ᵥ (delta *ᵥ uHat)) :=
    eq_neg_of_add_eq_zero_left hFluxVec
  ext i
  have hq := hDiv (Pi.single i 1)
  rw [whitney_second_bilinear_identity ip1 hsymm1 hPOU hGrad JHat (Pi.single i 1),
    ip0_expandW0_eq_dotProduct ip0 hsymm0 lam fHat (Pi.single i 1),
    hM1J, Matrix.mulVec_neg, dotProduct_neg] at hq
  rw [hodgeLaplacian0_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact neg_injective (by simpa using hq)

private lemma dotProduct_hodgeLaplacian0_mulVec {ι E : Type*} [Fintype ι] [Fintype E]
    (delta : Matrix E ι ℝ) (M1 : Matrix E E ℝ) (u : ι → ℝ) :
    u ⬝ᵥ (hodgeLaplacian0 delta M1 *ᵥ u) = (delta *ᵥ u) ⬝ᵥ (M1 *ᵥ (delta *ᵥ u)) := by
  rw [hodgeLaplacian0_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Symmetry of the discrete Hodge 0-Laplacian $\mathbf{L} = \delta^\top \mathbf{M}_1 \delta$
whenever $\mathbf{M}_1$ is symmetric. -/
theorem isSymm_hodgeLaplacian0 {ι E : Type*} [Fintype E]
    (delta : Matrix E ι ℝ) {M1 : Matrix E E ℝ} (hM1 : M1.IsSymm) :
    (hodgeLaplacian0 delta M1).IsSymm := by
  rw [hodgeLaplacian0_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hM1.eq, Matrix.mul_assoc]

/-- Positive semidefiniteness of the discrete Hodge 0-Laplacian
$\mathbf{L} = \delta^\top \mathbf{M}_1 \delta$ whenever $\mathbf{M}_1$ is positive semidefinite
(`overview.tex` Remark, line 174). -/
theorem posSemidef_hodgeLaplacian0 {ι E : Type*} [Finite ι] [Fintype E]
    (delta : Matrix E ι ℝ) {M1 : Matrix E E ℝ} (hM1 : M1.PosSemidef) :
    (hodgeLaplacian0 delta M1).PosSemidef := by
  cases nonempty_fintype ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_hodgeLaplacian0 delta (Matrix.isHermitian_iff_isSymm.mp hM1.isHermitian)), fun u ↦ ?_⟩
  rw [star_trivial, dotProduct_hodgeLaplacian0_mulVec]
  simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM1).2 (delta *ᵥ u)

/-- Constant vectors always lie in the null-space of
$\mathbf{L} = \delta_E^\top \mathbf{M}_1 \delta_E$ (`overview.tex` lines 168 & 174). -/
theorem hodgeLaplacian0_oriented_mulVec_const {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype E] (endpoints : E → ι × ι) (M1 : Matrix E E ℝ) (c : ℝ) :
    hodgeLaplacian0 (orientedGraphGradMat endpoints) M1 *ᵥ Function.const ι c = 0 := by
  rw [hodgeLaplacian0_def, ← Matrix.mulVec_mulVec, orientedGraphGradMat_mulVec_const,
    Matrix.mulVec_zero]

/-- On any nonempty vertex set, the discrete Hodge 0-Laplacian with homogeneous Neumann boundary
conditions has non-trivial constant kernel and is therefore never positive definite
(`README.md#formalization-notes`,
`overview.tex` lines 168 & 174). -/
theorem not_posDef_hodgeLaplacian0_oriented {ι E : Type*} [Finite ι] [DecidableEq ι]
    [Nonempty ι] [Fintype E] (endpoints : E → ι × ι) (M1 : Matrix E E ℝ) :
    ¬ (hodgeLaplacian0 (orientedGraphGradMat endpoints) M1).PosDef := by
  cases nonempty_fintype ι
  intro hPD
  have hone_ne : (1 : ι → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; intro h0; exact one_ne_zero (congrFun h0 i₀)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hone_ne
  have hzero : hodgeLaplacian0 (orientedGraphGradMat endpoints) M1 *ᵥ (1 : ι → ℝ) = 0 :=
    hodgeLaplacian0_oriented_mulVec_const endpoints M1 1
  rw [hzero, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- When $\mathbf{M}_1$ is positive definite, $\ker(\delta^\top \mathbf{M}_1 \delta) =
\ker(\delta)$. -/
theorem ker_hodgeLaplacian0_iff {ι E : Type*} [Fintype ι] [Fintype E]
    (delta : Matrix E ι ℝ) {M1 : Matrix E E ℝ} (hM1 : M1.PosDef) (u : ι → ℝ) :
    hodgeLaplacian0 delta M1 *ᵥ u = 0 ↔ delta *ᵥ u = 0 := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ by
    rw [hodgeLaplacian0_def, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]⟩
  by_contra hne
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM1).2 hne
  rw [star_trivial, ← dotProduct_hodgeLaplacian0_mulVec, hu, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- On any connected graph $G$ whose edges are represented (in either orientation) by `endpoints`,
$\ker(\delta_E)$ consists precisely of constant node vectors (`overview.tex` line 171). -/
theorem ker_orientedGraphGradMat_of_connected {ι E : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph ι} (hconn : G.Connected) (endpoints : E → ι × ι)
    (hcov : ∀ ⦃a b : ι⦄, G.Adj a b → (∃ e, endpoints e = (a, b)) ∨ (∃ e, endpoints e = (b, a)))
    (u : ι → ℝ) :
    orientedGraphGradMat endpoints *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j := by
  refine ⟨fun hu i j ↦ ?_, fun hconst ↦ funext fun e ↦ by
    simp [orientedGraphGradMat_mulVec_apply, hconst (endpoints e).2 (endpoints e).1]⟩
  have hadj_eq : ∀ ⦃a b : ι⦄, G.Adj a b → u a = u b := by
    intro a b hab
    rcases hcov hab with ⟨e, he⟩ | ⟨e, he⟩ <;>
      { have h0 := congrFun hu e; simp [orientedGraphGradMat_mulVec_apply, he] at h0; linarith }
  obtain ⟨w⟩ := hconn i j
  induction w with
  | nil => rfl
  | cons h _ ih => exact (hadj_eq h).trans ih

/-- On `OrientedPair ι`, $\ker(\delta)$ consists precisely of constant node vectors. -/
theorem ker_orientedGraphGradMat_orientedPair {ι : Type*} [Fintype ι] [LinearOrder ι]
    (u : ι → ℝ) :
    orientedGraphGradMat (Subtype.val : OrientedPair ι → ι × ι) *ᵥ u = 0 ↔
      ∀ i j : ι, u i = u j := by
  refine ⟨fun hu i j ↦ ?_, fun hconst ↦ funext fun e ↦ by
    simp [orientedGraphGradMat_mulVec_apply, hconst e.1.2 e.1.1]⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have h0 := congrFun hu ⟨(i, j), hij⟩; simp [orientedGraphGradMat_mulVec_apply] at h0; linarith
  · rfl
  · have h0 := congrFun hu ⟨(j, i), hji⟩; simp [orientedGraphGradMat_mulVec_apply] at h0; linarith

private lemma range_toEuclideanLin_eq_ker_orthogonal {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℝ} (hSymm : L.IsSymm) :
    LinearMap.range L.toEuclideanLin = (LinearMap.ker L.toEuclideanLin)ᗮ := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨u, rfl⟩ w hw
    rw [LinearMap.mem_ker] at hw
    rw [inner_symm_toEuclideanLin_comm_aux hSymm, hw, inner_zero_left]
  · have h1 := LinearMap.finrank_range_add_finrank_ker L.toEuclideanLin
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker L.toEuclideanLin)
    omega

/-- Solvability of the discrete Hodge 0-Laplacian $\mathbf{L}\hat{u} = r$ holds if and only if the
discrete compatibility condition $\mathbf{1}^\top r = 0$ holds (`overview.tex` line 167,
repaired). -/
theorem hodgeLaplacian0_solvable_iff {ι E : Type*} [Fintype ι] [Nonempty ι]
    [Fintype E] {delta : Matrix E ι ℝ} {M1 : Matrix E E ℝ} (hM1 : M1.PosDef)
    (hker : ∀ u : ι → ℝ, delta *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j) (rhs : ι → ℝ) :
    (∃ u : ι → ℝ, hodgeLaplacian0 delta M1 *ᵥ u = rhs) ↔ (1 : ι → ℝ) ⬝ᵥ rhs = 0 := by
  classical
  let L := hodgeLaplacian0 delta M1
  have hLSymm : L.IsSymm :=
    isSymm_hodgeLaplacian0 delta (Matrix.isHermitian_iff_isSymm.mp hM1.isHermitian)
  have hrange := range_toEuclideanLin_eq_ker_orthogonal hLSymm
  constructor
  · rintro ⟨u, rfl⟩
    have hone_ker : L *ᵥ (1 : ι → ℝ) = 0 :=
      (ker_hodgeLaplacian0_iff delta hM1 1).mpr ((hker 1).mpr fun _ _ ↦ rfl)
    rw [dotProduct_symm_mulVec_comm hLSymm, hone_ker, zero_dotProduct]
  · intro hrhs
    let rE : EuclideanSpace ℝ ι := WithLp.toLp 2 rhs
    have hrE : rE ∈ (LinearMap.ker L.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hLw : L *ᵥ w.ofLp = 0 := funext fun i ↦ by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrFun (congrArg WithLp.ofLp (LinearMap.mem_ker.mp hw)) i
      have hconst := (hker w.ofLp).mp ((ker_hodgeLaplacian0_iff delta hM1 w.ofLp).mp hLw)
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hw_eq : w.ofLp = w.ofLp i₀ • (1 : ι → ℝ) := funext fun j ↦ by simp [hconst j i₀]
      have hinner : ⟪w, rE⟫_ℝ = w.ofLp ⬝ᵥ rhs := by
        simpa [rE, Matrix.toEuclideanLin] using inner_toEuclideanLin_eq_dot_aux 1 w rE
      rw [hinner, hw_eq, smul_dotProduct, hrhs, smul_zero]
    rw [← hrange] at hrE
    obtain ⟨uE, huE⟩ := hrE
    exact ⟨uE.ofLp, funext fun i ↦ by
      change (L *ᵥ uE.ofLp) i = rhs i
      simpa [rE, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrFun (congrArg WithLp.ofLp huE) i⟩

/-- Any two solutions of $\mathbf{L}\hat{u} = r$ differ by a constant vector (`overview.tex`
line 168). -/
theorem hodgeLaplacian0_sub_eq_const_of_eq {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    {delta : Matrix E ι ℝ} {M1 : Matrix E E ℝ} (hM1 : M1.PosDef)
    (hker : ∀ u : ι → ℝ, delta *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j) {u₁ u₂ rhs : ι → ℝ}
    (hu₁ : hodgeLaplacian0 delta M1 *ᵥ u₁ = rhs) (hu₂ : hodgeLaplacian0 delta M1 *ᵥ u₂ = rhs) :
    ∃ c : ℝ, u₁ - u₂ = Function.const ι c := by
  have hsub : hodgeLaplacian0 delta M1 *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu₁, hu₂, sub_self]
  have hconst := (hker (u₁ - u₂)).mp ((ker_hodgeLaplacian0_iff delta hM1 (u₁ - u₂)).mp hsub)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨(u₁ - u₂) i₀, funext fun j ↦ hconst j i₀⟩

/-- Under Neumann compatibility $\mathbf{1}^\top \mathbf{M}_0 \hat{f} = 0$, $\mathbf{L}\hat{u} =
\mathbf{M}_0 \hat{f}$ admits a unique $\mathbf{M}_0$-zero-mean solution (`overview.tex`
lines 167–168, repaired). -/
theorem hodgeLaplacian0_existsUnique_zeroMean_solution
    {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    {delta : Matrix E ι ℝ} {M1 : Matrix E E ℝ} {M0 : Matrix ι ι ℝ}
    (hM1 : M1.PosDef) (hM0 : M0.PosDef)
    (hker : ∀ u : ι → ℝ, delta *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j)
    {fHat : ι → ℝ} (hcompat : (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ fHat) = 0) :
    ∃! u : ι → ℝ,
      hodgeLaplacian0 delta M1 *ᵥ u = M0 *ᵥ fHat ∧ (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u) = 0 := by
  obtain ⟨u₀, hu₀⟩ := (hodgeLaplacian0_solvable_iff hM1 hker (M0 *ᵥ fHat)).mpr hcompat
  have hone_ne : (1 : ι → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; intro h0; exact one_ne_zero (congrFun h0 i₀)
  have hvol_pos : 0 < (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (1 : ι → ℝ)) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM0).2 hone_ne
  let c₀ : ℝ := ((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u₀)) / ((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (1 : ι → ℝ)))
  let uStar : ι → ℝ := u₀ - c₀ • (1 : ι → ℝ)
  have hL1 : hodgeLaplacian0 delta M1 *ᵥ (1 : ι → ℝ) = 0 :=
    (ker_hodgeLaplacian0_iff delta hM1 1).mpr ((hker 1).mpr fun _ _ ↦ rfl)
  have huStar_eq : hodgeLaplacian0 delta M1 *ᵥ uStar = M0 *ᵥ fHat := by
    rw [show uStar = u₀ - c₀ • (1 : ι → ℝ) from rfl, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hL1, smul_zero, sub_zero, hu₀]
  have huStar_mean : (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ uStar) = 0 := by
    simp only [uStar, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, c₀]
    rw [div_mul_cancel₀ _ hvol_pos.ne', sub_self]
  refine ⟨uStar, ⟨huStar_eq, huStar_mean⟩, fun y ⟨hy_eq, hy_mean⟩ ↦ ?_⟩
  obtain ⟨d, hd⟩ := hodgeLaplacian0_sub_eq_const_of_eq hM1 hker hy_eq huStar_eq
  have hd_smul : y - uStar = d • (1 : ι → ℝ) := funext fun i ↦ by
    simpa [Function.const_apply] using congrFun hd i
  have hd_zero : d * ((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (1 : ι → ℝ))) = 0 := by
    have hdiff : (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (y - uStar)) = 0 := by
      rw [Matrix.mulVec_sub, dotProduct_sub, hy_mean, huStar_mean, sub_self]
    rwa [hd_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hdiff
  rw [(mul_eq_zero.mp hd_zero).resolve_right hvol_pos.ne', zero_smul] at hd_smul
  exact sub_eq_zero.mp hd_smul

/-- Generalized Poincaré inequality on the $\mathbf{M}_0$-orthogonal complement of constant
vectors (`overview.tex` line 168, repaired): there exists $C_p > 0$ such that
$\hat{u}^\top \mathbf{M}_0 \hat{u} \le C_p \hat{u}^\top \mathbf{L} \hat{u}$ for every $\hat{u}$
satisfying $\mathbf{1}^\top \mathbf{M}_0 \hat{u} = 0$. -/
theorem exists_poincare_constant_hodgeLaplacian0
    {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    {delta : Matrix E ι ℝ} {M1 : Matrix E E ℝ} {M0 : Matrix ι ι ℝ}
    (hM1 : M1.PosDef) (hM0 : M0.PosDef)
    (hker : ∀ u : ι → ℝ, delta *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j) :
    ∃ Cp : ℝ, 0 < Cp ∧
      ∀ u : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u) = 0 →
        u ⬝ᵥ (M0 *ᵥ u) ≤ Cp * (u ⬝ᵥ (hodgeLaplacian0 delta M1 *ᵥ u)) := by
  classical
  let L := hodgeLaplacian0 delta M1
  let S : Set (EuclideanSpace ℝ ι) :=
    Metric.sphere 0 1 ∩ {x : EuclideanSpace ℝ ι | (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ x.ofLp) = 0}
  have hone_ne : (1 : ι → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; intro h0; exact one_ne_zero (congrFun h0 i₀)
  have hvol_pos : 0 < (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (1 : ι → ℝ)) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM0).2 hone_ne
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · let xE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
      have hnorm : ‖xE‖ ≠ 0 := norm_ne_zero_iff.mpr fun h ↦ hu0 (congrArg WithLp.ofLp h)
      have hyS : ‖xE‖⁻¹ • xE ∈ S := ⟨by simp [norm_smul, inv_mul_cancel₀ hnorm], by
        change (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (‖xE‖⁻¹ • u)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]⟩
      rw [hS_empty] at hyS; exact False.elim hyS
  · have hClosed : IsClosed {x : EuclideanSpace ℝ ι | (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ x.ofLp) = 0} := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ x.ofLp)) := by
        have hlin : (fun x : EuclideanSpace ℝ ι ↦ (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ x.ofLp)) =
            fun x ↦ ⟪WithLp.toLp 2 (1 : ι → ℝ), M0.toEuclideanLin x⟫_ℝ :=
          funext fun x ↦ (inner_toEuclideanLin_eq_dot_aux M0 (WithLp.toLp 2 1) x).symm
        rw [hlin]
        exact continuous_const.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) M0).continuous
      exact isClosed_eq hcont continuous_const
    let qL : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪x, L.toEuclideanLin x⟫_ℝ
    have hqL_cont : ContinuousOn qL S :=
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) L).continuous).continuousOn
    obtain ⟨x₀, hx₀S, hx₀Min⟩ :=
      ((isCompact_sphere 0 1).inter_right hClosed).exists_isMinOn hS_ne hqL_cont
    have hx₀_pos : 0 < qL x₀ := by
      have hpsd : L.PosSemidef := posSemidef_hodgeLaplacian0 delta hM1.posSemidef
      have hdot : qL x₀ = x₀.ofLp ⬝ᵥ (L *ᵥ x₀.ofLp) := inner_toEuclideanLin_eq_dot_aux L x₀ x₀
      have hnonneg : 0 ≤ qL x₀ := by
        rw [hdot]; have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 x₀.ofLp
        rwa [star_trivial] at h0
      refine lt_of_le_of_ne hnonneg fun hzero ↦ ?_
      have hdot0 : x₀.ofLp ⬝ᵥ (L *ᵥ x₀.ofLp) = 0 := by linarith
      have hdelta0 : delta *ᵥ x₀.ofLp = 0 := by
        by_contra hne
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM1).2 hne
        rw [star_trivial, ← dotProduct_hodgeLaplacian0_mulVec, hdot0] at hpos
        exact lt_irrefl 0 hpos
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hconst := (hker x₀.ofLp).mp hdelta0
      have hx₀_smul : x₀.ofLp = x₀.ofLp i₀ • (1 : ι → ℝ) := funext fun j ↦ by simp [hconst j i₀]
      have hmean0 := hx₀S.2; dsimp at hmean0
      rw [hx₀_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hmean0
      rw [(mul_eq_zero.mp hmean0).resolve_right hvol_pos.ne', zero_smul] at hx₀_smul
      have hx₀0 : x₀ = 0 := WithLp.ofLp_injective 2 hx₀_smul
      have hnorm1 : ‖x₀‖ = 1 := by simpa using hx₀S.1
      simp [hx₀0] at hnorm1
    refine ⟨(‖M0‖ + 1) / qL x₀, div_pos (by linarith [norm_nonneg M0]) hx₀_pos, fun u hu ↦ ?_⟩
    by_cases hu0 : u = 0
    · simp [hu0]
    · let uE : EuclideanSpace ℝ ι := WithLp.toLp 2 u
      have hnorm_pos : 0 < ‖uE‖ := norm_pos_iff.mpr fun h ↦ hu0 (congrArg WithLp.ofLp h)
      have hyS : ‖uE‖⁻¹ • uE ∈ S := ⟨by simp [norm_smul, inv_mul_cancel₀ hnorm_pos.ne'], by
        change (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (‖uE‖⁻¹ • u)) = 0
        rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]⟩
      have hqLy : qL (‖uE‖⁻¹ • uE) = ‖uE‖⁻¹ ^ 2 * (u ⬝ᵥ (L *ᵥ u)) := by
        simp only [qL, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        rw [inner_toEuclideanLin_eq_dot_aux L uE uE]; ring
      have hL_lower : qL x₀ * ‖uE‖ ^ 2 ≤ u ⬝ᵥ (L *ᵥ u) := by
        have hmin : qL x₀ ≤ qL (‖uE‖⁻¹ • uE) := hx₀Min hyS
        have hmul := mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖uE‖)
        rwa [hqLy, show ‖uE‖⁻¹ ^ 2 * (u ⬝ᵥ (L *ᵥ u)) * ‖uE‖ ^ 2 = u ⬝ᵥ (L *ᵥ u) by
          field_simp [hnorm_pos.ne']] at hmul
      have hM0_upper : u ⬝ᵥ (M0 *ᵥ u) ≤ (‖M0‖ + 1) * ‖uE‖ ^ 2 := by
        rw [← inner_toEuclideanLin_eq_dot_aux M0 uE uE]
        calc ⟪uE, M0.toEuclideanLin uE⟫_ℝ
            ≤ ‖uE‖ * ‖M0.toEuclideanLin uE‖ := real_inner_le_norm uE _
          _ ≤ ‖uE‖ * (‖M0‖ * ‖uE‖) :=
              mul_le_mul_of_nonneg_left (norm_toEuclideanLin_apply_le M0 uE) hnorm_pos.le
          _ ≤ (‖M0‖ + 1) * ‖uE‖ ^ 2 := by nlinarith [sq_nonneg ‖uE‖]
      calc u ⬝ᵥ (M0 *ᵥ u)
          ≤ (‖M0‖ + 1) * ‖uE‖ ^ 2 := hM0_upper
        _ = ((‖M0‖ + 1) / qL x₀) * (qL x₀ * ‖uE‖ ^ 2) := by field_simp [hx₀_pos.ne']
        _ ≤ ((‖M0‖ + 1) / qL x₀) * (u ⬝ᵥ (L *ᵥ u)) :=
            mul_le_mul_of_nonneg_left hL_lower
              (div_nonneg (by linarith [norm_nonneg M0]) hx₀_pos.le)

/-- Moore–Penrose pseudoinverse Loewner and operator-norm bounds (`overview.tex` Remark,
line 174): for any symmetric positive semidefinite matrix $\mathbf{A}$ satisfying the Poincaré
inequality $\|x\|_2^2 \le C_p \langle x, \mathbf{A}x \rangle$ on $\mathrm{range}(\mathbf{A})$
with $C_p \ge 0$, the spectral Moore–Penrose pseudoinverse satisfies
$\mathbf{A}^\dagger \le C_p \mathbf{P}_{\mathrm{range}(\mathbf{A})} \le C_p I$ and
$\|\mathbf{A}^\dagger\|_2 \le C_p$. -/
theorem hermitianPseudoInverse_le_of_poincare_on_range {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) {Cp : ℝ} (hCp : 0 ≤ Cp)
    (hP : ∀ x ∈ LinearMap.range A.toEuclideanLin, ‖x‖ ^ 2 ≤ Cp * ⟪x, A.toEuclideanLin x⟫_ℝ) :
    A.hermitianPseudoInverse ≤ Cp • A.hermitianRangeProj ∧
      A.hermitianPseudoInverse ≤ Cp • (1 : Matrix n n ℝ) ∧
      ‖A.hermitianPseudoInverse‖ ≤ Cp := by
  let Adag := A.hermitianPseudoInverse
  let P := A.hermitianRangeProj
  have hAdagPSD : Adag.PosSemidef := Matrix.posSemidef_hermitianPseudoInverse hA
  have hAdagSymm : Adag.IsSymm := Matrix.isHermitian_iff_isSymm.mp hAdagPSD.isHermitian
  have hPSymm : P.IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_hermitianRangeProj A)
  have hPidem : P * P = P := Matrix.hermitianRangeProj_mul_self A
  have hPAdag : P * Adag = Adag := by
    dsimp [P, Adag]
    rw [Matrix.hermitianRangeProj_def, (Matrix.commute_hermitianPseudoInverse A).eq,
      Matrix.hermitianPseudoInverse_mul_self_mul]
  have hPy_sq : ∀ y : EuclideanSpace ℝ n, ‖P.toEuclideanLin y‖ ^ 2 = ⟪y, P.toEuclideanLin y⟫_ℝ :=
    fun y ↦ by rw [← real_inner_self_eq_norm_sq, ← inner_symm_toEuclideanLin_comm_aux hPSymm,
      ← toEuclideanLin_mul_apply, hPidem]
  have hquad_bound : ∀ y : EuclideanSpace ℝ n,
      ⟪y, Adag.toEuclideanLin y⟫_ℝ ≤ Cp * ‖P.toEuclideanLin y‖ ^ 2 ∧
        ‖Adag.toEuclideanLin y‖ ≤ Cp * ‖y‖ := by
    intro y
    let x := Adag.toEuclideanLin y
    have hPx : P.toEuclideanLin x = x := by dsimp [x]; rw [← toEuclideanLin_mul_apply, hPAdag]
    have hx_range : x ∈ LinearMap.range A.toEuclideanLin :=
      (Matrix.toEuclideanLin_hermitianRangeProj_apply_eq_self_iff hA.isHermitian x).mp hPx
    have hxAx : ⟪x, A.toEuclideanLin x⟫_ℝ = ⟪y, Adag.toEuclideanLin y⟫_ℝ := by
      change ⟪Adag.toEuclideanLin y, A.toEuclideanLin (Adag.toEuclideanLin y)⟫_ℝ = _
      rw [← inner_symm_toEuclideanLin_comm_aux hAdagSymm y _,
        ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply]
      have hmul : Adag * A * Adag = Adag := Matrix.hermitianPseudoInverse_mul_self_mul A
      rw [hmul]
    have hyPy : ⟪y, Adag.toEuclideanLin y⟫_ℝ = ⟪P.toEuclideanLin y, x⟫_ℝ := by
      calc ⟪y, Adag.toEuclideanLin y⟫_ℝ = ⟪y, P.toEuclideanLin x⟫_ℝ := by rw [hPx]
        _ = ⟪P.toEuclideanLin y, x⟫_ℝ := inner_symm_toEuclideanLin_comm_aux hPSymm y x
    have hnorm_x_sq : ‖x‖ ^ 2 ≤ Cp * ⟪y, Adag.toEuclideanLin y⟫_ℝ := by
      rw [← hxAx]; exact hP x hx_range
    have hnonneg : 0 ≤ ⟪y, Adag.toEuclideanLin y⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_dot_aux]
      have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hAdagPSD).2 y.ofLp
      rwa [star_trivial] at h0
    have hcsP : ⟪y, Adag.toEuclideanLin y⟫_ℝ ≤ ‖P.toEuclideanLin y‖ * ‖x‖ := by
      rw [hyPy]; exact real_inner_le_norm _ _
    have hPy_le : ‖P.toEuclideanLin y‖ ≤ ‖y‖ := by
      have hle : ‖P.toEuclideanLin y‖ ^ 2 ≤ ‖y‖ * ‖P.toEuclideanLin y‖ := by
        rw [hPy_sq y]; exact real_inner_le_norm y _
      by_cases h0 : ‖P.toEuclideanLin y‖ = 0
      · rw [h0]; exact norm_nonneg y
      · exact le_of_mul_le_mul_right (by simpa [sq] using hle)
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    constructor
    · by_cases h0 : ⟪y, Adag.toEuclideanLin y⟫_ℝ = 0
      · rw [h0]; exact mul_nonneg hCp (sq_nonneg _)
      · have hpos : 0 < ⟪y, Adag.toEuclideanLin y⟫_ℝ := lt_of_le_of_ne hnonneg (Ne.symm h0)
        have hsq : ⟪y, Adag.toEuclideanLin y⟫_ℝ ^ 2 ≤
            (Cp * ‖P.toEuclideanLin y‖ ^ 2) * ⟪y, Adag.toEuclideanLin y⟫_ℝ := by
          calc ⟪y, Adag.toEuclideanLin y⟫_ℝ ^ 2
              ≤ (‖P.toEuclideanLin y‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hnonneg hcsP 2
            _ = ‖P.toEuclideanLin y‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
            _ ≤ ‖P.toEuclideanLin y‖ ^ 2 * (Cp * ⟪y, Adag.toEuclideanLin y⟫_ℝ) :=
                mul_le_mul_of_nonneg_left hnorm_x_sq (sq_nonneg _)
            _ = (Cp * ‖P.toEuclideanLin y‖ ^ 2) * ⟪y, Adag.toEuclideanLin y⟫_ℝ := by ring
        exact le_of_mul_le_mul_right (by simpa [sq] using hsq) hpos
    · by_cases hx0 : ‖x‖ = 0
      · rw [hx0]; exact mul_nonneg hCp (norm_nonneg y)
      · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
        have h1 : ‖x‖ ^ 2 ≤ (Cp * ‖y‖) * ‖x‖ := by
          calc ‖x‖ ^ 2
              ≤ Cp * ⟪y, Adag.toEuclideanLin y⟫_ℝ := hnorm_x_sq
            _ ≤ Cp * (‖P.toEuclideanLin y‖ * ‖x‖) := mul_le_mul_of_nonneg_left hcsP hCp
            _ ≤ Cp * (‖y‖ * ‖x‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hPy_le hxpos.le) hCp
            _ = (Cp * ‖y‖) * ‖x‖ := by ring
        exact le_of_mul_le_mul_right (by simpa [sq] using h1) hxpos
  have hle_P : Adag ≤ Cp • P := by
    rw [le_iff_forall_inner_toEuclideanLin_le_aux hAdagPSD.isHermitian
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul, hPSymm.eq])]
    intro y; rw [map_smul, LinearMap.smul_apply, inner_smul_right, ← hPy_sq y]
    exact (hquad_bound y).1
  have hle_one : Adag ≤ Cp • (1 : Matrix n n ℝ) := by
    rw [le_iff_forall_inner_toEuclideanLin_le_aux hAdagPSD.isHermitian
      (by rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_smul,
        Matrix.transpose_one])]
    intro y
    have h1 : ⟪y, (Cp • (1 : Matrix n n ℝ)).toEuclideanLin y⟫_ℝ = Cp * ‖y‖ ^ 2 := by
      rw [map_smul, LinearMap.smul_apply, inner_smul_right]; simp [Matrix.toEuclideanLin]
    rw [h1]
    calc ⟪y, Adag.toEuclideanLin y⟫_ℝ
        ≤ ‖y‖ * ‖Adag.toEuclideanLin y‖ := real_inner_le_norm y _
      _ ≤ ‖y‖ * (Cp * ‖y‖) := mul_le_mul_of_nonneg_left (hquad_bound y).2 (norm_nonneg y)
      _ = Cp * ‖y‖ ^ 2 := by ring
  exact ⟨hle_P, hle_one, l2_opNorm_le_of_bound Adag hCp fun y ↦ (hquad_bound y).2⟩

/-- Rank-1 $\mathbf{M}_0$-mean projection matrix $(\mathbf{M}_0 \mathbf{1})(\mathbf{M}_0
\mathbf{1})^\top$ used to stabilize the constant null-space of `hodgeLaplacian0` (`overview.tex`
Remark, line 175). -/
def meanStabilizer {ι : Type*} [Fintype ι] (M0 : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ (M0 *ᵥ (1 : ι → ℝ)) i * (M0 *ᵥ (1 : ι → ℝ)) j

@[simp, grind =]
lemma meanStabilizer_apply {ι : Type*} [Fintype ι] (M0 : Matrix ι ι ℝ) (i j : ι) :
    meanStabilizer M0 i j = (M0 *ᵥ (1 : ι → ℝ)) i * (M0 *ᵥ (1 : ι → ℝ)) j := by
  rw [meanStabilizer, Matrix.of_apply]

/-- Adding $\alpha \mathbf{M}_0$ ($\alpha > 0$) to a positive semidefinite matrix $\mathbf{L}$
produces a symmetric positive definite matrix satisfying `IsPoincareCoercive`
(`overview.tex` line 175). -/
theorem posDef_and_poincare_add_smul_mass {n : Type*} [Fintype n] [DecidableEq n]
    {L M0 : Matrix n n ℝ} (hL : L.PosSemidef) (hM0 : M0.PosDef)
    {α Cm : ℝ} (hα : 0 < α) (hCm : 0 < Cm) (hPM0 : IsPoincareCoercive M0 Cm) :
    (L + α • M0).PosDef ∧ IsPoincareCoercive (L + α • M0) (Cm / α) := by
  have hαM0 : (α • M0).PosDef := Matrix.PosDef.smul hM0 hα
  have hPD : (L + α • M0).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hL.isHermitian.add hαM0.isHermitian, fun {x} hx ↦ ?_⟩
    rw [Matrix.add_mulVec, dotProduct_add]
    linarith [(Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).2 x,
      (Matrix.posDef_iff_dotProduct_mulVec.mp hαM0).2 hx]
  refine ⟨hPD, isPoincareCoercive_iff.mpr fun x ↦ ?_⟩
  have h0 : 0 ≤ ⟪x, L.toEuclideanLin x⟫_ℝ := by
    rw [inner_toEuclideanLin_eq_dot_aux]
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).2 x.ofLp
    rwa [star_trivial] at h1
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right]
  calc ‖x‖ ^ 2
      ≤ Cm * ⟪x, M0.toEuclideanLin x⟫_ℝ := isPoincareCoercive_iff.mp hPM0 x
    _ = (Cm / α) * (α * ⟪x, M0.toEuclideanLin x⟫_ℝ) := by field_simp [hα.ne']
    _ ≤ (Cm / α) * (⟪x, L.toEuclideanLin x⟫_ℝ + α * ⟪x, M0.toEuclideanLin x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hCm.le hα.le)

/-- Rank-1 mean-nullspace stabilization (`overview.tex` line 175): adding
$\alpha (\mathbf{M}_0 \mathbf{1})(\mathbf{M}_0 \mathbf{1})^\top$ ($\alpha > 0$) to
`hodgeLaplacian0` yields a strictly positive definite operator while leaving its action unchanged
on $\mathbf{M}_0$-zero-mean vectors. -/
theorem posDef_hodgeLaplacian0_add_meanStabilizer
    {ι E : Type*} [Fintype ι] [Nonempty ι] [Fintype E]
    {delta : Matrix E ι ℝ} {M1 : Matrix E E ℝ} {M0 : Matrix ι ι ℝ}
    (hM1 : M1.PosDef) (hM0 : M0.PosDef)
    (hker : ∀ u : ι → ℝ, delta *ᵥ u = 0 ↔ ∀ i j : ι, u i = u j) {α : ℝ} (hα : 0 < α) :
    (hodgeLaplacian0 delta M1 + α • meanStabilizer M0).PosDef ∧
      ∀ u : ι → ℝ, (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u) = 0 →
        (hodgeLaplacian0 delta M1 + α • meanStabilizer M0) *ᵥ u =
          hodgeLaplacian0 delta M1 *ᵥ u := by
  let L := hodgeLaplacian0 delta M1
  have hM0Symm : M0.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM0.isHermitian
  have hStabSymm : (meanStabilizer M0).IsSymm := by ext i j; simp [meanStabilizer_apply, mul_comm]
  have hLPSD : L.PosSemidef := posSemidef_hodgeLaplacian0 delta hM1.posSemidef
  have hdot_symm : ∀ u : ι → ℝ, (M0 *ᵥ (1 : ι → ℝ)) ⬝ᵥ u = (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u) :=
    fun u ↦ (dotProduct_symm_mulVec_comm hM0Symm 1 u).symm
  have hmul : ∀ u : ι → ℝ,
      meanStabilizer M0 *ᵥ u = ((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u)) • (M0 *ᵥ (1 : ι → ℝ)) := by
    intro u; ext i
    rw [← hdot_symm u, Matrix.mulVec, dotProduct, Pi.smul_apply, dotProduct, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [meanStabilizer_apply]; ring
  have hone_ne : (1 : ι → ℝ) ≠ 0 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; intro h0; exact one_ne_zero (congrFun h0 i₀)
  have hvol_pos : 0 < (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ (1 : ι → ℝ)) := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM0).2 hone_ne
  refine ⟨?_, fun u hu ↦ by simp [Matrix.add_mulVec, Matrix.smul_mulVec, hmul u, hu]⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hLPSD.isHermitian.add (Matrix.isHermitian_iff_isSymm.mpr
    (by rw [Matrix.IsSymm, Matrix.transpose_smul, hStabSymm.eq])), fun {u} hu ↦ ?_⟩
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
    hmul u, dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_comm u (M0 *ᵥ 1), hdot_symm u]
  have hLu_nonneg : 0 ≤ u ⬝ᵥ (L *ᵥ u) := by
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hLPSD).2 u; rwa [star_trivial] at h0
  have hsq_nonneg : 0 ≤ α * (((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u)) * ((1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u))) :=
    mul_nonneg hα.le (mul_self_nonneg _)
  refine lt_of_le_of_ne (add_nonneg hLu_nonneg hsq_nonneg) fun hsum0 ↦ ?_
  have hLu0 : u ⬝ᵥ (L *ᵥ u) = 0 := by linarith
  have hmean0 : (1 : ι → ℝ) ⬝ᵥ (M0 *ᵥ u) = 0 := mul_self_eq_zero.mp (by nlinarith)
  have hdelta0 : delta *ᵥ u = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hM1).2 hne
    rw [star_trivial, ← dotProduct_hodgeLaplacian0_mulVec, hLu0] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hconst := (hker u).mp hdelta0
  have hu_smul : u = u i₀ • (1 : ι → ℝ) := funext fun j ↦ by simp [hconst j i₀]
  rw [hu_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul] at hmean0
  rw [(mul_eq_zero.mp hmean0).resolve_right hvol_pos.ne', zero_smul] at hu_smul
  exact hu hu_smul

end DiscreteHodgeLaplacian

/-! ### 4. Unit-Interval $P_1$/Whitney Counterexamples and Non-Vacuity Witnesses (`[0, 1]`) -/

section UnitIntervalWitnesses

/-- Standard $P_1$ partition-of-unity basis $\lambda_0(x) = 1 - x$, $\lambda_1(x) = x$ on
$[0, 1]$. -/
def unitIntervalP1Lam (i : Fin 2) (x : ℝ) : ℝ :=
  Fin.cases (1 - x) (fun _ ↦ x) i

/-- Constant spatial derivatives $\lambda_0'(x) = -1$, $\lambda_1'(x) = 1$ of
`unitIntervalP1Lam`. -/
def unitIntervalP1Grad (i : Fin 2) (_x : ℝ) : ℝ :=
  Fin.cases (-1) (fun _ ↦ 1) i

@[simp, grind =]
lemma unitIntervalP1Lam_zero (x : ℝ) : unitIntervalP1Lam 0 x = 1 - x := by
  rw [unitIntervalP1Lam]; rfl

@[simp, grind =]
lemma unitIntervalP1Lam_one (x : ℝ) : unitIntervalP1Lam 1 x = x := by
  rw [unitIntervalP1Lam]; rfl

@[simp, grind =]
lemma unitIntervalP1Grad_zero (x : ℝ) : unitIntervalP1Grad 0 x = -1 := by
  rw [unitIntervalP1Grad]; rfl

@[simp, grind =]
lemma unitIntervalP1Grad_one (x : ℝ) : unitIntervalP1Grad 1 x = 1 := by
  rw [unitIntervalP1Grad]; rfl

/-- `unitIntervalP1Lam` forms a partition of unity on $[0, 1]$ with exact derivative
`unitIntervalP1Grad` satisfying `HasZeroGradSum`. -/
theorem isPartitionOfUnityOn_unitIntervalP1 :
    IsPartitionOfUnityOn (Set.Icc (0 : ℝ) 1) unitIntervalP1Lam ∧
      HasZeroGradSum (Set.Icc (0 : ℝ) 1) unitIntervalP1Grad ∧
      ∀ i : Fin 2, ∀ x : ℝ, deriv (unitIntervalP1Lam i) x = unitIntervalP1Grad i x := by
  refine ⟨isPartitionOfUnityOn_iff.mpr ⟨?_, ?_⟩, hasZeroGradSum_iff.mpr ?_, ?_⟩
  · intro i x hx; fin_cases i <;> simp [Set.mem_Icc] at hx ⊢ <;> linarith
  · intro x _; simp [Fin.sum_univ_two]
  · intro x _; simp [Fin.sum_univ_two]
  · intro i x
    fin_cases i
    · change deriv (unitIntervalP1Lam 0) x = unitIntervalP1Grad 0 x
      rw [funext unitIntervalP1Lam_zero, unitIntervalP1Grad_zero]
      exact (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x)).congr_deriv (by ring)).deriv
    · change deriv (unitIntervalP1Lam 1) x = unitIntervalP1Grad 1 x
      rw [funext unitIntervalP1Lam_one, unitIntervalP1Grad_one]
      exact (hasDerivAt_id' x).deriv

/-- Exact $L^2([0, 1])$ 0-form mass matrix $(\mathbf{M}_0)_{ij} = \int_0^1 \lambda_i(x)\lambda_j(x)
\, dx$ of `unitIntervalP1Lam`. -/
def unitIntervalM0 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ x in (0 : ℝ)..1, unitIntervalP1Lam i x * unitIntervalP1Lam j x

lemma unitIntervalM0_apply (i j : Fin 2) :
    unitIntervalM0 i j = ∫ x in (0 : ℝ)..1, unitIntervalP1Lam i x * unitIntervalP1Lam j x := by
  rw [unitIntervalM0, Matrix.of_apply]

/-- Exact $L^2([0, 1])$ 1-form mass matrix on `OrientedPair (Fin 2)`. -/
def unitIntervalM1 : Matrix (OrientedPair (Fin 2)) (OrientedPair (Fin 2)) ℝ :=
  Matrix.of fun e₁ e₂ ↦
    ∫ x in (0 : ℝ)..1,
      whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad e₁.1.1 e₁.1.2 x *
        whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad e₂.1.1 e₂.1.2 x

lemma unitIntervalM1_apply (e₁ e₂ : OrientedPair (Fin 2)) :
    unitIntervalM1 e₁ e₂ =
      ∫ x in (0 : ℝ)..1,
        whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad e₁.1.1 e₁.1.2 x *
          whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad e₂.1.1 e₂.1.2 x := by
  rw [unitIntervalM1, Matrix.of_apply]

/-- Oriented graph gradient matrix $\delta$ on `OrientedPair (Fin 2)`. -/
def unitIntervalDelta : Matrix (OrientedPair (Fin 2)) (Fin 2) ℝ :=
  orientedGraphGradMat (Subtype.val : OrientedPair (Fin 2) → Fin 2 × Fin 2)

lemma unitIntervalDelta_def :
    unitIntervalDelta =
      orientedGraphGradMat (Subtype.val : OrientedPair (Fin 2) → Fin 2 × Fin 2) := by
  rw [unitIntervalDelta]

/-- Discrete Hodge 0-Laplacian $\mathbf{L} = \delta^\top \mathbf{M}_1 \delta$ on $[0, 1]$. -/
def unitIntervalL : Matrix (Fin 2) (Fin 2) ℝ :=
  hodgeLaplacian0 unitIntervalDelta unitIntervalM1

lemma unitIntervalL_def :
    unitIntervalL = hodgeLaplacian0 unitIntervalDelta unitIntervalM1 := by
  rw [unitIntervalL]

private lemma whitneyGen1_unitInterval_01 (x : ℝ) :
    whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 0 1 x = 1 := by
  rw [whitneyGen1_apply, unitIntervalP1Lam_zero, unitIntervalP1Lam_one,
    unitIntervalP1Grad_zero, unitIntervalP1Grad_one, smul_eq_mul, smul_eq_mul]
  ring

private lemma unitIntervalM0_eq :
    unitIntervalM0 = !![(1 / 3 : ℝ), (1 / 6 : ℝ); (1 / 6 : ℝ), (1 / 3 : ℝ)] := by
  have hint00 : (∫ x in (0 : ℝ)..1, (1 - x) * (1 - x)) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y - y ^ 2 + y ^ 3 / 3) ((1 - x) * (1 - x)) x := by
      intro x _
      have h3 := ((hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)).add
        ((hasDerivAt_pow 3 x).div_const 3)
      change HasDerivAt (fun y : ℝ ↦ y - y ^ 2 + y ^ 3 / 3) _ x at h3
      exact h3.congr_deriv (by ring)
    have hcont : Continuous (fun x : ℝ ↦ (1 - x) * (1 - x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    norm_num
  have hint01 : (∫ x in (0 : ℝ)..1, (1 - x) * x) = 1 / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3) ((1 - x) * x) x := by
      intro x _
      have h3 := ((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)
      change HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2 - y ^ 3 / 3) _ x at h3
      exact h3.congr_deriv (by ring)
    have hcont : Continuous (fun x : ℝ ↦ (1 - x) * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    norm_num
  have hint10 : (∫ x in (0 : ℝ)..1, x * (1 - x)) = 1 / 6 := by
    have heq : (fun x : ℝ ↦ x * (1 - x)) = fun x : ℝ ↦ (1 - x) * x := funext fun x ↦ by ring
    rw [heq, hint01]
  have hint11 : (∫ x in (0 : ℝ)..1, x * x) = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (x * x) x := fun x _ ↦
      ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have hcont : Continuous (fun x : ℝ ↦ x * x) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 1)]
    norm_num
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [unitIntervalM0_apply, hint00, hint01, hint10, hint11]

private lemma unitIntervalEdge_unique (e : OrientedPair (Fin 2)) :
    e = ⟨(0, 1), by decide⟩ := by
  rcases e with ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma unitIntervalM1_val (e₁ e₂ : OrientedPair (Fin 2)) :
    unitIntervalM1 e₁ e₂ = 1 := by
  rw [unitIntervalM1_apply, unitIntervalEdge_unique e₁, unitIntervalEdge_unique e₂]
  dsimp
  simp_rw [whitneyGen1_unitInterval_01]
  simp

private lemma unitIntervalL_eq :
    unitIntervalL = !![(1 : ℝ), (-1 : ℝ); (-1 : ℝ), (1 : ℝ)] := by
  let e01 : OrientedPair (Fin 2) := ⟨(0, 1), by decide⟩
  have hsub_univ : (Finset.univ : Finset (OrientedPair (Fin 2))) = {e01} := by
    ext e; simp [e01, unitIntervalEdge_unique e]
  have hd0 : unitIntervalDelta e01 0 = -1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  have hd1 : unitIntervalDelta e01 1 = 1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  ext i j
  rw [unitIntervalL_def, hodgeLaplacian0_def]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, hsub_univ, unitIntervalM1_val, hd0, hd1]

/-- Concrete $L^2([0, 1])$ counterexample witnessing the two sign discrepancies in
`overview.tex` eq. `antisymmflux` (line 124) and the second bilinear identity (line 162) on the
genuine $P_1$/Whitney basis (`README.md#formalization-notes`). -/
theorem unitInterval_antisymmFlux_and_secondIdentity_counterexample :
    let J : ℝ → ℝ := fun _ ↦ 1
    let JHat : OrientedPair (Fin 2) → ℝ := fun _ ↦ 1
    let qHat : Fin 2 → ℝ := ![0, 1]
    let psi1 : OrientedPair (Fin 2) → ℝ → ℝ :=
      fun e ↦ whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad e.1.1 e.1.2
    (∫ x in (0 : ℝ)..1, J x * unitIntervalP1Grad 1 x) = 1 ∧
      (∑ j : Fin 2, ∫ x in (0 : ℝ)..1,
        whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 1 j x * J x) = -1 ∧
      (∫ x in (0 : ℝ)..1, J x * unitIntervalP1Grad 1 x) ≠
        (∑ j : Fin 2, ∫ x in (0 : ℝ)..1,
          whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 1 j x * J x) ∧
      -(∫ x in (0 : ℝ)..1, expandW1 psi1 JHat x * expandGradW0 unitIntervalP1Grad qHat x) = -1 ∧
      qHat ⬝ᵥ (unitIntervalDeltaᵀ *ᵥ (unitIntervalM1 *ᵥ JHat)) = 1 ∧
      -(∫ x in (0 : ℝ)..1, expandW1 psi1 JHat x * expandGradW0 unitIntervalP1Grad qHat x) ≠
        qHat ⬝ᵥ (unitIntervalDeltaᵀ *ᵥ (unitIntervalM1 *ᵥ JHat)) := by
  intro J JHat qHat psi1
  let e01 : OrientedPair (Fin 2) := ⟨(0, 1), by decide⟩
  have h1 : (∫ x in (0 : ℝ)..1, J x * unitIntervalP1Grad 1 x) = 1 := by simp [J]
  have h10 : (fun x : ℝ ↦ whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 1 0 x * J x) =
      fun _ ↦ -1 := funext fun x ↦ by
    rw [whitneyGen1_swap_aux, whitneyGen1_unitInterval_01]; simp [J]
  have h11 : (fun x : ℝ ↦ whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 1 1 x * J x) =
      fun _ ↦ 0 := funext fun x ↦ by simp [whitneyGen1_apply, J]
  have h2 : (∑ j : Fin 2, ∫ x in (0 : ℝ)..1,
      whitneyGen1 unitIntervalP1Lam unitIntervalP1Grad 1 j x * J x) = -1 := by
    rw [Fin.sum_univ_two, h10, h11]; simp
  have hsub_univ : (Finset.univ : Finset (OrientedPair (Fin 2))) = {e01} := by
    ext e; simp [e01, unitIntervalEdge_unique e]
  have hexpJ : expandW1 psi1 JHat = fun _ ↦ 1 := funext fun x ↦ by
    rw [expandW1_def, Finset.sum_apply, hsub_univ, Finset.sum_singleton]
    dsimp [JHat, psi1, e01]
    rw [whitneyGen1_unitInterval_01, one_mul]
  have hexpGrad : expandGradW0 unitIntervalP1Grad qHat = fun _ ↦ 1 := funext fun x ↦ by
    rw [expandGradW0_apply, Fin.sum_univ_two]; simp [qHat]
  have h3 : -(∫ x in (0 : ℝ)..1,
      expandW1 psi1 JHat x * expandGradW0 unitIntervalP1Grad qHat x) = -1 := by
    rw [hexpJ, hexpGrad]; simp
  have hd0 : unitIntervalDelta e01 0 = -1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  have hd1 : unitIntervalDelta e01 1 = 1 := by
    simp [unitIntervalDelta_def, e01, orientedGraphGradMat_apply]
  have h4 : qHat ⬝ᵥ (unitIntervalDeltaᵀ *ᵥ (unitIntervalM1 *ᵥ JHat)) = 1 := by
    simp [qHat, JHat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsub_univ,
      unitIntervalM1_val, hd0, hd1]
  exact ⟨h1, h2, by linarith, h3, h4, by linarith⟩

/-- Concrete $L^2([0, 1])$ counterexample and sharp repair for `overview.tex` lines 167–168
(`README.md#formalization-notes`): `unitIntervalL` is positive semidefinite, is NOT positive
definite, fails the
unrestricted Poincaré inequality on constant vectors, has no solution to $\mathbf{L}\hat{u} =
\mathbf{M}_0 \mathbf{1}$, and satisfies the exact sharp Poincaré identity $\hat{u}^\top
\mathbf{M}_0 \hat{u} = \frac{1}{12} \hat{u}^\top \mathbf{L} \hat{u}$ on $\mathbf{M}_0$-zero-mean
vectors. -/
theorem unitInterval_hodgeLaplacian_errata_and_sharp_poincare :
    unitIntervalL.PosSemidef ∧
      ¬ unitIntervalL.PosDef ∧
      ¬ (∃ Cp : ℝ, ∀ u : Fin 2 → ℝ,
          u ⬝ᵥ (unitIntervalM0 *ᵥ u) ≤ Cp * (u ⬝ᵥ (unitIntervalL *ᵥ u))) ∧
      ¬ (∃ u : Fin 2 → ℝ, unitIntervalL *ᵥ u = unitIntervalM0 *ᵥ ![1, 1]) ∧
      (∀ u : Fin 2 → ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (unitIntervalM0 *ᵥ u) = 0 →
        u ⬝ᵥ (unitIntervalM0 *ᵥ u) = (1 / 12 : ℝ) * (u ⬝ᵥ (unitIntervalL *ᵥ u))) := by
  let e01 : OrientedPair (Fin 2) := ⟨(0, 1), by decide⟩
  have hsub_univ : (Finset.univ : Finset (OrientedPair (Fin 2))) = {e01} := by
    ext e; simp [e01, unitIntervalEdge_unique e]
  have hM1PD : unitIntervalM1.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr (by ext e₁ e₂; simp [unitIntervalM1_val]),
      fun {w} hw ↦ ?_⟩
    have hw0 : w e01 ≠ 0 := fun h0 ↦ hw (funext fun e ↦ by rw [unitIntervalEdge_unique e]; exact h0)
    have hval : star w ⬝ᵥ (unitIntervalM1 *ᵥ w) = w e01 * w e01 := by
      simp [star_trivial, Matrix.mulVec, dotProduct, hsub_univ, unitIntervalM1_val]
    rw [hval]; exact mul_self_pos.mpr hw0
  have hPSD : unitIntervalL.PosSemidef := by
    rw [unitIntervalL_def]; exact posSemidef_hodgeLaplacian0 unitIntervalDelta hM1PD.posSemidef
  have hNotPD : ¬ unitIntervalL.PosDef := by
    rw [unitIntervalL_def, unitIntervalDelta_def]
    exact not_posDef_hodgeLaplacian0_oriented Subtype.val unitIntervalM1
  have hNoPoincare : ¬ (∃ Cp : ℝ, ∀ u : Fin 2 → ℝ,
      u ⬝ᵥ (unitIntervalM0 *ᵥ u) ≤ Cp * (u ⬝ᵥ (unitIntervalL *ᵥ u))) := by
    rintro ⟨Cp, hCp⟩
    have htest := hCp ![1, 1]
    rw [unitIntervalM0_eq, unitIntervalL_eq] at htest
    have hm : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
        (!![(1 / 3 : ℝ), (1 / 6 : ℝ); (1 / 6 : ℝ), (1 / 3 : ℝ)] *ᵥ ![1, 1]) = 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hl : (![1, 1] : Fin 2 → ℝ) ⬝ᵥ
        (!![(1 : ℝ), (-1 : ℝ); (-1 : ℝ), (1 : ℝ)] *ᵥ ![1, 1]) = 0 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hm, hl, mul_zero] at htest; linarith
  have hNoSol : ¬ (∃ u : Fin 2 → ℝ, unitIntervalL *ᵥ u = unitIntervalM0 *ᵥ ![1, 1]) := by
    rintro ⟨u, hu⟩
    rw [unitIntervalM0_eq, unitIntervalL_eq] at hu
    have h0 := congrFun hu 0; have h1 := congrFun hu 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1; linarith
  have hSharp : ∀ u : Fin 2 → ℝ, (![1, 1] : Fin 2 → ℝ) ⬝ᵥ (unitIntervalM0 *ᵥ u) = 0 →
      u ⬝ᵥ (unitIntervalM0 *ᵥ u) = (1 / 12 : ℝ) * (u ⬝ᵥ (unitIntervalL *ᵥ u)) := by
    intro u hmean
    rw [unitIntervalM0_eq] at hmean
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hmean
    have hu1 : u 1 = -u 0 := by linarith
    rw [unitIntervalM0_eq, unitIntervalL_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu1]
    ring
  exact ⟨hPSD, hNotPD, hNoPoincare, hNoSol, hSharp⟩

/-- Joint non-vacuity witness on $[0, 1]$: stabilizing `unitIntervalL` by `unitIntervalM0` gives a
symmetric positive definite matrix $\mathbf{A} = \mathbf{L} + \mathbf{M}_0$ satisfying
`IsPoincareCoercive` with $C_p = 6$, so the nonlinearly perturbed system
$\mathbf{A}x + \frac{1}{12} \sin(x) = b$ has a unique solution for every $b \in \mathbb{R}^2$. -/
theorem unitInterval_stabilized_nonlinear_wellPosed_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := unitIntervalL + unitIntervalM0
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ WithLp.toLp 2 (fun i ↦ Real.sin (x i))
    A.PosDef ∧
      IsPoincareCoercive A 6 ∧
      tauParam A (1 / 12 : ℝ) 1 ≤ 1 / 2 ∧
      ∀ b : EuclideanSpace ℝ (Fin 2),
        ∃! x : EuclideanSpace ℝ (Fin 2), perturbedLinearLHS A (1 / 12 : ℝ) F x = b := by
  intro A F
  have hM0_coercive : IsPoincareCoercive unitIntervalM0 6 := by
    rw [isPoincareCoercive_iff]
    intro x
    have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [inner_toEuclideanLin_eq_dot_aux, hnorm, unitIntervalM0_eq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hsq : 0 ≤ (x 0 + x 1) ^ 2 := sq_nonneg _
    change x 0 ^ 2 + x 1 ^ 2 ≤
      6 * (x 0 * (1 / 3 * x 0 + 1 / 6 * x 1) + x 1 * (1 / 6 * x 0 + 1 / 3 * x 1))
    nlinarith
  have hM0PD : unitIntervalM0.PosDef :=
    (posDef_and_smul_one_le_of_poincare
      (by rw [unitIntervalM0_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
      (by norm_num) hM0_coercive).1
  obtain ⟨hAPD, hAPoincare⟩ :=
    posDef_and_poincare_add_smul_mass unitInterval_hodgeLaplacian_errata_and_sharp_poincare.1
      hM0PD zero_lt_one (by norm_num : (0 : ℝ) < 6) hM0_coercive
  have hAeq : unitIntervalL + (1 : ℝ) • unitIntervalM0 = A := by simp [A]
  rw [hAeq] at hAPD hAPoincare
  have hACp : IsPoincareCoercive A 6 := by simpa using hAPoincare
  have hLipF : ∀ x y : EuclideanSpace ℝ (Fin 2), ‖F x - F y‖ ≤ 1 * ‖x - y‖ := by
    intro x y; rw [one_mul]
    have hsq1 : ‖F x - F y‖ ^ 2 =
        (Real.sin (x 0) - Real.sin (y 0)) ^ 2 + (Real.sin (x 1) - Real.sin (y 1)) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [F, Real.norm_eq_abs, sq_abs]
    have hsq2 : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have hs : ∀ c : Fin 2, (Real.sin (x c) - Real.sin (y c)) ^ 2 ≤ (x c - y c) ^ 2 := fun c ↦ by
      have h := Real.abs_sin_sub_sin_le (x c) (y c)
      nlinarith [abs_nonneg (Real.sin (x c) - Real.sin (y c)), abs_nonneg (x c - y c),
        sq_abs (Real.sin (x c) - Real.sin (y c)), sq_abs (x c - y c)]
    have htot : ‖F x - F y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by linarith [hs 0, hs 1]
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have htau : tauParam A (1 / 12 : ℝ) 1 ≤ 1 / 2 :=
    (tauParam_le_of_poincare (by norm_num) (by norm_num) (by norm_num) hACp).trans_eq (by norm_num)
  exact ⟨hAPD, hACp, htau, fun b ↦
    poincare_existsUnique_solution (by norm_num) (by norm_num) hACp hLipF (by norm_num) b⟩

end UnitIntervalWitnesses

end Papers.arxiv_2508_06981
