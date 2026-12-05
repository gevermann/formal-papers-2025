module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kira van Treek, Javier F. Peña, Juan C.
   Vera, Luis F. Zuluaga, "Linear Convergence and Error Bounds for Optimization Without Strong
   Convexity", arXiv:2510.27540, https://arxiv.org/abs/2510.27540. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_27540.QuadraticSpectra
public import Papers.arxiv_2510_27540.PLQOptimization
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Quadratic Programming Fixed Points, Hoffman Bounds, and Convergence Rates

Second half of Section 4.4 of *Linear Convergence and Error Bounds for
Optimization Without Strong Convexity* (`arXiv:2510.27540v1`), building on `QuadraticSpectra`:

- Fixed-point characterization $\arg\min_{x \in X} g(x) = \Pi_X(\mathcal{F}_{F_{DR}})$
  (`projPoly_image_fixSet_qpDrOp_eq_isMinOn`, `isMinOn_of_mem_fixSet_qpDrOp`,
  `fixSet_qpDrOp_nonempty_of_exists_isMinOn`).
- **General PSD QP convergence** (`thm_QP_psd_of_exists_isMinOn`): for any symmetric PSD `Q`
  whenever an optimal solution of `\eqref{model.QP}` exists, `qpDrOp` satisfies a local error
  bound and linear convergence via `linconv_drOp_of_isPLQ`.
- **Positive definite existence and singleton fixed point** (`exists_isMinOn_qpObj_of_posDef`,
  `fixSet_qpDrOp_eq_singleton_of_posDef`).
- **Uniform chamber Hoffman bound** (`hoffmanConst_qpPieceAffineOp_le_of_posDef`): under
  `Q.PosDef` and $\gamma_0 := \gamma \lambda_{\max}(Q) < 1$,
  $H(G_J) \le \frac{1}{2\alpha} \frac{1 + \gamma_0}{(1 - \gamma_0)\gamma_0}(\kappa^+(Q) -
  \gamma_0)$.
- **Theorem 7 & Remark 1** (`thm_QP_drOp`, `thm_QP_admm`, `thm_QP_remark`): exact
  $\kappa^+(Q)$-dependent error-bound and linear-convergence bounds for `qpDrOp` and ADMM, plus the
  compact $\gamma_0 = 1 / 2$ expressions.

## Main declarations

- `projPoly_image_fixSet_qpDrOp_eq_isMinOn`, `isMinOn_of_mem_fixSet_qpDrOp`,
  `fixSet_qpDrOp_nonempty_of_exists_isMinOn`, `thm_QP_psd_of_exists_isMinOn`.
- `exists_isMinOn_qpObj_of_posDef`, `fixSet_qpDrOp_eq_singleton_of_posDef`,
  `hoffmanConst_qpPieceAffineOp_le_of_posDef`.
- `thm_QP_drOp`, `thm_QP_admm`, `thm_QP_remark`.

## Source correspondence

- `LC_EB_PLQ_arXiv.tex` (`arXiv:2510.27540v1`), Section 4.4: `\eqref{model.QP}`, Theorem 7
  (`\label{thm:QP}`, `\eqref{eq:KDR_QP}`,
  `\eqref{eq:rhoDR_QP}`), and Remark 1 (`\gamma_0 = 1 / 2`).

## Formalization Notes

- For singular PSD `Q`, mere feasibility (`X.Nonempty`) does not ensure existence of an optimal
  solution, and even when an optimal solution exists, `\label{lem:subGzP.QP}`(ii) and the
  $\kappa^+(Q)$-only bounds of `\label{thm:QP}` and Remark 1 fail
  (`Papers/arxiv_2510_27540/ErrataExamples.lean`, Sections 3 and 4). In this module,
  `thm_QP_psd_of_exists_isMinOn` establishes qualitative PLQ linear convergence for general PSD
  `Q` whenever an optimal solution exists, while `hoffmanConst_qpPieceAffineOp_le_of_posDef`,
  `thm_QP_drOp`, `thm_QP_admm`, and `thm_QP_remark` prove the quantitative results under
  `Q.PosDef`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2510_27540

private lemma isSymm_of_isHermitian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) : Q.IsSymm := by
  simpa [Matrix.IsSymm, Matrix.conjTranspose_eq_transpose_of_trivial] using hQ.eq

/-! ### Fixed Points, Attainment, and General PSD Convergence -/

/-- Exact characterization of QP optimal solutions as the projection of DR fixed points:
$\arg\min_{x \in X} (\frac{1}{2} x^\top Q x + c^\top x) = \Pi_X(\mathcal{F}_{F_{DR}})$. -/
theorem projPoly_image_fixSet_qpDrOp_eq_isMinOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    {xStar : Euc n | xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
          (lpFeasibleSet A b) xStar} =
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (qpDrOp A b Q c γ α) := by
  let f := VariationalAnalysis.charIndicator (lpFeasibleSet A b)
  let g := qpObj Q c
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have ⟨x₀, hx₀⟩ := hX_ne
  let q : Euc n → ℝ := fun w ↦ (1 / 2 : ℝ) * ⟪w, Q.toEuclideanLin w⟫_ℝ + ⟪c, w⟫_ℝ
  have hcont : Continuous q :=
    (continuous_const.mul
      (continuous_id.inner Q.toEuclideanLin.toContinuousLinearMap.continuous)).add
      (continuous_const.inner continuous_id)
  have hqual : ∃ x₀ : Euc n, f x₀ ≠ ⊤ ∧ g x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, g w ≤ (M : EReal) := by
    refine ⟨x₀, by simp [f, hx₀], by dsimp only [g]; rw [qpObj_apply]; exact EReal.coe_ne_top _,
      q x₀ + 1, ?_⟩
    filter_upwards [hcont.continuousAt.eventually (isOpen_Iio.mem_nhds (lt_add_one (q x₀)))]
      with w hw
    dsimp only [g]
    rw [qpObj_apply]
    exact EReal.coe_le_coe_iff.mpr hw.le
  have hlhs : {x : Euc n | IsMinOn (fun z ↦ f z + g z) Set.univ x} =
      {xStar : Euc n | xStar ∈ lpFeasibleSet A b ∧
        IsMinOn (fun x ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
          (lpFeasibleSet A b) xStar} :=
    Set.ext fun xStar ↦ qpObj_add_charIndicator_isMinOn_iff hX_ne Q c xStar
  have hrhs : proxOp f γ '' fixSet (drOp f g γ α) =
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (qpDrOp A b Q c γ α) := by
    ext z
    refine exists_congr fun y ↦ and_congr ?_ ?_
    · rw [qpDrOp_def]
    · rw [proxOp_charIndicator_eq_projPoly hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) hγ]
  rw [← hlhs, ← hrhs]
  exact proxOp_image_fixSet_drOp_eq_isMinOn_add hf (inGamma0_qpObj hQ c) hqual hγ hα

/-- Every fixed point of `qpDrOp A b Q c γ α` projects to an optimal QP solution. -/
theorem isMinOn_of_mem_fixSet_qpDrOp {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef)
    (c : Euc n) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) {xBar : Euc n}
    (hxBar : xBar ∈ fixSet (qpDrOp A b Q c γ α)) :
    projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) xBar ∈ lpFeasibleSet A b ∧
      IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
        (lpFeasibleSet A b)
        (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
          (convex_lpFeasibleSet A b) xBar) := by
  have hmem : projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) xBar ∈
      projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) '' fixSet (qpDrOp A b Q c γ α) := ⟨xBar, hxBar, rfl⟩
  rwa [← projPoly_image_fixSet_qpDrOp_eq_isMinOn hX_ne hQ c hγ hα] at hmem

/-- Existence of a QP optimal solution implies `(fixSet (qpDrOp A b Q c γ α)).Nonempty`. -/
theorem fixSet_qpDrOp_nonempty_of_exists_isMinOn {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {c : Euc n}
    (hopt : ∃ xStar ∈ lpFeasibleSet A b,
      IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
        (lpFeasibleSet A b) xStar)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (fixSet (qpDrOp A b Q c γ α)).Nonempty := by
  obtain ⟨xStar, hxStar_mem, hxStar_min⟩ := hopt
  have hmem : xStar ∈ projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
      (convex_lpFeasibleSet A b) '' fixSet (qpDrOp A b Q c γ α) := by
    rw [← projPoly_image_fixSet_qpDrOp_eq_isMinOn hX_ne hQ c hγ hα]
    exact ⟨hxStar_mem, hxStar_min⟩
  obtain ⟨y, hy, _⟩ := hmem
  exact ⟨y, hy⟩

/-- **General PSD QP linear convergence**: for any symmetric PSD `Q` whenever an optimal solution
of `\eqref{model.QP}` exists, `qpDrOp A b Q c γ α` satisfies a local error bound and converges
linearly to a fixed point whose projection onto `lpFeasibleSet A b` is optimal. (For singular PSD
`Q`, the quantitative constants may depend on the constraint data.) -/
theorem thm_QP_psd_of_exists_isMinOn {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) (c : Euc n)
    (hX_ne : (lpFeasibleSet A b).Nonempty)
    (hopt : ∃ xStar ∈ lpFeasibleSet A b,
      IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
        (lpFeasibleSet A b) xStar)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ R > 0, ∃ K > 0, ∃ ρ ∈ Set.Ico (0 : ℝ) 1, ∃ rhoTilde ∈ Set.Ico (0 : ℝ) 1,
      HasLocalErrorBound (qpDrOp A b Q c γ α) R K ∧
      HasLinearConvergenceOn (qpDrOp A b Q c γ α) R ρ ∧
      ∀ {x : ℕ → Euc n}, (∀ k, x (k + 1) = qpDrOp A b Q c γ α (x k)) →
        ∃ xBar ∈ fixSet (qpDrOp A b Q c γ α),
          projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
            (convex_lpFeasibleSet A b) xBar ∈ lpFeasibleSet A b ∧
          IsMinOn (fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ)
            (lpFeasibleSet A b)
            (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
              (convex_lpFeasibleSet A b) xBar) ∧
          Tendsto x atTop (𝓝 xBar) ∧
          ∀ k, Metric.infDist (x k) (fixSet (qpDrOp A b Q c γ α)) ≤ R →
            Metric.infDist (x (k + 1)) (fixSet (qpDrOp A b Q c γ α)) ≤
              ρ * Metric.infDist (x k) (fixSet (qpDrOp A b Q c γ α)) ∧
            ‖x (k + 1) - xBar‖ ≤ rhoTilde * ‖x k - xBar‖ := by
  let f := VariationalAnalysis.charIndicator (lpFeasibleSet A b)
  let g := qpObj Q c
  have hf_g0 : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have hf_plq : IsPLQFunction f :=
    isPLQFunction_charIndicator hX_ne (isConvexPolyhedron_lpFeasibleSet A b)
  have hg_plq : IsPLQFunction g := isPLQFunction_qpObj (isSymm_of_isHermitian hQ.1) c
  have hfix : (fixSet (drOp f g γ α)).Nonempty := by
    rw [← qpDrOp_def]
    exact fixSet_qpDrOp_nonempty_of_exists_isMinOn hX_ne hQ hopt hγ hα
  obtain ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, hconv⟩ :=
    linconv_drOp_of_isPLQ hf_g0 (inGamma0_qpObj hQ c) hf_plq hg_plq hγ hα hfix
  rw [← qpDrOp_def] at heb hlc
  refine ⟨R, hR, K, hK, ρ, hρ, rhoTilde, hrt, heb, hlc, fun {x} hx ↦ ?_⟩
  have hx' : ∀ k, x (k + 1) = drOp f g γ α (x k) := fun k ↦ by
    rw [← qpDrOp_def]; exact hx k
  obtain ⟨xBar, hxBar, _, hxtend, hstep⟩ := hconv hx'
  have hxBar' : xBar ∈ fixSet (qpDrOp A b Q c γ α) := by rwa [qpDrOp_def]
  rw [← qpDrOp_def] at hstep
  obtain ⟨hxBar_mem, hxBar_min⟩ := isMinOn_of_mem_fixSet_qpDrOp hX_ne hQ c hγ hα hxBar'
  exact ⟨xBar, hxBar', hxBar_mem, hxBar_min, hxtend, hstep⟩

/-! ### Positive Definite Attainment, Hoffman Bounds, and `thm:QP` -/

/-- Whenever `Q` is positive definite and `lpFeasibleSet A b` is nonempty, `\eqref{model.QP}`
admits an optimal solution. -/
theorem exists_isMinOn_qpObj_of_posDef {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n)
    (hX_ne : (lpFeasibleSet A b).Nonempty) :
    ∃ xStar ∈ lpFeasibleSet A b,
      IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
        (lpFeasibleSet A b) xStar := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨x₀, hx₀⟩ := hX_ne
    refine ⟨x₀, hx₀, isMinOn_iff.mpr fun x _ ↦ ?_⟩
    rw [Subsingleton.elim x x₀]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    obtain ⟨hmin_pos, _, _, _, hbound⟩ := qp_spectrum_bounds_of_posDef hn_pos hQ
    let μ := qpLamMinPos Q
    refine exists_isMinOn_quadratic_of_bddBelow_polyhedron hX_ne
      (isConvexPolyhedron_lpFeasibleSet A b) hQ.posSemidef c
      ⟨-‖c‖ ^ 2 / (2 * μ), fun x _ ↦ ?_⟩
    have hquad : μ * ‖x‖ ^ 2 ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ := by
      rw [inner_toEuclideanLin_eq_sum_eigenvalues hQ.1 x,
        ← hQ.1.eigenvectorBasis.sum_sq_norm_inner_right x, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hbound j).1 (sq_nonneg _)
    have hlin : -(‖c‖ * ‖x‖) ≤ ⟪c, x⟫_ℝ := by
      have h1 : |⟪c, x⟫_ℝ| ≤ ‖c‖ * ‖x‖ := abs_real_inner_le_norm c x
      linarith [neg_abs_le ⟪c, x⟫_ℝ]
    have hsq : 0 ≤ (μ * ‖x‖ - ‖c‖) ^ 2 := sq_nonneg _
    have hquad_lb : -‖c‖ ^ 2 / (2 * μ) ≤ (1 / 2 : ℝ) * (μ * ‖x‖ ^ 2) - ‖c‖ * ‖x‖ := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

private lemma eq_of_isMinOn_qpObj_of_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n)
    {x₁ x₂ : Euc n} (hx₁ : x₁ ∈ lpFeasibleSet A b) (hx₂ : x₂ ∈ lpFeasibleSet A b)
    (hmin₁ : IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
      (lpFeasibleSet A b) x₁)
    (hmin₂ : IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
      (lpFeasibleSet A b) x₂) : x₁ = x₂ := by
  let xm : Euc n := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hxm : xm ∈ lpFeasibleSet A b :=
    (convex_lpFeasibleSet A b) hx₁ hx₂ (by norm_num) (by norm_num) (by norm_num)
  let q : Euc n → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ
  have h1 : q x₁ ≤ q xm := hmin₁ hxm
  have h2 : q x₂ ≤ q xm := hmin₂ hxm
  have hid (u : Euc n) :
      q u - q xm = ⟪Q.toEuclideanLin xm + c, u - xm⟫_ℝ +
        (1 / 2 : ℝ) * ⟪u - xm, Q.toEuclideanLin (u - xm)⟫_ℝ :=
    quad_diff_identity (isSymm_of_isHermitian hQ.1) c u xm
  have hx1m : x₁ - xm = (1 / 2 : ℝ) • (x₁ - x₂) := by dsimp only [xm]; module
  have hx2m : x₂ - xm = (-1 / 2 : ℝ) • (x₁ - x₂) := by dsimp only [xm]; module
  have hlin : ⟪Q.toEuclideanLin xm + c, x₁ - xm⟫_ℝ + ⟪Q.toEuclideanLin xm + c, x₂ - xm⟫_ℝ = 0 := by
    rw [← inner_add_right, show (x₁ - xm) + (x₂ - xm) = 0 by dsimp only [xm]; module,
      inner_zero_right]
  have hquad_pos : ⟪x₁ - x₂, Q.toEuclideanLin (x₁ - x₂)⟫_ℝ ≤ 0 := by
    have hA := hid x₁
    have hB := hid x₂
    have hq1 : ⟪x₁ - xm, Q.toEuclideanLin (x₁ - xm)⟫_ℝ =
        (1 / 4 : ℝ) * ⟪x₁ - x₂, Q.toEuclideanLin (x₁ - x₂)⟫_ℝ := by
      rw [hx1m, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hq2 : ⟪x₂ - xm, Q.toEuclideanLin (x₂ - xm)⟫_ℝ =
        (1 / 4 : ℝ) * ⟪x₁ - x₂, Q.toEuclideanLin (x₁ - x₂)⟫_ℝ := by
      rw [hx2m, map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hq1] at hA; rw [hq2] at hB
    linarith
  by_contra hne
  have hpos := hQ.dotProduct_mulVec_pos (x := (x₁ - x₂).ofLp) fun h ↦
    hne (sub_eq_zero.mp (WithLp.ofLp_injective _ h))
  rw [dotProduct_mulVec_eq_inner_toEuclideanLin] at hpos
  linarith

/-- For positive definite `Q`, the DR fixed-point set $\mathcal{F}_{F_{DR}}$ is a singleton
$\{x^* - \gamma (Q x^* + c)\}$ determined by the unique optimal solution $x^*$ of
`\eqref{model.QP}`. -/
theorem fixSet_qpDrOp_eq_singleton_of_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : Fin m → ℝ} (hX_ne : (lpFeasibleSet A b).Nonempty) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {xStar : Euc n} (hxStar : xStar ∈ lpFeasibleSet A b)
    (hmin : IsMinOn (fun x : Euc n ↦ (1 / 2 : ℝ) * ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪c, x⟫_ℝ)
      (lpFeasibleSet A b) xStar) :
    fixSet (qpDrOp A b Q c γ α) = {xStar - γ • (Q.toEuclideanLin xStar + c)} := by
  let f := VariationalAnalysis.charIndicator (lpFeasibleSet A b)
  let g := qpObj Q c
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_charIndicator_iff.mpr
    ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have hg := inGamma0_qpObj hQ.posSemidef c
  obtain ⟨w₀, hw₀⟩ := fixSet_qpDrOp_nonempty_of_exists_isMinOn hX_ne hQ.posSemidef
    ⟨xStar, hxStar, hmin⟩ hγ hα
  have hw_eq (w : Euc n) (hw : w ∈ fixSet (qpDrOp A b Q c γ α)) :
      w = xStar - γ • (Q.toEuclideanLin xStar + c) := by
    have ⟨hx_mem, hx_min⟩ := isMinOn_of_mem_fixSet_qpDrOp hX_ne hQ.posSemidef c hγ hα hw
    have hx_uniq : projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) w = xStar :=
      eq_of_isMinOn_qpObj_of_posDef hQ c hx_mem hxStar hx_min hmin
    have hpr : prOp f g γ w = w := by
      have hw' : w ∈ fixSet (drOp f g γ α) := by rwa [← qpDrOp_def]
      rw [fixSet_drOp_eq_fixSet_prOp f g γ hα, mem_fixSet_iff] at hw'
      exact hw'
    have hprox_f : proxOp f γ w = xStar := by
      rw [← hx_uniq, proxOp_charIndicator_eq_projPoly hX_ne (isClosed_lpFeasibleSet A b)
        (convex_lpFeasibleSet A b) hγ w]
    have href_f : reflectOp f γ w = (2 : ℝ) • xStar - w := by
      rw [reflectOp_apply, hprox_f]
    have hprox_g : proxOp g γ ((2 : ℝ) • xStar - w) = xStar := by
      have h2 := hpr
      rw [prOp_apply, href_f, reflectOp_apply] at h2
      refine smul_right_injective (Euc n) (by norm_num : (2 : ℝ) ≠ 0) ?_
      rw [← sub_eq_zero] at h2 ⊢
      convert h2 using 1
      module
    have hsub := (proxOp_eq_iff_mem_subdifferential hg hγ).mp hprox_g.symm
    have hgrad : TauCeti.subdifferential (innerₗ (Euc n)) g xStar =
        {Q.toEuclideanLin xStar + c} := by
      ext v
      rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_iff]
      refine ⟨fun ⟨_, _, hle⟩ ↦ ?_, fun hv ↦
        ⟨by dsimp only [g]; rw [qpObj_apply]; exact EReal.coe_ne_bot _,
          by dsimp only [g]; rw [qpObj_apply]; exact EReal.coe_ne_top _, fun z ↦ ?_⟩⟩
      · have hle' : ∀ z : Euc n, ⟪v, z - xStar⟫_ℝ ≤
            ⟪Q.toEuclideanLin xStar + c, z - xStar⟫_ℝ +
              (1 / 2 : ℝ) * ⟪z - xStar, Q.toEuclideanLin (z - xStar)⟫_ℝ := fun z ↦ by
          have hz := hle z
          simp only [innerₗ_apply_apply, g, qpObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
            at hz
          have hid := quad_diff_identity (isSymm_of_isHermitian hQ.1) c z xStar
          linarith [real_inner_comm v (z - xStar),
            real_inner_comm (z - xStar) (Q.toEuclideanLin xStar + c)]
        have hlin (t : ℝ) (ht : 0 < t) (d : Euc n) :
            ⟪v - (Q.toEuclideanLin xStar + c), d⟫_ℝ ≤
              (t / 2) * ⟪d, Q.toEuclideanLin d⟫_ℝ := by
          have hz := hle' (xStar + t • d)
          rw [add_sub_cancel_left, real_inner_smul_right, real_inner_smul_right, map_smul,
            real_inner_smul_left, real_inner_smul_right] at hz
          have h1 : t * (⟪v, d⟫_ℝ - ⟪Q.toEuclideanLin xStar + c, d⟫_ℝ) ≤
              t * ((t / 2) * ⟪d, Q.toEuclideanLin d⟫_ℝ) := by linarith
          have h2 := le_of_mul_le_mul_left h1 ht
          rwa [← inner_sub_left] at h2
        have h0 (d : Euc n) : ⟪v - (Q.toEuclideanLin xStar + c), d⟫_ℝ ≤ 0 := by
          have htend : Tendsto (fun k : ℕ ↦ (1 / ((k : ℝ) + 1) / 2) * ⟪d, Q.toEuclideanLin d⟫_ℝ)
              atTop (𝓝 0) := by
            simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2).mul_const
              ⟪d, Q.toEuclideanLin d⟫_ℝ
          exact le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦
            hlin (1 / ((k : ℝ) + 1)) (by positivity) d
        have hv_eq : v - (Q.toEuclideanLin xStar + c) = 0 := by
          have hpos := h0 (v - (Q.toEuclideanLin xStar + c))
          have hnn := sq_nonneg ‖v - (Q.toEuclideanLin xStar + c)‖
          rw [real_inner_self_eq_norm_sq] at hpos
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hpos hnn))
        exact sub_eq_zero.mp hv_eq
      · simp only [innerₗ_apply_apply, g, qpObj_apply, ← EReal.coe_add, EReal.coe_le_coe_iff, hv]
        have hid := quad_diff_identity (isSymm_of_isHermitian hQ.1) c z xStar
        have hnn := quad_inner_self_nonneg hQ.posSemidef (z - xStar)
        linarith [real_inner_comm (z - xStar) (Q.toEuclideanLin xStar + c)]
    rw [hgrad, Set.mem_singleton_iff, show (2 : ℝ) • xStar - w - xStar = xStar - w by module]
      at hsub
    have hsw : xStar - w = γ • (Q.toEuclideanLin xStar + c) := by
      rw [← hsub, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    exact eq_sub_of_add_eq (by rw [← hsw]; abel)
  ext w
  constructor
  · intro hw; exact Set.mem_singleton_iff.mpr (hw_eq w hw)
  · rintro rfl; rwa [← hw_eq w₀ hw₀]

private lemma norm_one_sub_mp_comp_le_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (L : E →ₗ[ℝ] F) (x : E) :
    ‖x - L.moorePenroseInverse (L x)‖ ≤ ‖x‖ := by
  have h := L.isMoorePenroseInverse_moorePenroseInverse
  let p := L.moorePenroseInverse (L x)
  have hpp : L.moorePenroseInverse (L p) = p := h.apply_apply_apply' (L x)
  have horth : ⟪x - p, p⟫_ℝ = 0 := by
    have hs := h.isSymmetric_comp' x p
    change ⟪p, p⟫_ℝ = ⟪x, L.moorePenroseInverse (L p)⟫_ℝ at hs
    rw [hpp] at hs
    rw [inner_sub_left, hs, real_inner_comm p x, sub_self]
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have heq : ‖x‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p‖ ^ 2 := by
      have hadd : x = (x - p) + p := by abel
      nth_rw 1 [hadd]
      rw [norm_add_sq_real, horth]
      ring
    linarith [sq_nonneg ‖p‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Uniform spectral Hoffman bound for every chamber $G_J$ when `Q` is positive definite and
$\gamma \lambda_{\max}(Q) < 1$:
$H(G_J) \le \frac{1}{2\alpha} \frac{1 + \gamma_0}{(1 - \gamma_0)\gamma_0}(\kappa^+(Q) - \gamma_0)$.
-/
theorem hoffmanConst_qpPieceAffineOp_le_of_posDef {m n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (c : Euc n) {γ α : ℝ} (hγ : 0 < γ) (hγ₀ : γ * qpLamMax Q < 1) (hα : 0 < α)
    (J : Finset (Fin m)) (hne : (qpPieceAffineOp A b Q c γ α J ⁻¹' {0}).Nonempty) :
    let γ₀ := γ * qpLamMax Q
    let K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (qpCond Q - γ₀)
    hoffmanConst (qpPieceAffineOp A b Q c γ α J) ≤ K_ub := by
  dsimp only
  set γ₀ := γ * qpLamMax Q
  set κ := qpCond Q
  set K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
  obtain ⟨hmin_pos, _, hmax_pos, _, _⟩ := qp_spectrum_bounds_of_posDef hn hQ
  have hγ₀_pos : 0 < γ₀ := mul_pos hγ hmax_pos
  have hκ_sub : 0 < κ - γ₀ := by
    have hcond : 1 ≤ κ := (qp_spectrum_bounds_of_posDef hn hQ).2.2.2.1
    linarith
  have hKub_nn : 0 ≤ K_ub := by dsimp only [K_ub]; have := sub_pos.mpr hγ₀; positivity
  let M_J := qpMatrixM A Q γ α J
  let M_mat : Matrix (Fin n) (Fin n) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm M_J
  have hM_ap (v : Euc n) : M_mat.toEuclideanLin v = M_J v := by
    rw [← Matrix.toEuclideanCLM_apply]; simp [M_mat]
  have hker_Q : LinearMap.ker Q.toEuclideanLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hx0
    have hpos := hQ.dotProduct_mulVec_pos (x := x.ofLp) (fun h ↦ hx0 (WithLp.ofLp_injective _ h))
    rw [dotProduct_mulVec_eq_inner_toEuclideanLin, hx, inner_zero_right] at hpos
    exact lt_irrefl 0 hpos
  have hM_inj : Function.Injective M_mat.toEuclideanLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    rw [hM_ap] at hv
    have hker : LinearMap.ker M_J.toLinearMap = ⊥ :=
      eq_bot_iff.mpr ((lem_subGzP_QP_part1 A hQ.posSemidef hγ hα.ne' J).trans (by
        rw [hker_Q]; exact inf_le_left))
    have hmem : v ∈ LinearMap.ker M_J.toLinearMap := LinearMap.mem_ker.mpr hv
    rwa [hker, Submodule.mem_bot] at hmem
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hσ_pos : 0 < M_mat.minSingularValue := M_mat.minSingularValue_pos_iff.mpr ⟨hne_fin, hM_inj⟩
  have hσ_lb : (M_mat.minSingularValue)⁻¹ ≤ K_ub := by
    let idx₀ : Fin (Module.finrank ℝ (Euc n)) :=
      ⟨n - 1, by rw [finrank_euclideanSpace_fin]; exact Nat.sub_lt hn one_pos⟩
    let x : Euc n := M_mat.toEuclideanLin.rightSingularBasis idx₀
    have hx_norm : ‖x‖ = 1 := M_mat.toEuclideanLin.rightSingularBasis.orthonormal.norm_eq_one idx₀
    have hMx_norm : ‖M_J x‖ = M_mat.minSingularValue := by
      rw [← hM_ap x, Matrix.minSingularValue_def, Fintype.card_fin]
      exact M_mat.toEuclideanLin.norm_apply_rightSingularBasis idx₀
    obtain ⟨h1m_unit, h1m_bounds, h1p_bounds⟩ :=
      qp_spectral_norm_bounds hn hQ hγ hγ₀
    have h1m_det : IsUnit (1 - γ • Q).det := (Matrix.isUnit_iff_isUnit_det _).mp h1m_unit
    let E1m := (1 - γ • Q).toEuclideanCLE h1m_det.ne_zero
    have h1m_lin_inv (y : Euc n) :
        (1 - γ • Q).toEuclideanLin ((1 - γ • Q)⁻¹.toEuclideanLin y) = y := by
      simpa [E1m, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
        E1m.apply_symm_apply y
    have h1m_inv_lin (v : Euc n) :
        (1 - γ • Q)⁻¹.toEuclideanLin ((1 - γ • Q).toEuclideanLin v) = v := by
      simpa [E1m, Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_symm_apply] using
        E1m.symm_apply_apply v
    let A_J := (lpSubmatrix A J).toEuclideanLin
    let P_A := (A_J.moorePenroseInverse ∘ₗ A_J).toContinuousLinearMap
    have hL_id : (1 - γ • Q).toEuclideanLin (x - P_A x) +
        (2 * α)⁻¹ • ((γ • Q + 1).toEuclideanLin (M_J x)) = x := by
      have hL : (γ • Q + 1).toEuclideanLin (M_J x) = qpMatrixL A Q γ α J x :=
        congrFun (congrArg DFunLike.coe (qpMatrixL_eq_comp_qpMatrixM A hQ.posSemidef hγ α J)) x
      rw [hL, qpMatrixL_apply, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hα.ne'),
        one_smul]
      have h1m_ap (v : Euc n) : (1 - γ • Q).toEuclideanLin v = v - γ • Q.toEuclideanLin v := by
        ext i; simp [Matrix.toLpLin_apply]
      rw [h1m_ap (x - P_A x)]
      change (x - P_A x - γ • Q.toEuclideanLin (x - P_A x)) +
          (γ • Q.toEuclideanLin (x - P_A x) + P_A x) = x
      abel
    have hinv_eq : (1 - γ • Q)⁻¹.toEuclideanLin x =
        (x - P_A x) + (2 * α)⁻¹ • ((1 - γ • Q)⁻¹.toEuclideanLin
          ((γ • Q + 1).toEuclideanLin (M_J x))) := by
      have hap := congrArg ((1 - γ • Q)⁻¹.toEuclideanLin) hL_id
      rw [map_add, map_smul, h1m_inv_lin] at hap
      exact hap.symm
    have hinv_lb : (1 - γ * qpLamMinPos Q)⁻¹ ≤ ‖(1 - γ • Q)⁻¹.toEuclideanLin x‖ := by
      have hup := (h1m_bounds ((1 - γ • Q)⁻¹.toEuclideanLin x)).2
      rw [h1m_lin_inv x, hx_norm] at hup
      have hmin_le_max : qpLamMinPos Q ≤ qpLamMax Q := (qp_spectrum_bounds_of_posDef hn hQ).2.1
      have hpos_coeff : 0 < 1 - γ * qpLamMinPos Q := by nlinarith [hγ.le]
      exact (inv_le_iff_one_le_mul₀' hpos_coeff).mpr hup
    have hinv_ub (y : Euc n) : ‖(1 - γ • Q)⁻¹.toEuclideanLin y‖ ≤ (1 - γ₀)⁻¹ * ‖y‖ := by
      have hlo := (h1m_bounds ((1 - γ • Q)⁻¹.toEuclideanLin y)).1
      rw [h1m_lin_inv y] at hlo
      have hpos_coeff : 0 < 1 - γ₀ := sub_pos.mpr hγ₀
      exact (le_inv_mul_iff₀ hpos_coeff).mpr hlo
    have hproj_ub : ‖x - P_A x‖ ≤ 1 := by
      rw [← hx_norm]; exact norm_one_sub_mp_comp_le_one A_J x
    have hsecond_ub :
        ‖(2 * α)⁻¹ • ((1 - γ • Q)⁻¹.toEuclideanLin ((γ • Q + 1).toEuclideanLin (M_J x)))‖ ≤
          (2 * α)⁻¹ * ((1 - γ₀)⁻¹ * ((1 + γ₀) * M_mat.minSingularValue)) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hMx_norm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (hinv_ub _).trans (mul_le_mul_of_nonneg_left (h1p_bounds _) (by
        have := sub_pos.mpr hγ₀; positivity))
    have htri : ‖(1 - γ • Q)⁻¹.toEuclideanLin x‖ ≤
        ‖x - P_A x‖ +
          ‖(2 * α)⁻¹ • ((1 - γ • Q)⁻¹.toEuclideanLin ((γ • Q + 1).toEuclideanLin (M_J x)))‖ := by
      rw [hinv_eq]; exact norm_add_le _ _
    have hcomb : (1 - γ * qpLamMinPos Q)⁻¹ ≤
        1 + (2 * α)⁻¹ * ((1 - γ₀)⁻¹ * ((1 + γ₀) * M_mat.minSingularValue)) := by linarith
    have hdiff_id : (1 - γ * qpLamMinPos Q)⁻¹ - 1 = γ₀ / (κ - γ₀) := by
      have hmin_le_max : qpLamMinPos Q ≤ qpLamMax Q := (qp_spectrum_bounds_of_posDef hn hQ).2.1
      have hpos1 : 0 < 1 - γ * qpLamMinPos Q := by nlinarith [hγ.le]
      have hκ_def : κ = qpLamMax Q / qpLamMinPos Q := qpCond_def Q
      have hγ_eq : γ * qpLamMinPos Q = γ₀ / κ := by
        dsimp only [γ₀]
        rw [hκ_def]
        field_simp [hmin_pos.ne']
      rw [hγ_eq]
      have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one (qp_spectrum_bounds_of_posDef hn hQ).2.2.2.1
      field_simp [hpos1.ne', hκ_pos.ne', hκ_sub.ne']
      ring
    have h1mγ₀ : 0 < 1 - γ₀ := sub_pos.mpr hγ₀
    have hstep : γ₀ / (κ - γ₀) ≤
        (1 + γ₀) / (2 * α * (1 - γ₀)) * M_mat.minSingularValue := by
      have h1 : (1 - γ * qpLamMinPos Q)⁻¹ - 1 ≤
          (2 * α)⁻¹ * ((1 - γ₀)⁻¹ * ((1 + γ₀) * M_mat.minSingularValue)) := by linarith
      rw [hdiff_id] at h1
      refine h1.trans_eq ?_
      field_simp [hα.ne', h1mγ₀.ne']
    rw [inv_le_iff_one_le_mul₀' hσ_pos]
    have hmul := mul_le_mul_of_nonneg_left hstep (show 0 ≤ (κ - γ₀) / γ₀ by positivity)
    have hleft : (κ - γ₀) / γ₀ * (γ₀ / (κ - γ₀)) = 1 := by
      field_simp [hκ_sub.ne', hγ₀_pos.ne']
    have hright : (κ - γ₀) / γ₀ * ((1 + γ₀) / (2 * α * (1 - γ₀)) * M_mat.minSingularValue) =
        K_ub * M_mat.minSingularValue := by
      dsimp only [K_ub]; field_simp [hγ₀_pos.ne', hα.ne', h1mγ₀.ne']
    linarith
  let G := qpPieceAffineOp A b Q c γ α J
  by_cases hsub : (Set.univ : Set (Euc n)) ⊆ G ⁻¹' {0}
  · rw [hoffmanConst_def, relHoffmanConst_of_subset hsub]; exact hKub_nn
  · obtain ⟨w₀, hw₀⟩ := hne
    obtain ⟨x₀, hx₀⟩ := Set.not_subset.mp hsub
    have hne_img : ((fun x : Euc n ↦ Metric.infDist x (Set.univ ∩ G ⁻¹' {0}) / ‖G x‖) ''
        (Set.univ \ G ⁻¹' {0})).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    rw [hoffmanConst_def, relHoffmanConst_eq_sSup hsub]
    refine csSup_le hne_img ?_
    rintro _ ⟨x, ⟨_, hx0⟩, rfl⟩
    have hw₀_eq : M_J w₀ = qpVecV A b Q c γ α J := by
      have h0 : G w₀ = 0 := Set.mem_preimage.mp hw₀
      rw [qpPieceAffineOp_apply, sub_eq_zero] at h0; exact h0
    have hGx_eq : G x = M_mat.toEuclideanLin (x - w₀) := by
      change qpPieceAffineOp A b Q c γ α J x = M_mat.toEuclideanLin (x - w₀)
      rw [qpPieceAffineOp_apply, hM_ap, map_sub, hw₀_eq]
    have hGx_pos : 0 < ‖G x‖ := norm_pos_iff.mpr (by simpa using hx0)
    have hdist_le : Metric.infDist x (Set.univ ∩ G ⁻¹' {0}) ≤ ‖x - w₀‖ := by
      rw [← dist_eq_norm]; exact Metric.infDist_le_dist_of_mem ⟨Set.mem_univ w₀, hw₀⟩
    have hnorm_le : ‖x - w₀‖ ≤ K_ub * ‖G x‖ := by
      have h1 := M_mat.minSingularValue_mul_norm_le (x - w₀)
      rw [← hGx_eq] at h1
      have h2 : ‖x - w₀‖ ≤ (M_mat.minSingularValue)⁻¹ * ‖G x‖ :=
        (le_inv_mul_iff₀ hσ_pos).mpr h1
      have h3 := mul_le_mul_of_nonneg_right hσ_lb (norm_nonneg (G x))
      linarith
    exact (div_le_iff₀ hGx_pos).mpr (hdist_le.trans hnorm_le)

private lemma qp_linear_rate_bounds {α γ₀ κ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hγ₀_pos : 0 < γ₀)
    (hγ₀_lt : γ₀ < 1) (hκ : 1 ≤ κ) :
    let K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
    let ρ_ub := 1 - 2 * α * (1 - α) * (1 - γ₀) ^ 2 * γ₀ ^ 2 / ((1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
    0 < K_ub ∧ 1 / α < K_ub ∧ ρ_ub = 1 - (1 - α) / (2 * α * K_ub ^ 2) ∧
      0 ≤ ρ_ub ∧ ρ_ub < 1 := by
  dsimp only
  set K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
  set ρ_ub := 1 - 2 * α * (1 - α) * (1 - γ₀) ^ 2 * γ₀ ^ 2 / ((1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
  have h1m : 0 < 1 - γ₀ := sub_pos.mpr hγ₀_lt
  have h1p : 0 < 1 + γ₀ := by linarith
  have hκ_sub : 0 < κ - γ₀ := by linarith
  have hK_pos : 0 < K_ub := by
    dsimp only [K_ub]; have := hα.1; positivity
  have hK_gt : 1 / α < K_ub := by
    have hfactor : 2 < (1 + γ₀) / ((1 - γ₀) * γ₀) * (κ - γ₀) := by
      have hle : (1 + γ₀) / γ₀ ≤ (1 + γ₀) / ((1 - γ₀) * γ₀) * (κ - γ₀) := by
        have h1 : (1 + γ₀) / γ₀ = (1 + γ₀) / ((1 - γ₀) * γ₀) * (1 - γ₀) := by
          field_simp [h1m.ne', hγ₀_pos.ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hgt2 : 2 < (1 + γ₀) / γ₀ := by rw [lt_div_iff₀ hγ₀_pos]; linarith
      exact hgt2.trans_le hle
    have hmul := mul_lt_mul_of_pos_left hfactor (show 0 < 1 / (2 * α) by have := hα.1; positivity)
    have hleft : 1 / (2 * α) * 2 = 1 / α := by field_simp [hα.1.ne']
    have hright : 1 / (2 * α) * ((1 + γ₀) / ((1 - γ₀) * γ₀) * (κ - γ₀)) = K_ub := by
      dsimp only [K_ub]; ring
    linarith
  have hρ_eq : ρ_ub = 1 - (1 - α) / (2 * α * K_ub ^ 2) := by
    dsimp only [ρ_ub, K_ub]
    field_simp [hα.1.ne', h1p.ne', h1m.ne', hγ₀_pos.ne', hκ_sub.ne']
  have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
  have hfrac_pos : 0 < (1 - α) / (2 * α * K_ub ^ 2) := by have := hα.1; positivity
  have hfrac_le : (1 - α) / (2 * α * K_ub ^ 2) < 1 := by
    have hK_sq : 1 / α ^ 2 < K_ub ^ 2 := by
      have h0 : 0 ≤ 1 / α := by have := hα.1; positivity
      have hp := pow_lt_pow_left₀ hK_gt h0 (by norm_num : 2 ≠ 0)
      rwa [one_div, inv_pow, ← one_div] at hp
    have hdenom : 2 / α < 2 * α * K_ub ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hK_sq (mul_pos two_pos hα.1)
      rwa [show 2 * α * (1 / α ^ 2) = 2 / α by field_simp [hα.1.ne']] at hmul
    have h1a : 1 - α < 2 / α := by
      rw [lt_div_iff₀ hα.1]; nlinarith [hα.1, hα.2]
    exact (div_lt_one (by have := hα.1; positivity)).mpr (h1a.trans hdenom)
  exact ⟨hK_pos, hK_gt, hρ_eq, by linarith, by linarith⟩

/-- Condition-number QP Douglas--Rachford error bound and linear convergence:
for positive definite `Q` on $\mathbb{R}^n$ ($0 < n$), nonempty feasible set $X = \{x : Ax \le b\}$,
$\alpha \in (0, 1)$, and $\gamma > 0$ with $\gamma_0 := \gamma \lambda_{\max}(Q) < 1$,
`\eqref{model.QP}` has an optimal solution, `qpDrOp A b Q c γ α` satisfies the local error bound
`\eqref{eq:KDR_QP}` and linear convergence rate `\eqref{eq:rhoDR_QP}`, the tightest error-bound
constant satisfies $\sqrt{(1 - \alpha) / \alpha} \le \tilde{K}_{F_{DR}} \le K_{ub}$, and every DR
iteration converges linearly to the unique fixed point, whose projection onto $X$ solves
`\eqref{model.QP}`. -/
theorem thm_QP_drOp {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n)
    (hX_ne : (lpFeasibleSet A b).Nonempty) {γ α : ℝ} (hγ : 0 < γ)
    (hγ₀ : γ * qpLamMax Q < 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let γ₀ := γ * qpLamMax Q
    let κ := qpCond Q
    let K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
    let ρ_ub := 1 - 2 * α * (1 - α) * (1 - γ₀) ^ 2 * γ₀ ^ 2 / ((1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
    let F := qpDrOp A b Q c γ α
    0 < K_ub ∧ ρ_ub ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ R₀ > 0,
        (∀ R ∈ Set.Ioc 0 R₀,
          HasLocalErrorBound F R K_ub ∧ HasLinearConvergenceOn F R ρ_ub ∧
          Real.sqrt ((1 - α) / α) ≤ tightErrorBoundConst F R ∧
          tightErrorBoundConst F R ≤ K_ub) ∧
        (∀ (x : ℕ → Euc n), (∀ k : ℕ, x (k + 1) = F (x k)) →
          ∃ xBar ∈ fixSet F,
            Tendsto x atTop (𝓝 xBar) ∧
            projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
              (convex_lpFeasibleSet A b) xBar ∈ lpFeasibleSet A b ∧
            IsMinOn (fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ)
              (lpFeasibleSet A b)
              (projPoly (lpFeasibleSet A b) hX_ne (isClosed_lpFeasibleSet A b)
                (convex_lpFeasibleSet A b) xBar) ∧
            (∀ R ∈ Set.Ioc 0 R₀, ∀ k : ℕ,
              Metric.infDist (x k) (fixSet F) ≤ R →
                Metric.infDist (x (k + 1)) (fixSet F) ≤ ρ_ub * Metric.infDist (x k) (fixSet F)) ∧
            (∃ K₀ : ℕ, ∀ k ≥ K₀,
              Metric.infDist (x (k + 1)) (fixSet F) ≤
                ρ_ub * Metric.infDist (x k) (fixSet F))) := by
  dsimp only
  set γ₀ := γ * qpLamMax Q
  set κ := qpCond Q
  set K_ub := (1 / (2 * α)) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
  set ρ_ub := 1 - 2 * α * (1 - α) * (1 - γ₀) ^ 2 * γ₀ ^ 2 / ((1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
  set F := qpDrOp A b Q c γ α
  obtain ⟨_, _, hmax_pos, hcond, _⟩ := qp_spectrum_bounds_of_posDef hn hQ
  have hγ₀_pos : 0 < γ₀ := mul_pos hγ hmax_pos
  obtain ⟨hK_pos, _, hρ_eq, hρ0, hρ1⟩ := qp_linear_rate_bounds hα hγ₀_pos hγ₀ hcond
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_qpObj_of_posDef A b hQ c hX_ne
  have hfix : (fixSet F).Nonempty :=
    fixSet_qpDrOp_nonempty_of_exists_isMinOn hX_ne hQ.posSemidef ⟨xStar, hxStar, hmin⟩ hγ hα
  have hne_univ : fixSet F ≠ Set.univ := by
    rw [fixSet_qpDrOp_eq_singleton_of_posDef hX_ne hQ c hγ hα hxStar hmin]
    intro huniv
    let w := xStar - γ • (Q.toEuclideanLin xStar + c)
    let e : Euc n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
    have he0 : e ≠ 0 := fun h ↦ by simpa [e] using congrArg (fun v : Euc n ↦ v ⟨0, hn⟩) h
    have hmem : w + e ∈ ({w} : Set (Euc n)) := huniv ▸ Set.mem_univ (w + e)
    rw [Set.mem_singleton_iff, add_eq_left] at hmem
    exact he0 hmem
  have hF_avg : IsAveragedOp α F := isAveragedOp_qpDrOp hX_ne hQ.posSemidef c hγ hα
  obtain ⟨hcomp, heq⟩ := isCompatiblePolyhedralCollection_qpDrOp hX_ne hQ.posSemidef c hγ α
  let P := lpPieceFamily A b
  let G : Fin (lpIndexCard A b) → (Euc n →ᴬ[ℝ] Euc n) := fun i ↦
    ContinuousAffineMap.id ℝ (Euc n) -
      qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1
  have hM_le : maxActiveRelHoffmanConst P G ≤ K_ub := by
    refine maxActiveRelHoffmanConst_le P G hK_pos.le fun i hi ↦ ?_
    rw [show ContinuousAffineMap.id ℝ (Euc n) - G i =
        qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1 by dsimp only [G]; abel]
    obtain ⟨y, hyP, hyFix⟩ := hi
    dsimp only [P] at hyP
    rw [lpPieceFamily_apply] at hyP
    have hyG : y ∈ qpPieceAffineOp A b Q c γ α (lpIndexEquiv A b i).1 ⁻¹' {0} := by
      rw [Set.mem_preimage, Set.mem_singleton_iff,
        ← sub_qpDrOp_eq_qpPieceAffineOp_of_mem hX_ne hQ.posSemidef c hγ α
          (lpIndexEquiv A b i).1 hyP]
      have hy_eq : piecewiseAffineOp P G y = y := mem_fixSet_iff.mp hyFix
      change piecewiseAffineOp P G y = y at hy_eq
      rw [← heq] at hy_eq
      rw [hy_eq, sub_self]
    have hpart2 := lem_subGzP_QP_part2_of_posDef A b hQ c hγ hα.1.ne' (lpIndexEquiv A b i).1
      ⟨y, hyG, hyP⟩
    dsimp only [P]
    rw [lpPieceFamily_apply]
    exact hpart2.2.2.trans
      (hoffmanConst_qpPieceAffineOp_le_of_posDef hn A b hQ c hγ hγ₀ hα.1 _ ⟨y, hyG⟩)
  obtain ⟨R₀, hR₀_pos, hR₀⟩ :=
    hasLocalErrorBound_piecewiseAffineOp_of_le hcomp (heq ▸ hfix) hK_pos hM_le
  have hEB : ∀ R ∈ Set.Ioc 0 R₀, HasLocalErrorBound F R K_ub := fun R ⟨hR0, hRR₀⟩ ↦ by
    simpa only [← heq] using hR₀ R hR0 hRR₀
  have hLC : ∀ R ∈ Set.Ioc 0 R₀, HasLinearConvergenceOn F R ρ_ub := fun R hR ↦ by
    obtain ⟨_, _, hρ_upper, hstep⟩ :=
      infDist_apply_le_of_hasLocalErrorBound hF_avg hfix hne_univ (hEB R hR)
    rw [← hρ_eq] at hρ_upper
    exact ⟨hR.1, hρ0, hρ1, fun x hxR ↦
      (hstep x hxR).trans (mul_le_mul_of_nonneg_right hρ_upper Metric.infDist_nonneg)⟩
  refine ⟨hK_pos, ⟨hρ0, hρ1⟩, R₀, hR₀_pos, fun R hR ↦ ?_, fun x hx ↦ ?_⟩
  · have hbounds :=
      tightErrorBoundConst_and_tightLinearRate_bounds hF_avg hfix hne_univ hR.1 (hEB R hR)
    have h1 : Real.sqrt ((1 - α) / α) ≤ tightErrorBoundConst F R := by
      have hρ0_t := hbounds.2.1; have hρ1_t := hbounds.2.2.1
      have h1ρsq_pos : 0 < 1 - tightLinearRate F R ^ 2 := by nlinarith
      have hfrac : (1 - α) / α ≤ (1 - α) / (α * (1 - tightLinearRate F R ^ 2)) := by
        rw [div_le_div_iff₀ hα.1 (mul_pos hα.1 h1ρsq_pos)]
        nlinarith [mul_nonneg (sub_pos.mpr hα.2).le hα.1.le, sq_nonneg (tightLinearRate F R)]
      exact (Real.sqrt_le_sqrt hfrac).trans hbounds.2.2.2.2.2.1
    have h2 : tightErrorBoundConst F R ≤ K_ub := by
      rw [tightErrorBoundConst_def]
      obtain ⟨x₀, hx₀1, hx₀2⟩ :=
        exists_not_mem_fixSet_infDist_le hF_avg.continuous hfix hne_univ hR.1
      refine csSup_le ⟨_, x₀, ⟨hx₀1, hx₀2⟩, rfl⟩ ?_
      rintro _ ⟨y, hyS, rfl⟩
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hyS.1))).mpr ((hEB R hR).2.2 y hyS.2)
    exact ⟨hEB R hR, hLC R hR, h1, h2⟩
  · obtain ⟨xBar, hxBar, htend⟩ := tendsto_iterate_of_isAveragedOp hF_avg hfix hx
    obtain ⟨hxBar_mem, hxBar_min⟩ := isMinOn_of_mem_fixSet_qpDrOp hX_ne hQ.posSemidef c hγ hα hxBar
    have hlim : Tendsto (fun k : ℕ ↦ ‖x k - xBar‖) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (continuous_sub_right xBar).norm.continuousAt.tendsto.comp htend
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim R₀ hR₀_pos
    have hstep : ∀ R ∈ Set.Ioc 0 R₀, ∀ k : ℕ, Metric.infDist (x k) (fixSet F) ≤ R →
        Metric.infDist (x (k + 1)) (fixSet F) ≤ ρ_ub * Metric.infDist (x k) (fixSet F) :=
      fun R hR k hkR ↦ by rw [hx k]; exact (hLC R hR).2.2.2 (x k) hkR
    refine ⟨xBar, hxBar, htend, hxBar_mem, hxBar_min, hstep, K₀, fun k hk ↦ ?_⟩
    have hdist_le : Metric.infDist (x k) (fixSet F) ≤ R₀ := by
      have h1 : Metric.infDist (x k) (fixSet F) ≤ ‖x k - xBar‖ := by
        simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxBar
      have h2 : ‖x k - xBar‖ < R₀ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₀ k hk
      exact h1.trans h2.le
    exact hstep R₀ ⟨hR₀_pos, le_rfl⟩ k hdist_le

private lemma infDist_smul_fixSet_qp_eq {n : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {F_admm F_dr : Euc n → Euc n} (hfix_ne : (fixSet F_dr).Nonempty)
    (hrel : ∀ w : Euc n, F_admm w = γ • F_dr (γ⁻¹ • w)) (y : Euc n) :
    Metric.infDist (γ • y) (fixSet F_admm) = γ * Metric.infDist y (fixSet F_dr) := by
  have hmem : ∀ z : Euc n, z ∈ fixSet F_dr ↔ γ • z ∈ fixSet F_admm := fun z ↦ by
    simp only [mem_fixSet_iff, hrel, inv_smul_smul₀ hγ.ne']
    exact ⟨fun h ↦ by rw [h], fun h ↦ smul_right_injective (Euc n) hγ.ne' h⟩
  have ⟨z₀, hz₀⟩ := hfix_ne
  have hfix_admm_ne : (fixSet F_admm).Nonempty := ⟨γ • z₀, (hmem z₀).mp hz₀⟩
  refine le_antisymm ?_ ?_
  · rw [← mul_le_mul_iff_right₀ (inv_pos.mpr hγ), ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul]
    refine (Metric.le_infDist hfix_ne).mpr fun z hz ↦ ?_
    rw [inv_mul_le_iff₀ hγ, dist_eq_norm,
      show γ * ‖y - z‖ = dist (γ • y) (γ • z) by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hγ.le]]
    exact Metric.infDist_le_dist_of_mem ((hmem z).mp hz)
  · refine (Metric.le_infDist hfix_admm_ne).mpr fun w hw ↦ ?_
    have h1 : Metric.infDist y (fixSet F_dr) ≤ dist y (γ⁻¹ • w) :=
      Metric.infDist_le_dist_of_mem ((hmem (γ⁻¹ • w)).mpr (by simpa [hγ.ne'] using hw))
    rw [dist_eq_norm] at h1
    have h2 : γ * ‖y - γ⁻¹ • w‖ = dist (γ • y) w := by
      calc γ * ‖y - γ⁻¹ • w‖ = ‖γ • (y - γ⁻¹ • w)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hγ.le]
        _ = dist (γ • y) w := by rw [smul_sub, smul_inv_smul₀ hγ.ne', dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_left h1 hγ.le]

/-- Condition-number QP ADMM error bound and linear convergence: at
`\alpha = 1 / 2`, the QP Douglas--Rachford operator `qpDrOp A b Q c γ_admm⁻¹ (1 / 2)` and the
ADMM operator `admmOp (charIndicator X) (qpObj Q c) (-1) 1 0 γ_admm` satisfy
$K \le \frac{1 + \gamma_0}{(1 - \gamma_0)\gamma_0}(\kappa^+(Q) - \gamma_0)$ and
$\rho \le 1 - \frac{(1 - \gamma_0)^2 \gamma_0^2}{2(1 + \gamma_0)^2(\kappa^+(Q) - \gamma_0)^2}$,
where $\gamma_0 = \gamma_{admm}^{-1} \lambda_{\max}(Q) < 1$. -/
theorem thm_QP_admm {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n)
    (hX_ne : (lpFeasibleSet A b).Nonempty) {γ_admm : ℝ} (hγ : 0 < γ_admm)
    (hγ₀ : γ_admm⁻¹ * qpLamMax Q < 1) :
    let X := lpFeasibleSet A b
    let γ₀ := γ_admm⁻¹ * qpLamMax Q
    let κ := qpCond Q
    let K_ub := ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
    let ρ_ub := 1 - (1 - γ₀) ^ 2 * γ₀ ^ 2 / (2 * (1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
    let F_dr := qpDrOp A b Q c γ_admm⁻¹ (1 / 2)
    let F_admm := admmOp (VariationalAnalysis.charIndicator X) (qpObj Q c)
      (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 γ_admm
    0 < K_ub ∧ ρ_ub ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ R₀ > 0,
        (∀ R ∈ Set.Ioc 0 R₀,
          HasLocalErrorBound F_dr R K_ub ∧ HasLinearConvergenceOn F_dr R ρ_ub ∧
          1 ≤ tightErrorBoundConst F_dr R ∧ tightErrorBoundConst F_dr R ≤ K_ub) ∧
        (∀ R' ∈ Set.Ioc 0 (γ_admm * R₀),
          HasLocalErrorBound F_admm R' K_ub ∧ HasLinearConvergenceOn F_admm R' ρ_ub ∧
          1 ≤ tightErrorBoundConst F_admm R' ∧ tightErrorBoundConst F_admm R' ≤ K_ub) ∧
        (∀ (w : ℕ → Euc n), (∀ k : ℕ, w (k + 1) = F_admm (w k)) →
          ∃ wBar ∈ fixSet F_admm,
            Tendsto w atTop (𝓝 wBar) ∧
            projPoly X hX_ne (isClosed_lpFeasibleSet A b) (convex_lpFeasibleSet A b)
              (γ_admm⁻¹ • wBar) ∈ X ∧
            IsMinOn (fun z : Euc n ↦ (1 / 2 : ℝ) * ⟪z, Q.toEuclideanLin z⟫_ℝ + ⟪c, z⟫_ℝ) X
              (projPoly X hX_ne (isClosed_lpFeasibleSet A b) (convex_lpFeasibleSet A b)
                (γ_admm⁻¹ • wBar)) ∧
            (∀ R' ∈ Set.Ioc 0 (γ_admm * R₀), ∀ k : ℕ,
              Metric.infDist (w k) (fixSet F_admm) ≤ R' →
                Metric.infDist (w (k + 1)) (fixSet F_admm) ≤
                  ρ_ub * Metric.infDist (w k) (fixSet F_admm)) ∧
            (∃ K₀ : ℕ, ∀ k ≥ K₀,
              Metric.infDist (w (k + 1)) (fixSet F_admm) ≤
                ρ_ub * Metric.infDist (w k) (fixSet F_admm))) := by
  dsimp only
  let X := lpFeasibleSet A b
  set γ₀ := γ_admm⁻¹ * qpLamMax Q
  set κ := qpCond Q
  set K_ub := ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀)
  set ρ_ub := 1 - (1 - γ₀) ^ 2 * γ₀ ^ 2 / (2 * (1 + γ₀) ^ 2 * (κ - γ₀) ^ 2)
  let F_dr := qpDrOp A b Q c γ_admm⁻¹ (1 / 2)
  let F_admm := admmOp (VariationalAnalysis.charIndicator X) (qpObj Q c)
    (-1 : Matrix (Fin n) (Fin n) ℝ) (1 : Matrix (Fin n) (Fin n) ℝ) 0 γ_admm
  have hf : VariationalAnalysis.InGamma0 (VariationalAnalysis.charIndicator X) :=
    VariationalAnalysis.inGamma0_charIndicator_iff.mpr
      ⟨hX_ne, isClosed_lpFeasibleSet A b, convex_lpFeasibleSet A b⟩
  have hrel : ∀ w : Euc n, F_admm w = γ_admm • F_dr (γ_admm⁻¹ • w) := fun w ↦ by
    have h := admmOp_simple_eq_smul_drOp hf (inGamma0_qpObj hQ.posSemidef c) hγ (γ_admm⁻¹ • w)
    rw [smul_inv_smul₀ hγ.ne'] at h
    calc F_admm w = γ_admm • (γ_admm⁻¹ • F_admm w) := (smul_inv_smul₀ hγ.ne' _).symm
      _ = γ_admm • F_dr (γ_admm⁻¹ • w) := by rw [h, ← qpDrOp_def]
  obtain ⟨xStar, hxStar, hmin⟩ := exists_isMinOn_qpObj_of_posDef A b hQ c hX_ne
  have hfix_dr : (fixSet F_dr).Nonempty :=
    fixSet_qpDrOp_nonempty_of_exists_isMinOn hX_ne hQ.posSemidef ⟨xStar, hxStar, hmin⟩
      (inv_pos.mpr hγ) ⟨by norm_num, by norm_num⟩
  have hfix_equiv : ∀ w : Euc n, w ∈ fixSet F_admm ↔ γ_admm⁻¹ • w ∈ fixSet F_dr := fun w ↦ by
    simp only [mem_fixSet_iff, hrel w]
    exact ⟨fun h ↦ by have := congrArg (γ_admm⁻¹ • ·) h; rwa [inv_smul_smul₀ hγ.ne'] at this,
      fun h ↦ by rw [h, smul_inv_smul₀ hγ.ne']⟩
  have hinfDist_w (w : Euc n) :
      Metric.infDist w (fixSet F_admm) = γ_admm * Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) := by
    simpa [smul_inv_smul₀ hγ.ne'] using
      infDist_smul_fixSet_qp_eq hγ hfix_dr hrel (γ_admm⁻¹ • w)
  have hres_w (w : Euc n) :
      ‖F_admm w - w‖ = γ_admm * ‖F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w‖ := by
    rw [show F_admm w - w = γ_admm • (F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w) by
      rw [smul_sub, smul_inv_smul₀ hγ.ne', hrel w], norm_smul, Real.norm_of_nonneg hγ.le]
  obtain ⟨hK_pos, hρ_mem, R₀, hR₀_pos, hDR, hIter⟩ :=
    thm_QP_drOp hn A b hQ c hX_ne (γ := γ_admm⁻¹) (α := 1 / 2) (inv_pos.mpr hγ) hγ₀
      ⟨by norm_num, by norm_num⟩
  have hK_eq : (1 / (2 * (1 / 2 : ℝ))) * ((1 + γ₀) / ((1 - γ₀) * γ₀)) * (κ - γ₀) = K_ub := by
    dsimp only [K_ub]; norm_num
  have hρ_eq : 1 - 2 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - γ₀) ^ 2 * γ₀ ^ 2 /
      ((1 + γ₀) ^ 2 * (κ - γ₀) ^ 2) = ρ_ub := by
    obtain ⟨_, _, hmax_pos, hcond, _⟩ := qp_spectrum_bounds_of_posDef hn hQ
    have h1p_ne : 1 + γ₀ ≠ 0 := by have := mul_pos (inv_pos.mpr hγ) hmax_pos; linarith
    have h1m_ne : 1 - γ₀ ≠ 0 := (sub_pos.mpr hγ₀).ne'
    have hκ_ne : κ - γ₀ ≠ 0 := by linarith
    dsimp only [ρ_ub]
    field_simp [h1p_ne, h1m_ne, hκ_ne]
    ring
  have hsqrt_eq : Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ)) = 1 := by norm_num
  rw [hK_eq] at hK_pos hDR
  rw [hρ_eq] at hρ_mem hDR hIter
  rw [hsqrt_eq] at hDR
  have hADMM : ∀ R' ∈ Set.Ioc 0 (γ_admm * R₀),
      HasLocalErrorBound F_admm R' K_ub ∧ HasLinearConvergenceOn F_admm R' ρ_ub ∧
      1 ≤ tightErrorBoundConst F_admm R' ∧ tightErrorBoundConst F_admm R' ≤ K_ub := by
    intro R' hR'
    let R := γ_admm⁻¹ * R'
    have hR : R ∈ Set.Ioc 0 R₀ :=
      ⟨mul_pos (inv_pos.mpr hγ) hR'.1, (inv_mul_le_iff₀ hγ).mpr hR'.2⟩
    have hR'_eq : γ_admm * R = R' := by dsimp [R]; field_simp [hγ.ne']
    obtain ⟨hEB_dr, hLC_dr, htight_lb, htight_ub⟩ := hDR R hR
    have htight_eq : tightErrorBoundConst F_admm R' = tightErrorBoundConst F_dr R := by
      rw [tightErrorBoundConst_def, tightErrorBoundConst_def]
      congr 1; ext r; simp only [Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨w, ⟨hw_not, hw_R'⟩, rfl⟩
        refine ⟨γ_admm⁻¹ • w, ⟨fun h ↦ hw_not ((hfix_equiv w).mpr h), ?_⟩, ?_⟩
        · rw [hinfDist_w w, ← hR'_eq] at hw_R'; exact le_of_mul_le_mul_left hw_R' hγ
        · rw [hinfDist_w w, hres_w w, mul_div_mul_left _ _ hγ.ne']
      · rintro ⟨y, ⟨hy_not, hy_R⟩, rfl⟩
        refine ⟨γ_admm • y, ⟨fun h ↦ hy_not (by simpa [hγ.ne'] using (hfix_equiv _).mp h), ?_⟩,
          ?_⟩
        · rw [hinfDist_w (γ_admm • y), inv_smul_smul₀ hγ.ne', ← hR'_eq]
          exact mul_le_mul_of_nonneg_left hy_R hγ.le
        · rw [hinfDist_w (γ_admm • y), hres_w (γ_admm • y), inv_smul_smul₀ hγ.ne',
            mul_div_mul_left _ _ hγ.ne']
    refine ⟨⟨hR'.1, hK_pos, fun w hw ↦ ?_⟩, ⟨hR'.1, hρ_mem.1, hρ_mem.2, fun w hw ↦ ?_⟩,
      htight_eq ▸ htight_lb, htight_eq ▸ htight_ub⟩
    · rw [hinfDist_w w, hres_w w]
      have hy : Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) ≤ R := by
        rw [hinfDist_w w, ← hR'_eq] at hw; exact le_of_mul_le_mul_left hw hγ
      have h1 := hEB_dr.2.2 (γ_admm⁻¹ • w) hy
      calc γ_admm * Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr)
          ≤ γ_admm * (K_ub * ‖F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w‖) :=
            mul_le_mul_of_nonneg_left h1 hγ.le
        _ = K_ub * (γ_admm * ‖F_dr (γ_admm⁻¹ • w) - γ_admm⁻¹ • w‖) := by ring
    · have hy : Metric.infDist (γ_admm⁻¹ • w) (fixSet F_dr) ≤ R := by
        rw [hinfDist_w w, ← hR'_eq] at hw; exact le_of_mul_le_mul_left hw hγ
      have hstep := hLC_dr.2.2.2 _ hy
      have heq_f : Metric.infDist (F_admm w) (fixSet F_admm) =
          γ_admm * Metric.infDist (F_dr (γ_admm⁻¹ • w)) (fixSet F_dr) := by
        rw [hrel w]; exact infDist_smul_fixSet_qp_eq hγ hfix_dr hrel _
      rw [heq_f, hinfDist_w w]; nlinarith [hγ.le]
  refine ⟨hK_pos, hρ_mem, R₀, hR₀_pos, hDR, hADMM, fun w hw ↦ ?_⟩
  let x : ℕ → Euc n := fun k ↦ γ_admm⁻¹ • w k
  have hx : ∀ k : ℕ, x (k + 1) = F_dr (x k) := fun k ↦ by
    dsimp only [x]; rw [hw k]
    change γ_admm⁻¹ • F_admm (w k) = F_dr (γ_admm⁻¹ • w k)
    rw [hrel (w k), inv_smul_smul₀ hγ.ne']
  obtain ⟨xBar, hxBar, htend, hxBar_mem, hxBar_min, _, _, _⟩ := hIter x hx
  let wBar : Euc n := γ_admm • xBar
  have hwBar_fix : wBar ∈ fixSet F_admm := (hfix_equiv wBar).mpr <| by
    dsimp only [wBar]; rwa [inv_smul_smul₀ hγ.ne']
  have hw_tend : Tendsto w atTop (𝓝 wBar) := by
    have heq_w : w = fun k ↦ γ_admm • x k := funext fun k ↦ by simp [x, hγ.ne']
    rw [heq_w]; exact tendsto_const_nhds.smul htend
  have hw_step : ∀ R' ∈ Set.Ioc 0 (γ_admm * R₀), ∀ k : ℕ,
      Metric.infDist (w k) (fixSet F_admm) ≤ R' →
        Metric.infDist (w (k + 1)) (fixSet F_admm) ≤ ρ_ub * Metric.infDist (w k) (fixSet F_admm) :=
    fun R' hR' k hkR ↦ by rw [hw k]; exact (hADMM R' hR').2.1.2.2.2 (w k) hkR
  have hlim_w : Tendsto (fun k : ℕ ↦ ‖w k - wBar‖) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (continuous_sub_right wBar).norm.continuousAt.tendsto.comp hw_tend
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim_w (γ_admm * R₀) (mul_pos hγ hR₀_pos)
  refine ⟨wBar, hwBar_fix, hw_tend, by simpa [wBar, hγ.ne'] using hxBar_mem,
    by simpa [wBar, hγ.ne'] using hxBar_min, hw_step, K₁, fun k hk ↦ ?_⟩
  have hdist_le : Metric.infDist (w k) (fixSet F_admm) ≤ γ_admm * R₀ := by
    have h1 : Metric.infDist (w k) (fixSet F_admm) ≤ ‖w k - wBar‖ := by
      simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem hwBar_fix
    have h2 : ‖w k - wBar‖ < γ_admm * R₀ := by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK₁ k hk
    exact h1.trans h2.le
  exact hw_step (γ_admm * R₀) ⟨mul_pos hγ hR₀_pos, le_rfl⟩ k hdist_le

/-- Simplified QP bounds at $\gamma_0 = \frac{1}{2}$: when $\gamma$ is chosen
so that $\gamma_0 := \gamma \lambda_{\max}(Q) = \frac{1}{2}$, `\eqref{eq:KDR_QP}` simplifies to
$K_{F_{DR}} \le \frac{3}{\alpha} \kappa^+(Q)$ and `\eqref{eq:rhoDR_QP}` simplifies to
$\rho_{F_{DR}} \le 1 - \frac{\alpha(1 - \alpha)}{18 \kappa^+(Q)^2}$ (in particular, $6 \kappa^+(Q)$
and $1 - \frac{1}{72 \kappa^+(Q)^2}$ for ADMM at $\alpha = \frac{1}{2}$). -/
theorem thm_QP_remark {m n : ℕ} (hn : 0 < n) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (c : Euc n)
    (hX_ne : (lpFeasibleSet A b).Nonempty) {γ α : ℝ} (hγ : 0 < γ)
    (hγ₀ : γ * qpLamMax Q = 1 / 2) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let κ := qpCond Q
    let K_rem := (3 / α) * κ
    let ρ_rem := 1 - α * (1 - α) / (18 * κ ^ 2)
    let F := qpDrOp A b Q c γ α
    0 < K_rem ∧ ρ_rem ∈ Set.Ico (0 : ℝ) 1 ∧
      ∃ R₀ > 0, ∀ R ∈ Set.Ioc 0 R₀,
        HasLocalErrorBound F R K_rem ∧ HasLinearConvergenceOn F R ρ_rem ∧
        tightErrorBoundConst F R ≤ K_rem := by
  dsimp only
  set κ := qpCond Q
  set K_rem := (3 / α) * κ
  set ρ_rem := 1 - α * (1 - α) / (18 * κ ^ 2)
  set F := qpDrOp A b Q c γ α
  obtain ⟨_, _, _, hcond, _⟩ := qp_spectrum_bounds_of_posDef hn hQ
  have hγ₀_lt : γ * qpLamMax Q < 1 := by linarith
  obtain ⟨_, _, R₀, hR₀_pos, hDR, _⟩ := thm_QP_drOp hn A b hQ c hX_ne hγ hγ₀_lt hα
  have hK_le : (1 / (2 * α)) * ((1 + (1 / 2 : ℝ)) / ((1 - 1 / 2) * (1 / 2))) * (κ - 1 / 2) ≤
      K_rem := by
    rw [show (1 / (2 * α)) * ((1 + (1 / 2 : ℝ)) / ((1 - 1 / 2) * (1 / 2))) * (κ - 1 / 2) =
      (3 / α) * (κ - 1 / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by norm_num) hα.1.le)
  have hκ_half : 0 < κ - 1 / 2 := by linarith
  have hρ_le : 1 - 2 * α * (1 - α) * (1 - (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 /
      ((1 + (1 / 2 : ℝ)) ^ 2 * (κ - 1 / 2) ^ 2) ≤ ρ_rem := by
    have heq_rem : 1 - 2 * α * (1 - α) * (1 - (1 / 2 : ℝ)) ^ 2 * (1 / 2 : ℝ) ^ 2 /
        ((1 + (1 / 2 : ℝ)) ^ 2 * (κ - 1 / 2) ^ 2) =
        1 - α * (1 - α) / (18 * (κ - 1 / 2) ^ 2) := by
      field_simp [hκ_half.ne']; ring
    rw [heq_rem]
    have hsq : 18 * (κ - 1 / 2) ^ 2 ≤ 18 * κ ^ 2 := by
      nlinarith [pow_le_pow_left₀ hκ_half.le (by linarith : κ - 1 / 2 ≤ κ) 2]
    have hnum : 0 ≤ α * (1 - α) := mul_nonneg hα.1.le (sub_pos.mpr hα.2).le
    have hden : 0 < 18 * (κ - 1 / 2) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_left hnum hden hsq
    dsimp only [ρ_rem]; linarith
  have hK_pos : 0 < K_rem := by dsimp only [K_rem]; have := hα.1; positivity
  have hρ0 : 0 ≤ ρ_rem := by
    have hnum : α * (1 - α) ≤ 1 := by nlinarith [hα.1, hα.2]
    have hden : 1 ≤ 18 * κ ^ 2 := by nlinarith
    have hdiv : α * (1 - α) / (18 * κ ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    dsimp only [ρ_rem]; linarith
  have hρ1 : ρ_rem < 1 := by
    have hpos : 0 < α * (1 - α) / (18 * κ ^ 2) := by
      have := hα.1; have := sub_pos.mpr hα.2; positivity
    dsimp only [ρ_rem]; linarith
  refine ⟨hK_pos, ⟨hρ0, hρ1⟩, R₀, hR₀_pos, fun R hR ↦ ?_⟩
  rw [hγ₀] at hDR
  obtain ⟨hEB, hLC, _, htight_ub⟩ := hDR R hR
  refine ⟨⟨hR.1, hK_pos, fun x hxR ↦ (hEB.2.2 x hxR).trans (mul_le_mul_of_nonneg_right hK_le
      (norm_nonneg _))⟩,
    ⟨hR.1, hρ0, hρ1, fun x hxR ↦ (hLC.2.2.2 x hxR).trans (mul_le_mul_of_nonneg_right hρ_le
      Metric.infDist_nonneg)⟩,
    htight_ub.trans hK_le⟩

end Papers.arxiv_2510_27540
