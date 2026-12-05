module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshiki Jikumaru, "On the governing
   equations of membrane O surfaces", arXiv:2510.19284 (v1), https://arxiv.org/abs/2510.19284.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Christoffel
public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.MeanCurvature
public import Papers.arxiv_2510_19284.PartialDerivatives

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvature Line Coordinates and Combescure Pairs

Formalization of the first part of Section 2 of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Conjugate nets and Combescure transformations**:
   coordinate-dependence predicates `DependsOnlyOnX` and `DependsOnlyOnY`, Combescure pairs
   `IsCombescurePair`, mixed-partial compatibility `combescure_cross_partials_eq`, and the
   conjugate-net hyperbolic equation `conjugate_net_rxy` (`\eqref{eq:A1A2}`, `main.tex:117-143`).
2. **Curvature line coordinates**:
   curvature line parametrizations `CurvatureLineSurface U` built on
   `ParametricSurface.firstFundForm`, `ParametricSurface.unitNormal`, and
   `ParametricSurface.normalCross`, with orthonormal moving frame `(X, Y, N)`, first fundamental
   form `firstFundForm_eq`, linear frame decomposition `eq_frame_linear_comb`, and `C²` /
   differentiability regularity of the unit normal `N`.

## Main declarations

- `Papers.arxiv_2510_19284.DependsOnlyOnX`, `Papers.arxiv_2510_19284.DependsOnlyOnY`,
  `Papers.arxiv_2510_19284.IsCombescurePair`,
  `Papers.arxiv_2510_19284.combescure_cross_partials_eq`,
  `Papers.arxiv_2510_19284.conjugate_net_rxy`.
- `Papers.arxiv_2510_19284.CurvatureLineSurface`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.N`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.H₀`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.K₀`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.firstFundForm_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.eq_frame_linear_comb`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.contDiffAt_N`.

## Source correspondence

- `main.tex` (`\label{sec:Preliminaries}`, `arXiv:2510.19284v1`):
  - Conjugate-net equation (Eq. `(1)`, `main.tex:117-129`): `conjugate_net_rxy`.
  - `\label{eq:A1A2}` (`main.tex:131-143`): `IsCombescurePair`, `combescure_cross_partials_eq`.
  - Orthonormal curvature line frame and first fundamental form (`main.tex:145-158`):
    `CurvatureLineSurface`, `CurvatureLineSurface.firstFundForm_eq`,
    `CurvatureLineSurface.inner_NN`, `CurvatureLineSurface.inner_XN`,
    `CurvatureLineSurface.inner_YN`, `CurvatureLineSurface.eq_frame_linear_comb`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Conjugate nets and Combescure transformations -/

/-- `f : Plane2 → ℝ` depends only on `x = p 0` on `U` (`∂f/∂y = 0` on `U`). -/
def DependsOnlyOnX (U : Set Plane2) (f : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U, partialY f pt = 0

theorem DependsOnlyOnX_def (U : Set Plane2) (f : Plane2 → ℝ) :
    DependsOnlyOnX U f ↔ ∀ pt ∈ U, partialY f pt = 0 :=
  Iff.rfl

/-- `g : Plane2 → ℝ` depends only on `y = p 1` on `U` (`∂g/∂x = 0` on `U`). -/
def DependsOnlyOnY (U : Set Plane2) (g : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U, partialX g pt = 0

theorem DependsOnlyOnY_def (U : Set Plane2) (g : Plane2 → ℝ) :
    DependsOnlyOnY U g ↔ ∀ pt ∈ U, partialX g pt = 0 :=
  Iff.rfl

/-- A conjugate-net rotation system `(A₁, A₂, p, q)` satisfying
`(A₁)_y = p A₂` and `(A₂)_x = q A₁` (`\eqref{eq:A1A2}`). -/
def IsCombescurePair (U : Set Plane2) (A₁ A₂ p q : Plane2 → ℝ) : Prop :=
  ∀ pt ∈ U, partialY A₁ pt = p pt * A₂ pt ∧ partialX A₂ pt = q pt * A₁ pt

theorem IsCombescurePair_def (U : Set Plane2) (A₁ A₂ p q : Plane2 → ℝ) :
    IsCombescurePair U A₁ A₂ p q ↔
      ∀ pt ∈ U, partialY A₁ pt = p pt * A₂ pt ∧ partialX A₂ pt = q pt * A₁ pt :=
  Iff.rfl

/-- Compatibility of a Combescure transformation `\overline{\mathbf{r}}` with
`\overline{\mathbf{r}}_x = \overline{A}_1 \mathbf{X}` and
`\overline{\mathbf{r}}_y = \overline{A}_2 \mathbf{Y}` (`main.tex:136-143`). -/
theorem combescure_cross_partials_eq {U : Set Plane2} {X Y : Plane2 → Space3}
    {A₁b A₂b p q : Plane2 → ℝ} {pt : Plane2} (hpt : pt ∈ U)
    (hX : DifferentiableAt ℝ X pt) (hY : DifferentiableAt ℝ Y pt)
    (hA₁ : DifferentiableAt ℝ A₁b pt) (hA₂ : DifferentiableAt ℝ A₂b pt)
    (hframe : partialY X pt = q pt • Y pt ∧ partialX Y pt = p pt • X pt)
    (hcomb : IsCombescurePair U A₁b A₂b p q) :
    partialY (fun z ↦ A₁b z • X z) pt = partialX (fun z ↦ A₂b z • Y z) pt := by
  rw [partialY_smul hA₁ hX, partialX_smul hA₂ hY, (hcomb pt hpt).1, (hcomb pt hpt).2,
    hframe.1, hframe.2, smul_smul, smul_smul, mul_comm (p pt), mul_comm (q pt), add_comm]

/-- **Conjugate-net equation** `r_{xy} = (\log A_1)_y r_x + (\log A_2)_x r_y`
(`main.tex:117-129`, Eq. `(1)`). -/
theorem conjugate_net_rxy {U : Set Plane2} {r X Y : Plane2 → Space3}
    {A₁ A₂ p q : Plane2 → ℝ} {pt : Plane2} (hpt : pt ∈ U) (hU : IsOpen U)
    (hX : DifferentiableAt ℝ X pt) (hA₁ : DifferentiableAt ℝ A₁ pt)
    (hA₁0 : A₁ pt ≠ 0) (hA₂0 : A₂ pt ≠ 0)
    (hrx : ∀ z ∈ U, partialX r z = A₁ z • X z)
    (hry : ∀ z ∈ U, partialY r z = A₂ z • Y z)
    (hXy : partialY X pt = q pt • Y pt)
    (hcomb : IsCombescurePair U A₁ A₂ p q) :
    partialXY r pt =
      (partialY A₁ pt / A₁ pt) • partialX r pt +
        (partialX A₂ pt / A₂ pt) • partialY r pt := by
  have hrx_ev : partialX r =ᶠ[nhds pt] fun z ↦ A₁ z • X z := by
    filter_upwards [hU.mem_nhds hpt] with z hz using hrx z hz
  have hxy : partialXY r pt = partialY (fun z ↦ A₁ z • X z) pt := by
    rw [partialXY_def, partialY_def, hrx_ev.fderiv_eq, ← partialY_def]
  rw [hxy, partialY_smul hA₁ hX, hXy, smul_smul, mul_comm (A₁ pt) (q pt), ← (hcomb pt hpt).2,
    hrx pt hpt, hry pt hpt, smul_smul, smul_smul, div_mul_cancel₀ _ hA₁0,
    div_mul_cancel₀ _ hA₂0]

/-! ### Curvature line coordinates and moving frame -/

/-- A surface `r : Plane2 → Space3` parametrized in orthonormal curvature line coordinates on
an open domain `U : Set Plane2`, with Lamé coefficients `A₁, A₂`, rotation coefficients `p, q`,
principal curvatures `κ₁, κ₂`, and third-fundamental-form coefficients
`H₀ = -κ₁ A₁` and `K₀ = -κ₂ A₂`. -/
structure CurvatureLineSurface (U : Set Plane2) where
  /-- Surface parametrization `r(x, y)`. -/
  r : Plane2 → Space3
  /-- Unit tangent vector field `X` along `x`-coordinate curves. -/
  X : Plane2 → Space3
  /-- Unit tangent vector field `Y` along `y`-coordinate curves. -/
  Y : Plane2 → Space3
  /-- First Lamé coefficient `A₁`. -/
  A₁ : Plane2 → ℝ
  /-- Second Lamé coefficient `A₂`. -/
  A₂ : Plane2 → ℝ
  /-- First rotation coefficient `p = (A₁)_y / A₂`. -/
  p : Plane2 → ℝ
  /-- Second rotation coefficient `q = (A₂)_x / A₁`. -/
  q : Plane2 → ℝ
  /-- First principal curvature `κ₁`. -/
  κ₁ : Plane2 → ℝ
  /-- Second principal curvature `κ₂`. -/
  κ₂ : Plane2 → ℝ
  /-- `U` is open in `Plane2`. -/
  isOpen_U : IsOpen U
  /-- `r` is `C²` on `U`. -/
  contDiff_r : ContDiffOn ℝ 2 r U
  /-- `X` is `C²` on `U`. -/
  contDiff_X : ContDiffOn ℝ 2 X U
  /-- `Y` is `C²` on `U`. -/
  contDiff_Y : ContDiffOn ℝ 2 Y U
  /-- `A₁, A₂, p, q, κ₁, κ₂` are `C²` on `U`. -/
  contDiff_A₁ : ContDiffOn ℝ 2 A₁ U
  contDiff_A₂ : ContDiffOn ℝ 2 A₂ U
  contDiff_p : ContDiffOn ℝ 2 p U
  contDiff_q : ContDiffOn ℝ 2 q U
  contDiff_κ₁ : ContDiffOn ℝ 2 κ₁ U
  contDiff_κ₂ : ContDiffOn ℝ 2 κ₂ U
  /-- Nondegeneracy `A₁ > 0` and `A₂ > 0` on `U`. -/
  A₁_pos : ∀ pt ∈ U, 0 < A₁ pt
  A₂_pos : ∀ pt ∈ U, 0 < A₂ pt
  /-- `X` has unit Euclidean norm on `U`. -/
  inner_XX : ∀ pt ∈ U, inner ℝ (X pt) (X pt) = 1
  /-- `Y` has unit Euclidean norm on `U`. -/
  inner_YY : ∀ pt ∈ U, inner ℝ (Y pt) (Y pt) = 1
  /-- Coordinate lines are orthogonal (`X · Y = 0`). -/
  inner_XY : ∀ pt ∈ U, inner ℝ (X pt) (Y pt) = 0
  /-- Tangent decomposition `r_x = A₁ X` and `r_y = A₂ Y`. -/
  rx_eq : ∀ pt ∈ U, partialX r pt = A₁ pt • X pt
  ry_eq : ∀ pt ∈ U, partialY r pt = A₂ pt • Y pt
  /-- Frame derivative equations `X_y = q Y` and `Y_x = p X`. -/
  Xy_eq : ∀ pt ∈ U, partialY X pt = q pt • Y pt
  Yx_eq : ∀ pt ∈ U, partialX Y pt = p pt • X pt
  /-- Lamé compatibility `(A₁)_y = p A₂` and `(A₂)_x = q A₁`. -/
  A₁y_eq : ∀ pt ∈ U, partialY A₁ pt = p pt * A₂ pt
  A₂x_eq : ∀ pt ∈ U, partialX A₂ pt = q pt * A₁ pt
  /-- Weingarten equations `N_x = (-κ₁ A₁) X` and `N_y = (-κ₂ A₂) Y`. -/
  Nx_eq : ∀ pt ∈ U,
    partialX (ParametricSurface.unitNormal r) pt = (-κ₁ pt * A₁ pt) • X pt
  Ny_eq : ∀ pt ∈ U,
    partialY (ParametricSurface.unitNormal r) pt = (-κ₂ pt * A₂ pt) • Y pt
  /-- Mainardi–Codazzi equations `(H₀)_y = p K₀` and `(K₀)_x = q H₀`. -/
  H₀y_eq : ∀ pt ∈ U,
    partialY (fun z ↦ -κ₁ z * A₁ z) pt = p pt * (-κ₂ pt * A₂ pt)
  K₀x_eq : ∀ pt ∈ U,
    partialX (fun z ↦ -κ₂ z * A₂ z) pt = q pt * (-κ₁ pt * A₁ pt)

namespace CurvatureLineSurface

variable {U : Set Plane2} (S : CurvatureLineSurface U)

/-- Unit normal vector field `N = ParametricSurface.unitNormal S.r`. -/
def N (pt : Plane2) : Space3 := ParametricSurface.unitNormal S.r pt

/-- Third fundamental form coefficient `H₀ = -κ₁ A₁` (`main.tex:156`). -/
def H₀ (pt : Plane2) : ℝ := -S.κ₁ pt * S.A₁ pt

/-- Third fundamental form coefficient `K₀ = -κ₂ A₂` (`main.tex:157`). -/
def K₀ (pt : Plane2) : ℝ := -S.κ₂ pt * S.A₂ pt

theorem N_def (pt : Plane2) : S.N pt = ParametricSurface.unitNormal S.r pt := by rfl
theorem H₀_def (pt : Plane2) : S.H₀ pt = -S.κ₁ pt * S.A₁ pt := by rfl
theorem K₀_def (pt : Plane2) : S.K₀ pt = -S.κ₂ pt * S.A₂ pt := by rfl

/-- `A₁ pt ≠ 0` on `U`. -/
theorem A₁_ne_zero {pt : Plane2} (hpt : pt ∈ U) : S.A₁ pt ≠ 0 :=
  (S.A₁_pos pt hpt).ne'

/-- `A₂ pt ≠ 0` on `U`. -/
theorem A₂_ne_zero {pt : Plane2} (hpt : pt ∈ U) : S.A₂ pt ≠ 0 :=
  (S.A₂_pos pt hpt).ne'

/-- `paramTangent S.r pt 0 = A₁ pt • X pt`. -/
theorem paramTangent_zero {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.paramTangent S.r pt 0 = S.A₁ pt • S.X pt := by
  rw [ParametricSurface.paramTangent_def, ← partialX_def]
  exact S.rx_eq pt hpt

/-- `paramTangent S.r pt 1 = A₂ pt • Y pt`. -/
theorem paramTangent_one {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.paramTangent S.r pt 1 = S.A₂ pt • S.Y pt := by
  rw [ParametricSurface.paramTangent_def, ← partialY_def]
  exact S.ry_eq pt hpt

/-- **First fundamental form in curvature line coordinates**:
`firstFundForm S.r pt = ![![A₁^2, 0], ![0, A₂^2]]` (`main.tex:153`). -/
theorem firstFundForm_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.firstFundForm S.r pt =
      !![(S.A₁ pt) ^ 2, 0; 0, (S.A₂ pt) ^ 2] := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hXY := S.inner_XY pt hpt
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  have hT0 := S.paramTangent_zero hpt
  have hT1 := S.paramTangent_one hpt
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ParametricSurface.firstFundForm_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hT0, real_inner_smul_left, real_inner_smul_right, hXX]; ring
  · rw [hT0, hT1, real_inner_smul_left, real_inner_smul_right, hXY]; ring
  · rw [hT1, hT0, real_inner_smul_left, real_inner_smul_right, hYX]; ring
  · rw [hT1, real_inner_smul_left, real_inner_smul_right, hYY]; ring

/-- `normalCross S.r pt ≠ 0` at every point `pt ∈ U`. -/
theorem normalCross_ne_zero {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.normalCross S.r pt ≠ 0 := by
  rw [← ParametricSurface.firstFundForm_det_pos_iff, S.firstFundForm_eq hpt, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, sub_zero]
  have h1 := S.A₁_pos pt hpt
  have h2 := S.A₂_pos pt hpt
  positivity

/-- `S.N pt` has unit Euclidean norm on `U`. -/
theorem inner_NN {pt : Plane2} (hpt : pt ∈ U) :
    inner ℝ (S.N pt) (S.N pt) = 1 :=
  ParametricSurface.inner_self_unitNormal_of_ne_zero (S.normalCross_ne_zero hpt)

/-- `X` and `N` are orthogonal on `U`. -/
theorem inner_XN {pt : Plane2} (hpt : pt ∈ U) :
    inner ℝ (S.X pt) (S.N pt) = 0 := by
  have h0 : inner ℝ (ParametricSurface.paramTangent S.r pt 0) (S.N pt) = 0 :=
    ParametricSurface.inner_paramTangent_unitNormal S.r pt 0
  rw [S.paramTangent_zero hpt, real_inner_smul_left] at h0
  exact (mul_eq_zero.mp h0).resolve_left (S.A₁_ne_zero hpt)

/-- `Y` and `N` are orthogonal on `U`. -/
theorem inner_YN {pt : Plane2} (hpt : pt ∈ U) :
    inner ℝ (S.Y pt) (S.N pt) = 0 := by
  have h1 : inner ℝ (ParametricSurface.paramTangent S.r pt 1) (S.N pt) = 0 :=
    ParametricSurface.inner_paramTangent_unitNormal S.r pt 1
  rw [S.paramTangent_one hpt, real_inner_smul_left] at h1
  exact (mul_eq_zero.mp h1).resolve_left (S.A₂_ne_zero hpt)

/-- `(X pt, Y pt, N pt)` spans `Space3` at every `pt ∈ U`. -/
theorem span_frame_eq_top {pt : Plane2} (hpt : pt ∈ U) :
    Submodule.span ℝ (Set.range ![S.X pt, S.Y pt, S.N pt]) = ⊤ := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hNN := S.inner_NN hpt
  have hXY := S.inner_XY pt hpt
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  have hXN := S.inner_XN hpt
  have hNX : inner ℝ (S.N pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXN
  have hYN := S.inner_YN hpt
  have hNY : inner ℝ (S.N pt) (S.Y pt) = 0 := (real_inner_comm _ _).trans hYN
  have hli : LinearIndependent ℝ ![S.X pt, S.Y pt, S.N pt] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • S.X pt + c 1 • S.Y pt + c 2 • S.N pt = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hc0 : c 0 = 0 := by
      have h := congrArg (inner ℝ (S.X pt)) hsum
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right,
        hXX, hXY, hXN] at h
      linarith
    have hc1 : c 1 = 0 := by
      have h := congrArg (inner ℝ (S.Y pt)) hsum
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right,
        hYX, hYY, hYN] at h
      linarith
    have hc2 : c 2 = 0 := by
      have h := congrArg (inner ℝ (S.N pt)) hsum
      simp only [inner_add_right, inner_zero_right, real_inner_smul_right,
        hNX, hNY, hNN] at h
      linarith
    intro i; fin_cases i <;> assumption
  exact hli.span_eq_top_of_card_eq_finrank (by simp)

/-- Any vector `v : Space3` decomposes in the orthonormal frame `(X pt, Y pt, N pt)`. -/
theorem eq_frame_linear_comb {pt : Plane2} (hpt : pt ∈ U) (v : Space3) :
    v = inner ℝ v (S.X pt) • S.X pt + inner ℝ v (S.Y pt) • S.Y pt +
      inner ℝ v (S.N pt) • S.N pt := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hNN := S.inner_NN hpt
  have hXY := S.inner_XY pt hpt
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  have hXN := S.inner_XN hpt
  have hNX : inner ℝ (S.N pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXN
  have hYN := S.inner_YN hpt
  have hNY : inner ℝ (S.N pt) (S.Y pt) = 0 := (real_inner_comm _ _).trans hYN
  let d := v - (inner ℝ v (S.X pt) • S.X pt + inner ℝ v (S.Y pt) • S.Y pt +
    inner ℝ v (S.N pt) • S.N pt)
  have hd_X : inner ℝ (S.X pt) d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (S.X pt) v, hXX, hXY, hXN]
    ring
  have hd_Y : inner ℝ (S.Y pt) d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (S.Y pt) v, hYX, hYY, hYN]
    ring
  have hd_N : inner ℝ (S.N pt) d = 0 := by
    simp only [d, inner_sub_right, inner_add_right, real_inner_smul_right,
      real_inner_comm (S.N pt) v, hNX, hNY, hNN]
    ring
  have hd_all : ∀ w : Space3, inner ℝ w d = 0 := by
    intro w
    have hw : w ∈ Submodule.span ℝ (Set.range ![S.X pt, S.Y pt, S.N pt]) := by
      rw [S.span_frame_eq_top hpt]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hmem =>
        rcases hmem with ⟨i, rfl⟩
        fin_cases i <;> [exact hd_X; exact hd_Y; exact hd_N]
    | zero => simp
    | add _ _ _ _ hx hy => simp [inner_add_left, hx, hy]
    | smul _ _ _ hx => simp [real_inner_smul_left, hx]
  exact sub_eq_zero.mp (ext_inner_left ℝ fun w ↦ by rw [hd_all w, inner_zero_right])

/-- Differentiability of `S.X` at `pt ∈ U`. -/
theorem differentiableAt_X {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.X pt :=
  (S.contDiff_X.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.Y` at `pt ∈ U`. -/
theorem differentiableAt_Y {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.Y pt :=
  (S.contDiff_Y.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.r` at `pt ∈ U`. -/
theorem differentiableAt_r {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.r pt :=
  (S.contDiff_r.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.A₁` at `pt ∈ U`. -/
theorem differentiableAt_A₁ {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.A₁ pt :=
  (S.contDiff_A₁.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.A₂` at `pt ∈ U`. -/
theorem differentiableAt_A₂ {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.A₂ pt :=
  (S.contDiff_A₂.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.p` at `pt ∈ U`. -/
theorem differentiableAt_p {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.p pt :=
  (S.contDiff_p.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.q` at `pt ∈ U`. -/
theorem differentiableAt_q {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.q pt :=
  (S.contDiff_q.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)

/-- Differentiability of `S.H₀` at `pt ∈ U`. -/
theorem differentiableAt_H₀ {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.H₀ pt := by
  have h1 := (S.contDiff_κ₁.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)
  exact h1.neg.mul (S.differentiableAt_A₁ hpt)

/-- Differentiability of `S.K₀` at `pt ∈ U`. -/
theorem differentiableAt_K₀ {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.K₀ pt := by
  have h2 := (S.contDiff_κ₂.contDiffAt (S.isOpen_U.mem_nhds hpt)).differentiableAt (by simp)
  exact h2.neg.mul (S.differentiableAt_A₂ hpt)

/-- `S.N` is `C²` at every `pt ∈ U`. -/
theorem contDiffAt_N {pt : Plane2} (hpt : pt ∈ U) : ContDiffAt ℝ 2 S.N pt := by
  have hU := S.isOpen_U.mem_nhds hpt
  have hA₁ : ContDiffAt ℝ 2 S.A₁ pt := S.contDiff_A₁.contDiffAt hU
  have hA₂ : ContDiffAt ℝ 2 S.A₂ pt := S.contDiff_A₂.contDiffAt hU
  have hX : ContDiffAt ℝ 2 S.X pt := S.contDiff_X.contDiffAt hU
  have hY : ContDiffAt ℝ 2 S.Y pt := S.contDiff_Y.contDiffAt hU
  have hT0 : ContDiffAt ℝ 2 (fun z ↦ S.A₁ z • S.X z) pt := hA₁.smul hX
  have hT1 : ContDiffAt ℝ 2 (fun z ↦ S.A₂ z • S.Y z) pt := hA₂.smul hY
  let nc : Plane2 → Space3 := fun z ↦
    toLp 2 (ofLp (S.A₁ z • S.X z) ⨯₃ ofLp (S.A₂ z • S.Y z))
  have hnc_eq : ∀ᶠ z in nhds pt, ParametricSurface.normalCross S.r z = nc z := by
    filter_upwards [hU] with z hz
    simp [nc, ParametricSurface.normalCross_def, S.paramTangent_zero hz, S.paramTangent_one hz]
  have hnc_cd : ContDiffAt ℝ 2 nc pt := by
    have h0 : ContDiffAt ℝ 2 (fun z ↦ ofLp (S.A₁ z • S.X z)) pt :=
      ContDiffAt.comp pt
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.contDiffAt hT0
    have h1 : ContDiffAt ℝ 2 (fun z ↦ ofLp (S.A₂ z • S.Y z)) pt :=
      ContDiffAt.comp pt
        (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toContinuousLinearEquiv.contDiff.contDiffAt hT1
    have hcross : ContDiffAt ℝ 2 (fun z ↦ ofLp (S.A₁ z • S.X z) ⨯₃ ofLp (S.A₂ z • S.Y z)) pt := by
      rw [contDiffAt_pi]
      intro i
      fin_cases i <;> dsimp [cross_apply]
      · exact ((contDiffAt_pi.mp h0 1).mul (contDiffAt_pi.mp h1 2)).sub
          ((contDiffAt_pi.mp h0 2).mul (contDiffAt_pi.mp h1 1))
      · exact ((contDiffAt_pi.mp h0 2).mul (contDiffAt_pi.mp h1 0)).sub
          ((contDiffAt_pi.mp h0 0).mul (contDiffAt_pi.mp h1 2))
      · exact ((contDiffAt_pi.mp h0 0).mul (contDiffAt_pi.mp h1 1)).sub
          ((contDiffAt_pi.mp h0 1).mul (contDiffAt_pi.mp h1 0))
    exact ContDiffAt.comp pt
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.contDiff.contDiffAt hcross
  have hnc_cd' : ContDiffAt ℝ 2 (ParametricSurface.normalCross S.r) pt :=
    hnc_cd.congr_of_eventuallyEq hnc_eq
  have hnorm_cd : ContDiffAt ℝ 2 (fun z ↦ ‖ParametricSurface.normalCross S.r z‖) pt :=
    hnc_cd'.norm ℝ (S.normalCross_ne_zero hpt)
  exact (hnorm_cd.inv (norm_ne_zero_iff.mpr (S.normalCross_ne_zero hpt))).smul hnc_cd'

/-- Differentiability of `S.N` at `pt ∈ U`. -/
theorem differentiableAt_N {pt : Plane2} (hpt : pt ∈ U) : DifferentiableAt ℝ S.N pt :=
  (S.contDiffAt_N hpt).differentiableAt (by simp)

end CurvatureLineSurface

end Papers.arxiv_2510_19284

end
