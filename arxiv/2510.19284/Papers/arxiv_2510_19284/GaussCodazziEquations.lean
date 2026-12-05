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

public import Papers.arxiv_2510_19284.CurvatureLineSurfaces

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gauss, Weingarten, and Mainardi–Codazzi Equations in Curvature Line Coordinates

Formalization of the second part of Section 2 (`\label{sec:Preliminaries}`, `main.tex:117-196`)
of Yoshiki Jikumaru, *On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Conjugate-net equation (`rxy_eq`, Eq. `(1)`)** and **fundamental forms**:
   `secondFundFormMat_eq`, third fundamental form `thirdFundForm_eq` (Eq. `(8)`),
   `weingartenMatrix_eq`, `gaussCurvature_eq`, and `meanCurvature_eq`.
2. **Mainardi–Codazzi and Gauss–Weingarten equations**:
   rotation coefficients `p_eq_A₁y_div_A₂`, `q_eq_A₂x_div_A₁`, `p_eq_H₀y_div_K₀`,
   `q_eq_K₀x_div_H₀`, Gauss–Weingarten frame derivatives `Xx_eq` and `Yy_eq`, and the Gauss
   compatibility equation `gauss_equation` (`p_y + q_x + H₀ K₀ = 0`, `\eqref{eq:Gauss_eqn}`).

## Main declarations

- `Papers.arxiv_2510_19284.CurvatureLineSurface.rxy_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.secondFundFormMat_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.thirdFundForm_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.weingartenMatrix_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.gaussCurvature_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.meanCurvature_eq`.
- `Papers.arxiv_2510_19284.CurvatureLineSurface.p_eq_A₁y_div_A₂`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.q_eq_A₂x_div_A₁`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.p_eq_H₀y_div_K₀`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.q_eq_K₀x_div_H₀`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.Xx_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.Yy_eq`,
  `Papers.arxiv_2510_19284.CurvatureLineSurface.gauss_equation`.

## Source correspondence

- `main.tex` (`\label{sec:Preliminaries}`, `arXiv:2510.19284v1`):
  - Conjugate-net equation (Eq. `(1)`, `main.tex:117-129`): `CurvatureLineSurface.rxy_eq`.
  - Second and third fundamental forms, principal curvatures (Eq. `(8)`, `main.tex:156-163`):
    `CurvatureLineSurface.secondFundFormMat_eq`, `CurvatureLineSurface.thirdFundForm_eq`,
    `CurvatureLineSurface.weingartenMatrix_eq`, `CurvatureLineSurface.gaussCurvature_eq`,
    `CurvatureLineSurface.meanCurvature_eq`.
  - `\label{eq:Mainardi_Codazzi}`, `\label{eq:Gauss_eqn}`:
    `CurvatureLineSurface.p_eq_A₁y_div_A₂`, `CurvatureLineSurface.q_eq_A₂x_div_A₁`,
    `CurvatureLineSurface.p_eq_H₀y_div_K₀`, `CurvatureLineSurface.q_eq_K₀x_div_H₀`,
    `CurvatureLineSurface.Xx_eq`, `CurvatureLineSurface.Yy_eq`,
    `CurvatureLineSurface.gauss_equation`.

## Formalization Notes

None.
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

namespace CurvatureLineSurface

variable {U : Set Plane2} (S : CurvatureLineSurface U)

private lemma N_eq_unitNormal : S.N = ParametricSurface.unitNormal S.r :=
  funext S.N_def

private lemma Nx_eq_H₀ {pt : Plane2} (hpt : pt ∈ U) :
    partialX S.N pt = S.H₀ pt • S.X pt := by
  rw [S.N_eq_unitNormal, S.Nx_eq pt hpt, S.H₀_def]

private lemma Ny_eq_K₀ {pt : Plane2} (hpt : pt ∈ U) :
    partialY S.N pt = S.K₀ pt • S.Y pt := by
  rw [S.N_eq_unitNormal, S.Ny_eq pt hpt, S.K₀_def]

/-- **Conjugate-net equation** `r_{xy} = ((A₁)_y / A₁) r_x + ((A₂)_x / A₂) r_y`
on a curvature line surface (`main.tex:117-129`, Eq. `(1)`). -/
theorem rxy_eq {pt : Plane2} (hpt : pt ∈ U) :
    partialXY S.r pt =
      (partialY S.A₁ pt / S.A₁ pt) • partialX S.r pt +
        (partialX S.A₂ pt / S.A₂ pt) • partialY S.r pt :=
  conjugate_net_rxy hpt S.isOpen_U (S.differentiableAt_X hpt) (S.differentiableAt_A₁ hpt)
    (S.A₁_ne_zero hpt) (S.A₂_ne_zero hpt) S.rx_eq S.ry_eq (S.Xy_eq pt hpt)
    ((IsCombescurePair_def U S.A₁ S.A₂ S.p S.q).mpr
      fun z hz ↦ ⟨S.A₁y_eq z hz, S.A₂x_eq z hz⟩)

/-- **Third fundamental form in curvature line coordinates**:
`firstFundForm S.N pt = ![![H₀^2, 0], ![0, K₀^2]]` (`main.tex:159`, Eq. `(8)`). -/
theorem thirdFundForm_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.firstFundForm S.N pt =
      !![(S.H₀ pt) ^ 2, 0; 0, (S.K₀ pt) ^ 2] := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hXY := S.inner_XY pt hpt
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  have hT0 : ParametricSurface.paramTangent S.N pt 0 = S.H₀ pt • S.X pt := by
    rw [ParametricSurface.paramTangent_def, ← partialX_def, S.Nx_eq_H₀ hpt]
  have hT1 : ParametricSurface.paramTangent S.N pt 1 = S.K₀ pt • S.Y pt := by
    rw [ParametricSurface.paramTangent_def, ← partialY_def, S.Ny_eq_K₀ hpt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ParametricSurface.firstFundForm_apply, Matrix.of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [hT0, real_inner_smul_left, real_inner_smul_right, hXX]; ring
  · rw [hT0, hT1, real_inner_smul_left, real_inner_smul_right, hXY]; ring
  · rw [hT1, hT0, real_inner_smul_left, real_inner_smul_right, hYX]; ring
  · rw [hT1, real_inner_smul_left, real_inner_smul_right, hYY]; ring

/-- **Second fundamental form in curvature line coordinates**:
`secondFundFormMat S.r pt = ![![-A₁ H₀, 0], ![0, -A₂ K₀]]` (`main.tex:156-163`). -/
theorem secondFundFormMat_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.secondFundFormMat S.r pt =
      !![-S.A₁ pt * S.H₀ pt, 0; 0, -S.A₂ pt * S.K₀ pt] := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hXY := S.inner_XY pt hpt
  have hNdiff := S.differentiableAt_N hpt
  have hT0diff : DifferentiableAt ℝ (fun z ↦ ParametricSurface.paramTangent S.r z 0) pt :=
    ((S.differentiableAt_A₁ hpt).smul (S.differentiableAt_X hpt)).congr_of_eventuallyEq
      (by filter_upwards [S.isOpen_U.mem_nhds hpt] with z hz using S.paramTangent_zero hz)
  have hT1diff : DifferentiableAt ℝ (fun z ↦ ParametricSurface.paramTangent S.r z 1) pt :=
    ((S.differentiableAt_A₂ hpt).smul (S.differentiableAt_Y hpt)).congr_of_eventuallyEq
      (by filter_upwards [S.isOpen_U.mem_nhds hpt] with z hz using S.paramTangent_one hz)
  have h00 : inner ℝ (ParametricSurface.paramSecondDeriv S.r pt 0 0) (S.N pt) =
      -S.A₁ pt * S.H₀ pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ)
      (hasDerivAt_lineX hT0diff) (hasDerivAt_lineX hNdiff)
    have hconst : (fun t : ℝ ↦ inner ℝ
        (ParametricSurface.paramTangent S.r (pt + t • EuclideanSpace.single 0 1) 0)
        (S.N (pt + t • EuclideanSpace.single 0 1))) = fun _ ↦ (0 : ℝ) := by
      funext t; rw [S.N_def]; exact ParametricSurface.inner_paramTangent_unitNormal S.r _ 0
    have h0 := hd.unique (hconst ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hp00 : partialX (fun z ↦ ParametricSurface.paramTangent S.r z 0) pt =
        ParametricSurface.paramSecondDeriv S.r pt 0 0 := by
      rw [partialX_def, ParametricSurface.paramSecondDeriv_def]
    simp only [zero_smul, add_zero] at h0
    rw [hp00, S.paramTangent_zero hpt, S.Nx_eq_H₀ hpt, real_inner_smul_left,
      real_inner_smul_right, hXX] at h0
    linarith
  have h10 : inner ℝ (ParametricSurface.paramSecondDeriv S.r pt 1 0) (S.N pt) = 0 := by
    have hd := HasDerivAt.inner (𝕜 := ℝ)
      (hasDerivAt_lineY hT0diff) (hasDerivAt_lineY hNdiff)
    have hconst : (fun t : ℝ ↦ inner ℝ
        (ParametricSurface.paramTangent S.r (pt + t • EuclideanSpace.single 1 1) 0)
        (S.N (pt + t • EuclideanSpace.single 1 1))) = fun _ ↦ (0 : ℝ) := by
      funext t; rw [S.N_def]; exact ParametricSurface.inner_paramTangent_unitNormal S.r _ 0
    have h0 := hd.unique (hconst ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hp10 : partialY (fun z ↦ ParametricSurface.paramTangent S.r z 0) pt =
        ParametricSurface.paramSecondDeriv S.r pt 1 0 := by
      rw [partialY_def, ParametricSurface.paramSecondDeriv_def]
    simp only [zero_smul, add_zero] at h0
    rw [hp10, S.paramTangent_zero hpt, S.Ny_eq_K₀ hpt, real_inner_smul_left,
      real_inner_smul_right, hXY] at h0
    linarith
  have h01 : inner ℝ (ParametricSurface.paramSecondDeriv S.r pt 0 1) (S.N pt) = 0 := by
    have hsymm := ParametricSurface.secondFundFormMat_isSymm
      (S.contDiff_r.contDiffAt (S.isOpen_U.mem_nhds hpt))
    have h := congrFun (congrFun hsymm 1) 0
    have h10' : inner ℝ (ParametricSurface.paramSecondDeriv S.r pt 1 0)
        (ParametricSurface.unitNormal S.r pt) = 0 := by
      rw [← S.N_def]; exact h10
    rw [S.N_def]
    simpa [ParametricSurface.secondFundFormMat_apply] using h.trans h10'
  have h11 : inner ℝ (ParametricSurface.paramSecondDeriv S.r pt 1 1) (S.N pt) =
      -S.A₂ pt * S.K₀ pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ)
      (hasDerivAt_lineY hT1diff) (hasDerivAt_lineY hNdiff)
    have hconst : (fun t : ℝ ↦ inner ℝ
        (ParametricSurface.paramTangent S.r (pt + t • EuclideanSpace.single 1 1) 1)
        (S.N (pt + t • EuclideanSpace.single 1 1))) = fun _ ↦ (0 : ℝ) := by
      funext t; rw [S.N_def]; exact ParametricSurface.inner_paramTangent_unitNormal S.r _ 1
    have h0 := hd.unique (hconst ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hp11 : partialY (fun z ↦ ParametricSurface.paramTangent S.r z 1) pt =
        ParametricSurface.paramSecondDeriv S.r pt 1 1 := by
      rw [partialY_def, ParametricSurface.paramSecondDeriv_def]
    simp only [zero_smul, add_zero] at h0
    rw [hp11, S.paramTangent_one hpt, S.Ny_eq_K₀ hpt, real_inner_smul_left,
      real_inner_smul_right, hYY] at h0
    linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ParametricSurface.secondFundFormMat_apply, Matrix.of_apply,
      Matrix.cons_val', ← S.N_def]
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **Weingarten matrix in curvature line coordinates**:
`weingartenMatrix S.r pt = ![![-κ₁, 0], ![0, -κ₂]]`. -/
theorem weingartenMatrix_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.weingartenMatrix S.r pt = !![-S.κ₁ pt, 0; 0, -S.κ₂ pt] := by
  have hdet : IsUnit (ParametricSurface.firstFundForm S.r pt).det :=
    (ParametricSurface.isUnit_firstFundForm_det_iff S.r pt).mpr (S.normalCross_ne_zero hpt)
  have hmul : ParametricSurface.firstFundForm S.r pt *
      ParametricSurface.weingartenMatrix S.r pt =
      ParametricSurface.firstFundForm S.r pt * !![-S.κ₁ pt, 0; 0, -S.κ₂ pt] := by
    rw [ParametricSurface.weingartenMatrix_def, Matrix.neg_mul, Matrix.mul_neg,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
      S.firstFundForm_eq hpt, S.secondFundFormMat_eq hpt, S.H₀_def, S.K₀_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  calc
    ParametricSurface.weingartenMatrix S.r pt
      = 1 * ParametricSurface.weingartenMatrix S.r pt := (Matrix.one_mul _).symm
    _ = ((ParametricSurface.firstFundForm S.r pt)⁻¹ *
          ParametricSurface.firstFundForm S.r pt) *
          ParametricSurface.weingartenMatrix S.r pt := by
        rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (ParametricSurface.firstFundForm S.r pt)⁻¹ *
          (ParametricSurface.firstFundForm S.r pt *
            ParametricSurface.weingartenMatrix S.r pt) := Matrix.mul_assoc _ _ _
    _ = (ParametricSurface.firstFundForm S.r pt)⁻¹ *
          (ParametricSurface.firstFundForm S.r pt * !![-S.κ₁ pt, 0; 0, -S.κ₂ pt]) := by
        rw [hmul]
    _ = ((ParametricSurface.firstFundForm S.r pt)⁻¹ *
          ParametricSurface.firstFundForm S.r pt) * !![-S.κ₁ pt, 0; 0, -S.κ₂ pt] :=
        (Matrix.mul_assoc _ _ _).symm
    _ = !![-S.κ₁ pt, 0; 0, -S.κ₂ pt] := by
        rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- **Gaussian curvature in curvature line coordinates**:
`ParametricSurface.gaussCurvature S.r pt = κ₁ pt * κ₂ pt`. -/
theorem gaussCurvature_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.gaussCurvature S.r pt = S.κ₁ pt * S.κ₂ pt := by
  rw [ParametricSurface.gaussCurvature_def, S.weingartenMatrix_eq hpt, Matrix.det_fin_two]
  simp

/-- **Mean curvature in curvature line coordinates**:
`ParametricSurface.meanCurvature S.r pt = (κ₁ pt + κ₂ pt) / 2`. -/
theorem meanCurvature_eq {pt : Plane2} (hpt : pt ∈ U) :
    ParametricSurface.meanCurvature S.r pt = (S.κ₁ pt + S.κ₂ pt) / 2 := by
  rw [ParametricSurface.meanCurvature_def, S.weingartenMatrix_eq hpt, Matrix.trace_fin_two]
  simp
  ring

/-- `p = (A₁)_y / A₂` on `U` (`\eqref{eq:Mainardi_Codazzi_2}`). -/
theorem p_eq_A₁y_div_A₂ {pt : Plane2} (hpt : pt ∈ U) :
    S.p pt = partialY S.A₁ pt / S.A₂ pt := by
  rw [S.A₁y_eq pt hpt, mul_div_cancel_right₀ _ (S.A₂_ne_zero hpt)]

/-- `q = (A₂)_x / A₁` on `U` (`\eqref{eq:Mainardi_Codazzi_2}`). -/
theorem q_eq_A₂x_div_A₁ {pt : Plane2} (hpt : pt ∈ U) :
    S.q pt = partialX S.A₂ pt / S.A₁ pt := by
  rw [S.A₂x_eq pt hpt, mul_div_cancel_right₀ _ (S.A₁_ne_zero hpt)]

/-- `p = (H₀)_y / K₀` when `K₀ ≠ 0` (`\eqref{eq:Mainardi_Codazzi_2}`). -/
theorem p_eq_H₀y_div_K₀ {pt : Plane2} (hpt : pt ∈ U) (hK : S.K₀ pt ≠ 0) :
    S.p pt = partialY S.H₀ pt / S.K₀ pt := by
  have hHfun : S.H₀ = fun z ↦ -S.κ₁ z * S.A₁ z := funext S.H₀_def
  have h1 : partialY S.H₀ pt = S.p pt * S.K₀ pt := by
    rw [hHfun, S.K₀_def]; exact S.H₀y_eq pt hpt
  rw [h1, mul_div_cancel_right₀ _ hK]

/-- `q = (K₀)_x / H₀` when `H₀ ≠ 0` (`\eqref{eq:Mainardi_Codazzi_2}`). -/
theorem q_eq_K₀x_div_H₀ {pt : Plane2} (hpt : pt ∈ U) (hH : S.H₀ pt ≠ 0) :
    S.q pt = partialX S.K₀ pt / S.H₀ pt := by
  have hKfun : S.K₀ = fun z ↦ -S.κ₂ z * S.A₂ z := funext S.K₀_def
  have h1 : partialX S.K₀ pt = S.q pt * S.H₀ pt := by
    rw [hKfun, S.H₀_def]; exact S.K₀x_eq pt hpt
  rw [h1, mul_div_cancel_right₀ _ hH]

/-- Frame derivative `X_x = -p Y - H₀ N` (`main.tex:179-184`). -/
theorem Xx_eq {pt : Plane2} (hpt : pt ∈ U) :
    partialX S.X pt = -S.p pt • S.Y pt - S.H₀ pt • S.N pt := by
  have hXX := S.inner_XX pt hpt
  have hX := S.differentiableAt_X hpt
  have hY := S.differentiableAt_Y hpt
  have hN := S.differentiableAt_N hpt
  have h_in_X : inner ℝ (partialX S.X pt) (S.X pt) = 0 := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineX hX) (hasDerivAt_lineX hX)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.X (pt + t • EuclideanSpace.single 0 1))
        (S.X (pt + t • EuclideanSpace.single 0 1))) =ᶠ[nhds 0] fun _ ↦ (1 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (0 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using S.inner_XX _ ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    have hcomm : inner ℝ (S.X pt) (partialX S.X pt) = inner ℝ (partialX S.X pt) (S.X pt) :=
      real_inner_comm _ _
    linarith
  have h_in_Y : inner ℝ (partialX S.X pt) (S.Y pt) = -S.p pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineX hX) (hasDerivAt_lineX hY)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.X (pt + t • EuclideanSpace.single 0 1))
        (S.Y (pt + t • EuclideanSpace.single 0 1))) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (0 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using S.inner_XY _ ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    rw [S.Yx_eq pt hpt, real_inner_smul_right, hXX, mul_one] at h0
    linarith
  have h_in_N : inner ℝ (partialX S.X pt) (S.N pt) = -S.H₀ pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineX hX) (hasDerivAt_lineX hN)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.X (pt + t • EuclideanSpace.single 0 1))
        (S.N (pt + t • EuclideanSpace.single 0 1))) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (0 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using S.inner_XN ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    rw [S.Nx_eq_H₀ hpt, real_inner_smul_right, hXX, mul_one] at h0
    linarith
  rw [S.eq_frame_linear_comb hpt (partialX S.X pt), h_in_X, h_in_Y, h_in_N, zero_smul, zero_add,
    neg_smul, neg_smul, sub_eq_add_neg]

/-- Frame derivative `Y_y = -q X - K₀ N` (`main.tex:185-190`). -/
theorem Yy_eq {pt : Plane2} (hpt : pt ∈ U) :
    partialY S.Y pt = -S.q pt • S.X pt - S.K₀ pt • S.N pt := by
  have hYY := S.inner_YY pt hpt
  have hX := S.differentiableAt_X hpt
  have hY := S.differentiableAt_Y hpt
  have hN := S.differentiableAt_N hpt
  have h_in_X : inner ℝ (partialY S.Y pt) (S.X pt) = -S.q pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineY hY) (hasDerivAt_lineY hX)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.Y (pt + t • EuclideanSpace.single 1 1))
        (S.X (pt + t • EuclideanSpace.single 1 1))) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (1 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using by rw [real_inner_comm]; exact S.inner_XY _ ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    rw [S.Xy_eq pt hpt, real_inner_smul_right, hYY, mul_one] at h0
    linarith
  have h_in_Y : inner ℝ (partialY S.Y pt) (S.Y pt) = 0 := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineY hY) (hasDerivAt_lineY hY)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.Y (pt + t • EuclideanSpace.single 1 1))
        (S.Y (pt + t • EuclideanSpace.single 1 1))) =ᶠ[nhds 0] fun _ ↦ (1 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (1 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using S.inner_YY _ ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    have hcomm : inner ℝ (S.Y pt) (partialY S.Y pt) = inner ℝ (partialY S.Y pt) (S.Y pt) :=
      real_inner_comm _ _
    linarith
  have h_in_N : inner ℝ (partialY S.Y pt) (S.N pt) = -S.K₀ pt := by
    have hd := HasDerivAt.inner (𝕜 := ℝ) (hasDerivAt_lineY hY) (hasDerivAt_lineY hN)
    have hconst : (fun t : ℝ ↦ inner ℝ (S.Y (pt + t • EuclideanSpace.single 1 1))
        (S.N (pt + t • EuclideanSpace.single 1 1))) =ᶠ[nhds 0] fun _ ↦ (0 : ℝ) := by
      have hopen : ∀ᶠ t in nhds (0 : ℝ), pt + t • EuclideanSpace.single (1 : Fin 2) 1 ∈ U :=
        ((continuous_const.add
          (continuous_id.smul continuous_const)).continuousAt).preimage_mem_nhds
          (by simpa using S.isOpen_U.mem_nhds hpt)
      filter_upwards [hopen] with t ht using S.inner_YN ht
    have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hconst)
    simp only [zero_smul, add_zero] at h0
    rw [S.Ny_eq_K₀ hpt, real_inner_smul_right, hYY, mul_one] at h0
    linarith
  rw [S.eq_frame_linear_comb hpt (partialY S.Y pt), h_in_X, h_in_Y, h_in_N, zero_smul, add_zero,
    neg_smul, neg_smul, sub_eq_add_neg]

/-- **Gauss equation** `p_y + q_x + H₀ K₀ = 0` derived from compatibility `(X_x)_y = (X_y)_x`
(`\eqref{eq:Gauss_eqn}`, `main.tex:192-196`). -/
theorem gauss_equation {pt : Plane2} (hpt : pt ∈ U) :
    partialY S.p pt + partialX S.q pt + S.H₀ pt * S.K₀ pt = 0 := by
  have hYY := S.inner_YY pt hpt
  have hXY := S.inner_XY pt hpt
  have hYN := S.inner_YN hpt
  have hU := S.isOpen_U.mem_nhds hpt
  have hY := S.differentiableAt_Y hpt
  have hN := S.differentiableAt_N hpt
  have hp := S.differentiableAt_p hpt
  have hq := S.differentiableAt_q hpt
  have hH := S.differentiableAt_H₀ hpt
  have hsymm := partialXY_eq_partialYX (S.contDiff_X.contDiffAt hU)
  have hXx_ev : partialX S.X =ᶠ[nhds pt] fun z ↦ -S.p z • S.Y z - S.H₀ z • S.N z := by
    filter_upwards [hU] with z hz using S.Xx_eq hz
  have hXy_ev : partialY S.X =ᶠ[nhds pt] fun z ↦ S.q z • S.Y z := by
    filter_upwards [hU] with z hz using S.Xy_eq z hz
  have hXY_val : partialXY S.X pt =
      partialY (fun z ↦ -S.p z • S.Y z - S.H₀ z • S.N z) pt := by
    rw [partialXY_def, partialY_def, hXx_ev.fderiv_eq, ← partialY_def]
  have hYX_val : partialYX S.X pt = partialX (fun z ↦ S.q z • S.Y z) pt := by
    rw [partialYX_def, partialX_def, hXy_ev.fderiv_eq, ← partialX_def]
  have hp_neg : DifferentiableAt ℝ (fun z ↦ -S.p z) pt := hp.neg
  have hd1 : DifferentiableAt ℝ (fun z ↦ -S.p z • S.Y z) pt := hp_neg.smul hY
  have hd2 : DifferentiableAt ℝ (fun z ↦ S.H₀ z • S.N z) pt := hH.smul hN
  have hsub : (fun z ↦ -S.p z • S.Y z - S.H₀ z • S.N z) =
      fun q ↦ (-S.p q • S.Y q) + (-fun z ↦ S.H₀ z • S.N z) q := by
    funext z; simp [sub_eq_add_neg]
  rw [hsub, partialY_add hd1 hd2.neg, partialY_smul hp_neg hY] at hXY_val
  rw [partialX_smul hq hY] at hYX_val
  have hdiff := congrArg (inner ℝ (S.Y pt)) (hXY_val.symm.trans (hsymm.trans hYX_val))
  have hpneg : partialY (fun z ↦ -S.p z) pt = -partialY S.p pt := partialY_neg
  have hNneg : partialY (-fun z ↦ S.H₀ z • S.N z) pt =
      -(partialY S.H₀ pt • S.N pt + S.H₀ pt • partialY S.N pt) := by
    rw [partialY_def, fderiv_neg, neg_apply, ← partialY_def, partialY_smul hH hN]
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  rw [hpneg, hNneg, S.Ny_eq_K₀ hpt, S.Yy_eq hpt, S.Yx_eq pt hpt] at hdiff
  simp only [inner_add_right, inner_neg_right, inner_sub_right, real_inner_smul_right,
    hYX, hYY, hYN] at hdiff
  linarith

end CurvatureLineSurface

end Papers.arxiv_2510_19284

end
