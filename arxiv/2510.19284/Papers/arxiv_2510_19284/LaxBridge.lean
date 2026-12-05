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

public import Papers.arxiv_2510_19284.LaxPairs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix-to-Scalar Lax Bridge and Householder Bäcklund Frame

Formalization of the matrix-to-scalar Lax correspondence and the Householder-reflected moving
frame from Section 5 (`\label{sec:Backlund}`, `main.tex:631-739`) of Yoshiki Jikumaru,
*On the governing equations of membrane O surfaces* (`arXiv:2510.19284v1`):

1. **Orthonormal frame algebra & derivatives (`frame_comb_eq_smul_*`, `Mvec_frame_derivs`)**.
2. **Matrix-to-scalar Lax bridge (`main.tex:631-715`)**:
   `matrixLaxPairInvariant_eq_scalar`, `matrixLaxPair_iff_scalarLaxPair`, and
   `matrixBacklund_eq_scalars`.
3. **Householder-reflected moving frame (`main.tex:642-658`, `718-739`)**:
   `backlundFrameX`, `backlundFrameY`, `backlundFrameN`,
   `matrixBacklundR_col_zero_eq_backlundFrameN`, and `backlundFrame_orthonormal`.

## Main declarations

- `Papers.arxiv_2510_19284.matrixLaxPairInvariant_eq_scalar`,
  `Papers.arxiv_2510_19284.matrixLaxPair_iff_scalarLaxPair`,
  `Papers.arxiv_2510_19284.matrixBacklund_eq_scalars`.
- `Papers.arxiv_2510_19284.backlundFrameX`,
  `Papers.arxiv_2510_19284.backlundFrameY`,
  `Papers.arxiv_2510_19284.backlundFrameN`,
  `Papers.arxiv_2510_19284.matrixBacklundR_col_zero_eq_backlundFrameN`,
  `Papers.arxiv_2510_19284.backlundFrame_orthonormal`.

## Source correspondence

- `main.tex` (`\label{sec:Backlund}`, `main.tex:631-739`,
  `\eqref{eq:Lax_pair_M}`, `\eqref{eq:Backlund_aux_HK}`–`\eqref{eq:Backlund_HK}`,
  `\eqref{eq:Lax_pair}`).

## Formalization Notes

- `main.tex:653`: intermediate display omits the prime on `K_\circ'` inside `\mathbf{K}'`;
  `matrixBacklund_eq_scalars` relates entry `0` of `matrixBacklundK` to `backlundK₀` (`K_\circ'`).

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open Matrix WithLp
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2510_19284

/-! ### Frame inner-product and derivative helpers -/

private lemma partialX_coord_space3 {f : Plane2 → Space3} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (i : Fin 3) :
    partialX (fun z ↦ f z i) pt = partialX f pt i := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp pt hf.hasFDerivAt
  have hfn : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) = fun z ↦ f z i := rfl
  rw [partialX_def, ← hfn, hc.fderiv, ContinuousLinearMap.comp_apply, ← partialX_def]; rfl

private lemma partialY_coord_space3 {f : Plane2 → Space3} {pt : Plane2}
    (hf : DifferentiableAt ℝ f pt) (i : Fin 3) :
    partialY (fun z ↦ f z i) pt = partialY f pt i := by
  have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp pt hf.hasFDerivAt
  have hfn : ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ f) = fun z ↦ f z i := rfl
  rw [partialY_def, ← hfn, hc.fderiv, ContinuousLinearMap.comp_apply, ← partialY_def]; rfl

/-- Euclidean inner product of two vectors expanded in the orthonormal moving frame `(X, Y, N)`.
-/
theorem inner_frame_comb {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    inner ℝ (a₁ • S.X pt + b₁ • S.Y pt + c₁ • S.N pt)
      (a₂ • S.X pt + b₂ • S.Y pt + c₂ • S.N pt) =
      a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  have hXX := S.inner_XX pt hpt
  have hYY := S.inner_YY pt hpt
  have hNN := S.inner_NN hpt
  have hXY := S.inner_XY pt hpt
  have hYX : inner ℝ (S.Y pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXY
  have hXN := S.inner_XN hpt
  have hNX : inner ℝ (S.N pt) (S.X pt) = 0 := (real_inner_comm _ _).trans hXN
  have hYN := S.inner_YN hpt
  have hNY : inner ℝ (S.N pt) (S.Y pt) = 0 := (real_inner_comm _ _).trans hYN
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hXX, hYY, hNN, hXY, hYX, hXN, hNX, hYN, hNY]
  ring

/-- Inner product of a frame linear combination with `S.X pt`. -/
theorem inner_frame_X {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) (a b c : ℝ) :
    inner ℝ (a • S.X pt + b • S.Y pt + c • S.N pt) (S.X pt) = a := by
  have h := inner_frame_comb S hpt a b c 1 0 0
  simp only [one_smul, zero_smul, add_zero] at h
  linarith

/-- Inner product of a frame linear combination with `S.Y pt`. -/
theorem inner_frame_Y {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) (a b c : ℝ) :
    inner ℝ (a • S.X pt + b • S.Y pt + c • S.N pt) (S.Y pt) = b := by
  have h := inner_frame_comb S hpt a b c 0 1 0
  simp only [one_smul, zero_smul, zero_add, add_zero] at h
  linarith

/-- Inner product of a frame linear combination with `S.N pt`. -/
theorem inner_frame_N {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) (a b c : ℝ) :
    inner ℝ (a • S.X pt + b • S.Y pt + c • S.N pt) (S.N pt) = c := by
  have h := inner_frame_comb S hpt a b c 0 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at h
  linarith

/-- Orthonormal frame uniqueness for `d • S.X pt`. -/
theorem frame_comb_eq_smul_X {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) {a b c d : ℝ} :
    a • S.X pt + b • S.Y pt + c • S.N pt = d • S.X pt ↔ a = d ∧ b = 0 ∧ c = 0 := by
  constructor
  · intro h
    have hx := congrArg (fun v ↦ inner ℝ v (S.X pt)) h
    have hy := congrArg (fun v ↦ inner ℝ v (S.Y pt)) h
    have hz := congrArg (fun v ↦ inner ℝ v (S.N pt)) h
    rw [inner_frame_X S hpt, real_inner_smul_left, S.inner_XX pt hpt, mul_one] at hx
    rw [inner_frame_Y S hpt, real_inner_smul_left, S.inner_XY pt hpt, mul_zero] at hy
    rw [inner_frame_N S hpt, real_inner_smul_left, S.inner_XN hpt, mul_zero] at hz
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [zero_smul]

/-- Orthonormal frame uniqueness for `d • S.Y pt`. -/
theorem frame_comb_eq_smul_Y {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) {a b c d : ℝ} :
    a • S.X pt + b • S.Y pt + c • S.N pt = d • S.Y pt ↔ a = 0 ∧ b = d ∧ c = 0 := by
  constructor
  · intro h
    have hx := congrArg (fun v ↦ inner ℝ v (S.X pt)) h
    have hy := congrArg (fun v ↦ inner ℝ v (S.Y pt)) h
    have hz := congrArg (fun v ↦ inner ℝ v (S.N pt)) h
    rw [inner_frame_X S hpt, real_inner_smul_left,
      (real_inner_comm _ _).trans (S.inner_XY pt hpt), mul_zero] at hx
    rw [inner_frame_Y S hpt, real_inner_smul_left, S.inner_YY pt hpt, mul_one] at hy
    rw [inner_frame_N S hpt, real_inner_smul_left, S.inner_YN hpt, mul_zero] at hz
    exact ⟨hx, hy, hz⟩
  · rintro ⟨rfl, rfl, rfl⟩; simp [zero_smul]

/-- Coordinate partial derivatives of `M = λ X + μ Y + ω N` via Gauss–Weingarten equations. -/
theorem Mvec_frame_derivs {U : Set Plane2} (S : CurvatureLineSurface U)
    {lam mu om : Plane2 → ℝ} {pt : Plane2} (hpt : pt ∈ U)
    (hlam : DifferentiableAt ℝ lam pt) (hmu : DifferentiableAt ℝ mu pt)
    (hom : DifferentiableAt ℝ om pt) :
    let M := fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z
    DifferentiableAt ℝ M pt ∧
    partialX M pt =
      (partialX lam pt + S.p pt * mu pt + S.H₀ pt * om pt) • S.X pt +
      (partialX mu pt - S.p pt * lam pt) • S.Y pt +
      (partialX om pt - S.H₀ pt * lam pt) • S.N pt ∧
    partialY M pt =
      (partialY lam pt - S.q pt * mu pt) • S.X pt +
      (partialY mu pt + S.q pt * lam pt + S.K₀ pt * om pt) • S.Y pt +
      (partialY om pt - S.K₀ pt * mu pt) • S.N pt := by
  have h1 := hlam.fun_smul (S.differentiableAt_X hpt)
  have h2 := hmu.fun_smul (S.differentiableAt_Y hpt)
  have h3 := hom.fun_smul (S.differentiableAt_N hpt)
  have hN_fun : S.N = ParametricSurface.unitNormal S.r := funext S.N_def
  have hNx : partialX S.N pt = S.H₀ pt • S.X pt := by rw [hN_fun, S.Nx_eq pt hpt, S.H₀_def]
  have hNy : partialY S.N pt = S.K₀ pt • S.Y pt := by rw [hN_fun, S.Ny_eq pt hpt, S.K₀_def]
  refine ⟨(h1.fun_add h2).fun_add h3, ?_, ?_⟩
  · rw [partialX_add (h1.fun_add h2) h3, partialX_add h1 h2,
      partialX_smul hlam (S.differentiableAt_X hpt),
      partialX_smul hmu (S.differentiableAt_Y hpt),
      partialX_smul hom (S.differentiableAt_N hpt), S.Xx_eq hpt, S.Yx_eq pt hpt, hNx]
    simp only [smul_sub, smul_smul, add_smul, sub_smul]; module
  · rw [partialY_add (h1.fun_add h2) h3, partialY_add h1 h2,
      partialY_smul hlam (S.differentiableAt_X hpt),
      partialY_smul hmu (S.differentiableAt_Y hpt),
      partialY_smul hom (S.differentiableAt_N hpt), S.Xy_eq pt hpt, S.Yy_eq hpt, hNy]
    simp only [smul_sub, smul_smul, add_smul, sub_smul]; module

/-! ### Matrix-to-scalar Lax bridge (`main.tex:631-715`) -/

/-- Equivalence between the matrix Lax pair quadratic invariant and the five-component scalar
invariant (`main.tex:633, 711-715`). -/
theorem matrixLaxPairInvariant_eq_scalar {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) (q_n m lam mu om phi chi : ℝ) :
    matrixLaxPairInvariant q_n m
      (fun i ↦ (lam • S.X pt + mu • S.Y pt + om • S.N pt) i) ![om, phi, chi] =
      scalarLaxPairInvariant q_n m lam mu om phi chi := by
  rw [matrixLaxPairInvariant_def, scalarLaxPairInvariant_def]
  have hnorm : ∑ i : Fin 3, (lam • S.X pt + mu • S.Y pt + om • S.N pt) i ^ 2 =
      lam ^ 2 + mu ^ 2 + om ^ 2 := by
    let v := lam • S.X pt + mu • S.Y pt + om • S.N pt
    have hin : ∑ i : Fin 3, v i ^ 2 = inner ℝ v v := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simpa [v, sq] using hin.trans (inner_frame_comb S hpt lam mu om lam mu om)
  rw [hnorm]
  simp only [Fin.sum_univ_three, oSurfaceMetric_def, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- **Matrix-to-scalar Lax bridge (`main.tex:660-709`)**: expanding
`\mathbf{M} = \lambda \mathbf{X} + \mu \mathbf{Y} + \omega \mathbf{N}` and
`\underline{\mathbf{M}} = (\omega, \varphi, \chi)` in the curvature line frame `(X, Y, N)`
equates the matrix Lax system `\eqref{eq:Lax_pair_M}` with the scalar Lax system
`\eqref{eq:Lax_pair}`. -/
theorem matrixLaxPair_iff_scalarLaxPair {U : Set Plane2} (S : CurvatureLineSurface U)
    {q_n m : ℝ} {A₁b A₂b lam mu om phi chi : Plane2 → ℝ}
    (hlam : ∀ pt ∈ U, DifferentiableAt ℝ lam pt)
    (hmu : ∀ pt ∈ U, DifferentiableAt ℝ mu pt)
    (hom : ∀ pt ∈ U, DifferentiableAt ℝ om pt) :
    MatrixLaxPair U q_n m
      (fun z i ↦ S.X z i) (fun z i ↦ S.Y z i)
      (fun z ↦ oSurfaceVecH (S.H₀ z) (S.A₁ z) (A₁b z))
      (fun z ↦ oSurfaceVecK (S.K₀ z) (S.A₂ z) (A₂b z))
      (fun z i ↦ (lam z • S.X z + mu z • S.Y z + om z • S.N z) i)
      (fun z ↦ ![om z, phi z, chi z]) ↔
      ScalarLaxPair U q_n m S.p S.q S.A₁ S.A₂ A₁b A₂b S.H₀ S.K₀ lam mu om phi chi := by
  rw [MatrixLaxPair_def, ScalarLaxPair_def]
  have hXM : ∀ pt ∈ U,
      (∑ k : Fin 3, S.X pt k * (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) k) =
        lam pt := fun pt hpt ↦ by
    have hin :
        (∑ k : Fin 3, S.X pt k * (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) k) =
          inner ℝ (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) (S.X pt) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact hin.trans (inner_frame_X S hpt (lam pt) (mu pt) (om pt))
  have hYM : ∀ pt ∈ U,
      (∑ k : Fin 3, S.Y pt k * (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) k) =
        mu pt := fun pt hpt ↦ by
    have hin :
        (∑ k : Fin 3, S.Y pt k * (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) k) =
          inner ℝ (lam pt • S.X pt + mu pt • S.Y pt + om pt • S.N pt) (S.Y pt) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    exact hin.trans (inner_frame_Y S hpt (lam pt) (mu pt) (om pt))
  have hH_sum (pt : Plane2) :
      (∑ j : Fin 3, ∑ k : Fin 3,
        oSurfaceVecH (S.H₀ pt) (S.A₁ pt) (A₁b pt) j * oSurfaceMetric q_n j k *
          ![om pt, phi pt, chi pt] k) =
        S.H₀ pt * chi pt - q_n * S.A₁ pt * phi pt + A₁b pt * om pt := by
    simp only [oSurfaceVecH_def, oSurfaceMetric_def, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hK_sum (pt : Plane2) :
      (∑ j : Fin 3, ∑ k : Fin 3,
        oSurfaceVecK (S.K₀ pt) (S.A₂ pt) (A₂b pt) j * oSurfaceMetric q_n j k *
          ![om pt, phi pt, chi pt] k) =
        S.K₀ pt * chi pt - q_n * S.A₂ pt * phi pt + A₂b pt * om pt := by
    simp only [oSurfaceVecK_def, oSurfaceMetric_def, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  constructor
  · intro h pt hpt
    obtain ⟨hM_diff, hMx, hMy⟩ := Mvec_frame_derivs S hpt (hlam pt hpt) (hmu pt hpt) (hom pt hpt)
    have hM_x_vec : partialX (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
        (m * (S.H₀ pt * chi pt - q_n * S.A₁ pt * phi pt + A₁b pt * om pt)) • S.X pt := by
      ext i
      have hi := (h pt hpt i).1
      rw [partialX_coord_space3 hM_diff i] at hi
      rw [PiLp.smul_apply, smul_eq_mul, hi, hH_sum pt]; ring
    have hM_y_vec : partialY (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
        (m * (S.K₀ pt * chi pt - q_n * S.A₂ pt * phi pt + A₂b pt * om pt)) • S.Y pt := by
      ext i
      have hi := (h pt hpt i).2.2.1
      rw [partialY_coord_space3 hM_diff i] at hi
      rw [PiLp.smul_apply, smul_eq_mul, hi, hK_sum pt]; ring
    rw [hMx] at hM_x_vec; rw [hMy] at hM_y_vec
    have hx_eq := (frame_comb_eq_smul_X S hpt).mp hM_x_vec
    have hy_eq := (frame_comb_eq_smul_Y S hpt).mp hM_y_vec
    have hux0 := (h pt hpt 0).2.1; have hux1 := (h pt hpt 1).2.1
    have hux2 := (h pt hpt 2).2.1; have huy0 := (h pt hpt 0).2.2.2
    have huy1 := (h pt hpt 1).2.2.2; have huy2 := (h pt hpt 2).2.2.2
    simp only [oSurfaceVecH_def, oSurfaceVecK_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, hXM pt hpt, hYM pt hpt] at hux0 hux1 hux2 huy0 huy1 huy2
    refine ⟨⟨by linarith [hx_eq.1], by linarith [hx_eq.2.1], hux0, hux1, hux2⟩,
      ⟨by linarith [hy_eq.1], by linarith [hy_eq.2.1], huy0, huy1, huy2⟩⟩
  · intro h pt hpt i
    obtain ⟨⟨hlx, hmx, hox, hpx, hcx⟩, ⟨hly, hmy, hoy, hpy, hcy⟩⟩ := h pt hpt
    obtain ⟨hM_diff, hMx, hMy⟩ := Mvec_frame_derivs S hpt (hlam pt hpt) (hmu pt hpt) (hom pt hpt)
    have hM_x_vec : partialX (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
        (m * (S.H₀ pt * chi pt - q_n * S.A₁ pt * phi pt + A₁b pt * om pt)) • S.X pt := by
      rw [hMx]; exact (frame_comb_eq_smul_X S hpt).mpr ⟨by linarith, by linarith, by linarith⟩
    have hM_y_vec : partialY (fun z ↦ lam z • S.X z + mu z • S.Y z + om z • S.N z) pt =
        (m * (S.K₀ pt * chi pt - q_n * S.A₂ pt * phi pt + A₂b pt * om pt)) • S.Y pt := by
      rw [hMy]; exact (frame_comb_eq_smul_Y S hpt).mpr ⟨by linarith, by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [partialX_coord_space3 hM_diff i, hM_x_vec, PiLp.smul_apply, smul_eq_mul, hH_sum pt]
      ring
    · rw [hXM pt hpt]; fin_cases i <;> simp [oSurfaceVecH_def, hox, hpx, hcx]
    · rw [partialY_coord_space3 hM_diff i, hM_y_vec, PiLp.smul_apply, smul_eq_mul, hK_sum pt]
      ring
    · rw [hYM pt hpt]; fin_cases i <;> simp [oSurfaceVecK_def, hoy, hpy, hcy]

/-- Correspondence between the matrix Bäcklund quantities (`matrixBacklundAuxH`,
`matrixBacklundAuxK`, `matrixBacklundH`, `matrixBacklundK`, and column `1` of
`matrixBacklundR`) and the scalar Bäcklund formulas (`main.tex:642-658`, `718-739`). -/
theorem matrixBacklund_eq_scalars {r X Y N rbar : Space3}
    {q_n m H₀ K₀ A₁ A₂ A₁b A₂b lam mu om phi chi nu : ℝ}
    (hom : om ≠ 0) (hchi : chi = nu + q_n * phi ^ 2 / (2 * om)) :
    let uM : Fin 3 → ℝ := ![om, phi, chi]
    let M_vec : Fin 3 → ℝ := fun i ↦ (lam • X + mu • Y + om • N) i
    let M_scl : ℝ := m * om * nu
    let H_vec : Fin 3 → ℝ := oSurfaceVecH H₀ A₁ A₁b
    let K_vec : Fin 3 → ℝ := oSurfaceVecK K₀ A₂ A₂b
    let H := backlundAuxH q_n m H₀ A₁ A₁b om phi nu
    let K := backlundAuxK q_n m K₀ A₂ A₂b om phi nu
    matrixBacklundAuxH q_n m H_vec uM = H ∧
    matrixBacklundAuxK q_n m K_vec uM = K ∧
    matrixBacklundH q_n m H_vec uM M_scl 0 = backlundH₀ H₀ H m nu ∧
    matrixBacklundH q_n m H_vec uM M_scl 1 = backlundA₁ A₁ H m om phi nu ∧
    matrixBacklundK q_n m K_vec uM M_scl 0 = backlundK₀ K₀ K m nu ∧
    matrixBacklundK q_n m K_vec uM M_scl 1 = backlundA₂ A₂ K m om phi nu ∧
    (∀ i : Fin 3,
      matrixBacklundR (oSurfaceTripletMatrix N r rbar) M_vec uM M_scl i 1 =
        backlundSurface r X Y N m lam mu om phi nu i) := by
  have hAuxH : matrixBacklundAuxH q_n m (oSurfaceVecH H₀ A₁ A₁b) ![om, phi, chi] =
      backlundAuxH q_n m H₀ A₁ A₁b om phi nu := by
    rw [matrixBacklundAuxH_def, backlundAuxH_def, hchi]
    simp only [oSurfaceVecH_def, oSurfaceMetric_def, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hAuxK : matrixBacklundAuxK q_n m (oSurfaceVecK K₀ A₂ A₂b) ![om, phi, chi] =
      backlundAuxK q_n m K₀ A₂ A₂b om phi nu := by
    rw [matrixBacklundAuxK_def, backlundAuxK_def, hchi]
    simp only [oSurfaceVecK_def, oSurfaceMetric_def, Fin.sum_univ_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  have hdiv_om (c : ℝ) : (c / (m * om * nu)) * om = c / (m * nu) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    simp only [_root_.mul_inv_rev]
    calc c * (nu⁻¹ * (om⁻¹ * m⁻¹)) * om = c * (nu⁻¹ * m⁻¹) * (om⁻¹ * om) := by ring
      _ = c * (nu⁻¹ * m⁻¹) := by rw [inv_mul_cancel₀ hom, mul_one]
  refine ⟨hAuxH, hAuxK, ?_, ?_, ?_, ?_, fun i ↦ ?_⟩
  · rw [matrixBacklundH_def, backlundH₀_def, hAuxH]
    simp only [oSurfaceVecH_def, Matrix.cons_val_zero]; rw [hdiv_om]
  · rw [matrixBacklundH_def, backlundA₁_def, hAuxH]
    simp only [oSurfaceVecH_def, Matrix.cons_val_one, Matrix.cons_val_zero]
  · rw [matrixBacklundK_def, backlundK₀_def, hAuxK]
    simp only [oSurfaceVecK_def, Matrix.cons_val_zero]; rw [hdiv_om]
  · rw [matrixBacklundK_def, backlundA₂_def, hAuxK]
    simp only [oSurfaceVecK_def, Matrix.cons_val_one, Matrix.cons_val_zero]
  · rw [matrixBacklundR_def, oSurfaceTripletMatrix_def, backlundSurface_def]
    change (![N, r, rbar] 1).ofLp i -
        (1 / (m * om * nu)) * ((lam • X + mu • Y + om • N).ofLp i * ![om, phi, chi] 1) = _
    simp; ring

/-! ### Householder-reflected Bäcklund moving frame -/

/-- First unit tangent vector `\mathbf{X}'` of the Bäcklund-transformed moving frame
(`\mathbf{X}' = \mathbf{X} - \frac{\lambda}{m\omega\nu}(\lambda \mathbf{X} + \mu \mathbf{Y}
+ \omega \mathbf{N})`). -/
def backlundFrameX (X Y N : Space3) (m lam mu om nu : ℝ) : Space3 :=
  X - (lam / (m * om * nu)) • (lam • X + mu • Y + om • N)

theorem backlundFrameX_def (X Y N : Space3) (m lam mu om nu : ℝ) :
    backlundFrameX X Y N m lam mu om nu =
      X - (lam / (m * om * nu)) • (lam • X + mu • Y + om • N) := by rfl

/-- Second unit tangent vector `\mathbf{Y}'` of the Bäcklund-transformed moving frame
(`\mathbf{Y}' = \mathbf{Y} - \frac{\mu}{m\omega\nu}(\lambda \mathbf{X} + \mu \mathbf{Y}
+ \omega \mathbf{N})`). -/
def backlundFrameY (X Y N : Space3) (m lam mu om nu : ℝ) : Space3 :=
  Y - (mu / (m * om * nu)) • (lam • X + mu • Y + om • N)

theorem backlundFrameY_def (X Y N : Space3) (m lam mu om nu : ℝ) :
    backlundFrameY X Y N m lam mu om nu =
      Y - (mu / (m * om * nu)) • (lam • X + mu • Y + om • N) := by rfl

/-- Unit normal vector `\mathbf{N}'` of the Bäcklund-transformed moving frame
(`\mathbf{N}' = \mathbf{N} - \frac{\omega}{m\omega\nu}(\lambda \mathbf{X} + \mu \mathbf{Y}
+ \omega \mathbf{N})`). -/
def backlundFrameN (X Y N : Space3) (m lam mu om nu : ℝ) : Space3 :=
  N - (om / (m * om * nu)) • (lam • X + mu • Y + om • N)

theorem backlundFrameN_def (X Y N : Space3) (m lam mu om nu : ℝ) :
    backlundFrameN X Y N m lam mu om nu =
      N - (om / (m * om * nu)) • (lam • X + mu • Y + om • N) := by rfl

/-- Column `0` of the matrix Bäcklund transformation `matrixBacklundR` equals `backlundFrameN`.
-/
theorem matrixBacklundR_col_zero_eq_backlundFrameN {r X Y N rbar : Space3}
    {m lam mu om phi chi nu : ℝ} :
    ∀ i : Fin 3,
      matrixBacklundR (oSurfaceTripletMatrix N r rbar)
        (fun k ↦ (lam • X + mu • Y + om • N) k) ![om, phi, chi] (m * om * nu) i 0 =
        backlundFrameN X Y N m lam mu om nu i := by
  intro i
  rw [matrixBacklundR_def, oSurfaceTripletMatrix_def, backlundFrameN_def]
  change (![N, r, rbar] 0).ofLp i -
      (1 / (m * om * nu)) * ((lam • X + mu • Y + om • N).ofLp i * ![om, phi, chi] 0) = _
  simp; ring

private lemma householder_inner {u v w : Space3} {M_scl : ℝ}
    (hM : M_scl ≠ 0) (hw : inner ℝ w w = 2 * M_scl) :
    inner ℝ (u - (inner ℝ w u / M_scl) • w) (v - (inner ℝ w v / M_scl) • w) =
      inner ℝ u v := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_left, real_inner_smul_right, hw, real_inner_comm u w]
  field_simp [hM]; ring

/-- **Orthonormality of the Householder-reflected Bäcklund frame `(X', Y', N')`**:
when `\lambda^2 + \mu^2 + \omega^2 = 2 m \omega \nu` with `m \omega \nu \neq 0`, the reflected
frame `(X', Y', N')` is orthonormal. -/
theorem backlundFrame_orthonormal {U : Set Plane2} (S : CurvatureLineSurface U)
    {pt : Plane2} (hpt : pt ∈ U) {m lam mu om nu : ℝ}
    (hm : m ≠ 0) (hom : om ≠ 0) (hnu : nu ≠ 0)
    (hinv : lam ^ 2 + mu ^ 2 + om ^ 2 = 2 * m * om * nu) :
    let X' := backlundFrameX (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu
    let Y' := backlundFrameY (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu
    let N' := backlundFrameN (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu
    inner ℝ X' X' = 1 ∧ inner ℝ Y' Y' = 1 ∧ inner ℝ N' N' = 1 ∧
    inner ℝ X' Y' = 0 ∧ inner ℝ X' N' = 0 ∧ inner ℝ Y' N' = 0 := by
  let w : Space3 := lam • S.X pt + mu • S.Y pt + om • S.N pt
  let M_scl : ℝ := m * om * nu
  have hM : M_scl ≠ 0 := mul_ne_zero (mul_ne_zero hm hom) hnu
  have hw_norm : inner ℝ w w = 2 * M_scl := by
    have hin := inner_frame_comb S hpt lam mu om lam mu om
    simpa only [w, M_scl, sq] using hin.trans (by linarith [hinv])
  have hX' : backlundFrameX (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu =
      S.X pt - (inner ℝ w (S.X pt) / M_scl) • w := by
    rw [backlundFrameX_def, inner_frame_X S hpt]
  have hY' : backlundFrameY (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu =
      S.Y pt - (inner ℝ w (S.Y pt) / M_scl) • w := by
    rw [backlundFrameY_def, inner_frame_Y S hpt]
  have hN' : backlundFrameN (S.X pt) (S.Y pt) (S.N pt) m lam mu om nu =
      S.N pt - (inner ℝ w (S.N pt) / M_scl) • w := by
    rw [backlundFrameN_def, inner_frame_N S hpt]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hX', householder_inner hM hw_norm, S.inner_XX pt hpt]
  · rw [hY', householder_inner hM hw_norm, S.inner_YY pt hpt]
  · rw [hN', householder_inner hM hw_norm, S.inner_NN hpt]
  · rw [hX', hY', householder_inner hM hw_norm, S.inner_XY pt hpt]
  · rw [hX', hN', householder_inner hM hw_norm, S.inner_XN hpt]
  · rw [hY', hN', householder_inner hM hw_norm, S.inner_YN hpt]

end Papers.arxiv_2510_19284

end
