module

public import Papers.arxiv_2511_13354.HalfPlaneGreen.ImageAndPDE

/-!
# Traction-Free Boundary Condition and Uncoupled `R₃ = 0` / `R₃ → 0⁺` Limits

Image normal-derivative cancellation along `x₂ = 0`, vanishing phonon and phason tractions
(`\eqref{eq12-3}`), uncoupled `R₃ = 0` specializations (`qcIsoFundSol`, `qcIsoHalfPlaneGreen`,
Remark `\ref{rem1}`, `\eqref{eq12-r}`, `\eqref{eq12-g}`), exact `c44 ≤ K2` identification, and
physical `R₃ → 0⁺` convergence (Section 3.2, lines 266–287) for Tsviatko V. Rangelov, George D.
Manolis, and Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal
QCs"* (`arXiv:2511.13354`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

private lemma ne_of_coord_one_eq_zero_of_ne_zero {x xi : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) (hxi : xi 1 ≠ 0) : x ≠ xi := fun heq ↦
  hxi (hx ▸ (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq).symm)

private lemma ne_qcImagePoint_of_coord_one_eq_zero_of_ne_zero {x xi : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) (hxi : xi 1 ≠ 0) : x ≠ qcImagePoint xi := fun heq ↦ by
  have h1 : x 1 = qcImagePoint xi 1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  rw [qcImagePoint_one_apply, hx] at h1; exact hxi (by linarith)

private lemma qcMatrixHelmholtzOp_add (c44 R3 K2 rho omega : ℝ)
    {U V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hU : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ U z i j) x)
    (hV : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ V z i j) x) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega (fun z ↦ U z + V z) x =
      qcMatrixHelmholtzOp c44 R3 K2 rho omega U x +
        qcMatrixHelmholtzOp c44 R3 K2 rho omega V x := by
  have hL (k j : Fin 2) : Elasticity.planarScalarLaplacian (fun y ↦ U y k j + V y k j) x =
      Elasticity.planarScalarLaplacian (fun y ↦ U y k j) x +
        Elasticity.planarScalarLaplacian (fun y ↦ V y k j) x := by
    have hf := ((hU k j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have hg := ((hV k j).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
    have h2 (l : Fin 2) : Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ U z k j + V z k j)) x = Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ U z k j)) x + Elasticity.planarPartial l (Elasticity.planarPartial l
        (fun z ↦ V z k j)) x := by
      have hp : Elasticity.planarPartial l (fun z ↦ U z k j + V z k j) =ᶠ[𝓝 x] fun z ↦
          Elasticity.planarPartial l (fun w ↦ U w k j) z +
            Elasticity.planarPartial l (fun w ↦ V w k j) z := by
        filter_upwards [hf, hg] with y hyf hyg; exact Elasticity.planarPartial_add l hyf hyg
      rw [Elasticity.planarPartial_congr_nhds l hp, Elasticity.planarPartial_add l
        ((hU k j).differentiableAt_planarPartial l) ((hV k j).differentiableAt_planarPartial l)]
    rw [Elasticity.planarScalarLaplacian_def, h2 0, h2 1, Elasticity.planarScalarLaplacian_def,
      Elasticity.planarScalarLaplacian_def]; ring
  ext i j; simp only [qcMatrixHelmholtzOp_apply, Matrix.add_apply]; simp_rw [hL, Fin.sum_univ_two]
  ring

private lemma integral_qcMatrixHelmholtzOp_add {c44 R3 K2 rho omega : ℝ}
    {U V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} {i j : Fin 2}
    (hU : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44
      R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * U x m j))
    (hV : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44
      R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * V x m j)) :
    (∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m *
        Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m * φ x) * (U x m j + V x m j)) =
      (∫ x, ∑ m : Fin 2, (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * U x m j) + (∫ x, ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 R3 K2 i m * Δ (φ : _ → ℂ) x + qcFrequencyMatrixC rho omega i m *
        φ x) * V x m j) := by
  rw [← integral_add hU hV]; congr 1; ext x; simp only [mul_add, Finset.sum_add_distrib]

/-! ### Traction-Free Boundary Condition on `x₂ = 0` (`\eqref{eq12-3}`, Line 266) -/

section BoundaryTractionFree

/-- Image normal-derivative cancellation on `x 1 = 0` for `helmholtzFundSol2DScaled`. -/
theorem planarPartial_helmholtzFundSol2DScaled_qcImagePoint_one_of_coord_one_eq_zero {k : ℝ}
    (hk : 0 < k) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0) :
    Elasticity.planarPartial 1
        (fun z ↦ TemperedDistribution.helmholtzFundSol2DScaled k (qcImagePoint xi) z) x =
      -Elasticity.planarPartial 1
        (fun z ↦ TemperedDistribution.helmholtzFundSol2DScaled k xi z) x := by
  rw [planarPartial_helmholtzFundSol2DScaled hk
      (ne_qcImagePoint_of_coord_one_eq_zero_of_ne_zero hx hxi) 1,
    planarPartial_helmholtzFundSol2DScaled hk (ne_of_coord_one_eq_zero_of_ne_zero hx hxi) 1,
    norm_sub_qcImagePoint_eq_of_coord_one_eq_zero hx xi, qcImagePoint_one_apply, hx]
  push_cast; ring

/-- Image normal-derivative cancellation on `x 1 = 0` for `qcGreenCorrectionScalar`. -/
theorem planarPartial_qcGreenCorrectionScalar_one_of_coord_one_eq_zero {a rho omega : ℝ}
    (ha : 0 < a) (hrho : 0 < rho) (homega : 0 < omega) (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) (hxi : xi 1 ≠ 0) :
    Elasticity.planarPartial 1 (fun z ↦ qcGreenCorrectionScalar a rho omega q z xi) x =
      -Elasticity.planarPartial 1 (fun z ↦ qcScalarFundSol a rho omega q z xi) x := by
  have h1 : (fun z ↦ qcGreenCorrectionScalar a rho omega q z xi) = fun z ↦ (q / (a : ℂ)) *
      TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega)
        (qcImagePoint xi) z :=
    funext fun z ↦ by rw [qcGreenCorrectionScalar_def, qcScalarFundSol_def]
  have h2 : (fun z ↦ qcScalarFundSol a rho omega q z xi) = fun z ↦ (q / (a : ℂ)) *
      TemperedDistribution.helmholtzFundSol2DScaled (qcWaveNumber a rho omega) xi z :=
    funext fun z ↦ qcScalarFundSol_def a rho omega q z xi
  rw [h1, h2, Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
    planarPartial_helmholtzFundSol2DScaled_qcImagePoint_one_of_coord_one_eq_zero
      (qcWaveNumber_pos ha hrho homega) hx hxi]; ring

section
variable {c44 R3 K2 rho omega : ℝ}

/-- Image normal-derivative cancellation on `x 1 = 0` (`∂₁ y(·, ξ) = -∂₁ v*(·, ξ)`) for
`IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `xi 1 ≠ 0`. -/
theorem planarPartial_qcGreenCorrectionMat_one_of_coord_one_eq_zero (hpos : IsPosDefQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0)
    (hxi : xi 1 ≠ 0) (i j : Fin 2) :
    Elasticity.planarPartial 1 (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi i j) x =
      -Elasticity.planarPartial 1 (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i j) x := by
  have hdec (k m : Fin 2) : Elasticity.planarPartial 1
        (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z (qcImagePoint xi) k m) x =
      -Elasticity.planarPartial 1 (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi k m) x := by
    simp_rw [qcDecoupledFundMat_apply]; obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simpa [qcGreenCorrectionScalar_def] using
        planarPartial_qcGreenCorrectionScalar_one_of_coord_one_eq_zero
          (qcEigenvaluePos_pos hpos) hrho homega _ hx hxi
    · simpa [qcGreenCorrectionScalar_def] using
        planarPartial_qcGreenCorrectionScalar_one_of_coord_one_eq_zero
          (qcEigenvalueNeg_pos hpos) hrho homega _ hx hxi
  have hmatY := planarPartial_qcFundSol hpos hrho homega
    (ne_qcImagePoint_of_coord_one_eq_zero_of_ne_zero hx hxi) 1
  have hmatV := planarPartial_qcFundSol hpos hrho homega
    (ne_of_coord_one_eq_zero_of_ne_zero hx hxi) 1
  rw [show Matrix.of (fun k m ↦ Elasticity.planarPartial 1 (fun z ↦ qcDecoupledFundMat c44 R3 K2
      rho omega z (qcImagePoint xi) k m) x) = -Matrix.of (fun k m ↦ Elasticity.planarPartial 1
      (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi k m) x) from by ext k m; exact hdec k m,
    Matrix.mul_neg, ← hmatV] at hmatY
  simpa [qcGreenCorrectionMat_def] using congr_fun (congr_fun hmatY i) j

/-- Vanishing normal derivative of `qcHalfPlaneGreen` along `x 1 = 0` (`∂₁ g*(·, ξ) = 0`) for
`IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `xi 1 ≠ 0`. -/
theorem planarPartial_qcHalfPlaneGreen_one_of_coord_one_eq_zero (hpos : IsPosDefQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0)
    (hxi : xi 1 ≠ 0) (i j : Fin 2) :
    Elasticity.planarPartial 1 (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi i j) x = 0 := by
  have hdV := (contDiffAt_qcFundSol_left hpos hrho homega
    (ne_of_coord_one_eq_zero_of_ne_zero hx hxi) i j).differentiableAt (by simp)
  have hdY : DifferentiableAt ℝ (fun z ↦ qcGreenCorrectionMat c44 R3 K2 rho omega z xi i j) x := by
    simp_rw [qcGreenCorrectionMat_def]
    exact (contDiffAt_qcFundSol_left hpos hrho homega
      (ne_qcImagePoint_of_coord_one_eq_zero_of_ne_zero hx hxi) i j).differentiableAt (by simp)
  rw [show (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi i j) = fun z ↦
        qcFundSol c44 R3 K2 rho omega z xi i j + qcGreenCorrectionMat c44 R3 K2 rho omega z xi i j
      from funext fun z ↦ qcHalfPlaneGreen_apply _ _ _ _ _ z xi i j,
    Elasticity.planarPartial_add 1 hdV hdY,
    planarPartial_qcGreenCorrectionMat_one_of_coord_one_eq_zero hpos hrho homega hx hxi i j,
    add_neg_cancel]

end

/-- Phonon boundary traction `t^{g*}_{3j}` of column `j` of `qcHalfPlaneGreen` along `n`. -/
noncomputable def qcHalfPlaneGreenTractionPhonon (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℂ :=
  phononTraction c44 R3 n (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
    (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x

/-- Definitional unfolding of `qcHalfPlaneGreenTractionPhonon`. -/
lemma qcHalfPlaneGreenTractionPhonon_def (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    qcHalfPlaneGreenTractionPhonon c44 R3 K2 rho omega n x xi j =
      phononTraction c44 R3 n (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
        (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x := by rfl

/-- Phason boundary traction `G^{g*}_{3j}` of column `j` of `qcHalfPlaneGreen` along `n`. -/
noncomputable def qcHalfPlaneGreenTractionPhason (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) : ℂ :=
  phasonTraction R3 K2 n (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
    (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x

/-- Definitional unfolding of `qcHalfPlaneGreenTractionPhason`. -/
lemma qcHalfPlaneGreenTractionPhason_def (c44 R3 K2 rho omega : ℝ)
    (n x xi : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    qcHalfPlaneGreenTractionPhason c44 R3 K2 rho omega n x xi j =
      phasonTraction R3 K2 n (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
        (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x := by rfl

section
variable {c44 R3 K2 rho omega : ℝ}

/-- Traction-free phonon boundary condition along `x 1 = 0` for `qcHalfPlaneGreen`. -/
theorem phononTraction_qcHalfPlaneGreen_eq_zero (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) : phononTraction c44 R3 (Elasticity.planarBasis 1)
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x = 0 := by
  rw [phononTraction_eq_normalDerivScalar]; change (c44 : ℂ) * Elasticity.planarPartial 1
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j) x + (R3 : ℂ) *
    Elasticity.planarPartial 1 (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x = 0
  rw [planarPartial_qcHalfPlaneGreen_one_of_coord_one_eq_zero hpos hrho homega hx hxi 0 j,
    planarPartial_qcHalfPlaneGreen_one_of_coord_one_eq_zero hpos hrho homega hx hxi 1 j]; ring

/-- Traction-free phason boundary condition along `x 1 = 0` for `qcHalfPlaneGreen`. -/
theorem phasonTraction_qcHalfPlaneGreen_eq_zero (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) : phasonTraction R3 K2 (Elasticity.planarBasis 1)
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j)
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x = 0 := by
  rw [phasonTraction_eq_normalDerivScalar]; change (R3 : ℂ) * Elasticity.planarPartial 1
      (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 0 j) x + (K2 : ℂ) *
    Elasticity.planarPartial 1 (fun z ↦ qcHalfPlaneGreen c44 R3 K2 rho omega z xi 1 j) x = 0
  rw [planarPartial_qcHalfPlaneGreen_one_of_coord_one_eq_zero hpos hrho homega hx hxi 0 j,
    planarPartial_qcHalfPlaneGreen_one_of_coord_one_eq_zero hpos hrho homega hx hxi 1 j]; ring

/-- Named phonon traction vanishing `qcHalfPlaneGreenTractionPhonon ... = 0` on `x 1 = 0`. -/
theorem qcHalfPlaneGreenTractionPhonon_eq_zero (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) :
    qcHalfPlaneGreenTractionPhonon c44 R3 K2 rho omega (Elasticity.planarBasis 1) x xi j = 0 :=
  phononTraction_qcHalfPlaneGreen_eq_zero hpos hrho homega hx hxi j

/-- Named phason traction vanishing `qcHalfPlaneGreenTractionPhason ... = 0` on `x 1 = 0`. -/
theorem qcHalfPlaneGreenTractionPhason_eq_zero (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) :
    qcHalfPlaneGreenTractionPhason c44 R3 K2 rho omega (Elasticity.planarBasis 1) x xi j = 0 :=
  phasonTraction_qcHalfPlaneGreen_eq_zero hpos hrho homega hx hxi j

end

end BoundaryTractionFree

/-! ### Uncoupled `R₃ = 0` Limit (Remark `\ref{rem1}`, `\eqref{eq12-r}`, `\eqref{eq12-g}`) -/

section UncoupledLimit

/-- Uncoupled (`R₃ = 0`) `2 × 2` fundamental solution matrix `diag(p(c44), p(K2))`. -/
noncomputable def qcIsoFundSol (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = j then qcScalarFundSol (if i = 0 then c44 else K2) rho omega 1 x xi else 0

/-- Definitional unfolding of `qcIsoFundSol`. -/
lemma qcIsoFundSol_def (c44 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcIsoFundSol c44 K2 rho omega x xi = Matrix.of fun i j ↦
      if i = j then qcScalarFundSol (if i = 0 then c44 else K2) rho omega 1 x xi else 0 := by rfl

/-- Entrywise evaluation of `qcIsoFundSol`. -/
@[simp, grind =] lemma qcIsoFundSol_apply (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) : qcIsoFundSol c44 K2 rho omega x xi i j =
      if i = j then qcScalarFundSol (if i = 0 then c44 else K2) rho omega 1 x xi else 0 := by rfl

/-- Matrix symmetry `(qcIsoFundSol c44 K2 rho omega x xi).IsSymm`. -/
@[simp] theorem qcIsoFundSol_isSymm (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : (qcIsoFundSol c44 K2 rho omega x xi).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Exchange symmetry `qcIsoFundSol c44 K2 rho omega x xi = qcIsoFundSol c44 K2 rho omega xi x`. -/
theorem qcIsoFundSol_symm (c44 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcIsoFundSol c44 K2 rho omega x xi = qcIsoFundSol c44 K2 rho omega xi x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qcScalarFundSol_symm]

/-- Uncoupled (`R₃ = 0`) lower half-plane Green's matrix
`qcIsoFundSol(x, ξ) + qcIsoFundSol(x, qcImagePoint ξ)`. -/
noncomputable def qcIsoHalfPlaneGreen (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcIsoFundSol c44 K2 rho omega x xi + qcIsoFundSol c44 K2 rho omega x (qcImagePoint xi)

/-- Definitional unfolding of `qcIsoHalfPlaneGreen`. -/
lemma qcIsoHalfPlaneGreen_def (c44 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcIsoHalfPlaneGreen c44 K2 rho omega x xi =
      qcIsoFundSol c44 K2 rho omega x xi +
        qcIsoFundSol c44 K2 rho omega x (qcImagePoint xi) := by rfl

/-- Entrywise evaluation of `qcIsoHalfPlaneGreen`. -/
@[simp, grind =] lemma qcIsoHalfPlaneGreen_apply (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcIsoHalfPlaneGreen c44 K2 rho omega x xi i j =
      qcIsoFundSol c44 K2 rho omega x xi i j +
        qcIsoFundSol c44 K2 rho omega x (qcImagePoint xi) i j := by rfl

/-- Matrix symmetry `(qcIsoHalfPlaneGreen c44 K2 rho omega x xi).IsSymm`. -/
@[simp] theorem qcIsoHalfPlaneGreen_isSymm (c44 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) : (qcIsoHalfPlaneGreen c44 K2 rho omega x xi).IsSymm := by
  rw [qcIsoHalfPlaneGreen_def]
  exact (qcIsoFundSol_isSymm c44 K2 rho omega x xi).add
    (qcIsoFundSol_isSymm c44 K2 rho omega x (qcImagePoint xi))

/-- Exchange symmetry `qcIsoHalfPlaneGreen c44 K2 rho omega x xi =
qcIsoHalfPlaneGreen c44 K2 rho omega xi x`. -/
theorem qcIsoHalfPlaneGreen_symm (c44 K2 rho omega : ℝ) (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcIsoHalfPlaneGreen c44 K2 rho omega x xi = qcIsoHalfPlaneGreen c44 K2 rho omega xi x := by
  ext i j; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp [qcScalarFundSol_symm,
    qcScalarFundSol_eq_of_norm_eq _ rho omega 1 (norm_sub_qcImagePoint_symm x xi)]

section
variable {c44 K2 rho omega : ℝ}

/-- Slit-plane Macdonald closed form for `qcIsoFundSol` when `0 < c44`, `0 < K2`, `0 < rho`,
`0 < omega`, and `x ≠ xi`. -/
theorem qcIsoFundSol_eq_besselKSlit (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcIsoFundSol c44 K2 rho omega x xi = (1 / (2 * Real.pi : ℂ)) • Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then (1 / (c44 : ℂ)) * Complex.besselKSlit 0
        (-Complex.I * (qcWaveNumber c44 rho omega : ℂ) * (‖x - xi‖ : ℂ)) else 0)
      else (if j = 0 then 0 else (1 / (K2 : ℂ)) * Complex.besselKSlit 0
        (-Complex.I * (qcWaveNumber K2 rho omega : ℂ) * (‖x - xi‖ : ℂ))) := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [qcScalarFundSol_eq_besselKSlit hc hrho homega 1 hx]; ring
  · simp
  · simp
  · simp [qcScalarFundSol_eq_besselKSlit hK hrho homega 1 hx]; ring

/-- Slit-plane Macdonald closed form for `qcIsoHalfPlaneGreen` when `0 < c44`, `0 < K2`,
`0 < rho`, `0 < omega`, `x ≠ xi`, and `x ≠ qcImagePoint xi`. -/
theorem qcIsoHalfPlaneGreen_eq_besselKSlit (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi)
    (hx' : x ≠ qcImagePoint xi) :
    qcIsoHalfPlaneGreen c44 K2 rho omega x xi =
      (let k1 := qcWaveNumber c44 rho omega; let k2 := qcWaveNumber K2 rho omega
      (1 / (2 * Real.pi : ℂ)) • Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then (1 / (c44 : ℂ)) *
          (Complex.besselKSlit 0 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ)) +
            Complex.besselKSlit 0 (-Complex.I * (k1 : ℂ) * (‖x - qcImagePoint xi‖ : ℂ))) else 0)
        else (if j = 0 then 0 else (1 / (K2 : ℂ)) *
          (Complex.besselKSlit 0 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ)) +
            Complex.besselKSlit 0 (-Complex.I * (k2 : ℂ) * (‖x - qcImagePoint xi‖ : ℂ))))) := by
  ext i j; rw [qcIsoHalfPlaneGreen_apply, qcIsoFundSol_eq_besselKSlit hc hK hrho homega hx,
    qcIsoFundSol_eq_besselKSlit hc hK hrho homega hx']
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Entrywise off-diagonal `C^∞` smoothness of `qcIsoFundSol`. -/
theorem contDiffAt_qcIsoFundSol_left (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z ↦ qcIsoFundSol c44 K2 rho omega z xi i j) x := by
  simp only [qcIsoFundSol_apply]; fin_cases i <;> fin_cases j
  · simpa using contDiffAt_qcScalarFundSol_left hc hrho homega 1 hx
  · simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ ↦ (0 : ℂ)) x)
  · simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ ↦ (0 : ℂ)) x)
  · simpa using contDiffAt_qcScalarFundSol_left hK hrho homega 1 hx

private lemma planarScalarLaplacian_zero_fun (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) x = 0 := by
  rw [Elasticity.planarScalarLaplacian_def, show Elasticity.planarPartial 0
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from funext fun _ ↦ by simp,
    show Elasticity.planarPartial 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from
      funext fun _ ↦ by simp]; simp

/-- Off-diagonal classical matrix Helmholtz PDE `[C(c44, 0, K2) Δ + Γ] v*_iso = 0`. -/
theorem qcMatrixHelmholtzOp_qcIsoFundSol_eq_zero (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcMatrixHelmholtzOp c44 0 K2 rho omega (fun z ↦ qcIsoFundSol c44 K2 rho omega z xi) x = 0 := by
  ext i j; rw [qcMatrixHelmholtzOp_apply, Fin.sum_univ_two]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa [planarScalarLaplacian_zero_fun] using
      helmholtz_qcScalarFundSol_eq_zero hc hrho homega 1 hx
  · simp [planarScalarLaplacian_zero_fun]
  · simp [planarScalarLaplacian_zero_fun]
  · simpa [planarScalarLaplacian_zero_fun] using
      helmholtz_qcScalarFundSol_eq_zero hK hrho homega 1 hx

private lemma qcIsoFundSol_dist_integrand_eq (c44 K2 rho omega : ℝ)
    (xi x : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    (∑ m : Fin 2, (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoFundSol c44 K2 rho omega x xi m j) =
      if i = j then ((if i = 0 then (c44 : ℂ) else (K2 : ℂ)) * Δ (φ : _ → ℂ) x +
          ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
        qcScalarFundSol (if i = 0 then c44 else K2) rho omega 1 x xi else 0 := by
  rw [Fin.sum_univ_two]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  all_goals simp

private lemma integrable_qcMatrixHelmholtzOp_mul_qcIsoFundSol (hc : 0 < c44) (hK : 0 < K2)
    (hrho : 0 < rho) (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ∑ m : Fin 2, (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoFundSol c44 K2 rho omega x xi m j) := by
  have hdiag (a : ℝ) (ha : 0 < a) : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ((a : ℂ) * Δ (φ : _ → ℂ) x + ((rho * omega ^ 2 : ℝ) : ℂ) * φ x) *
        qcScalarFundSol a rho omega 1 x xi) :=
    (((integrable_schwartz_mul_qcScalarFundSol ha hrho homega 1 xi (Δ φ)).const_mul (a : ℂ)).add
        ((integrable_schwartz_mul_qcScalarFundSol ha hrho homega 1 xi φ).const_mul
          ((rho * omega ^ 2 : ℝ) : ℂ))).congr <|
      .of_forall fun x ↦ by simp only [Pi.add_apply, SchwartzMap.laplacian_apply]; ring
  simp_rw [qcIsoFundSol_dist_integrand_eq]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa using hdiag c44 hc
  · simp
  · simp
  · simpa using hdiag K2 hK

/-- Full distributional PDE `[C(c44, 0, K2) Δ + Γ] v*_iso = -δ(x - ξ) I₂`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcIsoFundSol (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoFundSol c44 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * φ xi := by
  simp_rw [qcIsoFundSol_dist_integrand_eq]; obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · simpa using integral_helmholtz_op_mul_qcScalarFundSol hc hrho homega 1 xi φ
  · simp
  · simp
  · simpa using integral_helmholtz_op_mul_qcScalarFundSol hK hrho homega 1 xi φ

/-- Off-diagonal classical matrix Helmholtz PDE `[C(c44, 0, K2) Δ + Γ] g*_iso = 0` on
`{x | x 1 ≤ 0}` away from `xi` when `xi ∈ lowerHalfPlane`. -/
theorem qcMatrixHelmholtzOp_qcIsoHalfPlaneGreen_eq_zero (hc : 0 < c44) (hK : 0 < K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 ≤ 0)
    (hxi : xi ∈ lowerHalfPlane) (hne : x ≠ xi) :
    qcMatrixHelmholtzOp c44 0 K2 rho omega
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi) x = 0 := by
  have hne' := ne_qcImagePoint_of_coord_one_nonpos hx ((mem_lowerHalfPlane_iff xi).mp hxi)
  have hV (i j : Fin 2) : ContDiffAt ℝ 2 (fun z ↦ qcIsoFundSol c44 K2 rho omega z xi i j) x :=
    (contDiffAt_qcIsoFundSol_left hc hK hrho homega hne i j).of_le (by simp)
  have hY (i j : Fin 2) :
      ContDiffAt ℝ 2 (fun z ↦ qcIsoFundSol c44 K2 rho omega z (qcImagePoint xi) i j) x :=
    (contDiffAt_qcIsoFundSol_left hc hK hrho homega hne' i j).of_le (by simp)
  rw [show (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi) = fun z ↦
        qcIsoFundSol c44 K2 rho omega z xi + qcIsoFundSol c44 K2 rho omega z (qcImagePoint xi)
      by rfl, qcMatrixHelmholtzOp_add c44 0 K2 rho omega hV hY,
    qcMatrixHelmholtzOp_qcIsoFundSol_eq_zero hc hK hrho homega hne,
    qcMatrixHelmholtzOp_qcIsoFundSol_eq_zero hc hK hrho homega hne', add_zero]

/-- Unrestricted distributional pairing of `[C(c44, 0, K2) Δ + Γ] φ` against
`qcIsoHalfPlaneGreen`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcIsoHalfPlaneGreen (hc : 0 < c44) (hK : 0 < K2)
    (hrho : 0 < rho) (homega : 0 < omega) (xi : EuclideanSpace ℝ (Fin 2))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoHalfPlaneGreen c44 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * (φ xi + φ (qcImagePoint xi)) := by
  rw [show (fun x ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoHalfPlaneGreen c44 K2 rho omega x xi m j) =
      fun x ↦ ∑ m : Fin 2, (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : _ → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * (qcIsoFundSol c44 K2 rho omega x xi m j +
          qcIsoFundSol c44 K2 rho omega x (qcImagePoint xi) m j) by rfl,
    integral_qcMatrixHelmholtzOp_add
      (integrable_qcMatrixHelmholtzOp_mul_qcIsoFundSol hc hK hrho homega xi φ i j)
      (integrable_qcMatrixHelmholtzOp_mul_qcIsoFundSol hc hK hrho homega (qcImagePoint xi) φ i j),
    integral_qcMatrixHelmholtzOp_mul_qcIsoFundSol hc hK hrho homega xi φ i j,
    integral_qcMatrixHelmholtzOp_mul_qcIsoFundSol hc hK hrho homega (qcImagePoint xi) φ i j]; ring

/-- Distributional half-plane PDE for `g*_iso` whenever `φ (qcImagePoint xi) = 0`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcIsoHalfPlaneGreen_of_eq_zero (hc : 0 < c44) (hK : 0 < K2)
    (hrho : 0 < rho) (homega : 0 < omega) {xi : EuclideanSpace ℝ (Fin 2)}
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)} (hphi : φ (qcImagePoint xi) = 0) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoHalfPlaneGreen c44 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * φ xi := by
  rw [integral_qcMatrixHelmholtzOp_mul_qcIsoHalfPlaneGreen hc hK hrho homega xi φ i j,
    hphi, add_zero]

/-- Distributional half-plane PDE for `g*_iso` under `0 < c44`, `0 < K2`, `0 < rho`, `0 < omega`
for any Schwartz test function supported inside `lowerHalfPlane` and source
`xi ∈ lowerHalfPlane`. -/
theorem integral_qcMatrixHelmholtzOp_mul_qcIsoHalfPlaneGreen_of_support_subset
    (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho) (homega : 0 < omega)
    {xi : EuclideanSpace ℝ (Fin 2)} (hxi : xi ∈ lowerHalfPlane)
    {φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)}
    (hsupp : Function.support (φ : EuclideanSpace ℝ (Fin 2) → ℂ) ⊆ lowerHalfPlane) (i j : Fin 2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ∑ m : Fin 2,
      (qcConstitutiveMatrixC c44 0 K2 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
        qcFrequencyMatrixC rho omega i m * φ x) * qcIsoHalfPlaneGreen c44 K2 rho omega x xi m j =
      -(if i = j then 1 else 0) * φ xi := by
  refine integral_qcMatrixHelmholtzOp_mul_qcIsoHalfPlaneGreen_of_eq_zero hc hK hrho homega ?_ i j
  by_contra hne
  have hmem : qcImagePoint xi ∈ lowerHalfPlane := hsupp (Function.mem_support.mpr hne)
  rw [mem_lowerHalfPlane_iff, qcImagePoint_one_apply] at hmem
  rw [mem_lowerHalfPlane_iff] at hxi
  linarith

private lemma planarPartial_qcIsoHalfPlaneGreen_one_of_coord_one_eq_zero (hc : 0 < c44)
    (hK : 0 < K2) (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)}
    (hx : x 1 = 0) (hxi : xi 1 ≠ 0) (i j : Fin 2) :
    Elasticity.planarPartial 1 (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi i j) x = 0 := by
  by_cases hij : i = j
  · subst hij
    have hd1 := (contDiffAt_qcIsoFundSol_left hc hK hrho homega
      (ne_of_coord_one_eq_zero_of_ne_zero hx hxi) i i).differentiableAt (by simp)
    have hd2 := (contDiffAt_qcIsoFundSol_left hc hK hrho homega
      (ne_qcImagePoint_of_coord_one_eq_zero_of_ne_zero hx hxi) i i).differentiableAt (by simp)
    rw [show (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi i i) = fun z ↦
          qcIsoFundSol c44 K2 rho omega z xi i i +
            qcIsoFundSol c44 K2 rho omega z (qcImagePoint xi) i i by rfl,
      Elasticity.planarPartial_add 1 hd1 hd2]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simp only [qcIsoFundSol_apply, ite_true]
      rw [show (fun z ↦ qcScalarFundSol c44 rho omega 1 z (qcImagePoint xi)) =
          fun z ↦ qcGreenCorrectionScalar c44 rho omega 1 z xi from
        funext fun z ↦ (qcGreenCorrectionScalar_def _ _ _ _ _ _).symm,
        planarPartial_qcGreenCorrectionScalar_one_of_coord_one_eq_zero hc hrho homega 1 hx hxi,
        add_neg_cancel]
    · simp only [qcIsoFundSol_apply, ite_true, one_ne_zero, ite_false]
      rw [show (fun z ↦ qcScalarFundSol K2 rho omega 1 z (qcImagePoint xi)) =
          fun z ↦ qcGreenCorrectionScalar K2 rho omega 1 z xi from
        funext fun z ↦ (qcGreenCorrectionScalar_def _ _ _ _ _ _).symm,
        planarPartial_qcGreenCorrectionScalar_one_of_coord_one_eq_zero hK hrho homega 1 hx hxi,
        add_neg_cancel]
  · rw [show (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi i j) = fun _ ↦ 0 from
      funext fun z ↦ by simp [hij]]; simp

/-- Traction-free phonon boundary condition along `x 1 = 0` for `qcIsoHalfPlaneGreen`. -/
theorem phononTraction_qcIsoHalfPlaneGreen_eq_zero (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) : phononTraction c44 0 (Elasticity.planarBasis 1)
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 0 j)
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 1 j) x = 0 := by
  rw [phononTraction_eq_normalDerivScalar]; change (c44 : ℂ) * Elasticity.planarPartial 1
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 0 j) x + (0 : ℂ) *
    Elasticity.planarPartial 1 (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 1 j) x = 0
  rw [planarPartial_qcIsoHalfPlaneGreen_one_of_coord_one_eq_zero hc hK hrho homega hx hxi 0 j]; ring

/-- Traction-free phason boundary condition along `x 1 = 0` for `qcIsoHalfPlaneGreen`. -/
theorem phasonTraction_qcIsoHalfPlaneGreen_eq_zero (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho)
    (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 0) (hxi : xi 1 ≠ 0)
    (j : Fin 2) : phasonTraction 0 K2 (Elasticity.planarBasis 1)
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 0 j)
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 1 j) x = 0 := by
  rw [phasonTraction_eq_normalDerivScalar]; change (0 : ℂ) * Elasticity.planarPartial 1
      (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 0 j) x + (K2 : ℂ) *
    Elasticity.planarPartial 1 (fun z ↦ qcIsoHalfPlaneGreen c44 K2 rho omega z xi 1 j) x = 0
  rw [planarPartial_qcIsoHalfPlaneGreen_one_of_coord_one_eq_zero hc hK hrho homega hx hxi 1 j]; ring

end

private lemma qcFundSol_apply_eq_trig (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    let p1 := qcScalarFundSol (qcEigenvaluePos c44 R3 K2) rho omega 1 x xi
    let p2 := qcScalarFundSol (qcEigenvalueNeg c44 R3 K2) rho omega 1 x xi
    let psi := qcAngle c44 R3 K2
    qcFundSol c44 R3 K2 rho omega x xi i j =
      if i = 0 then
        if j = 0 then (Real.cos psi : ℂ) ^ 2 * p1 + (Real.sin psi : ℂ) ^ 2 * p2
        else (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
      else
        if j = 0 then (Real.cos psi : ℂ) * (Real.sin psi : ℂ) * (p1 - p2)
        else (Real.sin psi : ℂ) ^ 2 * p1 + (Real.cos psi : ℂ) ^ 2 * p2 := by
  rw [qcFundSol_eq_hankelH1Int]
  simp only [qcScalarFundSol_eq_hankelH1Int, mul_one, Matrix.of_apply]

/-- Identification of `qcFundSol` at `R₃ = 0` with `qcIsoFundSol` whenever `c44 ≤ K2`. -/
theorem qcFundSol_zero_coupling_of_le {c44 K2 : ℝ} (hle : c44 ≤ K2) (rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcFundSol c44 0 K2 rho omega x xi = qcIsoFundSol c44 K2 rho omega x xi := by
  rcases lt_or_eq_of_le hle with hlt | rfl
  · have ha1 : qcEigenvaluePos c44 0 K2 = K2 := by
      rw [qcEigenvaluePos_zero_coupling, max_eq_right hlt.le]
    have ha2 : qcEigenvalueNeg c44 0 K2 = c44 := by
      rw [qcEigenvalueNeg_zero_coupling, min_eq_left hlt.le]
    ext i j; rw [qcFundSol_apply_eq_trig]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp [ha1, ha2, qcAngle_zero_coupling hlt]
  · have htrig : (Real.cos (qcAngle c44 0 c44) : ℂ) ^ 2 +
        (Real.sin (qcAngle c44 0 c44) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (qcAngle c44 0 c44)
    ext i j; rw [qcFundSol_apply_eq_trig]
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simp only [qcEigenvaluePos_zero_coupling, qcEigenvalueNeg_zero_coupling, max_self,
      min_self, sub_self, mul_zero, qcIsoFundSol_apply, Fin.isValue, ite_true, Fin.reduceEq,
      ite_false]
    all_goals linear_combination qcScalarFundSol c44 rho omega 1 x xi * htrig

/-- Identification of `qcHalfPlaneGreen` at `R₃ = 0` with `qcIsoHalfPlaneGreen` whenever
`c44 ≤ K2`. -/
theorem qcHalfPlaneGreen_zero_coupling_of_le {c44 K2 : ℝ} (hle : c44 ≤ K2) (rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcHalfPlaneGreen c44 0 K2 rho omega x xi = qcIsoHalfPlaneGreen c44 K2 rho omega x xi := by
  rw [qcHalfPlaneGreen_def, qcGreenCorrectionMat_def, qcIsoHalfPlaneGreen_def,
    qcFundSol_zero_coupling_of_le hle, qcFundSol_zero_coupling_of_le hle]

/-- Identification of `qcFundSol` at `R₃ = 0` with `qcIsoFundSol` when `c44 < K2`. -/
theorem qcFundSol_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) (rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcFundSol c44 0 K2 rho omega x xi = qcIsoFundSol c44 K2 rho omega x xi :=
  qcFundSol_zero_coupling_of_le hlt.le rho omega x xi

/-- Identification of `qcHalfPlaneGreen` at `R₃ = 0` with `qcIsoHalfPlaneGreen` when
`c44 < K2`. -/
theorem qcHalfPlaneGreen_zero_coupling_of_lt {c44 K2 : ℝ} (hlt : c44 < K2) (rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) :
    qcHalfPlaneGreen c44 0 K2 rho omega x xi = qcIsoHalfPlaneGreen c44 K2 rho omega x xi :=
  qcHalfPlaneGreen_zero_coupling_of_le hlt.le rho omega x xi

private lemma continuousAt_qcScalarFundSol_unit {a₀ rho omega : ℝ} (ha₀ : 0 < a₀)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    ContinuousAt (fun a : ℝ ↦ qcScalarFundSol a rho omega 1 x xi) a₀ := by
  let z : ℝ → ℂ := fun a ↦
    -Complex.I * (qcWaveNumber a rho omega : ℂ) * (‖x - xi‖ : ℂ)
  let F : ℝ → ℂ := fun a ↦ (1 / (2 * Real.pi * a : ℂ)) * Complex.besselKSlit 0 (z a)
  have heq : (fun a : ℝ ↦ qcScalarFundSol a rho omega 1 x xi) =ᶠ[𝓝 a₀] F :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ha₀) fun a ha ↦
      qcScalarFundSol_eq_besselKSlit ha hrho homega 1 hx
  have hwn : ContinuousAt (fun a : ℝ ↦ qcWaveNumber a rho omega) a₀ := by
    simp only [qcWaveNumber_def]; have ha_ne : a₀ ≠ 0 := ha₀.ne'; fun_prop (disch := assumption)
  have hz : ContinuousAt z a₀ := by dsimp only [z]; fun_prop
  have hslit : z a₀ ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; right
    have him : (z a₀).im = -(qcWaveNumber a₀ rho omega * ‖x - xi‖) := by
      dsimp only [z]; simp [Complex.mul_im, Complex.neg_im]
    rw [him]
    exact neg_ne_zero.mpr (mul_pos (qcWaveNumber_pos ha₀ hrho homega) (norm_sub_pos_iff.mpr hx)).ne'
  have hbessel : ContinuousAt (Complex.besselKSlit 0) (z a₀) :=
    (Complex.analyticOnNhd_besselKSlit 0 _ hslit).continuousAt
  have hpref : ContinuousAt (fun a : ℝ ↦ (1 / (2 * Real.pi * a : ℂ))) a₀ := by
    have ha_ne : (2 * Real.pi * a₀ : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos (mul_pos two_pos Real.pi_pos) ha₀).ne'
    fun_prop (disch := assumption)
  exact (hpref.mul (hbessel.comp hz)).congr_of_eventuallyEq heq

private lemma tendsto_bounded_mul_zero {b d : ℝ → ℂ} {l : Filter ℝ}
    (hb : ∀ x, ‖b x‖ ≤ 1) (hd : Filter.Tendsto d l (𝓝 0)) :
    Filter.Tendsto (fun x ↦ b x * d x) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hd ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hd
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb x)

private lemma tendsto_qcFundSol_entry_of_cos_sin {p1 p2 : ℝ → ℂ} {ψ : ℝ → ℝ}
    {L1 L2 c s : ℂ} {l : Filter ℝ}
    (hp1 : Filter.Tendsto p1 l (𝓝 L1)) (hp2 : Filter.Tendsto p2 l (𝓝 L2))
    (hcos : Filter.Tendsto (fun R3 ↦ (Real.cos (ψ R3) : ℂ)) l (𝓝 c))
    (hsin : Filter.Tendsto (fun R3 ↦ (Real.sin (ψ R3) : ℂ)) l (𝓝 s)) (i j : Fin 2) :
    Filter.Tendsto (fun R3 ↦
      if i = 0 then
        if j = 0 then (Real.cos (ψ R3) : ℂ) ^ 2 * p1 R3 + (Real.sin (ψ R3) : ℂ) ^ 2 * p2 R3
        else (Real.cos (ψ R3) : ℂ) * (Real.sin (ψ R3) : ℂ) * (p1 R3 - p2 R3)
      else
        if j = 0 then (Real.cos (ψ R3) : ℂ) * (Real.sin (ψ R3) : ℂ) * (p1 R3 - p2 R3)
        else (Real.sin (ψ R3) : ℂ) ^ 2 * p1 R3 + (Real.cos (ψ R3) : ℂ) ^ 2 * p2 R3) l
      (𝓝 (if i = 0 then if j = 0 then c ^ 2 * L1 + s ^ 2 * L2 else c * s * (L1 - L2)
        else if j = 0 then c * s * (L1 - L2) else s ^ 2 * L1 + c ^ 2 * L2)) := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact ((hcos.pow 2).mul hp1).add ((hsin.pow 2).mul hp2)
  · exact (hcos.mul hsin).mul (hp1.sub hp2)
  · exact (hcos.mul hsin).mul (hp1.sub hp2)
  · exact ((hsin.pow 2).mul hp1).add ((hcos.pow 2).mul hp2)

/-- Physical right-hand zero-coupling limit
`lim_{R₃ → 0⁺} v*(x, ξ; c44, R₃, K2) = v*_iso(x, ξ; c44, K2)` for all `0 < c44`, `0 < K2`,
`0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem tendsto_qcFundSol_zero_coupling {c44 K2 rho omega : ℝ}
    (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    Filter.Tendsto (fun R3 ↦ qcFundSol c44 R3 K2 rho omega x xi)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (qcIsoFundSol c44 K2 rho omega x xi)) := by
  let p1 : ℝ → ℂ := fun R3 ↦ qcScalarFundSol (qcEigenvaluePos c44 R3 K2) rho omega 1 x xi
  let p2 : ℝ → ℂ := fun R3 ↦ qcScalarFundSol (qcEigenvalueNeg c44 R3 K2) rho omega 1 x xi
  have hp1 : Filter.Tendsto p1 (𝓝[>] 0)
      (𝓝 (qcScalarFundSol (max c44 K2) rho omega 1 x xi)) :=
    (continuousAt_qcScalarFundSol_unit (lt_max_of_lt_left hc) hrho homega hx).tendsto.comp
      ((tendsto_qcEigenvaluePos_zero_coupling c44 K2).mono_left nhdsWithin_le_nhds)
  have hp2 : Filter.Tendsto p2 (𝓝[>] 0)
      (𝓝 (qcScalarFundSol (min c44 K2) rho omega 1 x xi)) :=
    (continuousAt_qcScalarFundSol_unit (lt_min hc hK) hrho homega hx).tendsto.comp
      ((tendsto_qcEigenvalueNeg_zero_coupling c44 K2).mono_left nhdsWithin_le_nhds)
  erw [tendsto_pi_nhds]
  intro i; rw [tendsto_pi_nhds]; intro j
  simp_rw [qcFundSol_apply_eq_trig]
  rcases lt_trichotomy c44 K2 with hlt | rfl | hgt
  · have hcos : Filter.Tendsto (fun R3 ↦ (Real.cos (qcAngle c44 R3 K2) : ℂ))
        (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_cos_qcAngle_zero_coupling_of_lt hlt)
    have hsin : Filter.Tendsto (fun R3 ↦ (Real.sin (qcAngle c44 R3 K2) : ℂ))
        (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_sin_qcAngle_zero_coupling_of_lt hlt)
    have ht := tendsto_qcFundSol_entry_of_cos_sin
      (by simpa [max_eq_right hlt.le] using hp1)
      (by simpa [min_eq_left hlt.le] using hp2) hcos hsin i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simpa [qcIsoFundSol_apply] using ht
  · have hp1' : Filter.Tendsto p1 (𝓝[>] 0) (𝓝 (qcScalarFundSol c44 rho omega 1 x xi)) := by
      simpa using hp1
    have hp2' : Filter.Tendsto p2 (𝓝[>] 0) (𝓝 (qcScalarFundSol c44 rho omega 1 x xi)) := by
      simpa using hp2
    have hdiff : Filter.Tendsto (fun R3 ↦ p1 R3 - p2 R3) (𝓝[>] 0) (𝓝 0) := by
      simpa using hp1'.sub hp2'
    have hcos_b : ∀ R3, ‖(Real.cos (qcAngle c44 R3 c44) : ℂ)‖ ≤ 1 := fun R3 ↦ by
      rw [Complex.norm_real]; exact Real.abs_cos_le_one _
    have hsin_b : ∀ R3, ‖(Real.sin (qcAngle c44 R3 c44) : ℂ)‖ ≤ 1 := fun R3 ↦ by
      rw [Complex.norm_real]; exact Real.abs_sin_le_one _
    have hcc := tendsto_bounded_mul_zero
      (b := fun R3 ↦ (Real.cos (qcAngle c44 R3 c44) : ℂ) ^ 2)
      (fun R3 ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hcos_b R3)) hdiff
    have hss := tendsto_bounded_mul_zero
      (b := fun R3 ↦ (Real.sin (qcAngle c44 R3 c44) : ℂ) ^ 2)
      (fun R3 ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hsin_b R3)) hdiff
    have hcs := tendsto_bounded_mul_zero
      (b := fun R3 ↦ (Real.cos (qcAngle c44 R3 c44) : ℂ) * (Real.sin (qcAngle c44 R3 c44) : ℂ))
      (fun R3 ↦ by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hcos_b R3)).trans (hsin_b R3))
      hdiff
    have h1 (R3 : ℝ) : (Real.cos (qcAngle c44 R3 c44) : ℂ) ^ 2 +
        (Real.sin (qcAngle c44 R3 c44) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (qcAngle c44 R3 c44)
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [Fin.isValue, ite_true, qcIsoFundSol_apply]
      rw [show (fun R3 ↦ (Real.cos (qcAngle c44 R3 c44) : ℂ) ^ 2 * p1 R3 +
          (Real.sin (qcAngle c44 R3 c44) : ℂ) ^ 2 * p2 R3) = fun R3 ↦
          p2 R3 + (Real.cos (qcAngle c44 R3 c44) : ℂ) ^ 2 * (p1 R3 - p2 R3) from
        funext fun R3 ↦ by linear_combination p2 R3 * h1 R3]
      simpa using hp2'.add hcc
    · simpa [qcIsoFundSol_apply] using hcs
    · simpa [qcIsoFundSol_apply] using hcs
    · simp only [Fin.isValue, one_ne_zero, ite_false, ite_true, qcIsoFundSol_apply]
      rw [show (fun R3 ↦ (Real.sin (qcAngle c44 R3 c44) : ℂ) ^ 2 * p1 R3 +
          (Real.cos (qcAngle c44 R3 c44) : ℂ) ^ 2 * p2 R3) = fun R3 ↦
          p2 R3 + (Real.sin (qcAngle c44 R3 c44) : ℂ) ^ 2 * (p1 R3 - p2 R3) from
        funext fun R3 ↦ by linear_combination p2 R3 * h1 R3]
      simpa using hp2'.add hss
  · have hcos : Filter.Tendsto (fun R3 ↦ (Real.cos (qcAngle c44 R3 K2) : ℂ))
        (𝓝[>] 0) (𝓝 (1 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_one] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_cos_qcAngle_zero_coupling_of_gt hgt)
    have hsin : Filter.Tendsto (fun R3 ↦ (Real.sin (qcAngle c44 R3 K2) : ℂ))
        (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_sin_qcAngle_zero_coupling_of_gt hgt)
    have ht := tendsto_qcFundSol_entry_of_cos_sin
      (by simpa [max_eq_left hgt.le] using hp1)
      (by simpa [min_eq_right hgt.le] using hp2) hcos hsin i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    all_goals simpa [qcIsoFundSol_apply] using ht

/-- Physical right-hand zero-coupling limit
`lim_{R₃ → 0⁺} g*(x, ξ; c44, R₃, K2) = g*_iso(x, ξ; c44, K2)` for all `0 < c44`, `0 < K2`,
`0 < rho`, `0 < omega`, `x ≠ xi`, and `x ≠ qcImagePoint xi`. -/
theorem tendsto_qcHalfPlaneGreen_zero_coupling {c44 K2 rho omega : ℝ}
    (hc : 0 < c44) (hK : 0 < K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (hx' : x ≠ qcImagePoint xi) :
    Filter.Tendsto (fun R3 ↦ qcHalfPlaneGreen c44 R3 K2 rho omega x xi)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (qcIsoHalfPlaneGreen c44 K2 rho omega x xi)) := by
  simp_rw [qcHalfPlaneGreen_def, qcGreenCorrectionMat_def, qcIsoHalfPlaneGreen_def]
  exact (tendsto_qcFundSol_zero_coupling hc hK hrho homega hx).add
    (tendsto_qcFundSol_zero_coupling hc hK hrho homega hx')

end UncoupledLimit

end Papers.arxiv_2511_13354
