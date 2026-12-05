module

public import Papers.arxiv_2511_13354.HalfPlaneGreen.BoundaryAndLimits

/-!
# Half-Plane Green's Function and Non-Uniqueness Concrete Witnesses

Concrete `(4, 1, 3)` non-uniqueness witness for full-plane fundamental solutions under smooth
bounded plane-wave homogeneous perturbations (`qcFundSol_nonunique_witness`, Section 3.2,
line 249) and non-vacuity witness for the half-plane Green's matrix (`qcHalfPlaneGreen_witness`)
for Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva, *"Half-plane Green\`s function
for anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Filter InnerProductSpace Laplacian Matrix MeasureTheory Metric
open scoped ContDiff LineDeriv RealInnerProductSpace SchwartzMap Topology

/-! ### Concrete `(4, 1, 3)` Non-Vacuity and Non-Uniqueness Witnesses -/

section Witnesses

private theorem qcFundSol_ne_zero {c44 R3 K2 rho omega : ℝ} (hwell : IsWellPosedQC c44 R3 K2)
    (hrho : 0 < rho) (homega : 0 < omega) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcFundSol c44 R3 K2 rho omega x xi ≠ 0 := by
  intro hzero
  have hpsi := hwell.qcAngle_mem_Ioo
  have hcos : (Real.cos (qcAngle c44 R3 K2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1, Real.pi_pos], hpsi.2⟩).ne'
  have hh00 : qcDecoupledFundMat c44 R3 K2 rho omega x xi 0 0 ≠ 0 := by
    rw [qcDecoupledFundMat_apply]
    exact qcScalarFundSol_ne_zero (qcEigenvaluePos_pos hwell.isPosDefQC) hrho homega hcos hx
  have hmul : (qcRotationMatrixC (qcAngle c44 R3 K2))ᵀ * qcFundSol c44 R3 K2 rho omega x xi =
      qcDecoupledFundMat c44 R3 K2 rho omega x xi := by
    rw [qcFundSol_def, ← Matrix.mul_assoc, qcRotationMatrixC_transpose_mul, Matrix.one_mul]
  rw [hzero, Matrix.mul_zero] at hmul; exact hh00 (congr_fun (congr_fun hmul.symm 0) 0)

private lemma hasFDerivAt_cexp_zero_coord (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ)))
      ((Complex.I * (k : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ))) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0))) x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (Complex.I * (k : ℂ)) * L0 y)
      ((Complex.I * (k : ℂ)) • L0) x := ((Complex.I * (k : ℂ)) • L0).hasFDerivAt
  refine hL.cexp.congr_fderiv ?_
  ext y; simp [L0, smul_apply]; ring

private lemma planarScalarLaplacian_cexp_zero_coord (k : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))) x =
      -((k : ℂ) ^ 2) * Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦
    Complex.exp (Complex.I * (k : ℂ) * (y 0 : ℂ))
  have hf : ∀ y, fderiv ℝ f y =
      (Complex.I * (k : ℂ) * f y) •
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) :=
    fun y ↦ (hasFDerivAt_cexp_zero_coord k y).fderiv
  have hp0 : Elasticity.planarPartial 0 f = fun y ↦ Complex.I * (k : ℂ) * f y := by
    ext y; rw [Elasticity.planarPartial_def, hf y]; simp [Elasticity.planarBasis_def]
  have hp1 : Elasticity.planarPartial 1 f = fun _ ↦ 0 := by
    ext y; rw [Elasticity.planarPartial_def, hf y]; simp [Elasticity.planarBasis_def]
  have hp00 : Elasticity.planarPartial 0 (Elasticity.planarPartial 0 f) x =
      -((k : ℂ) ^ 2) * f x := by
    rw [hp0, Elasticity.planarPartial_const_mul, Elasticity.planarPartial_def, hf x]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Elasticity.planarBasis_def,
      PiLp.proj_apply, PiLp.single_apply, Fin.isValue, Complex.ofRealCLM_apply, smul_eq_mul]
    simp only [ite_true, Complex.ofReal_one, mul_one]
    ring_nf; rw [Complex.I_sq]; ring
  have hp11 : Elasticity.planarPartial 1 (Elasticity.planarPartial 1 f) x = 0 := by
    rw [hp1]; simp
  rw [Elasticity.planarScalarLaplacian_def, hp00, hp11, add_zero]

private lemma planarScalarLaplacian_zero_fun (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) x = 0 := by
  rw [Elasticity.planarScalarLaplacian_def, show Elasticity.planarPartial 0
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from funext fun _ ↦ by simp,
    show Elasticity.planarPartial 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℂ)) = 0 from
      funext fun _ ↦ by simp]; simp

private lemma integral_laplacian_mul_cexp_zero_coord (k : ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    ∫ x : EuclideanSpace ℝ (Fin 2),
      Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x *
        Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ)) =
      -((k : ℂ) ^ 2) *
        ∫ x : EuclideanSpace ℝ (Fin 2),
          φ x * Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ)) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (Complex.I * (k : ℂ) * (x 0 : ℂ))
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_norm : ∀ x, ‖g x‖ = 1 := fun x ↦ by
    dsimp only [g]
    rw [show Complex.I * (k : ℂ) * (x 0 : ℂ) = ((k * x 0 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (k * x 0)
  have hint (η : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ η x * g x) :=
    η.integrable.norm.mono' (η.continuous.mul hg_cont).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [norm_mul, hg_norm x, mul_one])
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hibp0 (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      ∫ x : EuclideanSpace ℝ (Fin 2), (∂_{b 0} ψ) x * g x =
        -(Complex.I * (k : ℂ)) * ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * g x := by
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ψ x * (Complex.I * (k : ℂ) * g x)) :=
      ((hint ψ).const_mul (Complex.I * (k : ℂ))).congr (.of_forall fun x ↦ by dsimp only; ring)
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (hint (∂_{b 0} ψ)) h2 (hint ψ)
      (fun x _ ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact ((ψ.smooth 1).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b 0))
      (fun x _ ↦ by
        simpa [b, g, EuclideanSpace.basisFun_apply] using
          (hasFDerivAt_cexp_zero_coord k x).hasLineDerivAt (b 0))
    simp only [ContinuousLinearMap.mul_apply'] at h
    have hrhs : ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * (Complex.I * (k : ℂ) * g x) =
        (Complex.I * (k : ℂ)) * ∫ x : EuclideanSpace ℝ (Fin 2), ψ x * g x := by
      rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; ring)
    rw [hrhs] at h; linear_combination h
  have hibp1 (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
      ∫ x : EuclideanSpace ℝ (Fin 2), (∂_{b 1} ψ) x * g x = 0 := by
    have hzero_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (ContinuousLinearMap.mul ℝ ℂ) (ψ x) (0 : ℂ)) volume := by
      simp
    have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := volume) (B := ContinuousLinearMap.mul ℝ ℂ) (hint (∂_{b 1} ψ))
      hzero_int (hint ψ)
      (fun x _ ↦ by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
        exact ((ψ.smooth 1).differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (b 1))
      (fun x _ ↦ by
        simpa [b, g, EuclideanSpace.basisFun_apply] using
          (hasFDerivAt_cexp_zero_coord k x).hasLineDerivAt (b 1))
    simp only [ContinuousLinearMap.mul_apply', mul_zero, integral_zero] at h
    linear_combination h
  have hsplit : (fun x : EuclideanSpace ℝ (Fin 2) ↦ Δ (φ : _ → ℂ) x * g x) =
      fun x ↦ (∂_{b 0} (∂_{b 0} φ) x * g x) + (∂_{b 1} (∂_{b 1} φ) x * g x) := by
    ext x; rw [← SchwartzMap.laplacian_apply, SchwartzMap.laplacian_eq_sum b, Fin.sum_univ_two]
    simp [add_mul]
  rw [hsplit, integral_add (hint (∂_{b 0} (∂_{b 0} φ))) (hint (∂_{b 1} (∂_{b 1} φ))),
    hibp0 (∂_{b 0} φ), hibp0 φ, hibp1 (∂_{b 1} φ), add_zero]
  ring_nf; rw [Complex.I_sq]; ring

/-- Concrete full-plane non-uniqueness witness for the fundamental solution at `(4, 1, 3)`,
`ρ = 1`, `ω = 1` (Section 3.2, line 249): adding a smooth bounded plane-wave homogeneous
solution `Y` to `qcFundSol 4 1 3 1 1 · xi` yields a distinct `C^∞` off-diagonal solution
satisfying the exact same full-plane distributional PDE `-δ(x - ξ) I₂`. -/
theorem qcFundSol_nonunique_witness :
    ∃ Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ,
      Y 0 ≠ 0 ∧
      (∀ xi : EuclideanSpace ℝ (Fin 2),
        (fun z ↦ qcFundSol 4 1 3 1 1 z xi + Y z) ≠
          (fun z ↦ qcFundSol 4 1 3 1 1 z xi)) ∧
      (∀ i j : Fin 2, ContDiff ℝ ∞ (fun z ↦ Y z i j)) ∧
      (∀ x (i j : Fin 2), ‖Y x i j‖ ≤ 1) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), qcMatrixHelmholtzOp 4 1 3 1 1 Y x = 0) ∧
      (∀ (xi x : EuclideanSpace ℝ (Fin 2)), x ≠ xi →
        qcMatrixHelmholtzOp 4 1 3 1 1
          (fun z ↦ qcFundSol 4 1 3 1 1 z xi + Y z) x = 0) ∧
      (∀ (xi : EuclideanSpace ℝ (Fin 2)) (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (i j : Fin 2),
        ∫ x : EuclideanSpace ℝ (Fin 2),
          ∑ m : Fin 2,
            (qcConstitutiveMatrixC 4 1 3 i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x +
              qcFrequencyMatrixC 1 1 i m * φ x) *
            (qcFundSol 4 1 3 1 1 x xi m j + Y x m j) =
          -(φ xi) • (1 : Matrix (Fin 2) (Fin 2) ℂ) i j) := by
  let a1 := qcEigenvaluePos 4 1 3
  let k1 := qcWaveNumber a1 1 1
  let Q := qcRotationMatrixC (qcAngle 4 1 3)
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦
    Complex.exp (Complex.I * (k1 : ℂ) * (x 0 : ℂ))
  let H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then g x else 0
  let Y : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ := fun x ↦ Q * H x
  have ha1 : 0 < a1 := qcEigenvaluePos_pos isWellPosedQC_witness.isPosDefQC
  have hdisp : (a1 : ℂ) * (k1 : ℂ) ^ 2 = ((1 * 1 ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast mul_qcWaveNumber_sq ha1 zero_le_one 1
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hg_smooth : ContDiff ℝ ∞ g := by
    have hL : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (Complex.I * (k1 : ℂ)) *
          ((Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)) y)) :=
      contDiff_const.mul
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).contDiff
    simpa [g, mul_assoc] using hL.cexp
  have hg_norm : ∀ x, ‖g x‖ = 1 := fun x ↦ by
    dsimp only [g]
    rw [show Complex.I * (k1 : ℂ) * (x 0 : ℂ) = ((k1 * x 0 : ℝ) : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (k1 * x 0)
  have hY_entry (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
      Y x i j = if j = 0 then Q i 0 * g x else 0 := by
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp [Y, H, Matrix.mul_apply]
    · simp [Y, H, Matrix.mul_apply]
  have hY0 : Y 0 ≠ 0 := by
    intro hzero
    have h00 := congr_fun (congr_fun hzero 0) 0
    rw [hY_entry] at h00
    have hpsi := qcAngle_witness_mem_Ioo
    have hcos : (Real.cos (qcAngle 4 1 3) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1, Real.pi_pos], hpsi.2⟩).ne'
    simp only [Q, g, ite_true, qcRotationMatrixC_apply, qcRotationMatrix_apply,
      PiLp.zero_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h00
    exact hcos h00
  have hYsmooth : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun z ↦ Y z i j) := by
    intro i j; simp_rw [hY_entry]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simpa using contDiff_const.mul hg_smooth
    · simp [contDiff_const]
  have hYhom : ∀ x : EuclideanSpace ℝ (Fin 2), qcMatrixHelmholtzOp 4 1 3 1 1 Y x = 0 := by
    intro x
    have hH2 : ∀ i j : Fin 2, ContDiffAt ℝ 2 (fun z ↦ H z i j) x := by
      intro i j
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simpa [H] using hg_smooth.contDiffAt.of_le (by simp)
      · simpa [H] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ ↦ (0 : ℂ)) x)
      · simpa [H] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ ↦ (0 : ℂ)) x)
      · simpa [H] using (contDiffAt_const : ContDiffAt ℝ 2 (fun _ ↦ (0 : ℂ)) x)
    change qcMatrixHelmholtzOp 4 1 3 1 1
      (fun y ↦ qcRotationMatrixC (qcAngle 4 1 3) * H y) x = 0
    rw [isWellPosedQC_witness.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff 1 1 hH2,
      qcDecoupledHelmholtzOp_eq_zero_iff]
    intro i j
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    all_goals obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [H, Matrix.of_apply, Fin.isValue, and_self, ite_true]
      rw [planarScalarLaplacian_cexp_zero_coord k1 x]; linear_combination -g x * hdisp
    · simp [H, planarScalarLaplacian_zero_fun]
    · simp [H, planarScalarLaplacian_zero_fun]
    · simp [H, planarScalarLaplacian_zero_fun]
  refine ⟨Y, hY0, fun xi heq ↦ hY0 (by simpa using congr_fun heq 0), hYsmooth, ?_, hYhom, ?_, ?_⟩
  · intro x i j; rw [hY_entry]
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · simp only [ite_true, norm_mul, hg_norm x, mul_one]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp only [Q, qcRotationMatrixC_apply, qcRotationMatrix_apply, Fin.isValue, ite_true,
          Complex.norm_real]
        exact Real.abs_cos_le_one _
      · simp only [Q, qcRotationMatrixC_apply, qcRotationMatrix_apply, Fin.isValue,
          Fin.reduceEq, ite_false, ite_true, Complex.norm_real]
        exact Real.abs_sin_le_one _
    · simp
  · intro xi x hx
    exact qcMatrixHelmholtzOp_qcFundSol_add_eq_zero isWellPosedQC_witness one_pos one_pos hx
      (fun i j ↦ (hYsmooth i j).contDiffAt.of_le (by simp)) (hYhom x)
  · intro xi φ i j
    let C := qcConstitutiveMatrixC 4 1 3
    let G := qcFrequencyMatrixC 1 1
    let A := qcDiagMatrixC a1 (qcEigenvalueNeg 4 1 3)
    have hCQ : C * Q = Q * A := by
      calc C * Q = 1 * (C * Q) := by rw [Matrix.one_mul]
        _ = (Q * Qᵀ) * (C * Q) := by rw [qcRotationMatrixC_mul_transpose]
        _ = Q * (Qᵀ * C * Q) := by simp only [Matrix.mul_assoc]
        _ = Q * A := by
          rw [qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul isWellPosedQC_witness]
    have hGQ : G * Q = Q * G := by
      dsimp only [G]
      rw [qcFrequencyMatrixC_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    have hint_g (η : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ η x * g x) :=
      η.integrable.norm.mono' (η.continuous.mul hg_cont).aestronglyMeasurable
        (.of_forall fun x ↦ by rw [norm_mul, hg_norm x, mul_one])
    have hint_Y (η : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (m : Fin 2) :
        Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ η x * Y x m j) := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp_rw [hY_entry]; simp only [ite_true]
        simpa [mul_left_comm] using (hint_g η).const_mul (Q m 0)
      · simp [hY_entry]
    have hYdist : ∫ x : EuclideanSpace ℝ (Fin 2),
        ∑ m : Fin 2,
          (C i m * Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x + G i m * φ x) * Y x m j = 0 := by
      obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · simp_rw [hY_entry]; simp only [ite_true]
        have hintegrand : (fun x : EuclideanSpace ℝ (Fin 2) ↦
            ∑ m : Fin 2, (C i m * Δ (φ : _ → ℂ) x + G i m * φ x) * (Q m 0 * g x)) =
            fun x ↦ Q i 0 * ((a1 : ℂ) * (Δ (φ : _ → ℂ) x * g x) +
              ((1 * 1 ^ 2 : ℝ) : ℂ) * (φ x * g x)) := by
          ext x
          have hCQ0 : C i 0 * Q 0 0 + C i 1 * Q 1 0 = (Q * A) i 0 := by
            rw [← hCQ, Matrix.mul_apply, Fin.sum_univ_two]
          have hGQ0 : G i 0 * Q 0 0 + G i 1 * Q 1 0 = (Q * G) i 0 := by
            rw [← hGQ, Matrix.mul_apply, Fin.sum_univ_two]
          have hQA0 : (Q * A) i 0 = Q i 0 * (a1 : ℂ) := by
            simp [A, Matrix.mul_apply, Fin.sum_univ_two]
          have hQG0 : (Q * G) i 0 = Q i 0 * ((1 * 1 ^ 2 : ℝ) : ℂ) := by
            simp [G, Matrix.mul_apply]
          rw [Fin.sum_univ_two]
          linear_combination (Δ (φ : _ → ℂ) x * g x) * (hCQ0.trans hQA0) +
            (φ x * g x) * (hGQ0.trans hQG0)
        have hlap_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
            Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x * g x) := by
          simpa [SchwartzMap.laplacian_apply] using hint_g (Δ φ)
        rw [hintegrand, integral_const_mul,
          integral_add (hlap_int.const_mul _) ((hint_g φ).const_mul _),
          integral_const_mul, integral_const_mul, integral_laplacian_mul_cexp_zero_coord k1 φ]
        have hdisp' : (a1 : ℂ) * (k1 : ℂ) ^ 2 = (1 : ℂ) := by simpa using hdisp
        push_cast
        linear_combination -Q i 0 * (∫ x : EuclideanSpace ℝ (Fin 2), φ x * g x) * hdisp'
      · simp [hY_entry]
    have hlap_Y : ∀ m : Fin 2, Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Δ (φ : EuclideanSpace ℝ (Fin 2) → ℂ) x * Y x m j) := fun m ↦ by
      simpa [SchwartzMap.laplacian_apply] using hint_Y (Δ φ) m
    have hmain := integral_qcMatrixHelmholtzOp_mul_qcFundSol_add isWellPosedQC_witness
      one_pos one_pos xi φ i j hlap_Y (hint_Y φ) hYdist
    simpa [Matrix.one_apply, mul_comm] using hmain

/-- Concrete non-vacuity witness at `(4, 1, 3)`, `ρ = 1`, `ω = 1`, `ξ = (0, -1)`, interior point
`x = (1, -2)`, and boundary point `x_b = (1, 0)`. -/
theorem qcHalfPlaneGreen_witness :
    let ξ := Elasticity.planarRealVecMk 0 (-1); let x := Elasticity.planarRealVecMk 1 (-2)
    let x_b := Elasticity.planarRealVecMk 1 0
    ξ ∈ lowerHalfPlane ∧ (x ∈ lowerHalfPlane ∧ x ≠ ξ) ∧ x_b ∈ lowerHalfPlaneBoundary ∧
      qcMatrixHelmholtzOp 4 1 3 1 1 (fun z ↦ qcHalfPlaneGreen 4 1 3 1 1 z ξ) x = 0 ∧
      qcMatrixHelmholtzOp 4 1 3 1 1 (fun z ↦ qcGreenCorrectionMat 4 1 3 1 1 z ξ) x = 0 ∧
      qcMatrixHelmholtzOp 4 1 3 1 1 (fun z ↦ qcGreenCorrectionMat 4 1 3 1 1 z ξ) x_b = 0 ∧
      (∀ j : Fin 2, phononTraction 4 1 (Elasticity.planarBasis 1)
          (fun z ↦ qcHalfPlaneGreen 4 1 3 1 1 z ξ 0 j)
          (fun z ↦ qcHalfPlaneGreen 4 1 3 1 1 z ξ 1 j) x_b = 0 ∧
        phasonTraction 1 3 (Elasticity.planarBasis 1)
          (fun z ↦ qcHalfPlaneGreen 4 1 3 1 1 z ξ 0 j)
          (fun z ↦ qcHalfPlaneGreen 4 1 3 1 1 z ξ 1 j) x_b = 0) ∧
      qcGreenCorrectionMat 4 1 3 1 1 x_b ξ ≠ 0 ∧
      qcHalfPlaneGreen 4 1 3 1 1 x_b ξ ≠ 0 := by
  intro ξ x x_b
  have hxi : ξ ∈ lowerHalfPlane := by simp [ξ]
  have hx_mem : x ∈ lowerHalfPlane := by simp [x]
  have hx1_le : x 1 ≤ 0 := ((mem_lowerHalfPlane_iff x).mp hx_mem).le
  have hxb1_le : x_b 1 ≤ 0 := by
    have h0 : x_b 1 = 0 := by simp [x_b]
    exact h0.le
  have hx_ne : x ≠ ξ := fun h ↦ by simpa [x, ξ] using congr_arg (fun v ↦ v 0) h
  have hxb_ne : x_b ≠ ξ := fun h ↦ by simpa [x_b, ξ] using congr_arg (fun v ↦ v 1) h
  have hcorr_ne : qcGreenCorrectionMat 4 1 3 1 1 x_b ξ ≠ 0 := by
    rw [qcGreenCorrectionMat_def]
    exact qcFundSol_ne_zero isWellPosedQC_witness one_pos one_pos
      (ne_qcImagePoint_of_coord_one_nonpos hxb1_le ((mem_lowerHalfPlane_iff ξ).mp hxi))
  have hgreen_ne : qcHalfPlaneGreen 4 1 3 1 1 x_b ξ ≠ 0 := by
    rw [qcHalfPlaneGreen_def,
      qcGreenCorrectionMat_eq_qcFundSol_of_coord_one_eq_zero 4 1 3 1 1 (by simp [x_b]) ξ,
      ← two_smul ℂ]
    exact smul_ne_zero two_ne_zero
      (qcFundSol_ne_zero isWellPosedQC_witness one_pos one_pos hxb_ne)
  exact ⟨hxi, ⟨hx_mem, hx_ne⟩, by simp [x_b],
    qcMatrixHelmholtzOp_qcHalfPlaneGreen_eq_zero isWellPosedQC_witness one_pos one_pos hx1_le hxi
      hx_ne,
    qcMatrixHelmholtzOp_qcGreenCorrectionMat_eq_zero isWellPosedQC_witness one_pos one_pos
      hx1_le hxi,
    qcMatrixHelmholtzOp_qcGreenCorrectionMat_eq_zero isWellPosedQC_witness one_pos one_pos
      hxb1_le hxi,
    fun j ↦ ⟨phononTraction_qcHalfPlaneGreen_eq_zero isWellPosedQC_witness.isPosDefQC one_pos
        one_pos (by simp [x_b]) (by simp [ξ]) j, phasonTraction_qcHalfPlaneGreen_eq_zero
        isWellPosedQC_witness.isPosDefQC one_pos one_pos (by simp [x_b]) (by simp [ξ]) j⟩,
    hcorr_ne, hgreen_ne⟩

end Witnesses

end Papers.arxiv_2511_13354
