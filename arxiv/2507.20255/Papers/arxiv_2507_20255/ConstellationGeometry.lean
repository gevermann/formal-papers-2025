module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brendon McBain, Yi Hong, Emanuele Viterbo,
   "Stochastic Channel Models for Satellite Mega-Constellations", arXiv:2507.20255 (v1),
   https://arxiv.org/abs/2507.20255, DOI: https://doi.org/10.1109/TCOMM.2025.3591171. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2507_20255.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Constellation Geometry and Deterministic Signal Propagation Theorems

This module proves the 3D local spherical frame properties, circular prograde LEO orbital
kinematics, user-satellite central and elevation angle identities, sliced visible-cap
central-angle support characterizations, channel-gain and propagation-delay monotonicity
and bijective inversion (`\label{prop:pl}`, `\label{prop:delay}`), and the exact
spherical-coordinate Doppler shift formula (`\label{thm:doppler}`, Appendix A) from
Sections I–III of `arXiv:2507.20255v1` under standard Lean axioms (`main.tex` lines
135–307 and 662–694).
-/

public section
namespace Papers.arxiv_2507_20255

open Real
open scoped Matrix

/-! ### Rotated local spherical coordinate frame -/

/-- The local spherical basis `(r̂, θ̂, ϕ̂)` is orthonormal at every `(θ, ϕ)`. -/
theorem orthonormal_localSphericalBasis (θ ϕ : ℝ) :
    Orthonormal ℝ ![sphericalRadialUnit θ ϕ, sphericalAzimuthUnit θ, sphericalPolarUnit θ ϕ] := by
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sphericalRadialUnit_apply,
      sphericalAzimuthUnit_apply, sphericalPolarUnit_apply, PiLp.inner_apply,
      Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] <;>
    ring_nf <;> simp only [Real.cos_sq'] <;> ring

theorem norm_sphericalRadialUnit (θ ϕ : ℝ) : ‖sphericalRadialUnit θ ϕ‖ = 1 :=
  (orthonormal_localSphericalBasis θ ϕ).1 0
theorem norm_sphericalAzimuthUnit (θ : ℝ) : ‖sphericalAzimuthUnit θ‖ = 1 :=
  (orthonormal_localSphericalBasis θ 0).1 1
theorem norm_sphericalPolarUnit (θ ϕ : ℝ) : ‖sphericalPolarUnit θ ϕ‖ = 1 :=
  (orthonormal_localSphericalBasis θ ϕ).1 2
/-- Right orthogonality of the Cartesian-to-local-spherical transformation matrix. -/
theorem localSphericalMatrix_mul_transpose (θ ϕ : ℝ) :
    localSphericalMatrix θ ϕ * (localSphericalMatrix θ ϕ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte,
      localSphericalMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    ring_nf <;> simp only [Real.cos_sq'] <;> ring
/-- Left orthogonality of the Cartesian-to-local-spherical transformation matrix. -/
theorem transpose_mul_localSphericalMatrix (θ ϕ : ℝ) :
    (localSphericalMatrix θ ϕ)ᵀ * localSphericalMatrix θ ϕ = 1 :=
  mul_eq_one_comm.mpr (localSphericalMatrix_mul_transpose θ ϕ)
theorem localSphericalMatrix_row_zero (θ ϕ : ℝ) :
    WithLp.toLp 2 (localSphericalMatrix θ ϕ 0) = sphericalRadialUnit θ ϕ := by
  ext j; fin_cases j <;> simp [sphericalRadialUnit_apply, localSphericalMatrix_apply]
theorem localSphericalMatrix_row_one (θ ϕ : ℝ) :
    WithLp.toLp 2 (localSphericalMatrix θ ϕ 1) = sphericalAzimuthUnit θ := by
  ext j; fin_cases j <;> simp [sphericalAzimuthUnit_apply, localSphericalMatrix_apply]
theorem localSphericalMatrix_row_two (θ ϕ : ℝ) :
    WithLp.toLp 2 (localSphericalMatrix θ ϕ 2) = sphericalPolarUnit θ ϕ := by
  ext j; fin_cases j <;> simp [sphericalPolarUnit_apply, localSphericalMatrix_apply]
/-- Expansion of the local spherical basis in the standard Cartesian basis. -/
theorem localSphericalBasis_eq_sum_cartesian (θ ϕ : ℝ) (i : Fin 3) :
    ![sphericalRadialUnit θ ϕ, sphericalAzimuthUnit θ, sphericalPolarUnit θ ϕ] i =
      ∑ j : Fin 3, localSphericalMatrix θ ϕ i j • EuclideanSpace.single j (1 : ℝ) := by
  ext k; fin_cases i <;> fin_cases k <;>
    simp [Fin.sum_univ_three, localSphericalMatrix_apply, sphericalRadialUnit_apply,
      sphericalAzimuthUnit_apply, sphericalPolarUnit_apply]

/-! ### LEO circular prograde orbit kinematics -/

private lemma hasDerivAt_euclideanSpace_three {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t) : HasDerivAt f f' t := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  exact ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      (hf i).smul_const (e i)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by
      simpa only [e, EuclideanSpace.basisFun_inner] using (e.sum_repr' (f s)).symm)).congr_deriv
    (by simpa only [e, EuclideanSpace.basisFun_inner] using e.sum_repr' f')
/-- Every point on a circular prograde orbit of nonnegative radius `R` has norm `R`. -/
theorem norm_circularOrbitPoint {R : ℝ} (hR : 0 ≤ R) (θ₀ b ω : ℝ) :
    ‖circularOrbitPoint R θ₀ b ω‖ = R := by
  have hsq : ‖circularOrbitPoint R θ₀ b ω‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [circularOrbitPoint_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp only [Real.cos_sq']; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hR]
/-- Instantaneous 3D velocity vector along the circular prograde orbit of speed `v`. -/
noncomputable def circularOrbitVelocity (v θ₀ b ω : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  v • !₂[-Real.cos θ₀ * Real.sin ω - Real.sin θ₀ * Real.cos b * Real.cos ω,
    -Real.sin θ₀ * Real.sin ω + Real.cos θ₀ * Real.cos b * Real.cos ω, Real.sin b * Real.cos ω]
theorem circularOrbitVelocity_def :
    circularOrbitVelocity = fun v θ₀ b ω ↦
      v • !₂[-Real.cos θ₀ * Real.sin ω - Real.sin θ₀ * Real.cos b * Real.cos ω,
        -Real.sin θ₀ * Real.sin ω + Real.cos θ₀ * Real.cos b * Real.cos ω,
        Real.sin b * Real.cos ω] := by rfl
@[simp] theorem circularOrbitVelocity_apply (v θ₀ b ω : ℝ) :
    circularOrbitVelocity v θ₀ b ω =
      v • !₂[-Real.cos θ₀ * Real.sin ω - Real.sin θ₀ * Real.cos b * Real.cos ω,
        -Real.sin θ₀ * Real.sin ω + Real.cos θ₀ * Real.cos b * Real.cos ω,
        Real.sin b * Real.cos ω] := by rfl
/-- Time derivative of a circular prograde LEO trajectory with angular speed `v / R`. -/
theorem hasDerivAt_circularOrbitPoint {R : ℝ} (hR : 0 < R) (v θ₀ b ω₀ t : ℝ) :
    HasDerivAt (fun s ↦ circularOrbitPoint R θ₀ b (ω₀ + (v / R) * s))
      (circularOrbitVelocity v θ₀ b (ω₀ + (v / R) * t)) t := by
  have hω : HasDerivAt (fun s ↦ ω₀ + (v / R) * s) (v / R) t := by
    simpa using ((hasDerivAt_id t).const_mul (v / R)).const_add ω₀
  have hRne : R ≠ 0 := hR.ne'
  refine hasDerivAt_euclideanSpace_three fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, circularOrbitPoint_apply,
    circularOrbitVelocity_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · exact (((hω.cos.const_mul (Real.cos θ₀)).sub
      (hω.sin.const_mul (Real.sin θ₀ * Real.cos b))).const_mul R).congr_deriv (by field_simp)
  · exact (((hω.cos.const_mul (Real.sin θ₀)).add
      (hω.sin.const_mul (Real.cos θ₀ * Real.cos b))).const_mul R).congr_deriv (by field_simp)
  · exact ((hω.sin.const_mul (Real.sin b)).const_mul R).congr_deriv (by field_simp)
/-- Constant speed `v` of a circular prograde LEO satellite. -/
theorem norm_circularOrbitVelocity {v : ℝ} (hv : 0 ≤ v) (θ₀ b ω : ℝ) :
    ‖circularOrbitVelocity v θ₀ b ω‖ = v := by
  have hsq : ‖circularOrbitVelocity v θ₀ b ω‖ ^ 2 = v ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three]
    simp only [circularOrbitVelocity_apply, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; simp only [Real.cos_sq']; ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hv]
/-- Tangency of the circular prograde orbital velocity to the spherical orbital shell. -/
theorem inner_circularOrbitPoint_circularOrbitVelocity (R v θ₀ b ω : ℝ) :
    inner ℝ (circularOrbitPoint R θ₀ b ω) (circularOrbitVelocity v θ₀ b ω) = 0 := by
  simp only [circularOrbitPoint_apply, circularOrbitVelocity_apply, PiLp.inner_apply,
    PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf; simp only [Real.cos_sq']; ring
/-- Polar angle `arccos (sin b * sin ω)` along an orbit of inclination `b ∈ [0, π / 2]`. -/
theorem arccos_sin_mul_sin_mem_Icc {b : ℝ} (hb : b ∈ Set.Icc 0 (Real.pi / 2)) (ω : ℝ) :
    Real.arccos (Real.sin b * Real.sin ω) ∈
      Set.Icc (polarInclination b) (Real.pi - polarInclination b) := by
  have hsinb := Real.sin_nonneg_of_mem_Icc ⟨hb.1, hb.2.trans (by linarith [Real.pi_pos])⟩
  have hbar : polarInclination b ∈ Set.Icc 0 Real.pi := by
    rw [polarInclination_apply]; exact ⟨by linarith [hb.2], by linarith [hb.1, Real.pi_pos]⟩
  have hcos : Real.cos (polarInclination b) = Real.sin b := by
    rw [polarInclination_apply, Real.cos_pi_div_two_sub]
  have h1 := Real.arccos_le_arccos (show Real.sin b * Real.sin ω ≤
    Real.cos (polarInclination b) by rw [hcos]; nlinarith [Real.sin_le_one ω])
  have h2 := Real.arccos_le_arccos (show -Real.cos (polarInclination b) ≤
    Real.sin b * Real.sin ω by rw [hcos]; nlinarith [Real.neg_one_le_sin ω])
  rw [Real.arccos_cos hbar.1 hbar.2] at h1
  rw [Real.arccos_neg, Real.arccos_cos hbar.1 hbar.2] at h2
  exact ⟨h1, h2⟩

/-! ### Central angle, line-of-sight distance, elevation angle, and visible cap -/

theorem centralAngle_mem_Icc (ϕu θ ϕ : ℝ) : centralAngle ϕu θ ϕ ∈ Set.Icc 0 Real.pi := by
  rw [centralAngle_apply]; exact ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
/-- Cosine of the user-satellite central angle. -/
theorem cos_centralAngle (ϕu θ ϕ : ℝ) :
    Real.cos (centralAngle ϕu θ ϕ) =
      Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ := by
  rw [centralAngle_apply]
  have hid : 1 - (Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ) ^ 2 =
      (Real.sin ϕ * Real.cos θ) ^ 2 +
        (Real.cos ϕu * Real.sin ϕ * Real.sin θ - Real.sin ϕu * Real.cos ϕ) ^ 2 := by
    ring_nf; simp only [Real.cos_sq']; ring
  have hsq : (Real.cos ϕu * Real.cos ϕ + Real.sin ϕu * Real.sin ϕ * Real.sin θ) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin ϕ * Real.cos θ),
      sq_nonneg (Real.cos ϕu * Real.sin ϕ * Real.sin θ - Real.sin ϕu * Real.cos ϕ)]
  exact Real.cos_arccos (by nlinarith) (by nlinarith)
theorem centralAngle_pi_sub (ϕu θ ϕ : ℝ) :
    centralAngle ϕu (Real.pi - θ) ϕ = centralAngle ϕu θ ϕ := by
  simp only [centralAngle_apply, Real.sin_pi_sub]
theorem centralAngle_add_two_pi (ϕu θ ϕ : ℝ) :
    centralAngle ϕu (θ + 2 * Real.pi) ϕ = centralAngle ϕu θ ϕ := by
  simp only [centralAngle_apply, Real.sin_add_two_pi]
theorem inner_sphericalRadialUnit_user (ϕu θ ϕ : ℝ) :
    inner ℝ (sphericalRadialUnit (Real.pi / 2) ϕu) (sphericalRadialUnit θ ϕ) =
      Real.cos (centralAngle ϕu θ ϕ) := by
  rw [cos_centralAngle]; simp [sphericalRadialUnit_apply, PiLp.inner_apply, Fin.sum_univ_three]
  ring
theorem lineOfSight_radicand_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) (σ : ℝ) :
    0 < r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ := by
  have hrR_mul : 0 < r * R := mul_pos hr (hr.trans hrR)
  nlinarith [Real.cos_le_one σ, sq_pos_of_pos (sub_pos.mpr hrR)]
theorem norm_lineOfSight_sq (r R ϕu θ ϕ : ℝ) :
    ‖lineOfSight r R ϕu θ ϕ‖ ^ 2 =
      r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (centralAngle ϕu θ ϕ) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three, cos_centralAngle]
  simp only [lineOfSight_apply, userPosition_apply, sphericalPoint_apply,
    sphericalRadialUnit_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Real.cos_pi_div_two, Real.sin_pi_div_two, Real.norm_eq_abs, sq_abs,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf; simp only [Real.cos_sq']; ring
/-- Euclidean norm of the user-satellite line-of-sight vector. -/
theorem norm_lineOfSight_eq (r R ϕu θ ϕ : ℝ) :
    ‖lineOfSight r R ϕu θ ϕ‖ =
      √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (centralAngle ϕu θ ϕ)) := by
  rw [← norm_lineOfSight_sq, Real.sqrt_sq (norm_nonneg _)]

theorem norm_lineOfSight_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) (ϕu θ ϕ : ℝ) :
    0 < ‖lineOfSight r R ϕu θ ϕ‖ := by
  rw [norm_lineOfSight_eq]; exact Real.sqrt_pos.mpr (lineOfSight_radicand_pos hr hrR _)

private lemma elevationDistance_eq_sqrt_sub {r R : ℝ} (hr : 0 < r) (ψ : ℝ) :
    elevationDistance r R ψ = √(R ^ 2 - r ^ 2 * Real.cos ψ ^ 2) - r * Real.sin ψ := by
  have h : r ^ 2 * ((R / r) ^ 2 - Real.cos ψ ^ 2) = R ^ 2 - r ^ 2 * Real.cos ψ ^ 2 := by
    have hrne : r ≠ 0 := hr.ne'; field_simp
  rw [elevationDistance_apply, mul_sub, ← show √(R ^ 2 - r ^ 2 * Real.cos ψ ^ 2) =
      r * √((R / r) ^ 2 - Real.cos ψ ^ 2) by
    rw [← h, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]]
theorem elevationDistance_pos {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) : 0 < elevationDistance r R ψ := by
  rw [elevationDistance_eq_sqrt_sub hr]
  have hsin := Real.sin_nonneg_of_mem_Icc ⟨hψ.1, hψ.2.trans (by linarith [Real.pi_pos])⟩
  have hrR2 : r ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr, abs_of_pos (hr.trans hrR)])
  have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _)
    (show (r * Real.sin ψ) ^ 2 < R ^ 2 - r ^ 2 * Real.cos ψ ^ 2 by
      nlinarith [Real.sin_sq_add_cos_sq ψ])
  rw [Real.sqrt_sq (mul_nonneg hr.le hsin)] at hsqrt; linarith
private lemma elevationDistance_quadratic {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R) :
    elevationDistance r R ψ ^ 2 + 2 * r * elevationDistance r R ψ * Real.sin ψ +
      r ^ 2 = R ^ 2 := by
  have hrR2 : r ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr, abs_of_pos (hr.trans hrR)])
  have hrad : 0 ≤ R ^ 2 - r ^ 2 * Real.cos ψ ^ 2 := by nlinarith [Real.cos_sq_le_one ψ]
  have hd : elevationDistance r R ψ + r * Real.sin ψ = √(R ^ 2 - r ^ 2 * Real.cos ψ ^ 2) := by
    linarith [elevationDistance_eq_sqrt_sub (R := R) hr ψ]
  have hsq : (elevationDistance r R ψ + r * Real.sin ψ) ^ 2 = R ^ 2 - r ^ 2 * Real.cos ψ ^ 2 := by
    rw [hd, Real.sq_sqrt hrad]
  linear_combination hsq - r ^ 2 * Real.sin_sq_add_cos_sq ψ
private lemma maxCentralAngle_arg_bounds {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) :
    r / R ≤ (r ^ 2 + R ^ 2 - elevationDistance r R ψ ^ 2) / (2 * r * R) ∧
      (r ^ 2 + R ^ 2 - elevationDistance r R ψ ^ 2) / (2 * r * R) ≤ 1 := by
  have hR : 0 < R := hr.trans hrR
  have hd : 0 < elevationDistance r R ψ := elevationDistance_pos hr hrR hψ
  have hrd : 0 < r * elevationDistance r R ψ := mul_pos hr hd
  have hsin0 := Real.sin_nonneg_of_mem_Icc ⟨hψ.1, hψ.2.trans (by linarith [Real.pi_pos])⟩
  have hquad := elevationDistance_quadratic (ψ := ψ) hr hrR
  have hd_upper : elevationDistance r R ψ ^ 2 ≤ R ^ 2 - r ^ 2 := by nlinarith
  have hd_lower : R - r ≤ elevationDistance r R ψ := by
    have hsq := Real.sqrt_le_sqrt
      (show R ^ 2 ≤ (elevationDistance r R ψ + r) ^ 2 by nlinarith [Real.sin_le_one ψ])
    rw [Real.sqrt_sq hR.le, Real.sqrt_sq (by linarith)] at hsq; linarith
  have hd_sq_lower : (R - r) ^ 2 ≤ elevationDistance r R ψ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos (sub_pos.mpr hrR), abs_of_pos hd]; exact hd_lower)
  have hden : 0 < 2 * r * R := by positivity
  exact ⟨(div_le_div_iff₀ hR hden).mpr (by nlinarith), (div_le_one hden).mpr (by nlinarith)⟩

/-- Equivalence of elevation-angle distance and central-angle distance at `maxCentralAngle`. -/
theorem elevationDistance_eq_sqrt_cos_maxCentralAngle {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) :
    elevationDistance r R ψ =
      √(r ^ 2 + R ^ 2 - 2 * r * R * Real.cos (maxCentralAngle r R ψ)) := by
  have hR : 0 < R := hr.trans hrR
  have hbds := maxCentralAngle_arg_bounds hr hrR hψ
  have hrR_pos : 0 < r / R := div_pos hr hR
  rw [maxCentralAngle_apply, Real.cos_arccos (by linarith) hbds.2]
  have hden : 2 * r * R ≠ 0 := by positivity
  rw [show r ^ 2 + R ^ 2 -
        2 * r * R * ((r ^ 2 + R ^ 2 - elevationDistance r R ψ ^ 2) / (2 * r * R)) =
      elevationDistance r R ψ ^ 2 by field_simp; ring,
    Real.sqrt_sq (elevationDistance_pos hr hrR hψ).le]
theorem maxCentralAngle_mem_Icc {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) :
    maxCentralAngle r R ψ ∈ Set.Icc 0 (Real.arccos (r / R)) := by
  have hbds := maxCentralAngle_arg_bounds hr hrR hψ; rw [maxCentralAngle_apply]
  exact ⟨by simpa [Real.arccos_one] using Real.arccos_le_arccos hbds.2,
    Real.arccos_le_arccos hbds.1⟩
theorem maxCentralAngle_lt_pi_div_two {r R ψ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hψ : ψ ∈ Set.Icc 0 (Real.pi / 2)) : maxCentralAngle r R ψ < Real.pi / 2 :=
  (maxCentralAngle_mem_Icc hr hrR hψ).2.trans_lt
    (Real.arccos_lt_pi_div_two.mpr (div_pos hr (hr.trans hrR)))
theorem elevationDistance_zero {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    elevationDistance r R 0 = √(R ^ 2 - r ^ 2) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hq := elevationDistance_quadratic (ψ := 0) hr hrR
  rw [← show elevationDistance r R 0 ^ 2 = R ^ 2 - r ^ 2 by rw [Real.sin_zero] at hq; linarith,
    Real.sqrt_sq (elevationDistance_pos hr hrR h0).le]
theorem maxCentralAngle_zero {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    maxCentralAngle r R 0 = Real.arccos (r / R) := by
  have hR : 0 < R := hr.trans hrR
  have hrR2 : r ^ 2 < R ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hr, abs_of_pos hR])
  rw [maxCentralAngle_apply, elevationDistance_zero hr hrR, Real.sq_sqrt (by linarith)]
  congr 1; have hrne : r ≠ 0 := hr.ne'; have hRne : R ≠ 0 := hR.ne'; field_simp; ring

private lemma sub_le_centralAngle {ϕu ϕ : ℝ} (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ ϕ)
    (hϕ₁ : ϕ ≤ Real.pi) (θ : ℝ) : ϕ - ϕu ≤ centralAngle ϕu θ ϕ := by
  have hprod : 0 ≤ Real.sin ϕu * Real.sin ϕ := mul_nonneg
    (Real.sin_nonneg_of_mem_Icc ⟨hϕu₀, hϕu₁.trans hϕ₁⟩)
    (Real.sin_nonneg_of_mem_Icc ⟨hϕu₀.trans hϕu₁, hϕ₁⟩)
  have h := Real.arccos_le_arccos (show Real.cos (centralAngle ϕu θ ϕ) ≤
    Real.cos (ϕ - ϕu) by rw [cos_centralAngle, Real.cos_sub]; nlinarith [Real.sin_le_one θ])
  have hc := centralAngle_mem_Icc ϕu θ ϕ
  rwa [Real.arccos_cos (sub_nonneg.mpr hϕu₁) (by linarith), Real.arccos_cos hc.1 hc.2] at h
/-- Empty visible cap when `σ₁ < polarInclination b - ϕu` in the northern hemisphere. -/
theorem visibleCap_eq_empty_of_lt {b ϕu σ₁ : ℝ} (hϕu : 0 ≤ ϕu) (hb : b ≤ Real.pi / 2)
    (h : σ₁ < polarInclination b - ϕu) : visibleCap b ϕu σ₁ = ∅ := by
  ext ⟨θ, ϕ⟩; simp only [mem_visibleCap_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ hϕ₀ hϕ₁ hσ
  have hbar : 0 ≤ polarInclination b := by rw [polarInclination_apply]; linarith
  have hσ₀ : 0 ≤ σ₁ := (centralAngle_mem_Icc ϕu θ ϕ).1.trans hσ
  have hϕu_lt : ϕu < polarInclination b := by linarith
  linarith [sub_le_centralAngle hϕu (hϕu_lt.le.trans hϕ₀) (by linarith) θ]

/-- Image of `centralAngle` over a sliced visible cap equals `[minCentralAngle b ϕu, σ₁]`. -/
theorem image_centralAngle_visibleCap {b ϕu σ₁ : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ Real.pi / 2)
    (hϕu₀ : 0 ≤ ϕu) (hϕu₁ : ϕu ≤ Real.pi / 2) (hσ₁ : σ₁ ≤ Real.pi / 2)
    (hvis : polarInclination b - ϕu ≤ σ₁) :
    (fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2) '' visibleCap b ϕu σ₁ =
      Set.Icc (minCentralAngle b ϕu) σ₁ := by
  have hbar₀ : 0 ≤ polarInclination b := by rw [polarInclination_apply]; linarith
  have hbar₁ : polarInclination b ≤ Real.pi / 2 := by rw [polarInclination_apply]; linarith
  ext σ; constructor
  · rintro ⟨⟨θ, ϕ⟩, hp, rfl⟩; rw [mem_visibleCap_iff] at hp; rcases hp with ⟨_, _, hϕ₀, hϕ₁, hσ⟩
    refine ⟨(minCentralAngle_apply b ϕu).symm ▸ max_le (centralAngle_mem_Icc ϕu θ ϕ).1 ?_, hσ⟩
    by_cases hlt : ϕu ≤ polarInclination b
    · exact (sub_le_sub_right hϕ₀ ϕu).trans
        (sub_le_centralAngle hϕu₀ (hlt.trans hϕ₀) (by linarith) θ)
    · linarith [(centralAngle_mem_Icc ϕu θ ϕ).1]
  · intro hσ
    let p₀ : ℝ × ℝ := (Real.pi / 2, max (polarInclination b) ϕu)
    let p₁ : ℝ × ℝ := (3 * Real.pi / 2, Real.pi - polarInclination b)
    have hp₀_val : centralAngle ϕu p₀.1 p₀.2 = minCentralAngle b ϕu := by
      simp only [p₀, centralAngle_apply, minCentralAngle_apply, Real.sin_pi_div_two, mul_one]
      rw [show Real.cos ϕu * Real.cos (max (polarInclination b) ϕu) +
            Real.sin ϕu * Real.sin (max (polarInclination b) ϕu) =
          Real.cos (max 0 (polarInclination b - ϕu)) by
        rcases le_total (polarInclination b) ϕu with hle | hle
        · rw [max_eq_right hle, max_eq_left (sub_nonpos.mpr hle), Real.cos_zero]
          linear_combination Real.sin_sq_add_cos_sq ϕu
        · rw [max_eq_left hle, max_eq_right (sub_nonneg.mpr hle), Real.cos_sub]; ring]
      exact Real.arccos_cos (le_max_left _ _) (max_le (by linarith) (by linarith))
    have hp₁_val : σ₁ ≤ centralAngle ϕu p₁.1 p₁.2 := by
      have hsin3 : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi by ring,
          Real.sin_add_pi, Real.sin_pi_div_two]
      simp only [p₁, centralAngle_apply, hsin3, Real.cos_pi_sub, Real.sin_pi_sub]
      have habs : |ϕu - polarInclination b| ≤ Real.pi / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show Real.cos ϕu * -Real.cos (polarInclination b) +
            Real.sin ϕu * Real.sin (polarInclination b) * (-1) =
          -Real.cos |ϕu - polarInclination b| by rw [Real.cos_abs, Real.cos_sub]; ring,
        Real.arccos_neg, Real.arccos_cos (abs_nonneg _) (habs.trans (by linarith))]; linarith
    let γ : ℝ → ℝ × ℝ := fun t ↦ ((1 - t) * p₀.1 + t * p₁.1, (1 - t) * p₀.2 + t * p₁.2)
    have hcont : Continuous fun t ↦ centralAngle ϕu (γ t).1 (γ t).2 := by
      simp only [centralAngle_def, γ]; fun_prop
    have hmem_ivt : σ ∈ Set.Icc (centralAngle ϕu (γ 0).1 (γ 0).2)
        (centralAngle ϕu (γ 1).1 (γ 1).2) := by
      rw [show γ 0 = p₀ by ext <;> simp [γ], show γ 1 = p₁ by ext <;> simp [γ], hp₀_val]
      exact ⟨hσ.1, hσ.2.trans hp₁_val⟩
    obtain ⟨t, ht, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont.continuousOn hmem_ivt
    refine ⟨γ t, (mem_visibleCap_iff).mpr ?_, ht_eq⟩
    have hlo : polarInclination b ≤ max (polarInclination b) ϕu := le_max_left _ _
    have hhi : max (polarInclination b) ϕu ≤ Real.pi - polarInclination b :=
      max_le (by linarith) (by linarith)
    refine ⟨?_, ?_, ?_, ?_, ht_eq.le.trans hσ.2⟩ <;> dsimp only [γ, p₀, p₁] <;>
      nlinarith [ht.1, ht.2, Real.pi_pos, hlo, hhi, hbar₁]
theorem image_centralAngle_visibleCap_of_polarInclination_le {b ϕu σ₁ : ℝ} (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ Real.pi / 2) (hϕu₁ : ϕu ≤ Real.pi / 2) (hσ₀ : 0 ≤ σ₁) (hσ₁ : σ₁ ≤ Real.pi / 2)
    (h : polarInclination b ≤ ϕu) :
    (fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2) '' visibleCap b ϕu σ₁ = Set.Icc 0 σ₁ := by
  have hbar₀ : 0 ≤ polarInclination b := by rw [polarInclination_apply]; linarith
  rw [image_centralAngle_visibleCap hb₀ hb₁ (hbar₀.trans h) hϕu₁ hσ₁ (by linarith),
    minCentralAngle_apply, max_eq_left (sub_nonpos.mpr h)]
theorem image_centralAngle_visibleCap_of_lt_polarInclination {b ϕu σ₁ : ℝ} (hb₀ : 0 ≤ b)
    (hb₁ : b ≤ Real.pi / 2) (hϕu₀ : 0 ≤ ϕu) (hσ₁ : σ₁ ≤ Real.pi / 2)
    (h₁ : ϕu < polarInclination b) (h₂ : polarInclination b - ϕu ≤ σ₁) :
    (fun p : ℝ × ℝ ↦ centralAngle ϕu p.1 p.2) '' visibleCap b ϕu σ₁ =
      Set.Icc (polarInclination b - ϕu) σ₁ := by
  have hbar₁ : polarInclination b ≤ Real.pi / 2 := by rw [polarInclination_apply]; linarith
  rw [image_centralAngle_visibleCap hb₀ hb₁ hϕu₀ (h₁.le.trans hbar₁) hσ₁ h₂,
    minCentralAngle_apply, max_eq_right (sub_nonneg.mpr h₁.le)]

/-! ### Proposition 1: Satellite channel power gain and inverse -/

theorem channelGain_eq_norm_lineOfSight_inv_sq (r R ϕu θ ϕ : ℝ) :
    channelGain r R (centralAngle ϕu θ ϕ) = (‖lineOfSight r R ϕu θ ϕ‖ ^ 2)⁻¹ := by
  rw [channelGain_apply, norm_lineOfSight_sq]
theorem channelGain_pos {r R : ℝ} (hr : 0 < r) (hrR : r < R) (σ : ℝ) :
    0 < channelGain r R σ := by
  rw [channelGain_apply]; exact inv_pos.mpr (lineOfSight_radicand_pos hr hrR σ)

/-- Strict antitone property of `channelGain r R` on any subinterval of `[0, π]`. -/
theorem strictAntiOn_channelGain {r R σmin σmax : ℝ} (hr : 0 < r) (hrR : r < R)
    (h0 : 0 ≤ σmin) (hπ : σmax ≤ Real.pi) :
    StrictAntiOn (channelGain r R) (Set.Icc σmin σmax) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt; rw [channelGain_apply, channelGain_apply]
  have hcos := Real.strictAntiOn_cos ⟨h0.trans hσ₁.1, hσ₁.2.trans hπ⟩
    ⟨h0.trans hσ₂.1, hσ₂.2.trans hπ⟩ hlt
  have hrR_mul : 0 < r * R := mul_pos hr (hr.trans hrR)
  exact inv_strictAnti₀ (lineOfSight_radicand_pos hr hrR σ₁) (by nlinarith)

/-- Left inverse `G⁻¹(G(σ)) = σ` on `[0, π]`. -/
theorem channelGainInv_channelGain {r R σ : ℝ} (hr : 0 < r) (hrR : r < R)
    (hσ : σ ∈ Set.Icc 0 Real.pi) :
    channelGainInv r R (channelGain r R σ) = σ := by
  rw [channelGainInv_apply, channelGain_apply]
  set d := r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ with hd_def
  have hd : d ≠ 0 := (lineOfSight_radicand_pos hr hrR σ).ne'
  have hrne : r ≠ 0 := hr.ne'; have hRne : R ≠ 0 := (hr.trans hrR).ne'
  rw [show (d⁻¹ * (r ^ 2 + R ^ 2) - 1) / (2 * d⁻¹ * r * R) = Real.cos σ by
    field_simp; rw [hd_def]; ring, Real.arccos_cos hσ.1 hσ.2]
/-- Bijection of `channelGain r R` from `[σmin, σmax]` onto `[G(σmax), G(σmin)]`. -/
theorem bijOn_channelGain {r R σmin σmax : ℝ} (hr : 0 < r) (hrR : r < R)
    (h0 : 0 ≤ σmin) (h12 : σmin ≤ σmax) (hπ : σmax ≤ Real.pi) :
    Set.BijOn (channelGain r R) (Set.Icc σmin σmax)
      (Set.Icc (channelGain r R σmax) (channelGain r R σmin)) := by
  have hanti := strictAntiOn_channelGain hr hrR h0 hπ
  have hcont : Continuous (channelGain r R) := by
    rw [channelGain_def]
    exact Continuous.inv₀ (by fun_prop) fun σ ↦ (lineOfSight_radicand_pos hr hrR σ).ne'
  exact ⟨fun σ hσ ↦ ⟨hanti.antitoneOn hσ ⟨h12, le_rfl⟩ hσ.2,
    hanti.antitoneOn ⟨le_rfl, h12⟩ hσ hσ.1⟩, hanti.injOn,
    intermediate_value_Icc' h12 hcont.continuousOn⟩
/-- Right inverse `G(G⁻¹(g)) = g` on `[G(σmax), G(σmin)]`. -/
theorem channelGain_channelGainInv {r R σmin σmax g : ℝ} (hr : 0 < r) (hrR : r < R)
    (h0 : 0 ≤ σmin) (h12 : σmin ≤ σmax) (hπ : σmax ≤ Real.pi)
    (hg : g ∈ Set.Icc (channelGain r R σmax) (channelGain r R σmin)) :
    channelGain r R (channelGainInv r R g) = g := by
  obtain ⟨σ, hσ, rfl⟩ := (bijOn_channelGain hr hrR h0 h12 hπ).surjOn hg
  rw [channelGainInv_channelGain hr hrR ⟨h0.trans hσ.1, hσ.2.trans hπ⟩]

/-! ### Proposition 2: Propagation delay and inverse -/

theorem propDelay_eq_norm_lineOfSight_div (r R c ϕu θ ϕ : ℝ) :
    propDelay r R c (centralAngle ϕu θ ϕ) = ‖lineOfSight r R ϕu θ ϕ‖ / c := by
  rw [propDelay_apply, norm_lineOfSight_eq, div_eq_inv_mul]
theorem propDelay_pos {r R c : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c) (σ : ℝ) :
    0 < propDelay r R c σ := by
  rw [propDelay_apply]
  exact mul_pos (inv_pos.mpr hc) (Real.sqrt_pos.mpr (lineOfSight_radicand_pos hr hrR σ))
/-- Strict monotonicity of `propDelay r R c` on any subinterval of `[0, π]`. -/
theorem strictMonoOn_propDelay {r R c σmin σmax : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (h0 : 0 ≤ σmin) (hπ : σmax ≤ Real.pi) :
    StrictMonoOn (propDelay r R c) (Set.Icc σmin σmax) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt; rw [propDelay_apply, propDelay_apply]
  have hcos := Real.strictAntiOn_cos ⟨h0.trans hσ₁.1, hσ₁.2.trans hπ⟩
    ⟨h0.trans hσ₂.1, hσ₂.2.trans hπ⟩ hlt
  have hrR_mul : 0 < r * R := mul_pos hr (hr.trans hrR)
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (lineOfSight_radicand_pos hr hrR σ₁).le (by nlinarith)) (inv_pos.mpr hc)
/-- Left inverse `T⁻¹(T(σ)) = σ` on `[0, π]`. -/
theorem propDelayInv_propDelay {r R c σ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hσ : σ ∈ Set.Icc 0 Real.pi) :
    propDelayInv r R c (propDelay r R c σ) = σ := by
  rw [propDelayInv_apply, propDelay_apply, mul_pow,
    Real.sq_sqrt (lineOfSight_radicand_pos hr hrR σ).le]
  have hcne : c ≠ 0 := hc.ne'
  have hrne : r ≠ 0 := hr.ne'; have hRne : R ≠ 0 := (hr.trans hrR).ne'
  rw [show (r ^ 2 + R ^ 2 - c ^ 2 * (c⁻¹ ^ 2 * (r ^ 2 + R ^ 2 - 2 * r * R * Real.cos σ))) /
      (2 * r * R) = Real.cos σ by field_simp; ring, Real.arccos_cos hσ.1 hσ.2]
/-- Bijection of `propDelay r R c` from `[σmin, σmax]` onto `[T(σmin), T(σmax)]`. -/
theorem bijOn_propDelay {r R c σmin σmax : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (h0 : 0 ≤ σmin) (h12 : σmin ≤ σmax) (hπ : σmax ≤ Real.pi) :
    Set.BijOn (propDelay r R c) (Set.Icc σmin σmax)
      (Set.Icc (propDelay r R c σmin) (propDelay r R c σmax)) := by
  have hmono := strictMonoOn_propDelay hr hrR hc h0 hπ
  have hcont : Continuous (propDelay r R c) := by rw [propDelay_def]; fun_prop
  exact ⟨fun σ hσ ↦ ⟨hmono.monotoneOn ⟨le_rfl, h12⟩ hσ hσ.1,
    hmono.monotoneOn hσ ⟨h12, le_rfl⟩ hσ.2⟩, hmono.injOn,
    intermediate_value_Icc h12 hcont.continuousOn⟩
/-- Right inverse `T(T⁻¹(τ)) = τ` on `[T(σmin), T(σmax)]`. -/
theorem propDelay_propDelayInv {r R c σmin σmax τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (h0 : 0 ≤ σmin) (h12 : σmin ≤ σmax) (hπ : σmax ≤ Real.pi)
    (hτ : τ ∈ Set.Icc (propDelay r R c σmin) (propDelay r R c σmax)) :
    propDelay r R c (propDelayInv r R c τ) = τ := by
  obtain ⟨σ, hσ, rfl⟩ := (bijOn_propDelay hr hrR hc h0 h12 hπ).surjOn hτ
  rw [propDelayInv_propDelay hr hrR hc ⟨h0.trans hσ.1, hσ.2.trans hπ⟩]
theorem channelGain_propDelayInv {r R c τ : ℝ} (hr : 0 < r) (hrR : r < R) (hc : 0 < c)
    (hτ : τ ∈ Set.Icc (propDelay r R c 0) (propDelay r R c Real.pi)) :
    channelGain r R (propDelayInv r R c τ) = (c ^ 2 * τ ^ 2)⁻¹ := by
  obtain ⟨σ, hσ, rfl⟩ := (bijOn_propDelay hr hrR hc le_rfl Real.pi_pos.le le_rfl).surjOn hτ
  rw [propDelayInv_propDelay hr hrR hc hσ, channelGain_apply, propDelay_apply, mul_pow,
    Real.sq_sqrt (lineOfSight_radicand_pos hr hrR σ).le]
  congr 1; have hcne : c ≠ 0 := hc.ne'; field_simp

/-! ### Theorem 1 and Appendix A: Spherical-coordinate Doppler shift -/

theorem satelliteVelocity_eq_coords (v θ ϕ β : ℝ) :
    satelliteVelocity v θ ϕ β =
      v • !₂[-Real.cos β * Real.sin θ - Real.sin β * Real.cos ϕ * Real.cos θ,
        Real.cos β * Real.cos θ - Real.sin β * Real.cos ϕ * Real.sin θ,
        Real.sin β * Real.sin ϕ] := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, satelliteVelocity_apply,
      sphericalAzimuthUnit_apply, sphericalPolarUnit_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
theorem lineOfSight_eq_coords (r R ϕu θ ϕ : ℝ) :
    lineOfSight r R ϕu θ ϕ =
      !₂[R * Real.sin ϕ * Real.cos θ, R * Real.sin ϕ * Real.sin θ - r * Real.sin ϕu,
        R * Real.cos ϕ - r * Real.cos ϕu] := by
  ext i; fin_cases i <;>
    simp [lineOfSight_apply, userPosition_apply, sphericalPoint_apply,
      sphericalRadialUnit_apply] <;> ring
theorem cos_div_sin_mem_Icc {b ϕ : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ Real.pi / 2)
    (hϕ : ϕ ∈ Set.Icc (polarInclination b) (Real.pi - polarInclination b))
    (hsin : Real.sin ϕ ≠ 0) : Real.cos b / Real.sin ϕ ∈ Set.Icc 0 1 := by
  have hbar : 0 ≤ polarInclination b := by rw [polarInclination_apply]; linarith
  have hϕ_mem : ϕ ∈ Set.Icc 0 Real.pi := ⟨hbar.trans hϕ.1, by linarith [hϕ.2]⟩
  have hsin_pos : 0 < Real.sin ϕ :=
    lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc hϕ_mem) hsin.symm
  have hcos_pos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb₁⟩
  have habs : |Real.pi / 2 - ϕ| ≤ b := by
    rw [polarInclination_apply] at hϕ; exact abs_le.mpr ⟨by linarith [hϕ.2], by linarith [hϕ.1]⟩
  have hcos_le : Real.cos b ≤ Real.sin ϕ := by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_abs (Real.pi / 2 - ϕ)]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs.trans (hb₁.trans (by linarith [Real.pi_pos]))⟩
      ⟨hb₀, hb₁.trans (by linarith [Real.pi_pos])⟩ habs
  exact ⟨div_nonneg hcos_pos hsin_pos.le, (div_le_one hsin_pos).mpr hcos_le⟩
/-- Spherical sine-rule deduction of `|β| = arccos (cos b / sin ϕ)`. -/
theorem abs_eq_arccos_of_spherical_sine_rule {b β : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < Real.pi / 2)
    (ϕ : ℝ) (hβ : β ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2))
    (hsine : Real.sin (Real.pi / 2 - |β|) / Real.sin (Real.pi / 2 - b) =
      Real.sin (Real.pi / 2) / Real.sin ϕ) :
    |β| = Real.arccos (Real.cos b / Real.sin ϕ) := by
  rw [Real.sin_pi_div_two_sub, Real.sin_pi_div_two_sub, Real.sin_pi_div_two] at hsine
  have hcosb := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hb₁⟩).ne'
  rw [div_eq_iff hcosb] at hsine
  rw [← show Real.cos |β| = Real.cos b / Real.sin ϕ by rw [hsine]; ring,
    Real.arccos_cos (abs_nonneg _) ((abs_le.mpr hβ).trans (by linarith [Real.pi_pos]))]
private lemma circularOrbitVelocity_eq_satelliteVelocity_aux {R v θ₀ b ω θ ϕ a : ℝ}
    (hR : 0 < R) (hϕ : ϕ ∈ Set.Icc 0 Real.pi)
    (hpt : circularOrbitPoint R θ₀ b ω = sphericalPoint R θ ϕ) (hcosω_ne : Real.cos ω ≠ 0)
    (ha_sign : a * |Real.sin b * Real.cos ω| = Real.sin b * Real.cos ω)
    (ha_trig : Real.cos (directionAngle b a ϕ) =
        Real.cos (Real.arccos (Real.cos b / Real.sin ϕ)) ∧
      Real.sin (directionAngle b a ϕ) =
        a * Real.sin (Real.arccos (Real.cos b / Real.sin ϕ))) :
    circularOrbitVelocity v θ₀ b ω = satelliteVelocity v θ ϕ (directionAngle b a ϕ) := by
  have hcoord (k : Fin 3) := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p k) hpt
  have hx : Real.sin ϕ * Real.cos θ =
      Real.cos θ₀ * Real.cos ω - Real.sin θ₀ * Real.cos b * Real.sin ω :=
    mul_left_cancel₀ hR.ne' (by simpa [circularOrbitPoint_apply, sphericalPoint_apply,
      sphericalRadialUnit_apply] using (hcoord 0).symm)
  have hy : Real.sin ϕ * Real.sin θ =
      Real.sin θ₀ * Real.cos ω + Real.cos θ₀ * Real.cos b * Real.sin ω :=
    mul_left_cancel₀ hR.ne' (by simpa [circularOrbitPoint_apply, sphericalPoint_apply,
      sphericalRadialUnit_apply] using (hcoord 1).symm)
  have hz : Real.cos ϕ = Real.sin b * Real.sin ω :=
    mul_left_cancel₀ hR.ne' (by simpa [circularOrbitPoint_apply, sphericalPoint_apply,
      sphericalRadialUnit_apply] using (hcoord 2).symm)
  have hsinϕ_sq : Real.sin ϕ ^ 2 = 1 - Real.sin b ^ 2 * Real.sin ω ^ 2 := by
    rw [Real.sin_sq, hz]; ring
  have hsinϕ_pos : 0 < Real.sin ϕ := by
    have h1 : Real.sin ϕ ^ 2 = Real.cos ω ^ 2 + (Real.cos b * Real.sin ω) ^ 2 := by
      rw [hsinϕ_sq]; ring_nf; simp only [Real.cos_sq']; ring
    have hsq_pos : 0 < Real.sin ϕ ^ 2 := by
      nlinarith [sq_pos_of_ne_zero hcosω_ne, sq_nonneg (Real.cos b * Real.sin ω)]
    exact lt_of_le_of_ne (Real.sin_nonneg_of_mem_Icc hϕ) (fun h0 ↦ by simp [← h0] at hsq_pos)
  have hsin_ne : Real.sin ϕ ≠ 0 := hsinϕ_pos.ne'
  have hu_sq : 1 - (Real.cos b / Real.sin ϕ) ^ 2 =
      (Real.sin b * Real.cos ω / Real.sin ϕ) ^ 2 := by
    field_simp; rw [hsinϕ_sq]; ring_nf; simp only [Real.cos_sq']; ring
  have hu_bds : (Real.cos b / Real.sin ϕ) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (Real.sin b * Real.cos ω / Real.sin ϕ)]
  have ha_cos : Real.cos (directionAngle b a ϕ) = Real.cos b / Real.sin ϕ := by
    rw [ha_trig.1, Real.cos_arccos (by nlinarith) (by nlinarith)]
  have ha_sin : Real.sin (directionAngle b a ϕ) = Real.sin b * Real.cos ω / Real.sin ϕ := by
    rw [ha_trig.2, Real.sin_arccos, hu_sq, Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hsinϕ_pos, mul_div_assoc', ha_sign]
  rw [circularOrbitVelocity_apply, satelliteVelocity_eq_coords, ha_cos, ha_sin]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    apply mul_left_cancel₀ (pow_ne_zero 2 hsin_ne)
    rw [show Real.sin ϕ ^ 2 * (v * (-(Real.cos b / Real.sin ϕ) * Real.sin θ -
          Real.sin b * Real.cos ω / Real.sin ϕ * Real.cos ϕ * Real.cos θ)) =
        v * (-Real.cos b * (Real.sin ϕ * Real.sin θ) -
          Real.sin b * Real.cos ω * Real.cos ϕ * (Real.sin ϕ * Real.cos θ)) by field_simp,
      hx, hy, hz, hsinϕ_sq]; ring_nf; simp only [Real.cos_sq']; ring
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    apply mul_left_cancel₀ (pow_ne_zero 2 hsin_ne)
    rw [show Real.sin ϕ ^ 2 * (v * (Real.cos b / Real.sin ϕ * Real.cos θ -
          Real.sin b * Real.cos ω / Real.sin ϕ * Real.cos ϕ * Real.sin θ)) =
        v * (Real.cos b * (Real.sin ϕ * Real.cos θ) -
          Real.sin b * Real.cos ω * Real.cos ϕ * (Real.sin ϕ * Real.sin θ)) by field_simp,
      hx, hy, hz, hsinϕ_sq]; ring_nf; simp only [Real.cos_sq']; ring
  · simp only [Fin.reduceFinMk, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val]; field_simp
/-- Ascending circular-orbit velocity matches `satelliteVelocity` with `a = 1`. -/
theorem circularOrbitVelocity_zero_eq_satelliteVelocity_of_cos_pos {R v b ω θ ϕ : ℝ}
    (hR : 0 < R) (hb : b ∈ Set.Icc 0 (Real.pi / 2)) (hϕ : ϕ ∈ Set.Icc 0 Real.pi)
    (hpt : circularOrbitPoint R 0 b ω = sphericalPoint R θ ϕ) (hcosω : 0 < Real.cos ω) :
    circularOrbitVelocity v 0 b ω = satelliteVelocity v θ ϕ (directionAngle b 1 ϕ) := by
  have hsinb := Real.sin_nonneg_of_mem_Icc ⟨hb.1, hb.2.trans (by linarith [Real.pi_pos])⟩
  refine circularOrbitVelocity_eq_satelliteVelocity_aux hR hϕ hpt hcosω.ne' ?_ ?_
  · rw [one_mul, abs_of_nonneg (mul_nonneg hsinb hcosω.le)]
  · simp [directionAngle_apply]
/-- Descending circular-orbit velocity matches `satelliteVelocity` with `a = -1`. -/
theorem circularOrbitVelocity_zero_eq_satelliteVelocity_of_cos_neg {R v b ω θ ϕ : ℝ}
    (hR : 0 < R) (hb : b ∈ Set.Icc 0 (Real.pi / 2)) (hϕ : ϕ ∈ Set.Icc 0 Real.pi)
    (hpt : circularOrbitPoint R 0 b ω = sphericalPoint R θ ϕ) (hcosω : Real.cos ω < 0) :
    circularOrbitVelocity v 0 b ω = satelliteVelocity v θ ϕ (directionAngle b (-1) ϕ) := by
  have hsinb := Real.sin_nonneg_of_mem_Icc ⟨hb.1, hb.2.trans (by linarith [Real.pi_pos])⟩
  refine circularOrbitVelocity_eq_satelliteVelocity_aux hR hϕ hpt hcosω.ne ?_ ?_
  · rw [neg_one_mul, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hsinb hcosω.le), neg_neg]
  · simp [directionAngle_apply]

/-- Exact normalized Doppler shift as the projection of satellite velocity onto the unit
line-of-sight vector. -/
theorem dopplerShift_eq_inner_satelliteVelocity_unitLineOfSight {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (v b ϕu a θ ϕ : ℝ) :
    inner ℝ (satelliteVelocity v θ ϕ (directionAngle b a ϕ))
      (‖lineOfSight r R ϕu θ ϕ‖⁻¹ • lineOfSight r R ϕu θ ϕ) =
      dopplerShift r R v b ϕu a θ ϕ := by
  have hd : ‖lineOfSight r R ϕu θ ϕ‖ ≠ 0 := (norm_lineOfSight_pos hr hrR ϕu θ ϕ).ne'
  apply mul_left_cancel₀ hd
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hd, one_mul, dopplerShift_apply,
    ← mul_assoc, div_eq_mul_inv, ← mul_assoc, mul_comm ‖lineOfSight r R ϕu θ ϕ‖,
    mul_assoc (v * r), mul_inv_cancel₀ hd, mul_one, satelliteVelocity_eq_coords,
    lineOfSight_eq_coords]
  simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring_nf; simp only [Real.cos_sq']; ring

theorem directionAngle_pi_div_two {b : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b ≤ Real.pi / 2) :
    directionAngle b 1 (Real.pi / 2) = b := by
  rw [directionAngle_apply, Real.sin_pi_div_two, div_one, one_mul]
  exact Real.arccos_cos hb₀ (hb₁.trans (by linarith [Real.pi_pos]))
theorem dopplerShift_neg_pi_sub (r R v b ϕu a θ ϕ : ℝ) :
    dopplerShift r R v b ϕu (-a) (Real.pi - θ) ϕ = -dopplerShift r R v b ϕu a θ ϕ := by
  have hnorm : ‖lineOfSight r R ϕu (Real.pi - θ) ϕ‖ = ‖lineOfSight r R ϕu θ ϕ‖ := by
    rw [norm_lineOfSight_eq, norm_lineOfSight_eq, centralAngle_pi_sub]
  rw [dopplerShift_apply, dopplerShift_apply, hnorm, directionAngle_apply,
    directionAngle_apply, neg_mul a, Real.cos_neg, Real.sin_neg, Real.cos_pi_sub,
    Real.sin_pi_sub]; ring
theorem dopplerShift_add_two_pi (r R v b ϕu a θ ϕ : ℝ) :
    dopplerShift r R v b ϕu a (θ + 2 * Real.pi) ϕ = dopplerShift r R v b ϕu a θ ϕ := by
  have hnorm : ‖lineOfSight r R ϕu (θ + 2 * Real.pi) ϕ‖ = ‖lineOfSight r R ϕu θ ϕ‖ := by
    rw [norm_lineOfSight_eq, norm_lineOfSight_eq, centralAngle_add_two_pi]
  rw [dopplerShift_apply, dopplerShift_apply, hnorm, Real.cos_add_two_pi, Real.sin_add_two_pi]

end Papers.arxiv_2507_20255
