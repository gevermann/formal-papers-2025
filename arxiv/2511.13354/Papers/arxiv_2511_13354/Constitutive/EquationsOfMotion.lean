module

public import Papers.arxiv_2511_13354.Constitutive.Core

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Anti-Plane 1D Hexagonal Quasicrystal Time-Harmonic Equations of Motion

Coupled vector and `2 × 2` matrix time-harmonic Helmholtz operators, time-domain dynamic
stress-divergence equilibrium equivalence (`\eqref{eq2a}` ↔ `\eqref{eq3}`), matrix-form operator
setup (`\eqref{eq4}`, `\eqref{eq7}`), and concrete material parameter witnesses for Tsviatko V.
Rangelov, George D. Manolis, and Petia S. Dineva, *"Half-plane Green's function for anti-plane
elastic 1D hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_13354.qcHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcHelmholtzOp_eq_add_mulVec`:
  coupled vector time-harmonic quasicrystal Helmholtz operator `[C Δ + ρ ω² I₂] (u, w)` and
  matrix–vector representation.
- `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp`: `2 × 2` matrix-valued
  time-harmonic quasicrystal Helmholtz operator `[C Δ + Γ] V` and column-by-column bridge to
  `qcHelmholtzOp`.
- `Papers.arxiv_2511_13354.timeHarmonic_equilibrium_iff_qcHelmholtzOp_eq_zero`: equivalence
  between time-domain dynamic stress-divergence equilibrium for `u(x) exp(-i ω t)`,
  `w(x) exp(-i ω t)` and the frequency-domain system `qcHelmholtzOp c44 R3 K2 rho omega u w x = 0`.
- `Papers.arxiv_2511_13354.isWellPosedQC_witness`,
  `Papers.arxiv_2511_13354.posDef_qcConstitutiveMatrix_witness`,
  `Papers.arxiv_2511_13354.not_isPosDefQC_one_two_three`: concrete non-vacuity and sharpness
  witnesses for well-posed and indefinite constitutive parameters.
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff

/-! ### Time-Harmonic Equations of Motion, Matrix Form, and Time-Domain Equivalence -/

section EquationsOfMotion

/-- Coupled time-harmonic anti-plane quasicrystal Helmholtz operator
`[C Δ + ρ ω² I₂] (u, w)`. -/
noncomputable def qcHelmholtzOp (c44 R3 K2 rho omega : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun i ↦
    if i = 0 then
      (c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
        (R3 : ℂ) * Elasticity.planarScalarLaplacian w x + ((rho * omega ^ 2 : ℝ) : ℂ) * u x
    else
      (R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
        (K2 : ℂ) * Elasticity.planarScalarLaplacian w x + ((rho * omega ^ 2 : ℝ) : ℂ) * w x

/-- Definitional unfolding of `qcHelmholtzOp`. -/
lemma qcHelmholtzOp_def (c44 R3 K2 rho omega : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega u w x = fun i ↦
      if i = 0 then
        (c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (R3 : ℂ) * Elasticity.planarScalarLaplacian w x + ((rho * omega ^ 2 : ℝ) : ℂ) * u x
      else
        (R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (K2 : ℂ) * Elasticity.planarScalarLaplacian w x +
          ((rho * omega ^ 2 : ℝ) : ℂ) * w x := by rfl

/-- Zeroth (phonon) component of `qcHelmholtzOp`. -/
@[simp, grind =] lemma qcHelmholtzOp_zero_apply (c44 R3 K2 rho omega : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega u w x 0 =
      (c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
        (R3 : ℂ) * Elasticity.planarScalarLaplacian w x + ((rho * omega ^ 2 : ℝ) : ℂ) * u x := by
          rfl

/-- First (phason) component of `qcHelmholtzOp`. -/
@[simp, grind =] lemma qcHelmholtzOp_one_apply (c44 R3 K2 rho omega : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega u w x 1 =
      (R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
        (K2 : ℂ) * Elasticity.planarScalarLaplacian w x + ((rho * omega ^ 2 : ℝ) : ℂ) * w x := by
          rfl

private lemma planarScalarLaplacian_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (fun _ ↦ c) x = 0 := by
  have hp0 : Elasticity.planarPartial 0 (fun _ ↦ c) = 0 :=
    funext fun _ ↦ Elasticity.planarPartial_const 0 c _
  have hp1 : Elasticity.planarPartial 1 (fun _ ↦ c) = 0 :=
    funext fun _ ↦ Elasticity.planarPartial_const 1 c _
  rw [Elasticity.planarScalarLaplacian_def, hp0, hp1]
  simp

private lemma planarScalarLaplacian_zero (x : EuclideanSpace ℝ (Fin 2)) :
    Elasticity.planarScalarLaplacian (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 :=
  planarScalarLaplacian_const 0 x

/-- The time-harmonic quasicrystal Helmholtz operator vanishes on zero displacements. -/
@[simp, grind =] lemma qcHelmholtzOp_zero (c44 R3 K2 rho omega : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega (0 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  ext i
  fin_cases i <;> simp [planarScalarLaplacian_zero]

/-- Matrix–vector representation `qcHelmholtzOp = C *ᵥ (Δu, Δw) + Γ *ᵥ (u, w)`. -/
theorem qcHelmholtzOp_eq_add_mulVec (c44 R3 K2 rho omega : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    qcHelmholtzOp c44 R3 K2 rho omega u w x =
      qcConstitutiveMatrixC c44 R3 K2 *ᵥ
          (fun i ↦ if i = 0 then Elasticity.planarScalarLaplacian u x
            else Elasticity.planarScalarLaplacian w x) +
        qcFrequencyMatrixC rho omega *ᵥ (fun i ↦ if i = 0 then u x else w x) := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `2 × 2` matrix-valued time-harmonic quasicrystal Helmholtz operator
`[C Δ + Γ] V(x) = C * (entrywise Δ V(x)) + Γ * V(x)`. -/
noncomputable def qcMatrixHelmholtzOp (c44 R3 K2 rho omega : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  qcConstitutiveMatrixC c44 R3 K2 *
      (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ V y i j) x) +
    qcFrequencyMatrixC rho omega * V x

/-- Definitional unfolding of `qcMatrixHelmholtzOp`. -/
lemma qcMatrixHelmholtzOp_def (c44 R3 K2 rho omega : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega V x =
      qcConstitutiveMatrixC c44 R3 K2 *
          (Matrix.of fun i j ↦ Elasticity.planarScalarLaplacian (fun y ↦ V y i j) x) +
        qcFrequencyMatrixC rho omega * V x := by rfl

/-- Entrywise evaluation of `qcMatrixHelmholtzOp`. -/
@[simp, grind =] lemma qcMatrixHelmholtzOp_apply (c44 R3 K2 rho omega : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega V x i j =
      ∑ k : Fin 2, qcConstitutiveMatrixC c44 R3 K2 i k *
          Elasticity.planarScalarLaplacian (fun y ↦ V y k j) x +
        ((rho * omega ^ 2 : ℝ) : ℂ) * V x i j := by
  rw [qcMatrixHelmholtzOp_def, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The matrix quasicrystal Helmholtz operator vanishes on the zero matrix field. -/
@[simp, grind =] lemma qcMatrixHelmholtzOp_zero (c44 R3 K2 rho omega : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    qcMatrixHelmholtzOp c44 R3 K2 rho omega
      (0 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) x = 0 := by
  ext i j
  simp [planarScalarLaplacian_const]

/-- Column-by-column equivalence between the `2 × 2` matrix Helmholtz operator `[C Δ + Γ] V` and
the vector Helmholtz operator `qcHelmholtzOp` applied to each column `(V · 0 j, V · 1 j)`. -/
theorem qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp (c44 R3 K2 rho omega : ℝ)
    (V : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    (qcMatrixHelmholtzOp c44 R3 K2 rho omega V x).col j =
      qcHelmholtzOp c44 R3 K2 rho omega (fun y ↦ V y 0 j) (fun y ↦ V y 1 j) x := by
  ext i
  fin_cases i <;> simp [Matrix.col_apply, Fin.sum_univ_two]

private lemma deriv_timeHarmonic_factor (a : ℂ) (omega t : ℝ) :
    deriv (fun τ : ℝ ↦ a * Complex.exp (-Complex.I * omega * τ)) t =
      a * (-Complex.I * (omega : ℂ)) * Complex.exp (-Complex.I * omega * t) := by
  have hlin : HasDerivAt (fun τ : ℝ ↦ -Complex.I * (omega : ℂ) * (τ : ℂ))
      (-Complex.I * (omega : ℂ)) t := by
    have hofReal : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    simpa using hofReal.const_mul (-Complex.I * (omega : ℂ))
  have hexp : HasDerivAt (fun τ : ℝ ↦ a * Complex.exp (-Complex.I * omega * τ))
      (a * (Complex.exp (-Complex.I * omega * t) * (-Complex.I * (omega : ℂ)))) t :=
    hlin.cexp.const_mul a
  rw [hexp.deriv]
  ring

private lemma second_deriv_timeHarmonic_factor (a : ℂ) (omega t : ℝ) :
    deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ a * Complex.exp (-Complex.I * omega * τ)) s) t =
      -((omega ^ 2 : ℝ) : ℂ) * a * Complex.exp (-Complex.I * omega * t) := by
  have hfun : (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ a * Complex.exp (-Complex.I * omega * τ)) s) =
      fun s : ℝ ↦ (a * (-Complex.I * (omega : ℂ))) * Complex.exp (-Complex.I * omega * s) :=
    funext fun s ↦ deriv_timeHarmonic_factor a omega s
  rw [hfun, deriv_timeHarmonic_factor]
  have hsq : (-Complex.I * (omega : ℂ)) * (-Complex.I * (omega : ℂ)) = -((omega ^ 2 : ℝ) : ℂ) := by
    push_cast
    calc (-Complex.I * (omega : ℂ)) * (-Complex.I * (omega : ℂ))
        = (Complex.I ^ 2) * ((omega : ℂ) ^ 2) := by ring
      _ = -((omega : ℂ) ^ 2) := by rw [Complex.I_sq]; ring
  calc a * (-Complex.I * (omega : ℂ)) * (-Complex.I * (omega : ℂ)) *
        Complex.exp (-Complex.I * omega * t)
      = ((-Complex.I * (omega : ℂ)) * (-Complex.I * (omega : ℂ))) * a *
          Complex.exp (-Complex.I * omega * t) := by ring
    _ = -((omega ^ 2 : ℝ) : ℂ) * a * Complex.exp (-Complex.I * omega * t) := by rw [hsq]

private lemma sum_planarPartial_linCombStress (a b : ℝ) (t omega : ℝ)
    {u w : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) :
    ∑ j : Fin 2,
        Elasticity.planarPartial j
          (fun y ↦ (a : ℂ) * Elasticity.planarPartial j
              (fun z ↦ u z * Complex.exp (-Complex.I * omega * t)) y +
            (b : ℂ) * Elasticity.planarPartial j
              (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y) x =
      ((a : ℂ) * Elasticity.planarScalarLaplacian u x +
        (b : ℂ) * Elasticity.planarScalarLaplacian w x) *
        Complex.exp (-Complex.I * omega * t) := by
  have hterm : ∀ j : Fin 2,
      (fun y ↦ (a : ℂ) * Elasticity.planarPartial j
          (fun z ↦ u z * Complex.exp (-Complex.I * omega * t)) y +
        (b : ℂ) * Elasticity.planarPartial j
          (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y) =
        fun y ↦ ((a : ℂ) * Elasticity.planarPartial j u y +
          (b : ℂ) * Elasticity.planarPartial j w y) *
          Complex.exp (-Complex.I * omega * t) := by
    intro j
    ext y
    rw [Elasticity.planarPartial_mul_const, Elasticity.planarPartial_mul_const]
    ring
  simp_rw [hterm, Elasticity.planarPartial_mul_const]
  rw [Fin.sum_univ_two,
    Elasticity.planarPartial_add 0
      ((hu.differentiableAt_planarPartial 0).const_mul (a : ℂ))
      ((hw.differentiableAt_planarPartial 0).const_mul (b : ℂ)),
    Elasticity.planarPartial_add 1
      ((hu.differentiableAt_planarPartial 1).const_mul (a : ℂ))
      ((hw.differentiableAt_planarPartial 1).const_mul (b : ℂ)),
    Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
    Elasticity.planarPartial_const_mul, Elasticity.planarPartial_const_mul,
    Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
  ring

/-- Time-domain dynamic stress-divergence equilibrium for time-harmonic displacements
`U(x, t) = u(x) exp(-i ω t)` and `W(x, t) = w(x) exp(-i ω t)` holds at `(x, t)` if and only if
the frequency-domain quasicrystal Helmholtz system `qcHelmholtzOp c44 R3 K2 rho omega u w x = 0`
holds at `x`. -/
theorem timeHarmonic_equilibrium_iff_qcHelmholtzOp_eq_zero (c44 R3 K2 rho omega : ℝ)
    {u w : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x) (t : ℝ) :
    (∑ j : Fin 2,
        Elasticity.planarPartial j
          (fun y ↦ phononStress c44 R3
            (fun z ↦ u z * Complex.exp (-Complex.I * omega * t))
            (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y j) x =
      (rho : ℂ) *
        deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ u x * Complex.exp (-Complex.I * omega * τ)) s) t ∧
     ∑ j : Fin 2,
        Elasticity.planarPartial j
          (fun y ↦ phasonStress R3 K2
            (fun z ↦ u z * Complex.exp (-Complex.I * omega * t))
            (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y j) x =
      (rho : ℂ) *
        deriv (fun s : ℝ ↦ deriv (fun τ : ℝ ↦ w x * Complex.exp (-Complex.I * omega * τ)) s) t) ↔
      qcHelmholtzOp c44 R3 K2 rho omega u w x = 0 := by
  have hdiv_phonon :
      ∑ j : Fin 2,
          Elasticity.planarPartial j
            (fun y ↦ phononStress c44 R3
              (fun z ↦ u z * Complex.exp (-Complex.I * omega * t))
              (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y j) x =
        ((c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (R3 : ℂ) * Elasticity.planarScalarLaplacian w x) *
          Complex.exp (-Complex.I * omega * t) := by
    simp_rw [phononStress_eq]
    exact sum_planarPartial_linCombStress c44 R3 t omega hu hw
  have hdiv_phason :
      ∑ j : Fin 2,
          Elasticity.planarPartial j
            (fun y ↦ phasonStress R3 K2
              (fun z ↦ u z * Complex.exp (-Complex.I * omega * t))
              (fun z ↦ w z * Complex.exp (-Complex.I * omega * t)) y j) x =
        ((R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (K2 : ℂ) * Elasticity.planarScalarLaplacian w x) *
          Complex.exp (-Complex.I * omega * t) := by
    simp_rw [phasonStress_eq]
    exact sum_planarPartial_linCombStress R3 K2 t omega hu hw
  have hexp_ne : Complex.exp (-Complex.I * omega * t) ≠ 0 := Complex.exp_ne_zero _
  rw [hdiv_phonon, hdiv_phason,
    second_deriv_timeHarmonic_factor (u x) omega t,
    second_deriv_timeHarmonic_factor (w x) omega t]
  have hphonon_iff :
      ((c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (R3 : ℂ) * Elasticity.planarScalarLaplacian w x) *
          Complex.exp (-Complex.I * omega * t) =
        (rho : ℂ) * (-((omega ^ 2 : ℝ) : ℂ) * u x * Complex.exp (-Complex.I * omega * t)) ↔
      qcHelmholtzOp c44 R3 K2 rho omega u w x 0 = 0 := by
    rw [← sub_eq_zero, qcHelmholtzOp_zero_apply]
    have hfac :
        ((c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
            (R3 : ℂ) * Elasticity.planarScalarLaplacian w x) *
            Complex.exp (-Complex.I * omega * t) -
          (rho : ℂ) * (-((omega ^ 2 : ℝ) : ℂ) * u x * Complex.exp (-Complex.I * omega * t)) =
        ((c44 : ℂ) * Elasticity.planarScalarLaplacian u x +
            (R3 : ℂ) * Elasticity.planarScalarLaplacian w x +
            ((rho * omega ^ 2 : ℝ) : ℂ) * u x) *
          Complex.exp (-Complex.I * omega * t) := by
      push_cast; ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hexp_ne, fun h ↦ Or.inl h⟩
  have hphason_iff :
      ((R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
          (K2 : ℂ) * Elasticity.planarScalarLaplacian w x) *
          Complex.exp (-Complex.I * omega * t) =
        (rho : ℂ) * (-((omega ^ 2 : ℝ) : ℂ) * w x * Complex.exp (-Complex.I * omega * t)) ↔
      qcHelmholtzOp c44 R3 K2 rho omega u w x 1 = 0 := by
    rw [← sub_eq_zero, qcHelmholtzOp_one_apply]
    have hfac :
        ((R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
            (K2 : ℂ) * Elasticity.planarScalarLaplacian w x) *
            Complex.exp (-Complex.I * omega * t) -
          (rho : ℂ) * (-((omega ^ 2 : ℝ) : ℂ) * w x * Complex.exp (-Complex.I * omega * t)) =
        ((R3 : ℂ) * Elasticity.planarScalarLaplacian u x +
            (K2 : ℂ) * Elasticity.planarScalarLaplacian w x +
            ((rho * omega ^ 2 : ℝ) : ℂ) * w x) *
          Complex.exp (-Complex.I * omega * t) := by
      push_cast; ring
    rw [hfac, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right hexp_ne, fun h ↦ Or.inl h⟩
  rw [hphonon_iff, hphason_iff]
  constructor
  · rintro ⟨h0, h1⟩
    ext i
    fin_cases i <;> assumption
  · intro hzero
    exact ⟨by simpa using congr_fun hzero 0, by simpa using congr_fun hzero 1⟩

end EquationsOfMotion

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for well-posed coupled quasicrystal parameters `(4, 1, 3)`. -/
theorem isWellPosedQC_witness : IsWellPosedQC 4 1 3 := by
  rw [isWellPosedQC_def]
  norm_num

/-- Positive definiteness of the constitutive matrix at the concrete witness `(4, 1, 3)`. -/
theorem posDef_qcConstitutiveMatrix_witness : (qcConstitutiveMatrix 4 1 3).PosDef :=
  posDef_qcConstitutiveMatrix isWellPosedQC_witness.isPosDefQC

/-- Sharpness witness: `(1, 2, 3)` violates positive definiteness since `1 * 3 - 2 ^ 2 = -1 < 0`. -/
theorem not_isPosDefQC_one_two_three : ¬ IsPosDefQC 1 2 3 := by
  rw [isPosDefQC_def]
  norm_num

end Witnesses

end Papers.arxiv_2511_13354
