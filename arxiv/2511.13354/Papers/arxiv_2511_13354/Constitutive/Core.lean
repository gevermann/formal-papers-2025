module

public import PaperLib.Analysis.PlanarElasticScattering.GunterCalculus

/-!
# Anti-Plane 1D Hexagonal Quasicrystal Constitutive Law and Kinematics

Core constitutive matrices, well-posedness constraints, anti-plane strains, constitutive stresses,
and boundary tractions for Section 2 (`\label{sec2}`, `\eqref{eq1}`–`\eqref{eq3}`) and the
frequency–inertia matrix setup (`\eqref{eq4}`, `\eqref{eq7}`) of Tsviatko V. Rangelov, George D.
Manolis, and Petia S. Dineva, *"Half-plane Green's function for anti-plane elastic 1D hexagonal
QCs"* (`arXiv:2511.13354`, CC0 1.0), formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2511_13354.qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC`,
  `Papers.arxiv_2511_13354.qcFrequencyMatrix`, `Papers.arxiv_2511_13354.qcFrequencyMatrixC`:
  real and complexified `2 × 2` symmetric phonon–phason constitutive and frequency–inertia matrices,
  symmetry/Hermiticity, trace, and determinant formulas.
- `Papers.arxiv_2511_13354.IsPosDefQC`, `Papers.arxiv_2511_13354.IsWellPosedQC`,
  `Papers.arxiv_2511_13354.posDef_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.posDef_qcConstitutiveMatrix_iff`,
  `Papers.arxiv_2511_13354.isUnit_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.isUnit_qcConstitutiveMatrixC`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC_mulVec_eq_zero_iff`: positive-definiteness and
  well-posedness predicates, sharp positive-definiteness equivalence, and invertibility.
- `Papers.arxiv_2511_13354.phononStrain`, `Papers.arxiv_2511_13354.phasonStrain`,
  `Papers.arxiv_2511_13354.phononStress`, `Papers.arxiv_2511_13354.phasonStress`,
  `Papers.arxiv_2511_13354.phononTraction`, `Papers.arxiv_2511_13354.phasonTraction`,
  `Papers.arxiv_2511_13354.phononTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phasonTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phononTraction_eq_zero_and_phasonTraction_eq_zero_iff`: anti-plane
  kinematics, constitutive stresses, normal boundary tractions, and normal-derivative equivalence.
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff

/-! ### Constitutive Matrix, Frequency Matrix, and Well-Posedness Constraints -/

section ConstitutiveMatrix

/-- `2 × 2` real symmetric phonon–phason constitutive matrix `[[c44, R3], [R3, K2]]` for an
anti-plane 1D hexagonal quasicrystal. -/
def qcConstitutiveMatrix (c44 R3 K2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then c44 else R3)
    else (if j = 0 then R3 else K2)

/-- Definitional unfolding of `qcConstitutiveMatrix`. -/
lemma qcConstitutiveMatrix_def (c44 R3 K2 : ℝ) :
    qcConstitutiveMatrix c44 R3 K2 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then c44 else R3)
        else (if j = 0 then R3 else K2) := by rfl

/-- Entrywise evaluation of `qcConstitutiveMatrix c44 R3 K2`. -/
@[simp, grind =] lemma qcConstitutiveMatrix_apply (c44 R3 K2 : ℝ) (i j : Fin 2) :
    qcConstitutiveMatrix c44 R3 K2 i j =
      if i = 0 then (if j = 0 then c44 else R3)
      else (if j = 0 then R3 else K2) := by rfl

/-- Complexified `2 × 2` phonon–phason constitutive matrix `(qcConstitutiveMatrix c44 R3 K2).map
Complex.ofReal`. -/
def qcConstitutiveMatrixC (c44 R3 K2 : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (qcConstitutiveMatrix c44 R3 K2).map Complex.ofReal

/-- Definitional unfolding of `qcConstitutiveMatrixC`. -/
lemma qcConstitutiveMatrixC_def (c44 R3 K2 : ℝ) :
    qcConstitutiveMatrixC c44 R3 K2 = (qcConstitutiveMatrix c44 R3 K2).map Complex.ofReal := by rfl

/-- Entrywise evaluation of `qcConstitutiveMatrixC c44 R3 K2`. -/
@[simp, grind =] lemma qcConstitutiveMatrixC_apply (c44 R3 K2 : ℝ) (i j : Fin 2) :
    qcConstitutiveMatrixC c44 R3 K2 i j = ((qcConstitutiveMatrix c44 R3 K2 i j : ℝ) : ℂ) := by rfl

/-- `2 × 2` real frequency–inertia matrix `Γ = (ρ ω²) I₂`. -/
def qcFrequencyMatrix (rho omega : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (rho * omega ^ 2) • 1

/-- Definitional unfolding of `qcFrequencyMatrix`. -/
lemma qcFrequencyMatrix_def (rho omega : ℝ) :
    qcFrequencyMatrix rho omega = (rho * omega ^ 2) • 1 := by rfl

/-- Entrywise evaluation of `qcFrequencyMatrix rho omega`. -/
@[simp, grind =] lemma qcFrequencyMatrix_apply (rho omega : ℝ) (i j : Fin 2) :
    qcFrequencyMatrix rho omega i j = if i = j then rho * omega ^ 2 else 0 := by
  simp [qcFrequencyMatrix_def, Matrix.one_apply]

/-- Complexified `2 × 2` frequency–inertia matrix `Γ = ((ρ ω² : ℝ) : ℂ) • I₂`. -/
def qcFrequencyMatrixC (rho omega : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho * omega ^ 2 : ℝ) : ℂ) • 1

/-- Definitional unfolding of `qcFrequencyMatrixC`. -/
lemma qcFrequencyMatrixC_def (rho omega : ℝ) :
    qcFrequencyMatrixC rho omega = ((rho * omega ^ 2 : ℝ) : ℂ) • 1 := by rfl

/-- Entrywise evaluation of `qcFrequencyMatrixC rho omega`. -/
@[simp, grind =] lemma qcFrequencyMatrixC_apply (rho omega : ℝ) (i j : Fin 2) :
    qcFrequencyMatrixC rho omega i j = if i = j then ((rho * omega ^ 2 : ℝ) : ℂ) else 0 := by
  simp [qcFrequencyMatrixC_def, Matrix.one_apply]

/-- `qcFrequencyMatrixC` equals the entrywise complexification of `qcFrequencyMatrix`. -/
lemma qcFrequencyMatrixC_eq_map (rho omega : ℝ) :
    qcFrequencyMatrixC rho omega = (qcFrequencyMatrix rho omega).map Complex.ofReal := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Positive-definiteness conditions `0 < c44`, `0 < K2`, `0 < c44 * K2 - R3 ^ 2` for the `2 × 2`
constitutive matrix `qcConstitutiveMatrix c44 R3 K2`. -/
def IsPosDefQC (c44 R3 K2 : ℝ) : Prop :=
  0 < c44 ∧ 0 < K2 ∧ 0 < c44 * K2 - R3 ^ 2

/-- Definitional unfolding of `IsPosDefQC`. -/
lemma isPosDefQC_def (c44 R3 K2 : ℝ) :
    IsPosDefQC c44 R3 K2 ↔ 0 < c44 ∧ 0 < K2 ∧ 0 < c44 * K2 - R3 ^ 2 := Iff.rfl

/-- Characterization of `IsPosDefQC c44 R3 K2`. -/
@[simp, grind =] lemma isPosDefQC_iff (c44 R3 K2 : ℝ) :
    IsPosDefQC c44 R3 K2 ↔ 0 < c44 ∧ 0 < K2 ∧ 0 < c44 * K2 - R3 ^ 2 := Iff.rfl

/-- Well-posedness constraints `0 < c44`, `0 < K2`, `0 < R3`, `0 < c44 * K2 - R3 ^ 2` for coupled
1D hexagonal quasicrystals. -/
def IsWellPosedQC (c44 R3 K2 : ℝ) : Prop :=
  0 < c44 ∧ 0 < K2 ∧ 0 < R3 ∧ 0 < c44 * K2 - R3 ^ 2

/-- Definitional unfolding of `IsWellPosedQC`. -/
lemma isWellPosedQC_def (c44 R3 K2 : ℝ) :
    IsWellPosedQC c44 R3 K2 ↔ 0 < c44 ∧ 0 < K2 ∧ 0 < R3 ∧ 0 < c44 * K2 - R3 ^ 2 := Iff.rfl

/-- Characterization of `IsWellPosedQC c44 R3 K2`. -/
@[simp, grind =] lemma isWellPosedQC_iff (c44 R3 K2 : ℝ) :
    IsWellPosedQC c44 R3 K2 ↔ 0 < c44 ∧ 0 < K2 ∧ 0 < R3 ∧ 0 < c44 * K2 - R3 ^ 2 := Iff.rfl

/-- Well-posed coupled quasicrystal parameters satisfy `IsPosDefQC`. -/
theorem IsWellPosedQC.isPosDefQC {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    IsPosDefQC c44 R3 K2 :=
  ⟨h.1, h.2.1, h.2.2.2⟩

/-- The real constitutive matrix `qcConstitutiveMatrix c44 R3 K2` is symmetric. -/
@[simp] theorem qcConstitutiveMatrix_isSymm (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrix c44 R3 K2).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The real constitutive matrix `qcConstitutiveMatrix c44 R3 K2` is Hermitian. -/
theorem qcConstitutiveMatrix_isHermitian (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrix c44 R3 K2).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (qcConstitutiveMatrix_isSymm c44 R3 K2)

/-- The complexified constitutive matrix `qcConstitutiveMatrixC c44 R3 K2` is symmetric. -/
@[simp] lemma qcConstitutiveMatrixC_isSymm (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrixC c44 R3 K2).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The complexified constitutive matrix `qcConstitutiveMatrixC c44 R3 K2` is Hermitian. -/
lemma qcConstitutiveMatrixC_isHermitian (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrixC c44 R3 K2).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The real frequency matrix `qcFrequencyMatrix rho omega` is symmetric. -/
@[simp] lemma qcFrequencyMatrix_isSymm (rho omega : ℝ) :
    (qcFrequencyMatrix rho omega).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The real frequency matrix `qcFrequencyMatrix rho omega` is Hermitian. -/
lemma qcFrequencyMatrix_isHermitian (rho omega : ℝ) :
    (qcFrequencyMatrix rho omega).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (qcFrequencyMatrix_isSymm rho omega)

/-- The complexified frequency matrix `qcFrequencyMatrixC rho omega` is symmetric. -/
@[simp] lemma qcFrequencyMatrixC_isSymm (rho omega : ℝ) :
    (qcFrequencyMatrixC rho omega).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Determinant formula `det (qcConstitutiveMatrix c44 R3 K2) = c44 * K2 - R3 ^ 2`. -/
@[simp, grind =] theorem det_qcConstitutiveMatrix (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrix c44 R3 K2).det = c44 * K2 - R3 ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Determinant formula `det (qcConstitutiveMatrixC c44 R3 K2) = ((c44 * K2 - R3 ^ 2 : ℝ) : ℂ)`. -/
@[simp, grind =] lemma det_qcConstitutiveMatrixC (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrixC c44 R3 K2).det = ((c44 * K2 - R3 ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Trace formula `tr (qcConstitutiveMatrix c44 R3 K2) = c44 + K2`. -/
@[simp, grind =] theorem trace_qcConstitutiveMatrix (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrix c44 R3 K2).trace = c44 + K2 := by
  rw [Matrix.trace_fin_two]; simp

/-- Trace formula `tr (qcConstitutiveMatrixC c44 R3 K2) = ((c44 + K2 : ℝ) : ℂ)`. -/
@[simp, grind =] lemma trace_qcConstitutiveMatrixC (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrixC c44 R3 K2).trace = ((c44 + K2 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]; simp

/-- Determinant formula `det (qcFrequencyMatrix rho omega) = (rho * omega ^ 2) ^ 2`. -/
@[simp, grind =] lemma det_qcFrequencyMatrix (rho omega : ℝ) :
    (qcFrequencyMatrix rho omega).det = (rho * omega ^ 2) ^ 2 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Trace formula `tr (qcFrequencyMatrix rho omega) = 2 * (rho * omega ^ 2)`. -/
@[simp, grind =] lemma trace_qcFrequencyMatrix (rho omega : ℝ) :
    (qcFrequencyMatrix rho omega).trace = 2 * (rho * omega ^ 2) := by
  rw [Matrix.trace_fin_two]; simp; ring

/-- Under `IsPosDefQC c44 R3 K2`, the constitutive matrix `qcConstitutiveMatrix c44 R3 K2` is
positive definite. -/
theorem posDef_qcConstitutiveMatrix {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2) :
    (qcConstitutiveMatrix c44 R3 K2).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (qcConstitutiveMatrix_isHermitian c44 R3 K2) ?_
  intro x hx
  have hc44 : 0 < c44 := h.1
  have hdet : 0 < c44 * K2 - R3 ^ 2 := h.2.2
  have hc44_ne : c44 ≠ 0 := hc44.ne'
  have hdot : star x ⬝ᵥ (qcConstitutiveMatrix c44 R3 K2 *ᵥ x) =
      c44 * x 0 ^ 2 + 2 * R3 * x 0 * x 1 + K2 * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    ring
  have hquad : star x ⬝ᵥ (qcConstitutiveMatrix c44 R3 K2 *ᵥ x) =
      c44 * (x 0 + R3 / c44 * x 1) ^ 2 + ((c44 * K2 - R3 ^ 2) / c44) * x 1 ^ 2 := by
    rw [hdot]
    field_simp [hc44_ne]
    ring
  rw [hquad]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := by
      intro hx0_zero
      apply hx
      ext i
      fin_cases i
      · exact hx0_zero
      · exact hx1
    have hterm0 : 0 < c44 * (x 0 + R3 / c44 * x 1) ^ 2 := by
      rw [hx1, mul_zero, add_zero]
      exact mul_pos hc44 (sq_pos_of_ne_zero hx0)
    have hterm1 : 0 ≤ ((c44 * K2 - R3 ^ 2) / c44) * x 1 ^ 2 := by
      simp [hx1]
    linarith
  · have hterm0 : 0 ≤ c44 * (x 0 + R3 / c44 * x 1) ^ 2 :=
      mul_nonneg hc44.le (sq_nonneg _)
    have hterm1 : 0 < ((c44 * K2 - R3 ^ 2) / c44) * x 1 ^ 2 :=
      mul_pos (div_pos hdet hc44) (sq_pos_of_ne_zero hx1)
    linarith

/-- Sharp **iff** characterization: `qcConstitutiveMatrix c44 R3 K2` is positive definite if and
only if `IsPosDefQC c44 R3 K2`. -/
theorem posDef_qcConstitutiveMatrix_iff (c44 R3 K2 : ℝ) :
    (qcConstitutiveMatrix c44 R3 K2).PosDef ↔ IsPosDefQC c44 R3 K2 := by
  refine ⟨fun h ↦ ?_, posDef_qcConstitutiveMatrix⟩
  refine ⟨?_, ?_, ?_⟩
  · simpa using h.diag_pos (i := 0)
  · simpa using h.diag_pos (i := 1)
  · simpa [det_qcConstitutiveMatrix] using h.det_pos

/-- Under `IsPosDefQC c44 R3 K2`, the real constitutive matrix `qcConstitutiveMatrix c44 R3 K2` is
invertible (`IsUnit`). -/
theorem isUnit_qcConstitutiveMatrix {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2) :
    IsUnit (qcConstitutiveMatrix c44 R3 K2) :=
  (posDef_qcConstitutiveMatrix h).isUnit

/-- Under `IsPosDefQC c44 R3 K2`, the complexified constitutive matrix `qcConstitutiveMatrixC c44 R3
K2` is invertible (`IsUnit`). -/
theorem isUnit_qcConstitutiveMatrixC {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2) :
    IsUnit (qcConstitutiveMatrixC c44 R3 K2) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_qcConstitutiveMatrixC]
  exact (Complex.ofReal_ne_zero.mpr h.2.2.ne').isUnit

/-- Under `IsPosDefQC c44 R3 K2`, the complexified constitutive matrix has trivial kernel:
`qcConstitutiveMatrixC c44 R3 K2 *ᵥ v = 0 ↔ v = 0`. -/
theorem qcConstitutiveMatrixC_mulVec_eq_zero_iff {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2)
    (v : Fin 2 → ℂ) : qcConstitutiveMatrixC c44 R3 K2 *ᵥ v = 0 ↔ v = 0 := by
  have hinj : Function.Injective (qcConstitutiveMatrixC c44 R3 K2).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_qcConstitutiveMatrixC h)
  constructor
  · intro hv
    exact hinj (hv.trans (Matrix.mulVec_zero _).symm)
  · intro hv
    rw [hv, Matrix.mulVec_zero]

end ConstitutiveMatrix

/-! ### Anti-Plane Kinematics, Constitutive Law, and Boundary Tractions -/

section KinematicsAndTractions

/-- Anti-plane phonon strain `ε_{3i}(x) = (1 / 2) ∂_i u(x)`. -/
noncomputable def phononStrain (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  (1 / 2 : ℂ) * Elasticity.planarPartial i u x

/-- Definitional unfolding of `phononStrain`. -/
lemma phononStrain_def (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : phononStrain u x i = (1 / 2 : ℂ) * Elasticity.planarPartial i u x := by rfl

/-- Anti-plane phason strain `ω_{3i}(x) = ∂_i w(x)`. -/
noncomputable def phasonStrain (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  Elasticity.planarPartial i w x

/-- Definitional unfolding of `phasonStrain`. -/
lemma phasonStrain_def (w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : phasonStrain w x i = Elasticity.planarPartial i w x := by rfl

/-- The phonon strain of the zero displacement vanishes. -/
@[simp, grind =] lemma phononStrain_zero (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStrain (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x i = 0 := by
  simp [phononStrain_def]

/-- The phonon strain of a constant displacement vanishes. -/
@[simp] lemma phononStrain_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStrain (fun _ ↦ c) x i = 0 := by
  simp [phononStrain_def]

/-- Negation commutes with `phononStrain`. -/
@[simp] lemma phononStrain_neg (u : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : phononStrain (fun y ↦ -u y) x i = -phononStrain u x i := by
  simp [phononStrain_def]

/-- Left scalar multiplication commutes with `phononStrain`. -/
@[simp] lemma phononStrain_const_mul (c : ℂ) (u : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStrain (fun y ↦ c * u y) x i = c * phononStrain u x i := by
  simp [phononStrain_def]; ring

/-- Additivity of `phononStrain` at a point of differentiability. -/
lemma phononStrain_add {u₁ u₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ u₁ x) (h₂ : DifferentiableAt ℝ u₂ x) (i : Fin 2) :
    phononStrain (fun y ↦ u₁ y + u₂ y) x i = phononStrain u₁ x i + phononStrain u₂ x i := by
  simp [phononStrain_def, Elasticity.planarPartial_add i h₁ h₂]; ring

/-- The phason strain of the zero displacement vanishes. -/
@[simp, grind =] lemma phasonStrain_zero (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStrain (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x i = 0 := by
  simp [phasonStrain_def]

/-- The phason strain of a constant displacement vanishes. -/
@[simp] lemma phasonStrain_const (c : ℂ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStrain (fun _ ↦ c) x i = 0 := by
  simp [phasonStrain_def]

/-- Negation commutes with `phasonStrain`. -/
@[simp] lemma phasonStrain_neg (w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : phasonStrain (fun y ↦ -w y) x i = -phasonStrain w x i := by
  simp [phasonStrain_def]

/-- Left scalar multiplication commutes with `phasonStrain`. -/
@[simp] lemma phasonStrain_const_mul (c : ℂ) (w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStrain (fun y ↦ c * w y) x i = c * phasonStrain w x i := by
  simp [phasonStrain_def]

/-- Additivity of `phasonStrain` at a point of differentiability. -/
lemma phasonStrain_add {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℂ} {x : EuclideanSpace ℝ (Fin 2)}
    (h₁ : DifferentiableAt ℝ w₁ x) (h₂ : DifferentiableAt ℝ w₂ x) (i : Fin 2) :
    phasonStrain (fun y ↦ w₁ y + w₂ y) x i = phasonStrain w₁ x i + phasonStrain w₂ x i := by
  simp [phasonStrain_def, Elasticity.planarPartial_add i h₁ h₂]

/-- Anti-plane phonon stress `σ_{3i}(x) = 2 c_{44} ε_{3i}(x) + R_3 ω_{3i}(x)`. -/
noncomputable def phononStress (c44 R3 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  2 * (c44 : ℂ) * phononStrain u x i + (R3 : ℂ) * phasonStrain w x i

/-- Definitional unfolding of `phononStress`. -/
lemma phononStress_def (c44 R3 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStress c44 R3 u w x i =
      2 * (c44 : ℂ) * phononStrain u x i + (R3 : ℂ) * phasonStrain w x i := by rfl

/-- Expanded constitutive formula `σ_{3i}(x) = c_{44} ∂_i u(x) + R_3 ∂_i w(x)`. -/
theorem phononStress_eq (c44 R3 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStress c44 R3 u w x i =
      (c44 : ℂ) * Elasticity.planarPartial i u x + (R3 : ℂ) * Elasticity.planarPartial i w x := by
  rw [phononStress_def, phononStrain_def, phasonStrain_def]; ring

/-- Anti-plane phason stress `H_{3i}(x) = 2 R_3 ε_{3i}(x) + K_2 ω_{3i}(x)`. -/
noncomputable def phasonStress (R3 K2 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : ℂ :=
  2 * (R3 : ℂ) * phononStrain u x i + (K2 : ℂ) * phasonStrain w x i

/-- Definitional unfolding of `phasonStress`. -/
lemma phasonStress_def (R3 K2 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStress R3 K2 u w x i =
      2 * (R3 : ℂ) * phononStrain u x i + (K2 : ℂ) * phasonStrain w x i := by rfl

/-- Expanded constitutive formula `H_{3i}(x) = R_3 ∂_i u(x) + K_2 ∂_i w(x)`. -/
theorem phasonStress_eq (R3 K2 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStress R3 K2 u w x i =
      (R3 : ℂ) * Elasticity.planarPartial i u x + (K2 : ℂ) * Elasticity.planarPartial i w x := by
  rw [phasonStress_def, phononStrain_def, phasonStrain_def]; ring

/-- The phonon stress of zero displacements vanishes. -/
@[simp, grind =] lemma phononStress_zero (c44 R3 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStress c44 R3 (0 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x i = 0 := by
  simp [phononStress_def]

/-- Negation commutes with `phononStress`. -/
@[simp] lemma phononStress_neg (c44 R3 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStress c44 R3 (fun y ↦ -u y) (fun y ↦ -w y) x i = -phononStress c44 R3 u w x i := by
  simp [phononStress_def]; ring

/-- Scalar multiplication commutes with `phononStress`. -/
@[simp] lemma phononStress_const_mul (c44 R3 : ℝ) (c : ℂ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phononStress c44 R3 (fun y ↦ c * u y) (fun y ↦ c * w y) x i =
      c * phononStress c44 R3 u w x i := by
  simp [phononStress_def]; ring

/-- The phason stress of zero displacements vanishes. -/
@[simp, grind =] lemma phasonStress_zero (R3 K2 : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStress R3 K2 (0 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x i = 0 := by
  simp [phasonStress_def]

/-- Negation commutes with `phasonStress`. -/
@[simp] lemma phasonStress_neg (R3 K2 : ℝ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStress R3 K2 (fun y ↦ -u y) (fun y ↦ -w y) x i = -phasonStress R3 K2 u w x i := by
  simp [phasonStress_def]; ring

/-- Scalar multiplication commutes with `phasonStress`. -/
@[simp] lemma phasonStress_const_mul (R3 K2 : ℝ) (c : ℂ) (u w : EuclideanSpace ℝ (Fin 2) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    phasonStress R3 K2 (fun y ↦ c * u y) (fun y ↦ c * w y) x i =
      c * phasonStress R3 K2 u w x i := by
  simp [phasonStress_def]; ring

/-- Anti-plane phonon boundary traction `t_3(x) = ∑ i, σ_{3i}(x) n_i` along a real normal vector
`n : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phononTraction (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i : Fin 2, phononStress c44 R3 u w x i * (n i : ℂ)

/-- Definitional unfolding of `phononTraction`. -/
lemma phononTraction_def (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 n u w x = ∑ i : Fin 2, phononStress c44 R3 u w x i * (n i : ℂ) := by rfl

/-- Anti-plane phason boundary traction `G_3(x) = ∑ i, H_{3i}(x) n_i` along a real normal vector
`n : EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phasonTraction (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i : Fin 2, phasonStress R3 K2 u w x i * (n i : ℂ)

/-- Definitional unfolding of `phasonTraction`. -/
lemma phasonTraction_def (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 n u w x = ∑ i : Fin 2, phasonStress R3 K2 u w x i * (n i : ℂ) := by rfl

/-- The phonon traction of zero displacements vanishes. -/
@[simp, grind =] lemma phononTraction_zero (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 n (0 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  simp [phononTraction_def]

/-- The phonon traction along the zero normal vector vanishes. -/
@[simp, grind =] lemma phononTraction_zero_dir (c44 R3 : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 0 u w x = 0 := by
  simp [phononTraction_def]

/-- Negation commutes with `phononTraction`. -/
@[simp] lemma phononTraction_neg (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 n (fun y ↦ -u y) (fun y ↦ -w y) x =
      -phononTraction c44 R3 n u w x := by
  simp [phononTraction_def]

/-- Scalar multiplication commutes with `phononTraction`. -/
@[simp] lemma phononTraction_const_mul (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 n (fun y ↦ c * u y) (fun y ↦ c * w y) x =
      c * phononTraction c44 R3 n u w x := by
  simp only [phononTraction_def, phononStress_const_mul, mul_assoc, Finset.mul_sum]

/-- The phason traction of zero displacements vanishes. -/
@[simp, grind =] lemma phasonTraction_zero (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 n (0 : EuclideanSpace ℝ (Fin 2) → ℂ)
      (0 : EuclideanSpace ℝ (Fin 2) → ℂ) x = 0 := by
  simp [phasonTraction_def]

/-- The phason traction along the zero normal vector vanishes. -/
@[simp, grind =] lemma phasonTraction_zero_dir (R3 K2 : ℝ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 0 u w x = 0 := by
  simp [phasonTraction_def]

/-- Negation commutes with `phasonTraction`. -/
@[simp] lemma phasonTraction_neg (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 n (fun y ↦ -u y) (fun y ↦ -w y) x =
      -phasonTraction R3 K2 n u w x := by
  simp [phasonTraction_def]

/-- Scalar multiplication commutes with `phasonTraction`. -/
@[simp] lemma phasonTraction_const_mul (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 n (fun y ↦ c * u y) (fun y ↦ c * w y) x =
      c * phasonTraction R3 K2 n u w x := by
  simp only [phasonTraction_def, phasonStress_const_mul, mul_assoc, Finset.mul_sum]

/-- Unconditional directional-derivative formula for the phonon traction:
`phononTraction c44 R3 n u w x = c44 * ∂_n u(x) + R3 * ∂_n w(x)`. -/
theorem phononTraction_eq_normalDerivScalar (c44 R3 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phononTraction c44 R3 n u w x =
      (c44 : ℂ) * Elasticity.normalDerivScalar n u x +
        (R3 : ℂ) * Elasticity.normalDerivScalar n w x := by
  rw [phononTraction_def, Elasticity.normalDerivScalar_eq_sum,
    Elasticity.normalDerivScalar_eq_sum]
  simp only [phononStress_eq, Fin.sum_univ_two]
  ring

/-- Unconditional directional-derivative formula for the phason traction:
`phasonTraction R3 K2 n u w x = R3 * ∂_n u(x) + K2 * ∂_n w(x)`. -/
theorem phasonTraction_eq_normalDerivScalar (R3 K2 : ℝ) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    phasonTraction R3 K2 n u w x =
      (R3 : ℂ) * Elasticity.normalDerivScalar n u x +
        (K2 : ℂ) * Elasticity.normalDerivScalar n w x := by
  rw [phasonTraction_def, Elasticity.normalDerivScalar_eq_sum,
    Elasticity.normalDerivScalar_eq_sum]
  simp only [phasonStress_eq, Fin.sum_univ_two]
  ring

/-- Under `IsPosDefQC c44 R3 K2`, vanishing of both phonon and phason tractions along `n` at `x`
is equivalent to vanishing of both scalar normal derivatives `∂_n u(x)` and `∂_n w(x)`. -/
theorem phononTraction_eq_zero_and_phasonTraction_eq_zero_iff {c44 R3 K2 : ℝ}
    (h : IsPosDefQC c44 R3 K2) (n : EuclideanSpace ℝ (Fin 2))
    (u w : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    (phononTraction c44 R3 n u w x = 0 ∧ phasonTraction R3 K2 n u w x = 0) ↔
      (Elasticity.normalDerivScalar n u x = 0 ∧ Elasticity.normalDerivScalar n w x = 0) := by
  let v : Fin 2 → ℂ := fun i ↦
    if i = 0 then Elasticity.normalDerivScalar n u x else Elasticity.normalDerivScalar n w x
  have hmul : qcConstitutiveMatrixC c44 R3 K2 *ᵥ v = fun i ↦
      if i = 0 then phononTraction c44 R3 n u w x else phasonTraction R3 K2 n u w x := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
        phononTraction_eq_normalDerivScalar]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v,
        phasonTraction_eq_normalDerivScalar]
  have htr : (phononTraction c44 R3 n u w x = 0 ∧ phasonTraction R3 K2 n u w x = 0) ↔
      qcConstitutiveMatrixC c44 R3 K2 *ᵥ v = 0 := by
    rw [hmul]
    constructor
    · rintro ⟨ht0, ht1⟩
      ext i
      fin_cases i <;> simp [ht0, ht1]
    · intro hz
      exact ⟨by simpa using congr_fun hz 0, by simpa using congr_fun hz 1⟩
  have hnd : v = 0 ↔
      (Elasticity.normalDerivScalar n u x = 0 ∧ Elasticity.normalDerivScalar n w x = 0) := by
    constructor
    · intro hz
      exact ⟨by simpa [v] using congr_fun hz 0, by simpa [v] using congr_fun hz 1⟩
    · rintro ⟨hn0, hn1⟩
      ext i
      fin_cases i <;> simp [v, hn0, hn1]
  exact htr.trans ((qcConstitutiveMatrixC_mulVec_eq_zero_iff h v).trans hnd)

end KinematicsAndTractions

end Papers.arxiv_2511_13354
