module

public import Papers.arxiv_2511_13354.Constitutive

/-!
# Eigenvalues and Unit Eigenvectors of the Quasicrystal Constitutive Matrix

Eigenvalues `a₁ ≥ a₂` (`\eqref{eq71}`), discriminant, Vieta and characteristic polynomial
identities, positivity under `IsPosDefQC`, coupling factorizations `(a₁ - c44)(a₁ - K2) = R3²`,
repaired unit eigenvectors `q₁, q₂` (`\eqref{eq73}`), and mixing angle `ψ` for
Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva, *"Half-plane Green\`s function for
anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0).
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix
open scoped ContDiff Topology

/-! ### Eigenvalues and Spectral Identities of `C` -/

section Eigenvalues

/-- Discriminant `(c44 - K2) ^ 2 + 4 * R3 ^ 2` of the characteristic polynomial of
`qcConstitutiveMatrix c44 R3 K2`. -/
def qcDiscriminant (c44 R3 K2 : ℝ) : ℝ :=
  (c44 - K2) ^ 2 + 4 * R3 ^ 2

/-- Definitional unfolding of `qcDiscriminant`. -/
lemma qcDiscriminant_def (c44 R3 K2 : ℝ) :
    qcDiscriminant c44 R3 K2 = (c44 - K2) ^ 2 + 4 * R3 ^ 2 := by rfl

/-- At zero coupling `R3 = 0`, the discriminant simplifies to `(c44 - K2) ^ 2`. -/
@[simp, grind =] lemma qcDiscriminant_zero_coupling (c44 K2 : ℝ) :
    qcDiscriminant c44 0 K2 = (c44 - K2) ^ 2 := by
  simp [qcDiscriminant_def]

/-- Trace–determinant identity `qcDiscriminant c44 R3 K2 = (Tr C) ^ 2 - 4 * det C`. -/
theorem qcDiscriminant_eq_trace_det (c44 R3 K2 : ℝ) :
    qcDiscriminant c44 R3 K2 =
      (qcConstitutiveMatrix c44 R3 K2).trace ^ 2 - 4 * (qcConstitutiveMatrix c44 R3 K2).det := by
  rw [qcDiscriminant_def, trace_qcConstitutiveMatrix, det_qcConstitutiveMatrix]
  ring

/-- Nonnegativity of `qcDiscriminant c44 R3 K2` for all real parameters. -/
lemma qcDiscriminant_nonneg (c44 R3 K2 : ℝ) : 0 ≤ qcDiscriminant c44 R3 K2 := by
  rw [qcDiscriminant_def]
  positivity

/-- Strict positivity of `qcDiscriminant c44 R3 K2` whenever `R3 ≠ 0 ∨ c44 ≠ K2`. -/
theorem qcDiscriminant_pos_of_ne {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 ≠ K2) :
    0 < qcDiscriminant c44 R3 K2 := by
  rw [qcDiscriminant_def]
  rcases h with hR3 | hne
  · have h1 : 0 ≤ (c44 - K2) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * R3 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hR3)
    linarith
  · have h1 : 0 < (c44 - K2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have h2 : 0 ≤ 4 * R3 ^ 2 := by positivity
    linarith

/-- Larger eigenvalue `a₁ = (c44 + K2 + √((c44 - K2)^2 + 4 R3^2)) / 2` of
`qcConstitutiveMatrix c44 R3 K2`. -/
noncomputable def qcEigenvaluePos (c44 R3 K2 : ℝ) : ℝ :=
  (c44 + K2 + Real.sqrt (qcDiscriminant c44 R3 K2)) / 2

/-- Definitional unfolding of `qcEigenvaluePos`. -/
lemma qcEigenvaluePos_def (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 = (c44 + K2 + Real.sqrt (qcDiscriminant c44 R3 K2)) / 2 := by rfl

/-- At zero coupling `R3 = 0`, `qcEigenvaluePos c44 0 K2 = max c44 K2`. -/
@[simp, grind =] lemma qcEigenvaluePos_zero_coupling (c44 K2 : ℝ) :
    qcEigenvaluePos c44 0 K2 = max c44 K2 := by
  rw [qcEigenvaluePos_def, qcDiscriminant_zero_coupling, Real.sqrt_sq_eq_abs]
  rcases le_total c44 K2 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]
    ring

/-- Smaller eigenvalue `a₂ = (c44 + K2 - √((c44 - K2)^2 + 4 R3^2)) / 2` of
`qcConstitutiveMatrix c44 R3 K2`. -/
noncomputable def qcEigenvalueNeg (c44 R3 K2 : ℝ) : ℝ :=
  (c44 + K2 - Real.sqrt (qcDiscriminant c44 R3 K2)) / 2

/-- Definitional unfolding of `qcEigenvalueNeg`. -/
lemma qcEigenvalueNeg_def (c44 R3 K2 : ℝ) :
    qcEigenvalueNeg c44 R3 K2 = (c44 + K2 - Real.sqrt (qcDiscriminant c44 R3 K2)) / 2 := by rfl

/-- At zero coupling `R3 = 0`, `qcEigenvalueNeg c44 0 K2 = min c44 K2`. -/
@[simp, grind =] lemma qcEigenvalueNeg_zero_coupling (c44 K2 : ℝ) :
    qcEigenvalueNeg c44 0 K2 = min c44 K2 := by
  rw [qcEigenvalueNeg_def, qcDiscriminant_zero_coupling, Real.sqrt_sq_eq_abs]
  rcases le_total c44 K2 with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]
    ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]
    ring

/-- Trace–determinant formula for the larger eigenvalue `a₁`. -/
theorem qcEigenvaluePos_eq_trace_det (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 =
      ((qcConstitutiveMatrix c44 R3 K2).trace +
        Real.sqrt ((qcConstitutiveMatrix c44 R3 K2).trace ^ 2 -
          4 * (qcConstitutiveMatrix c44 R3 K2).det)) / 2 := by
  rw [qcEigenvaluePos_def, qcDiscriminant_eq_trace_det, trace_qcConstitutiveMatrix]

/-- Trace–determinant formula for the smaller eigenvalue `a₂`. -/
theorem qcEigenvalueNeg_eq_trace_det (c44 R3 K2 : ℝ) :
    qcEigenvalueNeg c44 R3 K2 =
      ((qcConstitutiveMatrix c44 R3 K2).trace -
        Real.sqrt ((qcConstitutiveMatrix c44 R3 K2).trace ^ 2 -
          4 * (qcConstitutiveMatrix c44 R3 K2).det)) / 2 := by
  rw [qcEigenvalueNeg_def, qcDiscriminant_eq_trace_det, trace_qcConstitutiveMatrix]

/-- Vieta sum identity `a₁ + a₂ = c44 + K2` for the eigenvalues of `C`. -/
@[simp] theorem qcEigenvaluePos_add_qcEigenvalueNeg (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 + qcEigenvalueNeg c44 R3 K2 = c44 + K2 := by
  rw [qcEigenvaluePos_def, qcEigenvalueNeg_def]
  ring

/-- Vieta product identity `a₁ * a₂ = c44 * K2 - R3 ^ 2` (`= det C`). -/
@[simp] theorem qcEigenvaluePos_mul_qcEigenvalueNeg (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 * qcEigenvalueNeg c44 R3 K2 = c44 * K2 - R3 ^ 2 := by
  rw [qcEigenvaluePos_def, qcEigenvalueNeg_def]
  have hsq : Real.sqrt (qcDiscriminant c44 R3 K2) ^ 2 = qcDiscriminant c44 R3 K2 :=
    Real.sq_sqrt (qcDiscriminant_nonneg c44 R3 K2)
  have hdiff :
      ((c44 + K2 + Real.sqrt (qcDiscriminant c44 R3 K2)) / 2) *
        ((c44 + K2 - Real.sqrt (qcDiscriminant c44 R3 K2)) / 2) =
      ((c44 + K2) ^ 2 - Real.sqrt (qcDiscriminant c44 R3 K2) ^ 2) / 4 := by
    ring
  rw [hdiff, hsq, qcDiscriminant_def]
  ring

/-- Characteristic polynomial identity for `a₁`:
`a₁ ^ 2 - (c44 + K2) * a₁ + (c44 * K2 - R3 ^ 2) = 0`. -/
theorem qcEigenvaluePos_char (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 ^ 2 - (c44 + K2) * qcEigenvaluePos c44 R3 K2 +
      (c44 * K2 - R3 ^ 2) = 0 := by
  rw [← qcEigenvaluePos_add_qcEigenvalueNeg c44 R3 K2,
    ← qcEigenvaluePos_mul_qcEigenvalueNeg c44 R3 K2]
  ring

/-- Characteristic polynomial identity for `a₂`:
`a₂ ^ 2 - (c44 + K2) * a₂ + (c44 * K2 - R3 ^ 2) = 0`. -/
theorem qcEigenvalueNeg_char (c44 R3 K2 : ℝ) :
    qcEigenvalueNeg c44 R3 K2 ^ 2 - (c44 + K2) * qcEigenvalueNeg c44 R3 K2 +
      (c44 * K2 - R3 ^ 2) = 0 := by
  rw [← qcEigenvaluePos_add_qcEigenvalueNeg c44 R3 K2,
    ← qcEigenvaluePos_mul_qcEigenvalueNeg c44 R3 K2]
  ring

/-- Unconditional eigenvalue ordering `a₂ ≤ a₁`. -/
theorem qcEigenvalueNeg_le_qcEigenvaluePos (c44 R3 K2 : ℝ) :
    qcEigenvalueNeg c44 R3 K2 ≤ qcEigenvaluePos c44 R3 K2 := by
  rw [qcEigenvalueNeg_def, qcEigenvaluePos_def]
  have hsqrt : 0 ≤ Real.sqrt (qcDiscriminant c44 R3 K2) := Real.sqrt_nonneg _
  linarith

/-- Strict eigenvalue separation `a₂ < a₁` whenever `R3 ≠ 0 ∨ c44 ≠ K2`. -/
theorem qcEigenvalueNeg_lt_qcEigenvaluePos {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 ≠ K2) :
    qcEigenvalueNeg c44 R3 K2 < qcEigenvaluePos c44 R3 K2 := by
  rw [qcEigenvalueNeg_def, qcEigenvaluePos_def]
  have hsqrt : 0 < Real.sqrt (qcDiscriminant c44 R3 K2) :=
    Real.sqrt_pos.mpr (qcDiscriminant_pos_of_ne h)
  linarith

/-- Under `IsPosDefQC c44 R3 K2`, the smaller eigenvalue `a₂` is strictly positive. -/
theorem qcEigenvalueNeg_pos {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2) :
    0 < qcEigenvalueNeg c44 R3 K2 := by
  obtain ⟨hc44, hK2, hdet⟩ := (isPosDefQC_iff c44 R3 K2).mp h
  rw [qcEigenvalueNeg_def]
  have htr : 0 < c44 + K2 := add_pos hc44 hK2
  have hsq : qcDiscriminant c44 R3 K2 < (c44 + K2) ^ 2 := by
    rw [qcDiscriminant_def]
    nlinarith
  have hsqrt : Real.sqrt (qcDiscriminant c44 R3 K2) < c44 + K2 :=
    (Real.sqrt_lt' htr).mpr hsq
  linarith

/-- Under `IsPosDefQC c44 R3 K2`, the larger eigenvalue `a₁` is strictly positive. -/
theorem qcEigenvaluePos_pos {c44 R3 K2 : ℝ} (h : IsPosDefQC c44 R3 K2) :
    0 < qcEigenvaluePos c44 R3 K2 :=
  (qcEigenvalueNeg_pos h).trans_le (qcEigenvalueNeg_le_qcEigenvaluePos c44 R3 K2)

/-- Spectral shift identity `a₁ - c44 = K2 - a₂`. -/
theorem qcEigenvaluePos_sub_c44_eq (c44 R3 K2 : ℝ) :
    qcEigenvaluePos c44 R3 K2 - c44 = K2 - qcEigenvalueNeg c44 R3 K2 := by
  linarith [qcEigenvaluePos_add_qcEigenvalueNeg c44 R3 K2]

/-- Unconditional nonnegativity `0 ≤ a₁ - c44`. -/
lemma qcEigenvaluePos_sub_c44_nonneg (c44 R3 K2 : ℝ) :
    0 ≤ qcEigenvaluePos c44 R3 K2 - c44 := by
  rw [qcEigenvaluePos_def]
  have hsq : (c44 - K2) ^ 2 ≤ qcDiscriminant c44 R3 K2 := by
    rw [qcDiscriminant_def]
    linarith [sq_nonneg R3]
  have hsqrt : c44 - K2 ≤ Real.sqrt (qcDiscriminant c44 R3 K2) :=
    (le_abs_self (c44 - K2)).trans (Real.abs_le_sqrt hsq)
  linarith

/-- Strict positivity `0 < a₁ - c44` whenever `R3 ≠ 0`. -/
theorem qcEigenvaluePos_sub_c44_pos {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    0 < qcEigenvaluePos c44 R3 K2 - c44 := by
  rw [qcEigenvaluePos_def]
  have hsq : (c44 - K2) ^ 2 < qcDiscriminant c44 R3 K2 := by
    rw [qcDiscriminant_def]
    have h4 : 0 < 4 * R3 ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hR3)
    linarith
  have hsqrt : |c44 - K2| < Real.sqrt (qcDiscriminant c44 R3 K2) :=
    (Real.lt_sqrt (abs_nonneg _)).mpr (by simpa [sq_abs] using hsq)
  linarith [le_abs_self (c44 - K2)]

/-- Strict positivity `0 < a₁ - c44` whenever `c44 < K2`. -/
lemma qcEigenvaluePos_sub_c44_pos_of_lt {c44 R3 K2 : ℝ} (hlt : c44 < K2) :
    0 < qcEigenvaluePos c44 R3 K2 - c44 := by
  rw [qcEigenvaluePos_def]
  have hsqrt : 0 ≤ Real.sqrt (qcDiscriminant c44 R3 K2) := Real.sqrt_nonneg _
  linarith

/-- Coupling factorization `(a₁ - c44) * (a₁ - K2) = R3 ^ 2`. -/
theorem qcEigenvaluePos_sub_c44_mul (c44 R3 K2 : ℝ) :
    (qcEigenvaluePos c44 R3 K2 - c44) * (qcEigenvaluePos c44 R3 K2 - K2) = R3 ^ 2 := by
  have hchar := qcEigenvaluePos_char c44 R3 K2
  linarith

/-- Coupling factorization `(c44 - a₂) * (K2 - a₂) = R3 ^ 2`. -/
theorem c44_sub_qcEigenvalueNeg_mul (c44 R3 K2 : ℝ) :
    (c44 - qcEigenvalueNeg c44 R3 K2) * (K2 - qcEigenvalueNeg c44 R3 K2) = R3 ^ 2 := by
  have hchar := qcEigenvalueNeg_char c44 R3 K2
  linarith

end Eigenvalues

/-! ### Repaired Unit Eigenvectors and Mixing Angle -/

section EigenvectorsAndRotation

/-- Euclidean normalization factor `√((a₁ - c44)^2 + R3^2)` for the unit eigenvectors of `C`. -/
noncomputable def qcEigenvectorNorm (c44 R3 K2 : ℝ) : ℝ :=
  Real.sqrt ((qcEigenvaluePos c44 R3 K2 - c44) ^ 2 + R3 ^ 2)

/-- Definitional unfolding of `qcEigenvectorNorm`. -/
lemma qcEigenvectorNorm_def (c44 R3 K2 : ℝ) :
    qcEigenvectorNorm c44 R3 K2 =
      Real.sqrt ((qcEigenvaluePos c44 R3 K2 - c44) ^ 2 + R3 ^ 2) := by rfl

/-- Printed radical form `√((c44 - a₁)^2 + R3^2)` for `qcEigenvectorNorm` (`\eqref{eq73}`). -/
lemma qcEigenvectorNorm_eq_printed (c44 R3 K2 : ℝ) :
    qcEigenvectorNorm c44 R3 K2 = Real.sqrt ((c44 - qcEigenvaluePos c44 R3 K2) ^ 2 + R3 ^ 2) := by
  rw [qcEigenvectorNorm_def, sub_sq_comm]

/-- Nonnegativity of `qcEigenvectorNorm c44 R3 K2`. -/
lemma qcEigenvectorNorm_nonneg (c44 R3 K2 : ℝ) : 0 ≤ qcEigenvectorNorm c44 R3 K2 :=
  Real.sqrt_nonneg _

/-- Squared norm identity `qcEigenvectorNorm ^ 2 = (a₁ - c44) ^ 2 + R3 ^ 2`. -/
@[simp, grind =] lemma qcEigenvectorNorm_sq (c44 R3 K2 : ℝ) :
    qcEigenvectorNorm c44 R3 K2 ^ 2 = (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 + R3 ^ 2 := by
  rw [qcEigenvectorNorm_def, Real.sq_sqrt (by positivity)]

/-- Strict positivity `0 < qcEigenvectorNorm c44 R3 K2` whenever `R3 ≠ 0`. -/
theorem qcEigenvectorNorm_pos {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    0 < qcEigenvectorNorm c44 R3 K2 := by
  rw [qcEigenvectorNorm_def, Real.sqrt_pos]
  have h1 : 0 ≤ (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 := sq_nonneg _
  have h2 : 0 < R3 ^ 2 := sq_pos_of_ne_zero hR3
  linarith

/-- Strict positivity `0 < qcEigenvectorNorm c44 R3 K2` whenever `c44 < K2`. -/
lemma qcEigenvectorNorm_pos_of_lt {c44 R3 K2 : ℝ} (hlt : c44 < K2) :
    0 < qcEigenvectorNorm c44 R3 K2 := by
  rw [qcEigenvectorNorm_def, Real.sqrt_pos]
  have h1 : 0 < (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 :=
    sq_pos_of_ne_zero (qcEigenvaluePos_sub_c44_pos_of_lt hlt).ne'
  have h2 : 0 ≤ R3 ^ 2 := sq_nonneg _
  linarith

/-- Strict positivity `0 < qcEigenvectorNorm c44 R3 K2` whenever `R3 ≠ 0 ∨ c44 < K2`. -/
lemma qcEigenvectorNorm_pos_of_ne_or_lt {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    0 < qcEigenvectorNorm c44 R3 K2 := by
  rcases h with hR3 | hlt
  · exact qcEigenvectorNorm_pos hR3
  · exact qcEigenvectorNorm_pos_of_lt hlt

/-- Equality of squared norms `(K2 - a₂) ^ 2 + R3 ^ 2 = (a₁ - c44) ^ 2 + R3 ^ 2`. -/
theorem K2_sub_qcEigenvalueNeg_sq_add_sq (c44 R3 K2 : ℝ) :
    (K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2 =
      (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 + R3 ^ 2 := by
  rw [← qcEigenvaluePos_sub_c44_eq c44 R3 K2]

/-- Equality of eigenvector norms `√((K2 - a₂)^2 + R3^2) = qcEigenvectorNorm c44 R3 K2`. -/
@[simp] lemma sqrt_K2_sub_qcEigenvalueNeg_sq_add_sq (c44 R3 K2 : ℝ) :
    Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2) =
      qcEigenvectorNorm c44 R3 K2 := by
  rw [K2_sub_qcEigenvalueNeg_sq_add_sq, qcEigenvectorNorm_def]

/-- Repaired first unit eigenvector `q₁ = (R3, a₁ - c44) / √((a₁ - c44)^2 + R3^2)` for `a₁`. -/
noncomputable def qcEigenvectorOne (c44 R3 K2 : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
    else (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2

/-- Definitional unfolding of `qcEigenvectorOne`. -/
lemma qcEigenvectorOne_def (c44 R3 K2 : ℝ) :
    qcEigenvectorOne c44 R3 K2 = fun i ↦
      if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
      else (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 := by rfl

/-- Coordinate evaluation of `qcEigenvectorOne c44 R3 K2`. -/
@[simp, grind =] lemma qcEigenvectorOne_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    qcEigenvectorOne c44 R3 K2 i =
      if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
      else (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 := by rfl

/-- Repaired second unit eigenvector `q₂ = (a₂ - K2, R3) / √((K2 - a₂)^2 + R3^2)` for `a₂`. -/
noncomputable def qcEigenvectorTwo (c44 R3 K2 : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      (qcEigenvalueNeg c44 R3 K2 - K2) / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
    else
      R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)

/-- Definitional unfolding of `qcEigenvectorTwo`. -/
lemma qcEigenvectorTwo_def (c44 R3 K2 : ℝ) :
    qcEigenvectorTwo c44 R3 K2 = fun i ↦
      if i = 0 then
        (qcEigenvalueNeg c44 R3 K2 - K2) /
          Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
      else
        R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2) := by rfl

/-- Coordinate evaluation of `qcEigenvectorTwo c44 R3 K2`. -/
@[simp, grind =] lemma qcEigenvectorTwo_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    qcEigenvectorTwo c44 R3 K2 i =
      if i = 0 then
        (qcEigenvalueNeg c44 R3 K2 - K2) /
          Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
      else
        R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2) := by rfl

/-- Expressing `qcEigenvectorTwo` in terms of `-(a₁ - c44)` and `qcEigenvectorNorm`. -/
lemma qcEigenvectorTwo_eq_div_qcEigenvectorNorm (c44 R3 K2 : ℝ) (i : Fin 2) :
    qcEigenvectorTwo c44 R3 K2 i =
      if i = 0 then -(qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2
      else R3 / qcEigenvectorNorm c44 R3 K2 := by
  rw [qcEigenvectorTwo_apply, sqrt_K2_sub_qcEigenvalueNeg_sq_add_sq]
  have hneg : qcEigenvalueNeg c44 R3 K2 - K2 = -(qcEigenvaluePos c44 R3 K2 - c44) := by
    linarith [qcEigenvaluePos_sub_c44_eq c44 R3 K2]
  rw [hneg]

/-- Mixing angle `ψ = arccos (R3 / qcEigenvectorNorm c44 R3 K2)`. -/
noncomputable def qcAngle (c44 R3 K2 : ℝ) : ℝ :=
  Real.arccos (R3 / qcEigenvectorNorm c44 R3 K2)

/-- Definitional unfolding of `qcAngle`. -/
lemma qcAngle_def (c44 R3 K2 : ℝ) :
    qcAngle c44 R3 K2 = Real.arccos (R3 / qcEigenvectorNorm c44 R3 K2) := by rfl

/-- At zero coupling `R3 = 0` with `c44 < K2`, `qcAngle c44 0 K2 = π / 2`. -/
lemma qcAngle_zero_coupling {c44 K2 : ℝ} (hlt : c44 < K2) :
    qcAngle c44 0 K2 = Real.pi / 2 := by
  have hn : 0 < qcEigenvectorNorm c44 0 K2 := qcEigenvectorNorm_pos_of_lt hlt
  rw [qcAngle_def, (div_eq_iff hn.ne').mpr (zero_mul _).symm, Real.arccos_zero]

/-- For positive coupling `0 < R3`, the mixing angle `ψ` lies strictly in `(0, π / 2)`. -/
theorem qcAngle_mem_Ioo {c44 R3 K2 : ℝ} (hR3 : 0 < R3) :
    qcAngle c44 R3 K2 ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [qcAngle_def]
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos hR3.ne'
  have hsq_lt : R3 ^ 2 < qcEigenvectorNorm c44 R3 K2 ^ 2 := by
    rw [qcEigenvectorNorm_sq]
    have hdiff : 0 < (qcEigenvaluePos c44 R3 K2 - c44) ^ 2 :=
      sq_pos_of_ne_zero (qcEigenvaluePos_sub_c44_pos hR3.ne').ne'
    linarith
  have hR3_lt_n : R3 < qcEigenvectorNorm c44 R3 K2 := by nlinarith
  exact ⟨Real.arccos_pos.mpr ((div_lt_one hn).mpr hR3_lt_n),
    Real.arccos_lt_pi_div_two.mpr (div_pos hR3 hn)⟩

/-- Under `IsWellPosedQC c44 R3 K2`, the mixing angle `ψ` lies in `(0, π / 2)`. -/
theorem IsWellPosedQC.qcAngle_mem_Ioo {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    qcAngle c44 R3 K2 ∈ Set.Ioo 0 (Real.pi / 2) :=
  Papers.arxiv_2511_13354.qcAngle_mem_Ioo ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1

/-- Cosine formula `cos (qcAngle c44 R3 K2) = R3 / qcEigenvectorNorm c44 R3 K2` when
`R3 ≠ 0 ∨ c44 < K2`. -/
theorem cos_qcAngle {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    Real.cos (qcAngle c44 R3 K2) = R3 / qcEigenvectorNorm c44 R3 K2 := by
  rw [qcAngle_def]
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos_of_ne_or_lt h
  have hsq_le : R3 ^ 2 ≤ qcEigenvectorNorm c44 R3 K2 ^ 2 := by
    rw [qcEigenvectorNorm_sq]
    linarith [sq_nonneg (qcEigenvaluePos c44 R3 K2 - c44)]
  have habs : |R3| ≤ qcEigenvectorNorm c44 R3 K2 := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hn.le]
    exact Real.sqrt_le_sqrt hsq_le
  have hle1 : R3 / qcEigenvectorNorm c44 R3 K2 ≤ 1 :=
    (div_le_one hn).mpr ((le_abs_self R3).trans habs)
  have hge_neg1 : -1 ≤ R3 / qcEigenvectorNorm c44 R3 K2 := by
    rw [le_div_iff₀ hn, neg_one_mul]
    linarith [neg_abs_le R3]
  exact Real.cos_arccos hge_neg1 hle1

private lemma sin_qcAngle_of_norm_pos {c44 R3 K2 : ℝ} (hn : 0 < qcEigenvectorNorm c44 R3 K2) :
    Real.sin (qcAngle c44 R3 K2) =
      (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 := by
  rw [qcAngle_def, Real.sin_arccos]
  have h1sub :
      1 - (R3 / qcEigenvectorNorm c44 R3 K2) ^ 2 =
        ((qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2) ^ 2 := by
    have hsq := qcEigenvectorNorm_sq c44 R3 K2
    field_simp [hn.ne']
    linarith
  rw [h1sub]
  exact Real.sqrt_sq (div_nonneg (qcEigenvaluePos_sub_c44_nonneg c44 R3 K2) hn.le)

/-- Sine formula `sin (qcAngle c44 R3 K2) = (a₁ - c44) / qcEigenvectorNorm c44 R3 K2` when
`R3 ≠ 0 ∨ c44 < K2`. -/
theorem sin_qcAngle_of_ne_or_lt {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    Real.sin (qcAngle c44 R3 K2) =
      (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 :=
  sin_qcAngle_of_norm_pos (qcEigenvectorNorm_pos_of_ne_or_lt h)

/-- Sine formula `sin (qcAngle c44 R3 K2) = (a₁ - c44) / qcEigenvectorNorm c44 R3 K2` when
`R3 ≠ 0`. -/
theorem sin_qcAngle {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    Real.sin (qcAngle c44 R3 K2) =
      (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 :=
  sin_qcAngle_of_ne_or_lt (Or.inl hR3)

/-- Trigonometric form `q₁ = (cos ψ, sin ψ)` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcEigenvectorOne_eq_cos_sin_of_ne_or_lt {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcEigenvectorOne c44 R3 K2 =
      fun i ↦ if i = 0 then Real.cos (qcAngle c44 R3 K2) else Real.sin (qcAngle c44 R3 K2) := by
  ext i; fin_cases i
  · simp [cos_qcAngle h]
  · simp [sin_qcAngle_of_ne_or_lt h]

/-- Trigonometric form `q₁ = (cos ψ, sin ψ)` when `R3 ≠ 0`. -/
theorem qcEigenvectorOne_eq_cos_sin {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    qcEigenvectorOne c44 R3 K2 =
      fun i ↦ if i = 0 then Real.cos (qcAngle c44 R3 K2) else Real.sin (qcAngle c44 R3 K2) :=
  qcEigenvectorOne_eq_cos_sin_of_ne_or_lt (Or.inl hR3)

/-- Trigonometric form `q₂ = (-sin ψ, cos ψ)` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcEigenvectorTwo_eq_neg_sin_cos_of_ne_or_lt {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcEigenvectorTwo c44 R3 K2 =
      fun i ↦ if i = 0 then -Real.sin (qcAngle c44 R3 K2) else Real.cos (qcAngle c44 R3 K2) := by
  ext i; fin_cases i
  · rw [qcEigenvectorTwo_eq_div_qcEigenvectorNorm, sin_qcAngle_of_ne_or_lt h, neg_div]; rfl
  · rw [qcEigenvectorTwo_eq_div_qcEigenvectorNorm, cos_qcAngle h]; rfl

/-- Trigonometric form `q₂ = (-sin ψ, cos ψ)` when `R3 ≠ 0`. -/
theorem qcEigenvectorTwo_eq_neg_sin_cos {c44 R3 K2 : ℝ} (hR3 : R3 ≠ 0) :
    qcEigenvectorTwo c44 R3 K2 =
      fun i ↦ if i = 0 then -Real.sin (qcAngle c44 R3 K2) else Real.cos (qcAngle c44 R3 K2) :=
  qcEigenvectorTwo_eq_neg_sin_cos_of_ne_or_lt (Or.inl hR3)

/-- First eigenvector equation `C *ᵥ q₁ = a₁ • q₁` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcConstitutiveMatrix_mulVec_eigenvectorOne {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcConstitutiveMatrix c44 R3 K2 *ᵥ qcEigenvectorOne c44 R3 K2 =
      qcEigenvaluePos c44 R3 K2 • qcEigenvectorOne c44 R3 K2 := by
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos_of_ne_or_lt h
  have hmul := qcEigenvaluePos_sub_c44_mul c44 R3 K2
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply,
      qcEigenvectorOne_apply]
    field_simp [hn.ne']
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply,
      qcEigenvectorOne_apply]
    field_simp [hn.ne']
    linarith [show R3 ^ 2 = R3 * R3 by ring]

/-- Second eigenvector equation `C *ᵥ q₂ = a₂ • q₂` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcConstitutiveMatrix_mulVec_eigenvectorTwo {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcConstitutiveMatrix c44 R3 K2 *ᵥ qcEigenvectorTwo c44 R3 K2 =
      qcEigenvalueNeg c44 R3 K2 • qcEigenvectorTwo c44 R3 K2 := by
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos_of_ne_or_lt h
  have hmul := c44_sub_qcEigenvalueNeg_mul c44 R3 K2
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply,
      qcEigenvectorTwo_apply, sqrt_K2_sub_qcEigenvalueNeg_sq_add_sq]
    field_simp [hn.ne']
    linarith [show R3 ^ 2 = R3 * R3 by ring]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply,
      qcEigenvectorTwo_apply, sqrt_K2_sub_qcEigenvalueNeg_sq_add_sq]
    field_simp [hn.ne']
    ring

/-- Normalization `q₁ ⬝ᵥ q₁ = 1` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcEigenvectorOne_dotProduct_self {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcEigenvectorOne c44 R3 K2 ⬝ᵥ qcEigenvectorOne c44 R3 K2 = 1 := by
  have hn : qcEigenvectorNorm c44 R3 K2 ≠ 0 := (qcEigenvectorNorm_pos_of_ne_or_lt h).ne'
  rw [dotProduct, Fin.sum_univ_two]
  simp only [qcEigenvectorOne_apply, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  have hsq := qcEigenvectorNorm_sq c44 R3 K2
  field_simp [hn]; linarith

/-- Normalization `q₂ ⬝ᵥ q₂ = 1` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcEigenvectorTwo_dotProduct_self {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcEigenvectorTwo c44 R3 K2 ⬝ᵥ qcEigenvectorTwo c44 R3 K2 = 1 := by
  have hn : qcEigenvectorNorm c44 R3 K2 ≠ 0 := (qcEigenvectorNorm_pos_of_ne_or_lt h).ne'
  rw [dotProduct, Fin.sum_univ_two]
  simp only [qcEigenvectorTwo_eq_div_qcEigenvectorNorm, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false]
  have hsq := qcEigenvectorNorm_sq c44 R3 K2
  field_simp [hn]; linarith

/-- Orthogonality `q₁ ⬝ᵥ q₂ = 0` when `R3 ≠ 0 ∨ c44 < K2`. -/
theorem qcEigenvectorOne_dotProduct_qcEigenvectorTwo {c44 R3 K2 : ℝ} (h : R3 ≠ 0 ∨ c44 < K2) :
    qcEigenvectorOne c44 R3 K2 ⬝ᵥ qcEigenvectorTwo c44 R3 K2 = 0 := by
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos_of_ne_or_lt h
  rw [dotProduct, Fin.sum_univ_two]
  simp only [qcEigenvectorOne_apply, qcEigenvectorTwo_eq_div_qcEigenvectorNorm,
    Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  calc
    R3 / qcEigenvectorNorm c44 R3 K2 *
          (-(qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2) +
        (qcEigenvaluePos c44 R3 K2 - c44) / qcEigenvectorNorm c44 R3 K2 *
          (R3 / qcEigenvectorNorm c44 R3 K2)
        = (R3 * -(qcEigenvaluePos c44 R3 K2 - c44) +
            (qcEigenvaluePos c44 R3 K2 - c44) * R3) /
            qcEigenvectorNorm c44 R3 K2 ^ 2 := by ring
    _ = 0 := (div_eq_iff (pow_ne_zero 2 hn.ne')).mpr (by ring)

end EigenvectorsAndRotation

end Papers.arxiv_2511_13354
