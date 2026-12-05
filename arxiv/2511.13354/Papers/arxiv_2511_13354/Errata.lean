module

public import Papers.arxiv_2511_13354.FreeFieldWaves
public import Papers.arxiv_2511_13354.FundamentalSolution

/-!
# Source Statement Discrepancies, Counterexamples, and Repaired Statements (`arXiv:2511.13354`)

Counterexamples (on genuine carriers satisfying every standing and local assumption of the paper)
and repaired statements for the four mathematical statement discrepancies in
`RMD_QCs.tex` (Tsviatko V. Rangelov, George D. Manolis, and
Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"*,
`arXiv:2511.13354`, CC0 1.0):

1. **Eigenvector sign reversal in `\eqref{eq73}` (lines 142–148)**:
   Prints `q₁ ∝ (R_3, c_{44} - a_1)` (`Papers.arxiv_2511_13354.printedEigenvectorOne`) and
   `q₂ ∝ (K_2 - a_2, R_3)` (`Papers.arxiv_2511_13354.printedEigenvectorTwo`), whereas
   `C q_i = a_i q_i` and
   `Q(ψ)` require `q₁ ∝ (R_3, a_1 - c_{44})` (`Papers.arxiv_2511_13354.qcEigenvectorOne`) and
   `q₂ ∝ (a_2 - K_2, R_3)` (`Papers.arxiv_2511_13354.qcEigenvectorTwo`).
2. **Sign reversal in decoupled fundamental matrix derivatives `\eqref{eq13-2}` (lines 236–243)**:
   Prints the opposite sign on all four entries of `h_{,j}`
   (`Papers.arxiv_2511_13354.printedDecoupledDerivEntry`) relative to differentiating
   `\eqref{eq12-1}` via
   `K_0'(z) = -K_1(z)` and `∂_j(-i k r) = -i k r_j / r`.
3. **Omitted `ω` factor and eigenvalue ordering / angle in Remark `\ref{rem1}` (lines 270–287)**:
   At `R_3 = 0`, line 272 omits `ω` from `k₁, k₂`
   (`Papers.arxiv_2511_13354.printedRemarkOneWaveNumber`), and
   `a₁ = c44, a₂ = K2, ψ = 0` disagrees with `\eqref{eq71}` and `qcAngle c44 0 K2 = π / 2` when
   `c44 < K2`.
4. **Boundary axis-label typo `$Ox_2$` in Section `\ref{sec4-2}` (line 344)**:
   States that `\eqref{eq18-1}`–`\eqref{eq18-2}` have zero traction on `Ox₂` (`{x | x₀ = 0}`,
   normal `Elasticity.planarBasis 0`), whereas both phonon and phason tractions vanish along `Ox₁`
   (`{x | x₁ = 0}`, normal `Elasticity.planarBasis 1`) and are nonzero at `0` on `Ox₂`.

## Main declarations

- `Papers.arxiv_2511_13354.printedEigenvectorOne`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo`,
  `Papers.arxiv_2511_13354.printedEigenvectorOne_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorOne_witness_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo_witness_not_eigenvector`,
  `Papers.arxiv_2511_13354.repaired_eigenvectors_eq`: Discrepancy 1 counterexamples and repair
  (`\eqref{eq73}`).
- `Papers.arxiv_2511_13354.printedDecoupledDerivEntry`,
  `Papers.arxiv_2511_13354.printedDecoupledDerivEntry_eq_neg_planarPartial`,
  `Papers.arxiv_2511_13354.printedDecoupledDeriv_witness_ne`,
  `Papers.arxiv_2511_13354.repaired_decoupled_deriv_eq`:
  Discrepancy 2 counterexample and repair (`\eqref{eq13-2}`).
- `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber`,
  `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_ne`,
  `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_pde_ne_zero`,
  `Papers.arxiv_2511_13354.remarkOne_eigenvalue_angle_witness_ne`,
  `Papers.arxiv_2511_13354.repaired_remarkOne_waveNumber`,
  `Papers.arxiv_2511_13354.repaired_remarkOne_diagonalization`: Discrepancy 3 counterexamples and
  repairs (Remark `\ref{rem1}`).
- `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_ne_zero`,
  `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_ne_zero`,
  `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_witness_ne_zero`,
  `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_witness_ne_zero`,
  `Papers.arxiv_2511_13354.repaired_freeField_traction_free_Ox1`: Discrepancy 4 counterexamples
  and repair (Section `\ref{sec4-2}`).

## Source correspondence

Corresponds to `RMD_QCs.tex`:
- `\label{eq73}` (lines 142–148): `Papers.arxiv_2511_13354.printedEigenvectorOne`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo`,
  `Papers.arxiv_2511_13354.printedEigenvectorOne_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorOne_witness_not_eigenvector`,
  `Papers.arxiv_2511_13354.printedEigenvectorTwo_witness_not_eigenvector`,
  `Papers.arxiv_2511_13354.repaired_eigenvectors_eq`
- `\label{eq13-2}` (lines 236–243): `Papers.arxiv_2511_13354.printedDecoupledDerivEntry`,
  `Papers.arxiv_2511_13354.printedDecoupledDerivEntry_eq_neg_planarPartial`,
  `Papers.arxiv_2511_13354.printedDecoupledDeriv_witness_ne`,
  `Papers.arxiv_2511_13354.repaired_decoupled_deriv_eq`
- `\label{rem1}` (lines 270–287): `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber`,
  `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_ne`,
  `Papers.arxiv_2511_13354.printedRemarkOneWaveNumber_witness_pde_ne_zero`,
  `Papers.arxiv_2511_13354.remarkOne_eigenvalue_angle_witness_ne`,
  `Papers.arxiv_2511_13354.repaired_remarkOne_waveNumber`,
  `Papers.arxiv_2511_13354.repaired_remarkOne_diagonalization`
- `\label{sec4-2}` (line 344): `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_ne_zero`,
  `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_ne_zero`,
  `Papers.arxiv_2511_13354.fastShearFreeField_Ox2_traction_witness_ne_zero`,
  `Papers.arxiv_2511_13354.slowShearFreeField_Ox2_traction_witness_ne_zero`,
  `Papers.arxiv_2511_13354.repaired_freeField_traction_free_Ox1`

## Formalization Notes

Documents the four mathematical statement discrepancies in `arXiv:2511.13354`
`RMD_QCs.tex` (`arXiv:2511.13354`, CC0 1.0) with machine-checked counterexamples and repaired
statements.
-/

public section

namespace Papers.arxiv_2511_13354

open Matrix

/-! ### 1. Eigenvector Sign Reversal in `\eqref{eq73}` (Lines 142–148) -/

section EigenvectorErrata

/-- Printed first trial vector proportional to `(R_3, c_{44} - a_1)`, normalized by
`qcEigenvectorNorm c44 R3 K2 = √((c_{44} - a_1)² + R_3²)`. -/
noncomputable def printedEigenvectorOne (c44 R3 K2 : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
    else (c44 - qcEigenvaluePos c44 R3 K2) / qcEigenvectorNorm c44 R3 K2

/-- Definitional unfolding of `printedEigenvectorOne`. -/
lemma printedEigenvectorOne_def (c44 R3 K2 : ℝ) :
    printedEigenvectorOne c44 R3 K2 = fun i ↦
      if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
      else (c44 - qcEigenvaluePos c44 R3 K2) / qcEigenvectorNorm c44 R3 K2 := by rfl

/-- Coordinate evaluation of `printedEigenvectorOne`. -/
@[simp, grind =] lemma printedEigenvectorOne_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    printedEigenvectorOne c44 R3 K2 i =
      if i = 0 then R3 / qcEigenvectorNorm c44 R3 K2
      else (c44 - qcEigenvaluePos c44 R3 K2) / qcEigenvectorNorm c44 R3 K2 := by rfl

/-- Printed second trial vector proportional to `(K_2 - a_2, R_3)`, normalized by
`√((K_2 - a_2)² + R_3²)`. -/
noncomputable def printedEigenvectorTwo (c44 R3 K2 : ℝ) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then
      (K2 - qcEigenvalueNeg c44 R3 K2) /
        Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
    else
      R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)

/-- Definitional unfolding of `printedEigenvectorTwo`. -/
lemma printedEigenvectorTwo_def (c44 R3 K2 : ℝ) :
    printedEigenvectorTwo c44 R3 K2 = fun i ↦
      if i = 0 then
        (K2 - qcEigenvalueNeg c44 R3 K2) /
          Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
      else
        R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2) := by rfl

/-- Coordinate evaluation of `printedEigenvectorTwo`. -/
@[simp, grind =] lemma printedEigenvectorTwo_apply (c44 R3 K2 : ℝ) (i : Fin 2) :
    printedEigenvectorTwo c44 R3 K2 i =
      if i = 0 then
        (K2 - qcEigenvalueNeg c44 R3 K2) /
          Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2)
      else
        R3 / Real.sqrt ((K2 - qcEigenvalueNeg c44 R3 K2) ^ 2 + R3 ^ 2) := by rfl

/-- Under `IsWellPosedQC c44 R3 K2`, `printedEigenvectorOne c44 R3 K2` fails to be an
`a₁`-eigenvector of `qcConstitutiveMatrix c44 R3 K2`. -/
theorem printedEigenvectorOne_not_eigenvector {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    qcConstitutiveMatrix c44 R3 K2 *ᵥ printedEigenvectorOne c44 R3 K2 ≠
      qcEigenvaluePos c44 R3 K2 • printedEigenvectorOne c44 R3 K2 := by
  intro heq
  have hR3 : R3 ≠ 0 := ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne'
  have hn : qcEigenvectorNorm c44 R3 K2 ≠ 0 := (qcEigenvectorNorm_pos hR3).ne'
  have h0 := congr_fun heq 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ite_true, Fin.reduceEq,
    ite_false, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply,
    printedEigenvectorOne_apply] at h0
  have hzero : 2 * (qcEigenvaluePos c44 R3 K2 - c44) = 0 := by
    field_simp [hn] at h0
    linarith
  have hpos : 0 < 2 * (qcEigenvaluePos c44 R3 K2 - c44) :=
    mul_pos two_pos (qcEigenvaluePos_sub_c44_pos hR3)
  linarith

/-- Under `IsWellPosedQC c44 R3 K2`, `printedEigenvectorTwo c44 R3 K2` fails to be an
`a₂`-eigenvector of `qcConstitutiveMatrix c44 R3 K2`. -/
theorem printedEigenvectorTwo_not_eigenvector {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    qcConstitutiveMatrix c44 R3 K2 *ᵥ printedEigenvectorTwo c44 R3 K2 ≠
      qcEigenvalueNeg c44 R3 K2 • printedEigenvectorTwo c44 R3 K2 := by
  intro heq
  have hR3 : R3 ≠ 0 := ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne'
  have hn : qcEigenvectorNorm c44 R3 K2 ≠ 0 := (qcEigenvectorNorm_pos hR3).ne'
  have h1 := congr_fun heq 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Fin.reduceEq, ite_false,
    ite_true, Pi.smul_apply, smul_eq_mul, qcConstitutiveMatrix_apply, printedEigenvectorTwo_apply,
    sqrt_K2_sub_qcEigenvalueNeg_sq_add_sq] at h1
  have hzero : 2 * (K2 - qcEigenvalueNeg c44 R3 K2) = 0 := by
    field_simp [hn] at h1
    linarith
  have hdiff : 0 < K2 - qcEigenvalueNeg c44 R3 K2 := by
    rw [← qcEigenvaluePos_sub_c44_eq c44 R3 K2]
    exact qcEigenvaluePos_sub_c44_pos hR3
  have hpos : 0 < 2 * (K2 - qcEigenvalueNeg c44 R3 K2) := mul_pos two_pos hdiff
  linarith

/-- Concrete `(4, 1, 3)` counterexample showing `IsWellPosedQC 4 1 3` holds while
`printedEigenvectorOne 4 1 3` is not an `a₁`-eigenvector of `qcConstitutiveMatrix 4 1 3`. -/
theorem printedEigenvectorOne_witness_not_eigenvector :
    IsWellPosedQC 4 1 3 ∧
      qcConstitutiveMatrix 4 1 3 *ᵥ printedEigenvectorOne 4 1 3 ≠
        qcEigenvaluePos 4 1 3 • printedEigenvectorOne 4 1 3 :=
  ⟨isWellPosedQC_witness, printedEigenvectorOne_not_eigenvector isWellPosedQC_witness⟩

/-- Concrete `(4, 1, 3)` counterexample showing `IsWellPosedQC 4 1 3` holds while
`printedEigenvectorTwo 4 1 3` is not an `a₂`-eigenvector of `qcConstitutiveMatrix 4 1 3`. -/
theorem printedEigenvectorTwo_witness_not_eigenvector :
    IsWellPosedQC 4 1 3 ∧
      qcConstitutiveMatrix 4 1 3 *ᵥ printedEigenvectorTwo 4 1 3 ≠
        qcEigenvalueNeg 4 1 3 • printedEigenvectorTwo 4 1 3 :=
  ⟨isWellPosedQC_witness, printedEigenvectorTwo_not_eigenvector isWellPosedQC_witness⟩

/-- Repaired eigenvector and diagonalization properties under `IsWellPosedQC c44 R3 K2`:
`qcEigenvectorOne` and `qcEigenvectorTwo` satisfy `C q_i = a_i q_i`, agree with
`(cos ψ, sin ψ)` and `(-sin ψ, cos ψ)`, and orthogonally diagonalize `C` via `Q(ψ)`. -/
theorem repaired_eigenvectors_eq {c44 R3 K2 : ℝ} (h : IsWellPosedQC c44 R3 K2) :
    qcConstitutiveMatrix c44 R3 K2 *ᵥ qcEigenvectorOne c44 R3 K2 =
        qcEigenvaluePos c44 R3 K2 • qcEigenvectorOne c44 R3 K2 ∧
      qcConstitutiveMatrix c44 R3 K2 *ᵥ qcEigenvectorTwo c44 R3 K2 =
        qcEigenvalueNeg c44 R3 K2 • qcEigenvectorTwo c44 R3 K2 ∧
      qcEigenvectorOne c44 R3 K2 =
        (fun i ↦ if i = 0 then Real.cos (qcAngle c44 R3 K2)
          else Real.sin (qcAngle c44 R3 K2)) ∧
      qcEigenvectorTwo c44 R3 K2 =
        (fun i ↦ if i = 0 then -Real.sin (qcAngle c44 R3 K2)
          else Real.cos (qcAngle c44 R3 K2)) ∧
      (qcRotationMatrix (qcAngle c44 R3 K2))ᵀ * qcConstitutiveMatrix c44 R3 K2 *
          qcRotationMatrix (qcAngle c44 R3 K2) =
        qcDiagMatrix (qcEigenvaluePos c44 R3 K2) (qcEigenvalueNeg c44 R3 K2) := by
  have hR3 : R3 ≠ 0 := ((isWellPosedQC_iff c44 R3 K2).mp h).2.2.1.ne'
  exact ⟨qcConstitutiveMatrix_mulVec_eigenvectorOne (Or.inl hR3),
   qcConstitutiveMatrix_mulVec_eigenvectorTwo (Or.inl hR3),
   qcEigenvectorOne_eq_cos_sin hR3,
   qcEigenvectorTwo_eq_neg_sin_cos hR3,
   qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul h⟩

end EigenvectorErrata

/-! ### 2. Sign Reversal in Decoupled Fundamental Matrix Derivatives `\eqref{eq13-2}` -/

section DecoupledDerivErrata

/-- Sign-reversed `(i, m)` entry of `h_{,j}` in slit-plane Macdonald `K_1` form, carrying the
opposite sign to differentiating `qcDecoupledFundMat`. -/
noncomputable def printedDecoupledDerivEntry (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i m j : Fin 2) : ℂ :=
  let a1 := qcEigenvaluePos c44 R3 K2
  let a2 := qcEigenvalueNeg c44 R3 K2
  let k1 := qcWaveNumber a1 rho omega
  let k2 := qcWaveNumber a2 rho omega
  let psi := qcAngle c44 R3 K2
  let dir := (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ)
  if i = 0 then
    if m = 0 then
      -(Complex.I * (k1 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
        Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
    else
      -(Complex.I * (k1 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
        Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
  else
    if m = 0 then
      (Complex.I * (k2 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
        Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
    else
      -(Complex.I * (k2 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
        Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))

/-- Definitional unfolding of `printedDecoupledDerivEntry`. -/
lemma printedDecoupledDerivEntry_def (c44 R3 K2 rho omega : ℝ)
    (x xi : EuclideanSpace ℝ (Fin 2)) (i m j : Fin 2) :
    printedDecoupledDerivEntry c44 R3 K2 rho omega x xi i m j =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let dir := (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ)
      if i = 0 then
        if m = 0 then
          -(Complex.I * (k1 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
            Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
        else
          -(Complex.I * (k1 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
            Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
      else
        if m = 0 then
          (Complex.I * (k2 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
            Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
        else
          -(Complex.I * (k2 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
            Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))) := by rfl

/-- Exact sign-reversal discrepancy identity: under `IsPosDefQC c44 R3 K2`, `0 < rho`,
`0 < omega`, and `x ≠ xi`, every entry `printedDecoupledDerivEntry` equals the negation of
`Elasticity.planarPartial j` of `qcDecoupledFundMat`. -/
theorem printedDecoupledDerivEntry_eq_neg_planarPartial {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (i m j : Fin 2) :
    printedDecoupledDerivEntry c44 R3 K2 rho omega x xi i m j =
      -Elasticity.planarPartial j (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i m) x := by
  have hmat := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i m)
    (planarPartial_qcDecoupledFundMat hpos hrho homega hx j)
  rw [Matrix.of_apply] at hmat
  rw [hmat, printedDecoupledDerivEntry_def]
  fin_cases i <;> fin_cases m <;> simp

private lemma besselKSlit_one_neg_I_mul_ne_zero {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    Complex.besselKSlit 1 (-Complex.I * (k : ℂ) * (r : ℂ)) ≠ 0 := by
  have hkr : 0 < k * r := mul_pos hk hr
  have hK := Complex.besselKSlit_one_neg_I_mul hkr
  rw [show (-Complex.I * ((k * r : ℝ) : ℂ)) = -Complex.I * (k : ℂ) * (r : ℂ) by
    push_cast; ring] at hK
  rw [hK]
  exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    two_ne_zero)) (Complex.hankelH1Int_ne_zero 1 hkr)

private lemma scaled_besselKSlit_term_ne_zero {k trig a r : ℝ} (hk : 0 < k) (htrig : trig ≠ 0)
    (ha : 0 < a) (hr : 0 < r) :
    Complex.I * (k : ℂ) * (trig : ℂ) / (2 * Real.pi * a : ℂ) * 1 *
      Complex.besselKSlit 1 (-Complex.I * (k : ℂ) * (r : ℂ)) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hk.ne')) (Complex.ofReal_ne_zero.mpr htrig))
    (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (Complex.ofReal_ne_zero.mpr ha.ne'))) one_ne_zero)
    (besselKSlit_one_neg_I_mul_ne_zero hk hr)

/-- Concrete `(4, 1, 3)` derivative counterexample: `(4, 1, 3)` is well-posed, `x = (1, 0) ≠ 0`,
and at `ρ = 1`, `ω = 1`, `ξ = 0`, `j = 0`, every entry `(i, m)` of `printedDecoupledDerivEntry`
differs from the actual partial derivative of `qcDecoupledFundMat`. -/
theorem printedDecoupledDeriv_witness_ne :
    IsWellPosedQC 4 1 3 ∧
      Elasticity.planarRealVecMk 1 0 ≠ 0 ∧
      ∀ i m : Fin 2,
        printedDecoupledDerivEntry 4 1 3 1 1 (Elasticity.planarRealVecMk 1 0) 0 i m 0 ≠
          Elasticity.planarPartial 0
            (fun z ↦ qcDecoupledFundMat 4 1 3 1 1 z 0 i m) (Elasticity.planarRealVecMk 1 0) := by
  let x := Elasticity.planarRealVecMk 1 0
  have hx : x ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [x, Elasticity.planarRealVecMk_zero_apply, PiLp.zero_apply, one_ne_zero] at hc
  refine ⟨isWellPosedQC_witness, hx, ?_⟩
  have hnorm : ‖x - 0‖ = 1 := by
    have hsq : ‖x - 0‖ ^ 2 = 1 := by
      rw [sub_zero]; dsimp only [x]; rw [Elasticity.norm_sq_planarRealVecMk]; norm_num
    nlinarith [norm_nonneg (x - 0)]
  have hdir : (((x 0 - (0 : EuclideanSpace ℝ (Fin 2)) 0) / ‖x - 0‖ : ℝ) : ℂ) = 1 := by
    rw [hnorm]; simp [x]
  have ha1 : 0 < qcEigenvaluePos 4 1 3 := qcEigenvaluePos_pos isWellPosedQC_witness.isPosDefQC
  have ha2 : 0 < qcEigenvalueNeg 4 1 3 := qcEigenvalueNeg_pos isWellPosedQC_witness.isPosDefQC
  have hk1 : 0 < qcWaveNumber (qcEigenvaluePos 4 1 3) 1 1 := qcWaveNumber_pos ha1 one_pos one_pos
  have hk2 : 0 < qcWaveNumber (qcEigenvalueNeg 4 1 3) 1 1 := qcWaveNumber_pos ha2 one_pos one_pos
  have hpsi : qcAngle 4 1 3 ∈ Set.Ioo 0 (Real.pi / 2) := qcAngle_witness_mem_Ioo
  have hcos : Real.cos (qcAngle 4 1 3) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1, Real.pi_pos], hpsi.2⟩).ne'
  have hsin : Real.sin (qcAngle 4 1 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hpsi.1 (hpsi.2.trans (by linarith [Real.pi_pos]))).ne'
  have hnorm_pos : 0 < ‖x - 0‖ := hnorm.symm ▸ zero_lt_one
  have hactual_ne : ∀ i m : Fin 2,
      Elasticity.planarPartial 0
        (fun z ↦ qcDecoupledFundMat 4 1 3 1 1 z 0 i m) x ≠ 0 := by
    have hmat := planarPartial_qcDecoupledFundMat isWellPosedQC_witness.isPosDefQC
      one_pos one_pos hx 0
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hmat
      dsimp only at hij; rw [Matrix.of_apply, Matrix.of_apply] at hij
      simp only [ite_true] at hij; rw [hij, hdir]
      exact scaled_besselKSlit_term_ne_zero hk1 hcos ha1 hnorm_pos
    · have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) hmat
      dsimp only at hij; rw [Matrix.of_apply, Matrix.of_apply] at hij
      simp only [ite_true, one_ne_zero, ite_false] at hij; rw [hij, hdir]
      exact scaled_besselKSlit_term_ne_zero hk1 hsin ha1 hnorm_pos
    · have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) hmat
      dsimp only at hij; rw [Matrix.of_apply, Matrix.of_apply] at hij
      simp only [one_ne_zero, ite_false, ite_true] at hij; rw [hij, hdir, neg_mul, neg_mul]
      exact neg_ne_zero.mpr (scaled_besselKSlit_term_ne_zero hk2 hsin ha2 hnorm_pos)
    · have hij := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) hmat
      dsimp only at hij; rw [Matrix.of_apply, Matrix.of_apply] at hij
      simp only [one_ne_zero, ite_false] at hij; rw [hij, hdir]
      exact scaled_besselKSlit_term_ne_zero hk2 hcos ha2 hnorm_pos
  intro i m heq
  rw [printedDecoupledDerivEntry_eq_neg_planarPartial isWellPosedQC_witness.isPosDefQC
    one_pos one_pos hx i m 0] at heq
  have h2 : (2 : ℂ) * Elasticity.planarPartial 0
      (fun z ↦ qcDecoupledFundMat 4 1 3 1 1 z 0 i m) x = 0 := by
    linear_combination -heq
  exact hactual_ne i m ((mul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- Repaired first partial derivatives of `qcDecoupledFundMat` and `qcFundSol` under
`IsPosDefQC c44 R3 K2`, `0 < rho`, `0 < omega`, and `x ≠ xi`. -/
theorem repaired_decoupled_deriv_eq {c44 R3 K2 rho omega : ℝ}
    (hpos : IsPosDefQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) (j : Fin 2) :
    Matrix.of (fun i m ↦ Elasticity.planarPartial j
        (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i m) x) =
      (let a1 := qcEigenvaluePos c44 R3 K2
      let a2 := qcEigenvalueNeg c44 R3 K2
      let k1 := qcWaveNumber a1 rho omega
      let k2 := qcWaveNumber a2 rho omega
      let psi := qcAngle c44 R3 K2
      let dir := (((x j - xi j) / ‖x - xi‖ : ℝ) : ℂ)
      Matrix.of fun i m ↦
        if i = 0 then
          if m = 0 then
            (Complex.I * (k1 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
          else
            (Complex.I * (k1 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a1 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k1 : ℂ) * (‖x - xi‖ : ℂ))
        else
          if m = 0 then
            -(Complex.I * (k2 : ℂ) * (Real.sin psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))
          else
            (Complex.I * (k2 : ℂ) * (Real.cos psi : ℂ) / (2 * Real.pi * a2 : ℂ)) * dir *
              Complex.besselKSlit 1 (-Complex.I * (k2 : ℂ) * (‖x - xi‖ : ℂ))) ∧
      Matrix.of (fun i l ↦ Elasticity.planarPartial j
          (fun z ↦ qcFundSol c44 R3 K2 rho omega z xi i l) x) =
        qcRotationMatrixC (qcAngle c44 R3 K2) *
          Matrix.of (fun i l ↦ Elasticity.planarPartial j
            (fun z ↦ qcDecoupledFundMat c44 R3 K2 rho omega z xi i l) x) :=
  ⟨planarPartial_qcDecoupledFundMat hpos hrho homega hx j,
   planarPartial_qcFundSol hpos hrho homega hx j⟩

end DecoupledDerivErrata

/-! ### 3. Remark `\ref{rem1}` (`R_3 = 0`): Omitted `ω` and Eigenvalue Ordering (`c44 < K2`) -/

section RemarkOneErrata

/-- Omitted-`ω` wave number expression `√(ρ / a)` for decoupled mode modulus `a` and density `ρ`,
missing the angular frequency factor `ω`. -/
noncomputable def printedRemarkOneWaveNumber (a rho : ℝ) : ℝ :=
  Real.sqrt (rho / a)

/-- Definitional unfolding of `printedRemarkOneWaveNumber`. -/
lemma printedRemarkOneWaveNumber_def (a rho : ℝ) :
    printedRemarkOneWaveNumber a rho = Real.sqrt (rho / a) := by rfl

/-- Zero density gives zero for `printedRemarkOneWaveNumber`. -/
@[simp, grind =] lemma printedRemarkOneWaveNumber_zero_density (a : ℝ) :
    printedRemarkOneWaveNumber a 0 = 0 := by
  simp [printedRemarkOneWaveNumber_def]

/-- Counterexample on `(c44, R3, K2) = (4, 0, 3)`, `ρ = 1`, `ω = 2`: `IsPosDefQC 4 0 3` holds,
yet the printed wavenumbers without `ω` disagree with `qcWaveNumber 4 1 2` and
`qcWaveNumber 3 1 2`. -/
theorem printedRemarkOneWaveNumber_witness_ne :
    IsPosDefQC 4 0 3 ∧
      printedRemarkOneWaveNumber 4 1 ≠ qcWaveNumber 4 1 2 ∧
      printedRemarkOneWaveNumber 3 1 ≠ qcWaveNumber 3 1 2 := by
  refine ⟨by rw [isPosDefQC_def]; norm_num, ?_, ?_⟩
  · rw [printedRemarkOneWaveNumber_def, qcWaveNumber_def]
    have hpos : 0 < Real.sqrt (1 / 4) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  · rw [printedRemarkOneWaveNumber_def, qcWaveNumber_def]
    have hpos : 0 < Real.sqrt (1 / 3) := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Concrete PDE failure on `(c44, R3, K2) = (4, 0, 3)`, `ρ = 1`, `ω = 2`: substituting
`printedRemarkOneWaveNumber 4 1 = √(1 / 4)` into the scalar fundamental solution yields a nonzero
residual for `[4 Δ + ρ ω²] p` at `x = (1, 0) ≠ 0`. -/
theorem printedRemarkOneWaveNumber_witness_pde_ne_zero :
    let x := Elasticity.planarRealVecMk 1 0
    let p_wrong : EuclideanSpace ℝ (Fin 2) → ℂ := fun z ↦
      (1 / (4 : ℂ)) * TemperedDistribution.helmholtzFundSol2DScaled
        (printedRemarkOneWaveNumber 4 1) 0 z
    x ≠ 0 ∧
      (4 : ℂ) * Elasticity.planarScalarLaplacian p_wrong x +
        ((1 * 2 ^ 2 : ℝ) : ℂ) * p_wrong x ≠ 0 := by
  intro x p_wrong
  have hx : x ≠ 0 := by
    intro h0
    have hc := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp only [x, Elasticity.planarRealVecMk_zero_apply, PiLp.zero_apply, one_ne_zero] at hc
  have hk_eq : printedRemarkOneWaveNumber 4 1 = qcWaveNumber 4 1 1 := by
    rw [printedRemarkOneWaveNumber_def, qcWaveNumber_def, mul_one]
  have hp_eq : p_wrong = fun z ↦ qcScalarFundSol 4 1 1 1 z 0 := by
    ext z
    dsimp only [p_wrong]
    rw [qcScalarFundSol_def, hk_eq]
    norm_num
  have hpde :
      (4 : ℂ) * Elasticity.planarScalarLaplacian (fun z ↦ qcScalarFundSol 4 1 1 1 z 0) x +
        ((1 * 1 ^ 2 : ℝ) : ℂ) * qcScalarFundSol 4 1 1 1 x 0 = 0 := by
    simpa using helmholtz_qcScalarFundSol_eq_zero (by norm_num : (0 : ℝ) < 4) one_pos one_pos 1 hx
  have hp_ne : qcScalarFundSol 4 1 1 1 x 0 ≠ 0 :=
    qcScalarFundSol_ne_zero (by norm_num : (0 : ℝ) < 4) one_pos one_pos one_ne_zero hx
  refine ⟨hx, ?_⟩
  rw [hp_eq]
  have hsplit :
      (4 : ℂ) * Elasticity.planarScalarLaplacian (fun z ↦ qcScalarFundSol 4 1 1 1 z 0) x +
          ((1 * 2 ^ 2 : ℝ) : ℂ) * qcScalarFundSol 4 1 1 1 x 0 =
        ((4 : ℂ) * Elasticity.planarScalarLaplacian (fun z ↦ qcScalarFundSol 4 1 1 1 z 0) x +
            ((1 * 1 ^ 2 : ℝ) : ℂ) * qcScalarFundSol 4 1 1 1 x 0) +
          (3 : ℂ) * qcScalarFundSol 4 1 1 1 x 0 := by
    push_cast
    ring
  rw [hsplit, hpde, zero_add]
  exact mul_ne_zero (by norm_num) hp_ne

/-- Counterexample on `(c44, R3, K2) = (1, 0, 4)` (`IsPosDefQC 1 0 4` with `c44 < K2`): the
ordered eigenvalues `a₁ ≥ a₂` satisfy `a₁ ≠ 1`, `a₂ ≠ 4`, `qcAngle 1 0 4 = π / 2 ≠ 0`, and
`Q(0)ᵀ C Q(0) ≠ diag(a₁, a₂)`. -/
theorem remarkOne_eigenvalue_angle_witness_ne :
    IsPosDefQC 1 0 4 ∧
      qcEigenvaluePos 1 0 4 ≠ 1 ∧
      qcEigenvalueNeg 1 0 4 ≠ 4 ∧
      qcAngle 1 0 4 ≠ 0 ∧
      qcAngle 1 0 4 = Real.pi / 2 ∧
      (qcRotationMatrix 0)ᵀ * qcConstitutiveMatrix 1 0 4 * qcRotationMatrix 0 ≠
        qcDiagMatrix (qcEigenvaluePos 1 0 4) (qcEigenvalueNeg 1 0 4) := by
  have hpos : IsPosDefQC 1 0 4 := by rw [isPosDefQC_def]; norm_num
  have ha1 : qcEigenvaluePos 1 0 4 = 4 := by rw [qcEigenvaluePos_zero_coupling]; norm_num
  have ha2 : qcEigenvalueNeg 1 0 4 = 1 := by rw [qcEigenvalueNeg_zero_coupling]; norm_num
  have hpsi : qcAngle 1 0 4 = Real.pi / 2 := qcAngle_zero_coupling (by norm_num : (1 : ℝ) < 4)
  refine ⟨hpos, by rw [ha1]; norm_num, by rw [ha2]; norm_num, by rw [hpsi]; positivity, hpsi, ?_⟩
  intro hdiag
  rw [qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul, ha1, ha2] at hdiag
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hdiag
  simp only [qcDiagMatrix_apply, ite_true] at h00
  norm_num at h00

/-- Repaired wave number and decoupled Helmholtz PDE statement at zero coupling (`R_3 = 0`): for
`0 < c44`, `0 < K2`, `0 < rho`, `0 < omega`, source charge `q`, and `x ≠ xi`, the decoupled wave
numbers satisfy `qcWaveNumber a rho omega = √(ρ / a) * ω` and `qcScalarFundSol` solves both
Helmholtz PDEs. -/
theorem repaired_remarkOne_waveNumber {c44 K2 rho omega : ℝ}
    (hc44 : 0 < c44) (hK2 : 0 < K2) (hrho : 0 < rho) (homega : 0 < omega)
    (q : ℂ) {x xi : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ xi) :
    qcWaveNumber c44 rho omega = Real.sqrt (rho / c44) * omega ∧
      qcWaveNumber K2 rho omega = Real.sqrt (rho / K2) * omega ∧
      ((c44 : ℂ) * Elasticity.planarScalarLaplacian
          (fun z ↦ qcScalarFundSol c44 rho omega q z xi) x +
        ((rho * omega ^ 2 : ℝ) : ℂ) * qcScalarFundSol c44 rho omega q x xi = 0) ∧
      ((K2 : ℂ) * Elasticity.planarScalarLaplacian
          (fun z ↦ qcScalarFundSol K2 rho omega q z xi) x +
        ((rho * omega ^ 2 : ℝ) : ℂ) * qcScalarFundSol K2 rho omega q x xi = 0) :=
  ⟨qcWaveNumber_def c44 rho omega,
   qcWaveNumber_def K2 rho omega,
   helmholtz_qcScalarFundSol_eq_zero hc44 hrho homega q hx,
   helmholtz_qcScalarFundSol_eq_zero hK2 hrho homega q hx⟩

/-- Repaired zero-coupling (`R_3 = 0`) diagonalization statement: `Q(0) = I₂` unconditionally
diagonalizes `C(c44, 0, K2)` to `diag(c44, K2)`, the ordered eigenvalues `(qcEigenvaluePos,
qcEigenvalueNeg)` equal `(c44, K2)` if and only if `K2 ≤ c44`, and when `c44 < K2` the ordered
pair is `(K2, c44)` diagonalized by `Q(π / 2)`. -/
theorem repaired_remarkOne_diagonalization (c44 K2 : ℝ) :
    ((qcRotationMatrix 0)ᵀ * qcConstitutiveMatrix c44 0 K2 * qcRotationMatrix 0 =
        qcDiagMatrix c44 K2) ∧
      ((qcEigenvaluePos c44 0 K2 = c44 ∧ qcEigenvalueNeg c44 0 K2 = K2) ↔ K2 ≤ c44) ∧
      (c44 < K2 →
        qcEigenvaluePos c44 0 K2 = K2 ∧
        qcEigenvalueNeg c44 0 K2 = c44 ∧
        qcAngle c44 0 K2 = Real.pi / 2 ∧
        (qcRotationMatrix (Real.pi / 2))ᵀ * qcConstitutiveMatrix c44 0 K2 *
            qcRotationMatrix (Real.pi / 2) =
          qcDiagMatrix (qcEigenvaluePos c44 0 K2) (qcEigenvalueNeg c44 0 K2)) := by
  refine ⟨qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul c44 K2, ?_, ?_⟩
  · constructor
    · rintro ⟨ha1, _⟩
      rw [qcEigenvaluePos_zero_coupling] at ha1
      exact max_eq_left_iff.mp ha1
    · intro hle
      rw [qcEigenvaluePos_zero_coupling, qcEigenvalueNeg_zero_coupling, max_eq_left hle,
        min_eq_right hle]
      exact ⟨rfl, rfl⟩
  · intro hlt
    refine ⟨?_, ?_, qcAngle_zero_coupling hlt, ?_⟩
    · rw [qcEigenvaluePos_zero_coupling, max_eq_right hlt.le]
    · rw [qcEigenvalueNeg_zero_coupling, min_eq_left hlt.le]
    · have hrot := qcRotationMatrix_qcAngle_zero_coupling_of_lt hlt
      rwa [qcAngle_zero_coupling hlt] at hrot

end RemarkOneErrata

/-! ### 4. Boundary Axis-Label Typo `$Ox_2$` in Section `\ref{sec4-2}` (Line 344) -/

section FreeFieldBoundaryErrata

private lemma normalDerivScalar_planarBasis_zero_const_mul_freeField (c : ℂ) (k phi : ℝ) :
    Elasticity.normalDerivScalar (Elasticity.planarBasis 0)
        (fun y ↦ c * freeFieldFactor k phi y) 0 =
      c * (2 * Complex.I * (k : ℂ) * (Real.cos phi : ℂ)) := by
  have hfun : freeFieldFactor k phi =
      fun y ↦ planeWaveFactor k phi y + planeWaveFactor k (-phi) y :=
    funext fun y ↦ freeFieldFactor_def k phi y
  rw [Elasticity.normalDerivScalar_const_mul, Elasticity.normalDerivScalar_def,
    ← Elasticity.planarPartial_def, hfun,
    Elasticity.planarPartial_add 0 (differentiableAt_planeWaveFactor k phi 0)
      (differentiableAt_planeWaveFactor k (-phi) 0),
    planarPartial_planeWaveFactor_zero, planarPartial_planeWaveFactor_zero,
    planeWaveFactor_zero_point, planeWaveFactor_zero_point, Real.cos_neg]
  ring

private lemma phononTraction_planarBasis_zero_freeField (c44 R3 k phi : ℝ) (A : ℂ)
    (zeta : Fin 2 → ℂ) :
    phononTraction c44 R3 (Elasticity.planarBasis 0)
        (fun y ↦ A * zeta 0 * freeFieldFactor k phi y)
        (fun y ↦ A * zeta 1 * freeFieldFactor k phi y) 0 =
      ((c44 : ℂ) * zeta 0 + (R3 : ℂ) * zeta 1) *
        (A * (2 * Complex.I * (k : ℂ) * (Real.cos phi : ℂ))) := by
  rw [phononTraction_eq_normalDerivScalar,
    normalDerivScalar_planarBasis_zero_const_mul_freeField,
    normalDerivScalar_planarBasis_zero_const_mul_freeField]
  ring

private lemma phasonTraction_planarBasis_zero_freeField (R3 K2 k phi : ℝ) (A : ℂ)
    (zeta : Fin 2 → ℂ) :
    phasonTraction R3 K2 (Elasticity.planarBasis 0)
        (fun y ↦ A * zeta 0 * freeFieldFactor k phi y)
        (fun y ↦ A * zeta 1 * freeFieldFactor k phi y) 0 =
      ((R3 : ℂ) * zeta 0 + (K2 : ℂ) * zeta 1) *
        (A * (2 * Complex.I * (k : ℂ) * (Real.cos phi : ℂ))) := by
  rw [phasonTraction_eq_normalDerivScalar,
    normalDerivScalar_planarBasis_zero_const_mul_freeField,
    normalDerivScalar_planarBasis_zero_const_mul_freeField]
  ring

private lemma wave_factor_origin_ne_zero {a rho omega phi : ℝ} (ha : 0 < a) (hrho : 0 < rho)
    (homega : 0 < omega) (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2)) (A : ℂ) (hA : A ≠ 0) :
    A * (2 * Complex.I * (qcWaveNumber a rho omega : ℂ) * (Real.cos phi : ℂ)) ≠ 0 := by
  have hk : (qcWaveNumber a rho omega : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (qcWaveNumber_pos ha hrho homega).ne'
  have hcos : (Real.cos phi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hphi.1, Real.pi_pos], hphi.2⟩).ne'
  exact mul_ne_zero hA (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) hk)
    hcos)

/-- Along the `Ox₂` axis (`{x | x₀ = 0}`, normal `Elasticity.planarBasis 0`), for every
`IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, `A₁ ≠ 0`, and `φ ∈ (0, π / 2)`, both the
phonon traction and the phason traction of `fastShearFreeField` are nonzero at `0`. -/
theorem fastShearFreeField_Ox2_traction_ne_zero {c44 R3 K2 rho omega : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {A1 : ℂ} (hA1 : A1 ≠ 0) {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2)) :
    phononTraction c44 R3 (Elasticity.planarBasis 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) 0 ≠ 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) 0 ≠ 0 := by
  have h0 : (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0) =
      fun y ↦ A1 * fastPolarization c44 R3 K2 0 *
        freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi y :=
    funext fun y ↦ fastShearFreeField_apply c44 R3 K2 rho omega A1 phi y 0
  have h1 : (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) =
      fun y ↦ A1 * fastPolarization c44 R3 K2 1 *
        freeFieldFactor (qcWaveNumber (qcEigenvaluePos c44 R3 K2) rho omega) phi y :=
    funext fun y ↦ fastShearFreeField_apply c44 R3 K2 rho omega A1 phi y 1
  have hpsi : qcAngle c44 R3 K2 ∈ Set.Ioo 0 (Real.pi / 2) := h.qcAngle_mem_Ioo
  have hcos_pos : 0 < Real.cos (qcAngle c44 R3 K2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hpsi.1, Real.pi_pos], hpsi.2⟩
  have hsin_pos : 0 < Real.sin (qcAngle c44 R3 K2) :=
    Real.sin_pos_of_pos_of_lt_pi hpsi.1 (hpsi.2.trans (by linarith [Real.pi_pos]))
  have hfac := wave_factor_origin_ne_zero (qcEigenvaluePos_pos h.isPosDefQC) hrho homega hphi
    A1 hA1
  obtain ⟨hc44, hK2, hR3_pos, _⟩ := (isWellPosedQC_iff c44 R3 K2).mp h
  rw [h0, h1, phononTraction_planarBasis_zero_freeField, phasonTraction_planarBasis_zero_freeField,
    fastPolarization_zero_apply, fastPolarization_one_apply]
  refine ⟨mul_ne_zero ?_ hfac, mul_ne_zero ?_ hfac⟩
  · norm_cast; exact (by nlinarith [hc44, hR3_pos] :
      c44 * Real.cos (qcAngle c44 R3 K2) + R3 * Real.sin (qcAngle c44 R3 K2) ≠ 0)
  · norm_cast; exact (by nlinarith [hK2, hR3_pos] :
      R3 * Real.cos (qcAngle c44 R3 K2) + K2 * Real.sin (qcAngle c44 R3 K2) ≠ 0)

/-- Along the `Ox₂` axis (`{x | x₀ = 0}`, normal `Elasticity.planarBasis 0`), for every
`IsWellPosedQC c44 R3 K2`, `0 < rho`, `0 < omega`, `A₂ ≠ 0`, and `φ ∈ (0, π / 2)`, both the
phonon traction and the phason traction of `slowShearFreeField` are nonzero at `0`. -/
theorem slowShearFreeField_Ox2_traction_ne_zero {c44 R3 K2 rho omega : ℝ}
    (h : IsWellPosedQC c44 R3 K2) (hrho : 0 < rho) (homega : 0 < omega)
    {A2 : ℂ} (hA2 : A2 ≠ 0) {phi : ℝ} (hphi : phi ∈ Set.Ioo 0 (Real.pi / 2)) :
    phononTraction c44 R3 (Elasticity.planarBasis 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) 0 ≠ 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) 0 ≠ 0 := by
  have h0 : (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0) =
      fun y ↦ A2 * slowPolarization c44 R3 K2 0 *
        freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi y :=
    funext fun y ↦ slowShearFreeField_apply c44 R3 K2 rho omega A2 phi y 0
  have h1 : (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) =
      fun y ↦ A2 * slowPolarization c44 R3 K2 1 *
        freeFieldFactor (qcWaveNumber (qcEigenvalueNeg c44 R3 K2) rho omega) phi y :=
    funext fun y ↦ slowShearFreeField_apply c44 R3 K2 rho omega A2 phi y 1
  obtain ⟨_, _, hR3_pos, _⟩ := (isWellPosedQC_iff c44 R3 K2).mp h
  have hR3 : R3 ≠ 0 := hR3_pos.ne'
  have hn : 0 < qcEigenvectorNorm c44 R3 K2 := qcEigenvectorNorm_pos hR3
  have ha2 : 0 < qcEigenvalueNeg c44 R3 K2 := qcEigenvalueNeg_pos h.isPosDefQC
  have hdiff : 0 < qcEigenvaluePos c44 R3 K2 - c44 := qcEigenvaluePos_sub_c44_pos hR3
  have hsum := qcEigenvaluePos_add_qcEigenvalueNeg c44 R3 K2
  have hcoup := qcEigenvaluePos_sub_c44_mul c44 R3 K2
  have hcos := cos_qcAngle (c44 := c44) (K2 := K2) (Or.inl hR3)
  have hsin := sin_qcAngle (c44 := c44) (K2 := K2) hR3
  have hfac := wave_factor_origin_ne_zero ha2 hrho homega hphi A2 hA2
  rw [h0, h1, phononTraction_planarBasis_zero_freeField, phasonTraction_planarBasis_zero_freeField,
    slowPolarization_zero_apply, slowPolarization_one_apply]
  refine ⟨mul_ne_zero ?_ hfac, mul_ne_zero ?_ hfac⟩
  · have hcoeff :
        c44 * (-Real.sin (qcAngle c44 R3 K2)) + R3 * Real.cos (qcAngle c44 R3 K2) =
          -((qcEigenvaluePos c44 R3 K2 - c44) * qcEigenvalueNeg c44 R3 K2) /
            qcEigenvectorNorm c44 R3 K2 := by
      rw [hsin, hcos]
      field_simp [hn.ne']
      linear_combination -hcoup + (qcEigenvaluePos c44 R3 K2 - c44) * hsum
    norm_cast
    rw [hcoeff]
    exact div_ne_zero (neg_ne_zero.mpr (mul_pos hdiff ha2).ne') hn.ne'
  · have hcoeff :
        R3 * (-Real.sin (qcAngle c44 R3 K2)) + K2 * Real.cos (qcAngle c44 R3 K2) =
          R3 * qcEigenvalueNeg c44 R3 K2 / qcEigenvectorNorm c44 R3 K2 := by
      rw [hsin, hcos]
      field_simp [hn.ne']
      linarith
    norm_cast
    rw [hcoeff]
    exact div_ne_zero (mul_pos hR3_pos ha2).ne' hn.ne'

/-- Concrete `(4, 1, 3)` counterexample showing `fastShearFreeField` at `ρ = 1`, `ω = 1`,
`A₁ = 1`, `φ = π / 4` has nonzero phonon and phason tractions at `0` along `Ox₂` (`x₀ = 0`). -/
theorem fastShearFreeField_Ox2_traction_witness_ne_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∧
      phononTraction 4 1 (Elasticity.planarBasis 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 1) 0 ≠ 0 ∧
      phasonTraction 1 3 (Elasticity.planarBasis 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 0)
        (fun y ↦ fastShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 1) 0 ≠ 0 := by
  have hphi : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne := fastShearFreeField_Ox2_traction_ne_zero isWellPosedQC_witness one_pos one_pos
    one_ne_zero hphi
  exact ⟨rfl, hne.1, hne.2⟩

/-- Concrete `(4, 1, 3)` counterexample showing `slowShearFreeField` at `ρ = 1`, `ω = 1`,
`A₂ = 1`, `φ = π / 4` has nonzero phonon and phason tractions at `0` along `Ox₂` (`x₀ = 0`). -/
theorem slowShearFreeField_Ox2_traction_witness_ne_zero :
    (0 : EuclideanSpace ℝ (Fin 2)) 0 = 0 ∧
      phononTraction 4 1 (Elasticity.planarBasis 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 1) 0 ≠ 0 ∧
      phasonTraction 1 3 (Elasticity.planarBasis 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 0)
        (fun y ↦ slowShearFreeField 4 1 3 1 1 1 (Real.pi / 4) y 1) 0 ≠ 0 := by
  have hphi : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hne := slowShearFreeField_Ox2_traction_ne_zero isWellPosedQC_witness one_pos one_pos
    one_ne_zero hphi
  exact ⟨rfl, hne.1, hne.2⟩

/-- Repaired boundary traction-free property along `Ox₁` (`{x | x₁ = 0}`, with unit normal
`Elasticity.planarBasis 1`): both `fastShearFreeField` and `slowShearFreeField` have vanishing
phonon and phason tractions identically along `Ox₁`. -/
theorem repaired_freeField_traction_free_Ox1 (c44 R3 K2 rho omega : ℝ) (A1 A2 : ℂ) (phi : ℝ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx1 : x 1 = 0) :
    phononTraction c44 R3 (Elasticity.planarBasis 1)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 0)
        (fun y ↦ fastShearFreeField c44 R3 K2 rho omega A1 phi y 1) x = 0 ∧
      phononTraction c44 R3 (Elasticity.planarBasis 1)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) x = 0 ∧
      phasonTraction R3 K2 (Elasticity.planarBasis 1)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 0)
        (fun y ↦ slowShearFreeField c44 R3 K2 rho omega A2 phi y 1) x = 0 :=
  ⟨phononTraction_fastShearFreeField_eq_zero c44 R3 K2 rho omega A1 phi hx1,
   phasonTraction_fastShearFreeField_eq_zero c44 R3 K2 rho omega A1 phi hx1,
   phononTraction_slowShearFreeField_eq_zero c44 R3 K2 rho omega A2 phi hx1,
   phasonTraction_slowShearFreeField_eq_zero c44 R3 K2 rho omega A2 phi hx1⟩

end FreeFieldBoundaryErrata

end Papers.arxiv_2511_13354
