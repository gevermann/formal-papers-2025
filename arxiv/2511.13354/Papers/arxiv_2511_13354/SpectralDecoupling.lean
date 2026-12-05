module

public import Papers.arxiv_2511_13354.SpectralDecoupling.Diagonalization
public import Papers.arxiv_2511_13354.SpectralDecoupling.RotationAndLimits
public import Papers.arxiv_2511_13354.SpectralDecoupling.DecouplingAndDispersion

/-!
# Spectral Diagonalization, Operator Decoupling, and Quasicrystal Wave Dispersion

Re-export module for the spectral diagonalization of the `2 × 2` symmetric phonon–phason
constitutive matrix `C` (`\eqref{eq71}`–`\eqref{eq72}`, Remark `\ref{rem1}`), operator decoupling
equivalence (`\eqref{eq8}`–`\eqref{eq9}`), and wave numbers and speeds (Section 3.1 and
Section 4.1) from Tsviatko V. Rangelov, George D. Manolis, and Petia S. Dineva, *"Half-plane
Green\`s function for anti-plane elastic 1D hexagonal QCs"* (`arXiv:2511.13354`, CC0 1.0):
1. Eigenvalues `a₁ ≥ a₂` (`Papers.arxiv_2511_13354.qcEigenvaluePos`,
   `Papers.arxiv_2511_13354.qcEigenvalueNeg`) and discriminant
   `Papers.arxiv_2511_13354.qcDiscriminant` (`\eqref{eq71}`), trace/determinant formulas, Vieta
   and characteristic polynomial identities, ordering, positivity under `IsPosDefQC`, and coupling
   factorizations `(a₁ - c44)(a₁ - K2) = R3²`
   (`Papers.arxiv_2511_13354.SpectralDecoupling.Diagonalization`);
2. Repaired unit eigenvectors `Papers.arxiv_2511_13354.qcEigenvectorOne` and
   `Papers.arxiv_2511_13354.qcEigenvectorTwo` (`\eqref{eq73}`), mixing angle
   `Papers.arxiv_2511_13354.qcAngle` (`ψ ∈ (0, π/2)`), orthogonal rotation matrix
   `Papers.arxiv_2511_13354.qcRotationMatrix` (`\eqref{eq72}`), complexification
   `Papers.arxiv_2511_13354.qcRotationMatrixC`, frequency-matrix invariance `Qᵀ Γ Q = Γ`,
   similarity diagonalization `Qᵀ C Q = diag(a₁, a₂)` under `IsWellPosedQC`, and the decoupled
   `R3 = 0` diagonalizations (Remark `\ref{rem1}`)
   (`Papers.arxiv_2511_13354.SpectralDecoupling.Diagonalization` and
   `Papers.arxiv_2511_13354.SpectralDecoupling.RotationAndLimits`);
3. Matrix operator decoupling equivalence between `qcMatrixHelmholtzOp` applied to `Q H`
   (`\eqref{eq8}`) and `Papers.arxiv_2511_13354.qcDecoupledHelmholtzOp` applied to `H`
   (`\eqref{eq9}`)
   (`Papers.arxiv_2511_13354.SpectralDecoupling.DecouplingAndDispersion`);
4. Mode wave numbers `Papers.arxiv_2511_13354.qcWaveNumber` and wave speeds
   `Papers.arxiv_2511_13354.qcWaveSpeed`, positivity, dispersion identities `a k² = ρ ω²`,
   fast/slow mode ordering `c₂ < c₁` and `k₁ < k₂`, and concrete witness instantiation at
   `(4, 1, 3)` (`Papers.arxiv_2511_13354.SpectralDecoupling.DecouplingAndDispersion`).

## Main declarations

- `Papers.arxiv_2511_13354.qcDiscriminant`, `Papers.arxiv_2511_13354.qcEigenvaluePos`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg`,
  `Papers.arxiv_2511_13354.qcDiscriminant_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvaluePos_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvaluePos_add_qcEigenvalueNeg`,
  `Papers.arxiv_2511_13354.qcEigenvaluePos_mul_qcEigenvalueNeg`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg_pos`:
  eigenvalues and spectral identities for `C`.
- `Papers.arxiv_2511_13354.qcEigenvectorNorm`, `Papers.arxiv_2511_13354.qcEigenvectorOne`,
  `Papers.arxiv_2511_13354.qcEigenvectorTwo`, `Papers.arxiv_2511_13354.qcAngle`,
  `Papers.arxiv_2511_13354.qcAngle_mem_Ioo`,
  `Papers.arxiv_2511_13354.cos_qcAngle`, `Papers.arxiv_2511_13354.sin_qcAngle`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_mulVec_eigenvectorOne`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_mulVec_eigenvectorTwo`: unit eigenvectors and
  mixing angle.
- `Papers.arxiv_2511_13354.qcRotationMatrix`, `Papers.arxiv_2511_13354.qcRotationMatrixC`,
  `Papers.arxiv_2511_13354.qcDiagMatrix`,
  `Papers.arxiv_2511_13354.qcDiagMatrixC`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_transpose_mul`,
  `Papers.arxiv_2511_13354.inv_qcRotationMatrix`,
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul`,
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul`: orthogonal
  rotation diagonalization and decoupled `R3 = 0` reductions.
- `Papers.arxiv_2511_13354.qcDecoupledHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC`,
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcMatrixHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff`: operator
  decoupling equivalence.
- `Papers.arxiv_2511_13354.qcWaveNumber`, `Papers.arxiv_2511_13354.qcWaveSpeed`,
  `Papers.arxiv_2511_13354.qcWaveNumber_pos`,
  `Papers.arxiv_2511_13354.mul_qcWaveNumber_sq`, `Papers.arxiv_2511_13354.qcWaveSpeed_pos`,
  `Papers.arxiv_2511_13354.qcWaveSpeed_lt_of_lt`,
  `Papers.arxiv_2511_13354.qcWaveNumber_lt_of_lt`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_witness_diagonalization`: dispersion relations and
  `(4, 1, 3)` witnesses.

## Source correspondence

Corresponds to `RMD_QCs.tex` (Section 3.1,
lines 131–187 and Remark `\ref{rem1}`, lines 270–287; Section 4.1, lines
315–338):
- `\label{eq71}` (eigenvalues): `Papers.arxiv_2511_13354.qcDiscriminant`,
  `Papers.arxiv_2511_13354.qcEigenvaluePos`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg`,
  `Papers.arxiv_2511_13354.qcDiscriminant_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvaluePos_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg_eq_trace_det`,
  `Papers.arxiv_2511_13354.qcEigenvalueNeg_pos`, `Papers.arxiv_2511_13354.qcEigenvaluePos_pos`
- `\label{eq73}` (repaired unit eigenvectors & angle `ψ`):
  `Papers.arxiv_2511_13354.qcEigenvectorNorm`,
  `Papers.arxiv_2511_13354.qcEigenvectorNorm_eq_printed`,
  `Papers.arxiv_2511_13354.qcEigenvectorOne`, `Papers.arxiv_2511_13354.qcEigenvectorTwo`,
  `Papers.arxiv_2511_13354.qcAngle`,
  `Papers.arxiv_2511_13354.qcAngle_mem_Ioo`, `Papers.arxiv_2511_13354.cos_qcAngle`,
  `Papers.arxiv_2511_13354.sin_qcAngle`,
  `Papers.arxiv_2511_13354.qcEigenvectorOne_eq_cos_sin`,
  `Papers.arxiv_2511_13354.qcEigenvectorTwo_eq_neg_sin_cos`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_mulVec_eigenvectorOne`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_mulVec_eigenvectorTwo`
- `\label{eq72}` & line 158 (orthogonal rotation & similarity diagonalization):
  `Papers.arxiv_2511_13354.qcRotationMatrix`, `Papers.arxiv_2511_13354.qcRotationMatrixC`,
  `Papers.arxiv_2511_13354.qcDiagMatrix`,
  `Papers.arxiv_2511_13354.qcDiagMatrixC`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_transpose_mul`,
  `Papers.arxiv_2511_13354.inv_qcRotationMatrix`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_transpose_mul_qcConstitutiveMatrix_mul`,
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcConstitutiveMatrixC_mul`
- `\label{eq8}`, line 168 (operator decoupling):
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcFrequencyMatrixC_mul`,
  `Papers.arxiv_2511_13354.qcDecoupledHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC`,
  `Papers.arxiv_2511_13354.qcRotationMatrixC_transpose_mul_qcMatrixHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_iff`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_mul_qcRotationMatrixC_eq_zero_iff`
- `\label{rem1}` (decoupled `R3 = 0` diagonalization, lines 270–276):
  `Papers.arxiv_2511_13354.qcRotationMatrix_zero_transpose_mul_qcConstitutiveMatrix_mul`,
  `Papers.arxiv_2511_13354.qcAngle_zero_coupling`,
  `Papers.arxiv_2511_13354.qcRotationMatrix_pi_div_two_transpose_mul_qcConstitutiveMatrix_mul`
- Lines 186, 320, 338 (wave numbers & wave speeds): `Papers.arxiv_2511_13354.qcWaveNumber`,
  `Papers.arxiv_2511_13354.qcWaveSpeed`, `Papers.arxiv_2511_13354.qcWaveNumber_pos`,
  `Papers.arxiv_2511_13354.qcWaveNumber_eq_sqrt_div`,
  `Papers.arxiv_2511_13354.mul_qcWaveNumber_sq`,
  `Papers.arxiv_2511_13354.qcWaveSpeed_pos`, `Papers.arxiv_2511_13354.qcWaveSpeed_lt_of_lt`,
  `Papers.arxiv_2511_13354.qcWaveNumber_lt_of_lt`,
  `Papers.arxiv_2511_13354.qcWaveSpeed_neg_lt_pos`,
  `Papers.arxiv_2511_13354.qcWaveNumber_pos_lt_neg`

## Formalization Notes

- Lines 144–147: prints `q₁ ∝ (R_3, c_{44} - a_1)` and
  `q₂ ∝ (K_2 - a_2, R_3)`, whereas the eigenvectors satisfying `C q_i = a_i q_i` and matching
  `Q = [[cos ψ, -sin ψ], [sin ψ, cos ψ]]` for `ψ ∈ (0, π/2)` (`R_3 > 0`) are
  `q₁ ∝ (R_3, a_1 - c_{44})` and `q₂ ∝ (a_2 - K_2, R_3) = (-(K_2 - a_2), R_3)`.
- Line 272 (Remark `\ref{rem1}`, `R_3 = 0`): prints the decoupled wave numbers
  `k_1 = √(ρ / c_{44})`, `k_2 = √(ρ / K_2)` without the angular frequency factor `ω` present in
  lines 186 and 320 (`k_i = √(ρ / a_i) ω`), and sets `a_1 = c_{44}, a_2 = K_2, ψ = 0, Q = I_2`
  (corresponding to `c_{44} ≥ K_2`; line 149's `\arccos` formula is indeterminate `0 / 0` at
  `R_3 = 0, c_{44} ≥ K_2`, with `ψ → 0` as `R_3 → 0⁺` for `c_{44} > K_2`, whereas Lean totalizes
  `qcAngle c44 0 K2 = π / 2` and no theorem invokes `qcAngle` at `R_3 = 0, K_2 ≤ c_{44}`; when
  `c_{44} < K_2`, the ordered eigenvalues from `\eqref{eq71}` satisfy `a_1 = K_2, a_2 = c_{44}`
  and `qcAngle c44 0 K2 = π / 2`, while `Q(0) = I_2` still diagonalizes `C` to `diag(c_{44}, K_2)`
  unconditionally at `R_3 = 0`).
-/
