module

public import Papers.arxiv_2511_13354.Constitutive.Core
public import Papers.arxiv_2511_13354.Constitutive.EquationsOfMotion

/-!
# Anti-Plane 1D Hexagonal Quasicrystal Constitutive Law, Kinematics, and Time-Harmonic System

Formalization of Section 2 (`\label{sec2}`, `\eqref{eq1}`–`\eqref{eq3}`) and the matrix-form
operator setup (`\eqref{eq4}`, `\eqref{eq7}`) of Tsviatko V. Rangelov, George D. Manolis, and
Petia S. Dineva, *"Half-plane Green\`s function for anti-plane elastic 1D hexagonal QCs"*
(`arXiv:2511.13354`, CC0 1.0):
1. The `2 × 2` symmetric phonon–phason constitutive matrix `C = [[c44, R3], [R3, K2]]`
   (`Papers.arxiv_2511_13354.qcConstitutiveMatrix`), complexified matrix
   `Papers.arxiv_2511_13354.qcConstitutiveMatrixC`,
   frequency–inertia matrix `Γ = ρ ω² I₂` (`Papers.arxiv_2511_13354.qcFrequencyMatrix`,
   `Papers.arxiv_2511_13354.qcFrequencyMatrixC`), positive-definiteness and well-posedness
   predicates
   (`Papers.arxiv_2511_13354.IsPosDefQC`, `Papers.arxiv_2511_13354.IsWellPosedQC`), exact trace
   and determinant formulas,
   positive definiteness, and invertibility;
2. Anti-plane phonon and phason strains (`Papers.arxiv_2511_13354.phononStrain`,
`Papers.arxiv_2511_13354.phasonStrain`),
   constitutive stresses (`Papers.arxiv_2511_13354.phononStress`,
   `Papers.arxiv_2511_13354.phasonStress`), normal boundary
   tractions (`Papers.arxiv_2511_13354.phononTraction`,
   `Papers.arxiv_2511_13354.phasonTraction`), directional
   normal-derivative identities, and sharp traction-free equivalence under positive definiteness;
3. The coupled time-harmonic quasicrystal Helmholtz operator
(`Papers.arxiv_2511_13354.qcHelmholtzOp`),
   `2 × 2` matrix Helmholtz operator (`Papers.arxiv_2511_13354.qcMatrixHelmholtzOp`), column
   equivalence,
   time-domain dynamic stress-divergence equivalence (`\eqref{eq2a}` ↔ `\eqref{eq3}`), and a
   concrete well-posed material witness.

## Main declarations

- `Papers.arxiv_2511_13354.qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC`,
  `Papers.arxiv_2511_13354.qcFrequencyMatrix`, `Papers.arxiv_2511_13354.qcFrequencyMatrixC`,
  `Papers.arxiv_2511_13354.IsPosDefQC`, `Papers.arxiv_2511_13354.IsWellPosedQC`,
  `Papers.arxiv_2511_13354.posDef_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.isUnit_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC_mulVec_eq_zero_iff`: `2 × 2` constitutive and
  frequency
  matrices, positivity/well-posedness predicates, positive definiteness, and invertibility.
- `Papers.arxiv_2511_13354.phononStrain`, `Papers.arxiv_2511_13354.phasonStrain`,
  `Papers.arxiv_2511_13354.phononStress`,
  `Papers.arxiv_2511_13354.phasonStress`, `Papers.arxiv_2511_13354.phononTraction`,
  `Papers.arxiv_2511_13354.phasonTraction`,
  `Papers.arxiv_2511_13354.phononTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phasonTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phononTraction_eq_zero_and_phasonTraction_eq_zero_iff`: anti-plane
  kinematics,
  constitutive stresses, normal tractions, and normal-derivative equivalence.
- `Papers.arxiv_2511_13354.qcHelmholtzOp`, `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp`,
  `Papers.arxiv_2511_13354.timeHarmonic_equilibrium_iff_qcHelmholtzOp_eq_zero`,
  `Papers.arxiv_2511_13354.isWellPosedQC_witness`: coupled time-harmonic Helmholtz operators,
  matrix-column
  bridge, time-domain equilibrium bridge, and non-vacuity witness.

## Source correspondence

Corresponds to `RMD_QCs.tex` (Section 2,
lines 64–95, and matrix formulation in Section 3.1, lines 104–130):
- `\label{eq1}` (kinematics & constitutive law): `Papers.arxiv_2511_13354.phononStrain`,
  `Papers.arxiv_2511_13354.phasonStrain`, `Papers.arxiv_2511_13354.phononStress`,
  `Papers.arxiv_2511_13354.phasonStress`,
  `Papers.arxiv_2511_13354.phononStress_eq`, `Papers.arxiv_2511_13354.phasonStress_eq`
- `\label{eq2}` (well-posedness constraints & constitutive matrix):
  `Papers.arxiv_2511_13354.IsPosDefQC`,
  `Papers.arxiv_2511_13354.IsWellPosedQC`, `Papers.arxiv_2511_13354.IsWellPosedQC.isPosDefQC`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_isSymm`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrix_isHermitian`,
  `Papers.arxiv_2511_13354.det_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.trace_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.posDef_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.isUnit_qcConstitutiveMatrix`,
  `Papers.arxiv_2511_13354.qcConstitutiveMatrixC_mulVec_eq_zero_iff`
- `\label{eq2a}` (time-domain dynamic equilibrium):
  `Papers.arxiv_2511_13354.timeHarmonic_equilibrium_iff_qcHelmholtzOp_eq_zero`
- `\label{eq3}` (time-harmonic equations of motion) and tractions (line 93):
  `Papers.arxiv_2511_13354.qcHelmholtzOp`, `Papers.arxiv_2511_13354.phononTraction`,
  `Papers.arxiv_2511_13354.phasonTraction`,
  `Papers.arxiv_2511_13354.phononTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phasonTraction_eq_normalDerivScalar`,
  `Papers.arxiv_2511_13354.phononTraction_eq_zero_and_phasonTraction_eq_zero_iff`
- `\label{eq4}`, `\label{eq7}` (matrix-valued operator & frequency matrix):
  `Papers.arxiv_2511_13354.qcFrequencyMatrix`, `Papers.arxiv_2511_13354.qcFrequencyMatrixC`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp`,
  `Papers.arxiv_2511_13354.qcMatrixHelmholtzOp_col_eq_qcHelmholtzOp`

## Formalization Notes

Minor non-invalidating typographical notes in `RMD_QCs.tex`:
- Line 84: prints `\frac{\partial u_3}{\partial t^2}` and
  `\frac{\partial w_3}{\partial t^2}` without the numerator superscript `^2` for the second time
  derivatives `\frac{\partial^2 u_3}{\partial t^2}` and `\frac{\partial^2 w_3}{\partial t^2}`.
- Line 93: prints `\Delta = \frac{\partial}{\partial x_1} + \frac{\partial}{\partial x_2}`
  without the second-order superscripts for `\frac{\partial^2}{\partial x_1^2} +
  \frac{\partial^2}{\partial x_2^2}`.
- Line 104: refers to `Eqs. \eqref{eq5}` where the homogeneous system `\eqref{eq3}` (whose
  fundamental solution is defined by `\eqref{eq4}`) is meant.
All formalizations use the standard second time derivatives and 2D Laplacian required by
`\eqref{eq3}` and `\eqref{eq4}`.
-/
