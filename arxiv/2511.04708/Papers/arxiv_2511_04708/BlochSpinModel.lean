module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Battilotti, Rosapia Lauro Grotto,
   "Establishing a pre-logical setting in a quantum model of psycho-analytic theory",
   arXiv:2511.04708 (v1), https://arxiv.org/abs/2511.04708. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_04708/README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Spin-1/2 Bloch Sphere Model, Pauli Decomposition, Singlet State, and Commutators

Formalizes the quantum-mechanical spin-$1/2$ and Bloch-sphere model from Sections 3–4 and
Subsection 5.3 of Battilotti and Lauro Grotto (`arXiv:2511.04708v1`) on canonical carriers
(`TauCeti.pauli`, `Matrix.kronecker`, `Matrix.partialTraceRight`, `Matrix.partialTraceLeft`,
Mathlib's associative Lie bracket `⁅·, ·⁆`, `Matrix.vecMulVec`, and `Matrix.IsDensityMatrix`),
proved under standard Lean axioms:

1. **Basis, projectors, antiprojectors, and Pauli matrices** (Subsections 4.1–4.3): `ketUp`,
   `ketDown`, `projUp`, `projDown`, `antiProjDownUp`, `antiProjUpDown`, `spinObservable`,
   `pauliX`, `pauliY`, `pauliZ`, spectral/transition decompositions, and $\sigma_X$-switching.
2. **Hermitian Pauli decomposition** (Eq. (13)): `pauliComb`,
   `pauliComb_eq_linear_comb`, `pauliCoord_sub_pauliCoeffI`, `eq_pauliComb_of_isHermitian`,
   `isHermitian_iff_exists_pauliComb`, and `existsUnique_pauliComb_of_isHermitian`.
3. **Bloch sphere (Figure 1, `IMG_1054.jpeg`), Bloch-ball density matrices, and constants
   $\perp, 1$** (Subsection 3.2): cardinal states (`ketPlusX/MinusX/PlusY/MinusY`),
   `blochKet`, `blochVec`, `vecMulVec_blochKet_eq_blochProjUp`, `spinObservable_mulVec_blochKet`,
   `blochState`, `maximallyMixedState`, `isDensityMatrix_blochState_of_norm_le_one`,
   `isDensityMatrix_blochState_iff`, `existsUnique_blochState_of_isDensityMatrix`,
   `blochState_mul_self_eq_iff`, `blochState_eq_convex_comb`, `singletKet`, `singletDensity`,
   `isDensityMatrix_singletDensity`, `kronecker_self_mulVec_singletKet`,
   `kronecker_self_conj_singletDensity`, `partialTraceRight_singletDensity`,
   `partialTraceLeft_singletDensity`, and `KleinianPosition` with involution `dual`.
4. **Heisenberg–Schrödinger equivalence and Pauli commutators** (Section 4, Subsection 5.3):
   `expectation_conjTranspose_mul_mul`, `lie_pauliByAxis_eq`, `lie_spinHalfByAxis_eq`,
   `pauliByAxis_eigenvector_incompatibility`, and counterexamples
   `lie_pauliX_pauliY_ne_half_I_smul_pauliZ` / `lie_pauliX_pauliY_ne_neg_half_I_smul_pauliZ`
   addressing the Subsection 5.3 (`giuliarosa.tex`, line 562) normalization discrepancy
   ($[\sigma_i, \sigma_j] = \pm 2 i \sigma_k$ vs. $[S_i, S_j] = \pm \frac{i}{2}\sigma_k$ for
   $S_k = \frac{1}{2}\sigma_k$; see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2511_04708

open Complex Matrix
open scoped Kronecker ComplexOrder

section PauliAndBasis

private theorem ext_fin_two {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

private theorem ext_vec_two {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private theorem real_smul_eq_complex_smul (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    a • M = (a : ℂ) • M := by
  ext i j; simp [Complex.real_smul]

private theorem isHermitian_ofReal_smul (a : ℝ) {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.IsHermitian) : ((a : ℂ) • M).IsHermitian := by
  simp [Matrix.IsHermitian, hM.eq]

/-- Spin-up computational basis state $|\uparrow\rangle = (1, 0)^T \in \mathbb{C}^2$. -/
def ketUp : Fin 2 → ℂ := ![1, 0]
theorem ketUp_def : ketUp = ![1, 0] := by rfl
@[simp] theorem ketUp_zero : ketUp 0 = 1 := by rfl
@[simp] theorem ketUp_one : ketUp 1 = 0 := by rfl

/-- Spin-down computational basis state $|\downarrow\rangle = (0, 1)^T \in \mathbb{C}^2$. -/
def ketDown : Fin 2 → ℂ := ![0, 1]
theorem ketDown_def : ketDown = ![0, 1] := by rfl
@[simp] theorem ketDown_zero : ketDown 0 = 0 := by rfl
@[simp] theorem ketDown_one : ketDown 1 = 1 := by rfl

/-- Orthogonal projector $P_\uparrow = |\uparrow\rangle\langle\uparrow|$. -/
def projUp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketUp (star ketUp)
theorem projUp_eq_vecMulVec : projUp = Matrix.vecMulVec ketUp (star ketUp) := by rfl
@[simp] theorem projUp_apply_zero_zero : projUp 0 0 = 1 := by simp [projUp, Matrix.vecMulVec_apply]
@[simp] theorem projUp_apply_zero_one : projUp 0 1 = 0 := by simp [projUp, Matrix.vecMulVec_apply]
@[simp] theorem projUp_apply_one_zero : projUp 1 0 = 0 := by simp [projUp, Matrix.vecMulVec_apply]
@[simp] theorem projUp_apply_one_one : projUp 1 1 = 0 := by simp [projUp, Matrix.vecMulVec_apply]

/-- Orthogonal projector $P_\downarrow = |\downarrow\rangle\langle\downarrow|$. -/
def projDown : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketDown (star ketDown)
theorem projDown_eq_vecMulVec : projDown = Matrix.vecMulVec ketDown (star ketDown) := by rfl
@[simp] theorem projDown_apply_zero_zero : projDown 0 0 = 0 := by
  simp [projDown, Matrix.vecMulVec_apply]
@[simp] theorem projDown_apply_zero_one : projDown 0 1 = 0 := by
  simp [projDown, Matrix.vecMulVec_apply]
@[simp] theorem projDown_apply_one_zero : projDown 1 0 = 0 := by
  simp [projDown, Matrix.vecMulVec_apply]
@[simp] theorem projDown_apply_one_one : projDown 1 1 = 1 := by
  simp [projDown, Matrix.vecMulVec_apply]

/-- Transition antiprojector $Q_{\downarrow\uparrow} = |\downarrow\rangle\langle\uparrow|$. -/
def antiProjDownUp : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketDown (star ketUp)
theorem antiProjDownUp_def : antiProjDownUp = Matrix.vecMulVec ketDown (star ketUp) := by rfl
@[simp] theorem antiProjDownUp_apply_zero_zero : antiProjDownUp 0 0 = 0 := by
  simp [antiProjDownUp, Matrix.vecMulVec_apply]
@[simp] theorem antiProjDownUp_apply_zero_one : antiProjDownUp 0 1 = 0 := by
  simp [antiProjDownUp, Matrix.vecMulVec_apply]
@[simp] theorem antiProjDownUp_apply_one_zero : antiProjDownUp 1 0 = 1 := by
  simp [antiProjDownUp, Matrix.vecMulVec_apply]
@[simp] theorem antiProjDownUp_apply_one_one : antiProjDownUp 1 1 = 0 := by
  simp [antiProjDownUp, Matrix.vecMulVec_apply]

/-- Transition antiprojector $Q_{\uparrow\downarrow} = |\uparrow\rangle\langle\downarrow|$. -/
def antiProjUpDown : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec ketUp (star ketDown)
theorem antiProjUpDown_def : antiProjUpDown = Matrix.vecMulVec ketUp (star ketDown) := by rfl
@[simp] theorem antiProjUpDown_apply_zero_zero : antiProjUpDown 0 0 = 0 := by
  simp [antiProjUpDown, Matrix.vecMulVec_apply]
@[simp] theorem antiProjUpDown_apply_zero_one : antiProjUpDown 0 1 = 1 := by
  simp [antiProjUpDown, Matrix.vecMulVec_apply]
@[simp] theorem antiProjUpDown_apply_one_zero : antiProjUpDown 1 0 = 0 := by
  simp [antiProjUpDown, Matrix.vecMulVec_apply]
@[simp] theorem antiProjUpDown_apply_one_one : antiProjUpDown 1 1 = 0 := by
  simp [antiProjUpDown, Matrix.vecMulVec_apply]

/-- Directional spin observable $\sigma_d = d_0 \sigma_X + d_1 \sigma_Y + d_2 \sigma_Z$ via
`TauCeti.pauli`. -/
abbrev spinObservable (d : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli d

/-- The Pauli matrix $\sigma_X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]
theorem pauliX_def : pauliX = TauCeti.pauli ![1, 0, 0] := by rfl
@[simp] theorem pauliX_apply_zero_zero : pauliX 0 0 = 0 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_apply_zero_one : pauliX 0 1 = 1 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_apply_one_zero : pauliX 1 0 = 1 := by simp [pauliX, TauCeti.pauli_apply]
@[simp] theorem pauliX_apply_one_one : pauliX 1 1 = 0 := by simp [pauliX, TauCeti.pauli_apply]

/-- The Pauli matrix $\sigma_Y = \begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]
theorem pauliY_def : pauliY = TauCeti.pauli ![0, 1, 0] := by rfl
@[simp] theorem pauliY_apply_zero_zero : pauliY 0 0 = 0 := by simp [pauliY, TauCeti.pauli_apply]
@[simp] theorem pauliY_apply_zero_one : pauliY 0 1 = -Complex.I := by
  simp [pauliY, TauCeti.pauli_apply]
@[simp] theorem pauliY_apply_one_zero : pauliY 1 0 = Complex.I := by
  simp [pauliY, TauCeti.pauli_apply]
@[simp] theorem pauliY_apply_one_one : pauliY 1 1 = 0 := by simp [pauliY, TauCeti.pauli_apply]

/-- The Pauli matrix $\sigma_Z = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]
theorem pauliZ_def : pauliZ = TauCeti.pauli ![0, 0, 1] := by rfl
@[simp] theorem pauliZ_apply_zero_zero : pauliZ 0 0 = 1 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_apply_zero_one : pauliZ 0 1 = 0 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_apply_one_zero : pauliZ 1 0 = 0 := by simp [pauliZ, TauCeti.pauli_apply]
@[simp] theorem pauliZ_apply_one_one : pauliZ 1 1 = -1 := by simp [pauliZ, TauCeti.pauli_apply]

/-- $P_\uparrow$ is Hermitian. -/
theorem isHermitian_projUp : projUp.IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star ketUp).isHermitian

/-- $P_\downarrow$ is Hermitian. -/
theorem isHermitian_projDown : projDown.IsHermitian :=
  (Matrix.posSemidef_vecMulVec_self_star ketDown).isHermitian

/-- $\sigma_X$ is Hermitian. -/
theorem isHermitian_pauliX : pauliX.IsHermitian := TauCeti.isHermitian_pauli _
/-- $\sigma_Y$ is Hermitian. -/
theorem isHermitian_pauliY : pauliY.IsHermitian := TauCeti.isHermitian_pauli _
/-- $\sigma_Z$ is Hermitian. -/
theorem isHermitian_pauliZ : pauliZ.IsHermitian := TauCeti.isHermitian_pauli _

/-- Idempotence $P_\uparrow^2 = P_\uparrow$. -/
@[simp] theorem projUp_mul_projUp : projUp * projUp = projUp := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Idempotence $P_\downarrow^2 = P_\downarrow$. -/
@[simp] theorem projDown_mul_projDown : projDown * projDown = projDown := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Orthogonality $P_\uparrow P_\downarrow = 0$. -/
@[simp] theorem projUp_mul_projDown : projUp * projDown = 0 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Orthogonality $P_\downarrow P_\uparrow = 0$. -/
@[simp] theorem projDown_mul_projUp : projDown * projUp = 0 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Completeness $P_\uparrow + P_\downarrow = I_2$. -/
theorem projUp_add_projDown : projUp + projDown = 1 := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Spectral decomposition $\sigma_Z = P_\uparrow - P_\downarrow$. -/
theorem pauliZ_eq_projUp_sub_projDown : pauliZ = projUp - projDown := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp
/-- Transition decomposition $\sigma_X = Q_{\downarrow\uparrow} + Q_{\uparrow\downarrow}$. -/
theorem pauliX_eq_antiProjDownUp_add_antiProjUpDown :
    pauliX = antiProjDownUp + antiProjUpDown := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp
/-- Transition decomposition $\sigma_Y = i Q_{\downarrow\uparrow} - i Q_{\uparrow\downarrow}$. -/
theorem pauliY_eq_I_smul_antiProjDownUp_sub_I_smul_antiProjUpDown :
    pauliY = Complex.I • antiProjDownUp - Complex.I • antiProjUpDown := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Involutivity $\sigma_X^2 = I_2$. -/
@[simp] theorem pauliX_mul_pauliX : pauliX * pauliX = 1 := by
  rw [pauliX_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
/-- Involutivity $\sigma_Y^2 = I_2$. -/
@[simp] theorem pauliY_mul_pauliY : pauliY * pauliY = 1 := by
  rw [pauliY_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
/-- Involutivity $\sigma_Z^2 = I_2$. -/
@[simp] theorem pauliZ_mul_pauliZ : pauliZ * pauliZ = 1 := by
  rw [pauliZ_def, TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]

/-- $\sigma_Z |\uparrow\rangle = |\uparrow\rangle$. -/
@[simp] theorem pauliZ_mulVec_ketUp : pauliZ.mulVec ketUp = ketUp := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $\sigma_Z |\downarrow\rangle = -|\downarrow\rangle$. -/
@[simp] theorem pauliZ_mulVec_ketDown : pauliZ.mulVec ketDown = -ketDown := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $Q_{\downarrow\uparrow} |\uparrow\rangle = |\downarrow\rangle$. -/
@[simp] theorem antiProjDownUp_mulVec_ketUp : antiProjDownUp.mulVec ketUp = ketDown := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $Q_{\downarrow\uparrow} |\downarrow\rangle = 0$. -/
@[simp] theorem antiProjDownUp_mulVec_ketDown : antiProjDownUp.mulVec ketDown = 0 := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $Q_{\uparrow\downarrow} |\downarrow\rangle = |\uparrow\rangle$. -/
@[simp] theorem antiProjUpDown_mulVec_ketDown : antiProjUpDown.mulVec ketDown = ketUp := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $Q_{\uparrow\downarrow} |\uparrow\rangle = 0$. -/
@[simp] theorem antiProjUpDown_mulVec_ketUp : antiProjUpDown.mulVec ketUp = 0 := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $\sigma_X |\uparrow\rangle = |\downarrow\rangle$. -/
@[simp] theorem pauliX_mulVec_ketUp : pauliX.mulVec ketUp = ketDown := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- $\sigma_X |\downarrow\rangle = |\uparrow\rangle$. -/
@[simp] theorem pauliX_mulVec_ketDown : pauliX.mulVec ketDown = ketUp := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- Conjugating $P_\uparrow$ by $\sigma_X$ yields $P_\downarrow$. -/
theorem pauliX_mul_projUp_mul_pauliX : pauliX * projUp * pauliX = projDown := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
/-- Conjugating $P_\downarrow$ by $\sigma_X$ yields $P_\uparrow$. -/
theorem pauliX_mul_projDown_mul_pauliX : pauliX * projDown * pauliX = projUp := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end PauliAndBasis

section PauliDecomposition

/-- Real linear combination $\alpha I_2 + \beta_x \sigma_X + \beta_y \sigma_Y + \beta_z \sigma_Z$
defined directly via `TauCeti.pauli`. -/
def pauliComb (α βx βy βz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli ![βx, βy, βz]

theorem pauliComb_def (α βx βy βz : ℝ) :
    pauliComb α βx βy βz =
      (α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + TauCeti.pauli ![βx, βy, βz] := by rfl

/-- Explicit Pauli-basis expansion of `pauliComb`. -/
theorem pauliComb_eq_linear_comb (α βx βy βz : ℝ) :
    pauliComb α βx βy βz =
      (α : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (βx : ℂ) • pauliX +
        (βy : ℂ) • pauliY + (βz : ℂ) • pauliZ := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    simp [pauliComb, TauCeti.pauli_apply, sub_eq_add_neg, mul_comm]

@[simp] theorem pauliComb_apply_zero_zero (α βx βy βz : ℝ) :
    pauliComb α βx βy βz 0 0 = (α : ℂ) + (βz : ℂ) := by simp [pauliComb, TauCeti.pauli_apply]
@[simp] theorem pauliComb_apply_zero_one (α βx βy βz : ℝ) :
    pauliComb α βx βy βz 0 1 = (βx : ℂ) - (βy : ℂ) * Complex.I := by
  simp [pauliComb, TauCeti.pauli_apply]
@[simp] theorem pauliComb_apply_one_zero (α βx βy βz : ℝ) :
    pauliComb α βx βy βz 1 0 = (βx : ℂ) + (βy : ℂ) * Complex.I := by
  simp [pauliComb, TauCeti.pauli_apply]
@[simp] theorem pauliComb_apply_one_one (α βx βy βz : ℝ) :
    pauliComb α βx βy βz 1 1 = (α : ℂ) - (βz : ℂ) := by
  simp [pauliComb, TauCeti.pauli_apply, sub_eq_add_neg]

/-- The identity case $\alpha = 1, \beta_x = \beta_y = \beta_z = 0$ yields $I_2$. -/
@[simp] theorem pauliComb_one_zero_zero_zero :
    pauliComb 1 0 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp

/-- Every real linear combination `pauliComb α βx βy βz` is Hermitian. -/
theorem isHermitian_pauliComb (α βx βy βz : ℝ) : (pauliComb α βx βy βz).IsHermitian := by
  rw [pauliComb_def]
  exact (isHermitian_ofReal_smul α Matrix.isHermitian_one).add (TauCeti.isHermitian_pauli _)

/-- Identity-component coefficient $\alpha = \frac{1}{2}\mathrm{Re}(O_{00} + O_{11})$. -/
noncomputable def pauliCoeffI (O : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((O 0 0).re + (O 1 1).re) / 2
theorem pauliCoeffI_def (O : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoeffI O = ((O 0 0).re + (O 1 1).re) / 2 := by rfl

/-- $\sigma_X$-component coefficient $\beta_x = \mathrm{Re}(O_{01})$. -/
def pauliCoeffX (O : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (O 0 1).re
theorem pauliCoeffX_def (O : Matrix (Fin 2) (Fin 2) ℂ) : pauliCoeffX O = (O 0 1).re := by rfl

/-- $\sigma_Y$-component coefficient $\beta_y = -\mathrm{Im}(O_{01})$. -/
def pauliCoeffY (O : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := -(O 0 1).im
theorem pauliCoeffY_def (O : Matrix (Fin 2) (Fin 2) ℂ) : pauliCoeffY O = -(O 0 1).im := by rfl

/-- $\sigma_Z$-component coefficient $\beta_z = \frac{1}{2}\mathrm{Re}(O_{00} - O_{11})$. -/
noncomputable def pauliCoeffZ (O : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((O 0 0).re - (O 1 1).re) / 2
theorem pauliCoeffZ_def (O : Matrix (Fin 2) (Fin 2) ℂ) :
    pauliCoeffZ O = ((O 0 0).re - (O 1 1).re) / 2 := by rfl

/-- On any Hermitian matrix $O$, `(pauliCoeffX O, pauliCoeffY O, pauliCoeffZ O)` equals
`TauCeti.pauliCoord` of its traceless part $O - (\mathrm{pauliCoeffI}\ O) I_2$. -/
theorem pauliCoord_sub_pauliCoeffI {O : Matrix (Fin 2) (Fin 2) ℂ} (hO : O.IsHermitian) :
    TauCeti.pauliCoord (O - (pauliCoeffI O : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ![pauliCoeffX O, pauliCoeffY O, pauliCoeffZ O] := by
  have h10 : star (O 0 1) = O 1 0 := congr_fun (congr_fun hO 1) 0
  ext i
  fin_cases i
  · simp [TauCeti.pauliCoord_apply, pauliCoeffX, ← h10]
  · simp [TauCeti.pauliCoord_apply, pauliCoeffY, ← h10]
  · simp [TauCeti.pauliCoord_apply, pauliCoeffI, pauliCoeffZ]; ring

@[simp] theorem pauliCoeffI_pauliComb (α βx βy βz : ℝ) :
    pauliCoeffI (pauliComb α βx βy βz) = α := by simp [pauliCoeffI]
@[simp] theorem pauliCoeffX_pauliComb (α βx βy βz : ℝ) :
    pauliCoeffX (pauliComb α βx βy βz) = βx := by simp [pauliCoeffX]
@[simp] theorem pauliCoeffY_pauliComb (α βx βy βz : ℝ) :
    pauliCoeffY (pauliComb α βx βy βz) = βy := by simp [pauliCoeffY]
@[simp] theorem pauliCoeffZ_pauliComb (α βx βy βz : ℝ) :
    pauliCoeffZ (pauliComb α βx βy βz) = βz := by simp [pauliCoeffZ]

/-- Every Hermitian $2 \times 2$ matrix decomposes via `TauCeti.pauli_pauliCoord` into
`pauliComb (pauliCoeffI O) (pauliCoeffX O) (pauliCoeffY O) (pauliCoeffZ O)`. -/
theorem eq_pauliComb_of_isHermitian {O : Matrix (Fin 2) (Fin 2) ℂ} (hO : O.IsHermitian) :
    O = pauliComb (pauliCoeffI O) (pauliCoeffX O) (pauliCoeffY O) (pauliCoeffZ O) := by
  have h00_im : (O 0 0).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hO 0) 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this; linarith
  have h11_im : (O 1 1).im = 0 := by
    have := congr_arg Complex.im (congr_fun (congr_fun hO 1) 1)
    simp only [conjTranspose_apply, star_def, conj_im] at this; linarith
  set A : Matrix (Fin 2) (Fin 2) ℂ :=
    O - (pauliCoeffI O : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hA : A.IsHermitian := hO.sub (isHermitian_ofReal_smul _ Matrix.isHermitian_one)
  have htr : A.trace = 0 := by
    apply Complex.ext
    · simp [A, Matrix.trace_fin_two, pauliCoeffI]
    · simp [A, Matrix.trace_fin_two, h00_im, h11_im]
  have hrec := TauCeti.pauli_pauliCoord hA htr
  rw [pauliCoord_sub_pauliCoeffI hO] at hrec
  rw [pauliComb_def, hrec]; simp [A]

/-- A matrix $O \in M_2(\mathbb{C})$ is Hermitian iff it is a real Pauli combination. -/
theorem isHermitian_iff_exists_pauliComb (O : Matrix (Fin 2) (Fin 2) ℂ) :
    O.IsHermitian ↔ ∃ α βx βy βz : ℝ, O = pauliComb α βx βy βz :=
  ⟨fun hO ↦ ⟨_, _, _, _, eq_pauliComb_of_isHermitian hO⟩,
    fun ⟨_, _, _, _, h⟩ ↦ h ▸ isHermitian_pauliComb _ _ _ _⟩

/-- Uniqueness of the real Pauli coefficients $(\alpha, \beta_x, \beta_y, \beta_z)$ for every
Hermitian $2 \times 2$ matrix. -/
theorem existsUnique_pauliComb_of_isHermitian {O : Matrix (Fin 2) (Fin 2) ℂ}
    (hO : O.IsHermitian) :
    ∃! c : ℝ × ℝ × ℝ × ℝ, O = pauliComb c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  refine ⟨(pauliCoeffI O, pauliCoeffX O, pauliCoeffY O, pauliCoeffZ O),
    eq_pauliComb_of_isHermitian hO, ?_⟩
  rintro ⟨α, βx, βy, βz⟩ rfl
  simp

end PauliDecomposition

section BlochSphereAndConstants

/-- Quantum expectation value $\langle \psi, \hat{O} \psi \rangle = \psi^\dagger \hat{O} \psi$. -/
def expectation (O : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) : ℂ :=
  star ψ ⬝ᵥ O.mulVec ψ

theorem expectation_def (O : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) :
    expectation O ψ = star ψ ⬝ᵥ O.mulVec ψ := by rfl

/-- Heisenberg–Schrödinger equivalence:
$\langle \psi, (U^\dagger \hat{O} U)\psi \rangle = \langle U\psi, \hat{O}(U\psi) \rangle$. -/
theorem expectation_conjTranspose_mul_mul (O U : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) :
    expectation (Uᴴ * O * U) ψ = expectation O (U.mulVec ψ) := by
  simp only [expectation, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]

/-- The $+x$ Bloch-sphere eigenstate $\frac{|\uparrow\rangle + |\downarrow\rangle}{\sqrt{2}}$. -/
noncomputable def ketPlusX : Fin 2 → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp + ketDown)
theorem ketPlusX_def : ketPlusX = ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp + ketDown) := by rfl
@[simp] theorem ketPlusX_zero : ketPlusX 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketPlusX]
@[simp] theorem ketPlusX_one : ketPlusX 1 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketPlusX]

/-- The $-x$ Bloch-sphere eigenstate $\frac{|\uparrow\rangle - |\downarrow\rangle}{\sqrt{2}}$. -/
noncomputable def ketMinusX : Fin 2 → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp - ketDown)
theorem ketMinusX_def : ketMinusX = ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp - ketDown) := by rfl
@[simp] theorem ketMinusX_zero : ketMinusX 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketMinusX]
@[simp] theorem ketMinusX_one : ketMinusX 1 = -(Real.sqrt 2 : ℂ)⁻¹ := by simp [ketMinusX]

/-- The $+y$ Bloch-sphere eigenstate $\frac{|\uparrow\rangle + i|\downarrow\rangle}{\sqrt{2}}$. -/
noncomputable def ketPlusY : Fin 2 → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp + Complex.I • ketDown)
theorem ketPlusY_def : ketPlusY = ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp + Complex.I • ketDown) := by rfl
@[simp] theorem ketPlusY_zero : ketPlusY 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketPlusY]
@[simp] theorem ketPlusY_one : ketPlusY 1 = (Real.sqrt 2 : ℂ)⁻¹ * Complex.I := by simp [ketPlusY]

/-- The $-y$ Bloch-sphere eigenstate $\frac{|\uparrow\rangle - i|\downarrow\rangle}{\sqrt{2}}$. -/
noncomputable def ketMinusY : Fin 2 → ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp - Complex.I • ketDown)
theorem ketMinusY_def : ketMinusY = ((Real.sqrt 2 : ℂ)⁻¹) • (ketUp - Complex.I • ketDown) := by rfl
@[simp] theorem ketMinusY_zero : ketMinusY 0 = (Real.sqrt 2 : ℂ)⁻¹ := by simp [ketMinusY]
@[simp] theorem ketMinusY_one : ketMinusY 1 = -((Real.sqrt 2 : ℂ)⁻¹ * Complex.I) := by
  simp [ketMinusY]

/-- `ketPlusX` is a $+1$-eigenvector of $\sigma_X$. -/
theorem pauliX_mulVec_ketPlusX : pauliX.mulVec ketPlusX = ketPlusX := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- `ketMinusX` is a $-1$-eigenvector of $\sigma_X$. -/
theorem pauliX_mulVec_ketMinusX : pauliX.mulVec ketMinusX = -ketMinusX := by
  refine ext_vec_two ?_ ?_ <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
/-- `ketPlusY` is a $+1$-eigenvector of $\sigma_Y$. -/
theorem pauliY_mulVec_ketPlusY : pauliY.mulVec ketPlusY = ketPlusY := by
  refine ext_vec_two ?_ ?_
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
/-- `ketMinusY` is a $-1$-eigenvector of $\sigma_Y$. -/
theorem pauliY_mulVec_ketMinusY : pauliY.mulVec ketMinusY = -ketMinusY := by
  refine ext_vec_two ?_ ?_
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring_nf; simp
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- General Bloch-sphere pure state $|\Psi_s(0)\rangle = \cos(\alpha/2)|\uparrow\rangle +
e^{i\beta}\sin(\alpha/2)|\downarrow\rangle$ (Figure 1, `IMG_1054.jpeg`). -/
noncomputable def blochKet (α β : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (α / 2) : ℂ),
    ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ)) * (Real.sin (α / 2) : ℂ)]

theorem blochKet_def (α β : ℝ) :
    blochKet α β =
      ![(Real.cos (α / 2) : ℂ),
        ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ)) * (Real.sin (α / 2) : ℂ)] := by rfl
@[simp] theorem blochKet_zero (α β : ℝ) : blochKet α β 0 = (Real.cos (α / 2) : ℂ) := by rfl
@[simp] theorem blochKet_one (α β : ℝ) :
    blochKet α β 1 =
      ((Real.cos β : ℂ) + Complex.I * (Real.sin β : ℂ)) * (Real.sin (α / 2) : ℂ) := by rfl

/-- Unit Bloch vector $(\sin\alpha\cos\beta, \sin\alpha\sin\beta, \cos\alpha) \in S^2$. -/
noncomputable def blochVec (α β : ℝ) : Fin 3 → ℝ :=
  ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α]

theorem blochVec_def (α β : ℝ) :
    blochVec α β = ![Real.sin α * Real.cos β, Real.sin α * Real.sin β, Real.cos α] := by rfl
@[simp] theorem blochVec_zero (α β : ℝ) : blochVec α β 0 = Real.sin α * Real.cos β := by rfl
@[simp] theorem blochVec_one (α β : ℝ) : blochVec α β 1 = Real.sin α * Real.sin β := by rfl
@[simp] theorem blochVec_two (α β : ℝ) : blochVec α β 2 = Real.cos α := by rfl

/-- Every Bloch vector `blochVec α β` has unit norm squared. -/
theorem blochVec_dotProduct_self (α β : ℝ) : blochVec α β ⬝ᵥ blochVec α β = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, blochVec_zero, blochVec_one, blochVec_two]
  nlinarith [Real.cos_sq_add_sin_sq β, Real.sin_sq_add_cos_sq α]

private theorem sqrt_two_div_two_eq_inv :
    (Real.sqrt 2 : ℂ) / 2 = (Real.sqrt 2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hsq; norm_num at hsq
  field_simp [hne]; rw [sq]; exact hsq

/-- Figure 1 $+z$ cardinal state: `blochKet 0 0 = ketUp`. -/
theorem blochKet_zero_zero : blochKet 0 0 = ketUp := by refine ext_vec_two ?_ ?_ <;> simp
/-- Figure 1 $-z$ cardinal state: `blochKet π 0 = ketDown`. -/
theorem blochKet_pi_zero : blochKet Real.pi 0 = ketDown := by refine ext_vec_two ?_ ?_ <;> simp
/-- Figure 1 $+x$ cardinal state: `blochKet (π/2) 0 = ketPlusX`. -/
theorem blochKet_half_pi_zero : blochKet (Real.pi / 2) 0 = ketPlusX := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  refine ext_vec_two ?_ ?_ <;>
    simp [hdiv, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
/-- Figure 1 $-x$ cardinal state: `blochKet (π/2) π = ketMinusX`. -/
theorem blochKet_half_pi_pi : blochKet (Real.pi / 2) Real.pi = ketMinusX := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  refine ext_vec_two ?_ ?_ <;>
    simp [hdiv, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv]
/-- Figure 1 $+y$ cardinal state: `blochKet (π/2) (π/2) = ketPlusY`. -/
theorem blochKet_half_pi_half_pi : blochKet (Real.pi / 2) (Real.pi / 2) = ketPlusY := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  refine ext_vec_two ?_ ?_ <;>
    simp [hdiv, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv, mul_comm]
/-- Figure 1 $-y$ cardinal state: `blochKet (π/2) (-π/2) = ketMinusY`. -/
theorem blochKet_half_pi_neg_half_pi : blochKet (Real.pi / 2) (-(Real.pi / 2)) = ketMinusY := by
  have hdiv : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  refine ext_vec_two ?_ ?_ <;>
    simp [hdiv, Real.cos_pi_div_four, Real.sin_pi_div_four, sqrt_two_div_two_eq_inv, mul_comm]

/-- Every Bloch-sphere state `blochKet α β` has unit norm $\langle \Psi_s, \Psi_s \rangle = 1$. -/
theorem star_blochKet_dotProduct_self (α β : ℝ) : star (blochKet α β) ⬝ᵥ blochKet α β = 1 := by
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, blochKet_zero, blochKet_one, star_def,
    map_mul, map_add, conj_ofReal, conj_I]
  have h1 : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  have h2 : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  linear_combination h2 + (Real.sin (α / 2) : ℂ) ^ 2 * h1 -
    (Real.sin β : ℂ) ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 * Complex.I_sq

/-- $\sigma_Y$-expectation value of `blochKet α β`:
$2 \cos(\alpha / 2) \sin(\alpha / 2) \sin \beta = \sin \alpha \sin \beta$. -/
theorem expectation_pauliY_blochKet (α β : ℝ) :
    expectation pauliY (blochKet α β) =
      2 * (Real.cos (α / 2) : ℂ) * (Real.sin (α / 2) : ℂ) * (Real.sin β : ℂ) := by
  simp only [expectation, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    blochKet_zero, blochKet_one, pauliY_apply_zero_zero, pauliY_apply_zero_one,
    pauliY_apply_one_zero, pauliY_apply_one_one, star_def, map_mul, map_add, conj_ofReal, conj_I,
    zero_mul, zero_add, add_zero]
  linear_combination
    -(2 * (Real.cos (α / 2) : ℂ) * (Real.sin (α / 2) : ℂ) * (Real.sin β : ℂ)) * Complex.I_sq

/-- Vanishing $\sigma_Y$-expectation characterizes the real $xz$-plane and poles. -/
theorem expectation_pauliY_blochKet_eq_zero_iff (α β : ℝ) :
    expectation pauliY (blochKet α β) = 0 ↔
      Real.cos (α / 2) = 0 ∨ Real.sin (α / 2) = 0 ∨ Real.sin β = 0 := by
  rw [expectation_pauliY_blochKet]
  simp only [mul_eq_zero, ofReal_eq_zero, OfNat.ofNat_ne_zero, false_or, or_assoc]

/-- The imaginary part of the $|\downarrow\rangle$-amplitude of `blochKet α β` vanishes iff
$\sin(\alpha / 2) = 0$ or $\sin \beta = 0$. -/
theorem blochKet_one_im_eq_zero_iff (α β : ℝ) :
    (blochKet α β 1).im = 0 ↔ Real.sin (α / 2) = 0 ∨ Real.sin β = 0 := by
  simp only [blochKet_one, mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im,
    one_mul, mul_zero, zero_add, mul_eq_zero, or_comm]

/-- Every directional spin observable $\sigma_d$ is Hermitian. -/
theorem isHermitian_spinObservable (d : Fin 3 → ℝ) : (spinObservable d).IsHermitian :=
  TauCeti.isHermitian_pauli d

/-- Square of the directional spin observable: $\sigma_d^2 = (d \cdot d) I_2$. -/
theorem spinObservable_mul_spinObservable (d : Fin 3 → ℝ) :
    spinObservable d * spinObservable d =
      ((d ⬝ᵥ d : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  TauCeti.pauli_mul_self d

/-- For any unit vector $d \in S^2 \subset \mathbb{R}^3$, $\sigma_d^2 = I_2$. -/
theorem spinObservable_sq_eq_one_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    spinObservable d * spinObservable d = 1 := by
  rw [spinObservable_mul_spinObservable, hd]; simp

/-- Bloch-ball state $\rho_r = \frac{1}{2}(I_2 + \sigma_r)$ associated to $r \in \mathbb{R}^3$. -/
noncomputable def blochState (r : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + spinObservable r)
theorem blochState_def (r : Fin 3 → ℝ) :
    blochState r = (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + spinObservable r) := by rfl

/-- Positive spectral projector $P_{\uparrow_d} = \frac{1}{2}(I_2 + \sigma_d)$. -/
noncomputable def blochProjUp (d : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + spinObservable d)
theorem blochProjUp_def (d : Fin 3 → ℝ) :
    blochProjUp d = (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) + spinObservable d) := by rfl

/-- Antipodal spectral projector $P_{\downarrow_d} = \frac{1}{2}(I_2 - \sigma_d)$. -/
noncomputable def blochProjDown (d : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - spinObservable d)
theorem blochProjDown_def (d : Fin 3 → ℝ) :
    blochProjDown d = (2⁻¹ : ℂ) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) - spinObservable d) := by rfl

/-- `blochProjUp d` coincides with the Bloch state `blochState d`. -/
theorem blochProjUp_eq_blochState (d : Fin 3 → ℝ) : blochProjUp d = blochState d := by rfl

/-- `blochProjDown d` coincides with the antipodal Bloch state `blochState (-d)`. -/
theorem blochProjDown_eq_blochState_neg (d : Fin 3 → ℝ) : blochProjDown d = blochState (-d) := by
  simp [blochProjDown, blochState, map_neg, sub_eq_add_neg]

/-- Antipodal symmetry $P_{\downarrow_d} = P_{\uparrow_{-d}}$. -/
theorem blochProjDown_eq_blochProjUp_neg (d : Fin 3 → ℝ) : blochProjDown d = blochProjUp (-d) :=
  blochProjDown_eq_blochState_neg d

/-- The maximally mixed state $\perp = \frac{1}{2} I_2$ at the center of the Bloch sphere. -/
noncomputable def maximallyMixedState : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
theorem maximallyMixedState_def :
    maximallyMixedState = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

theorem maximallyMixedState_eq_complex_smul :
    maximallyMixedState = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [maximallyMixedState_def, real_smul_eq_complex_smul]; norm_num

/-- $\perp = \frac{1}{2} I_2$ is a valid quantum density matrix. -/
theorem isDensityMatrix_maximallyMixedState : maximallyMixedState.IsDensityMatrix := by
  simpa [maximallyMixedState] using
    (Matrix.isDensityMatrix_inv_card_smul_one (m := Fin 2) (𝕜 := ℂ))

/-- $\perp = \frac{1}{2} I_2$ is strictly mixed (not idempotent): $\perp^2 \neq \perp$. -/
theorem maximallyMixedState_mul_self_ne :
    maximallyMixedState * maximallyMixedState ≠ maximallyMixedState := by
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  simp [maximallyMixedState_eq_complex_smul] at h00

/-- At the center $r = 0$, `blochState 0 = maximallyMixedState`. -/
@[simp] theorem blochState_zero : blochState 0 = maximallyMixedState := by
  simp [blochState, maximallyMixedState_eq_complex_smul]

/-- At the center $d = 0$, $P_{\uparrow_0} = \perp$. -/
@[simp] theorem blochProjUp_zero : blochProjUp 0 = maximallyMixedState := blochState_zero

/-- Purity characterization on the Bloch ball: $\rho_r^2 = \rho_r \iff r \cdot r = 1$. -/
theorem blochState_mul_self_eq_iff {r : Fin 3 → ℝ} :
    blochState r * blochState r = blochState r ↔ r ⬝ᵥ r = 1 := by
  have hsq : blochState r * blochState r =
      (4⁻¹ : ℂ) • ((1 + ((r ⬝ᵥ r : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 : ℂ) • spinObservable r) := by
    simp only [blochState, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one,
      TauCeti.pauli_mul_self]
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
  constructor
  · intro h
    have htr := congr_arg Matrix.trace h
    rw [hsq] at htr
    simp only [blochState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
      TauCeti.trace_pauli, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, add_zero] at htr
    have hC : ((r ⬝ᵥ r : ℝ) : ℂ) = 1 := by linear_combination 2 * htr
    exact_mod_cast hC
  · intro hr
    rw [hsq, hr]; ext i j
    simp only [blochState, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ofReal_one]; ring

/-- For any unit $d \in S^2$, $P_{\uparrow_d}^2 = P_{\uparrow_d}$. -/
theorem blochProjUp_mul_blochProjUp_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    blochProjUp d * blochProjUp d = blochProjUp d := blochState_mul_self_eq_iff.mpr hd

/-- For any unit $d \in S^2$, $P_{\downarrow_d}^2 = P_{\downarrow_d}$. -/
theorem blochProjDown_mul_blochProjDown_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    blochProjDown d * blochProjDown d = blochProjDown d := by
  rw [blochProjDown_eq_blochState_neg]; exact blochState_mul_self_eq_iff.mpr (by simpa using hd)

/-- For any unit $d \in S^2$, $P_{\uparrow_d} P_{\downarrow_d} = 0$. -/
theorem blochProjUp_mul_blochProjDown_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    blochProjUp d * blochProjDown d = 0 := by
  simp only [blochProjUp, blochProjDown, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
    one_mul, mul_one, spinObservable_sq_eq_one_of_unit hd]
  ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply,
    smul_eq_mul]; ring

/-- Spectral decomposition $P_{\uparrow_d} - P_{\downarrow_d} = \sigma_d$. -/
theorem blochProjUp_sub_blochProjDown (d : Fin 3 → ℝ) :
    blochProjUp d - blochProjDown d = spinObservable d := by
  ext i j; simp only [blochProjUp, blochProjDown, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul]; ring

/-- For any unit $d \in S^2$, $\sigma_d P_{\uparrow_d} = P_{\uparrow_d}$. -/
theorem spinObservable_mul_blochProjUp_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    spinObservable d * blochProjUp d = blochProjUp d := by
  simp only [blochProjUp, Matrix.mul_smul, mul_add, mul_one,
    spinObservable_sq_eq_one_of_unit hd, add_comm]

/-- For any unit $d \in S^2$, $\sigma_d P_{\downarrow_d} = -P_{\downarrow_d}$. -/
theorem spinObservable_mul_blochProjDown_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    spinObservable d * blochProjDown d = -blochProjDown d := by
  simp only [blochProjDown, Matrix.mul_smul, mul_sub, mul_one,
    spinObservable_sq_eq_one_of_unit hd, ← smul_neg, neg_sub]

/-- No nonzero state is simultaneously a $+1$-eigenvector of $P_{\uparrow_d}$ and
$P_{\downarrow_d}$ for a unit direction $d \in S^2$. -/
theorem blochProjUp_blochProjDown_eigenvector_incompatibility {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1)
    {ψ : Fin 2 → ℂ} (hUp : (blochProjUp d).mulVec ψ = ψ)
    (hDown : (blochProjDown d).mulVec ψ = ψ) : ψ = 0 := by
  calc
    ψ = (blochProjUp d).mulVec ψ := hUp.symm
    _ = (blochProjUp d).mulVec ((blochProjDown d).mulVec ψ) := by rw [hDown]
    _ = (blochProjUp d * blochProjDown d).mulVec ψ := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [blochProjUp_mul_blochProjDown_of_unit hd, Matrix.zero_mulVec]

/-- Direction independence of $\perp$: $\frac{1}{2} P_{\downarrow_d} + \frac{1}{2} P_{\uparrow_d}
= \perp$ for every $d \in \mathbb{R}^3$. -/
theorem half_blochProjDown_add_half_blochProjUp (d : Fin 3 → ℝ) :
    (2⁻¹ : ℂ) • blochProjDown d + (2⁻¹ : ℂ) • blochProjUp d = maximallyMixedState := by
  ext i j; simp only [blochProjDown, blochProjUp, maximallyMixedState_eq_complex_smul,
    Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring

/-- Any nonzero Bloch-ball state $\rho_r$ ($r \cdot r > 0$) is a convex combination of the
antipodal surface projectors $P_{\uparrow_d}$ and $P_{\downarrow_d}$ along $d = r / \|r\|$. -/
theorem blochState_eq_convex_comb {r : Fin 3 → ℝ} (hr : 0 < r ⬝ᵥ r) :
    let len := Real.sqrt (r ⬝ᵥ r)
    let d := len⁻¹ • r
    blochState r =
      (((1 + len) / 2 : ℝ) : ℂ) • blochProjUp d +
        (((1 - len) / 2 : ℝ) : ℂ) • blochProjDown d := by
  intro len d
  have hlenC : (len : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hr))
  have hobs : spinObservable d = ((len⁻¹ : ℝ) : ℂ) • spinObservable r := by
    rw [show spinObservable d = len⁻¹ • spinObservable r from map_smul TauCeti.pauli _ _,
      real_smul_eq_complex_smul]
  rw [blochProjUp_def, blochProjDown_def, hobs, blochState_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, ofReal_div,
    ofReal_add, ofReal_sub, ofReal_one, ofReal_ofNat, ofReal_inv]
  field_simp [hlenC]; ring

private theorem isDensityMatrix_blochState_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    (blochState d).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  have hHerm : (blochState d).IsHermitian := by
    have h2 : (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) := by norm_num
    rw [blochState_def, h2]
    exact isHermitian_ofReal_smul _ (Matrix.isHermitian_one.add (TauCeti.isHermitian_pauli d))
  refine ⟨?_, ?_⟩
  · have hsq : (blochState d)ᴴ * blochState d = blochState d := by
      rw [hHerm.eq, blochState_mul_self_eq_iff.mpr hd]
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (blochState d)
  · simp [blochState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, TauCeti.trace_pauli]

/-- Every point $r$ in the closed unit Bloch ball ($r \cdot r \le 1$) defines a quantum density
matrix $\rho_r = \frac{1}{2}(I_2 + \sigma_r)$. -/
theorem isDensityMatrix_blochState_of_norm_le_one {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r ≤ 1) :
    (blochState r).IsDensityMatrix := by
  have hnn : 0 ≤ r ⬝ᵥ r := by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [sq_nonneg (r 0), sq_nonneg (r 1), sq_nonneg (r 2)]
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · have hr0 : r = 0 := by
      have hsum : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three] using hzero.symm
      ext i; fin_cases i <;> simp <;> nlinarith
    rw [hr0, blochState_zero]; exact isDensityMatrix_maximallyMixedState
  · set len := Real.sqrt (r ⬝ᵥ r)
    set d := len⁻¹ • r
    have hlen_le : len ≤ 1 :=
      calc len = Real.sqrt (r ⬝ᵥ r) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hr
        _ = 1 := Real.sqrt_one
    have hlen_pos : 0 < len := Real.sqrt_pos.mpr hpos
    have hd : d ⬝ᵥ d = 1 := by
      simp only [d, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      have hsq : len * len = r ⬝ᵥ r := Real.mul_self_sqrt hnn
      have hne : len ≠ 0 := ne_of_gt hlen_pos
      field_simp [hne]; linarith
    have hup : (blochProjUp d).IsDensityMatrix := isDensityMatrix_blochState_of_unit hd
    have hdn : (blochProjDown d).IsDensityMatrix := by
      rw [blochProjDown_eq_blochState_neg]
      exact isDensityMatrix_blochState_of_unit (by simpa using hd)
    have hconv : (((1 + len) / 2 : ℝ) • blochProjUp d +
        ((1 - len) / 2 : ℝ) • blochProjDown d).IsDensityMatrix :=
      Matrix.convex_setOf_isDensityMatrix (m := Fin 2) (𝕜 := ℂ) hup hdn
        (show (0 : ℝ) ≤ (1 + len) / 2 by linarith)
        (show (0 : ℝ) ≤ (1 - len) / 2 by linarith) (by ring)
    rw [blochState_eq_convex_comb hpos]
    simpa only [real_smul_eq_complex_smul] using hconv

private theorem det_blochState (r : Fin 3 → ℝ) :
    (blochState r).det = (((1 - r ⬝ᵥ r) / 4 : ℝ) : ℂ) := by
  simp only [Matrix.det_fin_two, blochState, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, TauCeti.pauli_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, dotProduct, Fin.sum_univ_three, ofReal_div,
    ofReal_sub, ofReal_one, ofReal_add, ofReal_mul, ofReal_ofNat]
  linear_combination (r 1 : ℂ) ^ 2 / 4 * Complex.I_sq

private theorem blochState_eq_pauliComb (r : Fin 3 → ℝ) :
    blochState r = pauliComb (1 / 2) (r 0 / 2) (r 1 / 2) (r 2 / 2) := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    (simp [blochState, TauCeti.pauli_apply]; ring)

/-- Exact Bloch-ball characterization: $\rho_r = \frac{1}{2}(I_2 + \sigma_r)$ is a quantum
density matrix if and only if $r \cdot r \le 1$. -/
theorem isDensityMatrix_blochState_iff {r : Fin 3 → ℝ} :
    (blochState r).IsDensityMatrix ↔ r ⬝ᵥ r ≤ 1 := by
  refine ⟨fun hρ ↦ ?_, isDensityMatrix_blochState_of_norm_le_one⟩
  have hdet : (0 : ℂ) ≤ (blochState r).det :=
    (Matrix.isDensityMatrix_iff.mp hρ).1.det_nonneg
  rw [det_blochState] at hdet
  have hreal : (0 : ℝ) ≤ (1 - r ⬝ᵥ r) / 4 := by exact_mod_cast hdet
  linarith

/-- Full Bloch-ball bijection: every $2 \times 2$ quantum density matrix $\rho$ corresponds to a
unique vector $r \in \mathbb{R}^3$ with $r \cdot r \le 1$ satisfying $\rho = \rho_r$. -/
theorem existsUnique_blochState_of_isDensityMatrix {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∃! r : Fin 3 → ℝ, r ⬝ᵥ r ≤ 1 ∧ ρ = blochState r := by
  have hHerm : ρ.IsHermitian := hρ.isHermitian
  have htr : ρ.trace = 1 := (Matrix.isDensityMatrix_iff.mp hρ).2
  have hcoeffI : pauliCoeffI ρ = 1 / 2 := by
    have hre := congr_arg Complex.re htr
    simp only [Matrix.trace_fin_two, add_re, one_re] at hre
    simp only [pauliCoeffI_def, hre]
  let r : Fin 3 → ℝ := ![2 * pauliCoeffX ρ, 2 * pauliCoeffY ρ, 2 * pauliCoeffZ ρ]
  have hEq : ρ = blochState r := by
    rw [blochState_eq_pauliComb]
    have hcomb := eq_pauliComb_of_isHermitian hHerm
    rw [hcoeffI] at hcomb
    simpa [r] using hcomb
  refine ⟨r, ⟨isDensityMatrix_blochState_iff.mp (hEq ▸ hρ), hEq⟩, ?_⟩
  rintro s ⟨_, hs⟩
  have hsr : blochState s = blochState r := hs.symm.trans hEq
  rw [blochState_eq_pauliComb, blochState_eq_pauliComb] at hsr
  have hx := congr_arg pauliCoeffX hsr
  have hy := congr_arg pauliCoeffY hsr
  have hz := congr_arg pauliCoeffZ hsr
  simp only [pauliCoeffX_pauliComb, pauliCoeffY_pauliComb, pauliCoeffZ_pauliComb] at hx hy hz
  ext i
  fin_cases i
  · exact show s 0 = r 0 by linarith
  · exact show s 1 = r 1 by linarith
  · exact show s 2 = r 2 by linarith

/-- Every strictly interior Bloch-ball state ($r \cdot r < 1$) is mixed: $\rho_r^2 \neq \rho_r$. -/
theorem blochState_mul_self_ne_of_norm_lt_one {r : Fin 3 → ℝ} (hr : r ⬝ᵥ r < 1) :
    blochState r * blochState r ≠ blochState r := fun h ↦
  (ne_of_lt hr) (blochState_mul_self_eq_iff.mp h)

/-- The center $\perp = \frac{1}{2} I_2$ is distinct from every pure surface projector
$P_{\uparrow_d}$ ($d \cdot d = 1$). -/
theorem maximallyMixedState_ne_blochProjUp_of_unit {d : Fin 3 → ℝ} (hd : d ⬝ᵥ d = 1) :
    maximallyMixedState ≠ blochProjUp d := fun h ↦
  maximallyMixedState_mul_self_ne (h ▸ blochProjUp_mul_blochProjUp_of_unit hd)

/-- Exact Bloch-sphere outer-product identity:
$|\Psi_s(0)\rangle\langle\Psi_s(0)| = P_{\uparrow_{\vec{n}(\alpha,\beta)}}$ (Figure 1). -/
theorem vecMulVec_blochKet_eq_blochProjUp (α β : ℝ) :
    Matrix.vecMulVec (blochKet α β) (star (blochKet α β)) = blochProjUp (blochVec α β) := by
  have hcos : (Real.cos α : ℂ) = 2 * (Real.cos (α / 2) : ℂ) ^ 2 - 1 := by
    exact_mod_cast (show Real.cos α = 2 * Real.cos (α / 2) ^ 2 - 1 by
      have h := Real.cos_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at h)
  have hsin : (Real.sin α : ℂ) = 2 * (Real.sin (α / 2) : ℂ) * (Real.cos (α / 2) : ℂ) := by
    exact_mod_cast (show Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) by
      have h := Real.sin_two_mul (α / 2); rwa [show 2 * (α / 2) = α by ring] at h)
  have htrigα : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
  have htrigβ : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, blochKet_zero, blochKet_one, blochProjUp,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq,
      zero_ne_one, one_ne_zero, not_false_eq_true, TauCeti.pauli_apply, blochVec_zero,
      blochVec_one, blochVec_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, star_def, map_mul, map_add, conj_ofReal, conj_I, ofReal_mul, hcos, hsin]
  · ring
  · ring
  · ring
  · linear_combination (Real.sin (α / 2) : ℂ) ^ 2 * htrigβ -
      (Real.sin β : ℂ) ^ 2 * (Real.sin (α / 2) : ℂ) ^ 2 * Complex.I_sq + htrigα

/-- Eigenvector identity for the general Bloch-sphere state:
$\sigma_{\vec{n}(\alpha,\beta)} |\Psi_s(0)\rangle = |\Psi_s(0)\rangle$ (Figure 1). -/
theorem spinObservable_mulVec_blochKet (α β : ℝ) :
    (spinObservable (blochVec α β)).mulVec (blochKet α β) = blochKet α β := by
  have hproj : (blochProjUp (blochVec α β)).mulVec (blochKet α β) = blochKet α β := by
    rw [← vecMulVec_blochKet_eq_blochProjUp]
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_two]
    have hnorm := star_blochKet_dotProduct_self α β
    simp only [dotProduct, Fin.sum_univ_two] at hnorm
    calc
      blochKet α β i * star (blochKet α β) 0 * blochKet α β 0 +
          blochKet α β i * star (blochKet α β) 1 * blochKet α β 1
        = blochKet α β i *
            (star (blochKet α β) 0 * blochKet α β 0 +
              star (blochKet α β) 1 * blochKet α β 1) := by ring
      _ = blochKet α β i := by rw [hnorm, mul_one]
  ext i
  have hi := congr_fun hproj i
  simp only [blochProjUp, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hi
  linear_combination 2 * hi

/-- Two-qubit singlet state vector
$|\Psi^-\rangle = \frac{1}{\sqrt{2}}(|\uparrow\downarrow\rangle - |\downarrow\uparrow\rangle)$. -/
noncomputable def singletKet : Fin 2 × Fin 2 → ℂ
  | (0, 0) => 0
  | (0, 1) => (Real.sqrt 2 : ℂ)⁻¹
  | (1, 0) => -(Real.sqrt 2 : ℂ)⁻¹
  | (1, 1) => 0

@[simp] theorem singletKet_zero_zero : singletKet (0, 0) = 0 := by rfl
@[simp] theorem singletKet_zero_one : singletKet (0, 1) = (Real.sqrt 2 : ℂ)⁻¹ := by rfl
@[simp] theorem singletKet_one_zero : singletKet (1, 0) = -(Real.sqrt 2 : ℂ)⁻¹ := by rfl
@[simp] theorem singletKet_one_one : singletKet (1, 1) = 0 := by rfl

/-- Antisymmetry of the singlet state vector under particle exchange. -/
theorem singletKet_swap (i j : Fin 2) : singletKet (j, i) = -singletKet (i, j) := by
  fin_cases i <;> fin_cases j <;> simp

/-- Pure-state density matrix $|\Psi^-\rangle\langle\Psi^-|$ of the two-qubit singlet state. -/
noncomputable def singletDensity : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.vecMulVec singletKet (star singletKet)

theorem singletDensity_def :
    singletDensity = Matrix.vecMulVec singletKet (star singletKet) := by rfl
@[simp] theorem singletDensity_apply (i j : Fin 2 × Fin 2) :
    singletDensity i j = singletKet i * star (singletKet j) := by rfl

private theorem inv_sqrt_two_mul_self :
    (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv]; congr 1; exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- The singlet state vector has unit norm $\langle \Psi^-, \Psi^- \rangle = 1$. -/
theorem star_singletKet_dotProduct_self : star singletKet ⬝ᵥ singletKet = 1 := by
  simp [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, inv_sqrt_two_mul_self]; norm_num

/-- The singlet density matrix $|\Psi^-\rangle\langle\Psi^-|$ is a valid density matrix. -/
theorem isDensityMatrix_singletDensity : singletDensity.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨Matrix.posSemidef_vecMulVec_self_star singletKet, ?_⟩
  simp [singletDensity_def, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, inv_sqrt_two_mul_self]
  norm_num

/-- Purity of the singlet density matrix: $(|\Psi^-\rangle\langle\Psi^-|)^2 =
|\Psi^-\rangle\langle\Psi^-|$. -/
theorem singletDensity_mul_singletDensity : singletDensity * singletDensity = singletDensity := by
  ext i j
  simp only [Matrix.mul_apply, singletDensity_apply]
  calc
    ∑ k : Fin 2 × Fin 2, singletKet i * star (singletKet k) * (singletKet k * star (singletKet j))
      = singletKet i * (star singletKet ⬝ᵥ singletKet) * star (singletKet j) := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = singletKet i * star (singletKet j) := by rw [star_singletKet_dotProduct_self, mul_one]

/-- Particle-indistinguishability / swap symmetry of the singlet density matrix. -/
theorem singletDensity_submatrix_swap :
    singletDensity.submatrix Prod.swap Prod.swap = singletDensity := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.submatrix_apply, Prod.swap_prod_mk, singletDensity_apply]
  rw [singletKet_swap i j, singletKet_swap k l]
  simp

/-- Rotational invariance of the two-qubit singlet state under the Kronecker product $U \otimes U$:
$(U \otimes U)|\Psi^-\rangle = (\det U)|\Psi^-\rangle$. -/
theorem kronecker_self_mulVec_singletKet (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (U ⊗ₖ U).mulVec singletKet = U.det • singletKet := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    (dsimp; simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, singletKet_zero_zero, singletKet_zero_one, singletKet_one_zero,
      singletKet_one_one, Matrix.det_fin_two]; ring)

/-- For every $U \in \mathrm{SU}(2)$ ($\det U = 1$), $(U \otimes U)|\Psi^-\rangle =
|\Psi^-\rangle$. -/
theorem kronecker_self_mulVec_singletKet_of_det_eq_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : U.det = 1) : (U ⊗ₖ U).mulVec singletKet = singletKet := by
  rw [kronecker_self_mulVec_singletKet, hdet, one_smul]

/-- For every $U \in M_2(\mathbb{C})$ with $\det U \cdot \overline{\det U} = 1$,
$(U \otimes U) |\Psi^-\rangle\langle\Psi^-| (U \otimes U)^\dagger =
|\Psi^-\rangle\langle\Psi^-|$. -/
theorem kronecker_self_conj_singletDensity {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U.det * star U.det = 1) :
    (U ⊗ₖ U) * singletDensity * (U ⊗ₖ U)ᴴ = singletDensity := by
  have hmul : ∀ i j : Fin 2 × Fin 2,
      ((U ⊗ₖ U) * singletDensity * (U ⊗ₖ U)ᴴ) i j =
        ((U ⊗ₖ U).mulVec singletKet i) * star ((U ⊗ₖ U).mulVec singletKet j) := by
    intro i j
    simp only [Matrix.mul_apply, singletDensity_apply, conjTranspose_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul, Finset.mul_sum, star_sum, star_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  ext i j
  rw [hmul i j, kronecker_self_mulVec_singletKet, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul, star_mul, singletDensity_apply]
  calc
    U.det * singletKet i * (star (singletKet j) * star U.det)
      = (U.det * star U.det) * (singletKet i * star (singletKet j)) := by ring
    _ = singletKet i * star (singletKet j) := by rw [hU, one_mul]

/-- Tracing out the second particle of the singlet state yields $\perp = \frac{1}{2} I_2$. -/
theorem partialTraceRight_singletDensity :
    Matrix.partialTraceRight singletDensity = maximallyMixedState := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    simp [Matrix.partialTraceRight_apply, Fin.sum_univ_two, maximallyMixedState_eq_complex_smul,
      inv_sqrt_two_mul_self]

/-- Tracing out the first particle of the singlet state yields $\perp = \frac{1}{2} I_2$. -/
theorem partialTraceLeft_singletDensity :
    Matrix.partialTraceLeft singletDensity = maximallyMixedState := by
  refine ext_fin_two ?_ ?_ ?_ ?_ <;>
    simp [Matrix.partialTraceLeft_apply, Fin.sum_univ_two, maximallyMixedState_eq_complex_smul,
      inv_sqrt_two_mul_self]

/-- The two abstract Kleinian positions associated with the Bloch sphere constants:
`bot` ($\perp$, separating / Paranoid-Schizoid) and `one` ($1$, integrating / Depressive). -/
inductive KleinianPosition : Type
  /-- The separating position $\perp$ (maximally mixed state). -/
  | bot : KleinianPosition
  /-- The integrating position $1$ (singlet state). -/
  | one : KleinianPosition
  deriving DecidableEq, Repr

namespace KleinianPosition

/-- The switching duality operator $*$ exchanging $\perp$ and $1$. -/
def dual : KleinianPosition → KleinianPosition
  | bot => one
  | one => bot

@[simp] theorem dual_bot : bot.dual = one := by rfl
@[simp] theorem dual_one : one.dual = bot := by rfl

/-- The position-switching operator $*$ is an involution: $(p^*)^* = p$. -/
@[simp] theorem dual_dual (p : KleinianPosition) : p.dual.dual = p := by cases p <;> rfl

/-- Bundled equivalence `KleinianPosition ≃ KleinianPosition` induced by $*$. -/
def dualEquiv : KleinianPosition ≃ KleinianPosition where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

@[simp] theorem dualEquiv_apply (p : KleinianPosition) : dualEquiv p = p.dual := by rfl
@[simp] theorem dualEquiv_symm : dualEquiv.symm = dualEquiv := by rfl

end KleinianPosition

end BlochSphereAndConstants

section PauliCommutators

/-- Exact Lie commutator $[\sigma_X, \sigma_Y] = 2 i \sigma_Z$. -/
theorem lie_pauliX_pauliY : ⁅pauliX, pauliY⁆ = ((2 : ℂ) * Complex.I) • pauliZ := by
  rw [Ring.lie_def, pauliX_def, pauliY_def, pauliZ_def, TauCeti.pauli_mul_sub_mul_pauli]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Exact Lie commutator $[\sigma_Y, \sigma_Z] = 2 i \sigma_X$. -/
theorem lie_pauliY_pauliZ : ⁅pauliY, pauliZ⁆ = ((2 : ℂ) * Complex.I) • pauliX := by
  rw [Ring.lie_def, pauliY_def, pauliZ_def, pauliX_def, TauCeti.pauli_mul_sub_mul_pauli]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Exact Lie commutator $[\sigma_Z, \sigma_X] = 2 i \sigma_Y$. -/
theorem lie_pauliZ_pauliX : ⁅pauliZ, pauliX⁆ = ((2 : ℂ) * Complex.I) • pauliY := by
  rw [Ring.lie_def, pauliZ_def, pauliX_def, pauliY_def, TauCeti.pauli_mul_sub_mul_pauli]
  congr 1; ext i; fin_cases i <;> simp [cross_apply]

/-- Counterexample to $+\frac{i}{2}$ for unitary Pauli matrices:
$[\sigma_X, \sigma_Y] \neq \frac{i}{2} \sigma_Z$. -/
theorem lie_pauliX_pauliY_ne_half_I_smul_pauliZ :
    ⁅pauliX, pauliY⁆ ≠ (Complex.I / 2) • pauliZ := by
  rw [lie_pauliX_pauliY]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
  simp only [Matrix.smul_apply, pauliZ_apply_zero_zero, smul_eq_mul, mul_one, div_ofNat_im,
    mul_im, re_ofNat, I_im, im_ofNat, I_re, mul_zero, add_zero] at h00
  norm_num at h00

/-- Counterexample to $-\frac{i}{2}$ for unitary Pauli matrices:
$[\sigma_X, \sigma_Y] \neq -\frac{i}{2} \sigma_Z$. -/
theorem lie_pauliX_pauliY_ne_neg_half_I_smul_pauliZ :
    ⁅pauliX, pauliY⁆ ≠ (-(Complex.I / 2)) • pauliZ := by
  rw [lie_pauliX_pauliY]; intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).im) h
  simp only [Matrix.smul_apply, pauliZ_apply_zero_zero, smul_eq_mul, mul_one, neg_im,
    div_ofNat_im, mul_im, re_ofNat, I_im, im_ofNat, I_re, mul_zero, add_zero] at h00
  norm_num at h00

/-- Orthogonal spatial spin axes $x, y, z$. -/
inductive SpinAxis : Type
  /-- The $x$-axis. -/
  | x : SpinAxis
  /-- The $y$-axis. -/
  | y : SpinAxis
  /-- The $z$-axis. -/
  | z : SpinAxis
  deriving DecidableEq, Repr

/-- The unitary Pauli matrix $\sigma_a \in \{\sigma_X, \sigma_Y, \sigma_Z\}$. -/
def pauliByAxis : SpinAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .x => pauliX
  | .y => pauliY
  | .z => pauliZ

@[simp] theorem pauliByAxis_x : pauliByAxis .x = pauliX := by rfl
@[simp] theorem pauliByAxis_y : pauliByAxis .y = pauliY := by rfl
@[simp] theorem pauliByAxis_z : pauliByAxis .z = pauliZ := by rfl

/-- The normalized spin-$1/2$ generator $S_a = \frac{1}{2}\sigma_a$. -/
noncomputable def spinHalfByAxis (a : SpinAxis) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2⁻¹ : ℂ) • pauliByAxis a

theorem spinHalfByAxis_def (a : SpinAxis) :
    spinHalfByAxis a = (2⁻¹ : ℂ) • pauliByAxis a := by rfl

/-- Orientation sign $\varepsilon_{i j k} \in \{1, -1\}$ for permutations of $(x, y, z)$,
and $0$ otherwise. -/
def axisLeviCivita : SpinAxis → SpinAxis → SpinAxis → ℂ
  | .x, .y, .z => 1
  | .y, .z, .x => 1
  | .z, .x, .y => 1
  | .y, .x, .z => -1
  | .z, .y, .x => -1
  | .x, .z, .y => -1
  | _, _, _ => 0

private theorem lie_swap_mat (A B : Matrix (Fin 2) (Fin 2) ℂ) : ⁅B, A⁆ = -⁅A, B⁆ := by
  rw [Ring.lie_def, Ring.lie_def, neg_sub]

/-- For every permutation $(i, j, k)$ of $(x, y, z)$, $\varepsilon_{i j k} \in \{1, -1\}$ and
$[\sigma_i, \sigma_j] = 2 i \varepsilon_{i j k} \sigma_k = \pm 2 i \sigma_k$. -/
theorem lie_pauliByAxis_eq {i j k : SpinAxis}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (axisLeviCivita i j k = 1 ∨ axisLeviCivita i j k = -1) ∧
      ⁅pauliByAxis i, pauliByAxis j⁆ =
        (axisLeviCivita i j k * ((2 : ℂ) * Complex.I)) • pauliByAxis k := by
  cases i <;> cases j <;> cases k <;>
    try (exfalso; first | exact hij rfl | exact hjk rfl | exact hik rfl)
  · exact ⟨Or.inl rfl, by simp [axisLeviCivita, lie_pauliX_pauliY]⟩
  · refine ⟨Or.inr rfl, ?_⟩
    simp only [axisLeviCivita, pauliByAxis_x, pauliByAxis_z, pauliByAxis_y, neg_one_mul, neg_smul]
    rw [lie_swap_mat pauliZ pauliX, lie_pauliZ_pauliX]
  · refine ⟨Or.inr rfl, ?_⟩
    simp only [axisLeviCivita, pauliByAxis_y, pauliByAxis_x, pauliByAxis_z, neg_one_mul, neg_smul]
    rw [lie_swap_mat pauliX pauliY, lie_pauliX_pauliY]
  · exact ⟨Or.inl rfl, by simp [axisLeviCivita, lie_pauliY_pauliZ]⟩
  · exact ⟨Or.inl rfl, by simp [axisLeviCivita, lie_pauliZ_pauliX]⟩
  · refine ⟨Or.inr rfl, ?_⟩
    simp only [axisLeviCivita, pauliByAxis_z, pauliByAxis_y, pauliByAxis_x, neg_one_mul, neg_smul]
    rw [lie_swap_mat pauliY pauliZ, lie_pauliY_pauliZ]

/-- Commutator scaling $[S_i, S_j] = \frac{1}{4}[\sigma_i, \sigma_j]$. -/
theorem lie_spinHalfByAxis (i j : SpinAxis) :
    ⁅spinHalfByAxis i, spinHalfByAxis j⁆ =
      ((4 : ℂ)⁻¹) • ⁅pauliByAxis i, pauliByAxis j⁆ := by
  ext r s
  simp only [spinHalfByAxis, Ring.lie_def, Matrix.sub_apply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul]
  ring

/-- For every permutation $(i, j, k)$ of $(x, y, z)$, the normalized spin-$1/2$ operators
$S_a = \frac{1}{2}\sigma_a$ satisfy $[S_i, S_j] = \varepsilon_{i j k} \frac{i}{2} \sigma_k =
\pm \frac{i}{2} \sigma_k$. -/
theorem lie_spinHalfByAxis_eq {i j k : SpinAxis}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    (axisLeviCivita i j k = 1 ∨ axisLeviCivita i j k = -1) ∧
      ⁅spinHalfByAxis i, spinHalfByAxis j⁆ =
        (axisLeviCivita i j k * (Complex.I / 2)) • pauliByAxis k := by
  obtain ⟨hsign, hcomm⟩ := lie_pauliByAxis_eq hij hjk hik
  refine ⟨hsign, ?_⟩
  rw [lie_spinHalfByAxis, hcomm, smul_smul]; congr 1; ring

private theorem pauliByAxis_mul_self (a : SpinAxis) :
    pauliByAxis a * pauliByAxis a = 1 := by
  cases a <;> simp

private theorem pauliByAxis_anticomm {i j : SpinAxis} (hij : i ≠ j) :
    pauliByAxis i * pauliByAxis j + pauliByAxis j * pauliByAxis i = 0 := by
  cases i <;> cases j
  · exact absurd rfl hij
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd rfl hij
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · refine ext_fin_two ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd rfl hij

/-- General Pauli eigenvector incompatibility: distinct Pauli observables $\sigma_i, \sigma_j$
($i \neq j$) share no nonzero simultaneous eigenvector. -/
theorem pauliByAxis_eigenvector_incompatibility {i j : SpinAxis} (hij : i ≠ j) {μ₁ μ₂ : ℂ}
    {ψ : Fin 2 → ℂ} (h₁ : (pauliByAxis i).mulVec ψ = μ₁ • ψ)
    (h₂ : (pauliByAxis j).mulVec ψ = μ₂ • ψ) : ψ = 0 := by
  by_contra hψ
  have hsq₁ : (μ₁ * μ₁) • ψ = ψ := by
    calc
      (μ₁ * μ₁) • ψ = μ₁ • (μ₁ • ψ) := mul_smul μ₁ μ₁ ψ
      _ = μ₁ • (pauliByAxis i).mulVec ψ := by rw [h₁]
      _ = (pauliByAxis i).mulVec (μ₁ • ψ) := by rw [Matrix.mulVec_smul]
      _ = (pauliByAxis i).mulVec ((pauliByAxis i).mulVec ψ) := by rw [h₁]
      _ = (pauliByAxis i * pauliByAxis i).mulVec ψ := by rw [Matrix.mulVec_mulVec]
      _ = ψ := by rw [pauliByAxis_mul_self i, Matrix.one_mulVec]
  have hsq₂ : (μ₂ * μ₂) • ψ = ψ := by
    calc
      (μ₂ * μ₂) • ψ = μ₂ • (μ₂ • ψ) := mul_smul μ₂ μ₂ ψ
      _ = μ₂ • (pauliByAxis j).mulVec ψ := by rw [h₂]
      _ = (pauliByAxis j).mulVec (μ₂ • ψ) := by rw [Matrix.mulVec_smul]
      _ = (pauliByAxis j).mulVec ((pauliByAxis j).mulVec ψ) := by rw [h₂]
      _ = (pauliByAxis j * pauliByAxis j).mulVec ψ := by rw [Matrix.mulVec_mulVec]
      _ = ψ := by rw [pauliByAxis_mul_self j, Matrix.one_mulVec]
  have h12 : (pauliByAxis i * pauliByAxis j).mulVec ψ = (μ₁ * μ₂) • ψ := by
    rw [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, h₁, smul_smul, mul_comm]
  have h21 : (pauliByAxis j * pauliByAxis i).mulVec ψ = (μ₁ * μ₂) • ψ := by
    rw [← Matrix.mulVec_mulVec, h₁, Matrix.mulVec_smul, h₂, smul_smul]
  have hsum : (pauliByAxis i * pauliByAxis j + pauliByAxis j * pauliByAxis i).mulVec ψ = 0 := by
    rw [pauliByAxis_anticomm hij, Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, h12, h21, ← add_smul] at hsum
  have hzero : (2 * μ₁ * μ₂) • ψ = 0 := by
    simpa [two_mul, add_mul] using hsum
  have hcoeff : 2 * μ₁ * μ₂ = 0 := (smul_eq_zero.mp hzero).resolve_right hψ
  rcases mul_eq_zero.mp hcoeff with h21_zero | hμ₂
  · rcases mul_eq_zero.mp h21_zero with h2 | hμ₁
    · norm_num at h2
    · rw [hμ₁, zero_mul, zero_smul] at hsq₁
      exact hψ hsq₁.symm
  · rw [hμ₂, zero_mul, zero_smul] at hsq₂
    exact hψ hsq₂.symm

end PauliCommutators

end Papers.arxiv_2511_04708
