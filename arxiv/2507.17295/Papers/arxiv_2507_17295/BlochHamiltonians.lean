module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengjie Yang, Ching Hua Lee, "Beyond
   symmetry protection: Robust feedback-enforced edge states in non-Hermitian stacked quantum
   spin Hall systems", arXiv:2507.17295 (v3), https://arxiv.org/abs/2507.17295v3, DOI:
   https://doi.org/10.1016/j.newton.2026.100726. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17295.LatticeModels
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Neg

/-!
# Momentum-Space Bloch Hamiltonians and Spectral Symmetries

This module formalizes the momentum-space Bloch Hamiltonians (`chernBlochHam`, `qshBlochHam`,
`stackedQshBlochHam`) of the non-Hermitian Chern layer, QSH bilayer, and four-layer stacked-QSH
system (Eqs. (1) and (3)), together with their QSH-swap intertwining symmetry
($H^\dagger \eta_{\mathrm{Bloch}} = \eta_{\mathrm{Bloch}} H$) and chiral-transpose spectral
inversion symmetry ($\chi_H(-X) = \chi_H(X)$) under standard Lean axioms.

## Main declarations

* `chernBlochHam`, `chernBlochHam_def`, `chernBlochHam_apply_zero_zero`,
  `chernBlochHam_apply_zero_one`, `chernBlochHam_apply_one_zero`, `chernBlochHam_apply_one_one`,
  `chernBlochHam_trace`, `chernBlochHam_det`, `chernBlochHam_charpoly`: single-layer Chern Bloch
  Hamiltonian and its algebraic invariants.
* `qshBlochHam`, `qshBlochHam_apply`, `stackedQshBlochHam`, `stackedQshBlochHam_apply`: QSH
  bilayer and four-layer stacked-QSH Bloch Hamiltonians.
* `blochSwapMetric`, `blochSwapMetric_apply`, `stackedQshBlochHam_swap_conjTranspose`,
  `stackedQshBlochHam_charpoly_map_conj`, `stackedQshBlochHam_charpoly_coeff_im`: QSH-swap
  intertwining symmetry and reality of characteristic polynomial coefficients.
* `stackedQshBlochHam_charpoly_even`: chiral-transpose spectral inversion symmetry across all 10
  real parameters.

## Source correspondence

* `arxiv_v3.tex`:
  * Eq. (1) (lines 169–176) & Eq. (3) (lines 194–201): `chernBlochHam`, `qshBlochHam`,
    `stackedQshBlochHam`, `stackedQshBlochHam_swap_conjTranspose`,
    `stackedQshBlochHam_charpoly_even`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Momentum-Space Bloch Hamiltonians and Spectral Symmetries -/

section BlochHamiltonians

/-- Momentum-space Bloch Hamiltonian of a single non-Hermitian Chern insulator layer (Eq. (1)):
$H_{\mathrm{Ch}}(\mathbf{k}, m, \gamma) =
P(m + \cos k_x + \cos k_y,\, i\gamma + \sin k_x,\, \sin k_y)$. -/
noncomputable def chernBlochHam (kx ky m γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat
    ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ)
    (Complex.I * γ + Real.sin kx)
    ((Real.sin ky : ℝ) : ℂ)

/-- Definitional expansion of `chernBlochHam` via `QuantumInformation.pauliVecMat`. -/
theorem chernBlochHam_def (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ =
      QuantumInformation.pauliVecMat
        ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ)
        (Complex.I * γ + Real.sin kx)
        ((Real.sin ky : ℝ) : ℂ) := by
  rfl

/-- Entry $(0, 0)$ of `chernBlochHam kx ky m γ` equals $\sin k_y$. -/
@[simp, grind =]
theorem chernBlochHam_apply_zero_zero (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ 0 0 = ((Real.sin ky : ℝ) : ℂ) := by
  simp [chernBlochHam_def]

/-- Entry $(0, 1)$ of `chernBlochHam kx ky m γ` equals
$(m + \cos k_x + \cos k_y) + \gamma - i \sin k_x$. -/
@[simp, grind =]
theorem chernBlochHam_apply_zero_one (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ 0 1 =
      ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) + γ - Complex.I * Real.sin kx := by
  rw [chernBlochHam_def, QuantumInformation.pauliVecMat_apply_zero_one]
  calc
    ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) - Complex.I * (Complex.I * γ + Real.sin kx)
        = ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) - (Complex.I * Complex.I) * γ -
            Complex.I * Real.sin kx := by ring
    _ = ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) + γ - Complex.I * Real.sin kx := by
          rw [Complex.I_mul_I]; ring

/-- Entry $(1, 0)$ of `chernBlochHam kx ky m γ` equals
$(m + \cos k_x + \cos k_y) - \gamma + i \sin k_x$. -/
@[simp, grind =]
theorem chernBlochHam_apply_one_zero (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ 1 0 =
      ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) - γ + Complex.I * Real.sin kx := by
  rw [chernBlochHam_def, QuantumInformation.pauliVecMat_apply_one_zero]
  calc
    ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) + Complex.I * (Complex.I * γ + Real.sin kx)
        = ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) + (Complex.I * Complex.I) * γ +
            Complex.I * Real.sin kx := by ring
    _ = ((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) - γ + Complex.I * Real.sin kx := by
          rw [Complex.I_mul_I]; ring

/-- Entry $(1, 1)$ of `chernBlochHam kx ky m γ` equals $-\sin k_y$. -/
@[simp, grind =]
theorem chernBlochHam_apply_one_one (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ 1 1 = -((Real.sin ky : ℝ) : ℂ) := by
  simp [chernBlochHam_def]

/-- Every single-layer Chern Bloch Hamiltonian is traceless:
$\mathrm{tr}\,H_{\mathrm{Ch}}(\mathbf{k}, m, \gamma) = 0$. -/
@[simp]
theorem chernBlochHam_trace (kx ky m γ : ℝ) : (chernBlochHam kx ky m γ).trace = 0 := by
  rw [chernBlochHam_def, QuantumInformation.pauliVecMat_trace]

/-- Determinant of the single-layer Chern Bloch Hamiltonian:
$\det H_{\mathrm{Ch}}(\mathbf{k}, m, \gamma) =
-\bigl((m + \cos k_x + \cos k_y)^2 + (i\gamma + \sin k_x)^2 + \sin^2 k_y\bigr)$. -/
theorem chernBlochHam_det (kx ky m γ : ℝ) :
    (chernBlochHam kx ky m γ).det =
      -(((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) ^ 2 +
        (Complex.I * γ + Real.sin kx) ^ 2 +
        ((Real.sin ky : ℝ) : ℂ) ^ 2) := by
  rw [chernBlochHam_def, QuantumInformation.pauliVecMat_det]

/-- Characteristic polynomial of the single-layer Chern Bloch Hamiltonian:
$\chi_{H_{\mathrm{Ch}}(\mathbf{k}, m, \gamma)}(X) =
X^2 - \bigl((m + \cos k_x + \cos k_y)^2 + (i\gamma + \sin k_x)^2 + \sin^2 k_y\bigr)$. -/
theorem chernBlochHam_charpoly (kx ky m γ : ℝ) :
    (chernBlochHam kx ky m γ).charpoly =
      Polynomial.X ^ 2 - Polynomial.C
        (((m + Real.cos kx + Real.cos ky : ℝ) : ℂ) ^ 2 +
          (Complex.I * γ + Real.sin kx) ^ 2 +
          ((Real.sin ky : ℝ) : ℂ) ^ 2) := by
  rw [chernBlochHam_def, QuantumInformation.pauliVecMat_charpoly]

/-- Momentum-space Bloch Hamiltonian of a two-layer non-Hermitian QSH bilayer (Eq. (1)):
$$H_{\mathrm{QSH}}(\mathbf{k}) = \begin{pmatrix}
  H_{\mathrm{Ch}}(\mathbf{k}, m_1, +\gamma) & \mu \mathbb{1}_2 \\
  \mu \mathbb{1}_2 & H_{\mathrm{Ch}}(\mathbf{k}, -m_2, -\gamma)
\end{pmatrix}.$$ -/
noncomputable def qshBlochHam (kx ky m₁ m₂ γ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b ↦
    if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then
      chernBlochHam kx ky m₁ γ (qshSpinIdx a) (qshSpinIdx b)
    else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
      chernBlochHam kx ky (-m₂) (-γ) (qshSpinIdx a) (qshSpinIdx b)
    else if qshLayerIdx a ≠ qshLayerIdx b ∧ qshSpinIdx a = qshSpinIdx b then
      (μ : ℂ)
    else 0

/-- Entrywise evaluation of `qshBlochHam`. -/
@[simp]
theorem qshBlochHam_apply (kx ky m₁ m₂ γ μ : ℝ) (a b : Fin 4) :
    qshBlochHam kx ky m₁ m₂ γ μ a b =
      if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then
        chernBlochHam kx ky m₁ γ (qshSpinIdx a) (qshSpinIdx b)
      else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
        chernBlochHam kx ky (-m₂) (-γ) (qshSpinIdx a) (qshSpinIdx b)
      else if qshLayerIdx a ≠ qshLayerIdx b ∧ qshSpinIdx a = qshSpinIdx b then
        (μ : ℂ)
      else 0 := by
  rfl

/-- Momentum-space Bloch Hamiltonian of the four-layer non-Hermitian stacked-QSH system (Eq. (3)):
$$H_{\mathrm{stacked-QSH}}(\mathbf{k}) = \begin{pmatrix}
  H_{\mathrm{QSH}}^{(1)}(\mathbf{k}) & \nu \sigma_x \otimes \mathbb{1}_2 \\
  \nu \sigma_x \otimes \mathbb{1}_2 & H_{\mathrm{QSH}}^{(2)}(\mathbf{k})
\end{pmatrix}.$$ -/
noncomputable def stackedQshBlochHam (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
      qshBlochHam kx ky m₁ m₂ γ₁ μ (stackQshIdx a) (stackQshIdx b)
    else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
      qshBlochHam kx ky m₃ m₄ γ₂ μ (stackQshIdx a) (stackQshIdx b)
    else if stackCopyIdx a ≠ stackCopyIdx b ∧
        stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
      (ν : ℂ)
    else 0

/-- Entrywise evaluation of `stackedQshBlochHam`. -/
@[simp]
theorem stackedQshBlochHam_apply (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (a b : Fin 8) :
    stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν a b =
      if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
        qshBlochHam kx ky m₁ m₂ γ₁ μ (stackQshIdx a) (stackQshIdx b)
      else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
        qshBlochHam kx ky m₃ m₄ γ₂ μ (stackQshIdx a) (stackQshIdx b)
      else if stackCopyIdx a ≠ stackCopyIdx b ∧
          stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then
        (ν : ℂ)
      else 0 := by
  rfl

/-- QSH-copy swap metric $\eta_{\mathrm{Bloch}} \in \mathrm{Mat}_{8 \times 8}(\mathbb{C})$
exchanging the two QSH copies ($a \mapsto (a + 4) \bmod 8$) in Bloch momentum space. -/
def blochSwapMetric : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦ if b = swapQshCopy a then 1 else 0

/-- Entrywise evaluation of `blochSwapMetric`. -/
@[simp, grind =]
theorem blochSwapMetric_apply (a b : Fin 8) :
    blochSwapMetric a b = if b = swapQshCopy a then 1 else 0 := by
  rfl

private lemma blochSwapMetric_isHermitian : blochSwapMetric.IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, blochSwapMetric_apply]
  have h2 : (a = swapQshCopy b) ↔ (b = swapQshCopy a) :=
    ⟨fun h ↦ by rw [h, swapQshCopy_involutive], fun h ↦ by rw [h, swapQshCopy_involutive]⟩
  split_ifs with ha hb hb
  · exact star_one ℂ
  · exact absurd (h2.mp ha) hb
  · exact absurd (h2.mpr hb) ha
  · exact star_zero ℂ

private lemma mul_blochSwapMetric_apply (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (A * blochSwapMetric) a b = A a (swapQshCopy b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapQshCopy b)]
  · simp [blochSwapMetric_apply, swapQshCopy_involutive]
  · intro y _ hy
    have hby : b ≠ swapQshCopy y := fun h ↦ hy (by rw [h, swapQshCopy_involutive])
    simp [blochSwapMetric_apply, hby]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blochSwapMetric_mul_apply (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (blochSwapMetric * A) a b = A (swapQshCopy a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapQshCopy a)]
  · simp [blochSwapMetric_apply]
  · intro y _ hy
    simp [blochSwapMetric_apply, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma blochSwapMetric_mul_self : blochSwapMetric * blochSwapMetric = 1 := by
  ext a b
  rw [blochSwapMetric_mul_apply, blochSwapMetric_apply, swapQshCopy_involutive, Matrix.one_apply]
  have h : (b = a) ↔ (a = b) := eq_comm
  simp only [h]

private lemma isUnit_blochSwapMetric : IsUnit blochSwapMetric :=
  isUnit_iff_exists.mpr ⟨blochSwapMetric, blochSwapMetric_mul_self, blochSwapMetric_mul_self⟩

private lemma conjTranspose_chernBlochHam (kx ky m γ : ℝ) :
    (chernBlochHam kx ky m γ)ᴴ = chernBlochHam kx ky m (-γ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.conjTranspose_apply, -Complex.ofReal_cos, -Complex.ofReal_sin, sub_eq_add_neg]

private lemma conjTranspose_qshBlochHam (kx ky m₁ m₂ γ μ : ℝ) :
    (qshBlochHam kx ky m₁ m₂ γ μ)ᴴ = qshBlochHam kx ky m₁ m₂ (-γ) μ := by
  have hc1 := conjTranspose_chernBlochHam kx ky m₁ γ
  have hc2 := conjTranspose_chernBlochHam kx ky (-m₂) (-γ)
  ext a b
  simp only [Matrix.conjTranspose_apply, qshBlochHam_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    exact congrFun (congrFun hc1 (qshSpinIdx a)) (qshSpinIdx b)
  · simp only [ha, hb, zero_ne_one, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hss : qshSpinIdx a = qshSpinIdx b <;> simp [hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hss : qshSpinIdx a = qshSpinIdx b <;> simp [hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte, neg_neg]
    rw [neg_neg] at hc2
    exact congrFun (congrFun hc2 (qshSpinIdx a)) (qshSpinIdx b)

private lemma conjTranspose_stackedQshBlochHam (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)ᴴ =
      stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ (-γ₁) (-γ₂) μ ν := by
  have hq1 := conjTranspose_qshBlochHam kx ky m₁ m₂ γ₁ μ
  have hq2 := conjTranspose_qshBlochHam kx ky m₃ m₄ γ₂ μ
  ext a b
  simp only [Matrix.conjTranspose_apply, stackedQshBlochHam_apply]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    exact congrFun (congrFun hq1 (stackQshIdx a)) (stackQshIdx b)
  · simp only [ha, hb, zero_ne_one, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hcc, hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_false, ↓reduceIte, ne_eq, not_false_eq_true, true_and]
    by_cases hcc : stackChernIdx a = stackChernIdx b <;>
      by_cases hss : stackSpinIdx a = stackSpinIdx b <;>
      simp [hcc, hss, eq_comm]
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte]
    exact congrFun (congrFun hq2 (stackQshIdx a)) (stackQshIdx b)

/-- For matching QSH-pair masses $(m_1, m_2, m_1, m_2)$ and opposite NHSE parameters
$(\gamma, -\gamma)$, `blochSwapMetric` is Hermitian and invertible and intertwines the
$8 \times 8$ Bloch Hamiltonian `stackedQshBlochHam` with its conjugate transpose at every Bloch
momentum $\mathbf{k} \in \mathbb{R}^2$: $H^\dagger \eta_{\mathrm{Bloch}} = \eta_{\mathrm{Bloch}} H$.
-/
theorem stackedQshBlochHam_swap_conjTranspose (kx ky m₁ m₂ γ μ ν : ℝ) :
    blochSwapMetric.IsHermitian ∧ IsUnit blochSwapMetric ∧
      (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν)ᴴ * blochSwapMetric =
        blochSwapMetric * stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν := by
  refine ⟨blochSwapMetric_isHermitian, isUnit_blochSwapMetric, ?_⟩
  ext a b
  rw [mul_blochSwapMetric_apply, blochSwapMetric_mul_apply, conjTranspose_stackedQshBlochHam]
  simp only [stackedQshBlochHam_apply, stackCopyIdx_swapQshCopy, stackQshIdx_swapQshCopy,
    stackChernIdx_swapQshCopy, stackSpinIdx_swapQshCopy, neg_neg]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb <;>
    simp [ha, hb]

/-- Characteristic polynomial of `stackedQshBlochHam` with matching QSH masses and opposite NHSE
is invariant under complex conjugation. -/
theorem stackedQshBlochHam_charpoly_map_conj (kx ky m₁ m₂ γ μ ν : ℝ) :
    (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly.map (starRingEnd ℂ) =
      (stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly := by
  set H := stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν
  obtain ⟨_, hη, hinter⟩ := stackedQshBlochHam_swap_conjTranspose kx ky m₁ m₂ γ μ ν
  have hd : IsUnit blochSwapMetric.det := (Matrix.isUnit_iff_isUnit_det _).mp hη
  have hconj : Hᴴ = blochSwapMetric * H * blochSwapMetric⁻¹ := by
    calc Hᴴ = Hᴴ * (blochSwapMetric * blochSwapMetric⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
      _ = (Hᴴ * blochSwapMetric) * blochSwapMetric⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = blochSwapMetric * H * blochSwapMetric⁻¹ := by rw [hinter]
  have hcpH : Hᴴ.charpoly = H.charpoly.map (starRingEnd ℂ) := by
    change (Hᵀ.map (starRingEnd ℂ)).charpoly = H.charpoly.map (starRingEnd ℂ)
    rw [Matrix.charpoly_map, Matrix.charpoly_transpose]
  rw [← hcpH, hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

/-- Every coefficient of `(stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly` is
purely real ($\mathrm{Im} = 0$). -/
theorem stackedQshBlochHam_charpoly_coeff_im (kx ky m₁ m₂ γ μ ν : ℝ) (k : ℕ) :
    ((stackedQshBlochHam kx ky m₁ m₂ m₁ m₂ γ (-γ) μ ν).charpoly.coeff k).im = 0 := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff k)
    (stackedQshBlochHam_charpoly_map_conj kx ky m₁ m₂ γ μ ν)
  rw [Polynomial.coeff_map, starRingEnd_apply] at h
  exact Complex.conj_eq_iff_im.mp h

/-- Chiral-transpose involution $J = \mathrm{diag}(1, -1, 1, -1) \otimes \sigma_y$ in
$\mathrm{Mat}_{8 \times 8}(\mathbb{C})$ satisfying $J H(\mathbf{k})^{\mathsf{T}} = -H(\mathbf{k}) J$
across all $10$ real parameters. -/
private noncomputable def chiralTransposeInvolution : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b then
      (if stackChernIdx a = 0 then (1 : ℂ) else -1) *
        QuantumInformation.pauliYMat (stackSpinIdx a) (stackSpinIdx b)
    else 0

private def spinFlip2 (s : Fin 2) : Fin 2 :=
  if s = 0 then 1 else 0

private def spinFlip8 (a : Fin 8) : Fin 8 :=
  ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩

private lemma spinFlip8_involutive (a : Fin 8) : spinFlip8 (spinFlip8 a) = a := by
  fin_cases a <;> rfl

private lemma stackCopyIdx_spinFlip8 (a : Fin 8) :
    stackCopyIdx (spinFlip8 a) = stackCopyIdx a := by
  fin_cases a <;> rfl

private lemma stackChernIdx_spinFlip8 (a : Fin 8) :
    stackChernIdx (spinFlip8 a) = stackChernIdx a := by
  fin_cases a <;> rfl

private lemma stackSpinIdx_spinFlip8 (a : Fin 8) :
    stackSpinIdx (spinFlip8 a) = spinFlip2 (stackSpinIdx a) := by
  fin_cases a <;> rfl

private lemma qshLayerIdx_stackQshIdx (a : Fin 8) :
    qshLayerIdx (stackQshIdx a) = stackChernIdx a := by
  fin_cases a <;> rfl

private lemma qshSpinIdx_stackQshIdx (a : Fin 8) :
    qshSpinIdx (stackQshIdx a) = stackSpinIdx a := by
  fin_cases a <;> rfl

private lemma spinFlip2_ne_self (s : Fin 2) : spinFlip2 s ≠ s := by
  fin_cases s <;> decide

private lemma eq_spinFlip2_iff (s t : Fin 2) : t = spinFlip2 s ↔ s ≠ t := by
  fin_cases s <;> fin_cases t <;> decide

private lemma chernSign_ne {c₁ c₂ : Fin 2} (hc : c₁ ≠ c₂) :
    (if c₁ = 0 then (1 : ℂ) else -1) = -(if c₂ = 0 then (1 : ℂ) else -1) := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp_all

private lemma spinSign_ne {s₁ s₂ : Fin 2} (hs : s₁ ≠ s₂) :
    (if s₁ = 0 then -Complex.I else Complex.I) =
      -(if s₂ = 0 then -Complex.I else Complex.I) := by
  fin_cases s₁ <;> fin_cases s₂ <;> simp_all

private lemma pauliYMat_apply_eq (s t : Fin 2) :
    QuantumInformation.pauliYMat s t =
      if s ≠ t then (if s = 0 then -Complex.I else Complex.I) else 0 := by
  fin_cases s <;> fin_cases t <;> simp

private lemma eq_spinFlip8_iff (a b : Fin 8) :
    b = spinFlip8 a ↔
      stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b ∧
        stackSpinIdx a ≠ stackSpinIdx b := by
  simp only [Fin.ext_iff, ne_eq]
  change b.val = 2 * (a.val / 2) + (1 - a.val % 2) ↔
    a.val / 4 = b.val / 4 ∧ (a.val / 2) % 2 = (b.val / 2) % 2 ∧ ¬ a.val % 2 = b.val % 2
  omega

private lemma chiralTransposeInvolution_apply_eq (a b : Fin 8) :
    chiralTransposeInvolution a b =
      if b = spinFlip8 a then
        (if stackChernIdx a = 0 then (1 : ℂ) else -1) *
          (if stackSpinIdx a = 0 then -Complex.I else Complex.I)
      else 0 := by
  simp only [chiralTransposeInvolution, Matrix.of_apply, pauliYMat_apply_eq, eq_spinFlip8_iff]
  by_cases h1 : stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b
  · by_cases h2 : stackSpinIdx a ≠ stackSpinIdx b
    · simp [h1.1, h1.2, h2]
    · simp [h1.1, h1.2, h2]
  · have h3 : ¬ (stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b ∧
        stackSpinIdx a ≠ stackSpinIdx b) := fun h ↦ h1 ⟨h.1, h.2.1⟩
    simp only [h1, h3, ↓reduceIte]

private lemma chiralTransposeInvolution_apply_spinFlip8 (a : Fin 8) :
    chiralTransposeInvolution a (spinFlip8 a) =
      (if stackChernIdx a = 0 then (1 : ℂ) else -1) *
        (if stackSpinIdx a = 0 then -Complex.I else Complex.I) := by
  rw [chiralTransposeInvolution_apply_eq]
  simp

private lemma chiralTransposeInvolution_sq :
    chiralTransposeInvolution * chiralTransposeInvolution = 1 := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (spinFlip8 a)]
  · rw [chiralTransposeInvolution_apply_spinFlip8, chiralTransposeInvolution_apply_eq,
      spinFlip8_involutive, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab
      rcases Fin.exists_fin_two.mp ⟨stackChernIdx a, rfl⟩ with hc | hc <;>
        rcases Fin.exists_fin_two.mp ⟨stackSpinIdx a, rfl⟩ with hs | hs <;>
        simp [stackChernIdx_spinFlip8, stackSpinIdx_spinFlip8, spinFlip2, hc, hs]
    · have hba : b ≠ a := Ne.symm hab
      simp [hab, hba]
  · intro x _ hx
    rw [chiralTransposeInvolution_apply_eq]
    simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma chernBlochHam_spinFlip_intertwine (kx ky m γ : ℝ) (s t : Fin 2) :
    (if s = 0 then -Complex.I else Complex.I) *
        chernBlochHam kx ky m γ t (spinFlip2 s) =
      (if t = 0 then -Complex.I else Complex.I) *
        chernBlochHam kx ky m γ s (spinFlip2 t) := by
  fin_cases s <;> fin_cases t <;> simp [spinFlip2]

private lemma qshBlochHam_spinFlip_intertwine (kx ky m₁ m₂ γ μ : ℝ) (a b : Fin 8) :
    (if stackChernIdx a = 0 then (1 : ℂ) else -1) *
        (if stackSpinIdx a = 0 then -Complex.I else Complex.I) *
        qshBlochHam kx ky m₁ m₂ γ μ (stackQshIdx b) (stackQshIdx (spinFlip8 a)) =
      (if stackChernIdx b = 0 then (1 : ℂ) else -1) *
        (if stackSpinIdx b = 0 then -Complex.I else Complex.I) *
        qshBlochHam kx ky m₁ m₂ γ μ (stackQshIdx a) (stackQshIdx (spinFlip8 b)) := by
  simp only [qshBlochHam_apply, qshLayerIdx_stackQshIdx, qshSpinIdx_stackQshIdx,
    stackChernIdx_spinFlip8, stackSpinIdx_spinFlip8]
  rcases Fin.exists_fin_two.mp ⟨stackChernIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackChernIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte, one_mul]
    exact chernBlochHam_spinFlip_intertwine kx ky m₁ γ (stackSpinIdx a) (stackSpinIdx b)
  · by_cases hs : stackSpinIdx a = stackSpinIdx b
    · simp [ha, hb, eq_spinFlip2_iff, hs]
    · have hs' : stackSpinIdx b ≠ stackSpinIdx a := Ne.symm hs
      simp [ha, hb, eq_spinFlip2_iff, hs, hs', spinSign_ne hs]
      split_ifs <;> ring
  · by_cases hs : stackSpinIdx a = stackSpinIdx b
    · simp [ha, hb, eq_spinFlip2_iff, hs]
    · have hs' : stackSpinIdx b ≠ stackSpinIdx a := Ne.symm hs
      simp [ha, hb, eq_spinFlip2_iff, hs, hs', spinSign_ne hs]
      split_ifs <;> ring
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte]
    rw [mul_assoc, mul_assoc, chernBlochHam_spinFlip_intertwine]

private lemma chiralTransposeInvolution_intertwine (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    chiralTransposeInvolution * (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν)ᵀ =
      -(stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) * chiralTransposeInvolution := by
  let H := stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν
  ext a b
  have hlhs : (chiralTransposeInvolution * Hᵀ) a b =
      chiralTransposeInvolution a (spinFlip8 a) * H b (spinFlip8 a) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (spinFlip8 a)]
    · rfl
    · intro x _ hx
      rw [chiralTransposeInvolution_apply_eq]
      simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (-H * chiralTransposeInvolution) a b =
      -H a (spinFlip8 b) * chiralTransposeInvolution (spinFlip8 b) b := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (spinFlip8 b)]
    · rfl
    · intro x _ hx
      have hbx : b ≠ spinFlip8 x := fun h ↦ hx (by rw [h, spinFlip8_involutive])
      rw [chiralTransposeInvolution_apply_eq]
      simp [hbx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hJ_right : chiralTransposeInvolution (spinFlip8 b) b =
      -((if stackChernIdx b = 0 then (1 : ℂ) else -1) *
        (if stackSpinIdx b = 0 then -Complex.I else Complex.I)) := by
    have h1 := chiralTransposeInvolution_apply_spinFlip8 (spinFlip8 b)
    rw [spinFlip8_involutive, stackChernIdx_spinFlip8, stackSpinIdx_spinFlip8] at h1
    rw [h1, spinSign_ne (spinFlip2_ne_self (stackSpinIdx b)), mul_neg]
  rw [hlhs, hrhs, chiralTransposeInvolution_apply_spinFlip8, hJ_right, neg_mul_neg,
    mul_comm (H a (spinFlip8 b))]
  simp only [H, stackedQshBlochHam_apply, stackCopyIdx_spinFlip8, stackChernIdx_spinFlip8,
    stackSpinIdx_spinFlip8]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, and_self, ↓reduceIte]
    exact qshBlochHam_spinFlip_intertwine kx ky m₁ m₂ γ₁ μ a b
  · by_cases hc : stackChernIdx a = stackChernIdx b
    · simp [ha, hb, hc]
    · by_cases hs : stackSpinIdx a = stackSpinIdx b
      · simp [ha, hb, eq_spinFlip2_iff, hs]
      · have hc' : stackChernIdx b ≠ stackChernIdx a := Ne.symm hc
        have hs' : stackSpinIdx b ≠ stackSpinIdx a := Ne.symm hs
        simp [ha, hb, eq_spinFlip2_iff, hc, hc', hs, hs', chernSign_ne hc, spinSign_ne hs]
        split_ifs <;> ring
  · by_cases hc : stackChernIdx a = stackChernIdx b
    · simp [ha, hb, hc]
    · by_cases hs : stackSpinIdx a = stackSpinIdx b
      · simp [ha, hb, eq_spinFlip2_iff, hs]
      · have hc' : stackChernIdx b ≠ stackChernIdx a := Ne.symm hc
        have hs' : stackSpinIdx b ≠ stackSpinIdx a := Ne.symm hs
        simp [ha, hb, eq_spinFlip2_iff, hc, hc', hs, hs', chernSign_ne hc, spinSign_ne hs]
        split_ifs <;> ring
  · simp only [ha, hb, one_ne_zero, and_self, ↓reduceIte]
    exact qshBlochHam_spinFlip_intertwine kx ky m₃ m₄ γ₂ μ a b

private lemma coeff_comp_neg_X (p : Polynomial ℂ) (n : ℕ) :
    (p.comp (-Polynomial.X)).coeff n = (-1 : ℂ) ^ n * p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
      rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, mul_add]
  | monomial m a =>
      have hneg1 : (-1 : Polynomial ℂ) ^ m = Polynomial.C ((-1 : ℂ) ^ m) := by simp
      rw [Polynomial.monomial_comp, neg_pow, hneg1, ← mul_assoc, ← Polynomial.C_mul,
        Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      simp_rw [Finsupp.single_apply]
      split_ifs with hmn
      · subst hmn
        ring
      · simp

private lemma charpoly_coeff_odd_eq_zero_of_intertwine (H : Matrix (Fin 8) (Fin 8) ℂ)
    (hinter : chiralTransposeInvolution * Hᵀ = -H * chiralTransposeInvolution) (k : ℕ) :
    H.charpoly.coeff (2 * k + 1) = 0 := by
  let u : (Matrix (Fin 8) (Fin 8) ℂ)ˣ :=
    ⟨chiralTransposeInvolution, chiralTransposeInvolution,
      chiralTransposeInvolution_sq, chiralTransposeInvolution_sq⟩
  have hsim : (↑u : Matrix (Fin 8) (Fin 8) ℂ) * Hᵀ * (↑u⁻¹ : Matrix (Fin 8) (Fin 8) ℂ) = -H := by
    change chiralTransposeInvolution * Hᵀ * chiralTransposeInvolution = -H
    rw [hinter, Matrix.mul_assoc, chiralTransposeInvolution_sq, Matrix.mul_one]
  have hcp_neg : (-H).charpoly = H.charpoly := by
    rw [← hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul,
      Matrix.charpoly_transpose]
  have hcomp : H.charpoly.comp (-Polynomial.X) = H.charpoly := by
    have hneg := Matrix.charpoly_neg H
    rw [Fintype.card_fin] at hneg
    norm_num at hneg
    exact hneg.symm.trans hcp_neg
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff (2 * k + 1)) hcomp
  rw [coeff_comp_neg_X, Odd.neg_one_pow (⟨k, rfl⟩ : Odd (2 * k + 1)), neg_one_mul] at hcoeff
  have h2 : (2 : ℂ) * H.charpoly.coeff (2 * k + 1) = 0 := by
    have hsum := congrArg (· + H.charpoly.coeff (2 * k + 1)) hcoeff
    rw [neg_add_cancel, ← two_mul] at hsum
    exact hsum.symm
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Spectral inversion symmetry across all 10 parameters**:
For arbitrary $(k_x, k_y, m_1, m_2, m_3, m_4, \gamma_1, \gamma_2, \mu, \nu) \in \mathbb{R}^{10}$,
$\chi_{H_{\mathrm{stacked-QSH}}(\mathbf{k})}(-X) = \chi_{H_{\mathrm{stacked-QSH}}(\mathbf{k})}(X)$,
so every odd-degree coefficient of the characteristic polynomial vanishes identically. -/
theorem stackedQshBlochHam_charpoly_even (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (k : ℕ) :
    (stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν).charpoly.coeff (2 * k + 1) = 0 :=
  charpoly_coeff_odd_eq_zero_of_intertwine _
    (chiralTransposeInvolution_intertwine kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) k

end BlochHamiltonians

end Papers.arxiv_2507_17295
