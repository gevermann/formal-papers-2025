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

public import Papers.arxiv_2507_17295.PointGapWinding

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Principal-Layer Decomposition, Surface Green's Function, and Edge Winding Refutation

This module formalizes the principal-layer decomposition, semi-infinite surface Green's function,
Sancho–Rubio iterative scheme, slab reflection-swap symmetry, Schur-complement determinant parity,
and exact refutation of $\omega_{\mathrm{edge}}(E_\ast = 0) = 2$ from Main text line 204 and
Supplemental Material Section S5 (`arxiv_v3.tex`, lines 1555–1658)
under standard Lean axioms.

## Formalization notes

* **Supplemental Material Section S5, Eq. (`eq:supp_pl`) prose (line 1571, `arXiv:2507.17295v3`)**:
  Setting $k_y = 0$ in $H_{\mathrm{stacked-QSH}}(k_x, k_y)$ retains
  $T + T^\dagger = \mathbb{1}_4 \otimes \sigma_x \neq 0$, which differs from the true
  $k_y$-independent principal-layer onsite block `stackedOnsiteY`
  (`erratum_sec_S5_onsite_ky_zero_ne`).
* **Main text (line 204) & Supplemental Material Section S5, Eq. (`eq:supp_w_results`) (lines
  1648–1653, `arXiv:2507.17295v3`)**: For any symmetric stacked-QSH parameters
  $(m_1 = m_3, m_2 = m_4, \gamma_1 = -\gamma_2)$, the unitary involution `slabReflSwap Ny` maps
  `principalSlabHam Ny (H₀ kx) stackedHopY` to `principalSlabHam Ny (H₀ (-kx)) stackedHopY` for
  both `stackedOnsiteY` and the literal $k_y = 0$ onsite block `stackedQshBlochHam · 0`. By Schur
  complementation, $\det g_{s, N_y+1}^{-1}(k_x, z)$ and every $N_y \to \infty$ limit thereof are
  even in $k_x$, forcing both continuous and symmetric-grid discretized edge point-gap windings to
  vanish ($\omega_{\mathrm{edge}} = 0 \neq 2$; `erratum_sec_S5_finiteSlab_edgeWinding_ne_two`,
  `erratum_sec_S5_limit_edgeWinding_ne_two`, `erratum_sec_S5_benchmark_witness`).
-/

public section

namespace Papers.arxiv_2507_17295

open scoped ComplexOrder Matrix

/-! ### Section 1: Principal-Layer Decomposition & Literal $k_y = 0$ Onsite Discrepancy -/

section PrincipalLayerDecomposition

/-- Single-layer forward $y$-hopping block $T = \frac{1}{2}(\sigma_x - i\sigma_z)$ (Eq.
`eq:supp_T_def`). -/
noncomputable def principalHopY2 : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) •
    (QuantumInformation.pauliXMat.map Complex.ofReal -
      Complex.I • QuantumInformation.pauliZMat.map Complex.ofReal)

/-- Definitional expansion of `principalHopY2`. -/
theorem principalHopY2_def :
    principalHopY2 =
      (1 / 2 : ℂ) •
        (QuantumInformation.pauliXMat.map Complex.ofReal -
          Complex.I • QuantumInformation.pauliZMat.map Complex.ofReal) := by
  rfl

/-- `principalHopY2` coincides with `chernHopPlusY`. -/
theorem principalHopY2_eq_chernHopPlusY : principalHopY2 = chernHopPlusY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principalHopY2_def, QuantumInformation.pauliXMat_apply_zero_zero,
      QuantumInformation.pauliXMat_apply_zero_one, QuantumInformation.pauliXMat_apply_one_zero,
      QuantumInformation.pauliXMat_apply_one_one, QuantumInformation.pauliZMat_apply_zero_zero,
      QuantumInformation.pauliZMat_apply_zero_one, QuantumInformation.pauliZMat_apply_one_zero,
      QuantumInformation.pauliZMat_apply_one_one] <;> ring

/-- Exact Fourier identity (Eq. `eq:supp_T_def`):
$\cos k_y\,\sigma_x + \sin k_y\,\sigma_z = e^{ik_y} T + e^{-ik_y} T^\dagger$. -/
theorem principalHopY2_fourier_eq (ky : ℝ) :
    (Real.cos ky : ℂ) • QuantumInformation.pauliXMat.map Complex.ofReal +
        (Real.sin ky : ℂ) • QuantumInformation.pauliZMat.map Complex.ofReal =
      Complex.exp (Complex.I * ky) • principalHopY2 +
        Complex.exp (-Complex.I * ky) • principalHopY2ᴴ := by
  have he1 : Complex.exp (Complex.I * ky) = (Real.cos ky : ℂ) + (Real.sin ky : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he2 : Complex.exp (-(Complex.I * ky)) =
      (Real.cos ky : ℂ) - (Real.sin ky : ℂ) * Complex.I := by
    rw [show -(Complex.I * (ky : ℂ)) = (-(ky : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [principalHopY2_eq_chernHopPlusY, Matrix.conjTranspose_apply, neg_mul, he1, he2,
      QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
      QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
      QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
      QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one]
  · linear_combination (Complex.sin (ky : ℂ)) * Complex.I_sq
  · ring
  · ring
  · linear_combination -(Complex.sin (ky : ℂ)) * Complex.I_sq

/-- Eight-component forward $y$-hopping block $\mathbb{1}_4 \otimes T$ (Eq. `eq:supp_pl`). -/
noncomputable def stackedHopY : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b then
      principalHopY2 (stackSpinIdx a) (stackSpinIdx b)
    else 0

/-- Entrywise evaluation of `stackedHopY`. -/
@[simp]
theorem stackedHopY_apply (a b : Fin 8) :
    stackedHopY a b =
      if stackCopyIdx a = stackCopyIdx b ∧ stackChernIdx a = stackChernIdx b then
        principalHopY2 (stackSpinIdx a) (stackSpinIdx b)
      else 0 := by
  rfl

/-- True $k_y$-independent single-layer Chern onsite block $H_{0,\mathrm{Ch}}(k_x, m, \gamma)$. -/
noncomputable def chernOnsiteY (kx m γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  QuantumInformation.pauliVecMat ((m + Real.cos kx : ℝ) : ℂ) (Complex.I * γ + Real.sin kx) 0

/-- Definitional expansion of `chernOnsiteY`. -/
theorem chernOnsiteY_def (kx m γ : ℝ) :
    chernOnsiteY kx m γ =
      QuantumInformation.pauliVecMat
        ((m + Real.cos kx : ℝ) : ℂ) (Complex.I * γ + Real.sin kx) 0 := by
  rfl

/-- True $k_y$-independent QSH bilayer onsite block along a $y$-principal layer. -/
noncomputable def qshOnsiteY (kx m₁ m₂ γ μ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun a b ↦
    if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then chernOnsiteY kx m₁ γ (qshSpinIdx a) (qshSpinIdx b)
    else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
      chernOnsiteY kx (-m₂) (-γ) (qshSpinIdx a) (qshSpinIdx b)
    else if qshLayerIdx a ≠ qshLayerIdx b ∧ qshSpinIdx a = qshSpinIdx b then (μ : ℂ)
    else 0

/-- Entrywise evaluation of `qshOnsiteY`. -/
@[simp]
theorem qshOnsiteY_apply (kx m₁ m₂ γ μ : ℝ) (a b : Fin 4) :
    qshOnsiteY kx m₁ m₂ γ μ a b =
      if qshLayerIdx a = 0 ∧ qshLayerIdx b = 0 then
        chernOnsiteY kx m₁ γ (qshSpinIdx a) (qshSpinIdx b)
      else if qshLayerIdx a = 1 ∧ qshLayerIdx b = 1 then
        chernOnsiteY kx (-m₂) (-γ) (qshSpinIdx a) (qshSpinIdx b)
      else if qshLayerIdx a ≠ qshLayerIdx b ∧ qshSpinIdx a = qshSpinIdx b then (μ : ℂ)
      else 0 := by
  rfl

/-- True $k_y$-independent $8 \times 8$ stacked-QSH principal-layer onsite block $H_0(k_x)$. -/
noncomputable def stackedOnsiteY (kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦
    if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
      qshOnsiteY kx m₁ m₂ γ₁ μ (stackQshIdx a) (stackQshIdx b)
    else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
      qshOnsiteY kx m₃ m₄ γ₂ μ (stackQshIdx a) (stackQshIdx b)
    else if stackCopyIdx a ≠ stackCopyIdx b ∧
        stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then (ν : ℂ)
    else 0

/-- Entrywise evaluation of `stackedOnsiteY`. -/
@[simp]
theorem stackedOnsiteY_apply (kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) (a b : Fin 8) :
    stackedOnsiteY kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν a b =
      if stackCopyIdx a = 0 ∧ stackCopyIdx b = 0 then
        qshOnsiteY kx m₁ m₂ γ₁ μ (stackQshIdx a) (stackQshIdx b)
      else if stackCopyIdx a = 1 ∧ stackCopyIdx b = 1 then
        qshOnsiteY kx m₃ m₄ γ₂ μ (stackQshIdx a) (stackQshIdx b)
      else if stackCopyIdx a ≠ stackCopyIdx b ∧
          stackChernIdx a ≠ stackChernIdx b ∧ stackSpinIdx a = stackSpinIdx b then (ν : ℂ)
      else 0 := by
  rfl

private lemma chernBlochHam_eq_onsiteY_add_fourier (kx ky m γ : ℝ) :
    chernBlochHam kx ky m γ =
      chernOnsiteY kx m γ +
        Complex.exp (Complex.I * ky) • principalHopY2 +
        Complex.exp (-Complex.I * ky) • principalHopY2ᴴ := by
  rw [add_assoc, ← principalHopY2_fourier_eq ky, chernBlochHam_def, chernOnsiteY_def,
    QuantumInformation.pauliVecMat_def, QuantumInformation.pauliVecMat_def]
  push_cast; simp only [add_smul, zero_smul, add_zero]; abel

private lemma qshLayerIdx_stackQshIdx (a : Fin 8) :
    qshLayerIdx (stackQshIdx a) = stackChernIdx a := by
  fin_cases a <;> rfl

private lemma qshSpinIdx_stackQshIdx (a : Fin 8) :
    qshSpinIdx (stackQshIdx a) = stackSpinIdx a := by
  fin_cases a <;> rfl

private lemma qshBlochHam_entry_fourier (kx ky m₁ m₂ γ μ : ℝ) (i j : Fin 4) :
    qshBlochHam kx ky m₁ m₂ γ μ i j =
      qshOnsiteY kx m₁ m₂ γ μ i j +
        (if qshLayerIdx i = qshLayerIdx j then
          Complex.exp (Complex.I * ky) * principalHopY2 (qshSpinIdx i) (qshSpinIdx j) +
            Complex.exp (-Complex.I * ky) * principalHopY2ᴴ (qshSpinIdx i) (qshSpinIdx j)
        else 0) := by
  have hc (m g : ℝ) (s t : Fin 2) :
      chernBlochHam kx ky m g s t =
        chernOnsiteY kx m g s t +
          (Complex.exp (Complex.I * ky) * principalHopY2 s t +
            Complex.exp (-Complex.I * ky) * principalHopY2ᴴ s t) := by
    have h := congrFun (congrFun (chernBlochHam_eq_onsiteY_add_fourier kx ky m g) s) t
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_assoc] using h
  simp only [qshBlochHam_apply, qshOnsiteY_apply]
  rcases Fin.exists_fin_two.mp ⟨qshLayerIdx i, rfl⟩ with hi | hi <;>
    rcases Fin.exists_fin_two.mp ⟨qshLayerIdx j, rfl⟩ with hj | hj <;>
    simp [hi, hj, hc]

/-- Exact principal-layer Fourier decomposition along $y$ (Eqs. `eq:supp_pl`, `eq:supp_T_def`):
$H_{\mathrm{stacked-QSH}}(k_x, k_y) = H_0(k_x) + e^{ik_y} T + e^{-ik_y} T^\dagger$. -/
theorem stackedQshBlochHam_eq_principalLayer_fourier (kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    stackedQshBlochHam kx ky m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν =
      stackedOnsiteY kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν +
        Complex.exp (Complex.I * ky) • stackedHopY +
        Complex.exp (-Complex.I * ky) • stackedHopYᴴ := by
  ext a b
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
    stackedQshBlochHam_apply, stackedOnsiteY_apply, stackedHopY_apply, smul_eq_mul]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb
  · simp only [ha, hb, ↓reduceIte, and_self, true_and, eq_comm]
    rw [qshBlochHam_entry_fourier, qshLayerIdx_stackQshIdx, qshLayerIdx_stackQshIdx,
      qshSpinIdx_stackQshIdx, qshSpinIdx_stackQshIdx]
    by_cases hc : stackChernIdx a = stackChernIdx b
    · simp [hc, eq_comm, Matrix.conjTranspose_apply, add_assoc]
    · simp [hc, eq_comm]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp only [ha, hb, ↓reduceIte, one_ne_zero, and_self, true_and]
    rw [qshBlochHam_entry_fourier, qshLayerIdx_stackQshIdx, qshLayerIdx_stackQshIdx,
      qshSpinIdx_stackQshIdx, qshSpinIdx_stackQshIdx]
    by_cases hc : stackChernIdx a = stackChernIdx b
    · simp [hc, eq_comm, Matrix.conjTranspose_apply, add_assoc]
    · simp [hc, eq_comm]

/-- Refutation of the literal $k_y = 0$ onsite prescription (`arxiv_v3.tex:1571`): setting
$k_y = 0$ adds $T + T^\dagger = \mathbb{1}_4 \otimes \sigma_x \neq 0$, so
$H_{\mathrm{stacked-QSH}}(k_x, 0) \neq H_0(k_x)$ for all parameters and momenta $k_x$. -/
theorem erratum_sec_S5_onsite_ky_zero_ne (kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν : ℝ) :
    stackedQshBlochHam kx 0 m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν ≠
      stackedOnsiteY kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν := fun heq ↦ by
  have hdiff : Complex.exp (Complex.I * (0 : ℝ)) • stackedHopY +
      Complex.exp (-Complex.I * (0 : ℝ)) • stackedHopYᴴ = 0 := by
    have h := stackedQshBlochHam_eq_principalLayer_fourier kx 0 m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν
    rw [heq, add_assoc] at h
    exact add_left_cancel (a :=
      stackedOnsiteY kx m₁ m₂ m₃ m₄ γ₁ γ₂ μ ν) (by rw [add_zero]; exact h.symm)
  have h01 := congrFun (congrFun hdiff 0) 1
  simp [stackedHopY_apply, stackCopyIdx_def, stackChernIdx_def, stackSpinIdx_def,
    principalHopY2_eq_chernHopPlusY, Matrix.conjTranspose_apply] at h01

end PrincipalLayerDecomposition

/-! ### Section 2: Surface Green's Function, Schur Parity,
  & Refutation of $\omega_{\mathrm{edge}}(0) = 2$ -/

section SurfaceGreenAndRefutation

/-- $N_y$-layer principal-layer slab Hamiltonian (Eq. `eq:supp_pl` truncated to `Fin Ny`) with
onsite blocks $H_0$, superdiagonal $(y, y+1)$ blocks $T$, and subdiagonal $(y+1, y)$ blocks
$T^\dagger$. -/
def principalSlabHam (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) :
    Matrix (Fin Ny × Fin 8) (Fin Ny × Fin 8) ℂ :=
  Matrix.of fun (y, a) (y', b) ↦
    if y = y' then H₀ a b
    else if y'.val = y.val + 1 then T a b
    else if y.val = y'.val + 1 then Tᴴ a b
    else 0

/-- Entrywise evaluation of `principalSlabHam`. -/
@[simp]
theorem principalSlabHam_apply (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ)
    (y y' : Fin Ny) (a b : Fin 8) :
    principalSlabHam Ny H₀ T (y, a) (y', b) =
      if y = y' then H₀ a b
      else if y'.val = y.val + 1 then T a b
      else if y.val = y'.val + 1 then Tᴴ a b
      else 0 := by
  rfl

/-- Surface Green's function self-consistent Dyson equation (Eq. `eq:supp_gs_def`). -/
def IsSurfaceGreenFn (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (g : Matrix (Fin 8) (Fin 8) ℂ) : Prop :=
  IsUnit g ∧ g⁻¹ = z • 1 - H₀ - T * g * Tᴴ

/-- Definitional expansion of `IsSurfaceGreenFn`. -/
@[simp]
theorem isSurfaceGreenFn_iff (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (g : Matrix (Fin 8) (Fin 8) ℂ) :
    IsSurfaceGreenFn H₀ T z g ↔ IsUnit g ∧ g⁻¹ = z • 1 - H₀ - T * g * Tᴴ := by
  rfl

/-- State tuple $(g^{(n)}, a^{(n)}, b^{(n)})$ of the iterative scheme in Eq. `eq:supp_SR_iter`. -/
structure SanchoRubioState where
  /-- Current surface Green's function iterate $g^{(n)}$. -/
  g : Matrix (Fin 8) (Fin 8) ℂ
  /-- Current forward hopping iterate $a^{(n)}$. -/
  a : Matrix (Fin 8) (Fin 8) ℂ
  /-- Current backward hopping iterate $b^{(n)}$. -/
  b : Matrix (Fin 8) (Fin 8) ℂ

/-- Initial state of Eq. `eq:supp_SR_iter`. -/
noncomputable def sanchoRubioInit (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ) : SanchoRubioState :=
  ⟨(z • 1 - H₀)⁻¹, T, Tᴴ⟩

/-- Single iteration step of Eq. `eq:supp_SR_iter`. -/
noncomputable def sanchoRubioStep (H₀ : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (st : SanchoRubioState) : SanchoRubioState :=
  ⟨(z • 1 - H₀ - st.a * st.g * st.b)⁻¹, st.a * st.g * st.a, st.b * st.g * st.b⟩

/-- State tuple $(\varepsilon^{(n)}, \varepsilon_s^{(n)}, \alpha^{(n)}, \beta^{(n)})$ of standard
Sancho–Rubio decimation. -/
structure StdSanchoRubioState where
  /-- Effective bulk onsite block $\varepsilon^{(n)}$. -/
  eps : Matrix (Fin 8) (Fin 8) ℂ
  /-- Effective surface onsite block $\varepsilon_s^{(n)}$. -/
  epsS : Matrix (Fin 8) (Fin 8) ℂ
  /-- Effective forward hopping $\alpha^{(n)}$. -/
  alpha : Matrix (Fin 8) (Fin 8) ℂ
  /-- Effective backward hopping $\beta^{(n)}$. -/
  beta : Matrix (Fin 8) (Fin 8) ℂ

/-- Initial state of standard Sancho–Rubio decimation. -/
noncomputable def stdSanchoRubioInit (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) : StdSanchoRubioState :=
  ⟨H₀, H₀, T, Tᴴ⟩

/-- Single decimation step of standard Sancho–Rubio iteration. -/
noncomputable def stdSanchoRubioStep (z : ℂ) (st : StdSanchoRubioState) : StdSanchoRubioState :=
  let gB := (z • 1 - st.eps)⁻¹
  ⟨st.eps + st.alpha * gB * st.beta + st.beta * gB * st.alpha,
   st.epsS + st.alpha * gB * st.beta, st.alpha * gB * st.alpha, st.beta * gB * st.beta⟩

private def spinFlip2 (s : Fin 2) : Fin 2 := ⟨1 - s.val, by omega⟩

/-- Involution on `Fin 8` combining QSH-copy swap with intra-layer sublattice spin flip
($\sigma_x$). -/
@[expose] def swapAndFlip (a : Fin 8) : Fin 8 :=
  swapQshCopy ⟨2 * (a.val / 2) + (1 - a.val % 2), by omega⟩

private lemma swapAndFlip_involutive (a : Fin 8) : swapAndFlip (swapAndFlip a) = a := by
  fin_cases a <;> rfl

private lemma stackCopyIdx_swapAndFlip (a : Fin 8) :
    stackCopyIdx (swapAndFlip a) = if stackCopyIdx a = 0 then 1 else 0 := by
  fin_cases a <;> rfl

private lemma stackChernIdx_swapAndFlip (a : Fin 8) :
    stackChernIdx (swapAndFlip a) = stackChernIdx a := by
  fin_cases a <;> rfl

private lemma stackSpinIdx_swapAndFlip (a : Fin 8) :
    stackSpinIdx (swapAndFlip a) = spinFlip2 (stackSpinIdx a) := by
  fin_cases a <;> rfl

private lemma qshLayerIdx_stackQshIdx_swapAndFlip (a : Fin 8) :
    qshLayerIdx (stackQshIdx (swapAndFlip a)) = qshLayerIdx (stackQshIdx a) := by
  fin_cases a <;> rfl

private lemma qshSpinIdx_stackQshIdx_swapAndFlip (a : Fin 8) :
    qshSpinIdx (stackQshIdx (swapAndFlip a)) = spinFlip2 (qshSpinIdx (stackQshIdx a)) := by
  fin_cases a <;> rfl

private lemma spinFlip2_inj_iff (s t : Fin 2) : (spinFlip2 s = spinFlip2 t) ↔ (s = t) := by
  fin_cases s <;> fin_cases t <;> decide

/-- Unitary Hermitian involution $W = \eta_{\mathrm{Bloch}}(\mathbb{1}_4 \otimes \sigma_x)$ on
$\mathrm{Fin}\,8$. -/
def swapFlipMetric : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦ if b = swapAndFlip a then 1 else 0

/-- Entrywise evaluation of `swapFlipMetric`. -/
@[simp]
theorem swapFlipMetric_apply (a b : Fin 8) :
    swapFlipMetric a b = if b = swapAndFlip a then 1 else 0 := by
  rfl

private lemma swapFlipMetric_mul_apply (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (swapFlipMetric * A) a b = A (swapAndFlip a) b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapAndFlip a)]
  · simp [swapFlipMetric_apply]
  · intro y _ hy; simp [swapFlipMetric_apply, hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_swapFlipMetric_apply (A : Matrix (Fin 8) (Fin 8) ℂ) (a b : Fin 8) :
    (A * swapFlipMetric) a b = A a (swapAndFlip b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (swapAndFlip b)]
  · simp [swapFlipMetric_apply, swapAndFlip_involutive]
  · intro y _ hy
    have hby : b ≠ swapAndFlip y := fun h ↦ hy (by rw [h, swapAndFlip_involutive])
    simp [swapFlipMetric_apply, hby]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `swapFlipMetric` is an involution: $W^2 = \mathbb{1}_8$. -/
theorem swapFlipMetric_sq : swapFlipMetric * swapFlipMetric = 1 := by
  ext a b; rw [mul_swapFlipMetric_apply, swapFlipMetric_apply, Matrix.one_apply]
  have hiff : (swapAndFlip b = swapAndFlip a) ↔ (a = b) :=
    ⟨fun h ↦ by simpa [swapAndFlip_involutive] using (congrArg swapAndFlip h).symm,
     fun h ↦ by rw [h]⟩
  simp [hiff]

private lemma principalHopY2_spinFlip (s t : Fin 2) :
    principalHopY2 (spinFlip2 s) (spinFlip2 t) = star (principalHopY2 t s) := by
  fin_cases s <;> fin_cases t <;> simp [spinFlip2, principalHopY2_eq_chernHopPlusY]

/-- $W$ conjugates `stackedHopY` to `stackedHopYᴴ`. -/
theorem swapFlipMetric_stackedHopY :
    swapFlipMetric * stackedHopY * swapFlipMetric = stackedHopYᴴ := by
  ext a b
  rw [mul_swapFlipMetric_apply, swapFlipMetric_mul_apply, Matrix.conjTranspose_apply,
    stackedHopY_apply, stackedHopY_apply, stackCopyIdx_swapAndFlip, stackCopyIdx_swapAndFlip,
    stackChernIdx_swapAndFlip, stackChernIdx_swapAndFlip, stackSpinIdx_swapAndFlip,
    stackSpinIdx_swapAndFlip, principalHopY2_spinFlip]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb <;>
    by_cases hc : stackChernIdx a = stackChernIdx b <;>
    simp [ha, hb, hc, eq_comm]

/-- $W$ conjugates `stackedHopYᴴ` to `stackedHopY`. -/
theorem swapFlipMetric_stackedHopY_conjTranspose :
    swapFlipMetric * stackedHopYᴴ * swapFlipMetric = stackedHopY := by
  rw [← swapFlipMetric_stackedHopY, Matrix.mul_assoc, Matrix.mul_assoc,
    swapFlipMetric_sq, Matrix.mul_one, ← Matrix.mul_assoc, swapFlipMetric_sq, Matrix.one_mul]

private lemma chernOnsiteY_spinFlip (kx m γ : ℝ) (s t : Fin 2) :
    chernOnsiteY kx m γ (spinFlip2 s) (spinFlip2 t) = chernOnsiteY (-kx) m (-γ) s t := by
  fin_cases s <;> fin_cases t <;>
    simp [spinFlip2, chernOnsiteY_def, Real.cos_neg, Real.sin_neg] <;> ring

private lemma qshOnsiteY_swapAndFlip (kx m₁ m₂ γ μ : ℝ) (a b : Fin 8) :
    qshOnsiteY kx m₁ m₂ γ μ (stackQshIdx (swapAndFlip a)) (stackQshIdx (swapAndFlip b)) =
      qshOnsiteY (-kx) m₁ m₂ (-γ) μ (stackQshIdx a) (stackQshIdx b) := by
  simp only [qshOnsiteY_apply, qshLayerIdx_stackQshIdx_swapAndFlip,
    qshSpinIdx_stackQshIdx_swapAndFlip, spinFlip2_inj_iff, chernOnsiteY_spinFlip, neg_neg]

/-- $W$ conjugates `stackedOnsiteY kx` to `stackedOnsiteY (-kx)` for symmetric parameters. -/
theorem swapFlipMetric_stackedOnsiteY (kx m₁ m₂ γ μ ν : ℝ) :
    swapFlipMetric * stackedOnsiteY kx m₁ m₂ m₁ m₂ γ (-γ) μ ν * swapFlipMetric =
      stackedOnsiteY (-kx) m₁ m₂ m₁ m₂ γ (-γ) μ ν := by
  ext a b
  rw [mul_swapFlipMetric_apply, swapFlipMetric_mul_apply]
  simp only [stackedOnsiteY_apply, stackCopyIdx_swapAndFlip, stackChernIdx_swapAndFlip,
    stackSpinIdx_swapAndFlip, spinFlip2_inj_iff, qshOnsiteY_swapAndFlip, neg_neg]
  rcases Fin.exists_fin_two.mp ⟨stackCopyIdx a, rfl⟩ with ha | ha <;>
    rcases Fin.exists_fin_two.mp ⟨stackCopyIdx b, rfl⟩ with hb | hb <;>
    simp [ha, hb]

/-- $W$ also conjugates the literal $k_y = 0$ onsite block `stackedQshBlochHam kx 0` to `-kx`. -/
theorem swapFlipMetric_stackedQshBlochHam_zero (kx m₁ m₂ γ μ ν : ℝ) :
    swapFlipMetric * stackedQshBlochHam kx 0 m₁ m₂ m₁ m₂ γ (-γ) μ ν * swapFlipMetric =
      stackedQshBlochHam (-kx) 0 m₁ m₂ m₁ m₂ γ (-γ) μ ν := by
  rw [stackedQshBlochHam_eq_principalLayer_fourier, stackedQshBlochHam_eq_principalLayer_fourier]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    swapFlipMetric_stackedOnsiteY, swapFlipMetric_stackedHopY,
    swapFlipMetric_stackedHopY_conjTranspose]; abel

/-- Slab reflection-swap involution $\mathcal{R}_{N_y}$ acting as `Fin.rev` on `Fin Ny` and
`swapFlipMetric` on `Fin 8`. -/
def slabReflSwap (Ny : ℕ) : Matrix (Fin Ny × Fin 8) (Fin Ny × Fin 8) ℂ :=
  Matrix.of fun (y, a) (y', b) ↦ if y' = Fin.rev y ∧ b = swapAndFlip a then 1 else 0

/-- Entrywise evaluation of `slabReflSwap`. -/
@[simp]
theorem slabReflSwap_apply (Ny : ℕ) (y y' : Fin Ny) (a b : Fin 8) :
    slabReflSwap Ny (y, a) (y', b) = if y' = Fin.rev y ∧ b = swapAndFlip a then 1 else 0 := by
  rfl

private lemma slabReflSwap_mul_apply {Ny : ℕ}
    (M : Matrix (Fin Ny × Fin 8) (Fin Ny × Fin 8) ℂ) (y y' : Fin Ny) (a b : Fin 8) :
    (slabReflSwap Ny * M) (y, a) (y', b) = M (Fin.rev y, swapAndFlip a) (y', b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.rev y)]
  · rw [Finset.sum_eq_single (swapAndFlip a)]
    · simp [slabReflSwap_apply]
    · intro c _ hc; simp [slabReflSwap_apply, hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; exact Finset.sum_eq_zero fun c _ ↦ by simp [slabReflSwap_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mul_slabReflSwap_apply {Ny : ℕ}
    (M : Matrix (Fin Ny × Fin 8) (Fin Ny × Fin 8) ℂ) (y y' : Fin Ny) (a b : Fin 8) :
    (M * slabReflSwap Ny) (y, a) (y', b) = M (y, a) (Fin.rev y', swapAndFlip b) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (Fin.rev y')]
  · rw [Finset.sum_eq_single (swapAndFlip b)]
    · simp [slabReflSwap_apply, Fin.rev_rev, swapAndFlip_involutive]
    · intro c _ hc
      have hbc : b ≠ swapAndFlip c := fun h ↦ hc (by rw [h, swapAndFlip_involutive])
      simp [slabReflSwap_apply, hbc]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have hyx : y' ≠ Fin.rev x := fun h ↦ hx (by rw [h, Fin.rev_rev])
    exact Finset.sum_eq_zero fun c _ ↦ by simp [slabReflSwap_apply, hyx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `slabReflSwap Ny` is an involution: $\mathcal{R}_{N_y}^2 = \mathbb{1}$. -/
theorem slabReflSwap_sq (Ny : ℕ) : slabReflSwap Ny * slabReflSwap Ny = 1 := by
  ext ⟨y, a⟩ ⟨y', b⟩
  rw [mul_slabReflSwap_apply, slabReflSwap_apply]
  have hy : (Fin.rev y' = Fin.rev y) ↔ (y = y') :=
    ⟨fun h ↦ by simpa [Fin.rev_rev] using (congrArg Fin.rev h).symm, fun h ↦ by rw [h]⟩
  have ha : (swapAndFlip b = swapAndFlip a) ↔ (a = b) :=
    ⟨fun h ↦ by simpa [swapAndFlip_involutive] using (congrArg swapAndFlip h).symm,
     fun h ↦ by rw [h]⟩
  simp only [Matrix.one_apply, Prod.mk.injEq, hy, ha]

/-- Exact slab reflection-swap symmetry: $\mathcal{R}_{N_y} H_{\mathrm{slab}, N_y}(k_x)
\mathcal{R}_{N_y} = H_{\mathrm{slab}, N_y}(-k_x)$. -/
theorem slabReflSwap_principalSlabHam (Ny : ℕ) (H₀ : ℝ → Matrix (Fin 8) (Fin 8) ℂ) (kx : ℝ)
    (hH₀ : swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx)) :
    slabReflSwap Ny * principalSlabHam Ny (H₀ kx) stackedHopY * slabReflSwap Ny =
      principalSlabHam Ny (H₀ (-kx)) stackedHopY := by
  have hH₀_e (a b : Fin 8) : H₀ kx (swapAndFlip a) (swapAndFlip b) = H₀ (-kx) a b := by
    have h := congrFun (congrFun hH₀ a) b
    rwa [mul_swapFlipMetric_apply, swapFlipMetric_mul_apply] at h
  have hT_e (a b : Fin 8) : stackedHopY (swapAndFlip a) (swapAndFlip b) = stackedHopYᴴ a b := by
    have h := congrFun (congrFun swapFlipMetric_stackedHopY a) b
    rwa [mul_swapFlipMetric_apply, swapFlipMetric_mul_apply] at h
  have hTh_e (a b : Fin 8) : stackedHopYᴴ (swapAndFlip a) (swapAndFlip b) = stackedHopY a b := by
    have h := congrFun (congrFun swapFlipMetric_stackedHopY_conjTranspose a) b
    rwa [mul_swapFlipMetric_apply, swapFlipMetric_mul_apply] at h
  ext ⟨y, a⟩ ⟨y', b⟩
  rw [mul_slabReflSwap_apply, slabReflSwap_mul_apply, principalSlabHam_apply,
    principalSlabHam_apply]
  have h0 : (Fin.rev y = Fin.rev y') ↔ (y = y') :=
    ⟨fun h ↦ by simpa [Fin.rev_rev] using congrArg Fin.rev h, fun h ↦ by rw [h]⟩
  have h1 : ((Fin.rev y').val = (Fin.rev y).val + 1) ↔ (y.val = y'.val + 1) := by
    simp only [Fin.val_rev]; omega
  have h2 : ((Fin.rev y).val = (Fin.rev y').val + 1) ↔ (y'.val = y.val + 1) := by
    simp only [Fin.val_rev]; omega
  simp only [h0, h1, h2]
  by_cases heq : y = y'
  · simp only [heq, ↓reduceIte, hH₀_e]
  · by_cases hup : y'.val = y.val + 1
    · have hno : ¬ (y.val = y.val + 1 + 1) := by omega
      simp only [heq, hup, hno, ↓reduceIte, hTh_e]
    · by_cases hdown : y.val = y'.val + 1
      · have hno : ¬ (y'.val = y'.val + 1 + 1) := by omega
        simp only [heq, hdown, hno, ↓reduceIte, hT_e]
      · simp only [heq, hup, hdown, ↓reduceIte]

/-- Exact $k_x$-evenness of the $N_y$-layer slab resolvent determinant for all $N_y, k_x, z$. -/
theorem det_slabRes_even_kx (Ny : ℕ) (H₀ : ℝ → Matrix (Fin 8) (Fin 8) ℂ) (kx : ℝ) (z : ℂ)
    (hH₀ : swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx)) :
    (z • 1 - principalSlabHam Ny (H₀ (-kx)) stackedHopY).det =
      (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY).det := by
  have hconj :
      slabReflSwap Ny * (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY) * slabReflSwap Ny =
        z • 1 - principalSlabHam Ny (H₀ (-kx)) stackedHopY := by
    rw [Matrix.mul_sub, Matrix.sub_mul, slabReflSwap_principalSlabHam Ny H₀ kx hH₀]
    simp [slabReflSwap_sq]
  rw [← hconj, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    slabReflSwap_sq, Matrix.det_one, one_mul]

private lemma fromBlocks_schur_inv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (A : Matrix α α ℂ) (B : Matrix α β ℂ) (C : Matrix β α ℂ) (D : Matrix β β ℂ)
    (hM : IsUnit (Matrix.fromBlocks A B C D)) (hD : IsUnit D) :
    let S := A - B * D⁻¹ * C
    (Matrix.fromBlocks A B C D).det = S.det * D.det ∧
      IsUnit S ∧
      ∀ i j, (Matrix.fromBlocks A B C D)⁻¹ (Sum.inl i) (Sum.inl j) = S⁻¹ i j := by
  intro S
  have hD_det : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp hD
  have hDD : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv D hD_det
  have hD'D : D⁻¹ * D = 1 := Matrix.nonsing_inv_mul D hD_det
  have hL_mul :
      Matrix.fromBlocks (1 : Matrix α α ℂ) (-(B * D⁻¹)) 0 1 * Matrix.fromBlocks A B C D =
        Matrix.fromBlocks S 0 C D := by
    simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add,
      Matrix.neg_mul, Matrix.mul_assoc, hD'D, Matrix.mul_one, add_neg_cancel, S, sub_eq_add_neg]
  have hdet_eq : (Matrix.fromBlocks A B C D).det = S.det * D.det := by
    have hd := congrArg Matrix.det hL_mul
    rwa [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul,
      one_mul, Matrix.det_fromBlocks_zero₁₂] at hd
  have hS_det : IsUnit S.det := by
    rw [isUnit_iff_ne_zero]; intro h0; rw [h0, zero_mul] at hdet_eq
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hM).ne_zero hdet_eq
  have hS : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr hS_det
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det
  let X : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
    Matrix.fromBlocks S⁻¹ (-(S⁻¹ * B * D⁻¹)) (-(D⁻¹ * C * S⁻¹))
      (D⁻¹ + D⁻¹ * C * S⁻¹ * B * D⁻¹)
  have hMX : Matrix.fromBlocks A B C D * X = 1 := by
    simp only [X, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.mul_add]
    rw [← Matrix.fromBlocks_one]; congr 1
    · calc A * S⁻¹ + -(B * (D⁻¹ * C * S⁻¹)) = (A - B * D⁻¹ * C) * S⁻¹ := by
              rw [sub_mul, sub_eq_add_neg]; simp only [Matrix.mul_assoc]
        _ = 1 := hSS
    · calc -(A * (S⁻¹ * B * D⁻¹)) + (B * D⁻¹ + B * (D⁻¹ * C * S⁻¹ * B * D⁻¹))
          = (1 - (A - B * D⁻¹ * C) * S⁻¹) * (B * D⁻¹) := by
              rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]; abel
        _ = 0 := by rw [hSS, sub_self, Matrix.zero_mul]
    · calc C * S⁻¹ + -(D * (D⁻¹ * C * S⁻¹)) = C * S⁻¹ + -((D * D⁻¹) * (C * S⁻¹)) := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hDD, Matrix.one_mul, add_neg_cancel]
    · simp only [← Matrix.mul_assoc, hDD, Matrix.one_mul]; abel
  refine ⟨hdet_eq, hS, fun i j ↦ ?_⟩
  rw [Matrix.inv_eq_right_inv hMX]; rfl

private def slabSplitEquiv (Ny : ℕ) : (Fin (Ny + 1) × Fin 8) ≃ Fin 8 ⊕ (Fin Ny × Fin 8) where
  toFun | (y, a) => Fin.cases (Sum.inl a) (fun y' ↦ Sum.inr (y', a)) y
  invFun | Sum.inl a => (0, a) | Sum.inr (y', a) => (y'.succ, a)
  left_inv x := by rcases x with ⟨y, a⟩; refine Fin.cases ?_ (fun _ ↦ ?_) y <;> rfl
  right_inv x := by rcases x with a | ⟨y', a⟩ <;> rfl

/-- $(0, 0)$-block finite-slab surface Green's function $g_{s, N_y+1}$ for an $(N_y + 1)$-layer
slab. -/
noncomputable def finiteSurfaceGreenFn (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun a b ↦ (z • 1 - principalSlabHam (Ny + 1) H₀ T)⁻¹ (0, a) (0, b)

/-- Entrywise evaluation of `finiteSurfaceGreenFn`. -/
@[simp]
theorem finiteSurfaceGreenFn_apply (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (a b : Fin 8) :
    finiteSurfaceGreenFn Ny H₀ T z a b =
      (z • 1 - principalSlabHam (Ny + 1) H₀ T)⁻¹ (0, a) (0, b) := by
  rfl

private lemma reindex_inv_eq {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℂ) (hM : IsUnit M) :
    (Matrix.reindex e e M)⁻¹ = Matrix.reindex e e M⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)]
  ext i j; simp [Matrix.one_apply]

private lemma reindex_slabRes_succ (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ) :
    Matrix.reindex (slabSplitEquiv Ny) (slabSplitEquiv Ny)
        (z • 1 - principalSlabHam (Ny + 1) H₀ T) =
      Matrix.fromBlocks (z • 1 - H₀)
        (Matrix.of fun a (y, b) ↦ if y.val = 0 then -T a b else 0)
        (Matrix.of fun (y, a) b ↦ if y.val = 0 then -Tᴴ a b else 0)
        (z • 1 - principalSlabHam Ny H₀ T) := by
  ext (a | ⟨y, a⟩) (b | ⟨y', b⟩)
  · simp [slabSplitEquiv, Matrix.reindex_apply, Matrix.one_apply, principalSlabHam_apply]
  · have hne : (0 : Fin (Ny + 1)) ≠ y'.succ := (Fin.succ_ne_zero y').symm
    simp only [slabSplitEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, hne, false_and,
      ↓reduceIte, smul_zero, zero_sub, principalSlabHam_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.of_apply, Fin.val_succ, Fin.val_zero, zero_add]
    by_cases hy : y'.val = 0
    · simp [hy]
    · simp [hy]
  · simp only [slabSplitEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Fin.succ_ne_zero,
      false_and, ↓reduceIte, smul_zero, zero_sub, principalSlabHam_apply, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, Fin.val_succ, Fin.val_zero, zero_add]
    by_cases hy : y.val = 0
    · simp [hy]
    · simp [hy]
  · simp only [slabSplitEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.coe_fn_symm_mk,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, Fin.succ_inj,
      principalSlabHam_apply, Matrix.fromBlocks_apply₂₂, Fin.val_succ]
    simp

private lemma finiteSurfaceGreenFn_schur_core (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (hM : IsUnit (z • 1 - principalSlabHam (Ny + 1) H₀ T))
    (hD : IsUnit (z • 1 - principalSlabHam Ny H₀ T)) :
    let B : Matrix (Fin 8) (Fin Ny × Fin 8) ℂ :=
      Matrix.of fun a (y, b) ↦ if y.val = 0 then -T a b else 0
    let C : Matrix (Fin Ny × Fin 8) (Fin 8) ℂ :=
      Matrix.of fun (y, a) b ↦ if y.val = 0 then -Tᴴ a b else 0
    let S := z • 1 - H₀ - B * (z • 1 - principalSlabHam Ny H₀ T)⁻¹ * C
    IsUnit (finiteSurfaceGreenFn Ny H₀ T z) ∧
      (finiteSurfaceGreenFn Ny H₀ T z)⁻¹ = S ∧
      S.det * (z • 1 - principalSlabHam Ny H₀ T).det =
        (z • 1 - principalSlabHam (Ny + 1) H₀ T).det := by
  intro B C S
  set M := z • 1 - principalSlabHam (Ny + 1) H₀ T
  set D := z • 1 - principalSlabHam Ny H₀ T
  have hre := reindex_slabRes_succ Ny H₀ T z
  have hM' : IsUnit (Matrix.fromBlocks (z • 1 - H₀) B C D) := by
    rw [← hre, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]
    exact (Matrix.isUnit_iff_isUnit_det M).mp hM
  obtain ⟨hdet, hS, hinv⟩ := fromBlocks_schur_inv (z • 1 - H₀) B C D hM' hD
  have hg_eq : finiteSurfaceGreenFn Ny H₀ T z = S⁻¹ := by
    ext a b; rw [finiteSurfaceGreenFn_apply]
    have h1 := hinv a b
    rw [← hre, reindex_inv_eq (slabSplitEquiv Ny) M hM] at h1
    simpa [slabSplitEquiv, Matrix.reindex_apply] using h1
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  refine ⟨?_, ?_, ?_⟩
  · rw [hg_eq, Matrix.isUnit_iff_isUnit_det, Matrix.det_nonsing_inv]; exact hS_det.ringInverse
  · rw [hg_eq]; exact Matrix.nonsing_inv_nonsing_inv S hS_det
  · rw [← hdet, ← hre, Matrix.det_reindex_self]

/-- Invertibility and Schur-complement determinant ratio of `finiteSurfaceGreenFn`:
$\det(g_{s, N_y+1}^{-1}) \cdot \det(z\mathbb{1} - H_{\mathrm{slab}, N_y}) =
\det(z\mathbb{1} - H_{\mathrm{slab}, N_y+1})$. -/
theorem finiteSurfaceGreenFn_isUnit_and_det_mul (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ)
    (z : ℂ)
    (hM : IsUnit (z • 1 - principalSlabHam (Ny + 1) H₀ T))
    (hD : IsUnit (z • 1 - principalSlabHam Ny H₀ T)) :
    IsUnit (finiteSurfaceGreenFn Ny H₀ T z) ∧
      (finiteSurfaceGreenFn Ny H₀ T z)⁻¹.det * (z • 1 - principalSlabHam Ny H₀ T).det =
        (z • 1 - principalSlabHam (Ny + 1) H₀ T).det := by
  obtain ⟨hu, hinv, hdet⟩ := finiteSurfaceGreenFn_schur_core Ny H₀ T z hM hD
  exact ⟨hu, by rw [hinv, hdet]⟩

/-- Exact finite-slab Dyson recursion (Eq. `eq:supp_gs_def` at finite depth $N_y + 1$):
$g_{s, N_y + 2}^{-1} = z\mathbb{1} - H_0 - T g_{s, N_y + 1} T^\dagger$. -/
theorem finiteSurfaceGreenFn_dyson_succ (Ny : ℕ) (H₀ T : Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (hM : IsUnit (z • 1 - principalSlabHam (Ny + 2) H₀ T))
    (hD : IsUnit (z • 1 - principalSlabHam (Ny + 1) H₀ T)) :
    (finiteSurfaceGreenFn (Ny + 1) H₀ T z)⁻¹ =
      z • 1 - H₀ - T * finiteSurfaceGreenFn Ny H₀ T z * Tᴴ := by
  obtain ⟨_, hinv, _⟩ := finiteSurfaceGreenFn_schur_core (Ny + 1) H₀ T z hM hD
  rw [hinv]
  congr 1
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (0 : Fin (Ny + 1))]
  · refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_eq_single (0 : Fin (Ny + 1))]
    · simp only [Matrix.of_apply, Fin.val_zero, ↓reduceIte, neg_mul, Finset.sum_neg_distrib,
        mul_neg, neg_neg, finiteSurfaceGreenFn_apply]
    · intro y _ hy
      exact Finset.sum_eq_zero fun c _ ↦ by simp [Matrix.of_apply, hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y' _ hy'
    exact Finset.sum_eq_zero fun d _ ↦ by simp [Matrix.of_apply, hy']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact $k_x$-evenness of $\det(g_{s, N_y + 1}^{-1}(k_x, z))$ for any $W$-symmetric onsite
family $H_0(k_x)$ (both `stackedOnsiteY` and `stackedQshBlochHam · 0`). -/
theorem det_inv_finiteSurfaceGreenFn_even_kx (Ny : ℕ) (H₀ : ℝ → Matrix (Fin 8) (Fin 8) ℂ)
    (kx : ℝ) (z : ℂ)
    (hH₀ : swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx))
    (hM : IsUnit (z • 1 - principalSlabHam (Ny + 1) (H₀ kx) stackedHopY))
    (hD : IsUnit (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY)) :
    ((finiteSurfaceGreenFn Ny (H₀ (-kx)) stackedHopY z)⁻¹).det =
      ((finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹).det := by
  have hdet1 := det_slabRes_even_kx (Ny + 1) H₀ kx z hH₀
  have hdet0 := det_slabRes_even_kx Ny H₀ kx z hH₀
  have hM' : IsUnit (z • 1 - principalSlabHam (Ny + 1) (H₀ (-kx)) stackedHopY) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet1]; exact (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hD' : IsUnit (z • 1 - principalSlabHam Ny (H₀ (-kx)) stackedHopY) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]; exact (Matrix.isUnit_iff_isUnit_det _).mp hD
  have h1 := (finiteSurfaceGreenFn_isUnit_and_det_mul Ny (H₀ kx) stackedHopY z hM hD).2
  have h2 := (finiteSurfaceGreenFn_isUnit_and_det_mul Ny (H₀ (-kx)) stackedHopY z hM' hD').2
  rw [hdet0, hdet1] at h2
  exact mul_right_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp hD).ne_zero (h2.trans h1.symm)

private lemma tendsto_det_fin8 {u : ℕ → Matrix (Fin 8) (Fin 8) ℂ} {L : Matrix (Fin 8) (Fin 8) ℂ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) :
    Filter.Tendsto (fun Ny ↦ (u Ny).det) Filter.atTop (nhds L.det) := by
  have hentry (i j : Fin 8) : Filter.Tendsto (fun Ny ↦ u Ny i j) Filter.atTop (nhds (L i j)) := by
    have hc : Continuous fun M : Matrix (Fin 8) (Fin 8) ℂ ↦ M i j :=
      (continuous_apply j).comp (continuous_apply i)
    exact (hc.tendsto L).comp hu
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hsum : ∀ s : Finset (Equiv.Perm (Fin 8)),
      Filter.Tendsto
        (fun Ny ↦ ∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, u Ny (σ i) i)
        Filter.atTop
        (nhds (∑ σ ∈ s, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin 8, L (σ i) i)) := by
    intro s
    refine Finset.induction_on s (by simp) fun σ s hσ ih ↦ ?_
    simp only [Finset.sum_insert hσ]
    have hprod : ∀ t : Finset (Fin 8),
        Filter.Tendsto (fun Ny ↦ ∏ i ∈ t, u Ny (σ i) i) Filter.atTop
          (nhds (∏ i ∈ t, L (σ i) i)) := by
      intro t
      refine Finset.induction_on t (by simp) fun i t hi iht ↦ ?_
      simp only [Finset.prod_insert hi]
      exact (hentry (σ i) i).mul iht
    exact (tendsto_const_nhds.mul (hprod Finset.univ)).add ih
  exact hsum Finset.univ

/-- Limit $k_x$-evenness as $N_y \to \infty$: any limit $g_s(k_x)$ of finite-slab surface Green's
functions inherits $\det(g_s(-k_x)^{-1}) = \det(g_s(k_x)^{-1})$. -/
theorem det_inv_surfaceGreenFn_limit_even_kx (H₀ g_s : ℝ → Matrix (Fin 8) (Fin 8) ℂ)
    (kx : ℝ) (z : ℂ)
    (hH₀ : swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx))
    (hlim_pos : Filter.Tendsto (fun Ny ↦ finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)
      Filter.atTop (nhds (g_s kx)))
    (hlim_neg : Filter.Tendsto (fun Ny ↦ finiteSurfaceGreenFn Ny (H₀ (-kx)) stackedHopY z)
      Filter.atTop (nhds (g_s (-kx))))
    (hinv : ∀ᶠ Ny in Filter.atTop, IsUnit (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY)) :
    ((g_s (-kx))⁻¹).det = ((g_s kx)⁻¹).det := by
  have hev : ∀ᶠ Ny in Filter.atTop,
      (finiteSurfaceGreenFn Ny (H₀ (-kx)) stackedHopY z).det =
        (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z).det := by
    filter_upwards [hinv, (Filter.tendsto_add_atTop_nat 1).eventually hinv] with Ny hD hM
    have h := det_inv_finiteSurfaceGreenFn_even_kx Ny H₀ kx z hH₀ hM hD
    rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
      Ring.inverse_eq_inv] at h
    exact inv_injective h
  have ht1 : Filter.Tendsto (fun Ny ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z).det)
      Filter.atTop (nhds (g_s kx).det) := tendsto_det_fin8 hlim_pos
  have ht2 : Filter.Tendsto (fun Ny ↦ (finiteSurfaceGreenFn Ny (H₀ (-kx)) stackedHopY z).det)
      Filter.atTop (nhds (g_s (-kx)).det) := tendsto_det_fin8 hlim_neg
  have hdet_eq : (g_s (-kx)).det = (g_s kx).det :=
    tendsto_nhds_unique ht2 (ht1.congr' (hev.mono fun _ h ↦ h.symm))
  rw [Matrix.det_nonsing_inv, Matrix.det_nonsing_inv, hdet_eq]

/-- General edge winding vanishing theorem: any smooth nonvanishing surface Green's function loop
$g_s(k_x)$ with even $\det(g_s(k_x)^{-1})$ has continuous edge point-gap winding $0 \neq 2$. -/
theorem edgePointGapWinding_eq_zero_of_det_inv_even (g_s : ℝ → Matrix (Fin 8) (Fin 8) ℂ)
    (hcont : ContinuousOn (fun kx ↦ (g_s kx)⁻¹.det) (Set.uIcc (-Real.pi) Real.pi))
    (havoid : ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi, (g_s kx)⁻¹.det ≠ 0)
    (hderiv_int : IntervalIntegrable (fun kx ↦ deriv (fun t ↦ (g_s t)⁻¹.det) kx)
      MeasureTheory.volume (-Real.pi) Real.pi)
    (heven : ∀ kx, (g_s (-kx))⁻¹.det = (g_s kx)⁻¹.det) :
    TauCeti.Contour.windingNumber (fun kx ↦ (g_s kx)⁻¹.det) (-Real.pi) Real.pi 0 = 0 ∧
      TauCeti.Contour.windingNumber (fun kx ↦ (g_s kx)⁻¹.det) (-Real.pi) Real.pi 0 ≠ 2 := by
  have hw := windingNumber_eq_zero_of_even hcont havoid hderiv_int heven
  exact ⟨hw, by rw [hw]; norm_num⟩

/-- Exact refutation of Eq. `eq:supp_w_results` ($\omega_{\mathrm{edge}}(0) = 2$) for every
finite slab thickness $N_y + 1$ (covering both `stackedOnsiteY` and the literal $k_y = 0$ onsite
block `stackedQshBlochHam · 0`): both continuous and symmetric-grid discretized edge windings
equal $0 \neq 2$. -/
theorem erratum_sec_S5_finiteSlab_edgeWinding_ne_two (Ny : ℕ)
    (H₀ : ℝ → Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (hH₀_sym : ∀ kx, swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx))
    (hH₀_cd : ∀ a b, ContDiff ℝ 1 (fun kx : ℝ ↦ H₀ kx a b))
    (hM : ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi,
      IsUnit (z • 1 - principalSlabHam (Ny + 1) (H₀ kx) stackedHopY))
    (hD : ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi,
      IsUnit (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY)) :
    TauCeti.Contour.windingNumber
        (fun kx ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹.det) (-Real.pi) Real.pi 0 =
        0 ∧
      TauCeti.Contour.windingNumber
        (fun kx ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹.det) (-Real.pi) Real.pi 0 ≠
        2 ∧
      ∀ (N : ℕ),
        (∀ j : Fin N,
          unwrapAngleDiff
            (((finiteSurfaceGreenFn Ny (H₀ (symmetricGrid N (j.val + 1))) stackedHopY z)⁻¹.det).arg
              - ((finiteSurfaceGreenFn Ny (H₀ (symmetricGrid N j.val)) stackedHopY z)⁻¹.det).arg)
            ≠ Real.pi) →
        (∀ kx, IsUnit (z • 1 - principalSlabHam (Ny + 1) (H₀ kx) stackedHopY) ∧
          IsUnit (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY)) →
        discretizedWinding
          (fun j ↦ (finiteSurfaceGreenFn Ny (H₀ (symmetricGrid N j)) stackedHopY z)⁻¹.det) N =
            0 ∧
          discretizedWinding
            (fun j ↦ (finiteSurfaceGreenFn Ny (H₀ (symmetricGrid N j)) stackedHopY z)⁻¹.det) N ≠
            2 := by
  let f₁ : ℝ → ℂ := fun kx ↦ (z • 1 - principalSlabHam (Ny + 1) (H₀ kx) stackedHopY).det
  let f₂ : ℝ → ℂ := fun kx ↦ (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY).det
  have hcd_slab (m : ℕ) : ContDiff ℝ 1
      (fun kx : ℝ ↦ (z • 1 - principalSlabHam m (H₀ kx) stackedHopY).det) :=
    contDiff_det_of_entries fun ⟨y, a⟩ ⟨y', b⟩ ↦ contDiff_const.sub <| by
      simp only [principalSlabHam_apply]; split_ifs
      · exact hH₀_cd a b
      · exact contDiff_const
      · exact contDiff_const
      · exact contDiff_const
  have hf₁ : ContDiff ℝ 1 f₁ := hcd_slab (Ny + 1)
  have hf₂ : ContDiff ℝ 1 f₂ := hcd_slab Ny
  let U : Set ℝ := {kx | f₂ kx ≠ 0}
  have hU_open : IsOpen U := isOpen_ne_fun hf₂.continuous continuous_const
  have hI_sub : Set.uIcc (-Real.pi) Real.pi ⊆ U := fun kx hkx ↦
    ((Matrix.isUnit_iff_isUnit_det _).mp (hD kx hkx)).ne_zero
  have hq_cd : ContDiffOn ℝ 1 (f₁ * f₂⁻¹) U :=
    hf₁.contDiffOn.mul (hf₂.contDiffOn.inv fun _ hkx ↦ hkx)
  have hq_w0 : TauCeti.Contour.windingNumber (f₁ * f₂⁻¹) (-Real.pi) Real.pi 0 = 0 :=
    windingNumber_eq_zero_of_even (hq_cd.continuousOn.mono hI_sub)
      (fun kx hkx ↦ mul_ne_zero (((Matrix.isUnit_iff_isUnit_det _).mp (hM kx hkx)).ne_zero)
        (inv_ne_zero (hI_sub hkx)))
      (((ContDiffOn.continuousOn_deriv_of_isOpen hq_cd hU_open le_rfl).mono
        hI_sub).intervalIntegrable)
      (fun kx ↦ by
        simp only [Pi.mul_apply, Pi.inv_apply, f₁, f₂,
          det_slabRes_even_kx (Ny + 1) H₀ kx z (hH₀_sym kx),
          det_slabRes_even_kx Ny H₀ kx z (hH₀_sym kx)])
  have heq_on : Set.EqOn (fun kx ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹.det)
      (f₁ * f₂⁻¹) (Set.uIoo (-Real.pi) Real.pi) := fun kx hkx ↦ by
    simp only [Pi.mul_apply, Pi.inv_apply, ← div_eq_mul_inv]
    exact (eq_div_iff (hI_sub (Set.uIoo_subset_uIcc_self hkx))).mpr
      (finiteSurfaceGreenFn_isUnit_and_det_mul Ny (H₀ kx) stackedHopY z
        (hM kx (Set.uIoo_subset_uIcc_self hkx)) (hD kx (Set.uIoo_subset_uIcc_self hkx))).2
  have hw : TauCeti.Contour.windingNumber
      (fun kx ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹.det) (-Real.pi) Real.pi 0 = 0 :=
    (TauCeti.Contour.windingNumber_congr_curve heq_on).trans hq_w0
  refine ⟨hw, by rw [hw]; norm_num, fun N hno_pi hall ↦ ?_⟩
  have hdw := discretizedWinding_eq_zero_of_even
    (f := fun kx ↦ (finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)⁻¹.det)
    (fun kx ↦ det_inv_finiteSurfaceGreenFn_even_kx Ny H₀ kx z (hH₀_sym kx)
      (hall kx).1 (hall kx).2) hno_pi
  exact ⟨hdw, by rw [hdw]; norm_num⟩

/-- Exact refutation of Eq. `eq:supp_w_results` ($\omega_{\mathrm{edge}}(0) = 2$) for any
$N_y \to \infty$ semi-infinite surface Green's function limit $g_s(k_x)$: both continuous and
symmetric-grid discretized edge windings equal $0 \neq 2$. -/
theorem erratum_sec_S5_limit_edgeWinding_ne_two (H₀ g_s : ℝ → Matrix (Fin 8) (Fin 8) ℂ) (z : ℂ)
    (hH₀_sym : ∀ kx, swapFlipMetric * H₀ kx * swapFlipMetric = H₀ (-kx))
    (hlim : ∀ kx, Filter.Tendsto (fun Ny ↦ finiteSurfaceGreenFn Ny (H₀ kx) stackedHopY z)
      Filter.atTop (nhds (g_s kx)))
    (hinv : ∀ kx, ∀ᶠ Ny in Filter.atTop,
      IsUnit (z • 1 - principalSlabHam Ny (H₀ kx) stackedHopY))
    (hcont : ContinuousOn (fun kx ↦ (g_s kx)⁻¹.det) (Set.uIcc (-Real.pi) Real.pi))
    (havoid : ∀ kx ∈ Set.uIcc (-Real.pi) Real.pi, (g_s kx)⁻¹.det ≠ 0)
    (hderiv_int : IntervalIntegrable (fun kx ↦ deriv (fun t ↦ (g_s t)⁻¹.det) kx)
      MeasureTheory.volume (-Real.pi) Real.pi) :
    TauCeti.Contour.windingNumber (fun kx ↦ (g_s kx)⁻¹.det) (-Real.pi) Real.pi 0 = 0 ∧
      TauCeti.Contour.windingNumber (fun kx ↦ (g_s kx)⁻¹.det) (-Real.pi) Real.pi 0 ≠ 2 ∧
      ∀ (N : ℕ),
        (∀ j : Fin N,
          unwrapAngleDiff (((g_s (symmetricGrid N (j.val + 1)))⁻¹.det).arg -
            ((g_s (symmetricGrid N j.val))⁻¹.det).arg) ≠ Real.pi) →
        discretizedWinding (fun j ↦ (g_s (symmetricGrid N j))⁻¹.det) N = 0 ∧
          discretizedWinding (fun j ↦ (g_s (symmetricGrid N j))⁻¹.det) N ≠ 2 := by
  have heven (kx : ℝ) : (g_s (-kx))⁻¹.det = (g_s kx)⁻¹.det :=
    det_inv_surfaceGreenFn_limit_even_kx H₀ g_s kx z (hH₀_sym kx) (hlim kx) (hlim (-kx)) (hinv kx)
  obtain ⟨hw, hw2⟩ := edgePointGapWinding_eq_zero_of_det_inv_even g_s hcont havoid hderiv_int heven
  refine ⟨hw, hw2, fun N hno_pi ↦ ?_⟩
  have hdw := discretizedWinding_eq_zero_of_even (f := fun kx ↦ (g_s kx)⁻¹.det) heven hno_pi
  exact ⟨hdw, by rw [hdw]; norm_num⟩

/-- Unconditional non-vacuity witness at the main-text benchmark parameters
$(m_1 = m_2 = 1, \gamma = 1/50, \mu = \nu = 1/2)$ and $E_\ast = 0$ ($N_y = 0$, literal
$k_y = 0$ onsite block): all invertibility hypotheses hold unconditionally and both continuous
and discretized edge windings equal $0 \neq 2$ for every $N \in \mathbb{N}$. -/
theorem erratum_sec_S5_benchmark_witness :
    let H₀ : ℝ → Matrix (Fin 8) (Fin 8) ℂ :=
      fun kx ↦ stackedQshBlochHam kx 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2)
    (∀ kx, IsUnit ((0 : ℂ) • 1 - principalSlabHam 1 (H₀ kx) stackedHopY) ∧
      IsUnit ((0 : ℂ) • 1 - principalSlabHam 0 (H₀ kx) stackedHopY)) ∧
      TauCeti.Contour.windingNumber
        (fun kx ↦ (finiteSurfaceGreenFn 0 (H₀ kx) stackedHopY 0)⁻¹.det) (-Real.pi) Real.pi 0 =
        0 ∧
      TauCeti.Contour.windingNumber
        (fun kx ↦ (finiteSurfaceGreenFn 0 (H₀ kx) stackedHopY 0)⁻¹.det) (-Real.pi) Real.pi 0 ≠
        2 ∧
      ∀ N : ℕ,
        discretizedWinding
          (fun j ↦ (finiteSurfaceGreenFn 0 (H₀ (symmetricGrid N j)) stackedHopY 0)⁻¹.det) N =
            0 ∧
          discretizedWinding
            (fun j ↦ (finiteSurfaceGreenFn 0 (H₀ (symmetricGrid N j)) stackedHopY 0)⁻¹.det) N ≠
            2 := by
  intro H₀
  have hdet1 (kx : ℝ) : ((0 : ℂ) • 1 - principalSlabHam 1 (H₀ kx) stackedHopY).det =
      (H₀ kx).det := by
    let e : (Fin 1 × Fin 8) ≃ Fin 8 :=
      { toFun := fun p ↦ p.2, invFun := fun a ↦ (0, a)
        left_inv := fun ⟨y, _⟩ ↦ by fin_cases y; rfl, right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self e,
      show Matrix.reindex e e ((0 : ℂ) • 1 - principalSlabHam 1 (H₀ kx) stackedHopY) = -(H₀ kx) by
        ext a b; simp [e, Matrix.reindex_apply, principalSlabHam_apply],
      Matrix.det_neg, Fintype.card_fin]; norm_num
  have hunit1 (kx : ℝ) : IsUnit ((0 : ℂ) • 1 - principalSlabHam 1 (H₀ kx) stackedHopY) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet1 kx, isUnit_iff_ne_zero]
    exact stackedQshBlochHam_benchmark_det_ne_zero kx
  have hunit0 (kx : ℝ) : IsUnit ((0 : ℂ) • 1 - principalSlabHam 0 (H₀ kx) stackedHopY) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_isEmpty]; exact isUnit_one
  have href := erratum_sec_S5_finiteSlab_edgeWinding_ne_two 0 H₀ 0
    (fun kx ↦ swapFlipMetric_stackedQshBlochHam_zero kx 1 1 (1 / 50) (1 / 2) (1 / 2))
    (fun a b ↦ stackedQshBlochHam_entry_contDiff 0 1 1 1 1 (1 / 50) (-(1 / 50)) (1 / 2) (1 / 2) a b)
    (fun kx _ ↦ hunit1 kx) (fun kx _ ↦ hunit0 kx)
  refine ⟨fun kx ↦ ⟨hunit1 kx, hunit0 kx⟩, href.1, href.2.1, fun N ↦ ?_⟩
  have hgdet (kx : ℝ) : (finiteSurfaceGreenFn 0 (H₀ kx) stackedHopY 0)⁻¹.det = (H₀ kx).det := by
    have hmul := (finiteSurfaceGreenFn_isUnit_and_det_mul 0 (H₀ kx) stackedHopY 0
      (hunit1 kx) (hunit0 kx)).2
    have hdet0 : ((0 : ℂ) • 1 - principalSlabHam 0 (H₀ kx) stackedHopY).det = 1 :=
      Matrix.det_isEmpty
    rwa [hdet0, mul_one, hdet1 kx] at hmul
  have hdw := discretizedWinding_eq_zero_of_real_pos
    (z := fun j ↦ (finiteSurfaceGreenFn 0 (H₀ (symmetricGrid N j)) stackedHopY 0)⁻¹.det) (N := N)
    (fun j ↦ by rw [hgdet]; exact (stackedQshBlochHam_benchmark_det_pos (symmetricGrid N j)).1)
    (fun j ↦ by rw [hgdet]; exact (stackedQshBlochHam_benchmark_det_pos (symmetricGrid N j)).2)
  exact ⟨hdw, by rw [hdw]; norm_num⟩

end SurfaceGreenAndRefutation

end Papers.arxiv_2507_17295
