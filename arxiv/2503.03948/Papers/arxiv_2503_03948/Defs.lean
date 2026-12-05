module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Core Definitions for $C_2\mathcal{T}$-Protected Fragile Topology via Matrix Homotopy

This module formalizes the foundational operators, involutions, spectral localizer, local Clifford
gap, energy-resolved $\mathbb{Z}_2$ fragile marker $\zeta_E$, and model spaces from Lee, Wong,
Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy*
(`arXiv:2503.03948v1`).

## Source correspondence

* Pauli spin matrices (`sigmaX`, `sigmaY`, `sigmaZ`): Main text Eq. (8) and Section SI.D.
* Real involutive unitary $C_2$ and transpose-like involution $M^\rho = C_2 M^\top C_2$
  (`IsRealInvolutiveUnitary`, `rhoInvolution`): Main text Eqs. (1)–(5) and Section SI.A–SI.B
  (Eq. S4).
* Antiunitary $\mathcal{S}^{(-,-,+)}$-symmetry (`antiunitaryAction`, `IsAntiunitaryTripleSymm`,
  `IsC2TSymmetricTriple`, `IsConjSymmetricTriple`): Definition SI.2 and Eqs. (5), (S5), (S11),
  (S12).
* Canonical unitary basis change $W = \frac{1}{\sqrt{2}}(R + i I)$ (`basisChangeW`,
  `IsRealInvolutiveUnitary.basisChangeW_mem_unitaryGroup`,
  `IsRealInvolutiveUnitary.basisChangeW_transpose_conj`): Main text Eqs. (6)–(7), Lemma SI.3,
  and Eq. (S10).
* Spectral localizer and local Clifford gap (`spectralLocalizerScaled`, `spectralLocalizer`,
  `spectralLocalizerOrigin`, `localCliffordGapScaled`, `localCliffordGap`): Main text Eqs. (8),
  (10) and Definition SI.10 (Eq. S20).
* Pfaffian and energy-resolved $\mathbb{Z}_2$ fragile marker (`pfaffianK`, `pfaffianR`,
  `fragileIndex`): Main text Eq. (9) and Definition SI.10 (Eqs. S21–S22), using the block-Pauli
  flattening `(Fin (2 * m) × Fin 2) ≃ Fin (2 * (2 * m))` matching the explicit $4 \times 4$
  localizer matrix in Example SI.7 (L787–L797) and Example SI.8 (L821–L824).
* Model spaces and spherical almost-commuting conjecture (`ModelTripleR`, `ModelTripleK`,
  `quadraticOperator`, `SphericalAlmostCommutingKConjecture`,
  `SphericalAlmostCommutingC2TConjecture`): Eqs. (S11)–(S12), Section SI.F, and Conjecture SI.13.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Pauli matrices -/

/-- The Pauli matrix $\sigma_x = \begin{bmatrix} 0 & 1 \\ 1 & 0 \end{bmatrix}$. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli matrix $\sigma_y = \begin{bmatrix} 0 & -i \\ i & 0 \end{bmatrix}$. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli matrix $\sigma_z = \begin{bmatrix} 1 & 0 \\ 0 & -1 \end{bmatrix}$. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem sigmaX_eq : sigmaX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX, TauCeti.pauli_apply]

theorem sigmaY_eq : sigmaY = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY, TauCeti.pauli_apply]

theorem sigmaZ_eq : sigmaZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ, TauCeti.pauli_apply]

theorem sigmaX_isHermitian : sigmaX.IsHermitian :=
  TauCeti.isHermitian_pauli ![1, 0, 0]

theorem sigmaY_isHermitian : sigmaY.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 1, 0]

theorem sigmaZ_isHermitian : sigmaZ.IsHermitian :=
  TauCeti.isHermitian_pauli ![0, 0, 1]

@[simp]
theorem sigmaX_transpose : sigmaXᵀ = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_eq]

@[simp]
theorem sigmaY_transpose : sigmaYᵀ = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_eq]

@[simp]
theorem sigmaZ_transpose : sigmaZᵀ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq]

@[simp]
theorem sigmaX_mul_self : sigmaX * sigmaX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_eq]

@[simp]
theorem sigmaY_mul_self : sigmaY * sigmaY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_eq]

@[simp]
theorem sigmaZ_mul_self : sigmaZ * sigmaZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq]

theorem sigmaX_mul_sigmaY_add : sigmaX * sigmaY + sigmaY * sigmaX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_eq, sigmaY_eq]

theorem sigmaY_mul_sigmaZ_add : sigmaY * sigmaZ + sigmaZ * sigmaY = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_eq, sigmaZ_eq]

theorem sigmaZ_mul_sigmaX_add : sigmaZ * sigmaX + sigmaX * sigmaZ = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_eq, sigmaX_eq]

/-! ### Real involutive unitary operators and the $\rho$-involution -/

/-- A complex matrix $R$ is real, unitary, and involutive if all entries have zero imaginary part,
$R^\dagger R = I$, and $R^2 = I$. -/
def IsRealInvolutiveUnitary {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ) : Prop :=
  (∀ i j, (R i j).im = 0) ∧ Rᴴ * R = 1 ∧ R * R = 1

theorem isRealInvolutiveUnitary_iff {n : Type*} [Fintype n] [DecidableEq n] (R : Matrix n n ℂ) :
    IsRealInvolutiveUnitary R ↔ (∀ i j, (R i j).im = 0) ∧ Rᴴ * R = 1 ∧ R * R = 1 := by
  unfold IsRealInvolutiveUnitary
  rfl

theorem isRealInvolutiveUnitary_one {n : Type*} [Fintype n] [DecidableEq n] :
    IsRealInvolutiveUnitary (1 : Matrix n n ℂ) := by
  rw [isRealInvolutiveUnitary_iff]
  refine ⟨fun i j ↦ ?_, by simp, by simp⟩
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

theorem IsRealInvolutiveUnitary.conjTranspose_eq_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    Rᴴ = Rᵀ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  exact Complex.ext (by simp) (by simp [hR.1 j i])

theorem IsRealInvolutiveUnitary.transpose_eq {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    Rᵀ = R := by
  have h1 : Rᵀ * R = 1 := by
    rw [← hR.conjTranspose_eq_transpose]
    exact hR.2.1
  calc
    Rᵀ = Rᵀ * (R * R) := by rw [hR.2.2, Matrix.mul_one]
    _ = (Rᵀ * R) * R := by rw [Matrix.mul_assoc]
    _ = R := by rw [h1, Matrix.one_mul]

theorem IsRealInvolutiveUnitary.isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    R.IsHermitian := by
  change Rᴴ = R
  rw [hR.conjTranspose_eq_transpose, hR.transpose_eq]

/-- The transpose-like involution $M^\rho = C_2 M^\top C_2$ intertwining matrix transposition
with a real involutive rotation $C_2$. -/
def rhoInvolution {n : Type*} [Fintype n] (C₂ M : Matrix n n ℂ) : Matrix n n ℂ :=
  C₂ * Mᵀ * C₂

theorem rhoInvolution_def {n : Type*} [Fintype n] (C₂ M : Matrix n n ℂ) :
    rhoInvolution C₂ M = C₂ * Mᵀ * C₂ := by
  unfold rhoInvolution
  rfl

@[simp]
theorem rhoInvolution_apply {n : Type*} [Fintype n] (C₂ M : Matrix n n ℂ) (i j : n) :
    rhoInvolution C₂ M i j = (C₂ * Mᵀ * C₂) i j := by
  unfold rhoInvolution
  rfl

@[simp]
theorem rhoInvolution_one {n : Type*} [Fintype n] [DecidableEq n] {C₂ : Matrix n n ℂ}
    (hC₂ : C₂ * C₂ = 1) :
    rhoInvolution C₂ 1 = 1 := by
  simp [rhoInvolution, hC₂]

@[simp]
theorem rhoInvolution_zero {n : Type*} [Fintype n] (C₂ : Matrix n n ℂ) :
    rhoInvolution C₂ 0 = 0 := by
  simp [rhoInvolution]

theorem rhoInvolution_add {n : Type*} [Fintype n] (C₂ A B : Matrix n n ℂ) :
    rhoInvolution C₂ (A + B) = rhoInvolution C₂ A + rhoInvolution C₂ B := by
  simp [rhoInvolution, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]

theorem rhoInvolution_neg {n : Type*} [Fintype n] (C₂ A : Matrix n n ℂ) :
    rhoInvolution C₂ (-A) = -rhoInvolution C₂ A := by
  simp [rhoInvolution]

theorem rhoInvolution_smul {n : Type*} [Fintype n] (c : ℂ) (C₂ A : Matrix n n ℂ) :
    rhoInvolution C₂ (c • A) = c • rhoInvolution C₂ A := by
  simp [rhoInvolution]

theorem IsRealInvolutiveUnitary.rhoInvolution_involutive {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (M : Matrix n n ℂ) :
    rhoInvolution C₂ (rhoInvolution C₂ M) = M := by
  rw [rhoInvolution_def, rhoInvolution_def]
  calc
    C₂ * (C₂ * Mᵀ * C₂)ᵀ * C₂ = C₂ * (C₂ᵀ * M * C₂ᵀ) * C₂ := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (C₂ * C₂) * M * (C₂ * C₂) := by
      rw [hC₂.transpose_eq]
      simp [Matrix.mul_assoc]
    _ = M := by
      rw [hC₂.2.2, Matrix.one_mul, Matrix.mul_one]

theorem IsRealInvolutiveUnitary.rhoInvolution_mul {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (A B : Matrix n n ℂ) :
    rhoInvolution C₂ (A * B) = rhoInvolution C₂ B * rhoInvolution C₂ A := by
  simp only [rhoInvolution_def]
  calc
    C₂ * (A * B)ᵀ * C₂ = C₂ * (Bᵀ * Aᵀ) * C₂ := by rw [Matrix.transpose_mul]
    _ = (C₂ * Bᵀ) * (1 * (Aᵀ * C₂)) := by simp [Matrix.mul_assoc]
    _ = (C₂ * Bᵀ) * ((C₂ * C₂) * (Aᵀ * C₂)) := by rw [hC₂.2.2]
    _ = (C₂ * Bᵀ * C₂) * (C₂ * Aᵀ * C₂) := by simp [Matrix.mul_assoc]

theorem IsRealInvolutiveUnitary.conjTranspose_rhoInvolution {n : Type*} [Fintype n]
    [DecidableEq n] {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (M : Matrix n n ℂ) :
    (rhoInvolution C₂ M)ᴴ = rhoInvolution C₂ Mᴴ := by
  have hMT : Mᵀᴴ = Mᴴᵀ := by
    ext i j
    rfl
  simp only [rhoInvolution_def, Matrix.conjTranspose_mul, hC₂.isHermitian.eq, hMT,
    Matrix.mul_assoc]

/-! ### $\mathcal{S}^{(-,-,+)}$-symmetry for antiunitary symmetries -/

/-- The antiunitary operator $\mathcal{R}(\mathbf{v}) = C_2 \overline{\mathbf{v}}$ acting on
$\mathbb{C}^n$. -/
def antiunitaryAction {n : Type*} [Fintype n] (C₂ : Matrix n n ℂ) (v : n → ℂ) : n → ℂ :=
  C₂ *ᵥ star v

@[simp]
theorem antiunitaryAction_apply {n : Type*} [Fintype n] (C₂ : Matrix n n ℂ) (v : n → ℂ) :
    antiunitaryAction C₂ v = C₂ *ᵥ star v := by
  unfold antiunitaryAction
  rfl

/-- A triple of operators $(X, Y, H)$ has $\mathcal{S}^{(-,-,+)}$-symmetry with respect to an
antiunitary map $\mathcal{S} : \mathbb{C}^n \to \mathbb{C}^n$ if $X, Y, H$ are Hermitian, $X$ and
$Y$ anticommute with $\mathcal{S}$, and $H$ commutes with $\mathcal{S}$. -/
def IsAntiunitaryTripleSymm {n : Type*} [Fintype n] (S : (n → ℂ) → (n → ℂ))
    (X Y H : Matrix n n ℂ) : Prop :=
  X.IsHermitian ∧ Y.IsHermitian ∧ H.IsHermitian ∧
    (∀ v, S (X *ᵥ v) = (-X) *ᵥ S v) ∧
    (∀ v, S (Y *ᵥ v) = (-Y) *ᵥ S v) ∧
    (∀ v, S (H *ᵥ v) = H *ᵥ S v)

/-- Matrix characterization of $\mathcal{R}^{(-,-,+)}$-symmetry: $X, Y, H$ are Hermitian with
$X^\rho = -X$, $Y^\rho = -Y$, and $H^\rho = H$. -/
def IsC2TSymmetricTriple {n : Type*} [Fintype n] (C₂ X Y H : Matrix n n ℂ) : Prop :=
  X.IsHermitian ∧ Y.IsHermitian ∧ H.IsHermitian ∧
    rhoInvolution C₂ X = -X ∧
    rhoInvolution C₂ Y = -Y ∧
    rhoInvolution C₂ H = H

theorem isC2TSymmetricTriple_iff {n : Type*} [Fintype n] (C₂ X Y H : Matrix n n ℂ) :
    IsC2TSymmetricTriple C₂ X Y H ↔
      X.IsHermitian ∧ Y.IsHermitian ∧ H.IsHermitian ∧
        rhoInvolution C₂ X = -X ∧ rhoInvolution C₂ Y = -Y ∧ rhoInvolution C₂ H = H := by
  unfold IsC2TSymmetricTriple
  rfl

/-- Standard-basis $\mathcal{K}^{(-,-,+)}$-symmetry (where $C_2 = I$ and $\rho = \top$):
$X, Y, H$ are Hermitian with $X^\top = -X$, $Y^\top = -Y$, and $H^\top = H$. -/
def IsConjSymmetricTriple {n : Type*} [Fintype n] [DecidableEq n] (X Y H : Matrix n n ℂ) : Prop :=
  IsC2TSymmetricTriple 1 X Y H

theorem isConjSymmetricTriple_iff {n : Type*} [Fintype n] [DecidableEq n]
    (X Y H : Matrix n n ℂ) :
    IsConjSymmetricTriple X Y H ↔
      X.IsHermitian ∧ Y.IsHermitian ∧ H.IsHermitian ∧ Xᵀ = -X ∧ Yᵀ = -Y ∧ Hᵀ = H := by
  simp [IsConjSymmetricTriple, IsC2TSymmetricTriple, rhoInvolution]

private lemma hermitian_skew_re_zero {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hMT : Mᵀ = -M) (i j : n) :
    (M i j).re = 0 := by
  have h1 : M j i = -M i j := congrFun (congrFun hMT i) j
  have h2 : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  rw [h1] at h2
  have hre := congrArg Complex.re h2
  simp only [star_neg, Complex.star_def, Complex.neg_re, Complex.conj_re] at hre
  linarith

private lemma hermitian_symm_im_zero {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hMT : Mᵀ = M) (i j : n) :
    (M i j).im = 0 := by
  have h1 : M j i = M i j := congrFun (congrFun hMT i) j
  have h2 : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  rw [h1] at h2
  have him := congrArg Complex.im h2
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

private lemma transpose_eq_neg_of_hermitian_re_zero {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hMr : ∀ i j, (M i j).re = 0) :
    Mᵀ = -M := by
  ext i j
  have h2 : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  apply Complex.ext
  · simp [hMr j i, hMr i j]
  · have him := congrArg Complex.im h2
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.neg_im]
    linarith

private lemma transpose_eq_of_hermitian_im_zero {n : Type*} {M : Matrix n n ℂ}
    (hM : M.IsHermitian) (hMi : ∀ i j, (M i j).im = 0) :
    Mᵀ = M := by
  ext i j
  have h2 : star (M j i) = M i j := congrFun (congrFun hM.eq i) j
  simp only [Matrix.transpose_apply]
  apply Complex.ext
  · have hre := congrArg Complex.re h2
    simpa [Complex.star_def] using hre
  · simp [hMi j i, hMi i j]

theorem isConjSymmetricTriple_iff_real_imag {n : Type*} [Fintype n] [DecidableEq n]
    (X Y H : Matrix n n ℂ) :
    IsConjSymmetricTriple X Y H ↔
      X.IsHermitian ∧ Y.IsHermitian ∧ H.IsHermitian ∧
      (∀ i j, (X i j).re = 0) ∧ (∀ i j, (Y i j).re = 0) ∧ (∀ i j, (H i j).im = 0) := by
  rw [isConjSymmetricTriple_iff]
  exact ⟨fun ⟨hX, hY, hH, hXT, hYT, hHT⟩ ↦
      ⟨hX, hY, hH, hermitian_skew_re_zero hX hXT, hermitian_skew_re_zero hY hYT,
        hermitian_symm_im_zero hH hHT⟩,
    fun ⟨hX, hY, hH, hXr, hYr, hHi⟩ ↦
      ⟨hX, hY, hH, transpose_eq_neg_of_hermitian_re_zero hX hXr,
        transpose_eq_neg_of_hermitian_re_zero hY hYr,
        transpose_eq_of_hermitian_im_zero hH hHi⟩⟩

private lemma star_mulVec_eq {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) :
    star (M *ᵥ v) = M.map star *ᵥ star v := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private lemma antiunitaryAction_mulVec_iff {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {M : Matrix n n ℂ} (hM : M.IsHermitian) (ε : ℂ) :
    (∀ v, antiunitaryAction C₂ (M *ᵥ v) = (ε • M) *ᵥ antiunitaryAction C₂ v) ↔
      rhoInvolution C₂ M = ε • M := by
  have h1 : ∀ v, antiunitaryAction C₂ (M *ᵥ v) = (C₂ * M.map star) *ᵥ star v := by
    intro v
    rw [antiunitaryAction_apply, star_mulVec_eq, Matrix.mulVec_mulVec]
  have h2 : ∀ v, (ε • M) *ᵥ antiunitaryAction C₂ v = ((ε • M) * C₂) *ᵥ star v := by
    intro v
    rw [antiunitaryAction_apply, Matrix.mulVec_mulVec]
  have hMstar : M.map star = Mᵀ := by
    ext i j
    have hij := congrFun (congrFun hM.eq j) i
    simpa [Matrix.conjTranspose_apply] using hij
  constructor
  · intro h
    have hmat : C₂ * Mᵀ = (ε • M) * C₂ := by
      rw [← hMstar]
      ext i j
      let ej : n → ℂ := Pi.single j 1
      have hv := congrFun (h ej) i
      rw [h1, h2] at hv
      have hsingle : star ej = ej := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [ej]
        · simp [ej, Pi.single_eq_of_ne hk]
      rw [hsingle] at hv
      simpa [ej] using hv
    calc
      rhoInvolution C₂ M = (C₂ * Mᵀ) * C₂ := rhoInvolution_def C₂ M
      _ = ((ε • M) * C₂) * C₂ := by rw [hmat]
      _ = ε • M := by rw [Matrix.mul_assoc, hC₂.2.2, Matrix.mul_one]
  · intro h v
    rw [h1, h2, hMstar]
    have hmat : C₂ * Mᵀ = (ε • M) * C₂ := by
      calc
        C₂ * Mᵀ = (C₂ * Mᵀ * C₂) * C₂ := by rw [Matrix.mul_assoc, hC₂.2.2, Matrix.mul_one]
        _ = rhoInvolution C₂ M * C₂ := by rw [← rhoInvolution_def]
        _ = (ε • M) * C₂ := by rw [h]
    rw [hmat]

theorem IsRealInvolutiveUnitary.isAntiunitaryTripleSymm_iff {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (X Y H : Matrix n n ℂ) :
    IsAntiunitaryTripleSymm (antiunitaryAction C₂) X Y H ↔ IsC2TSymmetricTriple C₂ X Y H := by
  refine ⟨fun ⟨hX, hY, hH, hSX, hSY, hSH⟩ ↦ ⟨hX, hY, hH, ?_, ?_, ?_⟩,
    fun ⟨hX, hY, hH, hRX, hRY, hRH⟩ ↦ ⟨hX, hY, hH, ?_, ?_, ?_⟩⟩
  · have := (antiunitaryAction_mulVec_iff hC₂ hX (-1)).mp (by simpa using hSX)
    simpa using this
  · have := (antiunitaryAction_mulVec_iff hC₂ hY (-1)).mp (by simpa using hSY)
    simpa using this
  · have := (antiunitaryAction_mulVec_iff hC₂ hH 1).mp (by simpa using hSH)
    simpa using this
  · have := (antiunitaryAction_mulVec_iff hC₂ hX (-1)).mpr (by simpa using hRX)
    simpa using this
  · have := (antiunitaryAction_mulVec_iff hC₂ hY (-1)).mpr (by simpa using hRY)
    simpa using this
  · have := (antiunitaryAction_mulVec_iff hC₂ hH 1).mpr (by simpa using hRH)
    simpa using this

/-! ### Canonical unitary change of basis $W = \frac{1}{\sqrt{2}}(R + iI)$ -/

/-- The canonical unitary change-of-basis matrix $W = \frac{1}{\sqrt{2}}(R + i I)$ intertwining
$R$-transposition with standard matrix transposition. -/
noncomputable def basisChangeW {n : Type*} [DecidableEq n] (R : Matrix n n ℂ) :
    Matrix n n ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • (R + Complex.I • 1)

theorem basisChangeW_def {n : Type*} [DecidableEq n] (R : Matrix n n ℂ) :
    basisChangeW R = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (R + Complex.I • 1) := by
  unfold basisChangeW
  rfl

theorem IsRealInvolutiveUnitary.basisChangeW_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    (basisChangeW R)ᴴ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • (R - Complex.I • 1) := by
  rw [basisChangeW_def, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hR.isHermitian.eq]
  simp [sub_eq_add_neg]

theorem IsRealInvolutiveUnitary.basisChangeW_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    (basisChangeW R)ᵀ = basisChangeW R := by
  rw [basisChangeW_def]
  simp only [Matrix.transpose_smul, Matrix.transpose_add, hR.transpose_eq, Matrix.transpose_one]

theorem IsRealInvolutiveUnitary.basisChangeW_mem_unitaryGroup {n : Type*} [Fintype n]
    [DecidableEq n] {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    basisChangeW R ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (basisChangeW R)ᴴ * basisChangeW R = 1
  rw [hR.basisChangeW_conjTranspose, basisChangeW_def, smul_mul_smul_comm]
  have hprod : (R - Complex.I • 1) * (R + Complex.I • 1) = (2 : ℂ) • 1 := by
    calc
      (R - Complex.I • 1) * (R + Complex.I • 1)
          = R * R + R * (Complex.I • 1) - (Complex.I • 1) * R -
              (Complex.I • 1) * (Complex.I • 1) := by
            rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, sub_sub]
      _ = 1 - (Complex.I * Complex.I) • (1 : Matrix n n ℂ) := by
            rw [hR.2.2]
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
            abel
      _ = (2 : ℂ) • 1 := by
            rw [Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add,
              ← two_smul ℂ (1 : Matrix n n ℂ)]
  rw [hprod, smul_smul]
  have hscalar : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) * (2 : ℂ) = 1 := by
    norm_cast
    have hs : (0 : ℝ) ≤ 2 := by norm_num
    field_simp
    nlinarith [Real.sq_sqrt hs]
  rw [hscalar, one_smul]

theorem IsRealInvolutiveUnitary.basisChangeW_mul_conjTranspose {n : Type*} [Fintype n]
    [DecidableEq n] {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    basisChangeW R * (basisChangeW R)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp hR.basisChangeW_mem_unitaryGroup

theorem IsRealInvolutiveUnitary.conjTranspose_mul_basisChangeW {n : Type*} [Fintype n]
    [DecidableEq n] {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) :
    (basisChangeW R)ᴴ * basisChangeW R = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp hR.basisChangeW_mem_unitaryGroup

/-- Conjugating by $W = \frac{1}{\sqrt{2}}(R + i I)$ intertwines $M^\rho = R M^\top R$ with
standard matrix transposition: $(W M W^\dagger)^\top = W (R M^\top R) W^\dagger$. -/
theorem IsRealInvolutiveUnitary.basisChangeW_transpose_conj {n : Type*} [Fintype n] [DecidableEq n]
    {R : Matrix n n ℂ} (hR : IsRealInvolutiveUnitary R) (M : Matrix n n ℂ) :
    (basisChangeW R * M * (basisChangeW R)ᴴ)ᵀ =
      basisChangeW R * rhoInvolution R M * (basisChangeW R)ᴴ := by
  have hWR : basisChangeW R * R = Complex.I • (basisChangeW R)ᴴ := by
    rw [hR.basisChangeW_conjTranspose, basisChangeW_def, Matrix.smul_mul, Matrix.add_mul,
      hR.2.2, Matrix.smul_mul, Matrix.one_mul, smul_comm Complex.I]
    congr 1
    calc
      1 + Complex.I • R = (Complex.I * (-Complex.I)) • (1 : Matrix n n ℂ) + Complex.I • R := by
        simp [Complex.I_mul_I]
      _ = Complex.I • R - Complex.I • (Complex.I • 1) := by
        rw [smul_smul, sub_eq_add_neg, ← neg_smul, ← mul_neg]
        abel
      _ = Complex.I • (R - Complex.I • 1) := by rw [smul_sub]
  have hRWstar : R * (basisChangeW R)ᴴ = (-Complex.I) • basisChangeW R := by
    rw [hR.basisChangeW_conjTranspose, basisChangeW_def, Matrix.mul_smul, Matrix.mul_sub,
      hR.2.2, Matrix.mul_smul, Matrix.mul_one, smul_comm (-Complex.I)]
    congr 1
    calc
      1 - Complex.I • R = (-Complex.I * Complex.I) • (1 : Matrix n n ℂ) - Complex.I • R := by
        simp [Complex.I_mul_I]
      _ = (-Complex.I) • R + (-Complex.I) • (Complex.I • 1) := by
        rw [smul_smul, sub_eq_add_neg, ← neg_smul]
        abel
      _ = (-Complex.I) • (R + Complex.I • 1) := by rw [smul_add]
  have hlhs : (basisChangeW R * M * (basisChangeW R)ᴴ)ᵀ =
      (basisChangeW R)ᴴ * Mᵀ * basisChangeW R := by
    have hWT : (basisChangeW R)ᴴᵀ = (basisChangeW R)ᴴ := by
      have hcomm : (basisChangeW R)ᴴᵀ = (basisChangeW R)ᵀᴴ := by ext i j; rfl
      rw [hcomm, hR.basisChangeW_transpose]
    calc
      (basisChangeW R * M * (basisChangeW R)ᴴ)ᵀ
          = (basisChangeW R)ᴴᵀ * (basisChangeW R * M)ᵀ := Matrix.transpose_mul _ _
      _ = (basisChangeW R)ᴴᵀ * (Mᵀ * (basisChangeW R)ᵀ) := by rw [Matrix.transpose_mul]
      _ = (basisChangeW R)ᴴ * Mᵀ * basisChangeW R := by
          rw [hWT, hR.basisChangeW_transpose, Matrix.mul_assoc]
  rw [hlhs, rhoInvolution_def]
  calc
    (basisChangeW R)ᴴ * Mᵀ * basisChangeW R
        = (Complex.I * (-Complex.I)) • ((basisChangeW R)ᴴ * Mᵀ * basisChangeW R) := by
          simp [Complex.I_mul_I]
    _ = (Complex.I • (basisChangeW R)ᴴ) * Mᵀ * ((-Complex.I) • basisChangeW R) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = (basisChangeW R * R) * Mᵀ * (R * (basisChangeW R)ᴴ) := by
          rw [← hWR, ← hRWstar]
    _ = basisChangeW R * (R * Mᵀ * R) * (basisChangeW R)ᴴ := by
          simp [Matrix.mul_assoc]

/-- Conjugating a $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$ by $W$ yields a
$\mathcal{K}^{(-,-,+)}$-symmetric triple $(W X W^\dagger, W Y W^\dagger, W H W^\dagger)$. -/
theorem IsRealInvolutiveUnitary.isConjSymmetricTriple_conj_basisChangeW {n : Type*} [Fintype n]
    [DecidableEq n] {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {X Y H : Matrix n n ℂ} (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    IsConjSymmetricTriple
      (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ) := by
  rcases hSymm with ⟨hX, hY, hH, hRX, hRY, hRH⟩
  rw [isConjSymmetricTriple_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂) hX
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂) hY
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂) hH
  · rw [hC₂.basisChangeW_transpose_conj, hRX]
    simp
  · rw [hC₂.basisChangeW_transpose_conj, hRY]
    simp
  · rw [hC₂.basisChangeW_transpose_conj, hRH]

/-! ### Spectral localizer, local Clifford gap, and $\mathbb{Z}_2$ fragile marker -/

/-- The $\kappa$-scaled spectral localizer
$L^\kappa_{(x,y,E)}(X,Y,H) = \kappa(X - xI)\otimes \sigma_x + \kappa(Y - yI)\otimes \sigma_z
+ (H - EI)\otimes \sigma_y$. -/
def spectralLocalizerScaled {n : Type*} [DecidableEq n]
    (κ x y E : ℝ) (X Y H : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  ((κ : ℂ) • (X - (x : ℂ) • 1)) ⊗ₖ sigmaX +
  ((κ : ℂ) • (Y - (y : ℂ) • 1)) ⊗ₖ sigmaZ +
  (H - (E : ℂ) • 1) ⊗ₖ sigmaY

/-- The spectral localizer at unit scaling ($\kappa = 1$):
$L_{(x,y,E)}(X,Y,H) = (X - xI)\otimes \sigma_x + (Y - yI)\otimes \sigma_z
+ (H - EI)\otimes \sigma_y$. -/
def spectralLocalizer {n : Type*} [DecidableEq n]
    (x y E : ℝ) (X Y H : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  spectralLocalizerScaled 1 x y E X Y H

/-- The spectral localizer at the position-energy origin $(0, 0, 0)$. -/
def spectralLocalizerOrigin {n : Type*} [DecidableEq n]
    (X Y H : Matrix n n ℂ) : Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  spectralLocalizer 0 0 0 X Y H

theorem spectralLocalizerScaled_def {n : Type*} [DecidableEq n]
    (κ x y E : ℝ) (X Y H : Matrix n n ℂ) :
    spectralLocalizerScaled κ x y E X Y H =
      ((κ : ℂ) • (X - (x : ℂ) • 1)) ⊗ₖ sigmaX +
      ((κ : ℂ) • (Y - (y : ℂ) • 1)) ⊗ₖ sigmaZ +
      (H - (E : ℂ) • 1) ⊗ₖ sigmaY := by
  unfold spectralLocalizerScaled
  rfl

theorem spectralLocalizer_eq_scaled {n : Type*} [DecidableEq n]
    (x y E : ℝ) (X Y H : Matrix n n ℂ) :
    spectralLocalizer x y E X Y H = spectralLocalizerScaled 1 x y E X Y H := by
  unfold spectralLocalizer
  rfl

theorem spectralLocalizerOrigin_eq {n : Type*} [DecidableEq n]
    (X Y H : Matrix n n ℂ) :
    spectralLocalizerOrigin X Y H =
      X ⊗ₖ sigmaX + Y ⊗ₖ sigmaZ + H ⊗ₖ sigmaY := by
  simp [spectralLocalizerOrigin, spectralLocalizer, spectralLocalizerScaled]

theorem spectralLocalizerScaled_eq_origin {n : Type*} [DecidableEq n]
    (κ x y E : ℝ) (X Y H : Matrix n n ℂ) :
    spectralLocalizerScaled κ x y E X Y H =
      spectralLocalizerOrigin ((κ : ℂ) • (X - (x : ℂ) • 1))
        ((κ : ℂ) • (Y - (y : ℂ) • 1)) (H - (E : ℂ) • 1) := by
  rw [spectralLocalizerOrigin_eq, spectralLocalizerScaled_def]

private lemma isHermitian_kronecker_of_isHermitian {n m : Type*}
    {A : Matrix n n ℂ} {B : Matrix m m ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have ha := congrFun (congrFun hA.eq i₁) j₁
  have hb := congrFun (congrFun hB.eq i₂) j₂
  simp only [Matrix.conjTranspose_apply] at ha hb
  rw [ha, hb, mul_comm]

private lemma isHermitian_real_smul_sub_one {n : Type*} [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    (A - (r : ℂ) • (1 : Matrix n n ℂ)).IsHermitian := by
  change (A - (r : ℂ) • (1 : Matrix n n ℂ))ᴴ = A - (r : ℂ) • (1 : Matrix n n ℂ)
  rw [Matrix.conjTranspose_sub, hA.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  simp

private lemma isHermitian_real_smul {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [Matrix.conjTranspose_smul, hA.eq]
  simp

private lemma transpose_kronecker {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  rfl

private lemma neg_kronecker_left {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

private lemma kronecker_neg_right {n m : Type*} (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [Matrix.kroneckerMap_apply]

theorem spectralLocalizerScaled_isHermitian {n : Type*} [DecidableEq n]
    (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    (spectralLocalizerScaled κ x y E X Y H).IsHermitian := by
  rw [spectralLocalizerScaled_def]
  refine Matrix.IsHermitian.add (Matrix.IsHermitian.add ?_ ?_) ?_
  · exact isHermitian_kronecker_of_isHermitian
      (isHermitian_real_smul (isHermitian_real_smul_sub_one hX x) κ) sigmaX_isHermitian
  · exact isHermitian_kronecker_of_isHermitian
      (isHermitian_real_smul (isHermitian_real_smul_sub_one hY y) κ) sigmaZ_isHermitian
  · exact isHermitian_kronecker_of_isHermitian
      (isHermitian_real_smul_sub_one hH E) sigmaY_isHermitian

theorem spectralLocalizer_isHermitian {n : Type*} [DecidableEq n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian) :
    (spectralLocalizer x y E X Y H).IsHermitian :=
  spectralLocalizerScaled_isHermitian 1 x y E hX hY hH

theorem spectralLocalizerScaled_transpose {n : Type*} [DecidableEq n]
    (κ x y E : ℝ) (X Y H : Matrix n n ℂ) :
    (spectralLocalizerScaled κ x y E X Y H)ᵀ =
      ((κ : ℂ) • (Xᵀ - (x : ℂ) • 1)) ⊗ₖ sigmaX +
      ((κ : ℂ) • (Yᵀ - (y : ℂ) • 1)) ⊗ₖ sigmaZ -
      (Hᵀ - (E : ℂ) • 1) ⊗ₖ sigmaY := by
  rw [spectralLocalizerScaled_def]
  simp only [Matrix.transpose_add, transpose_kronecker, Matrix.transpose_smul,
    Matrix.transpose_sub, Matrix.transpose_one, sigmaX_transpose, sigmaY_transpose,
    sigmaZ_transpose, kronecker_neg_right]
  abel

theorem spectralLocalizerScaled_isAlternating_at_origin {n : Type*} [DecidableEq n]
    (κ E : ℝ) {X Y H : Matrix n n ℂ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hH : Hᵀ = H) :
    (spectralLocalizerScaled κ 0 0 E X Y H).IsAlternating := by
  rw [Matrix.isAlternating_iff_transpose_eq_neg (fun _ hx ↦ CharZero.eq_neg_self_iff.mp
    (eq_neg_iff_add_eq_zero.mpr hx))]
  rw [spectralLocalizerScaled_transpose, hX, hY, hH, spectralLocalizerScaled_def]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, smul_neg, neg_kronecker_left]
  abel

/-- Skew-symmetry of $L^\kappa_{(x,y,E)}(W X W^\dagger, W Y W^\dagger, W H W^\dagger)$ holds if and
only if $(x, y) = (0, 0)$. -/
theorem spectralLocalizerScaled_isAlternating_iff {n : Type*} [DecidableEq n]
    [Nonempty n] {κ : ℝ} (hκ : κ ≠ 0) (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hH : Hᵀ = H) :
    (spectralLocalizerScaled κ x y E X Y H).IsAlternating ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hAlt
    have hT : (spectralLocalizerScaled κ x y E X Y H)ᵀ =
        -spectralLocalizerScaled κ x y E X Y H :=
      (Matrix.isAlternating_iff.mp hAlt).1
    rw [spectralLocalizerScaled_transpose, hX, hY, hH] at hT
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have h00 := congrFun (congrFun hT (i₀, 0)) (i₀, 0)
    have h01 := congrFun (congrFun hT (i₀, 0)) (i₀, 1)
    have hXii : X i₀ i₀ = 0 := by
      have h1 := congrFun (congrFun hX i₀) i₀
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
      exact CharZero.eq_neg_self_iff.mp h1
    have hYii : Y i₀ i₀ = 0 := by
      have h1 := congrFun (congrFun hY i₀) i₀
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1
      exact CharZero.eq_neg_self_iff.mp h1
    rw [spectralLocalizerScaled_def] at h00 h01
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply_eq, hXii, hYii,
      sigmaX_eq, sigmaY_eq, sigmaZ_eq, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul] at h00 h01
    have hκC : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
    have hyC : (y : ℂ) = 0 := by
      have : (2 : ℂ) * ((κ : ℂ) * (y : ℂ)) = 0 := by linear_combination -h00
      rcases mul_eq_zero.mp this with h2 | hky
      · norm_num at h2
      · exact (mul_eq_zero.mp hky).resolve_left hκC
    have hxC : (x : ℂ) = 0 := by
      have : (2 : ℂ) * ((κ : ℂ) * (x : ℂ)) = 0 := by linear_combination -h01
      rcases mul_eq_zero.mp this with h2 | hkx
      · norm_num at h2
      · exact (mul_eq_zero.mp hkx).resolve_left hκC
    exact ⟨Complex.ofReal_eq_zero.mp hxC, Complex.ofReal_eq_zero.mp hyC⟩
  · rintro ⟨rfl, rfl⟩
    exact spectralLocalizerScaled_isAlternating_at_origin κ E hX hY hH

/-- Conjugating $L_{(0,0,E)}(X,Y,H)$ by $W \otimes I_2$ equals
$L_{(0,0,E)}(W X W^\dagger, W Y W^\dagger, W H W^\dagger)$. -/
theorem unitary_kron_conj_spectralLocalizer {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W * Wᴴ = 1) (E : ℝ) (X Y H : Matrix n n ℂ) :
    (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * spectralLocalizer 0 0 E X Y H *
        (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      spectralLocalizer 0 0 E (W * X * Wᴴ) (W * Y * Wᴴ) (W * H * Wᴴ) := by
  have hstar : (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      Wᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    by_cases h : i₂ = j₂
    · subst h
      simp
    · have hji : j₂ ≠ i₂ := Ne.symm h
      simp [h, hji]
  rw [hstar, spectralLocalizer_eq_scaled, spectralLocalizer_eq_scaled,
    spectralLocalizerScaled_def, spectralLocalizerScaled_def]
  simp only [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.mul_add, Matrix.add_mul,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hW]

/-- The local Clifford gap
$\mu^\kappa_{(x,y,E)}(X,Y,H) = \min |\mathrm{spec}(L^\kappa_{(x,y,E)}(X,Y,H))|$. -/
noncomputable def localCliffordGapScaled {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizerScaled κ x y E X Y H).IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ |hHerm.eigenvalues₀ i|

/-- The unit-scaled local Clifford gap $\mu_{(x,y,E)}(X,Y,H)$. -/
noncomputable def localCliffordGap {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ |hHerm.eigenvalues₀ i|

theorem localCliffordGapScaled_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizerScaled κ x y E X Y H).IsHermitian) :
    localCliffordGapScaled κ x y E hHerm =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ |hHerm.eigenvalues₀ i| := by
  unfold localCliffordGapScaled
  rfl

theorem localCliffordGap_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) :
    localCliffordGap x y E hHerm =
      Finset.univ.inf' Finset.univ_nonempty fun i ↦ |hHerm.eigenvalues₀ i| := by
  unfold localCliffordGap
  rfl

theorem localCliffordGapScaled_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizerScaled κ x y E X Y H).IsHermitian) :
    0 ≤ localCliffordGapScaled κ x y E hHerm := by
  rw [localCliffordGapScaled_def, Finset.le_inf'_iff]
  intro i _
  exact abs_nonneg _

theorem localCliffordGapScaled_le_abs_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizerScaled κ x y E X Y H).IsHermitian)
    (i : Fin (Fintype.card (n × Fin 2))) :
    localCliffordGapScaled κ x y E hHerm ≤ |hHerm.eigenvalues₀ i| := by
  rw [localCliffordGapScaled_def]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem localCliffordGapScaled_pos_iff_isUnit {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (κ x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizerScaled κ x y E X Y H).IsHermitian) :
    0 < localCliffordGapScaled κ x y E hHerm ↔
      IsUnit (spectralLocalizerScaled κ x y E X Y H) := by
  rw [localCliffordGapScaled_def, Finset.lt_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, abs_pos]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hHerm.det_eq_prod_eigenvalues,
    Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, forall_true_left]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (n × Fin 2)))
  constructor
  · intro h idx
    have heq : hHerm.eigenvalues idx = hHerm.eigenvalues₀ (e.symm idx) := by
      simpa [e] using hHerm.eigenvalues_apply_equivOfCardEq (e.symm idx)
    rw [heq]
    exact Complex.ofReal_ne_zero.mpr (h (e.symm idx))
  · intro h i
    have heq : hHerm.eigenvalues (e i) = hHerm.eigenvalues₀ i :=
      hHerm.eigenvalues_apply_equivOfCardEq i
    rw [← heq]
    exact Complex.ofReal_ne_zero.mp (h (e i))

/-! ### Pfaffian and the energy-resolved $\mathbb{Z}_2$ topological invariant $\zeta_E$ -/

/-- Block-Pauli index equivalence `(Fin (2 * m) × Fin 2) ≃ Fin (2 * (2 * m))` placing the Pauli
spin index in the outer $2 \times 2$ block, matching the block-matrix convention
$\begin{bmatrix} Y & X - i H \\ X + i H & -Y \end{bmatrix}$ of the spectral localizer. -/
def pauliBlockEquiv (m : ℕ) : Fin (2 * m) × Fin 2 ≃ Fin (2 * (2 * m)) :=
  (Equiv.prodComm (Fin (2 * m)) (Fin 2)).trans finProdFinEquiv

theorem pauliBlockEquiv_def (m : ℕ) :
    pauliBlockEquiv m =
      (Equiv.prodComm (Fin (2 * m)) (Fin 2)).trans finProdFinEquiv := by
  unfold pauliBlockEquiv
  rfl

@[simp]
theorem pauliBlockEquiv_symm_apply (m : ℕ) (i : Fin (2 * (2 * m))) :
    (pauliBlockEquiv m).symm i =
      (⟨i.1 % (2 * m), Nat.mod_lt _ (Nat.pos_of_ne_zero fun h ↦ by have := i.2; omega)⟩,
        ⟨i.1 / (2 * m), Nat.div_lt_of_lt_mul (by linarith [i.2])⟩) := by
  rw [pauliBlockEquiv_def]
  rfl

/-- Real sign function valued in $\{-1, 0, 1\} \subset \mathbb{Z}$. -/
noncomputable def realSignInt (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

@[simp]
theorem realSignInt_of_pos {x : ℝ} (hx : 0 < x) : realSignInt x = 1 := by
  unfold realSignInt
  simp [hx]

@[simp]
theorem realSignInt_of_neg {x : ℝ} (hx : x < 0) : realSignInt x = -1 := by
  unfold realSignInt
  have hnp : ¬ 0 < x := not_lt.mpr (le_of_lt hx)
  simp [hnp, hx]

@[simp]
theorem realSignInt_zero : realSignInt 0 = 0 := by
  unfold realSignInt
  simp

/-- Pfaffian of the spectral localizer $L_{(0,0,0)}(X,Y,H)$ in the $\mathcal{K}$-basis for a
$2m \times 2m$ triple $(X, Y, H)$ with $X^\top = -X$, $Y^\top = -Y$, $H^\top = H$. -/
noncomputable def pfaffianK {m : ℕ} (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hH : Hᵀ = H) : ℂ :=
  ((spectralLocalizerScaled_isAlternating_at_origin 1 0 hX hY hH).reindex
    (pauliBlockEquiv m)).pfaffian

/-- Pfaffian of $L_{(0,0,E)}(W X W^\dagger, W Y W^\dagger, W H W^\dagger)$ in the physical
$\mathcal{R}$-basis. -/
noncomputable def pfaffianR {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) : ℂ :=
  let hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
  have hAlt : (spectralLocalizerScaled 1 0 0 E
      (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ)).IsAlternating :=
    spectralLocalizerScaled_isAlternating_at_origin 1 E
      (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.1
      (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.2.1
      (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.2.2
  (hAlt.reindex (pauliBlockEquiv m)).pfaffian

/-- The energy-resolved $\mathbb{Z}_2$ fragile topological marker
$\zeta_E(X,Y,H) = \mathrm{sign}(\mathrm{Pf}(L_{(0,0,E)}(W X W^\dagger, W Y W^\dagger,
W H W^\dagger)))$, taking values in $\{-1, +1\}$ when $L_{(0,0,E)}$ is invertible. -/
noncomputable def fragileIndex {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) : ℤ :=
  realSignInt (pfaffianR C₂ hC₂ E X Y H hSymm).re

theorem pfaffianK_def {m : ℕ} (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hH : Hᵀ = H) :
    pfaffianK X Y H hX hY hH =
      ((spectralLocalizerScaled_isAlternating_at_origin 1 0 hX hY hH).reindex
        (pauliBlockEquiv m)).pfaffian := by
  unfold pfaffianK
  rfl

theorem pfaffianR_def {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    let hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
    have hAlt : (spectralLocalizerScaled 1 0 0 E
        (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ)).IsAlternating :=
      spectralLocalizerScaled_isAlternating_at_origin 1 E
        (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.1
        (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.2.1
        (isConjSymmetricTriple_iff _ _ _ |>.mp hConj).2.2.2.2.2
    pfaffianR C₂ hC₂ E X Y H hSymm = (hAlt.reindex (pauliBlockEquiv m)).pfaffian := by
  unfold pfaffianR
  rfl

theorem fragileIndex_def {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    fragileIndex C₂ hC₂ E X Y H hSymm = realSignInt (pfaffianR C₂ hC₂ E X Y H hSymm).re := by
  unfold fragileIndex
  rfl

theorem pfaffianK_sq_eq_det {m : ℕ} (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hH : Hᵀ = H) :
    (pfaffianK X Y H hX hY hH) ^ 2 = (spectralLocalizerOrigin X Y H).det := by
  unfold pfaffianK spectralLocalizerOrigin spectralLocalizer
  rw [Matrix.IsAlternating.pfaffian_sq_eq_det, Matrix.det_reindex_self]

theorem pfaffianK_im_eq_zero {m : ℕ} {X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hConj : IsConjSymmetricTriple X Y H) :
    (pfaffianK X Y H
      ((isConjSymmetricTriple_iff X Y H).mp hConj).2.2.2.1
      ((isConjSymmetricTriple_iff X Y H).mp hConj).2.2.2.2.1
      ((isConjSymmetricTriple_iff X Y H).mp hConj).2.2.2.2.2).im = 0 := by
  obtain ⟨_, _, _, hXr, hYr, hHi⟩ := (isConjSymmetricTriple_iff_real_imag X Y H).mp hConj
  obtain ⟨_, _, _, hXT, hYT, hHT⟩ := (isConjSymmetricTriple_iff X Y H).mp hConj
  let M₀ : Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℂ :=
    (spectralLocalizerScaled 1 0 0 0 X Y H).reindex (pauliBlockEquiv m) (pauliBlockEquiv m)
  have hM₀_alt : M₀.IsAlternating :=
    (spectralLocalizerScaled_isAlternating_at_origin 1 0 hXT hYT hHT).reindex (pauliBlockEquiv m)
  have hM₀_re : ∀ i j, (M₀ i j).re = 0 := by
    intro i j
    let p := (pauliBlockEquiv m).symm i
    let q := (pauliBlockEquiv m).symm j
    change (spectralLocalizerScaled 1 0 0 0 X Y H p q).re = 0
    rcases p with ⟨i₁, i₂⟩
    rcases q with ⟨j₁, j₂⟩
    rw [spectralLocalizerScaled_def]
    fin_cases i₂ <;> fin_cases j₂ <;>
      simp [Matrix.kroneckerMap_apply, sigmaX_eq, sigmaY_eq, sigmaZ_eq,
        hXr i₁ j₁, hYr i₁ j₁, hHi i₁ j₁]
  let A : Matrix (Fin (2 * (2 * m))) (Fin (2 * (2 * m))) ℝ :=
    Matrix.of fun i j ↦ (M₀ i j).im
  have hMA : M₀ = Complex.I • A.map (algebraMap ℝ ℂ) := by
    ext i j
    simp only [A, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
    apply Complex.ext
    · simp [hM₀_re i j]
    · simp
  have hA_alt : A.IsAlternating := by
    rw [Matrix.isAlternating_iff_transpose_eq_neg (fun _ hx ↦ CharZero.eq_neg_self_iff.mp
      (eq_neg_iff_add_eq_zero.mpr hx))]
    ext i j
    have hT := congrFun (congrFun (Matrix.isAlternating_iff.mp hM₀_alt).1 i) j
    have him := congrArg Complex.im hT
    simpa [A] using him
  have hpf : pfaffianK X Y H hXT hYT hHT =
      (Complex.I ^ (2 * m)) * ((hA_alt.pfaffian : ℝ) : ℂ) := by
    have h1 : (hA_alt.map (algebraMap ℝ ℂ)).pfaffian = ((hA_alt.pfaffian : ℝ) : ℂ) :=
      hA_alt.map_pfaffian (algebraMap ℝ ℂ)
    have h2 : ((hA_alt.map (algebraMap ℝ ℂ)).smul Complex.I).pfaffian =
        Complex.I ^ (2 * m) * (hA_alt.map (algebraMap ℝ ℂ)).pfaffian :=
      (hA_alt.map (algebraMap ℝ ℂ)).pfaffian_smul Complex.I
    have h3 : pfaffianK X Y H hXT hYT hHT =
        ((hA_alt.map (algebraMap ℝ ℂ)).smul Complex.I).pfaffian := by
      unfold pfaffianK
      exact Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun hMA i) j
    rw [h3, h2, h1]
  rw [hpf]
  have hIpow : Complex.I ^ (2 * m) = ((-1 : ℝ) ^ m : ℂ) := by
    rw [pow_mul, Complex.I_sq]
    norm_cast
  rw [hIpow]
  norm_cast

theorem pfaffianR_sq_eq_det {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    (pfaffianR C₂ hC₂ E X Y H hSymm) ^ 2 =
      (spectralLocalizer 0 0 E
        (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ)).det := by
  unfold pfaffianR
  rw [spectralLocalizer_eq_scaled, Matrix.IsAlternating.pfaffian_sq_eq_det,
    Matrix.det_reindex_self]

theorem pfaffianR_eq_pfaffianK {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    let hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
    pfaffianR C₂ hC₂ E X Y H hSymm =
      pfaffianK
        (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
        (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ - (E : ℂ) • 1)
        ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.1
        ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.2.1
        (by
          have hHT := ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.2.2
          simp [Matrix.transpose_sub, hHT]) := by
  intro hConj
  unfold pfaffianR pfaffianK
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
  simp [spectralLocalizerScaled_def]

theorem pfaffianR_im_eq_zero {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    (pfaffianR C₂ hC₂ E X Y H hSymm).im = 0 := by
  have hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
  have hConjE : IsConjSymmetricTriple
      (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ - (E : ℂ) • 1) := by
    rcases (isConjSymmetricTriple_iff _ _ _).mp hConj with ⟨hX, hY, hH, hXT, hYT, hHT⟩
    rw [isConjSymmetricTriple_iff]
    refine ⟨hX, hY, isHermitian_real_smul_sub_one hH E, hXT, hYT, ?_⟩
    simp [Matrix.transpose_sub, hHT]
  rw [pfaffianR_eq_pfaffianK C₂ hC₂ E X Y H hSymm]
  exact pfaffianK_im_eq_zero hConjE

theorem fragileIndex_mem_pm_one {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H)
    (hUnit : IsUnit (spectralLocalizer 0 0 E
      (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ))) :
    fragileIndex C₂ hC₂ E X Y H hSymm ∈ ({-1, 1} : Set ℤ) := by
  have hsq := pfaffianR_sq_eq_det C₂ hC₂ E X Y H hSymm
  have hdet : (spectralLocalizer 0 0 E
      (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
      (basisChangeW C₂ * H * (basisChangeW C₂)ᴴ)).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit)
  have hpf_ne : pfaffianR C₂ hC₂ E X Y H hSymm ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact hdet hsq.symm
  have hre_ne : (pfaffianR C₂ hC₂ E X Y H hSymm).re ≠ 0 := by
    intro hre
    apply hpf_ne
    exact Complex.ext hre (pfaffianR_im_eq_zero C₂ hC₂ E X Y H hSymm)
  unfold fragileIndex
  rcases lt_or_gt_of_ne hre_ne with hneg | hpos
  · left
    exact realSignInt_of_neg hneg
  · right
    exact realSignInt_of_pos hpos

/-! ### Model spaces $\mathcal{M}_\epsilon(\mathcal{R}, 2n)$,
$\mathcal{M}_\epsilon(\mathcal{K}, 2n)$, and spherical almost-commuting conjecture -/

/-- The model space $\mathcal{M}_\epsilon(\mathcal{R}, 2m)$ of $C_2\mathcal{T}$-symmetric triples
$(X, Y, H)$ with commuting position observables $X, Y$, locality bounds
$\lVert [H, X] \rVert \le \epsilon$, $\lVert [H, Y] \rVert \le \epsilon$, and invertible spectral
localizer $L_{(0,0,0)}(X,Y,H)$. -/
structure ModelTripleR {m : ℕ} (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (ε : ℝ) where
  /-- Position operator $X$. -/
  X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- Position operator $Y$. -/
  Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- Hamiltonian $H$. -/
  H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- $\mathcal{R}^{(-,-,+)}$-symmetry of $(X, Y, H)$. -/
  symm : IsC2TSymmetricTriple C₂ X Y H
  /-- Compatibility of position observables $[X, Y] = 0$. -/
  comm_X_Y : Commute X Y
  /-- Locality bound $\lVert [H, X] \rVert \le \epsilon$. -/
  comm_H_X : ‖H * X - X * H‖ ≤ ε
  /-- Locality bound $\lVert [H, Y] \rVert \le \epsilon$. -/
  comm_H_Y : ‖H * Y - Y * H‖ ≤ ε
  /-- Invertibility of $L_{(0,0,0)}(X, Y, H)$. -/
  invertible : IsUnit (spectralLocalizerOrigin X Y H)

/-- The transformed model space $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$ of
$\mathcal{K}^{(-,-,+)}$-symmetric triples with commuting $X, Y$. -/
structure ModelTripleK (m : ℕ) (ε : ℝ) where
  /-- Position operator $X$ (Hermitian, purely imaginary). -/
  X : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- Position operator $Y$ (Hermitian, purely imaginary). -/
  Y : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- Hamiltonian $H$ (Hermitian, real). -/
  H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ
  /-- $\mathcal{K}^{(-,-,+)}$-symmetry of $(X, Y, H)$. -/
  symm : IsConjSymmetricTriple X Y H
  /-- Compatibility of position observables $[X, Y] = 0$. -/
  comm_X_Y : Commute X Y
  /-- Locality bound $\lVert [H, X] \rVert \le \epsilon$. -/
  comm_H_X : ‖H * X - X * H‖ ≤ ε
  /-- Locality bound $\lVert [H, Y] \rVert \le \epsilon$. -/
  comm_H_Y : ‖H * Y - Y * H‖ ≤ ε
  /-- Invertibility of $L_{(0,0,0)}(X, Y, H)$. -/
  invertible : IsUnit (spectralLocalizerOrigin X Y H)

/-- The quadratic operator $Q(X, Y, H) = X^2 + Y^2 + H^2$ used in joint spectral flattening. -/
def quadraticOperator {n : Type*} [Fintype n]
    (X Y H : Matrix n n ℂ) : Matrix n n ℂ :=
  X * X + Y * Y + H * H

theorem quadraticOperator_def {n : Type*} [Fintype n]
    (X Y H : Matrix n n ℂ) :
    quadraticOperator X Y H = X * X + Y * Y + H * H := by
  unfold quadraticOperator
  rfl

/-- Repaired uniform approximation conjecture for almost-commuting almost-spherical triples in
the $\mathcal{K}^{(-,-,+)}$-basis by commuting spherical triples in the same symmetry picture
(Supplementary Conjecture SI.13, L1164–L1181, with the missing $\lVert [X_1, Y_1] \rVert \le
\delta$ commutator bound restored as documented in `README.md#formalization-notes`). -/
def SphericalAlmostCommutingKConjecture : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
    (X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
    IsConjSymmetricTriple X₁ Y₁ H₁ →
    ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
    ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
    ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
    ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
    ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
      IsConjSymmetricTriple X₂ Y₂ H₂ ∧
      Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
      quadraticOperator X₂ Y₂ H₂ = 1 ∧
      ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η

/-- Physical $\mathcal{R}^{(-,-,+)}$-basis formulation of the repaired uniform spherical
almost-commuting approximation conjecture (Supplementary Conjecture SI.13). -/
def SphericalAlmostCommutingC2TConjecture : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
    IsRealInvolutiveUnitary C₂ →
    ∀ X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
    IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ →
    ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
    ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
    ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
    ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
    ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
      IsC2TSymmetricTriple C₂ X₂ Y₂ H₂ ∧
      Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
      quadraticOperator X₂ Y₂ H₂ = 1 ∧
      ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η

theorem sphericalAlmostCommutingKConjecture_def :
    SphericalAlmostCommutingKConjecture =
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
        (X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        IsConjSymmetricTriple X₁ Y₁ H₁ →
        ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
        ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
        ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
        ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
        ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
          IsConjSymmetricTriple X₂ Y₂ H₂ ∧
          Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
          quadraticOperator X₂ Y₂ H₂ = 1 ∧
          ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η) := by
  unfold SphericalAlmostCommutingKConjecture
  rfl

theorem sphericalAlmostCommutingKConjecture_iff :
    SphericalAlmostCommutingKConjecture ↔
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ)
        (X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        IsConjSymmetricTriple X₁ Y₁ H₁ →
        ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
        ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
        ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
        ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
        ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
          IsConjSymmetricTriple X₂ Y₂ H₂ ∧
          Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
          quadraticOperator X₂ Y₂ H₂ = 1 ∧
          ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η :=
  Iff.rfl

theorem sphericalAlmostCommutingC2TConjecture_def :
    SphericalAlmostCommutingC2TConjecture =
      (∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        IsRealInvolutiveUnitary C₂ →
        ∀ X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ →
        ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
        ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
        ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
        ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
        ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
          IsC2TSymmetricTriple C₂ X₂ Y₂ H₂ ∧
          Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
          quadraticOperator X₂ Y₂ H₂ = 1 ∧
          ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η) := by
  unfold SphericalAlmostCommutingC2TConjecture
  rfl

theorem sphericalAlmostCommutingC2TConjecture_iff :
    SphericalAlmostCommutingC2TConjecture ↔
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
        IsRealInvolutiveUnitary C₂ →
        ∀ X₁ Y₁ H₁ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        IsC2TSymmetricTriple C₂ X₁ Y₁ H₁ →
        ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ δ →
        ‖H₁ * X₁ - X₁ * H₁‖ ≤ δ →
        ‖H₁ * Y₁ - Y₁ * H₁‖ ≤ δ →
        ‖quadraticOperator X₁ Y₁ H₁ - 1‖ ≤ δ →
        ∃ X₂ Y₂ H₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
          IsC2TSymmetricTriple C₂ X₂ Y₂ H₂ ∧
          Commute X₂ Y₂ ∧ Commute H₂ X₂ ∧ Commute H₂ Y₂ ∧
          quadraticOperator X₂ Y₂ H₂ = 1 ∧
          ‖X₂ - X₁‖ ≤ η ∧ ‖Y₂ - Y₁‖ ≤ η ∧ ‖H₂ - H₁‖ ≤ η :=
  Iff.rfl

end

end Papers.arxiv_2503_03948
