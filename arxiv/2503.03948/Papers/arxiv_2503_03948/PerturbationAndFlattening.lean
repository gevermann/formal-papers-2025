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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2503_03948.Defs
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Symmetry Picture Isometries, Perturbation Robustness, Flattening, and Local Chern Comparison

This module formalizes two-site $\rho$-involutions, unitary isometries between the physical
$\mathcal{R}^{(-,-,+)}$ and transformed $\mathcal{K}^{(-,-,+)}$ model spaces, the alternative
Kronecker-conjugated Pfaffian formula, Weyl perturbation robustness of the local Clifford gap and
$\mathbb{Z}_2$ fragile marker $\zeta_E$, quadratic gap estimates, symmetry preservation under
polynomial spectral flattening and straight-line interpolation, equivalence of the
$\mathcal{K}^{(-,-,+)}$ and $\mathcal{R}^{(-,-,+)}$ spherical almost-commuting conjectures, and
vanishing of the local Chern marker at $x = y = 0$ under $C_2\mathcal{T}$ symmetry from Lee, Wong,
Vaidya, Loring, and Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy*
(`arXiv:2503.03948v1`).

## Source correspondence

* Remark SI.1 (L512–L548, Eq. S5): `isRealInvolutiveUnitary_sigmaX`,
  `rhoInvolution_sigmaX_two_by_two`, `rhoInvolution_one_two_by_two`,
  `rhoInvolution_one_eq_transpose`.
* Section SI.C (L636–L660, Eqs. S11–S12): `l2_opNorm_unitary_conj`,
  `isUnit_spectralLocalizerOrigin_unitary_conj`, `modelTripleEquiv`, `modelTripleEquiv_dist_X`,
  `modelTripleEquiv_dist_Y`, `modelTripleEquiv_dist_H`.
* Section SI.D (Eq. S23, L994–L999): `isAlternating_kron_conj_spectralLocalizer`,
  `pfaffianR_eq_kron_conj_pfaffian`.
* Main text (L321–L328): `l2_opNorm_kronecker_one_le`, `l2_opNorm_kronecker_le_left`,
  `norm_spectralLocalizer_sub_le`, `localCliffordGap_sub_norm_le`,
  `localCliffordGap_pos_of_norm_lt`, `fragileIndex_eq_of_norm_sub_lt`.
* Section SI.F (L1068–L1193): `spectralLocalizerOrigin_sq_eq`,
  `norm_spectralLocalizerOrigin_sq_sub_quadratic_le_of_commutators`,
  `norm_spectralLocalizerOrigin_sq_sub_quadratic_le`,
  `IsC2TSymmetricTriple.rhoInvolution_quadraticOperator`,
  `IsRealInvolutiveUnitary.rhoInvolution_pow`, `IsRealInvolutiveUnitary.rhoInvolution_aeval_real`,
  `IsC2TSymmetricTriple.conj_of_isHermitian_rhoInvolution_eq`,
  `sphericalAlmostCommutingKConjecture_iff_c2t`,
  `sphericalAlmostCommutingK_unboundedXY_counterexample`,
  `isC2TSymmetricTriple_linearInterp`, `commute_linearInterp`, `localCliffordGap_linearInterp_pos`.
* Section SI.G (L1197–L1211): `localizerSignature`, `localChernNumber`,
  `localizerSignature_origin_eq_zero_of_isC2TSymmetric`,
  `localChernNumber_origin_eq_zero_of_isC2TSymmetric`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### Two-site swapped vs. fixed-point two-orbital $\rho$-involutions -/

/-- The Pauli matrix $\sigma_x$ is real, unitary, and involutive. -/
theorem isRealInvolutiveUnitary_sigmaX : IsRealInvolutiveUnitary sigmaX := by
  rw [isRealInvolutiveUnitary_iff]
  refine ⟨fun i j ↦ ?_, ?_, sigmaX_mul_self⟩
  · fin_cases i <;> fin_cases j <;> simp [sigmaX_eq]
  · rw [sigmaX_isHermitian.eq, sigmaX_mul_self]

/-- On a two-site swapped system ($C_2 = \sigma_x$), the $\rho$-involution reflects across the
anti-diagonal: $\begin{bmatrix} a & b \\ c & d \end{bmatrix}^\rho =
\begin{bmatrix} d & b \\ c & a \end{bmatrix}$. -/
theorem rhoInvolution_sigmaX_two_by_two (a b c d : ℂ) :
    rhoInvolution sigmaX !![a, b; c, d] = !![d, b; c, a] := by
  rw [rhoInvolution_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_eq, Matrix.mul_apply, Fin.sum_univ_two] <;>
    rfl

/-- On a fixed-point two-orbital system ($C_2 = I_2$), the $\rho$-involution acts as standard
matrix transposition on $2 \times 2$ matrices. -/
theorem rhoInvolution_one_two_by_two (a b c d : ℂ) :
    rhoInvolution 1 !![a, b; c, d] = !![a, c; b, d] := by
  rw [rhoInvolution_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- When $C_2 = I$, the $\rho$-involution coincides with standard matrix transposition. -/
theorem rhoInvolution_one_eq_transpose {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    rhoInvolution 1 M = Mᵀ := by
  rw [rhoInvolution_def]
  simp

/-! ### Unitary norm preservation and model-space isometry -/

private lemma l2_opNorm_unitary_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  calc
    ‖U * A‖ ^ 2 = ‖U * A‖ * ‖U * A‖ := sq _
    _ = ‖(U * A)ᴴ * (U * A)‖ := (Matrix.l2_opNorm_conjTranspose_mul_self (U * A)).symm
    _ = ‖Aᴴ * (Uᴴ * U) * A‖ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ‖Aᴴ * A‖ := by rw [hU', Matrix.mul_one]
    _ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
    _ = ‖A‖ ^ 2 := (sq _).symm

private lemma l2_opNorm_mul_unitary_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A : Matrix n n ℂ) :
    ‖A * Uᴴ‖ = ‖A‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose (A * Uᴴ), Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, l2_opNorm_unitary_mul hU, Matrix.l2_opNorm_conjTranspose]

/-- Unitary conjugation $M \mapsto U M U^\dagger$ preserves the `L2Operator` norm. -/
theorem l2_opNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    ‖U * M * Uᴴ‖ = ‖M‖ := by
  rw [l2_opNorm_mul_unitary_conjTranspose hU, l2_opNorm_unitary_mul hU]

private lemma l2_opNorm_unitary_conj_sub {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    ‖U * A * Uᴴ - U * B * Uᴴ‖ = ‖A - B‖ := by
  have hsub : U * A * Uᴴ - U * B * Uᴴ = U * (A - B) * Uᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub, l2_opNorm_unitary_conj hU]

private lemma unitary_conj_mul {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  calc
    (U * A * Uᴴ) * (U * B * Uᴴ) = U * A * (Uᴴ * U) * B * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (A * B) * Uᴴ := by simp only [hU', Matrix.mul_one, Matrix.mul_assoc]

private lemma l2_opNorm_unitary_conj_commutator {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (A B : Matrix n n ℂ) :
    ‖(U * A * Uᴴ) * (U * B * Uᴴ) - (U * B * Uᴴ) * (U * A * Uᴴ)‖ = ‖A * B - B * A‖ := by
  rw [unitary_conj_mul hU, unitary_conj_mul hU, l2_opNorm_unitary_conj_sub hU]

private lemma unitaryGroup_conjTranspose_mem {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change Uᴴᴴ * Uᴴ = 1
  rw [Matrix.conjTranspose_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp hU

private lemma isUnit_of_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    IsUnit U :=
  isUnit_iff_exists_inv.mpr ⟨Uᴴ, Matrix.mem_unitaryGroup_iff.mp hU⟩

private lemma isUnit_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (M : Matrix n n ℂ) :
    IsUnit (U * M * Uᴴ) ↔ IsUnit M := by
  have hU1 : IsUnit U := isUnit_of_unitaryGroup hU
  have hU2 : IsUnit Uᴴ := isUnit_of_unitaryGroup (unitaryGroup_conjTranspose_mem hU)
  exact ⟨fun h ↦ (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).1).2, fun h ↦ (hU1.mul h).mul hU2⟩

private lemma kronecker_one_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) :
    W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.unitaryGroup (n × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  change (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ * (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1
  have hstar : (W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ =
      Wᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
    by_cases h : i₂ = j₂
    · subst h; simp
    · simp [h, Ne.symm h]
  have hW' : Wᴴ * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [hstar, ← Matrix.mul_kronecker_mul, hW', Matrix.mul_one, Matrix.one_kronecker_one]

/-- Unitary conjugation by $W$ preserves invertibility of the origin spectral localizer. -/
theorem isUnit_spectralLocalizerOrigin_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ) (X Y H : Matrix n n ℂ) :
    IsUnit (spectralLocalizerOrigin (W * X * Wᴴ) (W * Y * Wᴴ) (W * H * Wᴴ)) ↔
      IsUnit (spectralLocalizerOrigin X Y H) := by
  have hconj := unitary_kron_conj_spectralLocalizer (Matrix.mem_unitaryGroup_iff.mp hW) 0 X Y H
  rw [spectralLocalizerOrigin_eq, spectralLocalizerOrigin_eq]
  have h1 : X ⊗ₖ sigmaX + Y ⊗ₖ sigmaZ + H ⊗ₖ sigmaY = spectralLocalizer 0 0 0 X Y H := by
    rw [spectralLocalizer_eq_scaled, spectralLocalizerScaled_def]; simp
  have h2 : (W * X * Wᴴ) ⊗ₖ sigmaX + (W * Y * Wᴴ) ⊗ₖ sigmaZ + (W * H * Wᴴ) ⊗ₖ sigmaY =
      spectralLocalizer 0 0 0 (W * X * Wᴴ) (W * Y * Wᴴ) (W * H * Wᴴ) := by
    rw [spectralLocalizer_eq_scaled, spectralLocalizerScaled_def]; simp
  rw [h1, h2, ← hconj, isUnit_unitary_conj (kronecker_one_mem_unitaryGroup hW)]

private lemma IsRealInvolutiveUnitary.isC2TSymmetricTriple_conjTranspose_conj
    {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {X' Y' H' : Matrix n n ℂ} (hConj : IsConjSymmetricTriple X' Y' H') :
    IsC2TSymmetricTriple C₂
      ((basisChangeW C₂)ᴴ * X' * basisChangeW C₂)
      ((basisChangeW C₂)ᴴ * Y' * basisChangeW C₂)
      ((basisChangeW C₂)ᴴ * H' * basisChangeW C₂) := by
  rw [isConjSymmetricTriple_iff] at hConj
  rcases hConj with ⟨hX', hY', hH', hXT', hYT', hHT'⟩
  have hW1 : basisChangeW C₂ * (basisChangeW C₂)ᴴ = 1 := hC₂.basisChangeW_mul_conjTranspose
  have hW2 : (basisChangeW C₂)ᴴ * basisChangeW C₂ = 1 := hC₂.conjTranspose_mul_basisChangeW
  have hback : ∀ M' : Matrix n n ℂ,
      basisChangeW C₂ * ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂) * (basisChangeW C₂)ᴴ = M' := by
    intro M'
    calc
      basisChangeW C₂ * ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂) * (basisChangeW C₂)ᴴ
          = (basisChangeW C₂ * (basisChangeW C₂)ᴴ) * M' *
              (basisChangeW C₂ * (basisChangeW C₂)ᴴ) := by simp [Matrix.mul_assoc]
      _ = M' := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
  have hrho : ∀ M' : Matrix n n ℂ,
      rhoInvolution C₂ ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂) =
        (basisChangeW C₂)ᴴ * M'ᵀ * basisChangeW C₂ := by
    intro M'
    have htr := hC₂.basisChangeW_transpose_conj ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂)
    rw [hback] at htr
    calc
      rhoInvolution C₂ ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂)
          = ((basisChangeW C₂)ᴴ * basisChangeW C₂) *
              rhoInvolution C₂ ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂) *
              ((basisChangeW C₂)ᴴ * basisChangeW C₂) := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
      _ = (basisChangeW C₂)ᴴ *
            (basisChangeW C₂ * rhoInvolution C₂ ((basisChangeW C₂)ᴴ * M' * basisChangeW C₂) *
              (basisChangeW C₂)ᴴ) * basisChangeW C₂ := by simp [Matrix.mul_assoc]
      _ = (basisChangeW C₂)ᴴ * M'ᵀ * basisChangeW C₂ := by rw [← htr]
  rw [isC2TSymmetricTriple_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂)ᴴ hX'
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂)ᴴ hY'
  · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose (basisChangeW C₂)ᴴ hH'
  · rw [hrho, hXT']; simp
  · rw [hrho, hYT']; simp
  · rw [hrho, hHT']

private lemma commute_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    {A B : Matrix n n ℂ} (hAB : Commute A B) :
    Commute (U * A * Uᴴ) (U * B * Uᴴ) := by
  dsimp [Commute, SemiconjBy]
  rw [unitary_conj_mul hU, unitary_conj_mul hU, hAB.eq]

/-- Conjugation by $W = \frac{1}{\sqrt{2}}(C_2 + iI)$ defines an explicit equivalence between
$\mathcal{M}_\epsilon(\mathcal{R}, 2m)$ and $\mathcal{M}_\epsilon(\mathcal{K}, 2m)$. -/
noncomputable def modelTripleEquiv {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) :
    ModelTripleR C₂ ε ≃ ModelTripleK m ε where
  toFun T :=
    let W := basisChangeW C₂
    have hW := hC₂.basisChangeW_mem_unitaryGroup
    { X := W * T.X * Wᴴ, Y := W * T.Y * Wᴴ, H := W * T.H * Wᴴ
      symm := hC₂.isConjSymmetricTriple_conj_basisChangeW T.symm
      comm_X_Y := commute_unitary_conj hW T.comm_X_Y
      comm_H_X := (l2_opNorm_unitary_conj_commutator hW T.H T.X).trans_le T.comm_H_X
      comm_H_Y := (l2_opNorm_unitary_conj_commutator hW T.H T.Y).trans_le T.comm_H_Y
      invertible := (isUnit_spectralLocalizerOrigin_unitary_conj hW T.X T.Y T.H).mpr T.invertible }
  invFun T' :=
    let W := basisChangeW C₂
    have hWh := unitaryGroup_conjTranspose_mem hC₂.basisChangeW_mem_unitaryGroup
    { X := Wᴴ * T'.X * W, Y := Wᴴ * T'.Y * W, H := Wᴴ * T'.H * W
      symm := hC₂.isC2TSymmetricTriple_conjTranspose_conj T'.symm
      comm_X_Y := by simpa using commute_unitary_conj hWh T'.comm_X_Y
      comm_H_X := by
        simpa using (l2_opNorm_unitary_conj_commutator hWh T'.H T'.X).trans_le T'.comm_H_X
      comm_H_Y := by
        simpa using (l2_opNorm_unitary_conj_commutator hWh T'.H T'.Y).trans_le T'.comm_H_Y
      invertible := by
        simpa using (isUnit_spectralLocalizerOrigin_unitary_conj hWh T'.X T'.Y T'.H).mpr
          T'.invertible }
  left_inv T := by
    have hW2 : (basisChangeW C₂)ᴴ * basisChangeW C₂ = 1 := hC₂.conjTranspose_mul_basisChangeW
    have hconj : ∀ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        (basisChangeW C₂)ᴴ * (basisChangeW C₂ * M * (basisChangeW C₂)ᴴ) * basisChangeW C₂ = M := by
      intro M
      calc
        (basisChangeW C₂)ᴴ * (basisChangeW C₂ * M * (basisChangeW C₂)ᴴ) * basisChangeW C₂
            = ((basisChangeW C₂)ᴴ * basisChangeW C₂) * M *
                ((basisChangeW C₂)ᴴ * basisChangeW C₂) := by simp [Matrix.mul_assoc]
        _ = M := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
    cases T; simp only [ModelTripleR.mk.injEq]
    exact ⟨hconj _, hconj _, hconj _⟩
  right_inv T' := by
    have hW1 : basisChangeW C₂ * (basisChangeW C₂)ᴴ = 1 := hC₂.basisChangeW_mul_conjTranspose
    have hconj : ∀ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
        basisChangeW C₂ * ((basisChangeW C₂)ᴴ * M * basisChangeW C₂) * (basisChangeW C₂)ᴴ = M := by
      intro M
      calc
        basisChangeW C₂ * ((basisChangeW C₂)ᴴ * M * basisChangeW C₂) * (basisChangeW C₂)ᴴ
            = (basisChangeW C₂ * (basisChangeW C₂)ᴴ) * M *
                (basisChangeW C₂ * (basisChangeW C₂)ᴴ) := by simp [Matrix.mul_assoc]
        _ = M := by rw [hW1, Matrix.one_mul, Matrix.mul_one]
    cases T'; simp only [ModelTripleK.mk.injEq]
    exact ⟨hconj _, hconj _, hconj _⟩

/-- `modelTripleEquiv` preserves `L2Operator` distances on the $X$-component. -/
theorem modelTripleEquiv_dist_X {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T₁ T₂ : ModelTripleR C₂ ε) :
    ‖(modelTripleEquiv hC₂ ε T₁).X - (modelTripleEquiv hC₂ ε T₂).X‖ = ‖T₁.X - T₂.X‖ :=
  l2_opNorm_unitary_conj_sub hC₂.basisChangeW_mem_unitaryGroup T₁.X T₂.X

/-- `modelTripleEquiv` preserves `L2Operator` distances on the $Y$-component. -/
theorem modelTripleEquiv_dist_Y {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T₁ T₂ : ModelTripleR C₂ ε) :
    ‖(modelTripleEquiv hC₂ ε T₁).Y - (modelTripleEquiv hC₂ ε T₂).Y‖ = ‖T₁.Y - T₂.Y‖ :=
  l2_opNorm_unitary_conj_sub hC₂.basisChangeW_mem_unitaryGroup T₁.Y T₂.Y

/-- `modelTripleEquiv` preserves `L2Operator` distances on the $H$-component. -/
theorem modelTripleEquiv_dist_H {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T₁ T₂ : ModelTripleR C₂ ε) :
    ‖(modelTripleEquiv hC₂ ε T₁).H - (modelTripleEquiv hC₂ ε T₂).H‖ = ‖T₁.H - T₂.H‖ :=
  l2_opNorm_unitary_conj_sub hC₂.basisChangeW_mem_unitaryGroup T₁.H T₂.H

@[simp]
theorem modelTripleEquiv_apply_X {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T : ModelTripleR C₂ ε) :
    (modelTripleEquiv hC₂ ε T).X = basisChangeW C₂ * T.X * (basisChangeW C₂)ᴴ := by
  unfold modelTripleEquiv; rfl

@[simp]
theorem modelTripleEquiv_apply_Y {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T : ModelTripleR C₂ ε) :
    (modelTripleEquiv hC₂ ε T).Y = basisChangeW C₂ * T.Y * (basisChangeW C₂)ᴴ := by
  unfold modelTripleEquiv; rfl

@[simp]
theorem modelTripleEquiv_apply_H {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T : ModelTripleR C₂ ε) :
    (modelTripleEquiv hC₂ ε T).H = basisChangeW C₂ * T.H * (basisChangeW C₂)ᴴ := by
  unfold modelTripleEquiv; rfl

@[simp]
theorem modelTripleEquiv_symm_apply_X {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T' : ModelTripleK m ε) :
    ((modelTripleEquiv hC₂ ε).symm T').X = (basisChangeW C₂)ᴴ * T'.X * basisChangeW C₂ := by
  unfold modelTripleEquiv; rfl

@[simp]
theorem modelTripleEquiv_symm_apply_Y {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T' : ModelTripleK m ε) :
    ((modelTripleEquiv hC₂ ε).symm T').Y = (basisChangeW C₂)ᴴ * T'.Y * basisChangeW C₂ := by
  unfold modelTripleEquiv; rfl

@[simp]
theorem modelTripleEquiv_symm_apply_H {m : ℕ} {C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hC₂ : IsRealInvolutiveUnitary C₂) (ε : ℝ) (T' : ModelTripleK m ε) :
    ((modelTripleEquiv hC₂ ε).symm T').H = (basisChangeW C₂)ᴴ * T'.H * basisChangeW C₂ := by
  unfold modelTripleEquiv; rfl

/-! ### Alternative Kronecker-conjugated Pfaffian formula (Eq. S23) -/

/-- The block-reindexed matrix $(W \otimes I_2) L_{(0,0,E)}(X, Y, H) (W \otimes I_2)^\dagger$ is
alternating for every $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$. -/
theorem isAlternating_kron_conj_spectralLocalizer {m : ℕ}
    (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    (((basisChangeW C₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        spectralLocalizer 0 0 E X Y H *
        (basisChangeW C₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))ᴴ).reindex
      (pauliBlockEquiv m) (pauliBlockEquiv m)).IsAlternating := by
  have hconj := unitary_kron_conj_spectralLocalizer hC₂.basisChangeW_mul_conjTranspose E X Y H
  have hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
  rcases (isConjSymmetricTriple_iff _ _ _).mp hConj with ⟨_, _, _, hWXT, hWYT, hWHT⟩
  rw [hconj, spectralLocalizer_eq_scaled]
  exact (spectralLocalizerScaled_isAlternating_at_origin 1 E hWXT hWYT hWHT).reindex
    (pauliBlockEquiv m)

/-- Eq. (S23): $\mathrm{Pf}(L_{(0,0,E)}(W X W^\dagger, W Y W^\dagger, W H W^\dagger)) =
\mathrm{Pf}((W \otimes I_2) L_{(0,0,E)}(X, Y, H) (W \otimes I_2)^\dagger)$. -/
theorem pfaffianR_eq_kron_conj_pfaffian {m : ℕ}
    (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    (X Y H : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    pfaffianR C₂ hC₂ E X Y H hSymm =
      (isAlternating_kron_conj_spectralLocalizer C₂ hC₂ E X Y H hSymm).pfaffian := by
  rw [pfaffianR_def]
  refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
  have hconj := unitary_kron_conj_spectralLocalizer hC₂.basisChangeW_mul_conjTranspose E X Y H
  simp only [Matrix.reindex_apply, Fin.cast_refl, id_eq, ← spectralLocalizer_eq_scaled, ← hconj]

/-! ### Weyl perturbation robustness of $\mu_{(x,y,E)}$ and $\zeta_E$ -/

private lemma isHermitian_real_smul {n : Type*}
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (r : ℝ) :
    ((r : ℂ) • A).IsHermitian := by
  change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [Matrix.conjTranspose_smul, hA.eq]
  simp

/-- Amplifying a matrix $A$ by an identity factor $I_m$ does not increase its `L2Operator`
norm: $\lVert A \otimes I_m \rVert \le \lVert A \rVert$. -/
theorem l2_opNorm_kronecker_one_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) :
    ‖A ⊗ₖ (1 : Matrix m m ℂ)‖ ≤ ‖A‖ := by
  set T := Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix m m ℂ))
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine T.opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hTsq : ‖T x‖ ^ 2 = ∑ j : m, ∑ i : n, ‖((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ x.ofLp) (i, j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]; rfl
  have hxsq : ‖x‖ ^ 2 = ∑ j : m, ∑ i : n, ‖x.ofLp (i, j)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
  rw [hTsq, mul_pow, hxsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let xj : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i ↦ x.ofLp (i, j))
  have hslice : ∀ i : n, ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ x.ofLp) (i, j) = (A *ᵥ xj.ofLp) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp [xj]
    · intro j' _ hj'; simp [Matrix.one_apply_ne (Ne.symm hj')]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hxj : ∑ i : n, ‖((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ x.ofLp) (i, j)‖ ^ 2 =
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A xj‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hslice i]; rfl
  rw [hxj]
  calc
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A xj‖ ^ 2
        ≤ (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A‖ * ‖xj‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _)
            ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A).le_opNorm xj) 2
    _ = ‖A‖ ^ 2 * ∑ i : n, ‖x.ofLp (i, j)‖ ^ 2 := by
          rw [Matrix.l2_opNorm_toEuclideanCLM, mul_pow, EuclideanSpace.norm_sq_eq]

/-- Tensoring a matrix $A$ on the right with an isometry $B$ ($B^\dagger B = I$) does not
increase its `L2Operator` norm: $\lVert A \otimes B \rVert \le \lVert A \rVert$. -/
theorem l2_opNorm_kronecker_le_left {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {B : Matrix m m ℂ} (hB : Bᴴ * B = 1) (A : Matrix n n ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hstar : (A ⊗ₖ B)ᴴ = Aᴴ ⊗ₖ Bᴴ := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  calc
    ‖A ⊗ₖ B‖ ^ 2 = ‖A ⊗ₖ B‖ * ‖A ⊗ₖ B‖ := sq _
    _ = ‖(A ⊗ₖ B)ᴴ * (A ⊗ₖ B)‖ := (Matrix.l2_opNorm_conjTranspose_mul_self (A ⊗ₖ B)).symm
    _ = ‖(Aᴴ * A) ⊗ₖ (Bᴴ * B)‖ := by rw [hstar, ← Matrix.mul_kronecker_mul]
    _ = ‖(Aᴴ * A) ⊗ₖ (1 : Matrix m m ℂ)‖ := by rw [hB]
    _ ≤ ‖Aᴴ * A‖ := l2_opNorm_kronecker_one_le (Aᴴ * A)
    _ = ‖A‖ * ‖A‖ := Matrix.l2_opNorm_conjTranspose_mul_self A
    _ = ‖A‖ ^ 2 := (sq _).symm

/-- Perturbing $H \mapsto H + \delta H$ shifts the spectral localizer by at most $\lVert \delta H
\rVert$ in `L2Operator` norm. -/
theorem norm_spectralLocalizer_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    (x y E : ℝ) (X Y H δH : Matrix n n ℂ) :
    ‖spectralLocalizer x y E X Y (H + δH) - spectralLocalizer x y E X Y H‖ ≤ ‖δH‖ := by
  have hdiff : spectralLocalizer x y E X Y (H + δH) - spectralLocalizer x y E X Y H =
      δH ⊗ₖ sigmaY := by
    rw [spectralLocalizer_eq_scaled, spectralLocalizer_eq_scaled,
      spectralLocalizerScaled_def, spectralLocalizerScaled_def]
    have hsub : H + δH - (E : ℂ) • 1 = (H - (E : ℂ) • 1) + δH := by abel
    rw [hsub, Matrix.add_kronecker]; abel
  have hsigY : sigmaYᴴ * sigmaY = 1 := by rw [sigmaY_isHermitian.eq, sigmaY_mul_self]
  rw [hdiff]
  exact l2_opNorm_kronecker_le_left hsigY δH

/-- Weyl stability bound for the local Clifford gap under a Hermitian perturbation $\delta H$:
$\mu_{(x,y,E)}(X, Y, H) - \lVert \delta H \rVert \le \mu_{(x,y,E)}(X, Y, H + \delta H)$. -/
theorem localCliffordGap_sub_norm_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x y E : ℝ) {X Y H δH : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian)
    (hHerm' : (spectralLocalizer x y E X Y (H + δH)).IsHermitian) :
    localCliffordGap x y E hHerm - ‖δH‖ ≤ localCliffordGap x y E hHerm' := by
  have hdef1 := localCliffordGap_def x y E hHerm
  have hdef2 := localCliffordGap_def x y E hHerm'
  rw [hdef1, hdef2, Finset.le_inf'_iff]
  intro i _
  have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hHerm hHerm' i
  have hnorm : ‖spectralLocalizer x y E X Y H - spectralLocalizer x y E X Y (H + δH)‖ ≤ ‖δH‖ := by
    rw [norm_sub_rev]; exact norm_spectralLocalizer_sub_le x y E X Y H δH
  have habs : |hHerm.eigenvalues₀ i| - |hHerm'.eigenvalues₀ i| ≤
      |hHerm.eigenvalues₀ i - hHerm'.eigenvalues₀ i| := abs_sub_abs_le_abs_sub _ _
  have hle : (Finset.univ.inf' Finset.univ_nonempty fun j ↦ |hHerm.eigenvalues₀ j|) ≤
      |hHerm.eigenvalues₀ i| := Finset.inf'_le _ (Finset.mem_univ i)
  linarith

/-- Any Hermitian perturbation $\delta H$ strictly smaller than the local Clifford gap
$\mu_{(x,y,E)}(X, Y, H)$ preserves strict positivity of the local Clifford gap. -/
theorem localCliffordGap_pos_of_norm_lt {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (x y E : ℝ) {X Y H δH : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian)
    (hHerm' : (spectralLocalizer x y E X Y (H + δH)).IsHermitian)
    (hlt : ‖δH‖ < localCliffordGap x y E hHerm) :
    0 < localCliffordGap x y E hHerm' := by
  linarith [localCliffordGap_sub_norm_le x y E hHerm hHerm']

private lemma continuous_pfaffian {m : ℕ} {α : Type*} [TopologicalSpace α]
    (M : α → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hAlt : ∀ t, (M t).IsAlternating)
    (hCont : ∀ i j, Continuous fun t ↦ M t i j) :
    Continuous fun t ↦ (hAlt t).pfaffian := by
  induction m with
  | zero =>
    have heq : (fun t ↦ (hAlt t).pfaffian) = fun _ ↦ (1 : ℂ) := by
      ext t; exact (hAlt t).pfaffian_zero
    rw [heq]; exact continuous_const
  | succ m ih =>
    have heq : (fun t ↦ (hAlt t).pfaffian) = fun t ↦
        ∑ k : Fin (2 * m + 1),
          (-1 : ℂ) ^ (k : ℕ) * M t 0 (Fin.cast (by omega) k.succ) *
            ((hAlt t).submatrix (fun j : Fin (2 * m) ↦
              Fin.cast (by omega) ((Fin.succAbove k j).succ))).pfaffian := by
      ext t; exact (hAlt t).pfaffian_succ
    rw [heq]
    have hterm : ∀ k : Fin (2 * m + 1), Continuous fun t ↦
        (-1 : ℂ) ^ (k : ℕ) * M t 0 (Fin.cast (by omega) k.succ) *
          ((hAlt t).submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) ((Fin.succAbove k j).succ))).pfaffian := by
      intro k
      refine Continuous.mul (Continuous.mul continuous_const (hCont 0 _)) ?_
      exact ih (fun t ↦ (M t).submatrix _ _) (fun t ↦ (hAlt t).submatrix _) (fun i j ↦ hCont _ _)
    fun_prop

/-- Topological protection of $\zeta_E$: if $(X, Y, H)$ and $(X, Y, H + \delta H)$ are both
$C_2\mathcal{T}$-symmetric and $\lVert \delta H \rVert < \mu_{(0,0,E)}(X, Y, H)$, then
$\zeta_E(X, Y, H + \delta H) = \zeta_E(X, Y, H)$. -/
theorem fragileIndex_eq_of_norm_sub_lt {m : ℕ}
    (C₂ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) (hC₂ : IsRealInvolutiveUnitary C₂)
    (E : ℝ) {X Y H δH : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ}
    (hSymm : IsC2TSymmetricTriple C₂ X Y H)
    (hSymm' : IsC2TSymmetricTriple C₂ X Y (H + δH))
    (hgap : ∀ [Nonempty (Fin (2 * m))] (hHerm : (spectralLocalizer 0 0 E X Y H).IsHermitian),
      ‖δH‖ < localCliffordGap 0 0 E hHerm) :
    fragileIndex C₂ hC₂ E X Y (H + δH) hSymm' = fragileIndex C₂ hC₂ E X Y H hSymm := by
  cases m with
  | zero =>
    rw [fragileIndex_def, fragileIndex_def, pfaffianR_def, pfaffianR_def]
    simp [Matrix.IsAlternating.pfaffian_zero]
  | succ m =>
    have : Nonempty (Fin (2 * (m + 1))) := ⟨0⟩
    have hS0 := (isC2TSymmetricTriple_iff _ _ _ _).mp hSymm
    have hS1 := (isC2TSymmetricTriple_iff _ _ _ _).mp hSymm'
    have hHerm0 : (spectralLocalizer 0 0 E X Y H).IsHermitian :=
      spectralLocalizer_isHermitian 0 0 E hS0.1 hS0.2.1 hS0.2.2.1
    have hlt : ‖δH‖ < localCliffordGap 0 0 E hHerm0 := hgap hHerm0
    have hδeq : δH = (H + δH) - H := by abel
    have hδHerm : δH.IsHermitian := by rw [hδeq]; exact hS1.2.2.1.sub hS0.2.2.1
    have hδrho : rhoInvolution C₂ δH = δH := by
      rw [hδeq, sub_eq_add_neg, rhoInvolution_add, rhoInvolution_neg,
        hS1.2.2.2.2.2, hS0.2.2.2.2.2]
    have hSymm_t : ∀ t : ℝ, IsC2TSymmetricTriple C₂ X Y (H + (t : ℂ) • δH) := by
      intro t
      rw [isC2TSymmetricTriple_iff]
      refine ⟨hS0.1, hS0.2.1, hS0.2.2.1.add (isHermitian_real_smul hδHerm t),
        hS0.2.2.2.1, hS0.2.2.2.2.1, ?_⟩
      rw [rhoInvolution_add, rhoInvolution_smul, hS0.2.2.2.2.2, hδrho]
    let f : ℝ → ℝ := fun t ↦ (pfaffianR C₂ hC₂ E X Y (H + (t : ℂ) • δH) (hSymm_t t)).re
    have hf_cont : Continuous f := by
      let W := basisChangeW C₂
      let M : ℝ → Matrix (Fin (2 * (2 * (m + 1)))) (Fin (2 * (2 * (m + 1)))) ℂ := fun t ↦
        (spectralLocalizerScaled 1 0 0 E
          (W * X * Wᴴ) (W * Y * Wᴴ) (W * (H + (t : ℂ) • δH) * Wᴴ)).reindex
          (pauliBlockEquiv (m + 1)) (pauliBlockEquiv (m + 1))
      have hM_alt : ∀ t, (M t).IsAlternating := by
        intro t
        have hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW (hSymm_t t)
        exact (spectralLocalizerScaled_isAlternating_at_origin 1 E
          ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.1
          ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.2.1
          ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.2.2.2.2).reindex
          (pauliBlockEquiv (m + 1))
      have hf_eq : f = fun t ↦ ((hM_alt t).pfaffian).re := by
        ext t
        dsimp [f]
        rw [pfaffianR_def]
      rw [hf_eq]
      refine Complex.continuous_re.comp (continuous_pfaffian M hM_alt fun i j ↦ ?_)
      let p := (pauliBlockEquiv (m + 1)).symm i
      let q := (pauliBlockEquiv (m + 1)).symm j
      have h_entry : ∀ A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) ℂ,
          (spectralLocalizerScaled 1 0 0 E (W * X * Wᴴ) (W * Y * Wᴴ) A) p q =
            ((((1 : ℂ) • ((W * X * Wᴴ) - (0 : ℂ) • 1)) ⊗ₖ sigmaX +
              ((1 : ℂ) • ((W * Y * Wᴴ) - (0 : ℂ) • 1)) ⊗ₖ sigmaZ +
              (A - (E : ℂ) • 1) ⊗ₖ sigmaY :
                Matrix (Fin (2 * (m + 1)) × Fin 2) (Fin (2 * (m + 1)) × Fin 2) ℂ)) p q := by
        intro A; rw [spectralLocalizerScaled_def]; simp
      change Continuous fun (t : ℝ) ↦
        (spectralLocalizerScaled 1 0 0 E
          (W * X * Wᴴ) (W * Y * Wᴴ) (W * (H + (t : ℂ) • δH) * Wᴴ)) p q
      simp_rw [h_entry]
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    have hf_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := by
      intro t ht
      have hSt := (isC2TSymmetricTriple_iff _ _ _ _).mp (hSymm_t t)
      have hHerm_t : (spectralLocalizer 0 0 E X Y (H + (t : ℂ) • δH)).IsHermitian :=
        spectralLocalizer_isHermitian 0 0 E hSt.1 hSt.2.1 hSt.2.2.1
      have hnorm_t : ‖(t : ℂ) • δH‖ < localCliffordGap 0 0 E hHerm0 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans_lt (by simpa using hlt)
      have hgap_t : 0 < localCliffordGap 0 0 E hHerm_t :=
        localCliffordGap_pos_of_norm_lt 0 0 E hHerm0 hHerm_t hnorm_t
      have hunit_t : IsUnit (spectralLocalizer 0 0 E X Y (H + (t : ℂ) • δH)) := by
        rw [localCliffordGap_def, Finset.lt_inf'_iff] at hgap_t
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hHerm_t.det_eq_prod_eigenvalues,
          Finset.prod_ne_zero_iff]
        intro idx _
        let e := Fintype.equivOfCardEq
          (Fintype.card_fin (Fintype.card (Fin (2 * (m + 1)) × Fin 2)))
        have heq : hHerm_t.eigenvalues idx = hHerm_t.eigenvalues₀ (e.symm idx) := by
          simpa [e] using hHerm_t.eigenvalues_apply_equivOfCardEq (e.symm idx)
        rw [heq]
        exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hgap_t (e.symm idx) (Finset.mem_univ _)))
      have hunitW : IsUnit (spectralLocalizer 0 0 E
          (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
          (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
          (basisChangeW C₂ * (H + (t : ℂ) • δH) * (basisChangeW C₂)ᴴ)) := by
        rw [← unitary_kron_conj_spectralLocalizer hC₂.basisChangeW_mul_conjTranspose,
          isUnit_unitary_conj (kronecker_one_mem_unitaryGroup hC₂.basisChangeW_mem_unitaryGroup)]
        exact hunit_t
      have hdet : (spectralLocalizer 0 0 E
          (basisChangeW C₂ * X * (basisChangeW C₂)ᴴ)
          (basisChangeW C₂ * Y * (basisChangeW C₂)ᴴ)
          (basisChangeW C₂ * (H + (t : ℂ) • δH) * (basisChangeW C₂)ᴴ)).det ≠ 0 :=
        isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunitW)
      have hsq := pfaffianR_sq_eq_det C₂ hC₂ E X Y (H + (t : ℂ) • δH) (hSymm_t t)
      have hpf_ne : pfaffianR C₂ hC₂ E X Y (H + (t : ℂ) • δH) (hSymm_t t) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact hdet hsq.symm
      intro hre
      exact hpf_ne (Complex.ext hre
        (pfaffianR_im_eq_zero C₂ hC₂ E X Y (H + (t : ℂ) • δH) (hSymm_t t)))
    have hf0_eq : f 0 = (pfaffianR C₂ hC₂ E X Y H hSymm).re := by dsimp [f]; congr 2; simp
    have hf1_eq : f 1 = (pfaffianR C₂ hC₂ E X Y (H + δH) hSymm').re := by dsimp [f]; congr 2; simp
    have hsame_sign : (0 < f 0 ∧ 0 < f 1) ∨ (f 0 < 0 ∧ f 1 < 0) := by
      rcases lt_or_gt_of_ne (hf_ne 0 ⟨le_rfl, zero_le_one⟩) with h0 | h0 <;>
        rcases lt_or_gt_of_ne (hf_ne 1 ⟨zero_le_one, le_rfl⟩) with h1 | h1
      · exact Or.inr ⟨h0, h1⟩
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf_cont.continuousOn
          ⟨le_of_lt h0, le_of_lt h1⟩
        exact absurd hft (hf_ne t ht)
      · obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf_cont.continuousOn
          ⟨le_of_lt h1, le_of_lt h0⟩
        exact absurd hft (hf_ne t ht)
      · exact Or.inl ⟨h0, h1⟩
    rw [fragileIndex_def, fragileIndex_def, ← hf0_eq, ← hf1_eq]
    rcases hsame_sign with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [realSignInt_of_pos h0, realSignInt_of_pos h1]
    · rw [realSignInt_of_neg h0, realSignInt_of_neg h1]

/-! ### Quadratic gap, spectral flattening symmetry, conjecture equivalence, and interpolation -/

private lemma kronecker_neg_right' {l m : Type*} (A : Matrix l l ℂ) (B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

private lemma sub_kronecker' {l m : Type*} (A B : Matrix l l ℂ) (C : Matrix m m ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]

/-- Exact commutator expansion of $L_{(0,0,0)}(X, Y, H)^2$ in terms of the quadratic operator
$Q(X, Y, H) = X^2 + Y^2 + H^2$. -/
theorem spectralLocalizerOrigin_sq_eq {n : Type*} [Fintype n] [DecidableEq n]
    (X Y H : Matrix n n ℂ) :
    (spectralLocalizerOrigin X Y H) ^ 2 =
      quadraticOperator X Y H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (X * Y - Y * X) ⊗ₖ (sigmaX * sigmaZ) +
        (X * H - H * X) ⊗ₖ (sigmaX * sigmaY) +
        (Y * H - H * Y) ⊗ₖ (sigmaZ * sigmaY) := by
  have hZX : sigmaZ * sigmaX = -(sigmaX * sigmaZ) :=
    eq_neg_of_add_eq_zero_left sigmaZ_mul_sigmaX_add
  have hYX : sigmaY * sigmaX = -(sigmaX * sigmaY) :=
    eq_neg_of_add_eq_zero_right sigmaX_mul_sigmaY_add
  have hYZ : sigmaY * sigmaZ = -(sigmaZ * sigmaY) :=
    eq_neg_of_add_eq_zero_left sigmaY_mul_sigmaZ_add
  rw [sq, spectralLocalizerOrigin_eq, quadraticOperator_def]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    sigmaX_mul_self, sigmaY_mul_self, sigmaZ_mul_self, hZX, hYX, hYZ,
    kronecker_neg_right', Matrix.add_kronecker, sub_kronecker']
  abel

/-- General commutator bound for $L_{(0,0,0)}(X, Y, H)^2 - Q(X, Y, H) \otimes I_2$ without
assuming exact $[X, Y] = 0$. -/
theorem norm_spectralLocalizerOrigin_sq_sub_quadratic_le_of_commutators {n : Type*} [Fintype n]
    [DecidableEq n] {X Y H : Matrix n n ℂ} {εXY εHX εHY : ℝ}
    (hXY : ‖X * Y - Y * X‖ ≤ εXY) (hHX : ‖H * X - X * H‖ ≤ εHX) (hHY : ‖H * Y - Y * H‖ ≤ εHY) :
    ‖(spectralLocalizerOrigin X Y H) ^ 2 -
        quadraticOperator X Y H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ εXY + εHX + εHY := by
  have hdiff : (spectralLocalizerOrigin X Y H) ^ 2 -
      quadraticOperator X Y H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (X * Y - Y * X) ⊗ₖ (sigmaX * sigmaZ) +
        (X * H - H * X) ⊗ₖ (sigmaX * sigmaY) +
        (Y * H - H * Y) ⊗ₖ (sigmaZ * sigmaY) := by
    rw [spectralLocalizerOrigin_sq_eq]; abel
  have hsigXZ : (sigmaX * sigmaZ)ᴴ * (sigmaX * sigmaZ) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX_eq, sigmaZ_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsigXY : (sigmaX * sigmaY)ᴴ * (sigmaX * sigmaY) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaX_eq, sigmaY_eq, Matrix.mul_apply, Fin.sum_univ_two]
  have hsigZY : (sigmaZ * sigmaY)ᴴ * (sigmaZ * sigmaY) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaZ_eq, sigmaY_eq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hdiff]
  calc
    ‖(X * Y - Y * X) ⊗ₖ (sigmaX * sigmaZ) + (X * H - H * X) ⊗ₖ (sigmaX * sigmaY) +
        (Y * H - H * Y) ⊗ₖ (sigmaZ * sigmaY)‖
        ≤ ‖(X * Y - Y * X) ⊗ₖ (sigmaX * sigmaZ) + (X * H - H * X) ⊗ₖ (sigmaX * sigmaY)‖ +
            ‖(Y * H - H * Y) ⊗ₖ (sigmaZ * sigmaY)‖ := norm_add_le _ _
    _ ≤ (‖(X * Y - Y * X) ⊗ₖ (sigmaX * sigmaZ)‖ + ‖(X * H - H * X) ⊗ₖ (sigmaX * sigmaY)‖) +
            ‖(Y * H - H * Y) ⊗ₖ (sigmaZ * sigmaY)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖X * Y - Y * X‖ + ‖X * H - H * X‖) + ‖Y * H - H * Y‖ :=
          add_le_add (add_le_add (l2_opNorm_kronecker_le_left hsigXZ _)
            (l2_opNorm_kronecker_le_left hsigXY _)) (l2_opNorm_kronecker_le_left hsigZY _)
    _ = ‖X * Y - Y * X‖ + ‖H * X - X * H‖ + ‖H * Y - Y * H‖ := by
          rw [norm_sub_rev (X * H), norm_sub_rev (Y * H)]
    _ ≤ εXY + εHX + εHY := add_le_add (add_le_add hXY hHX) hHY

/-- When $X$ and $Y$ commute and $\lVert [H, X] \rVert, \lVert [H, Y] \rVert \le \epsilon$,
$L_{(0,0,0)}(X, Y, H)^2$ differs from $Q(X, Y, H) \otimes I_2$ by at most $2\epsilon$. -/
theorem norm_spectralLocalizerOrigin_sq_sub_quadratic_le {n : Type*} [Fintype n] [DecidableEq n]
    {X Y H : Matrix n n ℂ} {ε : ℝ}
    (hXY : Commute X Y) (hHX : ‖H * X - X * H‖ ≤ ε) (hHY : ‖H * Y - Y * H‖ ≤ ε) :
    ‖(spectralLocalizerOrigin X Y H) ^ 2 -
        quadraticOperator X Y H ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 2 * ε := by
  have hXY0 : ‖X * Y - Y * X‖ ≤ 0 := by rw [sub_eq_zero.mpr hXY.eq, norm_zero]
  exact (norm_spectralLocalizerOrigin_sq_sub_quadratic_le_of_commutators hXY0 hHX hHY).trans
    (by linarith)

/-- For any $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$, the quadratic operator
$Q(X, Y, H) = X^2 + Y^2 + H^2$ is $\rho$-invariant: $Q(X, Y, H)^\rho = Q(X, Y, H)$. -/
theorem IsC2TSymmetricTriple.rhoInvolution_quadraticOperator {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ X Y H : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) :
    rhoInvolution C₂ (quadraticOperator X Y H) = quadraticOperator X Y H := by
  rw [isC2TSymmetricTriple_iff] at hSymm
  rcases hSymm with ⟨_, _, _, hRX, hRY, hRH⟩
  rw [quadraticOperator_def, rhoInvolution_add, rhoInvolution_add,
    hC₂.rhoInvolution_mul X X, hC₂.rhoInvolution_mul Y Y, hC₂.rhoInvolution_mul H H,
    hRX, hRY, hRH, neg_mul_neg, neg_mul_neg]

/-- The $\rho$-involution commutes with natural-number powers: $(Q^k)^\rho = (Q^\rho)^k$. -/
theorem IsRealInvolutiveUnitary.rhoInvolution_pow {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (Q : Matrix n n ℂ) (k : ℕ) :
    rhoInvolution C₂ (Q ^ k) = (rhoInvolution C₂ Q) ^ k := by
  have hC2_sq : C₂ * C₂ = 1 := ((isRealInvolutiveUnitary_iff C₂).mp hC₂).2.2
  induction k with
  | zero => simp [rhoInvolution_one hC2_sq]
  | succ k ih => rw [pow_succ', hC₂.rhoInvolution_mul, ih, pow_succ]

/-- Real polynomials preserve $\rho$-invariance: if $Q^\rho = Q$ and $p \in \mathbb{R}[X]$,
then $p(Q)^\rho = p(Q)$. -/
theorem IsRealInvolutiveUnitary.rhoInvolution_aeval_real {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    {Q : Matrix n n ℂ} (hQ : rhoInvolution C₂ Q = Q) (p : Polynomial ℝ) :
    rhoInvolution C₂ (Polynomial.aeval Q p) = Polynomial.aeval Q p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, rhoInvolution_add, hp, hq]
  | monomial k r =>
    have hsmul : Polynomial.aeval Q (Polynomial.monomial k r) = (r : ℂ) • Q ^ k := by
      rw [Polynomial.aeval_monomial]; ext i j; simp [Algebra.algebraMap_eq_smul_one]
    rw [hsmul, rhoInvolution_smul, hC₂.rhoInvolution_pow, hQ]

/-- Sandwiching a $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$ by any Hermitian
$\rho$-invariant operator $P$ preserves $C_2\mathcal{T}$-symmetry. -/
theorem IsC2TSymmetricTriple.conj_of_isHermitian_rhoInvolution_eq {n : Type*} [Fintype n]
    [DecidableEq n] {C₂ X Y H P : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂)
    (hSymm : IsC2TSymmetricTriple C₂ X Y H) (hPHerm : P.IsHermitian)
    (hPrho : rhoInvolution C₂ P = P) :
    IsC2TSymmetricTriple C₂ (P * X * P) (P * Y * P) (P * H * P) := by
  rw [isC2TSymmetricTriple_iff] at hSymm ⊢
  rcases hSymm with ⟨hX, hY, hH, hRX, hRY, hRH⟩
  have hPconj : ∀ M : Matrix n n ℂ, P * M * P = P * M * Pᴴ := fun M ↦ by rw [hPHerm.eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hPconj]; simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose P hX
  · rw [hPconj]; simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose P hY
  · rw [hPconj]; simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose P hH
  · rw [hC₂.rhoInvolution_mul, hC₂.rhoInvolution_mul, hPrho, hRX, Matrix.mul_assoc]; simp
  · rw [hC₂.rhoInvolution_mul, hC₂.rhoInvolution_mul, hPrho, hRY, Matrix.mul_assoc]; simp
  · rw [hC₂.rhoInvolution_mul, hC₂.rhoInvolution_mul, hPrho, hRH, Matrix.mul_assoc]

/-- The $\mathcal{K}^{(-,-,+)}$ and $\mathcal{R}^{(-,-,+)}$ formulations of Conjecture SI.13
(`SphericalAlmostCommutingKConjecture` and `SphericalAlmostCommutingC2TConjecture`) are
logically equivalent. -/
theorem sphericalAlmostCommutingKConjecture_iff_c2t :
    SphericalAlmostCommutingKConjecture ↔ SphericalAlmostCommutingC2TConjecture := by
  rw [sphericalAlmostCommutingKConjecture_iff, sphericalAlmostCommutingC2TConjecture_iff]
  constructor
  · intro hK η hη
    obtain ⟨δ, hδ, hmain⟩ := hK η hη
    refine ⟨δ, hδ, fun m C₂ hC₂ X₁ Y₁ H₁ hSymm hXY hHX hHY hQ ↦ ?_⟩
    let W := basisChangeW C₂
    have hW := hC₂.basisChangeW_mem_unitaryGroup
    have hWh := unitaryGroup_conjTranspose_mem hW
    have hW1 : W * Wᴴ = 1 := hC₂.basisChangeW_mul_conjTranspose
    have hW2 : Wᴴ * W = 1 := hC₂.conjTranspose_mul_basisChangeW
    have hQ_conj : quadraticOperator (W * X₁ * Wᴴ) (W * Y₁ * Wᴴ) (W * H₁ * Wᴴ) - 1 =
        W * (quadraticOperator X₁ Y₁ H₁ - 1) * Wᴴ := by
      rw [quadraticOperator_def, quadraticOperator_def, unitary_conj_mul hW,
        unitary_conj_mul hW, unitary_conj_mul hW, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_one, hW1]
    obtain ⟨X₂', Y₂', H₂', hConj₂, hXY₂', hHX₂', hHY₂', hQ₂', hdX', hdY', hdH'⟩ :=
      hmain m (W * X₁ * Wᴴ) (W * Y₁ * Wᴴ) (W * H₁ * Wᴴ)
        (hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm)
        ((l2_opNorm_unitary_conj_commutator hW X₁ Y₁).trans_le hXY)
        ((l2_opNorm_unitary_conj_commutator hW H₁ X₁).trans_le hHX)
        ((l2_opNorm_unitary_conj_commutator hW H₁ Y₁).trans_le hHY)
        (by rw [hQ_conj, l2_opNorm_unitary_conj hW]; exact hQ)
    have hback : ∀ M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ, Wᴴ * (W * M * Wᴴ) * W = M := by
      intro M
      calc
        Wᴴ * (W * M * Wᴴ) * W = (Wᴴ * W) * M * (Wᴴ * W) := by simp [Matrix.mul_assoc]
        _ = M := by rw [hW2, Matrix.one_mul, Matrix.mul_one]
    refine ⟨Wᴴ * X₂' * W, Wᴴ * Y₂' * W, Wᴴ * H₂' * W,
      hC₂.isC2TSymmetricTriple_conjTranspose_conj hConj₂,
      by simpa using commute_unitary_conj hWh hXY₂',
      by simpa using commute_unitary_conj hWh hHX₂',
      by simpa using commute_unitary_conj hWh hHY₂', ?_, ?_, ?_, ?_⟩
    · have hmul : ∀ M' : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
          (Wᴴ * M' * W) * (Wᴴ * M' * W) = Wᴴ * (M' * M') * W := by
        intro M'; simpa using unitary_conj_mul hWh M' M'
      rw [quadraticOperator_def, hmul X₂', hmul Y₂', hmul H₂', ← Matrix.add_mul,
        ← Matrix.mul_add, ← Matrix.add_mul, ← Matrix.mul_add, ← quadraticOperator_def,
        hQ₂', Matrix.mul_one, hW2]
    · rw [← hback X₁]; simpa using (l2_opNorm_unitary_conj_sub hWh X₂' (W * X₁ * Wᴴ)).trans_le hdX'
    · rw [← hback Y₁]; simpa using (l2_opNorm_unitary_conj_sub hWh Y₂' (W * Y₁ * Wᴴ)).trans_le hdY'
    · rw [← hback H₁]; simpa using (l2_opNorm_unitary_conj_sub hWh H₂' (W * H₁ * Wᴴ)).trans_le hdH'
  · intro hC2T η hη
    obtain ⟨δ, hδ, hmain⟩ := hC2T η hη
    refine ⟨δ, hδ, fun m X₁ Y₁ H₁ hConj₁ hXY hHX hHY hQ ↦ ?_⟩
    have hSymm₁ : IsC2TSymmetricTriple 1 X₁ Y₁ H₁ := by
      rw [isC2TSymmetricTriple_iff]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (isConjSymmetricTriple_iff _ _ _).mp hConj₁
      exact ⟨h1, h2, h3, by simpa [rhoInvolution_one_eq_transpose] using h4,
        by simpa [rhoInvolution_one_eq_transpose] using h5,
        by simpa [rhoInvolution_one_eq_transpose] using h6⟩
    obtain ⟨X₂, Y₂, H₂, hSymm₂, hXY₂, hHX₂, hHY₂, hQ₂, hdX, hdY, hdH⟩ :=
      hmain m 1 isRealInvolutiveUnitary_one X₁ Y₁ H₁ hSymm₁ hXY hHX hHY hQ
    have hConj₂ : IsConjSymmetricTriple X₂ Y₂ H₂ := by
      rw [isConjSymmetricTriple_iff]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (isC2TSymmetricTriple_iff 1 X₂ Y₂ H₂).mp hSymm₂
      exact ⟨h1, h2, h3, by simpa [rhoInvolution_one_eq_transpose] using h4,
        by simpa [rhoInvolution_one_eq_transpose] using h5,
        by simpa [rhoInvolution_one_eq_transpose] using h6⟩
    exact ⟨X₂, Y₂, H₂, hConj₂, hXY₂, hHX₂, hHY₂, hQ₂, hdX, hdY, hdH⟩

/-- Counterexample showing that Conjecture SI.13 without a commutator bound on $[X_1, Y_1]$
is false at $m = 2$ ($4 \times 4$ matrices): taking
$X_1 = \frac{1}{\sqrt{2}} (\sigma_z \otimes \sigma_y)$,
$Y_1 = \frac{1}{\sqrt{2}} (\sigma_y \otimes I_2)$, and $H_1 = 0$ satisfies
$\mathcal{K}^{(-,-,+)}$-symmetry, $[H_1, X_1] = [H_1, Y_1] = 0$, and $X_1^2 + Y_1^2 + H_1^2 = I_4$,
yet $\lVert [X_1, Y_1] \rVert = 1$, so no commuting $(X_2, Y_2)$ lies within $\eta = 1/10$. -/
theorem sphericalAlmostCommutingK_unboundedXY_counterexample :
    ∃ (X₁ Y₁ H₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ),
      IsConjSymmetricTriple X₁ Y₁ H₁ ∧
      ‖H₁ * X₁ - X₁ * H₁‖ = 0 ∧ ‖H₁ * Y₁ - Y₁ * H₁‖ = 0 ∧
      quadraticOperator X₁ Y₁ H₁ = 1 ∧
      ¬ ∃ (X₂ Y₂ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ),
          Commute X₂ Y₂ ∧ ‖X₂ - X₁‖ ≤ (1 / 10 : ℝ) ∧ ‖Y₂ - Y₁‖ ≤ (1 / 10 : ℝ) := by
  let e : Fin 2 × Fin 2 ≃ Fin (2 * 2) := finProdFinEquiv
  let c : ℝ := 1 / Real.sqrt 2
  let X₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (c : ℂ) • (sigmaZ ⊗ₖ sigmaY)
  let Y₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    (c : ℂ) • (sigmaY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let X₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := X₀.reindex e e
  let Y₁ : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ := Y₀.reindex e e
  have hmul_reindex : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      A.reindex e e * B.reindex e e = (A * B).reindex e e := by
    intro A B; ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Equiv.sum_comp e.symm fun k ↦ A (e.symm i) k * B k (e.symm j)).symm
  have hX₀_herm : X₀.IsHermitian := by
    refine isHermitian_real_smul ?_ c
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hz := congrFun (congrFun sigmaZ_isHermitian.eq i₁) j₁
    have hy := congrFun (congrFun sigmaY_isHermitian.eq i₂) j₂
    simp only [Matrix.conjTranspose_apply] at hz hy ⊢
    simp [Matrix.kroneckerMap_apply, hz, hy, mul_comm]
  have hY₀_herm : Y₀.IsHermitian := by
    refine isHermitian_real_smul ?_ c
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    have hy := congrFun (congrFun sigmaY_isHermitian.eq i₁) j₁
    have h1 := congrFun (congrFun
      (Matrix.isHermitian_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).IsHermitian).eq i₂) j₂
    simp only [Matrix.conjTranspose_apply] at hy h1 ⊢
    simp [Matrix.kroneckerMap_apply, hy, h1, mul_comm]
  have hX₁_re : ∀ i j, (X₁ i j).re = 0 := by
    intro i j
    have hz_im : ∀ a b, (sigmaZ a b).im = 0 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [sigmaZ_eq]
    have hy_re : ∀ a b, (sigmaY a b).re = 0 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [sigmaY_eq]
    change (((c : ℂ) • (sigmaZ ⊗ₖ sigmaY)) (e.symm i) (e.symm j)).re = 0
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hz_im, hy_re]; ring
  have hY₁_re : ∀ i j, (Y₁ i j).re = 0 := by
    intro i j
    have hy_re : ∀ a b, (sigmaY a b).re = 0 := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [sigmaY_eq]
    have h1_im : ∀ a b : Fin 2, ((1 : Matrix (Fin 2) (Fin 2) ℂ) a b).im = 0 := fun a b ↦ by
      by_cases hab : a = b <;> simp [Matrix.one_apply, hab]
    change (((c : ℂ) • (sigmaY ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) (e.symm i) (e.symm j)).re = 0
    simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hy_re, h1_im]; ring
  have hConj : IsConjSymmetricTriple X₁ Y₁ 0 := by
    rw [isConjSymmetricTriple_iff_real_imag]
    refine ⟨?_, ?_, by simp [Matrix.IsHermitian], hX₁_re, hY₁_re, by simp⟩
    · ext i j
      simpa [X₁, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
        congrFun (congrFun hX₀_herm.eq (e.symm i)) (e.symm j)
    · ext i j
      simpa [Y₁, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply] using
        congrFun (congrFun hY₀_herm.eq (e.symm i)) (e.symm j)
  have hc2 : (c : ℂ) ^ 2 = 1 / 2 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    dsimp only [c]; push_cast; rw [div_pow, one_pow, hs]
  have hX₁_sq : X₁ * X₁ = (1 / 2 : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
    have hX₀_sq : X₀ * X₀ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      dsimp only [X₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hc2, ← Matrix.mul_kronecker_mul,
        sigmaZ_mul_self, sigmaY_mul_self, Matrix.one_kronecker_one]
    rw [hmul_reindex, hX₀_sq]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hY₁_sq : Y₁ * Y₁ = (1 / 2 : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
    have hY₀_sq : Y₀ * Y₀ = (1 / 2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
      dsimp only [Y₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hc2, ← Matrix.mul_kronecker_mul,
        sigmaY_mul_self, Matrix.one_mul, Matrix.one_kronecker_one]
    rw [hmul_reindex, hY₀_sq]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hQ : quadraticOperator X₁ Y₁ 0 = 1 := by
    rw [quadraticOperator_def, hX₁_sq, hY₁_sq, Matrix.mul_zero, add_zero, ← add_smul]
    norm_num
  have hnorm_one_le : ‖(1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    have heq : Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℂ) 1 x = x := by
      ext i; simp
    rw [heq, one_mul]
  have hge_one : 1 ≤ ‖(1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    let x : EuclideanSpace ℂ (Fin (2 * 2)) := WithLp.toLp 2 (Pi.single 0 1)
    have hx : ‖x‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      simp [x]
    have h1 := (Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℂ) 1).le_opNorm x
    have heq : Matrix.toEuclideanCLM (n := Fin (2 * 2)) (𝕜 := ℂ) 1 x = x := by
      ext i; simp
    rwa [heq, hx, mul_one] at h1
  have hnorm_X₁ : ‖X₁‖ ≤ 1 := by
    have hX₁H : X₁ᴴ = X₁ := ((isConjSymmetricTriple_iff _ _ _).mp hConj).1.eq
    have hsq : ‖X₁‖ ^ 2 ≤ 1 ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self X₁, hX₁H, hX₁_sq, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hnorm_Y₁ : ‖Y₁‖ ≤ 1 := by
    have hY₁H : Y₁ᴴ = Y₁ := ((isConjSymmetricTriple_iff _ _ _).mp hConj).2.1.eq
    have hsq : ‖Y₁‖ ^ 2 ≤ 1 ^ 2 := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self Y₁, hY₁H, hY₁_sq, norm_smul]
      norm_num
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hcomm_norm : 1 ≤ ‖X₁ * Y₁ - Y₁ * X₁‖ := by
    have hZY : sigmaZ * sigmaY - sigmaY * sigmaZ = (-2 * Complex.I) • sigmaX := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [sigmaZ_eq, sigmaY_eq, sigmaX_eq] <;> ring
    have hC₀ : X₀ * Y₀ - Y₀ * X₀ = (-Complex.I) • (sigmaX ⊗ₖ sigmaY) := by
      have hsub_kr : (sigmaZ * sigmaY) ⊗ₖ sigmaY - (sigmaY * sigmaZ) ⊗ₖ sigmaY =
          (sigmaZ * sigmaY - sigmaY * sigmaZ) ⊗ₖ sigmaY := by
        ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply, sub_mul]
      dsimp only [X₀, Y₀]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, hc2]
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
        ← smul_sub, hsub_kr, hZY, Matrix.smul_kronecker, smul_smul]
      congr 1; ring
    let C := X₁ * Y₁ - Y₁ * X₁
    have hC_sq : Cᴴ * C = 1 := by
      have hsub_reindex : ∀ A B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
          A.reindex e e - B.reindex e e = (A - B).reindex e e := fun _ _ ↦ rfl
      have hC_eq : C = ((-Complex.I) • (sigmaX ⊗ₖ sigmaY)).reindex e e := by
        dsimp only [C, X₁, Y₁]; rw [hmul_reindex, hmul_reindex, hsub_reindex, hC₀]
      have hC_herm : Cᴴ = (-1 : ℂ) • C := by
        have hXY_H : (sigmaX ⊗ₖ sigmaY)ᴴ = sigmaX ⊗ₖ sigmaY := by
          ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
          have hx := congrFun (congrFun sigmaX_isHermitian.eq i₁) j₁
          have hy := congrFun (congrFun sigmaY_isHermitian.eq i₂) j₂
          simp only [Matrix.conjTranspose_apply] at hx hy ⊢
          simp [Matrix.kroneckerMap_apply, hx, hy]
        ext i j
        have he := congrFun (congrFun hXY_H (e.symm i)) (e.symm j)
        simp only [hC_eq, Matrix.conjTranspose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
          neg_neg] at he ⊢
        rw [he]; ring
      have hCC : C * C = -1 := by
        have hC₀_sq : ((-Complex.I) • (sigmaX ⊗ₖ sigmaY)) * ((-Complex.I) • (sigmaX ⊗ₖ sigmaY)) =
            -1 := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_kronecker_mul,
            sigmaX_mul_self, sigmaY_mul_self, Matrix.one_kronecker_one]
          have hI : (-Complex.I) * (-Complex.I) = -1 := by
            linear_combination Complex.I_sq
          rw [hI, neg_one_smul]
        rw [hC_eq, hmul_reindex, hC₀_sq]
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hC_herm, Matrix.smul_mul, hCC, neg_one_smul, neg_neg]
    have hsq : 1 ^ 2 ≤ ‖C‖ ^ 2 := by
      rw [one_pow, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self C, hC_sq]
      exact hge_one
    nlinarith [norm_nonneg C]
  refine ⟨X₁, Y₁, 0, hConj, by simp, by simp, hQ, ?_⟩
  rintro ⟨X₂, Y₂, hXY₂, hX₂, hY₂⟩
  have hX₂_norm : ‖X₂‖ ≤ 11 / 10 := by
    calc
      ‖X₂‖ = ‖X₁ + (X₂ - X₁)‖ := by congr 1; abel
      _ ≤ ‖X₁‖ + ‖X₂ - X₁‖ := norm_add_le _ _
      _ ≤ 1 + 1 / 10 := add_le_add hnorm_X₁ hX₂
      _ = 11 / 10 := by norm_num
  have hsplit : X₁ * Y₁ - Y₁ * X₁ =
      (X₁ - X₂) * Y₁ - Y₁ * (X₁ - X₂) + X₂ * (Y₁ - Y₂) - (Y₁ - Y₂) * X₂ := by
    have h2 : X₂ * Y₂ = Y₂ * X₂ := hXY₂.eq
    calc
      X₁ * Y₁ - Y₁ * X₁ = X₁ * Y₁ - Y₁ * X₁ - (X₂ * Y₂ - Y₂ * X₂) := by
        rw [h2, sub_self, sub_zero]
      _ = _ := by simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have hle : ‖X₁ * Y₁ - Y₁ * X₁‖ ≤ 42 / 100 := by
    have hdx : ‖X₁ - X₂‖ ≤ 1 / 10 := by rw [norm_sub_rev]; exact hX₂
    have hdy : ‖Y₁ - Y₂‖ ≤ 1 / 10 := by rw [norm_sub_rev]; exact hY₂
    rw [hsplit]
    calc
      ‖(X₁ - X₂) * Y₁ - Y₁ * (X₁ - X₂) + X₂ * (Y₁ - Y₂) - (Y₁ - Y₂) * X₂‖
          ≤ ‖(X₁ - X₂) * Y₁ - Y₁ * (X₁ - X₂) + X₂ * (Y₁ - Y₂)‖ + ‖(Y₁ - Y₂) * X₂‖ :=
            norm_sub_le _ _
      _ ≤ (‖(X₁ - X₂) * Y₁ - Y₁ * (X₁ - X₂)‖ + ‖X₂ * (Y₁ - Y₂)‖) + ‖(Y₁ - Y₂) * X₂‖ :=
            add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖(X₁ - X₂) * Y₁‖ + ‖Y₁ * (X₁ - X₂)‖) + ‖X₂ * (Y₁ - Y₂)‖) + ‖(Y₁ - Y₂) * X₂‖ :=
            add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl
      _ ≤ ((‖X₁ - X₂‖ * ‖Y₁‖ + ‖Y₁‖ * ‖X₁ - X₂‖) + ‖X₂‖ * ‖Y₁ - Y₂‖) + ‖Y₁ - Y₂‖ * ‖X₂‖ := by
            refine add_le_add (add_le_add (add_le_add (Matrix.l2_opNorm_mul _ _)
              (Matrix.l2_opNorm_mul _ _)) (Matrix.l2_opNorm_mul _ _))
              (Matrix.l2_opNorm_mul _ _)
      _ ≤ ((1 / 10) * 1 + 1 * (1 / 10) + (11 / 10) * (1 / 10)) + (1 / 10) * (11 / 10) := by
            have hn1 : ‖X₁ - X₂‖ * ‖Y₁‖ ≤ (1 / 10) * 1 :=
              mul_le_mul hdx hnorm_Y₁ (norm_nonneg _) (by norm_num)
            have hn2 : ‖Y₁‖ * ‖X₁ - X₂‖ ≤ 1 * (1 / 10) :=
              mul_le_mul hnorm_Y₁ hdx (norm_nonneg _) zero_le_one
            have hn3 : ‖X₂‖ * ‖Y₁ - Y₂‖ ≤ (11 / 10) * (1 / 10) :=
              mul_le_mul hX₂_norm hdy (norm_nonneg _) (by norm_num)
            have hn4 : ‖Y₁ - Y₂‖ * ‖X₂‖ ≤ (1 / 10) * (11 / 10) :=
              mul_le_mul hdy hX₂_norm (norm_nonneg _) (by norm_num)
            linarith
      _ = 42 / 100 := by norm_num
  linarith

/-- Straight-line interpolation between two $C_2\mathcal{T}$-symmetric triples preserves
$C_2\mathcal{T}$-symmetry for every real parameter $t$. -/
theorem isC2TSymmetricTriple_linearInterp {n : Type*} [Fintype n]
    {C₂ X₁ Y₁ H₁ X₂ Y₂ H₂ : Matrix n n ℂ}
    (h₁ : IsC2TSymmetricTriple C₂ X₁ Y₁ H₁) (h₂ : IsC2TSymmetricTriple C₂ X₂ Y₂ H₂) (t : ℝ) :
    IsC2TSymmetricTriple C₂
      ((1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂)
      ((1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂)
      ((1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂) := by
  rcases (isC2TSymmetricTriple_iff _ _ _ _).mp h₁ with ⟨hX₁, hY₁, hH₁, hRX₁, hRY₁, hRH₁⟩
  rcases (isC2TSymmetricTriple_iff _ _ _ _).mp h₂ with ⟨hX₂, hY₂, hH₂, hRX₂, hRY₂, hRH₂⟩
  have h1t : (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) := by push_cast; rfl
  rw [isC2TSymmetricTriple_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1t]
    exact (isHermitian_real_smul hX₁ (1 - t)).add (isHermitian_real_smul hX₂ t)
  · rw [h1t]
    exact (isHermitian_real_smul hY₁ (1 - t)).add (isHermitian_real_smul hY₂ t)
  · rw [h1t]
    exact (isHermitian_real_smul hH₁ (1 - t)).add (isHermitian_real_smul hH₂ t)
  · rw [rhoInvolution_add, rhoInvolution_smul, rhoInvolution_smul, hRX₁, hRX₂]
    simp [smul_neg]; abel
  · rw [rhoInvolution_add, rhoInvolution_smul, rhoInvolution_smul, hRY₁, hRY₂]
    simp [smul_neg]; abel
  · rw [rhoInvolution_add, rhoInvolution_smul, rhoInvolution_smul, hRH₁, hRH₂]

/-- Straight-line interpolation preserves commutativity of $X(t)$ and $Y(t)$ whenever
$X_i$ and $Y_j$ pairwise commute ($i, j \in \{1, 2\}$). -/
theorem commute_linearInterp {n : Type*} [Fintype n]
    {X₁ Y₁ X₂ Y₂ : Matrix n n ℂ}
    (h11 : Commute X₁ Y₁) (h22 : Commute X₂ Y₂)
    (h12 : Commute X₁ Y₂) (h21 : Commute X₂ Y₁) (t : ℝ) :
    Commute ((1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂) ((1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂) :=
  ((h11.smul_left _).smul_right _).add_left ((h21.smul_left _).smul_right _) |>.add_right
    (((h12.smul_left _).smul_right _).add_left ((h22.smul_left _).smul_right _))

/-- Along the straight-line interpolation $t \in [0, 1]$ from $(X_1, Y_1, H_1)$ to
$(X_2, Y_2, H_2)$, the local Clifford gap at $(0, 0, 0)$ stays strictly positive whenever
$\lVert X_2 - X_1 \rVert + \lVert Y_2 - Y_1 \rVert + \lVert H_2 - H_1 \rVert <
\mu_{(0,0,0)}(X_1, Y_1, H_1)$. -/
theorem localCliffordGap_linearInterp_pos {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {X₁ Y₁ H₁ X₂ Y₂ H₂ : Matrix n n ℂ}
    (hHerm₁ : (spectralLocalizer 0 0 0 X₁ Y₁ H₁).IsHermitian)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hHerm_t : (spectralLocalizer 0 0 0
      ((1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂)
      ((1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂)
      ((1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂)).IsHermitian)
    (hdist : ‖X₂ - X₁‖ + ‖Y₂ - Y₁‖ + ‖H₂ - H₁‖ < localCliffordGap 0 0 0 hHerm₁) :
    0 < localCliffordGap 0 0 0 hHerm_t := by
  have hsigX : sigmaXᴴ * sigmaX = 1 := by rw [sigmaX_isHermitian.eq, sigmaX_mul_self]
  have hsigZ : sigmaZᴴ * sigmaZ = 1 := by rw [sigmaZ_isHermitian.eq, sigmaZ_mul_self]
  have hsigY : sigmaYᴴ * sigmaY = 1 := by rw [sigmaY_isHermitian.eq, sigmaY_mul_self]
  have hstep : ∀ A B : Matrix n n ℂ, ((1 - (t : ℂ)) • A + (t : ℂ) • B) - A = (t : ℂ) • (B - A) := by
    intro A B; rw [sub_smul, one_smul, smul_sub]; abel
  have hdiff : spectralLocalizer 0 0 0
      ((1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂)
      ((1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂)
      ((1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂) - spectralLocalizer 0 0 0 X₁ Y₁ H₁ =
      ((t : ℂ) • (X₂ - X₁)) ⊗ₖ sigmaX +
        ((t : ℂ) • (Y₂ - Y₁)) ⊗ₖ sigmaZ +
        ((t : ℂ) • (H₂ - H₁)) ⊗ₖ sigmaY := by
    rw [spectralLocalizer_eq_scaled, spectralLocalizer_eq_scaled,
      spectralLocalizerScaled_def, spectralLocalizerScaled_def]
    simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_smul, sub_zero, one_smul]
    rw [← hstep X₁ X₂, ← hstep Y₁ Y₂, ← hstep H₁ H₂,
      sub_kronecker', sub_kronecker', sub_kronecker']
    abel
  have hnorm_le : ‖spectralLocalizer 0 0 0
      ((1 - (t : ℂ)) • X₁ + (t : ℂ) • X₂)
      ((1 - (t : ℂ)) • Y₁ + (t : ℂ) • Y₂)
      ((1 - (t : ℂ)) • H₁ + (t : ℂ) • H₂) - spectralLocalizer 0 0 0 X₁ Y₁ H₁‖ ≤
      ‖X₂ - X₁‖ + ‖Y₂ - Y₁‖ + ‖H₂ - H₁‖ := by
    have hsmul_le : ∀ M : Matrix n n ℂ, ‖(t : ℂ) • M‖ ≤ ‖M‖ := by
      intro M
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    rw [hdiff]
    calc
      ‖((t : ℂ) • (X₂ - X₁)) ⊗ₖ sigmaX + ((t : ℂ) • (Y₂ - Y₁)) ⊗ₖ sigmaZ +
          ((t : ℂ) • (H₂ - H₁)) ⊗ₖ sigmaY‖
          ≤ ‖((t : ℂ) • (X₂ - X₁)) ⊗ₖ sigmaX + ((t : ℂ) • (Y₂ - Y₁)) ⊗ₖ sigmaZ‖ +
              ‖((t : ℂ) • (H₂ - H₁)) ⊗ₖ sigmaY‖ := norm_add_le _ _
      _ ≤ ‖((t : ℂ) • (X₂ - X₁)) ⊗ₖ sigmaX‖ + ‖((t : ℂ) • (Y₂ - Y₁)) ⊗ₖ sigmaZ‖ +
              ‖((t : ℂ) • (H₂ - H₁)) ⊗ₖ sigmaY‖ := by
            linarith [norm_add_le (((t : ℂ) • (X₂ - X₁)) ⊗ₖ sigmaX)
              (((t : ℂ) • (Y₂ - Y₁)) ⊗ₖ sigmaZ)]
      _ ≤ ‖(t : ℂ) • (X₂ - X₁)‖ + ‖(t : ℂ) • (Y₂ - Y₁)‖ + ‖(t : ℂ) • (H₂ - H₁)‖ := by
            linarith [l2_opNorm_kronecker_le_left hsigX ((t : ℂ) • (X₂ - X₁)),
              l2_opNorm_kronecker_le_left hsigZ ((t : ℂ) • (Y₂ - Y₁)),
              l2_opNorm_kronecker_le_left hsigY ((t : ℂ) • (H₂ - H₁))]
      _ ≤ ‖X₂ - X₁‖ + ‖Y₂ - Y₁‖ + ‖H₂ - H₁‖ := by
            linarith [hsmul_le (X₂ - X₁), hsmul_le (Y₂ - Y₁), hsmul_le (H₂ - H₁)]
  rw [localCliffordGap_def, Finset.lt_inf'_iff]
  intro i _
  have hweyl := Matrix.IsHermitian.abs_eigenvalues₀_sub_le_norm hHerm₁ hHerm_t i
  rw [norm_sub_rev] at hweyl
  have habs : |hHerm₁.eigenvalues₀ i| - |hHerm_t.eigenvalues₀ i| ≤
      |hHerm₁.eigenvalues₀ i - hHerm_t.eigenvalues₀ i| := abs_sub_abs_le_abs_sub _ _
  have hle : localCliffordGap 0 0 0 hHerm₁ ≤ |hHerm₁.eigenvalues₀ i| := by
    rw [localCliffordGap_def]; exact Finset.inf'_le _ (Finset.mem_univ i)
  linarith

/-! ### Vanishing of the local Chern marker at $x = y = 0$ under $C_2\mathcal{T}$ symmetry -/

/-- The matrix signature $\mathrm{sig}(L_{(x,y,E)}(X,Y,H))$ computed as the number of strictly
positive eigenvalues minus the number of strictly negative eigenvalues. -/
noncomputable def localizerSignature {n : Type*} [Fintype n] [DecidableEq n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) : ℤ :=
  (Finset.univ.filter fun i ↦ 0 < hHerm.eigenvalues₀ i).card -
    (Finset.univ.filter fun i ↦ hHerm.eigenvalues₀ i < 0).card

/-- The local Chern marker $C_L(x, y, E) = \frac{1}{2}\mathrm{sig}(L_{(x,y,E)}(X, Y, H))$. -/
noncomputable def localChernNumber {n : Type*} [Fintype n] [DecidableEq n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) : ℚ :=
  (localizerSignature x y E hHerm : ℚ) / 2

theorem localizerSignature_def {n : Type*} [Fintype n] [DecidableEq n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) :
    localizerSignature x y E hHerm =
      (Finset.univ.filter fun i ↦ 0 < hHerm.eigenvalues₀ i).card -
        (Finset.univ.filter fun i ↦ hHerm.eigenvalues₀ i < 0).card := by
  unfold localizerSignature; rfl

theorem localChernNumber_def {n : Type*} [Fintype n] [DecidableEq n]
    (x y E : ℝ) {X Y H : Matrix n n ℂ}
    (hHerm : (spectralLocalizer x y E X Y H).IsHermitian) :
    localChernNumber x y E hHerm = (localizerSignature x y E hHerm : ℚ) / 2 := by
  unfold localChernNumber; rfl

private lemma charpoly_neg_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : Matrix ι ι ℂ} (hHerm : L.IsHermitian) :
    (-L).charpoly = ∏ i : ι, (Polynomial.X - Polynomial.C (-hHerm.eigenvalues i : ℂ)) := by
  have hcomp : (-L).charpoly =
      (-1 : Polynomial ℂ) ^ Fintype.card ι * L.charpoly.comp (-Polynomial.X) := by
    rw [Matrix.charpoly, Matrix.charpoly]
    have hdet : (Matrix.scalar ι (-Polynomial.X) - L.map Polynomial.C).det =
        (-1 : Polynomial ℂ) ^ Fintype.card ι *
          (Matrix.scalar ι Polynomial.X - (-L).map Polynomial.C).det := by
      have hmat : Matrix.scalar ι (-Polynomial.X) - L.map Polynomial.C =
          (-1 : Polynomial ℂ) • (Matrix.scalar ι Polynomial.X - (-L).map Polynomial.C) := by
        ext i j
        by_cases h : i = j
        · simp [h]; ring
        · simp [h]
      rw [hmat, Matrix.det_smul]
    have hmap_comp : (Matrix.scalar ι Polynomial.X - L.map Polynomial.C).det.comp (-Polynomial.X) =
        (Matrix.scalar ι (-Polynomial.X) - L.map Polynomial.C).det := by
      simp only [Matrix.det_apply, Polynomial.sum_comp, Polynomial.smul_comp,
        Polynomial.prod_comp]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : σ i = i
      · simp [h]
      · simp [h]
    change (Matrix.scalar ι Polynomial.X - (-L).map Polynomial.C).det =
      (-1 : Polynomial ℂ) ^ Fintype.card ι *
        (Matrix.scalar ι Polynomial.X - L.map Polynomial.C).det.comp (-Polynomial.X)
    rw [hmap_comp, hdet, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hcomp, hHerm.charpoly_eq, Polynomial.prod_comp]
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hprod :
      ∏ x : ι, (-Polynomial.X - Polynomial.C (algebraMap ℝ ℂ (hHerm.eigenvalues x))) =
        ∏ i : ι,
          ((-1 : Polynomial ℂ) * (Polynomial.X - Polynomial.C (-hHerm.eigenvalues i : ℂ))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    change -Polynomial.X - Polynomial.C (hHerm.eigenvalues i : ℂ) = _
    rw [Polynomial.C_neg]; ring
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- At the rotation center $x = y = 0$, any $C_2\mathcal{T}$-symmetric triple has symmetric
localizer spectrum around $0$, so $\mathrm{sig}(L_{(0,0,E)}(X, Y, H)) = 0$. -/
theorem localizerSignature_origin_eq_zero_of_isC2TSymmetric {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    {X Y H : Matrix n n ℂ} (hSymm : IsC2TSymmetricTriple C₂ X Y H)
    (hHerm : (spectralLocalizer 0 0 E X Y H).IsHermitian) :
    localizerSignature 0 0 E hHerm = 0 := by
  let W := basisChangeW C₂
  let U := W ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hUmem : U ∈ Matrix.unitaryGroup (n × Fin 2) ℂ :=
    kronecker_one_mem_unitaryGroup hC₂.basisChangeW_mem_unitaryGroup
  have hU2 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUmem
  let L := spectralLocalizer 0 0 E X Y H
  let M := spectralLocalizer 0 0 E (W * X * Wᴴ) (W * Y * Wᴴ) (W * H * Wᴴ)
  have hM_eq : M = U * L * Uᴴ :=
    (unitary_kron_conj_spectralLocalizer hC₂.basisChangeW_mul_conjTranspose E X Y H).symm
  have hConj := hC₂.isConjSymmetricTriple_conj_basisChangeW hSymm
  rcases (isConjSymmetricTriple_iff _ _ _).mp hConj with ⟨hWX, hWY, hWH, hWXT, hWYT, hWHT⟩
  have hMHerm : M.IsHermitian := spectralLocalizer_isHermitian 0 0 E hWX hWY hWH
  have hMAlt : M.IsAlternating := by
    dsimp only [M]; rw [spectralLocalizer_eq_scaled]
    exact spectralLocalizerScaled_isAlternating_at_origin 1 E hWXT hWYT hWHT
  have hMstar : M.map (starRingEnd ℂ) = -M := by
    ext i j
    have h1 := congrFun (congrFun hMHerm.eq j) i
    have h2 := congrFun (congrFun (Matrix.isAlternating_iff.mp hMAlt).1 i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h1.trans h2
  have hchar_M : M.charpoly = L.charpoly := by
    rw [hM_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
  have hchar_star : M.charpoly.map (starRingEnd ℂ) = M.charpoly := by
    rw [hMHerm.charpoly_eq, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hchar_negL : (-L).charpoly = L.charpoly := by
    have hnegM_eq : -M = U * (-L) * Uᴴ := by rw [hM_eq, Matrix.mul_neg, Matrix.neg_mul]
    have hchar_negM' : (-M).charpoly = (-L).charpoly := by
      rw [hnegM_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul]
    rw [← hchar_negM', ← hMstar, Matrix.charpoly_map, hchar_star, hchar_M]
  have hprod_eq :
      ∏ i : n × Fin 2, (Polynomial.X - Polynomial.C (-hHerm.eigenvalues i : ℂ)) =
        ∏ i : n × Fin 2, (Polynomial.X - Polynomial.C (hHerm.eigenvalues i : ℂ)) := by
    rw [← charpoly_neg_hermitian hHerm, hchar_negL]; exact hHerm.charpoly_eq
  have hroots :
      (Finset.univ.val.map fun i ↦ (-hHerm.eigenvalues i : ℂ)) =
        (Finset.univ.val.map fun i ↦ (hHerm.eigenvalues i : ℂ)) := by
    have h1 := congrArg Polynomial.roots hprod_eq
    have hmap : ∀ f : n × Fin 2 → ℂ,
        (∏ i : n × Fin 2, (Polynomial.X - Polynomial.C (f i))).roots =
          Finset.univ.val.map f := by
      intro f
      have hprod_map : (∏ i : n × Fin 2, (Polynomial.X - Polynomial.C (f i))) =
          ((Finset.univ.val.map f).map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        rw [Multiset.map_map]; rfl
      rw [hprod_map, Polynomial.roots_multiset_prod_X_sub_C]
    rw [hmap, hmap] at h1; exact h1
  have hroots_real :
      (Finset.univ.val.map fun i ↦ -hHerm.eigenvalues i) =
        (Finset.univ.val.map fun i ↦ hHerm.eigenvalues i) :=
    Multiset.map_injective Complex.ofReal_injective
      (by simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_neg] using hroots)
  have hcount := congrArg (Multiset.countP fun x : ℝ ↦ 0 < x) hroots_real
  simp only [Multiset.countP_map, Left.neg_pos_iff] at hcount
  have hbi : Finset.univ.val.map hHerm.eigenvalues₀ =
      Finset.univ.val.map hHerm.eigenvalues := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (n × Fin 2)))
    have hmap : Finset.univ.val.map (fun i ↦ hHerm.eigenvalues (e i)) =
        Finset.univ.val.map hHerm.eigenvalues₀ := by
      congr 1; ext i; exact hHerm.eigenvalues_apply_equivOfCardEq i
    have heq1 : Finset.univ.val.map (fun i ↦ hHerm.eigenvalues (e i)) =
        (Finset.univ.val.map e).map hHerm.eigenvalues :=
      (Multiset.map_map hHerm.eigenvalues e Finset.univ.val).symm
    exact hmap.symm.trans (heq1.trans
      (congrArg (Multiset.map hHerm.eigenvalues) (Multiset.map_univ_val_equiv e)))
  have hpos_card : (Finset.univ.filter fun i ↦ 0 < hHerm.eigenvalues₀ i).card =
      (Multiset.filter (fun i ↦ 0 < hHerm.eigenvalues i) Finset.univ.val).card := by
    change (Multiset.filter (fun i ↦ 0 < hHerm.eigenvalues₀ i) Finset.univ.val).card = _
    have h1 := congrArg (Multiset.countP fun x : ℝ ↦ 0 < x) hbi
    rw [Multiset.countP_map, Multiset.countP_map] at h1
    exact h1
  have hneg_card : (Finset.univ.filter fun i ↦ hHerm.eigenvalues₀ i < 0).card =
      (Multiset.filter (fun i ↦ hHerm.eigenvalues i < 0) Finset.univ.val).card := by
    change (Multiset.filter (fun i ↦ hHerm.eigenvalues₀ i < 0) Finset.univ.val).card = _
    have h1 := congrArg (Multiset.countP fun x : ℝ ↦ x < 0) hbi
    rw [Multiset.countP_map, Multiset.countP_map] at h1
    exact h1
  rw [localizerSignature_def, hpos_card, hneg_card, hcount, sub_self]

/-- At the rotation center $x = y = 0$, the local Chern marker $C_L(0, 0, E)$ vanishes for
every $C_2\mathcal{T}$-symmetric triple $(X, Y, H)$. -/
theorem localChernNumber_origin_eq_zero_of_isC2TSymmetric {n : Type*} [Fintype n] [DecidableEq n]
    {C₂ : Matrix n n ℂ} (hC₂ : IsRealInvolutiveUnitary C₂) (E : ℝ)
    {X Y H : Matrix n n ℂ} (hSymm : IsC2TSymmetricTriple C₂ X Y H)
    (hHerm : (spectralLocalizer 0 0 E X Y H).IsHermitian) :
    localChernNumber 0 0 E hHerm = 0 := by
  rw [localChernNumber_def, localizerSignature_origin_eq_zero_of_isC2TSymmetric hC₂ E hSymm hHerm]
  norm_num

end

end Papers.arxiv_2503_03948
