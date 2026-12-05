module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_06715.Defs

import PaperLib.Analysis.Matrix.OperatorNormSchur
import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Schur Stability for Doubly Stochastic and Symmetric Operators

This module formalizes the Euclidean `ℓ²` operator-norm bounds and Schur stability theorems for
the plug-and-play proximal gradient operator `P(t) = W (I - t B)` and Douglas–Rachford/ADMM
operator `R(t) = I - W + (I + t B)⁻¹ (2 W - I)` when `W` is doubly stochastic (with `Wᵀ W` and
`W Wᵀ` irreducible) or symmetric and primitive, and `B` is positive semidefinite with `B e ≠ 0`.
Vector norms are modeled on `EuclideanSpace ℂ ι` and matrix spectral norms via
`Matrix.Norms.L2Operator` and `Matrix.toEuclideanCLM`.

## Main declarations

* `cMatrix`: the resolvent-comparison operator `C = λ I + t (λ - 1) B`.
* `isUnit_cMatrix`, `l2_opNorm_cMatrix_inv_le`, `norm_toEuclideanCLM_cMatrix_inv_le`: Lemma 3.2,
  invertibility of `C` and operator-norm non-expansiveness of `C⁻¹` for `|λ| ≥ 1`, `t > 0`, and
  `B ⪰ 0`.
* `l2_opNorm_one_sub_smul_le`, `norm_toEuclideanCLM_one_sub_smul_le`: spectral-norm contraction of
  `I - t B` for `0 < t < 2 / ϱ(B)`.
* `l2_opNorm_le_one_of_mem_doublyStochastic`, `norm_toEuclideanCLM_le_of_mem_doublyStochastic`,
  `exists_eq_smul_one_of_norm_toEuclideanCLM_eq`: Lemma 3.3, spectral-norm bound `‖W‖ ≤ 1` via
  Schur's test (`Matrix.l2_opNorm_le_of_rowL1_of_colL1`) and equality characterization when `Wᵀ W`
  is irreducible.
* `l2_opNorm_opP_le_one_of_mem_doublyStochastic`, `schurStable_opP_and_opR_of_doublyStochastic`:
  Theorem 1.3, operator-norm non-expansiveness of `P(t)` and Schur stability of `P(t)` and
  `R(t)` for `0 < t < 2 / ϱ(B)` when `W` is doubly stochastic with `Wᵀ W` and `W Wᵀ` irreducible.
* `l2_opNorm_opP_le_one_of_isSymm_rowStochastic`,
  `schurStable_opP_and_opR_of_isSymm_isPrimitive`: Theorem 1.2, operator-norm non-expansiveness
  and Schur stability of `P(t)` and `R(t)` for `0 < t < 2 / ϱ(B)` when `W` is symmetric,
  primitive, and row-stochastic.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

public section

section ComplexEmbeddingHelpers

private lemma map_ofRealHom_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofRealHom = A.map Complex.ofRealHom * B.map Complex.ofRealHom := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_ofRealHom_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofRealHom = 1 := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofRealHom_transpose {ι : Type*} (A : Matrix ι ι ℝ) :
    Aᵀ.map Complex.ofRealHom = (A.map Complex.ofRealHom)ᴴ := by
  ext i j; simp

private lemma one_sub_smul_map_ofRealHom {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    (1 - t • B).map Complex.ofRealHom = 1 - (t : ℂ) • B.map Complex.ofRealHom := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma one_add_smul_map_ofRealHom {ι : Type*} [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    (1 + t • B).map Complex.ofRealHom = 1 + (t : ℂ) • B.map Complex.ofRealHom := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma map_ofRealHom_mulVec_one {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}
    (hWe : W *ᵥ (1 : ι → ℝ) = 1) :
    W.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = 1 := by
  ext i; simpa [Matrix.mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hWe i)

private lemma mulVec_one_eq_zero_of_map {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (hBe : B.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = 0) :
    B *ᵥ (1 : ι → ℝ) = 0 := by
  ext i
  simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hBe i)

end ComplexEmbeddingHelpers

/-! ### Unitary diagonalization of real Hermitian matrices over `ℂ` -/

section SpectralDiagonalization

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def unitaryOfReal {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    Matrix.unitaryGroup ι ℂ :=
  ⟨(hB.eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofRealHom, by
    rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, ← map_ofRealHom_transpose,
      ← map_ofRealHom_mul, show (hB.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ *
        (hB.eigenvectorUnitary : Matrix ι ι ℝ) = 1 by
      simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hB.eigenvectorUnitary,
      map_ofRealHom_one]⟩

private lemma map_ofRealHom_eq_conjStarAlgAut_diagonal {B : Matrix ι ι ℝ} (hB : B.IsHermitian) :
    B.map Complex.ofRealHom =
      Unitary.conjStarAlgAut ℂ _ (unitaryOfReal hB)
        (diagonal fun k ↦ (hB.eigenvalues k : ℂ)) := by
  have hspec := hB.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec ⊢
  have hdiag : (diagonal (RCLike.ofReal ∘ hB.eigenvalues)).map Complex.ofRealHom =
      diagonal fun k ↦ (hB.eigenvalues k : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hstar : (star (hB.eigenvectorUnitary : Matrix ι ι ℝ)).map Complex.ofRealHom =
      star (unitaryOfReal hB : Matrix ι ι ℂ) := by
    rw [star_eq_conjTranspose, star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, map_ofRealHom_transpose]; rfl
  conv_lhs => rw [hspec, map_ofRealHom_mul, map_ofRealHom_mul, hdiag, hstar]
  rfl

private lemma mem_spectrum_map_ofRealHom_iff_of_isHermitian {B : Matrix ι ι ℝ}
    (hB : B.IsHermitian) (μ : ℂ) :
    μ ∈ spectrum ℂ (B.map Complex.ofRealHom) ↔ ∃ k : ι, (hB.eigenvalues k : ℂ) = μ := by
  rw [map_ofRealHom_eq_conjStarAlgAut_diagonal hB, AlgEquiv.spectrum_eq, spectrum_diagonal]
  rfl

private lemma eigenvalues_le_realSpectralRadius {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (k : ι) :
    hB.isHermitian.eigenvalues k ≤ B.realSpectralRadius := by
  have hmem : (hB.isHermitian.eigenvalues k : ℂ) ∈ spectrum ℂ (B.map Complex.ofRealHom) :=
    (mem_spectrum_map_ofRealHom_iff_of_isHermitian hB.isHermitian _).mpr ⟨k, rfl⟩
  have hle := norm_le_realSpectralRadius hmem
  rwa [Complex.norm_real, Real.norm_of_nonneg (hB.eigenvalues_nonneg k)] at hle

omit [DecidableEq ι] in
private lemma real_eigenvalue_of_map_mulVec_one [Nonempty ι] {B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) {μ : ℂ}
    (hBe : B.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = μ • (1 : ι → ℂ)) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ B.realSpectralRadius ∧ μ = (r : ℂ) := by
  classical
  have hne : (1 : ι → ℂ) ≠ 0 := fun h0 ↦ by
    obtain ⟨i⟩ := ‹Nonempty ι›; simpa using congrFun h0 i
  obtain ⟨k, hk⟩ := (mem_spectrum_map_ofRealHom_iff_of_isHermitian hB.isHermitian μ).mp
    (mem_spectrum_of_mulVec_eq_smul hne hBe)
  exact ⟨hB.isHermitian.eigenvalues k, hB.eigenvalues_nonneg k,
    eigenvalues_le_realSpectralRadius hB k, hk.symm⟩

end SpectralDiagonalization

/-! ### Resolvent-comparison operator `C = λ I + t (λ - 1) B` and `I - t B` bounds -/

section ResolventComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The resolvent-comparison matrix `C = λ I + t (λ - 1) B` used to bound the resolvent of
`R(t)`. -/
noncomputable def cMatrix (B : Matrix ι ι ℝ) (lam : ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  algebraMap ℂ (Matrix ι ι ℂ) lam + ((t : ℂ) * (lam - 1)) • B.map Complex.ofRealHom

/-- Definitional expansion of `cMatrix`. -/
lemma cMatrix_def (B : Matrix ι ι ℝ) (lam : ℂ) (t : ℝ) :
    cMatrix B lam t =
      algebraMap ℂ (Matrix ι ι ℂ) lam + ((t : ℂ) * (lam - 1)) • B.map Complex.ofRealHom := by
  rw [cMatrix]

/-- Entrywise formula for `cMatrix`. -/
@[simp]
lemma cMatrix_apply (B : Matrix ι ι ℝ) (lam : ℂ) (t : ℝ) (i j : ι) :
    cMatrix B lam t i j =
      (if i = j then lam else 0) + (t : ℂ) * (lam - 1) * (B i j : ℂ) := by
  simp [cMatrix_def, Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]

private lemma cMatrix_eq_conjStarAlgAut_diagonal {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (lam : ℂ) (t : ℝ) :
    cMatrix B lam t =
      Unitary.conjStarAlgAut ℂ _ (unitaryOfReal hB)
        (diagonal fun k ↦ lam + (t : ℂ) * (lam - 1) * (hB.eigenvalues k : ℂ)) := by
  let U := unitaryOfReal hB
  have h1 : algebraMap ℂ (Matrix ι ι ℂ) lam =
      Unitary.conjStarAlgAut ℂ _ U (diagonal fun _ : ι ↦ lam) := by
    rw [Algebra.algebraMap_eq_smul_one, ← map_one (Unitary.conjStarAlgAut ℂ _ U), ← map_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  have hdiag : (diagonal fun _ : ι ↦ lam) +
      ((t : ℂ) * (lam - 1)) • (diagonal fun k ↦ (hB.eigenvalues k : ℂ)) =
      diagonal fun k ↦ lam + (t : ℂ) * (lam - 1) * (hB.eigenvalues k : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij, mul_assoc]
  rw [cMatrix_def, map_ofRealHom_eq_conjStarAlgAut_diagonal hB, h1, ← map_smul, ← map_add, hdiag]

private lemma one_le_norm_cMatrix_eig {lam : ℂ} (hlam : 1 ≤ ‖lam‖)
    {t μ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ) :
    1 ≤ ‖lam + (t : ℂ) * (lam - 1) * (μ : ℂ)‖ := by
  have hrew : lam + (t : ℂ) * (lam - 1) * (μ : ℂ) =
      lam * ((1 + t * μ : ℝ) : ℂ) - ((t * μ : ℝ) : ℂ) := by push_cast; ring
  rw [hrew]
  have htμ_nn : 0 ≤ t * μ := mul_nonneg ht.le hμ
  have htri := norm_sub_norm_le (lam * ((1 + t * μ : ℝ) : ℂ)) ((t * μ : ℝ) : ℂ)
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg htμ_nn] at htri
  have hmul : 1 * (1 + t * μ) ≤ ‖lam‖ * (1 + t * μ) :=
    mul_le_mul_of_nonneg_right hlam (by linarith)
  linarith

/-- If `B` is positive semidefinite, `1 ≤ ‖λ‖`, and `0 < t`, then `cMatrix B λ t` is a unit. -/
lemma isUnit_cMatrix {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {t : ℝ} (ht : 0 < t) :
    IsUnit (cMatrix B lam t) := by
  let d : ι → ℂ := fun k ↦ lam + (t : ℂ) * (lam - 1) * (hB.isHermitian.eigenvalues k : ℂ)
  have hd_unit : IsUnit (diagonal d) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    exact fun k ↦ Ne.isUnit (norm_pos_iff.mp
      (lt_of_lt_of_le zero_lt_one (one_le_norm_cMatrix_eig hlam ht (hB.eigenvalues_nonneg k))))
  rw [cMatrix_eq_conjStarAlgAut_diagonal hB.isHermitian lam t]
  exact hd_unit.map (Unitary.conjStarAlgAut ℂ _ (unitaryOfReal hB.isHermitian))

private lemma cMatrix_inv_eq_conjStarAlgAut_diagonal {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {t : ℝ} (ht : 0 < t) :
    (cMatrix B lam t)⁻¹ =
      Unitary.conjStarAlgAut ℂ _ (unitaryOfReal hB.isHermitian) (diagonal fun k ↦
        (lam + (t : ℂ) * (lam - 1) * (hB.isHermitian.eigenvalues k : ℂ))⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [cMatrix_eq_conjStarAlgAut_diagonal hB.isHermitian lam t, ← map_mul, diagonal_mul_diagonal]
  have hmul : diagonal (fun k ↦ (lam + (t : ℂ) * (lam - 1) * (hB.isHermitian.eigenvalues k : ℂ)) *
      (lam + (t : ℂ) * (lam - 1) * (hB.isHermitian.eigenvalues k : ℂ))⁻¹) = 1 := by
    rw [← diagonal_one]; congr 1; ext i
    exact mul_inv_cancel₀ (norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one
      (one_le_norm_cMatrix_eig hlam ht (hB.eigenvalues_nonneg i))))
  rw [hmul, map_one]

/-- If `B` is positive semidefinite, `1 ≤ ‖λ‖`, and `0 < t`, then the spectral operator norm of
`(cMatrix B λ t)⁻¹` is at most `1`. -/
lemma l2_opNorm_cMatrix_inv_le {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {t : ℝ} (ht : 0 < t) :
    ‖(cMatrix B lam t)⁻¹‖ ≤ 1 := by
  rw [cMatrix_inv_eq_conjStarAlgAut_diagonal hB hlam ht, Unitary.conjStarAlgAut_apply,
    ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (one_le_norm_cMatrix_eig hlam ht (hB.eigenvalues_nonneg k))

private lemma norm_toEuclideanCLM_le_of_l2_opNorm_le_one {M : Matrix ι ι ℂ} (hM : ‖M‖ ≤ 1)
    (w : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) M w‖ ≤ ‖w‖ := by
  have h1 := (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm w
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
  exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hM (norm_nonneg w))

/-- Vector form on `EuclideanSpace ℂ ι`: `(cMatrix B λ t)⁻¹` is non-expansive when `B ⪰ 0`,
`1 ≤ ‖λ‖`, and `0 < t`. -/
lemma norm_toEuclideanCLM_cMatrix_inv_le {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {lam : ℂ} (hlam : 1 ≤ ‖lam‖) {t : ℝ} (ht : 0 < t) (w : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) (cMatrix B lam t)⁻¹ w‖ ≤ ‖w‖ :=
  norm_toEuclideanCLM_le_of_l2_opNorm_le_one (l2_opNorm_cMatrix_inv_le hB hlam ht) w

/-- If `B` is positive semidefinite and `0 < t < 2 / B.realSpectralRadius`, then
`‖(1 - t • B).map Complex.ofRealHom‖ ≤ 1`. -/
lemma l2_opNorm_one_sub_smul_le {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    ‖(1 - t • B).map Complex.ofRealHom‖ ≤ 1 := by
  have hrad_pos : 0 < B.realSpectralRadius :=
    (div_pos_iff_of_pos_left zero_lt_two).mp (lt_trans ht0 ht2)
  have hrad_lt : B.realSpectralRadius < 2 / t :=
    (lt_div_iff₀ ht0).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hrad_pos).mp ht2)
  let U := unitaryOfReal hB.isHermitian
  have hrepr : (1 - t • B).map Complex.ofRealHom =
      Unitary.conjStarAlgAut ℂ _ U
        (diagonal fun k ↦ ((1 - t * hB.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
    have h1 : (1 : Matrix ι ι ℂ) = Unitary.conjStarAlgAut ℂ _ U (diagonal fun _ : ι ↦ (1 : ℂ)) :=
      by rw [diagonal_one, map_one]
    have hdiag : (diagonal fun _ : ι ↦ (1 : ℂ)) -
        (t : ℂ) • (diagonal fun k ↦ (hB.isHermitian.eigenvalues k : ℂ)) =
        diagonal fun k ↦ ((1 - t * hB.isHermitian.eigenvalues k : ℝ) : ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [one_sub_smul_map_ofRealHom, map_ofRealHom_eq_conjStarAlgAut_diagonal hB.isHermitian,
      h1, ← map_smul, ← map_sub, hdiag]
  rw [hrepr, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have hμ_nn : 0 ≤ hB.isHermitian.eigenvalues k := hB.eigenvalues_nonneg k
  have htμ_nn : 0 ≤ t * hB.isHermitian.eigenvalues k := mul_nonneg ht0.le hμ_nn
  have htμ_lt : t * hB.isHermitian.eigenvalues k < 2 := by
    have hmul := mul_lt_mul_of_pos_left
      (lt_of_le_of_lt (eigenvalues_le_realSpectralRadius hB k) hrad_lt) ht0
    rwa [mul_div_cancel₀ _ ht0.ne'] at hmul
  exact ⟨by linarith, by linarith⟩

/-- Vector form on `EuclideanSpace ℂ ι`: `(1 - t • B).map Complex.ofRealHom` is non-expansive
for `0 < t < 2 / B.realSpectralRadius`. -/
lemma norm_toEuclideanCLM_one_sub_smul_le {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) (w : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom) w‖ ≤ ‖w‖ :=
  norm_toEuclideanCLM_le_of_l2_opNorm_le_one (l2_opNorm_one_sub_smul_le hB ht0 ht2) w

end ResolventComparison

/-! ### Spectral-norm contraction and equality characterization for doubly stochastic matrices -/

section DoublyStochasticContraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A doubly stochastic matrix has Euclidean spectral operator norm at most `1`, proved directly
via Schur's test (`Matrix.l2_opNorm_le_of_rowL1_of_colL1`). -/
lemma l2_opNorm_le_one_of_mem_doublyStochastic {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) :
    ‖W.map Complex.ofRealHom‖ ≤ 1 := by
  refine Matrix.l2_opNorm_le_of_rowL1_of_colL1 _ zero_le_one (fun i ↦ ?_) (fun j ↦ ?_)
  · rw [Matrix.rowL1Norm_def]
    simpa [Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hDS)] using
      (sum_row_of_mem_doublyStochastic hDS i).le
  · rw [Matrix.colL1Norm_def]
    simpa [Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hDS)] using
      (sum_col_of_mem_doublyStochastic hDS j).le

/-- A doubly stochastic matrix acts as a non-expansive operator on `EuclideanSpace ℂ ι`. -/
lemma norm_toEuclideanCLM_le_of_mem_doublyStochastic {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (v : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) v‖ ≤ ‖v‖ :=
  norm_toEuclideanCLM_le_of_l2_opNorm_le_one (l2_opNorm_le_one_of_mem_doublyStochastic hDS) v

/-- If `W` is doubly stochastic and `Wᵀ * W` is irreducible, then any vector `v` in
`EuclideanSpace ℂ ι` achieving `‖toEuclideanCLM (W.map Complex.ofRealHom) v‖ = ‖v‖` has
coordinates equal to a scalar multiple of the all-ones vector. -/
lemma exists_eq_smul_one_of_norm_toEuclideanCLM_eq {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hIrr : (Wᵀ * W).IsIrreducible)
    {v : EuclideanSpace ℂ ι}
    (heq : ‖toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) v‖ = ‖v‖) :
    ∃ c : ℂ, v.ofLp = c • (1 : ι → ℂ) := by
  let Wℂ : Matrix ι ι ℂ := W.map Complex.ofRealHom
  let S : Matrix ι ι ℝ := Wᵀ * W
  let Sℂ : Matrix ι ι ℂ := S.map Complex.ofRealHom
  have hSℂ_eq : Sℂ = Wℂᴴ * Wℂ := by rw [← map_ofRealHom_transpose, ← map_ofRealHom_mul]
  have hquad : ∀ x : EuclideanSpace ℂ ι,
      star x.ofLp ⬝ᵥ ((1 - Sℂ) *ᵥ x.ofLp) =
        ((‖x‖ ^ 2 - ‖toEuclideanCLM (𝕜 := ℂ) Wℂ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    have hdot_self : star x.ofLp ⬝ᵥ x.ofLp = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
        inner_self_eq_norm_sq_to_K]
      simp
    have hdot_W : star x.ofLp ⬝ᵥ (Sℂ *ᵥ x.ofLp) =
        ((‖toEuclideanCLM (𝕜 := ℂ) Wℂ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [hSℂ_eq, ← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star, ← Matrix.ofLp_toEuclideanCLM Wℂ x, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]; simp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hdot_self, hdot_W,
      Complex.ofReal_sub]
  have hI_S_psd : (1 - Sℂ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [hSℂ_eq]; exact Matrix.isHermitian_one.sub (Matrix.isHermitian_conjTranspose_mul_self Wℂ)
    · have hx := hquad (WithLp.toLp 2 x)
      change star x ⬝ᵥ ((1 - Sℂ) *ᵥ x) = _ at hx
      rw [hx, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
      refine ⟨sub_nonneg.mpr ?_, rfl⟩
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (norm_toEuclideanCLM_le_of_mem_doublyStochastic hDS (WithLp.toLp 2 x))
  have hSv_sub : (1 - Sℂ) *ᵥ v.ofLp = 0 := hI_S_psd.dotProduct_mulVec_zero_iff.mp
    (by rw [hquad v, heq, sub_self, Complex.ofReal_zero])
  have hSv : S.map ((↑) : ℝ → ℂ) *ᵥ v.ofLp = (1 : ℂ) • v.ofLp := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hSv_sub
    rw [show S.map ((↑) : ℝ → ℂ) = Sℂ from rfl, one_smul]
    exact hSv_sub.symm
  have hSe : S *ᵥ (1 : ι → ℝ) = (1 : ℝ) • (1 : ι → ℝ) := by
    simpa using mulVec_one_of_mem_doublyStochastic
      (mul_mem (transpose_mem_doublyStochastic_iff.mpr hDS) hDS)
  exact hIrr.exists_eq_smul_of_map_mulVec_eq_smul (fun _ ↦ zero_lt_one) hSe hSv

/-- Coordinate-free `WithLp.toLp` corollary of `exists_eq_smul_one_of_norm_toEuclideanCLM_eq`. -/
lemma exists_eq_smul_toLp_one_of_norm_toEuclideanCLM_eq {W : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hIrr : (Wᵀ * W).IsIrreducible)
    {v : EuclideanSpace ℂ ι}
    (heq : ‖toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) v‖ = ‖v‖) :
    ∃ c : ℂ, v = c • WithLp.toLp 2 (1 : ι → ℂ) := by
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_norm_toEuclideanCLM_eq hDS hIrr heq
  exact ⟨c, WithLp.ofLp_injective 2 (by simpa using hc)⟩

end DoublyStochasticContraction

/-! ### Schur stability theorems for doubly stochastic and symmetric operators -/

section SchurStability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `W` is doubly stochastic and `B` is positive semidefinite, then `P(t)` has Euclidean
spectral operator norm at most `1` for all `0 < t < 2 / B.realSpectralRadius`. -/
lemma l2_opNorm_opP_le_one_of_mem_doublyStochastic {W B : Matrix ι ι ℝ}
    (hDS : W ∈ doublyStochastic ℝ ι) (hB : B.PosSemidef)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    ‖(opP W B t).map Complex.ofRealHom‖ ≤ 1 := by
  rw [opP_def, map_ofRealHom_mul]
  exact (Matrix.l2_opNorm_mul _ _).trans <| (mul_le_mul
    (l2_opNorm_le_one_of_mem_doublyStochastic hDS)
    (l2_opNorm_one_sub_smul_le hB ht0 ht2) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit [DecidableEq ι] in
private lemma nonempty_of_mulVec_one_ne_zero {B : Matrix ι ι ℝ}
    (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  exact hBe (Subsingleton.elim _ _)

omit [DecidableEq ι] in
private lemma realSpectralRadius_pos_of_posSemidef_of_mulVec_one_ne_zero
    {B : Matrix ι ι ℝ} (hB : B.PosSemidef) (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0) :
    0 < B.realSpectralRadius := by
  classical
  by_contra hle
  push Not at hle
  have hrad0 : B.realSpectralRadius = 0 := le_antisymm hle B.realSpectralRadius_nonneg
  have heig0 : hB.isHermitian.eigenvalues = 0 := by
    ext k
    have hle_k := eigenvalues_le_realSpectralRadius hB k
    rw [hrad0] at hle_k
    exact le_antisymm hle_k (hB.eigenvalues_nonneg k)
  exact hBe (by rw [hB.isHermitian.eigenvalues_eq_zero_iff.mp heig0, Matrix.zero_mulVec])

private lemma isUnit_one_add_smul_of_posSemidef {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    IsUnit (1 + t • B) :=
  (Matrix.PosDef.one.add_posSemidef (hB.smul ht.le)).isUnit

omit [DecidableEq ι] in
private lemma eq_of_mulVec_smul {M : Matrix ι ι ℂ} {c : ℂ} (hc : c ≠ 0) {w : ι → ℂ}
    (h : M *ᵥ (c • (1 : ι → ℂ)) = c • w) :
    M *ᵥ (1 : ι → ℂ) = w := by
  rw [Matrix.mulVec_smul] at h
  ext i
  exact mul_left_cancel₀ hc (congrFun h i)

private lemma isSchurStable_opP_of_doublyStochastic [Nonempty ι]
    {W B : Matrix ι ι ℝ} (hDS : W ∈ doublyStochastic ℝ ι)
    (hIrr2 : (W * Wᵀ).IsIrreducible) (hB : B.PosSemidef) (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    (opP W B t).IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum]
  intro lam hlam
  by_contra hge
  push Not at hge
  obtain ⟨v, hv0, hv_eig⟩ := exists_transpose_mulVec_eq_smul_of_mem_spectrum hlam
  have hPT : ((opP W B t).map Complex.ofRealHom)ᵀ =
      (1 - t • B).map Complex.ofRealHom * Wᵀ.map Complex.ofRealHom := by
    have hBT : Bᵀ = B := by simpa using hB.isHermitian.eq
    have hT : (opP W B t)ᵀ = (1 - t • B) * Wᵀ := by
      rw [opP_def, Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_smul, hBT]
    rw [show ((opP W B t).map Complex.ofRealHom)ᵀ = (opP W B t)ᵀ.map Complex.ofRealHom by
      ext i j; simp, hT, map_ofRealHom_mul]
  rw [hPT, ← Matrix.mulVec_mulVec] at hv_eig
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hact : toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom)
      (toEuclideanCLM (𝕜 := ℂ) (Wᵀ.map Complex.ofRealHom) vE) = lam • vE :=
    WithLp.ofLp_injective 2 (by simpa [vE, Matrix.ofLp_toEuclideanCLM] using hv_eig)
  have hWT_ds : Wᵀ ∈ doublyStochastic ℝ ι := transpose_mem_doublyStochastic_iff.mpr hDS
  have hnorm_eq : ‖toEuclideanCLM (𝕜 := ℂ) (Wᵀ.map Complex.ofRealHom) vE‖ = ‖vE‖ := by
    refine le_antisymm (norm_toEuclideanCLM_le_of_mem_doublyStochastic hWT_ds vE) ?_
    calc ‖vE‖ ≤ ‖lam‖ * ‖vE‖ := by simpa using mul_le_mul_of_nonneg_right hge (norm_nonneg _)
      _ = ‖toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom)
            (toEuclideanCLM (𝕜 := ℂ) (Wᵀ.map Complex.ofRealHom) vE)‖ := by rw [← norm_smul, hact]
      _ ≤ _ := norm_toEuclideanCLM_one_sub_smul_le hB ht0 ht2 _
  have hWT_irr : ((Wᵀ)ᵀ * Wᵀ).IsIrreducible := by rwa [Matrix.transpose_transpose]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_norm_toEuclideanCLM_eq hWT_ds hWT_irr hnorm_eq
  have hv_eq : v = c • (1 : ι → ℂ) := hc
  rw [hv_eq] at hv_eig hv0
  have hc0 : c ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
  have hWTe : Wᵀ.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = 1 :=
    map_ofRealHom_mulVec_one (mulVec_one_of_mem_doublyStochastic hWT_ds)
  have heig1 : (1 - t • B).map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = lam • (1 : ι → ℂ) :=
    eq_of_mulVec_smul hc0 (by simpa [Matrix.mulVec_smul, hWTe, smul_comm c lam] using hv_eig)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hBe_eq : B.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) =
      ((1 - lam) / (t : ℂ)) • (1 : ι → ℂ) := by
    rw [one_sub_smul_map_ofRealHom] at heig1
    ext i
    have hi := congrFun heig1 i
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi ⊢
    exact (eq_div_iff htC).mpr (by rw [mul_comm]; linear_combination -hi)
  obtain ⟨r, hr_nn, hr_le, hr_eq⟩ := real_eigenvalue_of_map_mulVec_one hB hBe_eq
  have hlam_eq : lam = ((1 - t * r : ℝ) : ℂ) := by
    have h1 : 1 - lam = (t : ℂ) * (r : ℂ) := by
      have := (div_eq_iff htC).mp hr_eq; rw [mul_comm] at this; exact this
    push_cast; linear_combination -h1
  have hrad_pos : 0 < B.realSpectralRadius :=
    realSpectralRadius_pos_of_posSemidef_of_mulVec_one_ne_zero hB hBe
  have htr_lt : t * r < 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr_le ht0.le) ((lt_div_iff₀ hrad_pos).mp ht2)
  have htr_nn : 0 ≤ t * r := mul_nonneg ht0.le hr_nn
  rw [hlam_eq, Complex.norm_real, Real.norm_eq_abs] at hge
  have hr0 : r = 0 := by
    rcases le_abs.mp hge with h1 | h2
    · have : t * r ≤ 0 := by linarith
      nlinarith
    · linarith
  rw [hr_eq, hr0, Complex.ofReal_zero, zero_smul] at hBe_eq
  exact hBe (mulVec_one_eq_zero_of_map hBe_eq)

private lemma isSchurStable_opR_of_doublyStochastic [Nonempty ι]
    {W B : Matrix ι ι ℝ} (hDS : W ∈ doublyStochastic ℝ ι)
    (hIrr1 : (Wᵀ * W).IsIrreducible) (hB : B.PosSemidef) (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0)
    {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    (opR W B t).IsSchurStable := by
  rw [isSchurStable_iff_forall_mem_spectrum]
  intro lam hlam
  by_contra hge
  push Not at hge
  obtain ⟨v, hv0, hv_eig⟩ := exists_mulVec_eq_smul_of_mem_spectrum hlam
  rw [← opRC_ofReal] at hv_eig
  let M₁ : Matrix ι ι ℂ := 1 + (t : ℂ) • B.map Complex.ofRealHom
  have hM₁_unit : IsUnit M₁ := by
    rw [show M₁ = (1 + t • B).map Complex.ofRealHom from (one_add_smul_map_ofRealHom B t).symm]
    exact (isUnit_one_add_smul_of_posSemidef hB ht0).map (RingHom.mapMatrix Complex.ofRealHom)
  have hM₁_det : IsUnit M₁.det := (Matrix.isUnit_iff_isUnit_det _).mp hM₁_unit
  have hmul_M₁ : M₁ *ᵥ (opRC W B t *ᵥ v) = M₁ *ᵥ (lam • v) := congrArg (M₁ *ᵥ ·) hv_eig
  have hprod : M₁ * opRC W B t =
      (1 - t • B).map Complex.ofRealHom * W.map Complex.ofRealHom +
        (t : ℂ) • B.map Complex.ofRealHom := by
    rw [opRC_def, mul_add, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hM₁_det,
      Matrix.one_mul, one_sub_smul_map_ofRealHom]
    ext i j; simp [M₁, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, two_smul]; ring
  have hrhs_mat : lam • M₁ = cMatrix B lam t + (t : ℂ) • B.map Complex.ofRealHom := by
    ext i j; simp [M₁, cMatrix_def, Algebra.algebraMap_eq_smul_one]; ring
  have hCv_eq : (1 - t • B).map Complex.ofRealHom *ᵥ (W.map Complex.ofRealHom *ᵥ v) =
      cMatrix B lam t *ᵥ v := by
    conv_lhs at hmul_M₁ =>
      rw [Matrix.mulVec_mulVec, hprod, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.smul_mulVec]
    conv_rhs at hmul_M₁ =>
      rw [Matrix.mulVec_smul, ← Matrix.smul_mulVec, hrhs_mat, Matrix.add_mulVec,
        Matrix.smul_mulVec]
    ext i
    exact add_right_cancel (by simpa only [Pi.add_apply] using congrFun hmul_M₁ i)
  have hv_repr : v = (cMatrix B lam t)⁻¹ *ᵥ
      ((1 - t • B).map Complex.ofRealHom *ᵥ (W.map Complex.ofRealHom *ᵥ v)) := by
    have hC_det : IsUnit (cMatrix B lam t).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_cMatrix hB hge ht0)
    rw [hCv_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC_det, Matrix.one_mulVec]
  let vE : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hact : vE = toEuclideanCLM (𝕜 := ℂ) (cMatrix B lam t)⁻¹
      (toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom)
        (toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) vE)) :=
    WithLp.ofLp_injective 2 (by simpa [vE, Matrix.ofLp_toEuclideanCLM] using hv_repr)
  have hnorm_eq : ‖toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) vE‖ = ‖vE‖ := by
    refine le_antisymm (norm_toEuclideanCLM_le_of_mem_doublyStochastic hDS vE) ?_
    calc ‖vE‖ = ‖toEuclideanCLM (𝕜 := ℂ) (cMatrix B lam t)⁻¹
            (toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom)
              (toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) vE))‖ := by rw [← hact]
      _ ≤ ‖toEuclideanCLM (𝕜 := ℂ) ((1 - t • B).map Complex.ofRealHom)
            (toEuclideanCLM (𝕜 := ℂ) (W.map Complex.ofRealHom) vE)‖ :=
          norm_toEuclideanCLM_cMatrix_inv_le hB hge ht0 _
      _ ≤ _ := norm_toEuclideanCLM_one_sub_smul_le hB ht0 ht2 _
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_norm_toEuclideanCLM_eq hDS hIrr1 hnorm_eq
  have hv_eq : v = c • (1 : ι → ℂ) := hc
  rw [hv_eq] at hCv_eq hv0
  have hc0 : c ≠ 0 := fun h0 ↦ hv0 (by simp [h0])
  have hWe : W.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) = 1 :=
    map_ofRealHom_mulVec_one (mulVec_one_of_mem_doublyStochastic hDS)
  have h1_eq : (1 - t • B).map Complex.ofRealHom *ᵥ (1 : ι → ℂ) =
      cMatrix B lam t *ᵥ (1 : ι → ℂ) :=
    eq_of_mulVec_smul hc0 (by simpa [Matrix.mulVec_smul, hWe] using hCv_eq)
  have hlam0 : lam ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hge)
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hBe_eq : B.map Complex.ofRealHom *ᵥ (1 : ι → ℂ) =
      ((1 - lam) / ((t : ℂ) * lam)) • (1 : ι → ℂ) := by
    rw [one_sub_smul_map_ofRealHom, cMatrix_def, Algebra.algebraMap_eq_smul_one] at h1_eq
    ext i
    have hi := congrFun h1_eq i
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at hi ⊢
    exact (eq_div_iff (mul_ne_zero htC hlam0)).mpr (by linear_combination -hi)
  obtain ⟨r, hr_nn, _, hr_eq⟩ := real_eigenvalue_of_map_mulVec_one hB hBe_eq
  have hden_pos : 0 < 1 + t * r := by nlinarith
  have hlam_eq : lam = (((1 + t * r)⁻¹ : ℝ) : ℂ) := by
    have h1 : 1 - lam = (r : ℂ) * ((t : ℂ) * lam) := (div_eq_iff (mul_ne_zero htC hlam0)).mp hr_eq
    have hprod : ((1 + t * r : ℝ) : ℂ) * lam = 1 := by push_cast; linear_combination -h1
    rw [Complex.ofReal_inv]; exact eq_inv_of_mul_eq_one_right hprod
  rw [hlam_eq, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hden_pos).le] at hge
  have h1r : 1 + t * r ≤ 1 := (one_le_inv₀ hden_pos).mp hge
  have hr0 : r = 0 := by nlinarith
  rw [hr_eq, hr0, Complex.ofReal_zero, zero_smul] at hBe_eq
  exact hBe (mulVec_one_eq_zero_of_map hBe_eq)

/-- If `W` is doubly stochastic with `Wᵀ * W` and `W * Wᵀ` irreducible, and `B` is positive
semidefinite with `B *ᵥ 1 ≠ 0`, then `0 < B.realSpectralRadius` and both `P(t)` and `R(t)`
are Schur stable for all `0 < t < 2 / B.realSpectralRadius`. -/
theorem schurStable_opP_and_opR_of_doublyStochastic
    {W B : Matrix ι ι ℝ} (hDS : W ∈ doublyStochastic ℝ ι)
    (hIrr1 : (Wᵀ * W).IsIrreducible) (hIrr2 : (W * Wᵀ).IsIrreducible)
    (hB : B.PosSemidef) (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0) :
    0 < B.realSpectralRadius ∧
      ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
        IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  have : Nonempty ι := nonempty_of_mulVec_one_ne_zero hBe
  exact ⟨realSpectralRadius_pos_of_posSemidef_of_mulVec_one_ne_zero hB hBe, fun t ht0 ht2 ↦
    ⟨isUnit_one_add_smul_of_posSemidef hB ht0,
      isSchurStable_opP_of_doublyStochastic hDS hIrr2 hB hBe ht0 ht2,
      isSchurStable_opR_of_doublyStochastic hDS hIrr1 hB hBe ht0 ht2⟩⟩

private lemma mem_doublyStochastic_of_isSymm_mem_rowStochastic {W : Matrix ι ι ℝ}
    (hSymm : W.IsSymm) (hStoch : W ∈ Matrix.rowStochastic ℝ ι) :
    W ∈ doublyStochastic ℝ ι := by
  obtain ⟨hnn, hWe⟩ := Matrix.mem_rowStochastic.mp hStoch
  exact mem_doublyStochastic.mpr
    ⟨hnn, hWe, by rw [← Matrix.mulVec_transpose, hSymm.eq]; exact hWe⟩

/-- If `W` is symmetric and row-stochastic and `B` is positive semidefinite, then `P(t)` has
Euclidean spectral operator norm at most `1` for all `0 < t < 2 / B.realSpectralRadius`. -/
theorem l2_opNorm_opP_le_one_of_isSymm_rowStochastic
    {W B : Matrix ι ι ℝ} (hSymm : W.IsSymm) (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB : B.PosSemidef) {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2 / B.realSpectralRadius) :
    ‖(opP W B t).map Complex.ofRealHom‖ ≤ 1 :=
  l2_opNorm_opP_le_one_of_mem_doublyStochastic
    (mem_doublyStochastic_of_isSymm_mem_rowStochastic hSymm hStoch) hB ht0 ht2

/-- If `W` is symmetric, primitive, and row-stochastic, and `B` is positive semidefinite with
`B *ᵥ 1 ≠ 0`, then `0 < B.realSpectralRadius` and both `P(t)` and `R(t)` are Schur stable for
all `0 < t < 2 / B.realSpectralRadius`. -/
theorem schurStable_opP_and_opR_of_isSymm_isPrimitive
    {W B : Matrix ι ι ℝ} (hSymm : W.IsSymm) (hPrim : W.IsPrimitive)
    (hStoch : W ∈ Matrix.rowStochastic ℝ ι)
    (hB : B.PosSemidef) (hBe : B *ᵥ (1 : ι → ℝ) ≠ 0) :
    0 < B.realSpectralRadius ∧
      ∀ t : ℝ, 0 < t → t < 2 / B.realSpectralRadius →
        IsUnit (1 + t • B) ∧ (opP W B t).IsSchurStable ∧ (opR W B t).IsSchurStable := by
  have hSqIrr : (W ^ 2).IsIrreducible := by
    obtain ⟨hnn, k, hk, hpos⟩ := hPrim
    refine Matrix.IsPrimitive.isIrreducible ⟨fun i j ↦ ?_, k, hk, fun i j ↦ ?_⟩
    · rw [sq, Matrix.mul_apply]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hnn i m) (hnn m j)
    · rw [← pow_mul]
      exact Matrix.pow_apply_pos_of_le hnn hk hpos (by omega : k ≤ 2 * k) i j
  exact schurStable_opP_and_opR_of_doublyStochastic
    (mem_doublyStochastic_of_isSymm_mem_rowStochastic hSymm hStoch)
    (by rwa [hSymm.eq, ← sq]) (by rwa [hSymm.eq, ← sq]) hB hBe

end SchurStability

end

end Papers.arxiv_2509_06715
