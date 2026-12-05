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

public import Mathlib.LinearAlgebra.Matrix.Block
public import Papers.arxiv_2503_03948.PerturbationAndFlattening
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Concrete $2 \times 2$ and $4 \times 4$ Models and Photonic Crystal Permittivity Symmetry

This module formalizes concrete atomic-limit examples in both the $\mathcal{K}^{(-,-,+)}$ and
physical $\mathcal{R}^{(-,-,+)}$ bases (with Pfaffian values $\pm 1$, spectral localizer
eigenvalues, and the missing square-root erratum in Example SI.7) together with the gyroelectric
photonic crystal permittivity tensor breaking individual $C_2$ and $\mathcal{T}$ symmetries while
preserving combined $C_2\mathcal{T}$ layer-swap symmetry from Lee, Wong, Vaidya, Loring, and
Cerjan, *Classification of Fragile Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Example SI.7 (`ex:opo_sites_math_picture`, L770–L804): `exSI7X`, `exSI7Y`, `exSI7H`,
  `exSI7_isConjSymmetricTriple`, `exSI7_commute`, `blockPauliEquiv1`,
  `exSI7_spectralLocalizerOrigin_reindex`, `exSI7_pfaffianK`, `exSI7_pfaffianK_sq`,
  `exSI7_spectralLocalizerOrigin_sq`, `exSI7_isUnit_iff`, `exSI7_eigenvalue_sq`,
  `exSI7_eigenvalue_mem_pm_sqrt`, `exSI7_counterexample_unrooted_spectrum` (documenting the
  missing square root in L803), and `exSI7_eigenvalues₀_multiplicity_two`.
* Example SI.8 (L807–L826): `exSI8H`, `exSI8_isConjSymmetricTriple`,
  `exSI8_spectralLocalizerOrigin_reindex`, `exSI8_pfaffianK`, `exSI8_pfaffianK_sq`,
  `exSI8_isUnit_iff`, `exSI8_eigenvalue_mem`, `exSI8_exists_eigenvalue_eq`.
* Example SI.11 (`ex:opo_sites_physics_picture`, L1003–L1016): `exSI11X`, `exSI11Y`, `exSI11H`,
  `exSI11_isC2TSymmetricTriple`, `exSI11_conj_basisChangeW`, `exSI11_pfaffianR`,
  `exSI11_fragileIndex_eq_one`.
* Example SI.12 (L1018–L1051): `exSI12H`, `exSI12_isC2TSymmetricTriple`,
  `exSI12_conj_basisChangeW`, `exSI12_pfaffianR`, `exSI12_fragileIndex`,
  `exSI12_fragileIndex_eq_neg_one`.
* Main text Fig. 3(a) (L357) & Section SIV Fig. S3(c) (L1368): `phcPermittivity1`,
  `phcPermittivity1_isHermitian`, `phcPermittivity1_map_star_ne`, `phcC2TPermittivity`,
  `phcC2TPermittivity_isHermitian`, `phcC2TPermittivity_c2_broken`,
  `phcC2TPermittivity_c2t_invariant`, `phcC2TPermittivity_fromBlocks_c2t_invariant`,
  `phcUnitCellPermittivity`, `phcUnitCellPermittivity_def`, `phcUnitCellPermittivity_apply`,
  `phcUnitCellPermittivity_isHermitian`, `phcUnitCellPermittivity_c2t_invariant`,
  `phcUnitCellPermittivity_upperRod`, `phcUnitCellPermittivity_lowerRod`,
  `phcUnitCellPermittivity_t_broken`, `phcUnitCellPermittivity_c2_broken`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix

public section

/-! ### Example SI.7: Two opposite sites in the $\mathcal{K}^{(-,-,+)}$-basis -/

/-- Position operator $X = \begin{bmatrix} 0 & -i\alpha \\ i\alpha & 0 \end{bmatrix}$ in the
$\mathcal{K}^{(-,-,+)}$-basis. -/
def exSI7X (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * (α : ℂ); Complex.I * (α : ℂ), 0]

/-- Position operator $Y = \begin{bmatrix} 0 & -i\beta \\ i\beta & 0 \end{bmatrix}$ in the
$\mathcal{K}^{(-,-,+)}$-basis. -/
def exSI7Y (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I * (β : ℂ); Complex.I * (β : ℂ), 0]

/-- Scalar Hamiltonian $H = \begin{bmatrix} \gamma & 0 \\ 0 & \gamma \end{bmatrix}$ in the
$\mathcal{K}^{(-,-,+)}$-basis. -/
def exSI7H (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(γ : ℂ), 0; 0, (γ : ℂ)]

/-- The triple `(exSI7X α, exSI7Y β, exSI7H γ)` is $\mathcal{K}^{(-,-,+)}$-symmetric. -/
theorem exSI7_isConjSymmetricTriple (α β γ : ℝ) :
    IsConjSymmetricTriple (exSI7X α) (exSI7Y β) (exSI7H γ) := by
  rw [isConjSymmetricTriple_iff_real_imag]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7Y]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7H]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [exSI7X]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [exSI7Y]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [exSI7H]

/-- The operators `exSI7X α`, `exSI7Y β`, and `exSI7H γ` pairwise commute. -/
theorem exSI7_commute (α β γ : ℝ) :
    Commute (exSI7X α) (exSI7Y β) ∧ Commute (exSI7H γ) (exSI7X α) ∧
      Commute (exSI7H γ) (exSI7Y β) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [exSI7X, exSI7Y, exSI7H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Explicit block-Pauli index equivalence `(Fin 2 × Fin 2) ≃ Fin 4` matching the
$2 \times 2$ Pauli block layout $\begin{bmatrix} Y & X - i H \\ X + i H & -Y \end{bmatrix}$. -/
def blockPauliEquiv1 : Fin 2 × Fin 2 ≃ Fin 4 :=
  (Equiv.prodComm (Fin 2) (Fin 2)).trans finProdFinEquiv

private lemma blockPauliEquiv1_symm_zero : blockPauliEquiv1.symm 0 = (0, 0) := by decide
private lemma blockPauliEquiv1_symm_one : blockPauliEquiv1.symm 1 = (1, 0) := by decide
private lemma blockPauliEquiv1_symm_two : blockPauliEquiv1.symm 2 = (0, 1) := by decide
private lemma blockPauliEquiv1_symm_three : blockPauliEquiv1.symm 3 = (1, 1) := by decide

/-- Explicit $4 \times 4$ block matrix form of $L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha,
\mathrm{exSI7Y}\,\beta, \mathrm{exSI7H}\,\gamma)$. -/
theorem exSI7_spectralLocalizerOrigin_reindex (α β γ : ℝ) :
    (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).reindex
        blockPauliEquiv1 blockPauliEquiv1 =
      !![0, -Complex.I * (β : ℂ), -Complex.I * (γ : ℂ), -Complex.I * (α : ℂ);
        Complex.I * (β : ℂ), 0, Complex.I * (α : ℂ), -Complex.I * (γ : ℂ);
        Complex.I * (γ : ℂ), -Complex.I * (α : ℂ), 0, Complex.I * (β : ℂ);
        Complex.I * (α : ℂ), Complex.I * (γ : ℂ), -Complex.I * (β : ℂ), 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralLocalizerOrigin_eq, blockPauliEquiv1_symm_zero, blockPauliEquiv1_symm_one,
      blockPauliEquiv1_symm_two, blockPauliEquiv1_symm_three, exSI7X, exSI7Y, exSI7H,
      sigmaX_eq, sigmaY_eq, sigmaZ_eq, Matrix.kroneckerMap_apply] <;>
    ring

private lemma pauliBlockEquiv_one_eq_blockPauliEquiv1 :
    pauliBlockEquiv 1 = blockPauliEquiv1 := by
  rw [pauliBlockEquiv_def 1]; rfl

private lemma pfaffian_pauliBlockEquiv1_eq
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {hM : M.IsAlternating} :
    (hM.reindex (pauliBlockEquiv 1)).pfaffian =
      Matrix.IsAlternating.pfaffian (m := 2)
        (M := (Matrix.reindex blockPauliEquiv1 blockPauliEquiv1 M :
          Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ))
        (hM.reindex blockPauliEquiv1) :=
  Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by
    simp [Matrix.reindex_apply, pauliBlockEquiv_one_eq_blockPauliEquiv1]

/-- The Pfaffian of $L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha, \mathrm{exSI7Y}\,\beta,
\mathrm{exSI7H}\,\gamma)$ equals $\alpha^2 + \beta^2 + \gamma^2$. -/
theorem exSI7_pfaffianK (α β γ : ℝ)
    (hX : (exSI7X α)ᵀ = -exSI7X α) (hY : (exSI7Y β)ᵀ = -exSI7Y β)
    (hH : (exSI7H γ)ᵀ = exSI7H γ) :
    pfaffianK (m := 1) (exSI7X α) (exSI7Y β) (exSI7H γ) hX hY hH =
      ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ) := by
  rw [pfaffianK_def (m := 1),
    pfaffian_pauliBlockEquiv1_eq
      (hM := spectralLocalizerScaled_isAlternating_at_origin 1 0 hX hY hH),
    Matrix.IsAlternating.pfaffian_two]
  have hentry : ∀ i j : Fin 4,
      (Matrix.reindex blockPauliEquiv1 blockPauliEquiv1
        (spectralLocalizerScaled 1 0 0 0 (exSI7X α) (exSI7Y β) (exSI7H γ))) i j =
      ((spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).reindex
        blockPauliEquiv1 blockPauliEquiv1) i j := by
    intro i j; simp [spectralLocalizerOrigin_eq, spectralLocalizerScaled_def]
  rw [hentry 0 1, hentry 2 3, hentry 0 2, hentry 1 3, hentry 0 3, hentry 1 2,
    exSI7_spectralLocalizerOrigin_reindex]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue]
  push_cast
  linear_combination (-((β : ℂ) ^ 2 + (γ : ℂ) ^ 2 + (α : ℂ) ^ 2)) * Complex.I_sq

/-- The squared Pfaffian of $L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha, \mathrm{exSI7Y}\,\beta,
\mathrm{exSI7H}\,\gamma)$ equals $(\alpha^2 + \beta^2 + \gamma^2)^2$. -/
theorem exSI7_pfaffianK_sq (α β γ : ℝ)
    (hX : (exSI7X α)ᵀ = -exSI7X α) (hY : (exSI7Y β)ᵀ = -exSI7Y β)
    (hH : (exSI7H γ)ᵀ = exSI7H γ) :
    (pfaffianK (m := 1) (exSI7X α) (exSI7Y β) (exSI7H γ) hX hY hH) ^ 2 =
      ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ) ^ 2 := by
  rw [exSI7_pfaffianK]

private lemma kronecker_neg_right_ex {l m : Type*} (A : Matrix l l ℂ) (B : Matrix m m ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp [Matrix.kroneckerMap_apply]

/-- The square of the spectral localizer in this two-site model equals
$(\alpha^2 + \beta^2 + \gamma^2) I$. -/
theorem exSI7_spectralLocalizerOrigin_sq (α β γ : ℝ) :
    (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)) ^ 2 =
      ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ) • 1 := by
  have hXeq : exSI7X α = (α : ℂ) • sigmaY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7X, sigmaY_eq] <;> ring
  have hYeq : exSI7Y β = (β : ℂ) • sigmaY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7Y, sigmaY_eq] <;> ring
  have hHeq : exSI7H γ = (γ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7H]
  have hZX : sigmaZ * sigmaX = -(sigmaX * sigmaZ) :=
    eq_neg_of_add_eq_zero_left sigmaZ_mul_sigmaX_add
  have hYX : sigmaY * sigmaX = -(sigmaX * sigmaY) :=
    eq_neg_of_add_eq_zero_right sigmaX_mul_sigmaY_add
  have hYZ : sigmaY * sigmaZ = -(sigmaZ * sigmaY) :=
    eq_neg_of_add_eq_zero_left sigmaY_mul_sigmaZ_add
  rw [sq, spectralLocalizerOrigin_eq, hXeq, hYeq, hHeq]
  simp only [Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul,
    Matrix.smul_mul, Matrix.mul_smul, sigmaX_mul_self, sigmaY_mul_self, sigmaZ_mul_self,
    Matrix.one_mul, Matrix.mul_one, hZX, hYX, hYZ, kronecker_neg_right_ex, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, smul_neg, ← sub_eq_add_neg, smul_add, smul_sub, smul_smul]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [sigmaX_eq, sigmaY_eq, sigmaZ_eq, Matrix.kroneckerMap_apply] <;>
    ring

/-- The spectral localizer of `(exSI7X α, exSI7Y β, exSI7H γ)` is invertible if and only if
at least one of $\alpha, \beta, \gamma$ is nonzero. -/
theorem exSI7_isUnit_iff (α β γ : ℝ) :
    IsUnit (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)) ↔
      α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
  obtain ⟨_, _, _, hX, hY, hH⟩ :=
    (isConjSymmetricTriple_iff _ _ _).mp (exSI7_isConjSymmetricTriple α β γ)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← pfaffianK_sq_eq_det (m := 1) (exSI7X α) (exSI7Y β) (exSI7H γ) hX hY hH,
    exSI7_pfaffianK_sq α β γ hX hY hH]
  norm_cast
  rw [← not_and_or, ← not_and_or, not_iff_not, sq_eq_zero_iff]
  constructor
  · intro h
    have hα : α ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
    have hβ : β ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
    have hγ : γ ^ 2 = 0 := by nlinarith [sq_nonneg α, sq_nonneg β, sq_nonneg γ]
    exact ⟨sq_eq_zero_iff.mp hα, sq_eq_zero_iff.mp hβ, sq_eq_zero_iff.mp hγ⟩
  · rintro ⟨rfl, rfl, rfl⟩; norm_num

/-- Every eigenvalue $\lambda$ of $L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha, \mathrm{exSI7Y}\,\beta,
\mathrm{exSI7H}\,\gamma)$ satisfies $\lambda^2 = \alpha^2 + \beta^2 + \gamma^2$. -/
theorem exSI7_eigenvalue_sq (α β γ : ℝ)
    (hHerm : (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).IsHermitian)
    (i : Fin (Fintype.card (Fin 2 × Fin 2))) :
    hHerm.eigenvalues₀ i ^ 2 = α ^ 2 + β ^ 2 + γ ^ 2 := by
  let L := spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
  have heig : hHerm.eigenvalues (e i) = hHerm.eigenvalues₀ i :=
    hHerm.eigenvalues_apply_equivOfCardEq i
  rw [← heig]
  have hmem : (hHerm.eigenvalues (e i) : ℂ) ∈ spectrum ℂ L := by
    have hreal : hHerm.eigenvalues (e i) ∈ spectrum ℝ L :=
      hHerm.eigenvalues_mem_spectrum_real (e i)
    rw [spectrum.mem_iff] at hreal ⊢
    intro hunit; apply hreal
    simpa [Algebra.algebraMap_eq_smul_one] using hunit
  let p : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ)
  have haeval_L : Polynomial.aeval L p = 0 := by
    dsimp only [p]
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one]
    dsimp only [L]
    rw [exSI7_spectralLocalizerOrigin_sq, sub_self]
  have hmem_p :
      Polynomial.aeval (hHerm.eigenvalues (e i) : ℂ) p ∈ spectrum ℂ (Polynomial.aeval L p) :=
    spectrum.subset_polynomial_aeval L p (Set.mem_image_of_mem _ hmem)
  rw [haeval_L] at hmem_p
  have hzero : Polynomial.aeval (hHerm.eigenvalues (e i) : ℂ) p = 0 := by
    rw [spectrum.mem_iff, sub_zero] at hmem_p
    by_contra hne
    exact hmem_p ((Ne.isUnit hne).map (algebraMap ℂ _))
  simp only [p, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at hzero
  change (hHerm.eigenvalues (e i) : ℂ) ^ 2 - ((α ^ 2 + β ^ 2 + γ ^ 2 : ℝ) : ℂ) = 0 at hzero
  rw [← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.ofReal_eq_zero, sub_eq_zero] at hzero
  exact hzero

/-- Every eigenvalue of $L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha, \mathrm{exSI7Y}\,\beta,
\mathrm{exSI7H}\,\gamma)$ lies in $\{\pm\sqrt{\alpha^2 + \beta^2 + \gamma^2}\}$. -/
theorem exSI7_eigenvalue_mem_pm_sqrt (α β γ : ℝ)
    (hHerm : (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).IsHermitian)
    (i : Fin (Fintype.card (Fin 2 × Fin 2))) :
    hHerm.eigenvalues₀ i = Real.sqrt (α ^ 2 + β ^ 2 + γ ^ 2) ∨
      hHerm.eigenvalues₀ i = -Real.sqrt (α ^ 2 + β ^ 2 + γ ^ 2) := by
  have hsq : hHerm.eigenvalues₀ i ^ 2 = Real.sqrt (α ^ 2 + β ^ 2 + γ ^ 2) ^ 2 := by
    rw [exSI7_eigenvalue_sq, Real.sq_sqrt (by positivity)]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

/-- Counterexample showing that at $(\alpha, \beta, \gamma) = (2, 0, 0)$, the eigenvalues of
$L_{(0,0,0)}(\mathrm{exSI7X}\,2, \mathrm{exSI7Y}\,0, \mathrm{exSI7H}\,0)$ are $\pm 2$, not
$\pm(\alpha^2 + \beta^2 + \gamma^2) = \pm 4$. -/
theorem exSI7_counterexample_unrooted_spectrum
    (hHerm : (spectralLocalizerOrigin (exSI7X 2) (exSI7Y 0) (exSI7H 0)).IsHermitian)
    (i : Fin (Fintype.card (Fin 2 × Fin 2))) :
    hHerm.eigenvalues₀ i ≠ (2 ^ 2 + 0 ^ 2 + 0 ^ 2 : ℝ) ∧
      hHerm.eigenvalues₀ i ≠ -(2 ^ 2 + 0 ^ 2 + 0 ^ 2 : ℝ) := by
  have hsq : hHerm.eigenvalues₀ i ^ 2 = 4 := by
    have := exSI7_eigenvalue_sq 2 0 0 hHerm i; linarith
  constructor <;> intro h <;> rw [h] at hsq <;> norm_num at hsq

/-- For $(\alpha, \beta, \gamma) \neq (0, 0, 0)$, the sorted eigenvalues of
$L_{(0,0,0)}(\mathrm{exSI7X}\,\alpha, \mathrm{exSI7Y}\,\beta, \mathrm{exSI7H}\,\gamma)$ equal
$(r, r, -r, -r)$ with $r = \sqrt{\alpha^2 + \beta^2 + \gamma^2} > 0$, so each of $\pm r$ has
multiplicity two. -/
theorem exSI7_eigenvalues₀_multiplicity_two (α β γ : ℝ) (hne : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)
    (hHerm : (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).IsHermitian) :
    let r := Real.sqrt (α ^ 2 + β ^ 2 + γ ^ 2)
    hHerm.eigenvalues₀ = ![r, r, -r, -r] := by
  intro r
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rcases hne with h | h | h <;> positivity)
  have htr0 : (spectralLocalizerOrigin (exSI7X α) (exSI7Y β) (exSI7H γ)).trace = 0 := by
    simp [Matrix.trace, Matrix.diag, spectralLocalizerOrigin_eq, exSI7X, exSI7Y, exSI7H,
      sigmaX_eq, sigmaY_eq, sigmaZ_eq, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
  let v : Fin 4 → ℝ := hHerm.eigenvalues₀
  have hsumC : (∑ i : Fin (Fintype.card (Fin 2 × Fin 2)), (hHerm.eigenvalues₀ i : ℂ)) = 0 := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
    have htr : (∑ idx : Fin 2 × Fin 2, (hHerm.eigenvalues idx : ℂ)) = 0 := by
      simpa [htr0] using hHerm.trace_eq_sum_eigenvalues.symm
    rw [Fintype.sum_equiv e _ (fun idx : Fin 2 × Fin 2 ↦ (hHerm.eigenvalues idx : ℂ))
      (fun i ↦ by rw [hHerm.eigenvalues_apply_equivOfCardEq i]), htr]
  have hsum : v 0 + v 1 + v 2 + v 3 = 0 := by
    have hre := congrArg Complex.re hsumC
    simp only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] at hre
    change (∑ x : Fin 4, v x) = 0 at hre
    rw [Fin.sum_univ_four] at hre
    linarith
  have hmem : ∀ i : Fin 4, v i = r ∨ v i = -r :=
    fun i ↦ exSI7_eigenvalue_mem_pm_sqrt α β γ hHerm i
  have hanti : Antitone v := hHerm.eigenvalues₀_antitone
  have h32 : v 3 ≤ v 2 := hanti (by decide)
  have h21 : v 2 ≤ v 1 := hanti (by decide)
  have h10 : v 1 ≤ v 0 := hanti (by decide)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;>
    rcases hmem 2 with h2 | h2 <;> rcases hmem 3 with h3 | h3
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · ext i; fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  all_goals (exfalso; linarith)

/-! ### Example SI.8: Diagonal Hamiltonian at the rotation center in the $\mathcal{K}$-basis -/

/-- Diagonal Hamiltonian $H = \mathrm{diag}(\gamma_1, \gamma_2)$ with $X = Y = 0$ in the
$\mathcal{K}^{(-,-,+)}$-basis. -/
def exSI8H (γ₁ γ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(γ₁ : ℂ), 0; 0, (γ₂ : ℂ)]

/-- The triple `(0, 0, exSI8H γ₁ γ₂)` is $\mathcal{K}^{(-,-,+)}$-symmetric. -/
theorem exSI8_isConjSymmetricTriple (γ₁ γ₂ : ℝ) :
    IsConjSymmetricTriple (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂) := by
  rw [isConjSymmetricTriple_iff_real_imag]
  refine ⟨by simp [Matrix.IsHermitian], by simp [Matrix.IsHermitian], ?_, by simp, by simp, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI8H]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [exSI8H]

/-- Explicit $4 \times 4$ block matrix form of
$L_{(0,0,0)}(0, 0, \mathrm{exSI8H}\,\gamma_1\,\gamma_2)$. -/
theorem exSI8_spectralLocalizerOrigin_reindex (γ₁ γ₂ : ℝ) :
    (spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)).reindex
        blockPauliEquiv1 blockPauliEquiv1 =
      !![0, 0, -Complex.I * (γ₁ : ℂ), 0;
        0, 0, 0, -Complex.I * (γ₂ : ℂ);
        Complex.I * (γ₁ : ℂ), 0, 0, 0;
        0, Complex.I * (γ₂ : ℂ), 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spectralLocalizerOrigin_eq, blockPauliEquiv1_symm_zero, blockPauliEquiv1_symm_one,
      blockPauliEquiv1_symm_two, blockPauliEquiv1_symm_three, exSI8H, sigmaX_eq, sigmaY_eq,
      sigmaZ_eq, Matrix.kroneckerMap_apply] <;>
    ring

/-- The Pfaffian of $L_{(0,0,0)}(0, 0, \mathrm{exSI8H}\,\gamma_1\,\gamma_2)$ equals
$\gamma_1 \gamma_2$. -/
theorem exSI8_pfaffianK (γ₁ γ₂ : ℝ)
    (h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = -(0 : Matrix (Fin 2) (Fin 2) ℂ))
    (hH : (exSI8H γ₁ γ₂)ᵀ = exSI8H γ₁ γ₂) :
    pfaffianK (m := 1) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂) h0 h0 hH =
      ((γ₁ * γ₂ : ℝ) : ℂ) := by
  rw [pfaffianK_def (m := 1),
    pfaffian_pauliBlockEquiv1_eq
      (hM := spectralLocalizerScaled_isAlternating_at_origin 1 0 h0 h0 hH),
    Matrix.IsAlternating.pfaffian_two]
  have hentry : ∀ i j : Fin 4,
      (Matrix.reindex blockPauliEquiv1 blockPauliEquiv1
        (spectralLocalizerScaled 1 0 0 0 0 0 (exSI8H γ₁ γ₂))) i j =
      ((spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)).reindex
        blockPauliEquiv1 blockPauliEquiv1) i j := by
    intro i j; simp [spectralLocalizerOrigin_eq, spectralLocalizerScaled_def]
  rw [hentry 0 1, hentry 2 3, hentry 0 2, hentry 1 3, hentry 0 3, hentry 1 2,
    exSI8_spectralLocalizerOrigin_reindex]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue]
  push_cast
  linear_combination (-(γ₁ : ℂ) * (γ₂ : ℂ)) * Complex.I_sq

/-- The squared Pfaffian of $L_{(0,0,0)}(0, 0, \mathrm{exSI8H}\,\gamma_1\,\gamma_2)$ equals
$(\gamma_1 \gamma_2)^2$. -/
theorem exSI8_pfaffianK_sq (γ₁ γ₂ : ℝ)
    (h0 : (0 : Matrix (Fin 2) (Fin 2) ℂ)ᵀ = -(0 : Matrix (Fin 2) (Fin 2) ℂ))
    (hH : (exSI8H γ₁ γ₂)ᵀ = exSI8H γ₁ γ₂) :
    (pfaffianK (m := 1) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂) h0 h0 hH) ^ 2 =
      ((γ₁ * γ₂ : ℝ) : ℂ) ^ 2 := by
  rw [exSI8_pfaffianK]

/-- The spectral localizer of `(0, 0, exSI8H γ₁ γ₂)` is invertible if and only if both
$\gamma_1$ and $\gamma_2$ are nonzero. -/
theorem exSI8_isUnit_iff (γ₁ γ₂ : ℝ) :
    IsUnit (spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)) ↔
      γ₁ ≠ 0 ∧ γ₂ ≠ 0 := by
  obtain ⟨_, _, _, h0, _, hH⟩ :=
    (isConjSymmetricTriple_iff _ _ _).mp (exSI8_isConjSymmetricTriple γ₁ γ₂)
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    ← pfaffianK_sq_eq_det (m := 1) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂) h0 h0 hH,
    exSI8_pfaffianK_sq γ₁ γ₂ h0 hH]
  norm_cast
  rw [← not_or, not_iff_not, sq_eq_zero_iff, mul_eq_zero]

private lemma exSI8_charpoly_eq (γ₁ γ₂ : ℝ) :
    (spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)).charpoly =
      (Polynomial.X - Polynomial.C (γ₁ : ℂ)) * (Polynomial.X + Polynomial.C (γ₁ : ℂ)) *
        (Polynomial.X - Polynomial.C (γ₂ : ℂ)) * (Polynomial.X + Polynomial.C (γ₂ : ℂ)) := by
  rw [← Matrix.charpoly_reindex blockPauliEquiv1, exSI8_spectralLocalizerOrigin_reindex]
  let p : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
    finSumFinEquiv.trans (Equiv.swap (1 : Fin 4) 2)
  rw [← Matrix.charpoly_reindex p.symm]
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, -Complex.I * (γ₁ : ℂ); Complex.I * (γ₁ : ℂ), 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ :=
    !![0, -Complex.I * (γ₂ : ℂ); Complex.I * (γ₂ : ℂ), 0]
  have hblocks :
      (!![0, 0, -Complex.I * (γ₁ : ℂ), 0;
          0, 0, 0, -Complex.I * (γ₂ : ℂ);
          Complex.I * (γ₁ : ℂ), 0, 0, 0;
          0, Complex.I * (γ₂ : ℂ), 0, 0]).reindex p.symm p.symm =
        Matrix.fromBlocks A 0 0 B := by
    have h_inl0 : (finSumFinEquiv (m := 2) (n := 2)) (Sum.inl 0) = 0 := by decide
    have h_inl1 : (finSumFinEquiv (m := 2) (n := 2)) (Sum.inl 1) = 1 := by decide
    have h_inr0 : (finSumFinEquiv (m := 2) (n := 2)) (Sum.inr 0) = 2 := by decide
    have h_inr1 : (finSumFinEquiv (m := 2) (n := 2)) (Sum.inr 1) = 3 := by decide
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [p, A, B, Equiv.swap_apply_def, h_inl0, h_inl1, h_inr0, h_inr1]
  rw [hblocks, Matrix.charpoly_fromBlocks_zero₁₂]
  have hdet2 : ∀ r : ℝ,
      (!![0, -Complex.I * (r : ℂ); Complex.I * (r : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ).charpoly =
        (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X + Polynomial.C (r : ℂ)) := by
    intro r
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ (0 : Fin 2) 1 (by decide),
      Matrix.charmatrix_apply_ne _ (1 : Fin 2) 0 (by decide),
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      map_zero, map_neg, map_mul, sub_zero]
    have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
      rw [sq, ← map_mul, Complex.I_mul_I, map_neg, map_one]
    linear_combination (Polynomial.C (r : ℂ) ^ 2) * hI2
  dsimp only [A, B]
  rw [hdet2 γ₁, hdet2 γ₂, ← mul_assoc]

/-- Every eigenvalue of $L_{(0,0,0)}(0, 0, \mathrm{exSI8H}\,\gamma_1\,\gamma_2)$ belongs to
$\{\pm \gamma_1, \pm \gamma_2\}$. -/
theorem exSI8_eigenvalue_mem (γ₁ γ₂ : ℝ)
    (hHerm :
      (spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)).IsHermitian)
    (i : Fin (Fintype.card (Fin 2 × Fin 2))) :
    hHerm.eigenvalues₀ i = γ₁ ∨ hHerm.eigenvalues₀ i = -γ₁ ∨
      hHerm.eigenvalues₀ i = γ₂ ∨ hHerm.eigenvalues₀ i = -γ₂ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
  have heig : hHerm.eigenvalues (e i) = hHerm.eigenvalues₀ i :=
    hHerm.eigenvalues_apply_equivOfCardEq i
  have hcp := hHerm.charpoly_eq.symm.trans (exSI8_charpoly_eq γ₁ γ₂)
  have heval := congrArg (Polynomial.eval (hHerm.eigenvalues (e i) : ℂ)) hcp
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul] at heval
  rw [Finset.prod_eq_zero (Finset.mem_univ (e i)) (sub_self _), eq_comm,
    mul_eq_zero, mul_eq_zero, mul_eq_zero] at heval
  rw [← heig]
  rcases heval with ((h | h) | h) | h
  · left; exact Complex.ofReal_injective (sub_eq_zero.mp h)
  · right; left
    exact Complex.ofReal_injective
      ((eq_neg_of_add_eq_zero_left h).trans (Complex.ofReal_neg γ₁).symm)
  · right; right; left; exact Complex.ofReal_injective (sub_eq_zero.mp h)
  · right; right; right
    exact Complex.ofReal_injective
      ((eq_neg_of_add_eq_zero_left h).trans (Complex.ofReal_neg γ₂).symm)

/-- Each of $\gamma_1, -\gamma_1, \gamma_2, -\gamma_2$ occurs as an eigenvalue of
$L_{(0,0,0)}(0, 0, \mathrm{exSI8H}\,\gamma_1\,\gamma_2)$. -/
theorem exSI8_exists_eigenvalue_eq (γ₁ γ₂ : ℝ)
    (hHerm :
      (spectralLocalizerOrigin (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI8H γ₁ γ₂)).IsHermitian) :
    (∃ i, hHerm.eigenvalues₀ i = γ₁) ∧ (∃ i, hHerm.eigenvalues₀ i = -γ₁) ∧
      (∃ i, hHerm.eigenvalues₀ i = γ₂) ∧ (∃ i, hHerm.eigenvalues₀ i = -γ₂) := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2 × Fin 2)))
  have hcp := hHerm.charpoly_eq.symm.trans (exSI8_charpoly_eq γ₁ γ₂)
  have hroot : ∀ r : ℝ,
      ((r : ℂ) - (γ₁ : ℂ)) * ((r : ℂ) + (γ₁ : ℂ)) *
        ((r : ℂ) - (γ₂ : ℂ)) * ((r : ℂ) + (γ₂ : ℂ)) = 0 →
      ∃ i, hHerm.eigenvalues₀ i = r := by
    intro r hr
    have heval := congrArg (Polynomial.eval (r : ℂ)) hcp
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul, hr, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and] at heval
    obtain ⟨j, hj⟩ := heval
    refine ⟨e.symm j, ?_⟩
    have heig : hHerm.eigenvalues (e (e.symm j)) = hHerm.eigenvalues₀ (e.symm j) :=
      hHerm.eigenvalues_apply_equivOfCardEq (e.symm j)
    rw [Equiv.apply_symm_apply] at heig
    rw [← heig]
    exact Complex.ofReal_injective (sub_eq_zero.mp hj).symm
  refine ⟨hroot γ₁ (by ring), hroot (-γ₁) (by push_cast; ring),
    hroot γ₂ (by ring), hroot (-γ₂) (by push_cast; ring)⟩

/-! ### Examples SI.11 and SI.12: Physical atomic limits with $\zeta_E = \pm 1$ -/

/-- Physical position operator $X = \begin{bmatrix} -\alpha & 0 \\ 0 & \alpha \end{bmatrix}$
for two $C_2$-swapped sites at $(\pm\alpha, \pm\beta)$. -/
def exSI11X (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(α : ℂ), 0; 0, (α : ℂ)]

/-- Physical position operator $Y = \begin{bmatrix} -\beta & 0 \\ 0 & \beta \end{bmatrix}$
for two $C_2$-swapped sites at $(\pm\alpha, \pm\beta)$. -/
def exSI11Y (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-(β : ℂ), 0; 0, (β : ℂ)]

/-- Scalar onsite Hamiltonian $H = \begin{bmatrix} \gamma & 0 \\ 0 & \gamma \end{bmatrix}$
for two $C_2$-swapped sites. -/
def exSI11H (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(γ : ℂ), 0; 0, (γ : ℂ)]

/-- The physical two-site swapped triple `(exSI11X α, exSI11Y β, exSI11H γ)` is
$C_2\mathcal{T}$-symmetric with respect to $C_2 = \sigma_x$. -/
theorem exSI11_isC2TSymmetricTriple (α β γ : ℝ) :
    IsC2TSymmetricTriple sigmaX (exSI11X α) (exSI11Y β) (exSI11H γ) := by
  rw [isC2TSymmetricTriple_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI11X]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI11Y]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI11H]
  · ext i j
    have h := congrFun (congrFun (rhoInvolution_sigmaX_two_by_two (-(α : ℂ)) 0 0 (α : ℂ)) i) j
    fin_cases i <;> fin_cases j <;> simpa [exSI11X] using h
  · ext i j
    have h := congrFun (congrFun (rhoInvolution_sigmaX_two_by_two (-(β : ℂ)) 0 0 (β : ℂ)) i) j
    fin_cases i <;> fin_cases j <;> simpa [exSI11Y] using h
  · ext i j
    have h := congrFun (congrFun (rhoInvolution_sigmaX_two_by_two (γ : ℂ) 0 0 (γ : ℂ)) i) j
    fin_cases i <;> fin_cases j <;> simpa [exSI11H] using h

private lemma basisChangeW_sigmaX_conj_diag_neg (r : ℝ) :
    basisChangeW sigmaX * !![-(r : ℂ), 0; 0, (r : ℂ)] * (basisChangeW sigmaX)ᴴ =
      !![0, -Complex.I * (r : ℂ); Complex.I * (r : ℂ), 0] := by
  rw [isRealInvolutiveUnitary_sigmaX.basisChangeW_conjTranspose, basisChangeW_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hscalar : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    push_cast
    rw [div_mul_div_comm, one_mul, ← sq, hsqrt]
  rw [hscalar]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sigmaX_eq, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

/-- Conjugating `(exSI11X α, exSI11Y β, exSI11H γ)` by $W = \frac{1}{\sqrt{2}}(\sigma_x + iI)$
produces `(exSI7X α, exSI7Y β, exSI7H γ)`. -/
theorem exSI11_conj_basisChangeW (α β γ : ℝ) :
    basisChangeW sigmaX * exSI11X α * (basisChangeW sigmaX)ᴴ = exSI7X α ∧
      basisChangeW sigmaX * exSI11Y β * (basisChangeW sigmaX)ᴴ = exSI7Y β ∧
      basisChangeW sigmaX * exSI11H γ * (basisChangeW sigmaX)ᴴ = exSI7H γ := by
  refine ⟨basisChangeW_sigmaX_conj_diag_neg α, basisChangeW_sigmaX_conj_diag_neg β, ?_⟩
  have hH : exSI11H γ = (γ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exSI11H]
  have hH7 : exSI7H γ = (γ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7H]
  rw [hH, hH7, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    isRealInvolutiveUnitary_sigmaX.basisChangeW_mul_conjTranspose]

/-- The Pfaffian in the physical basis for `(exSI11X α, exSI11Y β, exSI11H γ)` equals
$\alpha^2 + \beta^2 + (\gamma - E)^2$. -/
theorem exSI11_pfaffianR (α β γ E : ℝ)
    (hSymm : IsC2TSymmetricTriple sigmaX (exSI11X α) (exSI11Y β) (exSI11H γ)) :
    pfaffianR (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
        (exSI11X α) (exSI11Y β) (exSI11H γ) hSymm =
      ((α ^ 2 + β ^ 2 + (γ - E) ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hWX, hWY, hWH⟩ := exSI11_conj_basisChangeW α β γ
  have hWHE : basisChangeW sigmaX * exSI11H γ * (basisChangeW sigmaX)ᴴ - (E : ℂ) • 1 =
      exSI7H (γ - E) := by rw [hWH]; ext i j; fin_cases i <;> fin_cases j <;> simp [exSI7H]
  obtain ⟨_, _, _, h7X, h7Y, h7H⟩ :=
    (isConjSymmetricTriple_iff _ _ _).mp (exSI7_isConjSymmetricTriple α β (γ - E))
  rw [pfaffianR_eq_pfaffianK (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
    (exSI11X α) (exSI11Y β) (exSI11H γ) hSymm]
  have heq : pfaffianK (m := 1)
      (basisChangeW sigmaX * exSI11X α * (basisChangeW sigmaX)ᴴ)
      (basisChangeW sigmaX * exSI11Y β * (basisChangeW sigmaX)ᴴ)
      (basisChangeW sigmaX * exSI11H γ * (basisChangeW sigmaX)ᴴ - (E : ℂ) • 1)
      (by rw [hWX]; exact h7X) (by rw [hWY]; exact h7Y) (by rw [hWHE]; exact h7H) =
      pfaffianK (m := 1) (exSI7X α) (exSI7Y β) (exSI7H (γ - E)) h7X h7Y h7H := by
    rw [pfaffianK_def (m := 1), pfaffianK_def (m := 1)]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
    simp only [spectralLocalizerScaled_def]; rw [hWX, hWY, hWHE]; simp
  rw [heq, exSI7_pfaffianK α β (γ - E) h7X h7Y h7H]

/-- The fragile topological marker of `(exSI11X α, exSI11Y β, exSI11H γ)` equals $1$ whenever
$(\alpha, \beta, \gamma - E) \neq (0, 0, 0)$. -/
theorem exSI11_fragileIndex_eq_one (α β γ E : ℝ)
    (hSymm : IsC2TSymmetricTriple sigmaX (exSI11X α) (exSI11Y β) (exSI11H γ))
    (hne : α ≠ 0 ∨ β ≠ 0 ∨ E ≠ γ) :
    fragileIndex (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
      (exSI11X α) (exSI11Y β) (exSI11H γ) hSymm = 1 := by
  rw [fragileIndex_def (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
      (exSI11X α) (exSI11Y β) (exSI11H γ) hSymm, exSI11_pfaffianR α β γ E hSymm]
  have hpos : 0 < α ^ 2 + β ^ 2 + (γ - E) ^ 2 := by
    rcases hne with hα | hβ | hE
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hα)
        (sq_nonneg β)) (sq_nonneg _)
    · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg α)
        (sq_pos_of_ne_zero hβ)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hE.symm))
  rw [Complex.ofReal_re, realSignInt_of_pos hpos]

/-- Coupled two-site Hamiltonian $H = \begin{bmatrix} \alpha & -i\beta \\ i\beta & \alpha
\end{bmatrix}$ at the rotation center $X = Y = 0$ with $C_2 = \sigma_x$. -/
def exSI12H (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(α : ℂ), -Complex.I * (β : ℂ); Complex.I * (β : ℂ), (α : ℂ)]

/-- The triple `(0, 0, exSI12H α β)` is $C_2\mathcal{T}$-symmetric with respect to
$C_2 = \sigma_x$. -/
theorem exSI12_isC2TSymmetricTriple (α β : ℝ) :
    IsC2TSymmetricTriple sigmaX (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) := by
  rw [isC2TSymmetricTriple_iff]
  refine ⟨by simp [Matrix.IsHermitian], by simp [Matrix.IsHermitian], ?_, by simp, by simp, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [exSI12H]
  · ext i j
    have h := congrFun (congrFun (rhoInvolution_sigmaX_two_by_two (α : ℂ)
      (-Complex.I * (β : ℂ)) (Complex.I * (β : ℂ)) (α : ℂ)) i) j
    fin_cases i <;> fin_cases j <;> simpa [exSI12H] using h

/-- Conjugating `(0, 0, exSI12H α β)` by $W = \frac{1}{\sqrt{2}}(\sigma_x + iI)$ diagonalizes
the Hamiltonian to $\mathrm{diag}(\alpha + \beta, \alpha - \beta)$. -/
theorem exSI12_conj_basisChangeW (α β : ℝ) :
    basisChangeW sigmaX * (0 : Matrix (Fin 2) (Fin 2) ℂ) * (basisChangeW sigmaX)ᴴ = 0 ∧
      basisChangeW sigmaX * (exSI12H α β) * (basisChangeW sigmaX)ᴴ = exSI8H (α + β) (α - β) := by
  refine ⟨by simp, ?_⟩
  rw [isRealInvolutiveUnitary_sigmaX.basisChangeW_conjTranspose, basisChangeW_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hsqrt : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hscalar : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    push_cast; rw [div_mul_div_comm, one_mul, ← sq, hsqrt]
  rw [hscalar]
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exSI12H, exSI8H, sigmaX_eq, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> simp only [hI3, Complex.I_sq] <;> ring

/-- The Pfaffian in the physical basis for `(0, 0, exSI12H α β)` equals
$(\alpha + \beta - E)(\alpha - \beta - E)$. -/
theorem exSI12_pfaffianR (α β E : ℝ)
    (hSymm : IsC2TSymmetricTriple sigmaX (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β)) :
    pfaffianR (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) hSymm =
      (((α + β - E) * (α - β - E) : ℝ) : ℂ) := by
  obtain ⟨hW0, hWH⟩ := exSI12_conj_basisChangeW α β
  have hWHE : basisChangeW sigmaX * exSI12H α β * (basisChangeW sigmaX)ᴴ - (E : ℂ) • 1 =
      exSI8H (α + β - E) (α - β - E) := by
    rw [hWH]; ext i j; fin_cases i <;> fin_cases j <;> simp [exSI8H]
  obtain ⟨_, _, _, h0, _, h8H⟩ :=
    (isConjSymmetricTriple_iff _ _ _).mp (exSI8_isConjSymmetricTriple (α + β - E) (α - β - E))
  rw [pfaffianR_eq_pfaffianK (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
    (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) hSymm]
  have heq : pfaffianK (m := 1)
      (basisChangeW sigmaX * (0 : Matrix (Fin 2) (Fin 2) ℂ) * (basisChangeW sigmaX)ᴴ)
      (basisChangeW sigmaX * (0 : Matrix (Fin 2) (Fin 2) ℂ) * (basisChangeW sigmaX)ᴴ)
      (basisChangeW sigmaX * exSI12H α β * (basisChangeW sigmaX)ᴴ - (E : ℂ) • 1)
      (by rw [hW0]; exact h0) (by rw [hW0]; exact h0) (by rw [hWHE]; exact h8H) =
      pfaffianK (m := 1) (0 : Matrix (Fin 2) (Fin 2) ℂ) 0
        (exSI8H (α + β - E) (α - β - E)) h0 h0 h8H := by
    rw [pfaffianK_def (m := 1), pfaffianK_def (m := 1)]
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
    simp only [spectralLocalizerScaled_def]; rw [hW0, hWHE]; simp
  rw [heq, exSI8_pfaffianK (α + β - E) (α - β - E) h0 h8H]

/-- The fragile topological marker of `(0, 0, exSI12H α β)` equals
$\mathrm{sign}((\alpha + \beta - E)(\alpha - \beta - E))$ (Example SI.12). -/
theorem exSI12_fragileIndex (α β E : ℝ)
    (hSymm : IsC2TSymmetricTriple sigmaX (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β)) :
    fragileIndex (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
        (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) hSymm =
      realSignInt ((α + β - E) * (α - β - E)) := by
  rw [fragileIndex_def (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
      (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) hSymm, exSI12_pfaffianR α β E hSymm,
    Complex.ofReal_re]

/-- For $\alpha - \beta < E < \alpha + \beta$, the fragile topological marker of
`(0, 0, exSI12H α β)` equals $-1$, realizing the opposite atomic-limit $\mathbb{Z}_2$ phase
to `exSI11`. -/
theorem exSI12_fragileIndex_eq_neg_one (α β E : ℝ)
    (hSymm : IsC2TSymmetricTriple sigmaX (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β))
    (hlow : α - β < E) (hhigh : E < α + β) :
    fragileIndex (m := 1) sigmaX isRealInvolutiveUnitary_sigmaX E
      (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 (exSI12H α β) hSymm = -1 := by
  rw [exSI12_fragileIndex α β E hSymm,
    realSignInt_of_neg (mul_neg_of_pos_of_neg (by linarith) (by linarith))]

/-! ### Photonic crystal permittivity tensor and $C_2\mathcal{T}$ layer-swap symmetry -/

/-- Gyroelectric permittivity tensor $\epsilon_1 = \begin{bmatrix} 16 & 6i & 0 \\ -6i & 16 & 0 \\
0 & 0 & 16 \end{bmatrix}$ of the photonic crystal rods in Fig. 3(a) and Fig. S3(c). -/
def phcPermittivity1 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![16, 6 * Complex.I, 0; -6 * Complex.I, 16, 0; 0, 0, 16]

/-- The gyroelectric permittivity tensor $\epsilon_1$ is Hermitian. -/
theorem phcPermittivity1_isHermitian : phcPermittivity1.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [phcPermittivity1]

/-- Complex conjugation alters $\epsilon_1$ ($\overline{\epsilon_1} \neq \epsilon_1$), breaking
time-reversal symmetry $\mathcal{T}$ individually. -/
theorem phcPermittivity1_map_star_ne : phcPermittivity1.map star ≠ phcPermittivity1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [Matrix.map_apply, phcPermittivity1, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.star_def] at h01
  have him := congrArg Complex.im h01
  norm_num at him

/-- Two-rod block-diagonal permittivity tensor $\mathrm{diag}(\epsilon_1, \overline{\epsilon_1})$
for the $C_2\mathcal{T}$-symmetric photonic crystal unit cell (Fig. 3(a), Fig. S3(c)). -/
def phcC2TPermittivity : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
  !![(1 : ℂ), 0; 0, 0] ⊗ₖ phcPermittivity1 +
    !![(0 : ℂ), 0; 0, 1] ⊗ₖ phcPermittivity1.map star

/-- The two-rod permittivity tensor $\mathrm{diag}(\epsilon_1, \overline{\epsilon_1})$ is
Hermitian. -/
theorem phcC2TPermittivity_isHermitian : phcC2TPermittivity.IsHermitian := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  have h1 := congrArg star (congrFun (congrFun phcPermittivity1_isHermitian.eq i₂) j₂)
  simp only [Matrix.conjTranspose_apply, star_star] at h1
  fin_cases i₁ <;> fin_cases j₁ <;>
    simp [phcC2TPermittivity, Matrix.kroneckerMap_apply, h1]

/-- Pure $C_2$ rod swap ($\sigma_x \otimes I_3$ without complex conjugation) fails to preserve
$\mathrm{diag}(\epsilon_1, \overline{\epsilon_1})$, breaking $C_2$ symmetry individually. -/
theorem phcC2TPermittivity_c2_broken :
    (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        phcC2TPermittivity *
        (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) ≠
      phcC2TPermittivity := by
  intro h
  have h00_01 := congrFun (congrFun h (0, 0)) (0, 1)
  simp only [phcC2TPermittivity, sigmaX_eq, phcPermittivity1, Matrix.mul_apply,
    Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.map_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_three] at h00_01
  norm_num at h00_01
  have him := congrArg Complex.im h00_01
  norm_num at him

/-- Combined $C_2\mathcal{T}$ symmetry $(\sigma_x \otimes I_3)\overline{\mathcal{E}}(\sigma_x
\otimes I_3) = \mathcal{E}$ leaves the two-rod permittivity tensor
$\mathcal{E} = \mathrm{diag}(\epsilon_1, \overline{\epsilon_1})$ invariant. -/
theorem phcC2TPermittivity_c2t_invariant :
    (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        phcC2TPermittivity.map star *
        (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      phcC2TPermittivity := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [phcC2TPermittivity, sigmaX_eq, phcPermittivity1, Matrix.mul_apply,
      Matrix.add_apply, Matrix.kroneckerMap_apply, Matrix.map_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Fin.sum_univ_three]

/-- Block-matrix form of $C_2\mathcal{T}$ invariance for
$\mathrm{fromBlocks}(\epsilon_1, 0, 0, \overline{\epsilon_1})$ reindexed from
$\mathrm{Fin}\,3 \oplus \mathrm{Fin}\,3$ to $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$. -/
theorem phcC2TPermittivity_fromBlocks_c2t_invariant :
    let e : Fin 2 × Fin 3 ≃ Fin 3 ⊕ Fin 3 :=
      finProdFinEquiv.trans (finSumFinEquiv (m := 3) (n := 3)).symm
    let epsBlocks : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ :=
      (Matrix.fromBlocks phcPermittivity1 0 0 (phcPermittivity1.map star)).reindex e.symm e.symm
    (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        epsBlocks.map star *
        (sigmaX ⊗ₖ (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      epsBlocks := by
  intro e epsBlocks
  have heq : epsBlocks = phcC2TPermittivity := by
    have he_apply : ∀ a b, e (a, b) = if a = 0 then Sum.inl b else Sum.inr b := by
      intro a b; fin_cases a <;> fin_cases b <;> decide
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [epsBlocks, he_apply, phcC2TPermittivity, phcPermittivity1, Matrix.fromBlocks,
        Matrix.reindex_apply, Matrix.kroneckerMap_apply]
  rw [heq]
  exact phcC2TPermittivity_c2t_invariant

/-- Two-dimensional unit-cell permittivity tensor $\epsilon(x, y)$ of the photonic crystal in
Fig. 3(a) and Fig. S3(c): on $[-a/2, a/2]^2$, corner quarter-disks of radius $r$ take
$\epsilon_3 I_3$, the central $d \times d$ rod takes $\epsilon_1$ on $y > 0$,
$\overline{\epsilon_1}$ on $y < 0$, and $\frac{1}{2}(\epsilon_1 + \overline{\epsilon_1})$ on
the interface $y = 0$, and the background takes $\epsilon_2 I_3$ (with $\epsilon_3 I_3$ outside
$[-a/2, a/2]^2$). -/
noncomputable def phcUnitCellPermittivity (a d r : ℝ) (eps1 : Matrix (Fin 3) (Fin 3) ℂ)
    (eps2 eps3 : ℂ) (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  if |x| ≤ a / 2 ∧ |y| ≤ a / 2 then
    if (a / 2 - |x|) ^ 2 + (a / 2 - |y|) ^ 2 < r ^ 2 then eps3 • 1
    else if |x| ≤ d / 2 ∧ |y| ≤ d / 2 then
      if 0 < y then eps1
      else if y < 0 then eps1.map star
      else (1 / 2 : ℂ) • (eps1 + eps1.map star)
    else eps2 • 1
  else eps3 • 1

/-- Definitional unfolding of `phcUnitCellPermittivity`. -/
theorem phcUnitCellPermittivity_def (a d r : ℝ) (eps1 : Matrix (Fin 3) (Fin 3) ℂ)
    (eps2 eps3 : ℂ) :
    phcUnitCellPermittivity a d r eps1 eps2 eps3 = fun x y ↦
      if |x| ≤ a / 2 ∧ |y| ≤ a / 2 then
        if (a / 2 - |x|) ^ 2 + (a / 2 - |y|) ^ 2 < r ^ 2 then eps3 • 1
        else if |x| ≤ d / 2 ∧ |y| ≤ d / 2 then
          if 0 < y then eps1
          else if y < 0 then eps1.map star
          else (1 / 2 : ℂ) • (eps1 + eps1.map star)
        else eps2 • 1
      else eps3 • 1 := by
  unfold phcUnitCellPermittivity; rfl

/-- Evaluation formula for `phcUnitCellPermittivity`. -/
@[simp]
theorem phcUnitCellPermittivity_apply (a d r : ℝ) (eps1 : Matrix (Fin 3) (Fin 3) ℂ)
    (eps2 eps3 : ℂ) (x y : ℝ) :
    phcUnitCellPermittivity a d r eps1 eps2 eps3 x y =
      if |x| ≤ a / 2 ∧ |y| ≤ a / 2 then
        if (a / 2 - |x|) ^ 2 + (a / 2 - |y|) ^ 2 < r ^ 2 then eps3 • 1
        else if |x| ≤ d / 2 ∧ |y| ≤ d / 2 then
          if 0 < y then eps1
          else if y < 0 then eps1.map star
          else (1 / 2 : ℂ) • (eps1 + eps1.map star)
        else eps2 • 1
      else eps3 • 1 := by
  unfold phcUnitCellPermittivity; rfl

/-- Pointwise Hermiticity of the 2D photonic-crystal unit-cell permittivity tensor whenever
$\epsilon_1$ is Hermitian and $\epsilon_2, \epsilon_3 \in \mathbb{R}$. -/
theorem phcUnitCellPermittivity_isHermitian (a d r : ℝ)
    {eps1 : Matrix (Fin 3) (Fin 3) ℂ} (heps1 : eps1.IsHermitian)
    {eps2 eps3 : ℂ} (heps2 : eps2.im = 0) (heps3 : eps3.im = 0) (x y : ℝ) :
    (phcUnitCellPermittivity a d r eps1 eps2 eps3 x y).IsHermitian := by
  have heps1_star : (eps1.map star).IsHermitian := by
    ext i j
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun heps1.eq j) i).symm
  have heps1_avg : ((1 / 2 : ℂ) • (eps1 + eps1.map star)).IsHermitian := by
    change ((1 / 2 : ℂ) • (eps1 + eps1.map star))ᴴ = (1 / 2 : ℂ) • (eps1 + eps1.map star)
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, heps1.eq, heps1_star.eq]; simp
  have hsmul_herm : ∀ {c : ℂ}, c.im = 0 → (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)).IsHermitian := by
    intro c hc
    have hcs : star c = c := Complex.ext rfl (by simp [hc])
    change (c • (1 : Matrix (Fin 3) (Fin 3) ℂ))ᴴ = c • 1
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hcs]
  rw [phcUnitCellPermittivity_apply]
  split_ifs
  exacts [hsmul_herm heps3, heps1, heps1_star, heps1_avg, hsmul_herm heps2, hsmul_herm heps3]

/-- Combined $C_2\mathcal{T}$ invariance of the 2D photonic-crystal unit-cell permittivity tensor
from Fig. 3(a) and Fig. S3(c): $\overline{\epsilon(-x, -y)} = \epsilon(x, y)$ for all
$(x, y) \in \mathbb{R}^2$. -/
theorem phcUnitCellPermittivity_c2t_invariant (a d r x y : ℝ) :
    (phcUnitCellPermittivity a d r phcPermittivity1 4 1 (-x) (-y)).map star =
      phcUnitCellPermittivity a d r phcPermittivity1 4 1 x y := by
  have h4c : (starRingEnd ℂ) 4 = 4 := Complex.ext rfl (by simp)
  have h2c : (starRingEnd ℂ) 2 = 2 := Complex.ext rfl (by simp)
  have h4 : ((4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).map star = (4 : ℂ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [h, h4c]
  have h1 : ((1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).map star = (1 : ℂ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  have hrod : (if 0 < -y then phcPermittivity1 else if -y < 0 then phcPermittivity1.map star
      else (1 / 2 : ℂ) • (phcPermittivity1 + phcPermittivity1.map star)).map star =
      if 0 < y then phcPermittivity1 else if y < 0 then phcPermittivity1.map star
      else (1 / 2 : ℂ) • (phcPermittivity1 + phcPermittivity1.map star) := by
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · simp only [not_lt.mpr hy.le, neg_pos.mpr hy, hy, ↓reduceIte]
    · simp only [neg_zero, lt_irrefl, ↓reduceIte]
      ext i j; simp [Matrix.map_apply, h2c]; ring
    · simp only [not_lt.mpr (neg_nonpos.mpr hy.le), neg_lt_zero.mpr hy, hy, ↓reduceIte]
      ext i j; simp
  rw [phcUnitCellPermittivity_apply, phcUnitCellPermittivity_apply]
  simp only [abs_neg]
  by_cases hc : |x| ≤ a / 2 ∧ |y| ≤ a / 2
  · simp only [hc.1, hc.2, and_self, ↓reduceIte]
    by_cases hr : (a / 2 - |x|) ^ 2 + (a / 2 - |y|) ^ 2 < r ^ 2
    · simp only [hr, ↓reduceIte]; exact h1
    · simp only [hr, ↓reduceIte]
      by_cases hd : |x| ≤ d / 2 ∧ |y| ≤ d / 2
      · simp only [hd.1, hd.2, and_self, ↓reduceIte]; exact hrod
      · simp only [hd, ↓reduceIte]; exact h4
  · simp only [hc, ↓reduceIte]; exact h1

private lemma phcUnitCellPermittivity_rod_region {a d r x y : ℝ} (hda : d < a) (hr : 0 < r)
    (hdr : d / 2 < a / 2 - r) (hx : |x| ≤ d / 2) (hy : |y| ≤ d / 2) :
    (|x| ≤ a / 2 ∧ |y| ≤ a / 2) ∧ ¬ ((a / 2 - |x|) ^ 2 + (a / 2 - |y|) ^ 2 < r ^ 2) := by
  have hr_lt : r < a / 2 - |x| := by linarith
  have hsq : r ^ 2 < (a / 2 - |x|) ^ 2 := by nlinarith
  exact ⟨⟨by linarith [hda], by linarith [hda]⟩, by linarith [sq_nonneg (a / 2 - |y|)]⟩

/-- Inside the upper half of the central rod ($|x| \le d/2$, $0 < y \le d/2$), the unit-cell
permittivity equals $\epsilon_1$. -/
theorem phcUnitCellPermittivity_upperRod {a d r : ℝ} (hda : d < a) (hr : 0 < r)
    (hdr : d / 2 < a / 2 - r) (eps1 : Matrix (Fin 3) (Fin 3) ℂ) (eps2 eps3 : ℂ)
    {x y : ℝ} (hx : |x| ≤ d / 2) (hy0 : 0 < y) (hy : y ≤ d / 2) :
    phcUnitCellPermittivity a d r eps1 eps2 eps3 x y = eps1 := by
  have hy_abs : |y| ≤ d / 2 := abs_le.mpr ⟨by linarith, hy⟩
  obtain ⟨hc, hnd⟩ := phcUnitCellPermittivity_rod_region hda hr hdr hx hy_abs
  rw [phcUnitCellPermittivity_apply]; simp [hc, hnd, hx, hy_abs, hy0]

/-- Inside the lower half of the central rod ($|x| \le d/2$, $-d/2 \le y < 0$), the unit-cell
permittivity equals $\overline{\epsilon_1}$. -/
theorem phcUnitCellPermittivity_lowerRod {a d r : ℝ} (hda : d < a) (hr : 0 < r)
    (hdr : d / 2 < a / 2 - r) (eps1 : Matrix (Fin 3) (Fin 3) ℂ) (eps2 eps3 : ℂ)
    {x y : ℝ} (hx : |x| ≤ d / 2) (hy0 : y < 0) (hy : -(d / 2) ≤ y) :
    phcUnitCellPermittivity a d r eps1 eps2 eps3 x y = eps1.map star := by
  have hy_abs : |y| ≤ d / 2 := abs_le.mpr ⟨hy, by linarith⟩
  obtain ⟨hc, hnd⟩ := phcUnitCellPermittivity_rod_region hda hr hdr hx hy_abs
  rw [phcUnitCellPermittivity_apply]; simp [hc, hnd, hx, hy_abs, hy0, not_lt.mpr hy0.le]

/-- At $(x, y) = (0, d/4)$ inside the upper rod, time-reversal $\mathcal{T}$ (complex
conjugation) is broken by `phcUnitCellPermittivity`. -/
theorem phcUnitCellPermittivity_t_broken {a d r : ℝ} (hd : 0 < d) (hda : d < a) (hr : 0 < r)
    (hdr : d / 2 < a / 2 - r) :
    (phcUnitCellPermittivity a d r phcPermittivity1 4 1 0 (d / 4)).map star ≠
      phcUnitCellPermittivity a d r phcPermittivity1 4 1 0 (d / 4) := by
  rw [phcUnitCellPermittivity_upperRod hda hr hdr _ _ _ (by simp; linarith) (by linarith)
    (by linarith)]
  exact phcPermittivity1_map_star_ne

/-- Pure $C_2$ spatial inversion $(x, y) \mapsto (-x, -y)$ fails to preserve
`phcUnitCellPermittivity` at $(0, d/4)$, breaking $C_2$ symmetry individually. -/
theorem phcUnitCellPermittivity_c2_broken {a d r : ℝ} (hd : 0 < d) (hda : d < a) (hr : 0 < r)
    (hdr : d / 2 < a / 2 - r) :
    phcUnitCellPermittivity a d r phcPermittivity1 4 1 (-0) (-(d / 4)) ≠
      phcUnitCellPermittivity a d r phcPermittivity1 4 1 0 (d / 4) := by
  rw [neg_zero,
    phcUnitCellPermittivity_lowerRod hda hr hdr _ _ _ (by simp; linarith) (by linarith)
      (by linarith),
    phcUnitCellPermittivity_upperRod hda hr hdr _ _ _ (by simp; linarith) (by linarith)
      (by linarith)]
  exact phcPermittivity1_map_star_ne

end

end Papers.arxiv_2503_03948
