module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Bhartendu Kumar, Chirayu D.
   Athalye, Kunal N. Chaudhury, "Linear Convergence of Plug-and-Play Algorithms with Kernel
   Denoisers", arXiv:2505.15318 (v1), https://arxiv.org/abs/2505.15318v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Div
public import Papers.arxiv_2505_15318.Defs

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# Kernel Denoisers, Perron–Frobenius Spectral Structure, and Fixed Points

Algebraic, metric, and spectral theory of kernel denoisers $\mathbf{W} = \mathbf{D}^{-1}\mathbf{K}$
and symmetric denoisers for `arXiv:2505.15318v1`: degree-matrix invertibility and norm bounds,
similarity to $\mathbf{M} = \mathbf{D}^{-1/2}\mathbf{K}\mathbf{D}^{-1/2}$, Perron–Frobenius
eigenvalue ordering $1 = \lambda_1 > \lambda_2 \ge \cdots \ge \lambda_n \ge 0$, self-adjointness
and unit norm on $(\mathbb{R}^n, \langle \cdot, \cdot \rangle_{\mathbf{D}})$, fixed points,
spectral factors $\lambda_2$ and $\zeta_*$, and a nonsymmetric `Fin 3` kernel denoiser witness.

## Main declarations

* `Papers.arxiv_2505_15318.degreeMatrix_inv`, `kernelDenoiser_mulVec_apply`,
  `norm_degreeMatrix_eq_ciSup`, `norm_inv_sqrt_degreeMatrix_le_one`.
* `Papers.arxiv_2505_15318.symmetrizedKernel`, `kernelDenoiserEigenvalues`,
  `symmetricDenoiserEigenvalues`, `kernelDenoiserEigenvalues_one_lt_one`.
* `Papers.arxiv_2505_15318.dInner_kernelDenoiser_symm`, `dOpNorm_kernelDenoiser`,
  `kernelDenoiser_mulVec_eq_self_iff`, `secondEigenvalue_kernelDenoiser_lt_one`,
  `admmSpectralFactor_kernelDenoiser_lt_one`, `not_isSymm_kernelDenoiser_exampleKernelMatrix`.

## Source correspondence

* `manuscript.tex` `neighbor` (L258), `defkernel` (L265), `assumpK` (L271–280), `propertiesW`
  (L295–314), L412–416, L478, L520, L559, L592–598, `def:zeta` (L692–694, L732–736, L905).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_15318

open Matrix
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Degree Matrix, Inverse Algebra, and Norm Bounds (`neighbor`, `defkernel`) -/

section DegreeMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- Invertibility and diagonal inverse $D^{-1} = \mathrm{diag}((K\mathbf{e})^{-1})$. -/
theorem degreeMatrix_det_ne_zero (hK : IsKernelMatrix K) : (degreeMatrix K).det ≠ 0 := by
  rw [degreeMatrix_def, det_diagonal]; exact (Finset.prod_pos fun i _ ↦ degreeVec_pos hK i).ne'
theorem isUnit_degreeMatrix_det (hK : IsKernelMatrix K) : IsUnit (degreeMatrix K).det :=
  (degreeMatrix_det_ne_zero hK).isUnit
theorem degreeMatrix_inv (hK : IsKernelMatrix K) :
    (degreeMatrix K)⁻¹ = diagonal ((degreeVec K)⁻¹) := by
  refine inv_eq_right_inv ?_; rw [degreeMatrix_def, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (degreeVec_pos hK i).ne'
theorem degreeMatrix_mul_kernelDenoiser (hK : IsKernelMatrix K) :
    degreeMatrix K * kernelDenoiser K = K := by
  rw [kernelDenoiser_def, ← mul_assoc, mul_nonsing_inv _ (isUnit_degreeMatrix_det hK), one_mul]

/-- Entrywise formula and pixel-affinity weighted average (`defkernel`, `neighbor`). -/
theorem kernelDenoiser_apply (hK : IsKernelMatrix K) (i j : ι) :
    kernelDenoiser K i j = K i j / degreeVec K i := by
  rw [kernelDenoiser_def, degreeMatrix_inv hK, diagonal_mul, Pi.inv_apply, inv_mul_eq_div]
theorem kernelDenoiser_mulVec_apply (hK : IsKernelMatrix K) (x : ι → ℝ) (i : ι) :
    (kernelDenoiser K *ᵥ x) i = (∑ j, K i j * x j) / (∑ j, K i j) := by
  simp only [mulVec, dotProduct, kernelDenoiser_apply hK, div_mul_eq_mul_div, ← Finset.sum_div,
    degreeVec_apply]
theorem isUnit_kernelDenoiser_det_iff (hK : IsKernelMatrix K) :
    IsUnit (kernelDenoiser K).det ↔ IsUnit K.det := by
  rw [isUnit_iff_ne_zero, isUnit_iff_ne_zero, kernelDenoiser_def, det_mul, degreeMatrix_inv hK,
    det_diagonal]
  have hp : (∏ i : ι, (degreeVec K)⁻¹ i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ inv_ne_zero (degreeVec_pos hK i).ne'
  exact ⟨fun h ↦ right_ne_zero_of_mul h, mul_ne_zero hp⟩

/-- Spectral norm and quadratic norm identities and bounds for $D$ and $D^{-1/2}$. -/
theorem degreeVec_le_norm_degreeMatrix (K : Matrix ι ι ℝ) (i : ι) :
    degreeVec K i ≤ ‖degreeMatrix K‖ := by
  rw [degreeMatrix_def, l2_opNorm_diagonal]
  exact (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (degreeVec K) i))
theorem norm_degreeMatrix_eq_ciSup [Nonempty ι] (hK : IsKernelMatrix K) :
    ‖degreeMatrix K‖ = ⨆ i, degreeVec K i := by
  refine le_antisymm ?_ (ciSup_le (degreeVec_le_norm_degreeMatrix K))
  rw [degreeMatrix_def, l2_opNorm_diagonal]
  have hbdd : BddAbove (Set.range (degreeVec K)) := (Set.finite_range _).bddAbove
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine (pi_norm_le_iff_of_nonneg ((degreeVec_pos hK i₀).le.trans (le_ciSup hbdd i₀))).mpr
    fun i ↦ ?_
  rw [Real.norm_of_nonneg (degreeVec_pos hK i).le]; exact le_ciSup hbdd i
theorem one_le_norm_degreeMatrix [Nonempty ι] (hK : IsKernelMatrix K) :
    1 ≤ ‖degreeMatrix K‖ := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (one_le_degreeVec hK i₀).trans (degreeVec_le_norm_degreeMatrix K i₀)
theorem dNorm_degreeMatrix_one_sq (hK : IsKernelMatrix K) :
    dNorm (degreeMatrix K) 1 ^ 2 = (degreeMatrix K).trace := by
  rw [degreeMatrix_def, dNorm_diagonal_sq (fun i ↦ (degreeVec_pos hK i).le), trace_diagonal]; simp
theorem dNorm_degreeMatrix_one_pos [Nonempty ι] (hK : IsKernelMatrix K) :
    0 < dNorm (degreeMatrix K) 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact dNorm_pos_of_ne_zero (degreeMatrix_posDef hK) (fun h ↦ one_ne_zero (congr_fun h i₀))
theorem dNorm_degreeMatrix_one_sq_le (hK : IsKernelMatrix K) :
    dNorm (degreeMatrix K) 1 ^ 2 ≤ (Fintype.card ι : ℝ) * ‖degreeMatrix K‖ := by
  have htr : dNorm (degreeMatrix K) 1 ^ 2 = ∑ i : ι, degreeVec K i := by
    rw [dNorm_degreeMatrix_one_sq hK, degreeMatrix_def, trace_diagonal]
  rw [htr]; exact (Finset.sum_le_sum fun i _ ↦ degreeVec_le_norm_degreeMatrix K i).trans_eq
    (by simp)
theorem norm_inv_sqrt_degreeMatrix_le_one (hK : IsKernelMatrix K) :
    ‖(diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (one_le_degreeVec hK i))

end DegreeMatrix

/-! ### 2. Perron–Frobenius Structure and Eigenvalue Ordering (`propertiesW`) -/

section SymmetricDenoiserProjections

variable {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}

theorem IsSymmetricDenoiser.posSemidef (hW : IsSymmetricDenoiser W) : W.PosSemidef :=
  (isSymmetricDenoiser_iff.mp hW).1
theorem IsSymmetricDenoiser.isSymm (hW : IsSymmetricDenoiser W) : W.IsSymm :=
  hW.posSemidef.isHermitian
theorem IsSymmetricDenoiser.isIrreducible (hW : IsSymmetricDenoiser W) : W.IsIrreducible :=
  (isSymmetricDenoiser_iff.mp hW).2.1
theorem IsSymmetricDenoiser.mulVec_one (hW : IsSymmetricDenoiser W) : W *ᵥ 1 = 1 :=
  (isSymmetricDenoiser_iff.mp hW).2.2

/-- Fixed-point characterization $\mathrm{fix}(W) = \mathrm{span}(\mathbf{e})$ (`prop:RNP`). -/
theorem symmetricDenoiser_mulVec_eq_self_iff (hW : IsSymmetricDenoiser W) (x : ι → ℝ) :
    W *ᵥ x = x ↔ ∃ c : ℝ, x = c • 1 := by
  refine ⟨fun hx ↦ hW.isIrreducible.exists_eq_smul_of_mulVec_eq_smul (v := 1) (r := 1)
    (fun _ ↦ one_pos) (by rw [one_smul]; exact hW.mulVec_one) (by rw [one_smul]; exact hx), ?_⟩
  rintro ⟨c, rfl⟩; rw [mulVec_smul, hW.mulVec_one]

end SymmetricDenoiserProjections

section PerronFrobeniusHelpers

private theorem exists_quiverPath_of_pos_imp {ι : Type*} {A B : Matrix ι ι ℝ}
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) {i j : ι} (p : @Quiver.Path ι A.toQuiver i j) :
    ∃ q : @Quiver.Path ι B.toQuiver i j,
      @Quiver.Path.length ι B.toQuiver i j q = @Quiver.Path.length ι A.toQuiver i j p := by
  let : Quiver ι := A.toQuiver; induction p with
  | nil => exact ⟨@Quiver.Path.nil ι B.toQuiver i, rfl⟩
  | @cons b c p e ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨@Quiver.Path.cons ι B.toQuiver i b c q ⟨hpos b c e.down⟩,
      by simpa [@Quiver.Path.length_cons ι B.toQuiver] using congr_arg Nat.succ hq⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem abs_le_one_of_mem_rowStochastic_spectrum {W : Matrix ι ι ℝ}
    (hW : W ∈ rowStochastic ℝ ι) {μ : ℝ} (hμ : μ ∈ spectrum ℝ W) : |μ| ≤ 1 := by
  obtain ⟨hWnn, hW1⟩ := mem_rowStochastic.mp hW
  rw [← spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hμ
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have hv_eq : W *ᵥ v = μ • v := by simpa using hv.apply_eq_smul
  have hWv_le : ‖W *ᵥ v‖ ≤ ‖v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
    have hrow : ∑ j, W i j = 1 := by simpa [mulVec, dotProduct] using congr_fun hW1 i
    rw [Real.norm_eq_abs, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (by rw [← Finset.sum_mul, hrow, one_mul]))
    rw [abs_mul, abs_of_nonneg (hWnn i j)]
    exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v j)
      (hWnn i j)
  rw [hv_eq, norm_smul, Real.norm_eq_abs] at hWv_le
  exact le_of_mul_le_mul_right (by simpa using hWv_le) (norm_pos_iff.mpr hv.2)
private theorem charpoly_eq_prod_eigenvalues₀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    M.charpoly = ∏ k : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (hM.eigenvalues₀ k)) := by
  rw [hM.charpoly_eq, ← (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))).prod_comp]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [hM.eigenvalues_apply_equivOfCardEq k]; rfl
private theorem spectrum_eq_range_eigenvalues₀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
    spectrum ℝ M = Set.range hM.eigenvalues₀ := by
  rw [hM.spectrum_real_eq_range_eigenvalues]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)); ext μ
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e.symm i, hi⟩,
    fun ⟨k, hk⟩ ↦ ⟨e k, (hM.eigenvalues_apply_equivOfCardEq k).trans hk⟩⟩
private theorem eigenvalues₀_le_one_of_rowStochastic {W M : Matrix ι ι ℝ}
    (hW : W ∈ rowStochastic ℝ ι) (hM : M.IsHermitian) (hspec : spectrum ℝ W = spectrum ℝ M)
    (k : Fin (Fintype.card ι)) : hM.eigenvalues₀ k ≤ 1 := by
  have hm : hM.eigenvalues₀ k ∈ spectrum ℝ W := by
    rw [hspec, spectrum_eq_range_eigenvalues₀ hM]; exact ⟨k, rfl⟩
  exact (le_abs_self _).trans (abs_le_one_of_mem_rowStochastic_spectrum hW hm)
private theorem eigenvalues₀_zero_eq_one {W M : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι)
    (hM : M.IsHermitian) (hspec : spectrum ℝ W = spectrum ℝ M)
    (h0 : 0 < Fintype.card ι) : hM.eigenvalues₀ ⟨0, h0⟩ = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp h0; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1_eig : Module.End.HasEigenvector (toLin' W) 1 (1 : ι → ℝ) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (by rw [toLin'_apply, (mem_rowStochastic.mp hW).2,
      one_smul]), fun h ↦ one_ne_zero (congr_fun h i₀)⟩
  obtain ⟨k, hk⟩ : (1 : ℝ) ∈ Set.range hM.eigenvalues₀ := by
    rw [← spectrum_eq_range_eigenvalues₀ hM, ← hspec, ← spectrum_toLin',
      ← Module.End.hasEigenvalue_iff_mem_spectrum]
    exact Module.End.hasEigenvalue_of_hasEigenvector h1_eig
  exact le_antisymm (eigenvalues₀_le_one_of_rowStochastic hW hM hspec ⟨0, h0⟩)
    (hk ▸ hM.eigenvalues₀_antitone (Fin.zero_le k))
private theorem eigenvalues₀_one_lt_one {W M : Matrix ι ι ℝ} (hW : W ∈ rowStochastic ℝ ι)
    (hWirr : W.IsIrreducible) (hM : M.IsHermitian) (hchar : W.charpoly = M.charpoly)
    (hspec : spectrum ℝ W = spectrum ℝ M) (h1 : 1 < Fintype.card ι) :
    hM.eigenvalues₀ ⟨1, h1⟩ < 1 := by
  have h0 := Nat.zero_lt_of_lt h1; have : Nonempty ι := Fintype.card_pos_iff.mp h0
  refine (eigenvalues₀_le_one_of_rowStochastic hW hM hspec ⟨1, h1⟩).lt_of_ne fun heq ↦ ?_
  have hmult := hWirr.rootMultiplicity_charpoly_eq_one (v := 1) (r := 1) (fun _ ↦ one_pos)
    (by rw [one_smul]; exact (mem_rowStochastic.mp hW).2)
  have hk0 : hM.eigenvalues₀ ⟨0, h0⟩ = 1 := eigenvalues₀_zero_eq_one hW hM hspec h0
  let k₀ : Fin (Fintype.card ι) := ⟨0, h0⟩; let k₁ : Fin (Fintype.card ι) := ⟨1, h1⟩
  have hne01 : k₁ ≠ k₀ := fun h ↦ by simpa [k₀, k₁] using congr_arg Fin.val h
  have hdvd : (Polynomial.X - Polynomial.C (1 : ℝ)) ^ 2 ∣ W.charpoly := by
    rw [hchar, charpoly_eq_prod_eigenvalues₀ hM,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
      ← Finset.mul_prod_erase (Finset.univ.erase k₀) _
        (Finset.mem_erase.mpr ⟨hne01, Finset.mem_univ k₁⟩), hk0, heq, sq, ← mul_assoc]
    exact dvd_mul_right _ _
  have h2 := (Polynomial.le_rootMultiplicity_iff W.charpoly_monic.ne_zero).mpr hdvd; omega

end PerronFrobeniusHelpers

section KernelDenoiserSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℝ}

/-- Nonnegativity and irreducibility of $W = D^{-1}K$ (`propertiesW` (1)). -/
theorem kernelDenoiser_nonneg (hK : IsKernelMatrix K) (i j : ι) : 0 ≤ kernelDenoiser K i j := by
  rw [kernelDenoiser_apply hK]; exact div_nonneg (hK.nonneg i j) (degreeVec_pos hK i).le
theorem kernelDenoiser_isIrreducible (hK : IsKernelMatrix K) :
    (kernelDenoiser K).IsIrreducible where
  nonneg := kernelDenoiser_nonneg hK
  connected i j := by
    obtain ⟨p, hp⟩ := hK.isIrreducible.connected i j
    obtain ⟨q, hq⟩ := exists_quiverPath_of_pos_imp (B := kernelDenoiser K)
      (fun a b hab ↦ by rw [kernelDenoiser_apply hK]; exact div_pos hab (degreeVec_pos hK a)) p
    exact ⟨q, hq.symm ▸ hp⟩

/-- A kernel denoiser is row-stochastic with $W\mathbf{e} = \mathbf{e}$ (`propertiesW` (2)). -/
theorem kernelDenoiser_mulVec_one (hK : IsKernelMatrix K) : kernelDenoiser K *ᵥ 1 = 1 := by
  ext i; rw [kernelDenoiser_mulVec_apply hK]
  have hpos : ∑ j, K i j ≠ 0 := by rw [← degreeVec_apply]; exact (degreeVec_pos hK i).ne'
  simp [hpos]
theorem kernelDenoiser_mem_rowStochastic (hK : IsKernelMatrix K) :
    kernelDenoiser K ∈ rowStochastic ℝ ι :=
  mem_rowStochastic.mpr ⟨kernelDenoiser_nonneg hK, kernelDenoiser_mulVec_one hK⟩

/-- Symmetrized kernel matrix $M = D^{-1/2} K D^{-1/2}$ (`sec:kd`). -/
noncomputable def symmetrizedKernel (K : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) * K *
    diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
theorem symmetrizedKernel_def (K : Matrix ι ι ℝ) :
    symmetrizedKernel K = diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) * K *
      diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) := by rfl
theorem symmetrizedKernel_posSemidef (hK : IsKernelMatrix K) :
    (symmetrizedKernel K).PosSemidef := by
  let S : Matrix ι ι ℝ := diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
  have heq : symmetrizedKernel K = Sᴴ * K * S := by simp [symmetrizedKernel_def, S]
  rw [heq]; exact hK.posSemidef.conjTranspose_mul_mul_same S

private theorem sqrtDiag_mul_invSqrtDiag (hK : IsKernelMatrix K) :
    diagonal (fun i ↦ Real.sqrt (degreeVec K i)) *
      diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) = (1 : Matrix ι ι ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (degreeVec_pos hK i)).ne'
private theorem invSqrtDiag_mul_sqrtDiag (hK : IsKernelMatrix K) :
    diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) *
      diagonal (fun i ↦ Real.sqrt (degreeVec K i)) = (1 : Matrix ι ι ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext i; exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (degreeVec_pos hK i)).ne'

/-- Similarity decomposition $W = D^{-1/2} M D^{1/2}$ (`sec:kd`). -/
theorem kernelDenoiser_eq_conj_symmetrizedKernel (hK : IsKernelMatrix K) :
    kernelDenoiser K = diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) * symmetrizedKernel K *
      diagonal (fun i ↦ Real.sqrt (degreeVec K i)) := by
  set S := diagonal (fun i ↦ Real.sqrt (degreeVec K i))
  set Sinv := diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
  have hsq : Sinv * Sinv = (degreeMatrix K)⁻¹ := by
    rw [degreeMatrix_inv hK, diagonal_mul_diagonal]
    congr 1; ext i; rw [Pi.inv_apply, ← mul_inv, Real.mul_self_sqrt (degreeVec_pos hK i).le]
  calc
    kernelDenoiser K = (Sinv * Sinv) * K * (Sinv * S) := by
      rw [hsq, invSqrtDiag_mul_sqrtDiag hK, mul_one, kernelDenoiser_def]
    _ = Sinv * symmetrizedKernel K * S := by simp only [symmetrizedKernel_def, Sinv, mul_assoc]
theorem kernelDenoiser_charpoly_eq_symmetrizedKernel (hK : IsKernelMatrix K) :
    (kernelDenoiser K).charpoly = (symmetrizedKernel K).charpoly := by
  rw [kernelDenoiser_eq_conj_symmetrizedKernel hK, charpoly_mul_comm, ← mul_assoc,
    sqrtDiag_mul_invSqrtDiag hK, one_mul]
theorem spectrum_kernelDenoiser_eq_symmetrizedKernel (hK : IsKernelMatrix K) :
    spectrum ℝ (kernelDenoiser K) = spectrum ℝ (symmetrizedKernel K) := by
  set S := diagonal (fun i ↦ Real.sqrt (degreeVec K i))
  set Sinv := diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹)
  have hS : IsUnit S := ⟨⟨S, Sinv, sqrtDiag_mul_invSqrtDiag hK, invSqrtDiag_mul_sqrtDiag hK⟩, rfl⟩
  have hSi : IsUnit Sinv :=
    ⟨⟨Sinv, S, invSqrtDiag_mul_sqrtDiag hK, sqrtDiag_mul_invSqrtDiag hK⟩, rfl⟩
  ext μ; simp only [spectrum.mem_iff, kernelDenoiser_eq_conj_symmetrizedKernel hK, not_iff_not]
  have hconj : algebraMap ℝ (Matrix ι ι ℝ) μ - Sinv * symmetrizedKernel K * S =
      Sinv * (algebraMap ℝ (Matrix ι ι ℝ) μ - symmetrizedKernel K) * S := by
    rw [mul_sub, sub_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc,
      invSqrtDiag_mul_sqrtDiag hK]
  rw [hconj]; exact hS.mul_right_iff.trans hSi.mul_left_iff

/-- Ordered eigenvalues $\lambda_1 \ge \cdots \ge \lambda_n$ of a kernel denoiser $W = D^{-1}K$. -/
noncomputable def kernelDenoiserEigenvalues (hK : IsKernelMatrix K) : Fin (Fintype.card ι) → ℝ :=
  (symmetrizedKernel_posSemidef hK).isHermitian.eigenvalues₀
theorem kernelDenoiserEigenvalues_def (hK : IsKernelMatrix K) :
    kernelDenoiserEigenvalues hK = (symmetrizedKernel_posSemidef hK).isHermitian.eigenvalues₀ := by
  rfl
theorem kernelDenoiser_charpoly_eq_prod (hK : IsKernelMatrix K) :
    (kernelDenoiser K).charpoly = ∏ k : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (kernelDenoiserEigenvalues hK k)) := by
  rw [kernelDenoiser_charpoly_eq_symmetrizedKernel hK, kernelDenoiserEigenvalues_def]
  exact charpoly_eq_prod_eigenvalues₀ (symmetrizedKernel_posSemidef hK).isHermitian
theorem spectrum_kernelDenoiser_eq_range (hK : IsKernelMatrix K) :
    spectrum ℝ (kernelDenoiser K) = Set.range (kernelDenoiserEigenvalues hK) := by
  rw [spectrum_kernelDenoiser_eq_symmetrizedKernel hK, kernelDenoiserEigenvalues_def]
  exact spectrum_eq_range_eigenvalues₀ (symmetrizedKernel_posSemidef hK).isHermitian
theorem kernelDenoiserEigenvalues_antitone (hK : IsKernelMatrix K) :
    Antitone (kernelDenoiserEigenvalues hK) :=
  (symmetrizedKernel_posSemidef hK).isHermitian.eigenvalues₀_antitone
theorem kernelDenoiserEigenvalues_nonneg (hK : IsKernelMatrix K) (k : Fin (Fintype.card ι)) :
    0 ≤ kernelDenoiserEigenvalues hK k := (symmetrizedKernel_posSemidef hK).eigenvalues₀_nonneg k
theorem kernelDenoiserEigenvalues_le_one (hK : IsKernelMatrix K) (k : Fin (Fintype.card ι)) :
    kernelDenoiserEigenvalues hK k ≤ 1 :=
  eigenvalues₀_le_one_of_rowStochastic (kernelDenoiser_mem_rowStochastic hK)
    (symmetrizedKernel_posSemidef hK).isHermitian
    (spectrum_kernelDenoiser_eq_symmetrizedKernel hK) k
theorem spectrum_kernelDenoiser_subset_Icc (hK : IsKernelMatrix K) :
    spectrum ℝ (kernelDenoiser K) ⊆ Set.Icc 0 1 := by
  rw [spectrum_kernelDenoiser_eq_range hK]; rintro _ ⟨k, rfl⟩
  exact ⟨kernelDenoiserEigenvalues_nonneg hK k, kernelDenoiserEigenvalues_le_one hK k⟩

/-- Top eigenvalue $\lambda_1 = 1$ and strict gap $\lambda_2 < 1$ (`propertiesW` (3)). -/
theorem kernelDenoiserEigenvalues_zero (hK : IsKernelMatrix K) (h0 : 0 < Fintype.card ι) :
    kernelDenoiserEigenvalues hK ⟨0, h0⟩ = 1 :=
  eigenvalues₀_zero_eq_one (kernelDenoiser_mem_rowStochastic hK)
    (symmetrizedKernel_posSemidef hK).isHermitian
    (spectrum_kernelDenoiser_eq_symmetrizedKernel hK) h0
theorem kernelDenoiser_rootMultiplicity_one [Nonempty ι] (hK : IsKernelMatrix K) :
    (kernelDenoiser K).charpoly.rootMultiplicity 1 = 1 :=
  (kernelDenoiser_isIrreducible hK).rootMultiplicity_charpoly_eq_one (v := 1) (r := 1)
    (fun _ ↦ one_pos) (by rw [one_smul]; exact kernelDenoiser_mulVec_one hK)
theorem kernelDenoiserEigenvalues_one_lt_one (hK : IsKernelMatrix K) (h1 : 1 < Fintype.card ι) :
    kernelDenoiserEigenvalues hK ⟨1, h1⟩ < 1 :=
  eigenvalues₀_one_lt_one (kernelDenoiser_mem_rowStochastic hK) (kernelDenoiser_isIrreducible hK)
    (symmetrizedKernel_posSemidef hK).isHermitian
    (kernelDenoiser_charpoly_eq_symmetrizedKernel hK)
    (spectrum_kernelDenoiser_eq_symmetrizedKernel hK) h1

end KernelDenoiserSpectrum

section SymmetricDenoiserSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℝ}

/-- Every symmetric denoiser is doubly stochastic (`sec:kd`). -/
theorem IsSymmetricDenoiser.mem_doublyStochastic (hW : IsSymmetricDenoiser W) :
    W ∈ doublyStochastic ℝ ι := by
  refine _root_.mem_doublyStochastic.mpr ⟨hW.isIrreducible.nonneg, hW.mulVec_one, ?_⟩
  rw [← mulVec_transpose, hW.isSymm.eq, hW.mulVec_one]
theorem IsSymmetricDenoiser.mem_rowStochastic (hW : IsSymmetricDenoiser W) :
    W ∈ rowStochastic ℝ ι := Matrix.mem_rowStochastic.mpr ⟨hW.isIrreducible.nonneg, hW.mulVec_one⟩

/-- Ordered eigenvalues $\lambda_1 \ge \cdots \ge \lambda_n$ of a symmetric denoiser. -/
noncomputable def symmetricDenoiserEigenvalues (hW : IsSymmetricDenoiser W) :
    Fin (Fintype.card ι) → ℝ := hW.posSemidef.isHermitian.eigenvalues₀
theorem symmetricDenoiserEigenvalues_def (hW : IsSymmetricDenoiser W) :
    symmetricDenoiserEigenvalues hW = hW.posSemidef.isHermitian.eigenvalues₀ := by rfl
theorem symmetricDenoiser_charpoly_eq_prod (hW : IsSymmetricDenoiser W) :
    W.charpoly = ∏ k : Fin (Fintype.card ι),
      (Polynomial.X - Polynomial.C (symmetricDenoiserEigenvalues hW k)) :=
  charpoly_eq_prod_eigenvalues₀ hW.posSemidef.isHermitian
theorem spectrum_symmetricDenoiser_eq_range (hW : IsSymmetricDenoiser W) :
    spectrum ℝ W = Set.range (symmetricDenoiserEigenvalues hW) :=
  spectrum_eq_range_eigenvalues₀ hW.posSemidef.isHermitian
theorem symmetricDenoiserEigenvalues_antitone (hW : IsSymmetricDenoiser W) :
    Antitone (symmetricDenoiserEigenvalues hW) := hW.posSemidef.isHermitian.eigenvalues₀_antitone
theorem symmetricDenoiserEigenvalues_nonneg (hW : IsSymmetricDenoiser W)
    (k : Fin (Fintype.card ι)) : 0 ≤ symmetricDenoiserEigenvalues hW k :=
  hW.posSemidef.eigenvalues₀_nonneg k
theorem symmetricDenoiserEigenvalues_le_one (hW : IsSymmetricDenoiser W)
    (k : Fin (Fintype.card ι)) : symmetricDenoiserEigenvalues hW k ≤ 1 :=
  eigenvalues₀_le_one_of_rowStochastic hW.mem_rowStochastic hW.posSemidef.isHermitian rfl k
theorem spectrum_symmetricDenoiser_subset_Icc (hW : IsSymmetricDenoiser W) :
    spectrum ℝ W ⊆ Set.Icc 0 1 := by
  rw [spectrum_symmetricDenoiser_eq_range hW]; rintro _ ⟨k, rfl⟩
  exact ⟨symmetricDenoiserEigenvalues_nonneg hW k, symmetricDenoiserEigenvalues_le_one hW k⟩
theorem symmetricDenoiserEigenvalues_zero (hW : IsSymmetricDenoiser W)
    (h0 : 0 < Fintype.card ι) : symmetricDenoiserEigenvalues hW ⟨0, h0⟩ = 1 :=
  eigenvalues₀_zero_eq_one hW.mem_rowStochastic hW.posSemidef.isHermitian rfl h0
theorem symmetricDenoiser_rootMultiplicity_one [Nonempty ι] (hW : IsSymmetricDenoiser W) :
    W.charpoly.rootMultiplicity 1 = 1 :=
  hW.isIrreducible.rootMultiplicity_charpoly_eq_one (v := 1) (r := 1) (fun _ ↦ one_pos)
    (by rw [one_smul]; exact hW.mulVec_one)
theorem symmetricDenoiserEigenvalues_one_lt_one (hW : IsSymmetricDenoiser W)
    (h1 : 1 < Fintype.card ι) : symmetricDenoiserEigenvalues hW ⟨1, h1⟩ < 1 :=
  eigenvalues₀_one_lt_one hW.mem_rowStochastic hW.isIrreducible
    hW.posSemidef.isHermitian rfl rfl h1

end SymmetricDenoiserSpectrum

/-! ### 3. Self-Adjointness, Norms, Fixed Points, $\lambda_2$, and $\zeta_*$ (`def:zeta`) -/

section SelfAdjointNormsAndSpectralFactors

private theorem isGreatest_secondEigenvalue_of_antitone {α : Type*} [Fintype α] [Nontrivial α]
    {S : Set ℝ} {lam : Fin (Fintype.card α) → ℝ} (hS : S = Set.range lam) (hant : Antitone lam)
    (h0 : lam ⟨0, Fintype.card_pos⟩ = 1) (h1 : lam ⟨1, Fintype.one_lt_card⟩ < 1) :
    IsGreatest (S \ {1}) (lam ⟨1, Fintype.one_lt_card⟩) := by
  refine ⟨⟨hS ▸ ⟨⟨1, Fintype.one_lt_card⟩, rfl⟩, h1.ne⟩, fun μ ⟨hμS, hμ1⟩ ↦ ?_⟩
  rw [hS] at hμS; obtain ⟨k, rfl⟩ := hμS
  have hk_ne : k.val ≠ 0 := fun hv ↦ hμ1 ((@Fin.ext _ k ⟨0, Fintype.card_pos⟩ hv) ▸ h0)
  exact hant (Nat.one_le_iff_ne_zero.mpr hk_ne : (⟨1, Fintype.one_lt_card⟩ : Fin _) ≤ k)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K W : Matrix ι ι ℝ}

theorem dInner_kernelDenoiser_right (hK : IsKernelMatrix K) (x y : ι → ℝ) :
    dInner (degreeMatrix K) x (kernelDenoiser K *ᵥ y) = x ⬝ᵥ (K *ᵥ y) := by
  rw [dInner_def, mulVec_mulVec, degreeMatrix_mul_kernelDenoiser hK]
theorem dInner_kernelDenoiser_left (hK : IsKernelMatrix K) (x y : ι → ℝ) :
    dInner (degreeMatrix K) (kernelDenoiser K *ᵥ x) y = x ⬝ᵥ (K *ᵥ y) := by
  have hDsym : (degreeMatrix K).IsSymm := by rw [degreeMatrix_def]; exact isSymm_diagonal _
  rw [dInner_comm hDsym, dInner_kernelDenoiser_right hK, dotProduct_mulVec, ← mulVec_transpose,
    hK.isSymm.eq, dotProduct_comm]

/-- Self-adjointness of $W$ and $V = 2W - I$ on `QuadraticSpace (degreeMatrix K)`. -/
theorem dInner_kernelDenoiser_symm (hK : IsKernelMatrix K) (x y : ι → ℝ) :
    dInner (degreeMatrix K) (kernelDenoiser K *ᵥ x) y =
      dInner (degreeMatrix K) x (kernelDenoiser K *ᵥ y) := by
  rw [dInner_kernelDenoiser_left hK, dInner_kernelDenoiser_right hK]
theorem isSelfAdjoint_kernelDenoiser_toQuadraticCLM (hK : IsKernelMatrix K)
    [Fact (degreeMatrix K).PosDef] :
    IsSelfAdjoint (toQuadraticCLM (degreeMatrix K) (kernelDenoiser K)) := by
  rw [isSelfAdjoint_toQuadraticCLM_iff, degreeMatrix_mul_kernelDenoiser hK]; exact hK.isSymm
theorem isSelfAdjoint_reflectionDenoiser_kernelDenoiser (hK : IsKernelMatrix K)
    [Fact (degreeMatrix K).PosDef] :
    IsSelfAdjoint (toQuadraticCLM (degreeMatrix K) (reflectionDenoiser (kernelDenoiser K))) := by
  rw [reflectionDenoiser_def, toQuadraticCLM_sub, toQuadraticCLM_smul, toQuadraticCLM_one]
  exact ((IsSelfAdjoint.all (2 : ℝ)).smul (isSelfAdjoint_kernelDenoiser_toQuadraticCLM hK)).sub
    (IsSelfAdjoint.one _)

private theorem norm_unitary_le_one (U : unitaryGroup ι ℝ) : ‖(U : Matrix ι ι ℝ)‖ ≤ 1 := by
  have hsq : ‖(U : Matrix ι ι ℝ)‖ * ‖(U : Matrix ι ι ℝ)‖ = ‖(1 : Matrix ι ι ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose, Unitary.coe_star_mul_self U]
  have hone : ‖(1 : Matrix ι ι ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg (U : Matrix ι ι ℝ)]
private theorem norm_le_one_of_isHermitian_eigenvalues₀ {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (hb : ∀ k, 0 ≤ hM.eigenvalues₀ k ∧ hM.eigenvalues₀ k ≤ 1) : ‖M‖ ≤ 1 := by
  conv_lhs => rw [hM.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply]; have hU := norm_unitary_le_one hM.eigenvectorUnitary
  have hUs : ‖(star hM.eigenvectorUnitary : Matrix ι ι ℝ)‖ ≤ 1 :=
    norm_unitary_le_one (star hM.eigenvectorUnitary)
  have hdiag : ‖(diagonal (RCLike.ofReal ∘ hM.eigenvalues) : Matrix ι ι ℝ)‖ ≤ 1 := by
    rw [l2_opNorm_diagonal]; refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    obtain ⟨h0, h1⟩ := hb ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)
    simpa [IsHermitian.eigenvalues, Real.norm_of_nonneg h0] using h1
  exact ((l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _)
    (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul hU hdiag (norm_nonneg _) zero_le_one) hUs
      (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem dOpNorm_kernelDenoiser_le_one (hK : IsKernelMatrix K) :
    dOpNorm (degreeMatrix K) (kernelDenoiser K) ≤ 1 := by
  rw [degreeMatrix_def, dOpNorm_diagonal_eq_l2_opNorm (degreeVec_pos hK)]
  have hconj : diagonal (fun i ↦ Real.sqrt (degreeVec K i)) * kernelDenoiser K *
      diagonal (fun i ↦ (Real.sqrt (degreeVec K i))⁻¹) = symmetrizedKernel K := by
    rw [kernelDenoiser_eq_conj_symmetrizedKernel hK, ← mul_assoc, ← mul_assoc,
      sqrtDiag_mul_invSqrtDiag hK, one_mul, mul_assoc, sqrtDiag_mul_invSqrtDiag hK, mul_one]
  rw [hconj]
  exact norm_le_one_of_isHermitian_eigenvalues₀ (symmetrizedKernel_posSemidef hK).isHermitian
    fun k ↦ ⟨kernelDenoiserEigenvalues_nonneg hK k, kernelDenoiserEigenvalues_le_one hK k⟩

/-- Operator norm identities $\|W\|_D = 1$ (kernel) and $\|W\|_2 = 1$ (symmetric). -/
theorem dOpNorm_kernelDenoiser [Nonempty ι] (hK : IsKernelMatrix K) :
    dOpNorm (degreeMatrix K) (kernelDenoiser K) = 1 := by
  refine le_antisymm (dOpNorm_kernelDenoiser_le_one hK) ?_
  have h1 := dNorm_mulVec_le (degreeMatrix_posDef hK) (kernelDenoiser K) 1
  rw [kernelDenoiser_mulVec_one hK] at h1
  exact le_of_mul_le_mul_right (by simpa using h1) (dNorm_degreeMatrix_one_pos hK)
theorem norm_symmetricDenoiser_le_one (hW : IsSymmetricDenoiser W) : ‖W‖ ≤ 1 :=
  norm_le_one_of_isHermitian_eigenvalues₀ hW.posSemidef.isHermitian
    fun k ↦ ⟨symmetricDenoiserEigenvalues_nonneg hW k, symmetricDenoiserEigenvalues_le_one hW k⟩
theorem norm_symmetricDenoiser [Nonempty ι] (hW : IsSymmetricDenoiser W) : ‖W‖ = 1 := by
  refine le_antisymm (norm_symmetricDenoiser_le_one hW) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›; let e : EuclideanSpace ℝ ι := WithLp.toLp 2 1
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr fun h ↦
    one_ne_zero (congr_fun (congr_arg WithLp.ofLp h) i₀)
  have hle := W.l2_opNorm_mulVec e
  have hWe : (EuclideanSpace.equiv ι ℝ).symm (W *ᵥ e.ofLp) = e := by
    ext i; simpa [e] using congr_fun hW.mulVec_one i
  rw [hWe] at hle; exact le_of_mul_le_mul_right (by simpa using hle) he_pos

/-- Fixed points $\mathrm{fix}(W) = \mathrm{span}(\mathbf{e}) = \mathrm{fix}(V)$ (`prop:RNP`). -/
theorem kernelDenoiser_mulVec_eq_self_iff (hK : IsKernelMatrix K) (x : ι → ℝ) :
    kernelDenoiser K *ᵥ x = x ↔ ∃ c : ℝ, x = c • 1 := by
  refine ⟨fun hx ↦ (kernelDenoiser_isIrreducible hK).exists_eq_smul_of_mulVec_eq_smul (v := 1)
    (r := 1) (fun _ ↦ one_pos) (by rw [one_smul]; exact kernelDenoiser_mulVec_one hK)
    (by rw [one_smul]; exact hx), ?_⟩
  rintro ⟨c, rfl⟩; rw [mulVec_smul, kernelDenoiser_mulVec_one hK]
theorem reflectionDenoiser_mulVec_eq_self_iff (W : Matrix ι ι ℝ) (x : ι → ℝ) :
    reflectionDenoiser W *ᵥ x = x ↔ W *ᵥ x = x := by
  rw [reflectionDenoiser_def, sub_mulVec, smul_mulVec, one_mulVec]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩ <;>
    have hi := congr_fun h i <;> simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢ <;>
    linarith

private theorem kernelDenoiser_isGreatest_second [Nontrivial ι] (hK : IsKernelMatrix K) :
    IsGreatest (spectrum ℝ (kernelDenoiser K) \ {1})
      (kernelDenoiserEigenvalues hK ⟨1, Fintype.one_lt_card⟩) :=
  isGreatest_secondEigenvalue_of_antitone (spectrum_kernelDenoiser_eq_range hK)
    (kernelDenoiserEigenvalues_antitone hK) (kernelDenoiserEigenvalues_zero hK Fintype.card_pos)
    (kernelDenoiserEigenvalues_one_lt_one hK Fintype.one_lt_card)

theorem spectrum_kernelDenoiser_diff_one_nonempty [Nontrivial ι] (hK : IsKernelMatrix K) :
    (spectrum ℝ (kernelDenoiser K) \ {1}).Nonempty := ⟨_, (kernelDenoiser_isGreatest_second hK).1⟩
theorem secondEigenvalue_kernelDenoiser_eq [Nontrivial ι] (hK : IsKernelMatrix K) :
    secondEigenvalue (kernelDenoiser K) =
      kernelDenoiserEigenvalues hK ⟨1, Fintype.one_lt_card⟩ := by
  rw [secondEigenvalue_def]; exact (kernelDenoiser_isGreatest_second hK).csSup_eq
theorem secondEigenvalue_kernelDenoiser_nonneg [Nontrivial ι] (hK : IsKernelMatrix K) :
    0 ≤ secondEigenvalue (kernelDenoiser K) := by
  rw [secondEigenvalue_kernelDenoiser_eq hK]; exact kernelDenoiserEigenvalues_nonneg hK _
theorem secondEigenvalue_kernelDenoiser_lt_one [Nontrivial ι] (hK : IsKernelMatrix K) :
    secondEigenvalue (kernelDenoiser K) < 1 := by
  rw [secondEigenvalue_kernelDenoiser_eq hK]; exact kernelDenoiserEigenvalues_one_lt_one hK _
theorem le_secondEigenvalue_kernelDenoiser [Nontrivial ι] (hK : IsKernelMatrix K) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ (kernelDenoiser K)) (hne : μ ≠ 1) :
    μ ≤ secondEigenvalue (kernelDenoiser K) := by
  rw [secondEigenvalue_kernelDenoiser_eq hK]
  exact (kernelDenoiser_isGreatest_second hK).2 ⟨hμ, hne⟩

private theorem symmetricDenoiser_isGreatest_second [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    IsGreatest (spectrum ℝ W \ {1}) (symmetricDenoiserEigenvalues hW ⟨1, Fintype.one_lt_card⟩) :=
  isGreatest_secondEigenvalue_of_antitone (spectrum_symmetricDenoiser_eq_range hW)
    (symmetricDenoiserEigenvalues_antitone hW)
    (symmetricDenoiserEigenvalues_zero hW Fintype.card_pos)
    (symmetricDenoiserEigenvalues_one_lt_one hW Fintype.one_lt_card)

theorem spectrum_symmetricDenoiser_diff_one_nonempty [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    (spectrum ℝ W \ {1}).Nonempty := ⟨_, (symmetricDenoiser_isGreatest_second hW).1⟩
theorem secondEigenvalue_symmetricDenoiser_eq [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    secondEigenvalue W = symmetricDenoiserEigenvalues hW ⟨1, Fintype.one_lt_card⟩ := by
  rw [secondEigenvalue_def]; exact (symmetricDenoiser_isGreatest_second hW).csSup_eq
theorem secondEigenvalue_symmetricDenoiser_nonneg [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    0 ≤ secondEigenvalue W := by
  rw [secondEigenvalue_symmetricDenoiser_eq hW]; exact symmetricDenoiserEigenvalues_nonneg hW _
theorem secondEigenvalue_symmetricDenoiser_lt_one [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    secondEigenvalue W < 1 := by
  rw [secondEigenvalue_symmetricDenoiser_eq hW]; exact symmetricDenoiserEigenvalues_one_lt_one hW _
theorem le_secondEigenvalue_symmetricDenoiser [Nontrivial ι] (hW : IsSymmetricDenoiser W) {μ : ℝ}
    (hμ : μ ∈ spectrum ℝ W) (hne : μ ≠ 1) : μ ≤ secondEigenvalue W := by
  rw [secondEigenvalue_symmetricDenoiser_eq hW]
  exact (symmetricDenoiser_isGreatest_second hW).2 ⟨hμ, hne⟩

/-- Exact spectral mapping $\sigma(2W - I) = \{2\lambda - 1 \mid \lambda \in \sigma(W)\}$ and
equivalence $\zeta_* = \max_{\xi \in \sigma(V),\, \xi \neq 1} |\xi|$ (`def:zeta`). -/
theorem spectrum_reflectionDenoiser (W : Matrix ι ι ℝ) :
    spectrum ℝ (reflectionDenoiser W) = (fun lam : ℝ ↦ 2 * lam - 1) '' spectrum ℝ W := by
  ext ξ; have hmem : ξ ∈ spectrum ℝ (reflectionDenoiser W) ↔ (ξ + 1) / 2 ∈ spectrum ℝ W := by
    simp only [spectrum.mem_iff, reflectionDenoiser_def, not_iff_not]
    have halg : algebraMap ℝ (Matrix ι ι ℝ) ξ - ((2 : ℝ) • W - 1) =
        algebraMap ℝ (Matrix ι ι ℝ) 2 * (algebraMap ℝ (Matrix ι ι ℝ) ((ξ + 1) / 2) - W) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_sub, smul_smul]
      have h2 : (2 : ℝ) * ((ξ + 1) / 2) = ξ + 1 := by ring
      rw [h2, add_smul, one_smul]; abel
    rw [halg]; exact ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : ℝ) ≠ 0)).map
      (algebraMap ℝ (Matrix ι ι ℝ))).mul_left_iff
  rw [hmem]; refine ⟨fun h ↦ ⟨(ξ + 1) / 2, h, by ring⟩, fun ⟨lam, hlam, hξ⟩ ↦ ?_⟩
  subst hξ; convert hlam using 1; ring
theorem admmSpectralFactor_eq_sSup_reflectionDenoiser (W : Matrix ι ι ℝ) :
    admmSpectralFactor W = sSup ((abs : ℝ → ℝ) '' (spectrum ℝ (reflectionDenoiser W) \ {1})) := by
  rw [admmSpectralFactor_def, spectrum_reflectionDenoiser]
  congr 1; ext y; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun ⟨lam, ⟨hlam, hne⟩, hy⟩ ↦
      ⟨2 * lam - 1, ⟨⟨lam, hlam, rfl⟩, fun h1 ↦ hne (by linarith)⟩, hy⟩,
    fun ⟨_, ⟨⟨lam, hlam, rfl⟩, hne⟩, hy⟩ ↦ ⟨lam, ⟨hlam, fun h1 ↦ hne (by linarith)⟩, hy⟩⟩

private theorem zero_notMem_spectrum_of_isUnit_det (hdet : IsUnit W.det) :
    (0 : ℝ) ∉ spectrum ℝ W := by
  intro h0; rw [spectrum.mem_iff, map_zero, zero_sub] at h0
  exact h0 ((isUnit_iff_isUnit_det W).mpr hdet).neg
private theorem spectrum_reflection_subset_Icc (hsub : spectrum ℝ W ⊆ Set.Icc 0 1) :
    spectrum ℝ (reflectionDenoiser W) ⊆ Set.Icc (-1) 1 := by
  rw [spectrum_reflectionDenoiser]; rintro _ ⟨lam, hlam, rfl⟩
  obtain ⟨h0, h1⟩ := hsub hlam; exact ⟨by linarith, by linarith⟩
private theorem spectrum_reflection_subset_Ioc_of_isUnit_det (hsub : spectrum ℝ W ⊆ Set.Icc 0 1)
    (hdet : IsUnit W.det) : spectrum ℝ (reflectionDenoiser W) ⊆ Set.Ioc (-1) 1 := by
  rw [spectrum_reflectionDenoiser]; rintro _ ⟨lam, hlam, rfl⟩; obtain ⟨h0, h1⟩ := hsub hlam
  have hpos : 0 < lam := lt_of_le_of_ne h0 fun h ↦
    zero_notMem_spectrum_of_isUnit_det hdet (h ▸ hlam)
  exact ⟨by linarith, by linarith⟩

theorem spectrum_reflectionDenoiser_kernelDenoiser_subset_Icc (hK : IsKernelMatrix K) :
    spectrum ℝ (reflectionDenoiser (kernelDenoiser K)) ⊆ Set.Icc (-1) 1 :=
  spectrum_reflection_subset_Icc (spectrum_kernelDenoiser_subset_Icc hK)
theorem spectrum_reflectionDenoiser_kernelDenoiser_subset_Ioc (hK : IsKernelMatrix K)
    (hdet : IsUnit (kernelDenoiser K).det) :
    spectrum ℝ (reflectionDenoiser (kernelDenoiser K)) ⊆ Set.Ioc (-1) 1 :=
  spectrum_reflection_subset_Ioc_of_isUnit_det (spectrum_kernelDenoiser_subset_Icc hK) hdet
theorem spectrum_reflectionDenoiser_symmetricDenoiser_subset_Icc (hW : IsSymmetricDenoiser W) :
    spectrum ℝ (reflectionDenoiser W) ⊆ Set.Icc (-1) 1 :=
  spectrum_reflection_subset_Icc (spectrum_symmetricDenoiser_subset_Icc hW)
theorem spectrum_reflectionDenoiser_symmetricDenoiser_subset_Ioc (hW : IsSymmetricDenoiser W)
    (hdet : IsUnit W.det) : spectrum ℝ (reflectionDenoiser W) ⊆ Set.Ioc (-1) 1 :=
  spectrum_reflection_subset_Ioc_of_isUnit_det (spectrum_symmetricDenoiser_subset_Icc hW) hdet

private theorem admmBounds (hne : (spectrum ℝ W \ {1}).Nonempty)
    (hsub : spectrum ℝ W ⊆ Set.Icc 0 1) :
    (0 ≤ admmSpectralFactor W ∧ admmSpectralFactor W ≤ 1) ∧
      (∀ ξ ∈ spectrum ℝ (reflectionDenoiser W), ξ ≠ 1 → |ξ| ≤ admmSpectralFactor W) ∧
      (IsUnit W.det → admmSpectralFactor W < 1) := by
  let S : Set ℝ := (fun lam : ℝ ↦ |2 * lam - 1|) '' (spectrum ℝ W \ {1})
  have hSfin : S.Finite := (W.finite_real_spectrum.sdiff).image _
  have hSne : hSfin.toFinset.Nonempty := hSfin.toFinset_nonempty.mpr (hne.image _)
  have hmax : sSup (hSfin.toFinset : Set ℝ) = hSfin.toFinset.max' hSne := hSne.csSup_eq_max'
  rw [hSfin.coe_toFinset] at hmax
  have heq : admmSpectralFactor W = hSfin.toFinset.max' hSne :=
    (admmSpectralFactor_def W).trans hmax
  obtain ⟨lam, ⟨hlam, hne1⟩, hlam_eq⟩ : admmSpectralFactor W ∈ S := by
    rw [heq, ← hSfin.mem_toFinset]; exact Finset.max'_mem _ hSne
  obtain ⟨h0, h1⟩ := hsub hlam
  refine ⟨⟨hlam_eq ▸ abs_nonneg _, hlam_eq ▸ abs_le.mpr ⟨by linarith, by linarith⟩⟩, ?_,
    fun hdet ↦ ?_⟩
  · intro ξ hξ hξ1; rw [spectrum_reflectionDenoiser] at hξ; obtain ⟨μ, hμ, rfl⟩ := hξ; rw [heq]
    exact Finset.le_max' _ _ (hSfin.mem_toFinset.mpr
      ⟨μ, ⟨hμ, fun hμ1 ↦ hξ1 (by rw [Set.mem_singleton_iff.mp hμ1]; norm_num)⟩, rfl⟩)
  · have hpos : 0 < lam := lt_of_le_of_ne h0 fun h ↦
      zero_notMem_spectrum_of_isUnit_det hdet (h ▸ hlam)
    have hlt1 : lam < 1 := lt_of_le_of_ne h1 (Set.mem_singleton_iff.not.mp hne1)
    rw [← hlam_eq]; exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem admmSpectralFactor_kernelDenoiser_nonneg [Nontrivial ι] (hK : IsKernelMatrix K) :
    0 ≤ admmSpectralFactor (kernelDenoiser K) :=
  (admmBounds (spectrum_kernelDenoiser_diff_one_nonempty hK)
    (spectrum_kernelDenoiser_subset_Icc hK)).1.1
theorem admmSpectralFactor_kernelDenoiser_le_one [Nontrivial ι] (hK : IsKernelMatrix K) :
    admmSpectralFactor (kernelDenoiser K) ≤ 1 :=
  (admmBounds (spectrum_kernelDenoiser_diff_one_nonempty hK)
    (spectrum_kernelDenoiser_subset_Icc hK)).1.2
theorem abs_le_admmSpectralFactor_kernelDenoiser [Nontrivial ι] (hK : IsKernelMatrix K) {ξ : ℝ}
    (hξ : ξ ∈ spectrum ℝ (reflectionDenoiser (kernelDenoiser K))) (hne : ξ ≠ 1) :
    |ξ| ≤ admmSpectralFactor (kernelDenoiser K) :=
  (admmBounds (spectrum_kernelDenoiser_diff_one_nonempty hK)
    (spectrum_kernelDenoiser_subset_Icc hK)).2.1 ξ hξ hne
theorem admmSpectralFactor_kernelDenoiser_lt_one [Nontrivial ι] (hK : IsKernelMatrix K)
    (hdet : IsUnit (kernelDenoiser K).det) : admmSpectralFactor (kernelDenoiser K) < 1 :=
  (admmBounds (spectrum_kernelDenoiser_diff_one_nonempty hK)
    (spectrum_kernelDenoiser_subset_Icc hK)).2.2 hdet

theorem admmSpectralFactor_symmetricDenoiser_nonneg [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    0 ≤ admmSpectralFactor W :=
  (admmBounds (spectrum_symmetricDenoiser_diff_one_nonempty hW)
    (spectrum_symmetricDenoiser_subset_Icc hW)).1.1
theorem admmSpectralFactor_symmetricDenoiser_le_one [Nontrivial ι] (hW : IsSymmetricDenoiser W) :
    admmSpectralFactor W ≤ 1 :=
  (admmBounds (spectrum_symmetricDenoiser_diff_one_nonempty hW)
    (spectrum_symmetricDenoiser_subset_Icc hW)).1.2
theorem abs_le_admmSpectralFactor_symmetricDenoiser [Nontrivial ι] (hW : IsSymmetricDenoiser W)
    {ξ : ℝ} (hξ : ξ ∈ spectrum ℝ (reflectionDenoiser W)) (hne : ξ ≠ 1) :
    |ξ| ≤ admmSpectralFactor W :=
  (admmBounds (spectrum_symmetricDenoiser_diff_one_nonempty hW)
    (spectrum_symmetricDenoiser_subset_Icc hW)).2.1 ξ hξ hne
theorem admmSpectralFactor_symmetricDenoiser_lt_one [Nontrivial ι] (hW : IsSymmetricDenoiser W)
    (hdet : IsUnit W.det) : admmSpectralFactor W < 1 :=
  (admmBounds (spectrum_symmetricDenoiser_diff_one_nonempty hW)
    (spectrum_symmetricDenoiser_subset_Icc hW)).2.2 hdet

end SelfAdjointNormsAndSpectralFactors

/-! ### 4. Concrete Non-Symmetric Invertible Kernel Denoiser Witness (`Fin 3`) -/

section ConcreteWitness

/-- Explicit $3 \times 3$ positive definite kernel matrix with nonsymmetric denoiser. -/
noncomputable def exampleKernelMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 1 else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 3 / 4 else 1 / 4

theorem exampleKernelMatrix_posDef : exampleKernelMatrix.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [exampleKernelMatrix]
  · have hsum : star x ⬝ᵥ (exampleKernelMatrix *ᵥ x) = (x 0 + 3 / 4 * x 1 + 1 / 4 * x 2) ^ 2 +
        7 / 16 * (x 1 + 1 / 7 * x 2) ^ 2 + 13 / 14 * x 2 ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, star_trivial, exampleKernelMatrix,
        of_apply]; norm_num; ring
    rw [hsum]; by_contra! hle
    have h2 : x 2 = 0 := by
      nlinarith [sq_nonneg (x 0 + 3 / 4 * x 1 + 1 / 4 * x 2), sq_nonneg (x 1 + 1 / 7 * x 2),
        sq_nonneg (x 2)]
    have h1 : x 1 = 0 := by
      rw [h2] at hle; nlinarith [sq_nonneg (x 0 + 3 / 4 * x 1 + 1 / 4 * (0 : ℝ)),
        sq_nonneg (x 1 + 1 / 7 * (0 : ℝ))]
    have h0 : x 0 = 0 := by rw [h1, h2] at hle; nlinarith [sq_nonneg (x 0)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

theorem exampleKernelMatrix_isKernelMatrix : IsKernelMatrix exampleKernelMatrix := by
  have hpos : ∀ i j : Fin 3, 0 < exampleKernelMatrix i j := by
    intro i j; fin_cases i <;> fin_cases j <;> norm_num [exampleKernelMatrix]
  rw [isKernelMatrix_iff]
  refine ⟨exampleKernelMatrix_posDef.posSemidef, ⟨fun i j ↦ (hpos i j).le, fun i j ↦ ?_⟩, ?_⟩
  · refine ⟨@Quiver.Hom.toPath (Fin 3) exampleKernelMatrix.toQuiver i j ⟨hpos i j⟩, ?_⟩
    simp [@Quiver.Path.length_toPath (Fin 3) exampleKernelMatrix.toQuiver i j]
  · intro i; fin_cases i <;> norm_num [exampleKernelMatrix]

theorem isUnit_kernelDenoiser_exampleKernelMatrix_det :
    IsUnit (kernelDenoiser exampleKernelMatrix).det := by
  have : StarOrderedRing ℝ := RCLike.toStarOrderedRing
  exact (isUnit_kernelDenoiser_det_iff exampleKernelMatrix_isKernelMatrix).mpr
    exampleKernelMatrix_posDef.det_pos.ne'.isUnit

/-- The kernel denoiser of `exampleKernelMatrix` is nonsymmetric ($W_{0,2} \neq W_{2,0}$). -/
theorem not_isSymm_kernelDenoiser_exampleKernelMatrix :
    ¬ (kernelDenoiser exampleKernelMatrix).IsSymm := by
  intro hsym
  have heq := congr_fun (congr_fun hsym.eq 0) 2
  simp only [transpose_apply, kernelDenoiser_apply exampleKernelMatrix_isKernelMatrix,
    degreeVec_apply, Fin.sum_univ_three] at heq
  norm_num [exampleKernelMatrix] at heq

end ConcreteWitness

end Papers.arxiv_2505_15318
