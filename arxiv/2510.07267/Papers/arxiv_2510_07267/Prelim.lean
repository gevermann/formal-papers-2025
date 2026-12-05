module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Basso, Shirshendu Ganguly, Alistair
   Sinclair, Nikhil Srivastava, Zachary Stier, Thuy-Duong Vuong, "On quantum to classical
   comparison for Davies generators", arXiv:2510.07267 (v1), https://arxiv.org/abs/2510.07267.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07267.Defs

import PaperLib.Analysis.Matrix.SimultaneousHermitianDiag
import PaperLib.Analysis.Matrix.MatrixPinching.Pinching
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Preliminaries for Quantum-to-Classical Comparison of Davies Generators

Spectral-projector, Gibbs-state, KMS inner-product, Bohr-subspace, and Davies-Lindbladian
preliminaries for `arXiv:2510.07267v1` inside `namespace Papers.arxiv_2510_07267`.

## Main declarations

- `linearIndependent_mulVec_of_mul_eigenvectors`, `eigenvalue_multiplicities_AB_BA`
- `eigenspaceProj_isHermitian`, `eigenspaceProj_mul_same`, `eigenspaceProj_mul_ne`,
  `sum_eigenspaceProj_eq_one`, `mul_eigenspaceProj`, `eigenspaceProj_mul`,
  `eigenspaceProj_eq_eigenbasis`, `trace_eigenspaceProj_eq_count`, `trace_eigenspaceProj_pos`
- `gibbsPartition_pos`, `trace_gibbsMat_eq_one`, `gibbsMat_posDef`, `gibbsPow_posDef`,
  `gibbsPow_add`, `gibbsPow_half_eq_cfc_sqrt`, `gibbsPow_quarter_eq_cfc_sqrt`,
  `kmsInner_eq_frobenius_inner`, `kmsNormSq_eq_frobenius_norm_sq`, `qVar_nonneg`
- `mem_subspaceV_mul`, `trace_eq_zero_of_mem_subspaceV`, `kmsInner_eq_zero_of_mem_subspaceV`,
  `daviesGen_mem_subspaceV`, `gibbsPow_mul_eq_smul_mul_gibbsPow`, `mem_subspaceV_zero_iff_commute`
- `kmsInner_daviesGen_symm`, `dirichletFormC_eq_sum_commutator_kmsNormSq`,
  `dirichletForm_eq_sum_commutator_kmsNormSq`, `dirichletForm_sum_bohrProj`, `qVar_sum_bohrProj`,
  `spectralGap_eq_iInf_subspaceSpectralGap`, `subspaceSpectralGap_zero_eq_herm`,
  `spectralGap_eq_hermSpectralGap`, `coherent_kmsInner_re_eq`, `coherent_kmsInner_eq_of_isHermitian`

## Source correspondence

Corresponds to `prelim.tex` (`prop:eigenvalue multiplicities of AB
and BA` through `prop:incoherent term is not important`), `intro.tex` (`eq:kms reversible
condition`, `eq:spectral gap is minimize over all subspace`), and `appendix.tex` (proof of
`prop:dirichlet form as sum of commutators`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2510_07267

section EigenvalueMultiplicities

variable {ι : Type*} [Fintype ι]

/-- Linearly independent `μ`-eigenvectors of `A * B` map via `B *ᵥ ·` to linearly independent
`μ`-eigenvectors of `B * A` for `μ ≠ 0` (`prop:eigenvalue multiplicities of AB and BA`). -/
theorem linearIndependent_mulVec_of_mul_eigenvectors (A B : Matrix ι ι ℂ) {m : ℕ} {μ : ℂ}
    (hμ : μ ≠ 0) {v : Fin m → (ι → ℂ)} (hv_li : LinearIndependent ℂ v)
    (hv_eig : ∀ i, (A * B) *ᵥ v i = μ • v i) :
    LinearIndependent ℂ (fun i ↦ B *ᵥ v i) ∧ ∀ i, (B * A) *ᵥ (B *ᵥ v i) = μ • (B *ᵥ v i) := by
  have heig : ∀ i, (B * A) *ᵥ (B *ᵥ v i) = μ • (B *ᵥ v i) := fun i ↦ by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc B A B, ← Matrix.mulVec_mulVec, hv_eig i,
      Matrix.mulVec_smul]
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, heig⟩
  have hsum : μ • ∑ i : Fin m, c i • v i = 0 := by
    have h0 := congrArg (A *ᵥ ·) hc
    simp only [Matrix.mulVec_zero, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hv_eig, smul_smul] at h0
    rw [Finset.smul_sum]; simp_rw [smul_smul, mul_comm μ]; exact h0
  exact Fintype.linearIndependent_iff.mp hv_li c ((smul_eq_zero.mp hsum).resolve_left hμ)

private lemma finrank_eigenspace_mul_le (A B : Matrix ι ι ℂ) {μ : ℂ} (hμ : μ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (A * B).mulVecLin μ) ≤
      Module.finrank ℂ (Module.End.eigenspace (B * A).mulVecLin μ) := by
  let E₁ := Module.End.eigenspace (A * B).mulVecLin μ
  let E₂ := Module.End.eigenspace (B * A).mulVecLin μ
  let b := Module.finBasis ℂ E₁
  let v : Fin (Module.finrank ℂ E₁) → (ι → ℂ) := fun i ↦ (b i : ι → ℂ)
  have hv_li : LinearIndependent ℂ v :=
    b.linearIndependent.map' (Submodule.subtype E₁) (Submodule.ker_subtype E₁)
  have hv_eig : ∀ i, (A * B) *ᵥ v i = μ • v i := fun i ↦ by
    have h := Module.End.mem_eigenspace_iff.mp (b i).2; rwa [Matrix.mulVecLin_apply] at h
  obtain ⟨hw_li, hw_eig⟩ := linearIndependent_mulVec_of_mul_eigenvectors A B hμ hv_li hv_eig
  let w : Fin (Module.finrank ℂ E₁) → E₂ := fun i ↦
    ⟨B *ᵥ v i, Module.End.mem_eigenspace_iff.mpr (by rw [Matrix.mulVecLin_apply]; exact hw_eig i)⟩
  have hw2 : LinearIndependent ℂ w := hw_li.of_comp (Submodule.subtype E₂)
  have hle := hw2.fintype_card_le_finrank
  rwa [Fintype.card_fin] at hle

/-- Equality of characteristic polynomials, algebraic/geometric multiplicities of nonzero
eigenvalues, nonzero spectra, and traces for `A * B` and `B * A`
(`prop:eigenvalue multiplicities of AB and BA`). -/
theorem eigenvalue_multiplicities_AB_BA [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    (A * B).charpoly = (B * A).charpoly ∧
      (∀ μ : ℂ, μ ≠ 0 →
        (A * B).charpoly.rootMultiplicity μ = (B * A).charpoly.rootMultiplicity μ) ∧
      (∀ μ : ℂ, μ ≠ 0 →
        Module.finrank ℂ (Module.End.eigenspace (A * B).mulVecLin μ) =
          Module.finrank ℂ (Module.End.eigenspace (B * A).mulVecLin μ)) ∧
      (∀ μ : ℂ, μ ≠ 0 →
        (Module.End.HasEigenvalue (A * B).mulVecLin μ ↔
          Module.End.HasEigenvalue (B * A).mulVecLin μ)) ∧
      (A * B).trace = (B * A).trace := by
  have hchar := Matrix.charpoly_mul_comm A B
  have hfin : ∀ μ : ℂ, μ ≠ 0 →
      Module.finrank ℂ (Module.End.eigenspace (A * B).mulVecLin μ) =
        Module.finrank ℂ (Module.End.eigenspace (B * A).mulVecLin μ) := fun μ hμ ↦
    le_antisymm (finrank_eigenspace_mul_le A B hμ) (finrank_eigenspace_mul_le B A hμ)
  refine ⟨hchar, fun μ _ ↦ by rw [hchar], hfin, fun μ hμ ↦ ?_, Matrix.trace_mul_comm A B⟩
  simp only [Module.End.hasEigenvalue_iff, ne_eq, ← Submodule.finrank_eq_zero, hfin μ hμ]

end EigenvalueMultiplicities

section SpectralProjectors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma eigenspaceProj_eq_matrix (H : Matrix ι ι ℂ) (μ : ℝ) :
    eigenspaceProj H μ = PaperLib.Matrix.eigenspaceProj H μ := by
  rw [eigenspaceProj_def, ← PaperLib.Matrix.eigenspaceProj_def]

/-- Every spectral projector `eigenspaceProj H μ` is Hermitian. -/
lemma eigenspaceProj_isHermitian (H : Matrix ι ι ℂ) (μ : ℝ) :
    (eigenspaceProj H μ).IsHermitian := by
  rw [eigenspaceProj_eq_matrix]; exact PaperLib.Matrix.isHermitian_eigenspaceProj H μ

/-- Conjugate-transpose invariance of `eigenspaceProj H μ`. -/
@[simp] lemma eigenspaceProj_conjTranspose (H : Matrix ι ι ℂ) (μ : ℝ) :
    (eigenspaceProj H μ)ᴴ = eigenspaceProj H μ := (eigenspaceProj_isHermitian H μ).eq

/-- Idempotence `Π_μ * Π_μ = Π_μ` of spectral projectors. -/
@[simp] lemma eigenspaceProj_mul_same (H : Matrix ι ι ℂ) (μ : ℝ) :
    eigenspaceProj H μ * eigenspaceProj H μ = eigenspaceProj H μ := by
  rw [eigenspaceProj_eq_matrix]; exact PaperLib.Matrix.eigenspaceProj_mul_self H μ

/-- Mutual orthogonality `Π_μ * Π_ν = 0` for distinct real parameters `μ ≠ ν`. -/
lemma eigenspaceProj_mul_ne (H : Matrix ι ι ℂ) {μ ν : ℝ} (h : μ ≠ ν) :
    eigenspaceProj H μ * eigenspaceProj H ν = 0 := by
  rw [eigenspaceProj_eq_matrix, eigenspaceProj_eq_matrix]
  exact PaperLib.Matrix.eigenspaceProj_mul_eigenspaceProj_of_ne H h

/-- Spectral projectors vanish outside `specFinset H`. -/
lemma eigenspaceProj_eq_zero_of_notMem {H : Matrix ι ι ℂ} {μ : ℝ} (hμ : μ ∉ specFinset H) :
    eigenspaceProj H μ = 0 := by
  by_cases hH : H.IsHermitian
  · rw [eigenspaceProj_eq_matrix]
    refine PaperLib.Matrix.eigenspaceProj_eq_zero_of_notMem_spectrum ?_
    rw [hH.spectrum_real_eq_range_eigenvalues]
    rintro ⟨i, rfl⟩; exact hμ ((mem_specFinset_iff hH _).mpr ⟨i, rfl⟩)
  · rw [eigenspaceProj_def]
    exact cfc_apply_of_not_predicate H (mt Matrix.isHermitian_iff_isSelfAdjoint.mpr hH)

/-- Resolution of the identity `∑ μ ∈ specFinset H, Π_μ = 1` for Hermitian `H`. -/
lemma sum_eigenspaceProj_eq_one {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∑ μ ∈ specFinset H, eigenspaceProj H μ = 1 := by
  simp only [eigenspaceProj_eq_matrix]
  refine PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH ?_
  rw [hH.spectrum_real_eq_range_eigenvalues]
  rintro _ ⟨i, rfl⟩; exact Finset.mem_coe.mpr ((mem_specFinset_iff hH _).mpr ⟨i, rfl⟩)

/-- Left eigenvalue absorption `H * Π_μ = μ • Π_μ` for Hermitian `H`. -/
lemma mul_eigenspaceProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    H * eigenspaceProj H μ = (μ : ℂ) • eigenspaceProj H μ := by
  rw [eigenspaceProj_eq_matrix]; exact PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH μ

/-- Right eigenvalue absorption `Π_μ * H = μ • Π_μ` for Hermitian `H`. -/
lemma eigenspaceProj_mul {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    eigenspaceProj H μ * H = (μ : ℂ) • eigenspaceProj H μ := by
  rw [eigenspaceProj_eq_matrix]; exact PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH μ

private lemma eq_eigenbasis_conj {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (E i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  calc H = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * H *
          ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(isEigenbasisOf_iff _ _ _).mp hU]

/-- Any matrix possessing a real unitary eigenbasis is Hermitian. -/
lemma isHermitian_of_isEigenbasisOf {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ}
    {E : ι → ℝ} (hU : IsEigenbasisOf H U E) : H.IsHermitian := by
  have hD : (Matrix.diagonal (fun i ↦ (E i : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [eq_eigenbasis_conj hU]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix ι ι ℂ)ᴴ hD

/-- Spectral projectors expressed in any orthonormal eigenbasis of `H`. -/
lemma eigenspaceProj_eq_eigenbasis {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ}
    {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (μ : ℝ) :
    eigenspaceProj H μ = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ if E i = μ then (1 : ℂ) else 0) * (U : Matrix ι ι ℂ)ᴴ := by
  have hD : (Matrix.diagonal (RCLike.ofReal ∘ E : ι → ℂ)).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [eigenspaceProj_eq_matrix, eq_eigenbasis_conj hU]
  change PaperLib.Matrix.eigenspaceProj ((U : Matrix ι ι ℂ) *
    Matrix.diagonal (RCLike.ofReal ∘ E) * star (U : Matrix ι ι ℂ)) μ = _
  rw [PaperLib.Matrix.IsHermitian.eigenspaceProj_unitary_conj hD U μ,
    PaperLib.Matrix.eigenspaceProj_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : E i = μ <;> simp [hi]
  · simp [hij]

/-- The trace of `eigenspaceProj H μ` equals the multiplicity of `μ` in `specMultiset H`. -/
lemma trace_eigenspaceProj_eq_count {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    (eigenspaceProj H μ).trace = (Multiset.count μ (specMultiset H) : ℂ) := by
  rw [eigenspaceProj_def, hH.trace_cfc, specMultiset_eq_map hH]
  trans ((Finset.univ.filter fun i ↦ hH.eigenvalues i = μ).card : ℂ)
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : hH.eigenvalues i = μ <;> simp [hi]
  · rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 2; ext i; simp [eq_comm]

/-- For `μ ∈ specFinset H`, the projector trace `(eigenspaceProj H μ).trace.re` is positive. -/
lemma trace_eigenspaceProj_pos {H : Matrix ι ι ℂ} {μ : ℝ} (hμ : μ ∈ specFinset H) :
    0 < (eigenspaceProj H μ).trace.re := by
  have hH : H.IsHermitian := by
    by_contra h; simp [specFinset_def, h] at hμ
  rw [trace_eigenspaceProj_eq_count hH μ, Complex.natCast_re, Nat.cast_pos, Multiset.count_pos,
    specMultiset_eq_map hH, Multiset.mem_map]
  obtain ⟨i, hi⟩ := (mem_specFinset_iff hH μ).mp hμ
  exact ⟨i, Finset.mem_univ i, hi⟩

end SpectralProjectors

section GibbsAndKMS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isEigenbasisOf_eigenvectorUnitary {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    IsEigenbasisOf H hH.eigenvectorUnitary hH.eigenvalues := by
  rw [isEigenbasisOf_iff]
  have hst := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hst
  have hU1 : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  conv_lhs => arg 1; arg 2; rw [hst]
  simp only [← Matrix.mul_assoc, hU1, Matrix.one_mul]
  simp only [Matrix.mul_assoc, hU1, Matrix.mul_one]; rfl

private lemma exp_neg_smul_eq_eigenbasis {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ}
    {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (c : ℝ) :
    NormedSpace.exp (-(c • H)) = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ (Real.exp (-c * E i) : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 := (Matrix.mem_unitaryGroup_iff').mp U.2
  have hunit : IsUnit (U : Matrix ι ι ℂ) := ⟨⟨U, (U : Matrix ι ι ℂ)ᴴ, hUU, hUhU⟩, rfl⟩
  have hinv : (U : Matrix ι ι ℂ)⁻¹ = (U : Matrix ι ι ℂ)ᴴ := Matrix.inv_eq_right_inv hUU
  have hH_eq : -(c • H) = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ ((-c * E i : ℝ) : ℂ)) *
      (U : Matrix ι ι ℂ)⁻¹ := by
    rw [hinv]; conv_lhs => rw [eq_eigenbasis_conj hU]
    rw [← neg_smul, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij, Complex.real_smul, mul_comm]
  rw [hH_eq, Matrix.exp_conj _ _ hunit, hinv, Matrix.exp_diagonal]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]
  · simp [hij]

private lemma exp_neg_smul_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) :
    (NormedSpace.exp (-(c • H))).IsHermitian := ((hH.smul (IsSelfAdjoint.all c)).neg).exp

private lemma exp_neg_smul_posDef {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (c : ℝ) :
    (NormedSpace.exp (-(c • H))).PosDef := by
  let E := NormedSpace.exp ((1 / 2 : ℝ) • -(c • H))
  have hEh : E.IsHermitian := ((hH.smul (IsSelfAdjoint.all c)).neg.smul (IsSelfAdjoint.all _)).exp
  have hpos := Matrix.PosDef.conjTranspose_mul_self E
    (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp _))
  rwa [hEh.eq, ← Matrix.exp_eq_mul_exp_half] at hpos

/-- Positivity of `gibbsPartition H β` for Hermitian `H` on nonempty `ι`. -/
lemma gibbsPartition_pos [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < gibbsPartition H β := by
  rw [gibbsPartition_def]
  exact (Complex.lt_def.mp
    (Matrix.IsHermitian.trace_exp_pos ((hH.smul (IsSelfAdjoint.all β)).neg))).1

/-- Unit trace `(gibbsMat H β).trace = 1` of the quantum Gibbs state. -/
lemma trace_gibbsMat_eq_one [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H β).trace = 1 := by
  have him : (NormedSpace.exp (-(β • H))).trace.im = 0 := by
    have htr : star (NormedSpace.exp (-(β • H))).trace = (NormedSpace.exp (-(β • H))).trace := by
      rw [← Matrix.trace_conjTranspose, (exp_neg_smul_isHermitian hH β).eq]
    have h := congrArg Complex.im htr
    simp only [Complex.star_def, Complex.conj_im] at h; linarith
  have hre : (NormedSpace.exp (-(β • H))).trace = (gibbsPartition H β : ℂ) :=
    Complex.ext (gibbsPartition_def H β).symm (by simp [him])
  rw [gibbsMat_def, Matrix.trace_smul, hre, Complex.real_smul, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (gibbsPartition_pos hH β).ne')

/-- The quantum Gibbs state `gibbsMat H β` is Hermitian. -/
lemma gibbsMat_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H β).IsHermitian := by
  rw [gibbsMat_def]; exact (exp_neg_smul_isHermitian hH β).smul (IsSelfAdjoint.all _)

/-- The quantum Gibbs state `gibbsMat H β` is positive definite. -/
lemma gibbsMat_posDef [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (gibbsMat H β).PosDef := by
  rw [gibbsMat_def, ← Complex.coe_smul]
  exact (exp_neg_smul_posDef hH β).smul
    (Complex.zero_lt_real.mpr (inv_pos.mpr (gibbsPartition_pos hH β)))

/-- Every real Gibbs power `gibbsPow H β m` is Hermitian. -/
lemma gibbsPow_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m : ℝ) :
    (gibbsPow H β m).IsHermitian := by
  rw [gibbsPow_def]; exact (exp_neg_smul_isHermitian hH (m * β)).smul (IsSelfAdjoint.all _)

/-- Every real Gibbs power `gibbsPow H β m` is positive definite. -/
lemma gibbsPow_posDef [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m : ℝ) :
    (gibbsPow H β m).PosDef := by
  rw [gibbsPow_def, ← Complex.coe_smul]
  exact (exp_neg_smul_posDef hH (m * β)).smul
    (Complex.zero_lt_real.mpr (Real.rpow_pos_of_pos (gibbsPartition_pos hH β) (-m)))

/-- Zeroth power `gibbsPow H β 0 = 1`. -/
@[simp] lemma gibbsPow_zero (H : Matrix ι ι ℂ) (β : ℝ) : gibbsPow H β 0 = 1 := by
  simp [gibbsPow_def]

/-- First power `gibbsPow H β 1 = gibbsMat H β`. -/
@[simp] lemma gibbsPow_one (H : Matrix ι ι ℂ) (β : ℝ) : gibbsPow H β 1 = gibbsMat H β := by
  simp [gibbsPow_def, gibbsMat_def, Real.rpow_neg_one]

/-- Exponent addition law `gibbsPow H β (m₁ + m₂) = gibbsPow H β m₁ * gibbsPow H β m₂`. -/
lemma gibbsPow_add {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m₁ m₂ : ℝ) :
    gibbsPow H β (m₁ + m₂) = gibbsPow H β m₁ * gibbsPow H β m₂ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Subsingleton.elim _ _
  have hZ := gibbsPartition_pos hH β
  simp only [gibbsPow_def]
  rw [neg_add, Real.rpow_add hZ, add_mul, add_smul, neg_add,
    Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).neg_left.smul_right _).neg_right,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (gibbsPartition H β ^ (-m₁))]

/-- Square of `ρ^{1/2}` equals `ρ`. -/
lemma gibbsPow_half_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPow H β (1 / 2) * gibbsPow H β (1 / 2) = gibbsMat H β := by
  rw [← gibbsPow_add hH β (1 / 2) (1 / 2)]; norm_num

/-- Square of `ρ^{1/4}` equals `ρ^{1/2}`. -/
lemma gibbsPow_quarter_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPow H β (1 / 4) * gibbsPow H β (1 / 4) = gibbsPow H β (1 / 2) := by
  rw [← gibbsPow_add hH β (1 / 4) (1 / 4)]; norm_num

/-- `gibbsPow H β (1 / 2)` equals the CFC square root of `gibbsMat H β`. -/
lemma gibbsPow_half_eq_cfc_sqrt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPow H β (1 / 2) = CFC.sqrt (gibbsMat H β) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Subsingleton.elim _ _
  exact (CFC.sqrt_unique (gibbsPow_half_sq hH β)
    (Matrix.nonneg_iff_posSemidef.mpr (gibbsPow_posDef hH β (1 / 2)).posSemidef)).symm

/-- `gibbsPow H β (1 / 4)` equals the CFC square root of `gibbsPow H β (1 / 2)`. -/
lemma gibbsPow_quarter_eq_cfc_sqrt {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    gibbsPow H β (1 / 4) = CFC.sqrt (gibbsPow H β (1 / 2)) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact Subsingleton.elim _ _
  exact (CFC.sqrt_unique (gibbsPow_quarter_sq hH β)
    (Matrix.nonneg_iff_posSemidef.mpr (gibbsPow_posDef hH β (1 / 4)).posSemidef)).symm

/-- Every Gibbs power `gibbsPow H β m` commutes with `H`. -/
lemma commute_gibbsPow_H (H : Matrix ι ι ℂ) (β m : ℝ) : Commute (gibbsPow H β m) H := by
  rw [gibbsPow_def]; exact (((Commute.refl H).smul_left (m * β)).neg_left.exp_left).smul_left _

/-- The Gibbs state `gibbsMat H β` commutes with `H`. -/
lemma commute_gibbsMat_H (H : Matrix ι ι ℂ) (β : ℝ) : Commute (gibbsMat H β) H := by
  rw [← gibbsPow_one H β]; exact commute_gibbsPow_H H β 1

/-- Real Gibbs powers expressed in any orthonormal eigenbasis of `H`. -/
lemma gibbsPow_eq_eigenbasis {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (β m : ℝ) :
    gibbsPow H β m = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun i ↦ ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E i) : ℝ) : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
  rw [gibbsPow_def, exp_neg_smul_eq_eigenbasis hU (m * β)]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, Complex.real_smul]
    push_cast; ring
  · simp [hij]

/-- Spectral projector absorption `gibbsPow H β m * Π_μ = (Z^{-m} e^{-β m μ}) • Π_μ`. -/
lemma gibbsPow_mul_eigenspaceProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m μ : ℝ) :
    gibbsPow H β m * eigenspaceProj H μ =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * μ) : ℝ) : ℂ) • eigenspaceProj H μ := by
  have hU := isEigenbasisOf_eigenvectorUnitary hH
  have hUhU : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
      (hH.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2
  rw [gibbsPow_eq_eigenbasis hU β m, eigenspaceProj_eq_eigenbasis hU μ]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ, hUhU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  rw [← Matrix.mul_smul, ← Matrix.smul_mul]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; by_cases hi : hH.eigenvalues i = μ <;> simp [hi]
  · simp [hij]

/-- Right spectral projector absorption `Π_μ * gibbsPow H β m = (Z^{-m} e^{-β m μ}) • Π_μ`. -/
lemma eigenspaceProj_mul_gibbsPow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m μ : ℝ) :
    eigenspaceProj H μ * gibbsPow H β m =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * μ) : ℝ) : ℂ) • eigenspaceProj H μ := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute
    (commute_gibbsPow_H H β m).symm μ
  rw [← eigenspaceProj_eq_matrix] at hc
  rw [hc.eq, gibbsPow_mul_eigenspaceProj hH β m μ]

/-- Spectral projector absorption for `gibbsMat H β`. -/
lemma gibbsMat_mul_eigenspaceProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β μ : ℝ) :
    gibbsMat H β * eigenspaceProj H μ =
      (((gibbsPartition H β)⁻¹ * Real.exp (-β * μ) : ℝ) : ℂ) • eigenspaceProj H μ := by
  simpa [gibbsPow_one, Real.rpow_neg_one] using gibbsPow_mul_eigenspaceProj hH β 1 μ

/-- Right spectral projector absorption for `gibbsMat H β`. -/
lemma eigenspaceProj_mul_gibbsMat {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β μ : ℝ) :
    eigenspaceProj H μ * gibbsMat H β =
      (((gibbsPartition H β)⁻¹ * Real.exp (-β * μ) : ℝ) : ℂ) • eigenspaceProj H μ := by
  simpa [gibbsPow_one, Real.rpow_neg_one] using eigenspaceProj_mul_gibbsPow hH β 1 μ

/-- Additivity of `kmsInner` in its first argument. -/
lemma kmsInner_add_left (H : Matrix ι ι ℂ) (β : ℝ) (A₁ A₂ B : Matrix ι ι ℂ) :
    kmsInner H β (A₁ + A₂) B = kmsInner H β A₁ B + kmsInner H β A₂ B := by
  simp only [kmsInner_def, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]

/-- Additivity of `kmsInner` in its second argument. -/
lemma kmsInner_add_right (H : Matrix ι ι ℂ) (β : ℝ) (A B₁ B₂ : Matrix ι ι ℂ) :
    kmsInner H β A (B₁ + B₂) = kmsInner H β A B₁ + kmsInner H β A B₂ := by
  simp only [kmsInner_def, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.trace_add]

/-- Left `ℂ`-linearity of `kmsInner`. -/
lemma kmsInner_smul_left (H : Matrix ι ι ℂ) (β : ℝ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    kmsInner H β (c • A) B = c * kmsInner H β A B := by
  simp only [kmsInner_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- Right conjugate-linearity of `kmsInner`. -/
lemma kmsInner_smul_right (H : Matrix ι ι ℂ) (β : ℝ) (c : ℂ) (A B : Matrix ι ι ℂ) :
    kmsInner H β A (c • B) = star c * kmsInner H β A B := by
  simp only [kmsInner_def, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]

/-- Left finite-sum distribution for `kmsInner`. -/
lemma kmsInner_sum_left {κ : Type*} (s : Finset κ) (H : Matrix ι ι ℂ) (β : ℝ)
    (f : κ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) :
    kmsInner H β (∑ k ∈ s, f k) B = ∑ k ∈ s, kmsInner H β (f k) B := by
  simp only [kmsInner_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]

/-- Right finite-sum distribution for `kmsInner`. -/
lemma kmsInner_sum_right {κ : Type*} (s : Finset κ) (H : Matrix ι ι ℂ) (β : ℝ)
    (A : Matrix ι ι ℂ) (g : κ → Matrix ι ι ℂ) :
    kmsInner H β A (∑ k ∈ s, g k) = ∑ k ∈ s, kmsInner H β A (g k) := by
  simp only [kmsInner_def, Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.trace_sum]

/-- Symmetric trace expression `tr((ρ^{1/4} A ρ^{1/4}) (ρ^{1/4} B ρ^{1/4})^†)` for `kmsInner`. -/
lemma kmsInner_eq_trace_quarter {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A B : Matrix ι ι ℂ) :
    kmsInner H β A B = ((gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)) *
      (gibbsPow H β (1 / 4) * B * gibbsPow H β (1 / 4))ᴴ).trace := by
  have hQ := (gibbsPow_isHermitian hH β (1 / 4)).eq
  rw [kmsInner_def, ← gibbsPow_quarter_sq hH β]
  simp only [Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (gibbsPow H β (1 / 4))]
  simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- `kmsInner H β A B` equals the Frobenius inner product of `ρ^{1/4} B ρ^{1/4}` and
`ρ^{1/4} A ρ^{1/4}`. -/
theorem kmsInner_eq_frobenius_inner {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A B : Matrix ι ι ℂ) :
    kmsInner H β A B = ⟪gibbsPow H β (1 / 4) * B * gibbsPow H β (1 / 4),
      gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)⟫_ℂ := by
  rw [kmsInner_eq_trace_quarter hH β A B, Matrix.trace_mul_comm,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]

open scoped Matrix.Norms.Frobenius in
/-- `kmsNormSq H β A` equals the squared Frobenius norm `‖ρ^{1/4} A ρ^{1/4}‖^2`. -/
theorem kmsNormSq_eq_frobenius_norm_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A : Matrix ι ι ℂ) :
    kmsNormSq H β A = ‖gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)‖ ^ 2 := by
  rw [kmsNormSq_def, kmsInner_eq_frobenius_inner hH β A A, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow]
  exact RCLike.ofReal_re (K := ℂ) _

/-- Conjugate symmetry `⟨B, A⟩_ρ = conj ⟨A, B⟩_ρ` of the KMS inner product. -/
theorem kmsInner_symm_herm {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A B : Matrix ι ι ℂ) : kmsInner H β B A = star (kmsInner H β A B) := by
  open scoped Matrix.Norms.Frobenius in
  rw [kmsInner_eq_frobenius_inner hH β B A, kmsInner_eq_frobenius_inner hH β A B,
    Complex.star_def, inner_conj_symm]

/-- `kmsInner H β A A` has zero imaginary part. -/
lemma kmsInner_self_im_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A : Matrix ι ι ℂ) : (kmsInner H β A A).im = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [kmsInner_eq_frobenius_inner hH β A A, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow]
  exact RCLike.ofReal_im (K := ℂ) (‖gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)‖ ^ 2)

/-- Nonnegativity of `⟨A, A⟩_ρ` (`0 ≤ (kmsInner H β A A).re`). -/
theorem kmsInner_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (A : Matrix ι ι ℂ) :
    0 ≤ (kmsInner H β A A).re := by
  open scoped Matrix.Norms.Frobenius in
  rw [kmsInner_eq_frobenius_inner hH β A A, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow]
  calc 0 ≤ ‖gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)‖ ^ 2 := sq_nonneg _
    _ = _ := (RCLike.ofReal_re (K := ℂ) _).symm

/-- Nonnegativity of the squared KMS norm `kmsNormSq H β A`. -/
lemma kmsNormSq_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (A : Matrix ι ι ℂ) :
    0 ≤ kmsNormSq H β A := by
  rw [kmsNormSq_def]; exact kmsInner_nonneg hH β A

private lemma trace_gibbsMat_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (f : Matrix ι ι ℂ) : (gibbsMat H β * fᴴ).trace = star (gibbsMat H β * f).trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    (gibbsMat_isHermitian hH β).eq]

/-- The complex expression defining `qVar H β f` has zero imaginary part. -/
lemma qVar_im_eq_zero {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (f : Matrix ι ι ℂ) :
    (kmsInner H β f f - (gibbsMat H β * f).trace * (gibbsMat H β * fᴴ).trace).im = 0 := by
  rw [trace_gibbsMat_conjTranspose hH β f, Complex.sub_im, kmsInner_self_im_eq_zero hH β f,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_im, sub_zero]

/-- Nonnegativity `0 ≤ qVar H β f` of the quantum variance. -/
theorem qVar_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (f : Matrix ι ι ℂ) :
    0 ≤ qVar H β f := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [qVar_def, Subsingleton.elim f 0, kmsInner_def]
  let c : ℂ := (gibbsMat H β * f).trace
  have h1 := trace_gibbsMat_conjTranspose hH β f
  have hk1f : kmsInner H β 1 f = star c := by
    rw [kmsInner_def, Matrix.mul_one, gibbsPow_half_sq hH β, h1]
  have hkf1 : kmsInner H β f 1 = c := by
    rw [kmsInner_def, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, gibbsPow_half_sq hH β]
  have hk11 : kmsInner H β 1 1 = 1 := by
    rw [kmsInner_def, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one,
      gibbsPow_half_sq hH β, trace_gibbsMat_eq_one hH β]
  have hsub : kmsInner H β (f - c • 1) (f - c • 1) =
      kmsInner H β f f - (gibbsMat H β * f).trace * (gibbsMat H β * fᴴ).trace := by
    rw [sub_eq_add_neg, kmsInner_add_left, kmsInner_add_right, kmsInner_add_right,
      ← neg_one_smul ℂ (c • 1)]
    simp only [kmsInner_smul_left, kmsInner_smul_right]
    rw [hk1f, hkf1, hk11, h1]
    simp only [c, Complex.star_def, map_neg, map_one]; ring
  rw [qVar_def, ← hsub]; exact kmsInner_nonneg hH β (f - c • 1)

end GibbsAndKMS

section BohrSubspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetry `-ω ∈ bohrFreqs H ↔ ω ∈ bohrFreqs H` of Bohr frequencies. -/
lemma neg_mem_bohrFreqs_iff (H : Matrix ι ι ℂ) (ω : ℝ) :
    -ω ∈ bohrFreqs H ↔ ω ∈ bohrFreqs H := by
  simp only [mem_bohrFreqs_iff]
  constructor <;> rintro ⟨e₁, h₁, e₂, h₂, he⟩ <;> exact ⟨e₂, h₂, e₁, h₁, by linarith⟩

/-- Zero is a Bohr frequency on any nonempty Hilbert space when `H` is Hermitian. -/
lemma zero_mem_bohrFreqs [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (0 : ℝ) ∈ bohrFreqs H :=
  (mem_bohrFreqs_iff H 0).mpr ⟨hH.eigenvalues (Classical.arbitrary ι),
    (mem_specFinset_iff hH _).mpr ⟨_, rfl⟩, hH.eigenvalues (Classical.arbitrary ι),
    (mem_specFinset_iff hH _).mpr ⟨_, rfl⟩, sub_self _⟩

/-- Conjugate transpose symmetry `(bohrProj H ω S)ᴴ = bohrProj H (-ω) (Sᴴ)`. -/
lemma bohrProj_conjTranspose (H : Matrix ι ι ℂ) (ω : ℝ) (S : Matrix ι ι ℂ) :
    (bohrProj H ω S)ᴴ = bohrProj H (-ω) (Sᴴ) := by
  simp only [bohrProj_def, Matrix.conjTranspose_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h : e₂ - e₁ = ω
  · have h' : e₁ - e₂ = -ω := by linarith
    simp [h, h', Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · have h' : e₁ - e₂ ≠ -ω := fun hc ↦ h (by linarith)
    simp [h, h']

/-- Bohr projection vanishes when `ω ∉ bohrFreqs H`. -/
lemma bohrProj_eq_zero_of_notMem {H : Matrix ι ι ℂ} {ω : ℝ} (hω : ω ∉ bohrFreqs H)
    (f : Matrix ι ι ℂ) : bohrProj H ω f = 0 := by
  rw [bohrProj_def]
  refine Finset.sum_eq_zero fun e₁ h₁ ↦ Finset.sum_eq_zero fun e₂ h₂ ↦ ?_
  simp [show e₁ - e₂ ≠ ω from fun he ↦ hω ((mem_bohrFreqs_iff H ω).mpr ⟨e₁, h₁, e₂, h₂, he⟩)]

private lemma proj_sandwich_mul (H : Matrix ι ι ℂ) (e₁ e₂ d₁ d₂ : ℝ) (f : Matrix ι ι ℂ) :
    eigenspaceProj H e₁ * (eigenspaceProj H d₁ * f * eigenspaceProj H d₂) * eigenspaceProj H e₂ =
      if e₁ = d₁ ∧ d₂ = e₂ then eigenspaceProj H e₁ * f * eigenspaceProj H e₂ else 0 := by
  by_cases h1 : e₁ = d₁
  · subst h1; by_cases h2 : d₂ = e₂
    · subst h2; simp only [and_self, ↓reduceIte]
      rw [← Matrix.mul_assoc (eigenspaceProj H e₁), ← Matrix.mul_assoc (eigenspaceProj H e₁),
        eigenspaceProj_mul_same, Matrix.mul_assoc (eigenspaceProj H e₁ * f),
        eigenspaceProj_mul_same]
    · simp only [h2, and_false, ↓reduceIte, Matrix.mul_assoc]
      rw [eigenspaceProj_mul_ne H h2, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero]
  · simp only [h1, false_and, ↓reduceIte, ← Matrix.mul_assoc, eigenspaceProj_mul_ne H h1,
      Matrix.zero_mul]

/-- Orthogonality and idempotence `bohrProj H ω₁ (bohrProj H ω₂ f)` of Bohr projectors. -/
lemma bohrProj_bohrProj (H : Matrix ι ι ℂ) (ω₁ ω₂ : ℝ) (f : Matrix ι ι ℂ) :
    bohrProj H ω₁ (bohrProj H ω₂ f) = if ω₁ = ω₂ then bohrProj H ω₁ f else 0 := by
  simp only [bohrProj_def]
  have hinner : ∀ e₁ ∈ specFinset H, ∀ e₂ ∈ specFinset H,
      (∑ d₁ ∈ specFinset H, ∑ d₂ ∈ specFinset H, eigenspaceProj H e₁ *
        (if d₁ - d₂ = ω₂ then eigenspaceProj H d₁ * f * eigenspaceProj H d₂ else 0) *
        eigenspaceProj H e₂) =
        if e₁ - e₂ = ω₂ then eigenspaceProj H e₁ * f * eigenspaceProj H e₂ else 0 := by
    intro e₁ he₁ e₂ he₂
    rw [Finset.sum_eq_single e₁, Finset.sum_eq_single e₂]
    · by_cases h2 : e₁ - e₂ = ω₂
      · simp [h2, proj_sandwich_mul]
      · simp [h2]
    · intro d₂ _ hd₂; by_cases h2 : e₁ - d₂ = ω₂ <;> simp [h2, proj_sandwich_mul, hd₂]
    · exact fun hnot ↦ absurd he₂ hnot
    · intro d₁ _ hd₁
      refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      by_cases h2 : d₁ - d₂ = ω₂ <;> simp [h2, proj_sandwich_mul, hd₁.symm]
    · exact fun hnot ↦ absurd he₁ hnot
  by_cases hω : ω₁ = ω₂
  · subst hω; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
    by_cases h1 : e₁ - e₂ = ω₁
    · simp only [h1, ↓reduceIte, Matrix.mul_sum, Matrix.sum_mul]
      rw [hinner e₁ he₁ e₂ he₂]; simp [h1]
    · simp [h1]
  · simp only [hω, ↓reduceIte]
    refine Finset.sum_eq_zero fun e₁ he₁ ↦ Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
    by_cases h1 : e₁ - e₂ = ω₁
    · simp only [h1, ↓reduceIte, Matrix.mul_sum, Matrix.sum_mul, hinner e₁ he₁ e₂ he₂]
      simp [hω]
    · simp [h1]

/-- Idempotence `bohrProj H ω (bohrProj H ω f) = bohrProj H ω f`. -/
@[simp] lemma bohrProj_idempotent (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    bohrProj H ω (bohrProj H ω f) = bohrProj H ω f := by simp [bohrProj_bohrProj]

/-- `bohrProj H ω f` always lies in `subspaceV H ω`. -/
lemma bohrProj_mem_subspaceV (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    bohrProj H ω f ∈ subspaceV H ω := (mem_subspaceV_iff H ω _).mpr ⟨f, rfl⟩

/-- Membership characterization `f ∈ subspaceV H ω ↔ bohrProj H ω f = f`. -/
lemma mem_subspaceV_iff_bohrProj_eq (H : Matrix ι ι ℂ) (ω : ℝ) (f : Matrix ι ι ℂ) :
    f ∈ subspaceV H ω ↔ bohrProj H ω f = f :=
  ⟨fun h ↦ let ⟨g, hg⟩ := (mem_subspaceV_iff H ω f).mp h; hg ▸ bohrProj_idempotent H ω g,
   fun h ↦ (mem_subspaceV_iff H ω f).mpr ⟨f, h⟩⟩

/-- If `f ∈ subspaceV H ω`, then `bohrProj H ω f = f`. -/
lemma bohrProj_subspaceV {H : Matrix ι ι ℂ} {ω : ℝ} {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    bohrProj H ω f = f := (mem_subspaceV_iff_bohrProj_eq H ω f).mp hf

/-- Conjugate transpose maps `subspaceV H ω` into `subspaceV H (-ω)`. -/
lemma conjTranspose_mem_subspaceV {H : Matrix ι ι ℂ} {ω : ℝ} {f : Matrix ι ι ℂ}
    (hf : f ∈ subspaceV H ω) : fᴴ ∈ subspaceV H (-ω) := by
  rw [mem_subspaceV_iff_bohrProj_eq, ← Matrix.conjTranspose_conjTranspose f,
    ← bohrProj_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simp [bohrProj_subspaceV hf]

private lemma proj_mul_proj_mem_subspaceV (H : Matrix ι ι ℂ) {e₁ e₂ : ℝ} (f : Matrix ι ι ℂ) :
    eigenspaceProj H e₁ * f * eigenspaceProj H e₂ ∈ subspaceV H (e₁ - e₂) := by
  rw [mem_subspaceV_iff_bohrProj_eq, bohrProj_def]
  by_cases he₁ : e₁ ∈ specFinset H <;> by_cases he₂ : e₂ ∈ specFinset H
  · rw [Finset.sum_eq_single e₁, Finset.sum_eq_single e₂]
    · simp only [↓reduceIte, proj_sandwich_mul, and_self]
    · intro d₂ _ hd₂; simp [show e₁ - d₂ ≠ e₁ - e₂ from fun h ↦ hd₂ (by linarith)]
    · exact fun hnot ↦ absurd he₂ hnot
    · intro d₁ _ hd₁; refine Finset.sum_eq_zero fun d₂ _ ↦ ?_
      by_cases h2 : d₁ - d₂ = e₁ - e₂ <;> simp [h2, proj_sandwich_mul, hd₁]
    · exact fun hnot ↦ absurd he₁ hnot
  all_goals simp [eigenspaceProj_eq_zero_of_notMem, he₁, he₂]

/-- Product rule (`prop:product rule`): `f ∈ V_ω → g ∈ V_{ω'} → f * g ∈ V_{ω + ω'}`. -/
theorem mem_subspaceV_mul {H : Matrix ι ι ℂ} {ω ω' : ℝ} {f g : Matrix ι ι ℂ}
    (hf : f ∈ subspaceV H ω) (hg : g ∈ subspaceV H ω') : f * g ∈ subspaceV H (ω + ω') := by
  rw [← bohrProj_subspaceV hf, ← bohrProj_subspaceV hg]
  simp only [bohrProj_def]
  rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun e₁ _ ↦ ?_
  rw [Finset.sum_mul]; refine Submodule.sum_mem _ fun e₂ _ ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun d₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Submodule.sum_mem _ fun d₂ _ ↦ ?_
  by_cases h1 : e₁ - e₂ = ω <;> by_cases h2 : d₁ - d₂ = ω'
  · simp only [h1, h2, ↓reduceIte]
    by_cases hed : e₂ = d₁
    · subst hed
      have hp := proj_mul_proj_mem_subspaceV H (f * eigenspaceProj H e₂ * g) (e₁ := e₁) (e₂ := d₂)
      rw [show e₁ - d₂ = ω + ω' by linarith] at hp
      have hprod : (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) *
          (eigenspaceProj H e₂ * g * eigenspaceProj H d₂) =
          eigenspaceProj H e₁ * (f * eigenspaceProj H e₂ * g) * eigenspaceProj H d₂ := by
        calc (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) *
              (eigenspaceProj H e₂ * g * eigenspaceProj H d₂)
            = eigenspaceProj H e₁ * f * (eigenspaceProj H e₂ * eigenspaceProj H e₂) *
                (g * eigenspaceProj H d₂) := by simp only [Matrix.mul_assoc]
          _ = eigenspaceProj H e₁ * (f * eigenspaceProj H e₂ * g) * eigenspaceProj H d₂ := by
              rw [eigenspaceProj_mul_same]; simp only [Matrix.mul_assoc]
      rw [hprod]; exact hp
    · have hz : (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) *
          (eigenspaceProj H d₁ * g * eigenspaceProj H d₂) = 0 := by
        calc (eigenspaceProj H e₁ * f * eigenspaceProj H e₂) *
              (eigenspaceProj H d₁ * g * eigenspaceProj H d₂)
            = (eigenspaceProj H e₁ * f) * (eigenspaceProj H e₂ * eigenspaceProj H d₁) *
                (g * eigenspaceProj H d₂) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [eigenspaceProj_mul_ne H hed, Matrix.mul_zero, Matrix.zero_mul]
      rw [hz]; exact Submodule.zero_mem _
  all_goals simp [h1, h2]

/-- Any observable `h ∈ V_ω` with `ω ≠ 0` is traceless (`prop:orthogonality of different
subspace`). -/
theorem trace_eq_zero_of_mem_subspaceV {H : Matrix ι ι ℂ} {ω : ℝ} (hω : ω ≠ 0)
    {h : Matrix ι ι ℂ} (hh : h ∈ subspaceV H ω) : h.trace = 0 := by
  rw [← bohrProj_subspaceV hh, bohrProj_def, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun e₁ _ ↦ ?_; rw [Matrix.trace_sum]
  refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
  by_cases h12 : e₁ - e₂ = ω
  · simp only [h12, ↓reduceIte]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      eigenspaceProj_mul_ne H (fun he ↦ hω (by linarith)), Matrix.zero_mul, Matrix.trace_zero]
  · simp [h12]

private lemma commute_matrix_mem_subspaceV {H X : Matrix ι ι ℂ} (hX : Commute X H) {ω : ℝ}
    {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) : X * f ∈ subspaceV H ω := by
  rw [← bohrProj_subspaceV hf, bohrProj_def, Matrix.mul_sum]
  refine Submodule.sum_mem _ fun e₁ _ ↦ ?_; rw [Matrix.mul_sum]
  refine Submodule.sum_mem _ fun e₂ _ ↦ ?_
  by_cases h12 : e₁ - e₂ = ω
  · have hce₁ := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX.symm e₁
    rw [← eigenspaceProj_eq_matrix] at hce₁
    simp only [h12, ↓reduceIte, ← Matrix.mul_assoc, ← hce₁.eq]
    have hp := proj_mul_proj_mem_subspaceV H (X * f) (e₁ := e₁) (e₂ := e₂)
    rw [h12] at hp; simpa only [Matrix.mul_assoc] using hp
  · simp [h12]

/-- Orthogonality of distinct Bohr subspaces under the KMS inner product
(`prop:orthogonality of different subspace`). -/
theorem kmsInner_eq_zero_of_mem_subspaceV {H : Matrix ι ι ℂ} (β : ℝ) {ω ω' : ℝ}
    (hω : ω ≠ ω') {f g : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) (hg : g ∈ subspaceV H ω') :
    kmsInner H β f g = 0 := by
  rw [kmsInner_def, Matrix.mul_assoc (gibbsPow H β (1 / 2) * f)]
  have h1 := commute_matrix_mem_subspaceV (commute_gibbsPow_H H β (1 / 2)) hf
  have h2 := commute_matrix_mem_subspaceV (commute_gibbsPow_H H β (1 / 2))
    (conjTranspose_mem_subspaceV hg)
  have h3 : (gibbsPow H β (1 / 2) * f) * (gibbsPow H β (1 / 2) * gᴴ) ∈ subspaceV H (ω - ω') := by
    simpa only [← sub_eq_add_neg] using mem_subspaceV_mul h1 h2
  exact trace_eq_zero_of_mem_subspaceV (sub_ne_zero.mpr hω) h3

/-- Each Bohr subspace `V_ω` is invariant under the Davies generator
(`prop:V omega is invariant subspace of Davies generator`). -/
theorem daviesGen_mem_subspaceV {H : Matrix ι ι ℂ} (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) {ω : ℝ} {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    daviesGen H G S_set f ∈ subspaceV H ω := by
  rw [daviesGen_def]
  refine Submodule.sum_mem _ fun ω' _ ↦ Submodule.sum_mem _ fun S _ ↦ ?_
  rw [daviesTerm_def]; dsimp only
  have hS := bohrProj_mem_subspaceV H ω' S
  have hSd := conjTranspose_mem_subspaceV hS
  have ht1 : (bohrProj H ω' S)ᴴ * f * bohrProj H ω' S ∈ subspaceV H ω := by
    simpa [sub_add_cancel, add_assoc] using mem_subspaceV_mul (mem_subspaceV_mul hSd hf) hS
  have ht2 : (bohrProj H ω' S)ᴴ * bohrProj H ω' S * f ∈ subspaceV H ω := by
    simpa [neg_add_cancel, zero_add] using mem_subspaceV_mul (mem_subspaceV_mul hSd hS) hf
  have ht3 : f * ((bohrProj H ω' S)ᴴ * bohrProj H ω' S) ∈ subspaceV H ω := by
    simpa [neg_add_cancel, add_zero] using mem_subspaceV_mul hf (mem_subspaceV_mul hSd hS)
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ht1 (Submodule.smul_mem _ _
    (Submodule.add_mem _ ht2 ht3)))

/-- Commutation of Gibbs powers with observables in `V_ω`:
`ρ^m f = exp(-β m ω) f ρ^m` (`prop:operator in V omega commutation with rho`). -/
theorem gibbsPow_mul_eq_smul_mul_gibbsPow {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β m ω : ℝ)
    {f : Matrix ι ι ℂ} (hf : f ∈ subspaceV H ω) :
    gibbsPow H β m * f = (Real.exp (-β * m * ω) : ℂ) • (f * gibbsPow H β m) := by
  rw [← bohrProj_subspaceV hf, bohrProj_def]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ ?_
  by_cases h12 : e₁ - e₂ = ω
  · simp only [h12, ↓reduceIte, ← Matrix.mul_assoc]
    rw [gibbsPow_mul_eigenspaceProj hH β m e₁, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_assoc (eigenspaceProj H e₁ * f), eigenspaceProj_mul_gibbsPow hH β m e₂,
      Matrix.mul_smul, smul_smul]
    congr 1; rw [← Complex.ofReal_mul]; congr 1
    rw [mul_left_comm (Real.exp _), ← Real.exp_add, ← h12]; congr 2; ring
  · simp [h12]

/-- Any Hermitian matrix commuting with Hermitian `H` is simultaneously diagonalizable with `H`
by an orthonormal eigenbasis `(U, E)` of `H`. -/
lemma exists_isEigenbasisOf_diagonal_of_isHermitian_commute {H F : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hF : F.IsHermitian) (hcomm : Commute F H) :
    ∃ (U : Matrix.unitaryGroup ι ℂ) (E d : ι → ℝ), IsEigenbasisOf H U E ∧
      F = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (d i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  obtain ⟨Q, hQ, dF, dH, hQF, hQH⟩ :=
    (Matrix.exists_mem_unitaryGroup_diagonal_pair_iff_commute hF hH).mpr hcomm
  have hQQ : Q * Qᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hQ
  refine ⟨⟨Q, hQ⟩, dH, dF, (isEigenbasisOf_iff H ⟨Q, hQ⟩ dH).mpr hQH, ?_⟩
  calc F = (Q * Qᴴ) * F * (Q * Qᴴ) := by rw [hQQ, Matrix.one_mul, Matrix.mul_one]
    _ = Q * (Qᴴ * F * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hQF]; rfl

/-- Observables in `V_0` are precisely those commuting with `H`
(`prop:observable in V0 commute with $H$`). -/
theorem mem_subspaceV_zero_iff_commute {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (f : Matrix ι ι ℂ) : f ∈ subspaceV H 0 ↔ Commute f H := by
  have hpinch : bohrProj H 0 f = PaperLib.Matrix.pinch H f := by
    rw [bohrProj_def, PaperLib.Matrix.pinch_eq_sum_of_subset_spectrum H f
      (s := specFinset H) (by
        rw [hH.spectrum_real_eq_range_eigenvalues]
        rintro _ ⟨i, rfl⟩; exact Finset.mem_coe.mpr ((mem_specFinset_iff hH _).mpr ⟨i, rfl⟩))]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    rw [Finset.sum_eq_single e₁]
    · simp [eigenspaceProj_eq_matrix]
    · intro e₂ _ he₂; simp only [sub_ne_zero.mpr he₂.symm, ↓reduceIte]
    · exact fun hnot ↦ absurd he₁ hnot
  rw [mem_subspaceV_iff_bohrProj_eq, hpinch,
    PaperLib.Matrix.IsHermitian.pinch_eq_self_iff_commute hH]
  exact ⟨Commute.symm, Commute.symm⟩

end BohrSubspaces

section DirichletAndReversibility

private def hermPart {ι : Type*} (f : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1 / 2 : ℂ) • (f + fᴴ)
private def skewPart {ι : Type*} (f : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (Complex.I / 2 : ℂ) • (f - fᴴ)

private lemma hermPart_isHermitian {ι : Type*} (f : Matrix ι ι ℂ) : (hermPart f).IsHermitian := by
  ext i j; simp [hermPart]; ring

private lemma skewPart_isHermitian {ι : Type*} (f : Matrix ι ι ℂ) : (skewPart f).IsHermitian := by
  ext i j; simp [skewPart, Complex.conj_I]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Detailed balance implies symmetry `symmRate G β (-ω) = symmRate G β ω`. -/
lemma symmRate_neg {G : ℝ → ℝ} {β : ℝ} (hDB : IsDetailedBalance G β) (ω : ℝ) :
    symmRate G β (-ω) = symmRate G β ω := by
  rw [symmRate_def, symmRate_def, (isDetailedBalance_iff G β).mp hDB ω]
  have hexp : Real.exp (β * -ω / 2) = Real.exp (-β * ω) * Real.exp (β * ω / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

private lemma kmsInner_comm_zero_left {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {P : Matrix ι ι ℂ} (hP : P ∈ subspaceV H 0) (hPh : Pᴴ = P) (f g : Matrix ι ι ℂ) :
    kmsInner H β (P * f) g = kmsInner H β f (P * g) := by
  have hPc : gibbsPow H β (1 / 2) * P = P * gibbsPow H β (1 / 2) := by
    simpa using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hP
  rw [kmsInner_def, kmsInner_def, Matrix.conjTranspose_mul, hPh]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gibbsPow H β (1 / 2)) P, hPc, Matrix.mul_assoc P,
    Matrix.trace_mul_comm P]
  simp only [Matrix.mul_assoc]

private lemma kmsInner_comm_zero_right {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {P : Matrix ι ι ℂ} (hP : P ∈ subspaceV H 0) (hPh : Pᴴ = P) (f g : Matrix ι ι ℂ) :
    kmsInner H β (f * P) g = kmsInner H β f (g * P) := by
  have hPc : gibbsPow H β (1 / 2) * P = P * gibbsPow H β (1 / 2) := by
    simpa using gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) 0 hP
  rw [kmsInner_def, kmsInner_def, Matrix.conjTranspose_mul, hPh]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P (gibbsPow H β (1 / 2)) gᴴ, ← hPc]
  simp only [Matrix.mul_assoc]

/-- KMS reversibility of the Davies generator (`eq:kms reversible condition`, `intro.tex:51-54`). -/
theorem kmsInner_daviesGen_symm {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (f g : Matrix ι ι ℂ) :
    kmsInner H β (daviesGen H G S_set f) g = kmsInner H β f (daviesGen H G S_set g) := by
  have hH := hSetup.isHermitian
  have hDB := (isDetailedBalance_iff G β).mp hSetup.detailedBalance
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  let J : ℝ → Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ := fun ω S x ↦
    (G ω : ℂ) • ((bohrProj H ω S)ᴴ * x * bohrProj H ω S)
  let A : ℝ → Matrix ι ι ℂ → Matrix ι ι ℂ → Matrix ι ι ℂ := fun ω S x ↦
    ((G ω / 2 : ℝ) : ℂ) •
      ((bohrProj H ω S)ᴴ * bohrProj H ω S * x + x * ((bohrProj H ω S)ᴴ * bohrProj H ω S))
  have hterm : ∀ ω S x, daviesTerm H G ω S x = J ω S x - A ω S x := fun ω S x ↦ by
    rw [daviesTerm_def]; dsimp only [J, A]; rw [smul_sub, smul_smul]; congr 2; push_cast; ring
  have hdav : ∀ x, daviesGen H G S_set x =
      (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, J ω S x) -
        (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, A ω S x) := fun x ↦ by
    simp only [daviesGen_def, hterm, Finset.sum_sub_distrib]
  have hJ : ∀ ω S, kmsInner H β (J ω S f) g = kmsInner H β f (J (-ω) Sᴴ g) := fun ω S ↦ by
    let Sω := bohrProj H ω S
    have hSω : Sω ∈ subspaceV H ω := bohrProj_mem_subspaceV H ω S
    have hcom1 := gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) (-ω)
      (conjTranspose_mem_subspaceV hSω)
    have hcom2 : Sω * gibbsPow H β (1 / 2) =
        (Real.exp (β * (1 / 2) * ω) : ℂ) • (gibbsPow H β (1 / 2) * Sω) := by
      rw [gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) ω hSω, smul_smul,
        ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : β * (1 / 2) * ω + -β * (1 / 2) * ω = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
    have hG : (G ω : ℂ) * (Real.exp (-β * (1 / 2) * -ω) : ℂ) *
        (Real.exp (β * (1 / 2) * ω) : ℂ) = (G (-ω) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      rw [hDB ω, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
      have h0 : -β * ω + (-β * (1 / 2) * -ω + β * (1 / 2) * ω) = 0 := by ring
      rw [h0, Real.exp_zero, mul_one]
    simp only [J, kmsInner_smul_left, kmsInner_smul_right, Complex.star_def, Complex.conj_ofReal]
    rw [kmsInner_def, kmsInner_def, ← bohrProj_conjTranspose, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (gibbsPow H β (1 / 2)) Sωᴴ, hcom1, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, ← Matrix.mul_assoc Sω (gibbsPow H β (1 / 2)), hcom2, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      ← mul_assoc, ← mul_assoc, hG]
    congr 1
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Sωᴴ]; simp only [Matrix.mul_assoc]; rfl
  have hA : ∀ ω S, kmsInner H β (A ω S f) g = kmsInner H β f (A ω S g) := fun ω S ↦ by
    have hP0 : (bohrProj H ω S)ᴴ * bohrProj H ω S ∈ subspaceV H 0 := by
      simpa [neg_add_cancel] using mem_subspaceV_mul
        (conjTranspose_mem_subspaceV (bohrProj_mem_subspaceV H ω S))
        (bohrProj_mem_subspaceV H ω S)
    have hPh : ((bohrProj H ω S)ᴴ * bohrProj H ω S)ᴴ = (bohrProj H ω S)ᴴ * bohrProj H ω S := by
      simp [Matrix.conjTranspose_mul]
    simp only [A, kmsInner_smul_left, kmsInner_smul_right, Complex.star_def, Complex.conj_ofReal]
    congr 1
    rw [kmsInner_add_left, kmsInner_add_right, kmsInner_comm_zero_left hH β hP0 hPh,
      kmsInner_comm_zero_right hH β hP0 hPh]
  have hJ_sum : kmsInner H β (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, J ω S f) g =
      kmsInner H β f (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, J ω S g) := by
    simp only [kmsInner_sum_left, kmsInner_sum_right]
    conv_lhs => arg 2; ext ω; rw [Finset.sum_congr rfl fun S _ ↦ hJ ω S]
    refine Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_bohrFreqs_iff H ω).symm) fun ω _ ↦ ?_
    refine Finset.sum_bijective Matrix.conjTranspose (Function.Involutive.bijective
      Matrix.conjTranspose_conjTranspose) (fun S ↦ ⟨fun hS ↦ hSA S hS,
        fun hS ↦ by simpa using hSA Sᴴ hS⟩) (fun _ _ ↦ rfl)
  have hA_sum : kmsInner H β (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, A ω S f) g =
      kmsInner H β f (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, A ω S g) := by
    simp only [kmsInner_sum_left, kmsInner_sum_right]
    exact Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S _ ↦ hA ω S
  rw [hdav f, hdav g, sub_eq_add_neg, sub_eq_add_neg, kmsInner_add_left, kmsInner_add_right,
    ← neg_one_smul ℂ (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, A ω S f),
    ← neg_one_smul ℂ (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, A ω S g),
    kmsInner_smul_left, kmsInner_smul_right, hJ_sum, hA_sum]
  simp

private lemma kmsInner_conjTranspose_mul_left {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β ν : ℝ)
    {X : Matrix ι ι ℂ} (hX : X ∈ subspaceV H ν) (Y f : Matrix ι ι ℂ) :
    kmsInner H β (Xᴴ * Y) f = (Real.exp (β * ν / 2) : ℂ) *
      (Y * gibbsPow H β (1 / 2) * fᴴ * Xᴴ * gibbsPow H β (1 / 2)).trace := by
  have hcom := gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) (-ν) (conjTranspose_mem_subspaceV hX)
  have hsign : Real.exp (-β * (1 / 2) * -ν) = Real.exp (β * ν / 2) := by congr 1; ring
  rw [kmsInner_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gibbsPow H β (1 / 2)) Xᴴ, hcom, hsign, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1; rw [Matrix.trace_mul_comm (Xᴴ * gibbsPow H β (1 / 2))]; simp only [Matrix.mul_assoc]

private lemma kmsInner_mul_right_subspaceV {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β ν : ℝ)
    {X : Matrix ι ι ℂ} (hX : X ∈ subspaceV H ν) (Y f : Matrix ι ι ℂ) :
    kmsInner H β (Y * X) f = (Real.exp (β * ν / 2) : ℂ) *
      (Y * gibbsPow H β (1 / 2) * X * fᴴ * gibbsPow H β (1 / 2)).trace := by
  have hcom : X * gibbsPow H β (1 / 2) =
      (Real.exp (β * ν / 2) : ℂ) • (gibbsPow H β (1 / 2) * X) := by
    rw [gibbsPow_mul_eq_smul_mul_gibbsPow hH β (1 / 2) ν hX, smul_smul,
      ← Complex.ofReal_mul, ← Real.exp_add]
    have h0 : β * ν / 2 + -β * (1 / 2) * ν = 0 := by ring
    rw [h0, Real.exp_zero, Complex.ofReal_one, one_smul]
  rw [kmsInner_def]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc X (gibbsPow H β (1 / 2)), hcom, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (gibbsPow H β (1 / 2))]
  simp only [Matrix.mul_assoc]

/-- Divergence form of `dirichletFormC` (`prop:dirichlet form as sum of commutators`,
`appendix.tex:42-89`). -/
theorem dirichletFormC_eq_sum_commutator_kmsNormSq {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (f : Matrix ι ι ℂ) :
    dirichletFormC H β G S_set f =
      (((1 / 2 : ℝ) * ∑ S ∈ S_set, ∑ ω ∈ bohrFreqs H,
        symmRate G β ω * kmsNormSq H β (bohrProj H ω S * f - f * bohrProj H ω S) : ℝ) : ℂ) := by
  have hH := hSetup.isHermitian
  have hDB := hSetup.detailedBalance
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  have h2term : ∀ (ω₀ : ℝ) (S₀ : Matrix ι ι ℂ),
      (2 : ℂ) * kmsInner H β (daviesTerm H G ω₀ S₀ f) f = (symmRate G β ω₀ : ℂ) *
        (((f * bohrProj H ω₀ S₀ - bohrProj H ω₀ S₀ * f) * gibbsPow H β (1 / 2) * fᴴ *
            (bohrProj H ω₀ S₀)ᴴ * gibbsPow H β (1 / 2)).trace +
          (((bohrProj H ω₀ S₀)ᴴ * f - f * (bohrProj H ω₀ S₀)ᴴ) * gibbsPow H β (1 / 2) *
            bohrProj H ω₀ S₀ * fᴴ * gibbsPow H β (1 / 2)).trace) := fun ω₀ S₀ ↦ by
    have hmat : (2 : ℂ) • daviesTerm H G ω₀ S₀ f = (G ω₀ : ℂ) •
        ((bohrProj H ω₀ S₀)ᴴ * (f * bohrProj H ω₀ S₀ - bohrProj H ω₀ S₀ * f) +
          ((bohrProj H ω₀ S₀)ᴴ * f - f * (bohrProj H ω₀ S₀)ᴴ) * bohrProj H ω₀ S₀) := by
      rw [daviesTerm_def]; dsimp only
      rw [smul_comm (2 : ℂ) (G ω₀ : ℂ)]; congr 1
      rw [smul_sub, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, two_smul]
      noncomm_ring
    rw [← kmsInner_smul_left, hmat, kmsInner_smul_left, kmsInner_add_left,
      kmsInner_conjTranspose_mul_left hH β ω₀ (bohrProj_mem_subspaceV H ω₀ S₀),
      kmsInner_mul_right_subspaceV hH β ω₀ (bohrProj_mem_subspaceV H ω₀ S₀),
      ← mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← symmRate_def]
  have hK : ∀ X : Matrix ι ι ℂ, -((f * X - X * f) * gibbsPow H β (1 / 2) * fᴴ * Xᴴ *
      gibbsPow H β (1 / 2) + (X * f - f * X) * gibbsPow H β (1 / 2) * Xᴴ * fᴴ *
        gibbsPow H β (1 / 2)).trace = (kmsNormSq H β (X * f - f * X) : ℂ) := fun X ↦ by
    have hC : (kmsNormSq H β (X * f - f * X) : ℂ) =
        kmsInner H β (X * f - f * X) (X * f - f * X) :=
      Complex.ext (by simp [kmsNormSq_def]) (by simp [kmsInner_self_im_eq_zero hH β])
    rw [hC, kmsInner_def]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (gibbsPow H β (1 / 2)), ← Matrix.trace_neg]
    congr 1; simp only [Matrix.mul_assoc]; noncomm_ring
  have hpair : ∀ ω S, (2 : ℂ) * (kmsInner H β (daviesTerm H G ω S f) f +
      kmsInner H β (daviesTerm H G (-ω) Sᴴ f) f) = -(symmRate G β ω : ℂ) *
        ((kmsNormSq H β (bohrProj H ω S * f - f * bohrProj H ω S) : ℂ) +
          (kmsNormSq H β ((bohrProj H ω S)ᴴ * f - f * (bohrProj H ω S)ᴴ) : ℂ)) := by
    intro ω S
    rw [mul_add, h2term ω S, h2term (-ω) Sᴴ, symmRate_neg hDB ω, ← bohrProj_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← mul_add]
    have h1 := hK (bohrProj H ω S)
    have h2 := hK (bohrProj H ω S)ᴴ
    rw [Matrix.conjTranspose_conjTranspose] at h2
    simp only [Matrix.trace_add] at h1 h2
    rw [← h1, ← h2]; ring
  have hsum_neg : (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, kmsInner H β (daviesTerm H G (-ω) Sᴴ f) f) =
      kmsInner H β (daviesGen H G S_set f) f := by
    rw [daviesGen_def, kmsInner_sum_left]
    refine Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_bohrFreqs_iff H ω).symm) fun ω _ ↦ ?_
    rw [kmsInner_sum_left]
    refine Finset.sum_bijective Matrix.conjTranspose (Function.Involutive.bijective
      Matrix.conjTranspose_conjTranspose) (fun S ↦ ⟨fun hS ↦ hSA S hS,
        fun hS ↦ by simpa using hSA Sᴴ hS⟩) (fun _ _ ↦ rfl)
  have hsum_norm : (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (symmRate G β ω : ℂ) *
      (kmsNormSq H β ((bohrProj H ω S)ᴴ * f - f * (bohrProj H ω S)ᴴ) : ℂ)) =
      ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (symmRate G β ω : ℂ) *
        (kmsNormSq H β (bohrProj H ω S * f - f * bohrProj H ω S) : ℂ) := by
    refine Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_bohrFreqs_iff H ω).symm) fun ω _ ↦ ?_
    refine Finset.sum_bijective Matrix.conjTranspose (Function.Involutive.bijective
      Matrix.conjTranspose_conjTranspose) (fun S ↦ ⟨fun hS ↦ hSA S hS,
        fun hS ↦ by simpa using hSA Sᴴ hS⟩) fun S _ ↦ ?_
    simp only [Equiv.neg_apply, bohrProj_conjTranspose, symmRate_neg hDB ω]
  have htot : (4 : ℂ) * kmsInner H β (daviesGen H G S_set f) f = -(2 : ℂ) *
      ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (symmRate G β ω : ℂ) *
        (kmsNormSq H β (bohrProj H ω S * f - f * bohrProj H ω S) : ℂ) := by
    have hL : (4 : ℂ) * kmsInner H β (daviesGen H G S_set f) f =
        ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (2 : ℂ) * (kmsInner H β (daviesTerm H G ω S f) f +
          kmsInner H β (daviesTerm H G (-ω) Sᴴ f) f) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hsum_neg]; simp only [← kmsInner_sum_left, ← daviesGen_def]; ring
    rw [hL]
    simp_rw [hpair, mul_add, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [hsum_norm]; ring
  rw [dirichletFormC_def, Finset.sum_comm]; push_cast
  linear_combination -htot / 4

/-- Divergence form of the real Dirichlet form (`prop:dirichlet form as sum of commutators`). -/
theorem dirichletForm_eq_sum_commutator_kmsNormSq {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set f = (1 / 2 : ℝ) * ∑ S ∈ S_set, ∑ ω ∈ bohrFreqs H,
      symmRate G β ω * kmsNormSq H β (bohrProj H ω S * f - f * bohrProj H ω S) := by
  rw [dirichletForm_def, dirichletFormC_eq_sum_commutator_kmsNormSq hSetup f, Complex.ofReal_re]

/-- Nonnegativity `0 ≤ dirichletForm H β G S_set f` under `IsDaviesSetup`. -/
theorem dirichletForm_nonneg {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (f : Matrix ι ι ℂ) : 0 ≤ dirichletForm H β G S_set f := by
  rw [dirichletForm_eq_sum_commutator_kmsNormSq hSetup f]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ ↦ Finset.sum_nonneg fun ω _ ↦ ?_)
  rw [symmRate_def]
  exact mul_nonneg (mul_nonneg ((hasNonnegRates_iff G).mp hSetup.nonnegRates ω)
    (Real.exp_nonneg _)) (kmsNormSq_nonneg hSetup.isHermitian β _)

/-- Ratio formula for `rayleighQuotient` when `0 < qVar H β f`. -/
lemma rayleighQuotient_eq_div {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} {f : Matrix ι ι ℂ} (hf : 0 < qVar H β f) :
    rayleighQuotient H β G S_set f =
      ENNReal.ofReal (dirichletForm H β G S_set f) / ENNReal.ofReal (qVar H β f) := by
  simp only [rayleighQuotient_def, hf, ↓reduceIte, ENNReal.ofReal_div_of_pos hf]

/-- Spectral decomposition `f = ∑ ω ∈ bohrFreqs H, bohrProj H ω f`
(`prop:decomposition of dirichlet form and variance`). -/
theorem sum_bohrProj_eq_self {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (f : Matrix ι ι ℂ) :
    ∑ ω ∈ bohrFreqs H, bohrProj H ω f = f := by
  simp only [bohrProj_def]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext e₁; rw [Finset.sum_comm]
  have hterm : ∑ e₁ ∈ specFinset H, ∑ e₂ ∈ specFinset H,
      eigenspaceProj H e₁ * f * eigenspaceProj H e₂ = f := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_eigenspaceProj_eq_one hH,
      Matrix.one_mul, Matrix.mul_one]
  refine Eq.trans ?_ hterm
  refine Finset.sum_congr rfl fun e₁ he₁ ↦ Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
  rw [Finset.sum_eq_single (e₁ - e₂)]
  · simp
  · intro ω _ hne; simp only [hne.symm, ↓reduceIte]
  · intro hnot; exact absurd ((mem_bohrFreqs_iff H _).mpr ⟨e₁, he₁, e₂, he₂, rfl⟩) hnot

private lemma daviesGen_sum {κ : Type*} (s : Finset κ) (H : Matrix ι ι ℂ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (g : κ → Matrix ι ι ℂ) :
    daviesGen H G S_set (∑ k ∈ s, g k) = ∑ k ∈ s, daviesGen H G S_set (g k) := by
  have ht : ∀ ω S, daviesTerm H G ω S (∑ k ∈ s, g k) = ∑ k ∈ s, daviesTerm H G ω S (g k) :=
    fun ω S ↦ by
      simp only [daviesTerm_def, Matrix.mul_sum, Matrix.sum_mul, smul_sub, smul_add,
        Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [daviesGen_def, ht]
  simp_rw [Finset.sum_comm (s := S_set) (t := s)]
  rw [Finset.sum_comm]

/-- Bohr-frequency decomposition of the Dirichlet form
(`prop:decomposition of dirichlet form and variance`). -/
theorem dirichletForm_sum_bohrProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set f =
      ∑ ω ∈ bohrFreqs H, dirichletForm H β G S_set (bohrProj H ω f) := by
  have hC : dirichletFormC H β G S_set f =
      ∑ ω ∈ bohrFreqs H, dirichletFormC H β G S_set (bohrProj H ω f) := by
    rw [dirichletFormC_def]
    conv_lhs => rw [← sum_bohrProj_eq_self hH f]
    rw [daviesGen_sum, kmsInner_sum_left, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [kmsInner_sum_right, Finset.sum_eq_single ω]
    · rw [dirichletFormC_def]
    · intro ω' _ hne
      exact kmsInner_eq_zero_of_mem_subspaceV β hne.symm
        (daviesGen_mem_subspaceV G S_set (bohrProj_mem_subspaceV H ω f))
        (bohrProj_mem_subspaceV H ω' f)
    · intro hnot; exact absurd (by assumption : ω ∈ bohrFreqs H) hnot
  simp only [dirichletForm_def, hC, Complex.re_sum]

/-- Bohr-frequency decomposition of the quantum variance
(`prop:decomposition of dirichlet form and variance`). -/
theorem qVar_sum_bohrProj {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (f : Matrix ι ι ℂ) :
    qVar H β f = ∑ ω ∈ bohrFreqs H, qVar H β (bohrProj H ω f) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [qVar_def, Subsingleton.elim f 0, kmsInner_def]
  have hK : kmsInner H β f f =
      ∑ ω ∈ bohrFreqs H, kmsInner H β (bohrProj H ω f) (bohrProj H ω f) := by
    conv_lhs => rw [← sum_bohrProj_eq_self hH f]
    rw [kmsInner_sum_left]; simp_rw [kmsInner_sum_right]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_eq_single ω (fun ω' _ hne ↦
      kmsInner_eq_zero_of_mem_subspaceV β hne.symm (bohrProj_mem_subspaceV H ω f)
        (bohrProj_mem_subspaceV H ω' f)) (fun hnot ↦ absurd (by assumption : ω ∈ bohrFreqs H) hnot)
  have htr0 : ∀ ω ≠ (0 : ℝ), (gibbsMat H β * bohrProj H ω f).trace = 0 := fun ω hω ↦
    trace_eq_zero_of_mem_subspaceV hω
      (commute_matrix_mem_subspaceV (commute_gibbsMat_H H β) (bohrProj_mem_subspaceV H ω f))
  have htr : (gibbsMat H β * f).trace = (gibbsMat H β * bohrProj H 0 f).trace := by
    conv_lhs => rw [← sum_bohrProj_eq_self hH f, Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_eq_single 0 (fun ω _ hω ↦ htr0 ω hω)
      (fun hnot ↦ absurd (zero_mem_bohrFreqs hH) hnot)
  have htr_adj : (gibbsMat H β * fᴴ).trace = (gibbsMat H β * (bohrProj H 0 f)ᴴ).trace := by
    rw [trace_gibbsMat_conjTranspose hH β f,
      trace_gibbsMat_conjTranspose hH β (bohrProj H 0 f), htr]
  have hsplit : ∀ ω ∈ bohrFreqs H,
      qVar H β (bohrProj H ω f) = (kmsInner H β (bohrProj H ω f) (bohrProj H ω f)).re -
        if ω = 0 then ((gibbsMat H β * bohrProj H 0 f).trace *
          (gibbsMat H β * (bohrProj H 0 f)ᴴ).trace).re else 0 := fun ω _ ↦ by
    rw [qVar_def, Complex.sub_re]
    by_cases h0 : ω = 0
    · subst h0; simp
    · simp [h0, htr0 ω h0]
  rw [qVar_def, Complex.sub_re, hK, htr, htr_adj, Complex.re_sum, Finset.sum_congr rfl hsplit,
    Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [zero_mem_bohrFreqs hH, ↓reduceIte]

private lemma le_rayleighQuotient_of_decomp {κ : Type*} (s : Finset κ)
    {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ} {S_set : Finset (Matrix ι ι ℂ)}
    (hSetup : IsDaviesSetup H β G S_set) (f : Matrix ι ι ℂ) (g : κ → Matrix ι ι ℂ)
    (hE : dirichletForm H β G S_set f = ∑ k ∈ s, dirichletForm H β G S_set (g k))
    (hV : qVar H β f = ∑ k ∈ s, qVar H β (g k))
    {L : ℝ≥0∞} (hL : ∀ k ∈ s, L ≤ rayleighQuotient H β G S_set (g k)) :
    L ≤ rayleighQuotient H β G S_set f := by
  by_cases hf : 0 < qVar H β f
  · obtain ⟨k₀, hk₀s, hk₀⟩ : ∃ k ∈ s, 0 < qVar H β (g k) := by
      by_contra hnone; push Not at hnone
      have hle : qVar H β f ≤ 0 := by rw [hV]; exact Finset.sum_nonpos hnone
      linarith
    have htop : L ≠ ⊤ := by
      have hlt : rayleighQuotient H β G S_set (g k₀) < ⊤ := by
        simp only [rayleighQuotient_def, hk₀, ↓reduceIte]; exact ENNReal.ofReal_lt_top
      exact ne_top_of_le_ne_top hlt.ne (hL k₀ hk₀s)
    have hterm : ∀ k ∈ s, L.toReal * qVar H β (g k) ≤ dirichletForm H β G S_set (g k) := by
      intro k hk
      by_cases hvk : 0 < qVar H β (g k)
      · have hle := hL k hk
        simp only [rayleighQuotient_def, hvk, ↓reduceIte] at hle
        rw [← ENNReal.ofReal_toReal htop,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg (dirichletForm_nonneg hSetup _) hvk.le)] at hle
        exact (le_div_iff₀ hvk).mp hle
      · have hv0 : qVar H β (g k) = 0 :=
          le_antisymm (not_lt.mp hvk) (qVar_nonneg hSetup.isHermitian β _)
        rw [hv0, mul_zero]; exact dirichletForm_nonneg hSetup _
    have hsum : L.toReal * qVar H β f ≤ dirichletForm H β G S_set f := by
      rw [hV, hE, Finset.mul_sum]; exact Finset.sum_le_sum hterm
    simp only [rayleighQuotient_def, hf, ↓reduceIte]
    rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hf).mpr hsum)
  · simp only [rayleighQuotient_def, hf, ↓reduceIte]; exact le_top

/-- Spectral gap decomposition over invariant Bohr subspaces
(`prop:relate spectral gap of Lindbladian to spectral gap in subspace Vomega`). -/
theorem spectralGap_eq_iInf_subspaceSpectralGap {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) :
    spectralGap H β G S_set = ⨅ ω : ℝ, subspaceSpectralGap H β G S_set ω := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun ω ↦ ?_
    rw [spectralGap_def, subspaceSpectralGap_def]
    exact le_iInf fun f ↦ iInf_le _ f.1
  · rw [spectralGap_def]
    refine le_iInf fun f ↦ le_rayleighQuotient_of_decomp (bohrFreqs H) hSetup f
      (fun ω ↦ bohrProj H ω f) (dirichletForm_sum_bohrProj hSetup.isHermitian β G S_set f)
      (qVar_sum_bohrProj hSetup.isHermitian β f) fun ω _ ↦ ?_
    exact (iInf_le _ ω).trans (by
      rw [subspaceSpectralGap_def]
      exact iInf_le (fun g : subspaceV H ω ↦ rayleighQuotient H β G S_set g.1)
        ⟨bohrProj H ω f, bohrProj_mem_subspaceV H ω f⟩)

/-- Conjugate-transpose invariance of the Dirichlet form
(`prop:compare spectral gap with hermitian spectral gap helper`). -/
theorem dirichletForm_conjTranspose {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set fᴴ = dirichletForm H β G S_set f := by
  have hH := hSetup.isHermitian
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  rw [dirichletForm_eq_sum_commutator_kmsNormSq hSetup fᴴ,
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup f]
  congr 1
  refine Finset.sum_bijective Matrix.conjTranspose (Function.Involutive.bijective
    Matrix.conjTranspose_conjTranspose) (fun S ↦ ⟨fun hS ↦ hSA S hS,
      fun hS ↦ by simpa using hSA Sᴴ hS⟩) fun S _ ↦ ?_
  refine Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_bohrFreqs_iff H ω).symm) fun ω _ ↦ ?_
  simp only [Equiv.neg_apply, symmRate_neg hSetup.detailedBalance ω, ← bohrProj_conjTranspose]
  congr 1
  open scoped Matrix.Norms.Frobenius in
  rw [kmsNormSq_eq_frobenius_norm_sq hH, kmsNormSq_eq_frobenius_norm_sq hH]
  have hconj : gibbsPow H β (1 / 4) * (bohrProj H ω S * fᴴ - fᴴ * bohrProj H ω S) *
      gibbsPow H β (1 / 4) = -(gibbsPow H β (1 / 4) * ((bohrProj H ω S)ᴴ * f -
        f * (bohrProj H ω S)ᴴ) * gibbsPow H β (1 / 4))ᴴ := by
    have hQ := (gibbsPow_isHermitian hH β (1 / 4)).eq
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_conjTranspose, hQ, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    noncomm_ring
  rw [hconj, norm_neg, Matrix.frobenius_norm_sq_eq_sum_normSq,
    Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    simp [Matrix.conjTranspose_apply]

/-- Conjugate-transpose invariance of quantum variance
(`prop:compare spectral gap with hermitian spectral gap helper`). -/
theorem qVar_conjTranspose {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (f : Matrix ι ι ℂ) :
    qVar H β fᴴ = qVar H β f := by
  have hk : kmsInner H β fᴴ fᴴ = kmsInner H β f f := by
    open scoped Matrix.Norms.Frobenius in
    have hQ := (gibbsPow_isHermitian hH β (1 / 4)).eq
    have hconj : gibbsPow H β (1 / 4) * fᴴ * gibbsPow H β (1 / 4) =
        (gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4))ᴴ := by
      simp only [Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc]
    have hnorm : ‖(gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4))ᴴ‖ ^ 2 =
        ‖gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4)‖ ^ 2 := by
      simp only [Matrix.frobenius_norm_sq_eq_sum_normSq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp
    rw [kmsInner_eq_frobenius_inner hH β fᴴ fᴴ, kmsInner_eq_frobenius_inner hH β f f,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hconj,
      ← RCLike.ofReal_pow, ← RCLike.ofReal_pow, hnorm]
  rw [qVar_def, qVar_def, hk, Matrix.conjTranspose_conjTranspose,
    mul_comm (gibbsMat H β * fᴴ).trace]

private lemma parallelogram_parts {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (A B : Matrix ι ι ℂ) :
    kmsNormSq H β ((1 / 2 : ℂ) • (A + B)) + kmsNormSq H β ((Complex.I / 2 : ℂ) • (A - B)) =
      (1 / 2 : ℝ) * (kmsNormSq H β A + kmsNormSq H β B) := by
  open scoped Matrix.Norms.Frobenius in
  let X := gibbsPow H β (1 / 4) * A * gibbsPow H β (1 / 4)
  let Y := gibbsPow H β (1 / 4) * B * gibbsPow H β (1 / 4)
  have h1 : gibbsPow H β (1 / 4) * ((1 / 2 : ℂ) • (A + B)) * gibbsPow H β (1 / 4) =
      (1 / 2 : ℂ) • (X + Y) := by
    simp only [X, Y, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have h2 : gibbsPow H β (1 / 4) * ((Complex.I / 2 : ℂ) • (A - B)) * gibbsPow H β (1 / 4) =
      (Complex.I / 2 : ℂ) • (X - Y) := by
    simp only [X, Y, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [kmsNormSq_eq_frobenius_norm_sq hH, kmsNormSq_eq_frobenius_norm_sq hH,
    kmsNormSq_eq_frobenius_norm_sq hH, kmsNormSq_eq_frobenius_norm_sq hH, h1, h2,
    norm_smul, norm_smul, mul_pow, mul_pow]
  have hn1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hn2 : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by simp [Complex.norm_I]
  rw [hn1, hn2]; linarith [parallelogram_law_with_norm ℂ X Y]

private lemma dirichletForm_herm_decomp {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set (hermPart f) + dirichletForm H β G S_set (skewPart f) =
      dirichletForm H β G S_set f := by
  have havg : dirichletForm H β G S_set f =
      (1 / 2 : ℝ) * (dirichletForm H β G S_set f + dirichletForm H β G S_set fᴴ) := by
    rw [dirichletForm_conjTranspose hSetup f]; ring
  rw [havg, dirichletForm_eq_sum_commutator_kmsNormSq hSetup (hermPart f),
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup (skewPart f),
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup f,
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup fᴴ,
    ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hc1 : bohrProj H ω S * hermPart f - hermPart f * bohrProj H ω S = (1 / 2 : ℂ) •
      ((bohrProj H ω S * f - f * bohrProj H ω S) +
        (bohrProj H ω S * fᴴ - fᴴ * bohrProj H ω S)) := by
    simp only [hermPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      ← smul_sub]
    congr 1; noncomm_ring
  have hc2 : bohrProj H ω S * skewPart f - skewPart f * bohrProj H ω S = (Complex.I / 2 : ℂ) •
      ((bohrProj H ω S * f - f * bohrProj H ω S) -
        (bohrProj H ω S * fᴴ - fᴴ * bohrProj H ω S)) := by
    simp only [skewPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← smul_sub]
    congr 1; noncomm_ring
  rw [hc1, hc2, ← mul_add, ← mul_add, parallelogram_parts hSetup.isHermitian β]; ring

private lemma qVar_herm_decomp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (f : Matrix ι ι ℂ) : qVar H β (hermPart f) + qVar H β (skewPart f) = qVar H β f := by
  have hk : kmsNormSq H β (hermPart f) + kmsNormSq H β (skewPart f) = kmsNormSq H β f := by
    have h := parallelogram_parts hH β f fᴴ
    have hconj : kmsNormSq H β fᴴ = kmsNormSq H β f := by
      have hq := qVar_conjTranspose hH β f
      simp only [qVar_def, Complex.sub_re, ← kmsNormSq_def] at hq
      rw [Matrix.conjTranspose_conjTranspose, mul_comm (gibbsMat H β * fᴴ).trace] at hq
      linarith
    rw [hconj] at h
    simpa [hermPart, skewPart] using h.trans (by ring)
  have htr : ((gibbsMat H β * hermPart f).trace * (gibbsMat H β * (hermPart f)ᴴ).trace).re +
      ((gibbsMat H β * skewPart f).trace * (gibbsMat H β * (skewPart f)ᴴ).trace).re =
      ((gibbsMat H β * f).trace * (gibbsMat H β * fᴴ).trace).re := by
    set z := (gibbsMat H β * f).trace
    have hz : (gibbsMat H β * fᴴ).trace = star z := trace_gibbsMat_conjTranspose hH β f
    have h1 : (gibbsMat H β * hermPart f).trace = (z.re : ℂ) := by
      rw [hermPart, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_add, Matrix.trace_add, hz,
        smul_eq_mul, Complex.star_def, Complex.add_conj]; push_cast; ring
    have h2 : (gibbsMat H β * skewPart f).trace = ((-z.im : ℝ) : ℂ) := by
      rw [skewPart, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub, hz,
        smul_eq_mul, Complex.star_def, Complex.sub_conj]
      push_cast; linear_combination z.im * Complex.I_sq
    rw [(hermPart_isHermitian f).eq, (skewPart_isHermitian f).eq, h1, h2, hz,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_apply]
    ring
  simp only [qVar_def, Complex.sub_re, ← kmsNormSq_def] at hk ⊢; linarith

/-- Spectral gap in `V_0` coincides with the Hermitian-$V_0$ spectral gap
(`prop:compare spectral gap with hermitian spectral gap in V0`). -/
theorem subspaceSpectralGap_zero_eq_herm {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) :
    subspaceSpectralGap H β G S_set 0 = subspaceHermSpectralGap H β G S_set := by
  refine le_antisymm ?_ ?_
  · rw [subspaceSpectralGap_def, subspaceHermSpectralGap_def]
    exact le_iInf fun f ↦
      iInf_le (fun g : subspaceV H 0 ↦ rayleighQuotient H β G S_set g.1) ⟨f.1, f.2.1⟩
  · rw [subspaceSpectralGap_def, subspaceHermSpectralGap_def]
    refine le_iInf fun f ↦ le_rayleighQuotient_of_decomp (Finset.univ : Finset Bool) hSetup f.1
      (fun b ↦ if b then hermPart f.1 else skewPart f.1)
      (by simpa [Fin.sum_univ_two] using (dirichletForm_herm_decomp hSetup f.1).symm)
      (by simpa [Fin.sum_univ_two] using (qVar_herm_decomp hSetup.isHermitian β f.1).symm) ?_
    intro b _
    have hf_adj : f.1ᴴ ∈ subspaceV H 0 := by simpa using conjTranspose_mem_subspaceV f.2
    cases b
    · exact iInf_le (fun g : {g : Matrix ι ι ℂ // g ∈ subspaceV H 0 ∧ g.IsHermitian} ↦
        rayleighQuotient H β G S_set g.1) ⟨skewPart f.1,
        Submodule.smul_mem _ _ (Submodule.sub_mem _ f.2 hf_adj), skewPart_isHermitian f.1⟩
    · exact iInf_le (fun g : {g : Matrix ι ι ℂ // g ∈ subspaceV H 0 ∧ g.IsHermitian} ↦
        rayleighQuotient H β G S_set g.1) ⟨hermPart f.1,
        Submodule.smul_mem _ _ (Submodule.add_mem _ f.2 hf_adj), hermPart_isHermitian f.1⟩

/-- Full spectral gap coincides with the Hermitian spectral gap
(`prop:compare spectral gap with hermitian spectral gap`). -/
theorem spectralGap_eq_hermSpectralGap {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) :
    spectralGap H β G S_set = hermSpectralGap H β G S_set := by
  refine le_antisymm ?_ ?_
  · rw [spectralGap_def, hermSpectralGap_def]; exact le_iInf fun f ↦ iInf_le _ f.1
  · rw [spectralGap_def, hermSpectralGap_def]
    refine le_iInf fun f ↦ le_rayleighQuotient_of_decomp (Finset.univ : Finset Bool) hSetup f
      (fun b ↦ if b then hermPart f else skewPart f)
      (by simpa [Fin.sum_univ_two] using (dirichletForm_herm_decomp hSetup f).symm)
      (by simpa [Fin.sum_univ_two] using (qVar_herm_decomp hSetup.isHermitian β f).symm) ?_
    intro b _
    cases b
    · exact iInf_le (fun g : {g : Matrix ι ι ℂ // g.IsHermitian} ↦
        rayleighQuotient H β G S_set g.1) ⟨skewPart f, skewPart_isHermitian f⟩
    · exact iInf_le (fun g : {g : Matrix ι ι ℂ // g.IsHermitian} ↦
        rayleighQuotient H β G S_set g.1) ⟨hermPart f, hermPart_isHermitian f⟩

private lemma kmsInner_coherent_formula {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (f : Matrix ι ι ℂ) :
    let ft := gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4)
    kmsInner H β f (Complex.I • (H * f - f * H)) =
      (-Complex.I) * (ftᴴ * H * ft - ft * H * ftᴴ).trace := by
  intro ft
  have hQ := (gibbsPow_isHermitian hH β (1 / 4)).eq
  have hQH : gibbsPow H β (1 / 4) * H = H * gibbsPow H β (1 / 4) :=
    (commute_gibbsPow_H H β (1 / 4)).eq
  have hftd : ftᴴ = gibbsPow H β (1 / 4) * fᴴ * gibbsPow H β (1 / 4) := by
    simp only [ft, Matrix.conjTranspose_mul, hQ, Matrix.mul_assoc]
  rw [kmsInner_smul_right, Complex.star_def, Complex.conj_I]; congr 1
  rw [kmsInner_def, ← gibbsPow_quarter_sq hH β]
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (gibbsPow H β (1 / 4))]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
  have t1 : (gibbsPow H β (1 / 4) * (f * (gibbsPow H β (1 / 4) * (gibbsPow H β (1 / 4) *
      (fᴴ * (H * gibbsPow H β (1 / 4))))))).trace = (ftᴴ * (H * ft)).trace := by
    rw [← hQH]
    calc (gibbsPow H β (1 / 4) * (f * (gibbsPow H β (1 / 4) * (gibbsPow H β (1 / 4) *
          (fᴴ * (gibbsPow H β (1 / 4) * H)))))).trace
        = (ft * (ftᴴ * H)).trace := by rw [hftd]; simp only [ft, Matrix.mul_assoc]
      _ = (ftᴴ * H * ft).trace := Matrix.trace_mul_comm ft (ftᴴ * H)
      _ = (ftᴴ * (H * ft)).trace := by simp only [Matrix.mul_assoc]
  have t2 : (gibbsPow H β (1 / 4) * (f * (gibbsPow H β (1 / 4) * (gibbsPow H β (1 / 4) *
      (H * (fᴴ * gibbsPow H β (1 / 4))))))).trace = (ft * (H * ftᴴ)).trace := by
    rw [← Matrix.mul_assoc (gibbsPow H β (1 / 4)) H, hQH, hftd]
    simp only [ft, Matrix.mul_assoc]
  rw [t1, t2]

/-- Adding the coherent term `I • [H, f]` leaves the real part of `⟨f, L(f)⟩_ρ` unchanged
(`prop:incoherent term is not important`, part 1). -/
theorem coherent_kmsInner_re_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) (f : Matrix ι ι ℂ) :
    (kmsInner H β f (Complex.I • (H * f - f * H) + daviesGen H G S_set f)).re =
      (kmsInner H β f (daviesGen H G S_set f)).re := by
  let ft := gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4)
  have hM : (ftᴴ * H * ft - ft * H * ftᴴ).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  have htr : star (ftᴴ * H * ft - ft * H * ftᴴ).trace = (ftᴴ * H * ft - ft * H * ftᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, hM.eq]
  have him : (ftᴴ * H * ft - ft * H * ftᴴ).trace.im = 0 := by
    have h := congrArg Complex.im htr; simp only [Complex.star_def, Complex.conj_im] at h; linarith
  rw [kmsInner_add_right, kmsInner_coherent_formula hH β f, Complex.add_re]
  change ((-Complex.I) * (ftᴴ * H * ft - ft * H * ftᴴ).trace).re + _ = _
  simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    zero_mul, neg_zero, him, mul_zero, sub_self, zero_add]

/-- For Hermitian observables `f`, the coherent term `I • [H, f]` vanishes identically in
`⟨f, L(f)⟩_ρ` (`prop:incoherent term is not important`, part 2). -/
theorem coherent_kmsInner_eq_of_isHermitian {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (G : ℝ → ℝ) (S_set : Finset (Matrix ι ι ℂ)) {f : Matrix ι ι ℂ} (hf : f.IsHermitian) :
    kmsInner H β f (Complex.I • (H * f - f * H) + daviesGen H G S_set f) =
      kmsInner H β f (daviesGen H G S_set f) := by
  rw [kmsInner_add_right, kmsInner_coherent_formula hH β f]
  have hQ := (gibbsPow_isHermitian hH β (1 / 4)).eq
  have hft : (gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4))ᴴ =
      gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, hf.eq, Matrix.mul_assoc]
  rw [hft, sub_self, Matrix.trace_zero, mul_zero, zero_add]

end DirichletAndReversibility

end Papers.arxiv_2510_07267
