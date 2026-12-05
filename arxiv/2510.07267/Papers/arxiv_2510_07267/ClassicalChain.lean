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

public import Papers.arxiv_2510_07267.Comparison

import PaperLib.Analysis.Matrix.SimultaneousHermitianDiag
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Classical Markov Chain Identification and $V_0$ Spectral Gap Comparison

This module identifies the action of a Davies generator $\mathcal{L}$ on observables diagonal in
an orthonormal eigenbasis $U$ of $H$ with the associated reversible classical Markov generator
$P_{\mathcal{L},U}$ (`def:classical Markov generator`), establishes attainment of the $V_0$
spectral gap $\lambda_{\mathcal{L},0} = \lambda_{\mathcal{L},0}^{\mathrm{H}} =
\min_U \lambda_{\mathcal{L},U,\mathrm{cl}}$ (`prop:classical chain V0`), proves equality for
simple-spectrum Hamiltonians (`prop:V0 equal classical for nondegenerate H`), and deduces the
quantum-to-classical spectral gap comparison theorem
(`thm:quantum vs classical spectral gap comparison`).

## Main declarations

- `Papers.arxiv_2510_07267.ketBra`, `Papers.arxiv_2510_07267.diagInBasis`:
  rank-one eigenbasis matrix units $|u_i\rangle\langle u_j|$ and diagonal observables in basis $U$.
- `Papers.arxiv_2510_07267.classicalPi_pos`, `Papers.arxiv_2510_07267.sum_classicalPi_eq_one`,
  `Papers.arxiv_2510_07267.classicalPi_mul_classicalRate_symm`: positivity, normalization, and
  classical detailed-balance reversibility (`eq:reversibility of classical MC`).
- `Papers.arxiv_2510_07267.re_inner_daviesGen_ketBra_eq_classicalRate`,
  `Papers.arxiv_2510_07267.dirichletForm_diagInBasis_eq_classicalDirichlet`,
  `Papers.arxiv_2510_07267.qVar_diagInBasis_eq_classicalVar`: Markov transition-rate and
  Dirichlet/variance identification (`spectral_gap_in_V0_vs_classical_chain.tex:20-68`).
- `Papers.arxiv_2510_07267.prop_classical_chain_V0`: attainment of $\lambda_{\mathcal{L},0}$
  by an optimal eigenbasis $\hat{U}$ (`prop:classical chain V0`, `intro.tex:188-197`).
- `Papers.arxiv_2510_07267.prop_V0_eq_classical_of_hasSimpleSpectrum`:
  `prop:V0 equal classical for nondegenerate H` (`intro.tex:142-144`).
- `Papers.arxiv_2510_07267.thm_quantum_vs_classical_spectral_gap_comparison`,
  `Papers.arxiv_2510_07267.thm_quantum_vs_classical_spectral_gap_comparison_of_hasSimpleSpectrum`:
  `thm:quantum vs classical spectral gap comparison` (`intro.tex:199-213`).

## Source correspondence

Corresponds to `intro.tex` lines 142--144 and 188--213, and
`spectral_gap_in_V0_vs_classical_chain.tex` lines 5--77.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal Matrix

namespace Papers.arxiv_2510_07267

section BasisMatrixUnits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenbasis rank-one matrix unit $|u_i\rangle\langle u_j| = U e_{ij} U^\dag$. -/
def ketBra (U : Matrix.unitaryGroup ι ℂ) (i j : ι) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * Matrix.single i j (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ

lemma ketBra_def (U : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    ketBra U i j = (U : Matrix ι ι ℂ) * Matrix.single i j (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ := by
  rfl

lemma ketBra_apply (U : Matrix.unitaryGroup ι ℂ) (i j a b : ι) :
    ketBra U i j a b = (U : Matrix ι ι ℂ) a i * star ((U : Matrix ι ι ℂ) b j) := by
  simp only [ketBra_def, Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk.symm]
    · simp
  · intro l _ hl
    rw [Finset.sum_eq_zero (fun k _ ↦ by simp [hl.symm]), zero_mul]
  · simp

lemma ketBra_conjTranspose (U : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    (ketBra U i j)ᴴ = ketBra U j i := by
  ext a b
  simp only [Matrix.conjTranspose_apply, ketBra_apply, star_mul, star_star, mul_comm]

lemma ketBra_isHermitian_diag (U : Matrix.unitaryGroup ι ℂ) (i : ι) :
    (ketBra U i i).IsHermitian :=
  ketBra_conjTranspose U i i

lemma ketBra_mul_ketBra (U : Matrix.unitaryGroup ι ℂ) (i j k l : ι) :
    ketBra U i j * ketBra U k l = if j = k then ketBra U i l else 0 := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hprod : Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ) =
      if j = k then Matrix.single i l (1 : ℂ) else 0 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp only [Matrix.single_apply]; split_ifs <;> simp_all
    · intro r _ hr
      simp [Matrix.single_apply, hr.symm]
    · simp
  calc ketBra U i j * ketBra U k l
      = (U : Matrix ι ι ℂ) * (Matrix.single i j (1 : ℂ) *
          ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * Matrix.single k l (1 : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by
        simp only [ketBra_def, Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (Matrix.single i j (1 : ℂ) * Matrix.single k l (1 : ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by rw [hUhU, Matrix.mul_one]
    _ = if j = k then ketBra U i l else 0 := by
        rw [hprod]; by_cases hjk : j = k <;> simp [hjk, ketBra_def]

lemma sum_ketBra_diag_eq_one (U : Matrix.unitaryGroup ι ℂ) :
    ∑ i : ι, ketBra U i i = 1 := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.2
  have hsum : ∑ i : ι, Matrix.single i i (1 : ℂ) = 1 := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, Matrix.one_apply]; split_ifs <;> simp_all
    · intro k _ hk; simp [hk]
    · simp
  simp only [ketBra_def, ← Matrix.mul_sum, ← Matrix.sum_mul, hsum, Matrix.mul_one, hUU]

lemma trace_ketBra (U : Matrix.unitaryGroup ι ℂ) (i j : ι) :
    (ketBra U i j).trace = if i = j then 1 else 0 := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [ketBra_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUhU, Matrix.one_mul]
  simp only [Matrix.trace, Matrix.diag]
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j <;> simp [hij, Ne.symm]
  · intro k _ hk; simp [hk.symm]
  · simp

lemma trace_ketBra_conjTranspose_mul (U : Matrix.unitaryGroup ι ℂ) (i j : ι)
    (A : Matrix ι ι ℂ) :
    ((ketBra U i j)ᴴ * A).trace = ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) i j := by
  rw [ketBra_conjTranspose, ketBra_def]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (U : Matrix ι ι ℂ)]
  have h1 : (Matrix.single j i (1 : ℂ) * ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ))).trace =
      ((U : Matrix ι ι ℂ)ᴴ * A * (U : Matrix ι ι ℂ)) i j := by
    simp only [Matrix.trace, Matrix.diag]
    rw [Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · simp
    · intro k _ hk
      rw [Matrix.mul_apply, Finset.sum_eq_zero]
      intro l _
      simp [hk.symm]
    · simp
  simpa only [Matrix.mul_assoc] using h1

private lemma isEigenbasisOf_conj {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    H = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (E i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  calc H = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * H *
          ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
    _ = (U : Matrix ι ι ℂ) * ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) *
          (U : Matrix ι ι ℂ)ᴴ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(isEigenbasisOf_iff _ _ _).mp hU]

private lemma mem_specFinset_of_eigenbasis {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ}
    {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (i : ι) : E i ∈ specFinset H := by
  have hH : H.IsHermitian := isHermitian_of_isEigenbasisOf hU
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hchar : H.charpoly = (Matrix.diagonal fun k ↦ (E k : ℂ)).charpoly := by
    rw [← (isEigenbasisOf_iff H U E).mp hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  have hroots : H.charpoly.roots = (Finset.univ.val.map E).map Complex.ofReal := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod_X_sub_C_map, Multiset.map_map]; rfl
  have hroots' : H.charpoly.roots = (Finset.univ.val.map hH.eigenvalues).map Complex.ofReal := by
    simpa [RCLike.ofReal_eq_complex_ofReal, Multiset.map_map] using hH.roots_charpoly_eq_eigenvalues
  have hmult : Finset.univ.val.map E = Finset.univ.val.map hH.eigenvalues :=
    Multiset.map_injective Complex.ofReal_injective (hroots.symm.trans hroots')
  have hmem : E i ∈ Finset.univ.val.map hH.eigenvalues := by
    rw [← hmult, Multiset.mem_map]; exact ⟨i, Finset.mem_univ i, rfl⟩
  rw [Multiset.mem_map] at hmem
  obtain ⟨k, _, hk⟩ := hmem
  exact (mem_specFinset_iff hH _).mpr ⟨k, hk⟩

lemma eigenspaceProj_mul_ketBra {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (μ : ℝ) (i j : ι) :
    eigenspaceProj H μ * ketBra U i j = if E i = μ then ketBra U i j else 0 := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [eigenspaceProj_eq_eigenbasis hU μ, ketBra_def]
  have hmul : (U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0) *
      (U : Matrix ι ι ℂ)ᴴ *
      ((U : Matrix ι ι ℂ) * Matrix.single i j (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0) *
        Matrix.single i j (1 : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hUhU, Matrix.one_mul]
  rw [hmul]
  have hdiag : Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0) *
      Matrix.single i j (1 : ℂ) =
      if E i = μ then Matrix.single i j (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.diagonal_mul, Matrix.single_apply]; split_ifs <;> simp_all
  rw [hdiag]
  by_cases hμ : E i = μ
  · simp only [hμ, ↓reduceIte]
  · simp only [hμ, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

lemma ketBra_mul_eigenspaceProj {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (μ : ℝ) (i j : ι) :
    ketBra U i j * eigenspaceProj H μ = if E j = μ then ketBra U i j else 0 := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [eigenspaceProj_eq_eigenbasis hU μ, ketBra_def]
  have hmul : ((U : Matrix ι ι ℂ) * Matrix.single i j (1 : ℂ) * (U : Matrix ι ι ℂ)ᴴ) *
      ((U : Matrix ι ι ℂ) * Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0) *
        (U : Matrix ι ι ℂ)ᴴ) =
      (U : Matrix ι ι ℂ) * (Matrix.single i j (1 : ℂ) *
        Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0)) * (U : Matrix ι ι ℂ)ᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hUhU, Matrix.one_mul]
  rw [hmul]
  have hdiag : Matrix.single i j (1 : ℂ) *
      Matrix.diagonal (fun k ↦ if E k = μ then (1 : ℂ) else 0) =
      if E j = μ then Matrix.single i j (1 : ℂ) else 0 := by
    ext a b
    simp only [Matrix.mul_diagonal, Matrix.single_apply]; split_ifs <;> simp_all
  rw [hdiag]
  by_cases hμ : E j = μ
  · simp only [hμ, ↓reduceIte]
  · simp only [hμ, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

lemma ketBra_mem_subspaceV {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (i j : ι) : ketBra U i j ∈ subspaceV H (E i - E j) := by
  rw [mem_subspaceV_iff_bohrProj_eq, bohrProj_def]
  rw [Finset.sum_eq_single (E i), Finset.sum_eq_single (E j)]
  · simp [eigenspaceProj_mul_ketBra hU, ketBra_mul_eigenspaceProj hU]
  · intro e₂ _ he₂
    by_cases hdiff : E i - e₂ = E i - E j
    · exact absurd (by linarith) he₂
    · simp [hdiff]
  · intro hnot; exact absurd (mem_specFinset_of_eigenbasis hU j) hnot
  · intro e₁ _ he₁
    refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
    by_cases hdiff : e₁ - e₂ = E i - E j
    · rw [ite_eq_left hdiff, eigenspaceProj_mul_ketBra hU, ite_eq_right (Ne.symm he₁),
        Matrix.zero_mul]
    · simp [hdiff]
  · intro hnot; exact absurd (mem_specFinset_of_eigenbasis hU i) hnot

/-- Observable diagonal in the unitary eigenbasis `U` with real diagonal entries `F`. -/
def diagInBasis (U : Matrix.unitaryGroup ι ℂ) (F : ι → ℝ) : Matrix ι ι ℂ :=
  (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (F i : ℂ)) * (U : Matrix ι ι ℂ)ᴴ

lemma diagInBasis_def (U : Matrix.unitaryGroup ι ℂ) (F : ι → ℝ) :
    diagInBasis U F = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (F i : ℂ)) *
      (U : Matrix ι ι ℂ)ᴴ := by
  rfl

lemma diagInBasis_eq_sum_ketBra (U : Matrix.unitaryGroup ι ℂ) (F : ι → ℝ) :
    diagInBasis U F = ∑ i : ι, (F i : ℂ) • ketBra U i i := by
  have hdiag : Matrix.diagonal (fun i ↦ (F i : ℂ)) =
      ∑ i : ι, (F i : ℂ) • Matrix.single i i (1 : ℂ) := by
    ext a b
    rw [Matrix.sum_apply, Finset.sum_eq_single a]
    · simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp_all
    · intro k _ hk; simp [hk]
    · simp
  simp only [diagInBasis_def, hdiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, ketBra_def]

lemma diagInBasis_isHermitian (U : Matrix.unitaryGroup ι ℂ) (F : ι → ℝ) :
    (diagInBasis U F).IsHermitian := by
  have hD : (Matrix.diagonal (fun i ↦ (F i : ℂ))).IsHermitian := by
    ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm]
  rw [diagInBasis_def]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul (U : Matrix ι ι ℂ)ᴴ hD

lemma diagInBasis_mem_subspaceV_zero {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (F : ι → ℝ) : diagInBasis U F ∈ subspaceV H 0 := by
  rw [mem_subspaceV_zero_iff_commute (isHermitian_of_isEigenbasisOf hU), commute_iff_eq]
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  have hH : H = diagInBasis U E := isEigenbasisOf_conj hU
  rw [hH]
  simp only [diagInBasis_def, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hUhU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hUhU, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  congr 2; ext i j
  by_cases hij : i = j <;> simp [hij, mul_comm]

end BasisMatrixUnits

section ClassicalChainIdentification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma classicalPi_eq {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (β : ℝ) (i : ι) :
    classicalPi H β U i = (gibbsPartition H β)⁻¹ * Real.exp (-β * E i) := by
  have : Nonempty ι := ⟨i⟩
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [classicalPi_def, ← gibbsPow_one H β, gibbsPow_eq_eigenbasis hU β 1]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U : Matrix ι ι ℂ)ᴴ (U : Matrix ι ι ℂ), hUhU, Matrix.one_mul,
    Matrix.mul_one]
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_re, Real.rpow_neg_one, mul_one]

lemma classicalPi_pos {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) (i : ι) : 0 < classicalPi H β U i := by
  have : Nonempty ι := ⟨i⟩
  have hpos := gibbsMat_posDef hH β
  let v : ι → ℂ := fun a ↦ (U : Matrix ι ι ℂ) a i
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
      (Matrix.mem_unitaryGroup_iff').mp U.2
    have h1 : ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) i i = (1 : ℂ) := by
      rw [hUhU]; simp
    have hv0_ap : ∀ a, (U : Matrix ι ι ℂ) a i = 0 := fun a ↦ congrFun hv0 a
    have h0 : ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) i i = 0 := by
      simp [Matrix.mul_apply, hv0_ap]
    rw [h1] at h0; exact one_ne_zero h0
  have hre : 0 < (star v ⬝ᵥ gibbsMat H β *ᵥ v).re := hpos.re_dotProduct_pos hv_ne
  have heq : (((U : Matrix ι ι ℂ)ᴴ * gibbsMat H β * (U : Matrix ι ι ℂ)) i i) =
      star v ⬝ᵥ gibbsMat H β *ᵥ v := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.star_apply, v, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  simpa [classicalPi_def, heq] using hre

lemma classicalPi_nonneg {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) (i : ι) : 0 ≤ classicalPi H β U i :=
  (classicalPi_pos hH β U i).le

lemma sum_classicalPi_eq_one [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    (U : Matrix.unitaryGroup ι ℂ) : ∑ i : ι, classicalPi H β U i = 1 := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  simp only [classicalPi_def, ← Complex.re_sum]
  change (((U : Matrix ι ι ℂ)ᴴ * gibbsMat H β * (U : Matrix ι ι ℂ)).trace).re = 1
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, trace_gibbsMat_eq_one hH β,
    Complex.one_re]

lemma classicalRate_nonneg {G : ℝ → ℝ} (hG : HasNonnegRates G) (S_set : Finset (Matrix ι ι ℂ))
    (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ) (i j : ι) :
    0 ≤ classicalRate G S_set U E i j := by
  rw [classicalRate_def]
  exact mul_nonneg ((hasNonnegRates_iff G).mp hG _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma classicalPi_mul_classicalRate_symm {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (i j : ι) :
    classicalPi H β U i * classicalRate G S_set U E i j =
      classicalPi H β U j * classicalRate G S_set U E j i := by
  have : Nonempty ι := ⟨i⟩
  rw [classicalPi_eq hU β i, classicalPi_eq hU β j, classicalRate_def, classicalRate_def]
  have hSA := (hasJumpSelfAdjoint_iff S_set).mp hSetup.jumpSelfAdjoint
  have hsum : ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j‖ ^ 2 =
      ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i‖ ^ 2 := by
    refine Finset.sum_bijective Matrix.conjTranspose
      (Function.Involutive.bijective Matrix.conjTranspose_conjTranspose)
      (fun S ↦ ⟨fun hS ↦ hSA S hS, fun hS ↦ by simpa using hSA Sᴴ hS⟩) fun S _ ↦ ?_
    have hconj : ((U : Matrix ι ι ℂ)ᴴ * Sᴴ * (U : Matrix ι ι ℂ)) j i =
        star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j) := by
      have h := congrFun (congrFun (by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc] :
        ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ))ᴴ =
          (U : Matrix ι ι ℂ)ᴴ * Sᴴ * (U : Matrix ι ι ℂ)) j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    rw [hconj, norm_star]
  have hDB := (isDetailedBalance_iff G β).mp hSetup.detailedBalance (E j - E i)
  rw [neg_sub] at hDB
  have hexp : Real.exp (-β * E i) * Real.exp (-β * (E j - E i)) = Real.exp (-β * E j) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsum, hDB]
  calc (gibbsPartition H β)⁻¹ * Real.exp (-β * E i) *
        (G (E i - E j) * Real.exp (-β * (E j - E i)) *
          ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i‖ ^ 2)
      = (gibbsPartition H β)⁻¹ * (Real.exp (-β * E i) * Real.exp (-β * (E j - E i))) *
          (G (E i - E j) *
            ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i‖ ^ 2) := by ring
    _ = _ := by rw [hexp]

lemma daviesGen_one_eq_zero (H : Matrix ι ι ℂ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) : daviesGen H G S_set 1 = 0 := by
  rw [daviesGen_def]
  refine Finset.sum_eq_zero fun ω _ ↦ Finset.sum_eq_zero fun S _ ↦ ?_
  rw [daviesTerm_def]; dsimp only
  simp [← two_smul ℂ]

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

private lemma conj_ketBra (U : Matrix.unitaryGroup ι ℂ) (k l : ι) :
    (U : Matrix ι ι ℂ)ᴴ * ketBra U k l * (U : Matrix ι ι ℂ) = Matrix.single k l (1 : ℂ) := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  calc (U : Matrix ι ι ℂ)ᴴ * ketBra U k l * (U : Matrix ι ι ℂ)
      = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * Matrix.single k l (1 : ℂ) *
          ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp only [ketBra_def, Matrix.mul_assoc]
    _ = Matrix.single k l (1 : ℂ) := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]

private lemma conj_eigenspaceProj_mul_eigenspaceProj {H : Matrix ι ι ℂ}
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    (e₁ e₂ : ℝ) (S : Matrix ι ι ℂ) (a b : ι) :
    ((U : Matrix ι ι ℂ)ᴴ * (eigenspaceProj H e₁ * S * eigenspaceProj H e₂) *
      (U : Matrix ι ι ℂ)) a b =
      if E a = e₁ ∧ E b = e₂ then ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) a b else 0 := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  rw [eigenspaceProj_eq_eigenbasis hU e₁, eigenspaceProj_eq_eigenbasis hU e₂]
  let D₁ := Matrix.diagonal (fun k ↦ if E k = e₁ then (1 : ℂ) else 0)
  let D₂ := Matrix.diagonal (fun k ↦ if E k = e₂ then (1 : ℂ) else 0)
  have heq : (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * D₁ * (U : Matrix ι ι ℂ)ᴴ * S *
      ((U : Matrix ι ι ℂ) * D₂ * (U : Matrix ι ι ℂ)ᴴ)) * (U : Matrix ι ι ℂ) =
      D₁ * ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) * D₂ := by
    calc (U : Matrix ι ι ℂ)ᴴ * ((U : Matrix ι ι ℂ) * D₁ * (U : Matrix ι ι ℂ)ᴴ * S *
          ((U : Matrix ι ι ℂ) * D₂ * (U : Matrix ι ι ℂ)ᴴ)) * (U : Matrix ι ι ℂ)
        = ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * D₁ *
            ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) * D₂ *
            ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
      _ = D₁ * ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) * D₂ := by
          rw [hUhU, Matrix.one_mul, Matrix.mul_one]
  rw [heq]
  simp only [D₁, D₂, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h1 : E a = e₁ <;> by_cases h2 : E b = e₂ <;> simp [h1, h2]

private lemma conj_bohrProj_entry {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (ω : ℝ) (S : Matrix ι ι ℂ) (a b : ι) :
    ((U : Matrix ι ι ℂ)ᴴ * bohrProj H ω S * (U : Matrix ι ι ℂ)) a b =
      if E a - E b = ω then ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) a b else 0 := by
  rw [bohrProj_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  rw [Finset.sum_eq_single (E a)]
  · simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    rw [Finset.sum_eq_single (E b)]
    · by_cases hdiff : E a - E b = ω <;>
        simp [hdiff, conj_eigenspaceProj_mul_eigenspaceProj hU]
    · intro e₂ _ he₂
      by_cases hdiff : E a - e₂ = ω
      · simp [hdiff, conj_eigenspaceProj_mul_eigenspaceProj hU, he₂.symm]
      · simp [hdiff]
    · intro hnot; exact absurd (mem_specFinset_of_eigenbasis hU b) hnot
  · intro e₁ _ he₁
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun e₂ _ ↦ ?_
    by_cases hdiff : e₁ - e₂ = ω
    · simp [hdiff, conj_eigenspaceProj_mul_eigenspaceProj hU, he₁.symm]
    · simp [hdiff]
  · intro hnot; exact absurd (mem_specFinset_of_eigenbasis hU a) hnot

lemma inner_daviesGen_ketBra_eq {H : Matrix ι ι ℂ} (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) {i j k l : ι} :
    ((ketBra U i j)ᴴ * daviesGen H G S_set (ketBra U k l)).trace =
      ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (G ω : ℂ) *
        ((if E k - E i = ω ∧ E l - E j = ω then
            star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) k i) *
              ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) l j else 0) -
          (1 / 2 : ℂ) *
            ((if j = l then ∑ r : ι, if E r - E i = ω ∧ E r - E k = ω then
                star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r i) *
                  ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r k else 0 else 0) +
              (if i = k then ∑ r : ι, if E r - E l = ω ∧ E r - E j = ω then
                star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r l) *
                  ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r j else 0 else 0))) := by
  have hU1 : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 :=
    (Matrix.mem_unitaryGroup_iff).mp U.2
  rw [trace_ketBra_conjTranspose_mul, daviesGen_def, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [daviesTerm_def]; dsimp only
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  let Sω := (U : Matrix ι ι ℂ)ᴴ * bohrProj H ω S * (U : Matrix ι ι ℂ)
  have hSω_H : (U : Matrix ι ι ℂ)ᴴ * (bohrProj H ω S)ᴴ * (U : Matrix ι ι ℂ) = Sωᴴ := by
    simp [Sω, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hconj2 : ∀ X Y : Matrix ι ι ℂ,
      (U : Matrix ι ι ℂ)ᴴ * (X * Y) * (U : Matrix ι ι ℂ) =
      ((U : Matrix ι ι ℂ)ᴴ * X * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * Y * (U : Matrix ι ι ℂ)) := fun X Y ↦ by
    calc (U : Matrix ι ι ℂ)ᴴ * (X * Y) * (U : Matrix ι ι ℂ)
        = (U : Matrix ι ι ℂ)ᴴ * X * (((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * Y) *
            (U : Matrix ι ι ℂ) := by rw [hU1, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hconj3 : ∀ X Y Z : Matrix ι ι ℂ,
      (U : Matrix ι ι ℂ)ᴴ * (X * Y * Z) * (U : Matrix ι ι ℂ) =
      ((U : Matrix ι ι ℂ)ᴴ * X * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * Y * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * Z * (U : Matrix ι ι ℂ)) := fun X Y Z ↦ by
    rw [hconj2 (X * Y) Z, hconj2 X Y]
  have hA1 : ((U : Matrix ι ι ℂ)ᴴ * ((bohrProj H ω S)ᴴ * ketBra U k l * bohrProj H ω S) *
      (U : Matrix ι ι ℂ)) i j = Sωᴴ i k * Sω l j := by
    rw [hconj3, hSω_H, conj_ketBra]; change (Sωᴴ * Matrix.single k l (1 : ℂ) * Sω) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · simp
      · intro r _ hr; simp [hr.symm]
      · simp
    · intro r _ hr
      rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
      intro s _; simp [hr.symm]
    · simp
  have hA2 : ((U : Matrix ι ι ℂ)ᴴ * ((bohrProj H ω S)ᴴ * bohrProj H ω S * ketBra U k l) *
      (U : Matrix ι ι ℂ)) i j = if j = l then ∑ r : ι, Sωᴴ i r * Sω r k else 0 := by
    rw [hconj2, hconj2, hSω_H, conj_ketBra]
    change (Sωᴴ * Sω * Matrix.single k l (1 : ℂ)) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases hjl : j = l
      · subst hjl; simp [Matrix.mul_apply]
      · simp [hjl, Ne.symm hjl]
    · intro r _ hr; simp [hr.symm]
    · simp
  have hA3 : ((U : Matrix ι ι ℂ)ᴴ * (ketBra U k l * ((bohrProj H ω S)ᴴ * bohrProj H ω S)) *
      (U : Matrix ι ι ℂ)) i j = if i = k then ∑ r : ι, Sωᴴ l r * Sω r j else 0 := by
    rw [hconj2, hconj2, hSω_H, conj_ketBra]
    change (Matrix.single k l (1 : ℂ) * (Sωᴴ * Sω)) i j = _
    rw [Matrix.mul_apply, Finset.sum_eq_single l]
    · by_cases hik : i = k
      · subst hik; simp [Matrix.mul_apply]
      · simp [hik, Ne.symm hik]
    · intro r _ hr; simp [hr.symm]
    · simp
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, hA1, hA2, hA3]
  have h1 : Sωᴴ i k * Sω l j =
      if E k - E i = ω ∧ E l - E j = ω then
        star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) k i) *
          ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) l j else 0 := by
    simp only [Sω, Matrix.conjTranspose_apply, conj_bohrProj_entry hU]
    by_cases h1 : E k - E i = ω <;> by_cases h2 : E l - E j = ω <;> simp [h1, h2]
  have h2 : (∑ r : ι, Sωᴴ i r * Sω r k) = ∑ r : ι, if E r - E i = ω ∧ E r - E k = ω then
      star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r i) *
        ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r k else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Sω, Matrix.conjTranspose_apply, conj_bohrProj_entry hU]
    by_cases hr1 : E r - E i = ω <;> by_cases hr2 : E r - E k = ω <;> simp [hr1, hr2]
  have h3 : (∑ r : ι, Sωᴴ l r * Sω r j) = ∑ r : ι, if E r - E l = ω ∧ E r - E j = ω then
      star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r l) *
        ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) r j else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [Sω, Matrix.conjTranspose_apply, conj_bohrProj_entry hU]
    by_cases hr1 : E r - E l = ω <;> by_cases hr2 : E r - E j = ω <;> simp [hr1, hr2]
  rw [h1, h2, h3]

lemma re_inner_daviesGen_ketBra_eq_classicalRate {H : Matrix ι ι ℂ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSA : HasJumpSelfAdjoint S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    {i j : ι} (hij : i ≠ j) :
    ((ketBra U i i)ᴴ * daviesGen H G S_set (ketBra U j j)).trace.re =
      classicalRate G S_set U E i j := by
  have htr := inner_daviesGen_ketBra_eq G S_set hU (i := i) (j := i) (k := j) (l := j)
  simp only [hij, ↓reduceIte, mul_zero, add_zero, sub_zero] at htr
  have hmem : E j - E i ∈ bohrFreqs H := (mem_bohrFreqs_iff H _).mpr
    ⟨E j, mem_specFinset_of_eigenbasis hU j, E i, mem_specFinset_of_eigenbasis hU i, rfl⟩
  rw [htr, Finset.sum_eq_single (E j - E i)]
  · have hsum : ∑ S ∈ S_set, (G (E j - E i) : ℂ) *
        (if E j - E i = E j - E i ∧ E j - E i = E j - E i then
          star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i) *
            ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i else 0) =
        ((G (E j - E i) * ∑ S ∈ S_set,
          ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j‖ ^ 2 : ℝ) : ℂ) := by
      have hbi : ∑ S ∈ S_set,
          ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j‖ ^ 2 =
          ∑ S ∈ S_set, ‖((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) j i‖ ^ 2 := by
        refine Finset.sum_bijective Matrix.conjTranspose
          (Function.Involutive.bijective Matrix.conjTranspose_conjTranspose)
          (fun S ↦ ⟨fun hS ↦ ((hasJumpSelfAdjoint_iff S_set).mp hSA) S hS,
            fun hS ↦ by simpa using ((hasJumpSelfAdjoint_iff S_set).mp hSA) Sᴴ hS⟩)
          fun S _ ↦ ?_
        have hconj : ((U : Matrix ι ι ℂ)ᴴ * Sᴴ * (U : Matrix ι ι ℂ)) j i =
            star (((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ)) i j) := by
          have h := congrFun (congrFun (by
            simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.mul_assoc] :
            ((U : Matrix ι ι ℂ)ᴴ * S * (U : Matrix ι ι ℂ))ᴴ =
              (U : Matrix ι ι ℂ)ᴴ * Sᴴ * (U : Matrix ι ι ℂ)) j) i
          simpa [Matrix.conjTranspose_apply] using h.symm
        rw [hconj, norm_star]
      rw [hbi, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [ite_eq_left ⟨rfl, rfl⟩]; congr 1
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, Complex.ofReal_re, classicalRate_def]
  · intro ω _ hω
    exact Finset.sum_eq_zero fun S _ ↦ by simp [hω.symm]
  · exact fun hnot ↦ absurd hmem hnot

lemma sum_classicalRate_eq_neg_inner_daviesGen_ketBra {H : Matrix ι ι ℂ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSA : HasJumpSelfAdjoint S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (i : ι) :
    -((ketBra U i i)ᴴ * daviesGen H G S_set (ketBra U i i)).trace.re =
      ∑ j ∈ Finset.univ.erase i, classicalRate G S_set U E i j := by
  have hdav_sum : ∑ j : ι, daviesGen H G S_set (ketBra U j j) = 0 := by
    rw [← daviesGen_sum Finset.univ H G S_set (fun j ↦ ketBra U j j), sum_ketBra_diag_eq_one,
      daviesGen_one_eq_zero]
  have htr0 : ∑ j : ι, ((ketBra U i i)ᴴ * daviesGen H G S_set (ketBra U j j)).trace.re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hdav_sum, Matrix.mul_zero,
      Matrix.trace_zero, Complex.zero_re]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at htr0
  have hsum : ∑ j ∈ Finset.univ.erase i,
      ((ketBra U i i)ᴴ * daviesGen H G S_set (ketBra U j j)).trace.re =
      ∑ j ∈ Finset.univ.erase i, classicalRate G S_set U E i j :=
    Finset.sum_congr rfl fun j hj ↦
      re_inner_daviesGen_ketBra_eq_classicalRate hSA hU (Finset.ne_of_mem_erase hj).symm
  linarith

lemma gibbsPow_mul_ketBra {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (β m : ℝ) (i j : ι) :
    gibbsPow H β m * ketBra U i j =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E i) : ℝ) : ℂ) • ketBra U i j := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  let D := Matrix.diagonal (fun k ↦ ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E k) : ℝ) : ℂ))
  have hD : D * Matrix.single i j (1 : ℂ) =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E i) : ℝ) : ℂ) •
        Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [D, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> simp_all
  calc gibbsPow H β m * ketBra U i j
      = (U : Matrix ι ι ℂ) * (D * ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) *
          Matrix.single i j (1 : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [gibbsPow_eq_eigenbasis hU β m, ketBra_def]; simp only [D, Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (D * Matrix.single i j (1 : ℂ)) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [hUhU, Matrix.mul_one]
    _ = _ := by rw [hD, Matrix.mul_smul, Matrix.smul_mul, ketBra_def]

lemma ketBra_mul_gibbsPow {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (β m : ℝ) (i j : ι) :
    ketBra U i j * gibbsPow H β m =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E j) : ℝ) : ℂ) • ketBra U i j := by
  have hUhU : (U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ) = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp U.2
  let D := Matrix.diagonal (fun k ↦ ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E k) : ℝ) : ℂ))
  have hD : Matrix.single i j (1 : ℂ) * D =
      ((gibbsPartition H β ^ (-m) * Real.exp (-β * m * E j) : ℝ) : ℂ) •
        Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [D, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    split_ifs <;> simp_all
  calc ketBra U i j * gibbsPow H β m
      = (U : Matrix ι ι ℂ) * (Matrix.single i j (1 : ℂ) *
          ((U : Matrix ι ι ℂ)ᴴ * (U : Matrix ι ι ℂ)) * D) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [gibbsPow_eq_eigenbasis hU β m, ketBra_def]; simp only [D, Matrix.mul_assoc]
    _ = (U : Matrix ι ι ℂ) * (Matrix.single i j (1 : ℂ) * D) * (U : Matrix ι ι ℂ)ᴴ := by
        rw [hUhU, Matrix.mul_one]
    _ = _ := by rw [hD, Matrix.mul_smul, Matrix.smul_mul, ketBra_def]

lemma kmsInner_ketBra {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (i j k l : ι) :
    kmsInner H β (ketBra U i j) (ketBra U k l) =
      if i = k ∧ j = l then
        ((Real.sqrt (classicalPi H β U i * classicalPi H β U j) : ℝ) : ℂ) else 0 := by
  have : Nonempty ι := ⟨i⟩
  rw [kmsInner_def, gibbsPow_mul_ketBra hU β (1 / 2) i j, Matrix.smul_mul,
    ketBra_mul_gibbsPow hU β (1 / 2) i j]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [ketBra_conjTranspose, ketBra_mul_ketBra]
  have hdi : gibbsPartition H β ^ (-(1 / 2 : ℝ)) * Real.exp (-β * (1 / 2) * E i) =
      Real.sqrt (classicalPi H β U i) := by
    rw [classicalPi_eq hU β i, ← Real.sqrt_sq (mul_nonneg
      (Real.rpow_pos_of_pos (gibbsPartition_pos hH β) _).le (Real.exp_nonneg _)),
      sq, mul_mul_mul_comm, ← Real.rpow_add (gibbsPartition_pos hH β), ← Real.exp_add]
    rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, Real.rpow_neg_one,
      show -β * (1 / 2) * E i + -β * (1 / 2) * E i = -β * E i by ring]
  have hdj : gibbsPartition H β ^ (-(1 / 2 : ℝ)) * Real.exp (-β * (1 / 2) * E j) =
      Real.sqrt (classicalPi H β U j) := by
    rw [classicalPi_eq hU β j, ← Real.sqrt_sq (mul_nonneg
      (Real.rpow_pos_of_pos (gibbsPartition_pos hH β) _).le (Real.exp_nonneg _)),
      sq, mul_mul_mul_comm, ← Real.rpow_add (gibbsPartition_pos hH β), ← Real.exp_add]
    rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, Real.rpow_neg_one,
      show -β * (1 / 2) * E j + -β * (1 / 2) * E j = -β * E j by ring]
  rw [hdi, hdj]
  by_cases hjl : j = l
  · subst hjl
    rw [ite_eq_left rfl, trace_ketBra]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl⟩, mul_one, ← Complex.ofReal_mul,
        ← Real.sqrt_mul (classicalPi_nonneg hH β U i)]
    · simp [hik]
  · simp [hjl]

lemma trace_gibbsMat_ketBra {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) (β : ℝ) (i j : ι) :
    (gibbsMat H β * ketBra U i j).trace = if i = j then (classicalPi H β U i : ℂ) else 0 := by
  have : Nonempty ι := ⟨i⟩
  rw [← gibbsPow_one H β, gibbsPow_mul_ketBra hU β 1 i j, Matrix.trace_smul, smul_eq_mul,
    trace_ketBra, classicalPi_eq hU β i]
  by_cases hij : i = j <;> simp [hij, Real.rpow_neg_one]

private lemma kmsInner_left_ketBra_diag {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E)
    (A : Matrix ι ι ℂ) (i : ι) :
    kmsInner H β A (ketBra U i i) =
      (classicalPi H β U i : ℂ) * ((ketBra U i i)ᴴ * A).trace := by
  have : Nonempty ι := ⟨i⟩
  have h1 : kmsInner H β A (ketBra U i i) =
      ((gibbsPow H β (1 / 2) * ketBra U i i * gibbsPow H β (1 / 2)) * A).trace := by
    rw [kmsInner_def, (ketBra_isHermitian_diag U i).eq]
    calc (gibbsPow H β (1 / 2) * A * gibbsPow H β (1 / 2) * ketBra U i i).trace
        = (gibbsPow H β (1 / 2) * (A * (gibbsPow H β (1 / 2) * ketBra U i i))).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * (gibbsPow H β (1 / 2) * ketBra U i i * gibbsPow H β (1 / 2))).trace := by
          rw [Matrix.trace_mul_comm (gibbsPow H β (1 / 2))]
          simp only [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm A _
  rw [h1, gibbsPow_mul_ketBra hU β (1 / 2) i i, Matrix.smul_mul,
    ketBra_mul_gibbsPow hU β (1 / 2) i i, smul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  have hsq : (gibbsPartition H β ^ (-(1 / 2 : ℝ)) * Real.exp (-β * (1 / 2) * E i)) *
      (gibbsPartition H β ^ (-(1 / 2 : ℝ)) * Real.exp (-β * (1 / 2) * E i)) =
      classicalPi H β U i := by
    rw [classicalPi_eq hU β i, mul_mul_mul_comm, ← Real.rpow_add (gibbsPartition_pos hH β),
      ← Real.exp_add, show -(1 / 2 : ℝ) + -(1 / 2) = -1 by ring, Real.rpow_neg_one,
      show -β * (1 / 2) * E i + -β * (1 / 2) * E i = -β * E i by ring]
  rw [← Complex.ofReal_mul, hsq, (ketBra_isHermitian_diag U i).eq]

lemma dirichletForm_diagInBasis_eq_classicalDirichlet {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (F : ι → ℝ) :
    dirichletForm H β G S_set (diagInBasis U F) = classicalDirichlet H β G S_set U E F := by
  have hSA := hSetup.jumpSelfAdjoint
  have hlin : daviesGen H G S_set (diagInBasis U F) =
      ∑ i : ι, (F i : ℂ) • daviesGen H G S_set (ketBra U i i) := by
    rw [diagInBasis_eq_sum_ketBra, daviesGen_sum Finset.univ H G S_set]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [daviesGen_def, daviesTerm_def, Matrix.mul_smul, Matrix.smul_mul, smul_add,
      smul_sub, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun ω _ ↦ Finset.sum_congr rfl fun S _ ↦ ?_
    exact congr_arg₂ (· - ·) (congr_arg₂ (· • ·) (by ring) rfl)
      (congr_arg₂ (· + ·) (congr_arg₂ (· • ·) (by ring) rfl)
        (congr_arg₂ (· • ·) (by ring) rfl))
  rw [dirichletForm_def, dirichletFormC_def]
  conv_lhs =>
    arg 1; arg 1; arg 4; rw [diagInBasis_eq_sum_ketBra]
  rw [kmsInner_sum_right]
  have hterm : ∀ j : ι, kmsInner H β (daviesGen H G S_set (diagInBasis U F))
      ((F j : ℂ) • ketBra U j j) =
      ∑ i : ι, ((F j * F i * classicalPi H β U j : ℝ) : ℂ) *
        ((ketBra U j j)ᴴ * daviesGen H G S_set (ketBra U i i)).trace := fun j ↦ by
    rw [kmsInner_smul_right, Complex.star_def, Complex.conj_ofReal,
      kmsInner_left_ketBra_diag hSetup.isHermitian β hU, hlin, Matrix.mul_sum, Matrix.trace_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    push_cast; ring
  simp_rw [hterm]
  rw [Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
  simp_rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsplit : ∀ j : ι,
      -(∑ i : ι, F j * F i * classicalPi H β U j *
        ((ketBra U j j)ᴴ * daviesGen H G S_set (ketBra U i i)).trace.re) =
      F j ^ 2 * classicalPi H β U j *
        (∑ i ∈ Finset.univ.erase j, classicalRate G S_set U E j i) -
      ∑ i ∈ Finset.univ.erase j,
        F j * F i * classicalPi H β U j * classicalRate G S_set U E j i := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), neg_add, sub_eq_add_neg]
    congr 1
    · rw [← sum_classicalRate_eq_neg_inner_daviesGen_ketBra hSA hU j]; ring
    · congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [re_inner_daviesGen_ketBra_eq_classicalRate hSA hU (Finset.ne_of_mem_erase hi).symm]
  simp_rw [hsplit]
  have hcomb : ∀ j : ι,
      (F j ^ 2 * classicalPi H β U j *
          ∑ i ∈ Finset.univ.erase j, classicalRate G S_set U E j i -
        ∑ i ∈ Finset.univ.erase j,
          F j * F i * classicalPi H β U j * classicalRate G S_set U E j i) =
      ∑ i : ι, (F j ^ 2 * (classicalPi H β U j * classicalRate G S_set U E j i) -
        F j * F i * (classicalPi H β U j * classicalRate G S_set U E j i)) := fun j ↦ by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiag0 : F j ^ 2 * (classicalPi H β U j * classicalRate G S_set U E j j) -
        F j * F j * (classicalPi H β U j * classicalRate G S_set U E j j) = 0 := by ring
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag0, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hcomb, Finset.sum_sub_distrib]
  rw [classicalDirichlet_def]
  have hexp : ∑ i : ι, ∑ j : ι,
      (F i - F j) ^ 2 * classicalPi H β U i * classicalRate G S_set U E i j =
      (∑ i : ι, ∑ j : ι, F i ^ 2 * (classicalPi H β U i * classicalRate G S_set U E i j)) +
      (∑ i : ι, ∑ j : ι, F j ^ 2 * (classicalPi H β U i * classicalRate G S_set U E i j)) -
      2 * (∑ i : ι, ∑ j : ι,
        F i * F j * (classicalPi H β U i * classicalRate G S_set U E i j)) := by
    have hpt : ∀ i j : ι,
        (F i - F j) ^ 2 * classicalPi H β U i * classicalRate G S_set U E i j =
        (F i ^ 2 * (classicalPi H β U i * classicalRate G S_set U E i j) +
          F j ^ 2 * (classicalPi H β U i * classicalRate G S_set U E i j)) -
          2 * (F i * F j * (classicalPi H β U i * classicalRate G S_set U E i j)) := by
      intro i j; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsymm : (∑ i : ι, ∑ j : ι,
      F j ^ 2 * (classicalPi H β U i * classicalRate G S_set U E i j)) =
      ∑ j : ι, ∑ i : ι, F j ^ 2 * (classicalPi H β U j * classicalRate G S_set U E j i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [classicalPi_mul_classicalRate_symm hSetup hU i j]
  rw [hexp, hsymm]; ring

lemma qVar_diagInBasis_eq_classicalVar {H : Matrix ι ι ℂ} {U : Matrix.unitaryGroup ι ℂ}
    {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (β : ℝ) (F : ι → ℝ) :
    qVar H β (diagInBasis U F) = classicalVar H β U F := by
  have hH : H.IsHermitian := isHermitian_of_isEigenbasisOf hU
  have hK : kmsInner H β (diagInBasis U F) (diagInBasis U F) =
      ((∑ i : ι, classicalPi H β U i * F i ^ 2 : ℝ) : ℂ) := by
    rw [diagInBasis_eq_sum_ketBra, kmsInner_sum_left]
    simp_rw [kmsInner_sum_right, kmsInner_smul_left, kmsInner_smul_right, Complex.star_def,
      Complex.conj_ofReal]
    have hdiag : ∀ i : ι, (∑ k : ι, (F i : ℂ) * ((F k : ℂ) *
        kmsInner H β (ketBra U i i) (ketBra U k k))) =
        ((classicalPi H β U i * F i ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · rw [kmsInner_ketBra hH β hU i i i i, ite_eq_left ⟨rfl, rfl⟩, ← sq,
          Real.sqrt_sq (classicalPi_nonneg hH β U i)]
        push_cast; ring
      · intro k _ hk; simp [kmsInner_ketBra hH β hU, hk.symm]
      · simp
    simp_rw [hdiag, Complex.ofReal_sum]
  have htr : (gibbsMat H β * diagInBasis U F).trace =
      ((∑ i : ι, classicalPi H β U i * F i : ℝ) : ℂ) := by
    rw [diagInBasis_eq_sum_ketBra, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_gibbsMat_ketBra hU β i i,
      ite_eq_left rfl, Complex.ofReal_mul, mul_comm]
  rw [qVar_def, (diagInBasis_isHermitian U F).eq, hK, htr, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re, classicalVar_def, sq]

lemma rayleighQuotient_diagInBasis_eq_classicalRayleigh {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) (F : ι → ℝ) :
    rayleighQuotient H β G S_set (diagInBasis U F) = classicalRayleigh H β G S_set U E F := by
  rw [rayleighQuotient_def, classicalRayleigh_def,
    dirichletForm_diagInBasis_eq_classicalDirichlet hSetup hU F,
    qVar_diagInBasis_eq_classicalVar hU β F]

lemma subspaceHermSpectralGap_le_classicalSpectralGap {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ} (hU : IsEigenbasisOf H U E) :
    subspaceHermSpectralGap H β G S_set ≤ classicalSpectralGap H β G S_set U E := by
  rw [classicalSpectralGap_def]
  refine le_iInf fun F ↦ ?_
  rw [← rayleighQuotient_diagInBasis_eq_classicalRayleigh hSetup hU F, subspaceHermSpectralGap_def]
  exact iInf_le (fun g : {g : Matrix ι ι ℂ // g ∈ subspaceV H 0 ∧ g.IsHermitian} ↦
    rayleighQuotient H β G S_set g.1)
    ⟨diagInBasis U F, diagInBasis_mem_subspaceV_zero hU F, diagInBasis_isHermitian U F⟩

end ClassicalChainIdentification

section ClassicalChainAttainment

private lemma continuous_finset_sum {X M κ : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset κ) {f : κ → X → M}
    (hf : ∀ k ∈ s, Continuous (f k)) : Continuous (fun x ↦ ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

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

omit [DecidableEq ι] in
private lemma continuous_matrix_mul {X : Type*} [TopologicalSpace X]
    {f g : X → Matrix ι ι ℂ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x * g x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.mul_apply]
  exact continuous_finset_sum _ fun k _ ↦
    (((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg)))

omit [DecidableEq ι] in
private lemma continuous_mul_left (A : Matrix ι ι ℂ) :
    Continuous (fun f : Matrix ι ι ℂ ↦ A * f) :=
  continuous_matrix_mul continuous_const continuous_id

omit [DecidableEq ι] in
private lemma continuous_mul_right (A : Matrix ι ι ℂ) :
    Continuous (fun f : Matrix ι ι ℂ ↦ f * A) :=
  continuous_matrix_mul continuous_id continuous_const

omit [Fintype ι] [DecidableEq ι] in
private lemma continuous_conjTranspose :
    Continuous (Matrix.conjTranspose : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [Matrix.conjTranspose_apply]
  exact Complex.continuous_conj.comp ((continuous_apply i).comp (continuous_apply j))

omit [DecidableEq ι] in
private lemma continuous_trace :
    Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ) := by
  change Continuous fun A : Matrix ι ι ℂ ↦ ∑ i : ι, A i i
  exact continuous_finset_sum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)

private lemma continuous_bohrProj (H : Matrix ι ι ℂ) (ω : ℝ) :
    Continuous (bohrProj H ω : Matrix ι ι ℂ → Matrix ι ι ℂ) := by
  have hfun : (bohrProj H ω : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun f ↦
      ∑ e₁ ∈ specFinset H, ∑ e₂ ∈ specFinset H,
        if e₁ - e₂ = ω then eigenspaceProj H e₁ * f * eigenspaceProj H e₂ else 0 :=
    funext fun f ↦ bohrProj_def H ω f
  rw [hfun]
  refine continuous_finset_sum _ fun e₁ _ ↦ continuous_finset_sum _ fun e₂ _ ↦ ?_
  by_cases h : e₁ - e₂ = ω
  · simp only [h, ↓reduceIte]
    exact (continuous_mul_right _).comp (continuous_mul_left _)
  · simp only [h, ↓reduceIte]; exact continuous_const

private lemma continuous_kmsNormSq (H : Matrix ι ι ℂ) (β : ℝ) :
    Continuous (kmsNormSq H β : Matrix ι ι ℂ → ℝ) := by
  have hfun : (kmsNormSq H β : Matrix ι ι ℂ → ℝ) = fun f ↦
      ((gibbsPow H β (1 / 2) * f * gibbsPow H β (1 / 2) * fᴴ).trace).re :=
    funext fun f ↦ by rw [kmsNormSq_def, kmsInner_def]
  rw [hfun]
  exact Complex.continuous_re.comp (continuous_trace.comp (continuous_matrix_mul
    (continuous_matrix_mul (continuous_mul_left _) continuous_const) continuous_conjTranspose))

private lemma continuous_dirichletForm (H : Matrix ι ι ℂ) (β : ℝ) (G : ℝ → ℝ)
    (S_set : Finset (Matrix ι ι ℂ)) :
    Continuous (dirichletForm H β G S_set : Matrix ι ι ℂ → ℝ) := by
  have hfun : (dirichletForm H β G S_set : Matrix ι ι ℂ → ℝ) = fun f ↦
      (-((gibbsPow H β (1 / 2) *
          (∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (G ω : ℂ) •
            ((bohrProj H ω S)ᴴ * f * bohrProj H ω S -
              (1 / 2 : ℂ) • ((bohrProj H ω S)ᴴ * bohrProj H ω S * f +
                f * ((bohrProj H ω S)ᴴ * bohrProj H ω S)))) *
          gibbsPow H β (1 / 2) * fᴴ).trace)).re :=
    funext fun f ↦ by
      simp only [dirichletForm_def, dirichletFormC_def, kmsInner_def, daviesGen_def, daviesTerm_def]
  rw [hfun]
  have hdav : Continuous fun f : Matrix ι ι ℂ ↦
      ∑ ω ∈ bohrFreqs H, ∑ S ∈ S_set, (G ω : ℂ) •
        ((bohrProj H ω S)ᴴ * f * bohrProj H ω S -
          (1 / 2 : ℂ) • ((bohrProj H ω S)ᴴ * bohrProj H ω S * f +
            f * ((bohrProj H ω S)ᴴ * bohrProj H ω S))) := by
    refine continuous_finset_sum _ fun ω _ ↦ continuous_finset_sum _ fun S _ ↦ ?_
    refine Continuous.const_smul ?_ (G ω : ℂ)
    refine ((continuous_mul_right _).comp (continuous_mul_left _)).sub ?_
    exact Continuous.const_smul ((continuous_mul_left _).add (continuous_mul_right _)) (1 / 2 : ℂ)
  exact Complex.continuous_re.comp <| Continuous.neg <| continuous_trace.comp <|
    continuous_matrix_mul
      (continuous_matrix_mul (continuous_matrix_mul continuous_const hdav) continuous_const)
      continuous_conjTranspose

private lemma dirichletForm_sub_smul_one {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (f : Matrix ι ι ℂ) (c : ℂ) :
    dirichletForm H β G S_set (f - c • 1) = dirichletForm H β G S_set f := by
  rw [dirichletForm_eq_sum_commutator_kmsNormSq hSetup,
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup]
  refine congrArg _ (Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_)
  congr 2
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul]
  abel

private lemma kmsNormSq_smul_real {H : Matrix ι ι ℂ} (β : ℝ) (r : ℝ) (f : Matrix ι ι ℂ) :
    kmsNormSq H β ((r : ℂ) • f) = r ^ 2 * kmsNormSq H β f := by
  rw [kmsNormSq_def, kmsInner_smul_left, kmsInner_smul_right, Complex.star_def,
    Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul,
    kmsNormSq_def]

private lemma dirichletForm_smul_real {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (r : ℝ) (f : Matrix ι ι ℂ) :
    dirichletForm H β G S_set ((r : ℂ) • f) = r ^ 2 * dirichletForm H β G S_set f := by
  rw [dirichletForm_eq_sum_commutator_kmsNormSq hSetup,
    dirichletForm_eq_sum_commutator_kmsNormSq hSetup]
  simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, kmsNormSq_smul_real,
    ← mul_assoc (symmRate _ _ _), mul_comm (symmRate _ _ _) (r ^ 2), mul_assoc (r ^ 2),
    ← Finset.mul_sum]
  ring

private lemma trace_gibbsMat_mul_re_eq {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) {f : Matrix ι ι ℂ} (hf : f.IsHermitian) :
    (gibbsMat H β * f).trace = (((gibbsMat H β * f).trace).re : ℂ) := by
  have htr : star (gibbsMat H β * f).trace = (gibbsMat H β * f).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hf.eq,
      (gibbsMat_isHermitian hH β).eq, Matrix.trace_mul_comm]
  have him : (gibbsMat H β * f).trace.im = 0 := by
    have h := congrArg Complex.im htr; simp only [Complex.star_def, Complex.conj_im] at h; linarith
  exact Complex.ext rfl him

private lemma kmsNormSq_sub_trace_smul_one [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (β : ℝ) {f : Matrix ι ι ℂ} (hf : f.IsHermitian) :
    let c : ℝ := (gibbsMat H β * f).trace.re
    let f₁ : Matrix ι ι ℂ := f - (c : ℂ) • 1
    f₁.IsHermitian ∧ (gibbsMat H β * f₁).trace = 0 ∧
      kmsNormSq H β f₁ = qVar H β f ∧ qVar H β f₁ = qVar H β f := by
  intro c f₁
  have htr : (gibbsMat H β * f).trace = (c : ℂ) := trace_gibbsMat_mul_re_eq hH β hf
  have h1_herm : (1 : Matrix ι ι ℂ).IsHermitian := Matrix.isHermitian_one
  have hf1_herm : f₁.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hf.eq, h1_herm.eq]
  have htr1 : (gibbsMat H β * f₁).trace = 0 := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_one, trace_gibbsMat_eq_one hH β, mul_one, htr, sub_self]
  have hkms : kmsNormSq H β f₁ = qVar H β f := by
    have h1f : kmsInner H β 1 f = (c : ℂ) := by
      rw [kmsInner_def, Matrix.mul_one, gibbsPow_half_sq hH β, hf.eq, htr]
    have hf1 : kmsInner H β f 1 = (c : ℂ) := by
      rw [kmsInner_def, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.trace_mul_comm,
        ← Matrix.mul_assoc, gibbsPow_half_sq hH β, htr]
    have h11 : kmsInner H β 1 1 = 1 := by
      rw [kmsInner_def, Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one,
        gibbsPow_half_sq hH β, trace_gibbsMat_eq_one hH β]
    rw [kmsNormSq_def, qVar_def, hf.eq, htr]
    have hexp : kmsInner H β (f - (c : ℂ) • 1) (f - (c : ℂ) • 1) =
        kmsInner H β f f - (c : ℂ) * (c : ℂ) := by
      rw [sub_eq_add_neg, ← neg_smul, kmsInner_add_left, kmsInner_add_right, kmsInner_add_right,
        kmsInner_smul_left, kmsInner_smul_right, kmsInner_smul_left, kmsInner_smul_right,
        h1f, hf1, h11]
      simp only [Complex.star_def, map_neg, Complex.conj_ofReal]; ring
    rw [hexp]
  have hvar1 : qVar H β f₁ = qVar H β f := by
    rw [qVar_def, hf1_herm.eq, htr1, mul_zero, sub_zero, ← kmsNormSq_def, hkms]
  exact ⟨hf1_herm, htr1, hkms, hvar1⟩

private lemma isCompact_normalizedSubspace {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (β : ℝ) :
    IsCompact {f : Matrix ι ι ℂ | f ∈ subspaceV H 0 ∧ f.IsHermitian ∧
      (gibbsMat H β * f).trace = 0 ∧ kmsNormSq H β f = 1} := by
  let K : Set (Matrix ι ι ℂ) := {f | f ∈ subspaceV H 0 ∧ f.IsHermitian ∧
    (gibbsMat H β * f).trace = 0 ∧ kmsNormSq H β f = 1}
  have hK_eq : K =
      {f : Matrix ι ι ℂ | bohrProj H 0 f = f} ∩
      {f : Matrix ι ι ℂ | fᴴ = f} ∩
      {f : Matrix ι ι ℂ | (gibbsMat H β * f).trace = 0} ∩
      {f : Matrix ι ι ℂ | kmsNormSq H β f = 1} := by
    ext f
    simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_subspaceV_iff_bohrProj_eq,
      Matrix.IsHermitian, and_assoc]
  have hclosed : IsClosed K := by
    rw [hK_eq]
    refine (((isClosed_eq (continuous_bohrProj H 0) continuous_id).inter
      (isClosed_eq continuous_conjTranspose continuous_id)).inter
      (isClosed_eq (continuous_trace.comp (continuous_mul_left _)) continuous_const)).inter
      (isClosed_eq (continuous_kmsNormSq H β) continuous_const)
  let Qinv := gibbsPow H β (-1 / 4)
  let C : ℝ := (∑ x : ι, ∑ y : ι, ‖Qinv x y‖) ^ 2
  let B : Set (ι → ι → ℂ) :=
    Set.univ.pi fun _ : ι ↦ Set.univ.pi fun _ : ι ↦ Metric.closedBall (0 : ℂ) C
  have hB : IsCompact (Matrix.of '' B) := by
    have hcomp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_closedBall (0 : ℂ) C
    have hcont : Continuous (Matrix.of : (ι → ι → ℂ) → Matrix ι ι ℂ) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
    exact hcomp.image hcont
  have hsub : K ⊆ Matrix.of '' B := fun f hf ↦ by
    refine ⟨fun i j ↦ f i j, ?_, rfl⟩
    intro a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    let g := gibbsPow H β (1 / 4) * f * gibbsPow H β (1 / 4)
    have hnorm : ∀ k l : ι, ‖g k l‖ ≤ 1 := fun k l ↦ by
      open scoped Matrix.Norms.Frobenius in
      have hsq : ∑ x : ι, ∑ y : ι, ‖g x y‖ ^ 2 = 1 := by
        have h1 : ‖g‖ ^ 2 = 1 := by
          dsimp only [g]
          rw [← kmsNormSq_eq_frobenius_norm_sq hH β f, hf.2.2.2]
        have h2 := Matrix.frobenius_norm_sq_eq_sum_normSq g
        simp only [Complex.normSq_eq_norm_sq] at h2
        linarith
      have hle : ‖g k l‖ ^ 2 ≤ 1 := by
        have h1 : ‖g k l‖ ^ 2 ≤ ∑ y : ι, ‖g k y‖ ^ 2 :=
          Finset.single_le_sum (f := fun y ↦ ‖g k y‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ l)
        have h2 : (∑ y : ι, ‖g k y‖ ^ 2) ≤ ∑ x : ι, ∑ y : ι, ‖g x y‖ ^ 2 :=
          Finset.single_le_sum (f := fun x ↦ ∑ y : ι, ‖g x y‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
        linarith
      nlinarith [norm_nonneg (g k l)]
    have hQ : Qinv * gibbsPow H β (1 / 4) = 1 := by
      simp only [Qinv, ← gibbsPow_add hH β]
      norm_num [gibbsPow_zero]
    have hQ' : gibbsPow H β (1 / 4) * Qinv = 1 := by
      simp only [Qinv, ← gibbsPow_add hH β]
      norm_num [gibbsPow_zero]
    have hf_eq : f = Qinv * g * Qinv := by
      calc f = 1 * f * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Qinv * gibbsPow H β (1 / 4)) * f * (gibbsPow H β (1 / 4) * Qinv) := by
          rw [hQ, hQ']
        _ = Qinv * g * Qinv := by simp only [g, Matrix.mul_assoc]
    have hfab : f a b = ∑ k : ι, ∑ l : ι, Qinv a k * g k l * Qinv l b := by
      rw [hf_eq, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have h1 : ‖f a b‖ ≤ ∑ k : ι, ∑ l : ι, ‖Qinv a k‖ * ‖Qinv l b‖ := by
      rw [hfab]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [norm_mul, norm_mul]
      have hmul : ‖Qinv a k‖ * ‖g k l‖ * ‖Qinv l b‖ ≤ ‖Qinv a k‖ * 1 * ‖Qinv l b‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hnorm k l) (norm_nonneg _)) (norm_nonneg _)
      linarith
    have hrow : (∑ k : ι, ‖Qinv a k‖) ≤ ∑ x : ι, ∑ y : ι, ‖Qinv x y‖ :=
      Finset.single_le_sum (f := fun x ↦ ∑ y : ι, ‖Qinv x y‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    have hcol : (∑ l : ι, ‖Qinv l b‖) ≤ ∑ x : ι, ∑ y : ι, ‖Qinv x y‖ := by
      refine Finset.sum_le_sum fun l _ ↦ ?_
      exact Finset.single_le_sum (f := fun y ↦ ‖Qinv l y‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ b)
    have hprod : ∑ k : ι, ∑ l : ι, ‖Qinv a k‖ * ‖Qinv l b‖ =
        (∑ k : ι, ‖Qinv a k‖) * (∑ l : ι, ‖Qinv l b‖) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    have hleC : (∑ k : ι, ‖Qinv a k‖) * (∑ l : ι, ‖Qinv l b‖) ≤ C := by
      dsimp only [C]
      rw [sq]
      exact mul_le_mul hrow hcol (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    linarith
  exact hB.of_isClosed_subset hclosed hsub

private lemma injective_of_hasSimpleSpectrum_isEigenbasisOf {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hSimple : HasSimpleSpectrum H) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) : Function.Injective E := by
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hchar : H.charpoly = (Matrix.diagonal fun k ↦ (E k : ℂ)).charpoly := by
    rw [← (isEigenbasisOf_iff H U E).mp hU, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      hUU, Matrix.one_mul]
  have hroots : H.charpoly.roots = (Finset.univ.val.map E).map Complex.ofReal := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod_X_sub_C_map, Multiset.map_map]; rfl
  have hroots' : H.charpoly.roots = (Finset.univ.val.map hH.eigenvalues).map Complex.ofReal := by
    simpa [RCLike.ofReal_eq_complex_ofReal, Multiset.map_map] using hH.roots_charpoly_eq_eigenvalues
  have hmult : Finset.univ.val.map E = Finset.univ.val.map hH.eigenvalues :=
    Multiset.map_injective Complex.ofReal_injective (hroots.symm.trans hroots')
  have hnodup : (Finset.univ.val.map E).Nodup := by
    rw [hmult, ← specMultiset_eq_map hH]; exact (hasSimpleSpectrum_iff H).mp hSimple
  intro i j hij
  by_contra hne
  have hle : ({i, j} : Multiset ι) ≤ Finset.univ.val := by
    rw [Multiset.le_iff_count]
    intro k
    by_cases hki : k = i
    · subst hki; simp [hne]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hne]
      · simp [hki, hkj]
  have hdup := Multiset.nodup_of_le (Multiset.map_le_map (f := E) hle) hnodup
  simp [hij] at hdup

/-- **Proposition (`prop:classical chain V0`, `intro.tex:188-197`,
`spectral_gap_in_V0_vs_classical_chain.tex:5-70`)**: there exists an orthonormal eigenbasis
$\hat{U}$ of $H$ minimizing $\lambda_{\mathcal{L}, U, \mathrm{cl}}$ over all orthonormal eigenbases
$U$ of $H$, and satisfying $\lambda_{\mathcal{L}, 0} = \lambda_{\mathcal{L}, 0}^{\mathrm{H}} =
\lambda_{\mathcal{L}, \hat{U}, \mathrm{cl}}$. -/
theorem prop_classical_chain_V0 {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) :
    ∃ (U_hat : Matrix.unitaryGroup ι ℂ) (E_hat : ι → ℝ),
      IsEigenbasisOf H U_hat E_hat ∧
      subspaceSpectralGap H β G S_set 0 = subspaceHermSpectralGap H β G S_set ∧
      subspaceHermSpectralGap H β G S_set = classicalSpectralGap H β G S_set U_hat E_hat ∧
      ∀ (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ), IsEigenbasisOf H U E →
        classicalSpectralGap H β G S_set U_hat E_hat ≤ classicalSpectralGap H β G S_set U E := by
  have hH := hSetup.isHermitian
  by_cases hex : ∃ f : Matrix ι ι ℂ, f ∈ subspaceV H 0 ∧ f.IsHermitian ∧ 0 < qVar H β f
  · obtain ⟨f₀, hf₀V, hf₀H, hf₀_pos⟩ := hex
    have : Nonempty ι := by
      by_contra hnot
      rw [not_nonempty_iff] at hnot
      have h0 : f₀ = 0 := Subsingleton.elim f₀ 0
      simp [h0, qVar_def, kmsInner_def] at hf₀_pos
    let K : Set (Matrix ι ι ℂ) := {f | f ∈ subspaceV H 0 ∧ f.IsHermitian ∧
      (gibbsMat H β * f).trace = 0 ∧ kmsNormSq H β f = 1}
    have hnorm_mem : ∀ {f : Matrix ι ι ℂ}, f ∈ subspaceV H 0 → f.IsHermitian → 0 < qVar H β f →
        ∃ g ∈ K, dirichletForm H β G S_set g = dirichletForm H β G S_set f / qVar H β f := by
      intro f hfV hfH hf_pos
      let c : ℝ := (gibbsMat H β * f).trace.re
      let f₁ : Matrix ι ι ℂ := f - (c : ℂ) • 1
      obtain ⟨hf1H, htr1, hkms1, _⟩ := kmsNormSq_sub_trace_smul_one hH β hfH
      have h1V : (1 : Matrix ι ι ℂ) ∈ subspaceV H 0 :=
        (mem_subspaceV_zero_iff_commute hH 1).mpr (Commute.one_left H)
      have hf1V : f₁ ∈ subspaceV H 0 := Submodule.sub_mem _ hfV (Submodule.smul_mem _ _ h1V)
      let r : ℝ := (Real.sqrt (qVar H β f))⁻¹
      let f₂ : Matrix ι ι ℂ := (r : ℂ) • f₁
      have hr_sq : r ^ 2 = (qVar H β f)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hf_pos.le]
      refine ⟨f₂, ⟨Submodule.smul_mem _ _ hf1V, ?_, ?_, ?_⟩, ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          hf1H.eq]
      · rw [Matrix.mul_smul, Matrix.trace_smul, htr1, smul_zero]
      · rw [kmsNormSq_smul_real, hkms1, hr_sq, inv_mul_cancel₀ hf_pos.ne']
      · rw [dirichletForm_smul_real hSetup, dirichletForm_sub_smul_one hSetup, hr_sq,
          div_eq_inv_mul]
    obtain ⟨g₀, hg₀K, _⟩ := hnorm_mem hf₀V hf₀H hf₀_pos
    obtain ⟨f_opt, hf_optK, hf_min⟩ := (isCompact_normalizedSubspace hH β).exists_isMinOn
      ⟨g₀, hg₀K⟩ (continuous_dirichletForm H β G S_set).continuousOn
    have hf_comm : Commute f_opt H :=
      (mem_subspaceV_zero_iff_commute hH f_opt).mp hf_optK.1
    obtain ⟨U_hat, E_hat, d, hU_hat, hf_diag⟩ :=
      exists_isEigenbasisOf_diagonal_of_isHermitian_commute hH hf_optK.2.1 hf_comm
    have hf_eq_diag : f_opt = diagInBasis U_hat d := by
      rw [diagInBasis_def]; exact hf_diag
    have hq_opt : qVar H β f_opt = 1 := by
      rw [qVar_def, hf_optK.2.1.eq, hf_optK.2.2.1, mul_zero, sub_zero, ← kmsNormSq_def,
        hf_optK.2.2.2]
    have hle :
        subspaceHermSpectralGap H β G S_set ≤ classicalSpectralGap H β G S_set U_hat E_hat :=
      subspaceHermSpectralGap_le_classicalSpectralGap hSetup hU_hat
    have hge :
        classicalSpectralGap H β G S_set U_hat E_hat ≤ subspaceHermSpectralGap H β G S_set := by
      rw [subspaceHermSpectralGap_def]
      refine le_iInf fun f ↦ ?_
      by_cases hf_pos : 0 < qVar H β f.1
      · obtain ⟨g, hgK, hg_eq⟩ := hnorm_mem f.2.1 f.2.2 hf_pos
        have h1 : classicalSpectralGap H β G S_set U_hat E_hat ≤
            classicalRayleigh H β G S_set U_hat E_hat d := by
          rw [classicalSpectralGap_def]; exact iInf_le _ d
        have h2 : classicalRayleigh H β G S_set U_hat E_hat d =
            rayleighQuotient H β G S_set f_opt := by
          rw [← rayleighQuotient_diagInBasis_eq_classicalRayleigh hSetup hU_hat d, ← hf_eq_diag]
        have h3 : rayleighQuotient H β G S_set f_opt ≤ rayleighQuotient H β G S_set f.1 := by
          rw [rayleighQuotient_def, ite_eq_left (by linarith : 0 < qVar H β f_opt), hq_opt,
            div_one, rayleighQuotient_def, ite_eq_left hf_pos, ← hg_eq]
          exact ENNReal.ofReal_le_ofReal (hf_min hgK)
        exact h1.trans (h2 ▸ h3)
      · rw [rayleighQuotient_def, ite_eq_right hf_pos]; exact le_top
    have heq :
        subspaceHermSpectralGap H β G S_set = classicalSpectralGap H β G S_set U_hat E_hat :=
      le_antisymm hle hge
    exact ⟨U_hat, E_hat, hU_hat, subspaceSpectralGap_zero_eq_herm hSetup, heq, fun U E hU ↦
      heq ▸ subspaceHermSpectralGap_le_classicalSpectralGap hSetup hU⟩
  · push Not at hex
    have hHermTop : subspaceHermSpectralGap H β G S_set = ⊤ := by
      rw [subspaceHermSpectralGap_def]
      refine top_unique (le_iInf fun f ↦ ?_)
      rw [rayleighQuotient_def, ite_eq_right (not_lt.mpr (hex f.1 f.2.1 f.2.2))]
    have hclTop : ∀ U E, IsEigenbasisOf H U E → classicalSpectralGap H β G S_set U E = ⊤ :=
      fun U E hU ↦ by
        rw [classicalSpectralGap_def]
        refine top_unique (le_iInf fun F ↦ ?_)
        rw [← rayleighQuotient_diagInBasis_eq_classicalRayleigh hSetup hU F, rayleighQuotient_def,
          ite_eq_right (not_lt.mpr (hex _ (diagInBasis_mem_subspaceV_zero hU F)
            (diagInBasis_isHermitian U F)))]
    refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, isEigenbasisOf_eigenvectorUnitary hH,
      subspaceSpectralGap_zero_eq_herm hSetup, ?_, fun U E hU ↦ ?_⟩
    · rw [hHermTop, hclTop _ _ (isEigenbasisOf_eigenvectorUnitary hH)]
    · rw [hclTop _ _ hU]; exact le_top

/-- **Proposition (`prop:V0 equal classical for nondegenerate H`, `intro.tex:142-144`)**: when $H$
has simple spectrum, $\lambda_{\mathcal{L}, 0}^{\mathrm{H}} = \lambda_{\mathcal{L}, U, \mathrm{cl}}$
for any orthonormal eigenbasis $U$ of $H$. -/
theorem prop_V0_eq_classical_of_hasSimpleSpectrum {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set)
    (hSimple : HasSimpleSpectrum H) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    subspaceHermSpectralGap H β G S_set = classicalSpectralGap H β G S_set U E := by
  have hH := hSetup.isHermitian
  have hInj : Function.Injective E := injective_of_hasSimpleSpectrum_isEigenbasisOf hH hSimple hU
  refine le_antisymm (subspaceHermSpectralGap_le_classicalSpectralGap hSetup hU) ?_
  rw [subspaceHermSpectralGap_def]
  refine le_iInf fun f ↦ ?_
  let M : Matrix ι ι ℂ := (U : Matrix ι ι ℂ)ᴴ * f.1 * (U : Matrix ι ι ℂ)
  have hUU : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp U.2
  have hcomm : Commute f.1 H := (mem_subspaceV_zero_iff_commute hH f.1).mp f.2.1
  have hM_comm : M * Matrix.diagonal (fun i ↦ (E i : ℂ)) =
      Matrix.diagonal (fun i ↦ (E i : ℂ)) * M := by
    rw [← (isEigenbasisOf_iff H U E).mp hU]
    calc M * ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ))
        = (U : Matrix ι ι ℂ)ᴴ * (f.1 * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * H) *
            (U : Matrix ι ι ℂ) := by simp only [M, Matrix.mul_assoc]
      _ = (U : Matrix ι ι ℂ)ᴴ * (f.1 * H) * (U : Matrix ι ι ℂ) := by rw [hUU, Matrix.mul_one]
      _ = (U : Matrix ι ι ℂ)ᴴ * (H * f.1) * (U : Matrix ι ι ℂ) := by rw [hcomm.eq]
      _ = (U : Matrix ι ι ℂ)ᴴ * (H * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * f.1) *
            (U : Matrix ι ι ℂ) := by rw [hUU, Matrix.mul_one]
      _ = ((U : Matrix ι ι ℂ)ᴴ * H * (U : Matrix ι ι ℂ)) * M := by
          simp only [M, Matrix.mul_assoc]
  have hM_off : ∀ i j : ι, i ≠ j → M i j = 0 := fun i j hij ↦ by
    have hent := congrFun (congrFun hM_comm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hent
    have hnz : (E j : ℂ) - (E i : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hInj.ne hij.symm))
    have hmul0 : M i j * ((E j : ℂ) - (E i : ℂ)) = 0 := by linear_combination hent
    exact (mul_eq_zero.mp hmul0).resolve_right hnz
  have hM_herm : M.IsHermitian := by
    simp only [M, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      f.2.2.eq, Matrix.mul_assoc]
  have hM_diag : M = Matrix.diagonal (fun i ↦ ((M i i).re : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      have him : (M i i).im = 0 := by
        have h := congrArg Complex.im (congrFun (congrFun hM_herm.eq i) i)
        simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
        linarith
      simp only [Matrix.diagonal_apply_eq]
      exact Complex.ext rfl him
    · simp [hij, hM_off i j hij]
  have hf_eq : f.1 = diagInBasis U (fun i ↦ (M i i).re) := by
    rw [diagInBasis_def, ← hM_diag]
    calc f.1 = ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * f.1 *
            ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) := by
          rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = (U : Matrix ι ι ℂ) * M * (U : Matrix ι ι ℂ)ᴴ := by
          dsimp only [M]; simp only [Matrix.mul_assoc]
  rw [hf_eq, rayleighQuotient_diagInBasis_eq_classicalRayleigh hSetup hU, classicalSpectralGap_def]
  exact iInf_le (fun F ↦ classicalRayleigh H β G S_set U E F) _

/-- **Theorem (`thm:quantum vs classical spectral gap comparison`, `intro.tex:199-213`,
`spectral_gap_in_V0_vs_classical_chain.tex:72-77`)**: if $\mathrm{spec}(H)$ contains no proper
$(D+1)$-term arithmetic progression, then there exists an orthonormal eigenbasis $\hat{U}$ of $H$
minimizing $\lambda_{\mathcal{L}, U, \mathrm{cl}}$ and satisfying
$\frac{1}{2D}\lambda_{\mathcal{L}, \hat{U}, \mathrm{cl}} \le \lambda_{\mathcal{L}} \le
\lambda_{\mathcal{L}, \hat{U}, \mathrm{cl}}$. -/
theorem thm_quantum_vs_classical_spectral_gap_comparison {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ}
    {S_set : Finset (Matrix ι ι ℂ)} (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1)) :
    ∃ (U_hat : Matrix.unitaryGroup ι ℂ) (E_hat : ι → ℝ),
      IsEigenbasisOf H U_hat E_hat ∧
      ENNReal.ofReal ((2 * (D : ℝ))⁻¹) * classicalSpectralGap H β G S_set U_hat E_hat ≤
        spectralGap H β G S_set ∧
      spectralGap H β G S_set ≤ classicalSpectralGap H β G S_set U_hat E_hat ∧
      ∀ (U : Matrix.unitaryGroup ι ℂ) (E : ι → ℝ), IsEigenbasisOf H U E →
        classicalSpectralGap H β G S_set U_hat E_hat ≤ classicalSpectralGap H β G S_set U E := by
  obtain ⟨U_hat, E_hat, hU_hat, hV0_herm, hHerm_cl, hmin⟩ := prop_classical_chain_V0 hSetup
  obtain ⟨hlo, hhi⟩ := thm_general_comparison_theorem hSetup hAP
  rw [hV0_herm, hHerm_cl] at hlo hhi
  exact ⟨U_hat, E_hat, hU_hat, hlo, hhi, hmin⟩

/-- Simple-spectrum form of `thm_quantum_vs_classical_spectral_gap_comparison`
(`intro.tex:208-209`): when $H$ has simple spectrum and no proper $(D+1)$-AP, the comparison
$\frac{1}{2D}\lambda_{\mathcal{L}, U, \mathrm{cl}} \le \lambda_{\mathcal{L}} \le
\lambda_{\mathcal{L}, U, \mathrm{cl}}$ holds for every orthonormal eigenbasis $(U, E)$ of $H$. -/
theorem thm_quantum_vs_classical_spectral_gap_comparison_of_hasSimpleSpectrum
    {H : Matrix ι ι ℂ} {β : ℝ} {G : ℝ → ℝ} {S_set : Finset (Matrix ι ι ℂ)}
    (hSetup : IsDaviesSetup H β G S_set) {D : ℕ}
    (hAP : ¬ HasProperAP (specFinset H : Set ℝ) (D + 1))
    (hSimple : HasSimpleSpectrum H) {U : Matrix.unitaryGroup ι ℂ} {E : ι → ℝ}
    (hU : IsEigenbasisOf H U E) :
    ENNReal.ofReal ((2 * (D : ℝ))⁻¹) * classicalSpectralGap H β G S_set U E ≤
      spectralGap H β G S_set ∧
    spectralGap H β G S_set ≤ classicalSpectralGap H β G S_set U E := by
  obtain ⟨hlo, hhi⟩ := thm_general_comparison_theorem hSetup hAP
  rw [subspaceSpectralGap_zero_eq_herm hSetup,
    prop_V0_eq_classical_of_hasSimpleSpectrum hSetup hSimple hU] at hlo hhi
  exact ⟨hlo, hhi⟩

end ClassicalChainAttainment

end Papers.arxiv_2510_07267
