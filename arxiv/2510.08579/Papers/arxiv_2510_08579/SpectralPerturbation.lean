module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Spectral and Nilpotent
   Matrix Orderings: Comparison and Applications in Dynamic Systems", arXiv:2510.08579 (v1),
   https://arxiv.org/abs/2510.08579v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08579.SpectralOrdering

/-!
# Spectral Matrix Ordering under Entrywise Perturbations

This module formalizes Section 3.3 (Spectral Ordering under Uncertainty; Lemma 2 and
Corollary 1) of Shih-Yu Chang, *Spectral and Nilpotent Matrix Orderings: Comparison and
Applications in Dynamic Systems* (`arXiv:2510.08579v1`, `OperatorCompare_SNO_v3.tex`,
lines 554–682), proved under standard Lean axioms:

1. **Entrywise perturbation upper bounds and tightness**:
   deterministic worst-case upper bounds `perturbedFurtatRadiusBound` (for the entrywise
   sum-of-products formula `furtatRadius`) and `perturbedOstrowskiRadiusBound` (for
   `Matrix.ostrowskiRadius`), upper-bound inequalities `furtatRadius_perturbation_le` and
   `ostrowskiRadius_perturbation_le`, endpoint specializations at $\gamma \in \{0, 1\}$, scalar
   phase-alignment tightness `exists_perturbation_norm_eq_add`, and simultaneous full-matrix
   tightness `exists_matrix_perturbation_radius_eq`.
2. **Robust spectral ordering under entrywise uncertainty**:
   constructive $3 \times 3$ strict-real-separation counterexample
   `not_perturbed_spectralWeakLe_of_unseparated_disks` at $\gamma = 1$ and
   $\epsilon_A = \epsilon_B = 1/10 > 0$ refuting both indexwise eigenvalue dominance
   $\lambda_k(\tilde A) \le_{\mathrm{lex}} \mu_k(\tilde B)$ and `SpectralWeakLe A' B'` under
   matching-index perturbed disk separation, and two complementary repairs:
   - global all-pairs perturbed disk separation (allowing overlapping disks within `A'` and `B'`:
     `spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep`,
     `spectralWeakLe_of_perturbed_ostrowskiDisk_paper_sep`, and
     `perturbed_ostrowskiDisk_global_sep_witness`), and
   - pairwise-disjoint perturbed disk matching-index separation (allowing interleaved spectra
     between `A'` and `B'`:
     `spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep`,
     `spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_paper_sep`, and
     `perturbed_ostrowskiDisk_disjoint_matching_sep_witness`).

## Main declarations

* `Papers.arxiv_2510_08579.perturbedFurtatRadiusBound`,
  `Papers.arxiv_2510_08579.furtatRadius_perturbation_le`.
* `Papers.arxiv_2510_08579.perturbedOstrowskiRadiusBound`,
  `Papers.arxiv_2510_08579.ostrowskiRadius_perturbation_le`.
* `Papers.arxiv_2510_08579.exists_perturbation_norm_eq_add`,
  `Papers.arxiv_2510_08579.exists_matrix_perturbation_radius_eq`.
* `Papers.arxiv_2510_08579.not_perturbed_spectralWeakLe_of_unseparated_disks`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_perturbed_ostrowskiDisk_paper_sep`,
  `Papers.arxiv_2510_08579.perturbed_ostrowskiDisk_global_sep_witness`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep`,
  `Papers.arxiv_2510_08579.spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_paper_sep`,
  `Papers.arxiv_2510_08579.perturbed_ostrowskiDisk_disjoint_matching_sep_witness`.

## Source correspondence

Corresponds to `OperatorCompare_SNO_v3.tex`:
* Lemma 2 (Perturbation upper bound for $r_{\bm{A},i}$): `perturbedFurtatRadiusBound`,
  `furtatRadius_perturbation_le`, `perturbedOstrowskiRadiusBound`,
  `ostrowskiRadius_perturbation_le`, `exists_perturbation_norm_eq_add`,
  `exists_matrix_perturbation_radius_eq`.
* Corollary 1 (Spectral ordering under entrywise perturbations on both $\bm{A}$ and $\bm{B}$):
  `not_perturbed_spectralWeakLe_of_unseparated_disks`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_paper_sep`,
  `perturbed_ostrowskiDisk_global_sep_witness`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_paper_sep`,
  `perturbed_ostrowskiDisk_disjoint_matching_sep_witness`.

## Formalization Notes

* Corollary 1 (lines 607–652 of
  `OperatorCompare_SNO_v3.tex`) inherits from Theorem 2 both the
  entrywise sum-of-products radius formula and matching-index-only disk separation (with a minor
  subscript typo $\bar r_{A,i}(\epsilon_A)$ for $\bar r_{A,k}(\epsilon_A)$ in line 628). Even at
  $\gamma = 1$ (where `perturbedFurtatRadiusBound` and `perturbedOstrowskiRadiusBound` coincide
  and all diagonal centers are already in descending order so raw and sorted indices agree) with
  positive perturbation budgets $\epsilon_A = \epsilon_B = 1/10$, strict real-part matching-index
  separation fails to imply either $\lambda_k(\tilde A) \le_{\mathrm{lex}} \mu_k(\tilde B)$ or
  `SpectralWeakLe A' B'` (`not_perturbed_spectralWeakLe_of_unseparated_disks`). Two complementary
  repairs restore both conclusions: (1) global separation of all perturbed Ostrowski disks
  (`spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_paper_sep`), allowing overlapping disks within `A'`
  and within `B'`, and (2) pairwise disjointness of the perturbed Ostrowski disks within `A'` and
  within `B'` together with matching-index separation
  (`spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep`,
  `spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_paper_sep`), allowing interleaved spectra.
-/

public section

namespace Papers.arxiv_2510_08579

/-! ### 1. Perturbation Upper Bounds and Tightness -/

/-- Deterministic worst-case upper bound for the entrywise sum-of-products radius `furtatRadius`
under entrywise perturbation budget `ε`:
`∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) ^ γ * (‖A j i‖ + ε) ^ (1 - γ)`. -/
noncomputable def perturbedFurtatRadiusBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (γ ε : ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) ^ γ * (‖A j i‖ + ε) ^ (1 - γ)

/-- Definitional expansion of `perturbedFurtatRadiusBound`. -/
theorem perturbedFurtatRadiusBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (γ ε : ℝ) (i : Fin n) :
    perturbedFurtatRadiusBound A γ ε i =
      ∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) ^ γ * (‖A j i‖ + ε) ^ (1 - γ) := by
  rfl

/-- At `γ = 1`, `perturbedFurtatRadiusBound` simplifies to the perturbed off-diagonal row sum. -/
@[simp]
theorem perturbedFurtatRadiusBound_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (i : Fin n) :
    perturbedFurtatRadiusBound A 1 ε i = ∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) := by
  simp [perturbedFurtatRadiusBound_def]

/-- At `γ = 0`, `perturbedFurtatRadiusBound` simplifies to the perturbed off-diagonal column sum. -/
@[simp]
theorem perturbedFurtatRadiusBound_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (i : Fin n) :
    perturbedFurtatRadiusBound A 0 ε i = ∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε) := by
  simp [perturbedFurtatRadiusBound_def]

/-- **Entrywise perturbation upper bound for `furtatRadius`**: if `γ ∈ Set.Icc 0 1` and
`‖A' i j - A i j‖ ≤ ε` for all `i, j : Fin n`, then
`furtatRadius A' γ i ≤ perturbedFurtatRadiusBound A γ ε i` for all `i : Fin n`. -/
theorem furtatRadius_perturbation_le {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℂ)
    {γ ε : ℝ} (hγ : γ ∈ Set.Icc 0 1) (hpert : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ ε)
    (i : Fin n) :
    furtatRadius A' γ i ≤ perturbedFurtatRadiusBound A γ ε i := by
  rw [furtatRadius_def, perturbedFurtatRadiusBound_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hij : ‖A' i j‖ ≤ ‖A i j‖ + ε := by
    have htri := norm_add_le (A i j) (A' i j - A i j)
    rw [add_sub_cancel] at htri
    linarith [hpert i j]
  have hji : ‖A' j i‖ ≤ ‖A j i‖ + ε := by
    have htri := norm_add_le (A j i) (A' j i - A j i)
    rw [add_sub_cancel] at htri
    linarith [hpert j i]
  exact mul_le_mul
    (Real.rpow_le_rpow (norm_nonneg _) hij hγ.1)
    (Real.rpow_le_rpow (norm_nonneg _) hji (sub_nonneg.mpr hγ.2))
    (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg ((norm_nonneg _).trans hij) _)

/-- Deterministic worst-case Ostrowski radius bound under entrywise perturbation budget `ε`:
`(∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε)) ^ γ *
(∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε)) ^ (1 - γ)`. -/
noncomputable def perturbedOstrowskiRadiusBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (γ ε : ℝ) (i : Fin n) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε)) ^ γ *
    (∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε)) ^ (1 - γ)

/-- Definitional expansion of `perturbedOstrowskiRadiusBound`. -/
theorem perturbedOstrowskiRadiusBound_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (γ ε : ℝ) (i : Fin n) :
    perturbedOstrowskiRadiusBound A γ ε i =
      (∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε)) ^ γ *
        (∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε)) ^ (1 - γ) := by
  rfl

/-- At `γ = 1`, `perturbedOstrowskiRadiusBound` simplifies to the perturbed off-diagonal row sum. -/
@[simp]
theorem perturbedOstrowskiRadiusBound_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (i : Fin n) :
    perturbedOstrowskiRadiusBound A 1 ε i = ∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) := by
  simp [perturbedOstrowskiRadiusBound_def]

/-- At `γ = 0`, `perturbedOstrowskiRadiusBound` simplifies to the perturbed off-diagonal column
sum. -/
@[simp]
theorem perturbedOstrowskiRadiusBound_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ε : ℝ) (i : Fin n) :
    perturbedOstrowskiRadiusBound A 0 ε i = ∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε) := by
  simp [perturbedOstrowskiRadiusBound_def]

/-- **Entrywise perturbation upper bound for `Matrix.ostrowskiRadius`**: if `γ ∈ Set.Icc 0 1` and
`‖A' i j - A i j‖ ≤ ε` for all `i, j : Fin n`, then
`A'.ostrowskiRadius γ i ≤ perturbedOstrowskiRadiusBound A γ ε i` for all `i : Fin n`. -/
theorem ostrowskiRadius_perturbation_le {n : ℕ} (A A' : Matrix (Fin n) (Fin n) ℂ)
    {γ ε : ℝ} (hγ : γ ∈ Set.Icc 0 1) (hpert : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ ε)
    (i : Fin n) :
    A'.ostrowskiRadius γ i ≤ perturbedOstrowskiRadiusBound A γ ε i := by
  rw [Matrix.ostrowskiRadius_def, Matrix.offDiagRowSum_def, Matrix.offDiagColSum_def,
    perturbedOstrowskiRadiusBound_def]
  have hrow_sum :
      ∑ j ∈ Finset.univ.erase i, ‖A' i j‖ ≤ ∑ j ∈ Finset.univ.erase i, (‖A i j‖ + ε) :=
    Finset.sum_le_sum fun j _ ↦ by
      have htri := norm_add_le (A i j) (A' i j - A i j)
      rw [add_sub_cancel] at htri
      linarith [hpert i j]
  have hcol_sum :
      ∑ j ∈ Finset.univ.erase i, ‖A' j i‖ ≤ ∑ j ∈ Finset.univ.erase i, (‖A j i‖ + ε) :=
    Finset.sum_le_sum fun j _ ↦ by
      have htri := norm_add_le (A j i) (A' j i - A j i)
      rw [add_sub_cancel] at htri
      linarith [hpert j i]
  exact mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hrow_sum hγ.1)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hcol_sum (sub_nonneg.mpr hγ.2))
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) _)
    (Real.rpow_nonneg ((Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hrow_sum) _)

/-- **Scalar tightness of entrywise perturbation**: for any `x : ℂ` and `0 ≤ ε`, there exists
`δ : ℂ` with `‖δ‖ = ε` and `‖x + δ‖ = ‖x‖ + ε`. -/
theorem exists_perturbation_norm_eq_add (x : ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ δ : ℂ, ‖δ‖ = ε ∧ ‖x + δ‖ = ‖x‖ + ε := by
  by_cases hx : x = 0
  · refine ⟨(ε : ℂ), ?_, ?_⟩
    · simp [abs_of_nonneg hε]
    · simp [hx, abs_of_nonneg hε]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    refine ⟨((ε / ‖x‖ : ℝ) : ℂ) * x, ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hε hxpos.le),
        div_mul_cancel₀ _ hxpos.ne']
    · have hfac : x + ((ε / ‖x‖ : ℝ) : ℂ) * x = ((1 + ε / ‖x‖ : ℝ) : ℂ) * x := by
        push_cast; ring
      rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : 0 ≤ 1 + ε / ‖x‖), add_mul, one_mul,
        div_mul_cancel₀ _ hxpos.ne']

/-- **Simultaneous matrix-level tightness of the entrywise perturbation radius bounds**: for any
`A : Matrix (Fin n) (Fin n) ℂ`, `γ : ℝ`, and `0 ≤ ε`, there exists a perturbed matrix
`A' : Matrix (Fin n) (Fin n) ℂ` such that `‖A' i j - A i j‖ = ε` for all `i, j : Fin n`,
`furtatRadius A' γ i = perturbedFurtatRadiusBound A γ ε i` for all `i : Fin n`, and
`A'.ostrowskiRadius γ i = perturbedOstrowskiRadiusBound A γ ε i` for all `i : Fin n`. -/
theorem exists_matrix_perturbation_radius_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (γ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ A' : Matrix (Fin n) (Fin n) ℂ,
      (∀ i j : Fin n, ‖A' i j - A i j‖ = ε) ∧
        (∀ i : Fin n, furtatRadius A' γ i = perturbedFurtatRadiusBound A γ ε i) ∧
        (∀ i : Fin n, A'.ostrowskiRadius γ i = perturbedOstrowskiRadiusBound A γ ε i) := by
  let δ : Fin n → Fin n → ℂ := fun i j ↦ (exists_perturbation_norm_eq_add (A i j) hε).choose
  have hδ_norm : ∀ i j : Fin n, ‖δ i j‖ = ε := fun i j ↦
    (exists_perturbation_norm_eq_add (A i j) hε).choose_spec.1
  have hδ_add : ∀ i j : Fin n, ‖A i j + δ i j‖ = ‖A i j‖ + ε := fun i j ↦
    (exists_perturbation_norm_eq_add (A i j) hε).choose_spec.2
  refine ⟨Matrix.of (fun i j ↦ A i j + δ i j), ?_, ?_, ?_⟩
  · intro i j
    simp [Matrix.of_apply, hδ_norm]
  · intro i
    simp [furtatRadius_def, perturbedFurtatRadiusBound_def, Matrix.of_apply, hδ_add]
  · intro i
    simp [Matrix.ostrowskiRadius_def, Matrix.offDiagRowSum_def, Matrix.offDiagColSum_def,
      perturbedOstrowskiRadiusBound_def, Matrix.of_apply, hδ_add]

/-! ### 2. Robust Spectral Ordering under Entrywise Perturbations -/

private lemma perturbedFurtatRadiusBound_fin3_one_zero (M : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) :
    perturbedFurtatRadiusBound M 1 ε 0 = (‖M 0 1‖ + ε) + (‖M 0 2‖ + ε) := by
  have her : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  rw [perturbedFurtatRadiusBound_one, her, Finset.sum_pair (by decide)]

private lemma perturbedFurtatRadiusBound_fin3_one_one (M : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) :
    perturbedFurtatRadiusBound M 1 ε 1 = (‖M 1 0‖ + ε) + (‖M 1 2‖ + ε) := by
  have her : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  rw [perturbedFurtatRadiusBound_one, her, Finset.sum_pair (by decide)]

private lemma perturbedFurtatRadiusBound_fin3_one_two (M : Matrix (Fin 3) (Fin 3) ℂ) (ε : ℝ) :
    perturbedFurtatRadiusBound M 1 ε 2 = (‖M 2 0‖ + ε) + (‖M 2 1‖ + ε) := by
  have her : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  rw [perturbedFurtatRadiusBound_one, her, Finset.sum_pair (by decide)]

private lemma perturbedOstrowskiRadiusBound_fin2_zero (M : Matrix (Fin 2) (Fin 2) ℂ)
    (γ ε : ℝ) :
    perturbedOstrowskiRadiusBound M γ ε 0 =
      (‖M 0 1‖ + ε) ^ γ * (‖M 1 0‖ + ε) ^ (1 - γ) := by
  have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  rw [perturbedOstrowskiRadiusBound_def, her, Finset.sum_singleton, Finset.sum_singleton]

private lemma perturbedOstrowskiRadiusBound_fin2_one (M : Matrix (Fin 2) (Fin 2) ℂ)
    (γ ε : ℝ) :
    perturbedOstrowskiRadiusBound M γ ε 1 =
      (‖M 1 0‖ + ε) ^ γ * (‖M 0 1‖ + ε) ^ (1 - γ) := by
  have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  rw [perturbedOstrowskiRadiusBound_def, her, Finset.sum_singleton, Finset.sum_singleton]

/-- **$3 \times 3$ counterexample to robust spectral ordering under matching-index perturbed disk
separation**: for $A = A' = \begin{pmatrix} 10 & 8 & 0 \\ -2 & 2 & 0 \\ 0 & 0 & -500 \end{pmatrix}$,
$B = B' = \begin{pmatrix} 20 & 0 & 0 \\ 0 & 6 & 1 \\ 0 & -441 & -36 \end{pmatrix}$,
$\gamma = 1 \in [0, 1]$, and $\epsilon_A = \epsilon_B = 1 / 10 > 0$, strict real-part
matching-index separation (`18.2 < 19.8`, `4.2 < 4.8`, `-499.8 < -477.2`) holds for both
`perturbedFurtatRadiusBound` and `perturbedOstrowskiRadiusBound` at every `k : Fin 3`, yet
`sortedEigenvalues A' = ![6, 6, -500]` and `sortedEigenvalues B' = ![20, -15, -15]`, refuting both
`lexLe (sortedEigenvalues A' 1) (sortedEigenvalues B' 1)` and `SpectralWeakLe A' B'`. -/
theorem not_perturbed_spectralWeakLe_of_unseparated_disks :
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![10, 8, 0], ![-2, 2, 0], ![0, 0, -500]]
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      Matrix.of ![![20, 0, 0], ![0, 6, 1], ![0, -441, -36]]
    let A' : Matrix (Fin 3) (Fin 3) ℂ := A
    let B' : Matrix (Fin 3) (Fin 3) ℂ := B
    (1 : ℝ) ∈ Set.Icc 0 1 ∧
      (0 : ℝ) < 1 / 10 ∧
      (∀ i j : Fin 3, ‖A' i j - A i j‖ ≤ 1 / 10) ∧
      (∀ i j : Fin 3, ‖B' i j - B i j‖ ≤ 1 / 10) ∧
      (∀ k : Fin 3,
        (sortedDiagCenters A' k).re +
            perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A' k) <
          (sortedDiagCenters B' k).re -
            perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B' k)) ∧
      (∀ k : Fin 3,
        (sortedDiagCenters A' k).re +
            perturbedOstrowskiRadiusBound A 1 (1 / 10) (diagSortPerm A' k) <
          (sortedDiagCenters B' k).re -
            perturbedOstrowskiRadiusBound B 1 (1 / 10) (diagSortPerm B' k)) ∧
      (∀ k : Fin 3,
        lexLe (sortedDiagCenters A' k +
            perturbedOstrowskiRadiusBound A 1 (1 / 10) (diagSortPerm A' k))
          (sortedDiagCenters B' k -
            perturbedOstrowskiRadiusBound B 1 (1 / 10) (diagSortPerm B' k))) ∧
      sortedEigenvalues A' = ![6, 6, -500] ∧
      sortedEigenvalues B' = ![20, -15, -15] ∧
      ¬ lexLe (sortedEigenvalues A' 1) (sortedEigenvalues B' 1) ∧
      ¬ SpectralWeakLe A' B' := by
  intro A B A' B'
  obtain ⟨hγ, _, _, hsA, hsB, hnot_lex, hnot_weak⟩ :=
    not_spectralWeakLe_of_unseparated_ostrowskiDisks
  have hε : (0 : ℝ) < 1 / 10 := by norm_num
  have hpertA : ∀ i j : Fin 3, ‖A' i j - A i j‖ ≤ 1 / 10 := fun i j ↦ by
    change ‖A i j - A i j‖ ≤ 1 / 10
    rw [sub_self, norm_zero]
    exact hε.le
  have hpertB : ∀ i j : Fin 3, ‖B' i j - B i j‖ ≤ 1 / 10 := fun i j ↦ by
    change ‖B i j - B i j‖ ≤ 1 / 10
    rw [sub_self, norm_zero]
    exact hε.le
  have hpermA : diagSortPerm A = 1 :=
    (eq_diagSortPerm_of_rel A 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (2 : ℂ).re < (10 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-500 : ℂ).re < (10 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-500 : ℂ).re < (2 : ℂ).re; norm_num))).symm
  have hpermB : diagSortPerm B = 1 :=
    (eq_diagSortPerm_of_rel B 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (6 : ℂ).re < (20 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-36 : ℂ).re < (20 : ℂ).re; norm_num))
      · rw [diagCenterGe_iff]
        exact Or.inl (lexLt_of_re_lt (by change (-36 : ℂ).re < (6 : ℂ).re; norm_num))).symm
  have hsep_fur : ∀ k : Fin 3,
      (sortedDiagCenters A' k).re +
          perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A' k) <
        (sortedDiagCenters B' k).re -
          perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B' k) := by
    intro k
    change (sortedDiagCenters A k).re +
        perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A k) <
      (sortedDiagCenters B k).re -
        perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B k)
    fin_cases k
    · change (sortedDiagCenters A 0).re +
          perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A 0) <
        (sortedDiagCenters B 0).re -
          perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B 0)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 0 0).re + perturbedFurtatRadiusBound A 1 (1 / 10) 0 <
        (B 0 0).re - perturbedFurtatRadiusBound B 1 (1 / 10) 0
      rw [perturbedFurtatRadiusBound_fin3_one_zero, perturbedFurtatRadiusBound_fin3_one_zero]
      change (10 : ℂ).re + ((‖(8 : ℂ)‖ + 1 / 10) + (‖(0 : ℂ)‖ + 1 / 10)) <
        (20 : ℂ).re - ((‖(0 : ℂ)‖ + 1 / 10) + (‖(0 : ℂ)‖ + 1 / 10))
      norm_num
    · change (sortedDiagCenters A 1).re +
          perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A 1) <
        (sortedDiagCenters B 1).re -
          perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B 1)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 1 1).re + perturbedFurtatRadiusBound A 1 (1 / 10) 1 <
        (B 1 1).re - perturbedFurtatRadiusBound B 1 (1 / 10) 1
      rw [perturbedFurtatRadiusBound_fin3_one_one, perturbedFurtatRadiusBound_fin3_one_one]
      change (2 : ℂ).re + ((‖(-2 : ℂ)‖ + 1 / 10) + (‖(0 : ℂ)‖ + 1 / 10)) <
        (6 : ℂ).re - ((‖(0 : ℂ)‖ + 1 / 10) + (‖(1 : ℂ)‖ + 1 / 10))
      norm_num
    · change (sortedDiagCenters A 2).re +
          perturbedFurtatRadiusBound A 1 (1 / 10) (diagSortPerm A 2) <
        (sortedDiagCenters B 2).re -
          perturbedFurtatRadiusBound B 1 (1 / 10) (diagSortPerm B 2)
      rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
      change (A 2 2).re + perturbedFurtatRadiusBound A 1 (1 / 10) 2 <
        (B 2 2).re - perturbedFurtatRadiusBound B 1 (1 / 10) 2
      rw [perturbedFurtatRadiusBound_fin3_one_two, perturbedFurtatRadiusBound_fin3_one_two]
      change (-500 : ℂ).re + ((‖(0 : ℂ)‖ + 1 / 10) + (‖(0 : ℂ)‖ + 1 / 10)) <
        (-36 : ℂ).re - ((‖(0 : ℂ)‖ + 1 / 10) + (‖(-441 : ℂ)‖ + 1 / 10))
      norm_num
  have hsep_ost : ∀ k : Fin 3,
      (sortedDiagCenters A' k).re +
          perturbedOstrowskiRadiusBound A 1 (1 / 10) (diagSortPerm A' k) <
        (sortedDiagCenters B' k).re -
          perturbedOstrowskiRadiusBound B 1 (1 / 10) (diagSortPerm B' k) := fun k ↦ by
    rw [perturbedOstrowskiRadiusBound_one, perturbedOstrowskiRadiusBound_one,
      ← perturbedFurtatRadiusBound_one, ← perturbedFurtatRadiusBound_one]
    exact hsep_fur k
  have hsep_lex : ∀ k : Fin 3,
      lexLe (sortedDiagCenters A' k +
          perturbedOstrowskiRadiusBound A 1 (1 / 10) (diagSortPerm A' k))
        (sortedDiagCenters B' k -
          perturbedOstrowskiRadiusBound B 1 (1 / 10) (diagSortPerm B' k)) := fun k ↦ by
    apply lexLe_of_re_lt
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    exact hsep_ost k
  exact ⟨hγ, hε, hpertA, hpertB, hsep_fur, hsep_ost, hsep_lex, hsA, hsB, hnot_lex, hnot_weak⟩

/-- **Robust Spectral Ordering under Entrywise Perturbations**:
if `γ ∈ Set.Icc 0 1`, `‖A' i j - A i j‖ ≤ εA`, `‖B' i j - B i j‖ ≤ εB` for all `i, j : Fin n`,
and `lexLe (A' i i + perturbedOstrowskiRadiusBound A γ εA i)
(B' j j - perturbedOstrowskiRadiusBound B γ εB j)` for all `i, j : Fin n`,
then `lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)` for every `k : Fin n`, and
consequently `SpectralWeakLe A' B'`. -/
theorem spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep {n : ℕ}
    (A A' B B' : Matrix (Fin n) (Fin n) ℂ) {γ εA εB : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hpertA : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ εA)
    (hpertB : ∀ i j : Fin n, ‖B' i j - B i j‖ ≤ εB)
    (hsep : ∀ i j : Fin n,
      lexLe (A' i i + perturbedOstrowskiRadiusBound A γ εA i)
        (B' j j - perturbedOstrowskiRadiusBound B γ εB j)) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  refine spectralWeakLe_of_ostrowskiDisk_global_sep A' B' hγ fun i j ↦ ?_
  have hrA := ostrowskiRadius_perturbation_le A A' hγ hpertA i
  have hrB := ostrowskiRadius_perturbation_le B B' hγ hpertB j
  have h1 : lexLe (A' i i + A'.ostrowskiRadius γ i)
      (A' i i + perturbedOstrowskiRadiusBound A γ εA i) := by
    rw [lexLe_iff]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    rcases lt_or_eq_of_le hrA with hlt | heq
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_rfl⟩
  have h2 : lexLe (B' j j - perturbedOstrowskiRadiusBound B γ εB j)
      (B' j j - B'.ostrowskiRadius γ j) := by
    rw [lexLe_iff]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases lt_or_eq_of_le hrB with hlt | heq
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_rfl⟩
  exact lexLe_trans h1 (lexLe_trans (hsep i j) h2)

/-- **Robust Spectral Ordering under Literal Imaginary Tie-Breaker**:
if `γ ∈ Set.Icc 0 1`, `‖A' i j - A i j‖ ≤ εA`, `‖B' i j - B i j‖ ≤ εB` for all `i, j : Fin n`,
and every pair of indices `i, j : Fin n` satisfies either strict real-part separation
`(A' i i).re + perturbedOstrowskiRadiusBound A γ εA i <
(B' j j).re - perturbedOstrowskiRadiusBound B γ εB j` or real-part equality together with
`(A' i i).im + perturbedOstrowskiRadiusBound A γ εA i ≤
(B' j j).im - perturbedOstrowskiRadiusBound B γ εB j`,
then `lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)` for every `k : Fin n`, and
consequently `SpectralWeakLe A' B'`. -/
theorem spectralWeakLe_of_perturbed_ostrowskiDisk_paper_sep {n : ℕ}
    (A A' B B' : Matrix (Fin n) (Fin n) ℂ) {γ εA εB : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hpertA : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ εA)
    (hpertB : ∀ i j : Fin n, ‖B' i j - B i j‖ ≤ εB)
    (hsep : ∀ i j : Fin n,
      (A' i i).re + perturbedOstrowskiRadiusBound A γ εA i <
          (B' j j).re - perturbedOstrowskiRadiusBound B γ εB j ∨
        ((A' i i).re + perturbedOstrowskiRadiusBound A γ εA i =
            (B' j j).re - perturbedOstrowskiRadiusBound B γ εB j ∧
          (A' i i).im + perturbedOstrowskiRadiusBound A γ εA i ≤
            (B' j j).im - perturbedOstrowskiRadiusBound B γ εB j)) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  refine spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep A A' B B' hγ hpertA hpertB
    fun i j ↦ ?_
  have hrA : 0 ≤ perturbedOstrowskiRadiusBound A γ εA i :=
    (A'.ostrowskiRadius_nonneg γ i).trans (ostrowskiRadius_perturbation_le A A' hγ hpertA i)
  have hrB : 0 ≤ perturbedOstrowskiRadiusBound B γ εB j :=
    (B'.ostrowskiRadius_nonneg γ j).trans (ostrowskiRadius_perturbation_le B B' hγ hpertB j)
  rw [lexLe_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
  rcases hsep i j with hlt | ⟨heq, him⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by linarith⟩

/-- Concrete non-diagonal $2 \times 2$ complex witness jointly satisfying all hypotheses of
`spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep` at `γ = 1 / 2`, `εA = 1 / 10`,
`εB = 1 / 10`, with `A' ≠ A` and `B' ≠ B`, and concluding `SpectralWeakLe A' B'`. -/
theorem perturbed_ostrowskiDisk_global_sep_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![Complex.I, (3 / 10 : ℂ) * Complex.I], ![(8 / 10 : ℂ), -2]]
    let A' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![Complex.I + 1 / 20, (7 / 20 : ℂ) * Complex.I],
        ![(17 / 20 : ℂ), -2 - 1 / 20]]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![5, (3 / 10 : ℂ)], ![(8 / 10 : ℂ) * Complex.I, 3 - Complex.I]]
    let B' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![5 - 1 / 20, (7 / 20 : ℂ)],
        ![(17 / 20 : ℂ) * Complex.I, 3 + 1 / 20 - Complex.I]]
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
      A' ≠ A ∧ B' ≠ B ∧
      (∀ i j : Fin 2, ‖A' i j - A i j‖ ≤ 1 / 10) ∧
      (∀ i j : Fin 2, ‖B' i j - B i j‖ ≤ 1 / 10) ∧
      (∀ i j : Fin 2,
        lexLe (A' i i + perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i)
          (B' j j - perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j)) ∧
      (∀ k : Fin 2, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  intro A A' B B'
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hneA : A' ≠ A := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp [A, A'] at h00
  have hneB : B' ≠ B := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp [B, B'] at h00
  have hnorm_rat (q : ℝ) (hq : 0 ≤ q) : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  have h120 : ‖((1 / 20 : ℝ) : ℂ)‖ = 1 / 20 := hnorm_rat (1 / 20) (by norm_num)
  have hpertA : ∀ i j : Fin 2, ‖A' i j - A i j‖ ≤ 1 / 10 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖A' 0 0 - A 0 0‖ ≤ 1 / 10
      have hsub : A' 0 0 - A 0 0 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero]
        push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖A' 0 1 - A 0 1‖ ≤ 1 / 10
      have hsub : A' 0 1 - A 0 1 = ((1 / 20 : ℝ) : ℂ) * Complex.I := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, h120]; norm_num
    · change ‖A' 1 0 - A 1 0‖ ≤ 1 / 10
      have hsub : A' 1 0 - A 1 0 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖A' 1 1 - A 1 1‖ ≤ 1 / 10
      have hsub : A' 1 1 - A 1 1 = -((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_neg, h120]; norm_num
  have hpertB : ∀ i j : Fin 2, ‖B' i j - B i j‖ ≤ 1 / 10 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖B' 0 0 - B 0 0‖ ≤ 1 / 10
      have hsub : B' 0 0 - B 0 0 = -((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero]
        push_cast; ring
      rw [hsub, norm_neg, h120]; norm_num
    · change ‖B' 0 1 - B 0 1‖ ≤ 1 / 10
      have hsub : B' 0 1 - B 0 1 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖B' 1 0 - B 1 0‖ ≤ 1 / 10
      have hsub : B' 1 0 - B 1 0 = ((1 / 20 : ℝ) : ℂ) * Complex.I := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, h120]; norm_num
    · change ‖B' 1 1 - B 1 1‖ ≤ 1 / 10
      have hsub : B' 1 1 - B 1 1 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
  have hrad_calc₁ : (3 / 10 + 1 / 10 : ℝ) ^ (1 / 2 : ℝ) *
      (8 / 10 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) = 3 / 5 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (3 / 10 + 1 / 10 : ℝ) * (8 / 10 + 1 / 10) = (3 / 5) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrad_calc₂ : (8 / 10 + 1 / 10 : ℝ) ^ (1 / 2 : ℝ) *
      (3 / 10 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) = 3 / 5 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (8 / 10 + 1 / 10 : ℝ) * (3 / 10 + 1 / 10) = (3 / 5) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h310 : ‖(3 / 10 : ℂ)‖ = 3 / 10 := by
    rw [show (3 / 10 : ℂ) = ((3 / 10 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm_rat (3 / 10) (by norm_num)
  have h810 : ‖(8 / 10 : ℂ)‖ = 8 / 10 := by
    rw [show (8 / 10 : ℂ) = ((8 / 10 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm_rat (8 / 10) (by norm_num)
  have hradA : ∀ i : Fin 2, perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i = 3 / 5 := by
    intro i
    fin_cases i
    · change perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) 0 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_zero]
      change (‖(3 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(8 / 10 : ℂ)‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h310, h810, hrad_calc₁]
    · change perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) 1 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_one]
      change (‖(8 / 10 : ℂ)‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(3 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h810, h310, hrad_calc₂]
  have hradB : ∀ j : Fin 2, perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j = 3 / 5 := by
    intro j
    fin_cases j
    · change perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) 0 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_zero]
      change (‖(3 / 10 : ℂ)‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(8 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h310, h810, hrad_calc₁]
    · change perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) 1 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_one]
      change (‖(8 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(3 / 10 : ℂ)‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h810, h310, hrad_calc₂]
  have hsep : ∀ i j : Fin 2,
      lexLe (A' i i + perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i)
        (B' j j - perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j) := by
    intro i j
    rw [hradA i, hradB j]
    fin_cases i <;> fin_cases j <;>
      exact lexLe_of_re_lt (by simp [A', B']; norm_num)
  obtain ⟨hpoint, hweak⟩ :=
    spectralWeakLe_of_perturbed_ostrowskiDisk_global_sep A A' B B' hγ hpertA hpertB hsep
  exact ⟨hγ, hneA, hneB, hpertA, hpertB, hsep, hpoint, hweak⟩

/-- **Pairwise-Disjoint Robust Spectral Ordering under Entrywise Perturbations (matching-index
repair)**: if `γ ∈ Set.Icc 0 1`, `‖A' i j - A i j‖ ≤ εA`, `‖B' i j - B i j‖ ≤ εB` for all
`i, j : Fin n`, the worst-case perturbed Ostrowski disks of `A'` and of `B'` are each pairwise
disjoint, and matching-index separation
`lexLe (sortedDiagCenters A' k + perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k))
(sortedDiagCenters B' k - perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k))` holds for every
`k : Fin n`, then `lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)` for every `k : Fin n`,
and consequently `SpectralWeakLe A' B'`. Allows interleaved spectra between `A'` and `B'`. -/
theorem spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep {n : ℕ}
    (A A' B B' : Matrix (Fin n) (Fin n) ℂ) {γ εA εB : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hpertA : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ εA)
    (hpertB : ∀ i j : Fin n, ‖B' i j - B i j‖ ≤ εB)
    (hdisjA : ∀ i j : Fin n, i ≠ j →
      perturbedOstrowskiRadiusBound A γ εA i + perturbedOstrowskiRadiusBound A γ εA j <
        ‖A' i i - A' j j‖)
    (hdisjB : ∀ i j : Fin n, i ≠ j →
      perturbedOstrowskiRadiusBound B γ εB i + perturbedOstrowskiRadiusBound B γ εB j <
        ‖B' i i - B' j j‖)
    (hsep : ∀ k : Fin n,
      lexLe (sortedDiagCenters A' k +
          perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k))
        (sortedDiagCenters B' k -
          perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k))) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  have hdisjA' : ∀ i j : Fin n, i ≠ j →
      A'.ostrowskiRadius γ i + A'.ostrowskiRadius γ j < ‖A' i i - A' j j‖ := fun i j hij ↦ by
    have hi := ostrowskiRadius_perturbation_le A A' hγ hpertA i
    have hj := ostrowskiRadius_perturbation_le A A' hγ hpertA j
    linarith [hdisjA i j hij]
  have hdisjB' : ∀ i j : Fin n, i ≠ j →
      B'.ostrowskiRadius γ i + B'.ostrowskiRadius γ j < ‖B' i i - B' j j‖ := fun i j hij ↦ by
    have hi := ostrowskiRadius_perturbation_le B B' hγ hpertB i
    have hj := ostrowskiRadius_perturbation_le B B' hγ hpertB j
    linarith [hdisjB i j hij]
  refine spectralWeakLe_of_ostrowskiDisk_disjoint_matching_sep A' B' hγ hdisjA' hdisjB' fun k ↦ ?_
  have hrA := ostrowskiRadius_perturbation_le A A' hγ hpertA (diagSortPerm A' k)
  have hrB := ostrowskiRadius_perturbation_le B B' hγ hpertB (diagSortPerm B' k)
  have h1 : lexLe (sortedDiagCenters A' k + A'.ostrowskiRadius γ (diagSortPerm A' k))
      (sortedDiagCenters A' k + perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k)) := by
    rw [lexLe_iff]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    rcases lt_or_eq_of_le hrA with hlt | heq
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_rfl⟩
  have h2 : lexLe (sortedDiagCenters B' k -
        perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k))
      (sortedDiagCenters B' k - B'.ostrowskiRadius γ (diagSortPerm B' k)) := by
    rw [lexLe_iff]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rcases lt_or_eq_of_le hrB with hlt | heq
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, le_rfl⟩
  exact lexLe_trans h1 (lexLe_trans (hsep k) h2)

/-- **Pairwise-Disjoint Robust Spectral Ordering under Literal Imaginary Tie-Breaker**:
if `γ ∈ Set.Icc 0 1`, `‖A' i j - A i j‖ ≤ εA`, `‖B' i j - B i j‖ ≤ εB` for all `i, j : Fin n`,
the worst-case perturbed Ostrowski disks of `A'` and of `B'` are each pairwise disjoint, and every
matching sorted-center index `k : Fin n` satisfies either strict real-part separation or real-part
equality with imaginary-part separation, then
`lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)` for every `k : Fin n`, and consequently
`SpectralWeakLe A' B'`. -/
theorem spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_paper_sep {n : ℕ}
    (A A' B B' : Matrix (Fin n) (Fin n) ℂ) {γ εA εB : ℝ} (hγ : γ ∈ Set.Icc 0 1)
    (hpertA : ∀ i j : Fin n, ‖A' i j - A i j‖ ≤ εA)
    (hpertB : ∀ i j : Fin n, ‖B' i j - B i j‖ ≤ εB)
    (hdisjA : ∀ i j : Fin n, i ≠ j →
      perturbedOstrowskiRadiusBound A γ εA i + perturbedOstrowskiRadiusBound A γ εA j <
        ‖A' i i - A' j j‖)
    (hdisjB : ∀ i j : Fin n, i ≠ j →
      perturbedOstrowskiRadiusBound B γ εB i + perturbedOstrowskiRadiusBound B γ εB j <
        ‖B' i i - B' j j‖)
    (hsep : ∀ k : Fin n,
      (sortedDiagCenters A' k).re +
            perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k) <
          (sortedDiagCenters B' k).re -
            perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k) ∨
        ((sortedDiagCenters A' k).re +
              perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k) =
            (sortedDiagCenters B' k).re -
              perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k) ∧
          (sortedDiagCenters A' k).im +
              perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k) ≤
            (sortedDiagCenters B' k).im -
              perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k))) :
    (∀ k : Fin n, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  refine spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep A A' B B' hγ
    hpertA hpertB hdisjA hdisjB fun k ↦ ?_
  have hrA : 0 ≤ perturbedOstrowskiRadiusBound A γ εA (diagSortPerm A' k) :=
    (A'.ostrowskiRadius_nonneg γ _).trans (ostrowskiRadius_perturbation_le A A' hγ hpertA _)
  have hrB : 0 ≤ perturbedOstrowskiRadiusBound B γ εB (diagSortPerm B' k) :=
    (B'.ostrowskiRadius_nonneg γ _).trans (ostrowskiRadius_perturbation_le B B' hγ hpertB _)
  rw [lexLe_iff]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, sub_zero]
  rcases hsep k with hlt | ⟨heq, him⟩
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, by linarith⟩

/-- Concrete non-diagonal $2 \times 2$ interleaved-spectra perturbation witness for
`spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep` at `γ = 1 / 2`, `εA = 1 / 10`,
`εB = 1 / 10`, with `A' ≠ A` and `B' ≠ B`, where global all-pairs perturbed disk separation fails
yet pairwise-disjoint matching-index separation holds and concludes `SpectralWeakLe A' B'`. -/
theorem perturbed_ostrowskiDisk_disjoint_matching_sep_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![10, (3 / 10 : ℂ) * Complex.I], ![(8 / 10 : ℂ), 0]]
    let A' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![10 + 1 / 20, (7 / 20 : ℂ) * Complex.I], ![(17 / 20 : ℂ), -1 / 20]]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![13, (3 / 10 : ℂ)], ![(8 / 10 : ℂ) * Complex.I, 3 - Complex.I]]
    let B' : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![13 - 1 / 20, (7 / 20 : ℂ)],
        ![(17 / 20 : ℂ) * Complex.I, 3 + 1 / 20 - Complex.I]]
    (1 / 2 : ℝ) ∈ Set.Icc 0 1 ∧
      A' ≠ A ∧ B' ≠ B ∧
      (∀ i j : Fin 2, ‖A' i j - A i j‖ ≤ 1 / 10) ∧
      (∀ i j : Fin 2, ‖B' i j - B i j‖ ≤ 1 / 10) ∧
      (∀ i j : Fin 2, i ≠ j →
        perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i +
          perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) j < ‖A' i i - A' j j‖) ∧
      (∀ i j : Fin 2, i ≠ j →
        perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) i +
          perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j < ‖B' i i - B' j j‖) ∧
      (∀ k : Fin 2,
        lexLe (sortedDiagCenters A' k +
            perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) (diagSortPerm A' k))
          (sortedDiagCenters B' k -
            perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) (diagSortPerm B' k))) ∧
      ¬ (∀ i j : Fin 2,
        lexLe (A' i i + perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i)
          (B' j j - perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j)) ∧
      (∀ k : Fin 2, lexLe (sortedEigenvalues A' k) (sortedEigenvalues B' k)) ∧
      SpectralWeakLe A' B' := by
  intro A A' B B'
  have hγ : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by constructor <;> norm_num
  have hneA : A' ≠ A := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp [A, A'] at h00
  have hneB : B' ≠ B := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) h
    simp [B, B'] at h00
  have hnorm_rat (q : ℝ) (hq : 0 ≤ q) : ‖(q : ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
  have h120 : ‖((1 / 20 : ℝ) : ℂ)‖ = 1 / 20 := hnorm_rat (1 / 20) (by norm_num)
  have hpertA : ∀ i j : Fin 2, ‖A' i j - A i j‖ ≤ 1 / 10 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖A' 0 0 - A 0 0‖ ≤ 1 / 10
      have hsub : A' 0 0 - A 0 0 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero]; push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖A' 0 1 - A 0 1‖ ≤ 1 / 10
      have hsub : A' 0 1 - A 0 1 = ((1 / 20 : ℝ) : ℂ) * Complex.I := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, h120]; norm_num
    · change ‖A' 1 0 - A 1 0‖ ≤ 1 / 10
      have hsub : A' 1 0 - A 1 0 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖A' 1 1 - A 1 1‖ ≤ 1 / 10
      have hsub : A' 1 1 - A 1 1 = -((1 / 20 : ℝ) : ℂ) := by
        simp only [A, A', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_neg, h120]; norm_num
  have hpertB : ∀ i j : Fin 2, ‖B' i j - B i j‖ ≤ 1 / 10 := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖B' 0 0 - B 0 0‖ ≤ 1 / 10
      have hsub : B' 0 0 - B 0 0 = -((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero]; push_cast; ring
      rw [hsub, norm_neg, h120]; norm_num
    · change ‖B' 0 1 - B 0 1‖ ≤ 1 / 10
      have hsub : B' 0 1 - B 0 1 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
    · change ‖B' 1 0 - B 1 0‖ ≤ 1 / 10
      have hsub : B' 1 0 - B 1 0 = ((1 / 20 : ℝ) : ℂ) * Complex.I := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, norm_mul, Complex.norm_I, mul_one, h120]; norm_num
    · change ‖B' 1 1 - B 1 1‖ ≤ 1 / 10
      have hsub : B' 1 1 - B 1 1 = ((1 / 20 : ℝ) : ℂ) := by
        simp only [B, B', Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; ring
      rw [hsub, h120]; norm_num
  have hrad_calc₁ : (3 / 10 + 1 / 10 : ℝ) ^ (1 / 2 : ℝ) *
      (8 / 10 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) = 3 / 5 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (3 / 10 + 1 / 10 : ℝ) * (8 / 10 + 1 / 10) = (3 / 5) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrad_calc₂ : (8 / 10 + 1 / 10 : ℝ) ^ (1 / 2 : ℝ) *
      (3 / 10 + 1 / 10 : ℝ) ^ (1 - 1 / 2 : ℝ) = 3 / 5 := by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
      ← Real.mul_rpow (by norm_num) (by norm_num),
      show (8 / 10 + 1 / 10 : ℝ) * (3 / 10 + 1 / 10) = (3 / 5) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have h310 : ‖(3 / 10 : ℂ)‖ = 3 / 10 := by
    rw [show (3 / 10 : ℂ) = ((3 / 10 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm_rat (3 / 10) (by norm_num)
  have h810 : ‖(8 / 10 : ℂ)‖ = 8 / 10 := by
    rw [show (8 / 10 : ℂ) = ((8 / 10 : ℝ) : ℂ) by push_cast; rfl]
    exact hnorm_rat (8 / 10) (by norm_num)
  have hradA : ∀ i : Fin 2, perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i = 3 / 5 := by
    intro i
    fin_cases i
    · change perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) 0 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_zero]
      change (‖(3 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(8 / 10 : ℂ)‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h310, h810, hrad_calc₁]
    · change perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) 1 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_one]
      change (‖(8 / 10 : ℂ)‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(3 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h810, h310, hrad_calc₂]
  have hradB : ∀ j : Fin 2, perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j = 3 / 5 := by
    intro j
    fin_cases j
    · change perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) 0 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_zero]
      change (‖(3 / 10 : ℂ)‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(8 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h310, h810, hrad_calc₁]
    · change perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) 1 = 3 / 5
      rw [perturbedOstrowskiRadiusBound_fin2_one]
      change (‖(8 / 10 : ℂ) * Complex.I‖ + 1 / 10) ^ (1 / 2 : ℝ) *
        (‖(3 / 10 : ℂ)‖ + 1 / 10) ^ (1 - 1 / 2 : ℝ) = 3 / 5
      rw [norm_mul, Complex.norm_I, mul_one, h810, h310, hrad_calc₂]
  have hdisjA : ∀ i j : Fin 2, i ≠ j →
      perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i +
        perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) j < ‖A' i i - A' j j‖ := by
    intro i j hij
    rw [hradA i, hradA j]
    fin_cases i <;> fin_cases j <;> simp at hij
    · change (3 / 5 : ℝ) + 3 / 5 < ‖A' 0 0 - A' 1 1‖
      have hle : (101 / 10 : ℝ) ≤ ‖A' 0 0 - A' 1 1‖ := by
        calc (101 / 10 : ℝ) = (A' 0 0 - A' 1 1).re := by simp [A']; norm_num
          _ ≤ ‖A' 0 0 - A' 1 1‖ := Complex.re_le_norm _
      linarith
    · change (3 / 5 : ℝ) + 3 / 5 < ‖A' 1 1 - A' 0 0‖
      have hle : (101 / 10 : ℝ) ≤ ‖A' 1 1 - A' 0 0‖ := by
        calc (101 / 10 : ℝ) = (A' 0 0 - A' 1 1).re := by simp [A']; norm_num
          _ ≤ ‖A' 0 0 - A' 1 1‖ := Complex.re_le_norm _
          _ = ‖A' 1 1 - A' 0 0‖ := norm_sub_rev _ _
      linarith
  have hdisjB : ∀ i j : Fin 2, i ≠ j →
      perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) i +
        perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j < ‖B' i i - B' j j‖ := by
    intro i j hij
    rw [hradB i, hradB j]
    fin_cases i <;> fin_cases j <;> simp at hij
    · change (3 / 5 : ℝ) + 3 / 5 < ‖B' 0 0 - B' 1 1‖
      have hle : (99 / 10 : ℝ) ≤ ‖B' 0 0 - B' 1 1‖ := by
        calc (99 / 10 : ℝ) = (B' 0 0 - B' 1 1).re := by simp [B']; norm_num
          _ ≤ ‖B' 0 0 - B' 1 1‖ := Complex.re_le_norm _
      linarith
    · change (3 / 5 : ℝ) + 3 / 5 < ‖B' 1 1 - B' 0 0‖
      have hle : (99 / 10 : ℝ) ≤ ‖B' 1 1 - B' 0 0‖ := by
        calc (99 / 10 : ℝ) = (B' 0 0 - B' 1 1).re := by simp [B']; norm_num
          _ ≤ ‖B' 0 0 - B' 1 1‖ := Complex.re_le_norm _
          _ = ‖B' 1 1 - B' 0 0‖ := norm_sub_rev _ _
      linarith
  have hpermA : diagSortPerm A' = 1 :=
    (eq_diagSortPerm_of_rel A' 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by simp [A']; norm_num))).symm
  have hpermB : diagSortPerm B' = 1 :=
    (eq_diagSortPerm_of_rel B' 1 fun {k₁ k₂} hk ↦ by
      fin_cases k₁ <;> fin_cases k₂ <;> simp at hk
      rw [diagCenterGe_iff]
      exact Or.inl (lexLt_of_re_lt (by simp [B']; norm_num))).symm
  have hsep : ∀ k : Fin 2,
      lexLe (sortedDiagCenters A' k +
          perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) (diagSortPerm A' k))
        (sortedDiagCenters B' k -
          perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) (diagSortPerm B' k)) := by
    intro k
    rw [sortedDiagCenters_def, sortedDiagCenters_def, hpermA, hpermB]
    simp only [Equiv.Perm.one_apply, hradA, hradB]
    fin_cases k <;> exact lexLe_of_re_lt (by simp [A', B']; norm_num)
  have hnot_global : ¬ (∀ i j : Fin 2,
      lexLe (A' i i + perturbedOstrowskiRadiusBound A (1 / 2) (1 / 10) i)
        (B' j j - perturbedOstrowskiRadiusBound B (1 / 2) (1 / 10) j)) := by
    intro h
    have hre := re_le_of_lexLe (h 0 1)
    rw [hradA 0, hradB 1] at hre
    simp [A', B'] at hre
    norm_num at hre
  obtain ⟨hpoint, hweak⟩ :=
    spectralWeakLe_of_perturbed_ostrowskiDisk_disjoint_matching_sep A A' B B' hγ
      hpertA hpertB hdisjA hdisjB hsep
  exact ⟨hγ, hneA, hneB, hpertA, hpertB, hdisjA, hdisjB, hsep, hnot_global, hpoint, hweak⟩

end Papers.arxiv_2510_08579
