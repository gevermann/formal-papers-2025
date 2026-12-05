module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aidan Tiruvan, "Robust Randomized Low-Rank
   Approximation with Row-Wise Outlier Detection", arXiv:2504.02432 (v1),
   https://arxiv.org/abs/2504.02432. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixSign.EckartYoung
public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import PaperLib.Statistics.Robust.MedianTrimmedMean

/-!
# Definitions and Preliminaries for Row-Wise Robust Randomized Low-Rank Approximation

This module formalizes the canonical matrix, row-norm, Johnson–Lindenstrauss sketching, median/MAD
thresholding, row-filtering, and truncated-SVD reconstruction carriers from Sections 1–4 and
Appendix A of `arXiv:2504.02432v1`:

1. **Euclidean row geometry and Frobenius norm decomposition** (`main.tex:91–116`):
   `rowVec`, `rowNorm`, `rowNorm_sq_eq_sum`, and `frobenius_norm_sq_eq_sum_rowNorm_sq`.
2. **Clean/adversarial row partition and norm-gap quantities** (`main.tex:65–116, 1044–1056`):
   `advRows`, `maxCleanRowNorm`, `minCleanRowNorm`, and `normGap`
   ($\gamma = \Delta / \max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$).
3. **Johnson–Lindenstrauss matrix sketching** (`main.tex:117–133, 288–298`):
   `sketchMatrix`, `projectedRowNorms`, `gaussianJLMatrix`, `rowVec_sketchMatrix_gaussianJLMatrix`,
   and `algSketchDim`.
4. **Robust median/MAD/IQR estimators, thresholding, and low-rank reconstruction**
   (`main.tex:265–331, 1013–1124`):
   `medianEst`, `madScaleFactor`, `unscaledMAD`, `scaledMAD`, `iqrScaleEst`, `robustThreshold`,
   `sampleThreshold`, `retainedRows`, `filterRows`, `robustLowRankApprox`, `algStep3bApprox`,
   `estimatorError`, `crossTermConst`, `falsePositiveBound`, `noisePerturbConst`,
   `missingRowsConst`, `separationErrorPsi`, and `appendixErrorEta`.

## Main declarations

- `Papers.arxiv_2504_02432.rowVec`, `Papers.arxiv_2504_02432.rowNorm`,
  `Papers.arxiv_2504_02432.frobenius_norm_sq_eq_sum_rowNorm_sq`.
- `Papers.arxiv_2504_02432.advRows`, `Papers.arxiv_2504_02432.maxCleanRowNorm`,
  `Papers.arxiv_2504_02432.minCleanRowNorm`, `Papers.arxiv_2504_02432.normGap`.
- `Papers.arxiv_2504_02432.sketchMatrix`, `Papers.arxiv_2504_02432.projectedRowNorms`,
  `Papers.arxiv_2504_02432.gaussianJLMatrix`,
  `Papers.arxiv_2504_02432.rowVec_sketchMatrix_gaussianJLMatrix`.
- `Papers.arxiv_2504_02432.medianEst`, `Papers.arxiv_2504_02432.scaledMAD`,
  `Papers.arxiv_2504_02432.iqrScaleEst`, `Papers.arxiv_2504_02432.robustThreshold`,
  `Papers.arxiv_2504_02432.retainedRows`, `Papers.arxiv_2504_02432.filterRows`,
  `Papers.arxiv_2504_02432.robustLowRankApprox`, `Papers.arxiv_2504_02432.algStep3bApprox`.
- `Papers.arxiv_2504_02432.crossTermConst`, `Papers.arxiv_2504_02432.noisePerturbConst`,
  `Papers.arxiv_2504_02432.missingRowsConst`, `Papers.arxiv_2504_02432.separationErrorPsi`,
  `Papers.arxiv_2504_02432.appendixErrorEta`.

## Source correspondence

- `main.tex` (`arXiv:2504.02432v1`):
  - Section 1 & Section 2 Preliminaries (`main.tex:65–147`): `rowVec`, `rowNorm`, `advRows`,
    `maxCleanRowNorm`, `minCleanRowNorm`, `normGap`, `sketchMatrix`, `gaussianJLMatrix`.
  - Algorithm 1 (`main.tex:265–331`): `algSketchDim`,
    `projectedRowNorms`, `medianEst`, `unscaledMAD`, `scaledMAD`, `robustThreshold`,
    `sampleThreshold`, `retainedRows`, `filterRows`, `robustLowRankApprox`, `algStep3bApprox`.
  - Appendix A.2–A.7 (Theorem A.1, Appendix A.3, Appendix A.5, Table 2, `main.tex:1013–1124`):
    `estimatorError`, `iqrScaleEst`, `crossTermConst`, `falsePositiveBound`, `noisePerturbConst`,
    `missingRowsConst`, `separationErrorPsi`, `appendixErrorEta`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_02432

/-! ### 1. Euclidean row vectors, row norms, and Frobenius norm decomposition -/

section RowGeometry

variable {m n : ℕ}

/-- The $i$-th row $M_{i,:}$ of a real matrix $M \in \mathbb{R}^{m \times n}$ viewed as a vector in
$\mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;n)$. -/
def rowVec (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M i)

lemma rowVec_def (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec M i = WithLp.toLp 2 (M i) := by rfl

@[simp, grind =]
lemma rowVec_apply (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec M i j = M i j := by rfl

@[simp]
lemma ofLp_rowVec (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    (rowVec M i).ofLp = M i := by rfl

@[simp]
lemma rowVec_zero (i : Fin m) :
    rowVec (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  ext j
  rfl

@[simp]
lemma rowVec_add (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec (A + B) i = rowVec A i + rowVec B i := by
  ext j
  rfl

@[simp]
lemma rowVec_sub (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec (A - B) i = rowVec A i - rowVec B i := by
  ext j
  rfl

@[simp]
lemma rowVec_neg (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec (-M) i = -rowVec M i := by
  ext j
  rfl

@[simp]
lemma rowVec_smul (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec (c • M) i = c • rowVec M i := by
  ext j
  rfl

/-- The Euclidean $\ell_2$-norm $\|M_{i,:}\|_2$ of the $i$-th row of
$M \in \mathbb{R}^{m \times n}$. -/
noncomputable def rowNorm (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : ℝ :=
  ‖rowVec M i‖

lemma rowNorm_def (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm M i = ‖rowVec M i‖ := by rfl

@[simp]
lemma rowNorm_nonneg (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    0 ≤ rowNorm M i :=
  norm_nonneg _

@[simp]
lemma rowNorm_zero (i : Fin m) :
    rowNorm (0 : Matrix (Fin m) (Fin n) ℝ) i = 0 := by
  simp [rowNorm_def]

@[simp]
lemma rowNorm_neg (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm (-M) i = rowNorm M i := by
  simp [rowNorm_def]

lemma rowNorm_smul (c : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm (c • M) i = |c| * rowNorm M i := by
  simp [rowNorm_def, norm_smul, Real.norm_eq_abs]

lemma rowNorm_add_le (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm (A + B) i ≤ rowNorm A i + rowNorm B i := by
  simpa [rowNorm_def] using norm_add_le (rowVec A i) (rowVec B i)

lemma rowNorm_sub_rev (A B : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm (A - B) i = rowNorm (B - A) i := by
  simpa [rowNorm_def] using norm_sub_rev (rowVec A i) (rowVec B i)

/-- The squared Euclidean row norm $\|M_{i,:}\|_2^2$ equals the sum of squared row entries
$\sum_{j=1}^n M_{i,j}^2$. -/
theorem rowNorm_sq_eq_sum (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowNorm M i ^ 2 = ∑ j : Fin n, M i j ^ 2 := by
  rw [rowNorm_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- The squared Frobenius norm $\|M\|_F^2$ decomposes as the sum of squared Euclidean row norms
$\sum_{i=1}^m \|M_{i,:}\|_2^2$. -/
theorem frobenius_norm_sq_eq_sum_rowNorm_sq (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, rowNorm M i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  rw [Matrix.frobenius_norm_def]
  have hrpow :
      ((∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnonneg]
    norm_num
  rw [hrpow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [rowNorm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

open scoped Matrix.Norms.Frobenius in
/-- The Frobenius norm $\|M\|_F$ equals $\sqrt{\sum_{i=1}^m \|M_{i,:}\|_2^2}$. -/
theorem frobenius_norm_eq_sqrt_sum_rowNorm_sq (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ = √(∑ i : Fin m, rowNorm M i ^ 2) := by
  rw [← frobenius_norm_sq_eq_sum_rowNorm_sq M, Real.sqrt_sq (norm_nonneg M)]

end RowGeometry

/-! ### 2. Clean/adversarial row partition and norm-gap quantities -/

section CleanAdversarial

variable {m n : ℕ}

/-- The adversarial row index set $S_{\mathrm{adv}} = [m] \setminus S_{\mathrm{clean}}$. -/
def advRows (S_clean : Finset (Fin m)) : Finset (Fin m) :=
  S_cleanᶜ

lemma advRows_def (S_clean : Finset (Fin m)) :
    advRows S_clean = S_cleanᶜ := by rfl

@[simp, grind =]
lemma mem_advRows {S_clean : Finset (Fin m)} {i : Fin m} :
    i ∈ advRows S_clean ↔ i ∉ S_clean :=
  Finset.mem_compl

/-- The cardinalities of $S_{\mathrm{clean}}$ and $S_{\mathrm{adv}}$ sum to $m$. -/
theorem card_clean_add_card_advRows (S_clean : Finset (Fin m)) :
    S_clean.card + (advRows S_clean).card = m := by
  simp [advRows_def, Fintype.card_fin]

/-- If at most an $\alpha$-fraction of the $m$ rows belong to $S_{\mathrm{adv}}$, then at least
$(1 - \alpha)m$ rows belong to $S_{\mathrm{clean}}$. -/
theorem one_sub_alpha_mul_le_card_clean {S_clean : Finset (Fin m)} {α : ℝ}
    (hadv : ((advRows S_clean).card : ℝ) ≤ α * (m : ℝ)) :
    (1 - α) * (m : ℝ) ≤ (S_clean.card : ℝ) := by
  have hsum : (S_clean.card : ℝ) + ((advRows S_clean).card : ℝ) = (m : ℝ) := by
    exact_mod_cast card_clean_add_card_advRows S_clean
  linarith

/-- The maximum Euclidean row norm $\max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$ over the clean
row set $S_{\mathrm{clean}}$ (defaulting to $0$ if $S_{\mathrm{clean}}$ is empty). -/
noncomputable def maxCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ)
    (S_clean : Finset (Fin m)) : ℝ :=
  if h : S_clean.Nonempty then S_clean.sup' h (rowNorm B) else 0

lemma maxCleanRowNorm_def (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) :
    maxCleanRowNorm B S_clean =
      if h : S_clean.Nonempty then S_clean.sup' h (rowNorm B) else 0 := by rfl

lemma maxCleanRowNorm_eq_sup' (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    (h : S_clean.Nonempty) :
    maxCleanRowNorm B S_clean = S_clean.sup' h (rowNorm B) := by
  simp [maxCleanRowNorm_def, h]

theorem rowNorm_le_maxCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S_clean) :
    rowNorm B i ≤ maxCleanRowNorm B S_clean := by
  have h : S_clean.Nonempty := ⟨i, hi⟩
  rw [maxCleanRowNorm_eq_sup' B h]
  exact Finset.le_sup' (rowNorm B) hi

theorem maxCleanRowNorm_le_iff (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    (h : S_clean.Nonempty) {c : ℝ} :
    maxCleanRowNorm B S_clean ≤ c ↔ ∀ i ∈ S_clean, rowNorm B i ≤ c := by
  rw [maxCleanRowNorm_eq_sup' B h, Finset.sup'_le_iff]

theorem exists_mem_rowNorm_eq_maxCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ)
    {S_clean : Finset (Fin m)} (h : S_clean.Nonempty) :
    ∃ i ∈ S_clean, rowNorm B i = maxCleanRowNorm B S_clean := by
  rw [maxCleanRowNorm_eq_sup' B h]
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_sup' h (rowNorm B)
  exact ⟨i, hi, hEq.symm⟩

@[simp]
theorem maxCleanRowNorm_nonneg (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) :
    0 ≤ maxCleanRowNorm B S_clean := by
  by_cases h : S_clean.Nonempty
  · obtain ⟨i, hi⟩ := h
    exact (rowNorm_nonneg B i).trans (rowNorm_le_maxCleanRowNorm B hi)
  · simp [maxCleanRowNorm_def, h]

/-- The minimum Euclidean row norm $\min_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$ over the clean
row set $S_{\mathrm{clean}}$ (defaulting to $0$ if $S_{\mathrm{clean}}$ is empty). -/
noncomputable def minCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ)
    (S_clean : Finset (Fin m)) : ℝ :=
  if h : S_clean.Nonempty then S_clean.inf' h (rowNorm B) else 0

lemma minCleanRowNorm_def (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) :
    minCleanRowNorm B S_clean =
      if h : S_clean.Nonempty then S_clean.inf' h (rowNorm B) else 0 := by rfl

lemma minCleanRowNorm_eq_inf' (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    (h : S_clean.Nonempty) :
    minCleanRowNorm B S_clean = S_clean.inf' h (rowNorm B) := by
  simp [minCleanRowNorm_def, h]

theorem minCleanRowNorm_le_rowNorm (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S_clean) :
    minCleanRowNorm B S_clean ≤ rowNorm B i := by
  have h : S_clean.Nonempty := ⟨i, hi⟩
  rw [minCleanRowNorm_eq_inf' B h]
  exact Finset.inf'_le (rowNorm B) hi

theorem le_minCleanRowNorm_iff (B : Matrix (Fin m) (Fin n) ℝ) {S_clean : Finset (Fin m)}
    (h : S_clean.Nonempty) {c : ℝ} :
    c ≤ minCleanRowNorm B S_clean ↔ ∀ i ∈ S_clean, c ≤ rowNorm B i := by
  rw [minCleanRowNorm_eq_inf' B h, Finset.le_inf'_iff]

theorem exists_mem_rowNorm_eq_minCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ)
    {S_clean : Finset (Fin m)} (h : S_clean.Nonempty) :
    ∃ i ∈ S_clean, rowNorm B i = minCleanRowNorm B S_clean := by
  rw [minCleanRowNorm_eq_inf' B h]
  obtain ⟨i, hi, hEq⟩ := Finset.exists_mem_eq_inf' h (rowNorm B)
  exact ⟨i, hi, hEq.symm⟩

@[simp]
theorem minCleanRowNorm_nonneg (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) :
    0 ≤ minCleanRowNorm B S_clean := by
  by_cases h : S_clean.Nonempty
  · rw [le_minCleanRowNorm_iff B h]
    intro i _
    exact rowNorm_nonneg B i
  · simp [minCleanRowNorm_def, h]

theorem minCleanRowNorm_le_maxCleanRowNorm (B : Matrix (Fin m) (Fin n) ℝ)
    {S_clean : Finset (Fin m)} (h : S_clean.Nonempty) :
    minCleanRowNorm B S_clean ≤ maxCleanRowNorm B S_clean := by
  obtain ⟨i, hi⟩ := h
  exact (minCleanRowNorm_le_rowNorm B hi).trans (rowNorm_le_maxCleanRowNorm B hi)

/-- The normalized outlier norm gap
$\gamma = \Delta / \max_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2$. -/
noncomputable def normGap (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m))
    (Δ : ℝ) : ℝ :=
  Δ / maxCleanRowNorm B S_clean

lemma normGap_def (B : Matrix (Fin m) (Fin n) ℝ) (S_clean : Finset (Fin m)) (Δ : ℝ) :
    normGap B S_clean Δ = Δ / maxCleanRowNorm B S_clean := by rfl

theorem normGap_mul_maxCleanRowNorm {B : Matrix (Fin m) (Fin n) ℝ}
    {S_clean : Finset (Fin m)} (Δ : ℝ) (hmax : 0 < maxCleanRowNorm B S_clean) :
    normGap B S_clean Δ * maxCleanRowNorm B S_clean = Δ :=
  div_mul_cancel₀ Δ hmax.ne'

end CleanAdversarial

/-! ### 3. Johnson–Lindenstrauss matrix sketching -/

section Sketching

variable {m n s : ℕ}

/-- The sketched data matrix $S = A \Psi \in \mathbb{R}^{m \times s}$ formed by right-multiplying
$A \in \mathbb{R}^{m \times n}$ by a projection matrix $\Psi \in \mathbb{R}^{n \times s}$. -/
def sketchMatrix (A : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ) :
    Matrix (Fin m) (Fin s) ℝ :=
  A * Ψ

lemma sketchMatrix_def (A : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ) :
    sketchMatrix A Ψ = A * Ψ := by rfl

@[simp, grind =]
lemma sketchMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (i : Fin m) (l : Fin s) :
    sketchMatrix A Ψ i l = ∑ j : Fin n, A i j * Ψ j l :=
  Matrix.mul_apply

@[simp]
lemma sketchMatrix_add_left (B N : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ) :
    sketchMatrix (B + N) Ψ = sketchMatrix B Ψ + sketchMatrix N Ψ :=
  Matrix.add_mul B N Ψ

/-- The vector of projected row norms $r_i = \|(A\Psi)_{i,:}\|_2$ for $i \in [m]$. -/
noncomputable def projectedRowNorms (A : Matrix (Fin m) (Fin n) ℝ)
    (Ψ : Matrix (Fin n) (Fin s) ℝ) : Fin m → ℝ :=
  fun i ↦ rowNorm (sketchMatrix A Ψ) i

lemma projectedRowNorms_def (A : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ) :
    projectedRowNorms A Ψ = fun i ↦ rowNorm (sketchMatrix A Ψ) i := by rfl

@[simp, grind =]
lemma projectedRowNorms_apply (A : Matrix (Fin m) (Fin n) ℝ) (Ψ : Matrix (Fin n) (Fin s) ℝ)
    (i : Fin m) :
    projectedRowNorms A Ψ i = rowNorm (sketchMatrix A Ψ) i := by rfl

/-- The $n \times s$ scaled Gaussian Johnson–Lindenstrauss projection matrix
$\Psi_{j,l} = \frac{1}{\sqrt{s}} G_{l,j}$ associated to a standard Gaussian array
$G : \mathrm{Fin}\;s \to \mathrm{Fin}\;n \to \mathbb{R}$ sampled under
`ProbabilityTheory.jlGaussianMatrixMeasure s n`. -/
noncomputable def gaussianJLMatrix (G : Fin s → Fin n → ℝ) : Matrix (Fin n) (Fin s) ℝ :=
  Matrix.of fun j l ↦ (1 / √(s : ℝ)) * G l j

lemma gaussianJLMatrix_def (G : Fin s → Fin n → ℝ) :
    gaussianJLMatrix G = Matrix.of fun j l ↦ (1 / √(s : ℝ)) * G l j := by rfl

@[simp, grind =]
lemma gaussianJLMatrix_apply (G : Fin s → Fin n → ℝ) (j : Fin n) (l : Fin s) :
    gaussianJLMatrix G j l = (1 / √(s : ℝ)) * G l j := by rfl

/-- Right-multiplying $A \in \mathbb{R}^{m \times n}$ by `gaussianJLMatrix G` applies the canonical
`ProbabilityTheory.gaussianProjectionLinearMap G` to every row $A_{i,:}$. -/
@[simp]
theorem rowVec_sketchMatrix_gaussianJLMatrix (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Fin s → Fin n → ℝ) (i : Fin m) :
    rowVec (sketchMatrix A (gaussianJLMatrix G)) i =
      ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i) := by
  ext l
  simp only [rowVec_apply, sketchMatrix_apply, gaussianJLMatrix_apply,
    ProbabilityTheory.gaussianProjectionLinearMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The $i$-th projected row norm under `gaussianJLMatrix G` equals
`‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i)‖`. -/
@[simp]
theorem rowNorm_sketchMatrix_gaussianJLMatrix (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Fin s → Fin n → ℝ) (i : Fin m) :
    rowNorm (sketchMatrix A (gaussianJLMatrix G)) i =
      ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i)‖ := by
  rw [rowNorm_def, rowVec_sketchMatrix_gaussianJLMatrix]

theorem projectedRowNorms_gaussianJLMatrix_apply (A : Matrix (Fin m) (Fin n) ℝ)
    (G : Fin s → Fin n → ℝ) (i : Fin m) :
    projectedRowNorms A (gaussianJLMatrix G) i =
      ‖ProbabilityTheory.gaussianProjectionLinearMap G (rowVec A i)‖ :=
  rowNorm_sketchMatrix_gaussianJLMatrix A G i

/-- The target sketch dimension
$s = \lceil 8 \varepsilon^{-2} \log((1-\alpha)m / \delta') \rceil$ from Algorithm 1, Step 1a. -/
noncomputable def algSketchDim (m : ℕ) (α ε δ' : ℝ) : ℕ :=
  ⌈8 * (1 / ε ^ 2) * Real.log (((1 - α) * (m : ℝ)) / δ')⌉₊

lemma algSketchDim_def (m : ℕ) (α ε δ' : ℝ) :
    algSketchDim m α ε δ' =
      ⌈8 * (1 / ε ^ 2) * Real.log (((1 - α) * (m : ℝ)) / δ')⌉₊ := by rfl

end Sketching

/-! ### 4. Robust median/MAD/IQR estimators, thresholding, and low-rank reconstruction -/

section AlgorithmAndConstants

variable {m n : ℕ}

/-- The sample median estimator $\widehat{\mu}(r) = \mathrm{Median}(\{r_i\})$ from Algorithm 1,
Step 2b, defined via `ProbabilityTheory.centralSampleMedian`. -/
noncomputable def medianEst [NeZero m] (r : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian r

lemma medianEst_def [NeZero m] (r : Fin m → ℝ) :
    medianEst r = ProbabilityTheory.centralSampleMedian r := by rfl

/-- The normal-consistency scaling factor $1.4826 = 14826 / 10000$ used in the scaled MAD estimator
of Algorithm 1, Step 2b. -/
noncomputable def madScaleFactor : ℝ :=
  14826 / 10000

lemma madScaleFactor_def :
    madScaleFactor = 14826 / 10000 := by rfl

theorem madScaleFactor_pos : 0 < madScaleFactor := by
  rw [madScaleFactor_def]
  norm_num

/-- The unscaled median absolute deviation $\mathrm{Median}(\{|r_i - \widehat{\mu}(r)|\})$. -/
noncomputable def unscaledMAD [NeZero m] (r : Fin m → ℝ) : ℝ :=
  ProbabilityTheory.centralSampleMedian (fun i ↦ |r i - medianEst r|)

lemma unscaledMAD_def [NeZero m] (r : Fin m → ℝ) :
    unscaledMAD r = ProbabilityTheory.centralSampleMedian (fun i ↦ |r i - medianEst r|) := by rfl

theorem unscaledMAD_nonneg [NeZero m] (r : Fin m → ℝ) :
    0 ≤ unscaledMAD r :=
  ProbabilityTheory.centralSampleMedian_nonneg_of_forall_nonneg fun _i ↦ abs_nonneg _

/-- The scaled median absolute deviation estimator
$\widehat{\sigma}(r) = 1.4826 \cdot \mathrm{Median}(\{|r_i - \widehat{\mu}(r)|\})$ from
Algorithm 1, Step 2b. -/
noncomputable def scaledMAD [NeZero m] (r : Fin m → ℝ) : ℝ :=
  madScaleFactor * unscaledMAD r

lemma scaledMAD_def [NeZero m] (r : Fin m → ℝ) :
    scaledMAD r = madScaleFactor * unscaledMAD r := by rfl

theorem scaledMAD_nonneg [NeZero m] (r : Fin m → ℝ) :
    0 ≤ scaledMAD r :=
  mul_nonneg madScaleFactor_pos.le (unscaledMAD_nonneg r)

/-- The trimmed interquartile-range scale estimator
$\widehat{\sigma}_{\mathrm{trim}}(r) = Q_{0.75}(|r_i - \widehat{\mu}|) -
Q_{0.25}(|r_i - \widehat{\mu}|)$ from Appendix A.5 (`main.tex:1089`), expressed via canonical order
statistics `TauCeti.orderStatistic`. -/
noncomputable def iqrScaleEst [NeZero m] (r : Fin m → ℝ) : ℝ :=
  let dev : Fin m → ℝ := fun i ↦ |r i - medianEst r|
  have hm : 0 < m := NeZero.pos m
  TauCeti.orderStatistic ⟨(3 * (m - 1)) / 4, by omega⟩ dev -
    TauCeti.orderStatistic ⟨(m - 1) / 4, by omega⟩ dev

lemma iqrScaleEst_def [NeZero m] (r : Fin m → ℝ) :
    iqrScaleEst r =
      TauCeti.orderStatistic ⟨(3 * (m - 1)) / 4, by have := NeZero.pos m; omega⟩
          (fun i ↦ |r i - medianEst r|) -
        TauCeti.orderStatistic ⟨(m - 1) / 4, by have := NeZero.pos m; omega⟩
          (fun i ↦ |r i - medianEst r|) := by rfl

/-- The outlier detection threshold $\tau = \widehat{\mu} + c \cdot \widehat{\sigma}$ from
Algorithm 1, Step 2c. -/
def robustThreshold (μ_hat σ_hat c : ℝ) : ℝ :=
  μ_hat + c * σ_hat

lemma robustThreshold_def (μ_hat σ_hat c : ℝ) :
    robustThreshold μ_hat σ_hat c = μ_hat + c * σ_hat := by rfl

/-- The data-driven threshold $\tau(r, c) = \widehat{\mu}(r) + c \cdot \widehat{\sigma}(r)$
computed directly from a vector of projected row norms $r : \mathrm{Fin}\;m \to \mathbb{R}$. -/
noncomputable def sampleThreshold [NeZero m] (r : Fin m → ℝ) (c : ℝ) : ℝ :=
  robustThreshold (medianEst r) (scaledMAD r) c

lemma sampleThreshold_def [NeZero m] (r : Fin m → ℝ) (c : ℝ) :
    sampleThreshold r c = medianEst r + c * scaledMAD r := by rfl

/-- The retained inlier row set $\mathcal{S}_{\mathrm{retained}} = \{i \in [m] : r_i \le \tau\}$
from Algorithm 1, Step 2d. -/
noncomputable def retainedRows (r : Fin m → ℝ) (τ : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ r i ≤ τ

lemma retainedRows_def (r : Fin m → ℝ) (τ : ℝ) :
    retainedRows r τ = Finset.univ.filter fun i ↦ r i ≤ τ := by rfl

@[simp, grind =]
lemma mem_retainedRows {r : Fin m → ℝ} {τ : ℝ} {i : Fin m} :
    i ∈ retainedRows r τ ↔ r i ≤ τ := by
  simp [retainedRows_def]

/-- The row-filtered matrix $\widehat{A} \in \mathbb{R}^{m \times n}$ keeping rows in
$\mathcal{S}_{\mathrm{retained}}$ and zeroing out discarded rows (Algorithm 1, Steps 3a and 3c). -/
def filterRows (A : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ∈ S_ret then A i j else 0

lemma filterRows_def (A : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) :
    filterRows A S_ret = Matrix.of fun i j ↦ if i ∈ S_ret then A i j else 0 := by rfl

@[simp, grind =]
lemma filterRows_apply (A : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m))
    (i : Fin m) (j : Fin n) :
    filterRows A S_ret i j = if i ∈ S_ret then A i j else 0 := by rfl

@[simp]
lemma rowVec_filterRows_of_mem (A : Matrix (Fin m) (Fin n) ℝ) {S_ret : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S_ret) :
    rowVec (filterRows A S_ret) i = rowVec A i := by
  ext j
  simp [hi]

@[simp]
lemma rowVec_filterRows_of_notMem (A : Matrix (Fin m) (Fin n) ℝ) {S_ret : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ S_ret) :
    rowVec (filterRows A S_ret) i = 0 := by
  ext j
  simp [hi]

@[simp]
lemma rowNorm_filterRows_of_mem (A : Matrix (Fin m) (Fin n) ℝ) {S_ret : Finset (Fin m)}
    {i : Fin m} (hi : i ∈ S_ret) :
    rowNorm (filterRows A S_ret) i = rowNorm A i := by
  simp [rowNorm_def, hi]

@[simp]
lemma rowNorm_filterRows_of_notMem (A : Matrix (Fin m) (Fin n) ℝ) {S_ret : Finset (Fin m)}
    {i : Fin m} (hi : i ∉ S_ret) :
    rowNorm (filterRows A S_ret) i = 0 := by
  simp [rowNorm_def, hi]

@[simp]
lemma filterRows_add (B N : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) :
    filterRows (B + N) S_ret = filterRows B S_ret + filterRows N S_ret := by
  ext i j
  by_cases hi : i ∈ S_ret <;> simp [hi]

@[simp]
lemma filterRows_sub (A B : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) :
    filterRows (A - B) S_ret = filterRows A S_ret - filterRows B S_ret := by
  ext i j
  by_cases hi : i ∈ S_ret <;> simp [hi]

@[simp]
lemma filterRows_univ (A : Matrix (Fin m) (Fin n) ℝ) :
    filterRows A Finset.univ = A := by
  ext i j
  simp

@[simp]
lemma filterRows_empty (A : Matrix (Fin m) (Fin n) ℝ) :
    filterRows A ∅ = 0 := by
  ext i j
  simp

/-- The rank-$k$ approximation $\widetilde{B} = (\widehat{A})_k$ obtained by taking the best
rank-$k$ truncated SVD of the row-filtered matrix
$\widehat{A} = A_{\mathcal{S}_{\mathrm{retained}},:}$ (Algorithm 1, Step 3). -/
noncomputable def robustLowRankApprox (A : Matrix (Fin m) (Fin n) ℝ)
    (S_ret : Finset (Fin m)) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  (filterRows A S_ret).truncatedSVD k

lemma robustLowRankApprox_def (A : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m)) (k : ℕ) :
    robustLowRankApprox A S_ret k = (filterRows A S_ret).truncatedSVD k := by rfl

theorem rank_robustLowRankApprox_le (A : Matrix (Fin m) (Fin n) ℝ) (S_ret : Finset (Fin m))
    (k : ℕ) :
    (robustLowRankApprox A S_ret k).rank ≤ k :=
  Matrix.rank_truncatedSVD_le (filterRows A S_ret) k

/-- The Stage-B randomized SVD rank-$k$ approximation
$\widetilde{B}_{\mathrm{retained}} = Q\,(Q^\top \widehat{A})_k$ computed from an orthonormal
basis matrix $Q \in \mathbb{R}^{m \times r}$ of the sketched range $Y = \widehat{A}\Omega$
(Algorithm 1, Step 3b, `main.tex:319–321`). -/
noncomputable def algStep3bApprox {r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (A_hat : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Q * (Qᵀ * A_hat).truncatedSVD k

lemma algStep3bApprox_def {r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (A_hat : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    algStep3bApprox Q A_hat k = Q * (Qᵀ * A_hat).truncatedSVD k := by rfl

theorem rank_algStep3bApprox_le {r : ℕ} (Q : Matrix (Fin m) (Fin r) ℝ)
    (A_hat : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (algStep3bApprox Q A_hat k).rank ≤ k := by
  rw [algStep3bApprox_def]
  exact (Matrix.rank_mul_le_right Q _).trans (Matrix.rank_truncatedSVD_le (Qᵀ * A_hat) k)

/-- The combined threshold estimation error
$\epsilon_{\mathrm{est}} = |\widehat{\mu} - \mu| + c|\widehat{\sigma} - \sigma|$ from Lemma 3.2
(`main.tex:423`) and Appendix A.3 (`main.tex:1050`). -/
def estimatorError (μ_hat μ σ_hat σ c : ℝ) : ℝ :=
  |μ_hat - μ| + c * |σ_hat - σ|

lemma estimatorError_def (μ_hat μ σ_hat σ c : ℝ) :
    estimatorError μ_hat μ σ_hat σ c = |μ_hat - μ| + c * |σ_hat - σ| := by rfl

/-- The cross-term noise constant $C = 1 + \varepsilon$ from Lemma 3.1 (`main.tex:165`),
Appendix A.1 (`main.tex:990`), and Table 2 (`main.tex:1114`). -/
def crossTermConst (ε : ℝ) : ℝ :=
  1 + ε

lemma crossTermConst_def (ε : ℝ) :
    crossTermConst ε = 1 + ε := by rfl

/-- The sub-Gaussian false-positive upper bound $2 \exp(-c^2 / 2)$ on the fraction $\beta$ of
mistakenly discarded clean rows (`main.tex:504, 1064, 1121`). -/
noncomputable def falsePositiveBound (c : ℝ) : ℝ :=
  2 * Real.exp (-c ^ 2 / 2)

lemma falsePositiveBound_def (c : ℝ) :
    falsePositiveBound c = 2 * Real.exp (-c ^ 2 / 2) := by rfl

/-- The noise perturbation constant $C_1 = (1 + C)\sqrt{1 - \alpha - \beta}$ from Appendix A.2
(`main.tex:1039`) and Table 2 (`main.tex:1115`). -/
noncomputable def noisePerturbConst (ε α β : ℝ) : ℝ :=
  (1 + crossTermConst ε) * √(1 - α - β)

lemma noisePerturbConst_def (ε α β : ℝ) :
    noisePerturbConst ε α β = (1 + crossTermConst ε) * √(1 - α - β) := by rfl

/-- The missing-rows perturbation constant $C_2 = (1 + C)\sqrt{\beta}$ from Appendix A.2
(`main.tex:1039`) and Table 2 (`main.tex:1116`). -/
noncomputable def missingRowsConst (ε β : ℝ) : ℝ :=
  (1 + crossTermConst ε) * √β

lemma missingRowsConst_def (ε β : ℝ) :
    missingRowsConst ε β = (1 + crossTermConst ε) * √β := by rfl

/-- The separation-dependent error function
$\psi(\alpha, \gamma, \varepsilon) = \frac{\alpha}{\gamma} \max_i \|B_{i,:}\|_2^2$ from Table 2
(`main.tex:1117`) and Appendix A.4 (`main.tex:1076`). -/
noncomputable def separationErrorPsi (α γ maxB : ℝ) : ℝ :=
  (α / γ) * maxB ^ 2

lemma separationErrorPsi_def (α γ maxB : ℝ) :
    separationErrorPsi α γ maxB = (α / γ) * maxB ^ 2 := by rfl

/-- The additive error term
$\eta = C_1 \frac{\delta^2}{\min_{i \in S_{\mathrm{clean}}} \|B_{i,:}\|_2} +
C_2 \psi(\alpha, \gamma, \varepsilon)$ from Theorem 4.1 (`main.tex:486`), Appendix A.2
(`main.tex:1023`), and Appendix A.4 (`main.tex:1076`). -/
noncomputable def appendixErrorEta (C₁ C₂ δ minB α γ maxB : ℝ) : ℝ :=
  C₁ * (δ ^ 2 / minB) + C₂ * separationErrorPsi α γ maxB

lemma appendixErrorEta_def (C₁ C₂ δ minB α γ maxB : ℝ) :
    appendixErrorEta C₁ C₂ δ minB α γ maxB =
      C₁ * (δ ^ 2 / minB) + C₂ * separationErrorPsi α γ maxB := by rfl

end AlgorithmAndConstants

end Papers.arxiv_2504_02432
