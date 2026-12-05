module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Yiwen Guo, and Yisen Wang,
   "Identifying and Understanding Cross-Class Features in Adversarial Training",
   arXiv:2506.05032 (v1), https://arxiv.org/abs/2506.05032. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Feature Attribution Correlation Matrices, CAS, and Instance-Wise I-CAS Metrics

This module formalizes the class-wise and instance-wise cross-class feature attribution metrics
from Section 3.1, Section 5.3, and Algorithm 1 of Zeming Wei,
Yiwen Guo, and Yisen Wang, *"Identifying and Understanding Cross-Class Features in Adversarial
Training"* (`arXiv:2506.05032v1`):

1. **Linear classifier head, feature attribution vectors, and CAS (`Section 3.1`, `Appendix A`)**:
   - `Papers.arxiv_2506_05032.linearClassifier`,
     `Papers.arxiv_2506_05032.attributionVec`, and
     `Papers.arxiv_2506_05032.classMeanAttribution`: linear classifier logits $W g(x)$,
     per-sample feature attribution vectors $A_i(x) = (g(x)_j W_{i,j})_j$ in
     `EuclideanSpace ℝ (Fin n)`, and class-averaged robust attribution vectors.
   - `Papers.arxiv_2506_05032.cosineSim`,
     `Papers.arxiv_2506_05032.featureAttrCorrMatrix`, and
     `Papers.arxiv_2506_05032.cas`: cosine similarity with Cauchy–Schwarz $[-1, 1]$ bounds,
     symmetric correlation matrix $C$, and Class Attribution Similarity
     $\mathrm{CAS}(C) = \sum_{i \ne j} \max(C[i, j], 0)$.
2. **Instance-wise metric vs all-pairs baseline (`Section 5.3`)**:
   - `Papers.arxiv_2506_05032.instanceWiseCorrMatrix`,
     `Papers.arxiv_2506_05032.allPairsCorrMatrix`, and `Papers.arxiv_2506_05032.iCas`:
     instance-wise max cosine similarity matrix, all-pairs average baseline, entrywise domination,
     and $\mathrm{CAS}(\text{allPairs}) \le \mathrm{I\text{-}CAS}$.

## Main declarations

- `Papers.arxiv_2506_05032.linearClassifier`, `Papers.arxiv_2506_05032.attributionVec`,
  `Papers.arxiv_2506_05032.sum_attributionVec_eq_logit`,
  `Papers.arxiv_2506_05032.classMeanAttribution`,
  `Papers.arxiv_2506_05032.classMeanAttribution_empty`.
- `Papers.arxiv_2506_05032.cosineSim`, `Papers.arxiv_2506_05032.cosineSim_comm`,
  `Papers.arxiv_2506_05032.cosineSim_self`, `Papers.arxiv_2506_05032.abs_cosineSim_le_one`,
  `Papers.arxiv_2506_05032.cosineSim_mem_Icc`,
  `Papers.arxiv_2506_05032.cosineSim_smul_left`.
- `Papers.arxiv_2506_05032.featureAttrCorrMatrix`,
  `Papers.arxiv_2506_05032.isSymm_featureAttrCorrMatrix`,
  `Papers.arxiv_2506_05032.abs_featureAttrCorrMatrix_le_one`,
  `Papers.arxiv_2506_05032.featureAttrCorrMatrix_diag_eq_one`,
  `Papers.arxiv_2506_05032.cas`, `Papers.arxiv_2506_05032.cas_nonneg`,
  `Papers.arxiv_2506_05032.cas_le_of_entry_le`,
  `Papers.arxiv_2506_05032.cas_eq_zero_of_orthogonal`,
  `Papers.arxiv_2506_05032.cas_le_card_mul_card_sub_one`.
- `Papers.arxiv_2506_05032.instanceWiseCorrMatrix`,
  `Papers.arxiv_2506_05032.allPairsCorrMatrix`,
  `Papers.arxiv_2506_05032.abs_instanceWiseCorrMatrix_le_one`,
  `Papers.arxiv_2506_05032.allPairsCorrMatrix_le_instanceWiseCorrMatrix`,
  `Papers.arxiv_2506_05032.iCas`, `Papers.arxiv_2506_05032.iCas_nonneg`,
  `Papers.arxiv_2506_05032.cas_allPairsCorrMatrix_le_iCas`.

## Source correspondence

- Section 3.1 (`\label{measure}`, Eq. (1)–(4)) & Appendix A:
  `linearClassifier`, `attributionVec`, `sum_attributionVec_eq_logit`, `classMeanAttribution`,
  `cosineSim`, `featureAttrCorrMatrix`, `cas`.
- Section 5.3 (Instance-wise Metric Analysis): `instanceWiseCorrMatrix`, `allPairsCorrMatrix`,
  `allPairsCorrMatrix_le_instanceWiseCorrMatrix`, `iCas`, `cas_allPairsCorrMatrix_le_iCas`.

## Formalization Notes

None.
-/

@[expose] public section

open Real
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2506_05032

/-! ### Feature attribution vectors, correlation matrices, and CAS / I-CAS metrics -/

section FeatureAttributionMetrics

/-- Linear classifier logits `f(x) = W *ᵥ g(x)` for linear head `W : Matrix (Fin K) (Fin n) ℝ`
and feature extractor `g : X → Fin n → ℝ`. -/
def linearClassifier {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (x : X) : Fin K → ℝ :=
  W *ᵥ g x

/-- Definitional expansion of `linearClassifier`. -/
lemma linearClassifier_def {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (x : X) :
    linearClassifier W g x = W *ᵥ g x :=
  rfl

/-- Coordinatewise evaluation of `linearClassifier`. -/
@[simp, grind =]
lemma linearClassifier_apply {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (x : X) (i : Fin K) :
    linearClassifier W g x i = ∑ j : Fin n, W i j * g x j :=
  rfl

/-- Feature attribution vector `A_i(x) = (g(x)_1 W_{i,1}, ..., g(x)_n W_{i,n})` in
`EuclideanSpace ℝ (Fin n)`. -/
def attributionVec {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (i : Fin K) (x : X) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ g x j * W i j)

/-- Definitional expansion of `attributionVec`. -/
lemma attributionVec_def {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (i : Fin K) (x : X) :
    attributionVec W g i x = WithLp.toLp 2 (fun j ↦ g x j * W i j) :=
  rfl

/-- Coordinatewise evaluation of `attributionVec`. -/
@[simp, grind =]
lemma attributionVec_apply {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (i : Fin K) (x : X) (j : Fin n) :
    attributionVec W g i x j = g x j * W i j :=
  rfl

/-- Summing the entries of the feature attribution vector `A_i(x)` recovers the `i`-th logit
`f(x)_i`. -/
theorem sum_attributionVec_eq_logit {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (i : Fin K) (x : X) :
    ∑ j : Fin n, attributionVec W g i x j = linearClassifier W g x i := by
  simp [mul_comm]

/-- Class-wise average feature attribution vector `A^y` computed over adversarial examples
`adv y x` for `x ∈ D y`. Returns `0` when `D y = ∅`. -/
noncomputable def classMeanAttribution {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (D : Fin K → Finset X) (adv : Fin K → X → X) (i : Fin K) :
    EuclideanSpace ℝ (Fin n) :=
  ((D i).card : ℝ)⁻¹ • ∑ x ∈ D i, attributionVec W g i (adv i x)

/-- Definitional expansion of `classMeanAttribution`. -/
lemma classMeanAttribution_def {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (D : Fin K → Finset X) (adv : Fin K → X → X) (i : Fin K) :
    classMeanAttribution W g D adv i =
      ((D i).card : ℝ)⁻¹ • ∑ x ∈ D i, attributionVec W g i (adv i x) :=
  rfl

/-- On an empty class dataset `D i = ∅`, `classMeanAttribution` evaluates to `0`. -/
@[simp]
lemma classMeanAttribution_empty {X : Type*} {K n : ℕ} (W : Matrix (Fin K) (Fin n) ℝ)
    (g : X → Fin n → ℝ) (D : Fin K → Finset X) (adv : Fin K → X → X) {i : Fin K}
    (hD : D i = ∅) :
    classMeanAttribution W g D adv i = 0 := by
  simp [classMeanAttribution_def, hD]

/-- Cosine similarity `⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)` in a real inner product space, evaluating cleanly to
`0` when either vector is `0`. -/
noncomputable def cosineSim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) : ℝ :=
  ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖)

/-- Definitional expansion of `cosineSim`. -/
lemma cosineSim_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosineSim u v = ⟪u, v⟫_ℝ / (‖u‖ * ‖v‖) :=
  rfl

/-- Symmetry of cosine similarity. -/
theorem cosineSim_comm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosineSim u v = cosineSim v u := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm, mul_comm]

/-- Cosine similarity vanishes when the left vector is zero. -/
@[simp]
lemma cosineSim_zero_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    cosineSim (0 : E) v = 0 := by
  simp [cosineSim_def]

/-- Cosine similarity vanishes when the right vector is zero. -/
@[simp]
lemma cosineSim_zero_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E) :
    cosineSim u (0 : E) = 0 := by
  simp [cosineSim_def]

/-- Cosine similarity of a nonzero vector with itself equals `1`. -/
theorem cosineSim_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E}
    (hu : u ≠ 0) :
    cosineSim u u = 1 := by
  rw [cosineSim_def, real_inner_self_eq_norm_mul_norm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hu))

/-- Cauchy–Schwarz bound `|cosineSim u v| ≤ 1`. -/
theorem abs_cosineSim_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) :
    |cosineSim u v| ≤ 1 := by
  rw [cosineSim_def]
  by_cases h : ‖u‖ * ‖v‖ = 0
  · simp [h]
  · rw [abs_div, abs_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v)),
      div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h))]
    exact abs_real_inner_le_norm u v

/-- Cosine similarity lies in `Set.Icc (-1) 1`. -/
theorem cosineSim_mem_Icc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    cosineSim u v ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_cosineSim_le_one u v)

/-- Positive scalar homogeneity of cosine similarity in the left argument. -/
theorem cosineSim_smul_left {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (u v : E) :
    cosineSim (c • u) v = cosineSim u v := by
  rw [cosineSim_def, cosineSim_def, real_inner_smul_left, norm_smul, Real.norm_of_nonneg hc.le,
    mul_assoc]
  exact mul_div_mul_left _ _ hc.ne'

/-- Feature attribution correlation matrix `C[i, j] = cosineSim (A i) (A j)`. -/
noncomputable def featureAttrCorrMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (A : Fin K → E) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦ cosineSim (A i) (A j)

/-- Definitional expansion of `featureAttrCorrMatrix`. -/
lemma featureAttrCorrMatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (A : Fin K → E) :
    featureAttrCorrMatrix A = Matrix.of fun i j ↦ cosineSim (A i) (A j) :=
  rfl

/-- Entrywise evaluation of `featureAttrCorrMatrix`. -/
@[simp, grind =]
lemma featureAttrCorrMatrix_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (A : Fin K → E) (i j : Fin K) :
    featureAttrCorrMatrix A i j = cosineSim (A i) (A j) :=
  rfl

/-- `featureAttrCorrMatrix A` is symmetric. -/
theorem isSymm_featureAttrCorrMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (A : Fin K → E) :
    (featureAttrCorrMatrix A).IsSymm := by
  ext i j
  simp [cosineSim_comm]

/-- Every entry of `featureAttrCorrMatrix A` has absolute value at most `1`. -/
theorem abs_featureAttrCorrMatrix_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (A : Fin K → E) (i j : Fin K) :
    |featureAttrCorrMatrix A i j| ≤ 1 :=
  abs_cosineSim_le_one (A i) (A j)

/-- Diagonal entries of `featureAttrCorrMatrix A` equal `1` whenever `A i ≠ 0`. -/
theorem featureAttrCorrMatrix_diag_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (A : Fin K → E) {i : Fin K} (hi : A i ≠ 0) :
    featureAttrCorrMatrix A i i = 1 :=
  cosineSim_self hi

/-- Class Attribution Similarity (CAS) metric `CAS(C) = ∑_{i ≠ j} max (C[i, j]) 0`. -/
def cas {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, max (C i j) 0

/-- Definitional expansion of `cas`. -/
lemma cas_def {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) :
    cas C = ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i, max (C i j) 0 :=
  rfl

/-- `cas C` is always nonnegative. -/
theorem cas_nonneg {K : ℕ} (C : Matrix (Fin K) (Fin K) ℝ) : 0 ≤ cas C :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0

/-- Monotonicity of `cas` with respect to entrywise off-diagonal domination. -/
theorem cas_le_of_entry_le {K : ℕ} {C₁ C₂ : Matrix (Fin K) (Fin K) ℝ}
    (hC : ∀ i j : Fin K, i ≠ j → C₁ i j ≤ C₂ i j) :
    cas C₁ ≤ cas C₂ := by
  rw [cas_def, cas_def]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  exact max_le_max_right 0 (hC i j hne)

/-- If distinct class attribution vectors are pairwise orthogonal, then `CAS = 0`. -/
theorem cas_eq_zero_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (A : Fin K → E) (hperp : ∀ i j : Fin K, i ≠ j → ⟪A i, A j⟫_ℝ = 0) :
    cas (featureAttrCorrMatrix A) = 0 := by
  rw [cas_def]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  simp [cosineSim_def, hperp i j hne]

/-- For any `featureAttrCorrMatrix A` on `K` classes, `CAS ≤ K * (K - 1)`. -/
theorem cas_le_card_mul_card_sub_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (A : Fin K → E) :
    cas (featureAttrCorrMatrix A) ≤ (K : ℝ) * ((K : ℝ) - 1) := by
  cases K with
  | zero => simp [cas_def]
  | succ K' =>
      rw [cas_def]
      have hterm : ∀ i : Fin (K' + 1),
          (∑ j ∈ Finset.univ.erase i, max (featureAttrCorrMatrix A i j) 0) ≤ (K' : ℝ) := by
        intro i
        have hle1 : ∀ j ∈ Finset.univ.erase i, max (featureAttrCorrMatrix A i j) 0 ≤ (1 : ℝ) :=
          fun j _ ↦ max_le (abs_le.mp (abs_featureAttrCorrMatrix_le_one A i j)).2 zero_le_one
        calc
          ∑ j ∈ Finset.univ.erase i, max (featureAttrCorrMatrix A i j) 0 ≤
              ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) := Finset.sum_le_sum hle1
          _ = (K' : ℝ) := by simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
      calc
        ∑ i : Fin (K' + 1), ∑ j ∈ Finset.univ.erase i, max (featureAttrCorrMatrix A i j) 0 ≤
            ∑ _i : Fin (K' + 1), (K' : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = ((K' + 1 : ℕ) : ℝ) * ((K' + 1 : ℕ) - 1) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
            push_cast
            ring

/-- Instance-wise feature attribution correlation matrix: entry `(i, j)` averages over `x ∈ D i`
the maximum cosine similarity `max_{x' ∈ D j} cosineSim (attr i x) (attr j x')`. Evaluates to `0`
if `D i = ∅` or `D j = ∅`. -/
noncomputable def instanceWiseCorrMatrix {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    if h : (D j).Nonempty then
      ((D i).card : ℝ)⁻¹ * ∑ x ∈ D i, (D j).sup' h fun x' ↦ cosineSim (attr i x) (attr j x')
    else 0

/-- Definitional expansion of `instanceWiseCorrMatrix`. -/
lemma instanceWiseCorrMatrix_def {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) :
    instanceWiseCorrMatrix D attr = Matrix.of fun i j ↦
      if h : (D j).Nonempty then
        ((D i).card : ℝ)⁻¹ * ∑ x ∈ D i, (D j).sup' h fun x' ↦ cosineSim (attr i x) (attr j x')
      else 0 :=
  rfl

/-- Evaluation of `instanceWiseCorrMatrix D attr` when `D j` is nonempty. -/
theorem instanceWiseCorrMatrix_apply_nonempty {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) (i : Fin K)
    {j : Fin K} (hj : (D j).Nonempty) :
    instanceWiseCorrMatrix D attr i j =
      ((D i).card : ℝ)⁻¹ * ∑ x ∈ D i, (D j).sup' hj fun x' ↦ cosineSim (attr i x) (attr j x') := by
  simp [instanceWiseCorrMatrix_def, hj]

/-- All-pairs average cosine similarity matrix baseline on `D i × D j`. -/
noncomputable def allPairsCorrMatrix {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun i j ↦
    ((D i).card : ℝ)⁻¹ * ((D j).card : ℝ)⁻¹ *
      ∑ x ∈ D i, ∑ x' ∈ D j, cosineSim (attr i x) (attr j x')

/-- Definitional expansion of `allPairsCorrMatrix`. -/
lemma allPairsCorrMatrix_def {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) :
    allPairsCorrMatrix D attr = Matrix.of fun i j ↦
      ((D i).card : ℝ)⁻¹ * ((D j).card : ℝ)⁻¹ *
        ∑ x ∈ D i, ∑ x' ∈ D j, cosineSim (attr i x) (attr j x') :=
  rfl

/-- Entrywise evaluation of `allPairsCorrMatrix`. -/
@[simp, grind =]
lemma allPairsCorrMatrix_apply {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E) (i j : Fin K) :
    allPairsCorrMatrix D attr i j =
      ((D i).card : ℝ)⁻¹ * ((D j).card : ℝ)⁻¹ *
        ∑ x ∈ D i, ∑ x' ∈ D j, cosineSim (attr i x) (attr j x') :=
  rfl

/-- Every entry of `instanceWiseCorrMatrix D attr` has absolute value at most `1`. -/
theorem abs_instanceWiseCorrMatrix_le_one {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E)
    (i j : Fin K) :
    |instanceWiseCorrMatrix D attr i j| ≤ 1 := by
  by_cases hj : (D j).Nonempty
  · rw [instanceWiseCorrMatrix_apply_nonempty D attr i hj]
    by_cases hi : (D i).Nonempty
    · have hcard : (0 : ℝ) < (D i).card := Nat.cast_pos.mpr hi.card_pos
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc
        ((D i).card : ℝ)⁻¹ * |∑ x ∈ D i, (D j).sup' hj fun x' ↦ cosineSim (attr i x) (attr j x')|
          ≤ ((D i).card : ℝ)⁻¹ *
              ∑ x ∈ D i, |(D j).sup' hj fun x' ↦ cosineSim (attr i x) (attr j x')| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ((D i).card : ℝ)⁻¹ * ∑ _x ∈ D i, (1 : ℝ) := by
            gcongr with x _
            have hle : ∀ x' ∈ D j, cosineSim (attr i x) (attr j x') ≤ 1 :=
              fun x' _ ↦ (cosineSim_mem_Icc _ _).2
            obtain ⟨x₀, hx₀⟩ := id hj
            have hge : (-1 : ℝ) ≤ (D j).sup' hj fun x' ↦ cosineSim (attr i x) (attr j x') :=
              (cosineSim_mem_Icc (attr i x) (attr j x₀)).1.trans
                (Finset.le_sup' (fun x' ↦ cosineSim (attr i x) (attr j x')) hx₀)
            exact abs_le.mpr ⟨hge, Finset.sup'_le hj _ hle⟩
        _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']
    · rw [Finset.not_nonempty_iff_eq_empty.mp hi]
      simp
  · simp [instanceWiseCorrMatrix_def, hj]

/-- On nonempty class datasets `D j`, the instance-wise maximum similarity matrix dominates the
all-pairs average baseline entrywise. -/
theorem allPairsCorrMatrix_le_instanceWiseCorrMatrix {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E)
    (i j : Fin K) (hj : (D j).Nonempty) :
    allPairsCorrMatrix D attr i j ≤ instanceWiseCorrMatrix D attr i j := by
  rw [allPairsCorrMatrix_apply, instanceWiseCorrMatrix_apply_nonempty D attr i hj, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  have hcard : (0 : ℝ) < (D j).card := Nat.cast_pos.mpr hj.card_pos
  have hsum : ∑ x' ∈ D j, cosineSim (attr i x) (attr j x') ≤
      ((D j).card : ℝ) * (D j).sup' hj fun x' ↦ cosineSim (attr i x) (attr j x') := by
    calc
      ∑ x' ∈ D j, cosineSim (attr i x) (attr j x') ≤
          ∑ _x' ∈ D j, (D j).sup' hj fun y ↦ cosineSim (attr i x) (attr j y) :=
        Finset.sum_le_sum fun x' hx' ↦
          Finset.le_sup' (fun y ↦ cosineSim (attr i x) (attr j y)) hx'
      _ = ((D j).card : ℝ) * (D j).sup' hj fun y ↦ cosineSim (attr i x) (attr j y) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  calc
    ((D j).card : ℝ)⁻¹ * ∑ x' ∈ D j, cosineSim (attr i x) (attr j x') ≤
        ((D j).card : ℝ)⁻¹ *
          (((D j).card : ℝ) * (D j).sup' hj fun y ↦ cosineSim (attr i x) (attr j y)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (D j).sup' hj fun y ↦ cosineSim (attr i x) (attr j y) := by
      rw [← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

/-- Instance-wise Class Attribution Similarity (`I-CAS`), equal to `cas` evaluated on
`instanceWiseCorrMatrix D attr`. -/
noncomputable def iCas {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (D : Fin K → Finset X) (attr : Fin K → X → E) : ℝ :=
  cas (instanceWiseCorrMatrix D attr)

/-- Definitional expansion of `iCas`. -/
lemma iCas_def {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (D : Fin K → Finset X) (attr : Fin K → X → E) :
    iCas D attr = cas (instanceWiseCorrMatrix D attr) :=
  rfl

/-- `iCas D attr` is always nonnegative. -/
theorem iCas_nonneg {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : ℕ}
    (D : Fin K → Finset X) (attr : Fin K → X → E) :
    0 ≤ iCas D attr :=
  cas_nonneg _

/-- Whenever every class dataset `D j` is nonempty, `iCas D attr` dominates the CAS of the
all-pairs baseline `allPairsCorrMatrix D attr`. -/
theorem cas_allPairsCorrMatrix_le_iCas {X E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ℕ} (D : Fin K → Finset X) (attr : Fin K → X → E)
    (hD : ∀ j : Fin K, (D j).Nonempty) :
    cas (allPairsCorrMatrix D attr) ≤ iCas D attr := by
  rw [iCas_def]
  exact cas_le_of_entry_le fun i j _ ↦
    allPairsCorrMatrix_le_instanceWiseCorrMatrix D attr i j (hD j)

end FeatureAttributionMetrics

end Papers.arxiv_2506_05032
