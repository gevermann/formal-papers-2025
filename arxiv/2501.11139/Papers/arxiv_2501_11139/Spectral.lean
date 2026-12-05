module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dian Jin, Yuqian Zhang, Qiaosheng Zhang,
   "Community Detection for Contextual-LSBM: Theoretical Limitations of Misclassification Rate
   and Efficient Algorithms", arXiv:2501.11139 (v3), https://arxiv.org/abs/2501.11139. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_11139.Defs
public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.Statistics.Clustering.KMeans

import PaperLib.Analysis.Matrix.CompactSVD
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Spectral Community Detection for Contextual-LSBM

Section 3.3 (`def:S`, `eqn:exp_s`, `alg:sp`, `def:spec_esti`, `lem:spec`) and Appendix C
(`lem:rank`) of Jin, Zhang, and Zhang (`arXiv:2501.11139v3`, `main.tex:449-528, 1039-1054`).
-/

public section
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix
namespace Papers.arxiv_2501_11139

/-! ### 1. Aggregated Latent Factor Matrix, Population Matrices, and Measures -/
section AggregatedAndMeasures
variable {K L d n : ℕ}

/-- Attribute Gram matrix `X^T X` with `(i, j)` entry `⟪X i, X j⟫`. -/
noncomputable def attrGramMatrix (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ ⟪X i, X j⟫
theorem attrGramMatrix_def :
    attrGramMatrix (d := d) (n := n) = fun X ↦ Matrix.of fun i j ↦ ⟪X i, X j⟫ := by rfl
@[simp] theorem attrGramMatrix_apply (X : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    attrGramMatrix X i j = ⟪X i, X j⟫ := by rfl
theorem isHermitian_attrGramMatrix (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (attrGramMatrix X).IsHermitian := by ext i j; simp [real_inner_comm]
/-- Aggregated latent factor matrix `∑_{l=1}^L w_l A_l + n⁻¹ X^T X`. -/
noncomputable def spectralAggMatrix (w : Fin L → ℝ) (A : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ)
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℝ :=
  (∑ l : Fin L, w l • A l.succ) + (n : ℝ)⁻¹ • attrGramMatrix X
theorem spectralAggMatrix_def : spectralAggMatrix (L := L) (d := d) (n := n) =
    fun w A X ↦ (∑ l : Fin L, w l • A l.succ) + (n : ℝ)⁻¹ • attrGramMatrix X := by rfl
@[simp] theorem spectralAggMatrix_apply (w : Fin L → ℝ) (A : Fin (L + 1) →
    Matrix (Fin n) (Fin n) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) (i j : Fin n) :
    spectralAggMatrix w A X i j = (∑ l : Fin L, w l * A l.succ i j) +
      (n : ℝ)⁻¹ * ⟪X i, X j⟫ := by simp [spectralAggMatrix_def, Matrix.sum_apply]
theorem isHermitian_spectralAggMatrix (w : Fin L → ℝ) {A : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ l : Fin L, (A l.succ).IsSymm) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    (spectralAggMatrix w A X).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, spectralAggMatrix_apply,
    real_inner_comm]; exact congrArg (· + _) (Finset.sum_congr rfl fun l _ ↦
    congrArg (w l * ·) (congrFun (congrFun (hA l).eq i) j))
@[fun_prop] theorem measurable_spectralAggMatrix (L d n : ℕ) : Measurable (fun p : (Fin L → ℝ) ×
    (Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      spectralAggMatrix p.1 p.2.1 p.2.2) := by
  rw [Matrix.measurable_iff]; intro i j; simp_rw [spectralAggMatrix_apply]
  exact (Finset.measurable_sum _ fun l _ ↦ by fun_prop).add (by fun_prop)
/-- Community assignment matrix `Z(σ) ∈ ℝ^{n × K}` with indicator columns. -/
def assignmentMatrix (σ : Fin n → Fin K) : Matrix (Fin n) (Fin K) ℝ :=
  Matrix.of fun i k ↦ if σ i = k then 1 else 0
theorem assignmentMatrix_def : assignmentMatrix (K := K) (n := n) =
    fun σ ↦ Matrix.of fun i k ↦ if σ i = k then 1 else 0 := by rfl
@[simp] theorem assignmentMatrix_apply (σ : Fin n → Fin K) (i : Fin n) (k : Fin K) :
    assignmentMatrix σ i k = if σ i = k then 1 else 0 := by rfl
@[simp] theorem mul_mul_transpose_assignmentMatrix_apply (σ : Fin n → Fin K)
    (B : Matrix (Fin K) (Fin K) ℝ) (i j : Fin n) : (assignmentMatrix σ * B *
      (assignmentMatrix σ)ᵀ) i j = B (σ i) (σ j) := by simp [Matrix.mul_apply]
/-- Hollowing operator setting diagonal entries of a square matrix to `0`. -/
def hollowMatrix (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i ≠ j then M i j else 0
theorem hollowMatrix_def :
    hollowMatrix (n := n) = fun M ↦ Matrix.of fun i j ↦ if i ≠ j then M i j else 0 := by rfl
@[simp] theorem hollowMatrix_apply (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    hollowMatrix M i j = if i ≠ j then M i j else 0 := by rfl
/-- Scaled block matrix `(2L)⁻¹ ∑_{l=1}^L P(·,·,l)`. -/
noncomputable def expectedBlockMatrix (P : Fin K → Fin K → Fin (L + 1) → ℝ) : Matrix (Fin K)
    (Fin K) ℝ := Matrix.of fun k₁ k₂ ↦ (2 * (L : ℝ))⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ
theorem expectedBlockMatrix_def : expectedBlockMatrix (K := K) (L := L) = fun P ↦
    Matrix.of fun k₁ k₂ ↦ (2 * (L : ℝ))⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ := by rfl
@[simp] theorem expectedBlockMatrix_apply (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) :
    expectedBlockMatrix P k₁ k₂ = (2 * (L : ℝ))⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ := by rfl
/-- Exact expected edge-weight block matrix `2⁻¹ ∑_{l=1}^L P(·,·,l)`. -/
noncomputable def trueEdgeBlockMatrix (P : Fin K → Fin K → Fin (L + 1) → ℝ) : Matrix (Fin K)
    (Fin K) ℝ := Matrix.of fun k₁ k₂ ↦ (2 : ℝ)⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ
theorem trueEdgeBlockMatrix_def : trueEdgeBlockMatrix (K := K) (L := L) = fun P ↦
    Matrix.of fun k₁ k₂ ↦ (2 : ℝ)⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ := by rfl
@[simp] theorem trueEdgeBlockMatrix_apply (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) :
    trueEdgeBlockMatrix P k₁ k₂ = (2 : ℝ)⁻¹ * ∑ l : Fin L, P k₁ k₂ l.succ := by rfl
theorem isSymm_expectedBlockMatrix {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) : (expectedBlockMatrix P).IsSymm := by
  rw [isValidEdgeProb_iff] at hP; ext k₁ k₂
  exact congrArg ((2 * (L : ℝ))⁻¹ * ·) (Finset.sum_congr rfl fun l _ ↦ hP.2.2 k₂ k₁ l.succ)
/-- Low-rank signal matrix `Z (expectedBlockMatrix P + n⁻¹ μ^T μ) Z^T`. -/
noncomputable def signalMatrix (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ
    (Fin d)) (n : ℕ) (σ : Fin n → Fin K) : Matrix (Fin n) (Fin n) ℝ := assignmentMatrix σ *
  (expectedBlockMatrix P + (n : ℝ)⁻¹ • attrGramMatrix μ) * (assignmentMatrix σ)ᵀ
theorem signalMatrix_def (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ
    (Fin d)) (n : ℕ) (σ : Fin n → Fin K) : signalMatrix P μ n σ = assignmentMatrix σ *
  (expectedBlockMatrix P + (n : ℝ)⁻¹ • attrGramMatrix μ) * (assignmentMatrix σ)ᵀ := by rfl
theorem rank_signalMatrix_le (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ
    (Fin d)) (n : ℕ) (σ : Fin n → Fin K) : (signalMatrix P μ n σ).rank ≤ K :=
  signalMatrix_def P μ n σ ▸ (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_mul_le_right _ _).trans (by
      simpa using (expectedBlockMatrix P + (n : ℝ)⁻¹ • attrGramMatrix μ).rank_le_card_width))
/-- Independent `Unif([0, 1])` weight measure on `Fin L → ℝ`. -/
noncomputable def weightMeasure (L : ℕ) : Measure (Fin L → ℝ) :=
  Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1)
theorem weightMeasure_def (L : ℕ) :
    weightMeasure L = Measure.pi fun _ ↦ volume.restrict (Icc (0 : ℝ) 1) := by rfl
private instance instIsProbabilityMeasureUnitIcc : IsProbabilityMeasure (volume.restrict
    (Icc (0 : ℝ) 1)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num⟩
instance instIsProbabilityMeasureWeightMeasure (L : ℕ) :
    IsProbabilityMeasure (weightMeasure L) := weightMeasure_def L ▸ inferInstance
/-- Joint probability measure `(weightMeasure L).prod (clsbmMeasure hP α μ)`. -/
noncomputable def spectralJointMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    Measure ((Fin L → ℝ) × CLSBMSpace L d n K) := (weightMeasure L).prod (clsbmMeasure hP α μ)
theorem spectralJointMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    spectralJointMeasure (n := n) hP α μ = (weightMeasure L).prod (clsbmMeasure hP α μ) := by rfl
theorem isProbabilityMeasure_spectralJointMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ
    (Fin d)) : IsProbabilityMeasure (spectralJointMeasure (n := n) hP α μ) := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  exact spectralJointMeasure_def hP α μ ▸ inferInstance
/-- Conditional joint law of `(w, (e, X))` given community assignment `σ : Fin n → Fin K`. -/
noncomputable def spectralCondMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) :
    Measure ((Fin L → ℝ) × (UpperPair n → Fin (L + 1)) × (Fin n → EuclideanSpace ℝ (Fin d))) :=
  (weightMeasure L).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ))
theorem spectralCondMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) : spectralCondMeasure hP μ σ =
      (weightMeasure L).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ)) := by rfl
instance instIsProbabilityMeasureSpectralCond {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) :
    IsProbabilityMeasure (spectralCondMeasure hP μ σ) := spectralCondMeasure_def hP μ σ ▸
  inferInstance
end AggregatedAndMeasures

/-! ### 2. Conditional Expectation of `S` and Discrepancies -/
section ExpectationAndDiscrepancy
variable {K L d n : ℕ}

theorem integrable_weightMeasure_eval (L : ℕ) (l : Fin L) :
    Integrable (fun w : Fin L → ℝ ↦ w l) (weightMeasure L) := weightMeasure_def L ▸
  integrable_eval (Integrable.of_mem_Icc 0 1 measurable_id.aemeasurable
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with _ h; exact h))
theorem integral_weightMeasure_eval (L : ℕ) (l : Fin L) :
    ∫ w : Fin L → ℝ, w l ∂(weightMeasure L) = 2⁻¹ := by
  rw [weightMeasure_def, integral_eval (μ := fun _ : Fin L ↦ volume.restrict (Icc (0 : ℝ) 1)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_id]; norm_num
private lemma integral_graphCondMeasure_eval {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (σ : Fin n → Fin K) (u : UpperPair n) (l : Fin (L + 1)) :
    ∫ e, (if e u = l then (1 : ℝ) else 0) ∂(graphCondMeasure hP σ) = P (σ u.1.1) (σ u.1.2) l := by
  rw [graphCondMeasure_def, integral_comp_eval (μ := fun e : UpperPair n ↦ (edgePMF hP (σ e.1.1)
    (σ e.1.2)).toMeasure) (i := u) (f := fun a ↦ if a = l then 1 else 0)
    (measurable_of_finite _).aestronglyMeasurable, integral_fintype Integrable.of_finite]
  simp only [Measure.real_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    edgePMF_toReal, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
theorem integral_graphCondMeasure_adjMatrices {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (σ : Fin n → Fin K) (l : Fin L) (i j : Fin n) :
    ∫ e, adjMatrices L n e l.succ i j ∂(graphCondMeasure hP σ) =
      if i ≠ j then P (σ i) (σ j) l.succ else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [adjMatrices_apply_lt L n _ l.succ hij]
    simpa [hij.ne] using integral_graphCondMeasure_eval hP σ ⟨(i, j), hij⟩ l.succ
  · simp [Fin.succ_ne_zero]
  · simp_rw [adjMatrices_apply_gt L n _ l.succ hji]
    simpa [hji.ne', ((isValidEdgeProb_iff P).mp hP).2.2 (σ j) (σ i) l.succ] using
      integral_graphCondMeasure_eval hP σ ⟨(j, i), hji⟩ l.succ
private lemma mp_attr_coord (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k : Fin K) (r : Fin d) :
    MeasurePreserving (fun v : EuclideanSpace ℝ (Fin d) ↦ v r) (multivariateGaussian (μ k) 1)
      (gaussianReal (μ k r) 1) := by
  simpa using measurePreserving_eval_multivariateGaussian (μ := μ k) Matrix.PosSemidef.one
private lemma inner_self_eq_sum_sq {d n : ℕ} (i : Fin n) : (fun X : Fin n → EuclideanSpace ℝ
    (Fin d) ↦ ⟪X i, X i⟫) = fun X ↦ ∑ r : Fin d, (X i r) ^ 2 := funext fun X ↦ by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun r _ ↦ by simp [sq]
private lemma integrable_attrCondMeasure_coord_sq (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Fin K) (i : Fin n) (r : Fin d) : Integrable (fun X : Fin n → EuclideanSpace ℝ
    (Fin d) ↦ (X i r) ^ 2) (attrCondMeasure μ σ) := attrCondMeasure_def μ σ ▸ integrable_comp_eval
  (μ := fun k ↦ multivariateGaussian (μ (σ k)) 1) (f := fun v ↦ (v r) ^ 2) (i := i)
  (((mp_attr_coord μ (σ i) r).integrable_comp (g := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).measurable.aestronglyMeasurable).mpr (by simpa using
      (IsGaussian.memLp_two_id (μ := gaussianReal (μ (σ i) r) 1)).integrable_sq))
private lemma iIndepFun_attrCondMeasure (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) :
    iIndepFun (fun k (X : Fin n → EuclideanSpace ℝ (Fin d)) ↦ X k) (attrCondMeasure μ σ) :=
  attrCondMeasure_def μ σ ▸ iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
theorem integrable_attrCondMeasure_inner (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (σ : Fin n → Fin K) (i j : Fin n) : Integrable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ⟪X i, X j⟫) (attrCondMeasure μ σ) := by
  by_cases hij : i = j
  · subst hij; rw [inner_self_eq_sum_sq i]
    exact integrable_finsetSum _ fun r _ ↦ integrable_attrCondMeasure_coord_sq μ σ i r
  · have hind := (iIndepFun_attrCondMeasure μ σ).indepFun hij; rw [attrCondMeasure_def] at hind ⊢
    exact hind.integrable_bilin (integrable_eval IsGaussian.integrable_id)
      (integrable_eval IsGaussian.integrable_id) (innerSL ℝ)
/-- Conditional expectation of `⟪X i, X j⟫` given `σ`: `⟪μ (σ i), μ (σ j)⟫ + δ_{ij} d`. -/
theorem integral_attrCondMeasure_inner (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K)
    (i j : Fin n) : ∫ X : Fin n → EuclideanSpace ℝ (Fin d), ⟪X i, X j⟫ ∂(attrCondMeasure μ σ) =
      ⟪μ (σ i), μ (σ j)⟫ + if i = j then (d : ℝ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [inner_self_eq_sum_sq i, integral_finsetSum _ fun r _ ↦
      integrable_attrCondMeasure_coord_sq μ σ i r]
    have hsum (r : Fin d) : ∫ X, (X i r) ^ 2 ∂(attrCondMeasure μ σ) = 1 + (μ (σ i) r) ^ 2 := by
      rw [attrCondMeasure_def, integral_comp_eval (μ := fun k ↦ multivariateGaussian (μ (σ k)) 1)
          (i := i) (f := fun v ↦ (v r) ^ 2) (Measurable.aestronglyMeasurable (by fun_prop)),
        ← integral_map (by fun_prop) (continuous_pow 2).measurable.aestronglyMeasurable,
        (mp_attr_coord μ (σ i) r).map_eq]; simp [TauCeti.Probability.integral_sq_gaussianReal]
    simp_rw [hsum]; rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, add_comm, PiLp.inner_apply]; simp [sq]
  · simp only [hij, ↓reduceIte, add_zero]
    have hint (k) : Integrable (fun X ↦ X k) (attrCondMeasure μ σ) :=
      attrCondMeasure_def μ σ ▸ integrable_eval IsGaussian.integrable_id
    rw [show (∫ X, ⟪X i, X j⟫ ∂(attrCondMeasure μ σ)) = ⟪∫ X, X i ∂(attrCondMeasure μ σ),
        ∫ X, X j ∂(attrCondMeasure μ σ)⟫ from ((iIndepFun_attrCondMeasure μ σ).indepFun
        hij).integral_bilin (hint i) (hint j) (innerSL ℝ), attrCondMeasure_def, integral_eval,
      integral_eval, integral_id_multivariateGaussian, integral_id_multivariateGaussian]
/-- Exact conditional expectation of `spectralAggMatrix` given `σ`. -/
theorem integral_spectralAggMatrix_spectralCondMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K)
    (i j : Fin n) : ∫ p, spectralAggMatrix p.1 (adjMatrices L n p.2.1) p.2.2 i j ∂
      (spectralCondMeasure hP μ σ) = (if i ≠ j then (2 : ℝ)⁻¹ * ∑ l : Fin L, P (σ i) (σ j) l.succ
        else 0) + (n : ℝ)⁻¹ * ⟪μ (σ i), μ (σ j)⟫ + (if i = j then (d : ℝ) / n else 0) := by
  let ν := spectralCondMeasure hP μ σ; simp_rw [spectralAggMatrix_apply]
  have hν : ν = (weightMeasure L).prod ((graphCondMeasure hP σ).prod (attrCondMeasure μ σ)) :=
    spectralCondMeasure_def hP μ σ
  have hAI := integrable_attrCondMeasure_inner μ σ i j
  have hAdj (l : Fin L) : Integrable (fun e ↦ adjMatrices L n e l.succ i j)
    (graphCondMeasure hP σ) := Integrable.of_finite
  have hsumInt (l : Fin L) :=
    hν ▸ (integrable_weightMeasure_eval L l).mul_prod ((hAdj l).comp_fst _)
  rw [integral_add (integrable_finsetSum _ fun l _ ↦ hsumInt l) (hν ▸
    ((hAI.comp_snd _).comp_snd _).const_mul _), integral_finsetSum _ fun l _ ↦ hsumInt l]
  have hterm (l : Fin L) : ∫ p, p.1 l * adjMatrices L n p.2.1 l.succ i j ∂ν =
      2⁻¹ * (if i ≠ j then P (σ i) (σ j) l.succ else 0) := by
    rw [hν, integral_prod_mul (f := fun w : Fin L → ℝ ↦ w l) (g := fun q : (UpperPair n →
        Fin (L + 1)) × _ ↦ adjMatrices L n q.1 l.succ i j), integral_weightMeasure_eval,
      integral_prod _ ((hAdj l).comp_fst _)]; simp [integral_graphCondMeasure_adjMatrices]
  have hAttr : ∫ p, (n : ℝ)⁻¹ * ⟪p.2.2 i, p.2.2 j⟫ ∂ν =
      (n : ℝ)⁻¹ * ⟪μ (σ i), μ (σ j)⟫ + if i = j then (d : ℝ) / n else 0 := by
    rw [hν, integral_const_mul, integral_prod _ ((hAI.comp_snd _).comp_snd _)]
    simp_rw [integral_prod _ (hAI.comp_snd _)]; simp only [integral_const, smul_eq_mul,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, integral_attrCondMeasure_inner]
    by_cases heq : i = j <;> simp [heq, mul_add, div_eq_mul_inv, mul_comm]
  simp_rw [hterm]; rw [hAttr, ← Finset.mul_sum]; by_cases hne : i ≠ j <;> simp [hne]
/-- Matrix form of `E[S | σ] = H(Z trueEdgeBlockMatrix(P) Z^T) + n⁻¹ Z μ^T μ Z^T + (d/n) I_n`. -/
theorem expected_spectralAggMatrix_eq {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) :
    Matrix.of (fun i j ↦ ∫ p, spectralAggMatrix p.1 (adjMatrices L n p.2.1) p.2.2 i j ∂
        (spectralCondMeasure hP μ σ)) =
      hollowMatrix (assignmentMatrix σ * trueEdgeBlockMatrix P * (assignmentMatrix σ)ᵀ) +
        (n : ℝ)⁻¹ • (assignmentMatrix σ * attrGramMatrix μ * (assignmentMatrix σ)ᵀ) +
        ((d : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j; rw [Matrix.of_apply, integral_spectralAggMatrix_spectralCondMeasure hP μ σ]
  simp [Matrix.one_apply, div_eq_mul_inv]
/-- Exact discrepancy between `E[S | σ]` and the unscaled hollow signal matrix. -/
theorem expected_spectralAggMatrix_sub_paperFormula (hL : 1 ≤ L)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (σ : Fin n → Fin K) :
    Matrix.of (fun i j ↦ ∫ p, spectralAggMatrix p.1 (adjMatrices L n p.2.1) p.2.2 i j ∂
        (spectralCondMeasure hP μ σ)) -
      (hollowMatrix (assignmentMatrix σ * expectedBlockMatrix P * (assignmentMatrix σ)ᵀ) +
        (n : ℝ)⁻¹ • (assignmentMatrix σ * attrGramMatrix μ * (assignmentMatrix σ)ᵀ)) =
      hollowMatrix (assignmentMatrix σ * ((1 - (L : ℝ)⁻¹) • trueEdgeBlockMatrix P) *
        (assignmentMatrix σ)ᵀ) + ((d : ℝ) / n) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [expected_spectralAggMatrix_eq hP μ σ]; ext i j; simp only [Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hollowMatrix_apply, Matrix.one_apply,
    mul_mul_transpose_assignmentMatrix_apply, expectedBlockMatrix_apply,
    trueEdgeBlockMatrix_apply]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero, add_zero]
    have : (L : ℝ) ≠ 0 := by positivity
    field_simp; ring
/-- Concrete witness (`L = 2, d = 1, n = 2, K = 2`) exhibiting both expectation discrepancies. -/
theorem exists_eqn_exp_s_factor_and_diag_discrepancy :
    ∃ (P : Fin 2 → Fin 2 → Fin 3 → ℝ) (hP : IsValidEdgeProb P)
      (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (σ : Fin 2 → Fin 2),
      let trueExp := Matrix.of fun i j ↦ ∫ p, spectralAggMatrix p.1 (adjMatrices 2 2 p.2.1)
        p.2.2 i j ∂(spectralCondMeasure hP μ σ)
      let paperRHS := hollowMatrix (assignmentMatrix σ * expectedBlockMatrix P *
        (assignmentMatrix σ)ᵀ) + (2 : ℝ)⁻¹ • (assignmentMatrix σ * attrGramMatrix μ *
        (assignmentMatrix σ)ᵀ)
      trueExp 0 1 - paperRHS 0 1 = 1 / 4 ∧ trueExp 0 0 - paperRHS 0 0 = 1 / 2 := by
  let P : Fin 2 → Fin 2 → Fin 3 → ℝ := fun _ _ l ↦ if l = 1 then 1 else 0
  have hP : IsValidEdgeProb P := (isValidEdgeProb_iff _).mpr ⟨fun _ _ l ↦ by
    dsimp only [P]; split_ifs <;> norm_num, fun _ _ ↦ by simp [P], fun _ _ _ ↦ rfl⟩
  refine ⟨P, hP, fun _ ↦ 0, id, ?_⟩
  have hsub := expected_spectralAggMatrix_sub_paperFormula (K := 2) (L := 2) (d := 1) (n := 2)
    (by decide) hP (fun _ ↦ 0) id
  have h01 := congrFun (congrFun hsub 0) 1; have h00 := congrFun (congrFun hsub 0) 0; dsimp only
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    hollowMatrix_apply, mul_mul_transpose_assignmentMatrix_apply, expectedBlockMatrix_apply,
    attrGramMatrix_apply, trueEdgeBlockMatrix_apply, Matrix.one_apply, id_eq, Nat.cast_ofNat,
    Fin.sum_univ_two, P, Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h01 h00 ⊢
  norm_num at h01 h00 ⊢; exact ⟨h01, h00⟩
end ExpectationAndDiscrepancy

/-! ### 3. Column Embeddings and $K$-Means Equivalence -/
section KMeansAndRank

/-- `j`-th column of `M : Matrix (Fin m) (Fin n) ℝ` embedded in `EuclideanSpace ℝ (Fin m)`. -/
def colVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ M i j)
theorem colVec_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    colVec M = fun j ↦ WithLp.toLp 2 (fun i ↦ M i j) := by rfl
@[simp] theorem colVec_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec M j i = M i j := by rfl
theorem colVec_mul {m k n : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (B : Matrix (Fin k) (Fin n) ℝ)
    (j : Fin n) : colVec (A * B) j = A.toEuclideanLin (colVec B j) := by
  ext i; simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
@[fun_prop] theorem measurable_colVec (m n : ℕ) (j : Fin n) : Measurable (fun M :
    Matrix (Fin m) (Fin n) ℝ ↦ colVec M j) := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦
  ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply j).comp
  (measurable_pi_apply i))
/-- Centroid-optimal partition WCSS objective for clustering columns of `M`. -/
noncomputable def kmeansPartitionCost {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin n → Fin K) : ℝ := partitionWCSS Finset.univ (voronoiCluster Finset.univ σ) (colVec M)
  (fun k ↦ (voronoiCluster Finset.univ σ k).centroid ℝ (colVec M))
theorem kmeansPartitionCost_def {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    kmeansPartitionCost (K := K) M = fun σ ↦ partitionWCSS Finset.univ (voronoiCluster Finset.univ
      σ) (colVec M) (fun k ↦ (voronoiCluster Finset.univ σ k).centroid ℝ (colVec M)) := by rfl
theorem kmeansPartitionCost_nonneg {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin n → Fin K) : 0 ≤ kmeansPartitionCost M σ :=
  kmeansPartitionCost_def M ▸ partitionWCSS_nonneg _ _ _ _
theorem kmeansPartitionCost_le_partitionWCSS {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin n → Fin K) (θ : Fin K → EuclideanSpace ℝ (Fin m)) : kmeansPartitionCost M σ ≤
      partitionWCSS Finset.univ (voronoiCluster Finset.univ σ) (colVec M) θ :=
  kmeansPartitionCost_def M ▸ partitionWCSS_centroid_le _ _ _ _
@[fun_prop] theorem measurable_kmeansPartitionCost {m n K : ℕ} (σ : Fin n → Fin K) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ kmeansPartitionCost M σ) := by
  simp_rw [kmeansPartitionCost_def, partitionWCSS_apply, clusterWCSS_apply]
  refine Finset.measurable_sum _ fun k _ ↦ ?_; set V := voronoiCluster Finset.univ σ k
  by_cases hk : V.Nonempty
  · have hcent (M : Matrix (Fin m) (Fin n) ℝ) : V.centroid ℝ (colVec M) = (V.card : ℝ)⁻¹ •
        ∑ i ∈ V, colVec M i := by
      simpa using V.centroid_vsub_eq_smul_sum_vsub ℝ (p := colVec M) hk 0
    simp_rw [hcent]; refine Finset.measurable_sum _ fun j _ ↦ ((measurable_colVec m n j).sub
      ((Finset.measurable_sum _ fun i _ ↦ measurable_colVec m n i).const_smul
        (V.card : ℝ)⁻¹)).norm.pow_const 2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hk]; simp [measurable_const]
/-- Joint $K$-means optimality predicate for `(σ, θ)` on the columns of `M`. -/
def IsKMeansMinimizer {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → Fin K)
    (θ : Fin K → EuclideanSpace ℝ (Fin m)) : Prop := ∀ (σ' : Fin n → Fin K) (θ' : Fin K →
  EuclideanSpace ℝ (Fin m)), partitionWCSS Finset.univ (voronoiCluster Finset.univ σ) (colVec M)
  θ ≤ partitionWCSS Finset.univ (voronoiCluster Finset.univ σ') (colVec M) θ'
theorem isKMeansMinimizer_iff {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → Fin K)
    (θ : Fin K → EuclideanSpace ℝ (Fin m)) : IsKMeansMinimizer M σ θ ↔ ∀ (σ' : Fin n → Fin K)
      (θ' : Fin K → EuclideanSpace ℝ (Fin m)), partitionWCSS Finset.univ (voronoiCluster
        Finset.univ σ) (colVec M) θ ≤ partitionWCSS Finset.univ (voronoiCluster Finset.univ σ')
        (colVec M) θ' := by rfl
/-- Partition optimality predicate minimizing `kmeansPartitionCost M` over `Fin n → Fin K`. -/
def IsOptimalKMeansPartition {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (σ : Fin n → Fin K) :
    Prop := ∀ σ' : Fin n → Fin K, kmeansPartitionCost M σ ≤ kmeansPartitionCost M σ'
theorem isOptimalKMeansPartition_iff {m n K : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (σ : Fin n → Fin K) : IsOptimalKMeansPartition M σ ↔
      ∀ σ' : Fin n → Fin K, kmeansPartitionCost M σ ≤ kmeansPartitionCost M σ' := by rfl
theorem isOptimalKMeansPartition_iff_exists_isKMeansMinimizer {m n K : ℕ} (M : Matrix (Fin m)
    (Fin n) ℝ) (σ : Fin n → Fin K) : IsOptimalKMeansPartition M σ ↔ ∃ θ, IsKMeansMinimizer M σ
  θ := ⟨fun hσ ↦ ⟨fun k ↦ (voronoiCluster Finset.univ σ k).centroid ℝ (colVec M), fun σ' θ' ↦
  (hσ σ').trans (kmeansPartitionCost_le_partitionWCSS M σ' θ')⟩, fun ⟨θ, hθ⟩ σ' ↦
  (kmeansPartitionCost_le_partitionWCSS M σ θ).trans (hθ σ' fun k ↦
    (voronoiCluster Finset.univ σ' k).centroid ℝ (colVec M))⟩
private lemma adjoint_toEuclideanLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    LinearMap.adjoint A.toEuclideanLin = Aᵀ.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    Matrix.conjTranspose_eq_transpose_of_trivial]
private lemma toEuclideanLin_transpose_mul_self_apply {n K : ℕ} {U : Matrix (Fin n) (Fin K) ℝ}
    (hU : Uᵀ * U = 1) (v : EuclideanSpace ℝ (Fin K)) :
    Uᵀ.toEuclideanLin (U.toEuclideanLin v) = v := by
  change (Matrix.toLpLin 2 2 Uᵀ ∘ₗ Matrix.toLpLin 2 2 U) v = v
  rw [← Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2) Uᵀ U, hU, Matrix.toLpLin_one]; rfl
private lemma norm_toEuclideanLin_of_transpose_mul_self {n K : ℕ} {U : Matrix (Fin n) (Fin K) ℝ}
    (hU : Uᵀ * U = 1) (v : EuclideanSpace ℝ (Fin K)) : ‖U.toEuclideanLin v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin,
    toEuclideanLin_transpose_mul_self_apply hU]
/-- Exact WCSS preservation under `Q ↦ U_K * Q` for orthonormal `U_K`. -/
theorem partitionWCSS_colVec_mul_eq {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) (σ : Fin n → Fin K)
    (θ : Fin K → EuclideanSpace ℝ (Fin K)) : partitionWCSS Finset.univ
      (voronoiCluster Finset.univ σ) (colVec Q) θ = partitionWCSS Finset.univ
        (voronoiCluster Finset.univ σ) (colVec (U_K * Q)) (fun k ↦ U_K.toEuclideanLin (θ k)) := by
  simp only [partitionWCSS_apply, clusterWCSS_apply]; exact Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ by
      rw [colVec_mul, ← map_sub, norm_toEuclideanLin_of_transpose_mul_self hU]
/-- Pythagorean WCSS projection inequality onto `range U_K`. -/
theorem partitionWCSS_colVec_transpose_mul_le {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) (σ : Fin n → Fin K)
    (c : Fin K → EuclideanSpace ℝ (Fin n)) : partitionWCSS Finset.univ
      (voronoiCluster Finset.univ σ) (colVec Q) (fun k ↦ U_Kᵀ.toEuclideanLin (c k)) ≤
        partitionWCSS Finset.univ (voronoiCluster Finset.univ σ) (colVec (U_K * Q)) c := by
  simp only [partitionWCSS_apply, clusterWCSS_apply]; refine Finset.sum_le_sum fun k _ ↦
    Finset.sum_le_sum fun j _ ↦ ?_; rw [colVec_mul]
  let a := U_K.toEuclideanLin (colVec Q j - U_Kᵀ.toEuclideanLin (c k))
  let b := c k - U_K.toEuclideanLin (U_Kᵀ.toEuclideanLin (c k))
  have horth : ⟪a, b⟫ = 0 := by
    simp only [a, b]; rw [← LinearMap.adjoint_inner_right, adjoint_toEuclideanLin, map_sub,
      toEuclideanLin_transpose_mul_self_apply hU, sub_self, inner_zero_right]
  have hrhs : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [norm_sub_sq_real, horth]; ring
  rw [show U_K.toEuclideanLin (colVec Q j) - c k = a - b by simp only [a, b, map_sub]; abel,
    hrhs, norm_toEuclideanLin_of_transpose_mul_self hU]; linarith [sq_nonneg ‖b‖]
theorem kmeansPartitionCost_mul_eq {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) (σ : Fin n → Fin K) :
    kmeansPartitionCost (U_K * Q) σ = kmeansPartitionCost Q σ := le_antisymm
  ((kmeansPartitionCost_le_partitionWCSS _ _ fun k ↦ U_K.toEuclideanLin ((voronoiCluster
    Finset.univ σ k).centroid ℝ (colVec Q))).trans_eq (kmeansPartitionCost_def Q ▸
    (partitionWCSS_colVec_mul_eq hU Q σ _).symm)) ((kmeansPartitionCost_le_partitionWCSS _ _ fun k ↦
  U_Kᵀ.toEuclideanLin ((voronoiCluster Finset.univ σ k).centroid ℝ (colVec (U_K * Q)))).trans
  (kmeansPartitionCost_def (U_K * Q) ▸ partitionWCSS_colVec_transpose_mul_le hU Q σ _))
theorem isKMeansMinimizer_mul_iff {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ} (hU : U_Kᵀ * U_K = 1)
    (Q : Matrix (Fin K) (Fin n) ℝ) (σ : Fin n → Fin K) (θ : Fin K → EuclideanSpace ℝ (Fin K)) :
    IsKMeansMinimizer Q σ θ ↔ IsKMeansMinimizer (U_K * Q) σ (fun k ↦ U_K.toEuclideanLin (θ k)) :=
  ⟨fun hmin σ' c' ↦ (partitionWCSS_colVec_mul_eq hU Q σ θ).symm ▸ (hmin σ' _).trans
    (partitionWCSS_colVec_transpose_mul_le hU Q σ' c'), fun hmin σ' θ' ↦
    (partitionWCSS_colVec_mul_eq hU Q σ θ).symm ▸ (partitionWCSS_colVec_mul_eq hU Q σ' θ').symm ▸
      hmin σ' _⟩
theorem isKMeansMinimizer_transpose_of_mul {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) {σ : Fin n → Fin K}
    {c : Fin K → EuclideanSpace ℝ (Fin n)} (hmin : IsKMeansMinimizer (U_K * Q) σ c) :
    IsKMeansMinimizer Q σ (fun k ↦ U_Kᵀ.toEuclideanLin (c k)) := fun σ' θ' ↦
  (partitionWCSS_colVec_transpose_mul_le hU Q σ c).trans
    ((hmin σ' _).trans (partitionWCSS_colVec_mul_eq hU Q σ' θ').symm.le)
theorem isOptimalKMeansPartition_mul_iff {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) (σ : Fin n → Fin K) :
    IsOptimalKMeansPartition Q σ ↔ IsOptimalKMeansPartition (U_K * Q) σ := by
  simp only [isOptimalKMeansPartition_iff, kmeansPartitionCost_mul_eq hU Q]
/-- Minimizers of `U_K^T * S` and `U_K * (U_K^T * S)` agree up to label permutation. -/
theorem lem_rank {n K : ℕ} {U_K : Matrix (Fin n) (Fin K) ℝ} (hU : U_Kᵀ * U_K = 1)
    (S : Matrix (Fin n) (Fin n) ℝ) {σBar : Fin n → Fin K}
    {θBar : Fin K → EuclideanSpace ℝ (Fin K)} (hQ : IsKMeansMinimizer (U_Kᵀ * S) σBar θBar)
    {σHat : Fin n → Fin K} {cHat : Fin K → EuclideanSpace ℝ (Fin n)}
    (hSK : IsKMeansMinimizer (U_K * (U_Kᵀ * S)) σHat cHat)
    (huniq : ∀ σ₁ σ₂ : Fin n → Fin K, IsOptimalKMeansPartition (U_K * (U_Kᵀ * S)) σ₁ →
      IsOptimalKMeansPartition (U_K * (U_Kᵀ * S)) σ₂ →
      ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σ₁ i) = σ₂ i) : ∃ perm : Equiv.Perm (Fin K),
    ∀ i, perm (σBar i) = σHat i := huniq σBar σHat ((isOptimalKMeansPartition_mul_iff hU
  (U_Kᵀ * S) σBar).mp ((isOptimalKMeansPartition_iff_exists_isKMeansMinimizer _ _).mpr
  ⟨θBar, hQ⟩)) ((isOptimalKMeansPartition_iff_exists_isKMeansMinimizer _ _).mpr ⟨cHat, hSK⟩)
end KMeansAndRank

/-! ### 4. Top-`K` Eigenvector Factorization for `bestRankApprox K S` -/

private lemma topEigenvectors_data {n K : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (hKn : K ≤ n) : ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n →
      ℝ) (U_K : Matrix (Fin n) (Fin K) ℝ), U_Kᵀ * U_K = 1 ∧ (∀ c : Fin K, S *ᵥ (fun i ↦ U_K i c) =
      lam (Fin.castLE hKn c) • (fun i ↦ U_K i c)) ∧ (∀ k : Fin n, S.toEuclideanLin (b k) = lam k •
      b k) ∧ (∀ k : Fin n, (U_K * (U_Kᵀ * S)).toEuclideanLin (b k) = if (k : ℕ) < K then lam k •
      b k else 0) ∧ Antitone (fun k : Fin n ↦ |lam k|) ∧ (∀ k : Fin n, |lam k| =
      S.toEuclideanLin.singularValues (k : ℕ)) := by
  let perm := Tuple.sortDesc fun j : Fin n ↦ |hS.eigenvalues j|
  let b := hS.eigenvectorBasis.reindex perm.symm; let lam k := hS.eigenvalues (perm k)
  let U_K : Matrix (Fin n) (Fin K) ℝ := Matrix.of fun i c ↦ b (Fin.castLE hKn c) i
  have heig (k) : S *ᵥ ⇑(b k) = lam k • ⇑(b k) := by
    simpa [b, lam] using hS.mulVec_eigenvectorBasis (perm k)
  have hSb (k) : S.toEuclideanLin (b k) = lam k • b k := by ext i; exact congrFun (heig k) i
  have hanti : Antitone fun j ↦ |lam j| := fun _ _ hij ↦
    Tuple.antitone_sortDesc (fun j : Fin n ↦ |hS.eigenvalues j|) hij
  have hb := orthonormal_iff_ite.mp b.orthonormal
  refine ⟨b, lam, U_K, ?_, fun c ↦ by simpa [U_K] using heig (Fin.castLE hKn c), hSb, ?_,
    hanti, fun k ↦ ?_⟩
  · ext c₁ c₂; rw [Matrix.mul_apply, Matrix.one_apply]
    have hi := hb (Fin.castLE hKn c₁) (Fin.castLE hKn c₂)
    simp only [(Fin.castLE_injective hKn).eq_iff] at hi
    simpa [U_K, PiLp.inner_apply, mul_comm] using hi
  · intro k
    have hb' (c : Fin K) : (U_Kᵀ *ᵥ ⇑(b k)) c = if (c : ℕ) = (k : ℕ) then 1 else 0 := by
      simpa [U_K, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm, Fin.ext_iff] using
        hb (Fin.castLE hKn c) k
    have hU2 : U_K *ᵥ (U_Kᵀ *ᵥ ⇑(b k)) = if (k : ℕ) < K then ⇑(b k) else 0 := by
      ext i; rw [Matrix.mulVec, dotProduct]; simp_rw [hb']; by_cases hk : (k : ℕ) < K
      · rw [Finset.sum_eq_single ⟨k.1, hk⟩ (fun _ _ hc ↦ by simp [Fin.ext_iff.ne.mp hc]) (fun h ↦
          absurd (Finset.mem_univ _) h)]; simp [U_K, hk, show Fin.castLE hKn ⟨k.1, hk⟩ = k from by
            ext; rfl]
      · simp [hk, show ∀ c : Fin K, (c : ℕ) ≠ (k : ℕ) from fun _ ↦ by omega]
    ext i; change ((U_K * (U_Kᵀ * S)) *ᵥ ⇑(b k)) i = _; rw [← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, heig k, Matrix.mulVec_smul, Matrix.mulVec_smul, hU2]
    by_cases hk : (k : ℕ) < K <;> simp [hk]
  · have hc : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    let b' := b.reindex (finCongr hc.symm)
    have hanti_sq : Antitone fun j ↦ lam (finCongr hc j) ^ 2 := fun _ _ hij ↦ by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (hanti (Fin.le_def.mpr (by simpa using hij))) 2
    have heig' (j) : (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin) (b' j) =
        (lam (finCongr hc j) ^ 2) • b' j := by
      have hSv : S.toEuclideanLin (b' j) = lam (finCongr hc j) • b' j := by
        rw [show b' j = hS.eigenvectorBasis (perm (finCongr hc j)) by
          simp only [b', b, OrthonormalBasis.reindex_apply, Equiv.symm_symm]; rfl]
        ext r; exact congrFun (hS.mulVec_eigenvectorBasis _) r
      rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq, hSv,
        map_smul, hSv, smul_smul, ← sq]
    have hsq := S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b' hanti_sq
      heig' (finCongr hc.symm k)
    rw [show finCongr hc (finCongr hc.symm k) = k from by ext; rfl] at hsq
    exact (sq_eq_sq₀ (abs_nonneg _) (S.toEuclideanLin.singularValues_nonneg _)).mp
      (by simpa [sq_abs] using hsq.symm)
private lemma bestRankApprox_frob_tail_sum {n K : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (lam : Fin n → ℝ) (hsing : ∀ k : Fin n, |lam k| = S.toEuclideanLin.singularValues (k : ℕ)) :
    Matrix.matrixFrobNorm (Matrix.bestRankApprox K S - S) ^ 2 =
      ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ K ≤ (k : ℕ)), lam k ^ 2 := by
  rw [Matrix.matrixFrobNorm_bestRankApprox_sub_sq]
  have hmin : min (Fintype.card (Fin n)) (Fintype.card (Fin n)) = n := by simp
  refine Finset.sum_bij (fun j _ ↦ Fin.cast hmin j) (fun j hj ↦ by simpa using hj) (fun _ _ _ _
    h ↦ Fin.cast_injective hmin h) (fun i hi ↦ ⟨Fin.cast hmin.symm i, by simpa using hi, by
    ext; rfl⟩) fun j _ ↦ (congrArg (· ^ 2) (hsing (Fin.cast hmin j)).symm).trans (sq_abs _)
/-- Existence of an orthonormal top-`K` eigenvector matrix `U_K` attaining the exact Frobenius and
spectral errors of `Matrix.bestRankApprox K S`. -/
theorem exists_topEigenvectors_bestRankApprox {n K : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (hKn : K ≤ n) :
    ∃ U_K : Matrix (Fin n) (Fin K) ℝ, U_Kᵀ * U_K = 1 ∧
      (∀ c : Fin K, ∃ lam : ℝ, S *ᵥ (fun i ↦ U_K i c) = lam • (fun i ↦ U_K i c)) ∧
      (U_K * (U_Kᵀ * S)).rank ≤ K ∧ Matrix.matrixFrobNorm (U_K * (U_Kᵀ * S) - S) ^ 2 =
        Matrix.matrixFrobNorm (Matrix.bestRankApprox K S - S) ^ 2 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖U_K * (U_Kᵀ * S) - S‖ = ‖Matrix.bestRankApprox K S - S‖) := by
  obtain ⟨b, lam, U_K, hU, hcol, hSb, hact, hanti, hsing⟩ := topEigenvectors_data hS hKn
  have hrk : (U_K * (U_Kᵀ * S)).rank ≤ K :=
    (Matrix.rank_mul_le_left _ _).trans (by simpa using U_K.rank_le_card_width)
  refine ⟨U_K, hU, fun c ↦ ⟨lam (Fin.castLE hKn c), hcol c⟩, hrk, ?_, ?_⟩
  · rw [bestRankApprox_frob_tail_sum lam hsing, Matrix.matrixFrobNorm_eq_tauCeti_frobenius,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply b]
    have hdiff (k : Fin n) : ‖(U_K * (U_Kᵀ * S) - S).toEuclideanLin (b k)‖ ^ 2 =
        if K ≤ (k : ℕ) then lam k ^ 2 else 0 := by
      rw [map_sub, LinearMap.sub_apply, hact k, hSb k]; by_cases hk : (k : ℕ) < K
      · simp [hk, not_le_of_gt hk]
      · simp [hk, not_lt.mp hk, norm_smul, b.orthonormal.1 k, sq_abs]
    simp_rw [hdiff, ← Finset.sum_filter]
  · open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_bestRankApprox_sub]; refine le_antisymm ?_
      (Matrix.singularValues_le_l2_opNorm_sub_of_rank_le S hrk)
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _
      (S.toEuclideanLin.singularValues_nonneg K) fun x ↦ le_of_sq_le_sq ?_
        (mul_nonneg (S.toEuclideanLin.singularValues_nonneg K) (norm_nonneg x))
    rw [← b.sum_sq_inner_right, mul_pow, ← b.sum_sq_inner_right x, Finset.mul_sum]
    let c : Fin n → ℝ := fun k ↦ if K ≤ (k : ℕ) then -lam k * ⟪b k, x⟫ else 0
    have hexp : (U_K * (U_Kᵀ * S) - S).toEuclideanLin x = ∑ k : Fin n, c k • b k := by
      conv_lhs => rw [← b.sum_repr' x]
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, map_sub,
        LinearMap.sub_apply, hact k, hSb k]
      by_cases hk : (k : ℕ) < K <;> simp [c, hk, not_le_of_gt, not_lt.mp, smul_smul, mul_comm]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    change ⟪b k, (U_K * (U_Kᵀ * S) - S).toEuclideanLin x⟫ ^ 2 ≤ _
    rw [show ⟪b k, (U_K * (U_Kᵀ * S) - S).toEuclideanLin x⟫ = c k by
      rw [hexp, inner_sum]; simp [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]]
    by_cases hk : K ≤ (k : ℕ)
    · have hlam : |lam k| ≤ S.toEuclideanLin.singularValues K := hsing ⟨K, lt_of_le_of_lt hk
        k.isLt⟩ ▸ hanti (Fin.le_def.mpr hk)
      simpa [c, hk, mul_pow, sq_abs] using mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) hlam 2) (sq_nonneg _)
    · dsimp only [c]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, zero_pow (by decide)]
      positivity
private lemma split_orthonormalBasis_ker {n K : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hrK_le :
    B.rank ≤ K) (hKlt : K < n) : ∃ x : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      ∀ j : Fin n, K ≤ (j : ℕ) → B.toEuclideanLin (x j) = 0 := by
  let W := LinearMap.ker B.toEuclideanLin; let r := Module.finrank ℝ Wᗮ
  have hdim := Submodule.finrank_add_finrank_orthogonal W
  have hrk := LinearMap.finrank_range_add_finrank_ker B.toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hdim hrk
  rw [← B.rank_eq_finrank_range_toEuclideanLin] at hrk
  change Module.finrank ℝ W + r = n at hdim; change B.rank + Module.finrank ℝ W = n at hrk
  have hrK : r ≤ K := by omega
  let b₁ := stdOrthonormalBasis ℝ Wᗮ; let b₂ := stdOrthonormalBasis ℝ W
  let xvec : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦
    if h : (j : ℕ) < r then b₁ ⟨j, h⟩ else b₂ ⟨j - r, by omega⟩
  have hx_lt {i : Fin n} (h : (i : ℕ) < r) : xvec i = b₁ ⟨i, h⟩ :=
    dite_eq_left_of_eq_true (eq_true h)
  have hx_ge {i : Fin n} (h : ¬(i : ℕ) < r) : xvec i = b₂ ⟨i - r, by omega⟩ :=
    dite_eq_right_of_eq_false (eq_false h)
  have hcross {a b : Fin n} (ha : (a : ℕ) < r) (hb : ¬(b : ℕ) < r) :
      ⟪(b₁ ⟨a, ha⟩ : EuclideanSpace ℝ (Fin n)),
        (b₂ ⟨b - r, by omega⟩ : EuclideanSpace ℝ (Fin n))⟫ = 0 :=
    real_inner_comm (b₂ ⟨b - r, by omega⟩ : EuclideanSpace ℝ (Fin n))
      (b₁ ⟨a, ha⟩ : EuclideanSpace ℝ (Fin n)) ▸
      (Submodule.mem_orthogonal W _).mp (b₁ ⟨a, ha⟩).2 _ (b₂ ⟨b - r, by omega⟩).2
  have hx_ortho : Orthonormal ℝ xvec := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r
    · rw [hx_lt hi, hx_lt hj]; change ⟪b₁ ⟨i, hi⟩, b₁ ⟨j, hj⟩⟫ = _
      rw [orthonormal_iff_ite.mp b₁.orthonormal ⟨i, hi⟩ ⟨j, hj⟩]; simp [Fin.ext_iff]
    · rw [hx_lt hi, hx_ge hj, ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h ▸ hi) hj]
      exact hcross hi hj
    · rw [hx_ge hi, hx_lt hj, ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd (h ▸ hj) hi,
        real_inner_comm]; exact hcross hj hi
    · have heq : (⟨i.1 - r, by omega⟩ : Fin (Module.finrank ℝ W)) = ⟨j.1 - r, by omega⟩ ↔
          i = j := by simp [Fin.ext_iff]; omega
      rw [hx_ge hi, hx_ge hj]; change ⟪b₂ ⟨i - r, by omega⟩, b₂ ⟨j - r, by omega⟩⟫ = _
      rw [orthonormal_iff_ite.mp b₂.orthonormal ⟨i - r, by omega⟩ ⟨j - r, by omega⟩]; simp [heq]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.zero_lt_of_lt hKlt⟩⟩
  let x := (basisOfOrthonormalOfCardEqFinrank hx_ortho (by rw [finrank_euclideanSpace_fin,
    Fintype.card_fin])).toOrthonormalBasis (by convert hx_ortho; ext j; simp)
  exact ⟨x, fun j hj ↦ by
    rw [show x j = xvec j by simp [x], hx_ge (not_lt_of_ge (hrK.trans hj))]
    exact LinearMap.mem_ker.mp (b₂ ⟨j - r, by omega⟩).2⟩
private lemma sq_sum_eq_zero_mem {ι : Type*} {s : Finset ι} {f : ι → ℝ} (h : ∑ j ∈ s, f j ^ 2 = 0)
    {j : ι} (hj : j ∈ s) : f j = 0 :=
  sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h j hj)
/-- Under `σ_K(S) < σ_{K-1}(S)` (or `K = 0` or `K = n`), `Matrix.bestRankApprox K S` equals
`U_K * (U_K^T * S)` for an orthonormal top-`K` eigenvector matrix `U_K`. -/
theorem exists_topEigenvectors_eq_bestRankApprox_of_singularValue_gap {n K : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (hKn : K ≤ n) (hgap : 0 < K → K < n →
      S.toEuclideanLin.singularValues K < S.toEuclideanLin.singularValues (K - 1)) :
    ∃ U_K : Matrix (Fin n) (Fin K) ℝ, U_Kᵀ * U_K = 1 ∧
      (∀ c : Fin K, ∃ lam : ℝ, S *ᵥ (fun i ↦ U_K i c) = lam • (fun i ↦ U_K i c)) ∧
      U_K * (U_Kᵀ * S) = Matrix.bestRankApprox K S := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · refine ⟨0, by ext i; exact Fin.elim0 i, fun c ↦ Fin.elim0 c, by
      rw [Matrix.bestRankApprox_zero]; ext i j; simp [Matrix.mul_apply]⟩
  obtain ⟨b, lam, U_K, hU, hcol, hSb, hact, hanti, hsing⟩ := topEigenvectors_data hS hKn
  let S_K := U_K * (U_Kᵀ * S); let B := Matrix.bestRankApprox K S
  refine ⟨U_K, hU, fun c ↦ ⟨lam (Fin.castLE hKn c), hcol c⟩, ?_⟩
  rcases eq_or_lt_of_le hKn with rfl | hKlt
  · rw [Matrix.bestRankApprox_eq_self_of_rank_le (by simpa using S.rank_le_card_width)]
    apply Matrix.toEuclideanLin.injective; refine b.toBasis.ext fun k ↦ ?_
    change S_K.toEuclideanLin (b k) = S.toEuclideanLin (b k)
    rw [hact k, ite_eq_left_iff.mpr fun h ↦ absurd k.isLt h, hSb k]
  obtain ⟨x, hx_ker⟩ := split_orthonormalBasis_ker B (Matrix.rank_bestRankApprox_le K S) hKlt
  let Kset := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < K
  let tailSet := Finset.univ.filter fun j : Fin n ↦ K ≤ (j : ℕ)
  have hsplit (f : Fin n → ℝ) : (∑ i ∈ Kset, f i) + ∑ i ∈ tailSet, f i = ∑ i : Fin n, f i := by
    simpa [Kset, tailSet, not_lt] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ (i : ℕ) < K) f
  have hKcard : Kset.card = K := by simp [Kset, Fin.card_filter_val_lt, min_eq_right hKn]
  let p (i : Fin n) : ℝ := ∑ j ∈ Kset, ⟪b i, x j⟫ ^ 2
  have hp0 (i) : 0 ≤ p i := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hxtot (i) : ∑ j : Fin n, ⟪b i, x j⟫ ^ 2 = 1 := by
    simpa [real_inner_comm, b.orthonormal.1 i] using x.sum_sq_inner_right (b i)
  have hp1 (i) : p i ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ sq_nonneg _).trans_eq (hxtot i)
  have hptail (i) : ∑ j ∈ tailSet, ⟪b i, x j⟫ ^ 2 = 1 - p i := by
    have := hsplit fun j ↦ ⟪b i, x j⟫ ^ 2; change p i + _ = _ at this; linarith [hxtot i]
  have hpsum : ∑ i : Fin n, p i = K := by
    rw [Finset.sum_comm]; simp [b.sum_sq_inner_right, x.orthonormal.1, hKcard]
  have hSx (j) : ‖S.toEuclideanLin (x j)‖ ^ 2 = ∑ i : Fin n, lam i ^ 2 * ⟪b i, x j⟫ ^ 2 := by
    rw [← b.sum_sq_inner_right]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq,
      hSb i, real_inner_smul_left, mul_pow]
  have hFsp : ∑ i ∈ tailSet, lam i ^ 2 = (∑ j ∈ Kset, ‖(B - S).toEuclideanLin (x j)‖ ^ 2) +
      ∑ i : Fin n, lam i ^ 2 * (1 - p i) := by
    rw [← bestRankApprox_frob_tail_sum lam hsing, Matrix.matrixFrobNorm_eq_tauCeti_frobenius,
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply x,
      ← hsplit fun j ↦ ‖(B - S).toEuclideanLin (x j)‖ ^ 2]
    congr 1; rw [Finset.sum_congr rfl fun j hj ↦ by rw [map_sub, LinearMap.sub_apply,
      hx_ker j (Finset.mem_filter.mp hj).2, zero_sub, norm_neg, hSx j], Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hptail i]
  let iK : Fin n := ⟨K, hKlt⟩; let iK1 : Fin n := ⟨K - 1, by omega⟩
  have hgap2 : lam iK ^ 2 < lam iK1 ^ 2 := by
    have h1 : |lam iK| < |lam iK1| := by
      simpa [iK, iK1, hsing iK, hsing iK1] using hgap hKpos hKlt
    simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg (lam iK)]) h1
  have hbal : ∑ i ∈ Kset, (1 - p i) = ∑ i ∈ tailSet, p i := by
    have := hsplit p; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      show (Kset.card : ℝ) = K by exact_mod_cast hKcard]; linarith [hpsum]
  have htb : (∑ i ∈ tailSet, lam i ^ 2) + (lam iK1 ^ 2 - lam iK ^ 2) * ∑ i ∈ tailSet, p i ≤
      ∑ i : Fin n, lam i ^ 2 * (1 - p i) := by
    have hsq {a c : Fin n} (h : a ≤ c) : lam c ^ 2 ≤ lam a ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hanti h) 2
    have h1 : lam iK1 ^ 2 * ∑ i ∈ Kset, (1 - p i) ≤ ∑ i ∈ Kset, lam i ^ 2 * (1 - p i) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (hsq (Fin.le_def.mpr (Nat.le_sub_one_of_lt (Finset.mem_filter.mp hi).2)))
        (sub_nonneg.mpr (hp1 i))
    have h2 : ∑ i ∈ tailSet, lam i ^ 2 * p i ≤ lam iK ^ 2 * ∑ i ∈ tailSet, p i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
        (hsq (Fin.le_def.mpr (Finset.mem_filter.mp hi).2)) (hp0 i)
    rw [hbal] at h1; linarith [(hsplit fun i ↦ lam i ^ 2 * (1 - p i)).symm, h1, h2,
      show ∑ i ∈ tailSet, lam i ^ 2 * (1 - p i) = (∑ i ∈ tailSet, lam i ^ 2) -
        ∑ i ∈ tailSet, lam i ^ 2 * p i by simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]]
  have hp_nn : 0 ≤ (lam iK1 ^ 2 - lam iK ^ 2) * ∑ i ∈ tailSet, p i :=
    mul_nonneg (sub_nonneg.mpr hgap2.le) (Finset.sum_nonneg fun _ _ ↦ hp0 _)
  have hK0 : ∑ j ∈ Kset, ‖(B - S).toEuclideanLin (x j)‖ ^ 2 = 0 := by
    linarith [show 0 ≤ ∑ j ∈ Kset, ‖(B - S).toEuclideanLin (x j)‖ ^ 2 by positivity]
  have hBx {j} (hj : j ∈ Kset) : B.toEuclideanLin (x j) = S.toEuclideanLin (x j) := by
    have hj0 := sq_sum_eq_zero_mem hK0 hj
    rw [map_sub, LinearMap.sub_apply] at hj0; exact sub_eq_zero.mp (norm_eq_zero.mp hj0)
  have hpt : ∀ i ∈ tailSet, p i = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ hp0 _).mp
    ((mul_eq_zero.mp (show (lam iK1 ^ 2 - lam iK ^ 2) * ∑ i ∈ tailSet, p i = 0 by
      linarith)).resolve_left (sub_ne_zero.mpr hgap2.ne'))
  have hph : ∀ i ∈ Kset, p i = 1 := fun i hi ↦ by
    have h0 : ∑ j ∈ Kset, (1 - p j) = 0 := hbal.symm ▸ Finset.sum_eq_zero hpt
    linarith [(Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sub_nonneg.mpr (hp1 j)).mp h0 i hi]
  apply Matrix.toEuclideanLin.injective; refine b.toBasis.ext fun i ↦ ?_
  simp only [OrthonormalBasis.coe_toBasis]
  have hmap (M : Matrix (Fin n) (Fin n) ℝ) (s : Finset (Fin n)) (hs : ∀ j ∉ s, ⟪x j, b i⟫ = 0) :
      M.toEuclideanLin (b i) = ∑ j ∈ s, ⟪x j, b i⟫ • M.toEuclideanLin (x j) := by
    have hb : b i = ∑ j ∈ s, ⟪x j, b i⟫ • x j := by
      conv_lhs => rw [← x.sum_repr' (b i)]
      exact (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hs j hj]).symm
    conv_lhs => rw [hb]; simp only [map_sum, map_smul]
  by_cases hi : (i : ℕ) < K
  · have hsq0 : ∑ j ∈ tailSet, ⟪x j, b i⟫ ^ 2 = 0 := by
      have ht := hptail i; rw [hph i (by simp [Kset, hi]), sub_self] at ht
      simpa [real_inner_comm (b i)] using ht
    have hs : ∀ j ∉ Kset, ⟪x j, b i⟫ = 0 :=
      fun j hj ↦ sq_sum_eq_zero_mem hsq0 (by simpa [tailSet, Kset] using hj)
    rw [hact i, ite_eq_left_iff.mpr fun h ↦ absurd hi h, ← hSb i, hmap S Kset hs, hmap B Kset hs]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hBx hj]
  · have hs : ∀ j ∉ tailSet, ⟪x j, b i⟫ = 0 := fun j hj ↦ by
      rw [real_inner_comm]; exact sq_sum_eq_zero_mem (hpt i (by simp [tailSet, not_lt.mp hi]))
        (by simpa [Kset, tailSet] using hj)
    rw [hact i, ite_eq_right_iff.mpr fun h ↦ absurd h hi, hmap B tailSet hs]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      rw [hx_ker j (Finset.mem_filter.mp hj).2, smul_zero]).symm
/-- Rank-reduced $K$-means equivalence directly for `Matrix.bestRankApprox K S`. -/
theorem lem_rank_bestRankApprox {n K : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (hKn : K ≤ n) (hgap : 0 < K → K < n →
      S.toEuclideanLin.singularValues K < S.toEuclideanLin.singularValues (K - 1))
    (huniq : ∀ σ₁ σ₂ : Fin n → Fin K, IsOptimalKMeansPartition (Matrix.bestRankApprox K S) σ₁ →
      IsOptimalKMeansPartition (Matrix.bestRankApprox K S) σ₂ →
      ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σ₁ i) = σ₂ i) :
    ∃ U_K : Matrix (Fin n) (Fin K) ℝ, U_Kᵀ * U_K = 1 ∧
      (∀ c : Fin K, ∃ lam : ℝ, S *ᵥ (fun i ↦ U_K i c) = lam • (fun i ↦ U_K i c)) ∧
      U_K * (U_Kᵀ * S) = Matrix.bestRankApprox K S ∧
      (∀ (σBar : Fin n → Fin K) (θBar : Fin K → EuclideanSpace ℝ (Fin K))
        (σHat : Fin n → Fin K) (cHat : Fin K → EuclideanSpace ℝ (Fin n)),
        IsKMeansMinimizer (U_Kᵀ * S) σBar θBar →
        IsKMeansMinimizer (Matrix.bestRankApprox K S) σHat cHat →
        ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σBar i) = σHat i) := by
  obtain ⟨U_K, hU, hcol, heq⟩ :=
    exists_topEigenvectors_eq_bestRankApprox_of_singularValue_gap hS hKn hgap
  refine ⟨U_K, hU, hcol, heq, fun σBar θBar σHat cHat hQ hSK ↦ ?_⟩
  rw [← heq] at hSK huniq; exact lem_rank hU S hQ hSK huniq

private lemma clusterWCSS_centroid_mul_card_eq_sum_sq {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (x : ι → E) :
    2 * (s.card : ℝ) * clusterWCSS s x (s.centroid ℝ x) =
      ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 := by
  by_cases hs : s.Nonempty
  · let c := s.centroid ℝ x
    have hexp (i j : ι) : ‖x i - x j‖ ^ 2 =
        ‖x i - c‖ ^ 2 + ‖x j - c‖ ^ 2 - 2 * ⟪x i - c, x j - c⟫ := by
      rw [show x i - x j = (x i - c) - (x j - c) by abel, norm_sub_sq_real]; ring
    have hzero : ∑ i ∈ s, (x i - c) = 0 := s.sum_sub_centroid ℝ hs x
    have hcross : ∑ i ∈ s, ∑ j ∈ s, ⟪x i - c, x j - c⟫ = 0 := by
      simp_rw [← inner_sum, hzero, inner_zero_right, Finset.sum_const_zero]
    calc 2 * (s.card : ℝ) * clusterWCSS s x c
        = (∑ _ ∈ s, ∑ j ∈ s, ‖x j - c‖ ^ 2) + (∑ i ∈ s, ∑ _ ∈ s, ‖x i - c‖ ^ 2) -
            2 * ∑ i ∈ s, ∑ j ∈ s, ⟪x i - c, x j - c⟫ := by
          rw [hcross, mul_zero, sub_zero, Finset.sum_const, nsmul_eq_mul]
          simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← clusterWCSS_apply]; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, (‖x i - c‖ ^ 2 + ‖x j - c‖ ^ 2 - 2 * ⟪x i - c, x j - c⟫) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = ∑ i ∈ s, ∑ j ∈ s, ‖x i - x j‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hexp i j).symm
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp

private lemma singularValues_eq_abs_of_eigenvectorBasis {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ)
    (hanti : Antitone fun k : Fin n ↦ |lam k|)
    (hSb : ∀ k : Fin n, S.toEuclideanLin (b k) = lam k • b k) (k : Fin n) :
    S.toEuclideanLin.singularValues (k : ℕ) = |lam k| := by
  have hc : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let b' := b.reindex (finCongr hc.symm)
  have hanti_sq : Antitone fun j ↦ lam (finCongr hc j) ^ 2 := fun _ _ hij ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
      (hanti (Fin.le_def.mpr (by simpa using hij))) 2
  have heig' (j) : (LinearMap.adjoint S.toEuclideanLin ∘ₗ S.toEuclideanLin) (b' j) =
      (lam (finCongr hc j) ^ 2) • b' j := by
    have hSv : S.toEuclideanLin (b' j) = lam (finCongr hc j) • b' j := by
      simpa [b'] using hSb (finCongr hc j)
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hS.eq, hSv,
      map_smul, hSv, smul_smul, ← sq]
  have hsq := S.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b' hanti_sq
    heig' (finCongr hc.symm k)
  rw [show finCongr hc (finCongr hc.symm k) = k from by ext; rfl] at hsq
  exact (sq_eq_sq₀ (S.toEuclideanLin.singularValues_nonneg _) (abs_nonneg _)).mp
    (by simpa [sq_abs] using hsq)

/-- Counterexample showing `lem:rank` (`main.tex:1039-1054`) requires optimal $K$-means partition
uniqueness up to `Equiv.Perm (Fin K)` (`huniq`), even when `S` is Hermitian, `0 < K < n`, `hgap`
holds strictly, and `U_K * (U_Kᵀ * S) = Matrix.bestRankApprox K S`. -/
theorem lem_rank_counterexample_without_huniq :
    ∃ (n K : ℕ) (S : Matrix (Fin n) (Fin n) ℝ) (U_K : Matrix (Fin n) (Fin K) ℝ),
      0 < K ∧ K < n ∧ S.IsHermitian ∧ U_Kᵀ * U_K = 1 ∧
      (∀ c : Fin K, ∃ lam : ℝ, |lam| = S.toEuclideanLin.singularValues (c : ℕ) ∧
        S *ᵥ (fun i ↦ U_K i c) = lam • (fun i ↦ U_K i c)) ∧
      S.toEuclideanLin.singularValues K < S.toEuclideanLin.singularValues (K - 1) ∧
      U_K * (U_Kᵀ * S) = Matrix.bestRankApprox K S ∧
      ∃ (σBar : Fin n → Fin K) (θBar : Fin K → EuclideanSpace ℝ (Fin K))
        (σHat : Fin n → Fin K) (cHat : Fin K → EuclideanSpace ℝ (Fin n)),
        IsKMeansMinimizer (U_Kᵀ * S) σBar θBar ∧
        IsKMeansMinimizer (Matrix.bestRankApprox K S) σHat cHat ∧
        ¬ ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σBar i) = σHat i := by
  let u₀ : Fin 4 → ℝ := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
  let u₁ : Fin 4 → ℝ := ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]
  let u₂ : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2]
  let u₃ : Fin 4 → ℝ := ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]
  let U_K : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of fun i c ↦ if c = 0 then u₀ i else u₁ i
  let S : Matrix (Fin 4) (Fin 4) ℝ := (2 : ℝ) • (U_K * U_Kᵀ)
  have hS : S.IsHermitian := by
    ext i j
    simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  have hU : U_Kᵀ * U_K = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U_K, Matrix.mul_apply, Fin.sum_univ_four, u₀, u₁] <;> norm_num
  have hUK_eq : U_K * (U_Kᵀ * S) = S := by
    calc U_K * (U_Kᵀ * S) = (2 : ℝ) • (U_K * ((U_Kᵀ * U_K) * U_Kᵀ)) := by
          simp [S, Matrix.mul_smul, Matrix.mul_assoc]
      _ = S := by rw [hU, Matrix.one_mul]
  have hrank : S.rank ≤ 2 := by
    rw [show S = ((2 : ℝ) • U_K) * U_Kᵀ by simp [S, Matrix.smul_mul]]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using ((2 : ℝ) • U_K).rank_le_card_width)
  have hbest : U_K * (U_Kᵀ * S) = Matrix.bestRankApprox 2 S :=
    hUK_eq.trans (Matrix.bestRankApprox_eq_self_of_rank_le hrank).symm
  let uVec : Fin 4 → EuclideanSpace ℝ (Fin 4) :=
    ![WithLp.toLp 2 u₀, WithLp.toLp 2 u₁, WithLp.toLp 2 u₂, WithLp.toLp 2 u₃]
  have hu_ortho : Orthonormal ℝ uVec := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;>
      simp only [uVec, PiLp.inner_apply, Fin.sum_univ_four, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, u₀, u₁, u₂, u₃, ↓reduceIte,
        Fin.zero_eta, Fin.isValue, Fin.reduceFinMk, Fin.reduceEq] <;> norm_num
  let b := (basisOfOrthonormalOfCardEqFinrank hu_ortho
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).toOrthonormalBasis
    (by convert hu_ortho; ext j; simp)
  let lam : Fin 4 → ℝ := ![2, 2, 0, 0]
  have hSb (k : Fin 4) : S.toEuclideanLin (b k) = lam k • b k := by
    have hbk : ⇑(b k) = ⇑(uVec k) := by simp [b]
    have hmul (c : Fin 2) : (U_Kᵀ *ᵥ ⇑(uVec k)) c = if (k : ℕ) = (c : ℕ) then 1 else 0 := by
      fin_cases k <;> fin_cases c <;>
        simp [U_K, uVec, Matrix.mulVec, dotProduct, Fin.sum_univ_four, u₀, u₁, u₂, u₃] <;> norm_num
    have hSvec (v : Fin 4 → ℝ) (i : Fin 4) :
        (S *ᵥ v) i = 2 * ∑ c : Fin 2, U_K i c * (U_Kᵀ *ᵥ v) c := by
      calc (S *ᵥ v) i
          = ∑ j : Fin 4, 2 * ((∑ c : Fin 2, U_K i c * U_K j c) * v j) := by
            simp only [S, Matrix.mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
              Matrix.mul_apply, Matrix.transpose_apply]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_assoc]
        _ = 2 * ∑ j : Fin 4, ∑ c : Fin 2, U_K i c * (U_K j c * v j) := by
            rw [← Finset.mul_sum]
            exact congrArg (2 * ·) (Finset.sum_congr rfl fun j _ ↦ by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ ↦ by ring)
        _ = 2 * ∑ c : Fin 2, U_K i c * (U_Kᵀ *ᵥ v) c := by
            rw [Finset.sum_comm]
            exact congrArg (2 * ·) (Finset.sum_congr rfl fun c _ ↦ by
              rw [← Finset.mul_sum]; rfl)
    ext i
    change (S *ᵥ ⇑(b k)) i = lam k * (b k) i
    rw [hbk, hSvec]; simp_rw [hmul]
    fin_cases k <;> fin_cases i <;>
      simp [Fin.sum_univ_two, lam, U_K, uVec, u₀, u₁, u₂, u₃]
  have hanti : Antitone fun k : Fin 4 ↦ |lam k| := by
    intro a b hab; fin_cases a <;> fin_cases b <;>
      simp [lam, Fin.le_iff_val_le_val] at hab ⊢
  have hsing (k : Fin 4) : S.toEuclideanLin.singularValues (k : ℕ) = |lam k| :=
    singularValues_eq_abs_of_eigenvectorBasis hS b lam hanti hSb k
  have hgap : S.toEuclideanLin.singularValues 2 < S.toEuclideanLin.singularValues 1 := by
    rw [show (2 : ℕ) = ((2 : Fin 4) : ℕ) from rfl, show (1 : ℕ) = ((1 : Fin 4) : ℕ) from rfl,
      hsing 2, hsing 1]; norm_num [lam]
  have hcol (c : Fin 2) : ∃ l : ℝ, |l| = S.toEuclideanLin.singularValues (c : ℕ) ∧
      S *ᵥ (fun i ↦ U_K i c) = l • (fun i ↦ U_K i c) := by
    let k : Fin 4 := Fin.castLE (by decide : 2 ≤ 4) c
    refine ⟨lam k, (hsing k).symm, ?_⟩
    have hbk : ⇑(b k) = fun i ↦ U_K i c := by
      ext i; fin_cases c <;> simp [b, uVec, k, U_K]
    ext i; rw [← hbk]; exact congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ ⇑v) (hSb k)) i
  let Q : Matrix (Fin 2) (Fin 4) ℝ := U_Kᵀ * S
  have hQ_eq : Q = (2 : ℝ) • U_Kᵀ := by
    simp only [Q, S, Matrix.mul_smul, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hpair_ge (i j : Fin 4) (hij : i ≠ j) : 4 ≤ ‖colVec Q i - colVec Q j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp only [ne_eq, not_true_eq_false] at hij <;>
      simp [hQ_eq, colVec_apply, U_K, u₀, u₁, Real.norm_eq_abs, sq_abs] <;> norm_num
  have hcost_ge (τ : Fin 4 → Fin 2) : 4 ≤ kmeansPartitionCost Q τ := by
    rw [kmeansPartitionCost_def]; dsimp only; rw [partitionWCSS_apply, Fin.sum_univ_two]
    let s0 := voronoiCluster Finset.univ τ 0
    let s1 := voronoiCluster Finset.univ τ 1
    have hcard : s0.card + s1.card = 4 := by
      have hp := (isClusterPartition_voronoiCluster (S := Finset.univ)
        (C := (Finset.univ : Finset (Fin 2))) (assign := τ) fun _ _ ↦ Finset.mem_univ _).card_sum
      simpa [Fin.sum_univ_two, s0, s1] using hp
    have hcl_ge (s : Finset (Fin 4)) (hs : s.Nonempty) :
        2 * (s.card : ℝ) - 2 ≤ clusterWCSS s (colVec Q) (s.centroid ℝ (colVec Q)) := by
      have hsum_ge : 4 * (s.card : ℝ) * ((s.card : ℝ) - 1) ≤
          ∑ i ∈ s, ∑ j ∈ s, ‖colVec Q i - colVec Q j‖ ^ 2 := by
        calc 4 * (s.card : ℝ) * ((s.card : ℝ) - 1)
            = ∑ i ∈ s, ∑ _ ∈ s.erase i, (4 : ℝ) := by
              have hsc (i : Fin 4) (hi : i ∈ s) : ((s.erase i).card : ℝ) = (s.card : ℝ) - 1 := by
                rw [Finset.card_erase_of_mem hi, Nat.cast_sub (Finset.card_pos.mpr hs)]; simp
              simp_rw [Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl fun i hi ↦ by rw [hsc i hi]]
              simp [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ i ∈ s, ∑ j ∈ s.erase i, ‖colVec Q i - colVec Q j‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦
                hpair_ge i j (Finset.ne_of_mem_erase hj).symm
          _ ≤ ∑ i ∈ s, ∑ j ∈ s, ‖colVec Q i - colVec Q j‖ ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
      have hmul := clusterWCSS_centroid_mul_card_eq_sum_sq s (colVec Q)
      have hs_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
      nlinarith
    by_cases h0 : s0.Nonempty <;> by_cases h1 : s1.Nonempty
    · have hc0 := hcl_ge s0 h0; have hc1 := hcl_ge s1 h1
      have hcs : (s0.card : ℝ) + (s1.card : ℝ) = 4 := by exact_mod_cast hcard
      change 4 ≤ clusterWCSS s0 (colVec Q) (s0.centroid ℝ (colVec Q)) +
          clusterWCSS s1 (colVec Q) (s1.centroid ℝ (colVec Q))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.card_empty, add_zero] at hcard
      have hc0 := hcl_ge s0 (Finset.card_pos.mp (by omega))
      have hnn := clusterWCSS_nonneg s1 (colVec Q) (s1.centroid ℝ (colVec Q))
      have hc0' : (s0.card : ℝ) = 4 := by exact_mod_cast hcard
      change 4 ≤ clusterWCSS s0 (colVec Q) (s0.centroid ℝ (colVec Q)) +
          clusterWCSS s1 (colVec Q) (s1.centroid ℝ (colVec Q))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.card_empty, zero_add] at hcard
      have hc1 := hcl_ge s1 (Finset.card_pos.mp (by omega))
      have hnn := clusterWCSS_nonneg s0 (colVec Q) (s0.centroid ℝ (colVec Q))
      have hc1' : (s1.card : ℝ) = 4 := by exact_mod_cast hcard
      change 4 ≤ clusterWCSS s0 (colVec Q) (s0.centroid ℝ (colVec Q)) +
          clusterWCSS s1 (colVec Q) (s1.centroid ℝ (colVec Q))
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp h0, Finset.not_nonempty_iff_eq_empty.mp h1] at hcard
      simp at hcard
  let σBar : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let θBar : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
  have hw_bar :
      partitionWCSS Finset.univ (voronoiCluster Finset.univ σBar) (colVec Q) θBar = 4 := by
    rw [partitionWCSS_apply, Fin.sum_univ_two]
    have hs0 : voronoiCluster Finset.univ σBar 0 = {0, 1} := by decide
    have hs1 : voronoiCluster Finset.univ σBar 1 = {2, 3} := by decide
    rw [hs0, hs1, clusterWCSS_apply, clusterWCSS_apply, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, hQ_eq, colVec_apply, θBar, U_K, u₀, u₁, Real.norm_eq_abs, sq_abs]
    norm_num
  have hmin_bar : IsKMeansMinimizer Q σBar θBar := fun τ θ' ↦ by
    calc partitionWCSS Finset.univ (voronoiCluster Finset.univ σBar) (colVec Q) θBar = 4 := hw_bar
      _ ≤ kmeansPartitionCost Q τ := hcost_ge τ
      _ ≤ partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec Q) θ' :=
          kmeansPartitionCost_le_partitionWCSS Q τ θ'
  let σHat : Fin 4 → Fin 2 := ![0, 1, 0, 1]
  let θHat : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
  have hw_hat :
      partitionWCSS Finset.univ (voronoiCluster Finset.univ σHat) (colVec Q) θHat = 4 := by
    rw [partitionWCSS_apply, Fin.sum_univ_two]
    have hs0 : voronoiCluster Finset.univ σHat 0 = {0, 2} := by decide
    have hs1 : voronoiCluster Finset.univ σHat 1 = {1, 3} := by decide
    rw [hs0, hs1, clusterWCSS_apply, clusterWCSS_apply, Finset.sum_pair (by decide),
      Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, hQ_eq, colVec_apply, θHat, U_K, u₀, u₁, Real.norm_eq_abs, sq_abs]
    norm_num
  have hmin_hat_Q : IsKMeansMinimizer Q σHat θHat := fun τ θ' ↦ by
    calc partitionWCSS Finset.univ (voronoiCluster Finset.univ σHat) (colVec Q) θHat = 4 := hw_hat
      _ ≤ kmeansPartitionCost Q τ := hcost_ge τ
      _ ≤ partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec Q) θ' :=
          kmeansPartitionCost_le_partitionWCSS Q τ θ'
  have hmin_hat : IsKMeansMinimizer (Matrix.bestRankApprox 2 S) σHat
      (fun k ↦ U_K.toEuclideanLin (θHat k)) := by
    rw [← hbest]
    exact (isKMeansMinimizer_mul_iff hU Q σHat θHat).mp hmin_hat_Q
  refine ⟨4, 2, S, U_K, by decide, by decide, hS, hU, hcol, hgap, hbest,
    σBar, θBar, σHat, fun k ↦ U_K.toEuclideanLin (θHat k), hmin_bar, hmin_hat, ?_⟩
  rintro ⟨perm, hperm⟩
  have h0 : perm 0 = 0 := by simpa [σBar, σHat] using hperm 0
  have h1 : perm 0 = 1 := by simpa [σBar, σHat] using hperm 1
  exact absurd (h0.symm.trans h1) (by decide)

private lemma unique_two_means_three {Q : Matrix (Fin 2) (Fin 3) ℝ} {σ₀ : Fin 3 → Fin 2}
    {θ₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)} {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hσa : σ₀ a = 0) (hσb : σ₀ b = 1) (hσc : σ₀ c = 1)
    (hw : partitionWCSS Finset.univ (voronoiCluster Finset.univ σ₀) (colVec Q) θ₀ = 1 / 50)
    (hdb : 34 / 25 ≤ ‖colVec Q a - colVec Q b‖ ^ 2)
    (hdc : 34 / 25 ≤ ‖colVec Q a - colVec Q c‖ ^ 2)
    (hbc_dist : 1 / 25 ≤ ‖colVec Q b - colVec Q c‖ ^ 2) :
    IsKMeansMinimizer Q σ₀ θ₀ ∧
      ∀ τ : Fin 3 → Fin 2, IsOptimalKMeansPartition Q τ →
        ∃ perm : Equiv.Perm (Fin 2), ∀ i, perm (σ₀ i) = τ i := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
    ext i; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;>
      simp at hab hac hbc ⊢
  have htwo_sum {s : Finset (Fin 3)} {x y : Fin 3} (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) :
      2 * ‖colVec Q x - colVec Q y‖ ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, ‖colVec Q i - colVec Q j‖ ^ 2 := by
    have hterm1 : ‖colVec Q x - colVec Q y‖ ^ 2 ≤ ∑ j ∈ s, ‖colVec Q x - colVec Q j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖colVec Q x - colVec Q j‖) hy
    have hterm2 : ‖colVec Q y - colVec Q x‖ ^ 2 ≤ ∑ j ∈ s, ‖colVec Q y - colVec Q j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖colVec Q y - colVec Q j‖) hx
    rw [norm_sub_rev] at hterm2
    have hsub : ({x, y} : Finset (Fin 3)) ⊆ s := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hxy_sum : (∑ j ∈ s, ‖colVec Q x - colVec Q j‖ ^ 2) +
          (∑ j ∈ s, ‖colVec Q y - colVec Q j‖ ^ 2) ≤
        ∑ i ∈ s, ∑ j ∈ s, ‖colVec Q i - colVec Q j‖ ^ 2 := by
      rw [← Finset.sum_pair (f := fun i ↦ ∑ j ∈ s, ‖colVec Q i - colVec Q j‖ ^ 2) hxy]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hcost_gt {τ : Fin 3 → Fin 2} {x y : Fin 3} (hxy : x ≠ y) (heq : τ x = τ y)
      (hd : 34 / 25 ≤ ‖colVec Q x - colVec Q y‖ ^ 2) : 1 / 50 < kmeansPartitionCost Q τ := by
    have hx : x ∈ voronoiCluster Finset.univ τ (τ x) := by simp [voronoiCluster_apply]
    have hy : y ∈ voronoiCluster Finset.univ τ (τ x) := by simp [voronoiCluster_apply, heq]
    have hcard_le : (voronoiCluster Finset.univ τ (τ x)).card ≤ 3 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
    have hcard_pos : 0 < (voronoiCluster Finset.univ τ (τ x)).card := Finset.card_pos.mpr ⟨x, hx⟩
    have h2le := htwo_sum hxy hx hy
    have hmul := clusterWCSS_centroid_mul_card_eq_sum_sq
      (voronoiCluster Finset.univ τ (τ x)) (colVec Q)
    have hcl_ge : 34 / 75 ≤ clusterWCSS (voronoiCluster Finset.univ τ (τ x)) (colVec Q)
        ((voronoiCluster Finset.univ τ (τ x)).centroid ℝ (colVec Q)) := by
      have hcs : ((voronoiCluster Finset.univ τ (τ x)).card : ℝ) ≤ 3 := by exact_mod_cast hcard_le
      have hcp : (0 : ℝ) < (voronoiCluster Finset.univ τ (τ x)).card :=
        Nat.cast_pos.mpr hcard_pos
      have hcl_nn := clusterWCSS_nonneg (voronoiCluster Finset.univ τ (τ x)) (colVec Q)
        ((voronoiCluster Finset.univ τ (τ x)).centroid ℝ (colVec Q))
      nlinarith
    have hle_cost :
        clusterWCSS (voronoiCluster Finset.univ τ (τ x)) (colVec Q)
          ((voronoiCluster Finset.univ τ (τ x)).centroid ℝ (colVec Q)) ≤
          kmeansPartitionCost Q τ := by
      rw [kmeansPartitionCost_def]; dsimp only; rw [partitionWCSS_apply]
      exact Finset.single_le_sum (f := fun k ↦ clusterWCSS (voronoiCluster Finset.univ τ k)
        (colVec Q) ((voronoiCluster Finset.univ τ k).centroid ℝ (colVec Q)))
        (fun _ _ ↦ clusterWCSS_nonneg _ _ _) (Finset.mem_univ (τ x))
    linarith
  have hσ₀_ge : 1 / 50 ≤ kmeansPartitionCost Q σ₀ := by
    have hs₁_eq : voronoiCluster Finset.univ σ₀ 1 = {b, c} := by
      ext i; simp only [voronoiCluster_apply, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      have hi : i = a ∨ i = b ∨ i = c := by
        have := Finset.mem_univ i; rw [huniv] at this; simpa using this
      rcases hi with rfl | rfl | rfl
      · simp [hσa, hab, hac]
      · simp [hσb]
      · simp [hσc]
    have hcard₁ : (voronoiCluster Finset.univ σ₀ 1).card = 2 := by
      rw [hs₁_eq, Finset.card_pair hbc]
    have hb₁ : b ∈ voronoiCluster Finset.univ σ₀ 1 := by simp [voronoiCluster_apply, hσb]
    have hc₁ : c ∈ voronoiCluster Finset.univ σ₀ 1 := by simp [voronoiCluster_apply, hσc]
    have h2le := htwo_sum hbc hb₁ hc₁
    have hmul := clusterWCSS_centroid_mul_card_eq_sum_sq (voronoiCluster Finset.univ σ₀ 1)
      (colVec Q)
    rw [hcard₁] at hmul
    push_cast at hmul
    have hcl_ge : 1 / 50 ≤ clusterWCSS (voronoiCluster Finset.univ σ₀ 1) (colVec Q)
        ((voronoiCluster Finset.univ σ₀ 1).centroid ℝ (colVec Q)) := by linarith
    have hle_cost :
        clusterWCSS (voronoiCluster Finset.univ σ₀ 1) (colVec Q)
          ((voronoiCluster Finset.univ σ₀ 1).centroid ℝ (colVec Q)) ≤
          kmeansPartitionCost Q σ₀ := by
      rw [kmeansPartitionCost_def]; dsimp only; rw [partitionWCSS_apply]
      exact Finset.single_le_sum (f := fun k ↦ clusterWCSS (voronoiCluster Finset.univ σ₀ k)
        (colVec Q) ((voronoiCluster Finset.univ σ₀ k).centroid ℝ (colVec Q)))
        (fun _ _ ↦ clusterWCSS_nonneg _ _ _) (Finset.mem_univ 1)
    exact hcl_ge.trans hle_cost
  have hperm_ab {τ : Fin 3 → Fin 2} (h1 : τ a ≠ τ b) :
      (if τ a = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 0 = τ a ∧
      (if τ a = 0 then (1 : Equiv.Perm (Fin 2)) else Equiv.swap 0 1) 1 = τ b := by
    by_cases hta : τ a = 0
    · have htb : τ b = 1 := by ext; have := Fin.isLt (τ b); omega
      simp [hta, htb]
    · have hta1 : τ a = 1 := by ext; have := Fin.isLt (τ a); omega
      have htb : τ b = 0 := by ext; have := Fin.isLt (τ b); omega
      simp [hta1, htb]
  have hopt_σ₀ : ∀ τ : Fin 3 → Fin 2, 1 / 50 ≤ kmeansPartitionCost Q τ := by
    intro τ
    by_cases h1 : τ a = τ b
    · exact (hcost_gt hab h1 hdb).le
    · by_cases h2 : τ a = τ c
      · exact (hcost_gt hac h2 hdc).le
      · have hτbc : τ b = τ c := by
          have ha := Fin.isLt (τ a); have hb := Fin.isLt (τ b); have hc := Fin.isLt (τ c)
          ext; omega
        let perm : Equiv.Perm (Fin 2) := if τ a = 0 then 1 else Equiv.swap 0 1
        obtain ⟨hperm0, hperm1⟩ := hperm_ab h1
        have heq_part : ∀ k, voronoiCluster Finset.univ τ (perm k) =
            voronoiCluster Finset.univ σ₀ k := by
          intro k; ext i
          simp only [voronoiCluster_apply, Finset.mem_filter, Finset.mem_univ, true_and]
          have hi : i = a ∨ i = b ∨ i = c := by
            have := Finset.mem_univ i; rw [huniv] at this; simpa using this
          fin_cases k <;> rcases hi with rfl | rfl | rfl
          · simp [perm, hperm0, hσa]
          · simp [perm, hperm0, hσb, Ne.symm h1]
          · simp [perm, hperm0, hσc, Ne.symm h2]
          · simp [perm, hperm1, hσa, h1]
          · simp [perm, hperm1, hσb]
          · simp [perm, hperm1, hσc, hτbc]
        have hperm_cost : kmeansPartitionCost Q τ = kmeansPartitionCost Q σ₀ := by
          simp_rw [kmeansPartitionCost_def, partitionWCSS_apply]
          exact (Finset.sum_equiv perm (fun _ ↦ by simp) fun k _ ↦ by rw [heq_part k]).symm
        exact hperm_cost ▸ hσ₀_ge
  have hmin : IsKMeansMinimizer Q σ₀ θ₀ := fun τ θ' ↦ by
    calc partitionWCSS Finset.univ (voronoiCluster Finset.univ σ₀) (colVec Q) θ₀ = 1 / 50 := hw
      _ ≤ kmeansPartitionCost Q τ := hopt_σ₀ τ
      _ ≤ partitionWCSS Finset.univ (voronoiCluster Finset.univ τ) (colVec Q) θ' :=
          kmeansPartitionCost_le_partitionWCSS Q τ θ'
  refine ⟨hmin, fun τ hτ ↦ ?_⟩
  have hcost_le : kmeansPartitionCost Q τ ≤ 1 / 50 :=
    (hτ σ₀).trans ((kmeansPartitionCost_le_partitionWCSS Q σ₀ θ₀).trans_eq hw)
  have h1 : τ a ≠ τ b := fun heq ↦ absurd (hcost_gt hab heq hdb) (not_lt_of_ge hcost_le)
  have h2 : τ a ≠ τ c := fun heq ↦ absurd (hcost_gt hac heq hdc) (not_lt_of_ge hcost_le)
  have hτbc : τ b = τ c := by
    have ha := Fin.isLt (τ a); have hb := Fin.isLt (τ b); have hc := Fin.isLt (τ c); ext; omega
  obtain ⟨hp0, hp1⟩ := hperm_ab h1
  refine ⟨if τ a = 0 then 1 else Equiv.swap 0 1, fun i ↦ ?_⟩
  have hi : i = a ∨ i = b ∨ i = c := by
    have := Finset.mem_univ i; rw [huniv] at this; simpa using this
  rcases hi with hia | hib | hic
  · rw [hia, hσa, hp0]
  · rw [hib, hσb, hp1]
  · rw [hic, hσc, hp1, hτbc]

/-- Counterexample showing `exists_topEigenvectors_eq_bestRankApprox_of_singularValue_gap` and
`lem_rank_bestRankApprox` (`main.tex:1039-1054`) require the singular-value gap `hgap` when
`0 < K < n`, even when `U_K * (U_Kᵀ * S)` has a unique optimal $K$-means partition up to
`Equiv.Perm (Fin K)`. -/
theorem lem_rank_counterexample_without_hgap :
    ∃ (n K : ℕ) (S : Matrix (Fin n) (Fin n) ℝ),
      0 < K ∧ K < n ∧ S.IsHermitian ∧
      S.toEuclideanLin.singularValues K = S.toEuclideanLin.singularValues (K - 1) ∧
      ∃ U_K : Matrix (Fin n) (Fin K) ℝ, U_Kᵀ * U_K = 1 ∧
        (∀ c : Fin K, ∃ lam : ℝ, |lam| = S.toEuclideanLin.singularValues (c : ℕ) ∧
          S *ᵥ (fun i ↦ U_K i c) = lam • (fun i ↦ U_K i c)) ∧
        U_K * (U_Kᵀ * S) ≠ Matrix.bestRankApprox K S ∧
        (∀ σ₁ σ₂ : Fin n → Fin K, IsOptimalKMeansPartition (U_K * (U_Kᵀ * S)) σ₁ →
          IsOptimalKMeansPartition (U_K * (U_Kᵀ * S)) σ₂ →
          ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σ₁ i) = σ₂ i) ∧
        ∃ (σBar : Fin n → Fin K) (θBar : Fin K → EuclideanSpace ℝ (Fin K))
          (σHat : Fin n → Fin K) (cHat : Fin K → EuclideanSpace ℝ (Fin n)),
          IsKMeansMinimizer (U_Kᵀ * S) σBar θBar ∧
          IsKMeansMinimizer (Matrix.bestRankApprox K S) σHat cHat ∧
          ¬ ∃ perm : Equiv.Perm (Fin K), ∀ i, perm (σBar i) = σHat i := by
  let S : Matrix (Fin 3) (Fin 3) ℝ := 1
  have hS : S.IsHermitian := by ext i j; simp [S, Matrix.one_apply, eq_comm]
  let eVec : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun k ↦ WithLp.toLp 2 (Pi.single k 1)
  have he_ortho : Orthonormal ℝ eVec := by
    rw [orthonormal_iff_ite]; intro a b
    fin_cases a <;> fin_cases b <;> simp [eVec, PiLp.inner_apply]
  let b := (basisOfOrthonormalOfCardEqFinrank he_ortho
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])).toOrthonormalBasis
    (by convert he_ortho; ext j; simp)
  have hSb (k : Fin 3) : S.toEuclideanLin (b k) = (1 : ℝ) • b k := by
    ext i; simp [S, Matrix.toLpLin_one]
  have hsing (k : Fin 3) : S.toEuclideanLin.singularValues (k : ℕ) = 1 := by
    simpa using singularValues_eq_abs_of_eigenvectorBasis hS b (fun _ ↦ 1) antitone_const hSb k
  have hno_gap : S.toEuclideanLin.singularValues 2 = S.toEuclideanLin.singularValues 1 := by
    rw [show (2 : ℕ) = ((2 : Fin 3) : ℕ) from rfl, show (1 : ℕ) = ((1 : Fin 3) : ℕ) from rfl,
      hsing 2, hsing 1]
  let U₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![ ![1, 0], ![0, 3 / 5], ![0, 4 / 5] ]
  let U₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![ ![0, 3 / 5], ![0, 4 / 5], ![1, 0] ]
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U₁, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hU₂ : U₂ᵀ * U₂ = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [U₂, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  have hcol₁ (c : Fin 2) : ∃ l : ℝ, |l| = S.toEuclideanLin.singularValues (c : ℕ) ∧
      S *ᵥ (fun i ↦ U₁ i c) = l • (fun i ↦ U₁ i c) :=
    ⟨1, by simpa using (hsing (Fin.castLE (by decide : 2 ≤ 3) c)).symm, by simp [S]⟩
  have hcol₂ (c : Fin 2) : ∃ l : ℝ, |l| = S.toEuclideanLin.singularValues (c : ℕ) ∧
      S *ᵥ (fun i ↦ U₂ i c) = l • (fun i ↦ U₂ i c) :=
    ⟨1, by simpa using (hsing (Fin.castLE (by decide : 2 ≤ 3) c)).symm, by simp [S]⟩
  let σ₁ : Fin 3 → Fin 2 := ![0, 1, 1]
  let θ₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 7 / 10]]
  have hw₁ : partitionWCSS Finset.univ (voronoiCluster Finset.univ σ₁) (colVec (U₁ᵀ * S)) θ₁ =
      1 / 50 := by
    rw [Matrix.mul_one, partitionWCSS_apply, Fin.sum_univ_two]
    have hs0 : voronoiCluster Finset.univ σ₁ 0 = {0} := by decide
    have hs1 : voronoiCluster Finset.univ σ₁ 1 = {1, 2} := by decide
    rw [hs0, hs1, clusterWCSS_apply, clusterWCSS_apply, Finset.sum_singleton,
      Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, colVec_apply, θ₁, U₁]
    norm_num
  have hdb₁ : 34 / 25 ≤ ‖colVec (U₁ᵀ * S) 0 - colVec (U₁ᵀ * S) 1‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₁]; norm_num
  have hdc₁ : 34 / 25 ≤ ‖colVec (U₁ᵀ * S) 0 - colVec (U₁ᵀ * S) 2‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₁]; norm_num
  have hbc₁ : 1 / 25 ≤ ‖colVec (U₁ᵀ * S) 1 - colVec (U₁ᵀ * S) 2‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₁]; norm_num
  obtain ⟨hmin₁, huniq₁_Q⟩ := unique_two_means_three (Q := U₁ᵀ * S) (σ₀ := σ₁) (θ₀ := θ₁)
    (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) rfl rfl rfl
    hw₁ hdb₁ hdc₁ hbc₁
  have huniq₁ : ∀ τ₁ τ₂ : Fin 3 → Fin 2, IsOptimalKMeansPartition (U₁ * (U₁ᵀ * S)) τ₁ →
      IsOptimalKMeansPartition (U₁ * (U₁ᵀ * S)) τ₂ →
      ∃ perm : Equiv.Perm (Fin 2), ∀ i, perm (τ₁ i) = τ₂ i := by
    intro τ₁ τ₂ hτ₁ hτ₂
    rw [← isOptimalKMeansPartition_mul_iff hU₁ (U₁ᵀ * S)] at hτ₁ hτ₂
    obtain ⟨p₁, hp₁⟩ := huniq₁_Q τ₁ hτ₁; obtain ⟨p₂, hp₂⟩ := huniq₁_Q τ₂ hτ₂
    exact ⟨p₂ * p₁⁻¹, fun i ↦ by
      rw [Equiv.Perm.mul_apply, ← hp₁ i]
      exact (congrArg p₂ (p₁.symm_apply_apply (σ₁ i))).trans (hp₂ i)⟩
  let σ₂ : Fin 3 → Fin 2 := ![1, 1, 0]
  let θ₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 7 / 10]]
  have hw₂ : partitionWCSS Finset.univ (voronoiCluster Finset.univ σ₂) (colVec (U₂ᵀ * S)) θ₂ =
      1 / 50 := by
    rw [Matrix.mul_one, partitionWCSS_apply, Fin.sum_univ_two]
    have hs0 : voronoiCluster Finset.univ σ₂ 0 = {2} := by decide
    have hs1 : voronoiCluster Finset.univ σ₂ 1 = {0, 1} := by decide
    rw [hs0, hs1, clusterWCSS_apply, clusterWCSS_apply, Finset.sum_singleton,
      Finset.sum_pair (by decide), EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, colVec_apply, θ₂, U₂]
    norm_num
  have hdb₂ : 34 / 25 ≤ ‖colVec (U₂ᵀ * S) 2 - colVec (U₂ᵀ * S) 0‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₂]; norm_num
  have hdc₂ : 34 / 25 ≤ ‖colVec (U₂ᵀ * S) 2 - colVec (U₂ᵀ * S) 1‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₂]; norm_num
  have hbc₂ : 1 / 25 ≤ ‖colVec (U₂ᵀ * S) 0 - colVec (U₂ᵀ * S) 1‖ ^ 2 := by
    rw [Matrix.mul_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [colVec_apply, U₂]; norm_num
  obtain ⟨hmin₂, huniq₂_Q⟩ := unique_two_means_three (Q := U₂ᵀ * S) (σ₀ := σ₂) (θ₀ := θ₂)
    (a := 2) (b := 0) (c := 1) (by decide) (by decide) (by decide) rfl rfl rfl
    hw₂ hdb₂ hdc₂ hbc₂
  have huniq₂ : ∀ τ₁ τ₂ : Fin 3 → Fin 2, IsOptimalKMeansPartition (U₂ * (U₂ᵀ * S)) τ₁ →
      IsOptimalKMeansPartition (U₂ * (U₂ᵀ * S)) τ₂ →
      ∃ perm : Equiv.Perm (Fin 2), ∀ i, perm (τ₁ i) = τ₂ i := by
    intro τ₁ τ₂ hτ₁ hτ₂
    rw [← isOptimalKMeansPartition_mul_iff hU₂ (U₂ᵀ * S)] at hτ₁ hτ₂
    obtain ⟨p₁, hp₁⟩ := huniq₂_Q τ₁ hτ₁; obtain ⟨p₂, hp₂⟩ := huniq₂_Q τ₂ hτ₂
    exact ⟨p₂ * p₁⁻¹, fun i ↦ by
      rw [Equiv.Perm.mul_apply, ← hp₁ i]
      exact (congrArg p₂ (p₁.symm_apply_apply (σ₂ i))).trans (hp₂ i)⟩
  obtain ⟨σHat, -, hσHat⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 3 → Fin 2)).Nonempty)
    (kmeansPartitionCost (Matrix.bestRankApprox 2 S))
  have hopt_hat : IsOptimalKMeansPartition (Matrix.bestRankApprox 2 S) σHat := fun τ ↦
    hσHat.symm ▸ Finset.inf'_le _ (Finset.mem_univ τ)
  obtain ⟨cHat, hmin_hat⟩ :=
    (isOptimalKMeansPartition_iff_exists_isKMeansMinimizer _ _).mp hopt_hat
  refine ⟨3, 2, S, by decide, by decide, hS, hno_gap, ?_⟩
  by_cases hperm1 : ∃ perm : Equiv.Perm (Fin 2), ∀ i, perm (σ₁ i) = σHat i
  · obtain ⟨p₁, hp₁⟩ := hperm1
    have hnot2 : ¬ ∃ perm : Equiv.Perm (Fin 2), ∀ i, perm (σ₂ i) = σHat i := by
      rintro ⟨p₂, hp₂⟩
      have h0 : σHat 0 = σHat 1 := by rw [← hp₂ 0, ← hp₂ 1]; simp [σ₂]
      have h01 : σHat 0 ≠ σHat 1 := by
        rw [← hp₁ 0, ← hp₁ 1]; intro h; exact absurd (p₁.injective h) (by decide)
      exact h01 h0
    have hne2 : U₂ * (U₂ᵀ * S) ≠ Matrix.bestRankApprox 2 S := by
      intro heq
      rw [← heq] at hopt_hat
      exact hnot2 (huniq₂_Q σHat ((isOptimalKMeansPartition_mul_iff hU₂ (U₂ᵀ * S) σHat).mpr
        hopt_hat))
    exact ⟨U₂, hU₂, hcol₂, hne2, huniq₂, σ₂, θ₂, σHat, cHat, hmin₂, hmin_hat, hnot2⟩
  · have hne1 : U₁ * (U₁ᵀ * S) ≠ Matrix.bestRankApprox 2 S := by
      intro heq
      rw [← heq] at hopt_hat
      exact hperm1 (huniq₁_Q σHat ((isOptimalKMeansPartition_mul_iff hU₁ (U₁ᵀ * S) σHat).mpr
        hopt_hat))
    exact ⟨U₁, hU₁, hcol₁, hne1, huniq₁, σ₁, θ₁, σHat, cHat, hmin₁, hmin_hat, hperm1⟩

/-! ### 5. Measurable Spectral Estimator, Misclassification Count, and `spectralSNR` -/
section EstimatorAndSNR

private lemma argminFilter_nonempty {m n K : ℕ} [Nonempty (Fin K)]
    (M : Matrix (Fin m) (Fin n) ℝ) : (Finset.univ.filter fun i :
      Fin (Fintype.card (Fin n → Fin K)) ↦ kmeansPartitionCost M ((Fintype.equivFin (Fin n →
        Fin K)).symm i) ≤ (Finset.univ : Finset (Fin n → Fin K)).inf' Finset.univ_nonempty
          (kmeansPartitionCost M)).Nonempty := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin n → Fin K)).Nonempty)
    (kmeansPartitionCost M)
  exact ⟨Fintype.equivFin _ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hσ]⟩⟩
/-- Canonical Borel-measurable optimal $K$-means partition over `Fin n → Fin K`. -/
noncomputable def argminPartition {m n K : ℕ} (hK : 0 < K) (M : Matrix (Fin m) (Fin n) ℝ) :
    Fin n → Fin K := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let e := Fintype.equivFin (Fin n → Fin K)
  exact e.symm ((Finset.univ.filter fun i ↦ kmeansPartitionCost M (e.symm i) ≤ (Finset.univ :
    Finset (Fin n → Fin K)).inf' Finset.univ_nonempty (kmeansPartitionCost M)).min'
    (argminFilter_nonempty M))
theorem argminPartition_isOptimal {m n K : ℕ} (hK : 0 < K) (M : Matrix (Fin m) (Fin n) ℝ) :
    IsOptimalKMeansPartition M (argminPartition hK M) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; intro σ'; dsimp only [argminPartition]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ (argminFilter_nonempty M))).2.trans
    (Finset.inf'_le _ (Finset.mem_univ σ'))
theorem argminPartition_mul_eq {n K : ℕ} (hK : 0 < K) {U_K : Matrix (Fin n) (Fin K) ℝ}
    (hU : U_Kᵀ * U_K = 1) (Q : Matrix (Fin K) (Fin n) ℝ) :
    argminPartition hK (U_K * Q) = argminPartition hK Q := by
  classical
  simp only [argminPartition, kmeansPartitionCost_mul_eq hU Q]
@[fun_prop] theorem measurable_argminPartition {m n K : ℕ} (hK : 0 < K) :
    Measurable (argminPartition hK : Matrix (Fin m) (Fin n) ℝ → (Fin n → Fin K)) := by
  classical
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩; let e := Fintype.equivFin (Fin n → Fin K)
  let mc : Matrix (Fin m) (Fin n) ℝ → ℝ := fun M ↦
    (Finset.univ : Finset (Fin n → Fin K)).inf' Finset.univ_nonempty (kmeansPartitionCost M)
  have hmc : Measurable mc := measurable_of_Iio fun r ↦ by
    rw [show mc ⁻¹' Iio r = ⋃ τ : Fin n → Fin K, {M | kmeansPartitionCost M τ < r} by
      ext M; simp [mc, Finset.inf'_lt_iff]]
    exact MeasurableSet.iUnion fun τ ↦ (measurable_kmeansPartitionCost τ) measurableSet_Iio
  have hmin {N : ℕ} (P : Fin N → Prop) [DecidablePred P] (hne : (Finset.univ.filter P).Nonempty)
      (k : Fin N) : (Finset.univ.filter P).min' hne = k ↔ P k ∧ ∀ j < k, ¬ P j :=
    ⟨fun hm ↦ ⟨(Finset.mem_filter.mp (hm ▸ Finset.min'_mem _ hne)).2, fun j hj hP ↦
        not_le_of_gt hj (hm ▸ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩))⟩,
      fun ⟨hk, hlt⟩ ↦ le_antisymm (Finset.min'_le _ k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hk⟩)) (by
          by_contra hn; exact hlt _ (lt_of_not_ge hn)
            (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2)⟩
  have hfib (σ : Fin n → Fin K) :
      MeasurableSet {M : Matrix (Fin m) (Fin n) ℝ | argminPartition hK M = σ} := by
    rw [show {M : Matrix (Fin m) (Fin n) ℝ | argminPartition hK M = σ} =
        {M | kmeansPartitionCost M σ ≤ mc M} ∩ ⋂ j : Fin (Fintype.card (Fin n → Fin K)),
          ⋂ (_ : j < e σ), {M | mc M < kmeansPartitionCost M (e.symm j)} by
      ext M; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]; rw [e.apply_eq_iff_eq.symm]
      dsimp only [argminPartition]; rw [Equiv.apply_symm_apply, hmin]; simp [e, mc, not_le]]
    exact (measurableSet_le (measurable_kmeansPartitionCost σ) hmc).inter (MeasurableSet.iInter
      fun j ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt hmc (measurable_kmeansPartitionCost
        _))
  intro s _; rw [show argminPartition hK ⁻¹' s = ⋃ σ ∈ s.toFinite.toFinset,
    {M : Matrix (Fin m) (Fin n) ℝ | argminPartition hK M = σ} by ext M; simp]
  exact Finset.measurableSet_biUnion _ fun σ _ ↦ hfib σ
/-- Measurable spectral clustering estimator using rank-`K` approximation and $K$-means. -/
noncomputable def spectralEstPred {K L d n : ℕ} (hK : 0 < K) (w : Fin L → ℝ) : Estimator L d n K :=
  fun A X ↦ argminPartition hK (Matrix.bestRankApprox K (spectralAggMatrix w A X))
theorem spectralEstPred_def {K L d n : ℕ} (hK : 0 < K) : (spectralEstPred hK : (Fin L → ℝ) →
    Estimator L d n K) = fun w A X ↦ argminPartition hK (Matrix.bestRankApprox K (spectralAggMatrix
  w A X)) := by rfl
@[simp] theorem spectralEstPred_apply {K L d n : ℕ} (hK : 0 < K) (w : Fin L → ℝ)
    (A : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    spectralEstPred hK w A X = argminPartition hK (Matrix.bestRankApprox K
      (spectralAggMatrix w A X)) := by rfl
theorem spectralEstPred_isOptimal {K L d n : ℕ} (hK : 0 < K) (w : Fin L → ℝ)
    (A : Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsOptimalKMeansPartition (Matrix.bestRankApprox K (spectralAggMatrix w A X))
      (spectralEstPred hK w A X) := spectralEstPred_apply hK w A X ▸ argminPartition_isOptimal hK _
@[fun_prop] theorem measurable_spectralEstPred {K L d n : ℕ} (hK : 0 < K) :
    Measurable (fun p : (Fin L → ℝ) × (Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) ×
        (Fin n → EuclideanSpace ℝ (Fin d)) ↦ spectralEstPred hK p.1 p.2.1 p.2.2) := by
  simp_rw [spectralEstPred_apply]; exact (measurable_argminPartition hK).comp
    ((Matrix.measurable_bestRankApprox K).comp (measurable_spectralAggMatrix L d n))
@[fun_prop] theorem measurable_spectralEstPred_obs {K L d n : ℕ} (hK : 0 < K) (w : Fin L → ℝ) :
    Measurable (Function.uncurry (spectralEstPred (d := d) (n := n) hK w)) := by
  have heq : Function.uncurry (spectralEstPred (d := d) (n := n) hK w) =
      fun q : (Fin (L + 1) → Matrix (Fin n) (Fin n) ℝ) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
        argminPartition hK (Matrix.bestRankApprox K (spectralAggMatrix w q.1 q.2)) := by
    ext ⟨A, X⟩ i; simp [spectralEstPred_apply]
  rw [heq]; exact (measurable_argminPartition hK).comp ((Matrix.measurable_bestRankApprox K).comp
    ((measurable_spectralAggMatrix L d n).comp (measurable_const.prodMk measurable_id)))
/-- Expected misclassification count of `spectralEstPred` up to label permutation. -/
noncomputable def spectralEstMisclassified {K L d n : ℕ} (hK : 0 < K) {P : Fin K → Fin K →
    Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ
    (Fin d)) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun perm : Equiv.Perm (Fin K) ↦
  ∫ p : (Fin L → ℝ) × CLSBMSpace L d n K, (misclassifiedCount perm (spectralEstPred hK p.1
    (adjMatrices L n p.2.2.1) p.2.2.2) p.2.1 : ℝ) ∂(spectralJointMeasure (n := n) hP α μ)
theorem spectralEstMisclassified_def {K L d n : ℕ} (hK : 0 < K) {P : Fin K → Fin K → Fin (L + 1) →
    ℝ} (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    spectralEstMisclassified (n := n) hK hP α μ = Finset.univ.inf' Finset.univ_nonempty fun perm :
      Equiv.Perm (Fin K) ↦ ∫ p : (Fin L → ℝ) × CLSBMSpace L d n K, (misclassifiedCount perm
        (spectralEstPred hK p.1 (adjMatrices L n p.2.2.1) p.2.2.2) p.2.1 : ℝ) ∂
        (spectralJointMeasure (n := n) hP α μ) := by rfl
theorem spectralEstMisclassified_nonneg {K L d n : ℕ} (hK : 0 < K)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (α : Fin K → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) : 0 ≤ spectralEstMisclassified (n := n) hK hP α μ :=
  Finset.le_inf' _ _ fun _ _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _
private lemma integrable_spectral_misclassifiedCount {K L d n : ℕ} (hK : 0 < K)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (perm : Equiv.Perm (Fin K)) :
    Integrable (fun p : (Fin L → ℝ) × CLSBMSpace L d n K ↦ (misclassifiedCount perm
      (spectralEstPred hK p.1 (adjMatrices L n p.2.2.1) p.2.2.2) p.2.1 : ℝ))
      (spectralJointMeasure (n := n) hP α μ) := by
  have := isProbabilityMeasure_spectralJointMeasure (n := n) hP hα μ
  refine Integrable.of_bound ?_ (n : ℝ) (Filter.Eventually.of_forall fun p ↦ ?_)
  · have hc : Measurable (fun q : (Fin n → Fin K) × (Fin n → Fin K) ↦ (misclassifiedCount perm
        q.1 q.2 : ℝ)) := measurable_from_top.comp (measurable_of_finite _)
    have hobs : Measurable (fun p : (Fin L → ℝ) × CLSBMSpace L d n K ↦
        (spectralEstPred hK p.1 (adjMatrices L n p.2.2.1) p.2.2.2, p.2.1)) :=
      ((measurable_spectralEstPred hK).comp (measurable_fst.prodMk (((measurable_adjMatrices
        L n).comp (by fun_prop)).prodMk (by fun_prop)))).prodMk (by fun_prop)
    exact (hc.comp hobs).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast misclassifiedCount_le perm _ _
theorem spectralEstMisclassified_le {K L d n : ℕ} (hK : 0 < K)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    spectralEstMisclassified (n := n) hK hP α μ ≤ n := by
  have := isProbabilityMeasure_spectralJointMeasure (n := n) hP hα μ
  rw [spectralEstMisclassified_def]; refine (Finset.inf'_le _ (Finset.mem_univ 1)).trans ?_
  exact (integral_mono (integrable_spectral_misclassifiedCount hK hP hα μ 1)
    (integrable_const (n : ℝ)) fun _ ↦ by exact_mod_cast misclassifiedCount_le 1 _ _).trans_eq
    (by simp)
theorem misclassificationRate_le_spectralEstMisclassified {K L d n : ℕ} (hK : 0 < K)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) :
    misclassificationRate (n := n) hP α μ ≤ spectralEstMisclassified (n := n) hK hP α μ := by
  have := isProbabilityMeasure_clsbmMeasure (n := n) hP hα μ
  rw [spectralEstMisclassified_def]; refine Finset.le_inf' _ _ fun perm _ ↦ ?_
  have hInt := integrable_spectral_misclassifiedCount (n := n) hK hP hα μ perm
  rw [spectralJointMeasure_def, integral_prod _ hInt]
  calc misclassificationRate (n := n) hP α μ
      = ∫ _ : Fin L → ℝ, misclassificationRate (n := n) hP α μ ∂(weightMeasure L) := by simp
    _ ≤ ∫ w : Fin L → ℝ, expectedMisclassified (n := n) hP α μ perm (spectralEstPred hK w) ∂
          (weightMeasure L) := integral_mono (integrable_const _)
        (by simpa only [expectedMisclassified_def] using hInt.integral_prod_left) fun w ↦
          misclassificationRate_le_expectedMisclassified hP α μ perm (spectralEstPred hK w)
            (measurable_spectralEstPred_obs hK w)
    _ = _ := by simp_rw [expectedMisclassified_def]
/-- Spectral signal-to-noise ratio over pairs of distinct communities. -/
noncomputable def spectralSNR {K L d : ℕ} (hK : 2 ≤ K) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2).inf'
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ fun p ↦ ∑ j : Fin K,
      ((expectedBlockMatrix P p.1 j - expectedBlockMatrix P p.2 j) +
        (n : ℝ)⁻¹ * ⟪μ p.1 - μ p.2, μ j⟫) ^ 2
theorem spectralSNR_def {K L d : ℕ} (hK : 2 ≤ K) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : spectralSNR hK P μ n =
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ fun p ↦ ∑ j : Fin K,
          ((expectedBlockMatrix P p.1 j - expectedBlockMatrix P p.2 j) +
            (n : ℝ)⁻¹ * ⟪μ p.1 - μ p.2, μ j⟫) ^ 2 := by rfl
theorem spectralSNR_nonneg {K L d : ℕ} (hK : 2 ≤ K) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : 0 ≤ spectralSNR hK P μ n :=
  spectralSNR_def hK P μ n ▸ Finset.le_inf' _ _ fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
theorem spectralSNR_le {K L d : ℕ} (hK : 2 ≤ K) (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    spectralSNR hK P μ n ≤ ∑ j : Fin K, ((expectedBlockMatrix P k₁ j -
      expectedBlockMatrix P k₂ j) + (n : ℝ)⁻¹ * ⟪μ k₁ - μ k₂, μ j⟫) ^ 2 := by
  rw [spectralSNR_def]
  exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)
theorem spectralSNR_eq_inf_colVec_norm_sq {K L d : ℕ} (hK : 2 ≤ K) {P : Fin K → Fin K →
    Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    spectralSNR hK P μ n = (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≠ p.2).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩ fun p ↦
        ‖colVec (expectedBlockMatrix P + (n : ℝ)⁻¹ • attrGramMatrix μ) p.1 -
          colVec (expectedBlockMatrix P + (n : ℝ)⁻¹ • attrGramMatrix μ) p.2‖ ^ 2 := by
  have hsym := (isSymm_expectedBlockMatrix hP).eq; rw [spectralSNR_def]; congr 1; funext p
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs (a b : Fin K) : expectedBlockMatrix P j a = expectedBlockMatrix P a j :=
    (congrFun (congrFun hsym j) a).symm
  simp only [PiLp.sub_apply, colVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    attrGramMatrix_apply, hs p.1 p.1, hs p.2 p.2]
  rw [Real.norm_eq_abs, sq_abs, inner_sub_left, real_inner_comm (μ p.1),
    real_inner_comm (μ p.2)]; ring
end EstimatorAndSNR

end Papers.arxiv_2501_11139
