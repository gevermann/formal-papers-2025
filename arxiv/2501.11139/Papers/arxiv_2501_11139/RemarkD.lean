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

public import Papers.arxiv_2501_11139.Divergence

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Remark 1: Sparse Asymptotics, Counterexample, and Coupled Divergence

Formalizes Remark 1 (`remark_D`) and Appendix B (`proof_remark_D`) of Jin, Zhang, and Zhang
(`arXiv:2501.11139v3`) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2501_11139

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

private lemma alpha_pos {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) :
    0 < α k := ((isValidAlpha_iff α).mp hα).1 k
private lemma alpha_sum {K : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α) :
    ∑ k, α k = 1 := ((isValidAlpha_iff α).mp hα).2
private lemma edgeProb_nonneg {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) (l : Fin (L + 1)) :
    0 ≤ P i j l := ((isValidEdgeProb_iff P).mp hP).1 i j l
private lemma edgeProb_sum {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) :
    ∑ l, P i j l = 1 := ((isValidEdgeProb_iff P).mp hP).2.1 i j
private lemma edgeProb_pos {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k r : Fin K} {l : Fin (L + 1)} (hne : P k r l ≠ 0) :
    0 < P k r l := lt_of_le_of_ne (edgeProb_nonneg hP k r l) hne.symm
private lemma max_ne_top_iff {a b : ℝ≥0∞} : max a b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  simp [← lt_top_iff_ne_top]
private lemma inner_inv_one_eq_norm_sq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹.toEuclideanLin v⟫ = ‖v‖ ^ 2 := by
  rw [inv_one, show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v from
    congrArg (· v) (Matrix.toLpLin_one 2), real_inner_self_eq_norm_sq]
private lemma pmf_toMeasure_ac_iff {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (p q : PMF X) : p.toMeasure ≪ q.toMeasure ↔ p.support ⊆ q.support := by
  refine ⟨fun hac x hx hqx ↦ hx ?_, fun hsub ↦ Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_⟩
  · simpa [p.toMeasure_apply_singleton x (measurableSet_singleton x)] using
      hac (s := {x}) (by rw [q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx])
  · rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
    rw [p.toMeasure_apply hs, tsum_eq_zero_iff]; intro x; by_cases hxs : x ∈ s
    · simp [hxs, not_not.mp fun h ↦ hsub ((p.mem_support_iff x).2 h) (by simpa [hxs] using hqs x)]
    · simp [hxs]
private lemma chernoffTiltWeight_nonneg {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) (t : ℝ) (k : Fin K) (l : Fin (L + 1)) :
    0 ≤ chernoffTiltWeight P k₁ k₂ t k l := by
  rw [chernoffTiltWeight_def]
  exact mul_nonneg (Real.rpow_nonneg (edgeProb_nonneg hP k k₁ l) _)
    (Real.rpow_nonneg (edgeProb_nonneg hP k k₂ l) _)
private lemma inf'_distinct_congr {K : ℕ} (hK : 2 ≤ K) {f g : Fin K × Fin K → ℝ}
    (h : ∀ k₁ k₂, k₁ ≠ k₂ → f (k₁, k₂) = g (k₁, k₂)) :
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ f =
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ g :=
  Finset.inf'_congr _ rfl fun p hp ↦ h p.1 p.2 (Finset.mem_filter.mp hp).2

/-! ### 1. Remark 1 Definitions and Coupled Divergence -/

/-- Sparse asymptotic edge Chernoff objective summing over nonzero labels `l = 1, ..., L`. -/
noncomputable def edgeChernoffApprox {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) (t : ℝ) : ℝ :=
  ∑ k, α k * ∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
    P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t)
theorem edgeChernoffApprox_def {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) (t : ℝ) :
    edgeChernoffApprox α P k₁ k₂ t = ∑ k, α k * ∑ l : Fin L, ((1 - t) * P k k₁ l.succ +
      t * P k k₂ l.succ - P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t) := by rfl
@[simp] theorem edgeChernoffApprox_zero {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) :
    edgeChernoffApprox α P k₁ k₂ 0 = 0 := by simp [edgeChernoffApprox_def]
@[simp] theorem edgeChernoffApprox_one {K L : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k₁ k₂ : Fin K) :
    edgeChernoffApprox α P k₁ k₂ 1 = 0 := by simp [edgeChernoffApprox_def]
theorem edgeChernoffApprox_nonneg {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ edgeChernoffApprox α P k₁ k₂ t := by
  rw [edgeChernoffApprox_def]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le <| Finset.sum_nonneg fun l _ ↦
    sub_nonneg.2 <| Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht.2) ht.1
      (edgeProb_nonneg hP k k₁ l.succ) (edgeProb_nonneg hP k k₂ l.succ) (by ring)

/-- Pairwise coupled Chernoff RHS expression from `remark_D`. -/
noncomputable def remarkChernoffPairRHS {K L d : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (k₁ k₂ : Fin K) : ℝ :=
  sSup ((fun t : ℝ ↦ ∑ k, α k * ((∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
    P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t)) +
    (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2)) '' Set.Icc 0 1)
theorem remarkChernoffPairRHS_def {K L d : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (k₁ k₂ : Fin K) : remarkChernoffPairRHS α P μ n k₁ k₂ =
    sSup ((fun t : ℝ ↦ ∑ k, α k * ((∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
      P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t)) +
      (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2)) '' Set.Icc 0 1) := by rfl
theorem remarkChernoffPairRHS_eq_of_isValidAlpha {K L d : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (k₁ k₂ : Fin K) : remarkChernoffPairRHS α P μ n k₁ k₂ =
    sSup ((fun t : ℝ ↦ edgeChernoffApprox α P k₁ k₂ t +
      (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) '' Set.Icc 0 1) := by
  rw [remarkChernoffPairRHS_def]; congr 1; ext y; simp only [Set.mem_image]
  refine exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, alpha_sum hα, one_mul,
    edgeChernoffApprox_def]

/-- Coupled Chernoff RHS expression from `remark_D` minimized over distinct community pairs. -/
noncomputable def remarkChernoffRHS {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : ℝ :=
  (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ remarkChernoffPairRHS α P μ n p.1 p.2)
theorem remarkChernoffRHS_def {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : remarkChernoffRHS hK α P μ n =
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      (fun p ↦ remarkChernoffPairRHS α P μ n p.1 p.2) := by rfl
theorem remarkChernoffRHS_le_pair {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    remarkChernoffRHS hK α P μ n ≤ remarkChernoffPairRHS α P μ n k₁ k₂ := by
  rw [remarkChernoffRHS_def]
  exact Finset.inf'_le (fun p : Fin K × Fin K ↦ remarkChernoffPairRHS α P μ n p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)

/-- Pairwise and overall decoupled sparse Chernoff approximation matching `clsbmDivergence`. -/
noncomputable def decoupledChernoffPairRHS {K L d : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (k₁ k₂ : Fin K) : ℝ :=
  sSup (edgeChernoffApprox α P k₁ k₂ '' Set.Icc 0 1) + ‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ))
theorem decoupledChernoffPairRHS_def {K L d : ℕ} (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) (k₁ k₂ : Fin K) : decoupledChernoffPairRHS α P μ n k₁ k₂ =
    sSup (edgeChernoffApprox α P k₁ k₂ '' Set.Icc 0 1) +
      ‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ)) := by rfl
/-- Overall decoupled sparse Chernoff approximation minimized over distinct community pairs. -/
noncomputable def decoupledChernoffRHS {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : ℝ :=
  (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ decoupledChernoffPairRHS α P μ n p.1 p.2)
theorem decoupledChernoffRHS_def {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (n : ℕ) : decoupledChernoffRHS hK α P μ n =
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      (fun p ↦ decoupledChernoffPairRHS α P μ n p.1 p.2) := by rfl

/-- Extended-nonnegative coupled joint divergence objective from Appendix B (`main.tex:841-843`). -/
noncomputable def clsbmJointDivergenceENN {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  max (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure +
        (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₁) 1))
      (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure +
        (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₂) 1))
theorem clsbmJointDivergenceENN_def {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d))) :
    clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X =
      max (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure +
            (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₁) 1))
          (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure +
            (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₂) 1)) := by rfl

/-- Optimal coupled joint divergence for a community pair `(k₁, k₂)` and overall minimum. -/
noncomputable def clsbmJointPairOpt {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K) : ℝ :=
  (⨅ (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d)))
    (_ : IsProbabilityMeasure Q_X), clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X).toReal
theorem clsbmJointPairOpt_def {K L d : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (k₁ k₂ : Fin K) :
    clsbmJointPairOpt α hP μ n k₁ k₂ =
      (⨅ (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d)))
        (_ : IsProbabilityMeasure Q_X),
        clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X).toReal := by rfl
/-- Overall coupled joint divergence minimized over all distinct community pairs. -/
noncomputable def clsbmJointDivergence {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℝ :=
  (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ clsbmJointPairOpt α hP μ n p.1 p.2)
theorem clsbmJointDivergence_def {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) : clsbmJointDivergence hK α hP μ n =
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
      (fun p ↦ clsbmJointPairOpt α hP μ n p.1 p.2) := by rfl
theorem clsbmJointDivergence_le_pair {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) {k₁ k₂ : Fin K} (hne : k₁ ≠ k₂) :
    clsbmJointDivergence hK α hP μ n ≤ clsbmJointPairOpt α hP μ n k₁ k₂ := by
  rw [clsbmJointDivergence_def]
  exact Finset.inf'_le (fun p : Fin K × Fin K ↦ clsbmJointPairOpt α hP μ n p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (k₁, k₂), hne⟩)

/-! ### 2. Elementary Inequalities and Edge Chernoff Comparison -/

/-- Lower bound on the Chernoff-Bhattacharyya defect by squared Hellinger distance. -/
theorem t_mul_one_sub_sq_sqrt_le {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 ≤ (1 - t) * x + t * y - x ^ (1 - t) * y ^ t := by
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg x) _)
    (Real.rpow_nonneg (Real.sqrt_nonneg y) _)) (Real.geom_mean_le_arith_mean2_weighted
    (sub_nonneg.2 ht.2) ht.1 (Real.sqrt_nonneg x) (Real.sqrt_nonneg y) (by ring)) 2
  have hpow (a : ℝ) (ha : 0 ≤ a) (r : ℝ) : (Real.sqrt a ^ r) ^ (2 : ℕ) = a ^ r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.sqrt_nonneg a), mul_comm,
      Real.rpow_mul (Real.sqrt_nonneg a), Real.rpow_natCast, Real.sq_sqrt ha]
  rw [mul_pow, hpow x hx (1 - t), hpow y hy t] at hsq
  have hring : (1 - t) * x + t * y - ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2 =
      t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    calc (1 - t) * x + t * y - ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2
        = (1 - t) * (Real.sqrt x) ^ 2 + t * (Real.sqrt y) ^ 2 -
            ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2 := by
          rw [Real.sq_sqrt hx, Real.sq_sqrt hy]
      _ = t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2 := by ring
  calc t * (1 - t) * (Real.sqrt x - Real.sqrt y) ^ 2
      = (1 - t) * x + t * y - ((1 - t) * Real.sqrt x + t * Real.sqrt y) ^ 2 := hring.symm
    _ ≤ (1 - t) * x + t * y - x ^ (1 - t) * y ^ t := sub_le_sub_left hsq _

/-- Linear lower bound `x ≤ -log (1 - x)` for `x < 1`. -/
private lemma le_neg_log_one_sub {x : ℝ} (hx : x < 1) : x ≤ -Real.log (1 - x) := by
  linarith [(Real.log_le_iff_le_exp (sub_pos.2 hx)).2 (by linarith [Real.add_one_le_exp (-x)])]

/-- Quadratic upper bound `-log (1 - x) ≤ x + x ^ 2` for `x ∈ [0, 1 / 2]`. -/
theorem neg_log_one_sub_le {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -Real.log (1 - x) ≤ x + x ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ s + s ^ 2 + Real.log (1 - s)
  have hd s (hs : s ∈ interior (Set.Icc (0 : ℝ) (1 / 2))) :
      HasDerivAt f (1 + 2 * s + (0 - 1) / (1 - s)) s := by
    rw [interior_Icc] at hs
    exact ((hasDerivAt_id s).add (by simpa using hasDerivAt_pow 2 s)).add
      (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).log
        (show (fun y ↦ (1 : ℝ) - y) s ≠ 0 by dsimp; linarith [hs.2]))
  have hcont : ContinuousOn f (Set.Icc 0 (1 / 2)) :=
    ((continuous_id.add (continuous_pow 2)).continuousOn).add <| ContinuousOn.log
      (continuous_const.sub continuous_id).continuousOn fun s hs ↦
        show (1 : ℝ) - s ≠ 0 by linarith [hs.2]
  have h0 : f 0 ≤ f x := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
    (fun s hs ↦ (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [(hd s hs).deriv]; rw [interior_Icc] at hs; have hden : 0 < 1 - s := by linarith [hs.2]
      rw [show 1 + 2 * s + (0 - 1) / (1 - s) = s * (1 - 2 * s) / (1 - s) by
        field_simp [hden.ne']; ring]
      exact div_nonneg (mul_nonneg hs.1.le (by linarith [hs.2])) hden.le)
    ⟨le_rfl, by norm_num⟩ hx hx.1
  simp only [f, zero_pow two_ne_zero, add_zero, sub_zero, Real.log_one] at h0; linarith

private lemma exp_le_one_add_add_two_sq {s : ℝ} (hs : s ≤ 1 / 2) :
    Real.exp s ≤ 1 + s + 2 * s ^ 2 := by
  have hpos : 0 < 1 - s := by linarith
  have hexp : Real.exp s ≤ (1 - s)⁻¹ := (le_div_iff₀ hpos).2 (by
    have h1 : 1 - s ≤ (Real.exp s)⁻¹ := by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-s)]
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos s).le
    rwa [mul_inv_cancel₀ (Real.exp_pos s).ne'] at this) |>.trans_eq (one_div _)
  have hdiff : (1 - s)⁻¹ - (1 + s) = s ^ 2 / (1 - s) := by field_simp [hpos.ne']; ring
  have hsq : s ^ 2 / (1 - s) ≤ 2 * s ^ 2 := by rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg s]
  linarith

private lemma one_sub_rpow_geom_le {u v t : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 4))
    (hv : v ∈ Set.Icc (0 : ℝ) (1 / 4)) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (1 - t) * (1 - u) + t * (1 - v) - (1 - u) ^ (1 - t) * (1 - v) ^ t ≤
      4 * t * (1 - t) * (u - v) ^ 2 := by
  wlog hvu : v ≤ u generalizing u v t
  · have h := this hv hu ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩ (le_of_not_ge hvu)
    rw [sub_sub_cancel, add_comm, mul_comm ((1 - v) ^ t), sub_sq] at h; linarith
  set x := 1 - u; set y := 1 - v; set θ := Real.log (y / x)
  have hx_pos : 0 < x := by linarith [hu.2]
  have hy_pos : 0 < y := by linarith [hv.2]
  have hθ_nn : 0 ≤ θ := Real.log_nonneg ((one_le_div hx_pos).2 (by linarith))
  have hyx : y / x - 1 = (u - v) / x := by rw [div_sub_one hx_pos.ne']; dsimp only [x, y]; ring
  have hθ_ub : θ ≤ 4 / 3 * (u - v) :=
    ((Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)).trans_eq hyx).trans
      ((div_le_iff₀ hx_pos).2 (by dsimp only [x]; nlinarith [hu.2, hv.2, hvu]))
  have hy_eq : y = x * Real.exp θ := by
    rw [Real.exp_log (div_pos hy_pos hx_pos), mul_div_cancel₀ _ hx_pos.ne']
  have hpow_eq : x ^ (1 - t) * y ^ t = x * Real.exp (t * θ) := by
    rw [hy_eq, Real.mul_rpow hx_pos.le (Real.exp_pos θ).le, ← mul_assoc,
      ← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one, ← Real.exp_mul, mul_comm θ t]
  have hcomb : (1 - t) * Real.exp (-t * θ) + t * Real.exp ((1 - t) * θ) - 1 ≤
      2 * t * (1 - t) * θ ^ 2 := by
    have hθ_half : θ ≤ 1 / 2 := by linarith [hu.2, hv.1]
    have h1 := mul_le_mul_of_nonneg_left (exp_le_one_add_add_two_sq (s := -t * θ)
      (by nlinarith [ht.1, ht.2, hθ_nn, hθ_half])) (sub_nonneg.2 ht.2)
    have h2 := mul_le_mul_of_nonneg_left (exp_le_one_add_add_two_sq (s := (1 - t) * θ)
      (by nlinarith [ht.1, ht.2, hθ_nn, hθ_half])) ht.1
    linarith [show (1 - t) * (1 + (-t * θ) + 2 * (-t * θ) ^ 2) +
      t * (1 + (1 - t) * θ + 2 * ((1 - t) * θ) ^ 2) - 1 = 2 * t * (1 - t) * θ ^ 2 by ring]
  have hxy_id : (1 - t) * x + t * y - x ^ (1 - t) * y ^ t =
      (x ^ (1 - t) * y ^ t) * ((1 - t) * Real.exp (-t * θ) + t * Real.exp ((1 - t) * θ) - 1) := by
    have h1 : x * Real.exp (t * θ) * Real.exp (-t * θ) = x := by
      rw [mul_assoc, ← Real.exp_add, show t * θ + -t * θ = 0 by ring, Real.exp_zero, mul_one]
    have h2 : x * Real.exp (t * θ) * Real.exp ((1 - t) * θ) = y := by
      rw [mul_assoc, ← Real.exp_add, show t * θ + (1 - t) * θ = θ by ring, ← hy_eq]
    rw [hpow_eq]
    calc (1 - t) * x + t * y - x * Real.exp (t * θ)
        = (1 - t) * (x * Real.exp (t * θ) * Real.exp (-t * θ)) +
            t * (x * Real.exp (t * θ) * Real.exp ((1 - t) * θ)) - x * Real.exp (t * θ) := by
          rw [h1, h2]
      _ = (x * Real.exp (t * θ)) *
            ((1 - t) * Real.exp (-t * θ) + t * Real.exp ((1 - t) * θ) - 1) := by ring
  have hpow_le1 : x ^ (1 - t) * y ^ t ≤ 1 := by
    simpa only [one_mul] using mul_le_mul
      (Real.rpow_le_one hx_pos.le (by linarith [hu.1]) (sub_nonneg.2 ht.2))
      (Real.rpow_le_one hy_pos.le (by linarith [hv.1]) ht.1)
      (Real.rpow_nonneg hy_pos.le _) zero_le_one
  have hnonneg : 0 ≤ (1 - t) * Real.exp (-t * θ) + t * Real.exp ((1 - t) * θ) - 1 :=
    (mul_nonneg_iff_of_pos_left (mul_pos (Real.rpow_pos_of_pos hx_pos _)
      (Real.rpow_pos_of_pos hy_pos _))).1 <| hxy_id.symm ▸ sub_nonneg.2
      (Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht.2) ht.1 hx_pos.le hy_pos.le
        (by ring))
  have hθ2 : 2 * t * (1 - t) * θ ^ 2 ≤ 4 * t * (1 - t) * (u - v) ^ 2 := by
    have hsq := pow_le_pow_left₀ hθ_nn hθ_ub 2
    have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    nlinarith
  exact (hxy_id ▸ mul_le_mul hpow_le1 hcomb hnonneg zero_le_one).trans (by linarith [hθ2])

private lemma edgeProb_zero_eq_one_sub {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i j : Fin K) : P i j 0 = 1 - ∑ l : Fin L, P i j l.succ := by
  have h := edgeProb_sum hP i j; rw [Fin.sum_univ_succ] at h; linarith

private lemma sum_edgeProb_succ_le {K L : ℕ} [NeZero K] [NeZero L]
    (P : Fin K → Fin K → Fin (L + 1) → ℝ) (i j : Fin K) :
    ∑ l : Fin L, P i j l.succ ≤ (L : ℝ) * edgeMaxProb P :=
  (Finset.sum_le_sum fun l _ ↦ le_edgeMaxProb P i j l).trans_eq (by simp)

theorem chernoffNormalizer_pos_of_edgeMaxProb_lt {K L : ℕ} [NeZero K] [NeZero L]
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (hlt : (L : ℝ) * edgeMaxProb P < 1) (k₁ k₂ k : Fin K) (t : ℝ) :
    0 < chernoffNormalizer P k₁ k₂ t k := by
  have hp₁ : 0 < P k k₁ 0 := by
    rw [edgeProb_zero_eq_one_sub hP]; linarith [sum_edgeProb_succ_le P k k₁]
  have hp₂ : 0 < P k k₂ 0 := by
    rw [edgeProb_zero_eq_one_sub hP]; linarith [sum_edgeProb_succ_le P k k₂]
  rw [chernoffNormalizer_def]
  exact (Finset.single_le_sum (fun l _ ↦ chernoffTiltWeight_nonneg hP k₁ k₂ t k l)
    (Finset.mem_univ (0 : Fin (L + 1)))).trans_lt' (by
      rw [chernoffTiltWeight_def]; exact mul_pos (Real.rpow_pos_of_pos hp₁ _)
        (Real.rpow_pos_of_pos hp₂ _))

private lemma one_sub_chernoffNormalizer_eq {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (k₁ k₂ k : Fin K) (t : ℝ) :
    1 - chernoffNormalizer P k₁ k₂ t k =
      ((1 - t) * P k k₁ 0 + t * P k k₂ 0 - chernoffTiltWeight P k₁ k₂ t k 0) +
        ∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
          chernoffTiltWeight P k₁ k₂ t k l.succ) := by
  rw [chernoffNormalizer_def, Fin.sum_univ_succ]
  have h1 : ∑ l, ((1 - t) * P k k₁ l + t * P k k₂ l) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, edgeProb_sum hP k k₁,
      edgeProb_sum hP k k₂]; ring
  rw [Fin.sum_univ_succ] at h1; simp only [Finset.sum_sub_distrib]; linarith

/-- Lower bound `edgeChernoffApprox ≤ edgeChernoffObjective` whenever normalizers are positive. -/
theorem edgeChernoffApprox_le_edgeChernoffObjective_of_pos {K L : ℕ} {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (k₁ k₂ : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ k : Fin K, 0 < chernoffNormalizer P k₁ k₂ t k) :
    edgeChernoffApprox α P k₁ k₂ t ≤ edgeChernoffObjective α P k₁ k₂ t := by
  rw [edgeChernoffApprox_def, edgeChernoffObjective_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_neg]; refine mul_le_mul_of_nonneg_left ?_ (alpha_pos hα k).le
  have hZ := hpos k
  have h0 : 0 ≤ (1 - t) * P k k₁ 0 + t * P k k₂ 0 - P k k₁ 0 ^ (1 - t) * P k k₂ 0 ^ t :=
    sub_nonneg.2 <| Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht.2) ht.1
      (edgeProb_nonneg hP k k₁ 0) (edgeProb_nonneg hP k k₂ 0) (by ring)
  have h1 := one_sub_chernoffNormalizer_eq hP k₁ k₂ k t
  simp only [chernoffTiltWeight_def] at h1
  exact (show ∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
      P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t) ≤
      1 - chernoffNormalizer P k₁ k₂ t k by linarith).trans
    (by simpa [sub_sub_cancel] using
      le_neg_log_one_sub (show 1 - chernoffNormalizer P k₁ k₂ t k < 1 by linarith))

/-- Lower bound `edgeChernoffApprox ≤ edgeChernoffObjective` under equal edge supports. -/
theorem edgeChernoffApprox_le_edgeChernoffObjective {K L : ℕ} {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edgeChernoffApprox α P k₁ k₂ t ≤ edgeChernoffObjective α P k₁ k₂ t :=
  edgeChernoffApprox_le_edgeChernoffObjective_of_pos hα hP k₁ k₂ ht
    fun k ↦ chernoffNormalizer_pos hP hsupp ht k

/-- Two-sided sparse upper bound `edgeChernoffObjective ≤ (1 + 40 * L * p̄) * edgeChernoffApprox`
whenever `L * edgeMaxProb P ≤ 1 / 4` (no `Assumption1` required). -/
theorem edgeChernoffObjective_le_mul_edgeChernoffApprox {K L : ℕ} [NeZero K] [NeZero L]
    {α : Fin K → ℝ} (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (hsmall : (L : ℝ) * edgeMaxProb P ≤ 1 / 4)
    (k₁ k₂ : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edgeChernoffObjective α P k₁ k₂ t ≤
      (1 + 40 * (L : ℝ) * edgeMaxProb P) * edgeChernoffApprox α P k₁ k₂ t := by
  have hp_nn : 0 ≤ edgeMaxProb P :=
    (edgeProb_nonneg hP 0 0 (0 : Fin L).succ).trans (le_edgeMaxProb P 0 0 0)
  have hLp_nn : 0 ≤ (L : ℝ) * edgeMaxProb P := mul_nonneg (Nat.cast_nonneg L) hp_nn
  rw [edgeChernoffObjective_def, ← Finset.sum_neg_distrib, edgeChernoffApprox_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [← mul_neg, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (alpha_pos hα k).le
  set S := ∑ l : Fin L, ((1 - t) * P k k₁ l.succ + t * P k k₂ l.succ -
    P k k₁ l.succ ^ (1 - t) * P k k₂ l.succ ^ t)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ sub_nonneg.2 <|
    Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 ht.2) ht.1
      (edgeProb_nonneg hP k k₁ l.succ) (edgeProb_nonneg hP k k₂ l.succ) (by ring)
  have hΔ : (1 - t) * P k k₁ 0 + t * P k k₂ 0 - chernoffTiltWeight P k₁ k₂ t k 0 ≤
      4 * t * (1 - t) * (∑ l : Fin L, P k k₁ l.succ - ∑ l : Fin L, P k k₂ l.succ) ^ 2 := by
    rw [chernoffTiltWeight_def, edgeProb_zero_eq_one_sub hP k k₁, edgeProb_zero_eq_one_sub hP k k₂]
    exact one_sub_rpow_geom_le
      ⟨Finset.sum_nonneg fun _ _ ↦ edgeProb_nonneg hP _ _ _,
        (sum_edgeProb_succ_le P k k₁).trans hsmall⟩
      ⟨Finset.sum_nonneg fun _ _ ↦ edgeProb_nonneg hP _ _ _,
        (sum_edgeProb_succ_le P k k₂).trans hsmall⟩ ht
  have hcs : (∑ l : Fin L, P k k₁ l.succ - ∑ l : Fin L, P k k₂ l.succ) ^ 2 ≤
      (∑ l : Fin L, (Real.sqrt (P k k₁ l.succ) - Real.sqrt (P k k₂ l.succ)) ^ 2) *
        (4 * (L : ℝ) * edgeMaxProb P) := by
    have huv : ∑ l : Fin L, P k k₁ l.succ - ∑ l : Fin L, P k k₂ l.succ =
        ∑ l : Fin L, (Real.sqrt (P k k₁ l.succ) - Real.sqrt (P k k₂ l.succ)) *
          (Real.sqrt (P k k₁ l.succ) + Real.sqrt (P k k₂ l.succ)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      have h1 := Real.sq_sqrt (edgeProb_nonneg hP k k₁ l.succ)
      have h2 := Real.sq_sqrt (edgeProb_nonneg hP k k₂ l.succ); nlinarith
    have hadd : ∑ l : Fin L, (Real.sqrt (P k k₁ l.succ) + Real.sqrt (P k k₂ l.succ)) ^ 2 ≤
        4 * (L : ℝ) * edgeMaxProb P := (Finset.sum_le_sum fun l _ ↦ by
      have ha := Real.sqrt_le_sqrt (le_edgeMaxProb P k k₁ l)
      have hb := Real.sqrt_le_sqrt (le_edgeMaxProb P k k₂ l)
      have hab : Real.sqrt (P k k₁ l.succ) + Real.sqrt (P k k₂ l.succ) ≤
          2 * Real.sqrt (edgeMaxProb P) := by linarith
      exact (show (Real.sqrt (P k k₁ l.succ) + Real.sqrt (P k k₂ l.succ)) ^ 2 ≤
          4 * edgeMaxProb P from (pow_le_pow_left₀ (add_nonneg (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)) hab 2).trans_eq
            (by rw [mul_pow, Real.sq_sqrt hp_nn]; ring))).trans_eq
      (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
    rw [huv]; exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
      (mul_le_mul_of_nonneg_left hadd (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hΔ_S : (1 - t) * P k k₁ 0 + t * P k k₂ 0 - chernoffTiltWeight P k₁ k₂ t k 0 ≤
      16 * ((L : ℝ) * edgeMaxProb P) * S := by
    have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.2 ht.2)
    have hS_hell := Finset.sum_le_sum (s := Finset.univ) fun (l : Fin L) _ ↦
      t_mul_one_sub_sq_sqrt_le (edgeProb_nonneg hP k k₁ l.succ) (edgeProb_nonneg hP k k₂ l.succ) ht
    have h4 := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ 4 * (t * (1 - t)))
    rw [show 4 * (t * (1 - t)) * ((∑ l : Fin L, (Real.sqrt (P k k₁ l.succ) -
          Real.sqrt (P k k₂ l.succ)) ^ 2) * (4 * (L : ℝ) * edgeMaxProb P)) =
        16 * ((L : ℝ) * edgeMaxProb P) * ∑ l : Fin L, t * (1 - t) *
          (Real.sqrt (P k k₁ l.succ) - Real.sqrt (P k k₂ l.succ)) ^ 2 by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring] at h4
    exact hΔ.trans (by linarith [h4, mul_le_mul_of_nonneg_left hS_hell (by positivity :
      0 ≤ 16 * ((L : ℝ) * edgeMaxProb P))])
  set z := 1 - chernoffNormalizer P k₁ k₂ t k
  have hz_eq : z = ((1 - t) * P k k₁ 0 + t * P k k₂ 0 - chernoffTiltWeight P k₁ k₂ t k 0) + S := by
    dsimp only [z, S]; rw [one_sub_chernoffNormalizer_eq hP k₁ k₂ k t]
    simp [chernoffTiltWeight_def]
  have hz_nn : 0 ≤ z := sub_nonneg.2 (chernoffNormalizer_le_one hP k₁ k₂ ht k)
  have hz_le_Lp : z ≤ (L : ℝ) * edgeMaxProb P := by
    have hm : 0 < 1 - (L : ℝ) * edgeMaxProb P := by linarith
    have hw_ge : 1 - (L : ℝ) * edgeMaxProb P ≤ chernoffTiltWeight P k₁ k₂ t k 0 := by
      have h0₁ : 1 - (L : ℝ) * edgeMaxProb P ≤ P k k₁ 0 := by
        rw [edgeProb_zero_eq_one_sub hP]; linarith [sum_edgeProb_succ_le P k k₁]
      have h0₂ : 1 - (L : ℝ) * edgeMaxProb P ≤ P k k₂ 0 := by
        rw [edgeProb_zero_eq_one_sub hP]; linarith [sum_edgeProb_succ_le P k k₂]
      rw [chernoffTiltWeight_def, ← show (1 - (L : ℝ) * edgeMaxProb P) ^ (1 - t) *
          (1 - (L : ℝ) * edgeMaxProb P) ^ t = 1 - (L : ℝ) * edgeMaxProb P by
        rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]]
      exact mul_le_mul (Real.rpow_le_rpow hm.le h0₁ (sub_nonneg.2 ht.2))
        (Real.rpow_le_rpow hm.le h0₂ ht.1) (Real.rpow_nonneg hm.le _)
        (Real.rpow_nonneg (edgeProb_nonneg hP k k₁ 0) _)
    have hZ_ge : 1 - (L : ℝ) * edgeMaxProb P ≤ chernoffNormalizer P k₁ k₂ t k :=
      hw_ge.trans (chernoffNormalizer_def P k₁ k₂ t k ▸ Finset.single_le_sum
        (fun l _ ↦ chernoffTiltWeight_nonneg hP k₁ k₂ t k l) (Finset.mem_univ (0 : Fin (L + 1))))
    dsimp only [z]; linarith
  have hz_S : z ≤ (1 + 16 * ((L : ℝ) * edgeMaxProb P)) * S := by dsimp only [z] at hz_eq; linarith
  have hlog_ub : -Real.log (chernoffNormalizer P k₁ k₂ t k) ≤ z + z ^ 2 := by
    simpa [z, sub_sub_cancel] using neg_log_one_sub_le ⟨hz_nn, hz_le_Lp.trans (by linarith)⟩
  have hz_sq_ub : z + z ^ 2 ≤ (1 + (L : ℝ) * edgeMaxProb P) * z := by nlinarith [hz_nn, hz_le_Lp]
  have hz_mul_S : (1 + (L : ℝ) * edgeMaxProb P) * z ≤
      ((1 + (L : ℝ) * edgeMaxProb P) * (1 + 16 * ((L : ℝ) * edgeMaxProb P))) * S :=
    (mul_le_mul_of_nonneg_left hz_S (by positivity)).trans_eq (by ring)
  exact hlog_ub.trans (hz_sq_ub.trans (hz_mul_S.trans
    (mul_le_mul_of_nonneg_right (by nlinarith [hLp_nn, hsmall]) hS_nn)))

/-! ### 3. Coupled Divergence Exact Formula and Sharp Asymptotics -/

/-- Tilted unit-covariance Gaussian `N((1 - t) μ₁ + t μ₂, I_d)` for Appendix B. -/
noncomputable def tiltedGaussian {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) := multivariateGaussian ((1 - t) • μ₁ + t • μ₂) 1
theorem tiltedGaussian_def {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    tiltedGaussian μ₁ μ₂ t = multivariateGaussian ((1 - t) • μ₁ + t • μ₂) 1 := by rfl
instance instIsProbabilityMeasureTiltedGaussian {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsProbabilityMeasure (tiltedGaussian μ₁ μ₂ t) := by rw [tiltedGaussian_def]; infer_instance

theorem klDiv_tiltedGaussian_left {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    klDiv (tiltedGaussian μ₁ μ₂ t) (multivariateGaussian μ₁ 1) =
      ENNReal.ofReal (t ^ 2 * ‖μ₁ - μ₂‖ ^ 2 / 2) := by
  rw [tiltedGaussian_def, klDiv_multivariateGaussian_one, show (1 - t) • μ₁ + t • μ₂ - μ₁ =
    (-t) • (μ₁ - μ₂) by module, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; ring

theorem klDiv_tiltedGaussian_right {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    klDiv (tiltedGaussian μ₁ μ₂ t) (multivariateGaussian μ₂ 1) =
      ENNReal.ofReal ((1 - t) ^ 2 * ‖μ₁ - μ₂‖ ^ 2 / 2) := by
  rw [tiltedGaussian_def, klDiv_multivariateGaussian_one, show (1 - t) • μ₁ + t • μ₂ - μ₂ =
    (1 - t) • (μ₁ - μ₂) by module, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma tilted_llr_sum_ae_volume {d : ℕ} (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (fun x ↦ (1 - t) * llr (tiltedGaussian μ₁ μ₂ t) (multivariateGaussian μ₁ 1) x +
      t * llr (tiltedGaussian μ₁ μ₂ t) (multivariateGaussian μ₂ 1) x) =ᵐ[volume]
      fun _ ↦ t * (1 - t) * ‖μ₁ - μ₂‖ ^ 2 / 2 := by
  set m := (1 - t) • μ₁ + t • μ₂
  filter_upwards [llr_multivariateGaussian_ae_volume m μ₁ .one .one,
    llr_multivariateGaussian_ae_volume m μ₂ .one .one] with x h1 h2
  rw [tiltedGaussian_def, h1, h2, Matrix.det_one, div_one, Real.log_one, zero_sub]
  simp_rw [inner_inv_one_eq_norm_sq]
  have hn1 : ‖x - μ₁‖ ^ 2 = ‖x - m‖ ^ 2 + 2 * t * ⟪x - m, μ₂ - μ₁⟫ + t ^ 2 * ‖μ₂ - μ₁‖ ^ 2 := by
    rw [show x - μ₁ = (x - m) + t • (μ₂ - μ₁) by dsimp [m]; module,
      norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hn2 : ‖x - μ₂‖ ^ 2 =
      ‖x - m‖ ^ 2 - 2 * (1 - t) * ⟪x - m, μ₂ - μ₁⟫ + (1 - t) ^ 2 * ‖μ₂ - μ₁‖ ^ 2 := by
    rw [show x - μ₂ = (x - m) - (1 - t) • (μ₂ - μ₁) by dsimp [m]; module,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hn1, hn2, norm_sub_rev μ₂ μ₁]; ring

/-- Tilted Gaussian Pythagorean identity for `attrDivENN`. -/
theorem gaussian_tilted_pythagorean {K d : ℕ} (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (k₁ k₂ : Fin K) (t : ℝ) {Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure Q]
    (hfin : attrDivENN μ k₁ k₂ Q ≠ ⊤) :
    (1 - t) * (klDiv Q (multivariateGaussian (μ k₁) 1)).toReal +
        t * (klDiv Q (multivariateGaussian (μ k₂) 1)).toReal =
      (klDiv Q (tiltedGaussian (μ k₁) (μ k₂) t)).toReal +
        t * (1 - t) * ‖μ k₁ - μ k₂‖ ^ 2 / 2 := by
  rw [attrDivENN_def, max_ne_top_iff, klDiv_ne_top_iff, klDiv_ne_top_iff] at hfin
  obtain ⟨⟨hQp₁, hI1⟩, ⟨hQp₂, hI2⟩⟩ := hfin
  have hQvol := hQp₁.trans (multivariateGaussian_absolutelyContinuous_volume _ .one)
  have hQQstar : Q ≪ tiltedGaussian (μ k₁) (μ k₂) t :=
    hQvol.trans (volume_absolutelyContinuous_multivariateGaussian _ .one)
  have hchain : (fun x ↦ (1 - t) * llr Q (multivariateGaussian (μ k₁) 1) x +
      t * llr Q (multivariateGaussian (μ k₂) 1) x) =ᵐ[Q]
      fun x ↦ llr Q (tiltedGaussian (μ k₁) (μ k₂) t) x +
        t * (1 - t) * ‖μ k₁ - μ k₂‖ ^ 2 / 2 := by
    filter_upwards [TauCeti.llr_add_llr hQQstar hQp₁, TauCeti.llr_add_llr hQQstar hQp₂,
      hQvol.ae_le (tilted_llr_sum_ae_volume (μ k₁) (μ k₂) t)] with x hx1 hx2 ha
    simp only [Pi.add_apply] at hx1 hx2; rw [← hx1, ← hx2]; linarith [ha]
  have hIQ : Integrable (llr Q (tiltedGaussian (μ k₁) (μ k₂) t)) Q :=
    (((hI1.const_mul (1 - t)).add (hI2.const_mul t)).sub
      (integrable_const (t * (1 - t) * ‖μ k₁ - μ k₂‖ ^ 2 / 2))).congr
      (hchain.mono fun x hx ↦ by simp only [Pi.sub_apply, Pi.add_apply] at *; linarith)
  rw [toReal_klDiv_of_measure_eq hQp₁ (by simp), toReal_klDiv_of_measure_eq hQp₂ (by simp),
    toReal_klDiv_of_measure_eq hQQstar (by simp), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hI1.const_mul (1 - t)) (hI2.const_mul t), integral_congr_ae hchain,
    integral_add hIQ (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma chernoffTiltWeight_eq_zero_iff {K L : ℕ} {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (k : Fin K) (l : Fin (L + 1)) :
    chernoffTiltWeight P k₁ k₂ t k l = 0 ↔ P k k₁ l = 0 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simp [chernoffTiltWeight_def]
  rcases eq_or_lt_of_le ht.2 with rfl | ht1; · simp [chernoffTiltWeight_def, hsupp k l]
  rw [chernoffTiltWeight_def, mul_eq_zero, Real.rpow_eq_zero (edgeProb_nonneg hP k k₁ l)
    (sub_pos.mpr ht1).ne', Real.rpow_eq_zero (edgeProb_nonneg hP k k₂ l) ht0.ne',
    hsupp k l, or_self]

private lemma continuousOn_chernoffWeightedKL {K L : ℕ} (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) (r : Fin K) (hr : r = k₁ ∨ r = k₂) :
    ContinuousOn (fun t : ℝ ↦ ∑ k, α k * discreteKLDiv (fun l ↦
      chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k) (P k r))
      (Set.Icc 0 1) := by
  have hcw k l : Continuous (fun t : ℝ ↦ chernoffTiltWeight P k₁ k₂ t k l) := by
    by_cases h0 : P k k₁ l = 0
    · exact continuous_const.congr (f := fun _ : ℝ ↦ (0 : ℝ)) fun t ↦ by
        rw [chernoffTiltWeight_def, h0, (hsupp k l).1 h0]; by_cases ht : t = 0 <;> simp [ht]
    · simp_rw [chernoffTiltWeight_def]
      exact (continuous_const.rpow (continuous_const.sub continuous_id) fun _ ↦ Or.inl
        (edgeProb_pos hP h0).ne').mul (continuous_const.rpow continuous_id fun _ ↦ Or.inl
        (edgeProb_pos hP (mt (hsupp k l).2 h0)).ne')
  simp_rw [discreteKLDiv_eq_sum]
  refine continuousOn_finsetSum Finset.univ fun k _ ↦ .mul continuousOn_const <|
    continuousOn_finsetSum Finset.univ fun l _ ↦ ?_
  by_cases h0 : P k k₁ l = 0
  · exact continuousOn_const.congr (f := fun _ : ℝ ↦ (0 : ℝ)) fun t ht ↦ by
      simp [(chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).2 h0]
  · have hpr := hr.elim (fun h ↦ h ▸ edgeProb_pos hP h0)
      fun h ↦ h ▸ edgeProb_pos hP (mt (hsupp k l).2 h0)
    have hden t (ht : t ∈ Set.Icc (0 : ℝ) 1) : chernoffNormalizer P k₁ k₂ t k ≠ 0 :=
      (chernoffNormalizer_pos hP hsupp ht k).ne'
    have hq : ContinuousOn
        (fun t ↦ chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k)
        (Set.Icc 0 1) := by
      simp_rw [chernoffNormalizer_def]
      exact (hcw k l).continuousOn.div
        (continuousOn_finsetSum Finset.univ fun m _ ↦ (hcw k m).continuousOn)
        fun t ht ↦ by simpa [chernoffNormalizer_def] using hden t ht
    refine hq.mul ((hq.div continuousOn_const fun _ _ ↦ hpr.ne').log fun t ht ↦ ?_)
    have hw := lt_of_le_of_ne (chernoffTiltWeight_nonneg hP k₁ k₂ t k l)
      (Ne.symm (mt (chernoffTiltWeight_eq_zero_iff hP hsupp ht k l).1 h0))
    exact (div_pos (div_pos hw (chernoffNormalizer_pos hP hsupp ht k)) hpr).ne'

private lemma sum_ofReal_klDiv_pmf_eq {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (q : Fin K → PMF (Fin (L + 1))) (r : Fin K)
    (hq : ∀ k, (q k).support ⊆ (edgePMF hP k r).support) :
    ∑ k, ENNReal.ofReal (α k) * klDiv (q k).toMeasure (edgePMF hP k r).toMeasure =
      ENNReal.ofReal (∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [ENNReal.ofReal_mul (alpha_pos hα k).le, ENNReal.ofReal_toReal
      (klDiv_ne_top ((pmf_toMeasure_ac_iff _ _).2 (hq k)) .of_finite)]

private lemma coupledObj_le_clsbmJointDivergenceENN {K L d : ℕ} {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (qA : Fin K → PMF (Fin (L + 1))) (Q_X : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure Q_X] :
    ENNReal.ofReal (edgeChernoffObjective α P k₁ k₂ t +
        (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) ≤
      clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X := by
  by_cases htop : clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X = ⊤; · simp [htop]
  change clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X ≠ ⊤ at htop
  rw [clsbmJointDivergenceENN_def, max_ne_top_iff, ENNReal.add_ne_top, ENNReal.add_ne_top] at htop
  have hn_inv : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
  have hQ r (hr : (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ r) 1) ≠ ⊤) :
      klDiv Q_X (multivariateGaussian (μ r) 1) ≠ ⊤ := fun h ↦ hr (by simp [h, hn_inv])
  have hE : edgeDivENN α hP k₁ k₂ qA ≠ ⊤ :=
    edgeDivENN_def α hP k₁ k₂ qA ▸ max_ne_top_iff.2 ⟨htop.1.1, htop.2.1⟩
  have hA : attrDivENN μ k₁ k₂ Q_X ≠ ⊤ :=
    attrDivENN_def μ k₁ k₂ Q_X ▸ max_ne_top_iff.2 ⟨hQ k₁ htop.1.2, hQ k₂ htop.2.2⟩
  have hsub := (edgeDivENN_ne_top_iff hα hP).1 hE
  have hsum r (hq : ∀ k, (qA k).support ⊆ (edgePMF hP k r).support)
      (hQr : klDiv Q_X (multivariateGaussian (μ r) 1) ≠ ⊤)
      (htr : ∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k r).toMeasure ≠ ⊤) :
      (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k r).toMeasure +
        (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ r) 1)).toReal =
      ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k r).toMeasure).toReal +
        (n : ℝ)⁻¹ * (klDiv Q_X (multivariateGaussian (μ r) 1)).toReal := by
    rw [ENNReal.toReal_add htr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by positivity)) hQr),
      sum_ofReal_klDiv_pmf_eq hα hP qA r hq, ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦
        mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg),
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have htop_j := max_ne_top_iff.2 ⟨ENNReal.add_ne_top.2 htop.1, ENNReal.add_ne_top.2 htop.2⟩
  rw [clsbmJointDivergenceENN_def, ← ENNReal.ofReal_toReal htop_j,
    ENNReal.toReal_max (ENNReal.add_ne_top.2 htop.1) (ENNReal.add_ne_top.2 htop.2),
    hsum k₁ hsub.1 (hQ k₁ htop.1.2) htop.1.1, hsum k₂ hsub.2 (hQ k₂ htop.2.2) htop.2.1]
  set R₁ := ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal +
    (n : ℝ)⁻¹ * (klDiv Q_X (multivariateGaussian (μ k₁) 1)).toReal
  set R₂ := ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure).toReal +
    (n : ℝ)⁻¹ * (klDiv Q_X (multivariateGaussian (μ k₂) 1)).toReal
  have hpyA := edgeChernoff_pythagorean α hP hsupp ht hsub.1
  have hpyX := gaussian_tilted_pythagorean μ k₁ k₂ t hA
  have hnn : 0 ≤ ∑ k, α k * (klDiv (qA k).toMeasure
      (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal +
      (n : ℝ)⁻¹ * (klDiv Q_X (tiltedGaussian (μ k₁) (μ k₂) t)).toReal :=
    add_nonneg (Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg)
      (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) ENNReal.toReal_nonneg)
  have hcomb : (1 - t) * R₁ + t * R₂ =
      (∑ k, α k * (klDiv (qA k).toMeasure (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal +
        (n : ℝ)⁻¹ * (klDiv Q_X (tiltedGaussian (μ k₁) (μ k₂) t)).toReal) +
      (edgeChernoffObjective α P k₁ k₂ t + (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) := by
    calc (1 - t) * R₁ + t * R₂
        = ((1 - t) * ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure).toReal +
            t * ∑ k, α k * (klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure).toReal) +
          (n : ℝ)⁻¹ * ((1 - t) * (klDiv Q_X (multivariateGaussian (μ k₁) 1)).toReal +
            t * (klDiv Q_X (multivariateGaussian (μ k₂) 1)).toReal) := by dsimp [R₁, R₂]; ring
      _ = _ := by rw [hpyA, hpyX]; ring
  exact ENNReal.ofReal_le_ofReal (by nlinarith [ht.1, ht.2, le_max_left R₁ R₂, le_max_right R₁ R₂])

/-- Exact Chernoff duality for the coupled pairwise problem (`main.tex:841-857`). -/
theorem clsbmJointPairOpt_eq_sSup_chernoff {K L d : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) {k₁ k₂ : Fin K}
    (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) :
    clsbmJointPairOpt α hP μ n k₁ k₂ =
      sSup ((fun t : ℝ ↦ edgeChernoffObjective α P k₁ k₂ t +
        (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) '' Set.Icc 0 1) := by
  let S r (q : Fin K → PMF (Fin (L + 1))) (Q : Measure (EuclideanSpace ℝ (Fin d))) :=
    ∑ k, α k * (klDiv (q k).toMeasure (edgePMF hP k r).toMeasure).toReal +
      (n : ℝ)⁻¹ * (klDiv Q (multivariateGaussian (μ r) 1)).toReal
  let f r (t : ℝ) := ∑ k, α k * discreteKLDiv (fun l ↦
    chernoffTiltWeight P k₁ k₂ t k l / chernoffNormalizer P k₁ k₂ t k) (P k r)
  let F₁ (t : ℝ) := f k₁ t + (n : ℝ)⁻¹ * (t ^ 2 * ‖μ k₁ - μ k₂‖ ^ 2 / 2)
  let F₂ (t : ℝ) := f k₂ t + (n : ℝ)⁻¹ * ((1 - t) ^ 2 * ‖μ k₁ - μ k₂‖ ^ 2 / 2)
  have hsub₁ t (ht : t ∈ Set.Icc (0 : ℝ) 1) k := (support_chernoffEdgePMF hP hsupp t ht k).subset
  have hsub₂ t (ht : t ∈ Set.Icc (0 : ℝ) 1) k :
      (chernoffEdgePMF hP hsupp t ht k).support ⊆ (edgePMF hP k k₂).support := fun l hl ↦ by
    have h1 : 0 < P k k₁ l := by simpa [PMF.mem_support_iff, edgePMF_apply] using hsub₁ t ht k hl
    simpa [PMF.mem_support_iff, edgePMF_apply] using edgeProb_pos hP (mt (hsupp k l).2 h1.ne')
  have hF₁_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F₁ t = S k₁ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) := by
    simp only [F₁, S, f]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [toReal_klDiv_pmf_eq_discreteKLDiv (hsub₁ t ht k)]
        simp_rw [chernoffEdgePMF_toReal, edgePMF_toReal]
    · rw [klDiv_tiltedGaussian_left, ENNReal.toReal_ofReal (by positivity)]
  have hF₂_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      F₂ t = S k₂ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) := by
    simp only [F₂, S, f]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [toReal_klDiv_pmf_eq_discreteKLDiv (hsub₂ t ht k)]
        simp_rw [chernoffEdgePMF_toReal, edgePMF_toReal]
    · rw [klDiv_tiltedGaussian_right, ENNReal.toReal_ofReal (by positivity)]
  have hS_nn r q Q : 0 ≤ S r q Q := add_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg)
    (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) ENNReal.toReal_nonneg)
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (((continuousOn_chernoffWeightedKL α hP hsupp k₁ (Or.inl rfl)).add (continuousOn_const.mul
      (((continuousOn_id.pow 2).mul continuousOn_const).div_const 2))).sub
      ((continuousOn_chernoffWeightedKL α hP hsupp k₂ (Or.inr rfl)).add (continuousOn_const.mul
        ((((continuousOn_const.sub continuousOn_id).pow 2).mul continuousOn_const).div_const 2))))
    ⟨by change F₁ 0 - F₂ 0 ≤ 0; rw [hF₁_eq (by simp), hF₂_eq (by simp)]
        have h0 : S k₁ (chernoffEdgePMF hP hsupp 0 (by simp))
            (tiltedGaussian (μ k₁) (μ k₂) 0) = 0 := by
          simp [S, chernoffEdgePMF_zero, klDiv_self, klDiv_tiltedGaussian_left]
        linarith [hS_nn k₂ (chernoffEdgePMF hP hsupp 0 (by simp)) (tiltedGaussian (μ k₁) (μ k₂) 0)],
     by change 0 ≤ F₁ 1 - F₂ 1; rw [hF₁_eq (by simp), hF₂_eq (by simp)]
        have h1 : S k₂ (chernoffEdgePMF hP hsupp 1 (by simp))
            (tiltedGaussian (μ k₁) (μ k₂) 1) = 0 := by
          simp [S, chernoffEdgePMF_one, klDiv_self, klDiv_tiltedGaussian_right]
        linarith [hS_nn k₁ (chernoffEdgePMF hP hsupp 1 (by simp)) (tiltedGaussian (μ k₁) (μ k₂) 1)]⟩
  have heq : S k₁ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) =
      S k₂ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) := by
    rw [← hF₁_eq ht, ← hF₂_eq ht]; exact sub_eq_zero.mp hgt
  have hobj : S k₁ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) =
      edgeChernoffObjective α P k₁ k₂ t + (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2 := by
    have hpyA := edgeChernoff_pythagorean α hP hsupp ht (hsub₁ t ht)
    simp only [klDiv_self, ENNReal.toReal_zero, mul_zero, Finset.sum_const_zero, zero_add] at hpyA
    have hpyX := gaussian_tilted_pythagorean μ k₁ k₂ t (Q := tiltedGaussian (μ k₁) (μ k₂) t)
      (by rw [attrDivENN_def, klDiv_tiltedGaussian_left, klDiv_tiltedGaussian_right]; simp)
    simp only [klDiv_self, ENNReal.toReal_zero, zero_add] at hpyX
    calc S k₁ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t)
        = (1 - t) * S k₁ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) +
            t * S k₂ (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t) := by
          rw [← heq]; ring
      _ = ((1 - t) * ∑ k, α k * (klDiv (chernoffEdgePMF hP hsupp t ht k).toMeasure
              (edgePMF hP k k₁).toMeasure).toReal +
            t * ∑ k, α k * (klDiv (chernoffEdgePMF hP hsupp t ht k).toMeasure
              (edgePMF hP k k₂).toMeasure).toReal) +
          (n : ℝ)⁻¹ * ((1 - t) * (klDiv (tiltedGaussian (μ k₁) (μ k₂) t)
              (multivariateGaussian (μ k₁) 1)).toReal +
            t * (klDiv (tiltedGaussian (μ k₁) (μ k₂) t)
              (multivariateGaussian (μ k₂) 1)).toReal) := by dsimp [S]; ring
      _ = edgeChernoffObjective α P k₁ k₂ t +
            (n : ℝ)⁻¹ * (t * (1 - t) * ‖μ k₁ - μ k₂‖ ^ 2 / 2) := by rw [hpyA, hpyX]
      _ = edgeChernoffObjective α P k₁ k₂ t +
            (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2 := by ring
  have henn : clsbmJointDivergenceENN α hP μ n k₁ k₂ (chernoffEdgePMF hP hsupp t ht)
      (tiltedGaussian (μ k₁) (μ k₂) t) =
      ENNReal.ofReal (edgeChernoffObjective α P k₁ k₂ t +
        (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) := by
    rw [clsbmJointDivergenceENN_def]
    have hn_eq : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]
    have hsum r (hr : ∀ k, (chernoffEdgePMF hP hsupp t ht k).support ⊆ (edgePMF hP k r).support)
        (c : ℝ) (hc : 0 ≤ c) (hkl_eq : klDiv (tiltedGaussian (μ k₁) (μ k₂) t)
          (multivariateGaussian (μ r) 1) = ENNReal.ofReal c) :
        ∑ k, ENNReal.ofReal (α k) * klDiv (chernoffEdgePMF hP hsupp t ht k).toMeasure
          (edgePMF hP k r).toMeasure + (n : ℝ≥0∞)⁻¹ *
          klDiv (tiltedGaussian (μ k₁) (μ k₂) t) (multivariateGaussian (μ r) 1) =
        ENNReal.ofReal (S r (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t)) := by
      rw [sum_ofReal_klDiv_pmf_eq hα hP _ r hr, hkl_eq, hn_eq,
        ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le
          ENNReal.toReal_nonneg) (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) hc)]
      simp only [S, hkl_eq, ENNReal.toReal_ofReal hc]
    rw [hsum k₁ (hsub₁ t ht) _ (by positivity) (klDiv_tiltedGaussian_left ..),
      hsum k₂ (hsub₂ t ht) _ (by positivity) (klDiv_tiltedGaussian_right ..), ← heq, max_self, hobj]
  have hle : (⨅ qA, ⨅ Q_X, ⨅ (_ : IsProbabilityMeasure Q_X),
      clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X) ≤
      ENNReal.ofReal (edgeChernoffObjective α P k₁ k₂ t +
        (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2) :=
    (iInf_le _ (chernoffEdgePMF hP hsupp t ht)).trans <| (iInf_le _ _).trans
      ((iInf_le _ (instIsProbabilityMeasureTiltedGaussian ..)).trans_eq henn)
  have hopt : clsbmJointPairOpt α hP μ n k₁ k₂ =
      edgeChernoffObjective α P k₁ k₂ t + (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2 := by
    rw [clsbmJointPairOpt_def, le_antisymm hle (le_iInf fun qA ↦ le_iInf fun Q_X ↦ le_iInf fun _ ↦
      coupledObj_le_clsbmJointDivergenceENN hα hP μ hn hsupp ht qA Q_X),
      ENNReal.toReal_ofReal (hobj ▸ hS_nn k₁ _ _)]
  have hub s (hs : s ∈ Set.Icc (0 : ℝ) 1) : edgeChernoffObjective α P k₁ k₂ s +
      (s * (1 - s) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2 ≤ clsbmJointPairOpt α hP μ n k₁ k₂ :=
    (ENNReal.ofReal_le_ofReal_iff (hopt ▸ hobj ▸ hS_nn k₁ _ _)).1 <|
      (coupledObj_le_clsbmJointDivergenceENN hα hP μ hn hsupp hs
        (chernoffEdgePMF hP hsupp t ht) (tiltedGaussian (μ k₁) (μ k₂) t)).trans_eq
        (henn.trans (congrArg ENNReal.ofReal hopt.symm))
  exact le_antisymm (hopt ▸ le_csSup ⟨clsbmJointPairOpt α hP μ n k₁ k₂,
      by rintro _ ⟨s, hs, rfl⟩; exact hub s hs⟩ ⟨t, ht, rfl⟩)
    (csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hub s hs))

/-- Exact minimax Chernoff duality for `clsbmJointDivergence` (`main.tex:841-857`). -/
theorem clsbmJointDivergence_eq_max_chernoff {K L d : ℕ} (hK : 2 ≤ K) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n)
    (hsupp : ∀ k₁ k₂ k l, P k k₁ l = 0 ↔ P k k₂ l = 0) :
    clsbmJointDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        (fun p ↦ sSup ((fun t : ℝ ↦ edgeChernoffObjective α P p.1 p.2 t +
          (t * (1 - t) / (2 * (n : ℝ))) * ‖μ p.1 - μ p.2‖ ^ 2) '' Set.Icc 0 1)) :=
  clsbmJointDivergence_def hK α hP μ n ▸ inf'_distinct_congr hK fun k₁ k₂ _ ↦
    clsbmJointPairOpt_eq_sSup_chernoff hα hP μ hn (hsupp k₁ k₂)

private lemma edgeChernoffApprox_bddAbove {K L : ℕ} {α : Fin K → ℝ} (hα : IsValidAlpha α)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P) (k₁ k₂ : Fin K) :
    BddAbove (edgeChernoffApprox α P k₁ k₂ '' Set.Icc 0 1) := by
  refine ⟨∑ k : Fin K, α k * ∑ l : Fin L, (P k k₁ l.succ + P k k₂ l.succ), ?_⟩
  rintro _ ⟨t, ht, rfl⟩; rw [edgeChernoffApprox_def]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_)
    (alpha_pos hα k).le
  have h1 := mul_le_mul_of_nonneg_right (show (1 - t) ≤ 1 by linarith [ht.1])
    (edgeProb_nonneg hP k k₁ l.succ)
  have h2 := mul_le_mul_of_nonneg_right ht.2 (edgeProb_nonneg hP k k₂ l.succ)
  have h3 := mul_nonneg (Real.rpow_nonneg (edgeProb_nonneg hP k k₁ l.succ) (1 - t))
    (Real.rpow_nonneg (edgeProb_nonneg hP k k₂ l.succ) t)
  linarith

private lemma sSup_Icc_asymp_bounds {K L : ℕ} [NeZero K] [NeZero L] {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (k₁ k₂ : Fin K) (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (hsmall : (L : ℝ) * edgeMaxProb P ≤ 1 / 4) (g : ℝ → ℝ) (hg_nn : ∀ t ∈ Set.Icc 0 1, 0 ≤ g t)
    (hg_bdd : BddAbove (g '' Set.Icc 0 1)) :
    sSup ((fun t ↦ edgeChernoffApprox α P k₁ k₂ t + g t) '' Set.Icc 0 1) ≤
      sSup ((fun t ↦ edgeChernoffObjective α P k₁ k₂ t + g t) '' Set.Icc 0 1) ∧
      sSup ((fun t ↦ edgeChernoffObjective α P k₁ k₂ t + g t) '' Set.Icc 0 1) ≤
        (1 + 40 * (L : ℝ) * edgeMaxProb P) *
          sSup ((fun t ↦ edgeChernoffApprox α P k₁ k₂ t + g t) '' Set.Icc 0 1) := by
  have hLp_nn : 0 ≤ (L : ℝ) * edgeMaxProb P := mul_nonneg (Nat.cast_nonneg L)
    ((edgeProb_nonneg hP 0 0 (0 : Fin L).succ).trans (le_edgeMaxProb P 0 0 0))
  obtain ⟨Ba, hBa⟩ := edgeChernoffApprox_bddAbove hα hP k₁ k₂; obtain ⟨Bg, hBg⟩ := hg_bdd
  have hbddA : BddAbove ((fun t ↦ edgeChernoffApprox α P k₁ k₂ t + g t) '' Set.Icc 0 1) :=
    ⟨Ba + Bg, by rintro _ ⟨t, ht, rfl⟩; exact add_le_add (hBa ⟨t, ht, rfl⟩) (hBg ⟨t, ht, rfl⟩)⟩
  have hterm t (ht : t ∈ Set.Icc (0 : ℝ) 1) : edgeChernoffObjective α P k₁ k₂ t + g t ≤
      (1 + 40 * (L : ℝ) * edgeMaxProb P) * (edgeChernoffApprox α P k₁ k₂ t + g t) := by
    have hE := edgeChernoffObjective_le_mul_edgeChernoffApprox hα hP hsmall k₁ k₂ ht
    have hG := hg_nn t ht; nlinarith
  have hbddO : BddAbove ((fun t ↦ edgeChernoffObjective α P k₁ k₂ t + g t) '' Set.Icc 0 1) :=
    ⟨(1 + 40 * (L : ℝ) * edgeMaxProb P) * sSup ((fun t ↦ edgeChernoffApprox α P k₁ k₂ t + g t) ''
      Set.Icc 0 1), fun _ ⟨t, ht, htx⟩ ↦ htx ▸ (hterm t ht).trans
        (mul_le_mul_of_nonneg_left (le_csSup hbddA ⟨t, ht, rfl⟩) (by linarith))⟩
  refine ⟨csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_, csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (add_le_add (edgeChernoffApprox_le_edgeChernoffObjective hα hP hsupp ht) le_rfl).trans
      (le_csSup hbddO ⟨t, ht, rfl⟩)
  · rintro _ ⟨t, ht, rfl⟩
    exact (hterm t ht).trans (mul_le_mul_of_nonneg_left (le_csSup hbddA ⟨t, ht, rfl⟩) (by linarith))

private lemma inf'_distinct_mono_mul {K : ℕ} (hK : 2 ≤ K) {f g : Fin K × Fin K → ℝ} {c : ℝ}
    (h : ∀ k₁ k₂, k₁ ≠ k₂ → f (k₁, k₂) ≤ g (k₁, k₂) ∧ g (k₁, k₂) ≤ c * f (k₁, k₂)) :
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ f ≤
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ g ∧
    (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ g ≤
      c * (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ f := by
  let s := Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)
  have hs : s.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [s]⟩
  refine ⟨Finset.le_inf' hs _ fun p hp ↦ (Finset.inf'_le f (by simpa [s] using hp)).trans
      (h p.1 p.2 (Finset.mem_filter.mp hp).2).1, ?_⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_mem_eq_inf' hs f
  exact hmin ▸ (Finset.inf'_le g hp).trans (h p.1 p.2 (Finset.mem_filter.mp hp).2).2

/-- Sharp `(1 + O(L * edgeMaxProb P))` asymptotic equivalence for decoupled `clsbmDivergence`. -/
theorem clsbmDivergence_asymp_decoupled {K L d : ℕ} [NeZero K] [NeZero L] (hK : 2 ≤ K)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (hsupp : ∀ k₁ k₂ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (hsmall : (L : ℝ) * edgeMaxProb P ≤ 1 / 4) :
    decoupledChernoffRHS hK α P μ n ≤ clsbmDivergence hK α hP μ n ∧
      clsbmDivergence hK α hP μ n ≤
        (1 + 40 * (L : ℝ) * edgeMaxProb P) * decoupledChernoffRHS hK α P μ n := by
  have hLp_nn : 0 ≤ (L : ℝ) * edgeMaxProb P := mul_nonneg (Nat.cast_nonneg L)
    ((edgeProb_nonneg hP 0 0 (0 : Fin L).succ).trans (le_edgeMaxProb P 0 0 0))
  rw [decoupledChernoffRHS_def, clsbmDivergence_def]
  refine inf'_distinct_mono_mul hK fun k₁ k₂ _ ↦ ?_
  rw [decoupledChernoffPairRHS_def, pairDivergence_def, attrDivOpt_eq,
    edgeDivOpt_eq_sSup_chernoff_of_support hα hP (hsupp k₁ k₂)]
  have hb := sSup_Icc_asymp_bounds hα hP k₁ k₂ (hsupp k₁ k₂) hsmall (fun _ ↦ 0)
    (fun _ _ ↦ le_rfl) ⟨0, by rintro _ ⟨_, _, rfl⟩; rfl⟩
  simp only [add_zero] at hb
  have hgauss : (n : ℝ)⁻¹ * (‖μ k₁ - μ k₂‖ ^ 2 / 8) = ‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ)) := by ring
  have hgnn : 0 ≤ ‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ)) := by positivity
  rw [hgauss]; exact ⟨by linarith [hb.1], by nlinarith [hb.2]⟩

/-- Sharp `(1 + O(L * edgeMaxProb P))` asymptotic equivalence for coupled `clsbmJointDivergence`. -/
theorem clsbmJointDivergence_asymp_coupled {K L d : ℕ} [NeZero K] [NeZero L] (hK : 2 ≤ K)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (hsupp : ∀ k₁ k₂ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n)
    (hsmall : (L : ℝ) * edgeMaxProb P ≤ 1 / 4) :
    remarkChernoffRHS hK α P μ n ≤ clsbmJointDivergence hK α hP μ n ∧
      clsbmJointDivergence hK α hP μ n ≤
        (1 + 40 * (L : ℝ) * edgeMaxProb P) * remarkChernoffRHS hK α P μ n := by
  rw [remarkChernoffRHS_def, clsbmJointDivergence_def]
  refine inf'_distinct_mono_mul hK fun k₁ k₂ _ ↦ ?_
  rw [remarkChernoffPairRHS_eq_of_isValidAlpha hα,
    clsbmJointPairOpt_eq_sSup_chernoff hα hP μ hn (hsupp k₁ k₂)]
  refine sSup_Icc_asymp_bounds hα hP k₁ k₂ (hsupp k₁ k₂) hsmall
    (fun t ↦ (t * (1 - t) / (2 * (n : ℝ))) * ‖μ k₁ - μ k₂‖ ^ 2)
    (fun t ht ↦ mul_nonneg (div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by positivity))
      (sq_nonneg _))
    ⟨‖μ k₁ - μ k₂‖ ^ 2 / (2 * (n : ℝ)), fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ?_⟩
  have ht1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
  exact (mul_le_mul_of_nonneg_right ht1 (by positivity :
    0 ≤ ‖μ k₁ - μ k₂‖ ^ 2 / (2 * (n : ℝ)))).trans_eq' (by ring) |>.trans_eq (one_mul _)

/-! ### 4. Counterexamples to Literal `remark_D` and Exact Specializations -/

private lemma clsbmDivergence_two {L d : ℕ} (α : Fin 2 → ℝ)
    {P : Fin 2 → Fin 2 → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (μ : Fin 2 → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    clsbmDivergence (by decide : 2 ≤ 2) α hP μ n = pairDivergence α hP μ n 0 1 := by
  refine le_antisymm (clsbmDivergence_le_pairDivergence (by decide : 2 ≤ 2) α hP μ n (by decide)) ?_
  rw [clsbmDivergence_def]; refine Finset.le_inf' _ _ fun ⟨a, b⟩ hq ↦ ?_
  have hne : a ≠ b := (Finset.mem_filter.mp hq).2
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · exact le_rfl
  · dsimp only
    rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl, show (⟨0, by omega⟩ : Fin 2) = 0 from rfl,
      pairDivergence_def, pairDivergence_def]
    have hA : attrDivOpt μ 0 1 = attrDivOpt μ 1 0 := by
      rw [attrDivOpt_eq, attrDivOpt_eq, norm_sub_rev]
    have hE : edgeDivOpt α hP 0 1 = edgeDivOpt α hP 1 0 := by
      rw [edgeDivOpt_def, edgeDivOpt_def]
      exact congrArg ENNReal.toReal
        (iInf_congr fun q ↦ by rw [edgeDivENN_def, edgeDivENN_def, max_comm])
    rw [hE, hA]
  · exact absurd rfl hne

private lemma edgeChernoffObjective_le_edgeDivOpt {K L : ℕ} {α : Fin K → ℝ}
    (hα : IsValidAlpha α) {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {k₁ k₂ : Fin K} (hsupp : ∀ k l, P k k₁ l = 0 ↔ P k k₂ l = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    edgeChernoffObjective α P k₁ k₂ t ≤ edgeDivOpt α hP k₁ k₂ := by
  obtain ⟨t₀, ht₀, h1, h2, _, _⟩ := exists_chernoffEdgePMF_eq_edgeDivOpt hα hP hsupp
  have hpy := edgeChernoff_pythagorean α hP hsupp ht
    (fun k ↦ (support_chernoffEdgePMF hP hsupp t₀ ht₀ k).subset)
  have hkl : 0 ≤ ∑ k, α k * (klDiv (chernoffEdgePMF hP hsupp t₀ ht₀ k).toMeasure
      (chernoffEdgePMF hP hsupp t ht k).toMeasure).toReal :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le ENNReal.toReal_nonneg
  rw [h1, h2] at hpy; linarith

/-- Literal equality in `remark_D` (`main.tex:429`) fails for arbitrarily small `edgeMaxProb P > 0`,
even with `μ = 0` and `Assumption1 P μ 2 1` (`-log (1 - x) > x`). -/
theorem remark_D_literal_false :
    ∀ ε : ℝ, 0 < ε → ∃ (α : Fin 2 → ℝ) (P : Fin 2 → Fin 2 → Fin 2 → ℝ)
      (hP : IsValidEdgeProb P) (μ : Fin 2 → EuclideanSpace ℝ (Fin 1)),
      IsValidAlpha α ∧ Assumption1 P μ 2 1 ∧ 0 < edgeMaxProb P ∧ edgeMaxProb P < ε ∧
        clsbmDivergence (by decide : 2 ≤ 2) α hP μ 1 ≠
          remarkChernoffRHS (by decide : 2 ≤ 2) α P μ 1 := by
  intro ε hε; let p := min (ε / 2) (1 / 4)
  have hp_pos : 0 < p := lt_min (half_pos hε) (by norm_num)
  have hp_le : p ≤ 1 / 4 := min_le_right _ _
  have hp_eps : p < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P : Fin 2 → Fin 2 → Fin 2 → ℝ := fun i j l ↦
    if l = 1 then (if i = j then p else p / 2) else (if i = j then 1 - p else 1 - p / 2)
  let μ : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  have hα : IsValidAlpha α := (isValidAlpha_iff α).2 ⟨fun _ ↦ by norm_num [α],
    by rw [Fin.sum_univ_two]; norm_num [α]⟩
  have hP : IsValidEdgeProb P := (isValidEdgeProb_iff P).2
    ⟨fun i j l ↦ by by_cases hl : l = 1 <;> by_cases hij : i = j <;> simp [P, hl, hij] <;> linarith,
     fun i j ↦ by rw [Fin.sum_univ_two]; by_cases hij : i = j <;> simp [P, hij],
     fun i j l ↦ by by_cases hl : l = 1 <;> by_cases hij : i = j <;> simp [P, hl, hij, eq_comm]⟩
  have hAssump : Assumption1 P μ 2 1 := (assumption1_iff P μ 2 1).2 ⟨by norm_num, by norm_num,
    fun l i j k ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [P] <;> linarith,
    fun i ↦ by simp [μ]⟩
  have hmax : edgeMaxProb P = p := le_antisymm
    (edgeMaxProb_le_iff P |>.2 fun i j l ↦ by
      by_cases hij : i = j <;> simp [P, hij, Fin.eq_zero l, Fin.succ_zero_eq_one]; linarith)
    (le_edgeMaxProb P 0 0 0)
  have hbound : ∀ l i j k, P i j l ≤ 2 * P i k l := ((assumption1_iff P μ 2 1).1 hAssump).2.2.1
  let c : ℝ := 3 * p / 4 - Real.sqrt p * Real.sqrt (p / 2)
  have hc_lt_obj : c < edgeChernoffObjective α P 0 1 (1 / 2) := by
    have hZ (k : Fin 2) : chernoffNormalizer P 0 1 (1 / 2) k =
        Real.sqrt (1 - p) * Real.sqrt (1 - p / 2) + Real.sqrt p * Real.sqrt (p / 2) := by
      rw [chernoffNormalizer_def, Fin.sum_univ_two]
      simp_rw [chernoffTiltWeight_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow]
      fin_cases k <;> simp [P]; ring
    have hsq_pos : 0 < (Real.sqrt (1 - p) - Real.sqrt (1 - p / 2)) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.2 (Real.sqrt_lt_sqrt (by linarith) (by linarith)).ne)
    have hgm_lt : Real.sqrt (1 - p) * Real.sqrt (1 - p / 2) < 1 - 3 * p / 4 := by
      have h1 := Real.sq_sqrt (show 0 ≤ 1 - p by linarith)
      have h2 := Real.sq_sqrt (show 0 ≤ 1 - p / 2 by linarith); nlinarith
    have hc_lt1 : c < 1 := by
      have hnn : 0 ≤ Real.sqrt p * Real.sqrt (p / 2) := by positivity
      dsimp only [c]; linarith
    have hlog k : c < -Real.log (chernoffNormalizer P 0 1 (1 / 2) k) :=
      (le_neg_log_one_sub hc_lt1).trans_lt (neg_lt_neg (Real.log_lt_log
        (chernoffNormalizer_pos hP (edgeSupport_iff_of_mul_le hP hbound 0 1) (by norm_num) k)
        (by rw [hZ k]; dsimp [c]; linarith)))
    rw [edgeChernoffObjective_def, Fin.sum_univ_two]
    have h0 := hlog 0; have h1 := hlog 1; dsimp [α]; linarith
  have hclsbm : edgeChernoffObjective α P 0 1 (1 / 2) ≤
      clsbmDivergence (by decide : 2 ≤ 2) α hP μ 1 := by
    rw [clsbmDivergence_two, pairDivergence_def, attrDivOpt_eq]
    rw [show ‖μ 0 - μ 1‖ ^ 2 = 0 by simp [μ], zero_div, mul_zero, add_zero]
    exact edgeChernoffObjective_le_edgeDivOpt hα hP
      (edgeSupport_iff_of_mul_le hP hbound 0 1) (by norm_num)
  have hrhs : remarkChernoffRHS (by decide : 2 ≤ 2) α P μ 1 ≤ c := by
    refine (remarkChernoffRHS_le_pair (by decide : 2 ≤ 2) α P μ 1
      (k₁ := 0) (k₂ := 1) (by decide)).trans ?_
    rw [remarkChernoffPairRHS_eq_of_isValidAlpha hα]
    refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩; dsimp only
    rw [show ‖μ 0 - μ 1‖ ^ 2 = 0 by simp [μ], mul_zero, add_zero, edgeChernoffApprox_def,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one, Fin.succ_zero_eq_one]
    have hP00 : P 0 0 1 = p := rfl; have hP01 : P 0 1 1 = p / 2 := rfl
    have hP10 : P 1 0 1 = p / 2 := rfl; have hP11 : P 1 1 1 = p := rfl
    have hp1 : p ^ (1 - t) * (p / 2) ^ t = p * (1 / 2) ^ t := by
      rw [show p / 2 = p * (1 / 2) by ring, Real.mul_rpow hp_pos.le (by norm_num),
        ← mul_assoc, ← Real.rpow_add hp_pos, sub_add_cancel, Real.rpow_one]
    have hp2 : (p / 2) ^ (1 - t) * p ^ t = p * (1 / 2) ^ (1 - t) := by
      rw [show p / 2 = p * (1 / 2) by ring, Real.mul_rpow hp_pos.le (by norm_num),
        mul_right_comm, ← Real.rpow_add hp_pos, sub_add_cancel, Real.rpow_one]
    have hgm : 2 * Real.sqrt (1 / 2) ≤ (1 / 2 : ℝ) ^ t + (1 / 2 : ℝ) ^ (1 - t) := by
      have ha : 0 ≤ (1 / 2 : ℝ) ^ t := by positivity
      have hb : 0 ≤ (1 / 2 : ℝ) ^ (1 - t) := by positivity
      have hmul : (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) ^ (1 - t) = 1 / 2 := by
        rw [← Real.rpow_add (by norm_num), add_sub_cancel, Real.rpow_one]
      have hsq := _root_.two_mul_le_add_sq (Real.sqrt ((1 / 2 : ℝ) ^ t))
        (Real.sqrt ((1 / 2 : ℝ) ^ (1 - t)))
      rw [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc, ← Real.sqrt_mul ha, hmul] at hsq
      linarith
    have hc_eq : Real.sqrt p * Real.sqrt (p / 2) = p * Real.sqrt (1 / 2) := by
      rw [show p / 2 = p * (1 / 2) by ring, Real.sqrt_mul hp_pos.le, ← mul_assoc,
        Real.mul_self_sqrt hp_pos.le]
    dsimp [α]; rw [hP00, hP01, hP10, hP11, hp1, hp2]; dsimp only [c]; rw [hc_eq]; nlinarith [hp_pos]
  exact ⟨α, P, hP, μ, hα, hAssump, hmax ▸ hp_pos, hmax ▸ hp_eps,
    (hrhs.trans_lt (hc_lt_obj.trans_le hclsbm)).ne'⟩

private lemma remark_D_counterexample_coeff_le (t : ℝ) :
    (1 / 2 : ℝ) * (1 + 255 * t - 256 ^ t) + 800 * t * (1 - t) ≤ 258.5 := by
  have h256_tan (t₀ : ℝ) :
      (256 : ℝ) ^ t = (256 : ℝ) ^ t₀ * Real.exp ((t - t₀) * (8 * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 256),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 256), ← Real.exp_add,
      show Real.log 256 = 8 * Real.log 2 by
        rw [show (256 : ℝ) = 2 ^ (8 : ℕ) by norm_num, Real.log_pow]; norm_num]
    congr 1; ring
  have hpow58 : (256 : ℝ) ^ (5 / 8 : ℝ) = 32 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), show (8 : ℕ) * (5 / 8 : ℝ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]; norm_num
  have hpow12 : (256 : ℝ) ^ (1 / 2 : ℝ) = 16 := by
    rw [show (256 : ℝ) = (16 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]; norm_num
  have hlog_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_lt : Real.log 2 < 0.694 := by linarith [Real.log_two_lt_d9]
  by_cases ht12 : t ≤ 1 / 2
  · have hs : t - 1 / 2 ≤ 0 := by linarith
    have hlex : (t - 1 / 2) * (8 * 0.694) ≤ (t - 1 / 2) * (8 * Real.log 2) := by
      nlinarith [hs, hlog_lt]
    have h1 : 16 * (1 + (t - 1 / 2) * (8 * 0.694)) ≤ (256 : ℝ) ^ t := by
      rw [h256_tan (1 / 2), hpow12]
      exact mul_le_mul_of_nonneg_left
        (by linarith [hlex, Real.add_one_le_exp ((t - 1 / 2) * (8 * Real.log 2))]) (by norm_num)
    nlinarith [sq_nonneg (t - 1 / 2)]
  · by_cases ht58 : t ≤ 5 / 8
    · have hs : 0 ≤ t - 1 / 2 := by linarith
      have hlex : (t - 1 / 2) * (8 * 0.693) ≤ (t - 1 / 2) * (8 * Real.log 2) := by
        nlinarith [hs, hlog_gt]
      have h1 : 16 * (1 + (t - 1 / 2) * (8 * 0.693)) ≤ (256 : ℝ) ^ t := by
        rw [h256_tan (1 / 2), hpow12]
        exact mul_le_mul_of_nonneg_left
          (by linarith [hlex, Real.add_one_le_exp ((t - 1 / 2) * (8 * Real.log 2))]) (by norm_num)
      nlinarith [sq_nonneg (t - 1 / 2 - 83.148 / 1600)]
    · have hs : 0 ≤ t - 5 / 8 := by linarith
      have hlex : (t - 5 / 8) * (8 * 0.693) ≤ (t - 5 / 8) * (8 * Real.log 2) := by
        nlinarith [hs, hlog_gt]
      have h1 : 32 * (1 + (t - 5 / 8) * (8 * 0.693)) ≤ (256 : ℝ) ^ t := by
        rw [h256_tan (5 / 8), hpow58]
        exact mul_le_mul_of_nonneg_left
          (by linarith [hlex, Real.add_one_le_exp ((t - 5 / 8) * (8 * Real.log 2))]) (by norm_num)
      nlinarith [sq_nonneg (t - 5 / 8)]

/-- Even the `(1 + o(1))` asymptotic ratio `clsbmDivergence / remarkChernoffRHS → 1` fails as
`edgeMaxProb P → 0` under uniform `Assumption1` (`main.tex:429` vs decoupled `clsbmDivergence`). -/
theorem remark_D_asymptotic_ratio_false :
    ∃ (α : Fin 2 → ℝ) (P : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (μ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1)) (hP : ∀ m, IsValidEdgeProb (P m)),
      IsValidAlpha α ∧ (∀ m, Assumption1 (P m) (μ m) 256 40) ∧
      (∀ m, 0 < edgeMaxProb (P m)) ∧ Tendsto (fun m ↦ edgeMaxProb (P m)) atTop (𝓝 0) ∧
      (∀ m, 0 < remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1) ∧
      (∀ m, (1.02 : ℝ) * remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1 ≤
        clsbmDivergence (by decide : 2 ≤ 2) α (hP m) (μ m) 1) ∧
      ¬ Tendsto (fun m ↦ clsbmDivergence (by decide : 2 ≤ 2) α (hP m) (μ m) 1 /
        remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1) atTop (𝓝 1) := by
  let p_m : ℕ → ℝ := fun m ↦ (((m : ℝ) + 1000) * 256)⁻¹
  let α : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let P : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun m i j l ↦
    if l = 1 then (if i = 1 ∧ j = 1 then 256 * p_m m else p_m m)
    else (if i = 1 ∧ j = 1 then 1 - 256 * p_m m else 1 - p_m m)
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
  let μ : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun m i ↦
    if i = 0 then 0 else (40 * Real.sqrt (p_m m)) • e₀
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [e₀]
  have hp_pos m : 0 < p_m m := by dsimp [p_m]; positivity
  have hp_ub m : 256 * p_m m ≤ 1 / 1000 := by
    have hm : (1000 : ℝ) ≤ (m : ℝ) + 1000 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    dsimp [p_m]; rw [show 256 * (((m : ℝ) + 1000) * 256)⁻¹ = ((m : ℝ) + 1000)⁻¹ by
      have : (m : ℝ) + 1000 ≠ 0 := by linarith
      field_simp]
    exact ((inv_le_inv₀ (by linarith) (by norm_num)).2 hm).trans_eq (by norm_num)
  have hα : IsValidAlpha α := (isValidAlpha_iff α).2 ⟨fun _ ↦ by norm_num [α],
    by rw [Fin.sum_univ_two]; norm_num [α]⟩
  have hP m : IsValidEdgeProb (P m) := (isValidEdgeProb_iff (P m)).2
    ⟨fun i j l ↦ by have := hp_pos m; have := hp_ub m
                    by_cases hl : l = 1 <;> by_cases hij : i = 1 ∧ j = 1 <;>
                      simp [P, hl, hij] <;> linarith,
     fun i j ↦ by rw [Fin.sum_univ_two]; by_cases hij : i = 1 ∧ j = 1 <;> simp [P, hij],
     fun i j l ↦ by by_cases hl : l = 1 <;> by_cases hij : i = 1 ∧ j = 1 <;>
                      simp [P, hl, hij, and_comm]⟩
  have hnorm m : ‖μ m 0 - μ m 1‖ ^ 2 = 1600 * p_m m := by
    have h0 : μ m 0 = 0 := rfl; have h1 : μ m 1 = (40 * Real.sqrt (p_m m)) • e₀ := rfl
    rw [h0, zero_sub, norm_neg, h1, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs,
      mul_pow, Real.sq_sqrt (hp_pos m).le]; norm_num
  have hAssump m : Assumption1 (P m) (μ m) 256 40 := (assumption1_iff _ _ _ _).2
    ⟨by norm_num, by norm_num,
     fun l i j k ↦ by have := hp_pos m; have := hp_ub m
                      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
                        simp [P] <;> linarith,
     fun i ↦ by fin_cases i
                · simp [μ]
                · change ‖μ m 1‖ ≤ 40
                  have hle : ‖μ m 1‖ ^ 2 ≤ 40 ^ 2 := by
                    have := hnorm m; have h0 : μ m 0 = 0 := rfl
                    rw [h0, zero_sub, norm_neg] at this; linarith [hp_ub m]
                  nlinarith [norm_nonneg (μ m 1)]⟩
  have hmax m : edgeMaxProb (P m) = ((m : ℝ) + 1000)⁻¹ := by
    have h256 : 256 * p_m m = ((m : ℝ) + 1000)⁻¹ := by
      have : (m : ℝ) + 1000 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      dsimp [p_m]; field_simp
    refine le_antisymm (edgeMaxProb_le_iff (P m) |>.2 fun i j l ↦ by
      have := hp_pos m; have := hp_ub m
      by_cases hij : i = 1 ∧ j = 1 <;>
        simp [P, hij, Fin.eq_zero l, Fin.succ_zero_eq_one] <;> linarith)
      ((le_edgeMaxProb (P m) 1 1 0).trans_eq' (by dsimp [P]; simp [h256]))
  have hbound m : ∀ l i j k, P m i j l ≤ 256 * P m i k l :=
    ((assumption1_iff _ _ _ _).1 (hAssump m)).2.2.1
  have hPval m : P m 0 0 1 = p_m m ∧ P m 0 1 1 = p_m m ∧ P m 1 0 1 = p_m m ∧
      P m 1 1 1 = 256 * p_m m := ⟨rfl, rfl, rfl, rfl⟩
  have hpow58 : (256 : ℝ) ^ (5 / 8 : ℝ) = 32 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), show (8 : ℕ) * (5 / 8 : ℝ) = (5 : ℕ) by norm_num,
      Real.rpow_natCast]; norm_num
  have hclsbm_ge m : (4227 / 16 : ℝ) * p_m m ≤
      clsbmDivergence (by decide : 2 ≤ 2) α (hP m) (μ m) 1 := by
    rw [clsbmDivergence_two, pairDivergence_def, attrDivOpt_eq, hnorm m]
    have hobj_le := edgeChernoffObjective_le_edgeDivOpt hα (hP m)
      (edgeSupport_iff_of_mul_le (hP m) (hbound m) 0 1) (by norm_num : (5 / 8 : ℝ) ∈ Set.Icc 0 1)
    have happrox_le := edgeChernoffApprox_le_edgeChernoffObjective hα (hP m)
      (edgeSupport_iff_of_mul_le (hP m) (hbound m) 0 1) (by norm_num : (5 / 8 : ℝ) ∈ Set.Icc 0 1)
    have hval : edgeChernoffApprox α (P m) 0 1 (5 / 8) = (1027 / 16 : ℝ) * p_m m := by
      rw [edgeChernoffApprox_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.succ_zero_eq_one, (hPval m).1, (hPval m).2.1, (hPval m).2.2.1, (hPval m).2.2.2]
      have hterm : p_m m ^ (1 - (5 / 8 : ℝ)) * (256 * p_m m) ^ (5 / 8 : ℝ) = 32 * p_m m := by
        rw [Real.mul_rpow (by norm_num) (hp_pos m).le, hpow58, mul_left_comm,
          ← Real.rpow_add (hp_pos m), sub_add_cancel, Real.rpow_one]
      have hterm0 : p_m m ^ (1 - (5 / 8 : ℝ)) * p_m m ^ (5 / 8 : ℝ) = p_m m := by
        rw [← Real.rpow_add (hp_pos m), sub_add_cancel, Real.rpow_one]
      dsimp [α]; rw [hterm, hterm0]; ring
    linarith
  have hrhs_ub m : remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1 ≤ 258.5 * p_m m := by
    refine (remarkChernoffRHS_le_pair (by decide : 2 ≤ 2) α (P m) (μ m) 1
      (k₁ := 0) (k₂ := 1) (by decide)).trans ?_
    rw [remarkChernoffPairRHS_eq_of_isValidAlpha hα]
    refine csSup_le ⟨_, ⟨0, by simp, rfl⟩⟩ ?_; rintro _ ⟨t, ht, rfl⟩; dsimp only
    have h_eq : edgeChernoffApprox α (P m) 0 1 t +
        (t * (1 - t) / (2 * ((1 : ℕ) : ℝ))) * ‖μ m 0 - μ m 1‖ ^ 2 =
        p_m m * ((1 / 2 : ℝ) * (1 + 255 * t - 256 ^ t) + 800 * t * (1 - t)) := by
      rw [edgeChernoffApprox_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one,
        Fin.succ_zero_eq_one, hnorm m, (hPval m).1, (hPval m).2.1, (hPval m).2.2.1, (hPval m).2.2.2]
      have hterm : p_m m ^ (1 - t) * (256 * p_m m) ^ t = p_m m * (256 : ℝ) ^ t := by
        rw [Real.mul_rpow (by norm_num) (hp_pos m).le, mul_left_comm, ← Real.rpow_add (hp_pos m),
          sub_add_cancel, Real.rpow_one]; ring
      have hterm0 : p_m m ^ (1 - t) * p_m m ^ t = p_m m := by
        rw [← Real.rpow_add (hp_pos m), sub_add_cancel, Real.rpow_one]
      dsimp [α]; rw [hterm, hterm0]; push_cast; ring
    rw [h_eq]
    exact (mul_le_mul_of_nonneg_left (remark_D_counterexample_coeff_le t)
      (hp_pos m).le).trans_eq (mul_comm _ _)
  have hrhs_pos m : 0 < remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1 := by
    have hlb : 200 * p_m m ≤ remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1 := by
      rw [remarkChernoffRHS_def]; refine Finset.le_inf' _ _ fun q hq ↦ ?_
      have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2
      rw [remarkChernoffPairRHS_eq_of_isValidAlpha hα]
      obtain ⟨B, hB⟩ := edgeChernoffApprox_bddAbove hα (hP m) q.1 q.2
      have hbdd : BddAbove ((fun t : ℝ ↦ edgeChernoffApprox α (P m) q.1 q.2 t +
          (t * (1 - t) / (2 * ((1 : ℕ) : ℝ))) * ‖μ m q.1 - μ m q.2‖ ^ 2) '' Set.Icc 0 1) := by
        refine ⟨B + ‖μ m q.1 - μ m q.2‖ ^ 2 / 2, fun _ ⟨t, ht, htx⟩ ↦ htx ▸ ?_⟩
        have h1 := hB ⟨t, ht, rfl⟩; have ht1 : t * (1 - t) ≤ 1 := by nlinarith [ht.1, ht.2]
        push_cast; nlinarith [sq_nonneg (‖μ m q.1 - μ m q.2‖)]
      refine le_trans ?_ (le_csSup hbdd ⟨1 / 2, by norm_num, rfl⟩); dsimp only
      have happ := edgeChernoffApprox_nonneg hα (hP m) q.1 q.2
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1)
      have hnq : ‖μ m q.1 - μ m q.2‖ ^ 2 = 1600 * p_m m := by
        rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b
        · exact absurd rfl hne
        · exact hnorm m
        · rw [norm_sub_rev]; exact hnorm m
        · exact absurd rfl hne
      rw [hnq]; push_cast; linarith
    linarith [hp_pos m]
  have hratio m : (1.02 : ℝ) * remarkChernoffRHS (by decide : 2 ≤ 2) α (P m) (μ m) 1 ≤
      clsbmDivergence (by decide : 2 ≤ 2) α (hP m) (μ m) 1 :=
    (mul_le_mul_of_nonneg_left (hrhs_ub m) (by norm_num)).trans
      ((by nlinarith [hp_pos m] : (1.02 : ℝ) * (258.5 * p_m m) ≤ (4227 / 16 : ℝ) * p_m m).trans
        (hclsbm_ge m))
  refine ⟨α, P, μ, hP, hα, hAssump, fun m ↦ by rw [hmax m]; positivity, ?_, hrhs_pos, hratio,
    fun hlim ↦ ?_⟩
  · simp_rw [hmax]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).inv_tendsto_atTop
  · have hle1 : (1.02 : ℝ) ≤ 1 := ge_of_tendsto hlim
      (Filter.Eventually.of_forall fun m ↦ (le_div_iff₀ (hrhs_pos m)).2 (hratio m))
    norm_num at hle1

/-- Specialization to absent node attributes (`μ k₁ = μ k₂` for all `k₁, k₂`). -/
theorem clsbmDivergence_eq_edgeDivOpt_of_const_mu {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} (hμ : ∀ k₁ k₂, μ k₁ = μ k₂) (n : ℕ) :
    clsbmDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ edgeDivOpt α hP p.1 p.2) :=
  clsbmDivergence_def hK α hP μ n ▸ inf'_distinct_congr hK fun k₁ k₂ _ ↦ by
    rw [pairDivergence_def, attrDivOpt_eq, hμ k₁ k₂, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div, mul_zero, add_zero]

/-- Specialization of `clsbmJointDivergence` to absent node attributes (`μ k₁ = μ k₂`). -/
theorem clsbmJointDivergence_eq_edgeDivOpt_of_const_mu {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {μ : Fin K → EuclideanSpace ℝ (Fin d)} (hμ : ∀ k₁ k₂, μ k₁ = μ k₂) (n : ℕ) :
    clsbmJointDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ edgeDivOpt α hP p.1 p.2) := by
  rw [clsbmJointDivergence_def]; refine inf'_distinct_congr hK fun k₁ k₂ _ ↦ ?_
  rw [clsbmJointPairOpt_def, edgeDivOpt_def]; congr 1
  refine le_antisymm ?_ ?_
  · refine le_iInf fun qA ↦ (iInf_le _ qA).trans <|
      (iInf_le _ (multivariateGaussian (μ k₁) 1)).trans
        ((iInf_le _ (inferInstance :
          IsProbabilityMeasure (multivariateGaussian (μ k₁) 1))).trans_eq ?_)
    rw [clsbmJointDivergenceENN_def, hμ k₂ k₁, klDiv_self, mul_zero, add_zero, add_zero,
      edgeDivENN_def]
  · refine le_iInf fun qA ↦ le_iInf fun Q_X ↦ le_iInf fun _ ↦ (iInf_le _ qA).trans ?_
    rw [edgeDivENN_def, clsbmJointDivergenceENN_def]; exact max_le_max le_self_add le_self_add

/-- Specialization to missing topological information (`P k k₁ l = P k k₂ l` for all
`k, k₁, k₂, l`). -/
theorem clsbmDivergence_eq_attr_of_const_edgeProb {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (hconst : ∀ k k₁ k₂ l, P k k₁ l = P k k₂ l)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    clsbmDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ (fun p ↦ ‖μ p.1 - μ p.2‖ ^ 2 / (8 * (n : ℝ))) :=
  clsbmDivergence_def hK α hP μ n ▸ inf'_distinct_congr hK fun k₁ k₂ _ ↦ by
    have hedge : edgeDivOpt α hP k₁ k₂ = 0 := le_antisymm (by
      rw [edgeDivOpt_def]
      have hpmf k : edgePMF hP k k₁ = edgePMF hP k k₂ := by
        ext l; simp only [edgePMF_apply, hconst k k₁ k₂ l]
      have h0 : edgeDivENN α hP k₁ k₂ (fun k ↦ edgePMF hP k k₁) = 0 := by
        simp [edgeDivENN_def, hpmf, klDiv_self]
      exact (ENNReal.toReal_mono (by simp [h0]) (iInf_le _ (fun k ↦ edgePMF hP k k₁))).trans_eq
        (by simp [h0])) (edgeDivOpt_nonneg α hP k₁ k₂)
    rw [pairDivergence_def, hedge, zero_add, attrDivOpt_eq]; ring

/-- Specialization of `clsbmJointDivergence` to missing topological information for `0 < n`. -/
theorem clsbmJointDivergence_eq_attr_of_const_edgeProb {K L d : ℕ} (hK : 2 ≤ K) (α : Fin K → ℝ)
    {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (hconst : ∀ k k₁ k₂ l, P k k₁ l = P k k₂ l)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 0 < n) :
    clsbmJointDivergence hK α hP μ n =
      (Finset.univ.filter (fun p : Fin K × Fin K ↦ p.1 ≠ p.2)).inf'
        ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
        (fun p ↦ ‖μ p.1 - μ p.2‖ ^ 2 / (8 * (n : ℝ))) := by
  rw [clsbmJointDivergence_def]; refine inf'_distinct_congr hK fun k₁ k₂ _ ↦ ?_
  rw [clsbmJointPairOpt_def]
  have hpmf k : edgePMF hP k k₁ = edgePMF hP k k₂ := by
    ext l; simp only [edgePMF_apply, hconst k k₁ k₂ l]
  have hn_eq : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal (n : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hn), ENNReal.ofReal_natCast]
  have hle : (⨅ qA, ⨅ Q_X, ⨅ (_ : IsProbabilityMeasure Q_X),
      clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X) ≤
      ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ))) := by
    refine (iInf_le _ (fun k ↦ edgePMF hP k k₁)).trans <|
      (iInf_le _ (midpointGaussian (μ k₁) (μ k₂))).trans
        ((iInf_le _ (inferInstance :
          IsProbabilityMeasure (midpointGaussian (μ k₁) (μ k₂)))).trans_eq ?_)
    rw [clsbmJointDivergenceENN_def]
    simp only [hpmf, klDiv_self, mul_zero, Finset.sum_const_zero, zero_add,
      klDiv_midpointGaussian_left, klDiv_midpointGaussian_right, max_self, hn_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n))]
    congr 1; ring
  have hge : ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ))) ≤
      ⨅ qA, ⨅ Q_X, ⨅ (_ : IsProbabilityMeasure Q_X),
        clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X := by
    refine le_iInf fun qA ↦ le_iInf fun Q_X ↦ le_iInf fun _ ↦ ?_
    rw [clsbmJointDivergenceENN_def]
    have ha : (n : ℝ≥0∞)⁻¹ * attrDivENN μ k₁ k₂ Q_X ≤
        max (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₁).toMeasure +
              (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₁) 1))
            (∑ k, ENNReal.ofReal (α k) * klDiv (qA k).toMeasure (edgePMF hP k k₂).toMeasure +
              (n : ℝ≥0∞)⁻¹ * klDiv Q_X (multivariateGaussian (μ k₂) 1)) := by
      rw [attrDivENN_def]
      rcases le_total (klDiv Q_X (multivariateGaussian (μ k₁) 1))
          (klDiv Q_X (multivariateGaussian (μ k₂) 1)) with h | h
      · rw [max_eq_right h]; exact le_add_self.trans (le_max_right _ _)
      · rw [max_eq_left h]; exact le_add_self.trans (le_max_left _ _)
    have hb : ENNReal.ofReal ((n : ℝ)⁻¹ * (‖μ k₁ - μ k₂‖ ^ 2 / 8)) ≤
        (n : ℝ≥0∞)⁻¹ * attrDivENN μ k₁ k₂ Q_X := by
      rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg n)), ← hn_eq]
      gcongr; exact le_attrDivENN μ k₁ k₂ Q_X
    refine (ENNReal.ofReal_le_ofReal (show ‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ)) ≤
        (n : ℝ)⁻¹ * (‖μ k₁ - μ k₂‖ ^ 2 / 8) from (by ring : _ = _).le)).trans (hb.trans ha)
  have hinf : (⨅ qA, ⨅ Q_X, ⨅ (_ : IsProbabilityMeasure Q_X),
      clsbmJointDivergenceENN α hP μ n k₁ k₂ qA Q_X) =
      ENNReal.ofReal (‖μ k₁ - μ k₂‖ ^ 2 / (8 * (n : ℝ))) := le_antisymm hle hge
  rw [hinf, ENNReal.toReal_ofReal (by positivity)]

end Papers.arxiv_2501_11139
