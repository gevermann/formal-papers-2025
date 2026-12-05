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

public import PaperLib.Probability.Distributions.GaussianLikelihoodRatio
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2501_11139.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Perturbed CLSBM Model and Change-of-Measure Bounds

Perturbed CLSBM measure `psiMeasure` at `(i₀, k₁, k₂, qA)` (Appendix A for `thm:main`),
change-of-measure, label-swap indistinguishability, conditional mean, `klFun` bound,
variance, and Chebyshev tail bounds on `pseudoLLR`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2501_11139

variable {K L d n : ℕ}

private lemma alpha_pos {α : Fin K → ℝ} (hα : IsValidAlpha α) (k : Fin K) : 0 < α k :=
  ((isValidAlpha_iff α).mp hα).1 k
private lemma alpha_sum {α : Fin K → ℝ} (hα : IsValidAlpha α) : ∑ k, α k = 1 :=
  ((isValidAlpha_iff α).mp hα).2
private lemma edgeProb_nonneg {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (i j : Fin K) (l : Fin (L + 1)) : 0 ≤ P i j l := ((isValidEdgeProb_iff P).mp hP).1 i j l
private lemma edgeProb_sum {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (i j : Fin K) : ∑ l, P i j l = 1 := ((isValidEdgeProb_iff P).mp hP).2.1 i j
private lemma edgeProb_symm {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (i j : Fin K) (l : Fin (L + 1)) : P i j l = P j i l :=
  ((isValidEdgeProb_iff P).mp hP).2.2 i j l

/-! ### 1. Edge Index Around a Fixed Node `i₀` -/

/-- Canonical upper-triangular edge connecting distinct nodes `i₀, i : Fin n`. -/
def edgeBetween (i₀ i : Fin n) (hi : i ≠ i₀) : UpperPair n :=
  if h : i < i₀ then ⟨(i, i₀), h⟩ else ⟨(i₀, i), lt_of_le_of_ne (not_lt.mp h) hi.symm⟩
theorem edgeBetween_def (i₀ i : Fin n) (hi : i ≠ i₀) : edgeBetween i₀ i hi =
    if h : i < i₀ then ⟨(i, i₀), h⟩ else ⟨(i₀, i), lt_of_le_of_ne (not_lt.mp h) hi.symm⟩ := by rfl
/-- Endpoint of an upper-triangular edge `u` other than `i₀` (falling back to `u.1.1`). -/
def otherEnd (i₀ : Fin n) (u : UpperPair n) : Fin n := if u.1.1 = i₀ then u.1.2 else u.1.1
theorem otherEnd_def (i₀ : Fin n) (u : UpperPair n) :
    otherEnd i₀ u = if u.1.1 = i₀ then u.1.2 else u.1.1 := by rfl
@[simp] theorem otherEnd_edgeBetween (i₀ i : Fin n) (hi : i ≠ i₀) :
    otherEnd i₀ (edgeBetween i₀ i hi) = i := by
  by_cases h : i < i₀ <;> simp [edgeBetween_def, otherEnd_def, h, hi]
theorem otherEnd_ne_of_incident {i₀ : Fin n} {u : UpperPair n}
    (hu : u.1.1 = i₀ ∨ u.1.2 = i₀) : otherEnd i₀ u ≠ i₀ := by
  rw [otherEnd_def]; split_ifs with h <;> [exact h ▸ u.2.ne'; exact (hu.resolve_left h) ▸ u.2.ne]
theorem edgeBetween_otherEnd {i₀ : Fin n} {u : UpperPair n} (hu : u.1.1 = i₀ ∨ u.1.2 = i₀) :
    edgeBetween i₀ (otherEnd i₀ u) (otherEnd_ne_of_incident hu) = u := by
  rcases u with ⟨⟨a, b⟩, hab⟩; dsimp only at hu
  rcases hu with rfl | rfl <;> simp [edgeBetween_def, otherEnd_def, hab, not_lt.mpr hab.le, hab.ne]
/-- Equivalence between edges incident to `i₀` and nodes `i ≠ i₀`. -/
def incidentPairEquiv (i₀ : Fin n) :
    { u : UpperPair n // u.1.1 = i₀ ∨ u.1.2 = i₀ } ≃ { i : Fin n // i ≠ i₀ } where
  toFun u := ⟨otherEnd i₀ u.1, otherEnd_ne_of_incident u.2⟩
  invFun i := ⟨edgeBetween i₀ i.1 i.2, by rw [edgeBetween_def]; split_ifs <;> simp⟩
  left_inv u := Subtype.ext (edgeBetween_otherEnd u.2)
  right_inv i := Subtype.ext (otherEnd_edgeBetween i₀ i.1 i.2)
@[simp] theorem incidentPairEquiv_symm_apply (i₀ : Fin n) (i : { i : Fin n // i ≠ i₀ }) :
    ((incidentPairEquiv i₀).symm i).1 = edgeBetween i₀ i.1 i.2 := by rfl
/-- Edge label between `i ≠ i₀` and `i₀` extracted from upper-triangular `e`. -/
def edgeLabelAt (i₀ : Fin n) (e : UpperPair n → Fin (L + 1)) (i : Fin n) (hi : i ≠ i₀) :
    Fin (L + 1) := e (edgeBetween i₀ i hi)
theorem edgeLabelAt_def (i₀ : Fin n) (e : UpperPair n → Fin (L + 1)) (i : Fin n) (hi : i ≠ i₀) :
    edgeLabelAt i₀ e i hi = e (edgeBetween i₀ i hi) := by rfl
theorem edgeLabelAt_eq_iff_adjMatrices (i₀ : Fin n) (e : UpperPair n → Fin (L + 1))
    {i : Fin n} (hi : i ≠ i₀) (l : Fin (L + 1)) :
    edgeLabelAt i₀ e i hi = l ↔ adjMatrices L n e l i i₀ = 1 := by
  rw [edgeLabelAt_def, edgeBetween_def]; split_ifs with h
  · rw [adjMatrices_apply_lt L n e l h]; split_ifs with heq <;> simp [heq]
  · rw [adjMatrices_apply_gt L n e l (lt_of_le_of_ne (not_lt.mp h) hi.symm)]
    split_ifs with heq <;> simp [heq]

/-! ### 2. Perturbed Conditional and Joint Measures -/

/-- Midpoint attribute mean `(2⁻¹ : ℝ) • (μ k₁ + μ k₂)`. -/
noncomputable def midMean (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    EuclideanSpace ℝ (Fin d) := (2⁻¹ : ℝ) • (μ k₁ + μ k₂)
theorem midMean_def (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K) :
    midMean μ k₁ k₂ = (2⁻¹ : ℝ) • (μ k₁ + μ k₂) := by rfl
/-- Conditional edge-label distribution under `Ψ` centered at `(i₀, k₁, k₂, qA)`. -/
noncomputable def psiGraphCondMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i₀ : Fin n) (k₁ k₂ : Fin K) (qA : Fin K → PMF (Fin (L + 1)))
    (σ : Fin n → Fin K) : Measure (UpperPair n → Fin (L + 1)) :=
  Measure.pi fun u ↦ if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧ (u.1.1 = i₀ ∨ u.1.2 = i₀) then
    (qA (σ (otherEnd i₀ u))).toMeasure else (edgePMF hP (σ u.1.1) (σ u.1.2)).toMeasure
theorem psiGraphCondMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (i₀ : Fin n) (k₁ k₂ : Fin K) (qA : Fin K → PMF (Fin (L + 1))) (σ : Fin n → Fin K) :
    psiGraphCondMeasure hP i₀ k₁ k₂ qA σ = Measure.pi fun u ↦ if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧
      (u.1.1 = i₀ ∨ u.1.2 = i₀) then (qA (σ (otherEnd i₀ u))).toMeasure
      else (edgePMF hP (σ u.1.1) (σ u.1.2)).toMeasure := by rfl
instance instIsProbabilityMeasurePsiGraphCond {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (i₀ : Fin n) (k₁ k₂ : Fin K) (qA : Fin K → PMF (Fin (L + 1)))
    (σ : Fin n → Fin K) : IsProbabilityMeasure (psiGraphCondMeasure hP i₀ k₁ k₂ qA σ) := by
  have : ∀ u : UpperPair n, IsProbabilityMeasure (if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧
      (u.1.1 = i₀ ∨ u.1.2 = i₀) then (qA (σ (otherEnd i₀ u))).toMeasure
      else (edgePMF hP (σ u.1.1) (σ u.1.2)).toMeasure) := fun _ ↦ by split_ifs <;> infer_instance
  rw [psiGraphCondMeasure_def]; infer_instance
/-- Conditional node-attribute distribution under `Ψ` centered at `(i₀, k₁, k₂)`. -/
noncomputable def psiAttrCondMeasure (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    (k₁ k₂ : Fin K) (σ : Fin n → Fin K) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun i ↦ if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧ i = i₀ then
    multivariateGaussian (midMean μ k₁ k₂) 1 else multivariateGaussian (μ (σ i)) 1
theorem psiAttrCondMeasure_def (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (σ : Fin n → Fin K) : psiAttrCondMeasure μ i₀ k₁ k₂ σ = Measure.pi fun i ↦ if
      (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧ i = i₀ then multivariateGaussian (midMean μ k₁ k₂) 1
      else multivariateGaussian (μ (σ i)) 1 := by rfl
instance instIsProbabilityMeasurePsiAttrCond (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin n) (k₁ k₂ : Fin K) (σ : Fin n → Fin K) :
    IsProbabilityMeasure (psiAttrCondMeasure μ i₀ k₁ k₂ σ) := by
  have : ∀ i : Fin n, IsProbabilityMeasure (if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧ i = i₀ then
      multivariateGaussian (midMean μ k₁ k₂) 1 else multivariateGaussian (μ (σ i)) 1) :=
    fun _ ↦ by split_ifs <;> infer_instance
  rw [psiAttrCondMeasure_def]; infer_instance
private noncomputable abbrev condObs {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (σ : Fin n → Fin K) :=
  (psiGraphCondMeasure hP i₀ k₁ k₂ qA σ).prod (psiAttrCondMeasure μ i₀ k₁ k₂ σ)
/-- Canonical joint probability measure on `CLSBMSpace L d n K` for the perturbed model `Ψ`. -/
noncomputable def psiMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : Measure (CLSBMSpace L d n K) :=
  Measure.sum fun σ ↦ ENNReal.ofReal (∏ i, α (σ i)) • ((Measure.dirac σ).prod
    ((psiGraphCondMeasure hP i₀ k₁ k₂ qA σ).prod (psiAttrCondMeasure μ i₀ k₁ k₂ σ)))
theorem psiMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA =
      Measure.sum fun σ ↦ ENNReal.ofReal (∏ i, α (σ i)) • ((Measure.dirac σ).prod
        ((psiGraphCondMeasure hP i₀ k₁ k₂ qA σ).prod
          (psiAttrCondMeasure μ i₀ k₁ k₂ σ))) := by rfl
/-- `psiMeasure` is a probability measure whenever `α` is valid. -/
theorem isProbabilityMeasure_psiMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) :
    IsProbabilityMeasure (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA) := by
  refine ⟨?_⟩; rw [psiMeasure_def, Measure.sum_apply _ .univ, tsum_fintype]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (alpha_pos hα _).le),
    ← Fintype.sum_pow α n, alpha_sum hα, one_pow, ENNReal.ofReal_one]
theorem psiMeasure_apply {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) {s : Set (CLSBMSpace L d n K)} (hs : MeasurableSet s) :
    psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA s = ∑ σ : Fin n → Fin K,
      ENNReal.ofReal (∏ i, α (σ i)) * ((psiGraphCondMeasure hP i₀ k₁ k₂ qA σ).prod
        (psiAttrCondMeasure μ i₀ k₁ k₂ σ)) {obs | (σ, obs) ∈ s} := by
  rw [psiMeasure_def, Measure.sum_apply _ hs, tsum_fintype]; refine Finset.sum_congr rfl
    fun σ _ ↦ by rw [smul_apply, smul_eq_mul, Measure.prod_apply hs,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs)]; rfl
/-- Perturbed event `{ ω | ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ }`. -/
def perturbedEvent (i₀ : Fin n) (k₁ k₂ : Fin K) : Set (CLSBMSpace L d n K) :=
  { ω | ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ }
theorem perturbedEvent_def (i₀ : Fin n) (k₁ k₂ : Fin K) :
    perturbedEvent (L := L) (d := d) i₀ k₁ k₂ = { ω | ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ } := by rfl
/-- Branch event `{ ω | ω.1 i₀ = k }`. -/
def branchEvent (i₀ : Fin n) (k : Fin K) : Set (CLSBMSpace L d n K) := { ω | ω.1 i₀ = k }
theorem branchEvent_def (i₀ : Fin n) (k : Fin K) :
    branchEvent (L := L) (d := d) i₀ k = { ω | ω.1 i₀ = k } := by rfl
@[simp] theorem mem_branchEvent_iff (i₀ : Fin n) (k : Fin K) (ω : CLSBMSpace L d n K) :
    ω ∈ branchEvent i₀ k ↔ ω.1 i₀ = k := Iff.rfl
@[simp] theorem mem_perturbedEvent_iff (i₀ : Fin n) (k₁ k₂ : Fin K) (ω : CLSBMSpace L d n K) :
    ω ∈ perturbedEvent i₀ k₁ k₂ ↔ ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ := Iff.rfl
@[measurability] theorem measurableSet_branchEvent (i₀ : Fin n) (k : Fin K) :
    MeasurableSet (branchEvent (L := L) (d := d) i₀ k) :=
  (measurableSet_singleton k).preimage ((measurable_pi_apply i₀).comp measurable_fst)
@[measurability] theorem measurableSet_perturbedEvent (i₀ : Fin n) (k₁ k₂ : Fin K) :
    MeasurableSet (perturbedEvent (L := L) (d := d) i₀ k₁ k₂) :=
  (measurableSet_branchEvent i₀ k₁).union (measurableSet_branchEvent i₀ k₂)

private def insertAt (i₀ : Fin n) (k : Fin K) (τ : { i : Fin n // i ≠ i₀ } → Fin K) :
    Fin n → Fin K := fun i ↦ if h : i = i₀ then k else τ ⟨i, h⟩
private lemma prod_insertAt (α : Fin K → ℝ) (i₀ : Fin n) (k : Fin K)
    (τ : { i : Fin n // i ≠ i₀ } → Fin K) :
    (∏ i : Fin n, α (insertAt i₀ k τ i)) = α k * ∏ i : { i : Fin n // i ≠ i₀ }, α (τ i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  exact congrArg₂ (· * ·) (by simp [insertAt]) (Finset.prod_bij (fun i h ↦ ⟨i,
    Finset.ne_of_mem_erase h⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr
      ⟨i.2, Finset.mem_univ _⟩, rfl⟩) fun i hi ↦ by simp [insertAt, Finset.ne_of_mem_erase hi])
private lemma sum_filter_branch_eq {M : Type*} [AddCommMonoid M] (i₀ : Fin n) (k : Fin K)
    (f : (Fin n → Fin K) → M) : ∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K ↦ σ i₀ = k),
      f σ = ∑ τ : { i : Fin n // i ≠ i₀ } → Fin K, f (insertAt i₀ k τ) := by
  symm; exact Finset.sum_bij (fun τ _ ↦ insertAt i₀ k τ)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, dite_eq_left rfl⟩)
    (fun _ _ _ _ h ↦ funext fun j ↦ by simpa [insertAt, j.2] using congr_fun h j.1)
    (fun σ hσ ↦ ⟨fun j ↦ σ j.1, Finset.mem_univ _, funext fun i ↦ by
      by_cases hi : i = i₀ <;> simp [insertAt, hi, (Finset.mem_filter.mp hσ).2]⟩) fun _ _ ↦ rfl
private lemma sum_prod_alpha_rest {α : Fin K → ℝ} (hα : IsValidAlpha α) (i₀ : Fin n) :
    (∑ τ : { i : Fin n // i ≠ i₀ } → Fin K, ∏ i, α (τ i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : { i : Fin n // i ≠ i₀ }) k ↦ α k)]; simp [alpha_sum hα]

theorem psiMeasure_branchEvent {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    (k₁ k₂ k : Fin K) (qA : Fin K → PMF (Fin (L + 1))) :
    psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA (branchEvent i₀ k) = ENNReal.ofReal (α k) := by
  rw [psiMeasure_apply hP α μ i₀ k₁ k₂ qA (measurableSet_branchEvent i₀ k)]
  have ht (σ : Fin n → Fin K) : ENNReal.ofReal (∏ i, α (σ i)) * condObs hP μ i₀ k₁ k₂ qA σ
      {obs | (σ, obs) ∈ branchEvent i₀ k} =
      if σ i₀ = k then ENNReal.ofReal (∏ i, α (σ i)) else 0 := by
    by_cases h : σ i₀ = k <;> simp [h, Set.ofPred_true, Set.ofPred_false]
  simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_filter_branch_eq, prod_insertAt,
    ENNReal.ofReal_mul (alpha_pos hα k).le, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
      (fun τ _ ↦ Finset.prod_nonneg fun _ _ ↦ (alpha_pos hα _).le),
    sum_prod_alpha_rest hα i₀, ENNReal.ofReal_one, mul_one]
theorem psiMeasure_perturbedEvent {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA (perturbedEvent i₀ k₁ k₂) =
      ENNReal.ofReal (α k₁ + α k₂) := by
  have hd : Disjoint (branchEvent (L := L) (d := d) i₀ k₁) (branchEvent i₀ k₂) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hk <|
      ((mem_branchEvent_iff ..).mp h1).symm.trans ((mem_branchEvent_iff ..).mp h2)
  rw [show perturbedEvent (L := L) (d := d) i₀ k₁ k₂ = branchEvent i₀ k₁ ∪ branchEvent i₀ k₂ by
      ext; simp, measure_union hd (measurableSet_branchEvent i₀ k₂),
    psiMeasure_branchEvent hP hα μ i₀ k₁ k₂ k₁ qA, psiMeasure_branchEvent hP hα μ i₀ k₁ k₂ k₂ qA,
    ← ENNReal.ofReal_add (alpha_pos hα k₁).le (alpha_pos hα k₂).le]

/-- Conditional probability measure of `psiMeasure` given `σ i₀ ∈ {k₁, k₂}`. -/
noncomputable def psiCondMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : Measure (CLSBMSpace L d n K) :=
  (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA)[|perturbedEvent i₀ k₁ k₂]
theorem psiCondMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : psiCondMeasure (n := n) hP α μ i₀ k₁ k₂ qA =
      (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA)[|perturbedEvent i₀ k₁ k₂] := by rfl
/-- Conditional probability measure of `psiMeasure` given `σ i₀ = k`. -/
noncomputable def psiBranchMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ k : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : Measure (CLSBMSpace L d n K) :=
  (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA)[|branchEvent i₀ k]
theorem psiBranchMeasure_def {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ k : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : psiBranchMeasure (n := n) hP α μ i₀ k₁ k₂ k qA =
      (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA)[|branchEvent i₀ k] := by rfl
theorem isProbabilityMeasure_psiBranchMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ k : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) :
    IsProbabilityMeasure (psiBranchMeasure (n := n) hP α μ i₀ k₁ k₂ k qA) := by
  have := isProbabilityMeasure_psiMeasure hP hα μ i₀ k₁ k₂ qA
  refine ProbabilityTheory.cond_isProbabilityMeasure ?_
  rw [psiMeasure_branchEvent hP hα μ i₀ k₁ k₂ k qA]; simp [not_le, alpha_pos hα k]
theorem isProbabilityMeasure_psiCondMeasure {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) :
    IsProbabilityMeasure (psiCondMeasure (n := n) hP α μ i₀ k₁ k₂ qA) := by
  have := isProbabilityMeasure_psiMeasure hP hα μ i₀ k₁ k₂ qA
  refine ProbabilityTheory.cond_isProbabilityMeasure ?_
  rw [psiMeasure_perturbedEvent hP hα μ i₀ hk qA]
  simp [not_le, add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)]
theorem psiCondMeasure_eq_mixture {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    psiCondMeasure (n := n) hP α μ i₀ k₁ k₂ qA =
      ENNReal.ofReal (α k₁ / (α k₁ + α k₂)) • psiBranchMeasure hP α μ i₀ k₁ k₂ k₁ qA +
        ENNReal.ofReal (α k₂ / (α k₁ + α k₂)) • psiBranchMeasure hP α μ i₀ k₁ k₂ k₂ qA := by
  ext s hs; have hsp : 0 < α k₁ + α k₂ := add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)
  have hterm (k : Fin K) : ENNReal.ofReal (α k / (α k₁ + α k₂)) *
      psiBranchMeasure hP α μ i₀ k₁ k₂ k qA s = (ENNReal.ofReal (α k₁ + α k₂))⁻¹ *
        psiMeasure hP α μ i₀ k₁ k₂ qA (branchEvent i₀ k ∩ s) := by
    rw [psiBranchMeasure_def, cond_apply (measurableSet_branchEvent i₀ k),
      psiMeasure_branchEvent hP hα μ i₀ k₁ k₂ k qA, ENNReal.ofReal_div_of_pos hsp, div_eq_mul_inv,
      mul_assoc, mul_left_comm (ENNReal.ofReal (α k₁ + α k₂))⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp [not_le, alpha_pos hα k]) ENNReal.ofReal_ne_top, one_mul]
  have hd : Disjoint (branchEvent (L := L) (d := d) i₀ k₁ ∩ s) (branchEvent i₀ k₂ ∩ s) :=
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ hk <| ((mem_branchEvent_iff ..).mp h1).symm.trans
      ((mem_branchEvent_iff ..).mp h2)).mono inter_subset_left inter_subset_left
  rw [psiCondMeasure_def, cond_apply (measurableSet_perturbedEvent i₀ k₁ k₂),
    psiMeasure_perturbedEvent hP hα μ i₀ hk qA, show perturbedEvent (L := L) (d := d) i₀ k₁ k₂ ∩
      s = (branchEvent i₀ k₁ ∩ s) ∪ (branchEvent i₀ k₂ ∩ s) by ext; simp; tauto,
    measure_union hd ((measurableSet_branchEvent i₀ k₂).inter hs), mul_add, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, hterm k₁, hterm k₂]

/-! ### 3. Pseudo-Log-Likelihood Ratio and Change of Measure -/

/-- Pseudo-log-likelihood ratio `log (dP_Ψ / dP_Φ)` centered at `(i₀, k₁, k₂, qA)`. -/
noncomputable def pseudoLLR (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (ω : CLSBMSpace L d n K) : ℝ :=
  if ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ then
    (∑ i : { i : Fin n // i ≠ i₀ }, Real.log ((qA (ω.1 i.1) (edgeLabelAt i₀ ω.2.1 i.1 i.2)).toReal /
      P (ω.1 i.1) (ω.1 i₀) (edgeLabelAt i₀ ω.2.1 i.1 i.2))) + Real.log
      (ProbabilityTheory.multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ (ω.1 i₀))
        1 1 (ω.2.2 i₀)) else 0
theorem pseudoLLR_def (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : pseudoLLR P μ i₀ k₁ k₂ qA = fun ω ↦
      if ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂ then
        (∑ i : { i : Fin n // i ≠ i₀ }, Real.log ((qA (ω.1 i.1)
          (edgeLabelAt i₀ ω.2.1 i.1 i.2)).toReal / P (ω.1 i.1) (ω.1 i₀)
            (edgeLabelAt i₀ ω.2.1 i.1 i.2))) + Real.log
          (ProbabilityTheory.multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ (ω.1 i₀))
            1 1 (ω.2.2 i₀)) else 0 := by rfl
@[fun_prop]
theorem measurable_pseudoLLR (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) : Measurable (pseudoLLR (L := L) P μ i₀ k₁ k₂ qA) := by
  classical
  rw [pseudoLLR_def]
  have hg : Continuous fun p : Fin K × EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ p.1) 1 1 p.2 :=
    continuous_prod_of_discrete_left.mpr fun k ↦
      (continuous_multivariateGaussianLikelihoodRatio .one .one :
        Continuous (multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ k) 1 1))
  refine .ite (measurableSet_perturbedEvent i₀ k₁ k₂) (.add ?_ (hg.measurable.log.comp
    (by fun_prop : Measurable fun ω : CLSBMSpace L d n K ↦ (ω.1 i₀, ω.2.2 i₀)))) measurable_const
  simp_rw [edgeLabelAt_def]
  exact Finset.measurable_sum _ fun i _ ↦ (measurable_of_finite fun t : Fin K × Fin K ×
      Fin (L + 1) ↦ Real.log ((qA t.1 t.2.2).toReal / P t.1 t.2.1 t.2.2)).comp (by fun_prop :
    Measurable fun ω : CLSBMSpace L d n K ↦ (ω.1 i.1, ω.1 i₀, ω.2.1 (edgeBetween i₀ i.1 i.2)))

private lemma psiGraphCondMeasure_singleton_eq {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {i₀ : Fin n} {k₁ k₂ : Fin K} {qA : Fin K → PMF (Fin (L + 1))}
    (hSupp : ∀ k l, (P k k₁ l = 0 ∨ P k k₂ l = 0) → qA k l = 0)
    {σ : Fin n → Fin K} (hσ : σ i₀ = k₁ ∨ σ i₀ = k₂) (e : UpperPair n → Fin (L + 1)) :
    psiGraphCondMeasure hP i₀ k₁ k₂ qA σ {e} =
      (if ∀ i : { i : Fin n // i ≠ i₀ }, qA (σ i.1) (edgeLabelAt i₀ e i.1 i.2) ≠ 0 then
        ENNReal.ofReal (Real.exp (∑ i : { i : Fin n // i ≠ i₀ }, Real.log ((qA (σ i.1)
          (edgeLabelAt i₀ e i.1 i.2)).toReal / P (σ i.1) (σ i₀)
            (edgeLabelAt i₀ e i.1 i.2)))) * graphCondMeasure hP σ {e} else 0) := by
  classical
  let g (u : UpperPair n) : Measure (Fin (L + 1)) := if (σ i₀ = k₁ ∨ σ i₀ = k₂) ∧
    (u.1.1 = i₀ ∨ u.1.2 = i₀) then (qA (σ (otherEnd i₀ u))).toMeasure
    else (edgePMF hP (σ u.1.1) (σ u.1.2)).toMeasure
  have : ∀ u, SigmaFinite (g u) := fun _ ↦ by dsimp only [g]; split_ifs <;> infer_instance
  rw [psiGraphCondMeasure_def, graphCondMeasure_def, Measure.pi_singleton, Measure.pi_singleton]
  change (∏ u, g u {e u}) = _; split_ifs with hall
  · rw [← Fintype.prod_subtype_mul_prod_subtype (fun u : UpperPair n ↦ u.1.1 = i₀ ∨ u.1.2 = i₀),
      ← Fintype.prod_subtype_mul_prod_subtype (fun u : UpperPair n ↦ u.1.1 = i₀ ∨ u.1.2 = i₀),
      ← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun u _ ↦ by simp [g, u.2])
    rw [← (incidentPairEquiv i₀).symm.prod_comp, ← (incidentPairEquiv i₀).symm.prod_comp,
      Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le),
      ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi := ((incidentPairEquiv i₀).symm i).2; rw [incidentPairEquiv_symm_apply] at hi ⊢
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hi⟩ h, otherEnd_edgeBetween,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), ← edgeLabelAt_def i₀ e]
    have hq := ENNReal.toReal_pos (hall i) ((qA _).apply_ne_top _)
    have hp := lt_of_le_of_ne (edgeProb_nonneg hP _ _ _) <| Ne.symm fun h0 ↦ hall i <|
      hσ.elim (fun h1 ↦ hSupp _ _ (.inl (h1 ▸ h0))) (fun h2 ↦ hSupp _ _ (.inr (h2 ▸ h0)))
    have he : P (σ (edgeBetween i₀ i.1 i.2).1.1) (σ (edgeBetween i₀ i.1 i.2).1.2)
        (edgeLabelAt i₀ e i.1 i.2) = P (σ i.1) (σ i₀) (edgeLabelAt i₀ e i.1 i.2) := by
      rw [edgeBetween_def]; split_ifs <;> [rfl; exact edgeProb_symm hP _ _ _]
    rw [edgePMF_apply, he, Real.exp_log (div_pos hq hp), ← ENNReal.ofReal_mul (div_pos hq hp).le,
      div_mul_cancel₀ _ hp.ne', ENNReal.ofReal_toReal ((qA _).apply_ne_top _)]
  · push Not at hall; obtain ⟨i, hi⟩ := hall
    refine Finset.prod_eq_zero (Finset.mem_univ (edgeBetween i₀ i.1 i.2)) ?_
    have h2 := ((incidentPairEquiv i₀).symm i).2; rw [incidentPairEquiv_symm_apply] at h2
    dsimp only [g]; rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, h2⟩ h, otherEnd_edgeBetween,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]; exact hi

private lemma psiAttrCondMeasure_apply_le (μ : Fin K → EuclideanSpace ℝ (Fin d)) {i₀ : Fin n}
    {k₁ k₂ : Fin K} {σ : Fin n → Fin K} (hσ : σ i₀ = k₁ ∨ σ i₀ = k₂)
    {c Kbound : ℝ≥0∞} {A : Set (Fin n → EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hc : ∀ x ∈ A, c * ENNReal.ofReal (multivariateGaussianLikelihoodRatio
        (midMean μ k₁ k₂) (μ (σ i₀)) 1 1 (x i₀)) ≤ Kbound) :
    c * psiAttrCondMeasure μ i₀ k₁ k₂ σ A ≤ Kbound * attrCondMeasure μ σ A := by
  rcases n with _ | m; · exact i₀.elim0
  let eqv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ EuclideanSpace ℝ (Fin d)) i₀
  let ν₀ := multivariateGaussian (μ (σ i₀)) 1; let ν₁ := multivariateGaussian (midMean μ k₁ k₂) 1
  let νr := Measure.pi fun j : Fin m ↦ multivariateGaussian (μ (σ (i₀.succAbove j))) 1
  let A' := eqv.symm ⁻¹' A; have hA' : MeasurableSet A' := eqv.symm.measurable hA
  have hpre (m₁ m₂ : Measure _) (hm : m₁.map eqv = m₂) : m₁ A = m₂ A' := by
    rw [← hm, Measure.map_apply eqv.measurable hA', show eqv ⁻¹' A' = A by ext; simp [A']]
  have h1 : (psiAttrCondMeasure μ i₀ k₁ k₂ σ).map eqv = ν₁.prod νr := by
    rw [psiAttrCondMeasure_def, (measurePreserving_piFinSuccAbove _ i₀).map_eq]
    exact congrArg₂ Measure.prod (by simp [ν₁, hσ]) (congrArg Measure.pi <| funext fun j ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (Fin.succAbove_ne i₀ j))
  let f x₀ := ENNReal.ofReal
    (multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ (σ i₀)) 1 1 x₀)
  have hf : Measurable f :=
    (continuous_multivariateGaussianLikelihoodRatio .one .one).measurable.ennreal_ofReal
  rw [hpre _ _ h1, hpre _ (ν₀.prod νr) (by rw [attrCondMeasure_def,
      (measurePreserving_piFinSuccAbove _ i₀).map_eq]),
    show ν₁ = ν₀.withDensity f from multivariateGaussian_eq_withDensity_likelihoodRatio .one .one,
    Measure.prod_apply hA', Measure.prod_apply hA',
    lintegral_withDensity_eq_lintegral_mul _ hf (measurable_measure_prodMk_left hA'),
    ← lintegral_const_mul _ (hf.mul (measurable_measure_prodMk_left hA')),
    ← lintegral_const_mul _ (measurable_measure_prodMk_left hA')]
  refine lintegral_mono fun x₀ ↦ ?_; by_cases hne : ∃ y, (x₀, y) ∈ A'
  · obtain ⟨y, hy⟩ := hne; have hb := hc (eqv.symm (x₀, y)) hy
    rw [show eqv.symm (x₀, y) i₀ = x₀ by simp [eqv]] at hb
    change c * (f x₀ * νr (Prod.mk x₀ ⁻¹' A')) ≤ Kbound * νr (Prod.mk x₀ ⁻¹' A')
    rw [← mul_assoc]; gcongr
  · simp [show Prod.mk x₀ ⁻¹' A' = ∅ by ext y; exact ⟨fun h ↦ hne ⟨y, h⟩, False.elim⟩]

/-- Radon–Nikodym / change-of-measure inequality comparing `psiMeasure` to `clsbmMeasure`. -/
theorem psiMeasure_inter_pseudoLLR_le {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d))
    (i₀ : Fin n) (k₁ k₂ : Fin K) (qA : Fin K → PMF (Fin (L + 1)))
    (hSupp : ∀ k l, (P k k₁ l = 0 ∨ P k k₂ l = 0) → qA k l = 0)
    {B : Set (CLSBMSpace L d n K)} (hB : MeasurableSet B) (K_thresh : ℝ) :
    psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA
        (B ∩ { ω | pseudoLLR P μ i₀ k₁ k₂ qA ω ≤ K_thresh }) ≤
      ENNReal.ofReal (Real.exp K_thresh) * clsbmMeasure (n := n) hP α μ B := by
  classical
  let S := B ∩ { ω : CLSBMSpace L d n K | pseudoLLR P μ i₀ k₁ k₂ qA ω ≤ K_thresh }
  have hS : MeasurableSet S := hB.inter (measurableSet_le (measurable_pseudoLLR P μ i₀ k₁ k₂ qA)
    measurable_const)
  rw [psiMeasure_apply hP α μ i₀ k₁ k₂ qA hS, clsbmMeasure_apply hP α μ hB, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.exp K_thresh)), mul_assoc]; gcongr
  by_cases hσ : σ i₀ = k₁ ∨ σ i₀ = k₂
  · have hsS := hS.preimage (measurable_prodMk_left (x := σ))
    rw [Measure.prod_apply (s := {obs | (σ, obs) ∈ S}) hsS,
      Measure.prod_apply (s := {obs | (σ, obs) ∈ B}) (hB.preimage measurable_prodMk_left),
      lintegral_fintype, lintegral_fintype, Finset.mul_sum]; refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [mul_comm _ (psiGraphCondMeasure hP i₀ k₁ k₂ qA σ {e}),
      mul_comm (attrCondMeasure μ σ _) (graphCondMeasure hP σ {e}), mul_left_comm,
      psiGraphCondMeasure_singleton_eq hP hSupp hσ e]
    split_ifs with hall
    · have hle := psiAttrCondMeasure_apply_le μ hσ (hsS.preimage measurable_prodMk_left)
        (c := ENNReal.ofReal (Real.exp (∑ i : { i : Fin n // i ≠ i₀ }, Real.log ((qA (σ i.1)
          (edgeLabelAt i₀ e i.1 i.2)).toReal / P (σ i.1) (σ i₀) (edgeLabelAt i₀ e i.1 i.2)))))
        (Kbound := ENNReal.ofReal (Real.exp K_thresh)) fun x hx ↦ by
          have hl : pseudoLLR P μ i₀ k₁ k₂ qA (σ, e, x) ≤ K_thresh := hx.2
          rw [pseudoLLR_def] at hl; dsimp only at hl
          rw [ite_eq_left_iff.mpr fun hn ↦ absurd hσ hn] at hl
          have hpos := multivariateGaussianLikelihoodRatio_pos
            Matrix.PosDef.one Matrix.PosDef.one (x i₀) (μ := midMean μ k₁ k₂) (μHat := μ (σ i₀))
          rw [← Real.exp_log hpos, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hl)
      rw [mul_comm _ (graphCondMeasure hP σ {e}), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hle.trans (mul_le_mul_of_nonneg_left (measure_mono fun _ h ↦ h.1) bot_le)) bot_le
    · simp
  · rw [show psiGraphCondMeasure hP i₀ k₁ k₂ qA σ = graphCondMeasure hP σ by
        rw [psiGraphCondMeasure_def, graphCondMeasure_def]; congr 1; funext u; simp [hσ],
      show psiAttrCondMeasure μ i₀ k₁ k₂ σ = attrCondMeasure μ σ by
        rw [psiAttrCondMeasure_def, attrCondMeasure_def]; congr 1; funext i; simp [hσ]]
    by_cases hK : K_thresh < 0
    · rw [show {obs | (σ, obs) ∈ S} = ∅ from Set.eq_empty_of_forall_notMem fun obs h ↦ by
        have h0 : pseudoLLR P μ i₀ k₁ k₂ qA (σ, obs) = 0 := by simp [pseudoLLR_def, hσ]
        linarith [show pseudoLLR P μ i₀ k₁ k₂ qA (σ, obs) ≤ K_thresh from h.2], measure_empty]
      exact bot_le
    · exact (one_mul _).symm.trans_le (mul_le_mul (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (not_lt.mp hK))) (measure_mono fun _ h ↦ h.1) bot_le bot_le)

/-! ### 4. Label-Swap Indistinguishability under `psiMeasure` -/

/-- Swap community labels `k₁` and `k₂` at coordinate `i₀`. -/
def swapAt (i₀ : Fin n) (k₁ k₂ : Fin K) (σ : Fin n → Fin K) : Fin n → Fin K :=
  fun i ↦ if i = i₀ then if σ i₀ = k₁ then k₂ else if σ i₀ = k₂ then k₁ else σ i₀ else σ i
theorem swapAt_def (i₀ : Fin n) (k₁ k₂ : Fin K) (σ : Fin n → Fin K) : swapAt i₀ k₁ k₂ σ =
    fun i ↦ if i = i₀ then if σ i₀ = k₁ then k₂ else if σ i₀ = k₂ then k₁ else σ i₀ else σ i :=
  by rfl
@[simp] theorem swapAt_apply_ne (i₀ : Fin n) (k₁ k₂ : Fin K) (σ : Fin n → Fin K)
    {i : Fin n} (hi : i ≠ i₀) : swapAt i₀ k₁ k₂ σ i = σ i := by simp [swapAt_def, hi]
theorem swapAt_involutive (i₀ : Fin n) (k₁ k₂ : Fin K) :
    Function.Involutive (swapAt i₀ k₁ k₂) := fun σ ↦ by
  ext i; by_cases hi : i = i₀ <;> [subst hi; simp [swapAt_def, hi]]
  simp only [swapAt_def, ite_true]; split_ifs <;> simp_all
theorem swapAt_mem_iff (i₀ : Fin n) (k₁ k₂ : Fin K) (σ : Fin n → Fin K) :
    (swapAt i₀ k₁ k₂ σ i₀ = k₁ ∨ swapAt i₀ k₁ k₂ σ i₀ = k₂) ↔ (σ i₀ = k₁ ∨ σ i₀ = k₂) := by
  simp only [swapAt_def, ite_true]; split_ifs <;> simp_all
theorem psiGraphCondMeasure_swapAt {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {i₀ : Fin n} {k₁ k₂ : Fin K} (qA : Fin K → PMF (Fin (L + 1)))
    {σ : Fin n → Fin K} (hσ : σ i₀ = k₁ ∨ σ i₀ = k₂) :
    psiGraphCondMeasure hP i₀ k₁ k₂ qA (swapAt i₀ k₁ k₂ σ) =
      psiGraphCondMeasure hP i₀ k₁ k₂ qA σ := by
  rw [psiGraphCondMeasure_def, psiGraphCondMeasure_def]; congr 1; funext u
  by_cases hu : u.1.1 = i₀ ∨ u.1.2 = i₀
  · simp [hu, hσ, (swapAt_mem_iff i₀ k₁ k₂ σ).2 hσ, otherEnd_ne_of_incident hu]
  · obtain ⟨h1, h2⟩ := not_or.mp hu; simp [h1, h2]
theorem psiAttrCondMeasure_swapAt (μ : Fin K → EuclideanSpace ℝ (Fin d)) {i₀ : Fin n}
    {k₁ k₂ : Fin K} {σ : Fin n → Fin K} (hσ : σ i₀ = k₁ ∨ σ i₀ = k₂) :
    psiAttrCondMeasure μ i₀ k₁ k₂ (swapAt i₀ k₁ k₂ σ) = psiAttrCondMeasure μ i₀ k₁ k₂ σ := by
  rw [psiAttrCondMeasure_def, psiAttrCondMeasure_def]; congr 1; funext i
  by_cases hi : i = i₀ <;> simp [hi, hσ, (swapAt_mem_iff _ k₁ k₂ σ).2 hσ]

/-- Label-swap indistinguishability lower bound (`ℝ≥0∞`) on `psiMeasure` error at `i₀`. -/
theorem ennreal_min_alpha_le_psiMeasure_error {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) (perm : Equiv.Perm (Fin K)) {σHat : Estimator L d n K}
    (hmeas : Measurable (Function.uncurry σHat)) :
    ENNReal.ofReal (min (α k₁) (α k₂)) ≤ psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧
        (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) } := by
  classical
  let B_err : Set (CLSBMSpace L d n K) :=
    { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧ (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) }
  have hB : MeasurableSet B_err := ((Set.toFinite {p : Fin K × Fin K | p.1 ≠ p.2}).measurableSet
    |>.preimage (((measurable_of_finite perm).comp ((measurable_pi_apply i₀).comp (hmeas.comp
      (((measurable_adjMatrices L n).comp (measurable_fst.comp measurable_snd)).prodMk
        (measurable_snd.comp measurable_snd))))).prodMk
      ((measurable_pi_apply i₀).comp measurable_fst))).inter (measurableSet_perturbedEvent i₀ k₁ k₂)
  rw [psiMeasure_apply hP α μ i₀ k₁ k₂ qA hB]
  let f (σ : Fin n → Fin K) :=
    ENNReal.ofReal (∏ i, α (σ i)) * condObs hP μ i₀ k₁ k₂ qA σ {obs | (σ, obs) ∈ B_err}
  have htau (τ : { i : Fin n // i ≠ i₀ } → Fin K) : ENNReal.ofReal (min (α k₁) (α k₂) *
      ∏ i, α (τ i)) ≤ f (insertAt i₀ k₁ τ) + f (insertAt i₀ k₂ τ) := by
    set σ₁ := insertAt i₀ k₁ τ; set σ₂ := insertAt i₀ k₂ τ
    let ν := condObs hP μ i₀ k₁ k₂ qA σ₁
    let c := ENNReal.ofReal (min (α k₁) (α k₂) * ∏ i, α (τ i))
    have hσ₁ : σ₁ i₀ = k₁ := by simp [σ₁, insertAt]
    have hν₂ : condObs hP μ i₀ k₁ k₂ qA σ₂ = ν := by
      rw [condObs, show σ₂ = swapAt i₀ k₁ k₂ σ₁ by
          ext i; by_cases hi : i = i₀ <;> simp [σ₁, σ₂, insertAt, swapAt_def, hi],
        psiGraphCondMeasure_swapAt hP qA (.inl hσ₁), psiAttrCondMeasure_swapAt μ (.inl hσ₁)]
    have hcov : {obs | (σ₁, obs) ∈ B_err} ∪ {obs | (σ₂, obs) ∈ B_err} = Set.univ := by
      ext ⟨e, x⟩; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, B_err]
      by_cases h : perm (σHat (adjMatrices L n e) x i₀) = k₁
      · exact .inr ⟨fun h2 ↦ hk (h.symm.trans (h2.trans (by simp [σ₂, insertAt]))),
          .inr (by simp [σ₂, insertAt])⟩
      · exact .inl ⟨fun h1 ↦ h (h1.trans hσ₁), .inl hσ₁⟩
    have hτ : 0 ≤ ∏ i : { i : Fin n // i ≠ i₀ }, α (τ i) :=
      Finset.prod_nonneg fun _ _ ↦ (alpha_pos hα _).le
    have hw₁ : c ≤ ENNReal.ofReal (∏ i, α (σ₁ i)) := prod_insertAt α i₀ k₁ τ ▸
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hτ)
    have hw₂ : c ≤ ENNReal.ofReal (∏ i, α (σ₂ i)) := prod_insertAt α i₀ k₂ τ ▸
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hτ)
    dsimp only [f]; rw [hν₂]
    calc c ≤ c * (ν {obs | (σ₁, obs) ∈ B_err} + ν {obs | (σ₂, obs) ∈ B_err}) := by
          simpa using mul_le_mul_right (measure_univ.symm.trans_le (hcov ▸ measure_union_le _ _)) c
      _ = c * ν {obs | (σ₁, obs) ∈ B_err} + c * ν {obs | (σ₂, obs) ∈ B_err} := mul_add _ _ _
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (min (α k₁) (α k₂))
      = ∑ τ : { i : Fin n // i ≠ i₀ } → Fin K,
          ENNReal.ofReal (min (α k₁) (α k₂) * ∏ i, α (τ i)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg (le_min (alpha_pos hα k₁).le
          (alpha_pos hα k₂).le) (Finset.prod_nonneg fun _ _ ↦ (alpha_pos hα _).le)),
          ← Finset.mul_sum, sum_prod_alpha_rest hα i₀, mul_one]
    _ ≤ ∑ τ, (f (insertAt i₀ k₁ τ) + f (insertAt i₀ k₂ τ)) := Finset.sum_le_sum fun τ _ ↦ htau τ
    _ = (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K ↦ σ i₀ = k₁), f σ) +
          (∑ σ ∈ Finset.univ.filter (fun σ : Fin n → Fin K ↦ σ i₀ = k₂), f σ) := by
        rw [Finset.sum_add_distrib, ← sum_filter_branch_eq i₀ k₁ f, ← sum_filter_branch_eq i₀ k₂ f]
    _ ≤ ∑ σ : Fin n → Fin K, f σ := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hk (h1.symm.trans h2))]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ bot_le

/-- Label-swap indistinguishability lower bound (`ℝ`) on `psiMeasure` error at `i₀`. -/
theorem min_alpha_le_psiMeasure_error {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) (perm : Equiv.Perm (Fin K)) {σHat : Estimator L d n K}
    (hmeas : Measurable (Function.uncurry σHat)) :
    min (α k₁) (α k₂) ≤ (psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧
        (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) }).toReal := by
  have := isProbabilityMeasure_psiMeasure hP hα μ i₀ k₁ k₂ qA
  rw [← ENNReal.toReal_ofReal (le_min (alpha_pos hα k₁).le (alpha_pos hα k₂).le)]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (ennreal_min_alpha_le_psiMeasure_error hP hα μ i₀ hk qA perm hmeas)

theorem min_alpha_div_le_psiCondMeasure_error {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) (perm : Equiv.Perm (Fin K)) {σHat : Estimator L d n K}
    (hmeas : Measurable (Function.uncurry σHat)) :
    min (α k₁) (α k₂) / (α k₁ + α k₂) ≤
      (psiCondMeasure (n := n) hP α μ i₀ k₁ k₂ qA
        { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ }).toReal := by
  have hsub : perturbedEvent (L := L) (d := d) i₀ k₁ k₂ ∩
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ } =
      { ω | perm (σHat (adjMatrices L n ω.2.1) ω.2.2 i₀) ≠ ω.1 i₀ ∧
        (ω.1 i₀ = k₁ ∨ ω.1 i₀ = k₂) } := by ext ω; simp; tauto
  have hsp : 0 < α k₁ + α k₂ := add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)
  rw [psiCondMeasure_def, ProbabilityTheory.cond_apply (measurableSet_perturbedEvent i₀ k₁ k₂),
    psiMeasure_perturbedEvent hP hα μ i₀ hk qA, hsub, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hsp.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (min_alpha_le_psiMeasure_error hP hα μ i₀ hk qA perm hmeas) hsp.le

/-! ### 5. Exact Mean, `klFun` Bound, Variance Bound, and Chebyshev -/

/-- Second-moment `klFun` bound `u * (log u)^2 ≤ 2 * max 1 u * klFun u` for `0 ≤ u`. -/
theorem klFun_mul_log_sq_le {u : ℝ} (hu : 0 ≤ u) :
    u * (Real.log u) ^ 2 ≤ 2 * max 1 u * klFun u := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos; · simp [klFun_zero]
  by_cases hu1 : u ≤ 1
  · let g (x : ℝ) : ℝ := 2 * klFun x - x * (Real.log x) ^ 2
    have hd x (hx : x ∈ Set.Ioo (0 : ℝ) 1) : HasDerivAt g (-(Real.log x) ^ 2) x := by
      convert ((hasDerivAt_klFun hx.1.ne').const_mul 2).sub ((hasDerivAt_id x).mul
        ((Real.hasDerivAt_log hx.1.ne').pow 2)) using 1 <;>
        [ext y; (simp [show (2 : ℕ) - 1 = 1 from rfl]; field_simp [hx.1.ne'])] <;>
        [simp [g]; ring]
    have hc : ContinuousOn g (Set.Ioc 0 1) := (continuous_klFun.const_mul 2).continuousOn.sub
      (continuousOn_id.mul ((Real.continuousOn_log.mono fun (_ : ℝ)
        (hx : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1.ne').pow 2))
    have hle := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0 : ℝ) 1) hc
      (fun x hx ↦ (hd x (by rw [interior_Ioc] at hx; exact hx)).hasDerivWithinAt)
      (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _)) ⟨hu_pos, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1
    rw [show g 1 = 0 by simp [g, klFun_one]] at hle
    simpa [max_eq_left hu1] using sub_nonneg.mp hle
  · have hu_gt : 1 < u := lt_of_not_ge hu1
    let h (t : ℝ) : ℝ := klFun (Real.exp t) - (2⁻¹ : ℝ) * t ^ 2
    have hd (t : ℝ) : HasDerivAt h (t * (Real.exp t - 1)) t := by
      convert ((hasDerivAt_klFun (Real.exp_pos t).ne').comp t (Real.hasDerivAt_exp t)).sub
        ((hasDerivAt_pow 2 t).const_mul (2⁻¹ : ℝ)) using 1 <;> [ext s; rw [Real.log_exp]] <;>
        [simp [h]; ring]
    have hle := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
      (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) (fun t _ ↦ (hd t).hasDerivWithinAt)
      (fun t (ht : t ∈ interior (Set.Ici (0 : ℝ))) ↦ by
        rw [interior_Ici] at ht; exact mul_nonneg ht.le (sub_nonneg.mpr (Real.one_le_exp ht.le)))
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (Real.log_pos hu_gt).le) (Real.log_pos hu_gt).le
    simp only [h, zero_pow two_ne_zero, Real.exp_zero, klFun_one, mul_zero, sub_zero,
      Real.exp_log hu_pos] at hle
    exact (mul_le_mul_of_nonneg_left (by linarith : (Real.log u) ^ 2 ≤ 2 * klFun u)
      hu_pos.le).trans_eq (by rw [max_eq_right hu_gt.le]; ring)

/-- Exponential `klFun` second-moment bound `exp r * r^2 ≤ 2 * exp (2 * M) * klFun (exp r)`. -/
private lemma exp_mul_sq_le_two_mul_exp_klFun {r M : ℝ} (hr : |r| ≤ M) :
    Real.exp r * r ^ 2 ≤ 2 * Real.exp (2 * M) * klFun (Real.exp r) := by
  have hmax : max 1 (Real.exp r) ≤ Real.exp (2 * M) := max_le
    (Real.one_le_exp (by linarith [abs_nonneg r]))
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hr).2, abs_nonneg r]))
  exact (Real.log_exp r ▸ klFun_mul_log_sq_le (Real.exp_pos r).le).trans
    (mul_le_mul_of_nonneg_right (by gcongr) (klFun_nonneg (Real.exp_pos r).le))

private lemma discrete_log_sq_le_klDiv {ι : Type*} [Fintype ι] {q p : ι → ℝ} {M : ℝ} (hM : 1 ≤ M)
    (hq₀ : ∀ i, 0 ≤ q i) (hp₀ : ∀ i, 0 ≤ p i) (hq₁ : ∑ i, q i = 1) (hp₁ : ∑ i, p i = 1)
    (hbd : ∀ i, q i ≤ M * p i) :
    ∑ i, q i * (Real.log (q i / p i)) ^ 2 ≤ 2 * M * discreteKLDiv q p := by
  rw [discreteKLDiv_eq_sum]; refine (Finset.sum_le_sum (g := fun i ↦ 2 * M *
      (q i * Real.log (q i / p i) + (p i - q i))) fun i _ ↦ ?_).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp₁, hq₁, sub_self,
      add_zero])
  rcases eq_or_lt_of_le (hp₀ i) with hp0 | hp_pos
  · simp [le_antisymm (by simpa [← hp0] using hbd i) (hq₀ i), ← hp0]
  have hkl := (klFun_mul_log_sq_le (div_nonneg (hq₀ i) hp_pos.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (max_le hM ((div_le_iff₀ hp_pos).mpr (hbd i))) two_pos.le)
      (klFun_nonneg (div_nonneg (hq₀ i) hp_pos.le)))
  calc q i * (Real.log (q i / p i)) ^ 2
      = p i * ((q i / p i) * (Real.log (q i / p i)) ^ 2) := by
        rw [← mul_assoc, mul_div_cancel₀ _ hp_pos.ne']
    _ ≤ p i * (2 * M * klFun (q i / p i)) := mul_le_mul_of_nonneg_left hkl hp_pos.le
    _ = 2 * M * (q i * Real.log (q i / p i) + (p i - q i)) := by
        rw [klFun_apply]; field_simp [hp_pos.ne']; ring

theorem log_gaussianLR_mid_left (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (ProbabilityTheory.multivariateGaussianLikelihoodRatio
      (midMean μ k₁ k₂) (μ k₁) 1 1 x) =
      ⟪(2⁻¹ : ℝ) • (μ k₂ - μ k₁), x - midMean μ k₁ k₂⟫ + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  have hid (y : EuclideanSpace ℝ (Fin d)) :
      ⟪y, Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ y⟫ = ‖y‖ ^ 2 := by simp
  have hn : ‖(2⁻¹ : ℝ) • (μ k₂ - μ k₁)‖ ^ 2 = ‖μ k₁ - μ k₂‖ ^ 2 / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev]; ring
  rw [multivariateGaussianLikelihoodRatio_eq .one .one, Matrix.det_one, div_one, Real.sqrt_one,
    one_mul, Real.log_exp, hid, hid, show x - μ k₁ = (x - midMean μ k₁ k₂) +
      (2⁻¹ : ℝ) • (μ k₂ - μ k₁) from by rw [midMean_def]; ext i; simp; ring,
    norm_add_sq_real, inner_smul_right, hn, inner_smul_left, real_inner_comm (μ k₂ - μ k₁)]
  simp only [conj_trivial]; ring

theorem log_gaussianLR_mid_right (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) :
    Real.log (ProbabilityTheory.multivariateGaussianLikelihoodRatio
      (midMean μ k₁ k₂) (μ k₂) 1 1 x) =
      ⟪(2⁻¹ : ℝ) • (μ k₁ - μ k₂), x - midMean μ k₁ k₂⟫ + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  rw [show midMean μ k₁ k₂ = midMean μ k₂ k₁ by rw [midMean_def, midMean_def, add_comm],
    norm_sub_rev (μ k₁) (μ k₂)]; exact log_gaussianLR_mid_left μ k₂ k₁ x

private noncomputable def midGaussLog (μ : Fin K → EuclideanSpace ℝ (Fin d)) (k₁ k₂ k_r : Fin K)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (multivariateGaussianLikelihoodRatio (midMean μ k₁ k₂) (μ k_r) 1 1 x)
private lemma gaussianLR_mid_stats (μ : Fin K → EuclideanSpace ℝ (Fin d)) {k₁ k₂ k_r : Fin K}
    (hkr : k_r = k₁ ∨ k_r = k₂) : MemLp (midGaussLog μ k₁ k₂ k_r) 2
      (multivariateGaussian (midMean μ k₁ k₂) 1) ∧
    (∫ x, midGaussLog μ k₁ k₂ k_r x ∂(multivariateGaussian (midMean μ k₁ k₂) 1) =
      ‖μ k₁ - μ k₂‖ ^ 2 / 8) ∧
    Var[midGaussLog μ k₁ k₂ k_r; multivariateGaussian (midMean μ k₁ k₂) 1] =
      ‖μ k₁ - μ k₂‖ ^ 2 / 4 := by
  let m := midMean μ k₁ k₂; let c := ‖μ k₁ - μ k₂‖ ^ 2 / 8
  let w := if k_r = k₁ then (2⁻¹ : ℝ) • (μ k₂ - μ k₁) else (2⁻¹ : ℝ) • (μ k₁ - μ k₂)
  have hw : ‖w‖ ^ 2 = ‖μ k₁ - μ k₂‖ ^ 2 / 4 := by dsimp [w]; split_ifs <;>
    [rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev];
     rw [norm_smul, Real.norm_of_nonneg (by norm_num)]] <;> ring
  have hf : midGaussLog μ k₁ k₂ k_r = fun x ↦ ⟪w, x⟫ + (-⟪w, m⟫ + c) := by
    ext x; rw [show midGaussLog μ k₁ k₂ k_r x = ⟪w, x - m⟫ + c by
      rcases eq_or_ne k_r k₁ with rfl | h1
      · simpa [midGaussLog, w, m, c] using log_gaussianLR_mid_left μ k_r k₂ x
      · obtain rfl := hkr.resolve_left h1
        simpa [midGaussLog, w, h1, m, c] using log_gaussianLR_mid_right μ k₁ k_r x,
      inner_sub_right]; ring
  have hae : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪w, x⟫)
      (multivariateGaussian m 1) := (continuous_const.inner continuous_id).aestronglyMeasurable
  refine ⟨hf ▸ ((IsGaussian.memLp_two_id.norm.const_mul ‖w‖).mono' hae (Filter.Eventually.of_forall
    fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm w x)).add (memLp_const _),
    ?_, ?_⟩
  · rw [show midGaussLog μ k₁ k₂ k_r = fun x ↦ (innerSL ℝ w) (id x) + (-⟪w, m⟫ + c) from hf,
      integral_add ((innerSL ℝ w).integrable_comp IsGaussian.integrable_id) (integrable_const _),
      (innerSL ℝ w).integral_comp_comm IsGaussian.integrable_id]
    simp [integral_id_multivariateGaussian, m, c]
  · rw [hf, variance_add_const hae, ← covariance_self hae.aemeasurable,
      ← covarianceBilin_apply_eq_cov (μ := multivariateGaussian m 1) IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian Matrix.PosSemidef.one]
    change dotProduct w.ofLp ((1 : Matrix (Fin d) (Fin d) ℝ).mulVec w.ofLp) = _
    rw [Matrix.one_mulVec, ← hw, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct_comm]
    exact Finset.sum_congr rfl fun i _ ↦ (RCLike.inner_apply (w.ofLp i) (w.ofLp i)).symm

private lemma sum_pmf_toReal (q : PMF (Fin (L + 1))) : ∑ l, (q l).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun l _ ↦ q.apply_ne_top l,
    show ∑ l, q l = 1 by simpa [tsum_fintype] using q.tsum_coe, ENNReal.toReal_one]
private lemma card_ne_sub_one (i₀ : Fin n) : (Fintype.card { j : Fin n // j ≠ i₀ } : ℝ) = n - 1 :=
  by rw [show Fintype.card { j : Fin n // j ≠ i₀ } = n - 1 by simp [Fintype.card_subtype_compl],
    Nat.cast_sub i₀.pos, Nat.cast_one]
private noncomputable def edgeNodeLaw {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (qA : Fin K → PMF (Fin (L + 1))) : Measure (Fin K × Fin (L + 1)) :=
  (PMF.ofFintype (fun p : Fin K × Fin (L + 1) ↦ ENNReal.ofReal (α p.1) * qA p.1 p.2) (by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, fun k ↦ (tsum_fintype _).symm.trans
      (qA k).tsum_coe, mul_one, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ (alpha_pos hα k).le),
      alpha_sum hα, ENNReal.ofReal_one])).toMeasure
private instance instIsProbabilityMeasureEdgeNodeLaw {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (qA : Fin K → PMF (Fin (L + 1))) : IsProbabilityMeasure (edgeNodeLaw hα qA) :=
  PMF.toMeasure.isProbabilityMeasure _
private noncomputable abbrev coreEdgeMeas {α : Fin K → ℝ} (hα : IsValidAlpha α) (i₀ : Fin n)
    (qA : Fin K → PMF (Fin (L + 1))) :=
  Measure.pi fun _ : { j : Fin n // j ≠ i₀ } ↦ edgeNodeLaw hα qA
private lemma integral_edgeNodeLaw {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (qA : Fin K → PMF (Fin (L + 1))) (f : Fin K × Fin (L + 1) → ℝ) :
    ∫ p, f p ∂edgeNodeLaw hα qA = ∑ k, α k * ∑ l, (qA k l).toReal * f (k, l) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl
    fun l _ ↦ ?_; rw [Measure.real_def, edgeNodeLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change (ENNReal.ofReal (α k) * qA k l).toReal • f (k, l) = α k * ((qA k l).toReal * f (k, l))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (alpha_pos hα k).le, smul_eq_mul, mul_assoc]
private def extractCore (i₀ : Fin n) (ω : CLSBMSpace L d n K) :
    ({ j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1)) × EuclideanSpace ℝ (Fin d) :=
  (fun j ↦ (ω.1 j.1, edgeLabelAt i₀ ω.2.1 j.1 j.2), ω.2.2 i₀)
private lemma measurable_extractCore (i₀ : Fin n) :
    Measurable (extractCore (L := L) (d := d) (K := K) i₀) :=
  (measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j.1).comp measurable_fst).prodMk
    ((measurable_pi_apply (edgeBetween i₀ j.1 j.2)).comp (measurable_fst.comp measurable_snd)))
    |>.prodMk ((measurable_pi_apply i₀).comp (measurable_snd.comp measurable_snd))
private lemma psiBranchMeasure_apply {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    (k₁ k₂ k_r : Fin K) (qA : Fin K → PMF (Fin (L + 1))) {S : Set (CLSBMSpace L d n K)}
    (hS : MeasurableSet S) : psiBranchMeasure (n := n) hP α μ i₀ k₁ k₂ k_r qA S =
      ∑ τ : { j : Fin n // j ≠ i₀ } → Fin K, ENNReal.ofReal (∏ j, α (τ j)) *
        condObs hP μ i₀ k₁ k₂ qA (insertAt i₀ k_r τ) {obs | (insertAt i₀ k_r τ, obs) ∈ S} := by
  rw [psiBranchMeasure_def, cond_apply (measurableSet_branchEvent i₀ k_r),
    psiMeasure_branchEvent hP hα μ i₀ k₁ k₂ k_r qA, psiMeasure_apply hP α μ i₀ k₁ k₂ qA
      ((measurableSet_branchEvent i₀ k_r).inter hS), Finset.mul_sum]
  have ht (σ : Fin n → Fin K) : (ENNReal.ofReal (α k_r))⁻¹ * (ENNReal.ofReal (∏ i, α (σ i)) *
        condObs hP μ i₀ k₁ k₂ qA σ {obs | (σ, obs) ∈ branchEvent i₀ k_r ∩ S}) =
      if σ i₀ = k_r then (ENNReal.ofReal (α k_r))⁻¹ * (ENNReal.ofReal (∏ i, α (σ i)) *
        condObs hP μ i₀ k₁ k₂ qA σ {obs | (σ, obs) ∈ S}) else 0 := by
    by_cases h : σ i₀ = k_r <;> [rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn];
      simp [h, mem_branchEvent_iff]]
    congr 3; ext; simp [mem_branchEvent_iff, h]
  simp_rw [ht, Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_filter_branch_eq]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_; rw [prod_insertAt,
    ENNReal.ofReal_mul (alpha_pos hα k_r).le, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel (by simp [not_le, alpha_pos hα k_r]) ENNReal.ofReal_ne_top, one_mul]

private lemma measurePreserving_extractCore {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ k_r : Fin K}
    (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    MeasurePreserving (extractCore i₀) (psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA)
      ((coreEdgeMeas hα i₀ qA).prod (multivariateGaussian (midMean μ k₁ k₂) 1)) := by
  classical
  refine ⟨measurable_extractCore i₀, Measure.ext fun S hS ↦ ?_⟩
  have hrect z (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
      ((psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA).map (extractCore i₀)) ({z} ×ˢ A) =
        ((coreEdgeMeas hα i₀ qA).prod (multivariateGaussian (midMean μ k₁ k₂) 1)) ({z} ×ˢ A) := by
    let τ_z : { j : Fin n // j ≠ i₀ } → Fin K := fun j ↦ (z j).1; let σ_z := insertAt i₀ k_r τ_z
    have hσ : σ_z i₀ = k₁ ∨ σ_z i₀ = k₂ := by simpa [σ_z, insertAt] using hkr
    rw [Measure.map_apply (measurable_extractCore i₀) ((measurableSet_singleton z).prod hA),
      psiBranchMeasure_apply hP hα μ i₀ k₁ k₂ k_r qA (((measurableSet_singleton z).prod hA).preimage
        (measurable_extractCore i₀)), Finset.sum_eq_single τ_z _ fun h ↦ absurd
          (Finset.mem_univ τ_z) h]
    · let s_edge (u : UpperPair n) : Set (Fin (L + 1)) := if h : u.1.1 = i₀ ∨ u.1.2 = i₀ then
        {(z ⟨otherEnd i₀ u, otherEnd_ne_of_incident h⟩).2} else Set.univ
      have hg : psiGraphCondMeasure hP i₀ k₁ k₂ qA σ_z (Set.univ.pi s_edge) =
          ∏ j, qA (z j).1 (z j).2 := by
        have hnon : (∏ u : { u : UpperPair n // ¬ (u.1.1 = i₀ ∨ u.1.2 = i₀) },
            (if (σ_z i₀ = k₁ ∨ σ_z i₀ = k₂) ∧ (u.1.1.1 = i₀ ∨ u.1.1.2 = i₀) then
              (qA (σ_z (otherEnd i₀ u.1))).toMeasure
            else (edgePMF hP (σ_z u.1.1.1) (σ_z u.1.1.2)).toMeasure) (s_edge u.1)) = 1 :=
          Finset.prod_eq_one fun u _ ↦ by simp [s_edge, dite_eq_right u.2]
        rw [psiGraphCondMeasure_def, Measure.pi_pi, ← Fintype.prod_subtype_mul_prod_subtype
            (fun u : UpperPair n ↦ u.1.1 = i₀ ∨ u.1.2 = i₀),
          hnon, mul_one, ← (incidentPairEquiv i₀).symm.prod_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hi := ((incidentPairEquiv i₀).symm j).2; rw [incidentPairEquiv_symm_apply] at hi ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, hi⟩ h, otherEnd_edgeBetween,
          show σ_z j.1 = (z j).1 by simp [σ_z, insertAt, j.2, τ_z],
          show s_edge (edgeBetween i₀ j.1 j.2) = {(z j).2} by
            dsimp only [s_edge]; rw [dite_eq_left hi]
            exact congrArg (fun a ↦ {(z a).2}) (Subtype.ext (otherEnd_edgeBetween i₀ j.1 j.2)),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      have ha : psiAttrCondMeasure μ i₀ k₁ k₂ σ_z {x | x i₀ ∈ A} =
          multivariateGaussian (midMean μ k₁ k₂) 1 A := by
        rw [psiAttrCondMeasure_def, show {x : Fin n → EuclideanSpace ℝ (Fin d) | x i₀ ∈ A} =
            Function.eval i₀ ⁻¹' A from rfl, (measurePreserving_eval _ i₀).measure_preimage
          hA.nullMeasurableSet, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hσ, rfl⟩ h]
      have hpre : {obs | (σ_z, obs) ∈ extractCore i₀ ⁻¹' ({z} ×ˢ A)} =
          Set.univ.pi s_edge ×ˢ {x | x i₀ ∈ A} := by
        ext ⟨e, x⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, extractCore]
        refine and_congr ⟨fun hz u ↦ ?_, fun he ↦ funext fun j ↦ ?_⟩ Iff.rfl
        · by_cases h : u.1.1 = i₀ ∨ u.1.2 = i₀
          · simpa [s_edge, dite_eq_left h, edgeLabelAt_def, edgeBetween_otherEnd h] using
              (Prod.ext_iff.mp (congr_fun hz ⟨otherEnd i₀ u, otherEnd_ne_of_incident h⟩)).2
          · simp [s_edge, dite_eq_right h]
        · have hi := ((incidentPairEquiv i₀).symm j).2; rw [incidentPairEquiv_symm_apply] at hi
          exact Prod.ext (by simp [σ_z, insertAt, j.2, τ_z]) <| by
            simpa [s_edge, dite_eq_left hi, edgeLabelAt_def,
              show (⟨otherEnd i₀ (edgeBetween i₀ j.1 j.2), otherEnd_ne_of_incident hi⟩ :
                { i : Fin n // i ≠ i₀ }) = j from Subtype.ext (otherEnd_edgeBetween _ _ _)] using
              he (edgeBetween i₀ j.1 j.2)
      rw [hpre, condObs, Measure.prod_prod, hg, ha, ← mul_assoc, Measure.prod_prod, coreEdgeMeas,
        Measure.pi_singleton]
      simp_rw [edgeNodeLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
      change _ = (∏ j, ENNReal.ofReal (α (z j).1) * qA (z j).1 (z j).2) * _
      rw [Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ (alpha_pos hα _).le)]
    · intro τ _ hne; rw [show {obs : (UpperPair n → Fin (L + 1)) ×
          (Fin n → EuclideanSpace ℝ (Fin d)) | (insertAt i₀ k_r τ, obs) ∈
          extractCore i₀ ⁻¹' ({z} ×ˢ A)} = ∅ from Set.eq_empty_of_forall_notMem fun ⟨e, x⟩ h ↦
          hne <| funext fun j ↦ by simpa [extractCore, insertAt, j.2, τ_z] using
            (Prod.ext_iff.mp (congr_fun h.1 j)).1, measure_empty, mul_zero]
  have hd : Set.PairwiseDisjoint (↑(Finset.univ :
      Finset ({ j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1))))
      (fun z : { j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1) ↦ {z} ×ˢ (Prod.mk z ⁻¹' S)) :=
    fun _ _ _ _ h ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦
      h ((Set.mem_prod.mp h1).1.symm.trans (Set.mem_prod.mp h2).1)
  have hm z : MeasurableSet ({z} ×ˢ (Prod.mk z ⁻¹' S)) :=
    (measurableSet_singleton z).prod (hS.preimage measurable_prodMk_left)
  rw [show S = ⋃ z ∈ Finset.univ, {z} ×ˢ (Prod.mk z ⁻¹' S) by ext ⟨z, x⟩; simp,
    measure_biUnion_finset hd fun z _ ↦ hm z, measure_biUnion_finset hd fun z _ ↦ hm z]
  exact Finset.sum_congr rfl fun z _ ↦ hrect z _ (hS.preimage measurable_prodMk_left)

private noncomputable def branchEdgeLog (P : Fin K → Fin K → Fin (L + 1) → ℝ) (k_r : Fin K)
    (qA : Fin K → PMF (Fin (L + 1))) (p : Fin K × Fin (L + 1)) : ℝ :=
  Real.log ((qA p.1 p.2).toReal / P p.1 k_r p.2)
private noncomputable def branchCoreLLR (P : Fin K → Fin K → Fin (L + 1) → ℝ)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) (k₁ k₂ k_r : Fin K)
    (qA : Fin K → PMF (Fin (L + 1)))
    (c : ({ j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1)) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : { j : Fin n // j ≠ i₀ }, branchEdgeLog P k_r qA (c.1 j)) + midGaussLog μ k₁ k₂ k_r c.2
private lemma pseudoLLR_ae_branch {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    (α : Fin K → ℝ) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ k_r : Fin K}
    (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    pseudoLLR P μ i₀ k₁ k₂ qA =ᵐ[psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA]
      fun ω ↦ branchCoreLLR P μ i₀ k₁ k₂ k_r qA (extractCore i₀ ω) := by
  filter_upwards [ae_cond_mem (measurableSet_branchEvent i₀ k_r)] with ω hω
  rw [mem_branchEvent_iff] at hω; rw [pseudoLLR_def, branchCoreLLR, extractCore, midGaussLog]
  dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ absurd (hω ▸ hkr) h, hω]; rfl
private lemma memLp_edgeNodeLaw {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (qA : Fin K → PMF (Fin (L + 1))) (f : Fin K × Fin (L + 1) → ℝ) :
    MemLp f 2 (edgeNodeLaw hα qA) :=
  MemLp.of_bound (measurable_of_finite f).aestronglyMeasurable (∑ q : Fin K × Fin (L + 1), ‖f q‖)
    (Filter.Eventually.of_forall fun p ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ p))
private lemma memLp_branchCoreLLR (P : Fin K → Fin K → Fin (L + 1) → ℝ) {α : Fin K → ℝ}
    (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ k_r : Fin K} (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    MemLp (branchCoreLLR P μ i₀ k₁ k₂ k_r qA) 2
      ((coreEdgeMeas hα i₀ qA).prod (multivariateGaussian (midMean μ k₁ k₂) 1)) :=
  ((memLp_finsetSum Finset.univ fun j _ ↦ (memLp_edgeNodeLaw hα qA (branchEdgeLog P k_r qA))
    |>.comp_measurePreserving (measurePreserving_eval _ j)).comp_fst _).add
      ((gaussianLR_mid_stats μ hkr).1.comp_snd (coreEdgeMeas hα i₀ qA))

theorem memLp_pseudoLLR_branch {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ k_r : Fin K} (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    MemLp (pseudoLLR P μ i₀ k₁ k₂ qA) 2 (psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA) :=
  ((memLp_branchCoreLLR P hα μ i₀ hkr qA).comp_measurePreserving
    (measurePreserving_extractCore hP hα μ i₀ hkr qA)).ae_eq
      (pseudoLLR_ae_branch hP α μ i₀ hkr qA).symm
theorem memLp_pseudoLLR_cond {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    MemLp (pseudoLLR P μ i₀ k₁ k₂ qA) 2 (psiCondMeasure hP α μ i₀ k₁ k₂ qA) := by
  rw [psiCondMeasure_eq_mixture hP hα μ i₀ hk qA]
  exact ((memLp_pseudoLLR_branch hP hα μ i₀ (.inl rfl) qA).smul_measure ENNReal.ofReal_ne_top)
    |>.add_measure ((memLp_pseudoLLR_branch hP hα μ i₀ (.inr rfl) qA).smul_measure
      ENNReal.ofReal_ne_top)

theorem integral_pseudoLLR_branch {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ k_r : Fin K} (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) :
    ∫ ω, pseudoLLR P μ i₀ k₁ k₂ qA ω ∂(psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA) =
      ((n : ℝ) - 1) * (∑ k : Fin K, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k_r)) +
        ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  classical
  have hmp := measurePreserving_extractCore hP hα μ i₀ hkr qA
  have hst := gaussianLR_mid_stats μ hkr
  have hints : Integrable (fun z : { j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1) ↦
      ∑ j, branchEdgeLog P k_r qA (z j)) (coreEdgeMeas hα i₀ qA) := Integrable.of_finite
  rw [integral_congr_ae (pseudoLLR_ae_branch hP α μ i₀ hkr qA), ← integral_map
    hmp.measurable.aemeasurable (hmp.map_eq ▸ (memLp_branchCoreLLR P hα μ i₀ hkr qA)
      |>.aestronglyMeasurable), hmp.map_eq]
  simp only [branchCoreLLR]; rw [integral_add (hints.comp_fst _)
    ((hst.1.integrable (by norm_num)).comp_snd _), integral_prod _ (hints.comp_fst _),
    integral_prod _ ((hst.1.integrable (by norm_num)).comp_snd _)]
  simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have ht j : (∫ z, branchEdgeLog P k_r qA (z j) ∂coreEdgeMeas hα i₀ qA) =
      ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k_r) := by
    rw [← integral_map (measurable_pi_apply j).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable,
      (measurePreserving_eval _ j).map_eq, integral_edgeNodeLaw]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [discreteKLDiv_eq_sum]; rfl
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_ne_sub_one i₀, hst.2.1]

/-- Exact conditional expectation of `pseudoLLR` under `psiCondMeasure`. -/
theorem integral_pseudoLLR_cond {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) {DA : ℝ}
    (hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) = DA)
    (hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) = DA) :
    ∫ ω, pseudoLLR P μ i₀ k₁ k₂ qA ω ∂(psiCondMeasure hP α μ i₀ k₁ k₂ qA) =
      ((n : ℝ) - 1) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8 := by
  have := isProbabilityMeasure_psiBranchMeasure hP hα μ i₀ k₁ k₂ k₁ qA
  have := isProbabilityMeasure_psiBranchMeasure hP hα μ i₀ k₁ k₂ k₂ qA
  have h1 := (memLp_pseudoLLR_branch hP hα μ i₀ (k₁ := k₁) (k₂ := k₂) (k_r := k₁)
    (.inl rfl) qA).integrable (by norm_num)
  have h2 := (memLp_pseudoLLR_branch hP hα μ i₀ (k₁ := k₁) (k₂ := k₂) (k_r := k₂)
    (.inr rfl) qA).integrable (by norm_num)
  have hsp : 0 < α k₁ + α k₂ := add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)
  rw [psiCondMeasure_eq_mixture hP hα μ i₀ hk qA, integral_add_measure
      (h1.smul_measure ENNReal.ofReal_ne_top) (h2.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    integral_pseudoLLR_branch hP hα μ i₀ (.inl rfl) qA,
    integral_pseudoLLR_branch hP hα μ i₀ (.inr rfl) qA, hEq₁, hEq₂,
    ENNReal.toReal_ofReal (div_nonneg (alpha_pos hα k₁).le hsp.le),
    ENNReal.toReal_ofReal (div_nonneg (alpha_pos hα k₂).le hsp.le)]
  simp only [smul_eq_mul]; rw [← add_mul, ← add_div, div_self hsp.ne', one_mul]

theorem integral_pseudoLLR_cond_le {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) {DA : ℝ}
    (hSupp₁ : ∀ k l, P k k₁ l = 0 → qA k l = 0)
    (hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) = DA)
    (hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) = DA) :
    ∫ ω, pseudoLLR P μ i₀ k₁ k₂ qA ω ∂(psiCondMeasure hP α μ i₀ k₁ k₂ qA) ≤
      (n : ℝ) * (DA + (n : ℝ)⁻¹ * (‖μ k₁ - μ k₂‖ ^ 2 / 8)) := by
  have hDA : 0 ≤ DA := hEq₁ ▸ Finset.sum_nonneg fun k _ ↦ mul_nonneg (alpha_pos hα k).le
    (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (edgeProb_nonneg hP k k₁)
      (sum_pmf_toReal _) (edgeProb_sum hP k k₁) fun l hl ↦ by simp [hSupp₁ k l hl])
  rw [integral_pseudoLLR_cond hP hα μ i₀ hk qA hEq₁ hEq₂, mul_add,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr i₀.pos.ne')]; linarith

theorem variance_pseudoLLR_branch_le {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ k_r : Fin K}
    (hkr : k_r = k₁ ∨ k_r = k₂) (qA : Fin K → PMF (Fin (L + 1))) {η₁ : ℝ} (hη₁ : 1 ≤ η₁)
    (hBound : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k_r l) :
    Var[pseudoLLR P μ i₀ k₁ k₂ qA; psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA] ≤
      ((n : ℝ) - 1) * (2 * η₁ ^ 4) * (∑ k : Fin K, α k *
        discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k_r)) + ‖μ k₁ - μ k₂‖ ^ 2 / 4 := by
  classical
  have := isProbabilityMeasure_psiBranchMeasure hP hα μ i₀ k₁ k₂ k_r qA
  have hmp := measurePreserving_extractCore hP hα μ i₀ hkr qA
  have hst := gaussianLR_mid_stats μ hkr; let gE := branchEdgeLog P k_r qA
  have hgE := memLp_edgeNodeLaw hα qA gE; have hη2 : 1 ≤ η₁ ^ 2 := by nlinarith
  have hvar : Var[gE; edgeNodeLaw hα qA] ≤
      (2 * η₁ ^ 4) * ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k_r) := by
    refine (variance_le_expectation_sq hgE.aestronglyMeasurable).trans ?_
    simp_rw [Pi.pow_apply, integral_edgeNodeLaw hα qA (fun p ↦ gE p ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_; rw [← Finset.mul_sum, mul_left_comm (2 * η₁ ^ 4)]
    refine mul_le_mul_of_nonneg_left ((discrete_log_sq_le_klDiv hη2 (fun _ ↦ ENNReal.toReal_nonneg)
      (edgeProb_nonneg hP k k_r) (sum_pmf_toReal _) (edgeProb_sum hP k k_r) (hBound k)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) two_pos.le)
        (discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg) (edgeProb_nonneg hP k k_r)
          (sum_pmf_toReal _) (edgeProb_sum hP k k_r) fun l hl ↦
            le_antisymm (by simpa [hl] using hBound k l) ENNReal.toReal_nonneg)))
      (alpha_pos hα k).le
  have hX : MemLp (fun z : { j : Fin n // j ≠ i₀ } → Fin K × Fin (L + 1) ↦ ∑ j, gE (z j)) 2
      (coreEdgeMeas hα i₀ qA) := (memLp_finsetSum Finset.univ fun j _ ↦
    hgE.comp_measurePreserving (measurePreserving_eval _ j)).ae_eq
      (Filter.Eventually.of_forall fun z ↦ by simp)
  rw [variance_congr (pseudoLLR_ae_branch hP α μ i₀ hkr qA),
    hmp.variance_fun_comp (memLp_branchCoreLLR P hα μ i₀ hkr qA).aemeasurable,
    show branchCoreLLR P μ i₀ k₁ k₂ k_r qA =
      fun c ↦ (∑ j, gE (c.1 j)) + midGaussLog μ k₁ k₂ k_r c.2 from rfl,
    variance_add_prod hX hst.1, show (fun z : { j : Fin n // j ≠ i₀ } →
      Fin K × Fin (L + 1) ↦ ∑ j, gE (z j)) = ∑ j, fun z ↦ gE (z j) by ext; simp,
    variance_sum_pi (fun _ ↦ hgE), hst.2.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    card_ne_sub_one i₀]
  nlinarith [mul_le_mul_of_nonneg_left hvar (show (0 : ℝ) ≤ (n : ℝ) - 1 by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr i₀.pos; linarith)]

/-- Conditional variance bound on `pseudoLLR` under `psiCondMeasure`. -/
theorem variance_pseudoLLR_cond_le {P : Fin K → Fin K → Fin (L + 1) → ℝ} (hP : IsValidEdgeProb P)
    {α : Fin K → ℝ} (hα : IsValidAlpha α) (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (qA : Fin K → PMF (Fin (L + 1))) {η₁ DA : ℝ} (hη₁ : 1 ≤ η₁)
    (hBound₁ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₁ l)
    (hBound₂ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₂ l)
    (hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) = DA)
    (hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) = DA) :
    Var[pseudoLLR P μ i₀ k₁ k₂ qA; psiCondMeasure hP α μ i₀ k₁ k₂ qA] ≤
      ((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 4 := by
  have := isProbabilityMeasure_psiCondMeasure hP hα μ i₀ hk qA
  let m := ((n : ℝ) - 1) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8
  let V := ((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 4
  let Lfn := pseudoLLR P μ i₀ k₁ k₂ qA
  have hsp : 0 < α k₁ + α k₂ := add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)
  have hbr {k_r : Fin K} (hkr : k_r = k₁ ∨ k_r = k₂)
      (hBd : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k_r l)
      (hEq : (∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k_r)) = DA) :
      Integrable (fun ω ↦ (Lfn ω - m) ^ 2) (ENNReal.ofReal (α k_r / (α k₁ + α k₂)) •
        psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA) ∧
      (∫ x, (Lfn x - m) ^ 2 ∂(psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA)) ≤ V := by
    have := isProbabilityMeasure_psiBranchMeasure hP hα μ i₀ k₁ k₂ k_r qA
    have hlp := memLp_pseudoLLR_branch hP hα μ i₀ hkr qA
    have hm : ∫ x, Lfn x ∂(psiBranchMeasure hP α μ i₀ k₁ k₂ k_r qA) = m :=
      (integral_pseudoLLR_branch hP hα μ i₀ hkr qA).trans (by rw [hEq])
    refine ⟨(hlp.sub (memLp_const m)).integrable_sq.smul_measure ENNReal.ofReal_ne_top, ?_⟩
    rw [← hm, ← variance_eq_integral hlp.aemeasurable]
    exact (variance_pseudoLLR_branch_le hP hα μ i₀ hkr qA hη₁ hBd).trans_eq (by rw [hEq])
  obtain ⟨hi₁, hv₁⟩ := hbr (.inl rfl) hBound₁ hEq₁
  obtain ⟨hi₂, hv₂⟩ := hbr (.inr rfl) hBound₂ hEq₂
  have hw₁ : 0 ≤ α k₁ / (α k₁ + α k₂) := div_nonneg (alpha_pos hα k₁).le hsp.le
  have hw₂ : 0 ≤ α k₂ / (α k₁ + α k₂) := div_nonneg (alpha_pos hα k₂).le hsp.le
  rw [variance_eq_integral (memLp_pseudoLLR_cond hP hα μ i₀ hk qA).aemeasurable,
    integral_pseudoLLR_cond hP hα μ i₀ hk qA hEq₁ hEq₂,
    psiCondMeasure_eq_mixture hP hα μ i₀ hk qA, integral_add_measure hi₁ hi₂,
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂]; simp only [smul_eq_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hv₁ hw₁)
    (mul_le_mul_of_nonneg_left hv₂ hw₂)).trans_eq
      (by rw [← add_mul, ← add_div, div_self hsp.ne', one_mul])

/-- Chebyshev upper-tail bound on `pseudoLLR` under `psiCondMeasure`. -/
theorem psiCondMeasure_pseudoLLR_ge_le {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) {η₁ DA t : ℝ} (hη₁ : 1 ≤ η₁) (ht : 0 < t)
    (hBound₁ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₁ l)
    (hBound₂ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₂ l)
    (hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) = DA)
    (hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) = DA) :
    psiCondMeasure (n := n) hP α μ i₀ k₁ k₂ qA
        { ω | ((n : ℝ) - 1) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8 + t ≤ pseudoLLR P μ i₀ k₁ k₂ qA ω } ≤
      ENNReal.ofReal ((((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 4) / t ^ 2) := by
  have := isProbabilityMeasure_psiCondMeasure hP hα μ i₀ hk qA
  refine (measure_mono fun ω hω ↦ ?_).trans ((meas_ge_le_variance_div_sq
    (memLp_pseudoLLR_cond hP hα μ i₀ hk qA) ht).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (variance_pseudoLLR_cond_le hP hα μ i₀ hk qA
        hη₁ hBound₁ hBound₂ hEq₁ hEq₂) (sq_nonneg t))))
  rw [Set.mem_ofPred_eq] at hω ⊢; rw [integral_pseudoLLR_cond hP hα μ i₀ hk qA hEq₁ hEq₂]
  exact le_trans (by linarith) (le_abs_self _)

/-- Chebyshev upper-tail bound on `perturbedEvent ∩ { pseudoLLR > ... }` under `psiMeasure`. -/
theorem psiMeasure_perturbedEvent_inter_pseudoLLR_gt_le {P : Fin K → Fin K → Fin (L + 1) → ℝ}
    (hP : IsValidEdgeProb P) {α : Fin K → ℝ} (hα : IsValidAlpha α)
    (μ : Fin K → EuclideanSpace ℝ (Fin d)) (i₀ : Fin n) {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂)
    (qA : Fin K → PMF (Fin (L + 1))) {η₁ DA t : ℝ} (hη₁ : 1 ≤ η₁) (ht : 0 < t)
    (hBound₁ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₁ l)
    (hBound₂ : ∀ k l, (qA k l).toReal ≤ η₁ ^ 2 * P k k₂ l)
    (hEq₁ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₁) = DA)
    (hEq₂ : ∑ k, α k * discreteKLDiv (fun l ↦ (qA k l).toReal) (P k k₂) = DA) :
    psiMeasure (n := n) hP α μ i₀ k₁ k₂ qA (perturbedEvent i₀ k₁ k₂ ∩
        { ω | ((n : ℝ) - 1) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 8 + t < pseudoLLR P μ i₀ k₁ k₂ qA ω }) ≤
      ENNReal.ofReal ((α k₁ + α k₂) *
        ((((n : ℝ) - 1) * (2 * η₁ ^ 4) * DA + ‖μ k₁ - μ k₂‖ ^ 2 / 4) / t ^ 2)) := by
  have hsp : 0 < α k₁ + α k₂ := add_pos (alpha_pos hα k₁) (alpha_pos hα k₂)
  refine (le_trans ?_ (mul_le_mul_right (psiCondMeasure_pseudoLLR_ge_le hP hα μ i₀ hk qA
    hη₁ ht hBound₁ hBound₂ hEq₁ hEq₂) _)).trans_eq (ENNReal.ofReal_mul hsp.le).symm
  rw [psiCondMeasure_def, ProbabilityTheory.cond_apply (measurableSet_perturbedEvent i₀ k₁ k₂),
    psiMeasure_perturbedEvent hP hα μ i₀ hk qA, ← mul_assoc,
    ENNReal.mul_inv_cancel (by simp [not_le, hsp]) ENNReal.ofReal_ne_top, one_mul]
  exact measure_mono (Set.inter_subset_inter_right _ fun _ (h : _ < _) ↦ h.le)

end Papers.arxiv_2501_11139
