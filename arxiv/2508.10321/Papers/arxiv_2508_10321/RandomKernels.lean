module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2508_10321.Defs

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.StrongLaw

/-!
# Mean Kernels, Indefinite Perturbations, and Empirical Sampling Stability

This module formalizes the mean-kernel positivity direction of Theorem 2 and all of
Subsection 2.1 of James Tian, *Random Operator-Valued Kernels and Moment Dilations*
(`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.IsRandomPDKernel.isPDKernel_meanKernel` (**Theorem 2**, forward
  direction): if `k ∈ rpd(Ω, X, H)`, then its expectation kernel `K(s, t) = 𝔼[k(·, s, t)]`
  belongs to `pd(X, H)`.
* `Papers.arxiv_2508_10321.isPDKernel_rankOne_fn`: rank-one operator kernels
  `(s, t) ↦ |u(s)⟩⟨u(t)|` are positive definite.
* `Papers.arxiv_2508_10321.exists_isRandomPDKernel_not_ae_isPDKernel` (Subsection 2.1):
  explicit mean-zero indefinite perturbation counterexample showing that `rpd(Ω, X, H)` is
  strictly larger than the class of almost-surely pathwise positive definite kernels.
* `Papers.arxiv_2508_10321.empiricalKernelFin`,
  `Papers.arxiv_2508_10321.isRandomPDKernel_empiricalKernelFin`, and
  `Papers.arxiv_2508_10321.meanKernel_empiricalKernelFin` (**Proposition 6**, finite-sample
  part): i.i.d. empirical averages `k̄_m` on `(Ω^m, ℙ^{⊗ m})` belong to `rpd(Ω^m, X, H)` and
  have expectation `K`.
* `Papers.arxiv_2508_10321.empiricalKernel`,
  `Papers.arxiv_2508_10321.isRandomPDKernel_empiricalKernel`,
  `Papers.arxiv_2508_10321.meanKernel_empiricalKernel`, and
  `Papers.arxiv_2508_10321.tendsto_inner_empiricalKernel_ae` (**Proposition 6**, asymptotic
  part): `k̄_m(·, s, t) → K(s, t)` almost surely as `m → ∞` in the weak operator topology.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal InnerProductSpace Topology

universe u v w

section MeanKernelAndRankOne

variable {Ω : Type w} [MeasurableSpace Ω]
variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_finsetSum_complex {P : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) P) :
    Integrable (fun ω ↦ ∑ i ∈ S, g i ω) P :=
  MeasureTheory.integrable_finsetSum S hg

private lemma integral_finsetSum_complex {P : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) P) :
    (∫ ω, ∑ i ∈ S, g i ω ∂P) = ∑ i ∈ S, ∫ ω, g i ω ∂P :=
  MeasureTheory.integral_finsetSum S hg

private lemma integral_comp_measurePreserving {α β G : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β} {φ : α → β}
    (hφ : MeasurePreserving φ μ ν) {g : β → G} (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (φ x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq] at hg ⊢
  exact (integral_map hφ.measurable.aemeasurable hg).symm

/-- **Theorem 2 (`thm:rpd`, forward direction)**: if `k ∈ rpd(Ω, X, H)`, then its mean kernel
`K(s, t) := 𝔼[k(·, s, t)]` belongs to `pd(X, H)`. -/
theorem IsRandomPDKernel.isPDKernel_meanKernel {P : Measure Ω} {k : Ω → X → X → (H →L[ℂ] H)}
    (hk : IsRandomPDKernel P k) :
    IsPDKernel (meanKernel P k) := by
  intro n s a
  have hint_ij (i j : Fin n) :
      Integrable (fun ω ↦ ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ) P :=
    (innerSL ℂ (a i)).integrable_comp ((hk.integrable (s i) (s j)).apply_continuousLinearMap (a j))
  have hterm (i j : Fin n) :
      ⟪a i, meanKernel P k (s i) (s j) (a j)⟫_ℂ =
        ∫ ω, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ ∂P := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ (a i)).comp (ContinuousLinearMap.apply ℂ H (a j))
    rw [meanKernel_apply]
    exact (L.integral_comp_comm (hk.integrable (s i) (s j))).symm
  simp_rw [hterm, ← integral_finsetSum_complex _ fun j _ ↦ hint_ij _ j]
  rw [← integral_finsetSum_complex _ fun i _ ↦
    integrable_finsetSum_complex _ fun j _ ↦ hint_ij i j]
  exact hk.expectation_nonneg n s a

/-- The mean kernel of a constant deterministic kernel `K` on a probability space equals `K`. -/
theorem meanKernel_const {P : Measure Ω} [IsProbabilityMeasure P]
    (K : X → X → (H →L[ℂ] H)) :
    meanKernel P (fun _ ↦ K) = K := by
  ext s t a
  rw [meanKernel_apply, integral_const, probReal_univ, one_smul]

/-- For any vector field `u : X → H`, the rank-one kernel `(s, t) ↦ |u(s)⟩⟨u(t)|` belongs to
`pd(X, H)`. -/
theorem isPDKernel_rankOne_fn (u : X → H) :
    IsPDKernel (fun s t ↦ rankOne ℂ (u s) (u t)) := by
  have heq : Matrix.of (fun s t ↦ rankOne ℂ (u s) (u t)) = RKHS.outerKernel ℂ u := by
    ext s t a
    simp [RKHS.outerKernel_apply]
  rw [isPDKernel_iff_matrixPosSemidef, heq]
  exact RKHS.posSemidef_outerKernel ℂ u

/-- **Subsection 2.1 counterexample (mean-zero indefinite perturbation)**: there exists a
probability space `(Ω, P)` and a random operator-valued kernel `k ∈ rpd(Ω, X, H)` that is not
pathwise positive definite almost surely (specifically, `k(true) = 2 I` and `k(false) = -I` under
the fair coin measure on `Bool`, whose mean kernel is `(1/2) I ∈ pd(Unit, ℂ)`). -/
theorem exists_isRandomPDKernel_not_ae_isPDKernel :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P)
      (k : Bool → Unit → Unit → (ℂ →L[ℂ] ℂ)),
      IsRandomPDKernel P k ∧ ¬ ∀ᵐ ω ∂P, IsPDKernel (k ω) := by
  let P : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let k : Bool → Unit → Unit → (ℂ →L[ℂ] ℂ) :=
    fun ω _ _ ↦ if ω then (2 : ℂ) • 1 else (-1 : ℂ) • 1
  have hP_singleton (ω : Bool) : P.real {ω} = (1 / 2 : ℝ) := by
    simp [P, Measure.real]
  refine ⟨P, hP_prob, k, ?_, ?_⟩
  · refine
      { stronglyMeasurable := fun _ _ ↦ StronglyMeasurable.of_discrete
        integrable := fun _ _ ↦ Integrable.of_finite
        expectation_nonneg := fun n s a ↦ ?_ }
    rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, k, ↓reduceIte, Bool.false_eq_true, smul_apply, neg_smul,
      neg_apply, one_def, id_apply, inner_smul_right, inner_neg_right, one_smul, hP_singleton,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hsum_sq :
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, a j⟫_ℂ) = ((‖∑ i : Fin n, a i‖ ^ 2 : ℝ) : ℂ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, ⟪a i, a j⟫_ℂ
        _ = ⟪∑ i : Fin n, a i, ∑ j : Fin n, a j⟫_ℂ := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sum]
        _ = ((‖∑ i : Fin n, a i‖ ^ 2 : ℝ) : ℂ) := by
            simp [inner_self_eq_norm_sq_to_K]
    have hring :
        (1 / 2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, (2 : ℂ) * ⟪a i, a j⟫_ℂ) +
          (1 / 2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, -⟪a i, a j⟫_ℂ) =
          (1 / 2 : ℂ) * (∑ i : Fin n, ∑ j : Fin n, ⟪a i, a j⟫_ℂ) := by
      simp only [← Finset.mul_sum, Finset.sum_neg_distrib]
      ring
    rw [hring, hsum_sq, ← Complex.ofReal_ofNat, ← Complex.ofReal_one, ← Complex.ofReal_div,
      ← Complex.ofReal_mul]
    exact Complex.nonneg_iff.2 ⟨mul_nonneg (by norm_num) (sq_nonneg _), rfl⟩
  · intro hae
    have hfalse_ne : P {false} ≠ 0 := by
      simp [P]
    have hfalse_pd : IsPDKernel (k false) := by
      by_contra hnot
      have hpos : 0 < P {ω : Bool | ¬ IsPDKernel (k ω)} :=
        lt_of_lt_of_le (pos_iff_ne_zero.2 hfalse_ne)
          (measure_mono (Set.singleton_subset_iff.2 hnot))
      exact (ne_of_gt hpos) (ae_iff.1 hae)
    have hneg := hfalse_pd 1 (fun _ ↦ ()) (fun _ ↦ (1 : ℂ))
    simp [k] at hneg
    norm_num at hneg

end MeanKernelAndRankOne

section EmpiricalAveraging

variable {Ω : Type w} [MeasurableSpace Ω]
variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Empirical kernel on the finite product space `Ω^m`** (Proposition 6, eq. (2.5)):
`k̄_m(ω_1, ..., ω_m, s, t) := (1 / m) ∑_{r=1}^m k(ω_r, s, t)`. -/
noncomputable def empiricalKernelFin (k : Ω → X → X → (H →L[ℂ] H)) (m : ℕ)
    (ω : Fin m → Ω) (s t : X) : H →L[ℂ] H :=
  ((m : ℂ)⁻¹) • ∑ r : Fin m, k (ω r) s t

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Evaluation lemma for `empiricalKernelFin`. -/
theorem empiricalKernelFin_apply (k : Ω → X → X → (H →L[ℂ] H)) (m : ℕ)
    (ω : Fin m → Ω) (s t : X) :
    empiricalKernelFin k m ω s t = ((m : ℂ)⁻¹) • ∑ r : Fin m, k (ω r) s t := by
  rfl

/-- **Proposition 6 (`prop:6`, finite-sample stability)**: if `k ∈ rpd(Ω, X, H)` on a probability
space `(Ω, P)`, then for every `m : ℕ`, the empirical average `k̄_m` belongs to
`rpd(Fin m → Ω, X, H)` under the product measure `P^{⊗ m}`. -/
theorem isRandomPDKernel_empiricalKernelFin {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → X → X → (H →L[ℂ] H)} (hk : IsRandomPDKernel P k) (m : ℕ) :
    IsRandomPDKernel (Measure.pi (fun _ : Fin m ↦ P)) (empiricalKernelFin k m) where
  stronglyMeasurable s t := by
    have hsum : StronglyMeasurable (fun ω : Fin m → Ω ↦ ∑ r : Fin m, k (ω r) s t) :=
      Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
        (hk.stronglyMeasurable s t).comp_measurable (measurable_pi_apply r)
    exact hsum.const_smul ((m : ℂ)⁻¹)
  integrable s t := by
    have hsum : Integrable (fun ω : Fin m → Ω ↦ ∑ r : Fin m, k (ω r) s t)
        (Measure.pi (fun _ : Fin m ↦ P)) :=
      MeasureTheory.integrable_finsetSum _ fun r _ ↦
        (measurePreserving_eval (fun _ : Fin m ↦ P) r).integrable_comp_of_integrable
          (hk.integrable s t)
    exact hsum.smul ((m : ℂ)⁻¹)
  expectation_nonneg n s a := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [empiricalKernelFin_apply]
    have hrew :
        (fun ω : Fin m → Ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          ⟪a i, empiricalKernelFin k m ω (s i) (s j) (a j)⟫_ℂ) =
        fun ω : Fin m → Ω ↦ ((m : ℂ)⁻¹) * ∑ r : Fin m,
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := by
      ext ω
      simp only [empiricalKernelFin_apply, smul_apply, sum_apply, inner_smul_right, inner_sum,
        Finset.mul_sum]
      calc
        ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ
          = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n,
              (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact Finset.sum_comm
        _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n,
              (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := Finset.sum_comm
    have hint_r (r : Fin m) :
        Integrable (fun ω : Fin m → Ω ↦
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ)
          (Measure.pi (fun _ : Fin m ↦ P)) := by
      refine integrable_finsetSum_complex _ fun i _ ↦
        integrable_finsetSum_complex _ fun j _ ↦ ?_
      have h1 : Integrable (fun ω₀ : Ω ↦ ⟪a i, k ω₀ (s i) (s j) (a j)⟫_ℂ) P :=
        (innerSL ℂ (a i)).integrable_comp
          ((hk.integrable (s i) (s j)).apply_continuousLinearMap (a j))
      exact (measurePreserving_eval (fun _ : Fin m ↦ P) r).integrable_comp_of_integrable h1
    rw [hrew, integral_const_mul, integral_finsetSum_complex _ fun r _ ↦ hint_r r]
    have hterm (r : Fin m) :
        (∫ ω : Fin m → Ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ
          ∂(Measure.pi (fun _ : Fin m ↦ P))) =
        ∫ ω₀ : Ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω₀ (s i) (s j) (a j)⟫_ℂ ∂P :=
      integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ P) r)
        (integrable_finsetSum_complex _ fun i _ ↦ integrable_finsetSum_complex _ fun j _ ↦
          (innerSL ℂ (a i)).integrable_comp
            ((hk.integrable (s i) (s j)).apply_continuousLinearMap (a j))).aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    exact hk.expectation_nonneg n s a

/-- **Proposition 6 (`prop:6`, unbiasedness)**: for every `m ≠ 0`, the expectation of `k̄_m` on
`(Fin m → Ω, P^{⊗ m})` equals the mean kernel `K = 𝔼[k]`. -/
theorem meanKernel_empiricalKernelFin {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → X → X → (H →L[ℂ] H)} (hk : IsRandomPDKernel P k) {m : ℕ} (hm : m ≠ 0) :
    meanKernel (Measure.pi (fun _ : Fin m ↦ P)) (empiricalKernelFin k m) = meanKernel P k := by
  ext s t a
  rw [meanKernel_apply, meanKernel_apply]
  have hint_r (r : Fin m) :
      Integrable (fun ω : Fin m → Ω ↦ k (ω r) s t) (Measure.pi (fun _ : Fin m ↦ P)) :=
    (measurePreserving_eval (fun _ : Fin m ↦ P) r).integrable_comp_of_integrable
      (hk.integrable s t)
  have hsum_int :
      (∫ ω : Fin m → Ω, empiricalKernelFin k m ω s t ∂(Measure.pi (fun _ : Fin m ↦ P))) =
        ((m : ℂ)⁻¹) • ∑ r : Fin m,
          ∫ ω : Fin m → Ω, k (ω r) s t ∂(Measure.pi (fun _ : Fin m ↦ P)) := by
    simp_rw [empiricalKernelFin_apply]
    rw [integral_smul, MeasureTheory.integral_finsetSum _ fun r _ ↦ hint_r r]
  have hterm (r : Fin m) :
      (∫ ω : Fin m → Ω, k (ω r) s t ∂(Measure.pi (fun _ : Fin m ↦ P))) =
        ∫ ω₀ : Ω, k ω₀ s t ∂P :=
    integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin m ↦ P) r)
      (hk.integrable s t).aestronglyMeasurable
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [hsum_int]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul (R := ℂ) m, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- **Sequential empirical kernel on `(ℕ → Ω, P^{⊗ ℕ})`**:
`k̄_m(ω, s, t) := (1 / m) ∑_{r=0}^{m-1} k(ω_r, s, t)`. -/
noncomputable def empiricalKernel (k : Ω → X → X → (H →L[ℂ] H)) (m : ℕ)
    (ω : ℕ → Ω) (s t : X) : H →L[ℂ] H :=
  ((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m, k (ω r) s t

omit [MeasurableSpace Ω] [CompleteSpace H] in
/-- Evaluation lemma for `empiricalKernel`. -/
theorem empiricalKernel_apply (k : Ω → X → X → (H →L[ℂ] H)) (m : ℕ)
    (ω : ℕ → Ω) (s t : X) :
    empiricalKernel k m ω s t = ((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m, k (ω r) s t := by
  rfl

/-- **Proposition 6 (`prop:6`, stability on `(ℕ → Ω, P^{⊗ ℕ})`)**: the sequential empirical average
`k̄_m` belongs to `rpd(ℕ → Ω, X, H)` under the infinite product measure `P^{⊗ ℕ}`. -/
theorem isRandomPDKernel_empiricalKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → X → X → (H →L[ℂ] H)} (hk : IsRandomPDKernel P k) (m : ℕ) :
    IsRandomPDKernel (Measure.infinitePi (fun _ : ℕ ↦ P)) (empiricalKernel k m) where
  stronglyMeasurable s t := by
    have hsum : StronglyMeasurable (fun ω : ℕ → Ω ↦ ∑ r ∈ Finset.range m, k (ω r) s t) :=
      Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
        (hk.stronglyMeasurable s t).comp_measurable (measurable_pi_apply r)
    exact hsum.const_smul ((m : ℂ)⁻¹)
  integrable s t := by
    have hsum : Integrable (fun ω : ℕ → Ω ↦ ∑ r ∈ Finset.range m, k (ω r) s t)
        (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
      MeasureTheory.integrable_finsetSum _ fun r _ ↦
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).integrable_comp_of_integrable
          (hk.integrable s t)
    exact hsum.smul ((m : ℂ)⁻¹)
  expectation_nonneg n s a := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [empiricalKernel_apply]
    have hrew :
        (fun ω : ℕ → Ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          ⟪a i, empiricalKernel k m ω (s i) (s j) (a j)⟫_ℂ) =
        fun ω : ℕ → Ω ↦ ((m : ℂ)⁻¹) * ∑ r ∈ Finset.range m,
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := by
      ext ω
      simp only [empiricalKernel_apply, smul_apply, sum_apply, inner_smul_right, inner_sum,
        Finset.mul_sum]
      calc
        ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.range m,
            (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ
          = ∑ i : Fin n, ∑ r ∈ Finset.range m, ∑ j : Fin n,
              (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              exact Finset.sum_comm
        _ = ∑ r ∈ Finset.range m, ∑ i : Fin n, ∑ j : Fin n,
              (m : ℂ)⁻¹ * ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ := Finset.sum_comm
    have hint_r (r : ℕ) :
        Integrable (fun ω : ℕ → Ω ↦
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ)
          (Measure.infinitePi (fun _ : ℕ ↦ P)) := by
      refine integrable_finsetSum_complex _ fun i _ ↦
        integrable_finsetSum_complex _ fun j _ ↦ ?_
      have h1 : Integrable (fun ω₀ : Ω ↦ ⟪a i, k ω₀ (s i) (s j) (a j)⟫_ℂ) P :=
        (innerSL ℂ (a i)).integrable_comp
          ((hk.integrable (s i) (s j)).apply_continuousLinearMap (a j))
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).integrable_comp_of_integrable h1
    rw [hrew, integral_const_mul, integral_finsetSum_complex _ fun r _ ↦ hint_r r]
    have hterm (r : ℕ) :
        (∫ ω : ℕ → Ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k (ω r) (s i) (s j) (a j)⟫_ℂ
          ∂(Measure.infinitePi (fun _ : ℕ ↦ P))) =
        ∫ ω₀ : Ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω₀ (s i) (s j) (a j)⟫_ℂ ∂P :=
      integral_comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r)
        (integrable_finsetSum_complex _ fun i _ ↦ integrable_finsetSum_complex _ fun j _ ↦
          (innerSL ℂ (a i)).integrable_comp
            ((hk.integrable (s i) (s j)).apply_continuousLinearMap (a j))).aestronglyMeasurable
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [← mul_assoc, inv_mul_cancel₀ hm_ne, one_mul]
    exact hk.expectation_nonneg n s a

/-- **Proposition 6 (`prop:6`, unbiasedness on `(ℕ → Ω, P^{⊗ ℕ})`)**: for every `m ≠ 0`,
`𝔼[k̄_m] = K`. -/
theorem meanKernel_empiricalKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → X → X → (H →L[ℂ] H)} (hk : IsRandomPDKernel P k) {m : ℕ} (hm : m ≠ 0) :
    meanKernel (Measure.infinitePi (fun _ : ℕ ↦ P)) (empiricalKernel k m) = meanKernel P k := by
  ext s t a
  rw [meanKernel_apply, meanKernel_apply]
  have hint_r (r : ℕ) :
      Integrable (fun ω : ℕ → Ω ↦ k (ω r) s t) (Measure.infinitePi (fun _ : ℕ ↦ P)) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).integrable_comp_of_integrable
      (hk.integrable s t)
  have hsum_int :
      (∫ ω : ℕ → Ω, empiricalKernel k m ω s t ∂(Measure.infinitePi (fun _ : ℕ ↦ P))) =
        ((m : ℂ)⁻¹) • ∑ r ∈ Finset.range m,
          ∫ ω : ℕ → Ω, k (ω r) s t ∂(Measure.infinitePi (fun _ : ℕ ↦ P)) := by
    simp_rw [empiricalKernel_apply]
    rw [integral_smul, MeasureTheory.integral_finsetSum _ fun r _ ↦ hint_r r]
  have hterm (r : ℕ) :
      (∫ ω : ℕ → Ω, k (ω r) s t ∂(Measure.infinitePi (fun _ : ℕ ↦ P))) =
        ∫ ω₀ : Ω, k ω₀ s t ∂P :=
    integral_comp_measurePreserving (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r)
      (hk.integrable s t).aestronglyMeasurable
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm
  rw [hsum_int]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul (R := ℂ) m, smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- **Proposition 6 (`prop:6`, strong law in the weak operator topology)**: on the infinite
product space `(ℕ → Ω, P^{⊗ ℕ})`, for all `s, t ∈ X` and `a, b ∈ H`,
`⟨a, k̄_m(·, s, t) b⟩ → ⟨a, K(s, t) b⟩` almost surely as `m → ∞`. -/
theorem tendsto_inner_empiricalKernel_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {k : Ω → X → X → (H →L[ℂ] H)} (hk : IsRandomPDKernel P k)
    (s t : X) (a b : H) :
    ∀ᵐ ω ∂(Measure.infinitePi (fun _ : ℕ ↦ P)),
      Tendsto (fun m : ℕ ↦ ⟪a, empiricalKernel k m ω s t b⟫_ℂ) atTop
        (𝓝 ⟪a, meanKernel P k s t b⟫_ℂ) := by
  classical
  let μ : Measure (ℕ → Ω) := Measure.infinitePi (fun _ : ℕ ↦ P)
  let f : Ω → ℂ := fun ω₀ ↦ ⟪a, k ω₀ s t b⟫_ℂ
  have hf_int : Integrable f P :=
    (innerSL ℂ a).integrable_comp ((hk.integrable s t).apply_continuousLinearMap b)
  let Yre : ℕ → (ℕ → Ω) → ℝ := fun r ω ↦ (f (ω r)).re
  let Yim : ℕ → (ℕ → Ω) → ℝ := fun r ω ↦ (f (ω r)).im
  have hfre_int : Integrable (fun ω₀ ↦ (f ω₀).re) P := Complex.reCLM.integrable_comp hf_int
  have hfim_int : Integrable (fun ω₀ ↦ (f ω₀).im) P := Complex.imCLM.integrable_comp hf_int
  have hYre_int : Integrable (Yre 0) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) 0).integrable_comp_of_integrable hfre_int
  have hYim_int : Integrable (Yim 0) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) 0).integrable_comp_of_integrable hfim_int
  have hcoord_ident (r : ℕ) :
      IdentDistrib (fun ω : ℕ → Ω ↦ ω r) (fun ω : ℕ → Ω ↦ ω 0) μ μ :=
    ⟨(measurable_pi_apply r).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).map_eq.trans
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) 0).map_eq.symm⟩
  have hYre_ident (r : ℕ) : IdentDistrib (Yre r) (Yre 0) μ μ := by
    change IdentDistrib ((fun ω₀ ↦ (f ω₀).re) ∘ (fun ω : ℕ → Ω ↦ ω r))
      ((fun ω₀ ↦ (f ω₀).re) ∘ (fun ω : ℕ → Ω ↦ ω 0)) μ μ
    exact (hcoord_ident r).comp_of_aemeasurable
      (by rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).map_eq]
          exact hfre_int.aemeasurable)
  have hYim_ident (r : ℕ) : IdentDistrib (Yim r) (Yim 0) μ μ := by
    change IdentDistrib ((fun ω₀ ↦ (f ω₀).im) ∘ (fun ω : ℕ → Ω ↦ ω r))
      ((fun ω₀ ↦ (f ω₀).im) ∘ (fun ω : ℕ → Ω ↦ ω 0)) μ μ
    exact (hcoord_ident r).comp_of_aemeasurable
      (by rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) r).map_eq]
          exact hfim_int.aemeasurable)
  have h_indep_coord : ∀ {i j : ℕ}, i ≠ j →
      (fun ω : ℕ → Ω ↦ ω i) ⟂ᵢ[μ] (fun ω : ℕ → Ω ↦ ω j) := by
    intro i j hij
    let S : Finset ℕ := {i, j}
    have hmp : MeasurePreserving S.restrict μ (Measure.pi (fun _ : S ↦ P)) :=
      ⟨Finset.measurable_restrict S, Measure.infinitePi_map_restrict (fun _ : ℕ ↦ P)⟩
    have hind_S : iIndepFun (fun idx : S ↦ fun y : S → Ω ↦ y idx)
        (Measure.pi (fun _ : S ↦ P)) :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    let iS : S := ⟨i, by simp [S]⟩
    let jS : S := ⟨j, by simp [S]⟩
    have hijS : iS ≠ jS := fun h ↦ hij (congrArg Subtype.val h)
    have hind_ij : (fun y : S → Ω ↦ y iS) ⟂ᵢ[Measure.pi (fun _ : S ↦ P)]
        (fun y : S → Ω ↦ y jS) :=
      hind_S.indepFun hijS
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hind_ij ⊢
    intro A B hA hB
    have h1 := hind_ij A B hA hB
    have hpreA : (fun ω : ℕ → Ω ↦ ω i) ⁻¹' A = S.restrict ⁻¹' ((fun y : S → Ω ↦ y iS) ⁻¹' A) := rfl
    have hpreB : (fun ω : ℕ → Ω ↦ ω j) ⁻¹' B = S.restrict ⁻¹' ((fun y : S → Ω ↦ y jS) ⁻¹' B) := rfl
    rw [hpreA, hpreB, ← Set.preimage_inter,
      hmp.measure_preimage (hA.preimage (measurable_pi_apply iS)).nullMeasurableSet,
      hmp.measure_preimage (hB.preimage (measurable_pi_apply jS)).nullMeasurableSet,
      hmp.measure_preimage
        ((hA.preimage (measurable_pi_apply iS)).inter
          (hB.preimage (measurable_pi_apply jS))).nullMeasurableSet]
    exact h1
  have hYre_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Yre) := by
    intro i j hij
    change ((fun ω₀ ↦ (f ω₀).re) ∘ (fun ω : ℕ → Ω ↦ ω i)) ⟂ᵢ[μ]
      ((fun ω₀ ↦ (f ω₀).re) ∘ (fun ω : ℕ → Ω ↦ ω j))
    refine (h_indep_coord hij).comp₀
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).aemeasurable
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).aemeasurable ?_ ?_
    · rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).map_eq]
      exact hfre_int.aemeasurable
    · rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).map_eq]
      exact hfre_int.aemeasurable
  have hYim_indep : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) Yim) := by
    intro i j hij
    change ((fun ω₀ ↦ (f ω₀).im) ∘ (fun ω : ℕ → Ω ↦ ω i)) ⟂ᵢ[μ]
      ((fun ω₀ ↦ (f ω₀).im) ∘ (fun ω : ℕ → Ω ↦ ω j))
    refine (h_indep_coord hij).comp₀
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).aemeasurable
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).aemeasurable ?_ ?_
    · rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) i).map_eq]
      exact hfim_int.aemeasurable
    · rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) j).map_eq]
      exact hfim_int.aemeasurable
  have hSLLN_re := strong_law_ae Yre hYre_int hYre_indep hYre_ident
  have hSLLN_im := strong_law_ae Yim hYim_int hYim_indep hYim_ident
  have hmean_eq : ⟪a, meanKernel P k s t b⟫_ℂ = ∫ ω, f (ω 0) ∂μ := by
    let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ a).comp (ContinuousLinearMap.apply ℂ H b)
    have hL : ⟪a, meanKernel P k s t b⟫_ℂ = L (meanKernel P k s t) := rfl
    rw [hL, meanKernel_apply, ← L.integral_comp_comm (hk.integrable s t)]
    exact (integral_comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) 0) hf_int.aestronglyMeasurable).symm
  have hf0_int : Integrable (fun ω : ℕ → Ω ↦ f (ω 0)) μ :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ P) 0).integrable_comp_of_integrable hf_int
  have hmean_re : μ[Yre 0] = (⟪a, meanKernel P k s t b⟫_ℂ).re := by
    rw [hmean_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hf0_int]
    rfl
  have hmean_im : μ[Yim 0] = (⟪a, meanKernel P k s t b⟫_ℂ).im := by
    rw [hmean_eq, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hf0_int]
    rfl
  filter_upwards [hSLLN_re, hSLLN_im] with ω hre him
  rw [hmean_re] at hre
  rw [hmean_im] at him
  have hre' : Tendsto (fun m : ℕ ↦ (⟪a, empiricalKernel k m ω s t b⟫_ℂ).re) atTop
      (𝓝 (⟪a, meanKernel P k s t b⟫_ℂ).re) := by
    refine hre.congr fun m ↦ ?_
    simp only [empiricalKernel_apply, smul_apply, sum_apply, inner_smul_right, inner_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum, smul_eq_mul, Yre, f]
  have him' : Tendsto (fun m : ℕ ↦ (⟪a, empiricalKernel k m ω s t b⟫_ℂ).im) atTop
      (𝓝 (⟪a, meanKernel P k s t b⟫_ℂ).im) := by
    refine him.congr fun m ↦ ?_
    simp only [empiricalKernel_apply, smul_apply, sum_apply, inner_smul_right, inner_sum,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum, smul_eq_mul, Yim, f]
  have hcomb := (Complex.continuous_ofReal.continuousAt.tendsto.comp hre').add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp him').mul_const Complex.I)
  rw [Complex.re_add_im] at hcomb
  exact hcomb.congr fun m ↦ Complex.re_add_im _

end EmpiricalAveraging

end Papers.arxiv_2508_10321
