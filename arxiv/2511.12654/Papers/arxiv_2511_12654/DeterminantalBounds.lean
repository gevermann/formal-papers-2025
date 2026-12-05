module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Offer Kopelevitch, "The Ginibre Ensemble
   Conditioned on an Overcrowding Event", arXiv:2511.12654, https://arxiv.org/abs/2511.12654.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.SpecialFunctions.StirlingGamma
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Determinantal Correlation Bounds and Kernel Maxima

This module formalizes the determinantal correlation expectations, asymptotic similarity of point
processes, expectation comparison bounds for determinantal processes with nearby kernels, and the
uniform maximum bound for the truncated kernel difference in Offer Kopelevitch's *The Ginibre
Ensemble Conditioned on an Overcrowding Event* (`arXiv:2511.12654`).

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main Definitions and Results

* `detKernelMatrix`, `detCorrelation`, `detSumExpectation`, `detSubsetExpectation`: finite-size
  determinantal kernel matrices, correlation functions, unnormalized `k`-tuple expectations, and
  `(N.descFactorial k)⁻¹ = (k! * Nat.choose N k)⁻¹`-normalized expectations over ordered distinct
  `k`-tuples.
* `AsymptoticallySimilar`: asymptotic equivalence of `k`-point factorial-moment expectations up
  to `o(c_N^k)`.
* `norm_prod_sub_prod_le`, `norm_det_sub_det_le`: telescoping product and Leibniz determinant
  perturbation bounds.
* `determinantal_sum_expectation_bound`, `determinantal_subset_expectation_bound`: expectation
  difference estimates for determinantal point processes with nearby kernels.
* `gKernelDiff`, `g_maximum`: uniform upper bound on the rescaled kernel difference function
  in the interior disk region.
-/

open scoped Asymptotics

namespace Papers.arxiv_2511_12654

public section

/-! ### Determinantal Correlation Expectations and Asymptotic Similarity -/

/-- The `k × k` Gram/kernel matrix `(K (x a) (x b))_{a, b}` associated with a kernel `K` and a
`k`-tuple `x : Fin k → S`. -/
def detKernelMatrix {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b ↦ K (x a) (x b)

/-- Unapplied definitional equation for `detKernelMatrix`. -/
theorem detKernelMatrix_def {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) :
    detKernelMatrix K x = Matrix.of fun a b ↦ K (x a) (x b) := by
  unfold detKernelMatrix
  rfl

/-- Entry evaluation of `detKernelMatrix`. -/
@[simp]
theorem detKernelMatrix_apply {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) (a b : Fin k) :
    detKernelMatrix K x a b = K (x a) (x b) := by
  unfold detKernelMatrix
  rfl

/-- The `k`-point determinantal correlation function `det (K (x a) (x b))_{a, b}`. -/
def detCorrelation {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) : ℂ :=
  (detKernelMatrix K x).det

/-- Unapplied definitional equation for `detCorrelation`. -/
theorem detCorrelation_def {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) :
    detCorrelation K x = (detKernelMatrix K x).det := by
  unfold detCorrelation
  rfl

/-- Evaluation of `detCorrelation` as a matrix determinant. -/
@[simp]
theorem detCorrelation_eq_det {S : Type*} (K : S → S → ℂ) {k : ℕ} (x : Fin k → S) :
    detCorrelation K x = (detKernelMatrix K x).det := by
  unfold detCorrelation
  rfl

/-- The `k`-point ordered-tuple expectation `∫ x, f x * det (K (x a) (x b)) dμ^⊗k` of a
determinantal point process with kernel `K` and background measure `μ`. -/
noncomputable def detSumExpectation {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (K : S → S → ℂ) {k : ℕ} (f : (Fin k → S) → ℂ) : ℂ :=
  ∫ x : Fin k → S, f x * detCorrelation K x ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ μ)

/-- Definitional expansion of `detSumExpectation`. -/
theorem detSumExpectation_def {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (K : S → S → ℂ) {k : ℕ} (f : (Fin k → S) → ℂ) :
    detSumExpectation μ K f =
      ∫ x : Fin k → S, f x * detCorrelation K x ∂(MeasureTheory.Measure.pi fun _ : Fin k ↦ μ) := by
  unfold detSumExpectation
  rfl

/-- The normalized expectation `(N.descFactorial k)⁻¹ * detSumExpectation μ K f`
(`= (k! * Nat.choose N k)⁻¹ * detSumExpectation μ K f`) over ordered distinct `k`-tuples for a
determinantal point process conditioned or known to have `N` points. -/
noncomputable def detSubsetExpectation {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (K : S → S → ℂ) (N : ℕ) {k : ℕ} (f : (Fin k → S) → ℂ) : ℂ :=
  Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ * detSumExpectation μ K f

/-- Definitional expansion of `detSubsetExpectation` as the `(N.descFactorial k)⁻¹`
(`= (k! * Nat.choose N k)⁻¹`) normalization of `detSumExpectation` over ordered distinct
`k`-tuples. -/
theorem detSubsetExpectation_def {S : Type*} [MeasurableSpace S]
    (μ : MeasureTheory.Measure S) (K : S → S → ℂ) (N : ℕ) {k : ℕ} (f : (Fin k → S) → ℂ) :
    detSubsetExpectation μ K N f =
      Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹ * detSumExpectation μ K f := by
  unfold detSubsetExpectation
  rfl

/-- Two sequences of point processes with `k`-point sum expectations `E_A N` and `E_B N` are
asymptotically similar at intensity scale `c N` if for every `k : ℕ` and every bounded Lipschitz
compactly supported test function `f : (Fin k → ℂ) → ℂ`,
`E_A N f - E_B N f = o((c N)^k)` as `N → ∞`. -/
def AsymptoticallySimilar (E_A E_B : ℕ → ∀ {k : ℕ}, ((Fin k → ℂ) → ℂ) → ℂ)
    (c : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (f : (Fin k → ℂ) → ℂ),
    (∃ M, ∀ x, ‖f x‖ ≤ M) →
    (∃ L : NNReal, LipschitzWith L f) →
    HasCompactSupport f →
    (fun N ↦ E_A N f - E_B N f) =o[Filter.atTop] fun N ↦ (c N) ^ k

/-- Characterization of `AsymptoticallySimilar`. -/
theorem asymptoticallySimilar_iff (E_A E_B : ℕ → ∀ {k : ℕ}, ((Fin k → ℂ) → ℂ) → ℂ)
    (c : ℕ → ℝ) :
    AsymptoticallySimilar E_A E_B c ↔
      ∀ (k : ℕ) (f : (Fin k → ℂ) → ℂ),
        (∃ M, ∀ x, ‖f x‖ ≤ M) →
        (∃ L : NNReal, LipschitzWith L f) →
        HasCompactSupport f →
        (fun N ↦ E_A N f - E_B N f) =o[Filter.atTop] fun N ↦ (c N) ^ k := by
  unfold AsymptoticallySimilar
  rfl

/-! ### Determinantal Process Expectation Bounds -/

/-- Telescoping bound on the difference of two `k`-fold complex products whose factors are
bounded in norm by `A` and differ in norm by at most `B`. -/
theorem norm_prod_sub_prod_le : ∀ {k : ℕ} {u v : Fin k → ℂ} {A B : ℝ},
    0 ≤ A → 0 ≤ B → (∀ i : Fin k, ‖u i‖ ≤ A ∧ ‖v i‖ ≤ A ∧ ‖u i - v i‖ ≤ B) →
    ‖∏ i : Fin k, u i - ∏ i : Fin k, v i‖ ≤ (k : ℝ) * A ^ (k - 1) * B
  | 0, _, _, _, _, _, _, _ => by simp
  | k + 1, u, v, A, B, hA, hB, huv => by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    have h_decomp : u 0 * (∏ i : Fin k, u i.succ) - v 0 * (∏ i : Fin k, v i.succ) =
        (u 0 - v 0) * (∏ i : Fin k, u i.succ) +
          v 0 * (∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ) := by ring
    rw [h_decomp]
    have h_pu : ‖∏ i : Fin k, u i.succ‖ ≤ A ^ k := by
      rw [norm_prod]
      calc ∏ i : Fin k, ‖u i.succ‖ ≤ ∏ _ : Fin k, A := by
            gcongr with i _
            exact (huv i.succ).1
        _ = A ^ k := by simp
    have h_ih := norm_prod_sub_prod_le (u := fun i : Fin k ↦ u i.succ)
      (v := fun i : Fin k ↦ v i.succ) hA hB (fun i ↦ huv i.succ)
    have h_scale : ‖v 0‖ * ‖∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ‖ ≤
        (k : ℝ) * A ^ k * B := by
      calc ‖v 0‖ * ‖∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ‖
          ≤ A * ((k : ℝ) * A ^ (k - 1) * B) :=
            mul_le_mul (huv 0).2.1 h_ih (norm_nonneg _) hA
        _ = (k : ℝ) * A ^ k * B := by
            rcases k with _ | k
            · simp
            · simp only [Nat.add_sub_cancel]
              rw [pow_succ']
              ring
    calc ‖(u 0 - v 0) * (∏ i : Fin k, u i.succ) +
            v 0 * (∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ)‖
        ≤ ‖(u 0 - v 0) * (∏ i : Fin k, u i.succ)‖ +
            ‖v 0 * (∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ)‖ := norm_add_le _ _
      _ = ‖u 0 - v 0‖ * ‖∏ i : Fin k, u i.succ‖ +
            ‖v 0‖ * ‖∏ i : Fin k, u i.succ - ∏ i : Fin k, v i.succ‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ B * A ^ k + (k : ℝ) * A ^ k * B :=
          add_le_add (mul_le_mul (huv 0).2.2 h_pu (norm_nonneg _) hB) h_scale
      _ = ((k + 1 : ℕ) : ℝ) * A ^ (k + 1 - 1) * B := by
          simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
          ring

/-- Leibniz-expansion perturbation bound for the difference of determinants of two `k × k`
complex matrices whose entries have norm `≤ A` and pairwise difference norm `≤ B`. -/
theorem norm_det_sub_det_le {k : ℕ} {M₁ M₂ : Matrix (Fin k) (Fin k) ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hM : ∀ a b : Fin k, ‖M₁ a b‖ ≤ A ∧ ‖M₂ a b‖ ≤ A ∧ ‖M₁ a b - M₂ a b‖ ≤ B) :
    ‖M₁.det - M₂.det‖ ≤ (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  have h_term : ∀ σ : Equiv.Perm (Fin k),
      ‖(Equiv.Perm.sign σ) • (∏ i : Fin k, M₁ (σ i) i) -
        (Equiv.Perm.sign σ) • (∏ i : Fin k, M₂ (σ i) i)‖ ≤
        (k : ℝ) * A ^ (k - 1) * B := by
    intro σ
    rw [← smul_sub]
    have h_sign : ‖(Equiv.Perm.sign σ) • (∏ i : Fin k, M₁ (σ i) i - ∏ i : Fin k, M₂ (σ i) i)‖ =
        ‖∏ i : Fin k, M₁ (σ i) i - ∏ i : Fin k, M₂ (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, norm_sub_rev]
    rw [h_sign]
    exact norm_prod_sub_prod_le hA hB (fun i ↦ hM (σ i) i)
  calc ‖∑ σ : Equiv.Perm (Fin k),
          ((Equiv.Perm.sign σ) • (∏ i : Fin k, M₁ (σ i) i) -
            (Equiv.Perm.sign σ) • (∏ i : Fin k, M₂ (σ i) i))‖
      ≤ ∑ _ : Equiv.Perm (Fin k), (k : ℝ) * A ^ (k - 1) * B :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ h_term σ)
    _ = (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B := by
        simp [Fintype.card_perm, mul_assoc]

private lemma norm_det_le_of_entry_le {k : ℕ} {M : Matrix (Fin k) (Fin k) ℂ} {A : ℝ}
    (hM : ∀ a b : Fin k, ‖M a b‖ ≤ A) :
    ‖M.det‖ ≤ (k.factorial : ℝ) * A ^ k := by
  rw [Matrix.det_apply]
  have h_term : ∀ σ : Equiv.Perm (Fin k),
      ‖(Equiv.Perm.sign σ) • (∏ i : Fin k, M (σ i) i)‖ ≤ A ^ k := by
    intro σ
    have h_sign : ‖(Equiv.Perm.sign σ) • (∏ i : Fin k, M (σ i) i)‖ =
        ‖∏ i : Fin k, M (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h_sign, norm_prod]
    calc ∏ i : Fin k, ‖M (σ i) i‖ ≤ ∏ _ : Fin k, A := by
          gcongr with i _
          exact hM (σ i) i
      _ = A ^ k := by simp
  calc ‖∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ) • (∏ i : Fin k, M (σ i) i)‖
      ≤ ∑ _ : Equiv.Perm (Fin k), A ^ k :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ h_term σ)
    _ = (k.factorial : ℝ) * A ^ k := by simp [Fintype.card_perm]

private lemma measurable_detCorrelation {k : ℕ} {K : ℂ → ℂ → ℂ}
    (hK : Measurable (Function.uncurry K)) :
    Measurable (detCorrelation K (k := k)) := by
  have h_eq : detCorrelation K (k := k) = fun x : Fin k → ℂ ↦
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ) • ∏ i : Fin k, K (x (σ i)) (x i) := by
    funext x
    rw [detCorrelation_def, Matrix.det_apply]
    rfl
  rw [h_eq]
  refine Finset.measurable_sum _ fun σ _ ↦ Measurable.const_smul ?_ _
  refine Finset.measurable_prod _ fun i _ ↦ ?_
  have h_pair : Measurable fun x : Fin k → ℂ ↦ (x (σ i), x i) :=
    (measurable_pi_apply (σ i)).prodMk (measurable_pi_apply i)
  exact hK.comp h_pair

private lemma integrable_mul_detCorrelation {k : ℕ} {S : Set ℂ} (hS : MeasurableSet S)
    (hS_fin : MeasureTheory.volume S < ⊤) {K : ℂ → ℂ → ℂ}
    (hK_meas : Measurable (Function.uncurry K)) {f : (Fin k → ℂ) → ℂ}
    (hf_meas : Measurable f) (hf_supp : ∀ x, (∃ i, x i ∉ S) → f x = 0)
    {M_f A : ℝ} (hMf : 0 ≤ M_f) (hf_bound : ∀ x, ‖f x‖ ≤ M_f)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K x y‖ ≤ A) :
    MeasureTheory.Integrable (fun x : Fin k → ℂ ↦ f x * detCorrelation K x)
      (MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume) := by
  set μ : MeasureTheory.Measure (Fin k → ℂ) :=
    MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume
  set E : Set (Fin k → ℂ) := Set.pi Set.univ fun _ : Fin k ↦ S
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ hS
  have hE_fin : μ E < ⊤ := by
    have h_vol : μ E = (MeasureTheory.volume S) ^ k := by
      simp [μ, E, MeasureTheory.Measure.pi_pi]
    exact h_vol ▸ ENNReal.pow_lt_top hS_fin
  have hg_meas : Measurable (fun x : Fin k → ℂ ↦ f x * detCorrelation K x) :=
    hf_meas.mul (measurable_detCorrelation hK_meas)
  have h_bound_on : ∀ x ∈ E, ‖f x * detCorrelation K x‖ ≤ M_f * ((k.factorial : ℝ) * A ^ k) := by
    intro x hx
    rw [norm_mul]
    have h_det : ‖detCorrelation K x‖ ≤ (k.factorial : ℝ) * A ^ k := by
      rw [detCorrelation_def]
      refine norm_det_le_of_entry_le fun a b ↦ ?_
      exact hK (x a) (hx a trivial) (x b) (hx b trivial)
    exact mul_le_mul (hf_bound x) h_det (norm_nonneg _) hMf
  have h_on : MeasureTheory.IntegrableOn (fun x : Fin k → ℂ ↦ f x * detCorrelation K x) E μ := by
    refine (MeasureTheory.integrableOn_const
      (C := M_f * ((k.factorial : ℝ) * A ^ k)) hE_fin.ne).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hE_meas] with x hx
    exact h_bound_on x hx
  have h_ind := h_on.integrable_indicator hE_meas
  have h_eq : E.indicator (fun x : Fin k → ℂ ↦ f x * detCorrelation K x) =
      fun x : Fin k → ℂ ↦ f x * detCorrelation K x := by
    funext x
    by_cases hx : x ∈ E
    · simp [hx]
    · simp only [Set.indicator_of_notMem hx]
      have hx' : ∃ i, x i ∉ S := by
        by_contra h_all
        push Not at h_all
        exact hx fun i _ ↦ h_all i
      simp [hf_supp x hx']
  rwa [h_eq] at h_ind

/-- Expectation comparison bound for two determinantal point processes on `ℂ` with kernels
`K₁, K₂` bounded by `A` and differing by at most `B` on `S × S`, tested against a measurable
function `f` supported in `S^k` and bounded by `M_f`. -/
theorem determinantal_sum_expectation_bound {k : ℕ} {S : Set ℂ} (hS : MeasurableSet S)
    (hS_fin : MeasureTheory.volume S < ⊤) {K₁ K₂ : ℂ → ℂ → ℂ}
    (hK₁_meas : Measurable (Function.uncurry K₁))
    (hK₂_meas : Measurable (Function.uncurry K₂))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_supp : ∀ x, (∃ i, x i ∉ S) → f x = 0)
    {M_f A B : ℝ} (hMf : 0 ≤ M_f) (hf_bound : ∀ x, ‖f x‖ ≤ M_f)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K₁ x y‖ ≤ A ∧ ‖K₂ x y‖ ≤ A ∧ ‖K₁ x y - K₂ x y‖ ≤ B) :
    ‖detSumExpectation MeasureTheory.volume K₁ f -
      detSumExpectation MeasureTheory.volume K₂ f‖ ≤
      (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B *
        (MeasureTheory.volume.real S) ^ k * M_f := by
  set μ : MeasureTheory.Measure (Fin k → ℂ) :=
    MeasureTheory.Measure.pi fun _ : Fin k ↦ MeasureTheory.volume
  set E : Set (Fin k → ℂ) := Set.pi Set.univ fun _ : Fin k ↦ S
  have hE_meas : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ hS
  have hE_vol : μ E = (MeasureTheory.volume S) ^ k := by
    simp [μ, E, MeasureTheory.Measure.pi_pi]
  have hE_fin : μ E < ⊤ := hE_vol ▸ ENNReal.pow_lt_top hS_fin
  have h_int₁ := integrable_mul_detCorrelation hS hS_fin hK₁_meas hf_meas hf_supp hMf hf_bound
    fun x hx y hy ↦ (hK x hx y hy).1
  have h_int₂ := integrable_mul_detCorrelation hS hS_fin hK₂_meas hf_meas hf_supp hMf hf_bound
    fun x hx y hy ↦ (hK x hx y hy).2.1
  rw [detSumExpectation_def, detSumExpectation_def, ← MeasureTheory.integral_sub h_int₁ h_int₂]
  have h_compl : ∀ x ∈ Eᶜ,
      f x * detCorrelation K₁ x - f x * detCorrelation K₂ x = 0 := by
    intro x hx
    have hx' : ∃ i, x i ∉ S := by
      by_contra h_all
      push Not at h_all
      exact hx fun i _ ↦ h_all i
    simp [hf_supp x hx']
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h_compl]
  have h_const_bound : ∀ x ∈ E,
      ‖f x * detCorrelation K₁ x - f x * detCorrelation K₂ x‖ ≤
        M_f * ((k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B) := by
    intro x hx
    rw [← mul_sub, norm_mul]
    have h_det_diff : ‖detCorrelation K₁ x - detCorrelation K₂ x‖ ≤
        (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B := by
      rw [detCorrelation_def, detCorrelation_def]
      refine norm_det_sub_det_le hA hB fun a b ↦ ?_
      exact hK (x a) (hx a trivial) (x b) (hx b trivial)
    exact mul_le_mul (hf_bound x) h_det_diff (norm_nonneg _) hMf
  have h_int_bound := MeasureTheory.norm_setIntegral_le_of_norm_le_const hE_fin h_const_bound
  have hE_real : μ.real E = (MeasureTheory.volume.real S) ^ k := by
    simp [MeasureTheory.Measure.real, hE_vol, ENNReal.toReal_pow]
  calc ‖∫ x in E, (f x * detCorrelation K₁ x - f x * detCorrelation K₂ x) ∂μ‖
      ≤ M_f * ((k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B) * μ.real E := h_int_bound
    _ = (k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B *
          (MeasureTheory.volume.real S) ^ k * M_f := by
        rw [hE_real]
        ring

private lemma pow_div_pow_le_choose {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    ((N : ℝ) / (k : ℝ)) ^ k ≤ (Nat.choose N k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_desc : (N.descFactorial k : ℝ) = (k.factorial : ℝ) * (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k
  have h_prod_N : (N.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h_prod_k : (k.factorial : ℝ) = ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) := by
    rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have h_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h_factor : ∀ i ∈ Finset.range k,
      (N : ℝ) / (k : ℝ) ≤ ((N - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hki_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hk_pos hki_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have h_ik : (i : ℝ) * (k : ℝ) ≤ (i : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkN) (Nat.cast_nonneg i)
    linarith
  have h_ind : ∀ m ≤ k, ((N : ℝ) / (k : ℝ)) ^ m ≤
      ∏ i ∈ Finset.range m, (((N - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul (ih (by omega)) (h_factor m (Finset.mem_range.mpr (by omega)))
        (by positivity) (by positivity)
  have h_prod_le : ((N : ℝ) / (k : ℝ)) ^ k ≤
      (∏ i ∈ Finset.range k, ((N - i : ℕ) : ℝ)) /
        (∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    exact h_ind k le_rfl
  rw [← h_prod_N, ← h_prod_k, h_desc, mul_div_cancel_left₀ _ h_fac_pos.ne'] at h_prod_le
  exact h_prod_le

/-- Normalized ordered distinct `k`-tuple expectation comparison bound for two `N`-point
determinantal point processes on `ℂ` with kernels `K₁, K₂` bounded by `A` and differing by at
most `B` on `S × S`. -/
theorem determinantal_subset_expectation_bound {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N)
    {S : Set ℂ} (hS : MeasurableSet S) (hS_fin : MeasureTheory.volume S < ⊤)
    {K₁ K₂ : ℂ → ℂ → ℂ} (hK₁_meas : Measurable (Function.uncurry K₁))
    (hK₂_meas : Measurable (Function.uncurry K₂))
    {f : (Fin k → ℂ) → ℂ} (hf_meas : Measurable f)
    (hf_supp : ∀ x, (∃ i, x i ∉ S) → f x = 0)
    {M_f A B : ℝ} (hMf : 0 ≤ M_f) (hf_bound : ∀ x, ‖f x‖ ≤ M_f)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ x ∈ S, ∀ y ∈ S, ‖K₁ x y‖ ≤ A ∧ ‖K₂ x y‖ ≤ A ∧ ‖K₁ x y - K₂ x y‖ ≤ B) :
    ‖detSubsetExpectation MeasureTheory.volume K₁ N f -
      detSubsetExpectation MeasureTheory.volume K₂ N f‖ ≤
      ((k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f) * A ^ (k - 1) * B /
        (N : ℝ) ^ k := by
  rw [detSubsetExpectation_def, detSubsetExpectation_def, ← mul_sub, norm_mul]
  have h_desc_nonneg : (0 : ℝ) ≤ (Nat.descFactorial N k : ℝ) := Nat.cast_nonneg _
  have h_norm_inv : ‖Complex.ofReal (Nat.descFactorial N k : ℝ)⁻¹‖ =
      (Nat.descFactorial N k : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr h_desc_nonneg)]
  rw [h_norm_inv]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_pow_pos : (0 : ℝ) < ((N : ℝ) / (k : ℝ)) ^ k := by positivity
  have h_desc_eq : (Nat.descFactorial N k : ℝ) = (k.factorial : ℝ) * (Nat.choose N k : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose N k
  have h_fac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h_inv_choose_le : (Nat.choose N k : ℝ)⁻¹ ≤ (k : ℝ) ^ k / (N : ℝ) ^ k := by
    calc (Nat.choose N k : ℝ)⁻¹ ≤ (((N : ℝ) / (k : ℝ)) ^ k)⁻¹ :=
          inv_anti₀ h_pow_pos (pow_div_pow_le_choose hk1 hkN)
      _ = (k : ℝ) ^ k / (N : ℝ) ^ k := by
          rw [div_pow, inv_div]
  have h_inv_le : (Nat.descFactorial N k : ℝ)⁻¹ ≤
      (k.factorial : ℝ)⁻¹ * ((k : ℝ) ^ k / (N : ℝ) ^ k) := by
    rw [h_desc_eq, mul_inv]
    exact mul_le_mul_of_nonneg_left h_inv_choose_le (inv_nonneg.mpr h_fac_pos.le)
  have h_sum := determinantal_sum_expectation_bound hS hS_fin hK₁_meas hK₂_meas hf_meas hf_supp
    hMf hf_bound hA hB hK
  calc (Nat.descFactorial N k : ℝ)⁻¹ *
        ‖detSumExpectation MeasureTheory.volume K₁ f -
          detSumExpectation MeasureTheory.volume K₂ f‖
      ≤ ((k.factorial : ℝ)⁻¹ * ((k : ℝ) ^ k / (N : ℝ) ^ k)) *
          ((k.factorial : ℝ) * (k : ℝ) * A ^ (k - 1) * B *
            (MeasureTheory.volume.real S) ^ k * M_f) :=
        mul_le_mul h_inv_le h_sum (norm_nonneg _) (by positivity)
    _ = ((k.factorial : ℝ)⁻¹ * (k.factorial : ℝ)) *
          (((k : ℝ) ^ k * (k : ℝ) * (MeasureTheory.volume.real S) ^ k * M_f) *
            A ^ (k - 1) * B / (N : ℝ) ^ k) := by
        ring
    _ = ((k : ℝ) ^ (k + 1) * (MeasureTheory.volume.real S) ^ k * M_f) * A ^ (k - 1) * B /
          (N : ℝ) ^ k := by
        rw [inv_mul_cancel₀ h_fac_pos.ne', one_mul, pow_succ]

/-! ### Maximum Bound for the Interior Truncated Kernel Difference -/

/-- The scaled truncated-kernel difference function `g(s, t)` on `(0, ∞)²` appearing in the
interior-disk kernel comparison (`GinibreOvercrowdingRMTA2.tex`, Section 4). -/
noncomputable def gKernelDiff (N l_k n_k : ℕ) (s t : ℝ) : ℝ :=
  (s * t) ^ (((l_k : ℝ) - (n_k : ℝ)) / 2) * Real.exp (-(N : ℝ) / 2 * (s + t)) *
    ((Real.Gamma ((l_k : ℝ) - (n_k : ℝ) + 1))⁻¹ -
      (N : ℝ) ^ n_k * (s * t) ^ ((n_k : ℝ) / 2) / Real.Gamma ((l_k : ℝ) + 1))

/-- Unapplied definitional equation for `gKernelDiff`. -/
theorem gKernelDiff_def (N l_k n_k : ℕ) :
    gKernelDiff N l_k n_k = fun s t ↦
      (s * t) ^ (((l_k : ℝ) - (n_k : ℝ)) / 2) * Real.exp (-(N : ℝ) / 2 * (s + t)) *
        ((Real.Gamma ((l_k : ℝ) - (n_k : ℝ) + 1))⁻¹ -
          (N : ℝ) ^ n_k * (s * t) ^ ((n_k : ℝ) / 2) / Real.Gamma ((l_k : ℝ) + 1)) := by
  unfold gKernelDiff
  rfl

/-- Evaluation formula for `gKernelDiff`. -/
@[simp]
theorem gKernelDiff_apply (N l_k n_k : ℕ) (s t : ℝ) :
    gKernelDiff N l_k n_k s t =
      (s * t) ^ (((l_k : ℝ) - (n_k : ℝ)) / 2) * Real.exp (-(N : ℝ) / 2 * (s + t)) *
        ((Real.Gamma ((l_k : ℝ) - (n_k : ℝ) + 1))⁻¹ -
          (N : ℝ) ^ n_k * (s * t) ^ ((n_k : ℝ) / 2) / Real.Gamma ((l_k : ℝ) + 1)) := by
  unfold gKernelDiff
  rfl

private noncomputable def g1d (m n : ℕ) (x : ℝ) : ℝ :=
  x ^ m * Real.exp (-x) * (((m.factorial : ℝ))⁻¹ - x ^ n / ((m + n).factorial : ℝ))

private noncomputable def fallingRatio (m n : ℕ) : ℝ :=
  ((m + n).factorial : ℝ) / (m.factorial : ℝ)

private lemma fallingRatio_eq_prod (m : ℕ) : ∀ n : ℕ,
    fallingRatio m n = ∏ i ∈ Finset.range n, ((m + 1 + i : ℕ) : ℝ)
  | 0 => by
    unfold fallingRatio
    simp [(Nat.factorial_pos m).ne']
  | n + 1 => by
    rw [Finset.prod_range_succ, ← fallingRatio_eq_prod m n]
    unfold fallingRatio
    have h_add : m + (n + 1) = (m + n) + 1 := by omega
    rw [h_add, Nat.factorial_succ, Nat.cast_mul]
    have h_cast : ((m + n + 1 : ℕ) : ℝ) = ((m + 1 + n : ℕ) : ℝ) := by
      congr 1
      omega
    rw [h_cast, div_mul_eq_mul_div, mul_comm (((m + 1 + n : ℕ) : ℝ))]

private lemma pow_lt_fallingRatio {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (m : ℝ) ^ n < fallingRatio m n := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h_ind : ∀ k : ℕ, 1 ≤ k → (m : ℝ) ^ k < fallingRatio m k := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _
      rw [pow_succ, fallingRatio_eq_prod, Finset.prod_range_succ, ← fallingRatio_eq_prod]
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · simp only [pow_zero, one_mul, Nat.add_zero]
        unfold fallingRatio
        rw [Nat.add_zero, div_self hm_ne, one_mul, Nat.cast_add, Nat.cast_one]
        linarith
      · have h_lt : (m : ℝ) < ((m + 1 + k : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
        exact mul_lt_mul' (ih hk1).le h_lt hm_pos.le
          (lt_trans (pow_pos hm_pos _) (ih hk1))
  exact h_ind n hn

private lemma fallingRatio_le_add_pow (m n : ℕ) :
    fallingRatio m n ≤ ((m + n : ℕ) : ℝ) ^ n := by
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h_ind : ∀ k ≤ n, fallingRatio m k ≤ ((m + n : ℕ) : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro _
      unfold fallingRatio
      simp [div_self hm_ne]
    | succ k ih =>
      intro hk
      rw [pow_succ, fallingRatio_eq_prod, Finset.prod_range_succ, ← fallingRatio_eq_prod]
      have h_le : ((m + 1 + k : ℕ) : ℝ) ≤ ((m + n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      exact mul_le_mul (ih (by omega)) h_le (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  exact h_ind n le_rfl

private lemma g1d_eq_fallingRatio (m n : ℕ) (x : ℝ) :
    g1d m n x = (((m + n).factorial : ℝ))⁻¹ *
      (fallingRatio m n * (x ^ m * Real.exp (-x)) - x ^ (m + n) * Real.exp (-x)) := by
  unfold g1d fallingRatio
  have h1 : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : ((m + n).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + n))
  rw [pow_add]
  field_simp [h1, h2]

private lemma g1d_hasDerivAt {m n : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (g1d m n)
      ((((m + n).factorial : ℝ))⁻¹ * x ^ (m - 1) * Real.exp (-x) *
        (((m : ℝ) - x) * (fallingRatio m n - x ^ n) - (n : ℝ) * x ^ n)) x := by
  have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    have h1 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    simpa [Function.comp_def] using h1
  have h_pm : HasDerivAt (fun t : ℝ ↦ t ^ m * Real.exp (-t))
      (x ^ (m - 1) * Real.exp (-x) * ((m : ℝ) - x)) x := by
    convert (hasDerivAt_pow m x).mul h_exp using 1
    have hxm : x ^ m = x ^ (m - 1) * x := by
      conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    rw [hxm]
    ring
  have h_pmn : HasDerivAt (fun t : ℝ ↦ t ^ (m + n) * Real.exp (-t))
      (x ^ (m - 1) * Real.exp (-x) * (x ^ n * (((m + n : ℕ) : ℝ) - x))) x := by
    convert (hasDerivAt_pow (m + n) x).mul h_exp using 1
    have hxmn : x ^ (m + n) = x ^ (m - 1) * x ^ n * x := by
      calc x ^ (m + n) = x ^ (m + n - 1 + 1) := by congr 1; omega
        _ = x ^ (m - 1 + n) * x := by
            rw [pow_succ]
            congr 2
            omega
        _ = x ^ (m - 1) * x ^ n * x := by rw [pow_add]
    have hxmn1 : x ^ (m + n - 1) = x ^ (m - 1) * x ^ n := by
      have : m + n - 1 = m - 1 + n := by omega
      rw [this, pow_add]
    rw [hxmn, hxmn1]
    ring
  have h_comb : HasDerivAt
      (fun t : ℝ ↦ (((m + n).factorial : ℝ))⁻¹ *
        (fallingRatio m n * (t ^ m * Real.exp (-t)) - t ^ (m + n) * Real.exp (-t)))
      ((((m + n).factorial : ℝ))⁻¹ *
        (fallingRatio m n * (x ^ (m - 1) * Real.exp (-x) * ((m : ℝ) - x)) -
          x ^ (m - 1) * Real.exp (-x) * (x ^ n * (((m + n : ℕ) : ℝ) - x)))) x :=
    ((h_pm.const_mul (fallingRatio m n)).sub h_pmn).const_mul (((m + n).factorial : ℝ))⁻¹
  have h_fun : (fun t : ℝ ↦ (((m + n).factorial : ℝ))⁻¹ *
      (fallingRatio m n * (t ^ m * Real.exp (-t)) - t ^ (m + n) * Real.exp (-t))) = g1d m n := by
    funext t
    exact (g1d_eq_fallingRatio m n t).symm
  rw [h_fun] at h_comb
  convert h_comb using 1
  simp only [Nat.cast_add]
  ring

private lemma exists_crit_max_g1d {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∃ x₀ : ℝ, 0 < x₀ ∧
      ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) = (n : ℝ) * x₀ ^ n ∧
      ∀ x : ℝ, 0 < x → |g1d m n x| ≤ |g1d m n x₀| := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_fac_pos : (0 : ℝ) < ((m + n).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (m + n))
  set v : ℝ := g1d m n (m : ℝ)
  have hv_pos : 0 < v := by
    dsimp [v]
    rw [g1d_eq_fallingRatio]
    have h_sub_pos : 0 < fallingRatio m n - (m : ℝ) ^ n :=
      sub_pos.mpr (pow_lt_fallingRatio hm hn)
    have h_fact : fallingRatio m n * ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) -
        (m : ℝ) ^ (m + n) * Real.exp (-(m : ℝ)) =
        (fallingRatio m n - (m : ℝ) ^ n) * ((m : ℝ) ^ m * Real.exp (-(m : ℝ))) := by
      rw [pow_add]
      ring
    rw [h_fact]
    positivity
  have hg_cont : Continuous (g1d m n) := by
    have h_eq : g1d m n = fun x : ℝ ↦ (((m + n).factorial : ℝ))⁻¹ *
        (fallingRatio m n * (x ^ m * Real.exp (-x)) - x ^ (m + n) * Real.exp (-x)) := by
      funext x
      exact g1d_eq_fallingRatio m n x
    rw [h_eq]
    fun_prop
  have hg_zero : g1d m n 0 = 0 := by
    unfold g1d
    rw [zero_pow (by omega)]
    ring
  have h_near_zero : ∀ᶠ x in nhds (0 : ℝ), |g1d m n x| < v / 2 := by
    have h_tend : Filter.Tendsto (g1d m n) (nhds 0) (nhds 0) := by
      simpa [hg_zero] using hg_cont.tendsto 0
    have h_mem : Set.Ioo (-(v / 2)) (v / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h_tend h_mem] with x hx
    exact abs_lt.mpr hx
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp h_near_zero
  set a : ℝ := min (δ₀ / 2) ((m : ℝ) / 2)
  have ha_pos : 0 < a := lt_min (by linarith) (by linarith)
  have ha_lt_m : a < (m : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have h_left : ∀ x : ℝ, 0 < x → x ≤ a → |g1d m n x| < v / 2 := by
    intro x hx_pos hx_le
    refine hδ₀ ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    calc x ≤ a := hx_le
      _ ≤ δ₀ / 2 := min_le_left _ _
      _ < δ₀ := by linarith
  have h_atTop : Filter.Tendsto (g1d m n) Filter.atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).const_mul (fallingRatio m n)
    have h2 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + n)
    have h3 := (h1.sub h2).const_mul (((m + n).factorial : ℝ))⁻¹
    simp only [mul_zero, sub_zero] at h3
    have h_eq : (fun x : ℝ ↦ (((m + n).factorial : ℝ))⁻¹ *
        (fallingRatio m n * (x ^ m * Real.exp (-x)) - x ^ (m + n) * Real.exp (-x))) = g1d m n := by
      funext x
      exact (g1d_eq_fallingRatio m n x).symm
    rwa [h_eq] at h3
  have h_near_top : ∀ᶠ x in Filter.atTop, |g1d m n x| < v / 2 := by
    have h_mem : Set.Ioo (-(v / 2)) (v / 2) ∈ nhds (0 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [h_atTop h_mem] with x hx
    exact abs_lt.mpr hx
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h_near_top
  set b : ℝ := max B ((m : ℝ) + 1)
  have hm_lt_b : (m : ℝ) < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hm_mem : (m : ℝ) ∈ Set.Icc a b := ⟨ha_lt_m.le, hm_lt_b.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨(m : ℝ), hm_mem⟩ hg_cont.abs.continuousOn
  have hv_le : v ≤ |g1d m n x₀| := by
    have h1 := hx₀_max hm_mem
    change |v| ≤ |g1d m n x₀| at h1
    rwa [abs_of_pos hv_pos] at h1
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le ha_pos hx₀_mem.1
  have hx₀_ne_a : x₀ ≠ a := by
    intro h_eq
    have h_lt := h_left x₀ hx₀_pos h_eq.le
    linarith
  have hx₀_ne_b : x₀ ≠ b := by
    intro h_eq
    have h_lt := hB x₀ (le_trans (le_max_left B ((m : ℝ) + 1)) h_eq.ge)
    linarith
  have hx₀_Ioo : x₀ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne_a.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne_b⟩
  have h_global : ∀ x : ℝ, 0 < x → |g1d m n x| ≤ |g1d m n x₀| := by
    intro x hx_pos
    by_cases hxa : x ≤ a
    · exact le_trans (h_left x hx_pos hxa).le (by linarith)
    · push Not at hxa
      by_cases hxb : b ≤ x
      · have h_lt := hB x (le_trans (le_max_left _ _) hxb)
        linarith
      · push Not at hxb
        exact hx₀_max ⟨hxa.le, hxb.le⟩
  have h_eq_deriv : (((m + n).factorial : ℝ))⁻¹ * x₀ ^ (m - 1) * Real.exp (-x₀) *
      (((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) - (n : ℝ) * x₀ ^ n) = 0 := by
    have h_nhds : Set.Ioo a b ∈ nhds x₀ := Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2
    have h_ne : g1d m n x₀ ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hv_le
      linarith
    rcases lt_or_gt_of_ne h_ne with h_neg | h_pos
    · have h_min : IsLocalMin (g1d m n) x₀ := by
        filter_upwards [h_nhds] with x hx
        have h1 : |g1d m n x| ≤ |g1d m n x₀| := hx₀_max ⟨hx.1.le, hx.2.le⟩
        rw [abs_of_neg h_neg] at h1
        have h2 := neg_abs_le (g1d m n x)
        linarith
      exact h_min.hasDerivAt_eq_zero (g1d_hasDerivAt hm x₀)
    · have h_max : IsLocalMax (g1d m n) x₀ := by
        filter_upwards [h_nhds] with x hx
        have h1 : |g1d m n x| ≤ |g1d m n x₀| := hx₀_max ⟨hx.1.le, hx.2.le⟩
        rw [abs_of_pos h_pos] at h1
        exact le_trans (le_abs_self _) h1
      exact h_max.hasDerivAt_eq_zero (g1d_hasDerivAt hm x₀)
  have h_pref_ne : (((m + n).factorial : ℝ))⁻¹ * x₀ ^ (m - 1) * Real.exp (-x₀) ≠ 0 := by
    have : (0 : ℝ) < (((m + n).factorial : ℝ))⁻¹ * x₀ ^ (m - 1) * Real.exp (-x₀) := by positivity
    exact this.ne'
  have h_poly : ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) - (n : ℝ) * x₀ ^ n = 0 := by
    rcases mul_eq_zero.mp h_eq_deriv with h0 | h0
    · exact absurd h0 h_pref_ne
    · exact h0
  exact ⟨x₀, hx₀_pos, sub_eq_zero.mp h_poly, h_global⟩

private lemma pow_mul_exp_neg_le {l : ℕ} (hl : 1 ≤ l) {x : ℝ} (hx : 0 < x) :
    x ^ l * Real.exp (-x) ≤ (l : ℝ) ^ l * Real.exp (-(l : ℝ)) := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : x / (l : ℝ) ≤ Real.exp (x / (l : ℝ) - 1) := by
    linarith [Real.add_one_le_exp (x / (l : ℝ) - 1)]
  have h2 : (x / (l : ℝ)) ^ l ≤ (Real.exp (x / (l : ℝ) - 1)) ^ l :=
    pow_le_pow_left₀ (by positivity) h1 l
  rw [← Real.exp_nat_mul, div_pow] at h2
  have h3 : (l : ℝ) * (x / (l : ℝ) - 1) = x - (l : ℝ) := by
    field_simp [hl_pos.ne']
  rw [h3] at h2
  have h4 : x ^ l ≤ (l : ℝ) ^ l * Real.exp (x - (l : ℝ)) := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at h2
  calc x ^ l * Real.exp (-x) ≤ (l : ℝ) ^ l * Real.exp (x - (l : ℝ)) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = (l : ℝ) ^ l * (Real.exp (x - (l : ℝ)) * Real.exp (-x)) := by ring
    _ = (l : ℝ) ^ l * Real.exp (-(l : ℝ)) := by
        rw [← Real.exp_add]
        ring_nf

private lemma pow_sub_pow_le {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    b ^ n - a ^ n ≤ (n : ℝ) * b ^ (n - 1) * (b - a) := by
  rcases n with _ | n
  · simp
  · rw [← geom_sum₂_mul]
    simp only [Nat.add_sub_cancel]
    have h_sum : ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i) ≤
        ((n + 1 : ℕ) : ℝ) * b ^ n := by
      calc ∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)
          ≤ ∑ _ ∈ Finset.range (n + 1), b ^ n := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            calc b ^ i * a ^ (n - i) ≤ b ^ i * b ^ (n - i) :=
                  mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ ha hab _) (pow_nonneg (ha.trans hab) _)
              _ = b ^ (i + (n - i)) := (pow_add b i (n - i)).symm
              _ = b ^ n := by congr 1; omega
        _ = ((n + 1 : ℕ) : ℝ) * b ^ n := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (∑ i ∈ Finset.range (n + 1), b ^ i * a ^ (n - i)) * (b - a)
        ≤ ((n + 1 : ℕ) : ℝ) * b ^ n * (b - a) :=
          mul_le_mul_of_nonneg_right h_sum (sub_nonneg.mpr hab)

private lemma exp_le_one_add_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + 2 * t := by
  have h_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h_pos1 : 0 < 1 - t := by linarith
  have h_inv : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [Real.exp_neg] at h_neg
    exact le_inv_of_le_inv₀ h_pos1 h_neg
  have h_rat : (1 - t)⁻¹ ≤ 1 + 2 * t :=
    (inv_le_iff_one_le_mul₀' h_pos1).mpr (by nlinarith)
  exact h_inv.trans h_rat

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    rw [Real.exp_neg] at h1
    have h3 : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
    exact (inv_le_inv₀ (by norm_num : (0 : ℝ) < 2) (Real.exp_pos _)).mp h3
  have h3 : Real.exp 1 = (Real.exp (1 / 2 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h3]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma fallingRatio_sub_pow_le {m n : ℕ} {x₀ : ℝ}
    (hm_pos : 0 < (m : ℝ)) (hx₀_pos : 0 < x₀)
    (hx₀_le_L : x₀ ≤ ((m + n : ℕ) : ℝ))
    (hn_le_sqrt : (n : ℝ) ≤ Real.sqrt ((m + n : ℕ) : ℝ) / 28)
    (hx₀_gt_half : ((m + n : ℕ) : ℝ) / 2 < x₀)
    (h_lx : ((m + n : ℕ) : ℝ) - x₀ ≤ Real.sqrt ((m + n : ℕ) : ℝ)) :
    fallingRatio m n - (m : ℝ) ^ n ≤ 4 * (n : ℝ) ^ 2 * x₀ ^ (n - 1) := by
  set L : ℝ := ((m + n : ℕ) : ℝ)
  have hL_eq : L = (m : ℝ) + (n : ℝ) := by simp [L, Nat.cast_add]
  have hL_pos : 0 < L := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : fallingRatio m n ≤ L ^ n := fallingRatio_le_add_pow m n
  have h2 : L ^ n - (m : ℝ) ^ n ≤ (n : ℝ) * L ^ (n - 1) * (n : ℝ) := by
    have h_mv := pow_sub_pow_le (n := n) hm_pos.le (by linarith : (m : ℝ) ≤ L)
    have : L - (m : ℝ) = (n : ℝ) := by linarith
    rwa [this] at h_mv
  have h_ratio : L / x₀ ≤ Real.exp ((L - x₀) / x₀) := by
    have h_add : L / x₀ = 1 + (L - x₀) / x₀ := by
      field_simp [hx₀_pos.ne']
      ring
    rw [h_add, add_comm]
    exact Real.add_one_le_exp _
  have h_pow_ratio : (L / x₀) ^ (n - 1) ≤ 4 := by
    have h_p1 : (L / x₀) ^ (n - 1) ≤ (Real.exp ((L - x₀) / x₀)) ^ (n - 1) :=
      pow_le_pow_left₀ (div_nonneg hL_pos.le hx₀_pos.le) h_ratio _
    rw [← Real.exp_nat_mul ((L - x₀) / x₀) (n - 1)] at h_p1
    have h_exp_arg : ((n - 1 : ℕ) : ℝ) * ((L - x₀) / x₀) ≤ 1 := by
      have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have h_div_le : (L - x₀) / x₀ ≤ Real.sqrt L / (L / 2) :=
        (div_le_div_of_nonneg_right h_lx hx₀_pos.le).trans
          (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (half_pos hL_pos) hx₀_gt_half.le)
      calc ((n - 1 : ℕ) : ℝ) * ((L - x₀) / x₀)
          ≤ (n : ℝ) * (Real.sqrt L / (L / 2)) :=
            mul_le_mul hn1_le h_div_le
              (div_nonneg (sub_nonneg.mpr hx₀_le_L) hx₀_pos.le) (Nat.cast_nonneg n)
        _ ≤ (Real.sqrt L / 28) * (Real.sqrt L / (L / 2)) :=
            mul_le_mul_of_nonneg_right hn_le_sqrt
              (div_nonneg (Real.sqrt_nonneg _) (half_pos hL_pos).le)
        _ = (Real.sqrt L * Real.sqrt L) / (14 * L) := by ring
        _ = L / (14 * L) := by rw [Real.mul_self_sqrt hL_pos.le]
        _ ≤ 1 := by
            rw [div_le_one (mul_pos (by norm_num) hL_pos)]
            linarith
    have h_exp_le : Real.exp (((n - 1 : ℕ) : ℝ) * ((L - x₀) / x₀)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr h_exp_arg
    linarith [exp_one_le_four]
  have hl_pow : L ^ (n - 1) ≤ 4 * x₀ ^ (n - 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hx₀_pos _)] at h_pow_ratio
    linarith
  have h3 : (n : ℝ) * L ^ (n - 1) * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 * x₀ ^ (n - 1) := by
    calc (n : ℝ) * L ^ (n - 1) * (n : ℝ)
        = (n : ℝ) ^ 2 * L ^ (n - 1) := by ring
      _ ≤ (n : ℝ) ^ 2 * (4 * x₀ ^ (n - 1)) :=
          mul_le_mul_of_nonneg_left hl_pow (sq_nonneg _)
      _ = 4 * (n : ℝ) ^ 2 * x₀ ^ (n - 1) := by ring
  linarith

private lemma pow_sub_pow_le_u {m n : ℕ} {x₀ L : ℝ}
    (hx₀_pos : 0 < x₀) (hx_lt_m : x₀ < (m : ℝ))
    (hL_pos : 0 < L) (h_sqrt_pos : 0 < Real.sqrt L)
    (hx₀_gt_half : L / 2 < x₀)
    (hy_le_half : (m : ℝ) - x₀ ≤ Real.sqrt L / 2)
    (hu_le : (n : ℝ) / Real.sqrt L ≤ 1 / 28) :
    (m : ℝ) ^ n - x₀ ^ n ≤
      (n : ℝ) * ((m : ℝ) - x₀) * (1 + 2 * ((n : ℝ) / Real.sqrt L)) * x₀ ^ (n - 1) := by
  set y : ℝ := (m : ℝ) - x₀
  set u : ℝ := (n : ℝ) / Real.sqrt L
  have hy_pos : 0 < y := sub_pos.mpr hx_lt_m
  have h1 : (m : ℝ) ^ n - x₀ ^ n ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) * y :=
    pow_sub_pow_le (n := n) hx₀_pos.le hx_lt_m.le
  have h_ratio : (m : ℝ) / x₀ ≤ Real.exp (y / x₀) := by
    have h_add : (m : ℝ) / x₀ = 1 + y / x₀ := by
      dsimp [y]
      field_simp [hx₀_pos.ne']
      ring
    rw [h_add, add_comm]
    exact Real.add_one_le_exp _
  have h_pow_ratio : ((m : ℝ) / x₀) ^ (n - 1) ≤ 1 + 2 * u := by
    have h_p1 : ((m : ℝ) / x₀) ^ (n - 1) ≤ (Real.exp (y / x₀)) ^ (n - 1) :=
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg m) hx₀_pos.le) h_ratio _
    rw [← Real.exp_nat_mul (y / x₀) (n - 1)] at h_p1
    set t : ℝ := ((n - 1 : ℕ) : ℝ) * (y / x₀)
    have ht_nonneg : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hy_pos.le hx₀_pos.le)
    have ht_le_u : t ≤ u := by
      have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
      have hy_div : y / x₀ ≤ (Real.sqrt L / 2) / (L / 2) :=
        (div_le_div_of_nonneg_right hy_le_half hx₀_pos.le).trans
          (div_le_div_of_nonneg_left (half_pos h_sqrt_pos).le (half_pos hL_pos) hx₀_gt_half.le)
      calc ((n - 1 : ℕ) : ℝ) * (y / x₀)
          ≤ (n : ℝ) * ((Real.sqrt L / 2) / (L / 2)) :=
            mul_le_mul hn1_le hy_div (div_nonneg hy_pos.le hx₀_pos.le) (Nat.cast_nonneg n)
        _ = (n : ℝ) * (Real.sqrt L / L) := by ring
        _ = u := by
            dsimp [u]
            rw [eq_div_iff h_sqrt_pos.ne']
            have : Real.sqrt L / L * Real.sqrt L = (Real.sqrt L * Real.sqrt L) / L := by ring
            rw [mul_assoc, this, Real.mul_self_sqrt hL_pos.le, div_self hL_pos.ne', mul_one]
    have ht_le_half : t ≤ 1 / 2 := by linarith
    have h_exp_le : Real.exp t ≤ 1 + 2 * u :=
      (exp_le_one_add_two_mul ht_nonneg ht_le_half).trans (by linarith)
    exact h_p1.trans h_exp_le
  have hm_pow : (m : ℝ) ^ (n - 1) ≤ (1 + 2 * u) * x₀ ^ (n - 1) := by
    rw [div_pow, div_le_iff₀ (pow_pos hx₀_pos _)] at h_pow_ratio
    exact h_pow_ratio
  calc (m : ℝ) ^ n - x₀ ^ n ≤ (n : ℝ) * (m : ℝ) ^ (n - 1) * y := h1
    _ ≤ (n : ℝ) * ((1 + 2 * u) * x₀ ^ (n - 1)) * y :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm_pow (Nat.cast_nonneg n)) hy_pos.le
    _ = (n : ℝ) * y * (1 + 2 * u) * x₀ ^ (n - 1) := by ring

private lemma numer_le_quarter {n L δ : ℝ}
    (hn_nonneg : 0 ≤ n) (hL_pos : 0 < L) (h_sqrt_pos : 0 < Real.sqrt L)
    (hδ_le_half_sqrt : δ ≤ Real.sqrt L / 2)
    (hδ_sq_le : δ ^ 2 ≤ (L / 4) * (1 - 14 * (n / Real.sqrt L))) :
    4 * n * δ + δ ^ 2 * (1 + 2 * (n / Real.sqrt L)) ≤ L / 4 := by
  set u : ℝ := n / Real.sqrt L
  have hu_nonneg : 0 ≤ u := div_nonneg hn_nonneg h_sqrt_pos.le
  have h_t1 : 4 * n * δ ≤ 2 * u * L := by
    calc 4 * n * δ ≤ 4 * n * (Real.sqrt L / 2) :=
          mul_le_mul_of_nonneg_left hδ_le_half_sqrt (by linarith)
      _ = 2 * (n / Real.sqrt L) * (Real.sqrt L * Real.sqrt L) := by
          field_simp [h_sqrt_pos.ne']
          ring
      _ = 2 * u * L := by rw [Real.mul_self_sqrt hL_pos.le]
  have h_t2 : δ ^ 2 * (1 + 2 * u) ≤ (L / 4) * (1 - 12 * u) := by
    have h_prod : (1 - 14 * u) * (1 + 2 * u) ≤ 1 - 12 * u := by nlinarith
    calc δ ^ 2 * (1 + 2 * u) ≤ (L / 4) * (1 - 14 * u) * (1 + 2 * u) :=
          mul_le_mul_of_nonneg_right hδ_sq_le (by linarith)
      _ = (L / 4) * ((1 - 14 * u) * (1 + 2 * u)) := by ring
      _ ≤ (L / 4) * (1 - 12 * u) :=
          mul_le_mul_of_nonneg_left h_prod (by linarith)
  have huL_nonneg : 0 ≤ u * L := mul_nonneg hu_nonneg hL_pos.le
  linarith

private lemma crit_dist_lower_bound_left {m n : ℕ} (hn : 1 ≤ n)
    {x₀ δ : ℝ} (hx₀_pos : 0 < x₀) (hx_lt_m : x₀ < (m : ℝ))
    (hm_pos : 0 < (m : ℝ)) (hn_pos : 0 < (n : ℝ)) (hδ_pos : 0 < δ)
    (hy_lt_δ : (m : ℝ) - x₀ < δ)
    (hx₀_gt_half : ((m + n : ℕ) : ℝ) / 2 < x₀)
    (hn_le_sqrt : (n : ℝ) ≤ Real.sqrt ((m + n : ℕ) : ℝ) / 28)
    (hδ_le_half_sqrt : δ ≤ Real.sqrt ((m + n : ℕ) : ℝ) / 2)
    (hδ_sq_le : δ ^ 2 ≤ (((m + n : ℕ) : ℝ) / 4) *
      (1 - 14 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))))
    (h_crit : ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) = (n : ℝ) * x₀ ^ n) : False := by
  have hy_pos : 0 < (m : ℝ) - x₀ := sub_pos.mpr hx_lt_m
  have hL_pos : 0 < ((m + n : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_sqrt_pos : 0 < Real.sqrt ((m + n : ℕ) : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hu_le : (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ) ≤ 1 / 28 := by
    rw [div_le_iff₀ h_sqrt_pos]
    linarith
  have hx₀_le_L : x₀ ≤ ((m + n : ℕ) : ℝ) := by
    have : (m : ℝ) ≤ ((m + n : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hy_le_half : (m : ℝ) - x₀ ≤ Real.sqrt ((m + n : ℕ) : ℝ) / 2 :=
    hy_lt_δ.le.trans hδ_le_half_sqrt
  have h_lx : ((m + n : ℕ) : ℝ) - x₀ ≤ Real.sqrt ((m + n : ℕ) : ℝ) := by
    have h_cast : ((m + n : ℕ) : ℝ) = (m : ℝ) + (n : ℝ) := Nat.cast_add m n
    linarith
  have h_fall_sub := fallingRatio_sub_pow_le hm_pos hx₀_pos hx₀_le_L hn_le_sqrt hx₀_gt_half h_lx
  have hm_sub := pow_sub_pow_le_u hx₀_pos hx_lt_m hL_pos h_sqrt_pos hx₀_gt_half hy_le_half hu_le
  have h_sum_sub : fallingRatio m n - x₀ ^ n ≤
      (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + ((m : ℝ) - x₀) *
        (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) := by
    calc fallingRatio m n - x₀ ^ n
        = (fallingRatio m n - (m : ℝ) ^ n) + ((m : ℝ) ^ n - x₀ ^ n) := by ring
      _ ≤ 4 * (n : ℝ) ^ 2 * x₀ ^ (n - 1) +
            (n : ℝ) * ((m : ℝ) - x₀) * (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))) *
              x₀ ^ (n - 1) := add_le_add h_fall_sub hm_sub
      _ = (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + ((m : ℝ) - x₀) *
            (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) := by ring
  have h_quarter_lt : ((m + n : ℕ) : ℝ) / 4 < x₀ := by linarith
  have h_numer_lt : 4 * (n : ℝ) * δ + δ ^ 2 *
      (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))) < x₀ :=
    (numer_le_quarter hn_pos.le hL_pos h_sqrt_pos hδ_le_half_sqrt hδ_sq_le).trans_lt h_quarter_lt
  have h_xn : (n : ℝ) * x₀ ^ (n - 1) * x₀ = (n : ℝ) * x₀ ^ n := by
    have h_pow : x₀ ^ (n - 1) * x₀ = x₀ ^ n := by
      conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [mul_assoc, h_pow]
  have hu_nonneg : 0 ≤ (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ) :=
    div_nonneg hn_pos.le h_sqrt_pos.le
  have h_1_2u_pos : 0 < 1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)) := by linarith
  have h_nx_pos : 0 < (n : ℝ) * x₀ ^ (n - 1) := mul_pos hn_pos (pow_pos hx₀_pos _)
  have h_rhs_nonneg : 0 ≤ (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + ((m : ℝ) - x₀) *
      (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) :=
    mul_nonneg h_nx_pos.le
      (add_nonneg (mul_nonneg (by norm_num) hn_pos.le) (mul_nonneg hy_pos.le h_1_2u_pos.le))
  have h_contra : ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) < (n : ℝ) * x₀ ^ n := by
    have h_inner : 4 * (n : ℝ) + ((m : ℝ) - x₀) *
          (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))) <
        4 * (n : ℝ) + δ * (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))) :=
      add_lt_add_right (mul_lt_mul_of_pos_right hy_lt_δ h_1_2u_pos) _
    have h_outer : (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + ((m : ℝ) - x₀) *
          (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) <
        (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + δ *
          (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) :=
      mul_lt_mul_of_pos_left h_inner h_nx_pos
    calc ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n)
        ≤ ((m : ℝ) - x₀) * ((n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + ((m : ℝ) - x₀) *
            (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left h_sum_sub hy_pos.le
      _ < δ * ((n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) + δ *
            (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ))))) :=
          mul_lt_mul' hy_lt_δ.le h_outer h_rhs_nonneg hδ_pos
      _ = (n : ℝ) * x₀ ^ (n - 1) * (4 * (n : ℝ) * δ + δ ^ 2 *
            (1 + 2 * ((n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)))) := by ring
      _ < (n : ℝ) * x₀ ^ (n - 1) * x₀ :=
          mul_lt_mul_of_pos_left h_numer_lt h_nx_pos
      _ = (n : ℝ) * x₀ ^ n := h_xn
  linarith

private lemma crit_dist_lower_bound {m n : ℕ} (hn : 1 ≤ n)
    (h_small : 28 * (n : ℝ) ≤ Real.sqrt ((m + n : ℕ) : ℝ))
    {x₀ : ℝ} (hx₀_pos : 0 < x₀)
    (h_crit : ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) = (n : ℝ) * x₀ ^ n) :
    Real.sqrt (((m + n : ℕ) : ℝ) / (2 * Real.pi)) *
        (1 - 14 * (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)) ≤ |(m : ℝ) - x₀| := by
  set l : ℕ := m + n
  have h_small' : 28 * (n : ℝ) ≤ Real.sqrt (l : ℝ) := h_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_sqrt_ge28 : 28 ≤ Real.sqrt (l : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have h_sqrt_pos : 0 < Real.sqrt (l : ℝ) := by linarith
  have hl_ge : 784 ≤ (l : ℝ) := by
    have := mul_self_le_mul_self (by positivity) h_sqrt_ge28
    rw [Real.mul_self_sqrt (Nat.cast_nonneg l)] at this
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt (l : ℝ) / 28 := by linarith
  have h_sqrt_le_l : Real.sqrt (l : ℝ) ≤ (l : ℝ) / 28 := by
    calc Real.sqrt (l : ℝ) = (l : ℝ) / Real.sqrt (l : ℝ) := by
          rw [eq_div_iff h_sqrt_pos.ne', Real.mul_self_sqrt hl_pos.le]
      _ ≤ (l : ℝ) / 28 := div_le_div_of_nonneg_left hl_pos.le (by positivity) h_sqrt_ge28
  have hn_le_l : (n : ℝ) ≤ (l : ℝ) / 784 := by linarith
  have hm_eq : (m : ℝ) = (l : ℝ) - (n : ℝ) := by
    simp [l, Nat.cast_add]
  have hm_ge : (l : ℝ) * (783 / 784) ≤ (m : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    simp [this] at hm_pos
  have h2pi_ge4 : 4 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  set u : ℝ := (n : ℝ) / Real.sqrt (l : ℝ)
  have hu_pos : 0 < u := div_pos hn_pos h_sqrt_pos
  have hu_le : u ≤ 1 / 28 := by
    rw [div_le_div_iff₀ h_sqrt_pos (by positivity)]
    linarith
  set δ : ℝ := Real.sqrt ((l : ℝ) / (2 * Real.pi)) * (1 - 14 * u)
  have h_δ_eq : Real.sqrt (((m + n : ℕ) : ℝ) / (2 * Real.pi)) *
      (1 - 14 * (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)) = δ := by
    dsimp [δ, u]
    ring
  rw [h_δ_eq]
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - 14 * u := by linarith
    positivity
  have hδ_le_sqrt4 : δ ≤ Real.sqrt ((l : ℝ) / 4) := by
    have h1 : Real.sqrt ((l : ℝ) / (2 * Real.pi)) ≤ Real.sqrt ((l : ℝ) / 4) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hl_pos.le (by positivity) h2pi_ge4)
    have h2 : 1 - 14 * u ≤ 1 := by linarith
    calc δ ≤ Real.sqrt ((l : ℝ) / (2 * Real.pi)) * 1 :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt ((l : ℝ) / (2 * Real.pi)) := mul_one _
      _ ≤ Real.sqrt ((l : ℝ) / 4) := h1
  have hδ_sq_le : δ ^ 2 ≤ ((l : ℝ) / 4) * (1 - 14 * u) := by
    have h1 : (Real.sqrt ((l : ℝ) / (2 * Real.pi))) ^ 2 ≤ (l : ℝ) / 4 := by
      rw [Real.sq_sqrt (by positivity)]
      exact div_le_div_of_nonneg_left hl_pos.le (by positivity) h2pi_ge4
    have h2 : (1 - 14 * u) ^ 2 ≤ 1 - 14 * u := by nlinarith
    calc δ ^ 2 = (Real.sqrt ((l : ℝ) / (2 * Real.pi))) ^ 2 * (1 - 14 * u) ^ 2 := by ring
      _ ≤ ((l : ℝ) / 4) * (1 - 14 * u) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hδ_le_half_sqrt : δ ≤ Real.sqrt (l : ℝ) / 2 := by
    have h_sq : (Real.sqrt ((l : ℝ) / 4)) ^ 2 ≤ (Real.sqrt (l : ℝ) / 2) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, Real.sq_sqrt hl_pos.le]
      linarith
    have h_le : Real.sqrt ((l : ℝ) / 4) ≤ Real.sqrt (l : ℝ) / 2 := by
      nlinarith [Real.sqrt_nonneg ((l : ℝ) / 4), h_sqrt_pos]
    exact hδ_le_sqrt4.trans h_le
  by_contra h_lt
  push Not at h_lt
  have h_abs := abs_lt.mp h_lt
  rcases le_or_gt (m : ℝ) x₀ with hm_le_x | hx_lt_m
  · set y : ℝ := x₀ - (m : ℝ)
    have hy_nonneg : 0 ≤ y := sub_nonneg.mpr hm_le_x
    have hy_lt_δ : y < δ := by linarith [h_abs.1]
    have h_eq : y * (x₀ ^ n - fallingRatio m n) = (n : ℝ) * x₀ ^ n := by
      have : ((m : ℝ) - x₀) * (fallingRatio m n - x₀ ^ n) = y * (x₀ ^ n - fallingRatio m n) := by
        dsimp [y]
        ring
      linarith
    have hy_pos : 0 < y := by
      by_contra hy0
      have : y = 0 := le_antisymm (not_lt.mp hy0) hy_nonneg
      rw [this, zero_mul] at h_eq
      have : 0 < (n : ℝ) * x₀ ^ n := by positivity
      linarith
    have h_fall_gt := pow_lt_fallingRatio hm1 hn
    have h_diff_lt : x₀ ^ n - fallingRatio m n < (n : ℝ) * x₀ ^ (n - 1) * y := by
      have h1 := pow_sub_pow_le (n := n) hm_pos.le hm_le_x
      have : x₀ - (m : ℝ) = y := rfl
      rw [this] at h1
      linarith
    have hy_sq_lt : y ^ 2 < x₀ := by
      have h1 : y ^ 2 < (l : ℝ) / 4 := by nlinarith [hδ_sq_le]
      linarith
    have h_xn : (n : ℝ) * x₀ ^ (n - 1) * x₀ = (n : ℝ) * x₀ ^ n := by
      have h_pow : x₀ ^ (n - 1) * x₀ = x₀ ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [mul_assoc, h_pow]
    have h_contra : y * (x₀ ^ n - fallingRatio m n) < (n : ℝ) * x₀ ^ n := by
      calc y * (x₀ ^ n - fallingRatio m n) < y * ((n : ℝ) * x₀ ^ (n - 1) * y) :=
            mul_lt_mul_of_pos_left h_diff_lt hy_pos
        _ = (n : ℝ) * x₀ ^ (n - 1) * y ^ 2 := by ring
        _ < (n : ℝ) * x₀ ^ (n - 1) * x₀ :=
            mul_lt_mul_of_pos_left hy_sq_lt (by positivity)
        _ = (n : ℝ) * x₀ ^ n := h_xn
    linarith
  · exact crit_dist_lower_bound_left hn hx₀_pos hx_lt_m hm_pos hn_pos hδ_pos
      h_abs.2 (by linarith [h_abs.1]) hn_le_sqrt hδ_le_half_sqrt hδ_sq_le h_crit

private lemma g1d_bound_of_large {m n : ℕ} (hn : 1 ≤ n)
    (h_small : 28 * (n : ℝ) ≤ Real.sqrt ((m + n : ℕ) : ℝ))
    {x : ℝ} (hx : 0 < x) :
    |g1d m n x| ≤ (n : ℝ) / ((m + n : ℕ) : ℝ) *
      (1 + 28 * (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)) := by
  set l : ℕ := m + n
  have h_small' : 28 * (n : ℝ) ≤ Real.sqrt (l : ℝ) := h_small
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_sqrt_ge28 : 28 ≤ Real.sqrt (l : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith
  have h_sqrt_pos : 0 < Real.sqrt (l : ℝ) := by linarith
  have hl_ge : 784 ≤ (l : ℝ) := by
    have := mul_self_le_mul_self (by positivity) h_sqrt_ge28
    rw [Real.mul_self_sqrt (Nat.cast_nonneg l)] at this
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := by linarith
  have hm1 : 1 ≤ m := by
    have : (n : ℝ) ≤ (l : ℝ) / 784 := by
      have : Real.sqrt (l : ℝ) ≤ (l : ℝ) / 28 := by
        calc Real.sqrt (l : ℝ) = (l : ℝ) / Real.sqrt (l : ℝ) := by
              rw [eq_div_iff h_sqrt_pos.ne', Real.mul_self_sqrt hl_pos.le]
          _ ≤ (l : ℝ) / 28 := div_le_div_of_nonneg_left hl_pos.le (by positivity) h_sqrt_ge28
      linarith
    have : (n : ℝ) < (l : ℝ) := by linarith
    have : n < l := Nat.cast_lt.mp this
    omega
  obtain ⟨x₀, hx₀_pos, h_crit, h_max⟩ := exists_crit_max_g1d hm1 hn
  set u : ℝ := (n : ℝ) / Real.sqrt (l : ℝ)
  have hu_pos : 0 < u := div_pos hn_pos h_sqrt_pos
  have hu_le : u ≤ 1 / 28 := by
    rw [div_le_div_iff₀ h_sqrt_pos (by positivity)]
    linarith
  set δ : ℝ := Real.sqrt ((l : ℝ) / (2 * Real.pi)) * (1 - 14 * u)
  have h_dist : δ ≤ |(m : ℝ) - x₀| := by
    have h_raw := crit_dist_lower_bound hn h_small' hx₀_pos h_crit
    have h_eq : Real.sqrt (((m + n : ℕ) : ℝ) / (2 * Real.pi)) *
        (1 - 14 * (n : ℝ) / Real.sqrt ((m + n : ℕ) : ℝ)) = δ := by
      dsimp [δ, u]
      ring
    rwa [h_eq] at h_raw
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - 14 * u := by linarith
    positivity
  have h_abs_sub : |fallingRatio m n - x₀ ^ n| = (n : ℝ) * x₀ ^ n / |(m : ℝ) - x₀| := by
    have h_abs_eq := congrArg abs h_crit
    rw [abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) * x₀ ^ n)] at h_abs_eq
    have hm_ne : |(m : ℝ) - x₀| ≠ 0 := (lt_of_lt_of_le hδ_pos h_dist).ne'
    exact eq_div_of_mul_eq hm_ne (by linarith)
  have h_gx₀ : |g1d m n x₀| =
      (((m + n).factorial : ℝ))⁻¹ * (n : ℝ) * (x₀ ^ l * Real.exp (-x₀)) / |(m : ℝ) - x₀| := by
    rw [g1d_eq_fallingRatio]
    have h_fact : fallingRatio m n * (x₀ ^ m * Real.exp (-x₀)) - x₀ ^ (m + n) * Real.exp (-x₀) =
        (fallingRatio m n - x₀ ^ n) * (x₀ ^ m * Real.exp (-x₀)) := by
      rw [pow_add]
      ring
    rw [h_fact, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (((m + n).factorial : ℝ))⁻¹),
      abs_of_pos (by positivity : 0 < x₀ ^ m * Real.exp (-x₀)), h_abs_sub]
    have hx_pow : x₀ ^ n * x₀ ^ m = x₀ ^ l := by
      rw [← pow_add]
      congr 1
      omega
    calc (((m + n).factorial : ℝ))⁻¹ * ((n : ℝ) * x₀ ^ n / |(m : ℝ) - x₀| *
          (x₀ ^ m * Real.exp (-x₀)))
        = (((m + n).factorial : ℝ))⁻¹ * (n : ℝ) * ((x₀ ^ n * x₀ ^ m) * Real.exp (-x₀)) /
            |(m : ℝ) - x₀| := by ring
      _ = (((m + n).factorial : ℝ))⁻¹ * (n : ℝ) * (x₀ ^ l * Real.exp (-x₀)) /
            |(m : ℝ) - x₀| := by rw [hx_pow]
  have h_stirling : ((l : ℝ) ^ l * Real.exp (-(l : ℝ))) / ((l.factorial : ℝ)) ≤
      1 / Real.sqrt (2 * Real.pi * (l : ℝ)) := by
    have h_gam := Real.sqrt_two_pi_mul_rpow_lt_Gamma hl_pos
    have h_fac : (l.factorial : ℝ) = (l : ℝ) * Real.Gamma (l : ℝ) := by
      rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_add_one hl_pos.ne']
    have h_rpow : (l : ℝ) ^ ((l : ℝ) - 1 / 2) * (l : ℝ) = (l : ℝ) ^ l * Real.sqrt (l : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (l : ℝ) l, ← Real.rpow_add hl_pos]
      conv_lhs =>
        arg 2
        rw [← Real.rpow_one (l : ℝ)]
      rw [← Real.rpow_add hl_pos]
      congr 1
      ring
    have h_ge1 : 1 ≤ Real.sqrt (l : ℝ) := by
      have := Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ (l : ℝ))
      simpa using this
    have h_stirl_l : Real.sqrt (2 * Real.pi * (l : ℝ)) * (l : ℝ) ^ l * Real.exp (-(l : ℝ)) ≤
        (l.factorial : ℝ) := by
      rw [h_fac]
      calc Real.sqrt (2 * Real.pi * (l : ℝ)) * (l : ℝ) ^ l * Real.exp (-(l : ℝ))
          = Real.sqrt (2 * Real.pi) * ((l : ℝ) ^ l * Real.sqrt (l : ℝ)) * Real.exp (-(l : ℝ)) := by
            rw [Real.sqrt_mul (by positivity)]
            ring
        _ = Real.sqrt (2 * Real.pi) * ((l : ℝ) ^ ((l : ℝ) - 1 / 2) * (l : ℝ)) *
              Real.exp (-(l : ℝ)) := by rw [h_rpow]
        _ = (l : ℝ) * (Real.sqrt (2 * Real.pi) * (l : ℝ) ^ ((l : ℝ) - 1 / 2) *
              Real.exp (-(l : ℝ))) := by ring
        _ ≤ (l : ℝ) * Real.Gamma (l : ℝ) := by gcongr
    have h_fac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    rw [div_le_div_iff₀ h_fac_pos (by positivity), one_mul]
    linarith
  have h_pow_bound := pow_mul_exp_neg_le (by omega : 1 ≤ l) hx₀_pos
  have h_gx₀_le : |g1d m n x₀| ≤ (n : ℝ) / ((l : ℝ) * (1 - 14 * u)) := by
    rw [h_gx₀]
    have h1 : (((m + n).factorial : ℝ))⁻¹ * (n : ℝ) * (x₀ ^ l * Real.exp (-x₀)) / |(m : ℝ) - x₀| ≤
        (((l.factorial : ℝ))⁻¹ * (n : ℝ) * ((l : ℝ) ^ l * Real.exp (-(l : ℝ)))) / δ := by
      refine div_le_div₀ (by positivity) ?_ hδ_pos h_dist
      have : m + n = l := rfl
      rw [this]
      gcongr
    have h2 : (((l.factorial : ℝ))⁻¹ * (n : ℝ) * ((l : ℝ) ^ l * Real.exp (-(l : ℝ)))) / δ =
        (n : ℝ) * (((l : ℝ) ^ l * Real.exp (-(l : ℝ))) / (l.factorial : ℝ)) / δ := by ring
    have h3 : (n : ℝ) * (((l : ℝ) ^ l * Real.exp (-(l : ℝ))) / (l.factorial : ℝ)) / δ ≤
        (n : ℝ) * (1 / Real.sqrt (2 * Real.pi * (l : ℝ))) / δ := by
      gcongr
    have h4 : (n : ℝ) * (1 / Real.sqrt (2 * Real.pi * (l : ℝ))) / δ =
        (n : ℝ) / ((l : ℝ) * (1 - 14 * u)) := by
      dsimp [δ]
      rw [Real.sqrt_div hl_pos.le, Real.sqrt_mul (by positivity)]
      have h_pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h_u_ne : 1 - 14 * u ≠ 0 := by linarith
      field_simp [h_pi_ne, h_sqrt_pos.ne', h_u_ne]
      exact (Real.sq_sqrt hl_pos.le).symm
    linarith
  have h_inv_14u : (1 - 14 * u)⁻¹ ≤ 1 + 28 * u := by
    have h_pos1 : 0 < 1 - 14 * u := by linarith
    exact (inv_le_iff_one_le_mul₀' h_pos1).mpr (by nlinarith)
  calc |g1d m n x| ≤ |g1d m n x₀| := h_max x hx
    _ ≤ (n : ℝ) / ((l : ℝ) * (1 - 14 * u)) := h_gx₀_le
    _ = ((n : ℝ) / (l : ℝ)) * (1 - 14 * u)⁻¹ := by
        have hl_ne : (l : ℝ) ≠ 0 := hl_pos.ne'
        have hu_ne : 1 - 14 * u ≠ 0 := by linarith
        field_simp [hl_ne, hu_ne]
    _ ≤ ((n : ℝ) / (l : ℝ)) * (1 + 28 * u) := by gcongr
    _ = (n : ℝ) / (l : ℝ) * (1 + 28 * (n : ℝ) / Real.sqrt (l : ℝ)) := by
        dsimp [u]
        ring

private lemma abs_gKernelDiff_le_g1d {N l_k n_k : ℕ} (hN : 1 ≤ N) (hn_le : n_k ≤ l_k)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    |(N : ℝ) ^ (l_k - n_k) * gKernelDiff N l_k n_k s t| ≤
      |g1d (l_k - n_k) n_k ((N : ℝ) * Real.sqrt (s * t))| := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set u : ℝ := Real.sqrt (s * t)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos hs ht)
  have hu_sq : u ^ 2 = s * t := Real.sq_sqrt (mul_pos hs ht).le
  have h_amgm : 2 * u ≤ s + t := by
    have h_sq : 0 ≤ (Real.sqrt s - Real.sqrt t) ^ 2 := sq_nonneg _
    have h_expand : (Real.sqrt s - Real.sqrt t) ^ 2 = s + t - 2 * u := by
      rw [sub_sq, Real.sq_sqrt hs.le, Real.sq_sqrt ht.le]
      dsimp [u]
      rw [Real.sqrt_mul hs.le]
      ring
    linarith
  have h_exp_le : Real.exp (-(N : ℝ) / 2 * (s + t)) ≤ Real.exp (-((N : ℝ) * u)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h_rpow1 : (s * t) ^ (((l_k : ℝ) - (n_k : ℝ)) / 2) = u ^ (l_k - n_k) := by
    rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
    simp only [Nat.cast_ofNat]
    have h_exp_eq : 2 * (((l_k : ℝ) - (n_k : ℝ)) / 2) = ((l_k - n_k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn_le]
      ring
    rw [h_exp_eq, Real.rpow_natCast]
  have h_rpow2 : (s * t) ^ ((n_k : ℝ) / 2) = u ^ n_k := by
    rw [← hu_sq, ← Real.rpow_natCast u 2, ← Real.rpow_mul hu_pos.le]
    simp only [Nat.cast_ofNat]
    have h_exp_eq : 2 * ((n_k : ℝ) / 2) = (n_k : ℝ) := by ring
    rw [h_exp_eq, Real.rpow_natCast]
  have h_gam1 : Real.Gamma ((l_k : ℝ) - (n_k : ℝ) + 1) = ((l_k - n_k).factorial : ℝ) := by
    rw [← Nat.cast_sub hn_le, Real.Gamma_nat_eq_factorial]
  have h_gam2 : Real.Gamma ((l_k : ℝ) + 1) = (l_k.factorial : ℝ) := Real.Gamma_nat_eq_factorial l_k
  have h_add : l_k - n_k + n_k = l_k := Nat.sub_add_cancel hn_le
  rw [gKernelDiff_apply, h_rpow1, h_rpow2, h_gam1, h_gam2, abs_mul, abs_mul, abs_mul,
    abs_of_pos (pow_pos hN_pos _), abs_of_pos (pow_pos hu_pos _), abs_of_pos (Real.exp_pos _)]
  unfold g1d
  rw [h_add, abs_mul, abs_mul, abs_of_pos (pow_pos (mul_pos hN_pos hu_pos) _),
    abs_of_pos (Real.exp_pos _)]
  have h_pow_comb : (N : ℝ) ^ (l_k - n_k) * u ^ (l_k - n_k) = ((N : ℝ) * u) ^ (l_k - n_k) :=
    (mul_pow _ _ _).symm
  have h_pow_comb2 : (N : ℝ) ^ n_k * u ^ n_k = ((N : ℝ) * u) ^ n_k := (mul_pow _ _ _).symm
  rw [← mul_assoc, ← mul_assoc, h_pow_comb, h_pow_comb2]
  gcongr

private lemma log_sq_le_sixteen_sqrt {N : ℕ} (hN : 1 ≤ N) :
    (Real.log (N : ℝ)) ^ 2 ≤ 16 * Real.sqrt (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set r : ℝ := Real.sqrt (Real.sqrt (N : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hN_pos)
  have hr_sq : r ^ 2 = Real.sqrt (N : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hr_fourth : r ^ 4 = (N : ℝ) := by
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (N : ℝ)) ^ 2 := by rw [hr_sq]
      _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have h_log_r : Real.log r ≤ r := by
    linarith [Real.log_le_sub_one_of_pos hr_pos]
  have h_log_N : Real.log (N : ℝ) = 4 * Real.log r := by
    rw [← hr_fourth, Real.log_pow]
    norm_num
  have h_log_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc (Real.log (N : ℝ)) ^ 2 = 16 * (Real.log r) ^ 2 := by
        rw [h_log_N]
        ring
    _ ≤ 16 * r ^ 2 := by
        have : 0 ≤ Real.log r := by linarith
        nlinarith
    _ = 16 * Real.sqrt (N : ℝ) := by rw [hr_sq]

/-- Uniform upper bound on the rescaled kernel difference `N^{l_k - n_k} |g(s, t)|` over the
positive quadrant `s, t > 0` in the interior disk regime `1 ≤ k ≤ M log N`, `n_k ≤ M log N`,
with `l_k = N - ⌊c N⌋ + k` (`GinibreOvercrowdingRMTA2.tex`, Lemma `g maximum`). -/
theorem g_maximum {c M : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hM : 0 < M) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ k ∈ Finset.Icc 1 (Nat.floor (M * Real.log N)),
      ∀ n_k ≤ Nat.floor (M * Real.log N),
      ∀ {s t : ℝ}, 0 < s → 0 < t →
        |(N : ℝ) ^ (N - Nat.floor (c * N) + k - n_k) *
          gKernelDiff N (N - Nat.floor (c * N) + k) n_k s t| ≤
          (n_k : ℝ) / ((N : ℝ) * (1 - c)) *
            (1 + C * (n_k : ℝ) / Real.sqrt ((N - Nat.floor (c * N) + k : ℕ) : ℝ)) := by
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  set K₀ : ℝ := 16 * (28 * M) ^ 2 / (1 - c)
  refine ⟨28, by norm_num, Nat.ceil (K₀ ^ 2) + 2, ?_⟩
  intro N hN k hk n_k hn_k s t hs ht
  rcases Nat.eq_zero_or_pos n_k with rfl | hn_pos
  · simp [gKernelDiff]
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_log_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
  have h_nk_le_log : (n_k : ℝ) ≤ M * Real.log (N : ℝ) :=
    (Nat.cast_le.mpr hn_k).trans (Nat.floor_le (by positivity))
  have h_floor_le : (Nat.floor (c * (N : ℝ)) : ℝ) ≤ c * (N : ℝ) :=
    Nat.floor_le (by positivity)
  have h_cN_lt_N : c * (N : ℝ) < (N : ℝ) := mul_lt_of_lt_one_left hN_pos hc1
  have h_floor_lt_N : Nat.floor (c * (N : ℝ)) ≤ N := by
    rw [← @Nat.cast_le ℝ]
    linarith
  set l_k : ℕ := N - Nat.floor (c * (N : ℝ)) + k
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hl_ge_1cN : (1 - c) * (N : ℝ) ≤ (l_k : ℝ) := by
    have : (l_k : ℝ) = ((N - Nat.floor (c * (N : ℝ)) : ℕ) : ℝ) + (k : ℝ) := by
      simp [l_k, Nat.cast_add]
    rw [this, Nat.cast_sub h_floor_lt_N]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    linarith
  have hl_pos : (0 : ℝ) < (l_k : ℝ) := by positivity
  have h_K0_le_sqrtN : K₀ ≤ Real.sqrt (N : ℝ) := by
    have hK0_nonneg : 0 ≤ K₀ := by positivity
    have h1 : K₀ ^ 2 ≤ (N : ℝ) := by
      have hceil : K₀ ^ 2 ≤ (Nat.ceil (K₀ ^ 2) : ℝ) := Nat.le_ceil _
      have hN_ge : (Nat.ceil (K₀ ^ 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (K₀ ^ 2) ≤ N)
      linarith
    calc K₀ = Real.sqrt (K₀ ^ 2) := (Real.sqrt_sq hK0_nonneg).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
  have h_small : 28 * (n_k : ℝ) ≤ Real.sqrt (l_k : ℝ) := by
    have h_sq_bound : (28 * (n_k : ℝ)) ^ 2 ≤ (l_k : ℝ) := by
      calc (28 * (n_k : ℝ)) ^ 2 ≤ (28 * (M * Real.log (N : ℝ))) ^ 2 := by gcongr
        _ = (28 * M) ^ 2 * (Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ (28 * M) ^ 2 * (16 * Real.sqrt (N : ℝ)) := by
            gcongr
            exact log_sq_le_sixteen_sqrt hN1
        _ = (1 - c) * (K₀ * Real.sqrt (N : ℝ)) := by
            dsimp [K₀]
            field_simp [h1c_pos.ne']
        _ ≤ (1 - c) * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by
            gcongr
        _ = (1 - c) * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
        _ ≤ (l_k : ℝ) := hl_ge_1cN
    calc 28 * (n_k : ℝ) = Real.sqrt ((28 * (n_k : ℝ)) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (l_k : ℝ) := Real.sqrt_le_sqrt h_sq_bound
  have hn_le_lk : n_k ≤ l_k := by
    have h_sqrt_ge1 : 1 ≤ Real.sqrt (l_k : ℝ) := by
      have : (28 : ℝ) ≤ Real.sqrt (l_k : ℝ) := by
        have : (1 : ℝ) ≤ (n_k : ℝ) := Nat.one_le_cast.mpr hn_pos
        linarith
      linarith
    have h_sqrt_le : Real.sqrt (l_k : ℝ) ≤ (l_k : ℝ) := by
      have := mul_le_mul_of_nonneg_left h_sqrt_ge1 (Real.sqrt_nonneg (l_k : ℝ))
      rwa [mul_one, Real.mul_self_sqrt hl_pos.le] at this
    have : (n_k : ℝ) ≤ (l_k : ℝ) := by linarith
    exact Nat.cast_le.mp this
  have h_sub_add : l_k - n_k + n_k = l_k := Nat.sub_add_cancel hn_le_lk
  have h1 := abs_gKernelDiff_le_g1d hN1 hn_le_lk hs ht
  have h2 := g1d_bound_of_large hn_pos (h_sub_add ▸ h_small)
    (mul_pos hN_pos (Real.sqrt_pos.mpr (mul_pos hs ht)))
  rw [h_sub_add] at h2
  have h_final_scale : (n_k : ℝ) / (l_k : ℝ) * (1 + 28 * (n_k : ℝ) / Real.sqrt (l_k : ℝ)) ≤
      (n_k : ℝ) / ((N : ℝ) * (1 - c)) * (1 + 28 * (n_k : ℝ) / Real.sqrt (l_k : ℝ)) := by
    have h_div : (n_k : ℝ) / (l_k : ℝ) ≤ (n_k : ℝ) / ((N : ℝ) * (1 - c)) := by
      refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
      linarith
    gcongr
  exact h1.trans (h2.trans h_final_scale)

end

end Papers.arxiv_2511_12654
