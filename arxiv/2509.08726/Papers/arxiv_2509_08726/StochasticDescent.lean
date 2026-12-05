module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luo Luo, Xue Cui, Tingkai Jia, and Cheng Chen, "Decentralized Stochastic Nonconvex Optimization
under the $(L_0,L_1)$-Smoothness", arXiv:2509.08726, https://arxiv.org/abs/2509.08726,
DOI: 10.1145/3770855.3817843. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2509_08726.Algorithm

/-!
# Stochastic First-Order Oracle and Mini-Batch Variance Bounds

Formalization of Assumption 4 (stochastic first-order oracle) and the deterministic-state
mini-batch gradient variance bounds (`\label{eq:sub-G}`,
`\label{eq:diff-grad-v0}`--`\label{eq:diff-grad-v}`) from Luo Luo, Xue Cui, Tingkai Jia, and
Cheng Chen, *Decentralized Stochastic Nonconvex Optimization under the $(L_0,L_1)$-Smoothness*
(`arXiv:2509.08726`, `sample-sigconf.tex`).

## Main declarations

- `Papers.arxiv_2509_08726.IsStochasticGradOracle`
- `Papers.arxiv_2509_08726.IsStochasticGradOracle.sigma_nonneg`
- `Papers.arxiv_2509_08726.IsStochasticGradOracle.measurable_apply`
- `Papers.arxiv_2509_08726.IsIIDSampleProcess`
- `Papers.arxiv_2509_08726.integral_norm_sq_le_integral_sq`
- `Papers.arxiv_2509_08726.integral_norm_sum_sq_of_iIndepFun`
- `Papers.arxiv_2509_08726.integrable_and_integral_norm_finiteMean_sq_le`
- `Papers.arxiv_2509_08726.integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le`
- `Papers.arxiv_2509_08726.integral_norm_batchGrad_sub_gradVec_le`
- `Papers.arxiv_2509_08726.integral_norm_mean_batchGrad_sub_gradient_le`

## Source correspondence

`sample-sigconf.tex`:
- `\label{asm:sfo}` (lines 233--241): `IsStochasticGradOracle`, `IsIIDSampleProcess`.
- `\label{eq:sub-G}` & `\label{eq:gtp1}` (lines 1161--1189):
  `integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le`,
  `integral_norm_batchGrad_sub_gradVec_le`.
- `\label{eq:diff-grad-v0}`--`\label{eq:diff-grad-v}` (lines 986--1034):
  `integral_norm_mean_batchGrad_sub_gradient_le`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace ENNReal

namespace Papers.arxiv_2509_08726

/-! ### Stochastic First-Order Oracle (Assumption 4) -/

section Oracle

/-- **Assumption 4:** each agent `i : ι` has a local data distribution `D i`
and jointly measurable stochastic gradient oracle `gradF i x z` that is unbiased
(`𝔼_{z ∼ D i}[gradF i x z] = ∇ f_i(x)`) with square-integrable noise bounded in variance by
`σ²` (`σ > 0`). -/
structure IsStochasticGradOracle {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableSpace Ξ]
    (D : ι → Measure Ξ) (f : ι → E → ℝ) (gradF : ι → E → Ξ → E) (σ : ℝ) : Prop where
  sigma_pos : 0 < σ
  meas_gradF : ∀ i, Measurable (Function.uncurry (gradF i))
  integrable : ∀ i x, Integrable (gradF i x) (D i)
  integrable_sq : ∀ i x, Integrable (fun z ↦ ‖gradF i x z - gradient (f i) x‖ ^ 2) (D i)
  unbiased : ∀ i x, (∫ z, gradF i x z ∂(D i)) = gradient (f i) x
  variance_le : ∀ i x, (∫ z, ‖gradF i x z - gradient (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2

theorem IsStochasticGradOracle.sigma_nonneg {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableSpace Ξ]
    {D : ι → Measure Ξ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E} {σ : ℝ}
    (h : IsStochasticGradOracle D f gradF σ) : 0 ≤ σ :=
  h.sigma_pos.le

theorem IsStochasticGradOracle.measurable_apply {ι E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [MeasurableSpace Ξ]
    {D : ι → Measure Ξ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E} {σ : ℝ}
    (h : IsStochasticGradOracle D f gradF σ) (i : ι) (x : E) :
    Measurable (gradF i x) :=
  (h.meas_gradF i).comp (measurable_const.prodMk measurable_id)

/-- An i.i.d. stochastic sample process `ξ : ℕ → ι → Fin b → Ω → Ξ` on a probability space
`(Ω, P)` where sample `(t, i, k)` has law `D i` and all draws across `(t, i, k)` are mutually
independent (`\label{alg:DNSGD}` lines 3 and 9). -/
structure IsIIDSampleProcess {Ω ι Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (P : Measure Ω) (D : ι → Measure Ξ) (b : ℕ)
    (ξ : ℕ → ι → Fin b → Ω → Ξ) : Prop where
  meas : ∀ t i k, Measurable (ξ t i k)
  law : ∀ t i k, P.map (ξ t i k) = D i
  indep : iIndepFun (fun p : ℕ × ι × Fin b ↦ ξ p.1 p.2.1 p.2.2) P

end Oracle

/-! ### Orthogonal Zero-Mean Sums and Mini-Batch Variance Bounds -/

section MiniBatchVariance

private theorem integrable_finset_sum' {α κ F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F]
    (s : Finset κ) {f : κ → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum' {α κ F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset κ) {f : κ → α → F} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem sq_sum_le_card_mul_sum_sq' {κ : Type*} [Fintype κ] (a : κ → ℝ) :
    (∑ i : κ, a i) ^ 2 ≤ (Fintype.card κ : ℝ) * ∑ i : κ, a i ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ i : κ, ∑ j : κ, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i : κ, ∑ j : κ, (a i - a j) ^ 2 =
      2 * (Fintype.card κ : ℝ) * (∑ i : κ, a i ^ 2) - 2 * (∑ i : κ, a i) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- Cauchy-Schwarz inequality on a probability space: `(∫ ω, ‖Z ω‖ ∂P)² ≤ ∫ ω, ‖Z ω‖² ∂P`. -/
theorem integral_norm_sq_le_integral_sq (Z : Ω → E)
    (hZ_meas : AEStronglyMeasurable Z P)
    (hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) P) :
    (∫ ω, ‖Z ω‖ ∂P) ^ 2 ≤ ∫ ω, ‖Z ω‖ ^ 2 ∂P := by
  have hZ_int : Integrable Z P := by
    refine (hZ_sq.add (integrable_const (1 : ℝ))).mono' hZ_meas ?_
    filter_upwards with ω
    simp only [Pi.add_apply]
    nlinarith [norm_nonneg (Z ω), sq_nonneg (‖Z ω‖ - 1)]
  have hnorm_int : Integrable (fun ω ↦ ‖Z ω‖) P := hZ_int.norm
  set c : ℝ := ∫ ω, ‖Z ω‖ ∂P
  have hnonneg : 0 ≤ ∫ ω, (‖Z ω‖ - c) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  have hexp : (fun ω ↦ (‖Z ω‖ - c) ^ 2) =
      fun ω ↦ ‖Z ω‖ ^ 2 - (2 * c) * ‖Z ω‖ + c ^ 2 := by
    ext ω; ring
  have hint1 : Integrable (fun ω ↦ ‖Z ω‖ ^ 2 - (2 * c) * ‖Z ω‖) P :=
    hZ_sq.sub (hnorm_int.const_mul (2 * c))
  rw [hexp, integral_add hint1 (integrable_const (c ^ 2)),
    integral_sub hZ_sq (hnorm_int.const_mul (2 * c)),
    integral_const_mul, integral_const] at hnonneg
  simp only [probReal_univ, one_smul] at hnonneg
  linarith

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
/-- Variance of a finite sum of mutually independent zero-mean Hilbert-space random vectors
equals the sum of their individual expected squared norms. -/
theorem integral_norm_sum_sq_of_iIndepFun {κ : Type*} [Fintype κ]
    {Y : κ → Ω → E} (hindep : iIndepFun Y P)
    (hint : ∀ p, Integrable (Y p) P)
    (hzero : ∀ p, (∫ ω, Y p ω ∂P) = 0)
    (hsq : ∀ p, Integrable (fun ω ↦ ‖Y p ω‖ ^ 2) P) :
    (∫ ω, ‖∑ p : κ, Y p ω‖ ^ 2 ∂P) = ∑ p : κ, ∫ ω, ‖Y p ω‖ ^ 2 ∂P := by
  classical
  have hcross_int : ∀ p q : κ, Integrable (fun ω ↦ ⟪Y p ω, Y q ω⟫_ℝ) P := by
    intro p q
    by_cases hpq : p = q
    · subst hpq
      simpa [real_inner_self_eq_norm_sq] using hsq p
    · exact (hindep.indepFun hpq).integrable_bilin (hint p) (hint q) (innerSL ℝ)
  have hcross_zero : ∀ p q : κ, p ≠ q → (∫ ω, ⟪Y p ω, Y q ω⟫_ℝ ∂P) = 0 := by
    intro p q hpq
    have hbilin := (hindep.indepFun hpq).integral_bilin (hint p) (hint q) (innerSL ℝ)
    change (∫ ω, ((innerSL ℝ) (Y p ω)) (Y q ω) ∂P) = 0
    rw [hbilin]
    simp [hzero p, hzero q]
  have hexp : (fun ω ↦ ‖∑ p : κ, Y p ω‖ ^ 2) =
      fun ω ↦ ∑ p : κ, ∑ q : κ, ⟪Y p ω, Y q ω⟫_ℝ := by
    ext ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [inner_sum]
  rw [hexp, integral_finset_sum' _ fun p _ ↦
    integrable_finset_sum' _ fun q _ ↦ hcross_int p q]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [integral_finset_sum' _ fun q _ ↦ hcross_int p q,
    Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    exact hcross_zero p q hqp.symm
  · intro hp
    exact False.elim (hp (Finset.mem_univ p))

omit [IsProbabilityMeasure P] [SecondCountableTopology E] in
/-- Squared-norm integrability and variance bound for a finite average of mutually independent
zero-mean Hilbert-space random vectors. -/
theorem integrable_and_integral_norm_finiteMean_sq_le {κ : Type*} [Fintype κ]
    [Nonempty κ] {Y : κ → Ω → E} (hindep : iIndepFun Y P)
    (hint : ∀ p, Integrable (Y p) P)
    (hzero : ∀ p, (∫ ω, Y p ω ∂P) = 0)
    (hsq : ∀ p, Integrable (fun ω ↦ ‖Y p ω‖ ^ 2) P)
    {v : ℝ} (hv : ∀ p, (∫ ω, ‖Y p ω‖ ^ 2 ∂P) ≤ v) :
    Integrable (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun p : κ ↦ Y p ω)‖ ^ 2) P ∧
      (∫ ω, ‖TauCeti.finiteMean ℝ (fun p : κ ↦ Y p ω)‖ ^ 2 ∂P) ≤ v / (Fintype.card κ : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hcard_pos : (0 : ℝ) < (Fintype.card κ : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hrew : (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun p : κ ↦ Y p ω)‖ ^ 2) =
      fun ω ↦ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ‖∑ p : κ, Y p ω‖ ^ 2 := by
    ext ω
    rw [TauCeti.finiteMean_eq_inv_smul_sum, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 hcard_pos.le), mul_pow]
  have hint_sum_sq : Integrable (fun ω ↦ ‖∑ p : κ, Y p ω‖ ^ 2) P := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∑ p : κ, Y p ω‖ ^ 2) P := by
      have hm : AEStronglyMeasurable (fun ω ↦ ∑ p : κ, Y p ω) P := by
        have h1 : AEStronglyMeasurable (∑ p ∈ (Finset.univ : Finset κ), Y p) P :=
          Finset.aestronglyMeasurable_sum Finset.univ fun p _ ↦ (hint p).aestronglyMeasurable
        have h2 : (∑ p ∈ (Finset.univ : Finset κ), Y p) = fun ω ↦ ∑ p : κ, Y p ω := by
          ext ω; exact Finset.sum_apply ω Finset.univ Y
        rwa [h2] at h1
      exact (hm.norm).pow 2
    have hdom : Integrable (fun ω ↦ (Fintype.card κ : ℝ) * ∑ p : κ, ‖Y p ω‖ ^ 2) P :=
      (integrable_finset_sum' _ fun p _ ↦ hsq p).const_mul _
    refine hdom.mono' hmeas ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖∑ p : κ, Y p ω‖ ^ 2
        ≤ (∑ p : κ, ‖Y p ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (Fintype.card κ : ℝ) * ∑ p : κ, ‖Y p ω‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq' fun p : κ ↦ ‖Y p ω‖
  refine ⟨?_, ?_⟩
  · rw [hrew]
    exact hint_sum_sq.const_mul _
  · rw [hrew, integral_const_mul,
      integral_norm_sum_sq_of_iIndepFun hindep hint hzero hsq]
    have hsum_le : (∑ p : κ, ∫ ω, ‖Y p ω‖ ^ 2 ∂P) ≤ (Fintype.card κ : ℝ) * v := by
      calc (∑ p : κ, ∫ ω, ‖Y p ω‖ ^ 2 ∂P)
          ≤ ∑ _p : κ, v := Finset.sum_le_sum fun p _ ↦ hv p
        _ = (Fintype.card κ : ℝ) * v := by simp
    calc ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ∑ p : κ, ∫ ω, ‖Y p ω‖ ^ 2 ∂P
        ≤ ((Fintype.card κ : ℝ)⁻¹) ^ 2 * ((Fintype.card κ : ℝ) * v) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = v / (Fintype.card κ : ℝ) := by field_simp [hcard_pos.ne']

omit [IsProbabilityMeasure P] in
/-- **Network stochastic gradient variance bound:** at any deterministic
state `X`, `𝔼[‖G(X; ξ) - ∇ f(X)‖²] ≤ m σ² / b` for `0 < b`. -/
theorem integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le
    {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    {D : ι → Measure Ξ}
    {f : ι → E → ℝ} {gradF : ι → E → Ξ → E} {σ : ℝ}
    (horacle : IsStochasticGradOracle D f gradF σ)
    {b : ℕ} (hb : 0 < b) {ξ : ι → Fin b → Ω → Ξ}
    (hmeas : ∀ i k, Measurable (ξ i k))
    (hlaw : ∀ i k, P.map (ξ i k) = D i)
    (hindep : iIndepFun (fun p : ι × Fin b ↦ ξ p.1 p.2) P)
    (X : PiLp 2 fun _ : ι ↦ E) :
    Integrable (fun ω ↦ ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ^ 2) P ∧
      (∫ ω, ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ^ 2 ∂P) ≤
        (Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have hcoord : ∀ i : ι,
      Integrable (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
        gradient (f i) (X i)‖ ^ 2) P ∧
      (∫ ω, ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
        gradient (f i) (X i)‖ ^ 2 ∂P) ≤ σ ^ 2 / (b : ℝ) := by
    intro i
    let Y : Fin b → Ω → E := fun k ω ↦ gradF i (X i) (ξ i k ω) - gradient (f i) (X i)
    have hY_int : ∀ k, Integrable (Y k) P := fun k ↦ by
      have hint0 : Integrable (fun ω ↦ gradF i (X i) (ξ i k ω)) P :=
        (integrable_map_measure (horacle.measurable_apply i (X i)).aestronglyMeasurable
          (hmeas i k).aemeasurable).1 (by rw [hlaw i k]; exact horacle.integrable i (X i))
      exact hint0.sub (integrable_const _)
    have hY_zero : ∀ k, (∫ ω, Y k ω ∂P) = 0 := fun k ↦ by
      have hint0 : Integrable (fun ω ↦ gradF i (X i) (ξ i k ω)) P :=
        (integrable_map_measure (horacle.measurable_apply i (X i)).aestronglyMeasurable
          (hmeas i k).aemeasurable).1 (by rw [hlaw i k]; exact horacle.integrable i (X i))
      rw [integral_sub hint0 (integrable_const _), integral_const, probReal_univ, one_smul,
        ← integral_map (hmeas i k).aemeasurable
          (horacle.measurable_apply i (X i)).aestronglyMeasurable,
        hlaw i k, horacle.unbiased i (X i), sub_self]
    have hY_sq : ∀ k, Integrable (fun ω ↦ ‖Y k ω‖ ^ 2) P := fun k ↦ by
      have hfm : Measurable (fun z : Ξ ↦ ‖gradF i (X i) z - gradient (f i) (X i)‖ ^ 2) :=
        (((horacle.measurable_apply i (X i)).sub measurable_const).norm).pow_const 2
      exact (integrable_map_measure hfm.aestronglyMeasurable (hmeas i k).aemeasurable).1
        (by rw [hlaw i k]; exact horacle.integrable_sq i (X i))
    have hY_indep : iIndepFun Y P :=
      (hindep.precomp (g := fun k : Fin b ↦ (i, k))
        (fun _ _ h ↦ (Prod.mk.inj h).2)).comp
        (fun _ z ↦ gradF i (X i) z - gradient (f i) (X i))
        (fun _ ↦ (horacle.measurable_apply i (X i)).sub measurable_const)
    have hY_var : ∀ k, (∫ ω, ‖Y k ω‖ ^ 2 ∂P) ≤ σ ^ 2 := fun k ↦ by
      have hfm : Measurable (fun z : Ξ ↦ ‖gradF i (X i) z - gradient (f i) (X i)‖ ^ 2) :=
        (((horacle.measurable_apply i (X i)).sub measurable_const).norm).pow_const 2
      have hmap := integral_map (μ := P) (hmeas i k).aemeasurable hfm.aestronglyMeasurable
      rw [hlaw i k] at hmap
      dsimp only [Y]
      rw [← hmap]
      exact horacle.variance_le i (X i)
    have hmean_rew : (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ Y k ω)) =
        fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
          gradient (f i) (X i) := by
      ext ω
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
      rw [TauCeti.finiteMean_eq_inv_smul_sum, TauCeti.finiteMean_eq_inv_smul_sum]
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul,
        inv_mul_cancel₀ hb_pos.ne', one_smul]
    obtain ⟨hint_i, hle_i⟩ := integrable_and_integral_norm_finiteMean_sq_le
      hY_indep hY_int hY_zero hY_sq hY_var
    have hint_i' : Integrable
        (fun ω ↦ ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
          gradient (f i) (X i)‖ ^ 2) P := by
      simp_rw [← congrFun hmean_rew]; exact hint_i
    have hle_i' : (∫ ω, ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
          gradient (f i) (X i)‖ ^ 2 ∂P) ≤ σ ^ 2 / (Fintype.card (Fin b) : ℝ) := by
      simp_rw [← congrFun hmean_rew]; exact hle_i
    simpa [Fintype.card_fin] using And.intro hint_i' hle_i'
  have hexp : (fun ω ↦ ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
        gradient (f i) (X i)‖ ^ 2 := by
    ext ω
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hexp]
    exact integrable_finset_sum' _ fun i _ ↦ (hcoord i).1
  · rw [hexp, integral_finset_sum' _ fun i _ ↦ (hcoord i).1]
    calc (∑ i : ι, ∫ ω, ‖TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω)) -
            gradient (f i) (X i)‖ ^ 2 ∂P)
        ≤ ∑ _i : ι, σ ^ 2 / (b : ℝ) := Finset.sum_le_sum fun i _ ↦ (hcoord i).2
      _ = (Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring

/-- **Network stochastic gradient L¹ error bound:** at any deterministic
state `X`, `𝔼[‖G(X; ξ) - ∇ f(X)‖] ≤ √m σ / √b` for `0 < b`. -/
theorem integral_norm_batchGrad_sub_gradVec_le
    {ι Ξ : Type*} [Fintype ι] [MeasurableSpace Ξ]
    {D : ι → Measure Ξ}
    {f : ι → E → ℝ} {gradF : ι → E → Ξ → E} {σ : ℝ}
    (horacle : IsStochasticGradOracle D f gradF σ)
    {b : ℕ} (hb : 0 < b) {ξ : ι → Fin b → Ω → Ξ}
    (hmeas : ∀ i k, Measurable (ξ i k))
    (hlaw : ∀ i k, P.map (ξ i k) = D i)
    (hindep : iIndepFun (fun p : ι × Fin b ↦ ξ p.1 p.2) P)
    (X : PiLp 2 fun _ : ι ↦ E) :
    (∫ ω, ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ∂P) ≤
      Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by
  obtain ⟨hsq_int, hsq_le⟩ := integrable_and_integral_norm_batchGrad_sub_gradVec_sq_le
    horacle hb hmeas hlaw hindep X
  have hmeas_diff : AEStronglyMeasurable
      (fun ω ↦ dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X) P := by
    have hm_coord : ∀ i : ι, Measurable
        (fun ω ↦ TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω))) := fun i ↦ by
      simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
      exact measurable_const.smul
        (Finset.measurable_sum _ fun k _ ↦ (horacle.measurable_apply i (X i)).comp (hmeas i k))
    have hm_pi : Measurable (fun ω (i : ι) ↦
        TauCeti.finiteMean ℝ (fun k : Fin b ↦ gradF i (X i) (ξ i k ω))) :=
      Measurable.of_eval hm_coord
    have hcont : Continuous (fun g : ι → E ↦ WithLp.toLp 2 g - gradVec f X) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).sub continuous_const
    exact hcont.comp_aestronglyMeasurable hm_pi.aestronglyMeasurable
  have hcs := integral_norm_sq_le_integral_sq _ hmeas_diff hsq_int
  have hsqrt : (∫ ω, ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ∂P) ≤
      Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) :=
    Real.le_sqrt_of_sq_le (hcs.trans hsq_le)
  calc (∫ ω, ‖dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω) - gradVec f X‖ ∂P)
      ≤ Real.sqrt ((Fintype.card ι : ℝ) * σ ^ 2 / (b : ℝ)) := hsqrt
    _ = Real.sqrt (Fintype.card ι) * σ / Real.sqrt b := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq horacle.sigma_nonneg]

/-- **Mean stochastic gradient error bound (`\label{eq:diff-grad-v0}`--`\label{eq:diff-grad-v}`):**
at any deterministic state `X` satisfying `L₁ * ‖X i - \bar{x}‖ ≤ 1`,
`𝔼[‖∇ f(\bar{x}) - \bar{g}(X; ξ)‖] ≤`
`√(2/m) (M₀ + M₁ ‖∇ f(\bar{x})‖) ‖X - 1 \bar{x}‖ + σ / √(mb)`. -/
theorem integral_norm_mean_batchGrad_sub_gradient_le
    {ι Ξ : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ξ]
    {D : ι → Measure Ξ}
    {L₀ L₁ ζ σ : ℝ} {f : ι → E → ℝ} {gradF : ι → E → Ξ → E}
    (hf : ∀ i, Optimization.IsLocalL0L1Smooth L₀ L₁ (f i))
    [HasBoundedGradDissimilarity f ζ]
    (horacle : IsStochasticGradOracle D f gradF σ)
    {b : ℕ} (hb : 0 < b) {ξ : ι → Fin b → Ω → Ξ}
    (hmeas : ∀ i k, Measurable (ξ i k))
    (hlaw : ∀ i k, P.map (ξ i k) = D i)
    (hindep : iIndepFun (fun p : ι × Fin b ↦ ξ p.1 p.2) P)
    (X : PiLp 2 fun _ : ι ↦ E)
    (hrad : ∀ i : ι, L₁ * ‖X i - TauCeti.finiteMean ℝ X‖ ≤ 1) :
    let xbar := TauCeti.finiteMean ℝ X
    let M₀ := Real.sqrt (2 * (L₀ ^ 2 + L₁ ^ 2 * ζ ^ 2))
    let M₁ := Real.sqrt 2 * L₁
    (∫ ω, ‖gradient (globalObj f) xbar -
        TauCeti.finiteMean ℝ (dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω))‖ ∂P) ≤
      Real.sqrt (2 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
  intro xbar M₀ M₁
  have hglob := prop_global_l0l1 hf (ζ := ζ)
  have hL₀_nn : 0 ≤ L₀ := (hf (Classical.arbitrary ι)).nonneg_left
  have hL₁_nn : 0 ≤ L₁ := hglob.nonneg_right
  have hζ_nn : 0 ≤ ζ := HasBoundedGradDissimilarity.nonneg (f := f) (ζ := ζ)
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  let detBias : E := TauCeti.finiteMean ℝ (fun i : ι ↦ gradient (f i) xbar - gradient (f i) (X i))
  let stochNoise : Ω → E := fun ω ↦
    TauCeti.finiteMean ℝ (fun p : ι × Fin b ↦
      gradF p.1 (X p.1) (ξ p.1 p.2 ω) - gradient (f p.1) (X p.1))
  have hsplit : ∀ ω, gradient (globalObj f) xbar -
      TauCeti.finiteMean ℝ (dnsgdBatchGrad gradF X b (fun i k ↦ ξ i k ω)) =
      detBias - stochNoise ω := by
    intro ω
    rw [gradient_globalObj (fun i ↦ (hf i).differentiable.differentiableAt)]
    simp only [detBias, stochNoise, dnsgdBatchGrad_def]
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum]
    simp only [Fintype.card_prod, Nat.cast_mul, mul_inv_rev, Fintype.sum_prod_type,
      Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, smul_smul,
      mul_comm (Fintype.card ι : ℝ)⁻¹ (Fintype.card (Fin b) : ℝ)⁻¹]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]
    abel
  have hbias_sq : ‖detBias‖ ^ 2 ≤
      (1 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 := by
    have h1 : ‖detBias‖ ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2 := by
      dsimp only [detBias]
      rw [TauCeti.finiteMean_eq_inv_smul_sum, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.2 hcard_pos.le), mul_pow]
      have hcs_sum : (∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖) ^ 2 ≤
          (Fintype.card ι : ℝ) * ∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2 :=
        sq_sum_le_card_mul_sum_sq' fun i : ι ↦ ‖gradient (f i) xbar - gradient (f i) (X i)‖
      calc ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
            ‖∑ i : ι, (gradient (f i) xbar - gradient (f i) (X i))‖ ^ 2
          ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
              (∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2) (sq_nonneg _)
        _ ≤ ((Fintype.card ι : ℝ)⁻¹) ^ 2 *
              ((Fintype.card ι : ℝ) * ∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs_sum (sq_nonneg _)
        _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2 := by
            field_simp [hcard_pos.ne']
    have hcoord_sq : ∀ i : ι,
        ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2 ≤
          (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 * ‖X i - xbar‖ ^ 2 := by
      intro i
      have hrad_i : L₁ * ‖xbar - X i‖ ≤ 1 := by simpa [norm_sub_rev] using hrad i
      have hlip := (hf i).norm_gradient_sub_le hrad_i
      rw [norm_sub_rev xbar (X i)] at hlip
      have hdiss : ‖gradient (f i) xbar‖ ≤ ‖gradient (globalObj f) xbar‖ + ζ := by
        have htri : ‖gradient (f i) xbar‖ ≤
            ‖gradient (f i) xbar - gradient (globalObj f) xbar‖ +
              ‖gradient (globalObj f) xbar‖ := by
          simpa [sub_add_cancel] using
            norm_add_le (gradient (f i) xbar - gradient (globalObj f) xbar)
              (gradient (globalObj f) xbar)
        linarith [HasBoundedGradDissimilarity.norm_gradient_sub_le (f := f) (ζ := ζ) i xbar]
      have hcoef_sq : (L₀ + L₁ * ‖gradient (f i) xbar‖) ^ 2 ≤
          (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 := by
        have hM0_ge : L₀ + L₁ * ζ ≤ M₀ := by
          have hsq_le : (L₀ + L₁ * ζ) ^ 2 ≤ M₀ ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            nlinarith [sq_nonneg (L₀ - L₁ * ζ)]
          nlinarith [Real.sqrt_nonneg (2 * (L₀ ^ 2 + L₁ ^ 2 * ζ ^ 2))]
        have hM1_ge : L₁ ≤ M₁ := by
          dsimp only [M₁]
          have : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]
            exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith
        have hlin_le : L₀ + L₁ * ‖gradient (f i) xbar‖ ≤
            M₀ + M₁ * ‖gradient (globalObj f) xbar‖ := by
          nlinarith [norm_nonneg (gradient (globalObj f) xbar)]
        exact pow_le_pow_left₀ (by positivity) hlin_le 2
      calc ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2
          ≤ ((L₀ + L₁ * ‖gradient (f i) xbar‖) * ‖X i - xbar‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = (L₀ + L₁ * ‖gradient (f i) xbar‖) ^ 2 * ‖X i - xbar‖ ^ 2 := by ring
        _ ≤ (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 * ‖X i - xbar‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef_sq (sq_nonneg _)
    have hsum_X : ∑ i : ι, ‖X i - xbar‖ ^ 2 = ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 := by
      have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : ι ↦ E) (X - WithLp.toLp 2 (fun _ ↦ xbar))
      simpa [PiLp.sub_apply, PiLp.toLp_apply] using h.symm
    calc ‖detBias‖ ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (f i) xbar - gradient (f i) (X i)‖ ^ 2 := h1
      _ ≤ (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 * ‖X i - xbar‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcoord_sq i)
            (inv_nonneg.2 hcard_pos.le)
      _ = (1 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
            ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 := by
          rw [← Finset.mul_sum, hsum_X]
          ring
  let Y : ι × Fin b → Ω → E := fun p ω ↦ gradF p.1 (X p.1) (ξ p.1 p.2 ω) - gradient (f p.1) (X p.1)
  have hY_int : ∀ p, Integrable (Y p) P := fun p ↦ by
    have hint0 : Integrable (fun ω ↦ gradF p.1 (X p.1) (ξ p.1 p.2 ω)) P :=
      (integrable_map_measure (horacle.measurable_apply p.1 (X p.1)).aestronglyMeasurable
        (hmeas p.1 p.2).aemeasurable).1 (by rw [hlaw p.1 p.2]; exact horacle.integrable p.1 (X p.1))
    exact hint0.sub (integrable_const _)
  have hY_zero : ∀ p, (∫ ω, Y p ω ∂P) = 0 := fun p ↦ by
    have hint0 : Integrable (fun ω ↦ gradF p.1 (X p.1) (ξ p.1 p.2 ω)) P :=
      (integrable_map_measure (horacle.measurable_apply p.1 (X p.1)).aestronglyMeasurable
        (hmeas p.1 p.2).aemeasurable).1 (by rw [hlaw p.1 p.2]; exact horacle.integrable p.1 (X p.1))
    rw [integral_sub hint0 (integrable_const _), integral_const, probReal_univ, one_smul,
      ← integral_map (hmeas p.1 p.2).aemeasurable
        (horacle.measurable_apply p.1 (X p.1)).aestronglyMeasurable,
      hlaw p.1 p.2, horacle.unbiased p.1 (X p.1), sub_self]
  have hY_sq : ∀ p, Integrable (fun ω ↦ ‖Y p ω‖ ^ 2) P := fun p ↦ by
    have hfm : Measurable (fun z : Ξ ↦ ‖gradF p.1 (X p.1) z - gradient (f p.1) (X p.1)‖ ^ 2) :=
      (((horacle.measurable_apply p.1 (X p.1)).sub measurable_const).norm).pow_const 2
    exact (integrable_map_measure hfm.aestronglyMeasurable (hmeas p.1 p.2).aemeasurable).1
      (by rw [hlaw p.1 p.2]; exact horacle.integrable_sq p.1 (X p.1))
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun p z ↦ gradF p.1 (X p.1) z - gradient (f p.1) (X p.1))
      (fun p ↦ (horacle.measurable_apply p.1 (X p.1)).sub measurable_const)
  have hY_var : ∀ p, (∫ ω, ‖Y p ω‖ ^ 2 ∂P) ≤ σ ^ 2 := fun p ↦ by
    have hfm : Measurable
        (fun z : Ξ ↦ ‖gradF p.1 (X.ofLp p.1) z - gradient (f p.1) (X.ofLp p.1)‖ ^ 2) :=
      (((horacle.measurable_apply p.1 (X.ofLp p.1)).sub measurable_const).norm).pow_const 2
    have hmap := integral_map (μ := P) (hmeas p.1 p.2).aemeasurable hfm.aestronglyMeasurable
    rw [hlaw p.1 p.2] at hmap
    change (∫ ω,
      ‖gradF p.1 (X.ofLp p.1) (ξ p.1 p.2 ω) - gradient (f p.1) (X.ofLp p.1)‖ ^ 2 ∂P) ≤ σ ^ 2
    rw [← hmap]
    exact horacle.variance_le p.1 (X.ofLp p.1)
  obtain ⟨hstoch_sq_int, hstoch_sq_le⟩ := integrable_and_integral_norm_finiteMean_sq_le
    hY_indep hY_int hY_zero hY_sq hY_var
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.card_fin] at hstoch_sq_le
  have hstoch_int : Integrable stochNoise P := by
    have heq : stochNoise = fun ω ↦
        (Fintype.card (ι × Fin b) : ℝ)⁻¹ • ∑ p : ι × Fin b, Y p ω := by
      ext ω; exact TauCeti.finiteMean_eq_inv_smul_sum _
    rw [heq]
    exact (integrable_finset_sum' _ fun p _ ↦ hY_int p).smul _
  have hstoch_zero : (∫ ω, stochNoise ω ∂P) = 0 := by
    have heq : stochNoise = fun ω ↦
        (Fintype.card (ι × Fin b) : ℝ)⁻¹ • ∑ p : ι × Fin b, Y p ω := by
      ext ω; exact TauCeti.finiteMean_eq_inv_smul_sum _
    rw [heq, integral_smul, integral_finset_sum' _ fun p _ ↦ hY_int p]
    simp [hY_zero]
  have htot_sq_int : Integrable (fun ω ↦ ‖detBias - stochNoise ω‖ ^ 2) P := by
    have hmeas_tot : AEStronglyMeasurable (fun ω ↦ ‖detBias - stochNoise ω‖ ^ 2) P :=
      ((aestronglyMeasurable_const.sub hstoch_int.aestronglyMeasurable).norm).pow 2
    have hdom : Integrable (fun ω ↦ 2 * ‖detBias‖ ^ 2 + 2 * ‖stochNoise ω‖ ^ 2) P :=
      (integrable_const _).add (hstoch_sq_int.const_mul 2)
    refine hdom.mono' hmeas_tot ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc ‖detBias - stochNoise ω‖ ^ 2
        ≤ (‖detBias‖ + ‖stochNoise ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
      _ ≤ 2 * ‖detBias‖ ^ 2 + 2 * ‖stochNoise ω‖ ^ 2 := by
          nlinarith [sq_nonneg (‖detBias‖ - ‖stochNoise ω‖)]
  have htot_sq_le : (∫ ω, ‖detBias - stochNoise ω‖ ^ 2 ∂P) ≤
      (Real.sqrt (2 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))) ^ 2 := by
    let A : ℝ := Real.sqrt (2 / (Fintype.card ι : ℝ)) *
      (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) * ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖
    let B : ℝ := σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))
    have hA_nn : 0 ≤ A := by positivity
    have hB_nn : 0 ≤ B := div_nonneg horacle.sigma_nonneg (Real.sqrt_nonneg _)
    have hA_sq : A ^ 2 = 2 * ((1 / (Fintype.card ι : ℝ)) *
        (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2) := by
      dsimp only [A]
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    have hB_sq : B ^ 2 = σ ^ 2 / ((Fintype.card ι : ℝ) * (b : ℝ)) := by
      dsimp only [B]
      rw [div_pow, Real.sq_sqrt (by positivity)]
    have hinner_int : Integrable (fun ω ↦ ⟪detBias, stochNoise ω⟫_ℝ) P :=
      (innerSL ℝ detBias).integrable_comp hstoch_int
    have hinner_zero : (∫ ω, ⟪detBias, stochNoise ω⟫_ℝ ∂P) = 0 := by
      have hcomm := (innerSL ℝ detBias).integral_comp_comm hstoch_int
      change (∫ ω, ⟪detBias, stochNoise ω⟫_ℝ ∂P) = ⟪detBias, ∫ ω, stochNoise ω ∂P⟫_ℝ at hcomm
      rw [hcomm, hstoch_zero, inner_zero_right]
    have horth : (∫ ω, ‖detBias - stochNoise ω‖ ^ 2 ∂P) =
        ‖detBias‖ ^ 2 + (∫ ω, ‖stochNoise ω‖ ^ 2 ∂P) := by
      have h1 : Integrable (fun ω ↦ ‖detBias‖ ^ 2 - 2 * ⟪detBias, stochNoise ω⟫_ℝ) P :=
        (integrable_const _).sub (hinner_int.const_mul 2)
      have h2 : Integrable (fun ω ↦ ‖stochNoise ω‖ ^ 2) P := hstoch_sq_int
      have hexp_sq : (fun ω ↦ ‖detBias - stochNoise ω‖ ^ 2) =
          fun ω ↦ (‖detBias‖ ^ 2 - 2 * ⟪detBias, stochNoise ω⟫_ℝ) + ‖stochNoise ω‖ ^ 2 := by
        ext ω; exact norm_sub_sq_real detBias (stochNoise ω)
      rw [hexp_sq, integral_add h1 h2,
        integral_sub (integrable_const _) (hinner_int.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, hinner_zero]
      ring
    calc (∫ ω, ‖detBias - stochNoise ω‖ ^ 2 ∂P)
        = ‖detBias‖ ^ 2 + (∫ ω, ‖stochNoise ω‖ ^ 2 ∂P) := horth
      _ ≤ (1 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
            ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 +
          σ ^ 2 / ((Fintype.card ι : ℝ) * (b : ℝ)) :=
          add_le_add hbias_sq hstoch_sq_le
      _ ≤ A ^ 2 + B ^ 2 := by
          have h1 : (1 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
              ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 ≤ A ^ 2 := by
            have : 0 ≤ (1 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) ^ 2 *
                ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ ^ 2 := by positivity
            linarith
          linarith
      _ ≤ (A + B) ^ 2 := by nlinarith [mul_nonneg hA_nn hB_nn]
  have hm_tot : AEStronglyMeasurable (fun ω ↦ detBias - stochNoise ω) P :=
    aestronglyMeasurable_const.sub hstoch_int.aestronglyMeasurable
  have hcs := integral_norm_sq_le_integral_sq _ hm_tot htot_sq_int
  have hbound : (∫ ω, ‖detBias - stochNoise ω‖ ∂P) ≤
      Real.sqrt (2 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) := by
    have hAB_nn : 0 ≤ Real.sqrt (2 / (Fintype.card ι : ℝ)) *
        (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) *
        ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
        σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ)) :=
      add_nonneg (by positivity) (div_nonneg horacle.sigma_nonneg (Real.sqrt_nonneg _))
    have hsq_both : (∫ ω, ‖detBias - stochNoise ω‖ ∂P) ^ 2 ≤
        (Real.sqrt (2 / (Fintype.card ι : ℝ)) * (M₀ + M₁ * ‖gradient (globalObj f) xbar‖) *
          ‖X - WithLp.toLp 2 (fun _ ↦ xbar)‖ +
          σ / Real.sqrt ((Fintype.card ι : ℝ) * (b : ℝ))) ^ 2 :=
      hcs.trans htot_sq_le
    nlinarith [hAB_nn]
  simpa only [hsplit] using hbound

end MiniBatchVariance

end Papers.arxiv_2509_08726
