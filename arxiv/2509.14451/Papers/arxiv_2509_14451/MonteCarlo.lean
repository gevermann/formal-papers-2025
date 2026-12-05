module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuya Kawamata, Kosuke Mitarai, Keisuke
   Fujii, "Quasi-Monte Carlo Method for Linear Combination Unitaries via Classical
   Post-Processing", arXiv:2509.14451, https://arxiv.org/abs/2509.14451. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Papers.arxiv_2509_14451.HadamardTest

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LCU-CPP via the Monte Carlo Method (MC)

This module formalizes the Monte Carlo LCU-CPP estimator and its exact expectation and variance
error analysis from Section II.B (`sec:mc`, `main.tex:194-213`) and Appendix B (`ap:mc`,
`main.tex:825-887`) of Kawamata–Mitarai–Fujii (`arXiv:2509.14451`).

## Main definitions

* `Papers.arxiv_2509_14451.pdfMeasure`: the probability measure on a measurable region `V`
  induced by a nonnegative normalized probability density function `f`.
* `Papers.arxiv_2509_14451.hadamardSampleKernel`: the Markov kernel mapping a parameter `t`
  to the law of `M` i.i.d. Hadamard test outcomes with expectation `g t`.
* `Papers.arxiv_2509_14451.mcSingleMeasure`, `Papers.arxiv_2509_14451.mcMeasure`: the
  hierarchical product probability spaces for one sample `(t, s₁, …, s_M)` and `K` i.i.d.
  samples of the MC-LCU-CPP estimator.
* `Papers.arxiv_2509_14451.mcSingleEstimator`, `Papers.arxiv_2509_14451.mcEstimator`:
  the single-point average $\tilde{\nu}^{\mathrm{mc}}$ and overall MC estimator
  $\nu^{\mathrm{mc}} = \frac{1}{K}\sum_{k=1}^K \nu_k^{\mathrm{mc}}$.
* `Papers.arxiv_2509_14451.mcHtConst`, `Papers.arxiv_2509_14451.mcNiConst`: the Hadamard
  test and numerical integration variance constants $C^{\mathrm{mc,ht}}$ and
  $C^{\mathrm{mc,ni}}$ (`main.tex:208-209`).

## Main results

* `Papers.arxiv_2509_14451.mcSingleEstimator_expectation`,
  `Papers.arxiv_2509_14451.mcEstimator_expectation`: unbiasedness of
  $\tilde{\nu}^{\mathrm{mc}}$ and $\nu^{\mathrm{mc}}$ (`main.tex:203, 845`).
* `Papers.arxiv_2509_14451.mcSingleEstimator_variance`,
  `Papers.arxiv_2509_14451.mcEstimator_variance`: exact variance decomposition
  $\mathrm{Var}[\nu^{\mathrm{mc}}] = C^{\mathrm{mc,ht}}/(MK) + C^{\mathrm{mc,ni}}/K$
  (`main.tex:204, 881, 885`).
* `Papers.arxiv_2509_14451.mcEstimator_lcu_analysis`: density-form LCU-CPP specialization
  matching Section II.B Eqs. (203)–(209).
-/

public section

namespace Papers.arxiv_2509_14451

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix.Norms.L2Operator ENNReal

/-! ### Probability measure from a density function on a region `V` -/

/-- The measure on `α` with density `f` restricted to `V`, i.e.
`(μ.restrict V).withDensity (fun t ↦ ENNReal.ofReal (f t))`. -/
noncomputable def pdfMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α) (V : Set α)
    (f : α → ℝ) : Measure α :=
  (μ.restrict V).withDensity fun t ↦ ENNReal.ofReal (f t)

/-! ### Hadamard test Markov kernel -/

/-- The Markov kernel mapping a parameter `t : α` to the distribution of `M` independent
Hadamard test outcomes with expectation `g t`. -/
noncomputable def hadamardSampleKernel {α : Type*} [MeasurableSpace α] (M : ℕ)
    (g : α → ℝ) (hg : Measurable g) : ProbabilityTheory.Kernel α (Fin M → ℝ) where
  toFun t := hadamardSampleMeasure M (g t)
  measurable' := (measurable_hadamardSampleMeasure M).comp hg

/-- `hadamardSampleKernel` is a Markov kernel. -/
instance instIsMarkovKernelHadamardSampleKernel {α : Type*} [MeasurableSpace α] (M : ℕ)
    (g : α → ℝ) (hg : Measurable g) :
    ProbabilityTheory.IsMarkovKernel (hadamardSampleKernel M g hg) where
  isProbabilityMeasure t := by
    change IsProbabilityMeasure (hadamardSampleMeasure M (g t))
    infer_instance

/-! ### Monte Carlo LCU-CPP probability spaces and estimators -/

/-- The joint probability measure on `α × (Fin M → ℝ)` for a single MC sample point `t ~ μ`
followed by `M` independent Hadamard test measurements `s₁, …, s_M ~ F_{g(t)}`. -/
noncomputable def mcSingleMeasure {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (M : ℕ) (g : α → ℝ) (hg : Measurable g) : Measure (α × (Fin M → ℝ)) :=
  μ ⊗ₘ hadamardSampleKernel M g hg

/-- `mcSingleMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureMcSingleMeasure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (M : ℕ) (g : α → ℝ) (hg : Measurable g) :
    IsProbabilityMeasure (mcSingleMeasure μ M g hg) := by
  unfold mcSingleMeasure
  infer_instance

/-- The product probability measure for `K` i.i.d. MC samples `(t_k, s_{k,1}, …, s_{k,M})`. -/
noncomputable def mcMeasure {α : Type*} [MeasurableSpace α] (K : ℕ) (μ : Measure α)
    (M : ℕ) (g : α → ℝ) (hg : Measurable g) : Measure (Fin K → α × (Fin M → ℝ)) :=
  Measure.pi fun _ : Fin K ↦ mcSingleMeasure μ M g hg

/-- `mcMeasure` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureMcMeasure {α : Type*} [MeasurableSpace α] (K : ℕ)
    (μ : Measure α) [IsProbabilityMeasure μ] (M : ℕ) (g : α → ℝ) (hg : Measurable g) :
    IsProbabilityMeasure (mcMeasure K μ M g hg) := by
  unfold mcMeasure
  infer_instance

/-- Single-sample MC estimator
$\tilde{\nu}^{\mathrm{mc}} = \frac{1}{M}\sum_{m=1}^M s_m(\mathbf{t})$
(Appendix B, `main.tex:850`). -/
noncomputable def mcSingleEstimator {α : Type*} (M : ℕ) (ω : α × (Fin M → ℝ)) : ℝ :=
  sampleMean M ω.2

/-- Overall $K$-sample MC-LCU-CPP estimator
$\nu^{\mathrm{mc}} = \frac{1}{K}\sum_{k=1}^K \nu_k^{\mathrm{mc}}$
(Sec. II.B `main.tex:200`, Appendix B `main.tex:830`). -/
noncomputable def mcEstimator {α : Type*} (K M : ℕ) (ω : Fin K → α × (Fin M → ℝ)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, mcSingleEstimator M (ω k)

private lemma hadamardSampleMeasure_ae_abs_sampleMean_le_one (M : ℕ) (x : ℝ) :
    ∀ᵐ s ∂hadamardSampleMeasure M x, |sampleMean M s| ≤ 1 := by
  filter_upwards [hadamardSampleMeasure_ae_abs_le_one M x] with s hs
  exact abs_sampleMean_le_of_forall_abs_le zero_le_one hs

/-- `mcSingleEstimator M` is measurable. -/
@[fun_prop]
theorem measurable_mcSingleEstimator {α : Type*} [MeasurableSpace α] (M : ℕ) :
    Measurable (mcSingleEstimator (α := α) M) :=
  (measurable_sampleMean M).comp measurable_snd

/-- `mcSingleEstimator M` is bounded in magnitude by `1` a.e. under `mcSingleMeasure`. -/
theorem ae_abs_mcSingleEstimator_le_one {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (M : ℕ) (g : α → ℝ) (hg : Measurable g) :
    ∀ᵐ ω ∂mcSingleMeasure μ M g hg, |mcSingleEstimator M ω| ≤ 1 := by
  have hm : MeasurableSet {ω : α × (Fin M → ℝ) | |mcSingleEstimator M ω| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_mcSingleEstimator M))
      measurable_const
  rw [mcSingleMeasure, Measure.ae_compProd_iff hm]
  exact Filter.Eventually.of_forall fun t ↦
    hadamardSampleMeasure_ae_abs_sampleMean_le_one M (g t)

/-- `mcSingleEstimator M` belongs to `L^2(mcSingleMeasure μ M g hg)`. -/
theorem memLp_mcSingleEstimator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (M : ℕ) (g : α → ℝ) (hg : Measurable g) :
    MemLp (mcSingleEstimator M) 2 (mcSingleMeasure μ M g hg) := by
  refine MemLp.of_bound (measurable_mcSingleEstimator M).aestronglyMeasurable 1 ?_
  filter_upwards [ae_abs_mcSingleEstimator_le_one μ M g hg] with ω hω
  simpa [Real.norm_eq_abs] using hω

/-- **Expected value of single-sample MC estimator** (Appendix B, `main.tex:845`):
$\mathrm{Ex}[\tilde{\nu}^{\mathrm{mc}}] = \int g(\mathbf{t})\, d\mu(\mathbf{t})$. -/
theorem mcSingleEstimator_expectation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {M : ℕ} (hM : M ≠ 0)
    {g : α → ℝ} (hg : Measurable g) (hg_bdd : ∀ᵐ t ∂μ, g t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, mcSingleEstimator M ω ∂mcSingleMeasure μ M g hg = ∫ t, g t ∂μ := by
  have hint : Integrable (mcSingleEstimator M) (mcSingleMeasure μ M g hg) :=
    (memLp_mcSingleEstimator μ M g hg).integrable one_le_two
  rw [mcSingleMeasure, Measure.integral_compProd hint]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hg_bdd] with t ht
  exact hadamardSampleMean_expectation hM ht

/-- Second moment of a single MC sample:
$\mathrm{Ex}[(\tilde{\nu}^{\mathrm{mc}})^2] = \frac{1}{M}(1 - \int g^2\, d\mu) +
\int g^2\, d\mu$. -/
theorem mcSingleEstimator_secondMoment {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {M : ℕ} (hM : M ≠ 0)
    {g : α → ℝ} (hg : Measurable g) (hg_bdd : ∀ᵐ t ∂μ, g t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, (mcSingleEstimator M ω) ^ 2 ∂mcSingleMeasure μ M g hg =
      (1 - ∫ t, g t ^ 2 ∂μ) / (M : ℝ) + ∫ t, g t ^ 2 ∂μ := by
  have hmem := memLp_mcSingleEstimator μ M g hg
  have hint2 : Integrable (fun ω ↦ (mcSingleEstimator M ω) ^ 2) (mcSingleMeasure μ M g hg) :=
    (memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem
  have hg2_int : Integrable (fun t ↦ g t ^ 2) μ := by
    refine Integrable.of_bound (hg.pow_const 2).aestronglyMeasurable 1 ?_
    filter_upwards [hg_bdd] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [ht.1, ht.2]
  rw [mcSingleMeasure, Measure.integral_compProd hint2]
  have hinner : ∀ᵐ t ∂μ,
      ∫ s, (sampleMean M s) ^ 2 ∂hadamardSampleMeasure M (g t) =
        (1 - g t ^ 2) / (M : ℝ) + g t ^ 2 := by
    filter_upwards [hg_bdd] with t ht
    have hvar := hadamardSampleMean_variance hM ht
    have hexp := hadamardSampleMean_expectation hM ht
    rw [ProbabilityTheory.variance_eq_sub
      (memLp_sampleMean_hadamardSampleMeasure M (g t))] at hvar
    change (∫ s, (sampleMean M s) ^ 2 ∂hadamardSampleMeasure M (g t)) -
      (∫ s, sampleMean M s ∂hadamardSampleMeasure M (g t)) ^ 2 = (1 - g t ^ 2) / (M : ℝ) at hvar
    rw [hexp] at hvar
    linarith
  have heq : ∫ t, (∫ s, (mcSingleEstimator M (t, s)) ^ 2 ∂(hadamardSampleKernel M g hg) t) ∂μ =
      ∫ t, ((1 - g t ^ 2) / (M : ℝ) + g t ^ 2) ∂μ :=
    MeasureTheory.integral_congr_ae hinner
  rw [heq]
  have h1 : Integrable (fun t ↦ (1 - g t ^ 2) / (M : ℝ)) μ :=
    ((integrable_const (1 : ℝ)).sub hg2_int).div_const (M : ℝ)
  rw [MeasureTheory.integral_add h1 hg2_int, MeasureTheory.integral_div,
    MeasureTheory.integral_sub (integrable_const (1 : ℝ)) hg2_int,
    MeasureTheory.integral_const, probReal_univ, one_smul]

/-- **Variance of a single MC sample** (Appendix B, Eq. `eq:law-of-total-variance`–(881),
`main.tex:853-881`):
$\mathrm{Var}[\tilde{\nu}^{\mathrm{mc}}] = \frac{1}{M}(1 - \int g^2\, d\mu) +
(\int g^2\, d\mu - (\int g\, d\mu)^2)$. -/
theorem mcSingleEstimator_variance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {M : ℕ} (hM : M ≠ 0)
    {g : α → ℝ} (hg : Measurable g) (hg_bdd : ∀ᵐ t ∂μ, g t ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (mcSingleEstimator M) (mcSingleMeasure μ M g hg) =
      (1 - ∫ t, g t ^ 2 ∂μ) / (M : ℝ) +
      ((∫ t, g t ^ 2 ∂μ) - (∫ t, g t ∂μ) ^ 2) := by
  rw [ProbabilityTheory.variance_eq_sub (memLp_mcSingleEstimator μ M g hg)]
  change (∫ ω, (mcSingleEstimator M ω) ^ 2 ∂mcSingleMeasure μ M g hg) -
    (∫ ω, mcSingleEstimator M ω ∂mcSingleMeasure μ M g hg) ^ 2 = _
  rw [mcSingleEstimator_secondMoment hM hg hg_bdd,
    mcSingleEstimator_expectation hM hg hg_bdd]
  ring

/-- **Expected value of the $K$-sample MC estimator** (Sec. II.B `main.tex:203`,
Appendix B `main.tex:845`): $\mathrm{Ex}[\nu^{\mathrm{mc}}] = \int g(\mathbf{t})\, d\mu$. -/
theorem mcEstimator_expectation {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {K M : ℕ} (hK : K ≠ 0) (hM : M ≠ 0)
    {g : α → ℝ} (hg : Measurable g) (hg_bdd : ∀ᵐ t ∂μ, g t ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, mcEstimator K M ω ∂mcMeasure K μ M g hg = ∫ t, g t ∂μ := by
  have hmem_k : ∀ k : Fin K,
      MemLp (fun ω : Fin K → α × (Fin M → ℝ) ↦ mcSingleEstimator M (ω k)) 2
        (mcMeasure K μ M g hg) := fun k ↦
    (memLp_mcSingleEstimator μ M g hg).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ mcSingleMeasure μ M g hg) k)
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun ω : Fin K → α × (Fin M → ℝ) ↦ mcSingleEstimator M (ω k))
        (mcMeasure K μ M g hg) := fun k _ ↦ (hmem_k k).integrable one_le_two
  have hcoord : ∀ k : Fin K,
      ∫ ω, mcSingleEstimator M (ω k) ∂mcMeasure K μ M g hg = ∫ t, g t ∂μ := fun k ↦ by
    have hmp := MeasureTheory.measurePreserving_eval
      (fun _ : Fin K ↦ mcSingleMeasure μ M g hg) k
    have hmap : Measure.map (fun ω : Fin K → α × (Fin M → ℝ) ↦ ω k) (mcMeasure K μ M g hg) =
        mcSingleMeasure μ M g hg := hmp.map_eq
    have heq : ∫ ω, mcSingleEstimator M (ω k) ∂mcMeasure K μ M g hg =
        ∫ z, mcSingleEstimator M z ∂mcSingleMeasure μ M g hg := by
      have him := MeasureTheory.integral_map (μ := mcMeasure K μ M g hg)
        (φ := fun ω : Fin K → α × (Fin M → ℝ) ↦ ω k) (f := mcSingleEstimator M)
        (measurable_pi_apply k).aemeasurable
        (measurable_mcSingleEstimator M).aestronglyMeasurable
      rw [hmap] at him
      exact him.symm
    exact heq.trans (mcSingleEstimator_expectation hM hg hg_bdd)
  simp only [mcEstimator, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum _ hint_k, hcoord, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  field_simp [hK']

/-- **Variance of the $K$-sample MC estimator** (Sec. II.B `main.tex:204`, Appendix B
`main.tex:885`):
$\mathrm{Var}[\nu^{\mathrm{mc}}] = \frac{1 - \int g^2\, d\mu}{M K} +
\frac{\int g^2\, d\mu - (\int g\, d\mu)^2}{K}$. -/
theorem mcEstimator_variance {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {K M : ℕ} (hK : K ≠ 0) (hM : M ≠ 0)
    {g : α → ℝ} (hg : Measurable g) (hg_bdd : ∀ᵐ t ∂μ, g t ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (mcEstimator K M) (mcMeasure K μ M g hg) =
      (1 - ∫ t, g t ^ 2 ∂μ) / ((M : ℝ) * (K : ℝ)) +
      ((∫ t, g t ^ 2 ∂μ) - (∫ t, g t ∂μ) ^ 2) / (K : ℝ) := by
  have hvar_sum :
      ProbabilityTheory.variance
          (fun ω : Fin K → α × (Fin M → ℝ) ↦ ∑ k : Fin K, mcSingleEstimator M (ω k))
          (mcMeasure K μ M g hg) =
        (K : ℝ) * ProbabilityTheory.variance (mcSingleEstimator M)
          (mcSingleMeasure μ M g hg) := by
    have h := ProbabilityTheory.variance_sum_pi
      (μ := fun _ : Fin K ↦ mcSingleMeasure μ M g hg)
      (X := fun _ : Fin K ↦ mcSingleEstimator M)
      (fun _ ↦ memLp_mcSingleEstimator μ M g hg)
    have hfun : (∑ k : Fin K, fun ω : Fin K → α × (Fin M → ℝ) ↦ mcSingleEstimator M (ω k)) =
        fun ω ↦ ∑ k : Fin K, mcSingleEstimator M (ω k) := by
      ext ω; simp
    rw [mcMeasure, ← hfun, h]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  have hM' : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  change ProbabilityTheory.variance
    (fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, mcSingleEstimator M (ω k)) (mcMeasure K μ M g hg) = _
  rw [ProbabilityTheory.variance_const_mul, hvar_sum,
    mcSingleEstimator_variance hM hg hg_bdd]
  field_simp [hK', hM']

/-- `mcEstimator K M` belongs to `L^2(mcMeasure K μ M g hg)`. -/
theorem memLp_mcEstimator {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (K M : ℕ) (g : α → ℝ) (hg : Measurable g) :
    MemLp (mcEstimator K M) 2 (mcMeasure K μ M g hg) := by
  have hsum : MemLp (fun ω : Fin K → α × (Fin M → ℝ) ↦
      ∑ k : Fin K, mcSingleEstimator M (ω k)) 2 (mcMeasure K μ M g hg) :=
    MeasureTheory.memLp_finsetSum (s := Finset.univ) fun k _ ↦
      (memLp_mcSingleEstimator μ M g hg).comp_measurePreserving
        (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦ mcSingleMeasure μ M g hg) k)
  exact hsum.const_mul ((K : ℝ)⁻¹)

/-! ### Density-form LCU-CPP constants and theorems (Section II.B) -/

/-- Hadamard-test variance constant $C^{\mathrm{mc,ht}} = 1 - \int_V f(\mathbf{t})\,
\mathrm{Re}[\mathrm{Tr}(G(\mathbf{t})\rho)]^2\, d\mathbf{t}$ (`main.tex:208`). -/
noncomputable def mcHtConst {d : ℕ} {ι : Type*} [Fintype ι]
    (V : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (G : (Fin d → ℝ) → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) : ℝ :=
  1 - ∫ t in V, f t * (G t * ρ).trace.re ^ 2

/-- Numerical-integration variance constant $C^{\mathrm{mc,ni}} = \int_V f(\mathbf{t})\,
\mathrm{Re}[\mathrm{Tr}(G(\mathbf{t})\rho)]^2\, d\mathbf{t} - \mathrm{Re}[\mathrm{Tr}(F\rho)]^2$
(`main.tex:209`). -/
noncomputable def mcNiConst {d : ℕ} {ι : Type*} [Fintype ι]
    (V : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℝ)
    (G : (Fin d → ℝ) → Matrix ι ι ℂ) (F ρ : Matrix ι ι ℂ) : ℝ :=
  (∫ t in V, f t * (G t * ρ).trace.re ^ 2) - (F * ρ).trace.re ^ 2

/-- Integral against `pdfMeasure μ V f` equals weighted set integral `∫ t in V, f t * φ t ∂μ`. -/
theorem integral_pdfMeasure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {V : Set α} (hV : MeasurableSet V) {f φ : α → ℝ}
    (hf_nonneg : ∀ t ∈ V, 0 ≤ f t) (hf_meas : AEMeasurable f (μ.restrict V)) :
    ∫ t, φ t ∂pdfMeasure μ V f = ∫ t in V, f t * φ t ∂μ := by
  have hnn : ∀ᵐ t ∂(μ.restrict V), 0 ≤ f t := ae_restrict_of_forall_mem hV hf_nonneg
  rw [pdfMeasure, integral_withDensity_eq_integral_toReal_smul₀ (hf_meas.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hnn] with t ht
  rw [ENNReal.toReal_ofReal ht, smul_eq_mul]

/-- Probability measure instance for `pdfMeasure` when `V` is measurable, `f ≥ 0` on `V`,
`IntegrableOn f V μ`, and `∫ t in V, f t ∂μ = 1`. -/
theorem isProbabilityMeasure_pdfMeasure_of_measurableSet {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {V : Set α} (hV : MeasurableSet V) {f : α → ℝ}
    (hf_nonneg : ∀ t ∈ V, 0 ≤ f t) (hf_int : IntegrableOn f V μ)
    (hf_one : ∫ t in V, f t ∂μ = 1) :
    IsProbabilityMeasure (pdfMeasure μ V f) := by
  constructor
  rw [pdfMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[μ.restrict V] f := ae_restrict_of_forall_mem hV hf_nonneg
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hnn, hf_one, ENNReal.ofReal_one]

/-- **Section II.B main theorem (expectation, variance, and MSE of MC-LCU-CPP)**
(`main.tex:203-209`): for an LCU-CPP integral representation
$F = \int_V f(\mathbf{t}) G(\mathbf{t})$ with probability density $f$ on a measurable domain $V$,
unitary $G(\mathbf{t})$, and density matrix $\rho$, the MC estimator $\nu^{\mathrm{mc}}$ is
unbiased for $\mathrm{Re}[\mathrm{Tr}(F\rho)]$ and has exact variance and MSE equal to
$\frac{C^{\mathrm{mc,ht}}}{MK} + \frac{C^{\mathrm{mc,ni}}}{K}$. -/
theorem mcEstimator_lcu_analysis {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Fin d → ℝ)} (hV : MeasurableSet V)
    {f : (Fin d → ℝ) → ℝ} (hf_nonneg : ∀ t ∈ V, 0 ≤ f t)
    (hf_int : IntegrableOn f V) (hf_one : ∫ t in V, f t = 1)
    {G : (Fin d → ℝ) → Matrix ι ι ℂ} {F ρ : Matrix ι ι ℂ}
    (hG_unit : ∀ t ∈ V, G t ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hF : F = ∫ t in V, (f t : ℂ) • G t)
    (hFG_int : IntegrableOn (fun t ↦ (f t : ℂ) • G t) V)
    (hg_meas : Measurable fun t ↦ (G t * ρ).trace.re)
    {K M : ℕ} (hK : K ≠ 0) (hM : M ≠ 0) :
    let _ : IsProbabilityMeasure (pdfMeasure volume V f) :=
      isProbabilityMeasure_pdfMeasure_of_measurableSet hV hf_nonneg hf_int hf_one
    let P := mcMeasure K (pdfMeasure volume V f) M (fun t ↦ (G t * ρ).trace.re) hg_meas
    (∫ ω, mcEstimator K M ω ∂P = (F * ρ).trace.re) ∧
    (ProbabilityTheory.variance (mcEstimator K M) P =
      mcHtConst V f G ρ / ((M : ℝ) * (K : ℝ)) +
      mcNiConst V f G F ρ / (K : ℝ)) ∧
    (∫ ω, (mcEstimator K M ω - (F * ρ).trace.re) ^ 2 ∂P =
      mcHtConst V f G ρ / ((M : ℝ) * (K : ℝ)) +
      mcNiConst V f G F ρ / (K : ℝ)) := by
  have _ : IsProbabilityMeasure (pdfMeasure volume V f) :=
    isProbabilityMeasure_pdfMeasure_of_measurableSet hV hf_nonneg hf_int hf_one
  have haeV : ∀ᵐ t ∂pdfMeasure volume V f, t ∈ V := by
    rw [ae_iff]
    change (pdfMeasure volume V f) Vᶜ = 0
    rw [pdfMeasure, withDensity_apply _ hV.compl]
    have hzero : (volume.restrict V) Vᶜ = 0 := by
      rw [Measure.restrict_apply hV.compl, Set.compl_inter_self, measure_empty]
    exact setLIntegral_measure_zero _ _ hzero
  have hg_bdd : ∀ᵐ t ∂pdfMeasure volume V f, (G t * ρ).trace.re ∈ Set.Icc (-1 : ℝ) 1 := by
    filter_upwards [haeV] with t ht
    exact re_trace_unitary_mul_densityMatrix_mem_Icc (hG_unit t ht) hρ
  have hint1 : ∫ t, (G t * ρ).trace.re ∂pdfMeasure volume V f = (F * ρ).trace.re := by
    rw [integral_pdfMeasure hV hf_nonneg hf_int.aemeasurable,
      re_trace_lcu_eq_integral hF hFG_int]
  have hint2 : ∫ t, (G t * ρ).trace.re ^ 2 ∂pdfMeasure volume V f =
      ∫ t in V, f t * (G t * ρ).trace.re ^ 2 :=
    integral_pdfMeasure hV hf_nonneg hf_int.aemeasurable
  have hexp := mcEstimator_expectation hK hM hg_meas hg_bdd
  rw [hint1] at hexp
  have hvar := mcEstimator_variance hK hM hg_meas hg_bdd
  rw [hint1, hint2] at hvar
  have hmse := mse_eq_variance_add_bias_sq
    (memLp_mcEstimator (pdfMeasure volume V f) K M (fun t ↦ (G t * ρ).trace.re) hg_meas)
    (F * ρ).trace.re
  rw [hexp, sub_self, zero_pow two_ne_zero, add_zero, hvar] at hmse
  exact ⟨hexp, hvar, hmse⟩

/-- The MC Hadamard-test constant satisfies `0 ≤ C^{mc,ht} ≤ 1` independently of the domain
volume `|V|` (Sec. III.C `main.tex:385`). -/
theorem mcHtConst_bounds {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Set (Fin d → ℝ)} (hV : MeasurableSet V)
    {f : (Fin d → ℝ) → ℝ} (hf_nonneg : ∀ t ∈ V, 0 ≤ f t)
    (hf_int : IntegrableOn f V) (hf_one : ∫ t in V, f t = 1)
    {G : (Fin d → ℝ) → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}
    (hG_unit : ∀ t ∈ V, G t ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hg_meas : Measurable fun t ↦ (G t * ρ).trace.re) :
    0 ≤ mcHtConst V f G ρ ∧ mcHtConst V f G ρ ≤ 1 := by
  have hsq_le : ∀ t ∈ V, (G t * ρ).trace.re ^ 2 ≤ 1 := fun t ht ↦ by
    have hmem := re_trace_unitary_mul_densityMatrix_mem_Icc (hG_unit t ht) hρ
    nlinarith [hmem.1, hmem.2]
  have hint_sq : IntegrableOn (fun t ↦ f t * (G t * ρ).trace.re ^ 2) V := by
    refine hf_int.mono' ((hf_int.aestronglyMeasurable.mul
      (hg_meas.pow_const 2).aestronglyMeasurable)) ?_
    filter_upwards [ae_restrict_mem hV] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg t ht), abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (hf_nonneg t ht) (hsq_le t ht)
  have hle1 : ∫ t in V, f t * (G t * ρ).trace.re ^ 2 ≤ 1 := by
    calc
      ∫ t in V, f t * (G t * ρ).trace.re ^ 2 ≤ ∫ t in V, f t := by
        refine setIntegral_mono_on hint_sq hf_int hV fun t ht ↦ ?_
        exact mul_le_of_le_one_right (hf_nonneg t ht) (hsq_le t ht)
      _ = 1 := hf_one
  have hnonneg : 0 ≤ ∫ t in V, f t * (G t * ρ).trace.re ^ 2 :=
    setIntegral_nonneg hV fun t ht ↦ mul_nonneg (hf_nonneg t ht) (sq_nonneg _)
  constructor <;> unfold mcHtConst <;> linarith

end Papers.arxiv_2509_14451
