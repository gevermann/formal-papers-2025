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

public import Papers.arxiv_2509_14451.KoksmaHlawka
public import Papers.arxiv_2509_14451.MonteCarlo
public import Papers.arxiv_2509_14451.TrapezoidRule
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# LCU-CPP via Quasi-Monte Carlo and Comparative Error Analysis

This module formalizes Sections III.B and III.C (`main.tex:302-431`) of Kawamata, Mitarai, and
Fujii (`arXiv:2509.14451`): the QMC LCU-CPP estimator $\nu^{\mathrm{qmc}}$, its exact expectation,
bias, variance, and MSE decomposition, and rigorous asymptotic and domain-volume comparisons
between Monte Carlo, the Trapezoid Rule, and Quasi-Monte Carlo.

## Main definitions

* `Papers.arxiv_2509_14451.qmcMeasure`: product probability measure over $K$ deterministic QMC
  points with $M$ independent Hadamard-test shots each.
* `Papers.arxiv_2509_14451.qmcEstimator`: the QMC LCU-CPP estimator $\nu^{\mathrm{qmc}}$
  (Eqs. 311, 315).
* `Papers.arxiv_2509_14451.qmcBias`: numerical integration bias $\mathrm{Bias}^{\mathrm{qmc}}(K)$
  (`main.tex:333`).

## Main results

* `Papers.arxiv_2509_14451.qmcEstimator_expectation`: $\mathrm{Ex}[\nu^{\mathrm{qmc}}] = Q(K)$
  (Eqs. 324–331).
* `Papers.arxiv_2509_14451.qmcEstimator_bias_halton_le` and
  `Papers.arxiv_2509_14451.qmcEstimator_bias_halton_isBigO`:
  $|\mathrm{Bias}^{\mathrm{qmc}}(K)| = \mathcal{O}((\log K)^d / K)$ (Eq. 339).
* `Papers.arxiv_2509_14451.qmcEstimator_variance_eq` and
  `Papers.arxiv_2509_14451.qmcEstimator_variance_halton_sub_leading_isBigO`:
  $\mathrm{Var}[\nu^{\mathrm{qmc}}] = \frac{1}{KM}\int_V f(1 - g^2) +
  \mathcal{O}((\log K)^d / (K^2 M))$ (Eqs. 347–350).
* `Papers.arxiv_2509_14451.qmcEstimator_mse` and
  `Papers.arxiv_2509_14451.qmcEstimator_lcu_analysis`: complete LCU-CPP QMC MSE analysis
  (Eqs. 357–360).
* `Papers.arxiv_2509_14451.qmc_rate_isLittleO_mc`,
  `Papers.arxiv_2509_14451.trapezoid_rate_isLittleO_qmc_one`,
  `Papers.arxiv_2509_14451.trapezoid_rate_isLittleO_qmc_two`,
  `Papers.arxiv_2509_14451.qmc_rate_isLittleO_trapezoid_of_three_le`,
  `Papers.arxiv_2509_14451.cauchySchwarz_volume_mul_integral_sq`,
  `Papers.arxiv_2509_14451.qmc_bias_sq_isLittleO_inv_K`, and
  `Papers.arxiv_2509_14451.qmc_mse_tendsto_bias_sq_as_M_atTop`: Section III.C comparisons
  (`main.tex:365-414`).
-/

namespace Papers.arxiv_2509_14451

public section

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped Matrix.Norms.L2Operator

/-! ### QMC LCU-CPP estimator and probability space (Section III.B) -/

/-- Joint probability measure over `K` deterministic QMC evaluation points `u 0, ..., u (K - 1)`
with `M` independent Hadamard-test shots at each point (Sec. III.B `main.tex:311-318`). -/
noncomputable def qmcMeasure {d : ℕ} (u : ℕ → Fin d → ℝ) (K M : ℕ)
    (g : (Fin d → ℝ) → ℝ) : Measure (Fin K → Fin M → ℝ) :=
  Measure.pi fun k : Fin K ↦ hadamardSampleMeasure M (g (u k.1))

/-- `qmcMeasure` is a probability measure. -/
instance instIsProbabilityMeasureQmcMeasure {d : ℕ} (u : ℕ → Fin d → ℝ) (K M : ℕ)
    (g : (Fin d → ℝ) → ℝ) :
    IsProbabilityMeasure (qmcMeasure u K M g) := by
  unfold qmcMeasure
  infer_instance

/-- The QMC LCU-CPP estimator $\nu^{\mathrm{qmc}} = \frac{1}{K} \sum_{k=0}^{K-1}
\frac{1}{M} \sum_{m=0}^{M-1} s_m(\mathbf{t}_k^{\mathrm{qmc}})$
(Sec. III.B Eqs. (311) and (315), `main.tex:311-315`). -/
noncomputable def qmcEstimator (K M : ℕ) (ω : Fin K → Fin M → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, sampleMean M (ω k)

/-- The QMC numerical integration bias $\mathrm{Bias}^{\mathrm{qmc}}(K) =
Q(K) - \int_V f(\mathbf{t}) g(\mathbf{t})\, d\mathbf{t}$ (`main.tex:333`). -/
noncomputable def qmcBias {d : ℕ} (a b : Fin d → ℝ) (f g : (Fin d → ℝ) → ℝ)
    (u : ℕ → Fin d → ℝ) (K : ℕ) : ℝ :=
  qmcQuadrature u K g - ∫ t in hyperrect a b, f t * g t

/-- `qmcEstimator K M` belongs to $L^2(\mathrm{qmcMeasure})$. -/
theorem memLp_qmcEstimator {d : ℕ} (u : ℕ → Fin d → ℝ) (K M : ℕ)
    (g : (Fin d → ℝ) → ℝ) :
    MemLp (qmcEstimator K M) 2 (qmcMeasure u K M g) := by
  have hsum : MemLp (fun ω : Fin K → Fin M → ℝ ↦ ∑ k : Fin K, sampleMean M (ω k)) 2
      (qmcMeasure u K M g) :=
    MeasureTheory.memLp_finsetSum (s := Finset.univ) fun k _ ↦
      (memLp_sampleMean_hadamardSampleMeasure M (g (u k.1))).comp_measurePreserving
        (MeasureTheory.measurePreserving_eval
          (fun i : Fin K ↦ hadamardSampleMeasure M (g (u i.1))) k)
  exact hsum.const_mul (1 / (K : ℝ))

/-- **Expectation of the QMC LCU-CPP estimator** (Sec. III.B Eqs. (324)–(331),
`main.tex:324-331`):
$$\mathrm{Ex}[\nu^{\mathrm{qmc}}] = \frac{1}{K} \sum_{k=0}^{K-1} g(\mathbf{u}_k) = Q(K).$$ -/
theorem qmcEstimator_expectation {d : ℕ} {u : ℕ → Fin d → ℝ} {K M : ℕ} (hM : M ≠ 0)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ k < K, g (u k) ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, qmcEstimator K M ω ∂qmcMeasure u K M g = qmcQuadrature u K g := by
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      Integrable (fun ω : Fin K → Fin M → ℝ ↦ sampleMean M (ω k)) (qmcMeasure u K M g) :=
    fun k _ ↦ ((memLp_sampleMean_hadamardSampleMeasure M (g (u k.1))).comp_measurePreserving
      (MeasureTheory.measurePreserving_eval
        (fun i : Fin K ↦ hadamardSampleMeasure M (g (u i.1))) k)).integrable one_le_two
  have hcoord : ∀ k : Fin K,
      ∫ ω, sampleMean M (ω k) ∂qmcMeasure u K M g = g (u k.1) := by
    intro k
    have hmp := MeasureTheory.measurePreserving_eval
      (fun i : Fin K ↦ hadamardSampleMeasure M (g (u i.1))) k
    have him := MeasureTheory.integral_map (μ := qmcMeasure u K M g)
      (f := sampleMean M) (measurable_pi_apply k).aemeasurable
      (measurable_sampleMean M).aestronglyMeasurable
    rw [show Measure.map (fun ω : Fin K → Fin M → ℝ ↦ ω k) (qmcMeasure u K M g) =
      hadamardSampleMeasure M (g (u k.1)) from hmp.map_eq] at him
    exact him.symm.trans (hadamardSampleMean_expectation hM (hg k.1 k.2))
  unfold qmcEstimator
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum _ hint_k,
    qmcQuadrature_eq]
  congr 1
  simp_rw [hcoord]
  exact Fin.sum_univ_eq_sum_range (fun k ↦ g (u k)) K

/-- Bias decomposition of the QMC expectation (Sec. III.B Eq. (335), `main.tex:335`):
$\mathrm{Ex}[\nu^{\mathrm{qmc}}] = \int_V f(\mathbf{t}) g(\mathbf{t})\, d\mathbf{t} +
\mathrm{Bias}^{\mathrm{qmc}}(K)$. -/
theorem qmcEstimator_expectation_eq_add_bias {d : ℕ} {a b : Fin d → ℝ}
    {f g : (Fin d → ℝ) → ℝ} {u : ℕ → Fin d → ℝ} {K M : ℕ} (hM : M ≠ 0)
    (hg : ∀ k < K, g (u k) ∈ Set.Icc (-1 : ℝ) 1) :
    ∫ ω, qmcEstimator K M ω ∂qmcMeasure u K M g =
      (∫ t in hyperrect a b, f t * g t) + qmcBias a b f g u K := by
  rw [qmcEstimator_expectation hM hg, qmcBias]
  ring

/-- **General Koksma–Hlawka bias bound for QMC LCU-CPP** (Sec. III.B `main.tex:339`):
$|\mathrm{Bias}^{\mathrm{qmc}}(K)| \le V_{\mathrm{HK}}(g; V) \cdot D^*(\{\mathbf{x}_k\}, K)$. -/
theorem qmcEstimator_bias_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn a b g)
    {x : ℕ → Fin d → ℝ} {K : ℕ} (hK : K ≠ 0)
    (hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :
    |qmcBias a b (fun t ↦ ∏ j : Fin d, p j (t j)) g (fun k j ↦ φ j (x k j)) K| ≤
      hardyKrauseVariation a b g * starDiscrepancy x K := by
  rw [qmcBias, abs_sub_comm]
  exact koksma_hlawka_weighted hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg hK hx

/-- **Non-asymptotic Halton bias bound** (Sec. III.B `main.tex:339`):
$|\mathrm{Bias}^{\mathrm{qmc}}(K)| \le C^{\mathrm{qmc,ni}} \frac{(\log K)^d}{K}$ for $K \ge 2$. -/
theorem qmcEstimator_bias_halton_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn a b g)
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j))
    {K : ℕ} (hK : 2 ≤ K) :
    |qmcBias a b (fun t ↦ ∏ j : Fin d, p j (t j)) g
        (fun k j ↦ φ j (haltonPoint bases k j)) K| ≤
      (hardyKrauseVariation a b g * haltonDiscrepancyConst bases) *
        ((Real.log (K : ℝ)) ^ d / (K : ℝ)) := by
  rw [qmcBias, abs_sub_comm]
  exact qmc_halton_error_le hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg hbases hcop hK

/-- **Asymptotic Halton bias bound** (Sec. III.B `main.tex:339`):
$\mathrm{Bias}^{\mathrm{qmc}}(K) = \mathcal{O}((\log K)^d / K)$. -/
theorem qmcEstimator_bias_halton_isBigO {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn a b g)
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j)) :
    (fun K : ℕ ↦ qmcBias a b (fun t ↦ ∏ j : Fin d, p j (t j)) g
        (fun k j ↦ φ j (haltonPoint bases k j)) K) =O[atTop]
      fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / (K : ℝ) := by
  refine Asymptotics.IsBigO.of_bound
    (hardyKrauseVariation a b g * haltonDiscrepancyConst bases) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK
  have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hterm_nn : 0 ≤ (Real.log (K : ℝ)) ^ d / (K : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hterm_nn]
  exact qmcEstimator_bias_halton_le hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg hbases hcop hK

/-- **Exact finite-sample variance of the QMC LCU-CPP estimator** (Sec. III.B Eqs. (345)–(347),
`main.tex:345-347`):
$$\mathrm{Var}[\nu^{\mathrm{qmc}}] =
  \frac{1}{K^2 M} \sum_{k=0}^{K-1} \left(1 - g(\mathbf{u}_k)^2\right).$$ -/
theorem qmcEstimator_variance_eq {d : ℕ} {u : ℕ → Fin d → ℝ} {K M : ℕ} (hM : M ≠ 0)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ k < K, g (u k) ∈ Set.Icc (-1 : ℝ) 1) :
    ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) =
      (1 / ((K : ℝ) ^ 2 * (M : ℝ))) * ∑ k ∈ Finset.range K, (1 - g (u k) ^ 2) := by
  have hvar_sum :
      ProbabilityTheory.variance
          (fun ω : Fin K → Fin M → ℝ ↦ ∑ k : Fin K, sampleMean M (ω k))
          (qmcMeasure u K M g) =
        ∑ k : Fin K, (1 - g (u k.1) ^ 2) / (M : ℝ) := by
    have h := ProbabilityTheory.variance_sum_pi
      (μ := fun k : Fin K ↦ hadamardSampleMeasure M (g (u k.1)))
      (X := fun _ (s : Fin M → ℝ) ↦ sampleMean M s)
      (fun k ↦ memLp_sampleMean_hadamardSampleMeasure M (g (u k.1)))
    have hfun : (∑ k : Fin K, fun ω : Fin K → Fin M → ℝ ↦ sampleMean M (ω k)) =
        fun ω ↦ ∑ k : Fin K, sampleMean M (ω k) := by
      ext ω; simp
    rw [qmcMeasure, ← hfun, h]
    refine Finset.sum_congr rfl fun k _ ↦ hadamardSampleMean_variance hM (hg k.1 k.2)
  change ProbabilityTheory.variance
    (fun ω ↦ (1 / (K : ℝ)) * ∑ k : Fin K, sampleMean M (ω k)) (qmcMeasure u K M g) = _
  rw [ProbabilityTheory.variance_const_mul, hvar_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦ (1 - g (u k) ^ 2) / (M : ℝ)) K, ← Finset.sum_div]
  ring

/-- **QMC variance decomposition around its leading $\frac{1}{KM} \int_V f(1 - g^2)$ term**
(Sec. III.B Eq. `eq:qmc_var` `main.tex:349-350`):
$$\left| \mathrm{Var}[\nu^{\mathrm{qmc}}] -
    \frac{1}{K M} \int_V \left(\prod_j p_j(t_j)\right) (1 - g(\mathbf{t})^2)\, d\mathbf{t} \right|
  \le \frac{V_{\mathrm{HK}}(1 - g^2; V)}{K M} D^*(\{\mathbf{x}_k\}, K).$$ -/
theorem qmcEstimator_variance_sub_leading_le {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn a b g)
    (hg_bdd : ∀ t ∈ hyperrect a b, g t ∈ Set.Icc (-1 : ℝ) 1)
    {x : ℕ → Fin d → ℝ} {K M : ℕ} (hK : K ≠ 0) (hM : M ≠ 0)
    (hx : ∀ k < K, x k ∈ hyperrect (fun _ ↦ 0) (fun _ ↦ 1)) :
    |ProbabilityTheory.variance (qmcEstimator K M)
        (qmcMeasure (fun k j ↦ φ j (x k j)) K M g) -
      (∫ t in hyperrect a b, (∏ j : Fin d, p j (t j)) * (1 - g t ^ 2)) /
        ((K : ℝ) * (M : ℝ))| ≤
      hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * starDiscrepancy x K /
        ((K : ℝ) * (M : ℝ)) := by
  have hu_mem : ∀ k < K, (fun j ↦ φ j (x k j)) ∈ hyperrect a b := fun k hk ↦ by
    rw [mem_hyperrect_iff]; intro j
    have hxj := (mem_hyperrect_iff.mp (hx k hk)) j
    exact ⟨hφ_0 j ▸ (hφ_mono j).monotone hxj.1, hφ_1 j ▸ (hφ_mono j).monotone hxj.2⟩
  rw [qmcEstimator_variance_eq hM (fun k hk ↦ hg_bdd _ (hu_mem k hk))]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hKMpos : (0 : ℝ) < (K : ℝ) * (M : ℝ) := mul_pos hKpos hMpos
  have hvar_eq : (1 / ((K : ℝ) ^ 2 * (M : ℝ))) *
        ∑ k ∈ Finset.range K, (1 - g (fun j ↦ φ j (x k j)) ^ 2) =
      qmcQuadrature (fun k j ↦ φ j (x k j)) K (fun t ↦ 1 - g t ^ 2) /
        ((K : ℝ) * (M : ℝ)) := by
    rw [qmcQuadrature_eq]
    field_simp [hKpos.ne', hMpos.ne']
  rw [hvar_eq, ← sub_div, abs_div, abs_of_pos hKMpos, abs_sub_comm]
  refine div_le_div_of_nonneg_right ?_ hKMpos.le
  exact koksma_hlawka_weighted hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg.one_sub_sq hK hx

/-- **Asymptotic Halton QMC variance remainder** (Sec. III.B Eq. `eq:qmc_var`
`main.tex:349-350`):
$$\mathrm{Var}[\nu^{\mathrm{qmc}}] - \frac{1}{KM}\int_V f(\mathbf{t})(1 - g(\mathbf{t})^2)\,
  d\mathbf{t} = \mathcal{O}\!\left(\frac{(\log K)^d}{K^2 M}\right).$$ -/
theorem qmcEstimator_variance_halton_sub_leading_isBigO {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j ≤ b j) {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {g : (Fin d → ℝ) → ℝ} (hg : HasMixedPartialsOn a b g)
    (hg_bdd : ∀ t ∈ hyperrect a b, g t ∈ Set.Icc (-1 : ℝ) 1)
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j))
    {M : ℕ} (hM : M ≠ 0) :
    (fun K : ℕ ↦
      ProbabilityTheory.variance (qmcEstimator K M)
          (qmcMeasure (fun k j ↦ φ j (haltonPoint bases k j)) K M g) -
        (∫ t in hyperrect a b, (∏ j : Fin d, p j (t j)) * (1 - g t ^ 2)) /
          ((K : ℝ) * (M : ℝ))) =O[atTop]
      fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound
    (hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * haltonDiscrepancyConst bases) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
  have hlog_nn : 0 ≤ Real.log (K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ K by omega))
  have hterm_nn : 0 ≤ (Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ)) := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hterm_nn]
  have hbase := qmcEstimator_variance_sub_leading_le hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg hg_bdd (by omega : K ≠ 0) hM
    (fun k _ ↦ haltonPoint_mem_unitCube hbases k)
  have hdisc := halton_starDiscrepancy_le_const_mul_log_pow_div hbases hcop hK
  have hvhk_nn := hardyKrauseVariation_nonneg a b (fun t ↦ 1 - g t ^ 2)
  calc
    |ProbabilityTheory.variance (qmcEstimator K M)
        (qmcMeasure (fun k j ↦ φ j (haltonPoint bases k j)) K M g) -
      (∫ t in hyperrect a b, (∏ j : Fin d, p j (t j)) * (1 - g t ^ 2)) /
        ((K : ℝ) * (M : ℝ))|
        ≤ hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) *
            starDiscrepancy (haltonPoint bases) K / ((K : ℝ) * (M : ℝ)) := hbase
    _ ≤ hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) *
            (haltonDiscrepancyConst bases * ((Real.log (K : ℝ)) ^ d / (K : ℝ))) /
            ((K : ℝ) * (M : ℝ)) := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdisc hvhk_nn) (mul_pos hKpos hMpos).le
    _ = (hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * haltonDiscrepancyConst bases) *
          ((Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ))) := by
          field_simp [hKpos.ne', hMpos.ne']

/-- **QMC LCU-CPP MSE decomposition** (Sec. III.B Eq. `eq:mse_qmc`, `main.tex:357-360`):
$$\mathrm{MSE}^{\mathrm{qmc}} = \mathrm{Var}[\nu^{\mathrm{qmc}}] +
  (Q(K) - c)^2.$$ -/
theorem qmcEstimator_mse {d : ℕ} {u : ℕ → Fin d → ℝ} {K M : ℕ} (hM : M ≠ 0)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ k < K, g (u k) ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    ∫ ω, (qmcEstimator K M ω - c) ^ 2 ∂qmcMeasure u K M g =
      ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) +
        (qmcQuadrature u K g - c) ^ 2 := by
  rw [mse_eq_variance_add_bias_sq (memLp_qmcEstimator u K M g) c,
    qmcEstimator_expectation hM hg]

/-- **Main QMC LCU-CPP theorem** (Sec. III.B Eqs. (324)–(360), `main.tex:324-360`): for a
Hermitian target $F = \int_V (\prod_j p_j(t_j)) G(\mathbf{t})\, d\mathbf{t}$ with unitary family
$G(\mathbf{t})$, density matrix $\rho$, smooth inverse marginal CDFs $\phi_j$, and Halton
evaluation points $u_{k, j} = \phi_j(\mathrm{haltonPoint}\, b\, k\, j)$ ($K \ge 2, M \ge 1$):
1. $\mathrm{Ex}[\nu^{\mathrm{qmc}}] = \mathrm{Re}[\mathrm{Tr}(F\rho)] +
   \mathrm{Bias}^{\mathrm{qmc}}(K)$,
2. $|\mathrm{Bias}^{\mathrm{qmc}}(K)| \le V_{\mathrm{HK}}(g; V)\, C_{\mathrm{Halton}}(b)\,
   \frac{(\log K)^d}{K}$,
3. $\left|\mathrm{Var}[\nu^{\mathrm{qmc}}] - \frac{1}{KM}\int_V f(1 - g^2)\right| \le
   \frac{V_{\mathrm{HK}}(1 - g^2; V)\, C_{\mathrm{Halton}}(b)}{M}\frac{(\log K)^d}{K^2}$,
4. $\mathrm{MSE}^{\mathrm{qmc}} = \mathrm{Var}[\nu^{\mathrm{qmc}}] +
   \mathrm{Bias}^{\mathrm{qmc}}(K)^2$. -/
theorem qmcEstimator_lcu_analysis {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : Fin d → ℝ} (hab : ∀ j, a j ≤ b j)
    {p φ φ' : Fin d → ℝ → ℝ}
    (hp_cont : ∀ j, ContinuousOn (p j) (Set.Icc (a j) (b j)))
    (hφ_mono : ∀ j, StrictMono (φ j))
    (hφ_cont : ∀ j, Continuous (φ j))
    (hφ'_cont : ∀ j, Continuous (φ' j))
    (hφ_deriv : ∀ j, ∀ t : ℝ, HasDerivAt (φ j) (φ' j t) t)
    (hφ'_pos : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < φ' j t)
    (hφ_0 : ∀ j, φ j 0 = a j) (hφ_1 : ∀ j, φ j 1 = b j)
    (hinv : ∀ j, ∀ t ∈ Set.Icc (0 : ℝ) 1, p j (φ j t) * φ' j t = 1)
    {F ρ : Matrix ι ι ℂ} {G : (Fin d → ℝ) → Matrix ι ι ℂ}
    (hF : F = ∫ t in hyperrect a b, ((∏ j : Fin d, p j (t j) : ℝ) : ℂ) • G t)
    (hFG_int : IntegrableOn (fun t ↦ ((∏ j : Fin d, p j (t j) : ℝ) : ℂ) • G t) (hyperrect a b))
    (hG_unit : ∀ t ∈ hyperrect a b, G t ∈ Matrix.unitaryGroup ι ℂ)
    (hρ : Cslib.Quantum.IsDensityMatrix ρ)
    (hg_smooth : HasMixedPartialsOn a b (fun t ↦ (G t * ρ).trace.re))
    {bases : Fin d → ℕ} (hbases : ∀ j, 2 ≤ bases j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (bases i) (bases j))
    {K M : ℕ} (hK : 2 ≤ K) (hM : M ≠ 0) :
    let f : (Fin d → ℝ) → ℝ := fun t ↦ ∏ j : Fin d, p j (t j)
    let g : (Fin d → ℝ) → ℝ := fun t ↦ (G t * ρ).trace.re
    let u : ℕ → Fin d → ℝ := fun k j ↦ φ j (haltonPoint bases k j)
    (∫ ω, qmcEstimator K M ω ∂qmcMeasure u K M g =
      (F * ρ).trace.re + qmcBias a b f g u K) ∧
    (|qmcBias a b f g u K| ≤
      (hardyKrauseVariation a b g * haltonDiscrepancyConst bases) *
        ((Real.log (K : ℝ)) ^ d / (K : ℝ))) ∧
    (|ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) -
        (∫ t in hyperrect a b, f t * (1 - g t ^ 2)) / ((K : ℝ) * (M : ℝ))| ≤
      (hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * haltonDiscrepancyConst bases) *
        ((Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ)))) ∧
    (∫ ω, (qmcEstimator K M ω - (F * ρ).trace.re) ^ 2 ∂qmcMeasure u K M g =
      ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) +
        qmcBias a b f g u K ^ 2) := by
  intro f g u
  have hg_bdd : ∀ t ∈ hyperrect a b, g t ∈ Set.Icc (-1 : ℝ) 1 := fun t ht ↦
    re_trace_unitary_mul_densityMatrix_mem_Icc (hG_unit t ht) hρ
  have hu_mem : ∀ k < K, u k ∈ hyperrect a b := fun k _ ↦ by
    rw [mem_hyperrect_iff]; intro j
    have hx := (mem_hyperrect_iff.mp (haltonPoint_mem_unitCube hbases k)) j
    exact ⟨hφ_0 j ▸ (hφ_mono j).monotone hx.1, hφ_1 j ▸ (hφ_mono j).monotone hx.2⟩
  have htarget : (F * ρ).trace.re = ∫ t in hyperrect a b, f t * g t :=
    re_trace_lcu_eq_integral hF hFG_int
  have h1 : ∫ ω, qmcEstimator K M ω ∂qmcMeasure u K M g =
      (F * ρ).trace.re + qmcBias a b f g u K := by
    rw [htarget]
    exact qmcEstimator_expectation_eq_add_bias hM fun k hk ↦ hg_bdd _ (hu_mem k hk)
  have h2 := qmcEstimator_bias_halton_le hab hp_cont hφ_mono hφ_cont hφ'_cont hφ_deriv
    hφ'_pos hφ_0 hφ_1 hinv hg_smooth hbases hcop hK
  have h3 : |ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) -
        (∫ t in hyperrect a b, f t * (1 - g t ^ 2)) / ((K : ℝ) * (M : ℝ))| ≤
      (hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * haltonDiscrepancyConst bases) *
        ((Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ))) := by
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM)
    have hbase := qmcEstimator_variance_sub_leading_le hab hp_cont hφ_mono hφ_cont hφ'_cont
      hφ_deriv hφ'_pos hφ_0 hφ_1 hinv hg_smooth hg_bdd (by omega : K ≠ 0) hM
      (fun k _ ↦ haltonPoint_mem_unitCube hbases k)
    have hdisc := halton_starDiscrepancy_le_const_mul_log_pow_div hbases hcop hK
    have hvhk_nn := hardyKrauseVariation_nonneg a b (fun t ↦ 1 - g t ^ 2)
    calc
      |ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) -
          (∫ t in hyperrect a b, f t * (1 - g t ^ 2)) / ((K : ℝ) * (M : ℝ))|
          ≤ hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) *
              starDiscrepancy (haltonPoint bases) K / ((K : ℝ) * (M : ℝ)) := hbase
      _ ≤ hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) *
              (haltonDiscrepancyConst bases * ((Real.log (K : ℝ)) ^ d / (K : ℝ))) /
              ((K : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdisc hvhk_nn) (mul_pos hKpos hMpos).le
      _ = (hardyKrauseVariation a b (fun t ↦ 1 - g t ^ 2) * haltonDiscrepancyConst bases) *
            ((Real.log (K : ℝ)) ^ d / ((K : ℝ) ^ 2 * (M : ℝ))) := by
            field_simp [hKpos.ne', hMpos.ne']
  have h4 : ∫ ω, (qmcEstimator K M ω - (F * ρ).trace.re) ^ 2 ∂qmcMeasure u K M g =
      ProbabilityTheory.variance (qmcEstimator K M) (qmcMeasure u K M g) +
        qmcBias a b f g u K ^ 2 := by
    rw [qmcEstimator_mse hM (fun k hk ↦ hg_bdd _ (hu_mem k hk)) (F * ρ).trace.re,
      htarget, ← qmcBias]
  exact ⟨h1, h2, h3, h4⟩

/-! ### Comparative asymptotic rates and domain-volume analysis (Section III.C) -/

private lemma log_pow_isLittleO_rpow_nat (d : ℕ) {α : ℝ} (hα : 0 < α) :
    (fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d) =o[atTop] fun K : ℕ ↦ (K : ℝ) ^ α := by
  have hreal : (fun x : ℝ ↦ (Real.log x) ^ d) =o[atTop] fun x : ℝ ↦ x ^ α := by
    cases d with
    | zero =>
      simp only [pow_zero]
      have h1 : (fun x : ℝ ↦ x ^ (0 : ℝ)) =o[atTop] fun x : ℝ ↦ x ^ α :=
        TauCeti.isLittleO_rpow_rpow_atTop hα
      refine h1.congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x _
      simp
    | succ m =>
      have hr : 0 < α / ((m + 1 : ℕ) : ℝ) := by positivity
      have hlog := (isLittleO_log_rpow_atTop hr).pow (n := m + 1) (by omega)
      refine hlog.congr' Filter.EventuallyEq.rfl ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
      rw [← Real.rpow_natCast (x ^ (α / ((m + 1 : ℕ) : ℝ))) (m + 1),
        ← Real.rpow_mul hx.le]
      have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [div_mul_cancel₀ α hm]
  exact hreal.comp_tendsto tendsto_natCast_atTop_atTop

/-- **QMC converges strictly faster than MC in numerical integration error for every dimension $d$**
(Sec. III.C `main.tex:380`):
$(\log K)^d / K = o(K^{-1/2})$ as $K \to \infty$. -/
theorem qmc_rate_isLittleO_mc (d : ℕ) :
    (fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / (K : ℝ)) =o[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have h1 := log_pow_isLittleO_rpow_nat d (α := 1 / 2) (by norm_num)
  have h2 := h1.mul_isBigO (Asymptotics.isBigO_refl (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop)
  refine h2.congr' ?_ ?_
  · filter_upwards with K; simp [div_eq_mul_inv]
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [← Real.rpow_neg_one (K : ℝ), ← Real.rpow_add hKpos]
    norm_num

/-- **Trapezoid Rule vs. QMC in $d = 1$** (Sec. III.C `main.tex:382`):
$K^{-2} = o(\log K / K)$ as $K \to \infty$. -/
theorem trapezoid_rate_isLittleO_qmc_one :
    (fun K : ℕ ↦ (K : ℝ) ^ (-(2 : ℝ))) =o[atTop]
      fun K : ℕ ↦ Real.log (K : ℝ) / (K : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (max 3 ⌈(c⁻¹ : ℝ)⌉₊)] with K hK
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hKc : ⌈(c⁻¹ : ℝ)⌉₊ ≤ K := (le_max_right _ _).trans hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (K : ℝ) := by
    have he : Real.exp 1 ≤ (K : ℝ) := by
      have h3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
      linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hK_ge_cinv : c⁻¹ ≤ (K : ℝ) := (Nat.le_ceil c⁻¹).trans (by exact_mod_cast hKc)
  have hinv_le : (K : ℝ)⁻¹ ≤ c := by
    rw [inv_le_comm₀ hKpos hc]
    exact hK_ge_cinv
  have hlhs : ‖(K : ℝ) ^ (-(2 : ℝ))‖ = (K : ℝ)⁻¹ * (K : ℝ)⁻¹ := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hKpos.le _), Real.rpow_neg hKpos.le,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_inv]
  have hrhs : ‖Real.log (K : ℝ) / (K : ℝ)‖ = Real.log (K : ℝ) * (K : ℝ)⁻¹ := by
    rw [Real.norm_of_nonneg (div_nonneg (by linarith) hKpos.le), div_eq_mul_inv]
  rw [hlhs, hrhs]
  calc
    (K : ℝ)⁻¹ * (K : ℝ)⁻¹ ≤ c * (K : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hinv_le (inv_nonneg.mpr hKpos.le)
    _ ≤ c * (Real.log (K : ℝ) * (K : ℝ)⁻¹) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc.le hlog_ge1)
        (inv_nonneg.mpr hKpos.le)

/-- **Trapezoid Rule vs. QMC in $d = 2$** (Sec. III.C `main.tex:382`):
$K^{-1} = o((\log K)^2 / K)$ as $K \to \infty$. -/
theorem trapezoid_rate_isLittleO_qmc_two :
    (fun K : ℕ ↦ (K : ℝ) ^ (-(1 : ℝ))) =o[atTop]
      fun K : ℕ ↦ (Real.log (K : ℝ)) ^ 2 / (K : ℝ) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hlog_atTop : Tendsto (fun K : ℕ ↦ Real.log (K : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 2,
    hlog_atTop.eventually_ge_atTop (max 1 c⁻¹)] with K hK hlog
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog1 : 1 ≤ Real.log (K : ℝ) := (le_max_left _ _).trans hlog
  have hlogc : c⁻¹ ≤ Real.log (K : ℝ) := (le_max_right _ _).trans hlog
  have h1_le : 1 ≤ c * (Real.log (K : ℝ)) ^ 2 := by
    have hmul : 1 ≤ c * Real.log (K : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogc hc.le
      rwa [mul_inv_cancel₀ hc.ne'] at this
    calc
      (1 : ℝ) ≤ c * Real.log (K : ℝ) := hmul
      _ ≤ (c * Real.log (K : ℝ)) * Real.log (K : ℝ) :=
          le_mul_of_one_le_right (by positivity) hlog1
      _ = c * (Real.log (K : ℝ)) ^ 2 := by ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hKpos.le _), Real.rpow_neg_one,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hKpos.le), div_eq_mul_inv, ← mul_assoc]
  simpa using mul_le_mul_of_nonneg_right h1_le (inv_nonneg.mpr hKpos.le)

/-- **QMC beats the Trapezoid Rule in numerical integration error for every $d \ge 3$**
(Sec. III.C `main.tex:382`):
$(\log K)^d / K = o(K^{-2/d})$ as $K \to \infty$. -/
theorem qmc_rate_isLittleO_trapezoid_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    (fun K : ℕ ↦ (Real.log (K : ℝ)) ^ d / (K : ℝ)) =o[atTop]
      fun K : ℕ ↦ (K : ℝ) ^ (-(2 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα : 0 < (1 : ℝ) - 2 / (d : ℝ) := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [sub_pos, div_lt_one hd_pos]
    linarith
  have h1 := log_pow_isLittleO_rpow_nat d hα
  have h2 := h1.mul_isBigO (Asymptotics.isBigO_refl (fun K : ℕ ↦ (K : ℝ)⁻¹) atTop)
  refine h2.congr' ?_ ?_
  · filter_upwards with K; simp [div_eq_mul_inv]
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [← Real.rpow_neg_one (K : ℝ), ← Real.rpow_add hKpos]
    congr 1; ring

/-- **Cauchy–Schwarz domain-volume lower bound for the Trapezoid Rule**
(Sec. III.C `main.tex:383-385`): for any continuous probability density $f$ on a positive-volume
hyperrectangle $V = \prod_j [a_j, b_j]$,
$$1 \le |V| \int_V f(\mathbf{t})^2\, d\mathbf{t}.$$
Hence whenever $f$ concentrates on a small region inside a large domain $V$, the Trapezoid Rule's
statistical variance constant $C^{\mathrm{tr,ht}} = 2^d |V| \int_V f^2(1 - g^2)$ grows linearly
with $|V|$, whereas QMC's leading statistical constant $C^{\mathrm{mc,ht}} = \int_V f(1 - g^2)
\le 1$ is independent of $|V|$. -/
theorem cauchySchwarz_volume_mul_integral_sq {d : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ j, a j < b j) {f : (Fin d → ℝ) → ℝ}
    (hf_cont : ContinuousOn f (hyperrect a b))
    (hf_int : ∫ t in hyperrect a b, f t = 1) :
    1 ≤ hyperrectVolume a b * ∫ t in hyperrect a b, f t ^ 2 := by
  have hvol_pos : 0 < hyperrectVolume a b := by
    rw [hyperrectVolume_eq_prod]
    exact Finset.prod_pos fun j _ ↦ sub_pos.mpr (hab j)
  let c : ℝ := (hyperrectVolume a b)⁻¹
  have hint_f : IntegrableOn f (hyperrect a b) :=
    hf_cont.integrableOn_compact (isCompact_hyperrect a b)
  have hint_f2 : IntegrableOn (fun t ↦ f t ^ 2) (hyperrect a b) :=
    (hf_cont.pow 2).integrableOn_compact (isCompact_hyperrect a b)
  have hint_c2 : IntegrableOn (fun _ : Fin d → ℝ ↦ c ^ 2) (hyperrect a b) :=
    integrableOn_const (hs := (isCompact_hyperrect a b).measure_lt_top.ne)
  have hnn : 0 ≤ ∫ t in hyperrect a b, (f t - c) ^ 2 :=
    MeasureTheory.setIntegral_nonneg (measurableSet_hyperrect a b) fun _ _ ↦ sq_nonneg _
  have hexpand : ∫ t in hyperrect a b, (f t - c) ^ 2 =
      (∫ t in hyperrect a b, f t ^ 2) - 2 * c * (∫ t in hyperrect a b, f t) +
        c ^ 2 * hyperrectVolume a b := by
    have hrew : ∀ t, (f t - c) ^ 2 = (f t ^ 2 - (2 * c) * f t) + c ^ 2 := fun t ↦ by ring
    simp_rw [hrew]
    have hsub : IntegrableOn (fun t ↦ f t ^ 2 - 2 * c * f t) (hyperrect a b) :=
      hint_f2.sub (hint_f.const_mul (2 * c))
    rw [MeasureTheory.integral_add hsub hint_c2,
      MeasureTheory.integral_sub hint_f2 (hint_f.const_mul (2 * c)),
      MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const, smul_eq_mul,
      volume_real_hyperrect (fun j ↦ (hab j).le), mul_comm (hyperrectVolume a b)]
  rw [hexpand, hf_int, mul_one] at hnn
  have hc_eq : -2 * c + c ^ 2 * hyperrectVolume a b = -(hyperrectVolume a b)⁻¹ := by
    dsimp only [c]; field_simp [hvol_pos.ne']; ring
  have h1 : (hyperrectVolume a b)⁻¹ ≤ ∫ t in hyperrect a b, f t ^ 2 := by
    linarith [hc_eq]
  have h2 := mul_le_mul_of_nonneg_left h1 hvol_pos.le
  rwa [mul_inv_cancel₀ hvol_pos.ne'] at h2

/-- **$M = 1$ regime: QMC squared bias is asymptotically negligible compared to the $\Theta(1/K)$
statistical variance** (Sec. III.C `main.tex:394-399`):
$\bigl((\log K)^d / K\bigr)^2 = o(1/K)$ as $K \to \infty$. -/
theorem qmc_bias_sq_isLittleO_inv_K (d : ℕ) :
    (fun K : ℕ ↦ ((Real.log (K : ℝ)) ^ d / (K : ℝ)) ^ 2) =o[atTop]
      fun K : ℕ ↦ (1 : ℝ) / (K : ℝ) := by
  have hsq := (qmc_rate_isLittleO_mc d).pow (n := 2) (by norm_num)
  refine hsq.congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with K hK
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  rw [← Real.rpow_natCast ((K : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hKpos.le]
  norm_num
  rw [Real.rpow_neg_one]

/-- **$M \to \infty$ regime for QMC** (Sec. III.C `main.tex:408-413`): for any fixed $K$ and QMC
point set, as the number of Hadamard-test shots $M \to \infty$, the statistical variance vanishes
and $\mathrm{MSE}^{\mathrm{qmc}} \to (Q(K) - c)^2$. -/
theorem qmc_mse_tendsto_bias_sq_as_M_atTop {d : ℕ} {u : ℕ → Fin d → ℝ} {K : ℕ}
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ k < K, g (u k) ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    Tendsto
      (fun M : ℕ ↦ ∫ ω, (qmcEstimator K M ω - c) ^ 2 ∂qmcMeasure u K M g)
      atTop (𝓝 ((qmcQuadrature u K g - c) ^ 2)) := by
  let A : ℝ := (1 / (K : ℝ) ^ 2) * ∑ k ∈ Finset.range K, (1 - g (u k) ^ 2)
  have hlim : Tendsto (fun M : ℕ ↦ A / (M : ℝ) + (qmcQuadrature u K g - c) ^ 2)
      atTop (𝓝 (0 + (qmcQuadrature u K g - c) ^ 2)) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [qmcEstimator_mse (by omega) hg c, qmcEstimator_variance_eq (by omega) hg]
  dsimp only [A]
  ring

/-- **$M \to \infty$ regime for the Trapezoid Rule** (Sec. III.C `main.tex:408-413`): for any fixed
grid $\mathbf{K}$, as the number of Hadamard-test shots $M \to \infty$, the statistical variance
vanishes and $\mathrm{MSE}^{\mathrm{tr}} \to (T_{\mathbf{K}}(f \cdot g) - c)^2$. -/
theorem trapezoid_mse_tendsto_bias_sq_as_M_atTop {d : ℕ} {a b : Fin d → ℝ}
    {K : Fin d → ℕ} (f : (Fin d → ℝ) → ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : ∀ k : (∀ j : Fin d, Fin (K j)),
      g (trapezoidGridPoint a b K k) ∈ Set.Icc (-1 : ℝ) 1) (c : ℝ) :
    Tendsto
      (fun M : ℕ ↦ ∫ ω, (trapezoidEstimator a b K M f ω - c) ^ 2 ∂trapezoidMeasure a b K M g)
      atTop (𝓝 ((trapezoidRuleND a b K (fun t ↦ f t * g t) - c) ^ 2)) := by
  let A : ℝ := trapezoidStepProd a b K ^ 2 *
    ∑ k : (∀ j : Fin d, Fin (K j)),
      trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
        (1 - g (trapezoidGridPoint a b K k) ^ 2)
  have hlim : Tendsto
      (fun M : ℕ ↦ A / (M : ℝ) + (trapezoidRuleND a b K (fun t ↦ f t * g t) - c) ^ 2)
      atTop (𝓝 (0 + (trapezoidRuleND a b K (fun t ↦ f t * g t) - c) ^ 2)) :=
    (tendsto_const_div_atTop_nhds_zero_nat A).add tendsto_const_nhds
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  rw [trapezoidEstimator_mse (by omega) f hg c, trapezoidEstimator_variance_eq (by omega) f hg]
  dsimp only [A]
  have hterm : ∀ k : (∀ j : Fin d, Fin (K j)),
      trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
        ((1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ)) =
      trapezoidWeight K k ^ 2 * f (trapezoidGridPoint a b K k) ^ 2 *
        (1 - g (trapezoidGridPoint a b K k) ^ 2) / (M : ℝ) := fun k ↦ by ring
  simp_rw [hterm]
  rw [← Finset.sum_div]
  ring

end

end Papers.arxiv_2509_14451
