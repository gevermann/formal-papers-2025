module
/- Source paper attribution (adapted work):
Title: On the supremum and its location of the standardized uniform empirical process
Authors: Dietmar Ferger
Source: arXiv:2512.17674 (v1), https://arxiv.org/abs/2512.17674
Copyright: Copyright (c) 2025 Dietmar Ferger
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Probability.ExtremeValue.JaeschkeLimit
public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2512_17674.AsymptoticIndependence

import PaperLib.Probability.Cdf.MultivariateConvergence
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Boundary Concentration and Asymptotic Independence of the Standardized Maximizer and Supremum

This module completes the Section 2 proof and establishes the main result of Dietmar Ferger,
*On the supremum and its location of the standardized uniform empirical process*
(`arXiv:2512.17674v1`):

1. **Iterated-logarithm concentration and interior evacuation**: combining the algebraic identity
   $a_n^{-1} V_n = a_n^{-2} \tilde{Y}_n + a_n^{-2} b_n$ with Jaeschke's (1979) extreme-value pillar
   (`ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit`) yields
   $a_n^{-1} V_n \xrightarrow{\mathbb{P}} 1$ and $\mathbb{P}(\tau_n \in (\alpha_n, 1 - \alpha_n])
   \to 0$.
2. **Symmetric splitting and interior shift**: expressing
   $\mathbb{P}(\tau_n \le \alpha_n,\, \tilde{Y}_n \le y) = \frac{1}{2}\mathbb{P}(\tilde{Y}_n \le y)
   + \beta_n(y)$ with $\beta_n(y) \to 0$, and deducing
   $\mathbb{P}(\tau_n \le x,\, \tilde{Y}_n \le y) \to \frac{1}{2} \exp(-2 e^{-y})$ for every
   $x \in (0, 1)$ and $y \in \mathbb{R}$, together with the boundary regimes $x \le 0$ and
   $x \ge 1$.
3. **Asymptotic joint distribution and independence**: proving
   for all $x \in \mathbb{R} \setminus \{0\}$ and $y \in \mathbb{R}$ that
   $$\lim_{n \to \infty} \mathbb{P}(\tau_n \le x,\, a_n V_n - b_n \le y)
     = \mathbb{P}(Z \le x) \exp(-2 e^{-y})
     = \mathbb{P}(Z \le x)\,\mathbb{P}(Y \le y),$$
   deducing joint distributional convergence $(\tau_n, a_n V_n - b_n) \xrightarrow{\mathcal{D}}
   (Z, Y)$ with $Z \sim \mathrm{Bernoulli}(1/2)$ and $Y \sim \mathrm{Gumbel}(\log 2, 1)$
   independent, proving sharpness of $x \neq 0$ at the atom $x = 0$, and exhibiting a concrete
   intended-domain realization on $\mathrm{Uniform}(0, 1)^{\otimes \mathbb{N}}$.

All internal reductions, finite-sample identities, Bernoulli characterizations, and sharpness
proofs rely only on standard Lean axioms, with asymptotic convergence results invoking the
allowlisted published external pillar
`ProbabilityTheory.jaeschke_weighted_empirical_supremum_limit`.

## Main declarations

* `Papers.arxiv_2512_17674.jaeschke_tendstoInDistribution_empiricalSup`,
  `Papers.arxiv_2512_17674.chibisov_tendsto_probReal_empiricalSup_le`:
  Section 1 recalls of Jaeschke's extreme-value limit $a_n V_n - b_n \xrightarrow{\mathcal{D}} Y$
  (`\label{limitJaeschke}`, lines 177–180) and Chibisov's divergence
  $V_n \xrightarrow{\mathbb{P}} \infty$ (`\cite{Chibisov}`, line 170).
* `Papers.arxiv_2512_17674.inv_jaeschkeScale_mul_empiricalSup_eq`,
  `Papers.arxiv_2512_17674.tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_ge`,
  `Papers.arxiv_2512_17674.tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_gt`:
  affine rescaling identity and iterated-logarithm convergence
  $a_n^{-1} V_n \xrightarrow{\mathbb{P}} 1$.
* `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioc_zero_of_trunc`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioc_zero`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioo_zero`: evacuation of interior
  probability mass $\mathbb{P}(\tau_n \in (\alpha_n, 1 - \alpha_n]) \to 0$.
* `Papers.arxiv_2512_17674.jaeschkeSymmRem`,
  `Papers.arxiv_2512_17674.eventually_probReal_maxLoc_le_truncSeq_and_jaeschke_le_eq`,
  `Papers.arxiv_2512_17674.tendsto_jaeschkeSymmRem_zero`,
  `Papers.arxiv_2512_17674.probReal_maxLoc_le_and_jaeschke_le_eq_add`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo`: symmetric
  remainder decomposition, sub-interval split, and
  open-interval joint limit.
* `Papers.arxiv_2512_17674.stdBernoulliHalfMeasure`,
  `Papers.arxiv_2512_17674.hasLaw_stdBernoulliHalfMeasure_iff`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_and_jaeschke_le`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_maxLoc_and_jaeschke`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_stdUniformMaxLoc`: symmetric Bernoulli law on
  $\{0, 1\}$, pointwise joint CDF factorization, joint convergence in
  distribution, and marginal convergence $\tau_n \xrightarrow{\mathcal{D}} Z$.
* `Papers.arxiv_2512_17674.not_tendsto_probReal_maxLoc_and_jaeschke_le_at_zero`,
  `Papers.arxiv_2512_17674.exists_main_theorem_witness`: sharpness of $x \neq 0$ at $x = 0$ and
  concrete intended-domain joint realization.

## Source correspondence

From `MaximizerStandardizedEmpiricalProcess.tex`
(`arXiv:2512.17674v1`, Sections 1–2):

* `\cite{Chibisov}` (line 170):
  `Papers.arxiv_2512_17674.chibisov_tendsto_probReal_empiricalSup_le`.
* `\label{limitJaeschke}` (lines 177–180):
  `Papers.arxiv_2512_17674.jaeschke_tendstoInDistribution_empiricalSup`.
* `\label{one}`: `Papers.arxiv_2512_17674.inv_jaeschkeScale_mul_empiricalSup_eq`,
  `Papers.arxiv_2512_17674.tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_ge`,
  `Papers.arxiv_2512_17674.tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_gt`.
* `\label{probtauninIn}`:
  `Papers.arxiv_2512_17674.tendsto_probReal_inv_jaeschkeScale_mul_interiorSup_gt_of_trunc`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioc_zero_of_trunc`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioc_zero`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_mem_Ioo_zero`.
* `\label{step1}`: `Papers.arxiv_2512_17674.jaeschkeSymmRem`,
  `Papers.arxiv_2512_17674.eventually_probReal_maxLoc_le_truncSeq_and_jaeschke_le_eq`,
  `Papers.arxiv_2512_17674.tendsto_jaeschkeSymmRem_zero`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_le_truncSeq_and_jaeschke_le`.
* `\label{step2}`: `Papers.arxiv_2512_17674.probReal_maxLoc_le_and_jaeschke_le_eq_add`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo`.
* `\label{Thm}`, `\label{limthm}`: `Papers.arxiv_2512_17674.stdBernoulliHalfMeasure`,
  `Papers.arxiv_2512_17674.hasLaw_stdBernoulliHalfMeasure_iff`,
  `Papers.arxiv_2512_17674.probReal_maxLoc_le_and_jaeschke_le_of_nonpos`,
  `Papers.arxiv_2512_17674.probReal_maxLoc_le_and_jaeschke_le_of_one_le`,
  `Papers.arxiv_2512_17674.tendsto_probReal_maxLoc_and_jaeschke_le`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_maxLoc_and_jaeschke`,
  `Papers.arxiv_2512_17674.tendstoInDistribution_stdUniformMaxLoc`,
  `Papers.arxiv_2512_17674.not_tendsto_probReal_maxLoc_and_jaeschke_le_at_zero`,
  `Papers.arxiv_2512_17674.exists_main_theorem_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_17674

open Filter MeasureTheory Set TauCeti TauCeti.Probability ProbabilityTheory
open scoped ENNReal Topology

/-! ### 1. Iterated-logarithm concentration and boundary localization -/

section IteratedLogAndLocalization

/-- **Jaeschke's extreme-value limit**: for any sequence of mutually independent
$\mathrm{Uniform}(0, 1)$ rows and any target random variable $Y$ with law
$\mathrm{Gumbel}(\log 2, 1)$ under $P'$, the affine-normalized supremum
$a_n V_n - b_n$ converges in distribution to $Y$. -/
theorem jaeschke_tendstoInDistribution_empiricalSup
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P') :
    TendstoInDistribution
      (fun n ω ↦
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n)
      atTop Y P P' :=
  jaeschke_weighted_empirical_supremum_limit_hasLaw (k := id) tendsto_id hX_indep hX_law hY_law

/-- **Chibisov's divergence in probability**: for any sequence of mutually independent
$\mathrm{Uniform}(0, 1)$ rows and every real threshold $M \in \mathbb{R}$,
$\mathbb{P}_n(V_n \le M) \to 0$ as $n \to \infty$, i.e., $V_n \xrightarrow{\mathbb{P}} \infty$. -/
theorem chibisov_tendsto_probReal_empiricalSup_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    (M : ℝ) :
    Tendsto
      (fun n ↦ (P n).real {ω | stdUniformEmpiricalSup n (fun i ↦ X n i ω) ≤ M})
      atTop (𝓝 0) :=
  chibisov_tendsto_measureReal_stdUniformEmpiricalSup_le (k := id) tendsto_id hX_indep hX_law M

/-- Exact algebraic rescaling decomposition
$a_n^{-1} V_n = a_n^{-2}(a_n V_n - b_n) + a_n^{-2} b_n$ for every $n \ge 16$, proved under
standard Lean axioms. -/
theorem inv_jaeschkeScale_mul_empiricalSup_eq {n : ℕ} (hn : 16 ≤ n) (x : Fin n → ℝ) :
    (jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n x =
      (jaeschkeScale n ^ 2)⁻¹ *
        (jaeschkeScale n * stdUniformEmpiricalSup n x - jaeschkeShift n) +
      (jaeschkeScale n ^ 2)⁻¹ * jaeschkeShift n := by
  have ha_ne : jaeschkeScale n ≠ 0 := (jaeschkeScale_pos_of_sixteen_le hn).ne'
  field_simp [ha_ne]
  ring

/-- Convergence in probability $a_n^{-1} V_n \xrightarrow{\mathbb{P}} 1$ (closed-tail form
$\mathbb{P}_n(|a_n^{-1} V_n - 1| \ge \varepsilon) \to 0$) for any sequence of mutually independent
$\mathrm{Uniform}(0, 1)$ rows. -/
theorem tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_ge
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | ε ≤ |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - 1|})
      atTop (𝓝 0) :=
  tendsto_measureReal_inv_jaeschkeScale_mul_stdUniformEmpiricalSup_sub_one
    (k := id) tendsto_id hX_indep hX_law hε

/-- Strict-tail form $\mathbb{P}_n(|a_n^{-1} V_n - 1| > \varepsilon) \to 0$ of the
iterated-logarithm weak law for $V_n$. -/
theorem tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_gt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | ε < |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - 1|})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_ge hX_indep hX_law
      (half_pos hε))
  have _ : IsProbabilityMeasure (P n) := (hX_indep n).isProbabilityMeasure
  refine measureReal_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- General interior negligibility $a_n^{-1} Y_n \xrightarrow{\mathbb{P}} 0$ for any truncation
sequence $\alpha_n > 0$ (eventually) satisfying $\alpha_n \to 0$ and
$\log(\alpha_n^{-1}) / \log \log n \to 0$, proved under standard Lean axioms. -/
theorem tendsto_probReal_inv_jaeschkeScale_mul_interiorSup_gt_of_trunc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {α : ℕ → ℝ} (hα_pos : ∀ᶠ n in atTop, 0 < α n)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_log : Tendsto (fun n ↦ Real.log (α n)⁻¹ / Real.log (Real.log (n : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | ε < (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n (α n) (fun i ↦ X n i ω)})
      atTop (𝓝 0) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hrate : Tendsto
      (fun n : ℕ ↦ ε⁻¹ ^ 2 * ((Real.log (α n)⁻¹ + 1) / Real.log (Real.log (n : ℝ))))
      atTop (𝓝 0) := by
    have hinv_div : Tendsto (fun n : ℕ ↦ (1 : ℝ) / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hll_top
    have hsum : Tendsto
        (fun n : ℕ ↦ (Real.log (α n)⁻¹ + 1) / Real.log (Real.log (n : ℝ))) atTop (𝓝 0) := by
      simpa only [add_div, add_zero] using hα_log.add hinv_div
    simpa only [mul_zero] using hsum.const_mul (ε⁻¹ ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hrate
  filter_upwards [eventually_ge_atTop 16, hα_pos,
    hα_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hpos hlt
  exact probReal_inv_jaeschkeScale_mul_interiorSup_gt_le hn (hX_indep n) (hX_law n) ⟨hpos, hlt⟩ hε

/-- **General truncation-sequence interior evacuation**: for any sequence $\alpha_n$ eventually in
$(0, 1/2)$ with $\alpha_n \to 0$ and $\log(\alpha_n^{-1}) / \log \log n \to 0$,
$\mathbb{P}_n(\tau_n \in (\alpha_n, 1 - \alpha_n]) \to 0$ as $n \to \infty$. -/
theorem tendsto_probReal_maxLoc_mem_Ioc_zero_of_trunc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {α : ℕ → ℝ} (hα_pos : ∀ᶠ n in atTop, 0 < α n)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (hα_log : Tendsto (fun n ↦ Real.log (α n)⁻¹ / Real.log (Real.log (n : ℝ))) atTop (𝓝 0)) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈ Set.Ioc (α n) (1 - α n)})
      atTop (𝓝 0) := by
  have h1 : Tendsto
      (fun n ↦ (P n).real
        {ω | (1 / 4 : ℝ) ≤
          |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - 1|})
      atTop (𝓝 0) :=
    tendsto_probReal_abs_inv_jaeschkeScale_mul_empiricalSup_sub_one_ge hX_indep hX_law
      (by norm_num)
  have h2 : Tendsto
      (fun n ↦ (P n).real
        {ω | (1 / 4 : ℝ) <
          (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n (α n) (fun i ↦ X n i ω)})
      atTop (𝓝 0) :=
    tendsto_probReal_inv_jaeschkeScale_mul_interiorSup_gt_of_trunc hX_indep hX_law
      hα_pos hα_zero hα_log (by norm_num)
  have hsum : Tendsto
      (fun n ↦
        (P n).real
          {ω | (1 / 4 : ℝ) ≤
            |(jaeschkeScale n)⁻¹ * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - 1|} +
        (P n).real
          {ω | (1 / 4 : ℝ) <
            (jaeschkeScale n)⁻¹ * stdUniformInteriorSup n (α n) (fun i ↦ X n i ω)})
      atTop (𝓝 0) := by
    simpa only [add_zero] using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop 16, hα_pos,
    hα_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hpos hlt
  exact probReal_maxLoc_mem_Ioc_le hn (hX_indep n) (hX_law n) ⟨hpos, hlt⟩ (by norm_num)

/-- **Canonical boundary localization** with $\alpha_n = (\log \log n)^{-1}$:
$\mathbb{P}_n(\tau_n \in (\alpha_n, 1 - \alpha_n]) \to 0$ as $n \to \infty$. -/
theorem tendsto_probReal_maxLoc_mem_Ioc_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n)) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈
          Set.Ioc (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n)})
      atTop (𝓝 0) := by
  have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog : Tendsto
      (fun n : ℕ ↦ Real.log (jaeschkeTruncSeq n)⁻¹ / Real.log (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine ((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp hll_top).congr fun n ↦ ?_
    rw [jaeschkeTruncSeq_def, inv_inv]
    rfl
  exact tendsto_probReal_maxLoc_mem_Ioc_zero_of_trunc hX_indep hX_law
    ((eventually_ge_atTop 16).mono fun _ hn ↦ jaeschkeTruncSeq_pos_of_sixteen_le hn)
    tendsto_jaeschkeTruncSeq_zero hlog

/-- Open-interval boundary localization:
$\mathbb{P}_n(\tau_n \in (\alpha_n, 1 - \alpha_n)) \to 0$ as $n \to \infty$. -/
theorem tendsto_probReal_maxLoc_mem_Ioo_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n)) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈
          Set.Ioo (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n)})
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (tendsto_probReal_maxLoc_mem_Ioc_zero hX_indep hX_law)
  exact measureReal_mono fun _ hω ↦ Set.Ioo_subset_Ioc_self hω

end IteratedLogAndLocalization

/-! ### 2. Symmetric remainder decomposition, interior shift, and boundary regimes -/

section SymmetricSplitAndOpenInterval

/-- Remainder term $\beta_n(y) = -\frac{1}{2}\,\mathbb{P}(\tau_n \in (\alpha_n, 1 - \alpha_n),\,
a_n V_n - b_n \le y)$ in the symmetric half-interval decomposition. -/
@[expose]
def jaeschkeSymmRem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) (y : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * P.real
    {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈
        Set.Ioo (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n) ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y}

/-- Function-level unfolding of `jaeschkeSymmRem`. -/
lemma jaeschkeSymmRem_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) :
    jaeschkeSymmRem P n X = fun y ↦
      -(1 / 2 : ℝ) * P.real
        {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈
            Set.Ioo (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n) ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} :=
  rfl

/-- Pointwise evaluation of `jaeschkeSymmRem`. -/
@[simp, grind =]
lemma jaeschkeSymmRem_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ)
    (X : Fin n → Ω → ℝ) (y : ℝ) :
    jaeschkeSymmRem P n X y =
      -(1 / 2 : ℝ) * P.real
        {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈
            Set.Ioo (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n) ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} :=
  rfl

/-- Eventual symmetric half-mass identity
$\mathbb{P}_n(\tau_n \le \alpha_n,\, \tilde{Y}_n \le y) =
\frac{1}{2}\,\mathbb{P}_n(\tilde{Y}_n \le y) + \beta_n(y)$, proved under standard Lean axioms. -/
theorem eventually_probReal_maxLoc_le_truncSeq_and_jaeschke_le_eq
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    (y : ℝ) :
    ∀ᶠ n in atTop,
      (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ jaeschkeTruncSeq n ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} =
      (1 / 2 : ℝ) * (P n).real
        {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
          jaeschkeShift n ≤ y} +
        jaeschkeSymmRem (P n) n (X n) y := by
  filter_upwards [eventually_ge_atTop 16,
    tendsto_jaeschkeTruncSeq_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with
    n hn hlt
  have hsplit := probReal_jaeschke_le_eq_two_mul_add (by omega : 0 < n) (hX_indep n) (hX_law n)
    ⟨jaeschkeTruncSeq_pos_of_sixteen_le hn, hlt⟩ y
  rw [jaeschkeSymmRem_apply]
  linarith

/-- Asymptotic vanishing $\beta_n(y) \to 0$ of the symmetric remainder term. -/
theorem tendsto_jaeschkeSymmRem_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    (y : ℝ) :
    Tendsto (fun n ↦ jaeschkeSymmRem (P n) n (X n) y) atTop (𝓝 0) := by
  have hinner : Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈
            Set.Ioo (jaeschkeTruncSeq n) (1 - jaeschkeTruncSeq n) ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (tendsto_probReal_maxLoc_mem_Ioo_zero hX_indep hX_law)
    exact measureReal_mono fun _ hω ↦ hω.1
  simpa only [jaeschkeSymmRem_apply, mul_zero] using hinner.const_mul (-(1 / 2 : ℝ))

/-- Lower boundary-tail convergence
$\mathbb{P}_n(\tau_n \le \alpha_n,\, \tilde{Y}_n \le y) \to \frac{1}{2} \exp(-2 e^{-y})$. -/
theorem tendsto_probReal_maxLoc_le_truncSeq_and_jaeschke_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    (y : ℝ) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ jaeschkeTruncSeq n ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
  have hcdf : Tendsto
      (fun n ↦ (P n).real
        {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
          jaeschkeShift n ≤ y})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-y)))) :=
    cdf_tendsto_jaeschke_weighted_empirical_supremum_limit
      (k := id) tendsto_id hX_indep hX_law y
  have hrhs : Tendsto
      (fun n ↦
        (1 / 2 : ℝ) * (P n).real
          {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) -
            jaeschkeShift n ≤ y} +
        jaeschkeSymmRem (P n) n (X n) y)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
    simpa only [add_zero] using
      (hcdf.const_mul (1 / 2 : ℝ)).add (tendsto_jaeschkeSymmRem_zero hX_indep hX_law y)
  exact hrhs.congr'
    ((eventually_probReal_maxLoc_le_truncSeq_and_jaeschke_le_eq hX_indep hX_law y).mono
      fun _ hn ↦ hn.symm)

/-- Finite-sample sub-interval decomposition
$\mathbb{P}(\tau_n \le x,\, \tilde{Y}_n \le y) =
\mathbb{P}(\tau_n \le a,\, \tilde{Y}_n \le y) +
\mathbb{P}(\tau_n \in (a, x],\, \tilde{Y}_n \le y)$ for $a \le x$, proved under standard Lean
axioms without requiring strict coordinate measurability beyond `HasLaw`. -/
theorem probReal_maxLoc_le_and_jaeschke_le_eq_add
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {a x : ℝ} (hax : a ≤ x) (y : ℝ) :
    P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ x ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} +
        P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} := by
  have hVec : HasLaw (fun ω i ↦ X i ω) (unifPi n) P := hX_indep.hasLaw_pi hX_law
  have htau_meas : Measurable (stdUniformMaxLoc n) := measurable_stdUniformMaxLoc n
  have hV_meas : Measurable fun u : Fin n → ℝ ↦
      jaeschkeScale n * stdUniformEmpiricalSup n u - jaeschkeShift n :=
    (measurable_const.mul (measurable_stdUniformEmpiricalSup n)).sub measurable_const
  let Fx : Set (Fin n → ℝ) :=
    {u | stdUniformMaxLoc n u ≤ x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n u - jaeschkeShift n ≤ y}
  let Fa : Set (Fin n → ℝ) :=
    {u | stdUniformMaxLoc n u ≤ a ∧
      jaeschkeScale n * stdUniformEmpiricalSup n u - jaeschkeShift n ≤ y}
  let Fax : Set (Fin n → ℝ) :=
    {u | stdUniformMaxLoc n u ∈ Set.Ioc a x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n u - jaeschkeShift n ≤ y}
  have hFx_meas : MeasurableSet Fx :=
    (htau_meas measurableSet_Iic).inter (hV_meas measurableSet_Iic)
  have hFa_meas : MeasurableSet Fa :=
    (htau_meas measurableSet_Iic).inter (hV_meas measurableSet_Iic)
  have hFax_meas : MeasurableSet Fax :=
    (htau_meas measurableSet_Ioc).inter (hV_meas measurableSet_Iic)
  have hpart : Fx = Fa ∪ Fax := by
    ext u
    simp only [Fx, Fa, Fax, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro ⟨hu, hV⟩
      rcases le_or_gt (stdUniformMaxLoc n u) a with hle | hgt
      · exact Or.inl ⟨hle, hV⟩
      · exact Or.inr ⟨⟨hgt, hu⟩, hV⟩
    · rintro (⟨hu, hV⟩ | ⟨⟨_, hu⟩, hV⟩)
      · exact ⟨hu.trans hax, hV⟩
      · exact ⟨hu, hV⟩
  have hdisj : Disjoint Fa Fax := by
    rw [Set.disjoint_left]
    rintro u ⟨hu1, _⟩ ⟨⟨hu2, _⟩, _⟩
    linarith
  have hsum : (unifPi n).real Fx = (unifPi n).real Fa + (unifPi n).real Fax := by
    rw [hpart, measureReal_union hdisj hFax_meas]
  have hx_eq : P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real Fx := hVec.measureReal_eq hFx_meas
  have ha_eq : P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ a ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real Fa := hVec.measureReal_eq hFa_meas
  have hax_eq : P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioc a x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      (unifPi n).real Fax := hVec.measureReal_eq hFax_meas
  rw [hx_eq, ha_eq, hax_eq, hsum]

/-- Joint cumulative distribution limit on the open unit interval: for every $x \in (0, 1)$ and
$y \in \mathbb{R}$,
$\mathbb{P}_n(\tau_n \le x,\, a_n V_n - b_n \le y) \to \frac{1}{2} \exp(-2 e^{-y})$. -/
theorem tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (y : ℝ) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
  have hmid : Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈ Set.Ioc (jaeschkeTruncSeq n) x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_probReal_maxLoc_mem_Ioc_zero hX_indep hX_law)
    filter_upwards [tendsto_jaeschkeTruncSeq_zero.eventually
      (gt_mem_nhds (sub_pos.mpr hx.2))] with n h1x
    refine measureReal_mono fun ω hω ↦ ?_
    exact ⟨hω.1.1, hω.1.2.trans (by linarith)⟩
  have hsum : Tendsto
      (fun n ↦
        (P n).real
          {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ jaeschkeTruncSeq n ∧
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y} +
        (P n).real
          {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ∈ Set.Ioc (jaeschkeTruncSeq n) x ∧
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)))) := by
    simpa only [add_zero] using
      (tendsto_probReal_maxLoc_le_truncSeq_and_jaeschke_le hX_indep hX_law y).add hmid
  refine hsum.congr' ?_
  filter_upwards [tendsto_jaeschkeTruncSeq_zero.eventually (gt_mem_nhds hx.1)] with n hax
  exact (probReal_maxLoc_le_and_jaeschke_le_eq_add (hX_indep n) (hX_law n) hax.le y).symm

/-- Lower boundary regime ($x \le 0$): for every $n \ge 1$ and $x \le 0$,
$\mathbb{P}(\tau_n \le x,\, a_n V_n - b_n \le y) = 0$ under standard Lean axioms, because
$\tau_n \in (0, 1)$ almost surely. -/
theorem probReal_maxLoc_le_and_jaeschke_le_of_nonpos
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {x : ℝ} (hx : x ≤ 0) (y : ℝ) :
    P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ x ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} = 0 := by
  have hae := ae_stdUniformMaxLoc_mem_Ioo hn hX_indep hX_law
  have hnull : P {ω | ¬ stdUniformMaxLoc n (fun i ↦ X i ω) ∈ Set.Ioo (0 : ℝ) 1} = 0 :=
    ae_iff.mp hae
  have hzero : P {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ x ∧
      jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) hnull
    intro hmem
    rw [Set.mem_ofPred_eq] at hω
    linarith [hω.1, hmem.1]
  rw [measureReal_def, hzero, ENNReal.toReal_zero]

/-- Upper boundary regime ($x \ge 1$): for every $n \ge 1$ and $x \ge 1$,
$\mathbb{P}(\tau_n \le x,\, a_n V_n - b_n \le y) = \mathbb{P}(a_n V_n - b_n \le y)$ under standard
Lean axioms, because $\tau_n < 1 \le x$ almost surely. -/
theorem probReal_maxLoc_le_and_jaeschke_le_of_one_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ i, HasLaw (X i) (uniformMeasure 0 1) P)
    {x : ℝ} (hx : 1 ≤ x) (y : ℝ) :
    P.real {ω | stdUniformMaxLoc n (fun i ↦ X i ω) ≤ x ∧
        jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) - jaeschkeShift n ≤ y} =
      P.real {ω | jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X i ω) -
        jaeschkeShift n ≤ y} := by
  refine measureReal_congr ?_
  filter_upwards [ae_stdUniformMaxLoc_mem_Ioo hn hX_indep hX_law] with ω hω
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hω.2.le.trans hx, h⟩⟩

end SymmetricSplitAndOpenInterval

/-! ### 3. Symmetric Bernoulli law on `{0, 1}` and asymptotic independence -/

section MainLimitTheorem

/-- Canonical symmetric Bernoulli probability measure on $\mathbb{R}$ placing mass $1 / 2$ at $1$
and mass $1 / 2$ at $0$. -/
@[expose]
def stdBernoulliHalfMeasure : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩

/-- Unfolding lemma for `stdBernoulliHalfMeasure`. -/
lemma stdBernoulliHalfMeasure_def :
    stdBernoulliHalfMeasure = bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num⟩ :=
  rfl

/-- `stdBernoulliHalfMeasure` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasure_stdBernoulliHalfMeasure :
    IsProbabilityMeasure stdBernoulliHalfMeasure := by
  rw [stdBernoulliHalfMeasure_def]
  infer_instance

/-- `stdBernoulliHalfMeasure` assigns probability $1 / 2$ to $\{1\}$. -/
@[simp, grind =]
lemma stdBernoulliHalfMeasure_real_singleton_one :
    stdBernoulliHalfMeasure.real {(1 : ℝ)} = 1 / 2 := by
  rw [stdBernoulliHalfMeasure_def,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by norm_num)]

/-- `stdBernoulliHalfMeasure` assigns probability $1 / 2$ to $\{0\}$. -/
@[simp, grind =]
lemma stdBernoulliHalfMeasure_real_singleton_zero :
    stdBernoulliHalfMeasure.real {(0 : ℝ)} = 1 / 2 := by
  rw [stdBernoulliHalfMeasure_def,
    bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton 0) (by norm_num) rfl]
  norm_num

/-- Cumulative distribution function of `stdBernoulliHalfMeasure` on $(-\infty, x]$. -/
theorem stdBernoulliHalfMeasure_real_Iic (x : ℝ) :
    stdBernoulliHalfMeasure.real (Set.Iic x) =
      if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  rw [stdBernoulliHalfMeasure_def]
  split_ifs with hx0 hx1
  · exact bernoulliMeasure_real_apply_of_notMem_of_notMem _ measurableSet_Iic
      (by simp; linarith) (by simp [hx0])
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ measurableSet_Iic
      (by simp [hx1]) (by simp; linarith)]
    norm_num
  · exact bernoulliMeasure_real_apply_of_mem_of_mem _ measurableSet_Iic
      (by simp; linarith) (by simp; linarith)

/-- Characterization of `HasLaw Z stdBernoulliHalfMeasure P'` on any probability space `P'` by
almost-everywhere measurability and the two atom probabilities
$\mathbb{P}'(Z = 1) = \mathbb{P}'(Z = 0) = 1 / 2$, proved under standard Lean axioms. -/
theorem hasLaw_stdBernoulliHalfMeasure_iff
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} :
    HasLaw Z stdBernoulliHalfMeasure P' ↔
      AEMeasurable Z P' ∧ P'.real {ω' | Z ω' = 1} = 1 / 2 ∧ P'.real {ω' | Z ω' = 0} = 1 / 2 := by
  constructor
  · intro hZ
    refine ⟨hZ.aemeasurable, ?_, ?_⟩
    · simpa using (hZ.measureReal_eq (p := fun t : ℝ ↦ t = 1)
        (measurableSet_singleton (1 : ℝ))).trans stdBernoulliHalfMeasure_real_singleton_one
    · simpa using (hZ.measureReal_eq (p := fun t : ℝ ↦ t = 0)
        (measurableSet_singleton (0 : ℝ))).trans stdBernoulliHalfMeasure_real_singleton_zero
  · rintro ⟨hZ_meas, hZ1, hZ0⟩
    let μZ : Measure ℝ := P'.map Z
    have hμZ_law : HasLaw Z μZ P' := hasLaw_map hZ_meas
    have _ : IsProbabilityMeasure μZ := hμZ_law.isProbabilityMeasure_iff.mp inferInstance
    have hμ1 : μZ.real {(1 : ℝ)} = 1 / 2 :=
      (hμZ_law.measureReal_eq (p := fun t : ℝ ↦ t = 1)
        (measurableSet_singleton 1)).symm.trans hZ1
    have hμ0 : μZ.real {(0 : ℝ)} = 1 / 2 :=
      (hμZ_law.measureReal_eq (p := fun t : ℝ ↦ t = 0)
        (measurableSet_singleton 0)).symm.trans hZ0
    have hdisj10 : Disjoint ({(1 : ℝ)} : Set ℝ) {(0 : ℝ)} := by simp
    have hpair_meas : MeasurableSet (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) :=
      (measurableSet_singleton 1).union (measurableSet_singleton 0)
    have hμ_pair : μZ.real (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) = 1 := by
      rw [measureReal_union hdisj10 (measurableSet_singleton 0), hμ1, hμ0]
      norm_num
    have hμ_compl : μZ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})ᶜ = 0 := by
      rw [← measureReal_eq_zero_iff, probReal_compl_eq_one_sub hpair_meas, hμ_pair, sub_self]
    refine ⟨hZ_meas, ?_⟩
    ext s hs
    have hdiff0 : μZ (s \ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) = 0 :=
      measure_mono_null (fun _ hu ↦ hu.2) hμ_compl
    have hs_eq : μZ.real s = μZ.real (s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) := by
      have hpart : s = (s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) ∪
          (s \ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) := (Set.inter_union_sdiff s _).symm
      have hdisj : Disjoint (s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}))
          (s \ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) := disjoint_inf_sdiff
      have hdiff_real : μZ.real (s \ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)})) = 0 := by
        rw [measureReal_def, hdiff0, ENNReal.toReal_zero]
      conv_lhs => rw [hpart]
      rw [measureReal_union hdisj (hs.diff hpair_meas), hdiff_real, add_zero]
    have hreal_eq : μZ.real s = stdBernoulliHalfMeasure.real s := by
      rw [hs_eq, stdBernoulliHalfMeasure_def]
      by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
      · have hint : s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) = {(1 : ℝ)} ∪ {(0 : ℝ)} := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          exact ⟨fun h ↦ h.2, by
            rintro (rfl | rfl)
            · exact ⟨h1, Or.inl rfl⟩
            · exact ⟨h0, Or.inr rfl⟩⟩
        rw [hint, hμ_pair, bernoulliMeasure_real_apply_of_mem_of_mem _ hs h1 h0]
      · have hint : s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) = {(1 : ℝ)} := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨?_, by rintro rfl; exact ⟨h1, Or.inl rfl⟩⟩
          rintro ⟨hu, rfl | rfl⟩
          · rfl
          · exact (h0 hu).elim
        rw [hint, hμ1, bernoulliMeasure_real_apply_of_mem_of_notMem _ hs h1 h0]
      · have hint : s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) = {(0 : ℝ)} := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff]
          refine ⟨?_, by rintro rfl; exact ⟨h0, Or.inr rfl⟩⟩
          rintro ⟨hu, rfl | rfl⟩
          · exact (h1 hu).elim
          · rfl
        rw [hint, hμ0, bernoulliMeasure_real_apply_of_notMem_of_mem _ hs h1 h0]
        norm_num
      · have hint : s ∩ (({(1 : ℝ)} : Set ℝ) ∪ {(0 : ℝ)}) = ∅ := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hu, rfl | rfl⟩
          · exact h1 hu
          · exact h0 hu
        rw [hint, measureReal_empty, bernoulliMeasure_real_apply_of_notMem_of_notMem _ hs h1 h0]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μZ s),
      ← ENNReal.ofReal_toReal (measure_ne_top stdBernoulliHalfMeasure s),
      ← measureReal_def, ← measureReal_def, hreal_eq]

private lemma probReal_le_of_bernoulli_atoms
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2) (x : ℝ) :
    P'.real {ω' | Z ω' ≤ x} = if x < 0 then 0 else if x < 1 then 1 / 2 else 1 := by
  have hZ : HasLaw Z stdBernoulliHalfMeasure P' :=
    hasLaw_stdBernoulliHalfMeasure_iff.mpr ⟨hZ_meas, hZ1, hZ0⟩
  exact (hZ.measureReal_eq (p := fun t : ℝ ↦ t ≤ x) measurableSet_Iic).trans
    (stdBernoulliHalfMeasure_real_Iic x)

private lemma probReal_le_of_hasLaw_gumbel_log_two
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Y : Ω' → ℝ} (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P') (y : ℝ) :
    P'.real {ω' | Y ω' ≤ y} = Real.exp (-2 * Real.exp (-y)) := by
  have h1 : P'.real {ω' | Y ω' ≤ y} = cdf (gumbelMeasure (Real.log 2) 1) y := by
    rw [hY_law.measureReal_eq (p := fun t : ℝ ↦ t ≤ y) measurableSet_Iic, cdf_eq_real]
    rfl
  rw [h1, cdf_gumbelMeasure_eq zero_lt_one (Real.log 2) y]
  have hsplit : -((y - Real.log 2) / 1) = Real.log 2 + (-y) := by ring
  rw [hsplit, Real.exp_add, Real.exp_log two_pos]
  congr 1
  ring

/-- **Pointwise joint limit and asymptotic factorization**: for every $x \in \mathbb{R} \setminus
\{0\}$ and $y \in \mathbb{R}$,
$$\lim_{n \to \infty} \mathbb{P}_n(\tau_n \le x,\, a_n V_n - b_n \le y)
  = \mathbb{P}'(Z \le x) \exp(-2 e^{-y})
  = \mathbb{P}'(Z \le x)\,\mathbb{P}'(Y \le y),$$
where $\mathbb{P}'(Z = 1) = \mathbb{P}'(Z = 0) = 1 / 2$ and $Y$ has law
$\mathrm{Gumbel}(\log 2, 1)$ under $\mathbb{P}'$. -/
theorem tendsto_probReal_maxLoc_and_jaeschke_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z Y : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2)
    (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P')
    {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ x ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 (P'.real {ω' | Z ω' ≤ x} * Real.exp (-2 * Real.exp (-y)))) ∧
      P'.real {ω' | Z ω' ≤ x} * Real.exp (-2 * Real.exp (-y)) =
        P'.real {ω' | Z ω' ≤ x} * P'.real {ω' | Y ω' ≤ y} := by
  refine ⟨?_, by rw [probReal_le_of_hasLaw_gumbel_log_two hY_law y]⟩
  rw [probReal_le_of_bernoulli_atoms hZ_meas hZ1 hZ0 x]
  split_ifs with hx0 hx1
  · rw [zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (probReal_maxLoc_le_and_jaeschke_le_of_nonpos hn (hX_indep n) (hX_law n) hx0.le y).symm
  · have hx_pos : 0 < x := lt_of_le_of_ne (le_of_not_gt hx0) hx.symm
    exact tendsto_probReal_maxLoc_and_jaeschke_le_of_mem_Ioo hX_indep hX_law ⟨hx_pos, hx1⟩ y
  · rw [one_mul]
    refine (cdf_tendsto_jaeschke_weighted_empirical_supremum_limit
      (k := id) tendsto_id hX_indep hX_law y).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (probReal_maxLoc_le_and_jaeschke_le_of_one_le hn (hX_indep n) (hX_law n)
      (le_of_not_gt hx1) y).symm

/-- **Joint convergence in distribution and asymptotic independence**: $(\tau_n, a_n V_n - b_n)$
converges in distribution to $(Z, Y)$ whenever $Z$ and $Y$ are independent random variables on
$(\Omega', P')$ with $\mathbb{P}'(Z = 1) = \mathbb{P}'(Z = 0) = 1 / 2$ and
$Y \sim \mathrm{Gumbel}(\log 2, 1)$. -/
theorem tendstoInDistribution_maxLoc_and_jaeschke
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z Y : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2)
    (hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P')
    (hZY_indep : IndepFun Z Y P') :
    TendstoInDistribution
      (fun n ω ↦
        (stdUniformMaxLoc n (fun i ↦ X n i ω),
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n))
      atTop (fun ω' ↦ (Z ω', Y ω')) P P' := by
  refine tendstoInDistribution_prodMk_of_tendsto_measureReal_le
    (fun n ↦ (measurable_stdUniformMaxLoc n).comp_aemeasurable
      (aemeasurable_pi_iff.mpr fun i ↦ (hX_law n i).aemeasurable))
    (fun n ↦ aemeasurable_jaeschke_stat (fun i ↦ (hX_law n i).aemeasurable))
    hZ_meas hY_law.aemeasurable ?_
  rintro x y ⟨hZx_null, _⟩
  have hx : x ≠ 0 := by
    rintro rfl
    have h0 : P'.real {ω' | Z ω' = 0} = 0 := by simp [measureReal_def, hZx_null]
    linarith [hZ0]
  have hprod : P'.real {ω' | Z ω' ≤ x ∧ Y ω' ≤ y} =
      P'.real {ω' | Z ω' ≤ x} * P'.real {ω' | Y ω' ≤ y} := by
    have hm := hZY_indep.measure_inter_preimage_eq_mul
      (Set.Iic x) (Set.Iic y) measurableSet_Iic measurableSet_Iic
    have hset : {ω' | Z ω' ≤ x ∧ Y ω' ≤ y} = Z ⁻¹' Set.Iic x ∩ Y ⁻¹' Set.Iic y := rfl
    rw [hset, measureReal_def, hm, ENNReal.toReal_mul]
    rfl
  obtain ⟨htend, hfac⟩ :=
    tendsto_probReal_maxLoc_and_jaeschke_le hX_indep hX_law hZ_meas hZ1 hZ0 hY_law hx y
  rw [hprod, ← hfac]
  exact htend

/-- **Marginal distributional convergence of the maximizer location**: as $n \to \infty$, all
probability mass of $\tau_n$ shifts equally into the boundary endpoints $\{0, 1\}$, so
$\tau_n \xrightarrow{\mathcal{D}} Z$ for any random variable $Z$ with
$\mathbb{P}'(Z = 1) = \mathbb{P}'(Z = 0) = 1 / 2$. -/
theorem tendstoInDistribution_stdUniformMaxLoc
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ_meas : AEMeasurable Z P')
    (hZ1 : P'.real {ω' | Z ω' = 1} = 1 / 2)
    (hZ0 : P'.real {ω' | Z ω' = 0} = 1 / 2) :
    TendstoInDistribution
      (fun n ω ↦ stdUniformMaxLoc n (fun i ↦ X n i ω))
      atTop Z P P' := by
  let P₀ : Measure (ℝ × ℝ) := stdBernoulliHalfMeasure.prod (gumbelMeasure (Real.log 2) 1)
  have hZ₀_law : HasLaw (Prod.fst : ℝ × ℝ → ℝ) stdBernoulliHalfMeasure P₀ :=
    measurePreserving_fst.hasLaw
  have hY₀_law : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gumbelMeasure (Real.log 2) 1) P₀ :=
    measurePreserving_snd.hasLaw
  obtain ⟨hZ₀_meas, hZ₀_1, hZ₀_0⟩ := hasLaw_stdBernoulliHalfMeasure_iff.mp hZ₀_law
  have hZY₀_indep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P₀ :=
    (indepFun_iff_hasLaw_prodMk_prod hZ₀_law hY₀_law).mpr HasLaw.id
  have hjoint := tendstoInDistribution_maxLoc_and_jaeschke
    hX_indep hX_law hZ₀_meas hZ₀_1 hZ₀_0 hY₀_law hZY₀_indep
  have hfst := hjoint.continuous_comp continuous_fst
  have hZ_law : HasLaw Z stdBernoulliHalfMeasure P' :=
    hasLaw_stdBernoulliHalfMeasure_iff.mpr ⟨hZ_meas, hZ1, hZ0⟩
  refine ⟨hfst.forall_aemeasurable, hZ_meas, ?_⟩
  have hlim_eq :
      (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨P₀.map (Prod.fst ∘ fun p : ℝ × ℝ ↦ (p.1, p.2)), inferInstance⟩ :=
    Subtype.ext (hZ_law.map_eq.trans hZ₀_law.map_eq.symm)
  rw [hlim_eq]
  exact hfst.tendsto

/-- **Sharpness of the continuity-point exclusion $x \neq 0$**: at the atom $x = 0$ of $Z$, for
every $y \in \mathbb{R}$, $\mathbb{P}_n(\tau_n \le 0,\, a_n V_n - b_n \le y) = 0$ for all $n \ge 1$
and therefore fails to converge to
$\mathbb{P}(Z \le 0) \exp(-2 e^{-y}) = \frac{1}{2} \exp(-2 e^{-y}) > 0$, proved under standard Lean
axioms. -/
theorem not_tendsto_probReal_maxLoc_and_jaeschke_le_at_zero
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)}
    {X : (n : ℕ) → Fin n → Ω n → ℝ}
    (hX_indep : ∀ n, iIndepFun (X n) (P n))
    (hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) (P n))
    (y : ℝ) :
    ¬ Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ 0 ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 (stdBernoulliHalfMeasure.real (Set.Iic 0) * Real.exp (-2 * Real.exp (-y)))) := by
  intro htend
  have hzero : Tendsto
      (fun n ↦ (P n).real
        {ω | stdUniformMaxLoc n (fun i ↦ X n i ω) ≤ 0 ∧
          jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n ≤ y})
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (probReal_maxLoc_le_and_jaeschke_le_of_nonpos hn (hX_indep n) (hX_law n) le_rfl y).symm
  have heq := tendsto_nhds_unique htend hzero
  have hber0 : stdBernoulliHalfMeasure.real (Set.Iic 0) = 1 / 2 := by
    rw [stdBernoulliHalfMeasure_real_Iic 0]
    norm_num
  rw [hber0] at heq
  have hpos : 0 < (1 / 2 : ℝ) * Real.exp (-2 * Real.exp (-y)) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  exact hpos.ne' heq

/-- **Concrete intended-domain joint realization**: on the countable uniform product space
$(\mathbb{R}^{\mathbb{N}}, \mathrm{Uniform}(0, 1)^{\otimes \mathbb{N}})$ and the independent
product target space $(\mathbb{R} \times \mathbb{R}, \mathrm{Bernoulli}(1/2) \otimes
\mathrm{Gumbel}(\log 2, 1))$, all hypotheses of the asymptotic independence theorem hold jointly
and $(\tau_n, a_n V_n - b_n) \xrightarrow{\mathcal{D}} (Z, Y)$. -/
theorem exists_main_theorem_witness :
    let P_inf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let X : (n : ℕ) → Fin n → (ℕ → ℝ) → ℝ := fun _ i ω ↦ ω i
    let P_lim : Measure (ℝ × ℝ) := stdBernoulliHalfMeasure.prod (gumbelMeasure (Real.log 2) 1)
    let Z : ℝ × ℝ → ℝ := Prod.fst
    let Y : ℝ × ℝ → ℝ := Prod.snd
    (∀ n, iIndepFun (X n) P_inf) ∧
      (∀ n i, HasLaw (X n i) (uniformMeasure 0 1) P_inf) ∧
      AEMeasurable Z P_lim ∧
      P_lim.real {p | Z p = 1} = 1 / 2 ∧
      P_lim.real {p | Z p = 0} = 1 / 2 ∧
      HasLaw Y (gumbelMeasure (Real.log 2) 1) P_lim ∧
      IndepFun Z Y P_lim ∧
      TendstoInDistribution
        (fun n ω ↦
          (stdUniformMaxLoc n (fun i ↦ X n i ω),
            jaeschkeScale n * stdUniformEmpiricalSup n (fun i ↦ X n i ω) - jaeschkeShift n))
        atTop (fun p ↦ (Z p, Y p)) (fun _ ↦ P_inf) P_lim := by
  intro P_inf X P_lim Z Y
  have hX_indep : ∀ n, iIndepFun (X n) P_inf := fun _ ↦
    (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1)).precomp Fin.val_injective
  have hX_law : ∀ n i, HasLaw (X n i) (uniformMeasure 0 1) P_inf := fun _ i ↦
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) i).hasLaw
  have hZ_law : HasLaw Z stdBernoulliHalfMeasure P_lim := measurePreserving_fst.hasLaw
  have hY_law : HasLaw Y (gumbelMeasure (Real.log 2) 1) P_lim := measurePreserving_snd.hasLaw
  obtain ⟨hZ_meas, hZ1, hZ0⟩ := hasLaw_stdBernoulliHalfMeasure_iff.mp hZ_law
  have hZY_indep : IndepFun Z Y P_lim :=
    (indepFun_iff_hasLaw_prodMk_prod hZ_law hY_law).mpr HasLaw.id
  exact ⟨hX_indep, hX_law, hZ_meas, hZ1, hZ0, hY_law, hZY_indep,
    tendstoInDistribution_maxLoc_and_jaeschke
      hX_indep hX_law hZ_meas hZ1 hZ0 hY_law hZY_indep⟩

end MainLimitTheorem

end Papers.arxiv_2512_17674
