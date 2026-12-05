module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2502_02535.Subcritical
public import Papers.arxiv_2502_02535.Supercritical

/-!
# Intended-Domain Witnesses and Counterexamples for the Derrida–Retaux Model

This module provides concrete intended-domain non-vacuity witnesses for the supercritical and
subcritical regimes at tax $a = 2$ (both for genuinely random summand counts and for deterministic
summand counts), together with self-contained counterexamples on genuine probability measures on
$\mathbb{N}$ documenting the four proof/statement discrepancies recorded for `arXiv:2502.02535v1`:

1. **Joint intended-domain non-vacuity witnesses at tax $a = 2$**:
   - `Papers.arxiv_2502_02535.theorem1_supercritical_witness_tax_two`: non-constant initial law
     $\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_4$ and non-constant random count law
     $\nu = \frac{2}{9}\delta_1 + \frac{7}{9}\delta_2$ ($\mathbb{E}[N] = 16/9$,
     $(\mathbb{E}[N])^{1/2} = 4/3$) jointly satisfying all supercritical hypotheses and $Q > 0$.
   - `Papers.arxiv_2502_02535.theorem1_subcritical_witness_tax_two`: non-constant initial law
     $\mu_0 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$ and non-constant bounded count law
     $\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$ ($M = 2$) jointly satisfying all subcritical
     hypotheses ($D_0(3/2, 2) = -13/8 < 0$) and $Q = 0$.
   - `Papers.arxiv_2502_02535.theorem2_supercritical_witness_tax_two` and
     `Papers.arxiv_2502_02535.theorem2_subcritical_witness_tax_two`: deterministic-count witnesses
     at
     $a = 2$ with $m_0 = 4$ ($D_0(2, 4) = 7 > 0$, $Q > 0$) and $m_0 = 2$ ($D_0(3/2, 2) = -13/8 < 0$,
     $Q = 0$).
2. **Unbounded-count counterexample to finite exponential moments in the discriminant lemma**:
   `Papers.arxiv_2502_02535.heavyTailCountMeasure` defines the probability law $\nu_{\mathrm{ht}}$
   on
   $\mathbb{N}$ with $\nu_{\mathrm{ht}}(\{0\}) = 0$ and
   $\nu_{\mathrm{ht}}(\{k\}) = 4 / (k (k + 1) (k + 2))$ for $k \ge 1$, satisfying
   $\nu_{\mathrm{ht},\mathbb{R}}((1, \infty)) = 1/3 > 0$ and $\mathbb{E}[N] = 2$. For $a = 1$ and
   $\mu_0 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$,
   `Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure` shows $D_0(2, 2) > 0$ and
   $Q > 0$, while for every $s \in (1, 2)$ neither $k \mapsto s^k$ nor $k \mapsto k s^k$ is
   integrable under $X_1$, so the Bochner discriminant collapses to $0$ (and never diverges to
   $+\infty$) whereas `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` evaluates to $\top$.
3. **Concrete convexity vs concavity witness, upper-tail index counterexample, and comonotone
   covariance counterexample**:
   `Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete`,
   `Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false`, and
   `Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false`.

## Main declarations

- `Papers.arxiv_2502_02535.theorem1_supercritical_witness_tax_two`,
  `Papers.arxiv_2502_02535.theorem1_subcritical_witness_tax_two`,
  `Papers.arxiv_2502_02535.theorem2_supercritical_witness_tax_two`,
  `Papers.arxiv_2502_02535.theorem2_subcritical_witness_tax_two`: joint intended-domain witnesses
  at tax
  $a = 2$.
- `Papers.arxiv_2502_02535.heavyTailCountMeasure`,
  `Papers.arxiv_2502_02535.heavyTailCountMeasure_def`,
  `Papers.arxiv_2502_02535.heavyTailCountMeasure_singleton`,
  `Papers.arxiv_2502_02535.heavyTailCountMeasure_real_singleton`,
  `Papers.arxiv_2502_02535.heavyTailCountMeasure_singleton_zero`,
  `Papers.arxiv_2502_02535.instIsProbabilityMeasureHeavyTailCountMeasure`,
  `Papers.arxiv_2502_02535.instHasFiniteOffspringMeanHeavyTailCountMeasure`,
  `Papers.arxiv_2502_02535.heavyTailCountMeasure_real_Ioi_one`,
  `Papers.arxiv_2502_02535.offspringMean_heavyTailCountMeasure`: heavy-tailed finite-mean count
  law on
  $\mathbb{N}\setminus\{0\}$ with mean $2$ and no exponential moments above $1$.
- `Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure`,
  `Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete`,
  `Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false`,
  `Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false`: concrete counterexamples for
  the four
  source discrepancies.

## Source correspondence

- `main.tex` (`arXiv:2502.02535v1`):
  - Section 2, Theorem 1 and Theorem 2 (lines 77–92):
    `Papers.arxiv_2502_02535.theorem1_supercritical_witness_tax_two`,
    `Papers.arxiv_2502_02535.theorem1_subcritical_witness_tax_two`,
    `Papers.arxiv_2502_02535.theorem2_supercritical_witness_tax_two`,
    `Papers.arxiv_2502_02535.theorem2_subcritical_witness_tax_two`.
  - Section 3.2, Lemma 1 (lines 124–133, 158–218):
    `Papers.arxiv_2502_02535.heavyTailCountMeasure`,
    `Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure`.
  - Section 3.2, `\label{6}` (line 193):
    `Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete`.
  - Section 3.2, Lemma 2 proof (line 238):
    `Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false`.
  - Section 3.3, Lemma 3 proof (lines 297–298):
    `Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false`.

## Formalization Notes

- **Section 3.2, Lemma 1 (lines 124–133, 158–218, `arXiv:2502.02535v1`)**: without exponential
  moments of $N$, $\mathbb{E}[s^{X_1}] = \infty$ and $\mathbb{E}[X_1 s^{X_1}] = \infty$ can occur at
  every $s \in (1, (\mathbb{E}[N])^{1/a})$ even when all standing assumptions and
  $D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$ hold
  (`Papers.arxiv_2502_02535.lemma1_counterexample_heavyTailCountMeasure`). Both the conditional $Q
  = 0$
  formulation
  (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero`)
  and the extended-real formulation (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`)
  repair the
  divergence step.
- **Section 3.2, Eq. (6) proof (line 193, `arXiv:2502.02535v1`)**: $f_1(y) = a(\mathbb{E}[N])^{y/a}$
  is convex rather than concave on $[0, a]$
  (`Papers.arxiv_2502_02535.erratum_eq6_not_concaveOn_concrete`), and convexity places $f_1$ below
  its
  secant chord $f_2(y) = y(\mathbb{E}[N] - 1) + a$.
- **Section 3.2, Lemma 2 proof (line 238, `arXiv:2502.02535v1`)**: the strict lower threshold
  $X_n > a(k - 1) + 1$ for $k \ge 1$ omits $X_n = 1$ at $k = 1$, making the displayed first
  inequality fail when $X_0 \in \{0, 1\}$
  (`Papers.arxiv_2502_02535.erratum_lemma2_strict_lower_sum_false`).
- **Section 3.3, Lemma 3 proof (lines 297–298, `arXiv:2502.02535v1`)**: the intermediate inequality
  $\mathbb{E}[N v^N] \le \mathbb{E}[N]\,\mathbb{E}[v^N]$ reverses Chebyshev's comonotone inequality
  for non-constant $N$ and $v = F_0(s) > 1$
  (`Papers.arxiv_2502_02535.erratum_lemma3_reversed_chebyshev_false`), whereas the needed bound
  $\mathbb{E}[N v^N] \le M\,\mathbb{E}[v^N]$ holds directly from $N \le M$ almost surely.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. Private evaluation and support helpers for finite-support laws -/

section Helpers

private lemma integral_binaryOffspringMeasure_eq {p₀ p₁ p₂ : ℝ} (hp₀ : 0 ≤ p₀) (hp₁ : 0 ≤ p₁)
    (hp₂ : 0 ≤ p₂) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂binaryOffspringMeasure p₀ p₁ p₂ = p₀ * f 0 + p₁ * f 1 + p₂ * f 2 := by
  have hi0 : Integrable f (ENNReal.ofReal p₀ • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi1 : Integrable f (ENNReal.ofReal p₁ • Measure.dirac 1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal p₂ • Measure.dirac 2) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [binaryOffspringMeasure_def, integral_add_measure (hi0.add_measure hi1) hi2,
    integral_add_measure hi0 hi1]
  simp [integral_smul_measure, ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁,
    ENNReal.toReal_ofReal hp₂]

private lemma ae_le_two_binaryOffspringMeasure (p₀ p₁ p₂ : ℝ) :
    ∀ᵐ k : ℕ ∂binaryOffspringMeasure p₀ p₁ p₂, (k : ℝ) ≤ 2 := by
  rw [ae_iff]
  have hsub : {k : ℕ | ¬ (k : ℝ) ≤ 2} ⊆ ({0, 1, 2} : Set ℕ)ᶜ := fun k hk hmem ↦ by
    rcases hmem with rfl | rfl | rfl <;> norm_num at hk
  refine measure_mono_null hsub ?_
  rw [binaryOffspringMeasure_apply]
  simp

private lemma ofReal_lt_one_of_lt_one {p : ℝ} (hp : p < 1) : ENNReal.ofReal p < 1 := by
  rw [← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hp

private lemma binaryOffspringMeasure_singleton_lt_one {p₀ p₁ p₂ : ℝ}
    (hp₀ : p₀ < 1) (hp₁ : p₁ < 1) (hp₂ : p₂ < 1) (c : ℕ) :
    binaryOffspringMeasure p₀ p₁ p₂ {c} < 1 := by
  rw [binaryOffspringMeasure_apply]
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [ofReal_lt_one_of_lt_one hp₀]
  · rcases eq_or_ne c 1 with rfl | hc1
    · simp [ofReal_lt_one_of_lt_one hp₁]
    · rcases eq_or_ne c 2 with rfl | hc2
      · simp [ofReal_lt_one_of_lt_one hp₂]
      · simp [Ne.symm hc0, Ne.symm hc1, Ne.symm hc2]

private lemma binaryOffspringMeasure_real_Ioi_one_pos {p₀ p₁ p₂ : ℝ} (hp₂ : 0 < p₂) :
    0 < (binaryOffspringMeasure p₀ p₁ p₂).real (Set.Ioi 1) := by
  have hsub : ({2} : Set ℕ) ⊆ Set.Ioi 1 := Set.singleton_subset_iff.mpr (by decide)
  have hle : binaryOffspringMeasure p₀ p₁ p₂ {2} ≤ binaryOffspringMeasure p₀ p₁ p₂ (Set.Ioi 1) :=
    measure_mono hsub
  have h2 : binaryOffspringMeasure p₀ p₁ p₂ {2} = ENNReal.ofReal p₂ := by
    rw [binaryOffspringMeasure_apply]
    simp
  have hpos : 0 < binaryOffspringMeasure p₀ p₁ p₂ (Set.Ioi 1) :=
    (ENNReal.ofReal_pos.mpr hp₂).trans_le (h2 ▸ hle)
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)

end Helpers

/-! ### 2. Joint intended-domain non-vacuity witnesses at tax $a = 2$ -/

section IntendedDomainWitnesses

/-- Joint intended-domain supercriticality witness at tax $a = 2$ for the random-count model:
with non-constant initial law $\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_4$ and non-constant
count law $\nu = \frac{2}{9}\delta_1 + \frac{7}{9}\delta_2$, both laws have finite mean,
$\nu(\{0\}) = 0$, $\nu_{\mathbb{R}}((1, \infty)) > 0$, $\mathbb{E}[N] = 16 / 9$,
$(\mathbb{E}[N])^{1/2} = 4 / 3$, $D_0((\mathbb{E}[N])^{1/2}, \mathbb{E}[N]) > 0$, and the free
energy satisfies $Q > 0$. -/
theorem theorem1_supercritical_witness_tax_two :
    let μ₀ : Measure ℕ :=
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 + ENNReal.ofReal (1 / 2) • Measure.dirac 4
    let ν : Measure ℕ := binaryOffspringMeasure 0 (2 / 9) (7 / 9)
    HasFiniteOffspringMean μ₀ ∧
      HasFiniteOffspringMean ν ∧
      ν {0} = 0 ∧
      0 < ν.real (Set.Ioi 1) ∧
      (∀ c : ℕ, μ₀ {c} < 1) ∧
      (∀ c : ℕ, ν {c} < 1) ∧
      offspringMean ν = 16 / 9 ∧
      (offspringMean ν) ^ (1 / (2 : ℝ)) = 4 / 3 ∧
      0 < derridaRetauxDiscr 2 μ₀ ((offspringMean ν) ^ (1 / (2 : ℝ))) (offspringMean ν) ∧
      0 < derridaRetauxFreeEnergy 2 μ₀ ν := by
  intro μ₀ ν
  have hprobμ : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    dsimp only [μ₀]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    (hasFiniteOffspringMean_iff μ₀).mpr ⟨hprobμ,
      ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
        ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)⟩
  have hν : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hν0 : ν {0} = 0 := by
    dsimp only [ν]
    rw [binaryOffspringMeasure_apply]
    simp
  have hν1 : 0 < ν.real (Set.Ioi 1) :=
    binaryOffspringMeasure_real_Ioi_one_pos (by norm_num)
  have hncμ : ∀ c : ℕ, μ₀ {c} < 1 := fun c ↦ by
    dsimp only [μ₀]
    rcases eq_or_ne c 0 with rfl | hc0
    · simp
    · rcases eq_or_ne c 4 with rfl | hc4
      · simp
      · simp [Measure.dirac_apply' _ (measurableSet_singleton c), Ne.symm hc0, Ne.symm hc4]
  have hncν : ∀ c : ℕ, ν {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hm : offspringMean ν = 16 / 9 := by
    dsimp only [ν]
    rw [offspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hrpow : (offspringMean ν) ^ (1 / (2 : ℝ)) = 4 / 3 := by
    rw [hm]
    have hsq : (16 / 9 : ℝ) = (4 / 3 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    norm_num
  have hmom : pgfFirstMoment (4 / 3 : ℝ) μ₀ = 512 / 81 := by
    rw [pgfFirstMoment_def]
    dsimp only [μ₀]
    have hi0 : Integrable (fun k : ℕ ↦ (k : ℝ) * (4 / 3 : ℝ) ^ k)
        (ENNReal.ofReal (1 / 2) • Measure.dirac 0) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hi4 : Integrable (fun k : ℕ ↦ (k : ℝ) * (4 / 3 : ℝ) ^ k)
        (ENNReal.ofReal (1 / 2) • Measure.dirac 4) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi0 hi4]
    simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hpgf : TauCeti.Probability.pgf id μ₀ (4 / 3 : ℝ) = 337 / 162 := by
    rw [TauCeti.Probability.pgf_def]
    dsimp only [μ₀]
    have hi0 : Integrable (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (id k))
        (ENNReal.ofReal (1 / 2) • Measure.dirac 0) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hi4 : Integrable (fun k : ℕ ↦ (4 / 3 : ℝ) ^ (id k))
        (ENNReal.ofReal (1 / 2) • Measure.dirac 4) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi0 hi4]
    simp only [integral_smul_measure, integral_dirac, id_eq, smul_eq_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hD0 : 0 < derridaRetauxDiscr 2 μ₀ ((offspringMean ν) ^ (1 / (2 : ℝ))) (offspringMean ν) := by
    rw [hrpow, hm, derridaRetauxDiscr_def, hmom, hpgf]
    norm_num
  have hQ : 0 < derridaRetauxFreeEnergy 2 μ₀ ν :=
    derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos 2 (by decide) μ₀ ν hν0 hν1 hD0
  exact ⟨hμ₀, hν, hν0, hν1, hncμ, hncν, hm, hrpow, hD0, hQ⟩

/-- Joint intended-domain subcriticality witness at tax $a = 2$ for an almost-surely bounded
non-constant random count: with $\mu_0 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$,
$\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, and $M = 2$, all standing and subcritical
hypotheses hold jointly with $D_0(3 / 2, 2) = -13 / 8 < 0$ and $Q = 0$. -/
theorem theorem1_subcritical_witness_tax_two :
    let μ₀ : Measure ℕ := binaryOffspringMeasure (1 / 4) (3 / 4) 0
    let ν : Measure ℕ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
    HasFiniteOffspringMean μ₀ ∧
      HasFiniteOffspringMean ν ∧
      (∀ c : ℕ, μ₀ {c} < 1) ∧
      (∀ c : ℕ, ν {c} < 1) ∧
      ν {0} = 0 ∧
      0 < ν.real (Set.Ioi 1) ∧
      (∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ 2) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + (2 - 1) / (2 : ℝ)) ^ k) μ₀ ∧
      derridaRetauxDiscr 2 μ₀ (3 / 2) 2 = -13 / 8 ∧
      derridaRetauxDiscr 2 μ₀ (1 + (2 - 1) / (2 : ℝ)) 2 < 0 ∧
      derridaRetauxFreeEnergy 2 μ₀ ν = 0 := by
  intro μ₀ ν
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hν : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hncμ : ∀ c : ℕ, μ₀ {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hncν : ∀ c : ℕ, ν {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hν0 : ν {0} = 0 := by
    dsimp only [ν]
    rw [binaryOffspringMeasure_apply]
    simp
  have hν1 : 0 < ν.real (Set.Ioi 1) :=
    binaryOffspringMeasure_real_Ioi_one_pos (by norm_num)
  have hM : ∀ᵐ k : ℕ ∂ν, (k : ℝ) ≤ 2 :=
    ae_le_two_binaryOffspringMeasure 0 (1 / 2) (1 / 2)
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + (2 - 1) / (2 : ℝ)) ^ k) μ₀ :=
    integrable_mul_pow_of_ae_le (by norm_num)
      (ae_le_two_binaryOffspringMeasure (1 / 4) (3 / 4) 0)
  have hD_val : derridaRetauxDiscr 2 μ₀ (3 / 2) 2 = -13 / 8 := by
    rw [derridaRetauxDiscr_def, pgfFirstMoment_def]
    dsimp only [μ₀]
    rw [integral_binaryOffspringMeasure_eq (by norm_num) (by norm_num) le_rfl,
      pgf_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl]
    norm_num
  have hD_neg : derridaRetauxDiscr 2 μ₀ (1 + (2 - 1) / (2 : ℝ)) 2 < 0 := by
    have hs : (1 + (2 - 1) / (2 : ℝ)) = 3 / 2 := by norm_num
    rw [hs, hD_val]
    norm_num
  have hQ : derridaRetauxFreeEnergy 2 μ₀ ν = 0 :=
    derridaRetauxFreeEnergy_eq_zero_of_derridaRetauxDiscr_neg 2 (by decide) μ₀ ν hν0 hν1 hM hint
      hD_neg
  exact ⟨hμ₀, hν, hncμ, hncν, hν0, hν1, hM, hint, hD_val, hD_neg, hQ⟩

/-- Deterministic-count supercriticality witness at tax $a = 2$ and fixed count $m_0 = 4$:
for $\mu_0 = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_2$, $\mu_0$ is non-constant with finite mean,
$D_0(4^{1/2}, 4) = 7 > 0$, and $Q > 0$ under $\delta_4$. -/
theorem theorem2_supercritical_witness_tax_two :
    let μ₀ : Measure ℕ := binaryOffspringMeasure (1 / 2) 0 (1 / 2)
    HasFiniteOffspringMean μ₀ ∧
      (∀ c : ℕ, μ₀ {c} < 1) ∧
      derridaRetauxDiscr 2 μ₀ ((4 : ℝ) ^ (1 / (2 : ℝ))) 4 = 7 ∧
      0 < derridaRetauxDiscr 2 μ₀ ((4 : ℝ) ^ (1 / (2 : ℝ))) 4 ∧
      0 < derridaRetauxFreeEnergy 2 μ₀ (Measure.dirac 4) := by
  intro μ₀
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hncμ : ∀ c : ℕ, μ₀ {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hrpow : (4 : ℝ) ^ (1 / (2 : ℝ)) = 2 := by
    have hsq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [hsq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hD_val : derridaRetauxDiscr 2 μ₀ ((4 : ℝ) ^ (1 / (2 : ℝ))) 4 = 7 := by
    rw [hrpow, derridaRetauxDiscr_def, pgfFirstMoment_def]
    dsimp only [μ₀]
    rw [integral_binaryOffspringMeasure_eq (by norm_num) le_rfl (by norm_num),
      pgf_binaryOffspringMeasure (by norm_num) le_rfl (by norm_num)]
    norm_num
  have hD_pos : 0 < derridaRetauxDiscr 2 μ₀ ((4 : ℝ) ^ (1 / (2 : ℝ))) 4 := by
    rw [hD_val]
    norm_num
  have hQ : 0 < derridaRetauxFreeEnergy 2 μ₀ (Measure.dirac 4) :=
    derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos 2 4 (by decide) (by decide) μ₀
      hD_pos
  exact ⟨hμ₀, hncμ, hD_val, hD_pos, hQ⟩

/-- Deterministic-count subcriticality witness at tax $a = 2$ and fixed count $m_0 = 2$:
for $\mu_0 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, $\mu_0$ is non-constant with finite mean,
$D_0(3 / 2, 2) = -13 / 8 < 0$, and $Q = 0$ under $\delta_2$. -/
theorem theorem2_subcritical_witness_tax_two :
    let μ₀ : Measure ℕ := binaryOffspringMeasure (1 / 4) (3 / 4) 0
    HasFiniteOffspringMean μ₀ ∧
      (∀ c : ℕ, μ₀ {c} < 1) ∧
      Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + ((2 : ℝ) - 1) / (2 : ℝ)) ^ k) μ₀ ∧
      derridaRetauxDiscr 2 μ₀ (3 / 2) 2 = -13 / 8 ∧
      derridaRetauxDiscr 2 μ₀ (1 + ((2 : ℝ) - 1) / (2 : ℝ)) 2 < 0 ∧
      derridaRetauxFreeEnergy 2 μ₀ (Measure.dirac 2) = 0 := by
  intro μ₀
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl (by norm_num)
  have hncμ : ∀ c : ℕ, μ₀ {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hint : Integrable (fun k : ℕ ↦ (k : ℝ) * (1 + ((2 : ℝ) - 1) / (2 : ℝ)) ^ k) μ₀ :=
    integrable_mul_pow_of_ae_le (by norm_num)
      (ae_le_two_binaryOffspringMeasure (1 / 4) (3 / 4) 0)
  have hD_val : derridaRetauxDiscr 2 μ₀ (3 / 2) 2 = -13 / 8 := by
    rw [derridaRetauxDiscr_def, pgfFirstMoment_def]
    dsimp only [μ₀]
    rw [integral_binaryOffspringMeasure_eq (by norm_num) (by norm_num) le_rfl,
      pgf_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl]
    norm_num
  have hD_neg : derridaRetauxDiscr 2 μ₀ (1 + ((2 : ℝ) - 1) / (2 : ℝ)) 2 < 0 := by
    have hs : (1 + ((2 : ℝ) - 1) / (2 : ℝ)) = 3 / 2 := by norm_num
    rw [hs, hD_val]
    norm_num
  have hQ : derridaRetauxFreeEnergy 2 μ₀ (Measure.dirac 2) = 0 :=
    derridaRetauxFreeEnergy_eq_zero_of_dirac_of_derridaRetauxDiscr_neg 2 2 (by decide) (by decide)
      μ₀ hint hD_neg
  exact ⟨hμ₀, hncμ, hint, hD_val, hD_neg, hQ⟩

end IntendedDomainWitnesses

/-! ### 3. Heavy-tailed count measure and unbounded-$N$ discriminant counterexample -/

section HeavyTailCountCounterexample

private def heavyTailCountWeight (k : ℕ) : ℝ :=
  if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))

private lemma heavyTailCountWeight_nonneg (k : ℕ) : 0 ≤ heavyTailCountWeight k := by
  dsimp only [heavyTailCountWeight]
  split_ifs with hk
  · exact le_rfl
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    positivity

/-- Heavy-tailed telescoping count measure on $\mathbb{N}$ supported on $\{1, 2, \dots\}$ with
point masses $\nu(\{k\}) = 4 / (k (k + 1) (k + 2))$ for $k \ge 1$ and $\nu(\{0\}) = 0$. -/
def heavyTailCountMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦
    ENNReal.ofReal
      (if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) •
      Measure.dirac k

/-- Definitional unfolding of `Papers.arxiv_2502_02535.heavyTailCountMeasure`. -/
theorem heavyTailCountMeasure_def :
    heavyTailCountMeasure =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal
          (if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) •
          Measure.dirac k := rfl

/-- Singleton evaluation of `Papers.arxiv_2502_02535.heavyTailCountMeasure`. -/
@[simp, grind =]
theorem heavyTailCountMeasure_singleton (k : ℕ) :
    heavyTailCountMeasure {k} =
      ENNReal.ofReal
        (if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  rw [heavyTailCountMeasure_def, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp [Measure.dirac_apply_of_mem (mem_singleton k)]
  · intro j hjk
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), Ne.symm hjk]

/-- Real singleton evaluation of `Papers.arxiv_2502_02535.heavyTailCountMeasure`. -/
@[simp, grind =]
theorem heavyTailCountMeasure_real_singleton (k : ℕ) :
    heavyTailCountMeasure.real {k} =
      if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  have hnn : 0 ≤ (if k = 0 then 0 else 4 / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
    heavyTailCountWeight_nonneg k
  rw [Measure.real, heavyTailCountMeasure_singleton, ENNReal.toReal_ofReal hnn]

/-- `Papers.arxiv_2502_02535.heavyTailCountMeasure` assigns zero mass to $\{0\}$. -/
theorem heavyTailCountMeasure_singleton_zero : heavyTailCountMeasure {0} = 0 := by
  simp

private lemma hasSum_heavyTailCountWeight : HasSum heavyTailCountWeight 1 := by
  have hsucc : HasSum (fun m : ℕ ↦ heavyTailCountWeight (m + 1)) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ heavyTailCountWeight_nonneg (m + 1))]
    let g : ℕ → ℝ := fun m ↦ 2 / (((m : ℝ) + 1) * ((m : ℝ) + 2))
    have htele : ∀ m : ℕ, heavyTailCountWeight (m + 1) = g m - g (m + 1) := fun m ↦ by
      dsimp only [heavyTailCountWeight, g]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    simp_rw [htele, Finset.sum_range_sub' g]
    have hg0 : g 0 = 1 := by
      dsimp only [g]
      norm_num
    have ht1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht2 : Tendsto (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      ht1.comp (tendsto_add_atTop_nat 1)
    have hgeq : g = fun m : ℕ ↦ 2 * ((1 / ((m : ℝ) + 1)) * (1 / (((m + 1 : ℕ) : ℝ) + 1))) := by
      funext m
      dsimp only [g]
      push_cast
      field_simp
      ring
    have hgtend : Tendsto g atTop (𝓝 0) := by
      rw [hgeq]
      simpa using (ht1.mul ht2).const_mul 2
    rw [hg0]
    simpa using tendsto_const_nhds.sub hgtend
  have hrange : ∑ i ∈ Finset.range 1, heavyTailCountWeight i = 0 := by
    simp [heavyTailCountWeight]
  rw [← hasSum_nat_add_iff' 1, hrange, sub_zero]
  exact hsucc

/-- `Papers.arxiv_2502_02535.heavyTailCountMeasure` is a probability measure on $\mathbb{N}$. -/
instance instIsProbabilityMeasureHeavyTailCountMeasure :
    IsProbabilityMeasure heavyTailCountMeasure where
  measure_univ := by
    rw [heavyTailCountMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    change (∑' k : ℕ, ENNReal.ofReal (heavyTailCountWeight k)) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg heavyTailCountWeight_nonneg
      hasSum_heavyTailCountWeight.summable, hasSum_heavyTailCountWeight.tsum_eq,
      ENNReal.ofReal_one]

private lemma hasSum_mul_heavyTailCountWeight :
    HasSum (fun k : ℕ ↦ (k : ℝ) * heavyTailCountWeight k) 2 := by
  have hsucc : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * heavyTailCountWeight (m + 1)) 2 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg
      (fun m ↦ mul_nonneg (Nat.cast_nonneg _) (heavyTailCountWeight_nonneg _))]
    let h : ℕ → ℝ := fun m ↦ 4 / ((m : ℝ) + 2)
    have htele : ∀ m : ℕ,
        ((m + 1 : ℕ) : ℝ) * heavyTailCountWeight (m + 1) = h m - h (m + 1) := fun m ↦ by
      dsimp only [heavyTailCountWeight, h]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3]
      ring
    simp_rw [htele, Finset.sum_range_sub' h]
    have hh0 : h 0 = 2 := by
      dsimp only [h]
      norm_num
    have ht2 : Tendsto (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have hheq : h = fun m : ℕ ↦ 4 * (1 / (((m + 1 : ℕ) : ℝ) + 1)) := by
      funext m
      dsimp only [h]
      push_cast
      ring
    have hhtend : Tendsto h atTop (𝓝 0) := by
      rw [hheq]
      simpa using ht2.const_mul 4
    rw [hh0]
    simpa using tendsto_const_nhds.sub hhtend
  have hrange : ∑ i ∈ Finset.range 1, (i : ℝ) * heavyTailCountWeight i = 0 := by
    simp [heavyTailCountWeight]
  rw [← hasSum_nat_add_iff' 1, hrange, sub_zero]
  exact hsucc

private lemma lintegral_natCast_heavyTailCountMeasure :
    (∫⁻ k : ℕ, ENNReal.ofReal (k : ℝ) ∂heavyTailCountMeasure) = ENNReal.ofReal 2 := by
  rw [lintegral_countable']
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (k : ℝ) * heavyTailCountMeasure {k} =
        ENNReal.ofReal ((k : ℝ) * heavyTailCountWeight k) := fun k ↦ by
    rw [heavyTailCountMeasure_singleton]
    change ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (heavyTailCountWeight k) = _
    exact (ENNReal.ofReal_mul (Nat.cast_nonneg k)).symm
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (heavyTailCountWeight_nonneg k))
    hasSum_mul_heavyTailCountWeight.summable, hasSum_mul_heavyTailCountWeight.tsum_eq]

/-- `Papers.arxiv_2502_02535.heavyTailCountMeasure` has finite first moment on $\mathbb{N}$. -/
instance instHasFiniteOffspringMeanHeavyTailCountMeasure :
    HasFiniteOffspringMean heavyTailCountMeasure where
  toIsProbabilityMeasure := inferInstance
  integrable_natCast := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : ∀ k : ℕ, ‖(k : ℝ)‖ₑ = ENNReal.ofReal (k : ℝ) := fun k ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg k)]
    simp_rw [heq]
    rw [lintegral_natCast_heavyTailCountMeasure]
    exact ENNReal.ofReal_lt_top

/-- Under `Papers.arxiv_2502_02535.heavyTailCountMeasure`, the upper tail $(1, \infty)$ has
probability
$1 / 3$. -/
theorem heavyTailCountMeasure_real_Ioi_one :
    heavyTailCountMeasure.real (Set.Ioi 1) = 1 / 3 := by
  have hunion : ({0, 1} : Set ℕ) ∪ Set.Ioi 1 = Set.univ := by
    ext k
    simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_Ioi, mem_univ, iff_true]
    omega
  have hdisj : Disjoint ({0, 1} : Set ℕ) (Set.Ioi 1) := by
    rw [Set.disjoint_iff]
    intro k hk
    rcases hk.1 with rfl | rfl <;> simp at hk
  have htot : heavyTailCountMeasure.real (({0, 1} : Set ℕ) ∪ Set.Ioi 1) = 1 := by
    rw [hunion, probReal_univ]
  rw [measureReal_union hdisj .of_discrete] at htot
  have h01 : heavyTailCountMeasure.real ({0, 1} : Set ℕ) = 2 / 3 := by
    have hd01 : Disjoint ({0} : Set ℕ) ({1} : Set ℕ) := by simp
    have heq01 : ({0, 1} : Set ℕ) = ({0} : Set ℕ) ∪ {1} := rfl
    rw [heq01, measureReal_union hd01 .of_discrete, heavyTailCountMeasure_real_singleton 0,
      heavyTailCountMeasure_real_singleton 1]
    norm_num
  linarith

/-- The offspring mean of `Papers.arxiv_2502_02535.heavyTailCountMeasure` equals $2$. -/
theorem offspringMean_heavyTailCountMeasure :
    offspringMean heavyTailCountMeasure = 2 := by
  rw [offspringMean_def,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun k ↦ Nat.cast_nonneg k)
      (measurable_of_countable _).aestronglyMeasurable,
    lintegral_natCast_heavyTailCountMeasure, ENNReal.toReal_ofReal (by norm_num)]

private lemma heavyTailCountMeasure_singleton_lt_one (c : ℕ) :
    heavyTailCountMeasure {c} < 1 := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  · rw [heavyTailCountMeasure_singleton]
    simp only [hc0, ↓reduceIte]
    refine ofReal_lt_one_of_lt_one ?_
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc0
    have h12 : (2 : ℝ) ≤ (c : ℝ) * ((c : ℝ) + 1) := by nlinarith
    have hden : (6 : ℝ) ≤ (c : ℝ) * ((c : ℝ) + 1) * ((c : ℝ) + 2) := by nlinarith
    have hpos : (0 : ℝ) < (c : ℝ) * ((c : ℝ) + 1) * ((c : ℝ) + 2) := by linarith
    rw [div_lt_one hpos]
    linarith

private lemma not_integrable_pow_heavyTailCountMeasure {v : ℝ} (hv : 1 < v) :
    ¬ Integrable (fun m : ℕ ↦ v ^ m) heavyTailCountMeasure := by
  intro hint
  have hv0 : 0 ≤ v := zero_le_one.trans hv.le
  let δ : ℝ := v - 1
  have hδ : 0 < δ := sub_pos.mpr hv
  have hδ4 : 0 < δ ^ 4 := pow_pos hδ 4
  let I : ℝ := ∫ m : ℕ, v ^ m ∂heavyTailCountMeasure
  let k : ℕ := Nat.floor (30 * max I 0 / δ ^ 4) + 1
  have hk_pos : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
  have hk_gt : 30 * max I 0 / δ ^ 4 < (k : ℝ) :=
    (Nat.lt_floor_add_one (30 * max I 0 / δ ^ 4)).trans_le (by exact_mod_cast le_rfl)
  have hI_lt : max I 0 < δ ^ 4 / 30 * (k : ℝ) := by
    have hmul : 30 * max I 0 < (k : ℝ) * δ ^ 4 := (div_lt_iff₀ hδ4).mp hk_gt
    linarith
  let m : ℕ := 4 * k
  have hm_ne : m ≠ 0 := by omega
  have hsing_le : heavyTailCountMeasure.real {m} * v ^ m ≤ I := by
    have hset : ∫ x : ℕ in ({m} : Set ℕ), v ^ x ∂heavyTailCountMeasure ≤ I :=
      setIntegral_le_integral hint (Eventually.of_forall fun x ↦ pow_nonneg hv0 x)
    rwa [integral_singleton, smul_eq_mul] at hset
  have hbern : (k : ℝ) * δ ≤ v ^ k := by
    have hb := one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ v) k
    dsimp only [δ]
    linarith
  have hpow4 : ((k : ℝ) * δ) ^ 4 ≤ v ^ m := by
    have hle4 : ((k : ℝ) * δ) ^ 4 ≤ (v ^ k) ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hδ.le) hbern 4
    rwa [← pow_mul, Nat.mul_comm] at hle4
  have hden_le : (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) ≤ 120 * (k : ℝ) ^ 3 := by
    have hm_cast : (m : ℝ) = 4 * (k : ℝ) := by dsimp only [m]; push_cast; ring
    rw [hm_cast]
    have h12 : 4 * (k : ℝ) * (4 * (k : ℝ) + 1) ≤ 20 * (k : ℝ) ^ 2 := by nlinarith
    have hcub : 20 * (k : ℝ) ^ 2 * (6 * (k : ℝ)) = 120 * (k : ℝ) ^ 3 := by ring
    have h3 : 4 * (k : ℝ) + 2 ≤ 6 * (k : ℝ) := by linarith
    calc
      4 * (k : ℝ) * (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 2)
          ≤ 20 * (k : ℝ) ^ 2 * (6 * (k : ℝ)) :=
            mul_le_mul h12 h3 (by positivity) (by positivity)
      _ = 120 * (k : ℝ) ^ 3 := hcub
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    positivity
  have hterm_ge : δ ^ 4 / 30 * (k : ℝ) ≤ heavyTailCountMeasure.real {m} * v ^ m := by
    rw [heavyTailCountMeasure_real_singleton]
    simp only [hm_ne, ↓reduceIte]
    calc
      δ ^ 4 / 30 * (k : ℝ)
          = 4 / (120 * (k : ℝ) ^ 3) * ((k : ℝ) * δ) ^ 4 := by
            have hk_ne : (k : ℝ) ≠ 0 := by linarith
            field_simp [hk_ne]
            ring
      _ ≤ 4 / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) * ((k : ℝ) * δ) ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) 4)
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hden_pos hden_le
      _ ≤ 4 / ((m : ℝ) * ((m : ℝ) + 1) * ((m : ℝ) + 2)) * v ^ m :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
  have hle_max : I ≤ max I 0 := le_max_left I 0
  linarith

/-- Unbounded-count counterexample for finite-real discriminant divergence: for tax $a = 1$,
non-constant initial law $\mu_0 = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, and
$\nu = \mathrm{heavyTailCountMeasure}$ ($\mathbb{E}[N] = 2$), all standing and supercritical
hypotheses hold ($D_0(2, 2) > 0$ and $Q > 0$), yet for every $s \in (1, 2)$, neither $k \mapsto s^k$
nor $k \mapsto k s^k$ is integrable at step $1$, the real Bochner discriminant vanishes at step $1$
and does not diverge to $+\infty$, and `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` equals
$\top$ at
step $1$. -/
theorem lemma1_counterexample_heavyTailCountMeasure :
    let μ₀ : Measure ℕ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
    HasFiniteOffspringMean μ₀ ∧
      (∀ c : ℕ, μ₀ {c} < 1) ∧
      (∀ c : ℕ, heavyTailCountMeasure {c} < 1) ∧
      heavyTailCountMeasure {0} = 0 ∧
      0 < heavyTailCountMeasure.real (Set.Ioi 1) ∧
      0 < derridaRetauxDiscr 1 μ₀
        ((offspringMean heavyTailCountMeasure) ^ (1 / (1 : ℝ)))
        (offspringMean heavyTailCountMeasure) ∧
      0 < derridaRetauxFreeEnergy 1 μ₀ heavyTailCountMeasure ∧
      ∀ s ∈ Set.Ioo (1 : ℝ) 2,
        ¬ Integrable (fun k : ℕ ↦ s ^ k)
            (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) ∧
          ¬ Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k)
              (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) ∧
          derridaRetauxDiscr 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) s
              (offspringMean heavyTailCountMeasure) = 0 ∧
          derridaRetauxDiscrEReal 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) s
              (offspringMean heavyTailCountMeasure) = ⊤ ∧
          ¬ Tendsto
              (fun n : ℕ ↦
                derridaRetauxDiscr 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure n) s
                  (offspringMean heavyTailCountMeasure))
              atTop atTop := by
  intro μ₀
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    hasFiniteOffspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hncμ : ∀ c : ℕ, μ₀ {c} < 1 :=
    binaryOffspringMeasure_singleton_lt_one (by norm_num) (by norm_num) (by norm_num)
  have hν0 : heavyTailCountMeasure {0} = 0 := heavyTailCountMeasure_singleton_zero
  have hν1 : 0 < heavyTailCountMeasure.real (Set.Ioi 1) := by
    rw [heavyTailCountMeasure_real_Ioi_one]
    norm_num
  have hm : offspringMean heavyTailCountMeasure = 2 := offspringMean_heavyTailCountMeasure
  have hD0 : 0 < derridaRetauxDiscr 1 μ₀
      ((offspringMean heavyTailCountMeasure) ^ (1 / (1 : ℝ)))
      (offspringMean heavyTailCountMeasure) := by
    rw [hm]
    have hrpow : (2 : ℝ) ^ (1 / (1 : ℝ)) = 2 := by simp
    rw [hrpow, derridaRetauxDiscr_def, pgfFirstMoment_def]
    dsimp only [μ₀]
    rw [integral_binaryOffspringMeasure_eq le_rfl (by norm_num) (by norm_num),
      pgf_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]
    norm_num
  have hD0_nat : 0 < derridaRetauxDiscr 1 μ₀
      ((offspringMean heavyTailCountMeasure) ^ (1 / ((1 : ℕ) : ℝ)))
      (offspringMean heavyTailCountMeasure) := by
    simpa using hD0
  have hQ : 0 < derridaRetauxFreeEnergy 1 μ₀ heavyTailCountMeasure :=
    derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos 1 Nat.one_pos μ₀ heavyTailCountMeasure
      hν0 hν1 hD0_nat
  refine ⟨hμ₀, hncμ, heavyTailCountMeasure_singleton_lt_one, hν0, hν1, hD0, hQ, fun s hs ↦ ?_⟩
  have hv_gt : 1 < TauCeti.Probability.pgf id μ₀ s := by
    dsimp only [μ₀]
    rw [pgf_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]
    nlinarith [hs.1]
  have hnot_pow_1 : ¬ Integrable (fun k : ℕ ↦ s ^ k)
      (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) := by
    intro hint
    rw [derridaRetauxLaw_succ, derridaRetauxLaw_zero] at hint
    exact not_integrable_pow_heavyTailCountMeasure hv_gt
      (integrable_pow_pgf_of_integrable_pow_derridaRetauxStep hν0 hs.1.le hint)
  have hnot_pow_succ : ∀ n : ℕ,
      ¬ Integrable (fun k : ℕ ↦ s ^ k)
        (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure (n + 1)) := by
    intro n
    induction n with
    | zero => exact hnot_pow_1
    | succ n ih =>
      intro hint
      rw [derridaRetauxLaw_succ] at hint
      exact ih (integrable_pow_of_integrable_pow_derridaRetauxStep hν0 hs.1.le hint)
  have hnot_mul_succ : ∀ n : ℕ,
      ¬ Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k)
        (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure (n + 1)) := fun n hint ↦
    hnot_pow_succ n (integrable_pow_of_integrable_mul_pow hs.1.le hint)
  have hdiscr_succ : ∀ n : ℕ,
      derridaRetauxDiscr 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure (n + 1)) s
        (offspringMean heavyTailCountMeasure) = 0 := fun n ↦ by
    rw [derridaRetauxDiscr_def, pgfFirstMoment_def, integral_undef (hnot_mul_succ n),
      TauCeti.Probability.pgf_def]
    simp only [id_eq]
    rw [integral_undef (hnot_pow_succ n)]
    ring
  have hereal_1 :
      derridaRetauxDiscrEReal 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure 1) s
        (offspringMean heavyTailCountMeasure) = ⊤ :=
    derridaRetauxDiscrEReal_eq_top_of_not_integrable_pow 1 hs.1 (by rw [hm]; norm_num) hnot_pow_1
  have hnot_tendsto :
      ¬ Tendsto
          (fun n : ℕ ↦
            derridaRetauxDiscr 1 (derridaRetauxLaw 1 μ₀ heavyTailCountMeasure n) s
              (offspringMean heavyTailCountMeasure))
          atTop atTop := by
    intro htend
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp htend 1)
    have hge := hN (N + 1) (Nat.le_succ N)
    rw [hdiscr_succ N] at hge
    linarith
  exact ⟨hnot_pow_1, hnot_mul_succ 0, hdiscr_succ 0, hereal_1, hnot_tendsto⟩

end HeavyTailCountCounterexample

/-! ### 4. Concrete counterexamples for concavity, upper-tail indexing, and comonotone bounds -/

section FurtherErrataCounterexamples

/-- Concrete specialization at $a = 2$ and $m = 4$: the map $y \mapsto 2 \cdot 4^{y / 2}$ is not
concave on $[0, 2]$, and is instead convex on $\mathbb{R}$. -/
theorem erratum_eq6_not_concaveOn_concrete :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) 2) (fun y : ℝ ↦ (2 : ℝ) * (4 : ℝ) ^ (y / (2 : ℝ))) ∧
      ConvexOn ℝ Set.univ (fun y : ℝ ↦ (2 : ℝ) * (4 : ℝ) ^ (y / (2 : ℝ))) := by
  have hnot := not_concaveOn_mul_rpow_div (a := 2) (by decide) (m := 4) (by norm_num)
  have hconv := convexOn_mul_rpow_div (a := 2) (by decide) (m := 4) (by norm_num)
  simpa using ⟨hnot, hconv⟩

/-- Concrete counterexample to the strict lower threshold $X_n > a (k - 1) + 1$ in the upper-tail
partition sum: for $a = 2$, $\mu_0 = \frac{1}{4}\delta_0 + \frac{3}{4}\delta_1$, and
$\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, one has $Q = 0$ and
$s = 6 / 5 \in (0, (\mathbb{E}[N])^{1/2})$, yet at $n = 0$ the left-hand series equals $9 / 10$
while the strict-threshold right-hand series vanishes identically. -/
theorem erratum_lemma2_strict_lower_sum_false :
    let μ₀ : Measure ℕ := binaryOffspringMeasure (1 / 4) (3 / 4) 0
    let ν : Measure ℕ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
    derridaRetauxFreeEnergy 2 μ₀ ν = 0 ∧
      (6 / 5 : ℝ) ∈ Set.Ioo 0 ((offspringMean ν) ^ (1 / (2 : ℝ))) ∧
      ¬ ((∑' k : ℕ, (derridaRetauxLaw 2 μ₀ ν 0).real {k} * (k : ℝ) * (6 / 5 : ℝ) ^ k) ≤
        ∑' k : ℕ,
          (derridaRetauxLaw 2 μ₀ ν 0).real {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} *
            ((2 * (k + 1) + 1 : ℝ)) * (6 / 5 : ℝ) ^ (2 * (k + 1) + 1)) := by
  intro μ₀ ν
  have hQ : derridaRetauxFreeEnergy 2 μ₀ ν = 0 :=
    theorem1_subcritical_witness_tax_two.2.2.2.2.2.2.2.2.2.2
  have hs_mem : (6 / 5 : ℝ) ∈ Set.Ioo 0 ((offspringMean ν) ^ (1 / (2 : ℝ))) := by
    refine ⟨by norm_num, ?_⟩
    have hm : offspringMean ν = 3 / 2 := by
      dsimp only [ν]
      rw [offspringMean_binaryOffspringMeasure le_rfl (by norm_num) (by norm_num)]
      norm_num
    rw [hm]
    by_contra hnot_lt
    have hge : (3 / 2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 6 / 5 := le_of_not_gt hnot_lt
    have hsq := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hsq
    norm_num at hsq
  have hlhs :
      (∑' k : ℕ, (derridaRetauxLaw 2 μ₀ ν 0).real {k} * (k : ℝ) * (6 / 5 : ℝ) ^ k) = 9 / 10 := by
    rw [derridaRetauxLaw_zero, tsum_eq_single 1]
    · dsimp only [μ₀]
      rw [Measure.real, binaryOffspringMeasure_apply]
      simp [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      norm_num
    · intro k hk1
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · dsimp only [μ₀]
        have hk2 : k = 2 ∨ (k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2) := by omega
        rcases hk2 with rfl | ⟨_, _, hne2⟩
        · simp [Measure.real, binaryOffspringMeasure_apply]
        · simp [Measure.real, binaryOffspringMeasure_apply, Ne.symm hk0, Ne.symm hk1, Ne.symm hne2]
  have hrhs :
      (∑' k : ℕ,
        (derridaRetauxLaw 2 μ₀ ν 0).real {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} *
          ((2 * (k + 1) + 1 : ℝ)) * (6 / 5 : ℝ) ^ (2 * (k + 1) + 1)) = 0 := by
    rw [derridaRetauxLaw_zero]
    have hzero : ∀ k : ℕ,
        μ₀.real {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} *
          ((2 * (k + 1) + 1 : ℝ)) * (6 / 5 : ℝ) ^ (2 * (k + 1) + 1) = 0 := fun k ↦ by
      have hm0 : μ₀ {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} = 0 := by
        dsimp only [μ₀]
        rw [binaryOffspringMeasure_apply]
        have h0 : (0 : ℕ) ∉ {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} := by simp
        have h1 : (1 : ℕ) ∉ {j : ℕ | 2 * k + 1 < j ∧ j ≤ 2 * (k + 1) + 1} := by simp
        simp [h0, h1]
      simp [Measure.real, hm0]
    simp [hzero]
  refine ⟨hQ, hs_mem, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Concrete counterexample to the reversed comonotone inequality
$\mathbb{E}[N v^N] \le \mathbb{E}[N]\,\mathbb{E}[v^N]$ in the bounded-count regime: for $a = 1$,
$\mu_0 = \frac{3}{4}\delta_0 + \frac{1}{4}\delta_1$,
$\nu = \frac{1}{2}\delta_1 + \frac{1}{2}\delta_2$, $M = 2$, and $s = 1 + (2 - 1) / 1 = 2$, one has
$Q = 0$ and $v = F_0(2) = 5 / 4 > 1$, for which
$\mathbb{E}[N v^N] \le \mathbb{E}[N]\,\mathbb{E}[v^N]$ is false while
$\mathbb{E}[N v^N] \le 2\,\mathbb{E}[v^N]$ holds. -/
theorem erratum_lemma3_reversed_chebyshev_false :
    let μ₀ : Measure ℕ := binaryOffspringMeasure (3 / 4) (1 / 4) 0
    let ν : Measure ℕ := binaryOffspringMeasure 0 (1 / 2) (1 / 2)
    derridaRetauxFreeEnergy 1 μ₀ ν = 0 ∧
      TauCeti.Probability.pgf id μ₀ 2 = 5 / 4 ∧
      ¬ (pgfFirstMoment (TauCeti.Probability.pgf id μ₀ 2) ν ≤
          offspringMean ν *
            TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ₀ 2)) ∧
      pgfFirstMoment (TauCeti.Probability.pgf id μ₀ 2) ν ≤
        2 * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ₀ 2) := by
  intro μ₀ ν
  have hQ : derridaRetauxFreeEnergy 1 μ₀ ν = 0 :=
    derridaRetauxFreeEnergy_binaryOffspringMeasure_eq_zero
  have hv : TauCeti.Probability.pgf id μ₀ 2 = 5 / 4 := by
    dsimp only [μ₀]
    rw [pgf_binaryOffspringMeasure (by norm_num) (by norm_num) le_rfl]
    norm_num
  obtain ⟨hlt, hle2⟩ := offspringMean_mul_pgf_lt_pgfFirstMoment_binaryOffspringMeasure
  refine ⟨hQ, hv, ?_, ?_⟩
  · rw [hv]
    exact not_le.mpr hlt
  · rw [hv]
    exact hle2

end FurtherErrataCounterexamples

end Papers.arxiv_2502_02535
