module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihir Rao, "Information Efficiency of
   Scientific Automation", arXiv:2511.15671 (v1), https://arxiv.org/abs/2511.15671v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2511_15671.FiniteBudget

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partitioning the Environment and Federated Learning Bounds

Formalization of Section 4 ("Partitioning the Environment") of Mihir Rao,
*Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`).

## Main declarations

- `Papers.arxiv_2511_15671.subdomainProb`,
  `Papers.arxiv_2511_15671.sum_subdomainProb_eq_one`,
  `Papers.arxiv_2511_15671.condMeasureSubdomain`,
  `Papers.arxiv_2511_15671.isProbabilityMeasure_condMeasureSubdomain`: discrete subdomain
  partition variable $K \in \iota$, prior masses $p_i = \Pr[K = i]$, and conditional
  probability measures $P[\,\cdot \mid K = i]$.
- `Papers.arxiv_2511_15671.generalistPriorEntropy`,
  `Papers.arxiv_2511_15671.federatedPriorEntropy`,
  `Papers.arxiv_2511_15671.subdomainPriorEntropy`,
  `Papers.arxiv_2511_15671.federatedPriorEntropy_eq_sum_subdomainPriorEntropy`: two-layer
  Bayesian entropy decomposition
  $H_{\mathrm{fed}} = H(\Theta_0 \mid K) = \sum_i p_i H(\Theta_0^{(i)})$.
- `Papers.arxiv_2511_15671.subdomain_cumulativeMutualInfo_le`,
  `Papers.arxiv_2511_15671.federatedInfoGain`,
  `Papers.arxiv_2511_15671.federatedInfoGain_le_sum_min`,
  `Papers.arxiv_2511_15671.federatedInfoGain_le_condEntropy`,
  `Papers.arxiv_2511_15671.federatedInfoGain_le_budget_sub_outcomeEntropy`: per-subdomain
  and aggregated federated mutual information bounds.
- `Papers.arxiv_2511_15671.federatedEfficiency`,
  `Papers.arxiv_2511_15671.federatedEfficiency_le_bound`: federated information-work efficiency
  $\eta_\tau^{(\mathrm{fed})} \le \min\{H(\Theta_0 \mid K)/(\beta W_{\mathrm{tot}}),
  1 - (\beta W_{\mathrm{tot}})^{-1} \sum_i p_i \sum_t H(Y_{i,t})\}$.
- `Papers.arxiv_2511_15671.federatedPriorEntropy_eq_sub_mutualInfo`,
  `Papers.arxiv_2511_15671.federatedPriorEntropy_le_generalist`,
  `Papers.arxiv_2511_15671.federatedPriorEntropy_lt_generalist_iff`: entropic benefit
  $H_{\mathrm{fed}} = H_{\mathrm{gen}} - I(\Theta_0; K) \le H_{\mathrm{gen}}$ with strict
  inequality iff $I(\Theta_0; K) > 0$.

## Source correspondence

In `main.tex` (Section 4, lines 141-261):
- Subdomain probabilities and conditional priors (lines 145-151): `subdomainProb`,
  `sum_subdomainProb_eq_one`, `condMeasureSubdomain`, `subdomainPriorEntropy`,
  `federatedPriorEntropy_eq_sum_subdomainPriorEntropy`.
- : `subdomain_cumulativeMutualInfo_le`.
-  and global caps (lines 180-220): `federatedInfoGain`,
  `federatedOutcomeEntropy`, `federatedInfoGain_le_sum_min`,
  `federatedInfoGain_le_condEntropy`, `federatedInfoGain_le_budget_sub_outcomeEntropy`.
-  and `H_{gen}, H_{fed}` (lines 222-242): `generalistPriorEntropy`,
  `federatedPriorEntropy`, `federatedEfficiency`, `federatedEfficiency_le_bound`.
- : `federatedPriorEntropy_eq_sub_mutualInfo`,
  `federatedPriorEntropy_le_generalist`, `federatedPriorEntropy_lt_generalist_iff`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15671

open MeasureTheory ProbabilityTheory InformationTheory

@[expose] public section
noncomputable section

/-! ### Subdomain Partition Probabilities and Conditional Measures -/

/-- Prior mass `p_i = Pr[K = i]` of subdomain `i : ι` under probability measure `P`. -/
def subdomainProb {Ω ι : Type*} [MeasurableSpace Ω] (K : Ω → ι) (P : Measure Ω) (i : ι) : ℝ :=
  P.real (K ⁻¹' {i})

/-- Definitional unfolding of `subdomainProb`. -/
lemma subdomainProb_def {Ω ι : Type*} [MeasurableSpace Ω] (K : Ω → ι) (P : Measure Ω) (i : ι) :
    subdomainProb K P i = P.real (K ⁻¹' {i}) := rfl

/-- Nonnegativity of subdomain prior masses `p_i ≥ 0`. -/
lemma subdomainProb_nonneg {Ω ι : Type*} [MeasurableSpace Ω] (K : Ω → ι) (P : Measure Ω) (i : ι) :
    0 ≤ subdomainProb K P i :=
  measureReal_nonneg

/-- Subdomain prior masses sum to `1`: `∑_{i : ι} p_i = 1`. -/
theorem sum_subdomainProb_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (K : Ω → ι) (P : Measure Ω) [IsProbabilityMeasure P] (hK : Measurable K) :
    ∑ i : ι, subdomainProb K P i = 1 := by
  have hpart : (⋃ i : ι, K ⁻¹' {i}) = Set.univ := by
    ext ω; simp
  have hdisj : Pairwise fun i j : ι ↦ Disjoint (K ⁻¹' {i}) (K ⁻¹' {j}) := fun i j hij ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hij ((Set.mem_singleton_iff.mp h1).symm.trans
      (Set.mem_singleton_iff.mp h2))
  have hm : ∀ i : ι, MeasurableSet (K ⁻¹' {i}) := fun i ↦ hK (measurableSet_singleton i)
  have hsum : P Set.univ = ∑ i : ι, P (K ⁻¹' {i}) := by
    rw [← hpart, measure_iUnion hdisj hm, tsum_fintype]
  have hreal : P.real Set.univ = ∑ i : ι, P.real (K ⁻¹' {i}) := by
    rw [Measure.real, hsum, ENNReal.toReal_sum fun i _ ↦ measure_ne_top P _]
    rfl
  simpa only [probReal_univ, subdomainProb_def] using hreal.symm

/-- Conditional probability measure `P[· | K = i]` on subdomain `i : ι`. -/
def condMeasureSubdomain {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Ω → ι) (i : ι) : Measure Ω :=
  ProbabilityTheory.cond P (K ⁻¹' {i})

/-- Definitional unfolding of `condMeasureSubdomain`. -/
lemma condMeasureSubdomain_def {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (K : Ω → ι) (i : ι) :
    condMeasureSubdomain P K i = ProbabilityTheory.cond P (K ⁻¹' {i}) := rfl

/-- When `p_i ≠ 0` under a finite measure `P`, `condMeasureSubdomain P K i` is a probability
measure. -/
theorem isProbabilityMeasure_condMeasureSubdomain {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {K : Ω → ι} {i : ι} (hp : subdomainProb K P i ≠ 0) :
    IsProbabilityMeasure (condMeasureSubdomain P K i) := by
  rw [condMeasureSubdomain_def]
  refine cond_isProbabilityMeasure fun hzero ↦ hp ?_
  simp [subdomainProb_def, Measure.real, hzero]

/-! ### Generalist, Federated, and Subdomain Prior Entropies -/

/-- Generalist prior entropy `H_{gen} = H(Θ_0)`. -/
def generalistPriorEntropy {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] (Θ : Ω → Θ₀) (P : Measure Ω) : ℝ :=
  shannonEntropyRVReal Θ P

/-- Definitional unfolding of `generalistPriorEntropy`. -/
lemma generalistPriorEntropy_def {Ω Θ₀ : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] (Θ : Ω → Θ₀) (P : Measure Ω) :
    generalistPriorEntropy Θ P = shannonEntropyRVReal Θ P := rfl

/-- Federated effective prior entropy `H_{fed} = H(Θ_0 | K)`. -/
def federatedPriorEntropy {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι] [MeasurableSpace ι]
    (Θ : Ω → Θ₀) (K : Ω → ι) (P : Measure Ω) : ℝ :=
  condEntropyRVReal Θ K P

/-- Definitional unfolding of `federatedPriorEntropy`. -/
lemma federatedPriorEntropy_def {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι] [MeasurableSpace ι]
    (Θ : Ω → Θ₀) (K : Ω → ι) (P : Measure Ω) :
    federatedPriorEntropy Θ K P = condEntropyRVReal Θ K P := rfl

/-- Subdomain conditional prior entropy `H_i = H(Θ_0^{(i)}) = H(Θ_0 | K = i)`. -/
def subdomainPriorEntropy {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    (Θ : Ω → Θ₀) (K : Ω → ι) (P : Measure Ω) (i : ι) : ℝ :=
  shannonEntropyRVReal Θ (condMeasureSubdomain P K i)

/-- Definitional unfolding of `subdomainPriorEntropy`. -/
lemma subdomainPriorEntropy_def {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    (Θ : Ω → Θ₀) (K : Ω → ι) (P : Measure Ω) (i : ι) :
    subdomainPriorEntropy Θ K P i = shannonEntropyRVReal Θ (condMeasureSubdomain P K i) := rfl

private lemma map_prod_singleton_real_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsFiniteMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K) (θ : Θ₀) (i : ι) :
    (P.map fun ω ↦ (Θ ω, K ω)).real {(θ, i)} =
      subdomainProb K P i * ((condMeasureSubdomain P K i).map Θ).real {θ} := by
  have hpre : (fun ω ↦ (Θ ω, K ω)) ⁻¹' {(θ, i)} = K ⁻¹' {i} ∩ Θ ⁻¹' {θ} := by
    ext ω; simp [and_comm]
  have hKset : MeasurableSet (K ⁻¹' {i}) := hK (measurableSet_singleton i)
  rw [Measure.real, Measure.map_apply (hΘ.prodMk hK) (measurableSet_singleton _), hpre,
    subdomainProb_def, condMeasureSubdomain_def, Measure.real, Measure.real,
    Measure.map_apply hΘ (measurableSet_singleton θ), cond_apply hKset P (Θ ⁻¹' {θ}),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ← mul_assoc]
  by_cases hp : (P (K ⁻¹' {i})).toReal = 0
  · have hP0 : P (K ⁻¹' {i}) = 0 := by
      simpa only [ENNReal.toReal_eq_zero_iff, measure_ne_top P _, or_false] using hp
    have hinter0 : P (K ⁻¹' {i} ∩ Θ ⁻¹' {θ}) = 0 :=
      measure_mono_null Set.inter_subset_left hP0
    simp [hp, hinter0]
  · rw [mul_inv_cancel₀ hp, one_mul]

/-- Two-layer Bayesian entropy grouping law (Section 4, lines 150 and 238):
`H_{fed} = H(Θ_0 | K) = ∑_{i : ι} p_i H(Θ_0^{(i)})`. -/
theorem federatedPriorEntropy_eq_sum_subdomainPriorEntropy {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsFiniteMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K) :
    federatedPriorEntropy Θ K P =
      ∑ i : ι, subdomainProb K P i * subdomainPriorEntropy Θ K P i := by
  rw [federatedPriorEntropy_def, condEntropyRVReal_def, condEntropyReal_def]
  have hsnd : ∀ i : ι, (P.map fun ω ↦ (Θ ω, K ω)).snd.real {i} = subdomainProb K P i := by
    intro i
    rw [Measure.snd_map_prodMk hΘ hK, subdomainProb_def, Measure.real, Measure.real,
      Measure.map_apply hK (measurableSet_singleton i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [subdomainPriorEntropy_def, shannonEntropyRVReal_def, shannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  rw [hsnd i, map_prod_singleton_real_eq hΘ hK θ i]
  set p := subdomainProb K P i
  set q := ((condMeasureSubdomain P K i).map Θ).real {θ}
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq : q = 0
    · simp [hq]
    · rw [div_mul_eq_div_div, div_self hp, one_div, Real.negMulLog, Real.log_inv]
      ring

/-! ### Per-Subdomain and Federated Efficiency Bounds -/

/-- Per-subdomain budget-information tradeoff (`eq:per-subdomain`): for every active subdomain
`i` (`p_i ≠ 0`),
`∑_{t=1}^τ I_{i,t} ≤ min { H(Θ_0^{(i)}), β W_{tot}^{(i)} - ∑_{t=1}^τ H(Y_{i,t}) }`. -/
theorem subdomain_cumulativeMutualInfo_le {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (i : ι) (hp : subdomainProb K P i ≠ 0)
    (hadapt_i : IsAdaptedControls Θ Y U (condMeasureSubdomain P K i))
    {kBT W_i : ℝ} (hkBT : 0 < kBT)
    (hWi : kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
      cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_i) :
    cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) ≤
      unpartitionedInfoBound (subdomainPriorEntropy Θ K P i) (invTemp kBT) W_i
        (cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) := by
  let _ : IsProbabilityMeasure (condMeasureSubdomain P K i) :=
    isProbabilityMeasure_condMeasureSubdomain hp
  have hac : condMeasureSubdomain P K i ≪ P := cond_absolutelyContinuous
  rw [subdomainPriorEntropy_def]
  exact cumulativeMutualInfo_le_unpartitionedInfoBound
    (hΘ.mono_ac hac) (fun t ↦ (hY t).mono_ac hac) (fun t ↦ (hU t).mono_ac hac) hadapt_i hkBT hWi

/-- Expected total information gain under a federated strategy:
`I_{1:τ}^{(fed)} = ∑_{i : ι} p_i ∑_{t=1}^τ I_{i,t}`. -/
def federatedInfoGain {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (K : Ω → ι) (P : Measure Ω) : ℝ :=
  ∑ i : ι, subdomainProb K P i * cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i)

/-- Definitional unfolding of `federatedInfoGain`. -/
lemma federatedInfoGain_def {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (K : Ω → ι) (P : Measure Ω) :
    federatedInfoGain Θ Y U K P =
      ∑ i : ι, subdomainProb K P i * cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) := rfl

/-- Expected cumulative outcome entropy across subdomains:
`∑_{i : ι} p_i ∑_{t=1}^τ H(Y_{i,t})`. -/
def federatedOutcomeEntropy {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) (K : Ω → ι) (P : Measure Ω) : ℝ :=
  ∑ i : ι, subdomainProb K P i * cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)

/-- Definitional unfolding of `federatedOutcomeEntropy`. -/
lemma federatedOutcomeEntropy_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) (K : Ω → ι) (P : Measure Ω) :
    federatedOutcomeEntropy Y K P =
      ∑ i : ι, subdomainProb K P i * cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i) := rfl

/-- Weighted federated information bound (`eq:fed-I-upper`):
`I_{1:τ}^{(fed)} ≤ ∑_{i : ι} p_i min { H(Θ_0^{(i)}), β W_{tot}^{(i)} - ∑_{t=1}^τ H(Y_{i,t}) }`. -/
theorem federatedInfoGain_le_sum_min {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : ∀ i : ι, subdomainProb K P i ≠ 0 →
      IsAdaptedControls Θ Y U (condMeasureSubdomain P K i))
    {kBT : ℝ} (hkBT : 0 < kBT) (W_sub : ι → ℝ)
    (hW : ∀ i : ι, subdomainProb K P i ≠ 0 →
      kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_sub i) :
    federatedInfoGain Θ Y U K P ≤
      ∑ i : ι, subdomainProb K P i *
        unpartitionedInfoBound (subdomainPriorEntropy Θ K P i) (invTemp kBT) (W_sub i)
          (cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) := by
  rw [federatedInfoGain_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  by_cases hp : subdomainProb K P i = 0
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left
      (subdomain_cumulativeMutualInfo_le hΘ hY hU i hp (hadapt i hp) hkBT (hW i hp))
      (subdomainProb_nonneg K P i)

/-- Nonnegative-weighted sum of minima is bounded above by the minimum of weighted sums:
`∑_i p_i min(a_i, b_i) ≤ min(∑_i p_i a_i, ∑_i p_i b_i)`. -/
theorem sum_weighted_min_le_min_sum {ι : Type*} [Fintype ι]
    {p a b : ι → ℝ} (hp : ∀ i, 0 ≤ p i) :
    (∑ i : ι, p i * min (a i) (b i)) ≤ min (∑ i : ι, p i * a i) (∑ i : ι, p i * b i) := by
  refine le_min ?_ ?_
  · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hp i)
  · exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (min_le_right _ _) (hp i)

/-- First global cap on federated information gain (Section 4, line 204):
`I_{1:τ}^{(fed)} ≤ H(Θ_0 | K) = H_{fed}`. -/
theorem federatedInfoGain_le_condEntropy {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : ∀ i : ι, subdomainProb K P i ≠ 0 →
      IsAdaptedControls Θ Y U (condMeasureSubdomain P K i))
    {kBT : ℝ} (hkBT : 0 < kBT) (W_sub : ι → ℝ)
    (hW : ∀ i : ι, subdomainProb K P i ≠ 0 →
      kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_sub i) :
    federatedInfoGain Θ Y U K P ≤ federatedPriorEntropy Θ K P := by
  have h1 := federatedInfoGain_le_sum_min hΘ.aemeasurable hY hU hadapt hkBT W_sub hW
  have h2 := sum_weighted_min_le_min_sum (ι := ι)
    (p := subdomainProb K P)
    (a := subdomainPriorEntropy Θ K P)
    (b := fun i ↦ invTemp kBT * W_sub i -
      cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i))
    (subdomainProb_nonneg K P)
  rw [federatedPriorEntropy_eq_sum_subdomainPriorEntropy hΘ hK]
  exact h1.trans (h2.trans (min_le_left _ _))

/-- Second global cap on federated information gain (Section 4, line 210): when
`W_{tot} = ∑_i p_i W_{tot}^{(i)}`,
`I_{1:τ}^{(fed)} ≤ β W_{tot} - ∑_{i : ι} p_i ∑_{t=1}^τ H(Y_{i,t})`. -/
theorem federatedInfoGain_le_budget_sub_outcomeEntropy {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : ∀ i : ι, subdomainProb K P i ≠ 0 →
      IsAdaptedControls Θ Y U (condMeasureSubdomain P K i))
    {kBT W_tot : ℝ} (hkBT : 0 < kBT) (W_sub : ι → ℝ)
    (hbudget : W_tot = ∑ i : ι, subdomainProb K P i * W_sub i)
    (hW : ∀ i : ι, subdomainProb K P i ≠ 0 →
      kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_sub i) :
    federatedInfoGain Θ Y U K P ≤
      invTemp kBT * W_tot - federatedOutcomeEntropy Y K P := by
  have h1 := federatedInfoGain_le_sum_min hΘ hY hU hadapt hkBT W_sub hW
  have h2 := sum_weighted_min_le_min_sum (ι := ι)
    (p := subdomainProb K P)
    (a := subdomainPriorEntropy Θ K P)
    (b := fun i ↦ invTemp kBT * W_sub i -
      cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i))
    (subdomainProb_nonneg K P)
  have hsum :
      (∑ i : ι, subdomainProb K P i * (invTemp kBT * W_sub i -
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i))) =
      invTemp kBT * W_tot - federatedOutcomeEntropy Y K P := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← federatedOutcomeEntropy_def]
    congr 1
    rw [hbudget, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [← hsum]
  exact h1.trans (h2.trans (min_le_right _ _))

/-- Federated information-work efficiency `η_τ^{(fed)} = I_{1:τ}^{(fed)} / (β W_{tot})`. -/
def federatedEfficiency {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (K : Ω → ι) (P : Measure Ω) (beta W_tot : ℝ) : ℝ :=
  infoWorkEfficiency (federatedInfoGain Θ Y U K P) beta W_tot

/-- Definitional unfolding of `federatedEfficiency`. -/
lemma federatedEfficiency_def {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    (K : Ω → ι) (P : Measure Ω) (beta W_tot : ℝ) :
    federatedEfficiency Θ Y U K P beta W_tot =
      federatedInfoGain Θ Y U K P / (beta * W_tot) := rfl

/-- Federated efficiency upper bound (`eq:fed-eta-upper`):
`η_τ^{(fed)} ≤ min { H(Θ_0 | K) / (β W_{tot}),
1 - (1 / (β W_{tot})) ∑_{i : ι} p_i ∑_{t=1}^τ H(Y_{i,t}) }`. -/
theorem federatedEfficiency_le_bound {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : ∀ i : ι, subdomainProb K P i ≠ 0 →
      IsAdaptedControls Θ Y U (condMeasureSubdomain P K i))
    {kBT W_tot : ℝ} (hkBT : 0 < kBT) (hW_pos : 0 < W_tot) (W_sub : ι → ℝ)
    (hbudget : W_tot = ∑ i : ι, subdomainProb K P i * W_sub i)
    (hW : ∀ i : ι, subdomainProb K P i ≠ 0 →
      kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_sub i) :
    federatedEfficiency Θ Y U K P (invTemp kBT) W_tot ≤
      unpartitionedEfficiencyBound (federatedPriorEntropy Θ K P) (invTemp kBT) W_tot
        (federatedOutcomeEntropy Y K P) := by
  have hden : 0 < invTemp kBT * W_tot := mul_pos (invTemp_pos hkBT) hW_pos
  have hcap1 := federatedInfoGain_le_condEntropy hΘ hK hY hU hadapt hkBT W_sub hW
  have hcap2 := federatedInfoGain_le_budget_sub_outcomeEntropy
    hΘ.aemeasurable hY hU hadapt hkBT W_sub hbudget hW
  rw [federatedEfficiency_def, ← unpartitionedInfoBound_div_eq_unpartitionedEfficiencyBound hden,
    unpartitionedInfoBound_def]
  exact div_le_div_of_nonneg_right (le_min hcap1 hcap2) hden.le

/-! ### Entropic Benefits of Partitioning -/

/-- Chain-rule entropy identity (`eq:Hfed-less-Hgen`):
`H_{fed} = H(Θ_0 | K) = H_{gen} - I(Θ_0; K)`. -/
theorem federatedPriorEntropy_eq_sub_mutualInfo {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P) :
    federatedPriorEntropy Θ K P =
      generalistPriorEntropy Θ P - (mutualInfoRV Θ K P).toReal := by
  rw [federatedPriorEntropy_def, generalistPriorEntropy_def,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hΘ hK]
  ring

/-- Partitioning never increases effective prior entropy (`eq:Hfed-less-Hgen`):
`H_{fed} ≤ H_{gen}`. -/
theorem federatedPriorEntropy_le_generalist {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P) :
    federatedPriorEntropy Θ K P ≤ generalistPriorEntropy Θ P :=
  condEntropyRVReal_le_shannonEntropyRVReal hΘ hK

/-- Strict entropic reduction (`eq:Hfed-less-Hgen`, line 258):
`H_{fed} < H_{gen}` if and only if the partition is informative (`0 < I(Θ_0; K)`),
equivalently `Θ_0` and `K` are not independent under `P`. -/
theorem federatedPriorEntropy_lt_generalist_iff {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P) :
    federatedPriorEntropy Θ K P < generalistPriorEntropy Θ P ↔
      0 < (mutualInfoRV Θ K P).toReal := by
  rw [federatedPriorEntropy_eq_sub_mutualInfo hΘ hK]
  constructor <;> intro h <;> linarith

/-- Equivalence between strict entropic reduction `H_{fed} < H_{gen}` and statistical
dependence `¬ (Θ_0 ⟂ᵢ[P] K)`. -/
theorem federatedPriorEntropy_lt_generalist_iff_not_indepFun {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : AEMeasurable Θ P) (hK : AEMeasurable K P) :
    federatedPriorEntropy Θ K P < generalistPriorEntropy Θ P ↔ ¬ (Θ ⟂ᵢ[P] K) := by
  rw [lt_iff_le_and_ne, and_iff_right (federatedPriorEntropy_le_generalist hΘ hK), ne_eq,
    federatedPriorEntropy_def, generalistPriorEntropy_def,
    condEntropyRVReal_eq_shannonEntropyRVReal_iff hΘ hK]

end
end

end Papers.arxiv_2511_15671
