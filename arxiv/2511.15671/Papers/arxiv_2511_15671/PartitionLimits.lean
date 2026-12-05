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

public import Papers.arxiv_2511_15671.FederatedPartition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strategies at the Limits of K-Partitions

Formalization of Section 5 ("Strategies at the Limits of K-Partitions") of Mihir Rao,
*Information Efficiency of Scientific Automation* (`arXiv:2511.15671v1`).

## Main declarations

- `Papers.arxiv_2511_15671.IsConcentratedPartition`,
  `Papers.arxiv_2511_15671.isConcentratedPartition_of_prob_eq_one`,
  `Papers.arxiv_2511_15671.isConcentratedPartition_of_subsingleton`: concentrated partition
  prior $p_{i^\star} = 1$, $p_i = 0$ ($i \ne i^\star$).
- `Papers.arxiv_2511_15671.condMeasureSubdomain_eq_self_of_concentrated`,
  `Papers.arxiv_2511_15671.generalist_federatedPriorEntropy_eq`,
  `Papers.arxiv_2511_15671.generalist_federatedInfoGain_eq`,
  `Papers.arxiv_2511_15671.generalist_federatedEfficiency_eq`,
  `Papers.arxiv_2511_15671.generalist_bounds_reduce_to_unpartitioned`: recovery of the
  unpartitioned generalist strategy as a trivial partition ($N = 1$ or $p_{i_0} = 1$), with
  $H_{\mathrm{fed}} = H_{\mathrm{gen}}$ and identical efficiency bounds.
- `Papers.arxiv_2511_15671.specialist_federatedPriorEntropy_eq`,
  `Papers.arxiv_2511_15671.specialist_federatedInfoGain_eq`,
  `Papers.arxiv_2511_15671.specialist_efficiencyBound_eq`,
  `Papers.arxiv_2511_15671.specialist_efficiency_le_bound`: recovery of a single-domain
  specialist focused on $i^\star$ as a concentrated partition with
  $H_{\mathrm{fed}} = H_{\mathrm{spec}}$.
- `Papers.arxiv_2511_15671.three_strategy_priorEntropy_ordering`: unified ordering
  $H_{\mathrm{spec}} \le H_{\mathrm{fed}} \le H_{\mathrm{gen}}$ when $i^\star$ is a
  minimum-entropy subdomain.

## Source correspondence

In `main.tex` (Section 5, lines 262-356):
- "Generalist as a trivial partition" (lines 266-326): `IsConcentratedPartition`,
  `isConcentratedPartition_of_subsingleton`, `condMeasureSubdomain_eq_self_of_concentrated`,
  `generalist_federatedPriorEntropy_eq`, `generalist_federatedInfoGain_eq`,
  `generalist_federatedOutcomeEntropy_eq`, `generalist_federatedEfficiency_eq`,
  `generalist_bounds_reduce_to_unpartitioned`.
- "Specialist as a concentrated partition" (lines 328-353):
  `specialist_federatedPriorEntropy_eq`, `specialist_federatedInfoGain_eq`,
  `specialist_federatedOutcomeEntropy_eq`, `specialist_efficiencyBound_eq`,
  `specialist_efficiency_le_bound`.
- Summary comparison (lines 354-356): `three_strategy_priorEntropy_ordering`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2511_15671

open MeasureTheory ProbabilityTheory InformationTheory

@[expose] public section
noncomputable section

/-! ### Concentrated Partition Priors -/

/-- A partition prior `p_i = Pr[K = i]` is concentrated on subdomain `iStar : ι` when
`p_{iStar} = 1` and `p_i = 0` for all `i ≠ iStar`. -/
def IsConcentratedPartition {Ω ι : Type*} [MeasurableSpace Ω]
    (K : Ω → ι) (P : Measure Ω) (iStar : ι) : Prop :=
  subdomainProb K P iStar = 1 ∧ ∀ i : ι, i ≠ iStar → subdomainProb K P i = 0

/-- Definitional unfolding of `IsConcentratedPartition`. -/
lemma isConcentratedPartition_def {Ω ι : Type*} [MeasurableSpace Ω]
    (K : Ω → ι) (P : Measure Ω) (iStar : ι) :
    IsConcentratedPartition K P iStar =
      (subdomainProb K P iStar = 1 ∧ ∀ i : ι, i ≠ iStar → subdomainProb K P i = 0) := rfl

/-- On any finite measurable partition under a probability measure, `p_{iStar} = 1` implies
`p_i = 0` for all `i ≠ iStar`. -/
theorem isConcentratedPartition_of_prob_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {iStar : ι} (h1 : subdomainProb K P iStar = 1) :
    IsConcentratedPartition K P iStar := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨h1, fun i hi ↦ ?_⟩
  have hsum := sum_subdomainProb_eq_one K P hK
  have hsplit : ∑ j : ι, subdomainProb K P j =
      subdomainProb K P iStar + ∑ j ∈ Finset.univ.erase iStar, subdomainProb K P j :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)).symm
  have herase_zero : ∑ j ∈ Finset.univ.erase iStar, subdomainProb K P j = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ subdomainProb_nonneg K P j).mp
    herase_zero i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)

/-- A trivial partition with `[Subsingleton ι]` (e.g., `N = 1`) is automatically concentrated on
any element `i₀ : ι`. -/
theorem isConcentratedPartition_of_subsingleton {Ω ι : Type*} [MeasurableSpace Ω]
    [Subsingleton ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (K : Ω → ι) (P : Measure Ω) [IsProbabilityMeasure P] (hK : Measurable K) (i₀ : ι) :
    IsConcentratedPartition K P i₀ := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : subdomainProb K P i₀ = 1 := by
    have hsum := sum_subdomainProb_eq_one K P hK
    simpa [Fintype.sum_subsingleton _ i₀] using hsum
  exact isConcentratedPartition_of_prob_eq_one hK h1

/-! ### Generalist as a Trivial Partition -/

/-- When `Pr[K = i₀] = 1` under a probability measure `P`, conditioning on `K = i₀` leaves
the ambient probability measure unchanged: `P[· | K = i₀] = P`. -/
theorem condMeasureSubdomain_eq_self_of_concentrated {Ω ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {i₀ : ι} (h1 : subdomainProb K P i₀ = 1) :
    condMeasureSubdomain P K i₀ = P := by
  have hKset : MeasurableSet (K ⁻¹' {i₀}) := hK (measurableSet_singleton i₀)
  have hmeas1 : P (K ⁻¹' {i₀}) = 1 := by
    have hreal : (P (K ⁻¹' {i₀})).toReal = 1 := by
      simpa [subdomainProb_def, Measure.real] using h1
    simpa only [ENNReal.toReal_eq_one_iff] using hreal
  have hcompl0 : P (K ⁻¹' {i₀})ᶜ = 0 := by
    rw [measure_compl hKset (measure_ne_top P _), measure_univ, hmeas1, tsub_self]
  ext s hs
  rw [condMeasureSubdomain_def, cond_apply hKset P s, hmeas1, inv_one, one_mul]
  have hunion : s = (K ⁻¹' {i₀} ∩ s) ∪ ((K ⁻¹' {i₀})ᶜ ∩ s) := by
    ext ω; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
  have hdisj : Disjoint (K ⁻¹' {i₀} ∩ s) ((K ⁻¹' {i₀})ᶜ ∩ s) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left disjoint_compl_right
  have hnull : P ((K ⁻¹' {i₀})ᶜ ∩ s) = 0 :=
    measure_mono_null Set.inter_subset_left hcompl0
  conv_rhs => rw [hunion]
  rw [measure_union hdisj ((hKset.compl).inter hs), hnull, add_zero]

/-- For a generalist (trivial partition with `Pr[K = i₀] = 1`), the subdomain prior entropy
equals the generalist prior entropy: `H(Θ_0^{(i_0)}) = H_{gen}`. -/
theorem generalist_subdomainPriorEntropy_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (Θ : Ω → Θ₀) {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {i₀ : ι} (h1 : subdomainProb K P i₀ = 1) :
    subdomainPriorEntropy Θ K P i₀ = generalistPriorEntropy Θ P := by
  rw [subdomainPriorEntropy_def, condMeasureSubdomain_eq_self_of_concentrated hK h1,
    generalistPriorEntropy_def]

/-- For a generalist (trivial partition with `Pr[K = i₀] = 1`), the federated prior entropy
reduces to the generalist prior entropy: `H_{fed} = H(Θ_0 | K) = H_{gen}`. -/
theorem generalist_federatedPriorEntropy_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    {i₀ : ι} (hconc : IsConcentratedPartition K P i₀) :
    federatedPriorEntropy Θ K P = generalistPriorEntropy Θ P := by
  rw [federatedPriorEntropy_eq_sum_subdomainPriorEntropy hΘ hK,
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem),
    hconc.1, one_mul, generalist_subdomainPriorEntropy_eq Θ hK hconc.1]

/-- For a generalist (trivial partition with `Pr[K = i₀] = 1`), the federated total information
gain reduces to the unpartitioned cumulative mutual information: `I_{1:τ}^{(fed)} = I_{1:τ}`. -/
theorem generalist_federatedInfoGain_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {i₀ : ι} (hconc : IsConcentratedPartition K P i₀) :
    federatedInfoGain Θ Y U K P = cumulativeMutualInfo Θ Y U P := by
  rw [federatedInfoGain_def,
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem),
    hconc.1, one_mul, condMeasureSubdomain_eq_self_of_concentrated hK hconc.1]

/-- For a generalist (trivial partition with `Pr[K = i₀] = 1`), the expected federated outcome
entropy reduces to `∑_{t=1}^τ H(Y_t)`. -/
theorem generalist_federatedOutcomeEntropy_eq {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t)
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {i₀ : ι} (hconc : IsConcentratedPartition K P i₀) :
    federatedOutcomeEntropy Y K P = cumulativeOutcomeEntropy Y P := by
  rw [federatedOutcomeEntropy_def,
    Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem),
    hconc.1, one_mul, condMeasureSubdomain_eq_self_of_concentrated hK hconc.1]

/-- For a generalist (trivial partition with `Pr[K = i₀] = 1`), the federated efficiency equals
the unpartitioned efficiency `η_τ^{(fed)} = η_τ^{(unpart)}`. -/
theorem generalist_federatedEfficiency_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Θ : Ω → Θ₀) (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P] (hK : Measurable K)
    {i₀ : ι} (hconc : IsConcentratedPartition K P i₀) (beta W_tot : ℝ) :
    federatedEfficiency Θ Y U K P beta W_tot =
      infoWorkEfficiency (cumulativeMutualInfo Θ Y U P) beta W_tot := by
  rw [federatedEfficiency_def, infoWorkEfficiency_def,
    generalist_federatedInfoGain_eq Θ Y U hK hconc]

/-- In the generalist limit (`Pr[K = i₀] = 1` and `W_{tot}^{(i_0)} = W_{tot}`), both the
per-subdomain weighted information bound (`eq:fed-I-upper`) and the federated efficiency bound
(`eq:fed-eta-upper`) reduce identically to the unpartitioned bounds. -/
theorem generalist_bounds_reduce_to_unpartitioned {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    {Θ : Ω → Θ₀} (Y : ∀ t : Fin τ, Ω → α t)
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    {i₀ : ι} (hconc : IsConcentratedPartition K P i₀)
    (beta W_tot : ℝ) (W_sub : ι → ℝ) (hWi₀ : W_sub i₀ = W_tot) :
    (∑ i : ι, subdomainProb K P i *
        unpartitionedInfoBound (subdomainPriorEntropy Θ K P i) beta (W_sub i)
          (cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i))) =
      unpartitionedInfoBound (generalistPriorEntropy Θ P) beta W_tot
        (cumulativeOutcomeEntropy Y P) ∧
    unpartitionedEfficiencyBound (federatedPriorEntropy Θ K P) beta W_tot
        (federatedOutcomeEntropy Y K P) =
      unpartitionedEfficiencyBound (generalistPriorEntropy Θ P) beta W_tot
        (cumulativeOutcomeEntropy Y P) := by
  constructor
  · rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hconc.2 i hi])
        (fun hmem ↦ absurd (Finset.mem_univ i₀) hmem),
      hconc.1, one_mul, hWi₀, generalist_subdomainPriorEntropy_eq Θ hK hconc.1,
      condMeasureSubdomain_eq_self_of_concentrated hK hconc.1]
  · rw [generalist_federatedPriorEntropy_eq hΘ hK hconc,
      generalist_federatedOutcomeEntropy_eq Y hK hconc]

/-! ### Specialist as a Concentrated Partition -/

/-- For a specialist concentrating prior mass on subdomain `iStar : ι`
(`IsConcentratedPartition K P iStar`), the federated prior entropy equals the specialist
subdomain entropy: `H_{fed} = H(Θ_0 | K) = H(Θ_0 | K = iStar) = H_{spec}`. -/
theorem specialist_federatedPriorEntropy_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsFiniteMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    {iStar : ι} (hconc : IsConcentratedPartition K P iStar) :
    federatedPriorEntropy Θ K P = subdomainPriorEntropy Θ K P iStar := by
  rw [federatedPriorEntropy_eq_sum_subdomainPriorEntropy hΘ hK,
    Finset.sum_eq_single iStar (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ iStar) hmem),
    hconc.1, one_mul]

/-- For a specialist concentrated on subdomain `iStar : ι`, the federated information gain equals
the specialist's cumulative information gain `∑_{t=1}^τ I_{iStar,t}`. -/
theorem specialist_federatedInfoGain_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [Fintype ι]
    (Θ : Ω → Θ₀) {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)]
    (Y : ∀ t : Fin τ, Ω → α t) (U : ∀ t : Fin τ, Ω → γ t)
    {K : Ω → ι} {P : Measure Ω}
    {iStar : ι} (hconc : IsConcentratedPartition K P iStar) :
    federatedInfoGain Θ Y U K P =
      cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K iStar) := by
  rw [federatedInfoGain_def,
    Finset.sum_eq_single iStar (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ iStar) hmem),
    hconc.1, one_mul]

/-- For a specialist concentrated on subdomain `iStar : ι`, the expected federated outcome
entropy equals `∑_{t=1}^τ H(Y_{iStar,t})`. -/
theorem specialist_federatedOutcomeEntropy_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    (Y : ∀ t : Fin τ, Ω → α t) {K : Ω → ι} {P : Measure Ω}
    {iStar : ι} (hconc : IsConcentratedPartition K P iStar) :
    federatedOutcomeEntropy Y K P =
      cumulativeOutcomeEntropy Y (condMeasureSubdomain P K iStar) := by
  rw [federatedOutcomeEntropy_def,
    Finset.sum_eq_single iStar (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ iStar) hmem),
    hconc.1, one_mul]

/-- In the specialist limit (Section 5, lines 342-352), the federated efficiency upper bound
(`eq:fed-eta-upper`) reduces identically to the single-subdomain bound
`min { H_{spec} / (β W_{tot}), 1 - (1 / (β W_{tot})) ∑_{t=1}^τ H(Y_{iStar,t}) }`. -/
theorem specialist_efficiencyBound_eq {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)]
    {Θ : Ω → Θ₀} (Y : ∀ t : Fin τ, Ω → α t) {K : Ω → ι} {P : Measure Ω} [IsFiniteMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    {iStar : ι} (hconc : IsConcentratedPartition K P iStar) (beta W_tot : ℝ) :
    unpartitionedEfficiencyBound (federatedPriorEntropy Θ K P) beta W_tot
        (federatedOutcomeEntropy Y K P) =
      unpartitionedEfficiencyBound (subdomainPriorEntropy Θ K P iStar) beta W_tot
        (cumulativeOutcomeEntropy Y (condMeasureSubdomain P K iStar)) := by
  rw [specialist_federatedPriorEntropy_eq hΘ hK hconc,
    specialist_federatedOutcomeEntropy_eq Y hconc]

/-- Specialist efficiency bound (`eq:fed-eta-upper` specialized to `iStar` with
`W_{tot}^{(iStar)} = W_{tot}` and `W_{tot}^{(i)} = 0` for `i ≠ iStar`). -/
theorem specialist_efficiency_le_bound {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    {iStar : ι} (hconc : IsConcentratedPartition K P iStar)
    (hadapt_star : IsAdaptedControls Θ Y U (condMeasureSubdomain P K iStar))
    {kBT W_tot : ℝ} (hkBT : 0 < kBT) (hW_pos : 0 < W_tot)
    (hW_star : kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K iStar) +
      cumulativeOutcomeEntropy Y (condMeasureSubdomain P K iStar)) ≤ W_tot) :
    infoWorkEfficiency (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K iStar))
        (invTemp kBT) W_tot ≤
      unpartitionedEfficiencyBound (subdomainPriorEntropy Θ K P iStar) (invTemp kBT) W_tot
        (cumulativeOutcomeEntropy Y (condMeasureSubdomain P K iStar)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hp_star : subdomainProb K P iStar ≠ 0 := by
    rw [hconc.1]; exact one_ne_zero
  let W_sub : ι → ℝ := fun i ↦ if i = iStar then W_tot else 0
  have hbudget : W_tot = ∑ i : ι, subdomainProb K P i * W_sub i := by
    rw [Finset.sum_eq_single iStar (fun i _ hi ↦ by simp [hconc.2 i hi])
      (fun hmem ↦ absurd (Finset.mem_univ iStar) hmem)]
    simp [W_sub, hconc.1]
  have hW : ∀ i : ι, subdomainProb K P i ≠ 0 →
      kBT * (cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) +
        cumulativeOutcomeEntropy Y (condMeasureSubdomain P K i)) ≤ W_sub i := by
    intro i hpi
    by_cases hi : i = iStar
    · subst hi; simpa [W_sub] using hW_star
    · exact absurd (hconc.2 i hi) hpi
  have hadapt : ∀ i : ι, subdomainProb K P i ≠ 0 →
      IsAdaptedControls Θ Y U (condMeasureSubdomain P K i) := by
    intro i hpi
    by_cases hi : i = iStar
    · subst hi; exact hadapt_star
    · exact absurd (hconc.2 i hi) hpi
  have hbound := federatedEfficiency_le_bound hΘ hK hY hU hadapt hkBT hW_pos W_sub hbudget hW
  rw [federatedEfficiency_def, specialist_federatedInfoGain_eq Θ Y U hconc,
    specialist_efficiencyBound_eq Y hΘ hK hconc] at hbound
  exact hbound

/-- Unified entropy ordering across specialist, federated, and generalist strategies
(Section 5, lines 354-356): whenever `iStar` achieves the minimal subdomain entropy
`H(Θ_0^{(iStar)}) ≤ H(Θ_0^{(i)})` across all active subdomains (`p_i ≠ 0`),
`H_{spec} ≤ H_{fed} ≤ H_{gen}`. -/
theorem three_strategy_priorEntropy_ordering {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {Θ : Ω → Θ₀} {K : Ω → ι} {P : Measure Ω} [IsProbabilityMeasure P]
    (hΘ : Measurable Θ) (hK : Measurable K)
    {iStar : ι}
    (hmin : ∀ i : ι, subdomainProb K P i ≠ 0 →
      subdomainPriorEntropy Θ K P iStar ≤ subdomainPriorEntropy Θ K P i) :
    subdomainPriorEntropy Θ K P iStar ≤ federatedPriorEntropy Θ K P ∧
      federatedPriorEntropy Θ K P ≤ generalistPriorEntropy Θ P := by
  constructor
  · rw [federatedPriorEntropy_eq_sum_subdomainPriorEntropy hΘ hK]
    have hsum1 := sum_subdomainProb_eq_one K P hK
    have hle : ∑ i : ι, subdomainProb K P i * subdomainPriorEntropy Θ K P iStar ≤
        ∑ i : ι, subdomainProb K P i * subdomainPriorEntropy Θ K P i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hp : subdomainProb K P i = 0
      · simp [hp]
      · exact mul_le_mul_of_nonneg_left (hmin i hp) (subdomainProb_nonneg K P i)
    rw [← Finset.sum_mul, hsum1, one_mul] at hle
    exact hle
  · exact federatedPriorEntropy_le_generalist hΘ.aemeasurable hK.aemeasurable

private lemma entropy_bounds_cond {Ω Θ₀ ι : Type*} [MeasurableSpace Ω]
    [Fintype Θ₀] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀]
    {τ : ℕ} {α γ : Fin τ → Type*}
    [∀ t, Fintype (α t)] [∀ t, MeasurableSpace (α t)] [∀ t, MeasurableSingletonClass (α t)]
    [∀ t, Fintype (γ t)] [∀ t, MeasurableSpace (γ t)] [∀ t, MeasurableSingletonClass (γ t)]
    {Θ : Ω → Θ₀} {Y : ∀ t : Fin τ, Ω → α t} {U : ∀ t : Fin τ, Ω → γ t}
    {K : Ω → ι} {P : Measure Ω} (i : ι)
    [instProb : IsProbabilityMeasure (condMeasureSubdomain P K i)]
    (hΘ : AEMeasurable Θ P) (hY : ∀ t, AEMeasurable (Y t) P) (hU : ∀ t, AEMeasurable (U t) P)
    (hadapt : IsAdaptedControls Θ Y U (condMeasureSubdomain P K i)) :
    cumulativeMutualInfo Θ Y U (condMeasureSubdomain P K i) ≤ Real.log (Fintype.card Θ₀) ∧
      shannonEntropyRVReal Θ (condMeasureSubdomain P K i) ≤ Real.log (Fintype.card Θ₀) := by
  have hac : condMeasureSubdomain P K i ≪ P := cond_absolutelyContinuous
  have h2 : shannonEntropyRVReal Θ (condMeasureSubdomain P K i) ≤ Real.log (Fintype.card Θ₀) :=
    shannonEntropyReal_le_log_card _
  exact ⟨(cumulativeMutualInfo_le_prior (hΘ.mono_ac hac) (fun t ↦ (hY t).mono_ac hac)
    (fun t ↦ (hU t).mono_ac hac) hadapt).trans h2, h2⟩

/-- Joint non-vacuity witness: there exists a non-degenerate binary environment `(Bool × Bool, P)`
with informative partition `K : Bool × Bool → Bool` (`0 < I(Θ; K)`, so `H_{fed} < H_{gen}`) and
a 1-round adapted learning protocol satisfying all hypotheses of `federatedEfficiency_le_bound`
with strictly positive federated information gain. -/
theorem exists_nondegenerate_federated_partition :
    ∃ (P : Measure (Bool × Bool)) (Θ K : Bool × Bool → Bool),
      IsProbabilityMeasure P ∧ Measurable Θ ∧ Measurable K ∧
      federatedPriorEntropy Θ K P < generalistPriorEntropy Θ P ∧
      (∀ i : Bool, subdomainProb K P i ≠ 0) ∧
      (∀ i : Bool, IsAdaptedControls Θ (fun _ : Fin 1 ↦ Θ) (fun _ : Fin 1 ↦ fun _ ↦ ())
        (condMeasureSubdomain P K i)) ∧
      federatedEfficiency Θ (fun _ : Fin 1 ↦ Θ) (fun _ : Fin 1 ↦ fun _ ↦ ()) K P
        (invTemp 1) 2 ≤
        unpartitionedEfficiencyBound (federatedPriorEntropy Θ K P) (invTemp 1) 2
          (federatedOutcomeEntropy (fun _ : Fin 1 ↦ Θ) K P) := by
  let P₀ : Measure (Bool × Bool) :=
    (PMF.uniformFintype Bool).toMeasure.prod (PMF.uniformFintype Bool).toMeasure
  let Θ : Bool × Bool → Bool := Prod.fst
  let K : Bool × Bool → Bool := fun z ↦ z.1 && z.2
  have hΘ : Measurable Θ := measurable_fst
  have hK : Measurable K := Measurable.of_discrete
  have hsing : ∀ z : Bool × Bool, P₀.real {z} = 4⁻¹ := fun ⟨a, b⟩ ↦ by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformFintype_apply, PMF.uniformFintype_apply, Fintype.card_bool]
    norm_num
  have hnot_indep : ¬ (Θ ⟂ᵢ[P₀] K) := by
    intro hind
    have hev := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
      {false} {true} (measurableSet_singleton false) (measurableSet_singleton true)
    have hinter : Θ ⁻¹' {false} ∩ K ⁻¹' {true} = ∅ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [Θ, K]
    have hΘf : Θ ⁻¹' {false} = {(false, false)} ∪ {(false, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [Θ]
    have hKt : K ⁻¹' {true} = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [K]
    rw [hinter, measure_empty, hΘf, hKt,
      measure_union (by simp) (measurableSet_singleton _)] at hev
    have hreal := congrArg ENNReal.toReal hev
    simp only [ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_add
      (measure_ne_top P₀ _) (measure_ne_top P₀ _)] at hreal
    change (0 : ℝ) = (P₀.real {(false, false)} + P₀.real {(false, true)}) *
      P₀.real {(true, true)} at hreal
    rw [hsing, hsing, hsing] at hreal
    norm_num at hreal
  have hlt : federatedPriorEntropy Θ K P₀ < generalistPriorEntropy Θ P₀ :=
    (federatedPriorEntropy_lt_generalist_iff_not_indepFun hΘ.aemeasurable hK.aemeasurable).mpr
      hnot_indep
  have hp_ne : ∀ i : Bool, subdomainProb K P₀ i ≠ 0 := by
    intro i
    cases i
    · have hKf : K ⁻¹' {false} = {(false, false)} ∪ ({(false, true)} ∪ {(true, false)}) := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [K]
      rw [subdomainProb_def, hKf, Measure.real,
        measure_union (by simp) ((measurableSet_singleton _).union (measurableSet_singleton _)),
        measure_union (by simp) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top P₀ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top P₀ _, measure_ne_top P₀ _⟩),
        ENNReal.toReal_add (measure_ne_top P₀ _) (measure_ne_top P₀ _)]
      change P₀.real {(false, false)} + (P₀.real {(false, true)} + P₀.real {(true, false)}) ≠ 0
      rw [hsing, hsing, hsing]
      norm_num
    · have hKt : K ⁻¹' {true} = {(true, true)} := by
        ext ⟨a, b⟩; cases a <;> cases b <;> simp [K]
      rw [subdomainProb_def, hKt]
      change P₀.real {(true, true)} ≠ 0
      rw [hsing]
      norm_num
  have hadapt : ∀ i : Bool,
      IsAdaptedControls Θ (fun _ : Fin 1 ↦ Θ) (fun _ : Fin 1 ↦ fun _ ↦ ())
        (condMeasureSubdomain P₀ K i) := by
    intro i
    let _ : IsProbabilityMeasure (condMeasureSubdomain P₀ K i) :=
      isProbabilityMeasure_condMeasureSubdomain (hp_ne i)
    exact isAdaptedControls_of_policy (hΘ.aemeasurable.mono_ac cond_absolutelyContinuous)
      (fun _ ↦ hΘ.aemeasurable.mono_ac cond_absolutelyContinuous)
      (fun _ ↦ measurable_const.aemeasurable)
      (fun _ _ _ ↦ ()) (fun _ _ _ ↦ rfl)
  refine ⟨P₀, Θ, K, inferInstance, hΘ, hK, hlt, hp_ne, hadapt, ?_⟩
  refine federatedEfficiency_le_bound hΘ hK
    (fun _ ↦ hΘ.aemeasurable) (fun _ ↦ measurable_const.aemeasurable)
    (fun i _ ↦ hadapt i) zero_lt_one (by norm_num) (fun _ ↦ 2) ?_ ?_
  · rw [← Finset.sum_mul, sum_subdomainProb_eq_one K P₀ hK, one_mul]
  · intro i hpi
    have hb := entropy_bounds_cond i (instProb := isProbabilityMeasure_condMeasureSubdomain hpi)
      hΘ.aemeasurable (fun _ ↦ hΘ.aemeasurable) (fun _ ↦ measurable_const.aemeasurable)
      (hadapt i)
    simp only [Fintype.card_bool, Nat.cast_ofNat] at hb
    have hY_le : cumulativeOutcomeEntropy (fun _ : Fin 1 ↦ Θ) (condMeasureSubdomain P₀ K i) ≤
        Real.log 2 := by
      rw [cumulativeOutcomeEntropy_def, Finset.sum_range_one, dite_eq_left zero_lt_one]
      exact hb.2
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hb.1]

end
end

end Papers.arxiv_2511_15671
