module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir R. Asadi, "Hierarchical Maximum
   Entropy via the Renormalization Group", arXiv:2509.01424 (v1),
   https://arxiv.org/abs/2509.01424. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import TauCeti.InformationTheory.KullbackLeibler.ChainRule
public import TauCeti.InformationTheory.KullbackLeibler.Finite

import Mathlib.Data.EReal.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.Disintegration.Unique

/-!
# Preliminaries: Entropy, Kullback–Leibler Divergence, Chain Rules, and Hierarchical Systems

This module formalizes the foundational information-theoretic definitions, variational lemmas,
and multilevel hierarchical system setup from Sections 2 and 3 of Amir R. Asadi, "Hierarchical
Maximum Entropy via the Renormalization Group" (`arXiv:2509.01424v1`):

1. **Entropy and Kullback–Leibler divergence**: `HasFiniteEntropy`, real-valued differential and
   discrete entropy `entropyReal` (bridging both `InformationTheory.shannonEntropyReal` on finite
   spaces and `InformationTheory.densityDiffEntropy` for probability densities), real-valued
   relative entropy `klDivReal`, conditional KL divergence `condKLDiv` / `condKLDivReal`,
   map-based conditional KL divergence `condKLDivMap` / `condKLDivMapReal` via `graphMeasure`,
   and conditional entropies `condEntropyProdReal` and `condEntropyCountReal`.
2. **Chain rules**: the disintegration chain rule for KL divergence (`chain_rule_klDiv`,
   `chain_rule_klDivReal`), the map-based chain rule (`chain_rule_klDivMap`,
   `chain_rule_klDivMapReal`), and the conditional entropy chain rules for product spaces
   (`chain_rule_entropy_prod`, `chain_rule_entropy_prod_withDensity`) and finite counting spaces
   (`chain_rule_entropy_count`).
3. **Gibbs variational principle**: extended-real (`gibbs_variational_ereal`) and real-valued
   (`gibbs_variational_real`) Gibbs variational identities, maximum-entropy optimality and Gibbs
   uniqueness (`gibbs_upper_bound_real`, `gibbs_eq_iff_tilted`), and discrete and density
   specializations (`gibbs_variational_count`, `gibbs_variational_withDensity`).
4. **Concavity and hierarchical systems**: concavity of `entropyReal` under convex mixtures
   (`hasFiniteEntropy_mix`, `entropyReal_mix_ge`), the multilevel `HierarchicalSystem` structure,
   marginal laws `HierarchicalSystem.levelLaw`, accumulated coefficients `accumWeight`,
   hierarchical entropy `hierEntropyReal`, hierarchical KL divergence `hierKLDiv` / `hierKLDivReal`,
   concavity of hierarchical entropy (`hierEntropyReal_mix_ge`), and the conditional telescoping
   decomposition (`hierKLDiv_eq_sum_condKLDivMap`).

## Main declarations

- `Papers.arxiv_2509_01424.HasFiniteEntropy`, `Papers.arxiv_2509_01424.entropyReal`,
  `Papers.arxiv_2509_01424.klDivReal`, `Papers.arxiv_2509_01424.klDiv_ne_top_of_fintype`,
  `Papers.arxiv_2509_01424.condKLDiv`, `Papers.arxiv_2509_01424.condKLDivReal`,
  `Papers.arxiv_2509_01424.graphMeasure`, `Papers.arxiv_2509_01424.condKLDivMap`,
  `Papers.arxiv_2509_01424.condKLDivMapReal`, `Papers.arxiv_2509_01424.condEntropyProdReal`,
  `Papers.arxiv_2509_01424.condEntropyCountReal`.
- `Papers.arxiv_2509_01424.chain_rule_klDiv`, `Papers.arxiv_2509_01424.chain_rule_klDivReal`,
  `Papers.arxiv_2509_01424.chain_rule_klDivMap`,
  `Papers.arxiv_2509_01424.chain_rule_klDivMapReal`,
  `Papers.arxiv_2509_01424.chain_rule_entropy_prod`,
  `Papers.arxiv_2509_01424.chain_rule_entropy_count`.
- `Papers.arxiv_2509_01424.gibbs_variational_ereal`,
  `Papers.arxiv_2509_01424.gibbs_variational_real`,
  `Papers.arxiv_2509_01424.gibbs_variational_count`,
  `Papers.arxiv_2509_01424.gibbs_variational_withDensity`.
- `Papers.arxiv_2509_01424.hasFiniteEntropy_mix`, `Papers.arxiv_2509_01424.entropyReal_mix_ge`,
  `Papers.arxiv_2509_01424.HierarchicalSystem`,
  `Papers.arxiv_2509_01424.HierarchicalSystem.levelLaw`, `Papers.arxiv_2509_01424.accumWeight`,
  `Papers.arxiv_2509_01424.hierEntropyReal`, `Papers.arxiv_2509_01424.HasFiniteHierEntropy`,
  `Papers.arxiv_2509_01424.hierKLDiv`, `Papers.arxiv_2509_01424.hierKLDivReal`,
  `Papers.arxiv_2509_01424.hierEntropyReal_mix_ge`,
  `Papers.arxiv_2509_01424.hierKLDiv_eq_sum_condKLDivMap`.

## Source correspondence

- `\label{sec: prelim}` (`Hierarchical_Maximum_Entropy.tex`,
  Definitions 1–3): `HasFiniteEntropy`, `entropyReal`, `entropyReal_count_eq_shannonEntropyReal`,
  `entropyReal_withDensity_eq_densityDiffEntropy`, `klDivReal`, `klDivReal_count_eq_sum`,
  `condKLDiv`, `condKLDivReal`, `graphMeasure`, `condKLDivMap`, `condKLDivMapReal`,
  `condEntropyProdReal`, `condEntropyCountReal`.
- `\label{lem: chain rule entropy}` (Lemma 1) and `\label{chain rule based}` (Lemma 5):
  `chain_rule_klDiv`, `chain_rule_klDivReal`, `chain_rule_klDivMap`, `chain_rule_klDivMapReal`,
  `chain_rule_entropy_prod`, `chain_rule_entropy_prod_withDensity`, `chain_rule_entropy_count`.
- `\label{Gibbs is the maximizer entropy}` (Lemma 2): `gibbs_variational_ereal`,
  `klDiv_tilted_ne_top_of_hasFiniteEntropy`, `gibbs_variational_real`,
  `gibbs_upper_bound_real`, `gibbs_eq_iff_tilted`, `gibbs_variational_count`,
  `gibbs_variational_withDensity`.
- `\label{sec:problem_description}` (Definition 5), Definition 7,
  and `\label{lem: based on chain rule of entropy}` (Corollary 6): `hasFiniteEntropy_mix`,
  `entropyReal_mix_ge`, `HierarchicalSystem`, `HierarchicalSystem.levelLaw`, `accumWeight`,
  `hierEntropyReal`, `HasFiniteHierEntropy`, `hierKLDiv`, `hierKLDivReal`, `hierEntropyReal_mix_ge`,
  `hierKLDiv_eq_sum_condKLDivMap`, `hierKLDivReal_eq_sum_condKLDivMap`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory PaperLib ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2509_01424

/-! ### 1. Entropy, Kullback–Leibler divergence, and conditional functionals -/

section EntropyAndKL

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure `P` has *finite entropy* relative to a reference measure `m` when `P ≪ m` and
`(dP/dm) log(dP/dm)` is `m`-integrable. -/
def HasFiniteEntropy (m P : Measure α) : Prop :=
  P ≪ m ∧ Integrable (fun x ↦ (P.rnDeriv m x).toReal * Real.log (P.rnDeriv m x).toReal) m

/-- Definitional equation for `HasFiniteEntropy`. -/
theorem hasFiniteEntropy_def (m P : Measure α) :
    HasFiniteEntropy m P =
      (P ≪ m ∧
        Integrable (fun x ↦ (P.rnDeriv m x).toReal * Real.log (P.rnDeriv m x).toReal) m) := rfl

/-- Equivalence characterization of `HasFiniteEntropy`. -/
@[simp, grind =]
theorem hasFiniteEntropy_iff (m P : Measure α) :
    HasFiniteEntropy m P ↔
      P ≪ m ∧
        Integrable (fun x ↦ (P.rnDeriv m x).toReal * Real.log (P.rnDeriv m x).toReal) m := Iff.rfl

/-- For a `σ`-finite reference measure `m` and a probability measure `P`, `HasFiniteEntropy m P`
holds if and only if `InformationTheory.relDiffEntropy m P` is neither `⊤` nor `⊥`. -/
theorem hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot (m P : Measure α) [SigmaFinite m]
    [IsProbabilityMeasure P] :
    HasFiniteEntropy m P ↔
      InformationTheory.relDiffEntropy m P ≠ ⊤ ∧ InformationTheory.relDiffEntropy m P ≠ ⊥ := by
  by_cases hac : P ≪ m
  · simp only [hasFiniteEntropy_iff, and_iff_right hac,
      TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac,
      InformationTheory.relDiffEntropy_def, ne_eq, EReal.neg_eq_top_iff, EReal.neg_eq_bot_iff,
      and_comm]
  · refine ⟨fun h ↦ absurd h.1 hac, fun h ↦ ?_⟩
    exact absurd (InformationTheory.relDiffEntropy_of_not_absolutelyContinuous hac) h.2

private lemma ac_count_of_measurableSingletonClass [MeasurableSingletonClass α] (P : Measure α) :
    P ≪ Measure.count := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  have hs_empty : s = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : (1 : ℝ≥0∞) ≤ Measure.count s := by
      rw [← Measure.count_singleton x]; exact measure_mono (Set.singleton_subset_iff.mpr hx)
    rw [hs] at h1; exact not_lt_of_ge h1 zero_lt_one
  simp [hs_empty]

/-- Every measure on a finite measurable singleton space has finite entropy with
respect to `Measure.count`. -/
theorem hasFiniteEntropy_count_of_fintype [Finite α] [MeasurableSingletonClass α]
    (P : Measure α) : HasFiniteEntropy Measure.count P :=
  ⟨ac_count_of_measurableSingletonClass P, Integrable.of_finite⟩

/-- A measure `m.withDensity (fun x ↦ ENNReal.ofReal (p x))` has finite entropy relative to `m`
whenever `p` is `m`-a.e. measurable, nonnegative `m`-a.e., and `p log p` is `m`-integrable. -/
theorem hasFiniteEntropy_withDensity (m : Measure α) [SigmaFinite m] {p : α → ℝ}
    (hp_meas : AEMeasurable p m) (hp_nonneg : 0 ≤ᵐ[m] p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) m) :
    HasFiniteEntropy m (m.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
  refine ⟨withDensity_absolutelyContinuous _ _, ?_⟩
  refine hp_log.congr ?_
  filter_upwards [Measure.rnDeriv_withDensity₀ m hp_meas.ennreal_ofReal, hp_nonneg] with x hx hpx
  rw [hx, ENNReal.toReal_ofReal hpx]

/-- Real-valued entropy `H_m(P) = (relDiffEntropy m P).toReal` of `P` relative to `m`. -/
def entropyReal (m P : Measure α) : ℝ := (InformationTheory.relDiffEntropy m P).toReal

/-- Definitional unfolding of `entropyReal`. -/
theorem entropyReal_def (m P : Measure α) :
    entropyReal m P = (InformationTheory.relDiffEntropy m P).toReal := rfl

/-- Real-valued entropy of the zero measure vanishes. -/
@[simp, grind =]
theorem entropyReal_zero_measure (m : Measure α) : entropyReal m 0 = 0 := by simp [entropyReal_def]

/-- Real-valued entropy of a `σ`-finite reference measure relative to itself vanishes. -/
@[simp, grind =]
theorem entropyReal_self (m : Measure α) [SigmaFinite m] : entropyReal m m = 0 := by
  simp [entropyReal_def]

/-- Under `HasFiniteEntropy m P`, `entropyReal m P` equals `-∫ (dP/dm) log(dP/dm) dm`. -/
theorem entropyReal_eq_neg_integral {m P : Measure α} (h : HasFiniteEntropy m P) :
    entropyReal m P = -∫ x, (P.rnDeriv m x).toReal * Real.log (P.rnDeriv m x).toReal ∂m := by
  rw [entropyReal_def, InformationTheory.relDiffEntropy_of_integrable h.1 h.2, EReal.toReal_coe]

/-- Under `HasFiniteEntropy m P` for `σ`-finite `m` and `P`, `entropyReal m P = -∫ llr P m dP`. -/
theorem entropyReal_eq_neg_integral_llr {m P : Measure α} [SigmaFinite m] [SigmaFinite P]
    (h : HasFiniteEntropy m P) : entropyReal m P = -∫ x, llr P m x ∂P := by
  rw [entropyReal_def, InformationTheory.relDiffEntropy_eq_neg_integral_llr h.1 h.2,
    EReal.toReal_coe]

/-- On a finite measurable singleton space, `entropyReal Measure.count P` agrees with discrete
Shannon entropy `InformationTheory.shannonEntropyReal P = -∑ x, P(x) log P(x)`. -/
theorem entropyReal_count_eq_shannonEntropyReal [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) :
    entropyReal Measure.count P = InformationTheory.shannonEntropyReal P := by
  rw [entropyReal_eq_neg_integral (hasFiniteEntropy_count_of_fintype P),
    InformationTheory.shannonEntropyReal_def,
    integral_fintype (μ := Measure.count) Integrable.of_finite, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hc1 : (Measure.count : Measure α) {x} = 1 := Measure.count_singleton x
  have hrn : P.rnDeriv Measure.count x = P {x} := by
    rw [Measure.rnDeriv_eq_measure_singleton_div (by simp [hc1]) (by simp [hc1]), hc1, div_one]
  simp only [Measure.real, hc1, ENNReal.toReal_one, one_smul, hrn, Real.negMulLog]; ring

/-- For a probability density `p` with respect to `m`, `entropyReal m (m.withDensity (ofReal ∘ p))`
equals `InformationTheory.densityDiffEntropy m p = -∫ p(x) log p(x) dm`. -/
theorem entropyReal_withDensity_eq_densityDiffEntropy (m : Measure α) [SigmaFinite m] {p : α → ℝ}
    (hp_meas : AEMeasurable p m) (hp_nonneg : 0 ≤ᵐ[m] p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) m) :
    entropyReal m (m.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      InformationTheory.densityDiffEntropy m p := by
  rw [entropyReal_def, ← InformationTheory.weightedMeasure_def,
    InformationTheory.relDiffEntropy_withDensity_eq_densityDiffEntropy hp_meas hp_nonneg hp_log,
    EReal.toReal_coe]

/-- Invariance of `InformationTheory.relDiffEntropy` under a `MeasurableEmbedding`. -/
theorem relDiffEntropy_map_measurableEmbedding {m P : Measure α} [SigmaFinite m] [SigmaFinite P]
    {f : α → β} (hf : MeasurableEmbedding f) :
    InformationTheory.relDiffEntropy (m.map f) (P.map f) =
      InformationTheory.relDiffEntropy m P := by
  have := hf.sigmaFinite_map (μ := m); have := hf.sigmaFinite_map (μ := P)
  rw [InformationTheory.relDiffEntropy_def, InformationTheory.relDiffEntropy_def]; congr 1
  by_cases hac : P ≪ m
  · rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hf.absolutelyContinuous_map hac),
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac,
      TauCeti.potentialEnergy_map (by fun_prop) hf.measurable.aemeasurable]
    exact TauCeti.potentialEnergy_congr_ae ((hf.rnDeriv_map P m).mono fun x hx ↦ by simp [hx])
  · have hac' : ¬ P.map f ≪ m.map f := fun h ↦ hac fun s hs ↦ by
      have hPs := h (by rw [hf.map_apply, hf.injective.preimage_image]; exact hs)
      rwa [hf.map_apply, hf.injective.preimage_image] at hPs
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac',
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

/-- Invariance of `entropyReal` under a `MeasurableEmbedding`. -/
theorem entropyReal_map_measurableEmbedding {m P : Measure α} [SigmaFinite m] [SigmaFinite P]
    {f : α → β} (hf : MeasurableEmbedding f) :
    entropyReal (m.map f) (P.map f) = entropyReal m P := by
  rw [entropyReal_def, entropyReal_def, relDiffEntropy_map_measurableEmbedding hf]

/-- Invariance of `HasFiniteEntropy` under a `MeasurableEmbedding` for probability measures. -/
theorem hasFiniteEntropy_map_measurableEmbedding {m P : Measure α} [SigmaFinite m]
    [IsProbabilityMeasure P] {f : α → β} (hf : MeasurableEmbedding f) :
    HasFiniteEntropy (m.map f) (P.map f) ↔ HasFiniteEntropy m P := by
  have := hf.sigmaFinite_map (μ := m)
  rw [hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot,
    hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot,
    relDiffEntropy_map_measurableEmbedding hf]

/-- Real-valued Kullback–Leibler divergence `D(P ‖ Q) = (InformationTheory.klDiv P Q).toReal`. -/
def klDivReal (P Q : Measure α) : ℝ := (InformationTheory.klDiv P Q).toReal

/-- Definitional unfolding of `klDivReal`. -/
theorem klDivReal_def (P Q : Measure α) :
    klDivReal P Q = (InformationTheory.klDiv P Q).toReal := rfl

/-- Real-valued Kullback–Leibler divergence of a `σ`-finite measure to itself vanishes. -/
@[simp, grind =]
theorem klDivReal_self (P : Measure α) [SigmaFinite P] :
    klDivReal P P = 0 := by simp [klDivReal_def]

/-- Real-valued Kullback–Leibler divergence is nonnegative. -/
theorem klDivReal_nonneg (P Q : Measure α) : 0 ≤ klDivReal P Q := ENNReal.toReal_nonneg

/-- When `InformationTheory.klDiv P Q ≠ ⊤`, `klDivReal P Q = 0` if and only if `P = Q`. -/
theorem klDivReal_eq_zero_iff {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) : klDivReal P Q = 0 ↔ P = Q := by
  rw [klDivReal_def, ENNReal.toReal_eq_zero_iff]; simp [h, InformationTheory.klDiv_eq_zero_iff]

/-- Data processing inequality for `klDivReal` when `InformationTheory.klDiv P Q ≠ ⊤`. -/
theorem klDivReal_map_le {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {T : α → β} (hT : Measurable T) (h : InformationTheory.klDiv P Q ≠ ⊤) :
    klDivReal (P.map T) (Q.map T) ≤ klDivReal P Q :=
  ENNReal.toReal_mono h (InformationTheory.klDiv_map_le P Q hT)

private lemma ac_of_singleton_zero [Finite α] [MeasurableSingletonClass α]
    {P Q : Measure α} (hPQ : ∀ x : α, Q {x} = 0 → P {x} = 0) : P ≪ Q := by
  classical
  refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton (s := (Set.toFinite s).toFinset)]
  refine Finset.sum_eq_zero fun x hx ↦ hPQ x ?_
  exact measure_mono_null (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp hx)) hs

/-- On a finite measurable singleton space, `InformationTheory.klDiv P Q` is finite whenever
`Q {x} = 0 → P {x} = 0` for all `x`. -/
theorem klDiv_ne_top_of_fintype [Finite α] [MeasurableSingletonClass α]
    (P Q : Measure α) [IsFiniteMeasure P]
    (hPQ : ∀ x : α, Q {x} = 0 → P {x} = 0) : InformationTheory.klDiv P Q ≠ ⊤ :=
  InformationTheory.klDiv_ne_top (ac_of_singleton_zero hPQ) Integrable.of_finite

/-- On a finite measurable singleton space, `klDivReal P Q = ∑ x, P(x) log(P(x) / Q(x))` for
probability measures `P, Q` with `∀ x, Q {x} = 0 → P {x} = 0`. -/
theorem klDivReal_count_eq_sum [Fintype α] [MeasurableSingletonClass α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hPQ : ∀ x : α, Q {x} = 0 → P {x} = 0) :
    klDivReal P Q = ∑ x : α, P.real {x} * Real.log (P.real {x} / Q.real {x}) := by
  have hac : P ≪ Q := ac_of_singleton_zero hPQ
  rw [klDivReal_def, InformationTheory.klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (μ := P) Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  have hsum : (∑ x : α, P.real {x} • llr P Q x) =
      ∑ x : α, P.real {x} * Real.log (P.real {x} / Q.real {x}) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [smul_eq_mul]
    by_cases hPx : P {x} = 0
    · simp [Measure.real, hPx]
    · have hQx : Q {x} ≠ 0 := mt (hPQ x) hPx
      rw [Measure.llr_eq_log_real_div_real_singleton P Q x hQx (measure_ne_top Q _)]
  rw [hsum, ENNReal.toReal_ofReal]
  have hnn := InformationTheory.integral_llr_add_sub_measure_univ_nonneg hac
    (Integrable.of_finite (μ := P) (f := llr P Q))
  rw [integral_fintype (μ := P) Integrable.of_finite, hsum, probReal_univ, probReal_univ,
    add_sub_cancel_right] at hnn
  exact hnn

/-- Conditional Kullback–Leibler divergence `D(P_{Y|X} ‖ Q_{Y|X} | P_X)` of joint measures
`P, Q : Measure (α × β)`, defined via disintegration along the first marginal. -/
def condKLDiv [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : ℝ≥0∞ :=
  ∫⁻ x, InformationTheory.klDiv (P.condKernel x) (Q.condKernel x) ∂P.fst

/-- Definitional unfolding of `condKLDiv`. -/
theorem condKLDiv_def [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    condKLDiv P Q = ∫⁻ x, InformationTheory.klDiv (P.condKernel x) (Q.condKernel x) ∂P.fst := rfl

/-- Conditional Kullback–Leibler divergence of a finite measure with itself vanishes. -/
@[simp, grind =]
theorem condKLDiv_self [StandardBorelSpace β] [Nonempty β] (P : Measure (α × β))
    [IsFiniteMeasure P] : condKLDiv P P = 0 := by simp [condKLDiv_def]

/-- Real-valued conditional Kullback–Leibler divergence `(condKLDiv P Q).toReal`. -/
def condKLDivReal [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : ℝ := (condKLDiv P Q).toReal

/-- Definitional unfolding of `condKLDivReal`. -/
theorem condKLDivReal_def [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : condKLDivReal P Q = (condKLDiv P Q).toReal := rfl

/-- Real-valued conditional Kullback–Leibler divergence is nonnegative. -/
theorem condKLDivReal_nonneg [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : 0 ≤ condKLDivReal P Q := ENNReal.toReal_nonneg

/-- Joint graph measure `(T, id)_# P` on `β × α` induced by a transformation `T : α → β`. -/
def graphMeasure (T : α → β) (P : Measure α) : Measure (β × α) := P.map (fun x ↦ (T x, x))

/-- Definitional unfolding of `graphMeasure`. -/
theorem graphMeasure_def (T : α → β) (P : Measure α) :
    graphMeasure T P = P.map (fun x ↦ (T x, x)) := rfl

instance isFiniteMeasure_graphMeasure (T : α → β) (P : Measure α) [IsFiniteMeasure P] :
    IsFiniteMeasure (graphMeasure T P) := by rw [graphMeasure_def]; infer_instance

theorem isProbabilityMeasure_graphMeasure (T : α → β) (P : Measure α)
    [IsProbabilityMeasure P] : IsProbabilityMeasure (graphMeasure T P) := by
  rw [graphMeasure_def]; infer_instance

@[simp]
theorem fst_graphMeasure {T : α → β} (hT : Measurable T) (P : Measure α) :
    (graphMeasure T P).fst = P.map T := by
  have hpair : Measurable (fun x ↦ (T x, x)) := hT.prodMk measurable_id
  rw [graphMeasure_def, Measure.fst, Measure.map_map measurable_fst hpair]; rfl

@[simp]
theorem snd_graphMeasure {T : α → β} (hT : Measurable T) (P : Measure α) :
    (graphMeasure T P).snd = P := by
  have hpair : Measurable (fun x ↦ (T x, x)) := hT.prodMk measurable_id
  rw [graphMeasure_def, Measure.snd, Measure.map_map measurable_snd hpair]; exact Measure.map_id

/-- Map-based conditional Kullback–Leibler divergence `D(P_{X|T(X)} ‖ Q_{X|T(X)} | P_{T(X)})`
for a transformation `T : α → β`. -/
def condKLDivMap [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : ℝ≥0∞ :=
  condKLDiv (graphMeasure T P) (graphMeasure T Q)

/-- Definitional unfolding of `condKLDivMap`. -/
theorem condKLDivMap_def [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    condKLDivMap T P Q = condKLDiv (graphMeasure T P) (graphMeasure T Q) := rfl

/-- Real-valued map-based conditional Kullback–Leibler divergence `(condKLDivMap T P Q).toReal`. -/
def condKLDivMapReal [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : ℝ := (condKLDivMap T P Q).toReal

/-- Definitional unfolding of `condKLDivMapReal`. -/
theorem condKLDivMapReal_def [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    condKLDivMapReal T P Q = (condKLDivMap T P Q).toReal := rfl

/-- Real-valued map-based conditional Kullback–Leibler divergence is nonnegative. -/
theorem condKLDivMapReal_nonneg [StandardBorelSpace α] [Nonempty α] (T : α → β) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] : 0 ≤ condKLDivMapReal T P Q := ENNReal.toReal_nonneg

/-- Invariance of Kullback–Leibler divergence under lifting to the graph measure `(T, id)_# P`. -/
theorem klDiv_graphMeasure_eq {T : α → β} (hT : Measurable T) (P Q : Measure α)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    InformationTheory.klDiv (graphMeasure T P) (graphMeasure T Q) =
      InformationTheory.klDiv P Q := by
  refine le_antisymm (InformationTheory.klDiv_map_le P Q (hT.prodMk measurable_id)) ?_
  have h := InformationTheory.klDiv_map_le (graphMeasure T P) (graphMeasure T Q) measurable_snd
  rwa [← Measure.snd, ← Measure.snd, snd_graphMeasure hT P, snd_graphMeasure hT Q] at h

/-- Conditional differential/relative entropy `H_{mY}(Y | X) = ∫ H_{mY}(P_{Y|X=x}) dP_X(x)`
for a joint measure `P` on `α × β`. -/
def condEntropyProdReal [StandardBorelSpace β] [Nonempty β] (mY : Measure β) (P : Measure (α × β))
    [IsFiniteMeasure P] : ℝ := ∫ x, entropyReal mY (P.condKernel x) ∂P.fst

/-- Definitional unfolding of `condEntropyProdReal`. -/
theorem condEntropyProdReal_def [StandardBorelSpace β] [Nonempty β] (mY : Measure β)
    (P : Measure (α × β)) [IsFiniteMeasure P] :
    condEntropyProdReal mY P = ∫ x, entropyReal mY (P.condKernel x) ∂P.fst := rfl

/-- Conditional Shannon entropy `H(X | T(X))` on counting spaces induced by `T : α → β`. -/
def condEntropyCountReal [StandardBorelSpace α] (T : α → β) (P : Measure α)
    [IsFiniteMeasure P] : ℝ := by
  classical
  exact if _ : Nonempty α then
    ∫ y, entropyReal Measure.count ((graphMeasure T P).condKernel y) ∂(P.map T)
  else 0

/-- Definitional unfolding of `condEntropyCountReal`. -/
theorem condEntropyCountReal_def [StandardBorelSpace α] [Nonempty α] (T : α → β) (P : Measure α)
    [IsFiniteMeasure P] :
    condEntropyCountReal T P =
      ∫ y, entropyReal Measure.count ((graphMeasure T P).condKernel y) ∂(P.map T) := by
  classical
  dsimp only [condEntropyCountReal]; split_ifs; rfl

end EntropyAndKL

/-! ### 2. Chain rules for KL divergence and entropy -/

section ChainRules

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **Chain rule for KL divergence**: for finite measures `P, Q` on `α × β` with `β` standard Borel
and nonempty, `D(P ‖ Q) = D(P_1 ‖ Q_1) + D(P_{2|1} ‖ Q_{2|1} | P_1)`. -/
theorem chain_rule_klDiv [StandardBorelSpace β] [Nonempty β] (P Q : Measure (α × β))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    InformationTheory.klDiv P Q = InformationTheory.klDiv P.fst Q.fst + condKLDiv P Q :=
  TauCeti.klDiv_eq_klDiv_fst_add_lintegral_condKernel

private lemma klDiv_fst_ne_top_of_klDiv_ne_top [StandardBorelSpace β] [Nonempty β]
    {P Q : Measure (α × β)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) : InformationTheory.klDiv P.fst Q.fst ≠ ⊤ := by
  rw [chain_rule_klDiv] at h; exact (ENNReal.add_ne_top.mp h).1

/-- Finiteness of `InformationTheory.klDiv P Q` implies finiteness of `condKLDiv P Q`. -/
theorem condKLDiv_ne_top_of_klDiv_ne_top [StandardBorelSpace β] [Nonempty β]
    {P Q : Measure (α × β)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) : condKLDiv P Q ≠ ⊤ := by
  rw [chain_rule_klDiv] at h; exact (ENNReal.add_ne_top.mp h).2

/-- Real-valued chain rule for KL divergence when `InformationTheory.klDiv P Q ≠ ⊤`. -/
theorem chain_rule_klDivReal [StandardBorelSpace β] [Nonempty β] {P Q : Measure (α × β)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : InformationTheory.klDiv P Q ≠ ⊤) :
    klDivReal P Q = klDivReal P.fst Q.fst + condKLDivReal P Q := by
  rw [klDivReal_def, klDivReal_def, condKLDivReal_def, chain_rule_klDiv,
    ENNReal.toReal_add (klDiv_fst_ne_top_of_klDiv_ne_top h) (condKLDiv_ne_top_of_klDiv_ne_top h)]

/-- **Map-based chain rule for KL divergence**: for finite measures `P, Q` on a standard Borel
nonempty space `α` and measurable `T : α → β`,
`D(P ‖ Q) = D(T_# P ‖ T_# Q) + D(P_{X|T(X)} ‖ Q_{X|T(X)} | T_# P)`. -/
theorem chain_rule_klDivMap [StandardBorelSpace α] [Nonempty α] {T : α → β} (hT : Measurable T)
    (P Q : Measure α) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    InformationTheory.klDiv P Q =
      InformationTheory.klDiv (P.map T) (Q.map T) + condKLDivMap T P Q := by
  rw [← klDiv_graphMeasure_eq hT P Q, chain_rule_klDiv, fst_graphMeasure hT P,
    fst_graphMeasure hT Q, condKLDivMap_def]

private lemma klDiv_map_ne_top_of_klDiv_ne_top [StandardBorelSpace α] [Nonempty α] {T : α → β}
    (hT : Measurable T) {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) : InformationTheory.klDiv (P.map T) (Q.map T) ≠ ⊤ := by
  rw [chain_rule_klDivMap hT] at h; exact (ENNReal.add_ne_top.mp h).1

/-- Finiteness of `InformationTheory.klDiv P Q` implies finiteness of `condKLDivMap T P Q`. -/
theorem condKLDivMap_ne_top_of_klDiv_ne_top [StandardBorelSpace α] [Nonempty α] {T : α → β}
    (hT : Measurable T) {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) : condKLDivMap T P Q ≠ ⊤ := by
  rw [chain_rule_klDivMap hT] at h; exact (ENNReal.add_ne_top.mp h).2

/-- Real-valued map-based chain rule for KL divergence when `InformationTheory.klDiv P Q ≠ ⊤`. -/
theorem chain_rule_klDivMapReal [StandardBorelSpace α] [Nonempty α] {T : α → β} (hT : Measurable T)
    {P Q : Measure α} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : InformationTheory.klDiv P Q ≠ ⊤) :
    klDivReal P Q = klDivReal (P.map T) (Q.map T) + condKLDivMapReal T P Q := by
  rw [klDivReal_def, klDivReal_def, condKLDivMapReal_def, chain_rule_klDivMap hT,
    ENNReal.toReal_add (klDiv_map_ne_top_of_klDiv_ne_top hT h)
      (condKLDivMap_ne_top_of_klDiv_ne_top hT h)]

private lemma fst_eq_withDensity_lintegral (mX : Measure α) (mY : Measure β) [SigmaFinite mX]
    [SigmaFinite mY] (ρ : α × β → ℝ≥0∞) (hρ : Measurable ρ) :
    ((mX.prod mY).withDensity ρ).fst = mX.withDensity (fun x ↦ ∫⁻ y, ρ (x, y) ∂mY) := by
  ext s hs
  have hpre : (Prod.fst : α × β → α) ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext ⟨x, y⟩; simp
  rw [Measure.fst_apply hs, hpre, withDensity_apply _ (hs.prod MeasurableSet.univ),
    withDensity_apply _ hs, ← Measure.prod_restrict s Set.univ,
    lintegral_prod _ hρ.aemeasurable]
  simp only [Measure.restrict_univ]

private lemma condKernel_withDensity_prod [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    (P : Measure (α × β)) [IsProbabilityMeasure P] (hP : P ≪ mX.prod mY) :
    let ρ := P.rnDeriv (mX.prod mY)
    let Z : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ρ (x, y) ∂mY
    ∀ᵐ x ∂P.fst, P.condKernel x = mY.withDensity (fun y ↦ ρ (x, y) / Z x) := by
  classical
  intro ρ Z
  have hρ_meas : Measurable ρ := Measure.measurable_rnDeriv P (mX.prod mY)
  have hZ_meas : Measurable Z := hρ_meas.lintegral_prod_right'
  have hP_wd : P = (mX.prod mY).withDensity ρ := (Measure.withDensity_rnDeriv_eq P _ hP).symm
  have hPfst : P.fst = mX.withDensity Z := by
    rw [hP_wd]; exact fst_eq_withDensity_lintegral mX mY ρ hρ_meas
  have hZ_lt_top_mX : ∀ᵐ x ∂mX, Z x < ∞ := by
    refine ae_lt_top hZ_meas ?_
    have huniv : ∫⁻ x, Z x ∂mX = P.fst Set.univ := by
      rw [hPfst, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [huniv, measure_univ]; exact ENNReal.one_ne_top
  have hZ_lt_top : ∀ᵐ x ∂P.fst, Z x < ∞ :=
    hPfst ▸ (withDensity_absolutelyContinuous mX Z).ae_le hZ_lt_top_mX
  have hZ_pos : ∀ᵐ x ∂P.fst, 0 < Z x := by
    have h0 : P.fst {x | Z x = 0} = 0 := by
      have hN : MeasurableSet {x | Z x = 0} := hZ_meas (measurableSet_singleton 0)
      rw [hPfst, withDensity_apply _ hN, setLIntegral_congr_fun hN (fun _ hx ↦ hx)]; simp
    rw [ae_iff]; simpa [not_lt, nonpos_iff_eq_zero] using h0
  let y₀ : β := Classical.arbitrary β
  let S : Set α := {x | 0 < Z x ∧ Z x < ∞}
  have hS : MeasurableSet S := (hZ_meas measurableSet_Ioi).inter (hZ_meas measurableSet_Iio)
  let κFun : α → Measure β := fun x ↦
    if x ∈ S then mY.withDensity (fun y ↦ ρ (x, y) / Z x) else Measure.dirac y₀
  have hκ_meas : Measurable κFun := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h_eq : (fun x ↦ κFun x s) = fun x ↦
        if x ∈ S then (Z x)⁻¹ * ∫⁻ y in s, ρ (x, y) ∂mY else Measure.dirac y₀ s := by
      ext x; dsimp only [κFun]
      split_ifs with hx
      · rw [withDensity_apply _ hs]
        simp_rw [div_eq_mul_inv, mul_comm (ρ (x, _)) (Z x)⁻¹]
        exact lintegral_const_mul' (Z x)⁻¹ (fun y ↦ ρ (x, y)) (ENNReal.inv_ne_top.mpr hx.1.ne')
      · rfl
    rw [h_eq]
    exact Measurable.ite hS
      (hZ_meas.inv.mul (hρ_meas.lintegral_prod_right' (ν := mY.restrict s))) measurable_const
  let κ : Kernel α β := ⟨κFun, hκ_meas⟩
  have hκ_markov : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    change κFun x Set.univ = 1; dsimp only [κFun]
    split_ifs with hx
    · rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      simp_rw [div_eq_mul_inv, mul_comm (ρ (x, _)) (Z x)⁻¹]
      rw [lintegral_const_mul' (Z x)⁻¹ (fun y ↦ ρ (x, y)) (ENNReal.inv_ne_top.mpr hx.1.ne')]
      exact ENNReal.inv_mul_cancel hx.1.ne' hx.2.ne
    · simp⟩⟩
  have hdisint : P = P.fst ⊗ₘ κ := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    rw [Measure.compProd_apply_prod hs ht, hPfst,
      setLIntegral_withDensity_eq_setLIntegral_mul mX hZ_meas
        (Kernel.measurable_coe κ ht) hs]
    simp_rw [Pi.mul_apply]
    have hcongr : ∀ᵐ x ∂mX, x ∈ s → Z x * κ x t = ∫⁻ y in t, ρ (x, y) ∂mY := by
      filter_upwards [hZ_lt_top_mX] with x hx _
      change Z x * κFun x t = ∫⁻ y in t, ρ (x, y) ∂mY; dsimp only [κFun]
      split_ifs with hS_x
      · rw [withDensity_apply _ ht]
        simp_rw [div_eq_mul_inv, mul_comm (ρ (x, _)) (Z x)⁻¹]
        rw [lintegral_const_mul' (Z x)⁻¹ (fun y ↦ ρ (x, y))
          (ENNReal.inv_ne_top.mpr hS_x.1.ne'),
          ← mul_assoc, ENNReal.mul_inv_cancel hS_x.1.ne' hx.ne, one_mul]
      · have hZx0 : Z x = 0 := (eq_zero_or_pos (Z x)).resolve_right fun hp ↦ hS_x ⟨hp, hx⟩
        rw [hZx0, zero_mul]
        exact le_antisymm zero_le ((setLIntegral_le_lintegral t _).trans_eq hZx0)
    rw [lintegral_congr_ae ((ae_restrict_iff' hs).mpr hcongr), hP_wd,
      withDensity_apply _ (hs.prod ht), ← Measure.prod_restrict s t,
      lintegral_prod _ hρ_meas.aemeasurable]
  filter_upwards [eq_condKernel_of_measure_eq_compProd κ hdisint, hZ_pos, hZ_lt_top]
    with x hx hpos hlt
  rw [← hx]; change κFun x = _; dsimp only [κFun]
  split_ifs with hS_x
  · rfl
  · exact absurd ⟨hpos, hlt⟩ hS_x

private lemma ae_hasFiniteEntropy_and_entropyReal_condKernel [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hP : HasFiniteEntropy (mX.prod mY) P) (hPfst : HasFiniteEntropy mX P.fst) :
    ∀ᵐ x ∂P.fst, HasFiniteEntropy mY (P.condKernel x) ∧
      entropyReal mY (P.condKernel x) =
        llr P.fst mX x - ∫ y, llr P (mX.prod mY) (x, y) ∂P.condKernel x := by
  let ρ := P.rnDeriv (mX.prod mY)
  let Z : α → ℝ≥0∞ := fun x ↦ ∫⁻ y, ρ (x, y) ∂mY
  have hρ_meas : Measurable ρ := Measure.measurable_rnDeriv P (mX.prod mY)
  have hZ_meas : Measurable Z := hρ_meas.lintegral_prod_right'
  have hPfst_wd : P.fst = mX.withDensity Z := by
    rw [← Measure.withDensity_rnDeriv_eq P _ hP.1]
    exact fst_eq_withDensity_lintegral mX mY ρ hρ_meas
  have hPfst_rn : P.fst.rnDeriv mX =ᵐ[P.fst] Z :=
    hPfst.1.ae_le (hPfst_wd ▸ Measure.rnDeriv_withDensity mX hZ_meas)
  have hZ_pos : ∀ᵐ x ∂P.fst, 0 < Z x := by
    filter_upwards [Measure.rnDeriv_pos hPfst.1, hPfst_rn] with x hx hzx; rwa [← hzx]
  have hZ_lt : ∀ᵐ x ∂P.fst, Z x < ∞ := by
    filter_upwards [hPfst.1.ae_le (Measure.rnDeriv_lt_top P.fst mX), hPfst_rn] with x hx hzx
    rwa [← hzx]
  have hP_pos_lt : ∀ᵐ p ∂P, 0 < ρ p ∧ ρ p < ∞ := by
    filter_upwards [Measure.rnDeriv_pos hP.1, hP.1.ae_le (Measure.rnDeriv_lt_top P (mX.prod mY))]
      with p h1 h2; exact ⟨h1, h2⟩
  have hP_comp_ae : ∀ᵐ x ∂P.fst, ∀ᵐ y ∂P.condKernel x, 0 < ρ (x, y) ∧ ρ (x, y) < ∞ :=
    @Measure.ae_ae_of_ae_compProd _ _ _ _ P.fst P.condKernel _ _ _
      (by rwa [P.disintegrate P.condKernel])
  have hllr_P : Integrable (llr P (mX.prod mY)) P := (integrable_rnDeriv_mul_log_iff hP.1).mp hP.2
  filter_upwards [condKernel_withDensity_prod mX mY P hP.1, hZ_pos, hZ_lt, hPfst_rn, hP_comp_ae,
    hllr_P.condKernel_ae] with x hcond hZx_pos hZx_lt hZ_rn hy_bounds hy_int
  have hac_x : P.condKernel x ≪ mY := by rw [hcond]; exact withDensity_absolutelyContinuous _ _
  have hcond_rn : (P.condKernel x).rnDeriv mY =ᵐ[P.condKernel x] fun y ↦ ρ (x, y) / Z x := by
    refine hac_x.ae_le ?_; rw [hcond]
    exact Measure.rnDeriv_withDensity mY
      ((hρ_meas.comp (measurable_const.prodMk measurable_id)).div_const _)
  have hllr_eq : llr (P.condKernel x) mY =ᵐ[P.condKernel x]
      fun y ↦ llr P (mX.prod mY) (x, y) - llr P.fst mX x := by
    filter_upwards [hcond_rn, hy_bounds] with y hy_rn ⟨hρ_pos, hρ_lt⟩
    simp only [llr_def]
    rw [hy_rn, hZ_rn, ENNReal.toReal_div,
      Real.log_div (ENNReal.toReal_pos hρ_pos.ne' hρ_lt.ne).ne'
        (ENNReal.toReal_pos hZx_pos.ne' hZx_lt.ne).ne']
  have hfin : HasFiniteEntropy mY (P.condKernel x) := by
    refine ⟨hac_x, ?_⟩; rw [integrable_rnDeriv_mul_log_iff hac_x]
    exact (hy_int.sub (integrable_const _)).congr hllr_eq.symm
  refine ⟨hfin, ?_⟩
  rw [entropyReal_eq_neg_integral_llr hfin, integral_congr_ae hllr_eq,
    integral_sub hy_int (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Along `P.fst`, almost every conditional kernel `P.condKernel x` has finite entropy relative
to `mY` whenever `P` has finite entropy relative to `mX.prod mY` and `P.fst` has finite entropy
relative to `mX`. -/
theorem ae_hasFiniteEntropy_condKernel [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hP : HasFiniteEntropy (mX.prod mY) P) (hPfst : HasFiniteEntropy mX P.fst) :
    ∀ᵐ x ∂P.fst, HasFiniteEntropy mY (P.condKernel x) :=
  (ae_hasFiniteEntropy_and_entropyReal_condKernel mX mY P hP hPfst).mono fun _ h ↦ h.1

/-- Integrability of `x ↦ entropyReal mY (P.condKernel x)` with respect to `P.fst` under finite
joint and marginal entropies. -/
theorem integrable_entropyReal_condKernel [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hP : HasFiniteEntropy (mX.prod mY) P) (hPfst : HasFiniteEntropy mX P.fst) :
    Integrable (fun x ↦ entropyReal mY (P.condKernel x)) P.fst := by
  have hllr_P : Integrable (llr P (mX.prod mY)) P := (integrable_rnDeriv_mul_log_iff hP.1).mp hP.2
  have hllr_Pfst : Integrable (llr P.fst mX) P.fst :=
    (integrable_rnDeriv_mul_log_iff hPfst.1).mp hPfst.2
  refine (hllr_Pfst.sub hllr_P.integral_condKernel).congr ?_
  exact (ae_hasFiniteEntropy_and_entropyReal_condKernel mX mY P hP hPfst).mono fun _ h ↦ h.2.symm

/-- **Chain rule for differential/relative entropy on product spaces**: for `σ`-finite reference
measures `mX, mY` with `β` standard Borel and nonempty, and a probability measure `P` on `α × β`
with finite joint and marginal entropies, `H_{mX ⊗ mY}(P) = H_{mX}(P_1) + H_{mY}(Y | X)`. -/
theorem chain_rule_entropy_prod [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    (P : Measure (α × β)) [IsProbabilityMeasure P]
    (hP : HasFiniteEntropy (mX.prod mY) P) (hPfst : HasFiniteEntropy mX P.fst) :
    entropyReal (mX.prod mY) P = entropyReal mX P.fst + condEntropyProdReal mY P := by
  have hllr_P : Integrable (llr P (mX.prod mY)) P := (integrable_rnDeriv_mul_log_iff hP.1).mp hP.2
  have hllr_Pfst : Integrable (llr P.fst mX) P.fst :=
    (integrable_rnDeriv_mul_log_iff hPfst.1).mp hPfst.2
  have hae := (ae_hasFiniteEntropy_and_entropyReal_condKernel mX mY P hP hPfst).mono fun _ h ↦ h.2
  rw [condEntropyProdReal_def, integral_congr_ae hae,
    integral_sub hllr_Pfst hllr_P.integral_condKernel, P.integral_condKernel hllr_P,
    entropyReal_eq_neg_integral_llr hP, entropyReal_eq_neg_integral_llr hPfst]
  ring

/-- Density specialization of `chain_rule_entropy_prod` when `P` has joint density `f` with
respect to `mX.prod mY`. -/
theorem chain_rule_entropy_prod_withDensity [StandardBorelSpace β] [Nonempty β]
    (mX : Measure α) (mY : Measure β) [SigmaFinite mX] [SigmaFinite mY]
    {f : α × β → ℝ} (hf_meas : AEMeasurable f (mX.prod mY)) (hf_nonneg : 0 ≤ᵐ[mX.prod mY] f)
    (hf_log : Integrable (fun p ↦ f p * Real.log (f p)) (mX.prod mY))
    (hprob : IsProbabilityMeasure ((mX.prod mY).withDensity fun p ↦ ENNReal.ofReal (f p)))
    (hPfst : HasFiniteEntropy mX
      (((mX.prod mY).withDensity fun p ↦ ENNReal.ofReal (f p)).fst)) :
    entropyReal (mX.prod mY) ((mX.prod mY).withDensity fun p ↦ ENNReal.ofReal (f p)) =
      entropyReal mX (((mX.prod mY).withDensity fun p ↦ ENNReal.ofReal (f p)).fst) +
        condEntropyProdReal mY ((mX.prod mY).withDensity fun p ↦ ENNReal.ofReal (f p)) :=
  chain_rule_entropy_prod mX mY _
    (hasFiniteEntropy_withDensity (mX.prod mY) hf_meas hf_nonneg hf_log) hPfst

private lemma measurable_of_fintype_singleton [Finite α] [MeasurableSingletonClass α]
    {γ : Type*} [MeasurableSpace γ] (f : α → γ) : Measurable f :=
  fun s _ ↦ (Set.to_countable (f ⁻¹' s)).measurableSet

private lemma measure_eq_of_singleton {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {μ ν : Measure γ} (h : ∀ z : γ, μ {z} = ν {z}) : μ = ν := by
  ext s _; let sf := (Set.toFinite s).toFinset
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton (s := sf),
    ← sum_measure_singleton (s := sf)]
  exact Finset.sum_congr rfl fun z _ ↦ h z

private lemma toPMF_map_eq [Finite α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSingletonClass β] (T : α → β) (P : Measure α)
    [IsProbabilityMeasure P] : P.toPMF.map T = (P.map T).toPMF := by
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map T P.toPMF (measurable_of_fintype_singleton T),
    P.toPMF_toMeasure, (P.map T).toPMF_toMeasure]

/-- **Chain rule for discrete Shannon entropy**: for any transformation `T : α → β` between
finite measurable singleton spaces and any probability measure `P` on `α`,
`H(P) = H(T_# P) + H(X | T(X))`. -/
theorem chain_rule_entropy_count [Finite α] [MeasurableSingletonClass α]
    [Finite β] [MeasurableSingletonClass β] (T : α → β) (P : Measure α)
    [IsProbabilityMeasure P] :
    entropyReal Measure.count P =
      entropyReal Measure.count (P.map T) + condEntropyCountReal T P := by
  classical
  cases nonempty_fintype α; cases nonempty_fintype β
  have hne : Nonempty α := by
    by_contra h; have hemp : IsEmpty α := not_nonempty_iff.mp h
    exact one_ne_zero ((measure_univ (μ := P)).symm.trans
      (by rw [Set.eq_empty_of_isEmpty Set.univ, measure_empty]))
  have hT : Measurable T := measurable_of_fintype_singleton T
  have hpair : Measurable (fun x ↦ (T x, x)) := hT.prodMk measurable_id
  have hgraph_prob : IsProbabilityMeasure (graphMeasure T P) :=
    isProbabilityMeasure_graphMeasure T P
  let x₀ : α := Classical.arbitrary α
  let κFun : β → Measure α := fun y ↦
    if hy : P.toPMF.map T y ≠ 0 then (P.toPMF.fiberCond T y hy).toMeasure else Measure.dirac x₀
  let κ : Kernel β α := ⟨κFun, measurable_of_fintype_singleton κFun⟩
  have hκ_markov : IsMarkovKernel κ := ⟨fun y ↦ by
    change IsProbabilityMeasure (κFun y); dsimp only [κFun]; split_ifs <;> infer_instance⟩
  have hdisint : graphMeasure T P = (graphMeasure T P).fst ⊗ₘ κ := by
    refine measure_eq_of_singleton fun ⟨y, x⟩ ↦ ?_
    conv_rhs =>
      rw [← Set.singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton y)
        (measurableSet_singleton x), lintegral_singleton, fst_graphMeasure hT P]
    change graphMeasure T P {(y, x)} = κFun y {x} * P.map T {y}
    rw [graphMeasure_def, Measure.map_apply hpair (measurableSet_singleton _)]
    have hpre : ((fun a ↦ (T a, a)) ⁻¹' ({(y, x)} : Set (β × α))) =
        if T x = y then {x} else ∅ := by
      ext a; simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      split_ifs with hxy <;> [exact ⟨fun ⟨_, ha⟩ ↦ ha, fun ha ↦ ⟨ha ▸ hxy, ha⟩⟩;
        exact ⟨fun ⟨hta, ha⟩ ↦ hxy (ha ▸ hta), False.elim⟩]
    rw [hpre]; dsimp only [κFun]
    split_ifs with hxy hy1 hy2
    · rw [(P.toPMF.fiberCond T y hy1).toMeasure_apply_singleton x (measurableSet_singleton x),
        PMF.fiberCond_apply,
        Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr hxy)),
        Measure.toPMF_apply, toPMF_map_eq T P, Measure.toPMF_apply, mul_assoc,
        ENNReal.inv_mul_cancel]
      · simp
      · intro h0; apply hy1; rwa [toPMF_map_eq T P, Measure.toPMF_apply]
      · exact measure_ne_top _ _
    · have hy0 : P.toPMF.map T y = 0 := not_not.mp hy1
      have hP0 : P {x} = 0 := le_antisymm (calc P {x}
        _ ≤ P (T ⁻¹' {y}) := measure_mono (Set.singleton_subset_iff.mpr hxy)
        _ = P.map T {y} := (Measure.map_apply hT (measurableSet_singleton y)).symm
        _ = (P.toPMF.map T) y := by rw [toPMF_map_eq T P, Measure.toPMF_apply]
        _ = 0 := hy0) zero_le
      rw [hP0, show P.map T {y} = 0 by
        rw [← Measure.toPMF_apply, ← toPMF_map_eq T P, hy0], mul_zero]
    · rw [measure_empty,
        (P.toPMF.fiberCond T y hy2).toMeasure_apply_singleton x (measurableSet_singleton x),
        PMF.fiberCond_apply, Set.indicator_of_notMem (by simp [hxy]), zero_mul, zero_mul]
    · have hy0 : P.toPMF.map T y = 0 := not_not.mp hy2
      rw [measure_empty, show P.map T {y} = 0 by
        rw [← Measure.toPMF_apply, ← toPMF_map_eq T P, hy0], mul_zero]
  have hcond_ae := eq_condKernel_of_measure_eq_compProd κ hdisint
  rw [fst_graphMeasure hT P] at hcond_ae
  have hcond_eq : ∀ y : β, P.map T {y} ≠ 0 → (graphMeasure T P).condKernel y = κ y := by
    intro y hy; rw [ae_iff] at hcond_ae; by_contra hne_k
    have hle : P.map T {y} ≤ P.map T {b | ¬ κ b = (graphMeasure T P).condKernel b} :=
      measure_mono (Set.singleton_subset_iff.mpr (Ne.symm hne_k))
    rw [hcond_ae] at hle; exact hy (le_antisymm hle zero_le)
  have hcond_sum : condEntropyCountReal T P =
      ∑ y : β, if hy : P.toPMF.map T y ≠ 0 then
        (P.toPMF.map T y).toReal *
          InformationTheory.pmfShannonEntropyReal (P.toPMF.fiberCond T y hy) else 0 := by
    rw [condEntropyCountReal_def, integral_fintype (μ := P.map T) Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy0 : P.map T {y} = 0
    · split_ifs with hy_pmf
      · exfalso; apply hy_pmf; rw [toPMF_map_eq T P, Measure.toPMF_apply, hy0]
      · simp [Measure.real, hy0]
    · have hy_pmf : P.toPMF.map T y ≠ 0 := by rwa [toPMF_map_eq T P, Measure.toPMF_apply]
      split_ifs; rw [hcond_eq y hy0]
      change (P.map T).real {y} * entropyReal Measure.count (κFun y) = _
      dsimp only [κFun]; split_ifs
      rw [entropyReal_count_eq_shannonEntropyReal,
        InformationTheory.shannonEntropyReal_toMeasure, toPMF_map_eq T P, Measure.toPMF_apply]
      rfl
  rw [entropyReal_count_eq_shannonEntropyReal P,
    entropyReal_count_eq_shannonEntropyReal (P.map T), hcond_sum]
  have hP_ent : InformationTheory.shannonEntropyReal P =
      InformationTheory.pmfShannonEntropyReal P.toPMF := by
    conv_lhs => rw [← P.toPMF_toMeasure]; exact InformationTheory.shannonEntropyReal_toMeasure _
  have hmap_ent : InformationTheory.shannonEntropyReal (P.map T) =
      InformationTheory.pmfShannonEntropyReal (P.toPMF.map T) := by
    rw [toPMF_map_eq T P]; conv_lhs => rw [← (P.map T).toPMF_toMeasure]
    exact InformationTheory.shannonEntropyReal_toMeasure _
  rw [hP_ent, hmap_ent]; exact InformationTheory.pmfShannonEntropyReal_grouping P.toPMF T

end ChainRules

/-! ### 3. Gibbs variational principle -/

section GibbsVariational

variable {α : Type*} [MeasurableSpace α]

/-- **Gibbs variational principle (extended-real form)**: for any `σ`-finite reference measure `m`,
probability measure `P`, loss `f : α → ℝ`, and `lam : ℝ` such that `exp (-lam * f)` is
`m`-integrable and `f` is `P`-integrable,
`H_m(P) - lam * E_P[f] = log Z - D(P ‖ m.tilted (-lam * f))`. -/
theorem gibbs_variational_ereal (m P : Measure α) [SigmaFinite m] [IsProbabilityMeasure P]
    {f : α → ℝ} (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m) (hfP : Integrable f P) :
    InformationTheory.relDiffEntropy m P - ((lam * ∫ x, f x ∂P : ℝ) : EReal) =
      ((Real.log (∫ x, Real.exp (-lam * f x) ∂m) : ℝ) : EReal) -
        (InformationTheory.klDiv P (m.tilted fun x ↦ -lam * f x) : EReal) := by
  rcases eq_zero_or_neZero m with rfl | hm
  · have hac : ¬ P ≪ (0 : Measure α) := fun h ↦
      one_ne_zero ((measure_univ (μ := P)).symm.trans (h (by simp : (0 : Measure α) Set.univ = 0)))
    simp [InformationTheory.relDiffEntropy_of_not_absolutelyContinuous hac]
  let g : α → ℝ := fun x ↦ -lam * f x
  have hgP : Integrable g P := hfP.const_mul (-lam)
  have hint_g : ∫ x, g x ∂P = -lam * ∫ x, f x ∂P := integral_const_mul (-lam) f
  have hkl := TauCeti.klDiv_tilted_eq_boltzmannEntropy (m := m) (μ := P) hexp hgP
  rw [probReal_univ, one_mul, hint_g,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right] at hkl
  have hne_bot : TauCeti.boltzmannEntropy m P ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hexp hgP
  by_cases htop : TauCeti.boltzmannEntropy m P = ⊤
  · rw [htop, EReal.top_sub_coe, EReal.top_add_coe] at hkl
    rw [InformationTheory.relDiffEntropy_def, htop, EReal.neg_top, EReal.bot_sub, hkl]; simp
  · set b : ℝ := (TauCeti.boltzmannEntropy m P).toReal
    have hb : TauCeti.boltzmannEntropy m P = (b : EReal) := (EReal.coe_toReal htop hne_bot).symm
    rw [hb, ← EReal.coe_sub, ← EReal.coe_add] at hkl
    rw [InformationTheory.relDiffEntropy_def, hb, ← EReal.coe_neg, ← EReal.coe_sub, hkl,
      ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

/-- Under `HasFiniteEntropy m P` and the integrability assumptions of the Gibbs variational
principle, `InformationTheory.klDiv P (m.tilted (-lam * f))` is finite. -/
theorem klDiv_tilted_ne_top_of_hasFiniteEntropy (m P : Measure α) [SigmaFinite m]
    [IsProbabilityMeasure P] {f : α → ℝ} (lam : ℝ)
    (hP : HasFiniteEntropy m P)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m) (hfP : Integrable f P) :
    InformationTheory.klDiv P (m.tilted fun x ↦ -lam * f x) ≠ ⊤ := by
  have hvar := gibbs_variational_ereal m P lam hexp hfP
  have hfin := (hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot m P).mp hP
  have hr : InformationTheory.relDiffEntropy m P =
      ((InformationTheory.relDiffEntropy m P).toReal : EReal) :=
    (EReal.coe_toReal hfin.1 hfin.2).symm
  rw [hr, ← EReal.coe_sub] at hvar
  intro htop; rw [htop] at hvar
  simp only [EReal.coe_ennreal_top, EReal.sub_top] at hvar
  exact EReal.coe_ne_bot _ hvar

/-- **Gibbs variational principle (real-valued form)**: under `HasFiniteEntropy m P`,
`H_m(P) - lam * E_P[f] = log Z - D(P ‖ m.tilted (-lam * f))` in `ℝ`. -/
theorem gibbs_variational_real (m P : Measure α) [SigmaFinite m] [IsProbabilityMeasure P]
    {f : α → ℝ} (lam : ℝ) (hP : HasFiniteEntropy m P)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m) (hfP : Integrable f P) :
    entropyReal m P - lam * ∫ x, f x ∂P =
      Real.log (∫ x, Real.exp (-lam * f x) ∂m) -
        klDivReal P (m.tilted fun x ↦ -lam * f x) := by
  have hvar := gibbs_variational_ereal m P lam hexp hfP
  have hfin := (hasFiniteEntropy_iff_relDiffEntropy_ne_top_and_ne_bot m P).mp hP
  have hkl_ne := klDiv_tilted_ne_top_of_hasFiniteEntropy m P lam hP hexp hfP
  have hr : InformationTheory.relDiffEntropy m P = (entropyReal m P : EReal) :=
    (EReal.coe_toReal hfin.1 hfin.2).symm
  have hd : (InformationTheory.klDiv P (m.tilted fun x ↦ -lam * f x) : EReal) =
      (klDivReal P (m.tilted fun x ↦ -lam * f x) : EReal) :=
    (EReal.coe_ennreal_toReal hkl_ne).symm
  rw [hr, hd, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at hvar; exact hvar

/-- **Gibbs variational upper bound**: under `HasFiniteEntropy m P`,
`H_m(P) - lam * E_P[f] ≤ log (∫ exp(-lam * f) dm)`. -/
theorem gibbs_upper_bound_real (m P : Measure α) [SigmaFinite m] [IsProbabilityMeasure P]
    {f : α → ℝ} (lam : ℝ) (hP : HasFiniteEntropy m P)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m) (hfP : Integrable f P) :
    entropyReal m P - lam * ∫ x, f x ∂P ≤ Real.log (∫ x, Real.exp (-lam * f x) ∂m) := by
  linarith [gibbs_variational_real m P lam hP hexp hfP,
    klDivReal_nonneg P (m.tilted fun x ↦ -lam * f x)]

/-- **Gibbs maximizer characterization**: for a nonzero `σ`-finite reference measure `m`, equality
`H_m(P) - lam * E_P[f] = log Z` holds if and only if `P = m.tilted (-lam * f)`. -/
theorem gibbs_eq_iff_tilted (m P : Measure α) [SigmaFinite m] [NeZero m] [IsProbabilityMeasure P]
    {f : α → ℝ} (lam : ℝ) (hP : HasFiniteEntropy m P)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m) (hfP : Integrable f P) :
    entropyReal m P - lam * ∫ x, f x ∂P = Real.log (∫ x, Real.exp (-lam * f x) ∂m) ↔
      P = m.tilted fun x ↦ -lam * f x := by
  have := isProbabilityMeasure_tilted hexp
  have hkl_ne := klDiv_tilted_ne_top_of_hasFiniteEntropy m P lam hP hexp hfP
  rw [gibbs_variational_real m P lam hP hexp hfP, sub_eq_self, klDivReal_eq_zero_iff hkl_ne]

/-- Singleton probability of an exponentially tilted counting measure on a finite type. -/
theorem tilted_count_real_singleton [Fintype α] [MeasurableSingletonClass α] [Nonempty α]
    (g : α → ℝ) (x : α) :
    ((Measure.count : Measure α).tilted g).real {x} =
      Real.exp (g x) / ∑ y : α, Real.exp (g y) := by
  have hint : Integrable (fun y ↦ Real.exp (g y)) (Measure.count : Measure α) :=
    Integrable.of_finite
  have hsum_eq : ∫ y, Real.exp (g y) ∂(Measure.count : Measure α) = ∑ y : α, Real.exp (g y) := by
    rw [integral_fintype (μ := Measure.count) hint]; simp [Measure.real]
  have hZ_pos : 0 < ∑ y : α, Real.exp (g y) :=
    Finset.sum_pos (fun y _ ↦ Real.exp_pos (g y)) Finset.univ_nonempty
  rw [Measure.real, tilted_apply' _ _ (measurableSet_singleton x), lintegral_singleton,
    Measure.count_singleton, mul_one, hsum_eq,
    ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ_pos.le)]

/-- **Discrete Gibbs variational principle** on a finite measurable singleton space:
`H(P) - lam * ∑ x, P(x) f(x) = log (∑ x, exp(-lam * f(x))) - D(P ‖ count.tilted (-lam * f))`. -/
theorem gibbs_variational_count [Fintype α] [MeasurableSingletonClass α]
    (P : Measure α) [IsProbabilityMeasure P] (f : α → ℝ) (lam : ℝ) :
    InformationTheory.shannonEntropyReal P - lam * ∑ x : α, P.real {x} * f x =
      Real.log (∑ x : α, Real.exp (-lam * f x)) -
        klDivReal P ((Measure.count : Measure α).tilted fun x ↦ -lam * f x) := by
  have hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) (Measure.count : Measure α) :=
    Integrable.of_finite
  have hfP : Integrable f P := Integrable.of_finite
  have hvar := gibbs_variational_real Measure.count P lam (hasFiniteEntropy_count_of_fintype P)
    hexp hfP
  have hZ : ∫ x, Real.exp (-lam * f x) ∂(Measure.count : Measure α) =
      ∑ x : α, Real.exp (-lam * f x) := by
    rw [integral_fintype (μ := Measure.count) hexp]; simp [Measure.real]
  have hE : ∫ x, f x ∂P = ∑ x : α, P.real {x} * f x := integral_fintype (μ := P) hfP
  rwa [entropyReal_count_eq_shannonEntropyReal P, hZ, hE] at hvar

/-- **Density Gibbs variational principle**: for a probability density `p` w.r.t. `m`,
`h_m(p) - lam * ∫ p f dm = log (∫ exp(-lam * f) dm) - D(p m ‖ m.tilted (-lam * f))`. -/
theorem gibbs_variational_withDensity (m : Measure α) [SigmaFinite m] {p f : α → ℝ}
    (hp_meas : AEMeasurable p m) (hp_nonneg : 0 ≤ᵐ[m] p)
    (hp_log : Integrable (fun x ↦ p x * Real.log (p x)) m)
    (hprob : IsProbabilityMeasure (m.withDensity fun x ↦ ENNReal.ofReal (p x)))
    (lam : ℝ)
    (hexp : Integrable (fun x ↦ Real.exp (-lam * f x)) m)
    (hpf : Integrable (fun x ↦ p x * f x) m) :
    InformationTheory.densityDiffEntropy m p - lam * ∫ x, p x * f x ∂m =
      Real.log (∫ x, Real.exp (-lam * f x) ∂m) -
        klDivReal (m.withDensity fun x ↦ ENNReal.ofReal (p x))
          (m.tilted fun x ↦ -lam * f x) := by
  have hfP : Integrable f (m.withDensity fun x ↦ ENNReal.ofReal (p x)) := by
    rw [← InformationTheory.weightedMeasure_def,
      InformationTheory.integrable_weightedMeasure_iff hp_meas hp_nonneg]
    simpa [smul_eq_mul] using hpf
  have hE : ∫ x, f x ∂(m.withDensity fun x ↦ ENNReal.ofReal (p x)) = ∫ x, p x * f x ∂m := by
    rw [← InformationTheory.weightedMeasure_def,
      InformationTheory.integral_weightedMeasure hp_meas hp_nonneg]
    simp only [smul_eq_mul]
  have hvar := gibbs_variational_real m (m.withDensity fun x ↦ ENNReal.ofReal (p x)) lam
    (hasFiniteEntropy_withDensity m hp_meas hp_nonneg hp_log) hexp hfP
  rwa [entropyReal_withDensity_eq_densityDiffEntropy m hp_meas hp_nonneg hp_log, hE] at hvar

end GibbsVariational

/-! ### 4. Concavity of entropy and hierarchical system setup -/

section ConcavityAndHierarchy

private lemma mul_log_add_mul_log_le_add_mul_log {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x * Real.log x + y * Real.log y ≤ (x + y) * Real.log (x + y) := by
  rcases hx.eq_or_lt with rfl | hx_pos; · simp
  rcases hy.eq_or_lt with rfl | hy_pos; · simp
  have hxy : 0 < x + y := add_pos hx_pos hy_pos
  calc x * Real.log x + y * Real.log y
      ≤ x * Real.log (x + y) + y * Real.log (x + y) :=
        add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hx_pos (by linarith)) hx_pos.le)
          (mul_le_mul_of_nonneg_left (Real.log_le_log hy_pos (by linarith)) hy_pos.le)
    _ = (x + y) * Real.log (x + y) := by ring

private lemma mul_mul_log_mul_eq {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    (a * u) * Real.log (a * u) = a * (u * Real.log u) + (a * Real.log a) * u := by
  rcases ha.eq_or_lt with rfl | ha_pos; · simp
  rcases hu.eq_or_lt with rfl | hu_pos; · simp
  rw [Real.log_mul ha_pos.ne' hu_pos.ne']; ring

private lemma toReal_rnDeriv_mix_ae {α : Type*} [MeasurableSpace α] (m P₁ P₂ : Measure α)
    [SigmaFinite m] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ᵐ x ∂m, ((ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂).rnDeriv m x).toReal =
      a * (P₁.rnDeriv m x).toReal + b * (P₂.rnDeriv m x).toReal := by
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hadd := Measure.rnDeriv_add' (a' • P₁) (b' • P₂) m
  have hs₁ := Measure.rnDeriv_smul_left' P₁ m a'
  have hs₂ := Measure.rnDeriv_smul_left' P₂ m b'
  filter_upwards [hadd, hs₁, hs₂, Measure.rnDeriv_lt_top P₁ m, Measure.rnDeriv_lt_top P₂ m]
    with x h0 h1 h2 hlt₁ hlt₂
  have h_eq : (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂).rnDeriv m x =
      (a' : ℝ≥0∞) * P₁.rnDeriv m x + (b' : ℝ≥0∞) * P₂.rnDeriv m x := by
    rw [show ENNReal.ofReal a = (a' : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := a'),
      show ENNReal.ofReal b = (b' : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := b'),
      ← ENNReal.smul_def, ← ENNReal.smul_def, h0, Pi.add_apply, h1, h2]
    rfl
  rw [h_eq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt₁.ne)
    (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt₂.ne), ENNReal.toReal_mul, ENNReal.toReal_mul]
  rfl

/-- Convex mixtures of finite-entropy probability measures preserve `HasFiniteEntropy`. -/
theorem hasFiniteEntropy_mix {α : Type*} [MeasurableSpace α] (m P₁ P₂ : Measure α)
    [SigmaFinite m] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : HasFiniteEntropy m P₁) (h₂ : HasFiniteEntropy m P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    HasFiniteEntropy m (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) := by
  let P_mix := ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
  refine ⟨(h₁.1.smul_left _).add_left (h₂.1.smul_left _), ?_⟩
  let p₁ : α → ℝ := fun x ↦ (P₁.rnDeriv m x).toReal
  let p₂ : α → ℝ := fun x ↦ (P₂.rnDeriv m x).toReal
  have hp₁_int : Integrable p₁ m := Measure.integrable_toReal_rnDeriv
  have hp₂_int : Integrable p₂ m := Measure.integrable_toReal_rnDeriv
  have hlow_int : Integrable (fun x ↦
      a * (p₁ x * Real.log (p₁ x)) + (a * Real.log a) * p₁ x +
        (b * (p₂ x * Real.log (p₂ x)) + (b * Real.log b) * p₂ x)) m :=
    ((h₁.2.const_mul a).add (hp₁_int.const_mul _)).add
      ((h₂.2.const_mul b).add (hp₂_int.const_mul _))
  have hhigh_int : Integrable (fun x ↦
      a * (p₁ x * Real.log (p₁ x)) + b * (p₂ x * Real.log (p₂ x))) m :=
    (h₁.2.const_mul a).add (h₂.2.const_mul b)
  refine integrable_of_le_of_le (f := fun x ↦ (P_mix.rnDeriv m x).toReal *
      Real.log (P_mix.rnDeriv m x).toReal)
    (((Measure.measurable_rnDeriv P_mix m).ennreal_toReal.mul
      (Measure.measurable_rnDeriv P_mix m).ennreal_toReal.log).aestronglyMeasurable)
    ?_ ?_ hlow_int hhigh_int
  · filter_upwards [toReal_rnDeriv_mix_ae m P₁ P₂ ha hb] with x hx
    rw [hx]
    have h1 := mul_log_add_mul_log_le_add_mul_log
      (mul_nonneg ha (ENNReal.toReal_nonneg (a := P₁.rnDeriv m x)))
      (mul_nonneg hb (ENNReal.toReal_nonneg (a := P₂.rnDeriv m x)))
    rwa [mul_mul_log_mul_eq ha (ENNReal.toReal_nonneg (a := P₁.rnDeriv m x)),
      mul_mul_log_mul_eq hb (ENNReal.toReal_nonneg (a := P₂.rnDeriv m x))] at h1
  · filter_upwards [toReal_rnDeriv_mix_ae m P₁ P₂ ha hb] with x hx
    rw [hx]
    simpa only [smul_eq_mul] using convexOn_mul_log.2 (x := p₁ x) (y := p₂ x)
      (ENNReal.toReal_nonneg (a := P₁.rnDeriv m x))
      (ENNReal.toReal_nonneg (a := P₂.rnDeriv m x)) ha hb hab

/-- **Concavity of entropy**: for finite-entropy probability measures `P₁, P₂` and convex weights
`a, b ≥ 0` with `a + b = 1`, `a * H_m(P₁) + b * H_m(P₂) ≤ H_m(a P₁ + b P₂)`. -/
theorem entropyReal_mix_ge {α : Type*} [MeasurableSpace α] (m P₁ P₂ : Measure α)
    [SigmaFinite m] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : HasFiniteEntropy m P₁) (h₂ : HasFiniteEntropy m P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * entropyReal m P₁ + b * entropyReal m P₂ ≤
      entropyReal m (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) := by
  let P_mix := ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
  have hmix := hasFiniteEntropy_mix m P₁ P₂ h₁ h₂ ha hb hab
  have hae_le : (fun x ↦ (P_mix.rnDeriv m x).toReal * Real.log (P_mix.rnDeriv m x).toReal) ≤ᵐ[m]
      fun x ↦ a * ((P₁.rnDeriv m x).toReal * Real.log (P₁.rnDeriv m x).toReal) +
        b * ((P₂.rnDeriv m x).toReal * Real.log (P₂.rnDeriv m x).toReal) := by
    filter_upwards [toReal_rnDeriv_mix_ae m P₁ P₂ ha hb] with x hx
    rw [hx]
    simpa only [smul_eq_mul] using convexOn_mul_log.2 (x := (P₁.rnDeriv m x).toReal)
      (y := (P₂.rnDeriv m x).toReal)
      (ENNReal.toReal_nonneg (a := P₁.rnDeriv m x))
      (ENNReal.toReal_nonneg (a := P₂.rnDeriv m x)) ha hb hab
  have hint_le := integral_mono_ae hmix.2 ((h₁.2.const_mul a).add (h₂.2.const_mul b)) hae_le
  simp only [Pi.add_apply] at hint_le
  rw [integral_add (h₁.2.const_mul a) (h₂.2.const_mul b),
    integral_const_mul, integral_const_mul] at hint_le
  rw [entropyReal_eq_neg_integral h₁, entropyReal_eq_neg_integral h₂,
    entropyReal_eq_neg_integral hmix]
  linarith

/-- A `d`-level hierarchical system consisting of measurable state spaces `space i`, `σ`-finite
reference measures `refMeasure i`, and measurable coarse-graining maps
`map i hi : space i → space (i + 1)`. -/
structure HierarchicalSystem (d : ℕ) [NeZero d] where
  /-- State space at level `i`. -/
  space : Fin d → Type*
  /-- Measurable space structure at level `i`. -/
  instMeasurableSpace : ∀ i, MeasurableSpace (space i)
  /-- Reference measure at level `i`. -/
  refMeasure : ∀ i, Measure (space i)
  /-- `σ`-finiteness of the reference measure at level `i`. -/
  instSigmaFinite : ∀ i, @SigmaFinite (space i) (instMeasurableSpace i) (refMeasure i)
  /-- Coarse-graining transformation `T_i` from level `i` to level `i + 1`. -/
  map : ∀ (i : ℕ) (hi : i + 1 < d), space ⟨i, Nat.lt_of_succ_lt hi⟩ → space ⟨i + 1, hi⟩
  /-- Measurability of the coarse-graining transformation `T_i`. -/
  measurable_map : ∀ (i : ℕ) (hi : i + 1 < d),
    @Measurable _ _ (instMeasurableSpace ⟨i, Nat.lt_of_succ_lt hi⟩)
      (instMeasurableSpace ⟨i + 1, hi⟩) (map i hi)

attribute [instance] HierarchicalSystem.instMeasurableSpace HierarchicalSystem.instSigmaFinite

/-- Marginal distribution `P_{X^{(i)}}` at level `i` obtained by pushing `P` forward iteratively
along `T_0, ..., T_{i-1}`. -/
def HierarchicalSystem.levelLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    ∀ (i : ℕ) (hi : i < d), Measure (H.space ⟨i, hi⟩)
  | 0, _ => P
  | i + 1, hi => (H.levelLaw P i (Nat.lt_of_succ_lt hi)).map (H.map i hi)

/-- Level `0` marginal law equals the initial distribution `P`. -/
@[simp, grind =]
theorem HierarchicalSystem.levelLaw_zero {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) (h0 : 0 < d) : H.levelLaw P 0 h0 = P := rfl

/-- Level `i + 1` marginal law is the pushforward of the level `i` marginal law under `T_i`. -/
@[simp, grind =]
theorem HierarchicalSystem.levelLaw_succ {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) (i : ℕ) (hi : i + 1 < d) :
    H.levelLaw P (i + 1) hi = (H.levelLaw P i (Nat.lt_of_succ_lt hi)).map (H.map i hi) := rfl

instance instIsFiniteMeasureLevelLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P] :
    ∀ (i : ℕ) (hi : i < d), IsFiniteMeasure (H.levelLaw P i hi)
  | 0, _ => by rw [HierarchicalSystem.levelLaw_zero]; infer_instance
  | i + 1, hi => by
    rw [HierarchicalSystem.levelLaw_succ]
    have := instIsFiniteMeasureLevelLaw H P i (Nat.lt_of_succ_lt hi)
    exact Measure.isFiniteMeasure_map _ _

instance instIsProbabilityMeasureLevelLaw {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsProbabilityMeasure P] :
    ∀ (i : ℕ) (hi : i < d), IsProbabilityMeasure (H.levelLaw P i hi)
  | 0, _ => by rw [HierarchicalSystem.levelLaw_zero]; infer_instance
  | i + 1, hi => by
    rw [HierarchicalSystem.levelLaw_succ]
    have := instIsProbabilityMeasureLevelLaw H P i (Nat.lt_of_succ_lt hi); infer_instance

/-- `HierarchicalSystem.levelLaw` commutes with nonnegative linear combinations of measures. -/
theorem HierarchicalSystem.levelLaw_smul_add {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P₁ P₂ : Measure (H.space ⟨0, NeZero.pos d⟩)) (c₁ c₂ : ℝ≥0∞) :
    ∀ (i : ℕ) (hi : i < d),
      H.levelLaw (c₁ • P₁ + c₂ • P₂) i hi =
        c₁ • H.levelLaw P₁ i hi + c₂ • H.levelLaw P₂ i hi
  | 0, _ => rfl
  | i + 1, hi => by
    rw [HierarchicalSystem.levelLaw_succ, HierarchicalSystem.levelLaw_succ,
      HierarchicalSystem.levelLaw_succ,
      HierarchicalSystem.levelLaw_smul_add H P₁ P₂ c₁ c₂ i (Nat.lt_of_succ_lt hi),
      Measure.map_add _ _ (H.measurable_map i hi),
      Measure.map_smul _ (H.measurable_map i hi).aemeasurable,
      Measure.map_smul _ (H.measurable_map i hi).aemeasurable]

/-- Accumulated hierarchical coefficient `\bar{\sigma}_i = \sum_{k=0}^i \sigma_k`. -/
def accumWeight {d : ℕ} (σ : Fin d → ℝ) (i : ℕ) (hi : i < d) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ (⟨i, hi⟩ : Fin d).1), σ k

/-- Definitional unfolding of `accumWeight`. -/
theorem accumWeight_def {d : ℕ} (σ : Fin d → ℝ) (i : ℕ) (hi : i < d) :
    accumWeight σ i hi = ∑ k ∈ Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ i), σ k := rfl

/-- At level `0`, `accumWeight σ 0 h0 = σ ⟨0, h0⟩`. -/
@[simp, grind =]
theorem accumWeight_zero {d : ℕ} (σ : Fin d → ℝ) (h0 : 0 < d) :
    accumWeight σ 0 h0 = σ ⟨0, h0⟩ := by
  rw [accumWeight_def]
  have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ 0) = {⟨0, h0⟩} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_singleton]

/-- Recurrence relation `accumWeight σ (i + 1) hi = accumWeight σ i _ + σ ⟨i + 1, hi⟩`. -/
@[simp, grind =]
theorem accumWeight_succ {d : ℕ} (σ : Fin d → ℝ) (i : ℕ) (hi : i + 1 < d) :
    accumWeight σ (i + 1) hi = accumWeight σ i (Nat.lt_of_succ_lt hi) + σ ⟨i + 1, hi⟩ := by
  rw [accumWeight_def, accumWeight_def]
  have hfilt : Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ i + 1) =
      insert ⟨i + 1, hi⟩ (Finset.univ.filter (fun k : Fin d ↦ k.1 ≤ i)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Positivity of `accumWeight σ i hi` when every weight `σ k` is strictly positive. -/
theorem accumWeight_pos {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ k, 0 < σ k) (i : ℕ) (hi : i < d) :
    0 < accumWeight σ i hi := Finset.sum_pos (fun k _ ↦ hσ k) ⟨⟨i, hi⟩, by simp⟩

/-- Nonnegativity of `accumWeight σ i hi` when every weight `σ k` is nonnegative. -/
theorem accumWeight_nonneg {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ k, 0 ≤ σ k) (i : ℕ) (hi : i < d) :
    0 ≤ accumWeight σ i hi := Finset.sum_nonneg (fun k _ ↦ hσ k)

/-- Strict monotonicity `accumWeight σ i _ < accumWeight σ (i + 1) hi` for positive weights. -/
theorem accumWeight_lt_succ {d : ℕ} {σ : Fin d → ℝ} (hσ : ∀ k, 0 < σ k) (i : ℕ)
    (hi : i + 1 < d) : accumWeight σ i (Nat.lt_of_succ_lt hi) < accumWeight σ (i + 1) hi := by
  rw [accumWeight_succ]; linarith [hσ ⟨i + 1, hi⟩]

/-- Hierarchical entropy `H_{(σ, T)}(P) = ∑_{i=0}^{d-1} σ_i H(P_{X^{(i)}})`. -/
def hierEntropyReal {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) : ℝ :=
  ∑ i : Fin d, σ i * entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2)

/-- Definitional unfolding of `hierEntropyReal`. -/
theorem hierEntropyReal_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    hierEntropyReal H σ P =
      ∑ i : Fin d, σ i * entropyReal (H.refMeasure i) (H.levelLaw P i.1 i.2) := rfl

/-- Predicate stating that every marginal `H.levelLaw P i.1 i.2` has finite entropy relative to
`H.refMeasure i`. -/
def HasFiniteHierEntropy {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) : Prop :=
  ∀ i : Fin d, HasFiniteEntropy (H.refMeasure i) (H.levelLaw P i.1 i.2)

/-- Definitional equation for `HasFiniteHierEntropy`. -/
theorem hasFiniteHierEntropy_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    HasFiniteHierEntropy H P =
      (∀ i : Fin d, HasFiniteEntropy (H.refMeasure i) (H.levelLaw P i.1 i.2)) := rfl

/-- Equivalence characterization of `HasFiniteHierEntropy`. -/
@[simp, grind =]
theorem hasFiniteHierEntropy_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    HasFiniteHierEntropy H P ↔
      ∀ i : Fin d, HasFiniteEntropy (H.refMeasure i) (H.levelLaw P i.1 i.2) := Iff.rfl

/-- Convex mixtures of finite-hierarchical-entropy probability measures preserve
`HasFiniteHierEntropy`. -/
theorem hasFiniteHierEntropy_mix {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    (P₁ P₂ : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : HasFiniteHierEntropy H P₁) (h₂ : HasFiniteHierEntropy H P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    HasFiniteHierEntropy H (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) := fun i ↦ by
  have := instIsProbabilityMeasureLevelLaw H P₁ i.1 i.2
  have := instIsProbabilityMeasureLevelLaw H P₂ i.1 i.2
  rw [H.levelLaw_smul_add P₁ P₂ (ENNReal.ofReal a) (ENNReal.ofReal b) i.1 i.2]
  exact hasFiniteEntropy_mix (H.refMeasure i) _ _ (h₁ i) (h₂ i) ha hb hab

/-- **Concavity of hierarchical entropy**: for nonnegative weights `σ i ≥ 0`,
`a * H_{(σ, T)}(P₁) + b * H_{(σ, T)}(P₂) ≤ H_{(σ, T)}(a P₁ + b P₂)`. -/
theorem hierEntropyReal_mix_ge {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (P₁ P₂ : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    (h₁ : HasFiniteHierEntropy H P₁) (h₂ : HasFiniteHierEntropy H P₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * hierEntropyReal H σ P₁ + b * hierEntropyReal H σ P₂ ≤
      hierEntropyReal H σ (ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) := by
  rw [hierEntropyReal_def, hierEntropyReal_def, hierEntropyReal_def,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have := instIsProbabilityMeasureLevelLaw H P₁ i.1 i.2
  have := instIsProbabilityMeasureLevelLaw H P₂ i.1 i.2
  rw [H.levelLaw_smul_add P₁ P₂ (ENNReal.ofReal a) (ENNReal.ofReal b) i.1 i.2]
  have hle := entropyReal_mix_ge (H.refMeasure i) _ _ (h₁ i) (h₂ i) ha hb hab
  calc a * (σ i * entropyReal (H.refMeasure i) (H.levelLaw P₁ i.1 i.2)) +
        b * (σ i * entropyReal (H.refMeasure i) (H.levelLaw P₂ i.1 i.2))
      = σ i * (a * entropyReal (H.refMeasure i) (H.levelLaw P₁ i.1 i.2) +
          b * entropyReal (H.refMeasure i) (H.levelLaw P₂ i.1 i.2)) := by ring
    _ ≤ σ i * entropyReal (H.refMeasure i)
          (ENNReal.ofReal a • H.levelLaw P₁ i.1 i.2 + ENNReal.ofReal b • H.levelLaw P₂ i.1 i.2) :=
        mul_le_mul_of_nonneg_left hle (hσ i)

/-- Hierarchical Kullback–Leibler divergence
`D_{(σ, T)}(P ‖ Q) = ∑_{i=0}^{d-1} σ_i D(P_{X^{(i)}} ‖ Q_{X^{(i)}})`. -/
def hierKLDiv {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) : ℝ≥0∞ :=
  ∑ i : Fin d, ENNReal.ofReal (σ i) *
    InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)

/-- Definitional unfolding of `hierKLDiv`. -/
theorem hierKLDiv_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    hierKLDiv H σ P Q =
      ∑ i : Fin d, ENNReal.ofReal (σ i) *
        InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) := rfl

/-- Hierarchical Kullback–Leibler divergence of a finite measure with itself vanishes. -/
@[simp, grind =]
theorem hierKLDiv_self {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P] :
    hierKLDiv H σ P P = 0 := by
  rw [hierKLDiv_def]
  exact Finset.sum_eq_zero fun i _ ↦ by have := instIsFiniteMeasureLevelLaw H P i.1 i.2; simp

/-- For strictly positive weights `σ i > 0` and finite measures `P, Q`,
`hierKLDiv H σ P Q = 0` if and only if `P = Q`. -/
theorem hierKLDiv_eq_zero_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (P Q : Measure (H.space ⟨0, NeZero.pos d⟩))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hierKLDiv H σ P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun hPQ ↦ by subst hPQ; exact hierKLDiv_self H σ P⟩
  rw [hierKLDiv_def, Finset.sum_eq_zero_iff] at h0
  have hzero := h0 ⟨0, NeZero.pos d⟩ (Finset.mem_univ _)
  rw [mul_eq_zero, ENNReal.ofReal_eq_zero, HierarchicalSystem.levelLaw_zero,
    HierarchicalSystem.levelLaw_zero, InformationTheory.klDiv_eq_zero_iff] at hzero
  exact hzero.resolve_left (not_le.mpr (hσ ⟨0, NeZero.pos d⟩))

/-- Real-valued hierarchical Kullback–Leibler divergence `(hierKLDiv H σ P Q).toReal`. -/
def hierKLDivReal {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) : ℝ := (hierKLDiv H σ P Q).toReal

/-- Definitional unfolding of `hierKLDivReal`. -/
theorem hierKLDivReal_def {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    hierKLDivReal H σ P Q = (hierKLDiv H σ P Q).toReal := rfl

/-- Real-valued hierarchical Kullback–Leibler divergence of a finite measure with itself
vanishes. -/
@[simp, grind =]
theorem hierKLDivReal_self {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P] :
    hierKLDivReal H σ P P = 0 := by simp [hierKLDivReal_def]

/-- Real-valued hierarchical Kullback–Leibler divergence is nonnegative. -/
theorem hierKLDivReal_nonneg {d : ℕ} [NeZero d] (H : HierarchicalSystem d) (σ : Fin d → ℝ)
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) : 0 ≤ hierKLDivReal H σ P Q := ENNReal.toReal_nonneg

/-- For strictly positive weights `σ i > 0` and finite measures `P, Q`,
`hierKLDivReal H σ P Q = 0` if and only if `P = Q` when `hierKLDiv H σ P Q ≠ ⊤`. -/
theorem hierKLDivReal_eq_zero_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) {P Q : Measure (H.space ⟨0, NeZero.pos d⟩)}
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (h : hierKLDiv H σ P Q ≠ ⊤) :
    hierKLDivReal H σ P Q = 0 ↔ P = Q := by
  rw [hierKLDivReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left h, hierKLDiv_eq_zero_iff H hσ]

/-- Finiteness characterization of `hierKLDiv H σ P Q` for strictly positive weights. -/
theorem hierKLDiv_ne_top_iff {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 < σ i) (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) :
    hierKLDiv H σ P Q ≠ ⊤ ↔
      ∀ i : Fin d, InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤ := by
  rw [hierKLDiv_def, ne_eq, ENNReal.sum_eq_top]; push Not
  refine ⟨fun h i htop ↦ ?_, fun h i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (h i)⟩
  apply h i (Finset.mem_univ i); rw [htop, ENNReal.mul_top]
  exact (ENNReal.ofReal_pos.mpr (hσ i)).ne'

/-- When every level KL divergence is finite and weights are nonnegative, `hierKLDivReal` equals
the real weighted sum `∑ i, σ i * klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2)`. -/
theorem hierKLDivReal_eq_sum {d : ℕ} [NeZero d] (H : HierarchicalSystem d) {σ : Fin d → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) {P Q : Measure (H.space ⟨0, NeZero.pos d⟩)}
    (hfin : ∀ i : Fin d,
      InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤) :
    hierKLDivReal H σ P Q =
      ∑ i : Fin d, σ i * klDivReal (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) := by
  rw [hierKLDivReal_def, hierKLDiv_def,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hσ i), klDivReal_def]

private lemma abel_sum_ennreal : ∀ (k : ℕ) (σ : Fin (k + 1) → ℝ), (∀ i, 0 ≤ σ i) →
    ∀ (D : Fin (k + 1) → ℝ≥0∞) (C : Fin k → ℝ≥0∞),
      (∀ j : Fin k, D j.castSucc = D j.succ + C j) →
      (∑ i : Fin (k + 1), ENNReal.ofReal (σ i) * D i) =
        (∑ j : Fin k, ENNReal.ofReal (accumWeight σ j.1 (by omega)) * C j) +
          ENNReal.ofReal (accumWeight σ k (by omega)) * D (Fin.last k)
  | 0, _, _, _, _, _ => by simp [Fin.last]
  | k + 1, σ, hσ, D, C, hDC => by
    let σ' : Fin (k + 1) → ℝ := Fin.cons (σ 0 + σ 1) (fun m : Fin k ↦ σ m.succ.succ)
    have hσ' : ∀ i : Fin (k + 1), 0 ≤ σ' i :=
      Fin.cases (add_nonneg (hσ 0) (hσ 1)) (fun m ↦ hσ m.succ.succ)
    have haccum : ∀ (m : ℕ) (hm : m < k + 1),
        accumWeight σ' m hm = accumWeight σ (m + 1) (by omega) := by
      intro m; induction m with
      | zero => intro _; rw [accumWeight_zero, accumWeight_succ, accumWeight_zero]; rfl
      | succ m ih =>
        intro hm
        rw [accumWeight_succ, ih (Nat.lt_of_succ_lt hm), accumWeight_succ (i := m + 1),
          accumWeight_succ,
          show (⟨m + 1, hm⟩ : Fin (k + 1)) = (⟨m, Nat.lt_of_succ_lt_succ hm⟩ : Fin k).succ
            from rfl]
        simp only [σ', Fin.cons_succ]; rfl
    have ih := abel_sum_ennreal k σ' hσ' (fun i ↦ D i.succ) (fun j ↦ C j.succ) fun j ↦ hDC j.succ
    rw [Fin.sum_univ_succ, ← Fin.castSucc_zero, hDC 0, mul_add]; simp only [Fin.castSucc_zero]
    have h_eq : ENNReal.ofReal (σ 0) * D (0 : Fin (k + 1)).succ + ENNReal.ofReal (σ 0) * C 0 +
        ∑ i : Fin (k + 1), ENNReal.ofReal (σ i.succ) * D i.succ =
        ENNReal.ofReal (σ 0) * C 0 + ∑ i : Fin (k + 1), ENNReal.ofReal (σ' i) * D i.succ := by
      simp only [Fin.sum_univ_succ, σ', Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one,
        ENNReal.ofReal_add (hσ 0) (hσ 1), add_mul]
      change _ = ENNReal.ofReal (σ 0) * C 0 + ((ENNReal.ofReal (σ 0) * D 1 +
        ENNReal.ofReal (σ 1) * D 1) + ∑ m : Fin k, ENNReal.ofReal (σ m.succ.succ) * D m.succ.succ)
      ac_rfl
    rw [h_eq, ih, Fin.sum_univ_succ (f := fun j : Fin (k + 1) ↦
      ENNReal.ofReal (accumWeight σ j.1 (by omega)) * C j)]
    simp only [Fin.val_zero, accumWeight_zero, Fin.val_succ, haccum]
    rw [show (Fin.last k).succ = Fin.last (k + 1) from rfl]; ac_rfl

/-- **Conditional telescoping identity for hierarchical KL divergence**: for nonnegative weights
`σ i ≥ 0` and standard Borel nonempty level spaces, `D_{(σ, T)}(P ‖ Q)` decomposes into
`\sum_{i=0}^{d-2} \bar{σ}_i D(P_{X^{(i)}|X^{(i+1)}} ‖ Q_{X^{(i)}|X^{(i+1)}} | P_{X^{(i+1)}})`
plus `\bar{σ}_{d-1} D(P_{X^{(d-1)}} ‖ Q_{X^{(d-1)}})`. -/
theorem hierKLDiv_eq_sum_condKLDivMap {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    {σ : Fin d → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    (P Q : Measure (H.space ⟨0, NeZero.pos d⟩)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    hierKLDiv H σ P Q =
      (∑ j : Fin (d - 1),
        ENNReal.ofReal (accumWeight σ j.1 (by omega)) *
          condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _)) +
        ENNReal.ofReal (accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) *
          InformationTheory.klDiv (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
            (H.levelLaw Q (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel (NeZero.pos d)).symm⟩
  simp only [Nat.add_sub_cancel]; rw [hierKLDiv_def]
  refine abel_sum_ennreal k σ hσ
    (fun i ↦ InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2))
    (fun j ↦ condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _)) ?_
  intro j
  have hchain := chain_rule_klDivMap (H.measurable_map j.1 (by omega))
    (H.levelLaw P j.1 j.castSucc.2) (H.levelLaw Q j.1 j.castSucc.2)
  simpa only [Fin.val_castSucc, Fin.val_succ, HierarchicalSystem.levelLaw_succ] using hchain

/-- Real-valued conditional telescoping identity for hierarchical KL divergence when
`hierKLDiv H σ P Q ≠ ⊤`. -/
theorem hierKLDivReal_eq_sum_condKLDivMap {d : ℕ} [NeZero d] (H : HierarchicalSystem d)
    {σ : Fin d → ℝ} (hσ : ∀ i, 0 < σ i)
    [∀ i : Fin d, StandardBorelSpace (H.space i)] [∀ i : Fin d, Nonempty (H.space i)]
    {P Q : Measure (H.space ⟨0, NeZero.pos d⟩)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hfin : hierKLDiv H σ P Q ≠ ⊤) :
    hierKLDivReal H σ P Q =
      (∑ j : Fin (d - 1),
        accumWeight σ j.1 (by omega) *
          condKLDivMapReal (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _)) +
        accumWeight σ (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one) *
          klDivReal (H.levelLaw P (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one))
            (H.levelLaw Q (d - 1) (Nat.sub_lt (NeZero.pos d) zero_lt_one)) := by
  have hσ_nn : ∀ i, 0 ≤ σ i := fun i ↦ (hσ i).le
  have hlev_fin : ∀ i : Fin d,
      InformationTheory.klDiv (H.levelLaw P i.1 i.2) (H.levelLaw Q i.1 i.2) ≠ ⊤ :=
    (hierKLDiv_ne_top_iff H hσ P Q).mp hfin
  have hcond_fin : ∀ j : Fin (d - 1),
      condKLDivMap (H.map j.1 (by omega)) (H.levelLaw P j.1 _) (H.levelLaw Q j.1 _) ≠ ⊤ :=
    fun j ↦ condKLDivMap_ne_top_of_klDiv_ne_top (H.measurable_map j.1 (by omega))
      (hlev_fin ⟨j.1, by omega⟩)
  rw [hierKLDivReal_def, hierKLDiv_eq_sum_condKLDivMap H hσ_nn P Q,
    ENNReal.toReal_add
      (ENNReal.sum_ne_top.mpr fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcond_fin j))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (hlev_fin ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩)),
    ENNReal.toReal_sum fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hcond_fin j),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (accumWeight_nonneg hσ_nn _ _), klDivReal_def]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (accumWeight_nonneg hσ_nn _ _),
    condKLDivMapReal_def]

/-- Intended-domain 2-level binary decimation system `(Bool × Bool) → Bool` instantiating
`HierarchicalSystem 2`. -/
@[reducible]
def twoLevelBoolDecimation : HierarchicalSystem 2 where
  space | ⟨0, _⟩ => Bool × Bool | ⟨_ + 1, _⟩ => Bool
  instMeasurableSpace
    | ⟨0, _⟩ => inferInstanceAs (MeasurableSpace (Bool × Bool))
    | ⟨_ + 1, _⟩ => inferInstanceAs (MeasurableSpace Bool)
  refMeasure
    | ⟨0, _⟩ => (Measure.count : Measure (Bool × Bool))
    | ⟨_ + 1, _⟩ => (Measure.count : Measure Bool)
  instSigmaFinite
    | ⟨0, _⟩ => inferInstanceAs (SigmaFinite (Measure.count : Measure (Bool × Bool)))
    | ⟨_ + 1, _⟩ => inferInstanceAs (SigmaFinite (Measure.count : Measure Bool))
  map | 0, _, x => x.1
  measurable_map | 0, _ => measurable_fst

/-- Non-vacuity check: the uniform distribution on `Bool × Bool` has finite hierarchical entropy
and strictly positive hierarchical entropy under unit weights in `twoLevelBoolDecimation`. -/
theorem twoLevelBoolDecimation_uniform_nonvacuous :
    let P₀ : Measure (Bool × Bool) := (PMF.uniformFintype (Bool × Bool)).toMeasure
    IsProbabilityMeasure P₀ ∧
      HasFiniteHierEntropy twoLevelBoolDecimation P₀ ∧
      0 < hierEntropyReal twoLevelBoolDecimation (fun _ ↦ 1) P₀ := by
  intro P₀
  have hprob : IsProbabilityMeasure P₀ := PMF.toMeasure.isProbabilityMeasure _
  have hfin : HasFiniteHierEntropy twoLevelBoolDecimation P₀ := fun i ↦ by
    fin_cases i
    · exact hasFiniteEntropy_count_of_fintype P₀
    · exact hasFiniteEntropy_count_of_fintype (P₀.map Prod.fst)
  refine ⟨hprob, hfin, ?_⟩
  rw [hierEntropyReal_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, one_mul, HierarchicalSystem.levelLaw_zero,
    HierarchicalSystem.levelLaw_succ]
  have h0 : entropyReal Measure.count P₀ = Real.log 4 := by
    rw [entropyReal_count_eq_shannonEntropyReal, InformationTheory.shannonEntropyReal_toMeasure,
      (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff _).mpr rfl]; norm_num
  have h1_nonneg : 0 ≤ entropyReal Measure.count (P₀.map Prod.fst) := by
    rw [entropyReal_count_eq_shannonEntropyReal]
    exact InformationTheory.shannonEntropyReal_nonneg _
  rw [h0]; linarith [h1_nonneg, Real.log_pos (by norm_num : (1 : ℝ) < 4)]

end ConcavityAndHierarchy

end Papers.arxiv_2509_01424

end
