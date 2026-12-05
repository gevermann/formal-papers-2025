module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katariina Paturi, "Reversibility, balance
   and expansivity of non-uniform cellular automata", arXiv:2507.06896,
   https://arxiv.org/abs/2507.06896. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_06896.Defs
import Papers.arxiv_2507_06896.ExpansivityMeasure
import Papers.arxiv_2507_06896.ExpansivityInvariance
import Mathlib.Dynamics.Ergodic.Conservative
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Poincaré Recurrence for Bijective 1D NUCA

This module formalizes Lemma 4 (`Papers.arxiv_2507_06896.dense_isTemporallyRecurrent` and
`Papers.arxiv_2507_06896.poincare`) of Section 6 ("Expansivity") of
`samplepaper.tex` (`arXiv:2507.06896`) strictly under standard
Lean axioms.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 6,
Lemma 4).
-/

public section

namespace Papers.arxiv_2507_06896

open MeasureTheory Topology
open scoped ENNReal

private lemma isProbabilityMeasure_uniformConfigMeasure (S : Type*) [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] :
    IsProbabilityMeasure (uniformConfigMeasure S) := by
  refine ⟨?_⟩
  have hc₀ : ℤ → S := fun _ ↦ Classical.arbitrary S
  have huniv : (Set.univ : Set (ℤ → S)) = cylinder hc₀ ∅ := by
    ext e
    simp [mem_cylinder_iff]
  rw [huniv, uniformConfigMeasure_cylinder]
  simp

private lemma exists_cylinder_subset_of_isOpen {S : Type*} [TopologicalSpace S]
    {U : Set (ℤ → S)} (hU : IsOpen U) {c : ℤ → S} (hc : c ∈ U) :
    ∃ D : Finset ℤ, cylinder c D ⊆ U := by
  obtain ⟨D, t, ht, hsub⟩ := (isOpen_pi_iff.mp hU) c hc
  refine ⟨D, fun e he ↦ hsub fun i hi ↦ ?_⟩
  rw [he i (Finset.mem_coe.mp hi)]
  exact (ht i hi).2

/-- For any bijective 1D NUCA over a finite discrete alphabet and finite rule set, the set of
temporally recurrent configurations is dense in `ℤ → S`. -/
theorem dense_isTemporallyRecurrent {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hbij : Function.Bijective (globalTransition θ)) :
    Dense {c : ℤ → S | IsTemporallyRecurrent θ c} := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [dense_iff_inter_open]
  intro U hU ⟨c₀, hc₀⟩
  have _ : Nonempty S := ⟨c₀ 0⟩
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : BorelSpace S := ⟨(borel_eq_top_of_countable (α := S)).symm⟩
  have _ : SecondCountableTopology S := Finite.toSecondCountableTopology
  let μ := uniformConfigMeasure S
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformConfigMeasure S
  have hmp : MeasurePreserving (globalTransition θ) μ μ := by
    rw [← isMeasureInvariant_def]
    exact measurePreserving_uniformConfigMeasure ℛ θ hθ hbij
  have hcons : Conservative (globalTransition θ) μ := hmp.conservative
  have hae : ∀ᵐ c ∂μ, ∀ s ∈ 𝓝 c, ∃ᶠ n in Filter.atTop, (globalTransition θ)^[n] c ∈ s :=
    hcons.ae_frequently_mem_of_mem_nhds
  obtain ⟨D₀, hD₀U⟩ := exists_cylinder_subset_of_isOpen hU hc₀
  have hcyl_ne : μ (cylinder c₀ D₀) ≠ 0 := by
    rw [uniformConfigMeasure_cylinder]
    refine pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hU_ne : μ U ≠ 0 := by
    intro h0
    apply hcyl_ne
    exact le_antisymm (le_trans (measure_mono hD₀U) h0.le) bot_le
  have hex : ∃ c ∈ U, ∀ s ∈ 𝓝 c, ∃ᶠ n in Filter.atTop, (globalTransition θ)^[n] c ∈ s := by
    by_contra! hall
    have hsub : U ⊆ {c : ℤ → S | ¬ ∀ s ∈ 𝓝 c,
        ∃ᶠ n in Filter.atTop, (globalTransition θ)^[n] c ∈ s} := by
      intro c hc h
      obtain ⟨s, hs, hfreq⟩ := hall c hc
      exact ((h s hs).and_eventually hfreq).exists.elim fun _ hn ↦ hn.2 hn.1
    have h0 : μ U = 0 := le_antisymm (le_trans (measure_mono hsub) (ae_iff.mp hae).le) bot_le
    exact hU_ne h0
  obtain ⟨c, hcU, hrec⟩ := hex
  refine ⟨c, hcU, fun D ↦ ?_⟩
  obtain ⟨n, hn, hpos⟩ :=
    ((hrec (cylinder c D) (cylinder_mem_nhds c D)).and_eventually
      (Filter.eventually_gt_atTop 0)).exists
  exact ⟨n, hpos, hn⟩

/-- **Poincaré recurrence lemma**: For any bijective 1D NUCA over a finite discrete alphabet and
finite rule set, every cylinder `Cyl(c₀, D)` contains a temporally recurrent configuration. -/
theorem poincare {S : Type*} [Finite S]
    [TopologicalSpace S] [DiscreteTopology S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hbij : Function.Bijective (globalTransition θ))
    (c₀ : ℤ → S) (D : Finset ℤ) :
    ∃ c ∈ cylinder c₀ D, IsTemporallyRecurrent θ c :=
  (dense_isTemporallyRecurrent ℛ θ hθ hbij).inter_open_nonempty
    (cylinder c₀ D) (isOpen_cylinder c₀ D) ⟨c₀, self_mem_cylinder c₀ D⟩

end Papers.arxiv_2507_06896
