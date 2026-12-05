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
public import Papers.arxiv_2507_06896.ExpansivityMeasure
import Papers.arxiv_2507_06896.Balance
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Uniform Measure Invariance for Bijective 1D NUCA

This module formalizes Lemma 3 (`measurePreserving_uniformConfigMeasure`) of Section 6
("Expansivity") of `samplepaper.tex` (`arXiv:2507.06896`)
strictly under standard Lean axioms.

## Source correspondence

Corresponds to `samplepaper.tex` (`arXiv:2507.06896`, Section 6,
Lemma 3).
-/

public section

namespace Papers.arxiv_2507_06896

open MeasureTheory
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

private lemma measurable_globalTransition {S : Type*} [Finite S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (θ : ℤ → GradedLocalRule S) :
    Measurable (globalTransition θ) := by
  refine measurable_pi_iff.mpr fun x ↦ ?_
  have hrule : Measurable (θ x).rule := fun s _ ↦ ((θ x).rule ⁻¹' s).toFinite.measurableSet
  exact hrule.comp (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _)

private def patSet {S : Type*} (K : Finset ℤ) (p : K → S) : Set (ℤ → S) :=
  {c : ℤ → S | ∀ x : K, c x.1 = p x}

private lemma mem_patSet_iff {S : Type*} {K : Finset ℤ} {p : K → S} {c : ℤ → S} :
    c ∈ patSet K p ↔ ∀ x : K, c x.1 = p x := Iff.rfl

private lemma patSet_eq_cylinder_of_nonempty {S : Type*} [Nonempty S]
    (K : Finset ℤ) (p : K → S) :
    ∃ c₀ : ℤ → S, patSet K p = cylinder c₀ K := by
  classical
  refine ⟨fun z ↦ if h : z ∈ K then p ⟨z, h⟩ else Classical.arbitrary S, ?_⟩
  ext c
  simp only [mem_patSet_iff, mem_cylinder_iff, Subtype.forall]
  refine forall₂_congr fun z hz ↦ ?_
  rw [dite_eq_left hz]

private lemma patSet_eq_projCylinder {S : Type*} (K : Finset ℤ) (p : K → S) :
    patSet K p = MeasureTheory.cylinder (α := fun _ : ℤ ↦ S) K {p} := by
  ext c
  constructor
  · intro hc
    exact funext fun x ↦ hc x
  · intro hc x
    exact congrFun hc x

private lemma measurableSet_patSet {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (K : Finset ℤ) (p : K → S) :
    MeasurableSet (patSet K p) := by
  rw [patSet_eq_projCylinder, MeasureTheory.cylinder]
  exact (measurableSet_singleton p).preimage K.measurable_restrict

private lemma patSet_pairwiseDisjoint {S : Type*} (K : Finset ℤ) :
    Set.PairwiseDisjoint (Set.univ : Set (K → S)) (patSet K) := by
  intro p₁ _ p₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro c hc₁ hc₂
  apply hne
  funext x
  exact (hc₁ x).symm.trans (hc₂ x)

private lemma uniformConfigMeasure_patSet {S : Type*} [Fintype S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (K : Finset ℤ) (p : K → S) :
    uniformConfigMeasure S (patSet K p) = (Fintype.card S : ℝ≥0∞)⁻¹ ^ K.card := by
  obtain ⟨c₀, hc₀⟩ := patSet_eq_cylinder_of_nonempty K p
  rw [hc₀, uniformConfigMeasure_cylinder]

/-! ### Lemma 3: Measure invariance of bijective NUCA under the uniform measure -/

/-- Every bijective 1D NUCA over a finite alphabet and finite rule set preserves the uniform
probability measure `uniformConfigMeasure S`. -/
theorem measurePreserving_uniformConfigMeasure {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (ℛ : RuleSet S) (θ : ℤ → GradedLocalRule S) (hθ : ∀ x : ℤ, θ x ∈ ℛ)
    (hbij : Function.Bijective (globalTransition θ)) :
    IsMeasureInvariant θ (uniformConfigMeasure S) := by
  classical
  have hmeas : Measurable (globalTransition θ) := measurable_globalTransition θ
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have _ : IsEmpty S := hEmpty
    have hzero : uniformConfigMeasure S = 0 := uniformConfigMeasure_eq_zero_of_isEmpty S
    exact ⟨hmeas, by rw [hzero, Measure.map_zero]⟩
  · have _ : Nonempty S := hNonempty
    let μ := uniformConfigMeasure S
    have _ : IsProbabilityMeasure μ := isProbabilityMeasure_uniformConfigMeasure S
    let P : ∀ J : Finset ℤ, Measure (∀ _ : J, S) := fun J ↦ μ.map J.restrict
    have _ : ∀ J : Finset ℤ, IsFiniteMeasure (P J) := fun J ↦
      Measure.isFiniteMeasure_map μ J.restrict
    have hμ_lim : IsProjectiveLimit (α := fun _ : ℤ ↦ S) μ P := fun _ ↦ rfl
    have hmap_lim : IsProjectiveLimit (α := fun _ : ℤ ↦ S) (μ.map (globalTransition θ)) P := by
      intro D
      rw [Measure.ext_iff_singleton]
      intro p
      have hm1 : Measurable (D.restrict : (ℤ → S) → D → S) := D.measurable_restrict
      have hs : MeasurableSet ({p} : Set (D → S)) := measurableSet_singleton p
      rw [Measure.map_apply hm1 hs, Measure.map_apply hmeas (hs.preimage hm1),
        Measure.map_apply hm1 hs, ← MeasureTheory.cylinder, ← patSet_eq_projCylinder]
      let E : Finset ℤ := domainNeighborhood θ D
      have hDE_card : D.card ≤ E.card := Finset.card_le_card (subset_domainNeighborhood θ D)
      let Q : Finset (E → S) := Finset.univ.filter (fun q ↦ localTransition θ D q = p)
      have hpre_eq : (globalTransition θ) ⁻¹' patSet D p = ⋃ q ∈ Q, patSet E q := by
        ext c
        simp only [Set.mem_preimage, mem_patSet_iff, Set.mem_iUnion, Q, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro hc
          refine ⟨fun y : E ↦ c y.1, ?_, fun _ ↦ rfl⟩
          rw [localTransition_restrict θ D c]
          funext x
          exact hc x
        · rintro ⟨q, rfl, hcq⟩ x
          have hres : (fun y : E ↦ c y.1) = q := funext hcq
          have hl := congrFun (localTransition_restrict θ D c) x
          rw [hres] at hl
          exact hl.symm
      rw [hpre_eq, measure_biUnion_finset (fun q₁ _ q₂ _ hne ↦ patSet_pairwiseDisjoint E
          (Set.mem_univ q₁) (Set.mem_univ q₂) hne) (fun q _ ↦ measurableSet_patSet E q)]
      have hQ_card : Q.card = Fintype.card S ^ (E.card - D.card) := by
        have hbal := bij_bal ℛ θ hθ hbij D p
        have hnat : Nat.card {q : E → S // localTransition θ D q = p} = Q.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        exact hnat.symm.trans hbal
      have hconst : ∑ _q ∈ Q, μ (patSet E _q) = (Q.card : ℝ≥0∞) *
          (Fintype.card S : ℝ≥0∞)⁻¹ ^ E.card := by
        calc ∑ _q ∈ Q, μ (patSet E _q)
            = ∑ _q ∈ Q, (Fintype.card S : ℝ≥0∞)⁻¹ ^ E.card :=
              Finset.sum_congr rfl fun q _ ↦ uniformConfigMeasure_patSet E q
          _ = (Q.card : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹ ^ E.card := by
              rw [Finset.sum_const, nsmul_eq_mul]
      rw [hconst, hQ_card, Nat.cast_pow, uniformConfigMeasure_patSet D p]
      have hs0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hstop : (Fintype.card S : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hsplit : E.card = D.card + (E.card - D.card) := (Nat.add_sub_of_le hDE_card).symm
      calc (Fintype.card S : ℝ≥0∞) ^ (E.card - D.card) * (Fintype.card S : ℝ≥0∞)⁻¹ ^ E.card
          = (Fintype.card S : ℝ≥0∞) ^ (E.card - D.card) *
              ((Fintype.card S : ℝ≥0∞)⁻¹ ^ D.card *
                (Fintype.card S : ℝ≥0∞)⁻¹ ^ (E.card - D.card)) := by
            nth_rw 2 [hsplit]; rw [pow_add]
        _ = (Fintype.card S : ℝ≥0∞)⁻¹ ^ D.card *
              (((Fintype.card S : ℝ≥0∞) * (Fintype.card S : ℝ≥0∞)⁻¹) ^ (E.card - D.card)) := by
            rw [mul_pow]; ring
        _ = (Fintype.card S : ℝ≥0∞)⁻¹ ^ D.card := by
            rw [ENNReal.mul_inv_cancel hs0 hstop, one_pow, mul_one]
    exact ⟨hmeas, hmap_lim.unique hμ_lim⟩

end Papers.arxiv_2507_06896
