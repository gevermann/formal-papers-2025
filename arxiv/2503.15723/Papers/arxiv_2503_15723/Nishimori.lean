module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.Defs

import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Posterior Representations, MMSE Bounds, and Nishimori Identities (`arxiv-2503.15723`)

Explicit posterior laws, normalized MMSE upper bounds (`≤ 1`), and Nishimori identities
(`lem:Nishimori`, `real_appendix_iz.tex:11-15`) for both the planted subset model and the
planted subgraph model (`eq:def-mmse`, `non-sparse_iz.tex:376`).

## Main declarations

- `Papers.«arxiv-2503.15723».plantedSubsetJoint_real_singleton`
- `Papers.«arxiv-2503.15723».plantedSubsetMMSE_le_one`
- `Papers.«arxiv-2503.15723».subsetPosteriorNorm`, `subsetPosteriorMeanVec`
- `Papers.«arxiv-2503.15723».nishimori_plantedSubset`
- `Papers.«arxiv-2503.15723».map_graphEdgeEquiv_binomialRandom`
- `Papers.«arxiv-2503.15723».plantedSubgraphJoint_real_singleton`
- `Papers.«arxiv-2503.15723».isoCopiesSubgraphs`, `subgraphPosteriorCount`,
  `subgraphPosteriorMeanVec`
- `Papers.«arxiv-2503.15723».plantedSubgraphMMSE_le_one`
- `Papers.«arxiv-2503.15723».nishimori_euclidean`, `nishimori_plantedSubgraph`

## Source correspondence

- `real_appendix_iz.tex:11-15` (`lem:Nishimori`): `nishimori_euclidean`,
  `nishimori_plantedSubgraph`, `nishimori_plantedSubset`.
- `intro3_iz.tex:29-31` (`eq:def-mmse`): `plantedSubgraphMMSE_le_one`.
- `non-sparse_iz.tex:376`: `plantedSubsetMMSE_le_one`.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

private lemma measure_coe_finset_eq_sum_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (s : Finset α) :
    μ (s : Set α) = ∑ x ∈ s, μ {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.coe_insert, Set.insert_eq,
      measure_union (Set.disjoint_singleton_left.mpr hx) s.measurableSet,
      Finset.sum_insert hx, ih]

/-! ### 1. Planted Subset Posterior & Nishimori Identity -/

lemma bernoulliFinsetMeasure_real_union_eq {X : Type*} [Fintype X] [DecidableEq X]
    (p : unitInterval) (A₀ Y₀ : Finset X) :
    (bernoulliFinsetMeasure X p).real {B : Finset X | A₀ ∪ B = Y₀} =
      if A₀ ⊆ Y₀ then
        (p : ℝ) ^ (Y₀ \ A₀).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y₀.card)
      else 0 := by
  let _ : MeasurableSingletonClass (Finset X) := ⟨measurableSet_singleton_finset⟩
  by_cases hsub : A₀ ⊆ Y₀
  · simp only [hsub, ↓reduceIte]
    have hsum : (bernoulliFinsetMeasure X p).real {B : Finset X | A₀ ∪ B = Y₀} =
        ∑ B : Finset X, if A₀ ∪ B = Y₀ then BooleanFunction.pBiasedWeight (p : ℝ) B else 0 := by
      have hind : {B : Finset X | A₀ ∪ B = Y₀} =
          ((Finset.univ.filter (fun B ↦ A₀ ∪ B = Y₀) : Finset (Finset X)) : Set (Finset X)) := by
        ext B; simp
      rw [hind, measureReal_def,
        measure_coe_finset_eq_sum_singleton (bernoulliFinsetMeasure X p),
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)]
      simp_rw [← measureReal_def, bernoulliFinsetMeasure_real_singleton]
      rw [Finset.sum_filter]
    rw [hsum]
    have hsplit : ∀ B : Finset X,
        (if A₀ ∪ B = Y₀ then BooleanFunction.pBiasedWeight (p : ℝ) B else 0) =
          ∑ A₁ ∈ A₀.powerset,
            if B = A₁ ∪ (Y₀ \ A₀) then BooleanFunction.pBiasedWeight (p : ℝ) B else 0 := by
      intro B
      have huniq : ∀ A₁ ∈ A₀.powerset, ∀ A₂ ∈ A₀.powerset,
          A₁ ∪ (Y₀ \ A₀) = A₂ ∪ (Y₀ \ A₀) → A₁ = A₂ := by
        intro A₁ h1 A₂ h2 heq
        ext x
        have h1' := Finset.mem_powerset.mp h1
        have h2' := Finset.mem_powerset.mp h2
        by_cases hx : x ∈ A₀
        · have hx' : x ∉ Y₀ \ A₀ := fun h ↦ (Finset.mem_sdiff.mp h).2 hx
          simpa [hx'] using Finset.ext_iff.mp heq x
        · exact ⟨fun h ↦ absurd (h1' h) hx, fun h ↦ absurd (h2' h) hx⟩
      by_cases hB : A₀ ∪ B = Y₀
      · simp only [hB, ↓reduceIte]
        have hBmem : B ∩ A₀ ∈ A₀.powerset := Finset.mem_powerset.mpr Finset.inter_subset_right
        have hBeq : B = (B ∩ A₀) ∪ (Y₀ \ A₀) := by
          ext x
          have hBx := Finset.ext_iff.mp hB x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff] at hBx ⊢
          by_cases hxA : x ∈ A₀
          · simp [hxA]
          · simpa [hxA] using hBx
        rw [Finset.sum_eq_single (B ∩ A₀)]
        · simp [← hBeq]
        · intro A₁ h1 hne
          rw [ite_eq_right_iff.mpr]
          intro hEq
          exfalso
          exact hne (huniq (B ∩ A₀) hBmem A₁ h1 (hBeq.symm.trans hEq)).symm
        · intro hAbs; exact absurd hBmem hAbs
      · simp only [hB, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun A₁ h1 ↦ ?_
        rw [ite_eq_right_iff.mpr]
        intro hEq
        exfalso
        apply hB
        rw [hEq, ← Finset.union_assoc, Finset.union_eq_left.mpr (Finset.mem_powerset.mp h1),
          Finset.union_sdiff_of_subset hsub]
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    have hinner : ∀ A₁ ∈ A₀.powerset,
        (∑ B : Finset X, if B = A₁ ∪ (Y₀ \ A₀) then
            BooleanFunction.pBiasedWeight (p : ℝ) B else 0) =
          ((p : ℝ) ^ A₁.card * (1 - (p : ℝ)) ^ (A₀.card - A₁.card)) *
            ((p : ℝ) ^ (Y₀ \ A₀).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y₀.card)) := by
      intro A₁ h1
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h1sub : A₁ ⊆ A₀ := Finset.mem_powerset.mp h1
      have hdisj : Disjoint A₁ (Y₀ \ A₀) :=
        Finset.disjoint_left.mpr fun x hx hy ↦ (Finset.mem_sdiff.mp hy).2 (h1sub hx)
      have hcardU : (A₁ ∪ (Y₀ \ A₀)).card = A₁.card + (Y₀ \ A₀).card :=
        Finset.card_union_of_disjoint hdisj
      have hcardY : Y₀.card = A₀.card + (Y₀ \ A₀).card := by
        rw [Finset.card_sdiff_of_subset hsub]
        have := Finset.card_le_card hsub
        omega
      have hleA : A₁.card ≤ A₀.card := Finset.card_le_card h1sub
      have hleY : Y₀.card ≤ Fintype.card X := Finset.card_le_univ Y₀
      have hexp : Fintype.card X - (A₁.card + (Y₀ \ A₀).card) =
          (A₀.card - A₁.card) + (Fintype.card X - Y₀.card) := by omega
      rw [BooleanFunction.pBiasedWeight_def, hcardU, hexp, pow_add, pow_add]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    have hbin : ∑ A₁ ∈ A₀.powerset, (p : ℝ) ^ A₁.card * (1 - (p : ℝ)) ^ (A₀.card - A₁.card) =
        1 := by
      have h := Finset.prod_add (fun _ : X ↦ (p : ℝ)) (fun _ : X ↦ 1 - (p : ℝ)) A₀
      rw [show (∏ _x ∈ A₀, ((p : ℝ) + (1 - (p : ℝ)))) = 1 by simp] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun A₁ h1 ↦ ?_
      have h1sub : A₁ ⊆ A₀ := Finset.mem_powerset.mp h1
      rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset h1sub]
    rw [hbin, one_mul]
  · simp only [hsub, ↓reduceIte]
    have hempty : {B : Finset X | A₀ ∪ B = Y₀} = ∅ := by
      ext B; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hsub (h ▸ Finset.subset_union_left)
    simp [hempty]

@[simp]
lemma plantedSubsetJoint_real_singleton {X : Type*} [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) (p : unitInterval) (A₀ Y₀ : Finset X) :
    (plantedSubsetJoint X π p).real {(A₀, Y₀)} =
      if A₀ ⊆ Y₀ then
        π.real {A₀} * (p : ℝ) ^ (Y₀ \ A₀).card * (1 - (p : ℝ)) ^ (Fintype.card X - Y₀.card)
      else 0 := by
  classical
  have hm : MeasurableSet ({(A₀, Y₀)} : Set (Finset X × Finset X)) := by
    rw [show ({(A₀, Y₀)} : Set (Finset X × Finset X)) =
        ({A₀} : Set (Finset X)) ×ˢ ({Y₀} : Set (Finset X)) by ext ⟨a, b⟩; simp]
    exact (measurableSet_singleton_finset A₀).prod (measurableSet_singleton_finset Y₀)
  rw [plantedSubsetJoint_def, measureReal_def,
    Measure.map_apply (measurable_of_finite_finset_prod _) hm]
  have hpre : (fun ω : Finset X × Finset X ↦ (ω.1, ω.1 ∪ ω.2)) ⁻¹' {(A₀, Y₀)} =
      ({A₀} : Set (Finset X)) ×ˢ {B : Finset X | A₀ ∪ B = Y₀} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
  rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    bernoulliFinsetMeasure_real_union_eq]
  by_cases hsub : A₀ ⊆ Y₀ <;> simp [hsub, mul_assoc]

private lemma plantedSubsetJoint_memLp {X : Type*} [Fintype X] {k : ℕ} (hk : 0 < k)
    {π : Measure (Finset X)} [IsProbabilityMeasure π] (hunif : ∀ᵐ A ∂π, A.card = k)
    (p : unitInterval) :
    MemLp (fun ω : Finset X × Finset X ↦ indicatorVec X ω.1) 2 (plantedSubsetJoint X π p) := by
  classical
  have hstrong : StronglyMeasurable (fun ω : Finset X × Finset X ↦ indicatorVec X ω.1) :=
    StronglyMeasurable.of_discrete
  refine MemLp.of_bound hstrong.aestronglyMeasurable (Fintype.card X : ℝ)
    (ae_of_all (plantedSubsetJoint X π p) fun ω ↦ ?_)
  have hsq : ‖indicatorVec X ω.1‖ ^ 2 ≤ (Fintype.card X : ℝ) ^ 2 := by
    rw [norm_sq_indicatorVec]
    have hle : (ω.1.card : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ _
    have hge : (1 : ℝ) ≤ Fintype.card X := by
      exact_mod_cast (by
        by_cases hc : 0 < Fintype.card X
        · exact hc
        · exfalso
          obtain ⟨A, hA⟩ := hunif.exists
          have := Finset.card_le_univ A
          omega)
    nlinarith
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

private lemma plantedSubsetJoint_ae_card {X : Type*} [Fintype X] {k : ℕ}
    {π : Measure (Finset X)} (hunif : ∀ᵐ A ∂π, A.card = k) (p : unitInterval) :
    ∀ᵐ ω ∂(plantedSubsetJoint X π p), ω.1.card = k := by
  classical
  let _ : MeasurableSingletonClass (Finset X) := ⟨measurableSet_singleton_finset⟩
  have hcompl : {a : Finset X × Finset X | ¬ a.1.card = k} = {a | a.1.card = k}ᶜ := rfl
  rw [ae_iff, plantedSubsetJoint_def, hcompl,
    Measure.map_apply (measurable_of_finite_finset_prod _)
      (MeasurableSet.compl MeasurableSet.of_discrete)]
  have hpre : (fun ω : Finset X × Finset X ↦ (ω.1, ω.1 ∪ ω.2)) ⁻¹'
      {ω | ω.1.card = k}ᶜ = {ω : Finset X | ω.card = k}ᶜ ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod]
  have h0 : π {ω : Finset X | ω.card = k}ᶜ = 0 := ae_iff.mp hunif
  simp [h0]

lemma plantedSubsetMMSE_le_one (X : Type*) [Fintype X] {k : ℕ}
    {π : Measure (Finset X)} [IsProbabilityMeasure π]
    (hunif : ∀ᵐ A ∂π, A.card = k) (p : unitInterval) :
    plantedSubsetMMSE X k π p ≤ 1 := by
  classical
  by_cases hk : k = 0
  · subst hk; simp [plantedSubsetMMSE_def]
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    set μ := plantedSubsetJoint X π p
    have hmem : MemLp (fun ω : Finset X × Finset X ↦ indicatorVec X ω.1) 2 μ :=
      plantedSubsetJoint_memLp (Nat.pos_of_ne_zero hk) hunif p
    have hae_card : ∀ᵐ ω ∂μ, ω.1.card = k := plantedSubsetJoint_ae_card hunif p
    have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq
      (measurable_of_finite_finset_prod (Prod.snd : Finset X × Finset X → Finset X)).comap_le
      hmem
    have hnorm : ∫ ω, ‖indicatorVec X ω.1‖ ^ 2 ∂μ = k := by
      have hcongr : (fun ω : Finset X × Finset X ↦ ‖indicatorVec X ω.1‖ ^ 2) =ᵐ[μ]
          fun _ ↦ (k : ℝ) := by
        filter_upwards [hae_card] with ω hω
        rw [norm_sq_indicatorVec, hω]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [plantedSubsetMMSE_def]
    have hle : ∫ ω, ‖indicatorVec X ω.1 - μ[fun ω' ↦ indicatorVec X ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ ≤ k := by
      rw [hpyth, hnorm]
      linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
        ‖μ[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖]
    rw [one_div, inv_mul_le_one₀ hkpos]
    exact hle

/-- Posterior normalizer `Z_Y = ∑_{A ⊆ Y} π(A)` in the planted subset model. -/
noncomputable def subsetPosteriorNorm {X : Type*} [Fintype X] (π : Measure (Finset X))
    (Y : Finset X) : ℝ :=
  by classical exact ∑ A : Finset X with A ⊆ Y, π.real {A}

lemma subsetPosteriorNorm_def {X : Type*} [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) (Y : Finset X) :
    subsetPosteriorNorm π Y = ∑ A : Finset X with A ⊆ Y, π.real {A} := by
  unfold subsetPosteriorNorm
  congr 1
  ext A
  simp

/-- Posterior mean vector `E[1_A | Y]` in the planted subset model for a `k`-uniform prior. -/
noncomputable def subsetPosteriorMeanVec {X : Type*} [Fintype X] (π : Measure (Finset X))
    (Y : Finset X) : EuclideanSpace ℝ (Fin (Fintype.card X)) :=
  by classical exact
    (subsetPosteriorNorm π Y)⁻¹ • ∑ A : Finset X with A ⊆ Y, π.real {A} • indicatorVec X A

lemma subsetPosteriorMeanVec_def {X : Type*} [Fintype X] [DecidableEq X]
    (π : Measure (Finset X)) (Y : Finset X) :
    subsetPosteriorMeanVec π Y =
      (subsetPosteriorNorm π Y)⁻¹ • ∑ A : Finset X with A ⊆ Y, π.real {A} • indicatorVec X A := by
  unfold subsetPosteriorMeanVec
  congr 2
  ext A
  simp

lemma plantedSubsetJoint_condExp_ae_eq {X : Type*} [Fintype X] (k : ℕ)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (hunif : ∀ᵐ A ∂π, A.card = k)
    (p : unitInterval) :
    (fun ω : Finset X × Finset X ↦ subsetPosteriorMeanVec π ω.2) =ᵐ[plantedSubsetJoint X π p]
      (plantedSubsetJoint X π p)[fun ω' ↦ indicatorVec X ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  classical
  let _ : MeasurableSingletonClass (Finset X) := ⟨measurableSet_singleton_finset⟩
  have hmY : Measurable (Prod.snd : Finset X × Finset X → Finset X) :=
    measurable_of_finite_finset_prod _
  let _ : SigmaFinite ((plantedSubsetJoint X π p).trim hmY.comap_le) := inferInstance
  refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hmY
    Integrable.of_finite Integrable.of_finite ?_ fun Y₀ ↦ ?_
  · have hs : StronglyMeasurable (subsetPosteriorMeanVec π) := StronglyMeasurable.of_discrete
    exact (hs.comp_measurable (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap Prod.snd inferInstance] Prod.snd)).aestronglyMeasurable
  · let c : ℝ := (p : ℝ) ^ (Y₀.card - k) * (1 - (p : ℝ)) ^ (Fintype.card X - Y₀.card)
    have hmass : ∀ A₀ : Finset X, (plantedSubsetJoint X π p).real {(A₀, Y₀)} =
        if A₀ ⊆ Y₀ then π.real {A₀} * c else 0 := by
      intro A₀
      rw [plantedSubsetJoint_real_singleton]
      by_cases hsub : A₀ ⊆ Y₀
      · simp only [hsub, ↓reduceIte]
        by_cases hpi : π.real {A₀} = 0
        · simp [hpi]
        · have hcard : A₀.card = k := by
            by_contra hne
            have hnull : π {A₀} = 0 := measure_mono_null
              (fun A (hA : A ∈ ({A₀} : Set _)) ↦ by rw [Set.mem_singleton_iff.mp hA]; exact hne)
              (ae_iff.mp hunif)
            exact hpi (by simp [measureReal_def, hnull])
          rw [Finset.card_sdiff_of_subset hsub, hcard, mul_assoc]
      · simp [hsub]
    have hfib : ∀ (g : Finset X × Finset X → EuclideanSpace ℝ (Fin (Fintype.card X))),
        ∫ ω in Prod.snd ⁻¹' {Y₀}, g ω ∂(plantedSubsetJoint X π p) =
          ∑ A₀ : Finset X with A₀ ⊆ Y₀, (π.real {A₀} * c) • g (A₀, Y₀) := by
      intro g
      rw [← integral_indicator ((measurableSet_singleton Y₀).preimage hmY),
        integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      have hterm : ∀ A₀ : Finset X,
          (∑ B₀ : Finset X, (plantedSubsetJoint X π p).real {(A₀, B₀)} •
            (Prod.snd ⁻¹' ({Y₀} : Set (Finset X))).indicator g (A₀, B₀)) =
            (plantedSubsetJoint X π p).real {(A₀, Y₀)} • g (A₀, Y₀) := fun A₀ ↦ by
        rw [Finset.sum_eq_single Y₀]
        · simp
        · intro B₀ _ hne
          simp [Set.indicator_of_notMem (show (A₀, B₀) ∉ Prod.snd ⁻¹' ({Y₀} : Set (Finset X)) from
            fun h ↦ hne (Set.mem_singleton_iff.mp h))]
        · intro hAbs; exact absurd (Finset.mem_univ Y₀) hAbs
      simp_rw [hterm, hmass]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
      split_ifs <;> simp
    rw [hfib, hfib]
    simp only [subsetPosteriorMeanVec_def, ← Finset.sum_smul]
    by_cases hnorm : subsetPosteriorNorm π Y₀ = 0
    · have hzero : ∀ A₀, A₀ ⊆ Y₀ → π.real {A₀} = 0 := fun A₀ hA₀ ↦ by
        have hsum0 : ∑ A : Finset X with A ⊆ Y₀, π.real {A} = 0 := by
          simpa [subsetPosteriorNorm_def] using hnorm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hsum0 A₀
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA₀⟩)
      have hL : (∑ A₀ : Finset X with A₀ ⊆ Y₀, π.real {A₀} * c) = 0 :=
        Finset.sum_eq_zero fun A₀ hA₀ ↦ by simp [hzero A₀ (Finset.mem_filter.mp hA₀).2]
      have hR : (∑ A₀ : Finset X with A₀ ⊆ Y₀, (π.real {A₀} * c) • indicatorVec X A₀) = 0 :=
        Finset.sum_eq_zero fun A₀ hA₀ ↦ by simp [hzero A₀ (Finset.mem_filter.mp hA₀).2]
      rw [hL, hR, zero_smul]
    · have hsum_eq : ∑ A₀ : Finset X with A₀ ⊆ Y₀, π.real {A₀} * c =
          subsetPosteriorNorm π Y₀ * c := by
        rw [← Finset.sum_mul, subsetPosteriorNorm_def]
      rw [hsum_eq, smul_smul, show subsetPosteriorNorm π Y₀ * c * (subsetPosteriorNorm π Y₀)⁻¹ = c
          from by field_simp [hnorm], Finset.smul_sum]
      refine Finset.sum_congr rfl fun A₀ _ ↦ ?_
      rw [smul_smul, mul_comm c (π.real {A₀})]

/-- Nishimori identity for the planted subset model (`non-sparse_iz.tex:376`, `lem:Nishimori`):
for any `k`-uniform prior (`k > 0`),
`MMSE_N(p, π) = 1 - (1 / k) E[ Z_Y⁻¹ ∑_{A' ⊆ Y} π(A') |A ∩ A'| ]`. -/
theorem nishimori_plantedSubset {X : Type*} [Fintype X] [DecidableEq X] {k : ℕ} (hk : 0 < k)
    (π : Measure (Finset X)) [IsProbabilityMeasure π] (hunif : ∀ᵐ A ∂π, A.card = k)
    (p : unitInterval) :
    plantedSubsetMMSE X k π p =
      1 - (1 / (k : ℝ)) * ∫ ω,
        (subsetPosteriorNorm π ω.2)⁻¹ *
          ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ)
        ∂(plantedSubsetJoint X π p) := by
  classical
  set μ := plantedSubsetJoint X π p
  have hmY : Measurable (Prod.snd : Finset X × Finset X → Finset X) :=
    measurable_of_finite_finset_prod _
  have hmem : MemLp (fun ω : Finset X × Finset X ↦ indicatorVec X ω.1) 2 μ :=
    plantedSubsetJoint_memLp hk hunif p
  have hae_card : ∀ᵐ ω ∂μ, ω.1.card = k := plantedSubsetJoint_ae_card hunif p
  have hnorm : ∫ ω, ‖indicatorVec X ω.1‖ ^ 2 ∂μ = k := by
    have hcongr : (fun ω : Finset X × Finset X ↦ ‖indicatorVec X ω.1‖ ^ 2) =ᵐ[μ]
        fun _ ↦ (k : ℝ) := by
      filter_upwards [hae_card] with ω hω
      rw [norm_sq_indicatorVec, hω]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq hmY.comap_le hmem
  have hnish := ProbabilityTheory.integral_inner_condExp_self_eq_norm_sq hmY.comap_le hmem
  have hcond := plantedSubsetJoint_condExp_ae_eq k π hunif p
  have hint_eq : ∫ ω, inner ℝ (indicatorVec X ω.1)
      (μ[fun ω' ↦ indicatorVec X ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω) ∂μ =
      ∫ ω, (subsetPosteriorNorm π ω.2)⁻¹ *
        ∑ A' : Finset X with A' ⊆ ω.2, π.real {A'} * ((ω.1 ∩ A').card : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [← hω, subsetPosteriorMeanVec_def, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun A' _ ↦ ?_
    rw [inner_smul_right, inner_indicatorVec]
  rw [plantedSubsetMMSE_def, hpyth, ← hnish, hnorm, hint_eq]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  ring_nf
  simp [hk0]

/-! ### 2. Planted Subgraph Posterior & Nishimori Identities -/

private lemma uniformOn_isoCopies_apply {n : ℕ} (H : SimpleGraph (Fin n))
    (A : Set (SimpleGraph (Fin n))) :
    uniformOn (isoCopies H) A =
      ((isoCopies H ∩ A).ncard : ℝ≥0∞) / ((isoCopies H).ncard : ℝ≥0∞) := by
  classical
  have hfinS : (isoCopies H).Finite := Set.toFinite _
  have hfinA : A.Finite := Set.toFinite A
  have hfinSA : (isoCopies H ∩ A).Finite := hfinS.inter_of_left A
  have hinter : #(hfinS.toFinset ∩ hfinA.toFinset) = (isoCopies H ∩ A).ncard := by
    have htf : hfinS.toFinset ∩ hfinA.toFinset = hfinSA.toFinset :=
      (Set.Finite.toFinset_inter hfinS hfinA (h := hfinSA)).symm
    rw [htf, ← Set.ncard_eq_toFinset_card _ hfinSA]
  have hcardS : #hfinS.toFinset = (isoCopies H).ncard :=
    (Set.ncard_eq_toFinset_card _ hfinS).symm
  conv_lhs => rw [← Set.Finite.coe_toFinset hfinS, ← Set.Finite.coe_toFinset hfinA]
  rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcardS]

/-- Pushing forward `G(V, p)` along `graphEdgeEquiv V` gives `bernoulliFinsetMeasure`. -/
lemma map_graphEdgeEquiv_binomialRandom (V : Type*) [Fintype V] [DecidableEq V] (p : unitInterval) :
    (G(V, p)).map (graphEdgeEquiv V) = bernoulliFinsetMeasure (BooleanFunction.GraphEdge V) p := by
  classical
  let _ : MeasurableSingletonClass (Finset (BooleanFunction.GraphEdge V)) :=
    ⟨measurableSet_singleton_finset⟩
  ext S _
  have hfin : S.Finite := Set.toFinite S
  rw [← hfin.coe_toFinset, measure_coe_finset_eq_sum_singleton,
    measure_coe_finset_eq_sum_singleton]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton_finset A)]
  have hpre : (graphEdgeEquiv V) ⁻¹' {A} = {(graphEdgeEquiv V).symm A} := by
    ext G; simp [Equiv.eq_symm_apply]
  have hcardE : Fintype.card (BooleanFunction.GraphEdge V) = (Nat.card V).choose 2 := by
    rw [Nat.card_eq_fintype_card]; exact Sym2.card_subtype_not_diag
  have hcardG : ((graphEdgeEquiv V).symm A).edgeSet.ncard = A.card := by
    rw [← card_graphEdgeFinset, ← graphEdgeEquiv_apply, Equiv.apply_symm_apply]
  rw [hpre, SimpleGraph.binomialRandom_singleton, bernoulliFinsetMeasure_singleton,
    BooleanFunction.pBiasedWeight_def, hcardE, hcardG, ENNReal.ofReal_mul (pow_nonneg p.2.1 _),
    ENNReal.ofReal_pow p.2.1, ENNReal.ofReal_pow (sub_nonneg.mpr p.2.2),
    ENNReal.ofReal_eq_coe_nnreal p.2.1, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]
  rfl

@[simp]
lemma plantedSubgraphJoint_real_singleton (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval)
    (H' G₀ : SimpleGraph (Fin n)) [Decidable (H' ∈ isoCopies H ∧ H' ≤ G₀)] :
    (plantedSubgraphJoint n H p).real {(H', G₀)} =
      if H' ∈ isoCopies H ∧ H' ≤ G₀ then
        ((isoCopies H).ncard : ℝ)⁻¹ * (p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
          (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)
      else 0 := by
  classical
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  rw [plantedSubgraphJoint_def, measureReal_def,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have hpre : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ (ω.1, ω.1 ⊔ ω.2)) ⁻¹'
      {(H', G₀)} =
      ({H'} : Set (SimpleGraph (Fin n))) ×ˢ {B : SimpleGraph (Fin n) | H' ⊔ B = G₀} := by
    ext ⟨a, b⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩, fun ⟨rfl, h⟩ ↦ ⟨rfl, h⟩⟩
  rw [hpre, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  have hunif : (uniformOn (isoCopies H)).real {H'} =
      if H' ∈ isoCopies H then ((isoCopies H).ncard : ℝ)⁻¹ else 0 := by
    rw [measureReal_def, uniformOn_isoCopies_apply]
    by_cases hH' : H' ∈ isoCopies H
    · have hinter : isoCopies H ∩ {H'} = {H'} := by ext G; simp [hH']
      rw [hinter, Set.ncard_singleton, Nat.cast_one, ENNReal.toReal_div, ENNReal.toReal_one,
        ENNReal.toReal_natCast, one_div]
      simp [hH']
    · have hinter : isoCopies H ∩ {H'} = ∅ := by ext G; simp [hH']
      rw [hinter, Set.ncard_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]
      simp [hH']
  have hnoise : (G(Fin n, p)).real {B : SimpleGraph (Fin n) | H' ⊔ B = G₀} =
      if H' ≤ G₀ then
        (p : ℝ) ^ (G₀.edgeSet.ncard - H'.edgeSet.ncard) *
          (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)
      else 0 := by
    let e := graphEdgeEquiv (Fin n)
    let _ : MeasurableSingletonClass (Finset (BooleanFunction.GraphEdge (Fin n))) :=
      ⟨measurableSet_singleton_finset⟩
    have hpreB : {B : SimpleGraph (Fin n) | H' ⊔ B = G₀} =
        e ⁻¹' {A : Finset (BooleanFunction.GraphEdge (Fin n)) | e H' ∪ A = e G₀} := by
      ext B
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      dsimp only [e]
      rw [← (graphEdgeEquiv (Fin n)).injective.eq_iff, graphEdgeEquiv_apply,
        graphEdgeEquiv_apply, graphEdgeEquiv_apply, graphEdgeFinset_sup]
      rfl
    rw [hpreB, measureReal_def,
      ← Measure.map_apply (measurable_of_countable _)
        (measurableSet_of_finite_finset _),
      map_graphEdgeEquiv_binomialRandom, ← measureReal_def,
      bernoulliFinsetMeasure_real_union_eq]
    have hle : e H' ⊆ e G₀ ↔ H' ≤ G₀ := by simp [e, graphEdgeEquiv_apply]
    by_cases hHG : H' ≤ G₀
    · have hsub : e H' ⊆ e G₀ := hle.mpr hHG
      have hcardSdiff : (e G₀ \ e H').card = G₀.edgeSet.ncard - H'.edgeSet.ncard := by
        dsimp only [e]
        rw [Finset.card_sdiff_of_subset hsub, graphEdgeEquiv_apply, graphEdgeEquiv_apply,
          card_graphEdgeFinset, card_graphEdgeFinset]
      have hcardX : Fintype.card (BooleanFunction.GraphEdge (Fin n)) - (e G₀).card =
          n.choose 2 - G₀.edgeSet.ncard := by
        dsimp only [e]
        rw [Sym2.card_subtype_not_diag, Fintype.card_fin, graphEdgeEquiv_apply,
          card_graphEdgeFinset]
      simp only [hHG, hsub, ↓reduceIte, hcardSdiff, hcardX]
    · have hnsub : ¬ e H' ⊆ e G₀ := fun h ↦ hHG (hle.mp h)
      simp [hHG, hnsub]
  rw [hunif, hnoise]
  by_cases hcond : H' ∈ isoCopies H ∧ H' ≤ G₀
  · obtain ⟨iso⟩ := mem_isoCopies_iff.mp hcond.1
    have hcard : H'.edgeSet.ncard = H.edgeSet.ncard := (iso_edgeSet_ncard_eq iso).symm
    simp [hcond, hcard, mul_assoc]
  · simp only [hcond, ↓reduceIte]
    by_cases hmem : H' ∈ isoCopies H
    · have hHG : ¬ H' ≤ G₀ := fun h ↦ hcond ⟨hmem, h⟩
      simp [hmem, hHG]
    · simp [hmem]

/-- Finite set of isomorphic copies of `H` contained in `G`. -/
noncomputable def isoCopiesSubgraphs (n : ℕ) (H G : SimpleGraph (Fin n)) :
    Finset (SimpleGraph (Fin n)) :=
  by classical exact Finset.univ.filter (fun H' ↦ H' ∈ isoCopies H ∧ H' ≤ G)

lemma isoCopiesSubgraphs_def (n : ℕ) (H G : SimpleGraph (Fin n))
    [DecidablePred (fun H' : SimpleGraph (Fin n) ↦ H' ∈ isoCopies H ∧ H' ≤ G)] :
    isoCopiesSubgraphs n H G = Finset.univ.filter (fun H' ↦ H' ∈ isoCopies H ∧ H' ≤ G) := by
  classical
  unfold isoCopiesSubgraphs
  congr 1

@[simp]
lemma mem_isoCopiesSubgraphs_iff {n : ℕ} {H G H' : SimpleGraph (Fin n)} :
    H' ∈ isoCopiesSubgraphs n H G ↔ H' ∈ isoCopies H ∧ H' ≤ G := by
  classical
  simp [isoCopiesSubgraphs_def]

/-- Number of isomorphic copies of `H` contained in `G`. -/
noncomputable def subgraphPosteriorCount (n : ℕ) (H G : SimpleGraph (Fin n)) : ℕ :=
  (isoCopiesSubgraphs n H G).card

lemma subgraphPosteriorCount_def (n : ℕ) (H G : SimpleGraph (Fin n)) :
    subgraphPosteriorCount n H G = (isoCopiesSubgraphs n H G).card := rfl

/-- Posterior mean vector `E[1_{H*} | G]` in the planted subgraph model. -/
noncomputable def subgraphPosteriorMeanVec (n : ℕ) (H G : SimpleGraph (Fin n)) :
    EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n)))) :=
  ((subgraphPosteriorCount n H G : ℝ))⁻¹ •
    ∑ H' ∈ isoCopiesSubgraphs n H G, graphIndicatorVec n H'

lemma subgraphPosteriorMeanVec_def (n : ℕ) (H G : SimpleGraph (Fin n)) :
    subgraphPosteriorMeanVec n H G =
      ((subgraphPosteriorCount n H G : ℝ))⁻¹ •
        ∑ H' ∈ isoCopiesSubgraphs n H G, graphIndicatorVec n H' := rfl

lemma plantedSubgraphJoint_condExp_ae_eq (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ subgraphPosteriorMeanVec n H ω.2) =ᵐ[
        plantedSubgraphJoint n H p]
      (plantedSubgraphJoint n H p)[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] := by
  classical
  have hmY : Measurable
      (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    measurable_snd
  let _ : SigmaFinite ((plantedSubgraphJoint n H p).trim hmY.comap_le) := inferInstance
  refine TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq hmY
    Integrable.of_finite Integrable.of_finite ?_ fun G₀ ↦ ?_
  · have hs : StronglyMeasurable (subgraphPosteriorMeanVec n H) := StronglyMeasurable.of_discrete
    exact (hs.comp_measurable (measurable_iff_comap_le.mpr le_rfl :
      Measurable[MeasurableSpace.comap Prod.snd inferInstance] Prod.snd)).aestronglyMeasurable
  · let c : ℝ := ((isoCopies H).ncard : ℝ)⁻¹ *
      (p : ℝ) ^ (G₀.edgeSet.ncard - H.edgeSet.ncard) *
      (1 - (p : ℝ)) ^ (n.choose 2 - G₀.edgeSet.ncard)
    have hfib : ∀ (g : SimpleGraph (Fin n) × SimpleGraph (Fin n) →
          EuclideanSpace ℝ (Fin (Fintype.card (BooleanFunction.GraphEdge (Fin n))))),
        ∫ ω in Prod.snd ⁻¹' {G₀}, g ω ∂(plantedSubgraphJoint n H p) =
          ∑ H' ∈ isoCopiesSubgraphs n H G₀, c • g (H', G₀) := by
      intro g
      rw [← integral_indicator ((measurableSet_singleton G₀).preimage hmY),
        integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
      have hterm : ∀ H' : SimpleGraph (Fin n),
          (∑ B : SimpleGraph (Fin n), (plantedSubgraphJoint n H p).real {(H', B)} •
            (Prod.snd ⁻¹' ({G₀} : Set (SimpleGraph (Fin n)))).indicator g (H', B)) =
            (plantedSubgraphJoint n H p).real {(H', G₀)} • g (H', G₀) := fun H' ↦ by
        rw [Finset.sum_eq_single G₀]
        · simp
        · intro B _ hne
          simp [Set.indicator_of_notMem
            (show (H', B) ∉ Prod.snd ⁻¹' ({G₀} : Set (SimpleGraph (Fin n)))
              from fun h ↦ hne (Set.mem_singleton_iff.mp h))]
        · intro hAbs; exact absurd (Finset.mem_univ G₀) hAbs
      have hterm' : ∀ H' : SimpleGraph (Fin n),
          (plantedSubgraphJoint n H p).real {(H', G₀)} • g (H', G₀) =
            if H' ∈ isoCopiesSubgraphs n H G₀ then c • g (H', G₀) else 0 := fun H' ↦ by
        rw [plantedSubgraphJoint_real_singleton]
        by_cases hH' : H' ∈ isoCopies H ∧ H' ≤ G₀ <;> simp [hH', c]
      simp_rw [hterm, hterm', Finset.sum_ite_mem, Finset.univ_inter]
    rw [hfib, hfib]
    simp only [subgraphPosteriorMeanVec_def, ← Finset.sum_smul]
    by_cases hcnt : subgraphPosteriorCount n H G₀ = 0
    · have hfilt : isoCopiesSubgraphs n H G₀ = ∅ := Finset.card_eq_zero.mp hcnt
      simp [hfilt]
    · have hsum_c : (∑ _H' ∈ isoCopiesSubgraphs n H G₀, c) =
          (subgraphPosteriorCount n H G₀ : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul, subgraphPosteriorCount_def]
      have hcntR : (subgraphPosteriorCount n H G₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcnt
      rw [hsum_c, smul_smul, show (subgraphPosteriorCount n H G₀ : ℝ) * c *
          ((subgraphPosteriorCount n H G₀ : ℝ))⁻¹ = c from by field_simp [hcntR], Finset.smul_sum]

private lemma plantedSubgraphJoint_memLp {n : ℕ} {H : SimpleGraph (Fin n)}
    (hH : 0 < H.edgeSet.ncard) (p : unitInterval) :
    MemLp (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ graphIndicatorVec n ω.1) 2
      (plantedSubgraphJoint n H p) := by
  classical
  have hstrong : StronglyMeasurable
      (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ graphIndicatorVec n ω.1) :=
    StronglyMeasurable.of_discrete
  refine MemLp.of_bound hstrong.aestronglyMeasurable (n.choose 2 : ℝ)
    (ae_of_all (plantedSubgraphJoint n H p) fun ω ↦ ?_)
  have hsq : ‖graphIndicatorVec n ω.1‖ ^ 2 ≤ (n.choose 2 : ℝ) ^ 2 := by
    rw [norm_sq_graphIndicatorVec]
    have hle : (ω.1.edgeSet.ncard : ℝ) ≤ n.choose 2 := by
      have := Finset.card_le_univ (graphEdgeFinset ω.1)
      rw [card_graphEdgeFinset, Sym2.card_subtype_not_diag, Fintype.card_fin] at this
      exact_mod_cast this
    have hn2 : 1 ≤ n.choose 2 := by
      have hleH : H.edgeSet.ncard ≤ n.choose 2 := by
        have := Finset.card_le_univ (graphEdgeFinset H)
        rw [card_graphEdgeFinset, Sym2.card_subtype_not_diag, Fintype.card_fin] at this
        exact this
      omega
    have h1 : (1 : ℝ) ≤ n.choose 2 := by exact_mod_cast hn2
    nlinarith
  exact le_of_sq_le_sq hsq (Nat.cast_nonneg _)

private lemma plantedSubgraphJoint_ae_card (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    ∀ᵐ ω ∂(plantedSubgraphJoint n H p), ω.1.edgeSet.ncard = H.edgeSet.ncard := by
  let _ := isProbabilityMeasure_uniformOn_isoCopies H
  have hcompl : {a : SimpleGraph (Fin n) × SimpleGraph (Fin n) |
      ¬ a.1.edgeSet.ncard = H.edgeSet.ncard} =
      {a | a.1.edgeSet.ncard = H.edgeSet.ncard}ᶜ := rfl
  rw [ae_iff, plantedSubgraphJoint_def, hcompl,
    Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
  have hpre : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ (ω.1, ω.1 ⊔ ω.2)) ⁻¹'
      {ω | ω.1.edgeSet.ncard = H.edgeSet.ncard}ᶜ =
      {H' : SimpleGraph (Fin n) | H'.edgeSet.ncard = H.edgeSet.ncard}ᶜ ×ˢ Set.univ := by
    ext ⟨a, b⟩; simp
  rw [hpre, Measure.prod_prod]
  have h0 : uniformOn (isoCopies H) {H' : SimpleGraph (Fin n) |
      H'.edgeSet.ncard = H.edgeSet.ncard}ᶜ = 0 := by
    rw [uniformOn_isoCopies_apply]
    have hinter : isoCopies H ∩ {H' : SimpleGraph (Fin n) |
        H'.edgeSet.ncard = H.edgeSet.ncard}ᶜ = ∅ := by
      ext H'
      simp only [Set.mem_inter_iff, mem_isoCopies_iff, Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      rintro ⟨iso⟩
      exact (iso_edgeSet_ncard_eq iso).symm
    simp [hinter]
  simp [h0]

lemma plantedSubgraphMMSE_le_one (n : ℕ) (H : SimpleGraph (Fin n)) (p : unitInterval) :
    plantedSubgraphMMSE n H p ≤ 1 := by
  classical
  by_cases hk : H.edgeSet.ncard = 0
  · simp [plantedSubgraphMMSE_def, hk]
  · have hkpos : (0 : ℝ) < H.edgeSet.ncard := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    set μ := plantedSubgraphJoint n H p
    have hmem : MemLp
        (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ graphIndicatorVec n ω.1) 2 μ :=
      plantedSubgraphJoint_memLp (Nat.pos_of_ne_zero hk) p
    have hae_card : ∀ᵐ ω ∂μ, ω.1.edgeSet.ncard = H.edgeSet.ncard :=
      plantedSubgraphJoint_ae_card n H p
    have hnorm : ∫ ω, ‖graphIndicatorVec n ω.1‖ ^ 2 ∂μ = H.edgeSet.ncard := by
      have hcongr : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
          ‖graphIndicatorVec n ω.1‖ ^ 2) =ᵐ[μ] fun _ ↦ (H.edgeSet.ncard : ℝ) := by
        filter_upwards [hae_card] with ω hω
        rw [norm_sq_graphIndicatorVec, hω]
      rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq
      (measurable_snd : Measurable (Prod.snd :
        SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n))).comap_le
      hmem
    rw [plantedSubgraphMMSE_def]
    have hle : ∫ ω, ‖graphIndicatorVec n ω.1 - μ[fun ω' ↦ graphIndicatorVec n ω'.1 |
        MeasurableSpace.comap Prod.snd inferInstance] ω‖ ^ 2 ∂μ ≤ H.edgeSet.ncard := by
      rw [hpyth, hnorm]
      linarith [integral_nonneg (μ := μ) fun ω ↦ sq_nonneg
        ‖μ[fun ω' ↦ graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω‖]
    rw [one_div, inv_mul_le_one₀ hkpos]
    exact hle

/-- General Euclidean Nishimori identity (`lem:Nishimori`, `real_appendix_iz.tex:11-15`): for any
probability measure `μ` and `θ ∈ L²(μ)` with `‖θ‖ = 1` a.e.,
`∫ ‖θ - E[θ|m]‖² = 1 - ∫ ⟨θ, E[θ|m]⟩ = 1 - ∫ ‖E[θ|m]‖²`. -/
theorem nishimori_euclidean {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ m₀) {d : ℕ}
    {θ : Ω → EuclideanSpace ℝ (Fin d)} (hθ : MemLp θ 2 μ) (hsphere : ∀ᵐ ω ∂μ, ‖θ ω‖ = 1) :
    ∫ ω, ‖θ ω - μ[θ | m] ω‖ ^ 2 ∂μ = 1 - ∫ ω, inner ℝ (θ ω) (μ[θ | m] ω) ∂μ ∧
      1 - ∫ ω, inner ℝ (θ ω) (μ[θ | m] ω) ∂μ = 1 - ∫ ω, ‖μ[θ | m] ω‖ ^ 2 ∂μ := by
  have hnorm : ∫ ω, ‖θ ω‖ ^ 2 ∂μ = 1 := by
    rw [integral_congr_ae (by filter_upwards [hsphere] with ω hω; rw [hω, one_pow]),
      integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq hm hθ
  have hnish := ProbabilityTheory.integral_inner_condExp_self_eq_norm_sq hm hθ
  rw [hnorm] at hpyth
  exact ⟨by linarith, by linarith⟩

/-- Nishimori identity for the planted subgraph model (`lem:Nishimori`, `real_appendix_iz.tex:14`):
for `|H| > 0`, `MMSE_n(p) = 1 - (1 / |H|) E[ |H* ∩ H'| ]` where `H'` is uniform among isomorphic
copies of `H` in `G`. -/
theorem nishimori_plantedSubgraph {n : ℕ} {H : SimpleGraph (Fin n)} (hH : 0 < H.edgeSet.ncard)
    (p : unitInterval) :
    plantedSubgraphMMSE n H p =
      1 - (1 / (H.edgeSet.ncard : ℝ)) * ∫ ω,
        ((subgraphPosteriorCount n H ω.2 : ℝ))⁻¹ *
          ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ)
        ∂(plantedSubgraphJoint n H p) := by
  classical
  set μ := plantedSubgraphJoint n H p
  have hmY : Measurable
      (Prod.snd : SimpleGraph (Fin n) × SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
    measurable_snd
  have hmem : MemLp
      (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦ graphIndicatorVec n ω.1) 2 μ :=
    plantedSubgraphJoint_memLp hH p
  have hae_card : ∀ᵐ ω ∂μ, ω.1.edgeSet.ncard = H.edgeSet.ncard :=
    plantedSubgraphJoint_ae_card n H p
  have hnorm : ∫ ω, ‖graphIndicatorVec n ω.1‖ ^ 2 ∂μ = H.edgeSet.ncard := by
    have hcongr : (fun ω : SimpleGraph (Fin n) × SimpleGraph (Fin n) ↦
        ‖graphIndicatorVec n ω.1‖ ^ 2) =ᵐ[μ] fun _ ↦ (H.edgeSet.ncard : ℝ) := by
      filter_upwards [hae_card] with ω hω
      rw [norm_sq_graphIndicatorVec, hω]
    rw [integral_congr_ae hcongr, integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hpyth := ProbabilityTheory.integral_norm_sub_condExp_sq hmY.comap_le hmem
  have hnish := ProbabilityTheory.integral_inner_condExp_self_eq_norm_sq hmY.comap_le hmem
  have hcond := plantedSubgraphJoint_condExp_ae_eq n H p
  have hint_eq : ∫ ω, inner ℝ (graphIndicatorVec n ω.1)
      (μ[fun ω' ↦ graphIndicatorVec n ω'.1 | MeasurableSpace.comap Prod.snd inferInstance] ω) ∂μ =
      ∫ ω, ((subgraphPosteriorCount n H ω.2 : ℝ))⁻¹ *
        ∑ H' ∈ isoCopiesSubgraphs n H ω.2, ((ω.1 ⊓ H').edgeSet.ncard : ℝ) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hcond] with ω hω
    rw [← hω, subgraphPosteriorMeanVec_def, inner_smul_right, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun H' _ ↦ ?_
    rw [inner_graphIndicatorVec]
  rw [plantedSubgraphMMSE_def, hpyth, ← hnish, hnorm, hint_eq]
  have hH0 : (H.edgeSet.ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  ring_nf
  simp [hH0]

end Papers.arxiv_2503_15723
