module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Matthew Kwan, Lisa Sauermann,
   "Exponential anticoncentration of the permanent", arXiv:2509.22577,
   https://arxiv.org/abs/2509.22577. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AntiConcentration.KestenPointConcentration
public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Fintype.Perm

/-!
# Relative Anticoncentration Inequalities

Formalizes Section 3 of `arXiv:2509.22577`:
1. Monotonicity of point concentration under independent summands
   (`anticoncentration_monotonicity`, `anticoncentration_monotonicity_sum`,
   `anticoncentration_monotonicity_sub_copy`, `measureReal_sum_sub_copy_zero_le`, corresponding to
   `fact:anticoncentration-monotonicity`).
2. Cauchy–Schwarz duplication inequalities (`duplication_add`, `duplication_self_sub`,
   corresponding to `lem:duplication-0`, without any discreteness restriction).
3. Relative Halász zero bound (`relHalaszZeroConst`, `relative_halasz_0`, corresponding to
   `cor:relative-halasz-0`).
4. Relative Halász theorem (`relHalaszConst`, `subsetDiffCollisionAvg`, `relative_halasz_avg`,
   `prob_sum_randomSubset_eq_avg`, `relative_halasz`, corresponding to `lem:relative-halasz`).
5. Corollary under marginal anticoncentration (`card_disjoint_powersetCard_div_le`,
   `relative_assumption_avg`, `relative_assumption`, corresponding to `cor:relative-assumption`).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2509_22577

/-! ### Private Independence and Distributional Helpers -/

section IndepHelpers

private lemma probReal_le_one' {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (s : Set Ω) : P.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma iIndep_biSup_of_pairwiseDisjoint {Ω ι κ : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ)
    (h_indep : ProbabilityTheory.iIndep m P) {B : κ → Finset ι}
    (hB : Pairwise (Disjoint on B)) :
    ProbabilityTheory.iIndep (fun j ↦ ⨆ i ∈ B j, m i) P := by
  let M : κ → MeasurableSpace Ω := fun j ↦ ⨆ i ∈ B j, m i
  let fam : ι → Set (Set Ω) := fun i ↦ {s | MeasurableSet[m i] s}
  let piSys : κ → Set (Set Ω) := fun j ↦ piiUnionInter fam (B j : Set ι)
  have hM_le : ∀ j, M j ≤ mΩ := fun j ↦ iSup₂_le fun i _ ↦ hm i
  have hpi_pi : ∀ j, IsPiSystem (piSys j) :=
    fun j ↦ isPiSystem_piiUnionInter fam
      (fun i ↦ @MeasurableSpace.isPiSystem_measurableSet Ω (m i)) (B j : Set ι)
  have hM_gen : ∀ j, M j = MeasurableSpace.generateFrom (piSys j) :=
    fun j ↦ (generateFrom_piiUnionInter_measurableSet m (B j : Set ι)).symm
  refine ProbabilityTheory.iIndepSets.iIndep (m := M) hM_le piSys hpi_pi hM_gen ?_
  rw [ProbabilityTheory.iIndepSets_iff]
  intro s f hf
  classical
  have hrep : ∀ j : κ, ∃ (p : Finset ι) (g : ι → Set Ω),
      j ∈ s → (p : Set ι) ⊆ (B j : Set ι) ∧ (∀ i ∈ p, MeasurableSet[m i] (g i)) ∧
        f j = ⋂ i ∈ p, g i := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨p, hp, g, hg, hfj⟩ := hf j hj
      exact ⟨p, g, fun _ ↦ ⟨hp, hg, hfj⟩⟩
    · exact ⟨∅, fun _ ↦ Set.univ, fun h ↦ absurd h hj⟩
  choose p g hpg using hrep
  have hp_disj : Set.PairwiseDisjoint (s : Set κ) p := fun j₁ hj₁ j₂ hj₂ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      Finset.disjoint_left.mp (hB hne) ((hpg j₁ hj₁).1 hi₁) ((hpg j₂ hj₂).1 hi₂)
  let G : ι → Set Ω :=
    fun i ↦ if hi : ∃ j ∈ s, i ∈ p j then g hi.choose i else Set.univ
  have hG_eq : ∀ j ∈ s, ∀ i ∈ p j, G i = g j i := by
    intro j hj i hi
    have hex : ∃ j' ∈ s, i ∈ p j' := ⟨j, hj, hi⟩
    have hj_eq : hex.choose = j := by
      by_contra hne
      exact Finset.disjoint_left.mp (hp_disj hex.choose_spec.1 hj hne) hex.choose_spec.2 hi
    simp only [G, hj_eq, dite_eq_left_iff]; exact fun h ↦ absurd hex h
  have hf_eq : ∀ j ∈ s, f j = ⋂ i ∈ p j, G i := fun j hj ↦
    (hpg j hj).2.2.trans (Set.iInter₂_congr fun i hi ↦ (hG_eq j hj i hi).symm)
  have hG_meas : ∀ i ∈ s.biUnion p, MeasurableSet[m i] (G i) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨j, hj, hij⟩
    rw [hG_eq j hj i hij]
    exact (hpg j hj).2.1 i hij
  have hinter_eq : (⋂ j ∈ s, f j) = ⋂ i ∈ s.biUnion p, G i := by
    ext ω
    simp only [Set.mem_iInter, Finset.mem_biUnion]
    constructor
    · intro h i ⟨j, hj, hij⟩
      have h1 := h j hj
      rw [hf_eq j hj, Set.mem_iInter₂] at h1
      exact h1 i hij
    · intro h j hj
      rw [hf_eq j hj, Set.mem_iInter₂]
      exact fun i hi ↦ h i ⟨j, hj, hi⟩
  rw [hinter_eq, h_indep.meas_biInter hG_meas, Finset.prod_biUnion hp_disj]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hG_meas_j : ∀ i ∈ p j, MeasurableSet[m i] (G i) :=
    fun i hi ↦ hG_meas i (Finset.mem_biUnion.mpr ⟨j, hj, hi⟩)
  rw [hf_eq j hj, h_indep.meas_biInter hG_meas_j]

private lemma measurable_biSup_comap {Ω ι β : Type*} [MeasurableSpace β]
    {f : ι → Ω → β} (B : Finset ι) {i : ι} (hi : i ∈ B) :
    @Measurable Ω β (⨆ k ∈ B, MeasurableSpace.comap (f k) inferInstance) _ (f i) :=
  measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun k _ ↦ MeasurableSpace.comap (f k) inferInstance) i hi)

private lemma measurable_sub_of_biSup {Ω : Type*} {M : MeasurableSpace Ω}
    {f g : Ω → ℝ} (hf : @Measurable Ω ℝ M _ f) (hg : @Measurable Ω ℝ M _ g) :
    @Measurable Ω ℝ M _ (fun ω ↦ f ω - g ω) :=
  Measurable.sub (m := M) hf hg

private lemma measurable_sum_of_biSup {Ω ι : Type*} {M : MeasurableSpace Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, @Measurable Ω ℝ M _ (f i)) :
    @Measurable Ω ℝ M _ (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.measurable_sum (m := M) s hf

private lemma iIndepFun_of_disjoint_blocks {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf_indep : ProbabilityTheory.iIndepFun f P) (hf : ∀ i, Measurable (f i))
    {B : κ → Finset ι} (hB : Pairwise (Disjoint on B)) {Y : κ → Ω → ℝ}
    (hY : ∀ j, @Measurable Ω ℝ
      (⨆ i ∈ B j, MeasurableSpace.comap (f i) inferInstance) _ (Y j)) :
    ProbabilityTheory.iIndepFun Y P := by
  let m : ι → MeasurableSpace Ω := fun i ↦ MeasurableSpace.comap (f i) inferInstance
  have hm : ∀ i, m i ≤ _ := fun i ↦ (hf i).comap_le
  have hM := iIndep_biSup_of_pairwiseDisjoint hm hf_indep.iIndep hB
  rw [ProbabilityTheory.iIndepFun_iff_iIndep, ProbabilityTheory.iIndep_iff]
  intro s t ht
  exact hM.meas_biInter fun j hj ↦ measurable_iff_comap_le.mp (hY j) _ (ht j hj)

private lemma indepFun_of_disjoint_blocks {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℝ} (hf_indep : ProbabilityTheory.iIndepFun f P) (hf : ∀ i, Measurable (f i))
    {B₁ B₂ : Finset ι} (hB : Disjoint B₁ B₂) {Y₁ Y₂ : Ω → ℝ}
    (hY₁ : @Measurable Ω ℝ (⨆ i ∈ B₁, MeasurableSpace.comap (f i) inferInstance) _ Y₁)
    (hY₂ : @Measurable Ω ℝ (⨆ i ∈ B₂, MeasurableSpace.comap (f i) inferInstance) _ Y₂) :
    ProbabilityTheory.IndepFun Y₁ Y₂ P := by
  let B : Bool → Finset ι := fun b ↦ cond b B₁ B₂
  let Y : Bool → Ω → ℝ := fun b ↦ cond b Y₁ Y₂
  have hB_pair : Pairwise (Disjoint on B) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hB.symm
    · exact hB
    · exact absurd rfl hne
  have hY_meas : ∀ b, @Measurable Ω ℝ
      (⨆ i ∈ B b, MeasurableSpace.comap (f i) inferInstance) _ (Y b) := by
    intro b; cases b <;> assumption
  exact (iIndepFun_of_disjoint_blocks hf_indep hf hB_pair hY_meas).indepFun
    (by decide : true ≠ false)

private lemma identDistrib_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X X' : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P) (I : Finset ι) :
    ProbabilityTheory.IdentDistrib (fun ω ↦ ∑ i ∈ I, X i ω) (fun ω ↦ ∑ i ∈ I, X' i ω) P P := by
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun.precomp (f := Sum.elim X X') Sum.inl_injective h_indep
  have hX'_indep : ProbabilityTheory.iIndepFun X' P :=
    ProbabilityTheory.iIndepFun.precomp (f := Sum.elim X X') Sum.inr_injective h_indep
  have hX_I : ProbabilityTheory.iIndepFun (fun i : I ↦ X i.1) P :=
    ProbabilityTheory.iIndepFun.precomp (f := X) Subtype.val_injective hX_indep
  have hX'_I : ProbabilityTheory.iIndepFun (fun i : I ↦ X' i.1) P :=
    ProbabilityTheory.iIndepFun.precomp (f := X') Subtype.val_injective hX'_indep
  have hpi : P.map (fun ω (i : I) ↦ X i.1 ω) = P.map (fun ω (i : I) ↦ X' i.1 ω) := by
    rw [ProbabilityTheory.iIndepFun.map_fun_eq_pi_map (f := fun i : I ↦ X i.1)
        (fun i ↦ (hX i.1).aemeasurable) hX_I,
      ProbabilityTheory.iIndepFun.map_fun_eq_pi_map (f := fun i : I ↦ X' i.1)
        (fun i ↦ (hX' i.1).aemeasurable) hX'_I]
    congr 1; funext (i : I); exact (hid i.1).map_eq
  have hid_vec : ProbabilityTheory.IdentDistrib (fun ω (i : I) ↦ X i.1 ω)
      (fun ω (i : I) ↦ X' i.1 ω) P P :=
    ⟨(Measurable.of_eval fun (i : I) ↦ hX i.1).aemeasurable,
      (Measurable.of_eval fun (i : I) ↦ hX' i.1).aemeasurable, hpi⟩
  have hsum_meas : Measurable (fun v : I → ℝ ↦ ∑ i : I, v i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hsum₁ : (fun ω ↦ ∑ i : I, X i.1 ω) = fun ω ↦ ∑ i ∈ I, X i ω :=
    funext fun ω ↦ Finset.sum_coe_sort I fun i ↦ X i ω
  have hsum₂ : (fun ω ↦ ∑ i : I, X' i.1 ω) = fun ω ↦ ∑ i ∈ I, X' i ω :=
    funext fun ω ↦ Finset.sum_coe_sort I fun i ↦ X' i ω
  have hcomp := hid_vec.comp hsum_meas
  change ProbabilityTheory.IdentDistrib (fun ω ↦ ∑ i : I, X i.1 ω)
    (fun ω ↦ ∑ i : I, X' i.1 ω) P P at hcomp
  rwa [hsum₁, hsum₂] at hcomp

end IndepHelpers

/-! ### 1. Monotonicity under Independent Summands -/

section Monotonicity

/-- Adding an independent random variable cannot increase point concentration
(`fact:anticoncentration-monotonicity`). -/
theorem anticoncentration_monotonicity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hind : ProbabilityTheory.IndepFun X Y P) :
    ProbabilityTheory.levyConc (fun ω ↦ X ω + Y ω) P 0 ≤ ProbabilityTheory.levyConc X P 0 :=
  ProbabilityTheory.levyConc_add_indep_le hX hY hind 0

/-- Subset monotonicity of point concentration for sums of independent random variables. -/
theorem anticoncentration_monotonicity_sum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun X P)
    {t s : Finset ι} (hts : t ⊆ s) (hX : ∀ i ∈ s, Measurable (X i)) :
    ProbabilityTheory.levyConc (fun ω ↦ ∑ i ∈ s, X i ω) P 0 ≤
      ProbabilityTheory.levyConc (fun ω ↦ ∑ i ∈ t, X i ω) P 0 := by
  rw [ProbabilityTheory.levyConc_eq_levyConcInterval,
    ProbabilityTheory.levyConc_eq_levyConcInterval, mul_zero]
  exact h_indep.levyConcInterval_sum_subset_le hts hX 0

/-- Subtracting an independent random variable cannot increase point concentration. -/
theorem anticoncentration_monotonicity_sub_copy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X X' : Ω → ℝ} (hX : Measurable X) (hX' : Measurable X')
    (hind : ProbabilityTheory.IndepFun X X' P) :
    ProbabilityTheory.levyConc (fun ω ↦ X ω - X' ω) P 0 ≤ ProbabilityTheory.levyConc X P 0 := by
  have h1 : ProbabilityTheory.levyConc (fun ω ↦ X ω + (-X') ω) P 0 ≤
      ProbabilityTheory.levyConc X P 0 :=
    anticoncentration_monotonicity hX hX'.neg hind.neg_right
  simpa only [Pi.neg_apply, sub_eq_add_neg] using h1

/-- For mutually independent families `(X, X')`, the probability that `∑ i ∈ S, (X i - X' i) = 0`
is bounded by `levyConc (X i₀) P 0` for any `i₀ ∈ S`. -/
theorem measureReal_sum_sub_copy_zero_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X X' : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    {S : Finset ι} {i₀ : ι} (hi₀ : i₀ ∈ S) :
    P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} ≤ ProbabilityTheory.levyConc (X i₀) P 0 := by
  classical
  let Y : Ω → ℝ := fun ω ↦ (∑ i ∈ S.erase i₀, X i ω) - ∑ i ∈ S, X' i ω
  have hset_eq : {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} = {ω | X i₀ ω + Y ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y]
    rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase S (fun i ↦ X i ω) hi₀]; ring_nf
  let B₁ : Finset (ι ⊕ ι) := {Sum.inl i₀}
  let B₂ : Finset (ι ⊕ ι) := (S.erase i₀).image Sum.inl ∪ S.image Sum.inr
  have hdisj : Disjoint B₁ B₂ := by rw [Finset.disjoint_singleton_left]; simp [B₂]
  have hf_meas : ∀ z : ι ⊕ ι, Measurable (Sum.elim X X' z) :=
    fun z ↦ Sum.rec (fun i ↦ hX i) (fun i ↦ hX' i) z
  have hM₁ : @Measurable Ω ℝ
      (⨆ z ∈ B₁, MeasurableSpace.comap (Sum.elim X X' z) inferInstance) _ (X i₀) :=
    measurable_biSup_comap B₁ (Finset.mem_singleton_self _)
  have hM₂ : @Measurable Ω ℝ
      (⨆ z ∈ B₂, MeasurableSpace.comap (Sum.elim X X' z) inferInstance) _ Y :=
    measurable_sub_of_biSup
      (measurable_sum_of_biSup (S.erase i₀) fun i hi ↦ measurable_biSup_comap (i := Sum.inl i) B₂
        (Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hi)))
      (measurable_sum_of_biSup S fun i hi ↦ measurable_biSup_comap (i := Sum.inr i) B₂
        (Finset.mem_union_right _ (Finset.mem_image_of_mem Sum.inr hi)))
  have hind : ProbabilityTheory.IndepFun (X i₀) Y P :=
    indepFun_of_disjoint_blocks h_indep hf_meas hdisj hM₁ hM₂
  have hY_meas : Measurable Y :=
    (Finset.measurable_sum _ fun i _ ↦ hX i).sub (Finset.measurable_sum _ fun i _ ↦ hX' i)
  calc P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}
      = P.real {ω | X i₀ ω + Y ω = 0} := by rw [hset_eq]
    _ ≤ ProbabilityTheory.levyConc (fun ω ↦ X i₀ ω + Y ω) P 0 :=
      ProbabilityTheory.measureReal_eq_le_levyConc_zero _ P 0
    _ ≤ ProbabilityTheory.levyConc (X i₀) P 0 :=
      anticoncentration_monotonicity (hX i₀) hY_meas hind

end Monotonicity

/-! ### 2. Cauchy–Schwarz Duplication Inequality -/

section Duplication

private lemma countable_atoms (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Set.Countable {z : ℝ | μ {z} ≠ 0} := by
  have hunion : {z : ℝ | μ {z} ≠ 0} = ⋃ n : ℕ, {z : ℝ | 1 / ((n : ℝ) + 1) ≤ μ.real {z}} := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hz
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hz (measure_ne_top μ {z}))
      exact ⟨n, hn.le⟩
    · rintro ⟨n, hn⟩ hz
      have h0 : μ.real {z} = 0 := by simp [measureReal_def, hz]
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [hunion]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  by_contra hinf
  have hinf' : Set.Infinite {z : ℝ | 1 / ((n : ℝ) + 1) ≤ μ.real {z}} := hinf
  obtain ⟨F, hF_sub, hF_card⟩ :=
    hinf'.exists_subset_card_eq (Nat.ceil (((n : ℝ) + 1) * μ.real Set.univ) + 1)
  have hle_sum : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ ∑ z ∈ F, μ.real {z} :=
    calc (F.card : ℝ) * (1 / ((n : ℝ) + 1))
        = ∑ _z ∈ F, (1 / ((n : ℝ) + 1) : ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ z ∈ F, μ.real {z} := Finset.sum_le_sum fun z hz ↦ hF_sub hz
  have hsum_eq : ∑ z ∈ F, μ.real {z} = μ.real (F : Set ℝ) := by
    have hbi : (⋃ z ∈ F, ({z} : Set ℝ)) = (F : Set ℝ) := by ext z; simp
    rw [← hbi, measureReal_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      fun z _ ↦ measurableSet_singleton z]
  have hcard_le : (F.card : ℝ) ≤ ((n : ℝ) + 1) * μ.real Set.univ := by
    have h1 : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ μ.real Set.univ :=
      hle_sum.trans (hsum_eq ▸ measureReal_mono (Set.subset_univ _))
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc (F.card : ℝ)
        = (F.card : ℝ) * (1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by field_simp [hn_pos.ne']
      _ ≤ μ.real Set.univ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 hn_pos.le
      _ = ((n : ℝ) + 1) * μ.real Set.univ := mul_comm _ _
  have hceil : F.card ≤ Nat.ceil (((n : ℝ) + 1) * μ.real Set.univ) :=
    Nat.cast_le.mp (hcard_le.trans (Nat.le_ceil _))
  omega

/-- **Cauchy–Schwarz duplication inequality** (`lem:duplication-0`, without discreteness
restriction): `levyConc (X₁ + X₂) P 0 ≤ √(P(X₁ = X₁')) * √(P(X₂ = X₂'))`. -/
theorem duplication_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X₁ X₂ X₁' X₂' : Ω → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX₁' : Measurable X₁') (hX₂' : Measurable X₂')
    (h12 : ProbabilityTheory.IndepFun X₁ X₂ P) (h11 : ProbabilityTheory.IndepFun X₁ X₁' P)
    (h22 : ProbabilityTheory.IndepFun X₂ X₂' P)
    (hid1 : ProbabilityTheory.IdentDistrib X₁ X₁' P P)
    (hid2 : ProbabilityTheory.IdentDistrib X₂ X₂' P P) :
    ProbabilityTheory.levyConc (fun ω ↦ X₁ ω + X₂ ω) P 0 ≤
      Real.sqrt (P.real {ω | X₁ ω = X₁' ω}) * Real.sqrt (P.real {ω | X₂ ω = X₂' ω}) := by
  refine ProbabilityTheory.levyConc_zero_le_of_forall fun x ↦ ?_
  let μ₁ : Measure ℝ := P.map X₁
  let μ₂ : Measure ℝ := P.map X₂
  have hμ₁ : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff hX₁.aemeasurable).mpr inferInstance
  have hμ₂ : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff hX₂.aemeasurable).mpr inferInstance
  let A₁ : Set ℝ := {z : ℝ | μ₁ {z} ≠ 0}
  let A₂ : Set ℝ := {z : ℝ | μ₂ {x - z} ≠ 0}
  let S : Set ℝ := A₁ ∩ A₂
  have hA₂_count : A₂.Countable := (countable_atoms μ₂).preimage (Equiv.subLeft x).injective
  have hS_count : S.Countable := hA₂_count.mono Set.inter_subset_right
  have hdiff_count : (A₂ \ A₁).Countable := hA₂_count.mono Set.sdiff_subset
  have hdiff_null : μ₁ (A₂ \ A₁) = 0 := by
    have : Countable ↑(A₂ \ A₁) := hdiff_count.to_subtype
    have hbi : A₂ \ A₁ = ⋃ z : ↑(A₂ \ A₁), ({z.1} : Set ℝ) := by ext z; simp
    rw [hbi]; exact measure_iUnion_null fun z ↦ not_not.mp z.2.2
  have hP_add : P {ω | X₁ ω + X₂ ω = x} = ∑' z : ↑S, μ₁ {z.1} * μ₂ {x - z.1} := by
    let E : Set (ℝ × ℝ) := {p | p.1 + p.2 = x}
    have hE : MeasurableSet E :=
      measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const
    have hprod : P {ω | X₁ ω + X₂ ω = x} = ∫⁻ z, μ₂ {x - z} ∂μ₁ := by
      rw [show {ω | X₁ ω + X₂ ω = x} = (fun ω ↦ (X₁ ω, X₂ ω)) ⁻¹' E from rfl,
        ← Measure.map_apply (hX₁.prodMk hX₂) hE,
        h12.map_prod_eq_prod_map_map hX₁.aemeasurable hX₂.aemeasurable, Measure.prod_apply hE]
      refine lintegral_congr fun z ↦ ?_
      congr 1; ext y; simp [E, eq_sub_iff_add_eq']
    have hae : (fun z ↦ μ₂ {x - z}) =ᵐ[μ₁] S.indicator (fun z ↦ μ₂ {x - z}) := by
      filter_upwards [compl_mem_ae_iff.mpr hdiff_null] with z hz
      by_cases hzS : z ∈ S
      · simp [Set.indicator_of_mem hzS]
      · have hzA₂ : z ∉ A₂ := fun hA₂ ↦ hz ⟨hA₂, fun hA₁ ↦ hzS ⟨hA₁, hA₂⟩⟩
        rw [Set.indicator_of_notMem hzS, not_not.mp hzA₂]
    calc P {ω | X₁ ω + X₂ ω = x}
        = ∫⁻ z, μ₂ {x - z} ∂μ₁ := hprod
      _ = ∫⁻ z, S.indicator (fun z ↦ μ₂ {x - z}) z ∂μ₁ := lintegral_congr_ae hae
      _ = ∫⁻ z in S, μ₂ {x - z} ∂μ₁ := lintegral_indicator hS_count.measurableSet _
      _ = ∑' z : ↑S, μ₂ {x - z.1} * μ₁ {z.1} := lintegral_countable _ hS_count
      _ = ∑' z : ↑S, μ₁ {z.1} * μ₂ {x - z.1} := by simp_rw [mul_comm]
  have hP_self (Y Y' : Ω → ℝ) (hY : Measurable Y) (hY' : Measurable Y')
      (hYY' : ProbabilityTheory.IndepFun Y Y' P) (hid : ProbabilityTheory.IdentDistrib Y Y' P P) :
      P {ω | Y ω = Y' ω} = ∫⁻ z, (P.map Y) {z} ∂(P.map Y) := by
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {ω | Y ω = Y' ω} = (fun ω ↦ (Y ω, Y' ω)) ⁻¹' D from rfl,
      ← Measure.map_apply (hY.prodMk hY') hD,
      hYY'.map_prod_eq_prod_map_map hY.aemeasurable hY'.aemeasurable, hid.map_eq.symm,
      Measure.prod_apply hD]
    refine lintegral_congr fun z ↦ ?_
    congr 1; ext y; simp [D, eq_comm]
  have hP₁ : P {ω | X₁ ω = X₁' ω} = ∫⁻ z, μ₁ {z} ∂μ₁ := hP_self X₁ X₁' hX₁ hX₁' h11 hid1
  have hP₂ : P {ω | X₂ ω = X₂' ω} = ∫⁻ w, μ₂ {w} ∂μ₂ := hP_self X₂ X₂' hX₂ hX₂' h22 hid2
  let R : ℝ := Real.sqrt (P.real {ω | X₁ ω = X₁' ω}) * Real.sqrt (P.real {ω | X₂ ω = X₂' ω})
  have hR_nonneg : 0 ≤ R := by positivity
  have hfin_bound : ∀ F : Finset ↑S,
      ∑ z ∈ F, μ₁ {z.1} * μ₂ {x - z.1} ≤ ENNReal.ofReal R := by
    intro F
    have hsq_helper (μ : Measure ℝ) [IsFiniteMeasure μ] {g : ↑S → ℝ} (hg : Function.Injective g)
        {E : Set Ω} (hE : P E = ∫⁻ w, μ {w} ∂μ) :
        ∑ z ∈ F, μ.real {g z} ^ 2 ≤ P.real E := by
      let F' : Finset ℝ := F.image g
      have hsum_enn : ENNReal.ofReal (∑ z ∈ F, μ.real {g z} ^ 2) ≤ P E := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        have hterm (z : ↑S) : ENNReal.ofReal (μ.real {g z} ^ 2) = μ {g z} * μ {g z} := by
          rw [sq, ENNReal.ofReal_mul measureReal_nonneg, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ _)]
        simp_rw [hterm]
        have himg : ∑ w ∈ F', μ {w} * μ {w} = ∑ z ∈ F, μ {g z} * μ {g z} :=
          Finset.sum_image fun _ _ _ _ h ↦ hg h
        calc ∑ z ∈ F, μ {g z} * μ {g z}
            = ∑ w ∈ F', μ {w} * μ {w} := himg.symm
          _ = ∫⁻ w in F', μ {w} ∂μ := (lintegral_finset F' fun w ↦ μ {w}).symm
          _ ≤ ∫⁻ w, μ {w} ∂μ := setLIntegral_le_lintegral _ _
          _ = P E := hE.symm
      have hreal := ENNReal.toReal_mono (measure_ne_top P _) hsum_enn
      rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), ← measureReal_def]
        at hreal
    have hsq₁ : ∑ z ∈ F, μ₁.real {z.1} ^ 2 ≤ P.real {ω | X₁ ω = X₁' ω} :=
      hsq_helper μ₁ Subtype.val_injective hP₁
    have hsq₂ : ∑ z ∈ F, μ₂.real {x - z.1} ^ 2 ≤ P.real {ω | X₂ ω = X₂' ω} :=
      hsq_helper μ₂ (fun _ _ h ↦ Subtype.ext (by linarith)) hP₂
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun z ↦ μ₁.real {z.1}) (fun z ↦ μ₂.real {x - z.1})
    have hprod_le : (∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1}) ^ 2 ≤
        P.real {ω | X₁ ω = X₁' ω} * P.real {ω | X₂ ω = X₂' ω} :=
      hcs.trans
        (mul_le_mul hsq₁ hsq₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) measureReal_nonneg)
    have hsum_nonneg : 0 ≤ ∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1} :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    have hreal_le : ∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1} ≤ R := by
      calc ∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1}
          = Real.sqrt ((∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1}) ^ 2) :=
            (Real.sqrt_sq hsum_nonneg).symm
        _ ≤ Real.sqrt (P.real {ω | X₁ ω = X₁' ω} * P.real {ω | X₂ ω = X₂' ω}) :=
            Real.sqrt_le_sqrt hprod_le
        _ = R := Real.sqrt_mul measureReal_nonneg _
    calc ∑ z ∈ F, μ₁ {z.1} * μ₂ {x - z.1}
        = ∑ z ∈ F, ENNReal.ofReal (μ₁.real {z.1} * μ₂.real {x - z.1}) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top μ₁ _),
            ENNReal.ofReal_toReal (measure_ne_top μ₂ _)]
      _ = ENNReal.ofReal (∑ z ∈ F, μ₁.real {z.1} * μ₂.real {x - z.1}) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg
            measureReal_nonneg).symm
      _ ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal hreal_le
  have htsum_le : P {ω | X₁ ω + X₂ ω = x} ≤ ENNReal.ofReal R := by
    rw [hP_add, tsum_eq_iSup_sum]; exact iSup_le hfin_bound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum_le
  rwa [← measureReal_def, ENNReal.toReal_ofReal hR_nonneg] at hreal

/-- Self-difference corollary of `duplication_add`: `levyConc (X₁ - X₁') P 0 ≤ P(X₁ = X₁')`. -/
theorem duplication_self_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₁' : Ω → ℝ} (hX₁ : Measurable X₁) (hX₁' : Measurable X₁')
    (h11 : ProbabilityTheory.IndepFun X₁ X₁' P)
    (hid1 : ProbabilityTheory.IdentDistrib X₁ X₁' P P) :
    ProbabilityTheory.levyConc (fun ω ↦ X₁ ω - X₁' ω) P 0 ≤ P.real {ω | X₁ ω = X₁' ω} := by
  have hadd := duplication_add hX₁ hX₁'.neg hX₁' hX₁.neg h11.neg_right h11
    (h11.symm.neg_left).neg_right hid1 (hid1.symm.comp measurable_neg)
  have hset : {ω | (-X₁') ω = (-X₁) ω} = {ω | X₁ ω = X₁' ω} := by ext ω; simp [eq_comm]
  have hdiff : (fun ω ↦ X₁ ω + (-X₁') ω) = fun ω ↦ X₁ ω - X₁' ω := by
    ext ω; simp [sub_eq_add_neg]
  rw [hdiff, hset, Real.mul_self_sqrt measureReal_nonneg] at hadd
  exact hadd

end Duplication

/-! ### 3. Relative Halász Zero Bound -/

section RelativeHalaszZero

/-- Explicit universal constant `√3 * kestenPointConst` in `relative_halasz_0`. -/
def relHalaszZeroConst : ℝ := Real.sqrt 3 * ProbabilityTheory.kestenPointConst

/-- Definitional unfolding of `relHalaszZeroConst`. -/
theorem relHalaszZeroConst_def :
    relHalaszZeroConst = Real.sqrt 3 * ProbabilityTheory.kestenPointConst := by rfl

/-- `relHalaszZeroConst` is strictly positive. -/
theorem relHalaszZeroConst_pos : 0 < relHalaszZeroConst := by
  rw [relHalaszZeroConst_def]
  exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) ProbabilityTheory.kestenPointConst_pos

private lemma duplication_disjoint_sums {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {X X' : ι → Ω → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    {I₁ I₂ : Finset ι} (hI_disj : Disjoint I₁ I₂) :
    ProbabilityTheory.levyConc (fun ω ↦ ∑ i ∈ I₁ ∪ I₂, X i ω) P 0 ≤
      Real.sqrt (P.real {ω | ∑ i ∈ I₁, X i ω = ∑ i ∈ I₁, X' i ω}) *
        Real.sqrt (P.real {ω | ∑ i ∈ I₂, X i ω = ∑ i ∈ I₂, X' i ω}) := by
  let Y₁ : Ω → ℝ := fun ω ↦ ∑ i ∈ I₁, X i ω
  let Y₂ : Ω → ℝ := fun ω ↦ ∑ i ∈ I₂, X i ω
  let Y₁' : Ω → ℝ := fun ω ↦ ∑ i ∈ I₁, X' i ω
  let Y₂' : Ω → ℝ := fun ω ↦ ∑ i ∈ I₂, X' i ω
  have hY_sum : (fun ω ↦ ∑ i ∈ I₁ ∪ I₂, X i ω) = fun ω ↦ Y₁ ω + Y₂ ω := by
    ext ω; exact Finset.sum_union hI_disj
  have hf_meas : ∀ z : ι ⊕ ι, Measurable (Sum.elim X X' z) :=
    fun z ↦ Sum.rec (fun i ↦ hX i) (fun i ↦ hX' i) z
  have h12 : ProbabilityTheory.IndepFun Y₁ Y₂ P := by
    refine indepFun_of_disjoint_blocks (B₁ := I₁.image Sum.inl) (B₂ := I₂.image Sum.inl)
      h_indep hf_meas ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro z hz₁ hz₂
      simp only [Finset.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨i₁, hi₁, rfl⟩; rcases hz₂ with ⟨i₂, hi₂, heq⟩
      exact Finset.disjoint_left.mp hI_disj hi₁ (Sum.inl.inj heq ▸ hi₂)
    · exact measurable_sum_of_biSup I₁ fun i hi ↦ measurable_biSup_comap (i := Sum.inl i)
        (I₁.image Sum.inl) (Finset.mem_image_of_mem Sum.inl hi)
    · exact measurable_sum_of_biSup I₂ fun i hi ↦ measurable_biSup_comap (i := Sum.inl i)
        (I₂.image Sum.inl) (Finset.mem_image_of_mem Sum.inl hi)
  have hcopy_indep (I : Finset ι) :
      ProbabilityTheory.IndepFun (fun ω ↦ ∑ i ∈ I, X i ω) (fun ω ↦ ∑ i ∈ I, X' i ω) P := by
    refine indepFun_of_disjoint_blocks (B₁ := I.image Sum.inl) (B₂ := I.image Sum.inr)
      h_indep hf_meas ?_ ?_ ?_
    · rw [Finset.disjoint_left]; intro z hz₁ hz₂
      simp only [Finset.mem_image] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, rfl⟩; rcases hz₂ with ⟨_, _, heq⟩; cases heq
    · exact measurable_sum_of_biSup I fun i hi ↦ measurable_biSup_comap (i := Sum.inl i)
        (I.image Sum.inl) (Finset.mem_image_of_mem Sum.inl hi)
    · exact measurable_sum_of_biSup I fun i hi ↦ measurable_biSup_comap (i := Sum.inr i)
        (I.image Sum.inr) (Finset.mem_image_of_mem Sum.inr hi)
  rw [hY_sum]
  exact duplication_add (Finset.measurable_sum _ fun i _ ↦ hX i)
    (Finset.measurable_sum _ fun i _ ↦ hX i) (Finset.measurable_sum _ fun i _ ↦ hX' i)
    (Finset.measurable_sum _ fun i _ ↦ hX' i) h12 (hcopy_indep I₁) (hcopy_indep I₂)
    (identDistrib_sum h_indep hX hX' hid I₁) (identDistrib_sum h_indep hX hX' hid I₂)

private lemma prob_sum_eq_sum_copy_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    {I : Finset (Fin n)} (hI_card : I.card = k)
    (hI_good : ∀ i ∈ I, P.real {ω | X i ω = X' i ω} ≤ p) :
    P.real {ω | ∑ i ∈ I, X i ω = ∑ i ∈ I, X' i ω} ≤
      ProbabilityTheory.kestenPointConst * (p / Real.sqrt ((1 - p) * k)) := by
  classical
  let e : Fin k ≃ I := (Fintype.equivFinOfCardEq (by simp [hI_card])).symm
  let Z : Fin k → Ω → ℝ := fun j ω ↦ X (e j).1 ω - X' (e j).1 ω
  have hsum_Z (ω : Ω) : ∑ j : Fin k, Z j ω = ∑ i ∈ I, (X i ω - X' i ω) :=
    (Equiv.sum_comp e fun i : I ↦ X i.1 ω - X' i.1 ω).trans
      (Finset.sum_coe_sort I fun i ↦ X i ω - X' i ω)
  have hset_eq : {ω | ∑ i ∈ I, X i ω = ∑ i ∈ I, X' i ω} = {ω | ∑ j : Fin k, Z j ω = 0} := by
    ext ω; simp only [Set.mem_ofPred_eq, hsum_Z, Finset.sum_sub_distrib, sub_eq_zero]
  let B : Fin k → Finset (Fin n ⊕ Fin n) := fun j ↦ {Sum.inl (e j).1, Sum.inr (e j).1}
  have hB_disj : Pairwise (Disjoint on B) := by
    intro j₁ j₂ hne
    have hval_ne : (e j₁).1 ≠ (e j₂).1 := fun h ↦ hne (e.injective (Subtype.ext h))
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hz₁ hz₂
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hz₁ hz₂
    rcases hz₁ with rfl | rfl <;> rcases hz₂ with h | h
    · exact hval_ne (Sum.inl.inj h)
    · cases h
    · cases h
    · exact hval_ne (Sum.inr.inj h)
  have hf_meas : ∀ z : Fin n ⊕ Fin n, Measurable (Sum.elim X X' z) :=
    fun z ↦ Sum.rec (fun i ↦ hX i) (fun i ↦ hX' i) z
  have hZ_indep : ProbabilityTheory.iIndepFun Z P :=
    iIndepFun_of_disjoint_blocks h_indep hf_meas hB_disj fun j ↦
      measurable_sub_of_biSup (measurable_biSup_comap (i := Sum.inl (e j).1) (B j) (by simp [B]))
        (measurable_biSup_comap (i := Sum.inr (e j).1) (B j) (by simp [B]))
  have hZ_conc : ∀ j : Fin k, ProbabilityTheory.levyConc (Z j) P 0 ≤ p := fun j ↦
    (duplication_self_sub (hX _) (hX' _)
      (h_indep.indepFun (i := Sum.inl (e j).1) (j := Sum.inr (e j).1) (by simp))
      (hid _)).trans (hI_good _ (e j).2)
  rw [hset_eq]
  exact (ProbabilityTheory.measureReal_eq_le_levyConc_zero _ P 0).trans
    (hZ_indep.levyConc_zero_sum_le hk hp₀ hp₁ (fun j ↦ (hX _).sub (hX' _)) hZ_conc)

/-- **Relative Halász zero bound** (`cor:relative-halasz-0`): if at least `m ≥ 2` coordinates
satisfy `P(X_i = X_i') ≤ p`, then
`levyConc (∑ X_i) P 0 ≤ relHalaszZeroConst * (p / √((1 - p) * m))`. -/
theorem relative_halasz_0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    (hgood : m ≤ (Finset.univ.filter fun i : Fin n ↦ P.real {ω | X i ω = X' i ω} ≤ p).card) :
    ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
      relHalaszZeroConst * (p / Real.sqrt ((1 - p) * m)) := by
  classical
  let k : ℕ := m / 2
  have hk₁ : 1 ≤ k := Nat.div_pos hm (by omega)
  have hm_le_3k : (m : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show m ≤ 3 * k by omega)
  let G : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ P.real {ω | X i ω = X' i ω} ≤ p
  have hG_card : m ≤ G.card := hgood
  obtain ⟨I₁, hI₁_sub, hI₁_card⟩ := Finset.exists_subset_card_eq (show k ≤ G.card by omega)
  have hG_sdiff_card : k ≤ (G \ I₁).card := by
    rw [Finset.card_sdiff_of_subset hI₁_sub, hI₁_card]; omega
  obtain ⟨I₂, hI₂_sdiff, hI₂_card⟩ := Finset.exists_subset_card_eq hG_sdiff_card
  have hI₂_sub : I₂ ⊆ G := hI₂_sdiff.trans Finset.sdiff_subset
  have hI_disj : Disjoint I₁ I₂ :=
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ (Finset.mem_sdiff.mp (hI₂_sdiff hi₂)).2 hi₁
  have hX_indep : ProbabilityTheory.iIndepFun X P :=
    ProbabilityTheory.iIndepFun.precomp (f := Sum.elim X X') Sum.inl_injective h_indep
  have hmono := anticoncentration_monotonicity_sum hX_indep (Finset.subset_univ (I₁ ∪ I₂))
    fun i _ ↦ hX i
  have hdup := duplication_disjoint_sums h_indep hX hX' hid hI_disj
  have hb₁ := prob_sum_eq_sum_copy_le hk₁ hp₀ hp₁ h_indep hX hX' hid hI₁_card
    fun i hi ↦ (Finset.mem_filter.mp (hI₁_sub hi)).2
  have hb₂ := prob_sum_eq_sum_copy_le hk₁ hp₀ hp₁ h_indep hX hX' hid hI₂_card
    fun i hi ↦ (Finset.mem_filter.mp (hI₂_sub hi)).2
  let B : ℝ := ProbabilityTheory.kestenPointConst * (p / Real.sqrt ((1 - p) * k))
  have hB_nonneg : 0 ≤ B := by
    have : 0 ≤ ProbabilityTheory.kestenPointConst := ProbabilityTheory.kestenPointConst_pos.le
    positivity
  have hsqrt_prod :
      Real.sqrt (P.real {ω | ∑ i ∈ I₁, X i ω = ∑ i ∈ I₁, X' i ω}) *
          Real.sqrt (P.real {ω | ∑ i ∈ I₂, X i ω = ∑ i ∈ I₂, X' i ω}) ≤
        B :=
    (mul_le_mul (Real.sqrt_le_sqrt hb₁) (Real.sqrt_le_sqrt hb₂) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hB_nonneg)
  have hsqrt_cmp : Real.sqrt ((1 - p) * m) ≤ Real.sqrt 3 * Real.sqrt ((1 - p) * k) := by
    have h1p_nonneg : 0 ≤ 1 - p := by linarith
    have hk_nonneg : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    calc Real.sqrt ((1 - p) * m)
        ≤ Real.sqrt (3 * ((1 - p) * k)) := Real.sqrt_le_sqrt (by nlinarith)
      _ = Real.sqrt 3 * Real.sqrt ((1 - p) * k) := Real.sqrt_mul (by norm_num) _
  have hden_pos : 0 < Real.sqrt ((1 - p) * m) :=
    Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity))
  have hB_le : B ≤ relHalaszZeroConst * (p / Real.sqrt ((1 - p) * m)) := by
    have hinv : 1 / Real.sqrt ((1 - p) * k) ≤ Real.sqrt 3 / Real.sqrt ((1 - p) * m) := by
      have hsqrt_k_pos : 0 < Real.sqrt ((1 - p) * k) :=
        Real.sqrt_pos.mpr (mul_pos (by linarith) (by positivity))
      rw [div_le_div_iff₀ hsqrt_k_pos hden_pos, one_mul]
      exact hsqrt_cmp
    calc B = ProbabilityTheory.kestenPointConst * p * (1 / Real.sqrt ((1 - p) * k)) := by
          dsimp [B]; ring
      _ ≤ ProbabilityTheory.kestenPointConst * p * (Real.sqrt 3 / Real.sqrt ((1 - p) * m)) :=
          mul_le_mul_of_nonneg_left hinv
            (mul_nonneg ProbabilityTheory.kestenPointConst_pos.le hp₀.le)
      _ = relHalaszZeroConst * (p / Real.sqrt ((1 - p) * m)) := by
          rw [relHalaszZeroConst_def]; ring
  exact (hmono.trans hdup).trans (hsqrt_prod.trans hB_le)

end RelativeHalaszZero

/-! ### 4. Relative Halász Theorem -/

section RelativeHalasz

/-- Explicit universal constant `8 * kestenPointConst` in `relative_halasz` and
`relative_halasz_avg`. -/
def relHalaszConst : ℝ := 8 * ProbabilityTheory.kestenPointConst

/-- Definitional unfolding of `relHalaszConst`. -/
theorem relHalaszConst_def : relHalaszConst = 8 * ProbabilityTheory.kestenPointConst := by rfl

/-- `relHalaszConst` is strictly positive. -/
theorem relHalaszConst_pos : 0 < relHalaszConst := by
  rw [relHalaszConst_def]
  exact mul_pos (by norm_num) ProbabilityTheory.kestenPointConst_pos

/-- Average of `P(∑_{i ∈ K} (X_i - X_i') = 0)` over all `k`-element subsets `K ⊆ Fin n`. -/
def subsetDiffCollisionAvg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (k : ℕ) (X X' : Fin n → Ω → ℝ) : ℝ :=
  (∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    P.real {ω | ∑ i ∈ K, (X i ω - X' i ω) = 0}) / (n.choose k : ℝ)

/-- Definitional unfolding of `subsetDiffCollisionAvg`. -/
theorem subsetDiffCollisionAvg_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (k : ℕ) (X X' : Fin n → Ω → ℝ) :
    subsetDiffCollisionAvg P k X X' =
      (∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        P.real {ω | ∑ i ∈ K, (X i ω - X' i ω) = 0}) / (n.choose k : ℝ) := by rfl

/-- `subsetDiffCollisionAvg` is always nonnegative. -/
theorem subsetDiffCollisionAvg_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (k : ℕ) (X X' : Fin n → Ω → ℝ) :
    0 ≤ subsetDiffCollisionAvg P k X X' := by
  rw [subsetDiffCollisionAvg_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Nat.cast_nonneg _)

/-- For a probability measure `P`, `subsetDiffCollisionAvg P k X X' ≤ 1`. -/
theorem subsetDiffCollisionAvg_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n : ℕ} (k : ℕ) (X X' : Fin n → Ω → ℝ) :
    subsetDiffCollisionAvg P k X X' ≤ 1 := by
  rw [subsetDiffCollisionAvg_def]
  have hsum : ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      P.real {ω | ∑ i ∈ K, (X i ω - X' i ω) = 0} ≤ (n.choose k : ℝ) :=
    calc ∑ K ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            P.real {ω | ∑ i ∈ K, (X i ω - X' i ω) = 0}
        ≤ ∑ _K ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ ↦ probReal_le_one' _
      _ = (n.choose k : ℝ) := by simp
  exact div_le_one_of_le₀ hsum (Nat.cast_nonneg _)

private lemma exists_perm_map_eq {n : ℕ} (S₀ S : Finset (Fin n)) (hcard : S₀.card = S.card) :
    ∃ τ : Equiv.Perm (Fin n), S₀.map τ.toEmbedding = S := by
  have hc₁ : Fintype.card {x : Fin n // x ∈ S₀} = Fintype.card {x : Fin n // x ∈ S} := by
    simpa using hcard
  have hc₂ : Fintype.card {x : Fin n // x ∉ S₀} = Fintype.card {x : Fin n // x ∉ S} := by
    simp [Fintype.card_subtype_compl, hcard]
  let e₁ := Fintype.equivOfCardEq hc₁
  let e₂ := Fintype.equivOfCardEq hc₂
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₀)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S)))
  refine ⟨τ, ?_⟩
  ext y
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hτ : τ x = (e₁ ⟨x, hx⟩).1 := by
      simp [τ, Equiv.sumCompl_symm_apply_of_pos hx]
    rw [hτ]; exact (e₁ ⟨x, hx⟩).2
  · intro hy
    let p := e₁.symm ⟨y, hy⟩
    refine ⟨p.1, p.2, ?_⟩
    have hτ : τ p.1 = (e₁ p).1 := by simp [τ, Equiv.sumCompl_symm_apply_of_pos p.2]
    rw [hτ]; simp [p]

private lemma sum_perm_map_finset {n k : ℕ} (S₀ : Finset (Fin n)) (hS₀ : S₀.card = k)
    (hkn : k ≤ n) (f : Finset (Fin n) → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f (S₀.map σ.toEmbedding) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n.choose k : ℝ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, f S := by
  classical
  let P_k : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), S₀.map σ.toEmbedding ∈ P_k :=
    fun σ _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simpa using hS₀⟩
  let fib : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun S ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ S₀.map σ.toEmbedding = S
  have hfib_eq : ∀ S ∈ P_k, (fib S).card = (fib S₀).card := by
    intro S hS
    have hS_card : S.card = k := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨τ, hτ⟩ := exists_perm_map_eq S₀ S (hS₀.trans hS_card.symm)
    refine Finset.card_bij (fun σ _ ↦ τ⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      have hσ_eq : S₀.map σ.toEmbedding = S := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hmem : σ x ∈ S := hσ_eq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩
        rw [← hτ, Finset.mem_map] at hmem
        rcases hmem with ⟨z, hz, hz_eq⟩; simpa [← hz_eq] using hz
      · intro hy
        have hmem : τ y ∈ S := hτ ▸ Finset.mem_map.mpr ⟨y, hy, rfl⟩
        rw [← hσ_eq, Finset.mem_map] at hmem
        rcases hmem with ⟨x, hx, hx_eq⟩
        exact ⟨x, hx, by simp [show σ x = τ y from hx_eq]⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro σ hσ
      have hσ_eq : S₀.map σ.toEmbedding = S₀ := (Finset.mem_filter.mp hσ).2
      refine ⟨τ * σ, ?_, by simp⟩
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.Perm.coe_mul, comp_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hτ ▸ Finset.mem_map.mpr ⟨σ x, hσ_eq ▸ Finset.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
      · intro hy
        rw [← hτ, Finset.mem_map] at hy; rcases hy with ⟨z, hz, rfl⟩
        rw [← hσ_eq, Finset.mem_map] at hz; rcases hz with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have hgroup (g : Finset (Fin n) → ℝ) :
      ∑ σ : Equiv.Perm (Fin n), g (S₀.map σ.toEmbedding) =
        ∑ S ∈ P_k, ((fib S).card : ℝ) * g S := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps fun σ ↦ g (S₀.map σ.toEmbedding)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hconst : ∑ σ ∈ fib S, g (S₀.map σ.toEmbedding) = ∑ _σ ∈ fib S, g S :=
      Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_tot :
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) = (n.choose k : ℝ) * ((fib S₀).card : ℝ) := by
    have h1 := hgroup (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    have h2 : ∑ S ∈ P_k, ((fib S).card : ℝ) = ∑ _S ∈ P_k, ((fib S₀).card : ℝ) :=
      Finset.sum_congr rfl fun S hS ↦ by rw [hfib_eq S hS]
    rw [h2, Finset.sum_const, nsmul_eq_mul] at h1
    simpa [P_k] using h1
  have hchoose_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hfib_val : ((fib S₀).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n.choose k : ℝ) := by
    field_simp [hchoose_pos.ne']; linarith [hcard_tot]
  rw [hgroup f]
  calc ∑ S ∈ P_k, ((fib S).card : ℝ) * f S
      = ∑ S ∈ P_k, ((fib S₀).card : ℝ) * f S :=
        Finset.sum_congr rfl fun S hS ↦ by rw [hfib_eq S hS]
    _ = ((fib S₀).card : ℝ) * ∑ S ∈ P_k, f S := (Finset.mul_sum _ _ _).symm
    _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n.choose k : ℝ)) * ∑ S ∈ P_k, f S := by
        rw [hfib_val]

/-- **Relative Halász theorem (deterministic subset-average form)** (`lem:relative-halasz`):
for `1 ≤ k`, `4 * k < n`, and `subsetDiffCollisionAvg P k X X' < 1 - 4 * k / n`,
`levyConc (∑ X_i) P 0 ≤ relHalaszConst * √(k / n) * (ρAvg / (1 - ρAvg))`. -/
theorem relative_halasz_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : 4 * k < n)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    (hρ : subsetDiffCollisionAvg P k X X' < 1 - 4 * (k : ℝ) / n) :
    ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
      relHalaszConst * Real.sqrt ((k : ℝ) / n) *
        (subsetDiffCollisionAvg P k X X' / (1 - subsetDiffCollisionAvg P k X X')) := by
  classical
  let h : ℕ := n / k
  have hk_pos : 0 < k := hk₁
  have hh_ge : 4 ≤ h := (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
  have hhk_le : h * k ≤ n := Nat.div_mul_le_self n k
  have hn_lt : n < (h + 1) * k := by
    have hdiv : h * k + n % k = n := by dsimp [h]; rw [mul_comm]; exact Nat.div_add_mod n k
    have hmod := Nat.mod_lt n hk_pos
    nlinarith
  have hk_le_n : k ≤ n := by omega
  let I₀ : Fin h → Finset (Fin n) := fun j ↦
    (Finset.univ : Finset (Fin k)).map
      ⟨fun t ↦ ⟨j.1 * k + t.1, by have := j.isLt; have := t.isLt; nlinarith⟩,
        fun t₁ t₂ ht ↦ Fin.ext (by
          have hval : j.1 * k + t₁.1 = j.1 * k + t₂.1 := congrArg Fin.val ht; omega)⟩
  have hI₀_card : ∀ j : Fin h, (I₀ j).card = k := fun j ↦ by simp [I₀]
  have hI₀_disj : Pairwise (Disjoint on I₀) := by
    intro j₁ j₂ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [I₀, Finset.mem_map, Finset.mem_univ, true_and] at hx₁ hx₂
    rcases hx₁ with ⟨t₁, ht₁⟩; rcases hx₂ with ⟨t₂, ht₂⟩
    have hval : j₁.1 * k + t₁.1 = j₂.1 * k + t₂.1 := congrArg Fin.val (ht₁.trans ht₂.symm)
    rcases lt_trichotomy j₁.1 j₂.1 with hlt | heq | hgt
    · have : j₁.1 * k + t₁.1 < j₂.1 * k := by have := t₁.isLt; nlinarith
      omega
    · exact hne (Fin.ext heq)
    · have : j₂.1 * k + t₂.1 < j₁.1 * k := by have := t₂.isLt; nlinarith
      omega
  let block : Equiv.Perm (Fin n) → Fin h → Finset (Fin n) :=
    fun σ j ↦ (I₀ j).map σ.toEmbedding
  have hblock_disj : ∀ σ, Pairwise (Disjoint on block σ) := by
    intro σ j₁ j₂ hne
    dsimp [Function.onFun, block]; rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx₁ hx₂
    rcases hx₁ with ⟨a₁, ha₁, rfl⟩; rcases hx₂ with ⟨a₂, ha₂, ha_eq⟩
    exact Finset.disjoint_left.mp (hI₀_disj hne) ha₁ (σ.injective ha_eq ▸ ha₂)
  let ρ : Finset (Fin n) → ℝ := fun S ↦ P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}
  let ρAvg : ℝ := subsetDiffCollisionAvg P k X X'
  have hρAvg_nonneg : 0 ≤ ρAvg := subsetDiffCollisionAvg_nonneg P k X X'
  have hsum_perm :
      ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin h, ρ (block σ j) =
        ∑ _σ : Equiv.Perm (Fin n), ((h : ℝ) * ρAvg) := by
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin h, ∑ σ : Equiv.Perm (Fin n), ρ (block σ j) =
        (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ρAvg := by
      intro j
      dsimp [block, ρAvg]
      rw [sum_perm_map_finset (I₀ j) (hI₀_card j) hk_le_n ρ, subsetDiffCollisionAvg_def]
      dsimp [ρ]
      have hchoose_ne : (n.choose k : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.choose_pos hk_le_n)).ne'
      field_simp [hchoose_ne]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hperm_ne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨σ, -, hσ_le⟩ := Finset.exists_le_of_sum_le hperm_ne hsum_perm.le
  rcases hρAvg_nonneg.eq_or_lt with hρ_zero | hρ_pos
  · have hsum_zero : ∑ j : Fin h, ρ (block σ j) = 0 := by
      have h1 : ∑ j : Fin h, ρ (block σ j) ≤ 0 := by simpa [← hρ_zero] using hσ_le
      have h2 : 0 ≤ ∑ j : Fin h, ρ (block σ j) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
      linarith
    have hj_zero : ∀ j : Fin h, ρ (block σ j) = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ measureReal_nonneg)).mp hsum_zero j
        (Finset.mem_univ j)
    let j₀ : Fin h := ⟨0, by omega⟩; let j₁ : Fin h := ⟨1, by omega⟩
    have hj_ne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
    have hX_indep : ProbabilityTheory.iIndepFun X P :=
      ProbabilityTheory.iIndepFun.precomp (f := Sum.elim X X') Sum.inl_injective h_indep
    have hmono := anticoncentration_monotonicity_sum hX_indep
      (Finset.subset_univ (block σ j₀ ∪ block σ j₁)) fun i _ ↦ hX i
    have hdup := duplication_disjoint_sums h_indep hX hX' hid (hblock_disj σ hj_ne)
    have hI_eq_zero (j : Fin h) :
        P.real {ω | ∑ i ∈ block σ j, X i ω = ∑ i ∈ block σ j, X' i ω} = 0 := by
      have hset : {ω | ∑ i ∈ block σ j, X i ω = ∑ i ∈ block σ j, X' i ω} =
          {ω | ∑ i ∈ block σ j, (X i ω - X' i ω) = 0} := by
        ext ω; simp [Finset.sum_sub_distrib, sub_eq_zero]
      rw [hset]; exact hj_zero j
    have hconc_zero : ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤ 0 := by
      have hprod0 : Real.sqrt (P.real {ω | ∑ i ∈ block σ j₀, X i ω = ∑ i ∈ block σ j₀, X' i ω}) *
          Real.sqrt (P.real {ω | ∑ i ∈ block σ j₁, X i ω = ∑ i ∈ block σ j₁, X' i ω}) = 0 := by
        simp [hI_eq_zero]
      exact (hmono.trans hdup).trans_eq hprod0
    have hrhs_nonneg : 0 ≤ relHalaszConst * Real.sqrt ((k : ℝ) / n) * (ρAvg / (1 - ρAvg)) := by
      have hrel_pos : 0 ≤ relHalaszConst := relHalaszConst_pos.le
      have hlam_pos : 0 ≤ 1 - ρAvg := by linarith [subsetDiffCollisionAvg_le_one P k X X']
      positivity
    exact hconc_zero.trans hrhs_nonneg
  · let lam : ℝ := 1 - ρAvg
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlam_gt : 4 * (k : ℝ) / n < lam := by dsimp [lam]; linarith [hρ]
    have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam_gt
    have hlam_lt : lam < 1 := by dsimp [lam]; linarith [hρ_pos]
    let p : ℝ := (1 - lam) / (1 - lam / 2)
    have hden_p_pos : 0 < 1 - lam / 2 := by linarith
    have hp_pos : 0 < p := div_pos (by linarith) hden_p_pos
    have hp_lt_one : p < 1 := (div_lt_one hden_p_pos).mpr (by linarith)
    let J : Finset (Fin h) := Finset.univ.filter fun j : Fin h ↦ ρ (block σ j) < p
    have hJ_card_lb : (lam / 2) * (h : ℝ) ≤ (J.card : ℝ) := by
      have hbad : ((Finset.univ \ J).card : ℝ) * p ≤ (h : ℝ) * (1 - lam) :=
        calc ((Finset.univ \ J).card : ℝ) * p
            = ∑ _j ∈ Finset.univ \ J, p := by simp [nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.univ \ J, ρ (block σ j) := Finset.sum_le_sum fun j hj ↦ by
              have hj' := (Finset.mem_sdiff.mp hj).2
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj'
              exact hj'
          _ ≤ ∑ j : Fin h, ρ (block σ j) := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.subset_univ _) fun _ _ _ ↦ measureReal_nonneg
          _ ≤ (h : ℝ) * (1 - lam) := by simpa [lam, ρAvg] using hσ_le
      have hcard_sdiff : ((Finset.univ \ J).card : ℝ) = (h : ℝ) - (J.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.cast_sub (by simpa using Finset.card_le_univ J)]
      rw [hcard_sdiff] at hbad
      have h1lam_pos : 0 < 1 - lam := by linarith
      have hdiv : ((h : ℝ) - (J.card : ℝ)) / (1 - lam / 2) ≤ (h : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hbad (inv_nonneg.mpr h1lam_pos.le)
        have hlhs : ((h : ℝ) - (J.card : ℝ)) * p * (1 - lam)⁻¹ =
            ((h : ℝ) - (J.card : ℝ)) / (1 - lam / 2) := by
          dsimp [p]; field_simp [h1lam_pos.ne', hden_p_pos.ne']
        have hrhs : (h : ℝ) * (1 - lam) * (1 - lam)⁻¹ = (h : ℝ) := by
          field_simp [h1lam_pos.ne']
        rwa [hlhs, hrhs] at hmul
      linarith [(div_le_iff₀ hden_p_pos).mp hdiv]
    have hn_lt_2hk : (n : ℝ) < 2 * (h : ℝ) * (k : ℝ) := by
      exact_mod_cast (show n < 2 * h * k by nlinarith [hn_lt, hh_ge])
    have h2_div_h_lt : 2 / (h : ℝ) < lam := by
      have hh_pos : (0 : ℝ) < h := by positivity
      have h1 : 2 / (h : ℝ) < 4 * (k : ℝ) / n := by
        rw [div_lt_div_iff₀ hh_pos hn_pos]; nlinarith [hn_lt_2hk]
      exact h1.trans hlam_gt
    have hJ_ge_2 : 2 ≤ J.card := by
      have hh_pos : (0 : ℝ) < h := by positivity
      have h1_lt : (1 : ℝ) < (J.card : ℝ) := by
        have hmul : 1 < (lam / 2) * (h : ℝ) := by linarith [(div_lt_iff₀ hh_pos).mp h2_div_h_lt]
        exact hmul.trans_le hJ_card_lb
      have h1_nat : 1 < J.card := by exact_mod_cast h1_lt
      omega
    let Y : Fin h → Ω → ℝ := fun j ω ↦ ∑ i ∈ block σ j, X i ω
    let Y' : Fin h → Ω → ℝ := fun j ω ↦ ∑ i ∈ block σ j, X' i ω
    let B : Fin h ⊕ Fin h → Finset (Fin n ⊕ Fin n) :=
      Sum.elim (fun j ↦ (block σ j).image Sum.inl) (fun j ↦ (block σ j).image Sum.inr)
    have hB_disj : Pairwise (Disjoint on B) := by
      intro z₁ z₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w hw₁ hw₂
      rcases z₁ with j₁ | j₁ <;> rcases z₂ with j₂ | j₂
      · simp only [B, Sum.elim_inl, Finset.mem_image] at hw₁ hw₂
        rcases hw₁ with ⟨i₁, hi₁, rfl⟩; rcases hw₂ with ⟨i₂, hi₂, heq⟩
        exact Finset.disjoint_left.mp (hblock_disj σ (fun h ↦ hne (congrArg Sum.inl h)))
          hi₁ (Sum.inl.inj heq ▸ hi₂)
      · simp only [B, Sum.elim_inl, Sum.elim_inr, Finset.mem_image] at hw₁ hw₂
        rcases hw₁ with ⟨_, _, rfl⟩; rcases hw₂ with ⟨_, _, heq⟩; cases heq
      · simp only [B, Sum.elim_inl, Sum.elim_inr, Finset.mem_image] at hw₁ hw₂
        rcases hw₁ with ⟨_, _, rfl⟩; rcases hw₂ with ⟨_, _, heq⟩; cases heq
      · simp only [B, Sum.elim_inr, Finset.mem_image] at hw₁ hw₂
        rcases hw₁ with ⟨i₁, hi₁, rfl⟩; rcases hw₂ with ⟨i₂, hi₂, heq⟩
        exact Finset.disjoint_left.mp (hblock_disj σ (fun h ↦ hne (congrArg Sum.inr h)))
          hi₁ (Sum.inr.inj heq ▸ hi₂)
    have hf_meas : ∀ z : Fin n ⊕ Fin n, Measurable (Sum.elim X X' z) :=
      fun z ↦ Sum.rec (fun i ↦ hX i) (fun i ↦ hX' i) z
    have hYY'_indep : ProbabilityTheory.iIndepFun (Sum.elim Y Y') P := by
      refine iIndepFun_of_disjoint_blocks h_indep hf_meas hB_disj fun z ↦ ?_
      rcases z with j | j
      · exact measurable_sum_of_biSup (block σ j) fun i hi ↦
          measurable_biSup_comap (i := Sum.inl i) (B (Sum.inl j))
            (Finset.mem_image_of_mem Sum.inl hi)
      · exact measurable_sum_of_biSup (block σ j) fun i hi ↦
          measurable_biSup_comap (i := Sum.inr i) (B (Sum.inr j))
            (Finset.mem_image_of_mem Sum.inr hi)
    have hgood_Y : J.card ≤
        (Finset.univ.filter fun j : Fin h ↦ P.real {ω | Y j ω = Y' j ω} ≤ p).card := by
      refine Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hset : {ω | Y j ω = Y' j ω} = {ω | ∑ i ∈ block σ j, (X i ω - X' i ω) = 0} := by
        ext ω; simp [Y, Y', Finset.sum_sub_distrib, sub_eq_zero]
      rw [hset]; exact (Finset.mem_filter.mp hj).2.le
    have hrel0 := relative_halasz_0 hJ_ge_2 hp_pos hp_lt_one hYY'_indep
      (fun j ↦ Finset.measurable_sum _ fun i _ ↦ hX i)
      (fun j ↦ Finset.measurable_sum _ fun i _ ↦ hX' i)
      (fun j ↦ identDistrib_sum h_indep hX hX' hid (block σ j)) hgood_Y
    have hX_indep : ProbabilityTheory.iIndepFun X P :=
      ProbabilityTheory.iIndepFun.precomp (f := Sum.elim X X') Sum.inl_injective h_indep
    have hmono : ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
        ProbabilityTheory.levyConc (fun ω ↦ ∑ j : Fin h, Y j ω) P 0 := by
      have hsum_eq : (fun ω ↦ ∑ j : Fin h, Y j ω) =
          fun ω ↦ ∑ i ∈ Finset.univ.biUnion (block σ), X i ω := by
        ext ω; exact (Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hblock_disj σ hne).symm
      rw [hsum_eq]
      exact anticoncentration_monotonicity_sum hX_indep (Finset.subset_univ _) fun i _ ↦ hX i
    have hp_le : p ≤ 2 * (1 - lam) := by
      dsimp [p]; rw [div_le_iff₀ hden_p_pos]; nlinarith [show 0 ≤ 1 - lam by linarith]
    have h1p_ge : lam / 2 ≤ 1 - p := by
      have h2lam : 2 - lam ≠ 0 := by linarith
      have h1p_eq : 1 - p = (lam / 2) / (1 - lam / 2) := by
        dsimp [p]; field_simp [h2lam]; ring
      rw [h1p_eq, le_div_iff₀ hden_p_pos]
      nlinarith [show 1 - lam / 2 ≤ 1 by linarith]
    have hden_sqrt : (lam / 2) * Real.sqrt h ≤ Real.sqrt ((1 - p) * J.card) := by
      have hsq_le : ((lam / 2) ^ 2) * (h : ℝ) ≤ (1 - p) * (J.card : ℝ) :=
        calc ((lam / 2) ^ 2) * (h : ℝ)
            = (lam / 2) * ((lam / 2) * (h : ℝ)) := by ring
          _ ≤ (1 - p) * (J.card : ℝ) :=
              mul_le_mul h1p_ge hJ_card_lb (by positivity) (by linarith)
      calc (lam / 2) * Real.sqrt h
          = Real.sqrt ((lam / 2) ^ 2) * Real.sqrt h := by rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (((lam / 2) ^ 2) * (h : ℝ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ ≤ Real.sqrt ((1 - p) * (J.card : ℝ)) := Real.sqrt_le_sqrt hsq_le
    have hh_pos : (0 : ℝ) < h := by positivity
    have hden_sqrt_pos : 0 < (lam / 2) * Real.sqrt h :=
      mul_pos (by positivity) (Real.sqrt_pos.mpr hh_pos)
    have hrhs1 : p / Real.sqrt ((1 - p) * J.card) ≤
        (4 * (1 - lam) / lam) * (1 / Real.sqrt h) :=
      calc p / Real.sqrt ((1 - p) * J.card)
          ≤ p / ((lam / 2) * Real.sqrt h) :=
            div_le_div_of_nonneg_left hp_pos.le hden_sqrt_pos hden_sqrt
        _ ≤ (2 * (1 - lam)) / ((lam / 2) * Real.sqrt h) :=
            div_le_div_of_nonneg_right hp_le hden_sqrt_pos.le
        _ = (4 * (1 - lam) / lam) * (1 / Real.sqrt h) := by
            field_simp [hlam_pos.ne', (Real.sqrt_pos.mpr hh_pos).ne']; ring
    have h4n_le : 4 * (n : ℝ) ≤ 5 * (h : ℝ) * (k : ℝ) := by
      exact_mod_cast (show 4 * n ≤ 5 * h * k by nlinarith [hn_lt, hh_ge])
    have hinv_sqrt_h : 1 / Real.sqrt h ≤ (Real.sqrt 5 / 2) * Real.sqrt ((k : ℝ) / n) := by
      have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hsqrt_h_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
      have hcmp : 2 * Real.sqrt n ≤ Real.sqrt 5 * Real.sqrt h * Real.sqrt k :=
        calc 2 * Real.sqrt n
            = Real.sqrt (4 * (n : ℝ)) := by
              rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]
          _ ≤ Real.sqrt (5 * (h : ℝ) * (k : ℝ)) := Real.sqrt_le_sqrt h4n_le
          _ = Real.sqrt 5 * Real.sqrt h * Real.sqrt k := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
      rw [Real.sqrt_div (Nat.cast_nonneg k), one_div, inv_le_iff_one_le_mul₀ hsqrt_h_pos]
      have hrew : (Real.sqrt 5 / 2) * (Real.sqrt k / Real.sqrt n) * Real.sqrt h =
          (Real.sqrt 5 * Real.sqrt h * Real.sqrt k) / (2 * Real.sqrt n) := by
        field_simp [hsqrt_n_pos.ne']
      rw [hrew, one_le_div (by positivity)]
      exact hcmp
    have hconst_cmp : 2 * Real.sqrt 3 * Real.sqrt 5 ≤ 8 := by
      have hsq : (2 * Real.sqrt 3 * Real.sqrt 5) ^ 2 ≤ (8 : ℝ) ^ 2 :=
        calc (2 * Real.sqrt 3 * Real.sqrt 5) ^ 2
            = 4 * (Real.sqrt 3) ^ 2 * (Real.sqrt 5) ^ 2 := by ring
          _ = 4 * 3 * 5 := by rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          _ ≤ (8 : ℝ) ^ 2 := by norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    have h1lam_lam_nonneg : 0 ≤ (1 - lam) / lam := div_nonneg (by linarith) hlam_pos.le
    calc ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0
        ≤ ProbabilityTheory.levyConc (fun ω ↦ ∑ j : Fin h, Y j ω) P 0 := hmono
      _ ≤ relHalaszZeroConst * (p / Real.sqrt ((1 - p) * J.card)) := hrel0
      _ ≤ relHalaszZeroConst * ((4 * (1 - lam) / lam) * (1 / Real.sqrt h)) :=
          mul_le_mul_of_nonneg_left hrhs1 relHalaszZeroConst_pos.le
      _ ≤ relHalaszZeroConst *
            ((4 * (1 - lam) / lam) * ((Real.sqrt 5 / 2) * Real.sqrt ((k : ℝ) / n))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sqrt_h (by positivity))
            relHalaszZeroConst_pos.le
      _ = (2 * Real.sqrt 3 * Real.sqrt 5 * ProbabilityTheory.kestenPointConst) *
            Real.sqrt ((k : ℝ) / n) * (ρAvg / (1 - ρAvg)) := by
          rw [relHalaszZeroConst_def]
          have hlam_eq : 1 - lam = ρAvg ∧ lam = 1 - ρAvg := ⟨by dsimp [lam]; ring, rfl⟩
          rw [hlam_eq.1, hlam_eq.2]; ring
      _ ≤ (8 * ProbabilityTheory.kestenPointConst) * Real.sqrt ((k : ℝ) / n) *
            (ρAvg / (1 - ρAvg)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hconst_cmp ProbabilityTheory.kestenPointConst_pos.le)
              (Real.sqrt_nonneg _))
            (by positivity)
      _ = relHalaszConst * Real.sqrt ((k : ℝ) / n) * (ρAvg / (1 - ρAvg)) := by
          rw [relHalaszConst_def]

private lemma measurableSet_singleton_finset {n : ℕ} (S : Finset (Fin n)) :
    MeasurableSet ({S} : Set (Finset (Fin n))) := by
  have hset : ({S} : Set (Finset (Fin n))) =
      (⋂ i ∈ S, {T : Finset (Fin n) | i ∈ T}) ∩
        (⋂ i ∈ (Finset.univ \ S), {T : Finset (Fin n) | i ∉ T}) := by
    ext T
    simp only [Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · rintro rfl; exact ⟨fun _ hi ↦ hi, fun _ hi ↦ hi⟩
    · rintro ⟨h₁, h₂⟩; ext i
      exact ⟨fun hi ↦ by by_contra hni; exact h₂ i hni hi, fun hi ↦ h₁ i hi⟩
  rw [hset]
  refine (Finset.measurableSet_biInter S fun i _ ↦ measurableSet_mem_finset i).inter ?_
  refine Finset.measurableSet_biInter (Finset.univ \ S) fun i _ ↦ ?_
  simpa only [Set.compl_ofPred] using (measurableSet_mem_finset i).compl

/-- If `K` is uniformly distributed over `k`-element subsets of `Fin n` and independent of
`(X, X')`, then `P(∑_{i ∈ K} (X_i - X_i') = 0) = subsetDiffCollisionAvg P k X X'`. -/
theorem prob_sum_randomSubset_eq_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hkn : k ≤ n) {X X' : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (K : Ω → Finset (Fin n)) (hK_meas : Measurable K)
    (hK_unif : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      P.real {ω | K ω = S} = 1 / (n.choose k : ℝ))
    (hK_indep : ProbabilityTheory.IndepFun K (fun ω i ↦ (X i ω, X' i ω)) P) :
    P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} = subsetDiffCollisionAvg P k X X' := by
  classical
  let P_k : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hS_meas : ∀ S : Finset (Fin n), MeasurableSet {ω | K ω = S} :=
    fun S ↦ hK_meas (measurableSet_singleton_finset S)
  have hdisj : Set.PairwiseDisjoint (P_k : Set (Finset (Fin n))) (fun S ↦ {ω | K ω = S}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hmem_one : P.real {ω | K ω ∈ P_k} = 1 := by
    have hbi : {ω | K ω ∈ P_k} = ⋃ S ∈ P_k, {ω | K ω = S} := by ext ω; simp
    rw [hbi, measureReal_biUnion_finset hdisj (fun S _ ↦ hS_meas S)]
    have hsum : ∑ S ∈ P_k, P.real {ω | K ω = S} = ∑ _S ∈ P_k, (1 / (n.choose k : ℝ)) :=
      Finset.sum_congr rfl fun S hS ↦ hK_unif S hS
    rw [hsum, Finset.sum_const, nsmul_eq_mul, show P_k.card = n.choose k by simp [P_k]]
    have hpos : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    field_simp [hpos.ne']
  have hP_mem : MeasurableSet {ω | K ω ∈ P_k} := by
    have hbi : {ω | K ω ∈ P_k} = ⋃ S ∈ P_k, {ω | K ω = S} := by ext ω; simp
    rw [hbi]; exact Finset.measurableSet_biUnion P_k fun S _ ↦ hS_meas S
  have hnot_mem_zero : P {ω | K ω ∉ P_k} = 0 := by
    have hreal0 : P.real {ω | K ω ∉ P_k} = 0 := by
      change P.real ({ω | K ω ∈ P_k}ᶜ) = 0
      rw [measureReal_compl hP_mem, probReal_univ, hmem_one, sub_self]
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal0
  let E : Set Ω := {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0}
  have hE_split : P E = P (E ∩ {ω | K ω ∈ P_k}) := by
    have hsub1 : E ⊆ (E ∩ {ω | K ω ∈ P_k}) ∪ {ω | K ω ∉ P_k} := fun ω hω ↦
      by_cases (fun hK : K ω ∈ P_k ↦ Or.inl ⟨hω, hK⟩) fun hK ↦ Or.inr hK
    have hle2 : P ((E ∩ {ω | K ω ∈ P_k}) ∪ {ω | K ω ∉ P_k}) ≤
        P (E ∩ {ω | K ω ∈ P_k}) + P {ω | K ω ∉ P_k} := measure_union_le _ _
    rw [hnot_mem_zero, add_zero] at hle2
    exact le_antisymm ((measure_mono hsub1).trans hle2) (measure_mono Set.inter_subset_left)
  have hE_real_split : P.real E = P.real (E ∩ {ω | K ω ∈ P_k}) := by
    rw [measureReal_def, hE_split, ← measureReal_def]
  have hbi_E : E ∩ {ω | K ω ∈ P_k} =
      ⋃ S ∈ P_k, ({ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}) := by
    ext ω; simp only [E, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨hsum, hK⟩ ↦ ⟨K ω, hK, rfl, hsum⟩, fun ⟨_, hS, rfl, hsum⟩ ↦ ⟨hsum, hS⟩⟩
  have hdisj_E : Set.PairwiseDisjoint (P_k : Set (Finset (Fin n)))
      (fun S ↦ {ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}) :=
    fun _ h₁ _ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas_E (S : Finset (Fin n)) (_ : S ∈ P_k) :
      MeasurableSet ({ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}) :=
    (hS_meas S).inter (measurableSet_eq_fun (Finset.measurable_sum S fun i _ ↦ (hX i).sub (hX' i))
      measurable_const)
  rw [hE_real_split, hbi_E, measureReal_biUnion_finset hdisj_E hmeas_E]
  have hind_term (S : Finset (Fin n)) (hS : S ∈ P_k) :
      P.real ({ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}) =
        (1 / (n.choose k : ℝ)) * P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} := by
    let T₂ : Set (Fin n → ℝ × ℝ) := {v | ∑ i ∈ S, ((v i).1 - (v i).2) = 0}
    have hT₂_meas : MeasurableSet T₂ := measurableSet_eq_fun
      (Finset.measurable_sum S fun i _ ↦ (measurable_fst.comp (measurable_pi_apply i)).sub
        (measurable_snd.comp (measurable_pi_apply i)))
      measurable_const
    have hpre₁ : K ⁻¹' {S} = {ω | K ω = S} := rfl
    have hpre₂ : (fun ω i ↦ (X i ω, X' i ω)) ⁻¹' T₂ =
        {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} := rfl
    have hinter := hK_indep.measure_inter_preimage_eq_mul {S} T₂
      (measurableSet_singleton_finset S) hT₂_meas
    rw [hpre₁, hpre₂] at hinter
    have hreal_inter : P.real ({ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0}) =
        P.real {ω | K ω = S} * P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} := by
      rw [measureReal_def, measureReal_def, measureReal_def, hinter, ENNReal.toReal_mul]
    rw [hreal_inter, hK_unif S hS]
  calc ∑ S ∈ P_k, P.real ({ω | K ω = S} ∩ {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0})
      = ∑ S ∈ P_k, (1 / (n.choose k : ℝ)) * P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} :=
        Finset.sum_congr rfl hind_term
    _ = (1 / (n.choose k : ℝ)) * ∑ S ∈ P_k, P.real {ω | ∑ i ∈ S, (X i ω - X' i ω) = 0} :=
        (Finset.mul_sum _ _ _).symm
    _ = subsetDiffCollisionAvg P k X X' := by
        rw [subsetDiffCollisionAvg_def, one_div_mul_eq_div]

/-- **Relative Halász theorem** (`lem:relative-halasz`): for independent `X₁, …, X_n` with
independent copies `X₁', …, X_n'` and a uniformly random `k`-subset `K ⊆ Fin n` independent of
`(X, X')` (`1 ≤ k`, `4 * k < n`), if `P(∑_{i ∈ K} (X_i - X_i') = 0) < 1 - 4 * k / n`, then
`levyConc (∑ X_i) P 0 ≤ relHalaszConst * √(k / n) * (P(X_K^* = 0) / (1 - P(X_K^* = 0)))`. -/
theorem relative_halasz {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hk₁ : 1 ≤ k) (hkn : 4 * k < n)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    (K : Ω → Finset (Fin n)) (hK_meas : Measurable K)
    (hK_unif : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      P.real {ω | K ω = S} = 1 / (n.choose k : ℝ))
    (hK_indep : ProbabilityTheory.IndepFun K (fun ω i ↦ (X i ω, X' i ω)) P)
    (hρ : P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} < 1 - 4 * (k : ℝ) / n) :
    ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
      relHalaszConst * Real.sqrt ((k : ℝ) / n) *
        (P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} /
          (1 - P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0})) := by
  have heq := prob_sum_randomSubset_eq_avg (by omega : k ≤ n) hX hX' K hK_meas hK_unif hK_indep
  rw [heq] at hρ ⊢
  exact relative_halasz_avg hk₁ hkn h_indep hX hX' hid hρ

end RelativeHalasz

/-! ### 5. Corollary under Marginal Anticoncentration -/

section RelativeAssumption

/-- Combinatorial hypergeometric miss bound: if `|I| ≥ γ * n` and `k ≥ 2 / γ` (`k ≤ n`), then at
most half of all `k`-element subsets of `Fin n` are disjoint from `I`. -/
theorem card_disjoint_powersetCard_div_le {n k : ℕ} {I : Finset (Fin n)} {γ : ℝ}
    (hγ : 0 < γ) (hkγ : 2 / γ ≤ (k : ℝ)) (hkn : k ≤ n) (hI : γ * (n : ℝ) ≤ (I.card : ℝ)) :
    (((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun K ↦ Disjoint K I).card : ℝ) /
        (n.choose k : ℝ) ≤
      1 / 2 := by
  have hk_pos_real : (0 : ℝ) < k := lt_of_lt_of_le (div_pos (by norm_num) hγ) hkγ
  have hk₁ : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk₁.trans hkn)
  have hI_le_n : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hγ_le_one : γ ≤ 1 := by
    have h1 : γ * (n : ℝ) ≤ (n : ℝ) := hI.trans (Nat.cast_le.mpr hI_le_n)
    nlinarith
  have hfilter_eq :
      ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun K ↦ Disjoint K I) =
        (Finset.univ \ I).powersetCard k := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff,
      Finset.subset_univ, true_and, and_comm]
  have hnum_eq :
      ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter fun K ↦ Disjoint K I).card =
        (n - I.card).choose k := by
    rw [hfilter_eq, Finset.card_powersetCard,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  rw [hnum_eq]
  let m : ℕ := n - I.card
  by_cases hm_lt : m < k
  · rw [Nat.choose_eq_zero_of_lt hm_lt, Nat.cast_zero, zero_div]; norm_num
  · have hkm : k ≤ m := Nat.le_of_not_lt hm_lt
    have hm_le_n : m ≤ n := Nat.sub_le n I.card
    have hkfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hdesc_m : (m.choose k : ℝ) * (k.factorial : ℝ) = (m.descFactorial k : ℝ) := by
      have h1 : m.choose k * k.factorial = m.descFactorial k :=
        (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose m k).symm
      exact_mod_cast h1
    have hdesc_n : (n.choose k : ℝ) * (k.factorial : ℝ) = (n.descFactorial k : ℝ) := by
      have h1 : n.choose k * k.factorial = n.descFactorial k :=
        (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      exact_mod_cast h1
    have hratio_desc : (m.choose k : ℝ) / (n.choose k : ℝ) =
        (m.descFactorial k : ℝ) / (n.descFactorial k : ℝ) := by
      rw [← hdesc_m, ← hdesc_n]; field_simp [hkfac_pos.ne']
    have hprod_m : (m.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((m : ℝ) - j) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hkm)]
    have hprod_n : (n.descFactorial k : ℝ) = ∏ j ∈ Finset.range k, ((n : ℝ) - j) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Nat.cast_sub ((Finset.mem_range.mp hj).le.trans hkn)]
    have hratio_prod : (m.choose k : ℝ) / (n.choose k : ℝ) =
        ∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((n : ℝ) - j)) := by
      rw [hratio_desc, hprod_m, hprod_n, Finset.prod_div_distrib]
    have hterm_le : ∀ j ∈ Finset.range k, (((m : ℝ) - j) / ((n : ℝ) - j)) ≤ 1 - γ := by
      intro j hj
      have hj_lt_n : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
      have hden_j : 0 < (n : ℝ) - j := by
        have : (j : ℝ) < n := Nat.cast_lt.mpr hj_lt_n; linarith
      have hstep1 : ((m : ℝ) - j) / ((n : ℝ) - j) ≤ (m : ℝ) / n := by
        rw [div_le_div_iff₀ hden_j hn_pos]
        have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hm_le_n
        have hj_nonneg : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        nlinarith
      have hm_real : (m : ℝ) = (n : ℝ) - I.card := by dsimp [m]; rw [Nat.cast_sub hI_le_n]
      have hstep2 : (m : ℝ) / n ≤ 1 - γ := by
        rw [hm_real, div_le_iff₀ hn_pos]; linarith [hI]
      exact hstep1.trans hstep2
    have hterm_nonneg : ∀ j ∈ Finset.range k, 0 ≤ (((m : ℝ) - j) / ((n : ℝ) - j)) := by
      intro j hj
      have hj_le_m : j ≤ m := (Finset.mem_range.mp hj).le.trans hkm
      have hj_lt_n : j < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hkn
      have h1 : (0 : ℝ) ≤ (m : ℝ) - j := by
        have : (j : ℝ) ≤ m := Nat.cast_le.mpr hj_le_m; linarith
      have h2 : 0 < (n : ℝ) - j := by
        have : (j : ℝ) < n := Nat.cast_lt.mpr hj_lt_n; linarith
      exact div_nonneg h1 h2.le
    have hpow_le : (m.choose k : ℝ) / (n.choose k : ℝ) ≤ (1 - γ) ^ k := by
      rw [hratio_prod]
      calc ∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((n : ℝ) - j))
          ≤ ∏ _j ∈ Finset.range k, (1 - γ) := Finset.prod_le_prod₀ hterm_nonneg hterm_le
        _ = (1 - γ) ^ k := by simp
    have hexp_le : (1 - γ) ^ k ≤ Real.exp (-2) := by
      have h1γ_nonneg : 0 ≤ 1 - γ := by linarith [hγ_le_one]
      have hkγ_mul : 2 ≤ γ * (k : ℝ) := by linarith [(div_le_iff₀ hγ).mp hkγ]
      calc (1 - γ) ^ k
          ≤ (Real.exp (-γ)) ^ k :=
            pow_le_pow_left₀ h1γ_nonneg (by linarith [Real.add_one_le_exp (-γ)]) k
        _ = Real.exp ((k : ℝ) * (-γ)) := (Real.exp_nat_mul (-γ) k).symm
        _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have hexp_half : Real.exp (-2) ≤ 1 / 2 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      rw [Real.exp_neg]
      calc (Real.exp 2)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h3
        _ ≤ 1 / 2 := by norm_num
    exact hpow_le.trans (hexp_le.trans hexp_half)

/-- **Corollary under marginal anticoncentration (deterministic subset-average form)**
(`cor:relative-assumption`). -/
theorem relative_assumption_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {γ p : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hk_lo : 2 / γ ≤ (k : ℝ)) (hk_hi : (k : ℝ) < (1 - p) * n / 8)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    (hgood : γ * (n : ℝ) ≤
      ((Finset.univ.filter fun i : Fin n ↦ ProbabilityTheory.levyConc (X i) P 0 ≤ p).card : ℝ)) :
    subsetDiffCollisionAvg P k X X' ≤ (1 + p) / 2 ∧
      (1 + p) / 2 < 1 - 4 * (k : ℝ) / n ∧
      ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
        relHalaszConst * Real.sqrt ((k : ℝ) / n) *
          (subsetDiffCollisionAvg P k X X' / (1 - subsetDiffCollisionAvg P k X X')) ∧
      ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
        (2 * relHalaszConst / (1 - p)) * Real.sqrt ((k : ℝ) / n) *
          subsetDiffCollisionAvg P k X X' := by
  have hk_pos_real : (0 : ℝ) < k := lt_of_lt_of_le (div_pos (by norm_num) hγ) hk_lo
  have hk₁ : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
  have hkn_real : (k : ℝ) < (n : ℝ) / 8 := by
    have h1p_lt : 1 - p < 1 := by linarith
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h8k_lt_n : 8 * k < n := by exact_mod_cast (by linarith : (8 * k : ℝ) < n)
  have hkn_4 : 4 * k < n := by omega
  have hkn : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let G : Finset (Fin n) :=
    Finset.univ.filter fun i : Fin n ↦ ProbabilityTheory.levyConc (X i) P 0 ≤ p
  have hG_real : γ * (n : ℝ) ≤ (G.card : ℝ) := hgood
  obtain ⟨I, hI_sub, hI_card⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hG_real)
  have hI_good : γ * (n : ℝ) ≤ (I.card : ℝ) := hI_card ▸ Nat.le_ceil _
  let P₀ : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let P_disj : Finset (Finset (Fin n)) := P₀.filter fun K ↦ Disjoint K I
  let P_hit : Finset (Finset (Fin n)) := P₀.filter fun K ↦ ¬ Disjoint K I
  have hdisj_prob : (P_disj.card : ℝ) / (n.choose k : ℝ) ≤ 1 / 2 :=
    card_disjoint_powersetCard_div_le hγ hk_lo hkn hI_good
  let ρ : Finset (Fin n) → ℝ := fun K ↦ P.real {ω | ∑ i ∈ K, (X i ω - X' i ω) = 0}
  have hhit_le : ∀ K ∈ P_hit, ρ K ≤ p := by
    intro K hK
    rcases Finset.mem_filter.mp hK with ⟨_, hnot⟩
    obtain ⟨i₀, hi₀K, hi₀I⟩ := Finset.not_disjoint_iff.mp hnot
    exact (measureReal_sum_sub_copy_zero_le h_indep hX hX' hi₀K).trans
      (Finset.mem_filter.mp (hI_sub hi₀I)).2
  have hsplit : P₀ = P_disj ∪ P_hit := by
    ext K; simp only [Finset.mem_union, Finset.mem_filter, P_disj, P_hit]; tauto
  have hpart_disj : Disjoint P_disj P_hit := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hcard_sum : P_disj.card + P_hit.card = n.choose k := by
    have h1 := Finset.card_union_of_disjoint hpart_disj
    rw [← hsplit] at h1; simpa [P₀] using h1.symm
  have hsum_le : ∑ K ∈ P₀, ρ K ≤ (P_disj.card : ℝ) + (P_hit.card : ℝ) * p := by
    rw [hsplit, Finset.sum_union hpart_disj]
    have h1 : ∑ K ∈ P_disj, ρ K ≤ (P_disj.card : ℝ) :=
      (Finset.sum_le_sum fun _ _ ↦ probReal_le_one' _).trans_eq (by simp)
    have h2 : ∑ K ∈ P_hit, ρ K ≤ (P_hit.card : ℝ) * p :=
      (Finset.sum_le_sum hhit_le).trans_eq (by simp [nsmul_eq_mul])
    exact add_le_add h1 h2
  have hchoose_pos : (0 : ℝ) < n.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have havg_le : subsetDiffCollisionAvg P k X X' ≤ (1 + p) / 2 := by
    rw [subsetDiffCollisionAvg_def]
    have hhit_real : (P_hit.card : ℝ) = (n.choose k : ℝ) - (P_disj.card : ℝ) := by
      have : (P_disj.card : ℝ) + (P_hit.card : ℝ) = (n.choose k : ℝ) := by
        exact_mod_cast hcard_sum
      linarith
    have hrew : ((P_disj.card : ℝ) + (P_hit.card : ℝ) * p) / (n.choose k : ℝ) =
        (1 - p) * ((P_disj.card : ℝ) / (n.choose k : ℝ)) + p := by
      rw [hhit_real]; field_simp [hchoose_pos.ne']; ring
    calc (∑ K ∈ P₀, ρ K) / (n.choose k : ℝ)
        ≤ ((P_disj.card : ℝ) + (P_hit.card : ℝ) * p) / (n.choose k : ℝ) :=
          div_le_div_of_nonneg_right hsum_le hchoose_pos.le
      _ = (1 - p) * ((P_disj.card : ℝ) / (n.choose k : ℝ)) + p := hrew
      _ ≤ (1 - p) * (1 / 2) + p :=
          add_le_add (mul_le_mul_of_nonneg_left hdisj_prob (sub_nonneg.mpr hp₁.le)) le_rfl
      _ = (1 + p) / 2 := by ring
  have hhalf_lt : (1 + p) / 2 < 1 - 4 * (k : ℝ) / n := by
    have h4k : 4 * (k : ℝ) / n < (1 - p) / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num)]; linarith [hk_hi]
    linarith
  have hhalasz := relative_halasz_avg hk₁ hkn_4 h_indep hX hX' hid (havg_le.trans_lt hhalf_lt)
  have hratio_le : subsetDiffCollisionAvg P k X X' / (1 - subsetDiffCollisionAvg P k X X') ≤
      (2 / (1 - p)) * subsetDiffCollisionAvg P k X X' :=
    calc subsetDiffCollisionAvg P k X X' / (1 - subsetDiffCollisionAvg P k X X')
        ≤ subsetDiffCollisionAvg P k X X' / ((1 - p) / 2) :=
          div_le_div_of_nonneg_left (subsetDiffCollisionAvg_nonneg P k X X') (by linarith)
            (by linarith)
      _ = (2 / (1 - p)) * subsetDiffCollisionAvg P k X X' := by
          field_simp [(sub_pos.mpr hp₁).ne']
  have hfinal_le : ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
      (2 * relHalaszConst / (1 - p)) * Real.sqrt ((k : ℝ) / n) *
        subsetDiffCollisionAvg P k X X' := by
    have hcoeff_nonneg : 0 ≤ relHalaszConst * Real.sqrt ((k : ℝ) / n) :=
      mul_nonneg relHalaszConst_pos.le (Real.sqrt_nonneg _)
    calc ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0
        ≤ relHalaszConst * Real.sqrt ((k : ℝ) / n) *
            (subsetDiffCollisionAvg P k X X' / (1 - subsetDiffCollisionAvg P k X X')) := hhalasz
      _ ≤ relHalaszConst * Real.sqrt ((k : ℝ) / n) *
            ((2 / (1 - p)) * subsetDiffCollisionAvg P k X X') :=
          mul_le_mul_of_nonneg_left hratio_le hcoeff_nonneg
      _ = (2 * relHalaszConst / (1 - p)) * Real.sqrt ((k : ℝ) / n) *
            subsetDiffCollisionAvg P k X X' := by ring
  exact ⟨havg_le, hhalf_lt, hhalasz, hfinal_le⟩

/-- **Corollary under marginal anticoncentration** (`cor:relative-assumption`): if `γ > 0`,
`0 < p < 1`, `2 / γ ≤ k < (1 - p) * n / 8`, and `levyConc (X_i) P 0 ≤ p` for at least `γ * n`
indices `i`, then for a uniformly random `k`-subset `K` independent of `(X, X')`,
`P(X_K^* = 0) ≤ (1 + p) / 2 < 1 - 4k/n` and
`levyConc (∑ X_i) P 0 ≤ relHalaszConst * √(k/n) * P(X_K^* = 0) / (1 - P(X_K^* = 0)) ≤`
`(2 * relHalaszConst / (1 - p)) * √(k/n) * P(X_K^* = 0)`. -/
theorem relative_assumption {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} {γ p : ℝ} (hγ : 0 < γ) (hp₀ : 0 < p) (hp₁ : p < 1)
    (hk_lo : 2 / γ ≤ (k : ℝ)) (hk_hi : (k : ℝ) < (1 - p) * n / 8)
    {X X' : Fin n → Ω → ℝ} (h_indep : ProbabilityTheory.iIndepFun (Sum.elim X X') P)
    (hX : ∀ i, Measurable (X i)) (hX' : ∀ i, Measurable (X' i))
    (hid : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X' i) P P)
    (hgood : γ * (n : ℝ) ≤
      ((Finset.univ.filter fun i : Fin n ↦ ProbabilityTheory.levyConc (X i) P 0 ≤ p).card : ℝ))
    (K : Ω → Finset (Fin n)) (hK_meas : Measurable K)
    (hK_unif : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      P.real {ω | K ω = S} = 1 / (n.choose k : ℝ))
    (hK_indep : ProbabilityTheory.IndepFun K (fun ω i ↦ (X i ω, X' i ω)) P) :
    P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} ≤ (1 + p) / 2 ∧
      (1 + p) / 2 < 1 - 4 * (k : ℝ) / n ∧
      ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
        relHalaszConst * Real.sqrt ((k : ℝ) / n) *
          (P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} /
            (1 - P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0})) ∧
      ProbabilityTheory.levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
        (2 * relHalaszConst / (1 - p)) * Real.sqrt ((k : ℝ) / n) *
          P.real {ω | ∑ i ∈ K ω, (X i ω - X' i ω) = 0} := by
  have hk_pos_real : (0 : ℝ) < k := lt_of_lt_of_le (div_pos (by norm_num) hγ) hk_lo
  have hk₁ : 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast hk_pos_real)
  have hkn_real : (k : ℝ) < (n : ℝ) / 8 := by
    have h1p_lt : 1 - p < 1 := by linarith
    have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  have h8k_lt_n : 8 * k < n := by exact_mod_cast (by linarith : (8 * k : ℝ) < n)
  have hkn : k ≤ n := by omega
  have heq := prob_sum_randomSubset_eq_avg hkn hX hX' K hK_meas hK_unif hK_indep
  rw [heq]
  exact relative_assumption_avg hγ hp₀ hp₁ hk_lo hk_hi h_indep hX hX' hid hgood

end RelativeAssumption

end Papers.arxiv_2509_22577
