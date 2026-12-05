module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sejal Babel, Martha Łącka,
   Marcel Mroczek, "Generic Points in a Characteristic Class for Amenable Group Actions
   Are Closed in the Besicovitch Pseudometric", arXiv:2510.26572,
   https://arxiv.org/abs/2510.26572. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26572.JoiningFactor

import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Disintegration.Unique
import TauCeti.MeasureTheory.Group.ErgodicExtreme

/-!
# Closedness of Generic Points and Ergodic Class Measures (Corollaries 4.3 & 4.4)

Formalization of Corollaries 4.3 and 4.4 of `arXiv:2510.26572` (Sejal Babel, Martha Łącka, and
Marcel Mroczek, *Generic Points in a Characteristic Class for Amenable Group Actions Are Closed in
the Besicovitch Pseudometric*):

- **Corollary 4.3**: `mem_genClass_of_tendsto_besicovitchDist` and
  `genClass_isClosed_besicovitchDist` — for any characteristic class $\mathscr{C}$ and left Følner
  sequence $\mathcal{F}$, the set $\mathrm{Gen}_{\mathcal{F}}(\mathscr{C})$ of generic points of
  measures in $\mathscr{C}$ is closed with respect to the Besicovitch pseudometric
  $D_{B,\mathcal{F}}$.
- **Corollary 4.4**: `mem_ergodicClassMeasures_of_tendsto_rhoBar` and
  `ergodicClassMeasures_isClosed_rhoBar` — for any characteristic class $\mathscr{C}$ and countable
  group $G$ admitting a tempered two-sided Følner sequence, the set $\mathcal{M}(\mathscr{C})^e$
  of ergodic measures in $\mathscr{C}$ is closed with respect to Ornstein's $\bar{\rho}$ metric.

## Source correspondence

- `amenable.tex` (`arXiv:2510.26572`, Section 4):
  - Corollary 4.3: `mem_genClass_of_tendsto_besicovitchDist`,
    `genClass_isClosed_besicovitchDist`.
  - Corollary 4.4: `mem_ergodicClassMeasures_of_tendsto_rhoBar`,
    `ergodicClassMeasures_isClosed_rhoBar`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-- The `PseudoMetricSpace X` structure induced by the Besicovitch pseudometric
`besicovitchDist F`. -/
@[instance_reducible] noncomputable def besicovitchPseudoMetric
    {G X : Type*} [PseudoMetricSpace X] [BoundedSpace X] [SMul G X]
    (F : ℕ → Finset G) : PseudoMetricSpace X where
  dist := besicovitchDist F
  dist_self := besicovitchDist_self F
  dist_comm := besicovitchDist_comm F
  dist_triangle := besicovitchDist_triangle F

section ClosednessCorollaries

variable {G : Type*} [Group G] [Countable G] [DecidableEq G]
  {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MulAction G X] [ContinuousConstSMul G X]

omit [Countable G] in
/-- **Corollary 4.3 (sequential form)**: For any left Følner sequence `F` and characteristic class
`C`, if `xSeq m ∈ GenClass G X F C` and `besicovitchDist F (xSeq m) x → 0`, then
`x ∈ GenClass G X F C`. -/
theorem mem_genClass_of_tendsto_besicovitchDist
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {C : Set (MeasurePreservingGSystem G)} (hC : IsCharacteristicClass G C)
    {xSeq : ℕ → X} {x : X}
    (hxSeq : ∀ m : ℕ, xSeq m ∈ GenClass G X F C)
    (hdist : Tendsto (fun m ↦ besicovitchDist F (xSeq m) x) atTop (𝓝 0)) :
    x ∈ GenClass G X F C := by
  choose μSeqP hμSeq_mem hxSeq_gen using fun m ↦ (mem_genClass_iff.mp (hxSeq m))
  let μSeq : ℕ → InvariantProbMeasure G X := fun m ↦ ⟨μSeqP m, (hμSeq_mem m).choose⟩
  obtain ⟨μ, nu, hx_gen, hnu_join, hfac⟩ :=
    exists_countableJoining_isModZeroFactor hF (μSeq := μSeq) hxSeq_gen hdist
  let S : ℕ → MeasurePreservingGSystem G := fun m ↦
    @MeasurePreservingGSystem.ofMeasure G _ X _ _ _ _ (μSeq m : Measure X)
      (μSeq m).toProbabilityMeasure.prop (μSeq m).smulInvariant
  have hS_mem : ∀ m : ℕ, S m ∈ C := fun m ↦ (hμSeq_mem m).choose_spec
  let nuS : Measure ((m : ℕ) → (S m).Carrier) := nu
  let S_join : MeasurePreservingGSystem G :=
    { Carrier := ∀ m : ℕ, (S m).Carrier
      measure := nuS
      isProbabilityMeasure := hnu_join.1
      smulInvariantMeasure := hnu_join.2.1 }
  have hjoin_C : S_join ∈ C :=
    hC.2 S nuS hS_mem hnu_join.1 hnu_join.2.1 hnu_join.2.2
  let S_μ : MeasurePreservingGSystem G :=
    @MeasurePreservingGSystem.ofMeasure G _ X _ _ _ _ (μ : Measure X)
      μ.toProbabilityMeasure.prop μ.smulInvariant
  have hμ_C : S_μ ∈ C := hC.1 S_join S_μ hjoin_C hfac
  exact mem_genClass_iff.mpr ⟨(μ : ProbabilityMeasure X), ⟨μ.smulInvariant, hμ_C⟩, hx_gen⟩

omit [Countable G] in
/-- **Corollary 4.3 (topological form)**: For any left Følner sequence `F` and characteristic class
`C`, `GenClass G X F C` is closed in the topology induced by `besicovitchDist F`. -/
theorem genClass_isClosed_besicovitchDist
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {C : Set (MeasurePreservingGSystem G)} (hC : IsCharacteristicClass G C) :
    IsClosed[(besicovitchPseudoMetric (G := G) (X := X) F).toUniformSpace.toTopologicalSpace]
      (GenClass G X F C) := by
  let S_gen : Set X := GenClass G X F C
  have hnonneg : ∀ a b : X, 0 ≤ besicovitchDist F a b := fun a b ↦ besicovitchDist_nonneg F a b
  let pm : PseudoMetricSpace X := besicovitchPseudoMetric (G := G) (X := X) F
  rw [← @isOpen_compl_iff X S_gen pm.toUniformSpace.toTopologicalSpace,
    @isOpen_iff_mem_nhds X pm.toUniformSpace.toTopologicalSpace]
  intro x hx_compl
  rw [(@Metric.nhds_basis_ball X pm).mem_iff]
  by_contra hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ y ∈ S_gen, pm.dist y x < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨y, hy_mem, hy_not⟩ := Set.not_subset.mp (hnot (1 / ((m : ℝ) + 1)) (by positivity))
    rw [Set.notMem_compl_iff] at hy_not
    have hdist : pm.dist y x < 1 / ((m : ℝ) + 1) := (@Metric.mem_ball X pm).mp hy_mem
    exact ⟨y, hy_not, hdist⟩
  choose xSeq hxSeq hdist_lt using hex
  have hx_mem : x ∈ S_gen := by
    refine mem_genClass_of_tendsto_besicovitchDist hF hC (xSeq := xSeq) hxSeq ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun m : ℕ ↦ 1 / ((m : ℝ) + 1))
      (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hle_m : pm.dist (xSeq m) x ≤ 1 / ((m : ℝ) + 1) := (hdist_lt m).le
    rw [Real.norm_of_nonneg (hnonneg (xSeq m) x)]
    exact hle_m
  exact hx_compl hx_mem

omit [Countable G] [DecidableEq G] in
private lemma compProd_condKernel_smulInvariant
    [Nonempty X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G X ν]
    {lam : Measure (X × X)} [IsProbabilityMeasure lam]
    (hlam_inv : SMulInvariantMeasure G (X × X) lam)
    (hfst_lam : lam.fst = μ)
    {a b : ℝ≥0∞} (ha : a ≠ 0) {η : Measure X} (hcomb : μ = a • ν + b • η) :
    SMulInvariantMeasure G (X × X) (ν ⊗ₘ lam.condKernel) := by
  let κ : Kernel X X := lam.condKernel
  have hκ_dis : μ ⊗ₘ κ = lam := by
    rw [← hfst_lam]
    exact Measure.disintegrate lam lam.condKernel
  refine ⟨fun g s hs ↦ ?_⟩
  have hκ_equiv : ∀ᵐ x ∂μ, (κ (g⁻¹ • x)).map (g • ·) = κ x := by
    let κ' : Kernel X X :=
      (ProbabilityTheory.Kernel.comap κ (g⁻¹ • ·) (measurable_const_smul g⁻¹)).map (g • ·)
    have hdis' : lam = lam.fst ⊗ₘ κ' := by
      rw [hfst_lam]
      ext t ht
      have hpre_t : MeasurableSet ((fun p : X × X ↦ g • p) ⁻¹' t) :=
        (measurable_const_smul g) ht
      calc lam t = lam ((fun p : X × X ↦ g • p) ⁻¹' t) :=
            (hlam_inv.measure_preimage_smul g ht).symm
        _ = (μ ⊗ₘ κ) ((fun p : X × X ↦ g • p) ⁻¹' t) := by rw [hκ_dis]
        _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' t)) ∂μ :=
            Measure.compProd_apply hpre_t
        _ = ∫⁻ x, κ (g⁻¹ • x) ((g • ·) ⁻¹' (Prod.mk x ⁻¹' t)) ∂μ := by
            have hmp_μ : MeasurePreserving (fun x : X ↦ g⁻¹ • x) μ μ :=
              measurePreserving_smul g⁻¹ μ
            rw [← hmp_μ.lintegral_comp_emb (MeasurableEquiv.smul g⁻¹).measurableEmbedding]
            refine lintegral_congr fun x ↦ ?_
            have hset : Prod.mk (g⁻¹ • x) ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' t) =
                (g • ·) ⁻¹' (Prod.mk x ⁻¹' t) := by
              ext y; simp [Prod.smul_mk]
            rw [hset]
        _ = (μ ⊗ₘ κ') t := by
            rw [Measure.compProd_apply ht]
            refine lintegral_congr fun x ↦ ?_
            rw [Kernel.map_apply _ (measurable_const_smul g), Kernel.comap_apply,
              Measure.map_apply (measurable_const_smul g) (ht.preimage measurable_prodMk_left)]
    have hae' : ∀ᵐ x ∂μ, κ' x = κ x := by
      rw [← hfst_lam]
      exact ProbabilityTheory.eq_condKernel_of_measure_eq_compProd κ' hdis'
    filter_upwards [hae'] with x hx
    rw [← hx]
    ext u hu
    rw [Kernel.map_apply' _ (measurable_const_smul g) _ hu, Kernel.comap_apply,
      Measure.map_apply (measurable_const_smul g) hu]
  have hae_ν : ∀ᵐ x ∂ν, (κ (g⁻¹ • x)).map (g • ·) = κ x := by
    have hnull_μ : μ {x | (κ (g⁻¹ • x)).map (g • ·) ≠ κ x} = 0 := ae_iff.mp hκ_equiv
    rw [hcomb, add_apply, smul_apply, smul_apply] at hnull_μ
    have h1_zero : a * ν {x | (κ (g⁻¹ • x)).map (g • ·) ≠ κ x} = 0 :=
      le_antisymm ((le_add_right le_rfl).trans hnull_μ.le) zero_le
    rw [mul_eq_zero] at h1_zero
    exact ae_iff.mpr (h1_zero.resolve_left ha)
  have hmp_ν : MeasurePreserving (fun x : X ↦ g⁻¹ • x) ν ν := measurePreserving_smul g⁻¹ ν
  have hpre_s : MeasurableSet ((fun p : X × X ↦ g • p) ⁻¹' s) :=
    (measurable_const_smul g) hs
  calc (ν ⊗ₘ κ) ((fun p : X × X ↦ g • p) ⁻¹' s)
      = ∫⁻ x, κ x (Prod.mk x ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' s)) ∂ν :=
        Measure.compProd_apply hpre_s
    _ = ∫⁻ x, κ (g⁻¹ • x) ((g • ·) ⁻¹' (Prod.mk x ⁻¹' s)) ∂ν := by
        rw [← hmp_ν.lintegral_comp_emb (MeasurableEquiv.smul g⁻¹).measurableEmbedding]
        refine lintegral_congr fun x ↦ ?_
        have hset : Prod.mk (g⁻¹ • x) ⁻¹' ((fun p : X × X ↦ g • p) ⁻¹' s) =
            (g • ·) ⁻¹' (Prod.mk x ⁻¹' s) := by
          ext y; simp [Prod.smul_mk]
        rw [hset]
    _ = ∫⁻ x, κ x (Prod.mk x ⁻¹' s) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hae_ν] with x hx
        rw [← hx, Measure.map_apply (measurable_const_smul g) (hs.preimage measurable_prodMk_left)]
    _ = (ν ⊗ₘ κ) s := (Measure.compProd_apply hs).symm

omit [DecidableEq G] in
private lemma ergodicSMul_of_tendsto_rhoBar
    {μSeq : ℕ → ErgodicProbMeasure G X} {μ : InvariantProbMeasure G X}
    (hlim : Tendsto (fun m ↦ rhoBar G X (μSeq m : Measure X) (μ : Measure X)) atTop (𝓝 0)) :
    ErgodicSMul G X (μ : Measure X) := by
  have _ : CompactSpace X := inferInstance
  rw [ErgodicSMul.iff_mem_extremePoints]
  refine ⟨TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
    ⟨μ.smulInvariant, measure_univ⟩, fun ν₁ hν₁ ν₂ hν₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
  obtain ⟨hinv₁, huniv₁⟩ :=
    TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hν₁
  obtain ⟨hinv₂, huniv₂⟩ :=
    TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mp hν₂
  have _ : IsProbabilityMeasure ν₁ := ⟨huniv₁⟩
  have _ : IsProbabilityMeasure ν₂ := ⟨huniv₂⟩
  have _ : SMulInvariantMeasure G X ν₁ := hinv₁
  have _ : SMulInvariantMeasure G X ν₂ := hinv₂
  have ha_ne : a ≠ ⊤ := by intro htop; rw [htop, top_add] at hab; exact ENNReal.top_ne_one hab
  have hb_ne : b ≠ ⊤ := by intro htop; rw [htop, add_top] at hab; exact ENNReal.top_ne_one hab
  have hX_ne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hu := measure_univ (μ := (μ : Measure X))
    simp [Set.univ_eq_empty_iff.mpr hemp] at hu
  obtain ⟨x₀⟩ := hX_ne
  have _ : Nonempty X := ⟨x₀⟩
  have hto_zero : ∀ m : ℕ,
      a.toReal * rhoBar G X ν₁ (μSeq m : Measure X) +
        b.toReal * rhoBar G X ν₂ (μSeq m : Measure X) ≤
      rhoBar G X (μ : Measure X) (μSeq m : Measure X) := by
    intro m
    obtain ⟨lam, hlam_join, hlam_int⟩ :=
      exists_mem_binaryJoinings_integral_dist_eq_rhoBar (G := G)
        (μ : Measure X) (μSeq m : Measure X)
    have _ : IsProbabilityMeasure lam := hlam_join.1
    let κ : Kernel X X := lam.condKernel
    have hκ_dis : (μ : Measure X) ⊗ₘ κ = lam := by
      have hfst_lam : lam.fst = (μ : Measure X) := hlam_join.2.2.1
      rw [← hfst_lam]
      exact Measure.disintegrate lam lam.condKernel
    let lam₁ : Measure (X × X) := ν₁ ⊗ₘ κ
    let lam₂ : Measure (X × X) := ν₂ ⊗ₘ κ
    have hcomb_lam : lam = a • lam₁ + b • lam₂ := by
      rw [← hκ_dis, ← hcomb]
      ext s hs
      rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply,
        Measure.compProd_apply hs, Measure.compProd_apply hs,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        smul_eq_mul, smul_eq_mul]
    have hcomb_sym : (μ : Measure X) = b • ν₂ + a • ν₁ := by
      rw [← hcomb, add_comm]
    have hinv_lam₁ : SMulInvariantMeasure G (X × X) lam₁ :=
      compProd_condKernel_smulInvariant hlam_join.2.1 hlam_join.2.2.1 ha.ne' hcomb.symm
    have hinv_lam₂ : SMulInvariantMeasure G (X × X) lam₂ :=
      compProd_condKernel_smulInvariant hlam_join.2.1 hlam_join.2.2.1 hb.ne' hcomb_sym
    have hμm_ext := (ErgodicSMul.iff_mem_extremePoints (G := G)
      (μ := (μSeq m : Measure X))).mp (μSeq m).ergodic
    have hsnd_open : (μSeq m : Measure X) ∈ openSegment ℝ≥0∞ (lam₁.snd) (lam₂.snd) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      ext s hs
      have hmap := congrArg (fun ρ : Measure (X × X) ↦ ρ (Prod.snd ⁻¹' s)) hcomb_lam
      simp only [add_apply, smul_apply] at hmap ⊢
      rw [Measure.snd_apply hs, Measure.snd_apply hs, ← hmap, ← Measure.map_apply measurable_snd hs,
        hlam_join.2.2.2]
    have hsnd_open_sym : (μSeq m : Measure X) ∈ openSegment ℝ≥0∞ (lam₂.snd) (lam₁.snd) := by
      obtain ⟨c, d, hc, hd, hcd, heq_cd⟩ := hsnd_open
      exact ⟨d, c, hd, hc, add_comm d c ▸ hcd,
        add_comm (c • lam₁.snd) (d • lam₂.snd) ▸ heq_cd⟩
    have hsnd_mem₁ : lam₁.snd ∈ TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G X 1 :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
        ⟨⟨fun g s hs ↦ by
          rw [Measure.snd_apply hs, Measure.snd_apply (hs.preimage (measurable_const_smul g))]
          exact hinv_lam₁.measure_preimage_smul g (measurable_snd hs)⟩,
          by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hsnd_mem₂ : lam₂.snd ∈ TauCeti.MeasureTheory.invariantMeasuresOfMeasureUnivEq G X 1 :=
      TauCeti.MeasureTheory.mem_invariantMeasuresOfMeasureUnivEq_iff.mpr
        ⟨⟨fun g s hs ↦ by
          rw [Measure.snd_apply hs, Measure.snd_apply (hs.preimage (measurable_const_smul g))]
          exact hinv_lam₂.measure_preimage_smul g (measurable_snd hs)⟩,
          by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hfst_comp : ∀ ρ : Measure X, [IsProbabilityMeasure ρ] →
        (ρ ⊗ₘ κ).map Prod.fst = ρ := fun ρ _ ↦ by
      ext s hs
      rw [Measure.map_apply measurable_fst hs, Measure.compProd_apply (hs.preimage measurable_fst)]
      have hint_ind : ∫⁻ x, κ x (Prod.mk x ⁻¹' (Prod.fst ⁻¹' s)) ∂ρ =
          ∫⁻ x, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ρ := by
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ s
        · have hpre : Prod.mk x ⁻¹' ((Prod.fst : X × X → X) ⁻¹' s) = (Set.univ : Set X) := by
            ext y; simp [hx]
          simp [hx, hpre]
        · have hpre : Prod.mk x ⁻¹' ((Prod.fst : X × X → X) ⁻¹' s) = (∅ : Set X) := by
            ext y; simp [hx]
          simp [hx, hpre]
      rw [hint_ind, lintegral_indicator hs, setLIntegral_const, one_mul]
    have hjoin₁ : lam₁ ∈ BinaryJoinings G X X ν₁ (μSeq m : Measure X) :=
      ⟨inferInstance, hinv_lam₁, hfst_comp ν₁, hμm_ext.2 hsnd_mem₁ hsnd_mem₂ hsnd_open⟩
    have hjoin₂ : lam₂ ∈ BinaryJoinings G X X ν₂ (μSeq m : Measure X) :=
      ⟨inferInstance, hinv_lam₂, hfst_comp ν₂, hμm_ext.2 hsnd_mem₂ hsnd_mem₁ hsnd_open_sym⟩
    have hd_int₁ : Integrable (fun p : X × X ↦ dist p.1 p.2) lam₁ :=
      (continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hd_int₂ : Integrable (fun p : X × X ↦ dist p.1 p.2) lam₂ :=
      (continuous_fst.dist continuous_snd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_split :
        ∫ p, dist p.1 p.2 ∂lam =
          a.toReal * ∫ p, dist p.1 p.2 ∂lam₁ + b.toReal * ∫ p, dist p.1 p.2 ∂lam₂ := by
      rw [hcomb_lam, integral_add_measure (hd_int₁.smul_measure ha_ne)
        (hd_int₂.smul_measure hb_ne), integral_smul_measure, integral_smul_measure,
        smul_eq_mul, smul_eq_mul]
    rw [← hlam_int, hint_split]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (rhoBar_le_integral_of_mem_binaryJoinings hjoin₁)
        ENNReal.toReal_nonneg)
      (mul_le_mul_of_nonneg_left (rhoBar_le_integral_of_mem_binaryJoinings hjoin₂)
        ENNReal.toReal_nonneg)
  have hlim_symm :
      Tendsto (fun m ↦ rhoBar G X (μ : Measure X) (μSeq m : Measure X)) atTop (𝓝 0) := by
    simpa [rhoBar_comm G X (μ : Measure X)] using hlim
  have ha_pos : 0 < a.toReal := ENNReal.toReal_pos ha.ne' ha_ne
  have hb_pos : 0 < b.toReal := ENNReal.toReal_pos hb.ne' hb_ne
  have hlim₁ : Tendsto (fun m ↦ rhoBar G X ν₁ (μSeq m : Measure X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun m ↦ (a.toReal)⁻¹ * rhoBar G X (μ : Measure X) (μSeq m : Measure X))
      (fun m ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (rhoBar_nonneg G X ν₁ _), le_inv_mul_iff₀ ha_pos]
      have h2 := mul_nonneg (ENNReal.toReal_nonneg (a := b))
        (rhoBar_nonneg G X ν₂ (μSeq m : Measure X))
      linarith [hto_zero m]
    · simpa using hlim_symm.const_mul (a.toReal)⁻¹
  have hlim₂ : Tendsto (fun m ↦ rhoBar G X ν₂ (μSeq m : Measure X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun m ↦ (b.toReal)⁻¹ * rhoBar G X (μ : Measure X) (μSeq m : Measure X))
      (fun m ↦ ?_) ?_
    · rw [Real.norm_of_nonneg (rhoBar_nonneg G X ν₂ _), le_inv_mul_iff₀ hb_pos]
      have h1 := mul_nonneg (ENNReal.toReal_nonneg (a := a))
        (rhoBar_nonneg G X ν₁ (μSeq m : Measure X))
      linarith [hto_zero m]
    · simpa using hlim_symm.const_mul (b.toReal)⁻¹
  have hdist₁₂ : rhoBar G X ν₁ ν₂ = 0 := by
    refine le_antisymm ?_ (rhoBar_nonneg G X ν₁ ν₂)
    have hsum_lim : Tendsto (fun m ↦ rhoBar G X ν₁ (μSeq m : Measure X) +
        rhoBar G X (μSeq m : Measure X) ν₂) atTop (𝓝 0) := by
      simpa using hlim₁.add (by simpa [rhoBar_comm G X ν₂] using hlim₂)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hsum_lim (Eventually.of_forall fun m ↦ ?_)
    exact rhoBar_triangle ν₁ (μSeq m : Measure X) ν₂
  have hν_eq : ν₁ = ν₂ := (rhoBar_eq_zero_iff ν₁ ν₂).mp hdist₁₂
  calc ν₁ = (a + b) • ν₁ := by rw [hab, one_smul]
    _ = a • ν₁ + b • ν₂ := by rw [add_smul, hν_eq]
    _ = (μ : Measure X) := hcomb

/-- **Corollary 4.4 (sequential form)**: If `G` admits a tempered two-sided Følner sequence, `C`
is a characteristic class, `μSeq m ∈ ergodicClassMeasures G X C`, `μ` is `G`-invariant, and
`rhoBar G X (μSeq m : Measure X) (μ : Measure X) → 0`, then `μ ∈ ergodicClassMeasures G X C`. -/
theorem mem_ergodicClassMeasures_of_tendsto_rhoBar
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    {C : Set (MeasurePreservingGSystem G)} (hC : IsCharacteristicClass G C)
    {μSeqP : ℕ → ProbabilityMeasure X} {μP : InvariantProbMeasure G X}
    (hμSeq : ∀ m : ℕ, μSeqP m ∈ ergodicClassMeasures G X C)
    (hdist_lim : Tendsto (fun m ↦ rhoBar G X (μSeqP m : Measure X) (μP : Measure X))
      atTop (𝓝 0)) :
    (μP : ProbabilityMeasure X) ∈ ergodicClassMeasures G X C := by
  obtain ⟨μSeq, hμSeq_val⟩ :
      ∃ μSeq : ℕ → ErgodicProbMeasure G X, ∀ m, (μSeq m : ProbabilityMeasure X) = μSeqP m :=
    ⟨fun m ↦ ⟨μSeqP m, (hμSeq m).2⟩, fun _ ↦ rfl⟩
  have hμSeq_meas : ∀ m, (μSeq m : Measure X) = (μSeqP m : Measure X) := fun m ↦
    congrArg Subtype.val (hμSeq_val m)
  have hdist_lim' : Tendsto (fun m ↦ rhoBar G X (μSeq m : Measure X) (μP : Measure X))
      atTop (𝓝 0) := by
    simpa [hμSeq_meas] using hdist_lim
  have herg_μP : ErgodicSMul G X (μP : Measure X) := ergodicSMul_of_tendsto_rhoBar hdist_lim'
  obtain ⟨μ, hμ_val⟩ : ∃ μ : ErgodicProbMeasure G X, (μ : ProbabilityMeasure X) = μP :=
    ⟨⟨(μP : ProbabilityMeasure X), herg_μP⟩, rfl⟩
  have hμ_meas : (μ : Measure X) = (μP : Measure X) := congrArg Subtype.val hμ_val
  have hae_all : ∀ᵐ x ∂(μ : Measure X),
      x ∈ Gen G X F μ ∧
        ∀ m : ℕ, besicovitchMeasureDist F x (μSeq m) =
          rhoBar G X (μ : Measure X) (μSeq m : Measure X) := by
    have h0 := ae_besicovitchMeasureDist_eq_rhoBar hF_two hF_temp μ (μSeq 0)
    have hm : ∀ᵐ x ∂(μ : Measure X), ∀ m : ℕ,
        besicovitchMeasureDist F x (μSeq m) =
          rhoBar G X (μ : Measure X) (μSeq m : Measure X) := by
      rw [ae_all_iff]
      intro m
      filter_upwards [ae_besicovitchMeasureDist_eq_rhoBar hF_two hF_temp μ (μSeq m)] with x hx
      exact hx.2
    filter_upwards [h0, hm] with x hx0 hxm
    exact ⟨hx0.1, hxm⟩
  obtain ⟨x, hx_gen, hx_dists⟩ := hae_all.exists
  have hex_xSeq : ∀ m : ℕ, ∃ z : X, z ∈ Gen G X F (μSeq m) ∧
      besicovitchDist F x z <
        rhoBar G X (μ : Measure X) (μSeq m : Measure X) + 1 / ((m : ℝ) + 1) := by
    intro m
    have hne : ((fun z : X ↦ besicovitchDist F x z) '' Gen G X F (μSeq m)).Nonempty :=
      (gen_nonempty_of_ergodicSMul hF_two.1 hF_temp (μSeq m).toProbabilityMeasure).image _
    have hlt : besicovitchMeasureDist F x (μSeq m) <
        rhoBar G X (μ : Measure X) (μSeq m : Measure X) + 1 / ((m : ℝ) + 1) := by
      rw [hx_dists m]
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨z, hz_gen, rfl⟩, hz_lt⟩ := exists_lt_of_csInf_lt hne hlt
    exact ⟨z, hz_gen, hz_lt⟩
  choose xSeq hxSeq_gen hxSeq_lt using hex_xSeq
  have hx_in_class : x ∈ GenClass G X F C := by
    refine mem_genClass_of_tendsto_besicovitchDist hF_two.1 hC
      (xSeq := xSeq) (fun m ↦ ?_) ?_
    · exact mem_genClass_iff.mpr ⟨μSeqP m, (hμSeq m).1, hμSeq_val m ▸ hxSeq_gen m⟩
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _)
        (g := fun m ↦ rhoBar G X (μSeq m : Measure X) (μP : Measure X) + 1 / ((m : ℝ) + 1))
        (fun m ↦ ?_) ?_
      · rw [Real.norm_of_nonneg (besicovitchDist_nonneg F (xSeq m) x), besicovitchDist_comm,
          rhoBar_comm G X (μSeq m : Measure X) (μP : Measure X), ← hμ_meas]
        exact (hxSeq_lt m).le
      · simpa using hdist_lim'.add tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨μ'P, hμ'_class, hx_gen'⟩ := mem_genClass_iff.mp hx_in_class
  have hμ_eq : (μP : ProbabilityMeasure X) = μ'P := by
    rw [isGeneric_iff_omegaHat_eq_singleton] at hx_gen hx_gen'
    exact hμ_val.symm.trans (Set.singleton_eq_singleton_iff.mp (hx_gen.symm.trans hx_gen'))
  exact ⟨hμ_eq ▸ hμ'_class, herg_μP⟩

/-- **Corollary 4.4 (topological form)**: If `G` admits a tempered two-sided Følner sequence and `C`
is a characteristic class, then `ergodicClassMeasures G X C` is closed in
`(InvariantProbMeasure G X, rhoBar)`. -/
theorem ergodicClassMeasures_isClosed_rhoBar
    {F : ℕ → Finset G} (hF_two : IsTwoSidedFolnerSeq F) (hF_temp : IsTemperedFolnerSeq F)
    {C : Set (MeasurePreservingGSystem G)} (hC : IsCharacteristicClass G C) :
    @IsClosed (InvariantProbMeasure G X)
      (instMetricSpaceInvariantProbMeasure (G := G) (X := X)).toUniformSpace.toTopologicalSpace
      (InvariantProbMeasure.toProbabilityMeasure ⁻¹' ergodicClassMeasures G X C) := by
  let S_erg : Set (InvariantProbMeasure G X) :=
    InvariantProbMeasure.toProbabilityMeasure ⁻¹' ergodicClassMeasures G X C
  let ms : MetricSpace (InvariantProbMeasure G X) :=
    instMetricSpaceInvariantProbMeasure (G := G) (X := X)
  rw [← @isOpen_compl_iff (InvariantProbMeasure G X) S_erg ms.toUniformSpace.toTopologicalSpace,
    @Metric.isOpen_iff (InvariantProbMeasure G X) ms.toPseudoMetricSpace]
  intro μ hμ_compl
  by_contra hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ ν : InvariantProbMeasure G X,
      (ν : ProbabilityMeasure X) ∈ ergodicClassMeasures G X C ∧
        rhoBar G X (ν : Measure X) (μ : Measure X) < 1 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨ν, hν_mem, hν_not⟩ := Set.not_subset.mp (hnot (1 / ((m : ℝ) + 1)) (by positivity))
    rw [Set.notMem_compl_iff] at hν_not
    rw [@Metric.mem_ball (InvariantProbMeasure G X) ms.toPseudoMetricSpace] at hν_mem
    change rhoBar G X (ν : Measure X) (μ : Measure X) < 1 / ((m : ℝ) + 1) at hν_mem
    exact ⟨ν, hν_not, hν_mem⟩
  choose νSeq hνSeq hdist_lt using hex
  have hdist_lim : Tendsto (fun m ↦ rhoBar G X ((νSeq m : ProbabilityMeasure X) : Measure X)
      (μ : Measure X)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (g := fun m : ℕ ↦ 1 / ((m : ℝ) + 1))
      (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_of_nonneg (rhoBar_nonneg G X _ _)]
    exact (hdist_lt m).le
  exact hμ_compl (mem_ergodicClassMeasures_of_tendsto_rhoBar hF_two hF_temp hC hνSeq hdist_lim)

end ClosednessCorollaries

end Papers.arxiv_2510_26572
