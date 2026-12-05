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

public import Papers.arxiv_2510_26572.Besicovitch
public import Papers.arxiv_2510_26572.DiscreteSpectrum

/-!
# Periodic Orbit Measures and $\bar{d}_{\mathcal{F}}$-Completeness on Symbolic Shifts

Auxiliary results supporting Section 5 of `arXiv:2510.26572v1` (Babel, Łącka, Mroczek):

- **Periodic orbit measures and genericity**: `IsSubgroupPeriodic`, `periodicOrbitMeasure`,
  `smulInvariantMeasure_periodicOrbitMeasure`,
  `existsFiniteIndexStabilizerAE_periodicOrbitMeasure`, and `mem_gen_periodicOrbitMeasure`.
- **Completeness in $\bar{d}_{\mathcal{F}}$ and Besicovitch-limit principle**:
  `tendsto_card_folner_atTop`, `exists_tendsto_dbarSeqDist_of_cauchy`, and
  `exists_generic_zeroEntropy_discreteSpectrum_of_dbar_periodic_limit`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise symmDiff Topology

namespace Papers.arxiv_2510_26572

/-! ### 1. Periodic Orbit Measures and Genericity on Symbolic Shifts -/

section PeriodicOrbit

/-- A symbolic configuration `x : G → A` is **periodic with respect to a subgroup `H ≤ G`** if
every `h ∈ H` fixes `x` under the right-shift action `shiftMulAction G A`, i.e. `x (g * h) = x g`
for all `g : G` and `h ∈ H`. -/
def IsSubgroupPeriodic (G : Type*) [Group G] {A : Type*} (H : Subgroup G) (x : G → A) : Prop :=
  ∀ h ∈ H, (shiftMulAction G A).smul h x = x

theorem isSubgroupPeriodic_def (G : Type*) [Group G] {A : Type*} (H : Subgroup G) (x : G → A) :
    IsSubgroupPeriodic G H x ↔ ∀ h ∈ H, (shiftMulAction G A).smul h x = x := Iff.rfl

private lemma smul_out_eq_of_isSubgroupPeriodic {G A : Type*} [Group G] {H : Subgroup G}
    {x : G → A} (hx : IsSubgroupPeriodic G H x) (g : G) :
    (shiftMulAction G A).smul (QuotientGroup.mk (s := H) g).out x =
      (shiftMulAction G A).smul g x := by
  let q : G ⧸ H := QuotientGroup.mk g
  have hcoset : g⁻¹ * q.out ∈ H := QuotientGroup.eq.mp (Quotient.out_eq q).symm
  have hmul : q.out = g * (g⁻¹ * q.out) := (mul_inv_cancel_left g q.out).symm
  calc (shiftMulAction G A).smul q.out x
      = (shiftMulAction G A).smul (g * (g⁻¹ * q.out)) x := by rw [← hmul]
    _ = (shiftMulAction G A).smul g ((shiftMulAction G A).smul (g⁻¹ * q.out) x) :=
        (shiftMulAction G A).mul_smul g (g⁻¹ * q.out) x
    _ = (shiftMulAction G A).smul g x := by rw [hx _ hcoset]

lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

lemma map_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset ι) (μ : ι → Measure α) :
    Measure.map f (∑ i ∈ s, μ i) = ∑ i ∈ s, Measure.map f (μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Measure.map_add _ _ hf, ih, Finset.sum_insert ha]

/-- The uniform probability measure on the finite right-shift orbit of an `H`-periodic
configuration `x : G → A` for a finite-index subgroup `H ≤ G`. -/
noncomputable def periodicOrbitMeasure {G A : Type*} [Group G]
    [MeasurableSpace A]
    (H : Subgroup G) [H.FiniteIndex] (x : G → A) : ProbabilityMeasure (G → A) := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let c : ℕ := Fintype.card (G ⧸ H)
  have hc_pos : 0 < c := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
  refine ⟨((c : ℝ≥0∞)⁻¹) • ∑ q : G ⧸ H, Measure.dirac ((shiftMulAction G A).smul q.out x), ?_⟩
  refine ⟨?_⟩
  rw [smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
    Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hc_pos.ne') (ENNReal.natCast_ne_top c)

private lemma integral_periodicOrbitMeasure {G A : Type*} [Group G]
    [MeasurableSpace A]
    [MeasurableSingletonClass (G → A)]
    (H : Subgroup G) [H.FiniteIndex] [Fintype (G ⧸ H)] (x : G → A) (φ : (G → A) → ℝ) :
    ∫ y, φ y ∂(periodicOrbitMeasure H x : Measure (G → A)) =
      ((Fintype.card (G ⧸ H) : ℝ))⁻¹ *
        ∑ q : G ⧸ H, φ ((shiftMulAction G A).smul q.out x) := by
  classical
  let _ : MulAction G (G → A) := shiftMulAction G A
  dsimp only [periodicOrbitMeasure, ProbabilityMeasure.coe_mk]
  have hfin_eq : (Fintype.ofFinite (G ⧸ H)) = ‹Fintype (G ⧸ H)› := Subsingleton.elim _ _
  rw [hfin_eq, integral_smul_measure]
  have hint : ∀ s : Finset (G ⧸ H),
      Integrable φ (∑ q ∈ s, Measure.dirac ((shiftMulAction G A).smul q.out x)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha iht =>
        rw [Finset.sum_insert ha]
        exact (integrable_dirac eNorm_lt_top).add_measure iht
  have hsum :
      ∫ y, φ y ∂(∑ q : G ⧸ H, Measure.dirac ((shiftMulAction G A).smul q.out x)) =
        ∑ q : G ⧸ H, φ ((shiftMulAction G A).smul q.out x) := by
    induction (Finset.univ : Finset (G ⧸ H)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac eNorm_lt_top) (hint t),
          integral_dirac, ih, Finset.sum_insert ha]
  rw [hsum]
  simp [ENNReal.toReal_inv, smul_eq_mul]

/-- If `x : G → A` is `H`-periodic for a finite-index subgroup `H ≤ G`, then
`periodicOrbitMeasure H x` is invariant under `shiftMulAction G A`. -/
theorem smulInvariantMeasure_periodicOrbitMeasure {G A : Type*} [Group G]
    [MeasurableSpace A]
    {H : Subgroup G} [H.FiniteIndex] {x : G → A} (hx : IsSubgroupPeriodic G H x) :
    @SMulInvariantMeasure G (G → A) (shiftMulAction G A).toSMul _
      (periodicOrbitMeasure H x : Measure (G → A)) := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let _ : SMul G (G → A) := (shiftMulAction G A).toSMul
  refine ⟨fun g s hs ↦ ?_⟩
  have hmeas_g : Measurable (fun y : G → A ↦ (shiftMulAction G A).smul g y) :=
    Measurable.of_eval fun h ↦ measurable_pi_apply (h * g)
  have hbij : Function.Bijective (fun q : G ⧸ H ↦ g • q) := MulAction.bijective g
  let e : G ⧸ H ≃ G ⧸ H := Equiv.ofBijective _ hbij
  have hmeas_dirac : ∀ q : G ⧸ H,
      Measure.map (fun y : G → A ↦ (shiftMulAction G A).smul g y)
        (Measure.dirac ((shiftMulAction G A).smul q.out x)) =
        Measure.dirac ((shiftMulAction G A).smul (e q).out x) := by
    intro q
    rw [Measure.map_dirac' hmeas_g]
    congr 1
    have hq : e q = QuotientGroup.mk (g * q.out) := by
      have hq_out : QuotientGroup.mk (s := H) q.out = q := Quotient.out_eq q
      calc e q = g • q := rfl
        _ = g • QuotientGroup.mk (s := H) q.out := by rw [hq_out]
        _ = QuotientGroup.mk (g * q.out) := rfl
    rw [hq, smul_out_eq_of_isSubgroupPeriodic hx (g * q.out)]
    exact ((shiftMulAction G A).mul_smul g q.out x).symm
  have hmap : Measure.map (fun y : G → A ↦ (shiftMulAction G A).smul g y)
      (periodicOrbitMeasure H x : Measure (G → A)) =
      (periodicOrbitMeasure H x : Measure (G → A)) := by
    dsimp only [periodicOrbitMeasure, ProbabilityMeasure.coe_mk]
    rw [Measure.map_smul ((Fintype.card (G ⧸ H) : ℝ≥0∞)⁻¹) hmeas_g.aemeasurable,
      map_finset_sum_measure hmeas_g]
    simp only [hmeas_dirac]
    congr 1
    exact Equiv.sum_comp e fun q : G ⧸ H ↦ Measure.dirac ((shiftMulAction G A).smul q.out x)
  exact (Measure.map_apply hmeas_g hs).symm.trans (congr_arg (fun μ : Measure (G → A) ↦ μ s) hmap)

/-- If `x : G → A` is `H`-periodic for a finite-index subgroup `H ≤ G`, then
`periodicOrbitMeasure H x` admits a finite-index almost-everywhere stabilizer (the kernel of
`G →* Equiv.Perm (G ⧸ H)`). -/
theorem existsFiniteIndexStabilizerAE_periodicOrbitMeasure {G A : Type*} [Group G]
    [MeasurableSpace A]
    [MeasurableSingletonClass (G → A)]
    {H : Subgroup G} [H.FiniteIndex] {x : G → A} (hx : IsSubgroupPeriodic G H x) :
    @ExistsFiniteIndexStabilizerAE G _ (G → A) _ (shiftMulAction G A)
      (periodicOrbitMeasure H x : Measure (G → A)) := by
  classical
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  have : Finite (G ⧸ φ.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective φ)
  refine ⟨φ.ker, φ.normal_ker, Subgroup.finiteIndex_of_finite_quotient, fun n hn ↦ ?_⟩
  have hsub : ∀ q : G ⧸ H,
      (shiftMulAction G A).smul n ((shiftMulAction G A).smul q.out x) =
        (shiftMulAction G A).smul q.out x := by
    intro q
    have hperm : (φ n) q = q := by
      rw [MonoidHom.mem_ker.mp hn, Equiv.Perm.coe_one, id_eq]
    have hq_out : QuotientGroup.mk (s := H) q.out = q := Quotient.out_eq q
    have hq_eq : QuotientGroup.mk (s := H) (n * q.out) = QuotientGroup.mk (s := H) q.out := by
      have h1 : (φ n) (QuotientGroup.mk (s := H) q.out) = QuotientGroup.mk (s := H) q.out := by
        rw [hq_out]
        exact hperm
      exact h1
    have hconj : q.out⁻¹ * n * q.out ∈ H := by
      simpa [mul_assoc] using QuotientGroup.eq.mp hq_eq.symm
    have hmul : n * q.out = q.out * (q.out⁻¹ * n * q.out) := by group
    calc (shiftMulAction G A).smul n ((shiftMulAction G A).smul q.out x)
        = (shiftMulAction G A).smul (n * q.out) x :=
            ((shiftMulAction G A).mul_smul n q.out x).symm
      _ = (shiftMulAction G A).smul (q.out * (q.out⁻¹ * n * q.out)) x := by rw [hmul]
      _ = (shiftMulAction G A).smul q.out
            ((shiftMulAction G A).smul (q.out⁻¹ * n * q.out) x) :=
            (shiftMulAction G A).mul_smul q.out (q.out⁻¹ * n * q.out) x
      _ = (shiftMulAction G A).smul q.out x := by rw [hx _ hconj]
  change ∀ᶠ y in ae _, (shiftMulAction G A).smul n y = y
  rw [ae_iff]
  dsimp only [periodicOrbitMeasure, ProbabilityMeasure.coe_mk]
  rw [smul_apply, finset_sum_measure_apply]
  have hsum0 : ∑ q : G ⧸ H,
      Measure.dirac ((shiftMulAction G A).smul q.out x)
        {y : G → A | ¬ (shiftMulAction G A).smul n y = y} = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by
      have hsub_compl :
          {y : G → A | ¬ (shiftMulAction G A).smul n y = y} ⊆
            {((shiftMulAction G A).smul q.out x)}ᶜ := by
        intro y hy hy_eq
        rw [Set.mem_singleton_iff] at hy_eq
        subst hy_eq
        exact hy (hsub q)
      refine measure_mono_null hsub_compl ?_
      rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
  rw [hsum0, smul_eq_mul, mul_zero]

/-- **Genericity of periodic configurations along every left Følner sequence**: If `x : G → A` is
`H`-periodic for a finite-index subgroup `H ≤ G`, then `x` is generic along any left Følner
sequence `F` for `periodicOrbitMeasure H x`. -/
theorem mem_gen_periodicOrbitMeasure {G A : Type*} [Group G] [Countable G] [DecidableEq G]
    [Finite A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [OpensMeasurableSpace A]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {H : Subgroup G} [H.FiniteIndex] {x : G → A} (hx : IsSubgroupPeriodic G H x) :
    x ∈ @Gen G (G → A) _ _ _ _ (shiftMulAction G A) F (periodicOrbitMeasure H x) := by
  classical
  let _ : MulAction G (G → A) := shiftMulAction G A
  have : MeasurableSingletonClass (G → A) := inferInstance
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  let c : ℕ := Fintype.card (G ⧸ H)
  have hc_pos : 0 < c := Fintype.card_pos_iff.mpr ⟨QuotientGroup.mk 1⟩
  have hcoset_tendsto : ∀ q : G ⧸ H,
      Tendsto (fun n ↦
        (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q).card : ℝ) / ((F n).card : ℝ))
      atTop (𝓝 ((c : ℝ)⁻¹)) := by
    intro q₀
    have hdiff_tendsto : ∀ q₁ : G ⧸ H,
        Tendsto (fun n ↦
          (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) / ((F n).card : ℝ) -
            (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₁).card : ℝ) / ((F n).card : ℝ))
        atTop (𝓝 0) := by
      intro q₁
      let k : G := q₁.out * q₀.out⁻¹
      have hcard_diff : ∀ n : ℕ,
          |(((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) -
            (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₁).card : ℝ)| ≤
            ((symmDiff (k • F n) (F n)).card : ℝ) := by
        intro n
        let S₀ := (F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀
        let S₁ := (F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₁
        let T₁ := (k • F n).filter fun u ↦ QuotientGroup.mk (s := H) u = q₁
        have hS₀_T₁ : S₀.image (fun g ↦ k * g) = T₁ := by
          ext u
          simp only [S₀, T₁, Finset.mem_image, Finset.mem_filter, Finset.mem_smul_finset]
          constructor
          · rintro ⟨g, ⟨hgF, hgq⟩, rfl⟩
            refine ⟨⟨g, hgF, rfl⟩, ?_⟩
            have hq₀ : (QuotientGroup.mk (s := H) q₀.out) = q₀ := Quotient.out_eq q₀
            have hq₁ : (QuotientGroup.mk (s := H) q₁.out) = q₁ := Quotient.out_eq q₁
            have hgk : QuotientGroup.mk (s := H) g = QuotientGroup.mk (s := H) q₀.out :=
              hgq.trans hq₀.symm
            have hcos : q₀.out⁻¹ * g ∈ H := QuotientGroup.eq.mp hgk.symm
            have hmul : k * g = q₁.out * (q₀.out⁻¹ * g) := by dsimp [k]; group
            rw [hmul]
            have hcos1 : q₁.out⁻¹ * (q₁.out * (q₀.out⁻¹ * g)) ∈ H := by
              simpa [mul_assoc] using hcos
            exact (QuotientGroup.eq.mpr hcos1).symm.trans hq₁
          · rintro ⟨⟨g, hgF, rfl⟩, hku⟩
            refine ⟨g, ⟨hgF, ?_⟩, rfl⟩
            have hq₀ : (QuotientGroup.mk (s := H) q₀.out) = q₀ := Quotient.out_eq q₀
            have hq₁ : (QuotientGroup.mk (s := H) q₁.out) = q₁ := Quotient.out_eq q₁
            have hku' : QuotientGroup.mk (s := H) (k * g) = QuotientGroup.mk (s := H) q₁.out :=
              hku.trans hq₁.symm
            have hcos : q₁.out⁻¹ * (k * g) ∈ H := QuotientGroup.eq.mp hku'.symm
            have hcos' : q₀.out⁻¹ * g ∈ H := by
              convert hcos using 1; dsimp [k]; group
            exact (QuotientGroup.eq.mpr hcos').symm.trans hq₀
        have hcard_eq : S₀.card = T₁.card := by
          rw [← hS₀_T₁, Finset.card_image_of_injective _ (fun _ _ h ↦ mul_left_cancel h)]
        have hT₁_sub : T₁ \ S₁ ⊆ symmDiff (k • F n) (F n) := by
          intro u hu
          obtain ⟨huT, huS⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨huk, huq⟩ := Finset.mem_filter.mp huT
          refine Finset.mem_symmDiff.mpr (Or.inl ⟨huk, fun huF ↦ huS ?_⟩)
          exact Finset.mem_filter.mpr ⟨huF, huq⟩
        have hS₁_sub : S₁ \ T₁ ⊆ symmDiff (k • F n) (F n) := by
          intro u hu
          obtain ⟨huS, huT⟩ := Finset.mem_sdiff.mp hu
          obtain ⟨huF, huq⟩ := Finset.mem_filter.mp huS
          refine Finset.mem_symmDiff.mpr (Or.inr ⟨huF, fun huk ↦ huT ?_⟩)
          exact Finset.mem_filter.mpr ⟨huk, huq⟩
        have hle1 : (T₁.card : ℝ) - (S₁.card : ℝ) ≤ ((symmDiff (k • F n) (F n)).card : ℝ) := by
          have hsub1 : T₁ ⊆ (T₁ \ S₁) ∪ S₁ := fun u hu ↦ by
            by_cases h : u ∈ S₁ <;> simp [hu, h]
          have h1 : T₁.card ≤ (T₁ \ S₁).card + S₁.card :=
            (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
          have h2 : (T₁.card : ℝ) - (S₁.card : ℝ) ≤ ((T₁ \ S₁).card : ℝ) := by
            have : (T₁.card : ℝ) ≤ ((T₁ \ S₁).card : ℝ) + (S₁.card : ℝ) := by exact_mod_cast h1
            linarith
          exact h2.trans (by exact_mod_cast Finset.card_le_card hT₁_sub)
        have hle2 : (S₁.card : ℝ) - (T₁.card : ℝ) ≤ ((symmDiff (k • F n) (F n)).card : ℝ) := by
          have hsub2 : S₁ ⊆ (S₁ \ T₁) ∪ T₁ := fun u hu ↦ by
            by_cases h : u ∈ T₁ <;> simp [hu, h]
          have h1 : S₁.card ≤ (S₁ \ T₁).card + T₁.card :=
            (Finset.card_le_card hsub2).trans (Finset.card_union_le _ _)
          have h2 : (S₁.card : ℝ) - (T₁.card : ℝ) ≤ ((S₁ \ T₁).card : ℝ) := by
            have : (S₁.card : ℝ) ≤ ((S₁ \ T₁).card : ℝ) + (T₁.card : ℝ) := by exact_mod_cast h1
            linarith
          exact h2.trans (by exact_mod_cast Finset.card_le_card hS₁_sub)
        rw [hcard_eq]
        exact abs_sub_le_iff.mpr ⟨hle1, hle2⟩
      refine squeeze_zero_norm (fun n ↦ ?_) (hF.2 k)
      have hcard_pos : (0 : ℝ) < ((F n).card : ℝ) := Nat.cast_pos.mpr (hF.1 n).card_pos
      rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos hcard_pos]
      exact div_le_div_of_nonneg_right (hcard_diff n) hcard_pos.le
    have hsum_one : ∀ n : ℕ,
        ∑ q : G ⧸ H,
          (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q).card : ℝ) / ((F n).card : ℝ) =
        1 := by
      intro n
      rw [← Finset.sum_div, ← Nat.cast_sum]
      have hpart : ∑ q : G ⧸ H, ((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q).card =
          (F n).card := by
        rw [← Finset.card_biUnion (fun q₁ _ q₂ _ hne ↦ Finset.disjoint_left.mpr fun g h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        congr 1
        ext g
        simp
      rw [hpart]
      exact div_self (Nat.cast_ne_zero.mpr (hF.1 n).card_pos.ne')
    have hsum_diff :
        Tendsto (fun n ↦ ∑ q₁ : G ⧸ H,
          ((((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) / ((F n).card : ℝ) -
            (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₁).card : ℝ) / ((F n).card : ℝ)))
        atTop (𝓝 0) := by
      induction (Finset.univ : Finset (G ⧸ H)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          simp only [Finset.sum_insert ha]
          simpa using (hdiff_tendsto a).add ih
    have hrewrite : ∀ n : ℕ,
        ∑ q₁ : G ⧸ H,
          ((((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) / ((F n).card : ℝ) -
            (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₁).card : ℝ) / ((F n).card : ℝ)) =
        (c : ℝ) *
          ((((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) / ((F n).card : ℝ)) -
          1 := by
      intro n
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_one n]
    simp_rw [hrewrite] at hsum_diff
    have hmul_lim :
        Tendsto (fun n ↦ (c : ℝ) *
          ((((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q₀).card : ℝ) / ((F n).card : ℝ)))
        atTop (𝓝 1) := by
      simpa using hsum_diff.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hinv_lim := (tendsto_const_nhds (x := (c : ℝ)⁻¹)).mul hmul_lim
    rw [mul_one] at hinv_lim
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
    refine hinv_lim.congr' (Eventually.of_forall fun n ↦ ?_)
    dsimp only
    field_simp [hc_ne]
  rw [mem_gen_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have h_emp : ∀ n : ℕ,
      ∫ y, (φ y : ℝ) ∂(empiricalMeasure G (G → A) F n x : Measure (G → A)) =
        ∑ q : G ⧸ H,
          ((((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q).card : ℝ) / ((F n).card : ℝ)) *
            φ (q.out • x) := by
    intro n
    rw [integral_empiricalMeasure (hF.1 n)]
    have hpart : ∑ g ∈ F n, (φ (g • x) : ℝ) =
        ∑ q : G ⧸ H,
          (((F n).filter fun g ↦ QuotientGroup.mk (s := H) g = q).card : ℝ) *
            φ (q.out • x) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := F n) (t := (Finset.univ : Finset (G ⧸ H)))
        (g := fun g : G ↦ QuotientGroup.mk (s := H) g) (fun _ _ ↦ Finset.mem_univ _)
        (f := fun g : G ↦ (φ (g • x) : ℝ))
      rw [← hfib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hconst : ∀ g ∈ (F n).filter (fun g ↦ QuotientGroup.mk (s := H) g = q),
          (φ (g • x) : ℝ) = φ (q.out • x) := by
        intro g hg
        have hgq : QuotientGroup.mk (s := H) g = q := (Finset.mem_filter.mp hg).2
        rw [← hgq]
        exact congr_arg φ (smul_out_eq_of_isSubgroupPeriodic hx g).symm
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have h_lim :
      ∫ y, (φ y : ℝ) ∂(periodicOrbitMeasure H x : Measure (G → A)) =
        ∑ q : G ⧸ H, (c : ℝ)⁻¹ * φ (q.out • x) := by
    rw [integral_periodicOrbitMeasure H x (fun y ↦ (φ y : ℝ)), Finset.mul_sum]
    dsimp only [c]
    rfl
  simp_rw [h_emp, h_lim]
  induction (Finset.univ : Finset (G ⧸ H)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hcoset_tendsto a).mul tendsto_const_nhds).add ih

end PeriodicOrbit

/-! ### 2. Completeness in $\bar{d}_{\mathcal{F}}$ and Besicovitch-Limit Principle -/

section CompletenessAndLimit

private lemma upperAsympDensityF_eq_limsup_filter_app {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    upperAsympDensityF F {g | P g} =
      Filter.limsup (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) atTop := by
  rw [upperAsympDensityF_def]
  congr 1 with n
  have heq : {g | P g} ∩ (F n : Set G) = (((F n).filter P : Finset G) : Set G) := by
    ext g; simp [and_comm]
  rw [heq, Set.ncard_coe_finset]

private lemma filter_card_div_bddAbove_app {G : Type*} (F : ℕ → Finset G)
    (P : G → Prop) [DecidablePred P] :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (((F n).filter P).card : ℝ) / ((F n).card : ℝ)) := by
  refine ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ ?_)⟩
  by_cases h0 : (F n).card = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (Finset.card_filter_le _ _))

/-- For any left Følner sequence `F` of an infinite discrete group `G`, `|(F N)| → ∞` as
`N → ∞`. -/
theorem tendsto_card_folner_atTop {G : Type*} [Group G] [Infinite G] [DecidableEq G]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) :
    Tendsto (fun N ↦ ((F N).card : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  let m : ℕ := Nat.floor (max 0 B) + 1
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
  obtain ⟨S, hS_card⟩ := Infinite.exists_subset_card_eq G (m + 1)
  have hev_all : ∀ᶠ N in atTop, ∀ g ∈ S,
      ((symmDiff (g • F N) (F N)).card : ℝ) / ((F N).card : ℝ) < 1 / (m : ℝ) := by
    rw [Filter.eventually_all_finset]
    intro g _
    exact (tendsto_order.mp (hF.2 g)).2 (1 / (m : ℝ)) (one_div_pos.mpr hm_pos)
  rw [Filter.eventually_atTop] at hev_all
  obtain ⟨N₀, hN₀⟩ := hev_all
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hgt : m < (F N).card := by
    by_contra hle
    push Not at hle
    obtain ⟨f₀, hf₀⟩ := hF.1 N
    let Simg := S.image (fun g ↦ g * f₀)
    have hSimg_card : Simg.card = m + 1 := by
      rw [Finset.card_image_of_injective _ (mul_left_injective f₀), hS_card]
    have hnot_sub : ¬ (Simg ⊆ F N) := fun hsub ↦ by
      have := Finset.card_le_card hsub
      omega
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨_, hu_img, hu_not⟩ := hnot_sub
    obtain ⟨g, hgS, rfl⟩ := Finset.mem_image.mp hu_img
    have hmem_symm : g * f₀ ∈ symmDiff (g • F N) (F N) :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨f₀, hf₀, rfl⟩, hu_not⟩)
    have hsymm_ge : (1 : ℝ) ≤ ((symmDiff (g • F N) (F N)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨g * f₀, hmem_symm⟩
    have hFN_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (hF.1 N).card_pos
    have hFN_le : ((F N).card : ℝ) ≤ m := Nat.cast_le.mpr hle
    have h1 : 1 / (m : ℝ) ≤ ((symmDiff (g • F N) (F N)).card : ℝ) / ((F N).card : ℝ) := by
      calc 1 / (m : ℝ)
          ≤ 1 / ((F N).card : ℝ) := one_div_le_one_div_of_le hFN_pos hFN_le
        _ ≤ ((symmDiff (g • F N) (F N)).card : ℝ) / ((F N).card : ℝ) :=
            div_le_div_of_nonneg_right hsymm_ge hFN_pos.le
    exact not_lt_of_ge h1 (hN₀ N hN g hgS)
  have hm_ge_B : B ≤ (m : ℝ) := by
    have h1 : max 0 B < (⌊max 0 B⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max 0 B)
    have h2 : (⌊max 0 B⌋₊ : ℝ) + 1 = (m : ℝ) := by dsimp [m]; push_cast; rfl
    exact (le_max_right 0 B).trans (h1.le.trans_eq h2)
  exact hm_ge_B.trans (Nat.cast_le.mpr hgt.le)

private def dbarStage (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => if N₀ 0 ≤ 0 then 1 else 0
  | N + 1 => if N₀ (dbarStage N₀ N) ≤ N + 1 then dbarStage N₀ N + 1 else dbarStage N₀ N

private lemma dbarStage_succ_le (N₀ : ℕ → ℕ) (N : ℕ) :
    dbarStage N₀ N ≤ dbarStage N₀ (N + 1) := by
  simp only [dbarStage]
  split_ifs <;> omega

private lemma dbarStage_monotone (N₀ : ℕ → ℕ) : Monotone (dbarStage N₀) :=
  monotone_nat_of_le_succ (dbarStage_succ_le N₀)

private lemma dbarStage_gt {N₀ : ℕ → ℕ} (hN₀_mono : StrictMono N₀) {k N : ℕ}
    (hN : N₀ k ≤ N) : k < dbarStage N₀ N := by
  induction N with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero ((hN₀_mono.id_le k).trans hN)
      subst hk0
      simp only [dbarStage]
      split_ifs
      omega
  | succ N ih =>
      by_cases hprev : k < dbarStage N₀ N
      · exact lt_of_lt_of_le hprev (dbarStage_succ_le N₀ N)
      · have hle : dbarStage N₀ N ≤ k := Nat.le_of_not_gt hprev
        have hN0_st : N₀ (dbarStage N₀ N) ≤ N + 1 := (hN₀_mono.monotone hle).trans hN
        have hst_succ : dbarStage N₀ (N + 1) = dbarStage N₀ N + 1 := by
          simp only [dbarStage, hN0_st, ↓reduceIte]
        have hk_eq : dbarStage N₀ N = k := by
          by_contra hne
          have hlt_k : dbarStage N₀ N < k := lt_of_le_of_ne hle hne
          have hN0_le_N : N₀ (dbarStage N₀ N) ≤ N :=
            Nat.lt_succ_iff.mp (lt_of_lt_of_le (hN₀_mono hlt_k) hN)
          exact absurd (dbarStage_gt hN₀_mono hN0_le_N) (lt_irrefl _)
        omega

private lemma dbarStage_spec (N₀ : ℕ → ℕ) {N : ℕ} (hpos : 0 < dbarStage N₀ N) :
    N₀ (dbarStage N₀ N - 1) ≤ N := by
  induction N with
  | zero =>
      simp only [dbarStage] at hpos ⊢
      split_ifs at hpos ⊢ with h0
      · simpa using h0
      · omega
  | succ N ih =>
      simp only [dbarStage] at hpos ⊢
      split_ifs at hpos ⊢ with h1
      · simpa using h1
      · exact (ih hpos).trans (Nat.le_succ N)

/-- **Completeness of symbolic shifts in $\bar{d}_{\mathcal{F}}$**: For any infinite countable
discrete group `G` with left Følner sequence `F` and nonempty alphabet `A`, every rapidly Cauchy
sequence `(xSeq k)` in `G → A` with `dbarSeqDist F (xSeq (k + 1)) (xSeq k) < 2 ^ (-k)` converges
in `dbarSeqDist F` to a configuration `x : G → A`. -/
theorem exists_tendsto_dbarSeqDist_of_cauchy {G A : Type*} [Group G] [Infinite G]
    [DecidableEq G] [Nonempty A] {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → (G → A)}
    (hcauchy : ∀ k : ℕ, dbarSeqDist F (xSeq (k + 1)) (xSeq k) < (1 / 2 : ℝ) ^ k) :
    ∃ x : G → A, Tendsto (fun k ↦ dbarSeqDist F (xSeq k) x) atTop (𝓝 0) := by
  classical
  have hM_ex : ∀ k : ℕ, ∃ M : ℕ, ∀ N ≥ M,
      (((F N).filter fun g ↦ xSeq (k + 1) g ≠ xSeq k g).card : ℝ) / ((F N).card : ℝ) <
        (1 / 2 : ℝ) ^ k := by
    intro k
    have hlt := hcauchy k
    rw [dbarSeqDist_def, upperAsympDensityF_eq_limsup_filter_app] at hlt
    have hev := eventually_lt_of_limsup_lt hlt (filter_card_div_bddAbove_app F _)
    rwa [Filter.eventually_atTop] at hev
  let M₀ : ℕ → ℕ := fun k ↦ (hM_ex k).choose
  have hM₀ : ∀ k : ℕ, ∀ N ≥ M₀ k,
      (((F N).filter fun g ↦ xSeq (k + 1) g ≠ xSeq k g).card : ℝ) / ((F N).card : ℝ) <
        (1 / 2 : ℝ) ^ k := fun k ↦ (hM_ex k).choose_spec
  let N₀ : ℕ → ℕ := Nat.rec (M₀ 0) fun k prev ↦ max (prev + 1) (M₀ (k + 1))
  have hN₀_mono : StrictMono N₀ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hN₀_ge : ∀ k : ℕ, M₀ k ≤ N₀ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let stage : ℕ → ℕ := dbarStage N₀
  have hstage_mono : Monotone stage := dbarStage_monotone N₀
  have hstage_gt : ∀ {k N : ℕ}, N₀ k ≤ N → k < stage N := dbarStage_gt hN₀_mono
  have hstage_spec : ∀ {N : ℕ}, 0 < stage N → N₀ (stage N - 1) ≤ N := dbarStage_spec N₀
  let x : G → A := fun g ↦
    if h : ∃ M : ℕ, g ∈ F M then xSeq (stage (Nat.find h) - 1) g else Classical.arbitrary A
  refine ⟨x, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dbarSeqDist_nonneg F _ _)]
  let Bk : Finset G := (Finset.range (N₀ k)).biUnion F
  have hlim_Bk : Tendsto (fun N : ℕ ↦ (Bk.card : ℝ) / ((F N).card : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_card_folner_atTop hF)
  have hlim_sum :
      Tendsto (fun N : ℕ ↦ (Bk.card : ℝ) / ((F N).card : ℝ) + 2 * (1 / 2 : ℝ) ^ k) atTop
        (𝓝 (2 * (1 / 2 : ℝ) ^ k)) := by
    simpa using hlim_Bk.add tendsto_const_nhds
  have hdbar_le : dbarSeqDist F (xSeq k) x ≤ 2 * (1 / 2 : ℝ) ^ k := by
    rw [dbarSeqDist_def, upperAsympDensityF_eq_limsup_filter_app]
    have hle_ev : ∀ᶠ N in atTop,
        (((F N).filter fun g ↦ xSeq k g ≠ x g).card : ℝ) / ((F N).card : ℝ) ≤
          (Bk.card : ℝ) / ((F N).card : ℝ) + 2 * (1 / 2 : ℝ) ^ k := by
      rw [Filter.eventually_atTop]
      refine ⟨N₀ k, fun N hN ↦ ?_⟩
      have hstN_pos : 0 < stage N := Nat.zero_lt_of_lt (hstage_gt hN)
      let stN := stage N - 1
      have hstN_spec : N₀ stN ≤ N := hstage_spec hstN_pos
      have hsub_discr : ((F N).filter fun g ↦ xSeq k g ≠ x g) ⊆
          Bk ∪ (Finset.Ico k stN).biUnion fun r ↦
            (F N).filter fun g ↦ xSeq (r + 1) g ≠ xSeq r g := by
        intro g hg
        obtain ⟨hgF, hg_ne⟩ := Finset.mem_filter.mp hg
        by_cases hgB : g ∈ Bk
        · exact Finset.mem_union_left _ hgB
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
          have hexM : ∃ M : ℕ, g ∈ F M := ⟨N, hgF⟩
          let Mg := Nat.find hexM
          have hMg_le_N : Mg ≤ N := Nat.find_min' hexM hgF
          have hN₀k_le_Mg : N₀ k ≤ Mg := by
            by_contra hltM
            exact hgB (Finset.mem_biUnion.mpr
              ⟨Mg, Finset.mem_range.mpr (Nat.lt_of_not_ge hltM), Nat.find_spec hexM⟩)
          have hstMg_gt : k < stage Mg := hstage_gt hN₀k_le_Mg
          have hstMg_le : stage Mg - 1 ≤ stN := Nat.sub_le_sub_right (hstage_mono hMg_le_N) 1
          have hxg_eq : x g = xSeq (stage Mg - 1) g := by
            dsimp only [x]
            exact dite_eq_left hexM
          rw [hxg_eq] at hg_ne
          have hex_step : ∃ r ∈ Finset.Ico k (stage Mg - 1), xSeq (r + 1) g ≠ xSeq r g := by
            by_contra hall
            push Not at hall
            have heq_all : ∀ m, k ≤ m → m ≤ stage Mg - 1 → xSeq m g = xSeq k g := by
              intro m hkm
              induction m, hkm using Nat.le_induction with
              | base => intro _; rfl
              | succ m hkm ih =>
                  intro hm_le
                  have hr := hall m (Finset.mem_Ico.mpr ⟨hkm, Nat.lt_of_succ_le hm_le⟩)
                  exact hr.trans (ih (Nat.le_of_succ_le hm_le))
            exact hg_ne (heq_all (stage Mg - 1) (Nat.le_sub_one_of_lt hstMg_gt) le_rfl).symm
          obtain ⟨r, hr_ico, hr_ne⟩ := hex_step
          obtain ⟨hkr, hr_lt⟩ := Finset.mem_Ico.mp hr_ico
          exact ⟨r, Finset.mem_Ico.mpr ⟨hkr, hr_lt.trans_le hstMg_le⟩,
            Finset.mem_filter.mpr ⟨hgF, hr_ne⟩⟩
      have hcard_bound :
          (((F N).filter fun g ↦ xSeq k g ≠ x g).card : ℝ) ≤
            (Bk.card : ℝ) + ∑ r ∈ Finset.Ico k stN,
              (((F N).filter fun g ↦ xSeq (r + 1) g ≠ xSeq r g).card : ℝ) := by
        have h1 : ((F N).filter fun g ↦ xSeq k g ≠ x g).card ≤
            Bk.card + ∑ r ∈ Finset.Ico k stN,
              ((F N).filter fun g ↦ xSeq (r + 1) g ≠ xSeq r g).card :=
          (Finset.card_le_card hsub_discr).trans
            ((Finset.card_union_le _ _).trans (add_le_add le_rfl Finset.card_biUnion_le))
        exact_mod_cast h1
      have hFN_pos : (0 : ℝ) < (F N).card := Nat.cast_pos.mpr (hF.1 N).card_pos
      calc (((F N).filter fun g ↦ xSeq k g ≠ x g).card : ℝ) / ((F N).card : ℝ)
          ≤ ((Bk.card : ℝ) + ∑ r ∈ Finset.Ico k stN,
              (((F N).filter fun g ↦ xSeq (r + 1) g ≠ xSeq r g).card : ℝ)) / ((F N).card : ℝ) :=
            div_le_div_of_nonneg_right hcard_bound hFN_pos.le
        _ = (Bk.card : ℝ) / ((F N).card : ℝ) + ∑ r ∈ Finset.Ico k stN,
              (((F N).filter fun g ↦ xSeq (r + 1) g ≠ xSeq r g).card : ℝ) / ((F N).card : ℝ) := by
            rw [add_div, Finset.sum_div]
        _ ≤ (Bk.card : ℝ) / ((F N).card : ℝ) + ∑ r ∈ Finset.Ico k stN, (1 / 2 : ℝ) ^ r := by
            refine add_le_add le_rfl (Finset.sum_le_sum fun r hr ↦ ?_)
            have hr_le : r ≤ stN := (Finset.mem_Ico.mp hr).2.le
            have hNr_le : M₀ r ≤ N :=
              (hN₀_ge r).trans ((hN₀_mono.monotone hr_le).trans hstN_spec)
            exact (hM₀ r N hNr_le).le
        _ ≤ (Bk.card : ℝ) / ((F N).card : ℝ) + 2 * (1 / 2 : ℝ) ^ k := by
            refine add_le_add le_rfl ?_
            have hgeom : ∑ i ∈ Finset.range (stN - k), (1 / 2 : ℝ) ^ (k + i) ≤
                2 * (1 / 2 : ℝ) ^ k := by
              have hfactor : ∑ i ∈ Finset.range (stN - k), (1 / 2 : ℝ) ^ (k + i) =
                  (1 / 2 : ℝ) ^ k * ∑ i ∈ Finset.range (stN - k), (1 / 2 : ℝ) ^ i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [pow_add]
              rw [hfactor]
              have hsum_half : ∑ i ∈ Finset.range (stN - k), (1 / 2 : ℝ) ^ i ≤ 2 := by
                rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) (stN - k)]
                have hdiv : ((1 / 2 : ℝ) ^ (stN - k) - 1) / (1 / 2 - 1) =
                    2 - 2 * (1 / 2 : ℝ) ^ (stN - k) := by ring
                have hp := pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (stN - k)
                linarith
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
            have hico_eq : ∑ r ∈ Finset.Ico k stN, (1 / 2 : ℝ) ^ r =
                ∑ i ∈ Finset.range (stN - k), (1 / 2 : ℝ) ^ (k + i) := by
              by_cases hkst : k ≤ stN
              · rw [Finset.sum_Ico_eq_sum_range]
              · rw [Finset.Ico_eq_empty (not_lt_of_ge (Nat.le_of_not_ge hkst)),
                  Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hkst),
                  Finset.range_zero, Finset.sum_empty, Finset.sum_empty]
            rw [hico_eq]
            exact hgeom
    calc Filter.limsup
          (fun N ↦ (((F N).filter fun g ↦ xSeq k g ≠ x g).card : ℝ) / ((F N).card : ℝ)) atTop
        ≤ Filter.limsup
            (fun N ↦ (Bk.card : ℝ) / ((F N).card : ℝ) + 2 * (1 / 2 : ℝ) ^ k) atTop :=
          limsup_le_limsup hle_ev
            (isCoboundedUnder_le_of_le atTop fun _ ↦ by positivity)
            ⟨(Bk.card : ℝ) + 2 * (1 / 2 : ℝ) ^ k,
              eventually_map.mpr (Eventually.of_forall fun N ↦ by
              by_cases h0 : (F N).card = 0
              · simp [h0]
              · have h1 : (Bk.card : ℝ) / ((F N).card : ℝ) ≤ (Bk.card : ℝ) :=
                  div_le_self (Nat.cast_nonneg _)
                    (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0))
                linarith)⟩
      _ = 2 * (1 / 2 : ℝ) ^ k := hlim_sum.limsup_eq
  calc dbarSeqDist F (xSeq k) x
      ≤ 2 * (1 / 2 : ℝ) ^ k := hdbar_le
    _ ≤ 2 * (1 / 2 : ℝ) ^ k₀ :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
          (by norm_num)
    _ < ε := by linarith

private lemma gen_congr_topologicalSpace {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X]
    {t₁ t₂ : TopologicalSpace X} (ht : t₁ = t₂)
    (ho₁ : @OpensMeasurableSpace X t₁ _) (ho₂ : @OpensMeasurableSpace X t₂ _)
    (F : ℕ → Finset G) (μ : ProbabilityMeasure X) (x : X) :
    x ∈ @Gen G X _ t₁ _ ho₁ ‹MulAction G X› F μ ↔
      x ∈ @Gen G X _ t₂ _ ho₂ ‹MulAction G X› F μ := by
  subst ht; rfl

/-- **Periodic $\bar{d}_{\mathcal{F}}$-limit corollary**: If `(xSeq m)` is a sequence of
`HSeq m`-periodic configurations in `G → A` (with `[G : HSeq m] < ∞`) converging in `dbarSeqDist F`
to `x : G → A`, then `xSeq m → x` in the Besicovitch pseudometric `besicovitchDist F` (for any
admissible metric generating the product topology) and `x` is generic along `F` for some
shift-invariant Borel probability measure `μ` with zero amenable Kolmogorov–Sinai entropy and
discrete spectrum. -/
theorem exists_generic_zeroEntropy_discreteSpectrum_of_dbar_periodic_limit
    {G A : Type*} [Group G] [Countable G] [Infinite G] [DecidableEq G]
    [Finite A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]
    (m : MetricSpace (G → A))
    (hmet : m.toUniformSpace.toTopologicalSpace = Pi.topologicalSpace)
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F)
    {xSeq : ℕ → (G → A)} {x : G → A}
    (HSeq : ℕ → Subgroup G) [∀ k : ℕ, (HSeq k).FiniteIndex]
    (hper : ∀ k : ℕ, IsSubgroupPeriodic G (HSeq k) (xSeq k))
    (hdbar : Tendsto (fun k ↦ dbarSeqDist F (xSeq k) x) atTop (𝓝 0)) :
    Tendsto (fun k ↦ @besicovitchDist G (G → A) m.toPseudoMetricSpace
      (shiftMulAction G A).toSMul F (xSeq k) x) atTop (𝓝 0) ∧
    ∃ (μ : ProbabilityMeasure (G → A))
      (_hμ_inv : @SMulInvariantMeasure G (G → A) (shiftMulAction G A).toSMul _
        (μ : Measure (G → A))),
      x ∈ @Gen G (G → A) _ Pi.topologicalSpace _ _ (shiftMulAction G A) F μ ∧
      @amenableKSEntropy (G → A) _ G _ (shiftMulAction G A) (μ : Measure (G → A)) = 0 ∧
      @HasGroupDiscreteSpectrum G _ (G → A) _ (shiftMulAction G A)
        (@MeasurableConstSMul.mk G (G → A) (shiftMulAction G A).toSMul _
          fun g ↦ Measurable.of_eval fun h ↦ measurable_pi_apply (h * g))
        (μ : Measure (G → A)) _ := by
  let _ : MulAction G (G → A) := shiftMulAction G A
  have hcomp_pi : @CompactSpace (G → A) Pi.topologicalSpace := inferInstance
  have hcomp_m : @CompactSpace (G → A) m.toUniformSpace.toTopologicalSpace := hmet.symm ▸ hcomp_pi
  have hbdd_m : @BoundedSpace (G → A) m.toPseudoMetricSpace.toBornology := by
    refine ⟨?_⟩
    have hc : @IsCompact (G → A) m.toUniformSpace.toTopologicalSpace Set.univ :=
      @isCompact_univ (G → A) m.toUniformSpace.toTopologicalSpace hcomp_m
    exact @IsCompact.isBounded (G → A) m.toPseudoMetricSpace Set.univ hc
  have hbes : Tendsto (fun k ↦ @besicovitchDist G (G → A) m.toPseudoMetricSpace
      (shiftMulAction G A).toSMul F (xSeq k) x) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := (uniformEquiv_besicovitchDist_dbarSeqDist m hmet).2 ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hdbar) δ hδ
    refine ⟨K, fun k hk ↦ ?_⟩
    have hd_lt : dbarSeqDist F (xSeq k) x < δ := by
      have h1 := hK k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (dbarSeqDist_nonneg F _ _)] at h1
      exact h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (@besicovitchDist_nonneg G (G → A) m.toPseudoMetricSpace hbdd_m
        (shiftMulAction G A).toSMul F _ _)]
    exact hmod F hF (xSeq k) x hd_lt
  refine ⟨hbes, ?_⟩
  have hborel_pi : @BorelSpace (G → A) Pi.topologicalSpace _ := inferInstance
  have hborel_m : @BorelSpace (G → A) m.toUniformSpace.toTopologicalSpace _ := hmet.symm ▸ hborel_pi
  have hopens_pi : @OpensMeasurableSpace (G → A) Pi.topologicalSpace _ := inferInstance
  have hopens_m : @OpensMeasurableSpace (G → A) m.toUniformSpace.toTopologicalSpace _ :=
    hmet.symm ▸ hopens_pi
  have hcont_pi : @ContinuousConstSMul G (G → A) Pi.topologicalSpace (shiftMulAction G A).toSMul :=
    ⟨fun g ↦ continuous_pi fun h ↦ continuous_apply (h * g)⟩
  have hcont_smul : @ContinuousConstSMul G (G → A) m.toUniformSpace.toTopologicalSpace
      (shiftMulAction G A).toSMul := hmet.symm ▸ hcont_pi
  have hgen_m : ∀ k : ℕ, xSeq k ∈ @Gen G (G → A) _ m.toUniformSpace.toTopologicalSpace _ hopens_m
      (shiftMulAction G A) F (periodicOrbitMeasure (HSeq k) (xSeq k)) :=
    fun k ↦ (gen_congr_topologicalSpace hmet.symm hopens_pi hopens_m F
      (periodicOrbitMeasure (HSeq k) (xSeq k)) (xSeq k)).mp
      (mem_gen_periodicOrbitMeasure hF (hper k))
  obtain ⟨μ, hμ_inv, hx_gen, hμ_zero, hμ_disc, _⟩ :=
    @exists_generic_zeroEntropy_discreteSpectrum_of_tendsto_periodic G _ _ _ (G → A) m hcomp_m
      _ hborel_m (shiftMulAction G A) hcont_smul F hF
      xSeq (fun k ↦ periodicOrbitMeasure (HSeq k) (xSeq k)) x
      (fun k ↦ smulInvariantMeasure_periodicOrbitMeasure (hper k))
      (fun k ↦ existsFiniteIndexStabilizerAE_periodicOrbitMeasure (hper k))
      hgen_m hbes
  exact ⟨μ, hμ_inv, (gen_congr_topologicalSpace hmet hopens_m hopens_pi F μ x).mp hx_gen,
    hμ_zero, hμ_disc⟩

end CompletenessAndLimit

end Papers.arxiv_2510_26572
