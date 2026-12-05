module

public import Papers.arxiv_2511_13850.NondiscreteSpaces
public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Measure-Algebra Stone Space and Cone Counterexamples with the Suslin Property

Lean 4 formalization with standard Lean axioms of the countable-chain-condition (`ccc`) nondiscrete
counterexamples in Section 4.2 ("Nondiscrete spaces") of István Juhász, Jan van Mill, and Lajos
Soukup, *Condensations with extra properties* (`arXiv:2511.13850v1`,
`Condensations_4.tex`, public-domain dedication `CC0 1.0`).

## Main declarations

- `Papers.arxiv_2511_13850.UnitIntervalMeasureAlgebra`,
  `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneSpace`:
  the reduced measure algebra of Lebesgue probability measure on the unit interval $\mathbb{I}$ and
  its compact Hausdorff zero-dimensional Stone spectrum.
- `Papers.arxiv_2511_13850.hasSuslinProperty_unitIntervalMeasureStoneSpace`,
  `Papers.arxiv_2511_13850.topologicalWeight_unitIntervalMeasureStoneSpace_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_unitIntervalMeasureStoneSpace`,
  `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneSpace_counterexample`:
  `UnitIntervalMeasureStoneSpace` satisfies the Suslin property (`ccc`), has topological weight at
  most $\mathfrak{c}$, and is nowhere separable, so its countable topological sum condenses onto an
  infinite separable Tychonoff space of weight at most $\mathfrak{c}$ while condensing onto no
  Hausdorff Baire separable space (and in particular onto no compact separable Hausdorff space).
- `Papers.arxiv_2511_13850.hasSuslinProperty_prod_of_secondCountableTopology`,
  `Papers.arxiv_2511_13850.hasSuslinProperty_sigma_of_countable`:
  product permanence of `HasSuslinProperty` with any second-countable factor and countable
  topological-sum permanence.
- `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneCone`,
  `Papers.arxiv_2511_13850.hasSuslinProperty_unitIntervalMeasureStoneCone`,
  `Papers.arxiv_2511_13850.topologicalWeight_unitIntervalMeasureStoneCone_le_continuum`,
  `Papers.arxiv_2511_13850.isNowhereSeparable_unitIntervalMeasureStoneCone`,
  `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneCone_counterexample`:
  the topological cone over `UnitIntervalMeasureStoneSpace` is a `ccc` continuum of weight at most
  $\mathfrak{c}$ that is nowhere separable, yielding a countable sum of `ccc` continua answering
  Question 2.7 of Arhangel'skii and Buzyakova in the negative.

## Source correspondence

In `Condensations_4.tex` (`arXiv:2511.13850v1`):

- Section 4.2 (`lines 268--269`, `ccc` nondiscrete examples via the Stone space of the reduced
  measure algebra of $\mathbb{I}$ and its connected cone):
  - Stone space of the reduced measure algebra of $\mathbb{I}$:
    `Papers.arxiv_2511_13850.UnitIntervalMeasureAlgebra`,
    `Papers.arxiv_2511_13850.unitIntervalMeasureAlgebra_def`,
    `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneSpace`,
    `Papers.arxiv_2511_13850.unitIntervalMeasureStoneSpace_def`,
    `Papers.arxiv_2511_13850.hasSuslinProperty_unitIntervalMeasureStoneSpace`,
    `Papers.arxiv_2511_13850.topologicalWeight_unitIntervalMeasureStoneSpace_le_continuum`,
    `Papers.arxiv_2511_13850.isNowhereSeparable_unitIntervalMeasureStoneSpace`,
    `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneSpace_counterexample`.
  - Connected `ccc` cone over the Stone space of the reduced measure algebra of $\mathbb{I}$:
    `Papers.arxiv_2511_13850.hasSuslinProperty_prod_of_secondCountableTopology`,
    `Papers.arxiv_2511_13850.hasSuslinProperty_sigma_of_countable`,
    `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneCone`,
    `Papers.arxiv_2511_13850.unitIntervalMeasureStoneCone_def`,
    `Papers.arxiv_2511_13850.hasSuslinProperty_unitIntervalMeasureStoneCone`,
    `Papers.arxiv_2511_13850.topologicalWeight_unitIntervalMeasureStoneCone_le_continuum`,
    `Papers.arxiv_2511_13850.isNowhereSeparable_unitIntervalMeasureStoneCone`,
    `Papers.arxiv_2511_13850.sigma_nat_unitIntervalMeasureStoneCone_counterexample`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2511_13850

open TopologicalSpace Cardinal Function MeasureTheory Set Topology
open PaperLib (SubspaceCollapse)
open scoped ENNReal

/-! ### 1. Product and Countable-Sum Permanence of the Suslin Property -/

section SuslinPermanence

universe u v

/-- If `X` has the Suslin property (`c(X) ≤ ℵ₀`) and `Y` has a second-countable topology, then
the product space `X × Y` has the Suslin property. -/
theorem hasSuslinProperty_prod_of_secondCountableTopology {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]
    (hX : HasSuslinProperty X) : HasSuslinProperty (X × Y) := by
  rw [hasSuslinProperty_iff, cellularity_def]
  refine csSup_le (nonempty_cellularity_set (X × Y)) ?_
  rintro κ ⟨𝒞, h𝒞, rfl⟩
  obtain ⟨ℬ, hℬ_cnt, -, hℬ_basis⟩ := exists_countable_basis Y
  have : Countable ↥ℬ := hℬ_cnt.to_subtype
  have hchoice : ∀ W : ↥𝒞, ∃ (U : Set X) (b : ↥ℬ),
      IsOpen U ∧ U.Nonempty ∧ b.1.Nonempty ∧ U ×ˢ b.1 ⊆ W.1 := fun W ↦ by
    obtain ⟨⟨x₀, y₀⟩, hxy₀⟩ := h𝒞.nonempty W.2
    obtain ⟨U₀, V₀, hU₀o, hV₀o, hx₀U, hy₀V, hUV⟩ :=
      isOpen_prod_iff.mp (h𝒞.isOpen W.2) x₀ y₀ hxy₀
    obtain ⟨b, hbℬ, hy₀b, hbV₀⟩ := hℬ_basis.exists_subset_of_mem_open hy₀V hV₀o
    exact ⟨U₀, ⟨b, hbℬ⟩, hU₀o, ⟨x₀, hx₀U⟩, ⟨y₀, hy₀b⟩,
      (Set.prod_mono Subset.rfl hbV₀).trans hUV⟩
  choose uOf bOf hu_open hu_ne hb_ne hprod_sub using hchoice
  let Fib : ↥ℬ → Type (max u v) := fun b ↦ {W : ↥𝒞 // bOf W = b}
  have hFib_cnt : ∀ b : ↥ℬ, Countable (Fib b) := fun b ↦ by
    let 𝒟 : Set (Set X) := Set.range fun z : Fib b ↦ uOf z.1
    have hdisj : ∀ {z₁ z₂ : Fib b}, z₁ ≠ z₂ → Disjoint (uOf z₁.1) (uOf z₂.1) :=
      fun {z₁ z₂} hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        obtain ⟨y, hy⟩ := hb_ne z₁.1
        have hy₁ : y ∈ (bOf z₁.1).1 := hy
        have hy₂ : y ∈ (bOf z₂.1).1 := z₂.2.symm ▸ z₁.2 ▸ hy
        have hW_ne : z₁.1.1 ≠ z₂.1.1 := fun hEq ↦
          hne (Subtype.ext (Subtype.ext hEq))
        have hxy₁ : (x, y) ∈ z₁.1.1 := hprod_sub z₁.1 ⟨hx₁, hy₁⟩
        have hxy₂ : (x, y) ∈ z₂.1.1 := hprod_sub z₂.1 ⟨hx₂, hy₂⟩
        exact Set.disjoint_left.mp (h𝒞.pairwiseDisjoint z₁.1.2 z₂.1.2 hW_ne) hxy₁ hxy₂
    have h𝒟_cell : IsCellularFamily 𝒟 := by
      refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨z, rfl⟩
        exact ⟨hu_open z.1, hu_ne z.1⟩
      · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
        exact hdisj fun hz ↦ hne (congrArg (fun z : Fib b ↦ uOf z.1) hz)
    have h𝒟_cnt : 𝒟.Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
      (card_le_cellularity_of_isCellularFamily h𝒟_cell).trans (hasSuslinProperty_iff.mp hX)
    have : Countable ↥𝒟 := h𝒟_cnt.to_subtype
    have hinj : Function.Injective (fun z : Fib b ↦ (⟨uOf z.1, z, rfl⟩ : ↥𝒟)) :=
      fun z₁ z₂ hEq ↦ by
        by_contra hne
        have hu_eq : uOf z₁.1 = uOf z₂.1 := congrArg Subtype.val hEq
        obtain ⟨x, hx⟩ := hu_ne z₁.1
        exact Set.disjoint_left.mp (hdisj hne) hx (hu_eq ▸ hx)
    exact hinj.countable
  have h𝒞_inj : Function.Injective (fun W : ↥𝒞 ↦ (⟨bOf W, ⟨W, rfl⟩⟩ : Σ b : ↥ℬ, Fib b)) :=
    Function.LeftInverse.injective (g := fun p ↦ p.2.1) fun _ ↦ rfl
  have : Countable ↥𝒞 := h𝒞_inj.countable
  exact Cardinal.mk_le_aleph0

/-- Every countable topological sum of spaces with the Suslin property has the Suslin property. -/
theorem hasSuslinProperty_sigma_of_countable {ι : Type u} [Countable ι] {X : ι → Type v}
    [∀ i, TopologicalSpace (X i)] (hX : ∀ i, HasSuslinProperty (X i)) :
    HasSuslinProperty (Σ i, X i) := by
  rw [hasSuslinProperty_iff, cellularity_def]
  refine csSup_le (nonempty_cellularity_set (Σ i, X i)) ?_
  rintro κ ⟨𝒞, h𝒞, rfl⟩
  have hhit : ∀ W : ↥𝒞, ∃ i : ι, (Sigma.mk i ⁻¹' W.1).Nonempty := fun W ↦ by
    obtain ⟨⟨i, x⟩, hix⟩ := h𝒞.nonempty W.2
    exact ⟨i, x, hix⟩
  choose iOf hi_ne using hhit
  let Fib : ι → Type (max u v) := fun i ↦ {W : ↥𝒞 // iOf W = i}
  have hFib_cnt : ∀ i : ι, Countable (Fib i) := fun i ↦ by
    let preOf : Fib i → Set (X i) := fun z ↦ Sigma.mk i ⁻¹' z.1.1
    let 𝒟 : Set (Set (X i)) := Set.range preOf
    have hdisj : ∀ {z₁ z₂ : Fib i}, z₁ ≠ z₂ → Disjoint (preOf z₁) (preOf z₂) :=
      fun {z₁ z₂} hne ↦
        (h𝒞.pairwiseDisjoint z₁.1.2 z₂.1.2
          (fun hEq ↦ hne (Subtype.ext (Subtype.ext hEq)))).preimage (Sigma.mk i)
    have h𝒟_cell : IsCellularFamily 𝒟 := by
      refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
      · rintro _ ⟨⟨W, rfl⟩, rfl⟩
        exact ⟨(h𝒞.isOpen W.2).preimage continuous_sigmaMk, hi_ne W⟩
      · rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ hne
        exact hdisj fun hz ↦ hne (congrArg preOf hz)
    have h𝒟_cnt : 𝒟.Countable := Cardinal.le_aleph0_iff_set_countable.mp <|
      (card_le_cellularity_of_isCellularFamily h𝒟_cell).trans (hasSuslinProperty_iff.mp (hX i))
    have : Countable ↥𝒟 := h𝒟_cnt.to_subtype
    have hinj : Function.Injective (fun z : Fib i ↦ (⟨preOf z, z, rfl⟩ : ↥𝒟)) :=
      fun z₁ z₂ hEq ↦ by
        by_contra hne
        have hp_eq : preOf z₁ = preOf z₂ := congrArg Subtype.val hEq
        have hne_set : (preOf z₁).Nonempty := by
          obtain ⟨W, rfl⟩ := z₁
          exact hi_ne W
        obtain ⟨x, hx⟩ := hne_set
        exact Set.disjoint_left.mp (hdisj hne) hx (hp_eq ▸ hx)
    exact hinj.countable
  have h𝒞_inj : Function.Injective (fun W : ↥𝒞 ↦ (⟨iOf W, ⟨W, rfl⟩⟩ : Σ i : ι, Fib i)) :=
    Function.LeftInverse.injective (g := fun p ↦ p.2.1) fun _ ↦ rfl
  have : Countable ↥𝒞 := h𝒞_inj.countable
  exact Cardinal.mk_le_aleph0

end SuslinPermanence

/-! ### 2. Stone Space of the Reduced Measure Algebra of the Unit Interval -/

section UnitIntervalMeasureStoneSpaceSection

universe v

private lemma polishSpace_unitInterval : PolishSpace unitInterval :=
  polishSpace_of_compact_t2_secondCountable unitInterval

private lemma standardBorelSpace_unitInterval : StandardBorelSpace unitInterval := by
  let _ : PolishSpace unitInterval := polishSpace_unitInterval
  exact inferInstance

private lemma isAtomless_volume_unitInterval :
    MeasureTheory.IsAtomless (MeasureTheory.volume : MeasureTheory.Measure unitInterval) := by
  let _ : StandardBorelSpace unitInterval := standardBorelSpace_unitInterval
  exact MeasureTheory.isAtomless_iff_nullSingletonClass.mpr inferInstance

/-- The reduced measure algebra of canonical Lebesgue probability measure on `unitInterval`. -/
@[expose] def UnitIntervalMeasureAlgebra : Type :=
  MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)

/-- Definitional unfolding of `Papers.arxiv_2511_13850.UnitIntervalMeasureAlgebra`. -/
lemma unitIntervalMeasureAlgebra_def :
    UnitIntervalMeasureAlgebra =
      MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval) :=
  rfl

/-- Boolean algebra structure on `UnitIntervalMeasureAlgebra`. -/
noncomputable instance instBooleanAlgebraUnitIntervalMeasureAlgebra :
    BooleanAlgebra UnitIntervalMeasureAlgebra :=
  inferInstanceAs
    (BooleanAlgebra
      (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)))

/-- Nontriviality of `UnitIntervalMeasureAlgebra`. -/
instance instNontrivialUnitIntervalMeasureAlgebra :
    Nontrivial UnitIntervalMeasureAlgebra :=
  inferInstanceAs
    (Nontrivial
      (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)))

/-- Atomlessness of `UnitIntervalMeasureAlgebra`. -/
instance instIsAtomlessUnitIntervalMeasureAlgebra :
    BooleanAlgebra.IsAtomless UnitIntervalMeasureAlgebra := by
  let _ : MeasureTheory.IsAtomless (MeasureTheory.volume : MeasureTheory.Measure unitInterval) :=
    isAtomless_volume_unitInterval
  exact inferInstanceAs
    (BooleanAlgebra.IsAtomless
      (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)))

/-- Fréchet--Nikodym metric space structure on `UnitIntervalMeasureAlgebra`. -/
noncomputable instance instMetricSpaceUnitIntervalMeasureAlgebra :
    MetricSpace UnitIntervalMeasureAlgebra :=
  inferInstanceAs
    (MetricSpace
      (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)))

/-- Completeness of the Fréchet--Nikodym metric on `UnitIntervalMeasureAlgebra`. -/
noncomputable instance instCompleteSpaceUnitIntervalMeasureAlgebra :
    CompleteSpace UnitIntervalMeasureAlgebra :=
  inferInstanceAs
    (CompleteSpace
      (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval)))

/-- Separability of the Fréchet--Nikodym metric on `UnitIntervalMeasureAlgebra` via its isometric
indicator embedding into $L^1(\mathbb{I})$. -/
instance instSeparableSpaceUnitIntervalMeasureAlgebra :
    SeparableSpace UnitIntervalMeasureAlgebra := by
  change SeparableSpace
    (MeasureTheory.MeasureAlgebra (MeasureTheory.volume : MeasureTheory.Measure unitInterval))
  let _ : StandardBorelSpace unitInterval := standardBorelSpace_unitInterval
  let _ : Fact ((1 : ℝ≥0∞) ≤ 1) := ⟨le_rfl⟩
  let _ : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology
      (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) :=
    inferInstance
  exact (MeasureAlgebra.isometry_toLp
    (μ := (MeasureTheory.volume : MeasureTheory.Measure unitInterval))).isEmbedding.separableSpace

/-- The Stone spectrum of the reduced measure algebra `UnitIntervalMeasureAlgebra` of the unit
interval $\mathbb{I}$. -/
@[expose] def UnitIntervalMeasureStoneSpace : Type :=
  StoneSpectrum UnitIntervalMeasureAlgebra

/-- Definitional unfolding of `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneSpace`. -/
lemma unitIntervalMeasureStoneSpace_def :
    UnitIntervalMeasureStoneSpace = StoneSpectrum UnitIntervalMeasureAlgebra :=
  rfl

/-- Stone topology on `UnitIntervalMeasureStoneSpace`. -/
instance instTopologicalSpaceUnitIntervalMeasureStoneSpace :
    TopologicalSpace UnitIntervalMeasureStoneSpace :=
  inferInstanceAs (TopologicalSpace (StoneSpectrum UnitIntervalMeasureAlgebra))

/-- Compactness of `UnitIntervalMeasureStoneSpace`. -/
instance instCompactSpaceUnitIntervalMeasureStoneSpace :
    CompactSpace UnitIntervalMeasureStoneSpace :=
  inferInstanceAs (CompactSpace (StoneSpectrum UnitIntervalMeasureAlgebra))

/-- Hausdorff separation of `UnitIntervalMeasureStoneSpace`. -/
instance instT2SpaceUnitIntervalMeasureStoneSpace :
    T2Space UnitIntervalMeasureStoneSpace :=
  inferInstanceAs (T2Space (StoneSpectrum UnitIntervalMeasureAlgebra))

/-- Tychonoff separation of `UnitIntervalMeasureStoneSpace`. -/
instance instT35SpaceUnitIntervalMeasureStoneSpace :
    T35Space UnitIntervalMeasureStoneSpace :=
  inferInstanceAs (T35Space (StoneSpectrum UnitIntervalMeasureAlgebra))

/-- Zero-dimensionality of `UnitIntervalMeasureStoneSpace`. -/
instance instZeroDimensionalSpaceUnitIntervalMeasureStoneSpace :
    ZeroDimensionalSpace UnitIntervalMeasureStoneSpace :=
  inferInstanceAs (ZeroDimensionalSpace (StoneSpectrum UnitIntervalMeasureAlgebra))

/-- Nonemptiness of `UnitIntervalMeasureStoneSpace`. -/
instance instNonemptyUnitIntervalMeasureStoneSpace :
    Nonempty UnitIntervalMeasureStoneSpace :=
  StoneSpectrum.nonempty_iff_nontrivial.mpr inferInstance

/-- `UnitIntervalMeasureStoneSpace` satisfies the Suslin property (`ccc`): every cellular family of
pairwise disjoint nonempty open subsets is countable. -/
theorem hasSuslinProperty_unitIntervalMeasureStoneSpace :
    HasSuslinProperty UnitIntervalMeasureStoneSpace := by
  change HasSuslinProperty (StoneSpectrum UnitIntervalMeasureAlgebra)
  rw [hasSuslinProperty_iff, cellularity_def]
  refine csSup_le (nonempty_cellularity_set (StoneSpectrum UnitIntervalMeasureAlgebra)) ?_
  rintro κ ⟨𝒞, h𝒞, rfl⟩
  let μ₀ : MeasureTheory.Measure unitInterval := MeasureTheory.volume
  have hchoice : ∀ W : ↥𝒞, ∃ a : UnitIntervalMeasureAlgebra,
      a ≠ ⊥ ∧ (StoneSpectrum.basicSet a).Nonempty ∧ StoneSpectrum.basicSet a ⊆ W.1 := fun W ↦ by
    obtain ⟨x₀, hx₀⟩ := h𝒞.nonempty W.2
    obtain ⟨B, ⟨a, rfl⟩, hx₀B, hBW⟩ :=
      StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open
        hx₀ (h𝒞.isOpen W.2)
    have ha_ne : a ≠ ⊥ := fun hbot ↦ x₀.bot_notMem (hbot ▸ hx₀B)
    exact ⟨a, ha_ne, ⟨x₀, hx₀B⟩, hBW⟩
  choose aOf ha_ne ha_set_ne ha_sub using hchoice
  have ha_disj : ∀ {W₁ W₂ : ↥𝒞}, W₁ ≠ W₂ → Disjoint (aOf W₁) (aOf W₂) :=
    fun {W₁ W₂} hne ↦ by
      have hW_ne : W₁.1 ≠ W₂.1 := fun hEq ↦ hne (Subtype.ext hEq)
      have hset_disj : Disjoint (StoneSpectrum.basicSet (aOf W₁))
          (StoneSpectrum.basicSet (aOf W₂)) :=
        (h𝒞.pairwiseDisjoint W₁.2 W₂.2 hW_ne).mono (ha_sub W₁) (ha_sub W₂)
      have hempty : StoneSpectrum.basicSet (aOf W₁ ⊓ aOf W₂) = StoneSpectrum.basicSet ⊥ := by
        rw [StoneSpectrum.basicSet_inf, StoneSpectrum.basicSet_bot,
          Set.disjoint_iff_inter_eq_empty.mp hset_disj]
      exact disjoint_iff.mpr (StoneSpectrum.basicSet_injective hempty)
  have ha_inj : Function.Injective aOf := fun W₁ W₂ hEq ↦ by
    by_contra hne
    have hd := ha_disj hne
    rw [hEq] at hd
    exact ha_ne W₂ (disjoint_self.mp hd)
  let 𝒜 : Set (MeasureTheory.MeasureAlgebra μ₀) := Set.range aOf
  have h𝒜_ne : ∀ a ∈ 𝒜, a ≠ ⊥ := by
    rintro _ ⟨W, rfl⟩
    exact ha_ne W
  have h𝒜_disj : 𝒜.Pairwise Disjoint := by
    rintro _ ⟨W₁, rfl⟩ _ ⟨W₂, rfl⟩ hne
    exact ha_disj fun hW ↦ hne (congrArg aOf hW)
  have h𝒜_cnt : 𝒜.Countable :=
    MeasureAlgebra.HasCountableChainCondition.countable_of_pairwise_disjoint h𝒜_ne h𝒜_disj
  have : Countable ↥𝒜 := h𝒜_cnt.to_subtype
  have h𝒞_inj : Function.Injective (fun W : ↥𝒞 ↦ (⟨aOf W, W, rfl⟩ : ↥𝒜)) :=
    fun W₁ W₂ hEq ↦ ha_inj (congrArg Subtype.val hEq)
  have : Countable ↥𝒞 := h𝒞_inj.countable
  exact Cardinal.mk_le_aleph0

/-- `UnitIntervalMeasureStoneSpace` has topological weight at most $\mathfrak{c}$. -/
theorem topologicalWeight_unitIntervalMeasureStoneSpace_le_continuum :
    topologicalWeight UnitIntervalMeasureStoneSpace ≤ (𝔠 : Cardinal.{0}) := by
  change topologicalWeight (StoneSpectrum UnitIntervalMeasureAlgebra) ≤ (𝔠 : Cardinal.{0})
  obtain ⟨j, hj⟩ := exists_isEmbedding_hilbertCube UnitIntervalMeasureAlgebra
  have hcard_hilb : #HilbertCube = (𝔠 : Cardinal.{0}) := by
    change #(ℕ → Set.Icc (0 : ℝ) 1) = (𝔠 : Cardinal.{0})
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.mk_Icc_real zero_lt_one,
      Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id, Cardinal.continuum_power_aleph0]
  have hcard_alg : #UnitIntervalMeasureAlgebra ≤ (𝔠 : Cardinal.{0}) :=
    (Cardinal.mk_le_of_injective hj.injective).trans_eq hcard_hilb
  exact (topologicalWeight_le_card_of_isTopologicalBasis
    (StoneSpectrum.isTopologicalBasis_range_basicSet (B := UnitIntervalMeasureAlgebra))).trans
    (Cardinal.mk_range_le.trans hcard_alg)

private lemma finsetSup_measureAlgebra_mk {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ι : Type*} (s : Finset ι) (B : ι → Set X) (hB : ∀ i, MeasurableSet (B i)) :
    s.sup (fun i ↦ MeasureAlgebra.mk μ (B i) (hB i)) =
      MeasureAlgebra.mk μ (⋃ i ∈ s, B i) (s.measurableSet_biUnion fun i _ ↦ hB i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.sup_insert, ih, ← MeasureAlgebra.mk_union]
    congr 1
    ext x
    simp

private lemma exists_mem_ultrafilter_measure_le
    (u : StoneSpectrum UnitIntervalMeasureAlgebra) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ c : UnitIntervalMeasureAlgebra,
      c ∈ u ∧
        MeasureAlgebra.measure
            (μ := (MeasureTheory.volume : MeasureTheory.Measure unitInterval)) c ≤ δ := by
  let μ₀ : Measure unitInterval := MeasureTheory.volume
  let _ : MeasureTheory.IsAtomless μ₀ := isAtomless_volume_unitInterval
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_nat_lt hδ.ne'
  have hN1_le : ((N + 1 : ℝ≥0∞))⁻¹ ≤ δ :=
    (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ N)).trans hN.le
  let s : Finset (Fin (N + 1)) := Finset.univ
  have hn0 : (N + 1 : ℝ≥0∞) ≠ 0 := by positivity
  have hntop : (N + 1 : ℝ≥0∞) ≠ ∞ := by simp
  have hsum : ∑ _i ∈ s, ((N + 1 : ℝ≥0∞))⁻¹ = μ₀ Set.univ := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, ENNReal.mul_inv_cancel hn0 hntop, measure_univ]
  obtain ⟨B, hBm, -, hBu, hBeq⟩ :=
    MeasureTheory.IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq
      MeasurableSet.univ (measure_lt_top μ₀ Set.univ) Finset.univ_nonempty hsum
  have hB : ∀ i : Fin (N + 1), MeasurableSet (B i) := fun i ↦ hBm i (Finset.mem_univ i)
  let b : Fin (N + 1) → UnitIntervalMeasureAlgebra := fun i ↦ MeasureAlgebra.mk μ₀ (B i) (hB i)
  have hsup_top : s.sup b = ⊤ := by
    change s.sup (fun i ↦ MeasureAlgebra.mk μ₀ (B i) (hB i)) = ⊤
    rw [finsetSup_measureAlgebra_mk μ₀ s B hB]
    have huniv : (⋃ i ∈ s, B i) = Set.univ := hBu
    simp [huniv]
  have htop_mem : s.sup b ∈ u := hsup_top ▸ u.top_mem
  obtain ⟨i, hi_s, hbi_u⟩ := StoneSpectrum.finsetSup_mem_iff.mp htop_mem
  refine ⟨b i, hbi_u, ?_⟩
  change (MeasureAlgebra.mk μ₀ (B i) (hB i)).measure ≤ δ
  rw [MeasureAlgebra.measure_mk, hBeq i hi_s]
  exact hN1_le

private lemma measure_cSup_le_tsum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (c : ℕ → MeasureAlgebra μ) :
    (MeasureAlgebra.cSup c).measure ≤ ∑' n : ℕ, (c n).measure := by
  let d : ℕ → MeasureAlgebra μ := fun n ↦ c n \ (Finset.range n).sup c
  have hd_le : ∀ n : ℕ, d n ≤ c n := fun _ ↦ sdiff_le
  have hd_disj_lt : ∀ {m n : ℕ}, m < n → Disjoint (d m) (d n) := fun {m n} hmn ↦ by
    have hcm : d m ≤ (Finset.range n).sup c :=
      (hd_le m).trans (Finset.le_sup (f := c) (Finset.mem_range.mpr hmn))
    exact disjoint_sdiff_self_right.mono_left hcm
  have hd_disj : Pairwise (Disjoint on d) := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact hd_disj_lt hlt
    · exact (hmn rfl).elim
    · exact (hd_disj_lt hgt).symm
  have hc_le_cSup_d : ∀ n : ℕ, c n ≤ MeasureAlgebra.cSup d := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hsup_le : (Finset.range n).sup c ≤ MeasureAlgebra.cSup d :=
        Finset.sup_le fun m hm ↦ ih m (Finset.mem_range.mp hm)
      calc
        c n ≤ d n ⊔ (Finset.range n).sup c := le_sdiff_sup
        _ ≤ MeasureAlgebra.cSup d := sup_le (MeasureAlgebra.le_cSup d n) hsup_le
  have hcSup_eq : MeasureAlgebra.cSup c = MeasureAlgebra.cSup d :=
    le_antisymm
      (MeasureAlgebra.cSup_le_iff.mpr hc_le_cSup_d)
      (MeasureAlgebra.cSup_le_iff.mpr fun n ↦ (hd_le n).trans (MeasureAlgebra.le_cSup c n))
  rw [hcSup_eq, MeasureAlgebra.measure_cSup_of_pairwise_disjoint hd_disj]
  exact tsum_le_tsum fun n ↦ MeasureAlgebra.measure_mono (hd_le n)

/-- `UnitIntervalMeasureStoneSpace` is nowhere separable: no nonempty open subset is separable. -/
theorem isNowhereSeparable_unitIntervalMeasureStoneSpace :
    IsNowhereSeparable UnitIntervalMeasureStoneSpace := by
  rw [isNowhereSeparable_iff]
  change ∀ U : Set (StoneSpectrum UnitIntervalMeasureAlgebra),
    IsOpen U → U.Nonempty → ¬ SeparableSpace U
  let μ₀ : Measure unitInterval := MeasureTheory.volume
  intro U hUo ⟨x₀, hx₀U⟩ hsepU
  have : Nonempty U := ⟨⟨x₀, hx₀U⟩⟩
  obtain ⟨u, hu_dense⟩ := exists_dense_seq U
  obtain ⟨B₀, ⟨a, rfl⟩, hx₀a, haU⟩ :=
    StoneSpectrum.isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hx₀U hUo
  have ha_ne : a ≠ ⊥ := fun hbot ↦ x₀.bot_notMem (hbot ▸ hx₀a)
  let ε : ℝ≥0∞ := MeasureAlgebra.measure (μ := μ₀) a
  have hε_pos : 0 < ε := MeasureAlgebra.measure_pos_iff.mpr ha_ne
  have hε_fin : ε < ∞ := by
    have hle : ε ≤ MeasureAlgebra.measure (μ := μ₀) ⊤ :=
      MeasureAlgebra.measure_mono (le_top : a ≤ ⊤)
    rw [MeasureAlgebra.measure_top, measure_univ] at hle
    exact hle.trans_lt ENNReal.one_lt_top
  have hε4_pos : 0 < ε / 4 := ENNReal.div_pos hε_pos.ne' (by simp)
  have hε4_fin : ε / 4 < ∞ := lt_top_iff_ne_top.mpr (ENNReal.div_ne_top hε_fin.ne (by norm_num))
  have hδ_pos : ∀ n : ℕ, 0 < (ε / 4) * ((2 : ℝ≥0∞)⁻¹) ^ n := fun n ↦
    ENNReal.mul_pos hε4_pos.ne' (pow_ne_zero n (ENNReal.inv_ne_zero.mpr (by simp)))
  choose c hc_mem hc_meas using fun n : ℕ ↦
    exists_mem_ultrafilter_measure_le (u n).1 (hδ_pos n)
  let cSupVal : UnitIntervalMeasureAlgebra := MeasureAlgebra.cSup (μ := μ₀) c
  have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n) = 2 := by
    rw [ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]
    rw [hsub, inv_inv]
  have hcSup_lt : MeasureAlgebra.measure (μ := μ₀) cSupVal < ε := by
    calc
      MeasureAlgebra.measure (μ := μ₀) cSupVal ≤
          ∑' n : ℕ, MeasureAlgebra.measure (μ := μ₀) (c n) := measure_cSup_le_tsum c
      _ ≤ ∑' n : ℕ, (ε / 4) * ((2 : ℝ≥0∞)⁻¹) ^ n := tsum_le_tsum hc_meas
      _ = (ε / 4) * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := ENNReal.tsum_mul_left
      _ = (ε / 4) * 2 := by rw [hgeom]
      _ < (ε / 4) * 4 := ENNReal.mul_lt_mul_right hε4_pos.ne' hε4_fin.ne (by norm_num)
      _ = ε := ENNReal.div_mul_cancel (by norm_num) (by simp)
  have hnot_le : ¬ a ≤ cSupVal := fun hle ↦
    hcSup_lt.not_ge (MeasureAlgebra.measure_mono hle)
  have hdiff_ne : a \ cSupVal ≠ ⊥ := sdiff_eq_bot_iff.not.mpr hnot_le
  have hdiff_set_ne : (StoneSpectrum.basicSet (a \ cSupVal)).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    rw [← StoneSpectrum.basicSet_bot] at hemp
    exact hdiff_ne (StoneSpectrum.basicSet_injective hemp)
  obtain ⟨z, hz_diff⟩ := hdiff_set_ne
  have hsub_U : StoneSpectrum.basicSet (a \ cSupVal) ⊆ U :=
    (StoneSpectrum.basicSet_subset_iff.mpr sdiff_le).trans haU
  let V : Set U := Subtype.val ⁻¹' StoneSpectrum.basicSet (a \ cSupVal)
  have hVo : IsOpen V :=
    (StoneSpectrum.isOpen_basicSet (a \ cSupVal)).preimage continuous_subtype_val
  have hVne : V.Nonempty := ⟨⟨z, hsub_U hz_diff⟩, hz_diff⟩
  obtain ⟨_, hzV, ⟨n, rfl⟩⟩ := hu_dense.inter_open_nonempty V hVo hVne
  have hmem_diff : a \ cSupVal ∈ (u n).1 := hzV
  rw [StoneSpectrum.sdiff_mem_iff] at hmem_diff
  have hcSup_mem : cSupVal ∈ (u n).1 :=
    StoneSpectrum.mem_of_le (MeasureAlgebra.le_cSup (μ := μ₀) c n) (hc_mem n)
  exact hmem_diff.2 hcSup_mem

/-- `UnitIntervalMeasureStoneSpace` is infinite. -/
instance instInfiniteUnitIntervalMeasureStoneSpace :
    Infinite UnitIntervalMeasureStoneSpace :=
  IsNowhereSeparable.infinite isNowhereSeparable_unitIntervalMeasureStoneSpace

/-- The countable topological sum `Σ _ : ℕ, UnitIntervalMeasureStoneSpace` is infinite, locally
compact, Tychonoff, and `ccc` (`HasSuslinProperty`), condenses onto an infinite separable Tychonoff
space of weight at most $\mathfrak{c}$, and condenses onto no Hausdorff Baire separable space (in
particular, onto no compact separable Hausdorff space). -/
theorem sigma_nat_unitIntervalMeasureStoneSpace_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) ∧
      T35Space (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) ∧
      HasSuslinProperty (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) ∧
      Infinite (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{0})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) Z) := by
  have h := sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{0, v}
    UnitIntervalMeasureStoneSpace topologicalWeight_unitIntervalMeasureStoneSpace_le_continuum
    isNowhereSeparable_unitIntervalMeasureStoneSpace
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ := h
  have hccc : HasSuslinProperty (Σ _ : ℕ, UnitIntervalMeasureStoneSpace) :=
    hasSuslinProperty_sigma_of_countable fun _ ↦ hasSuslinProperty_unitIntervalMeasureStoneSpace
  exact ⟨hLC, hT35, hccc, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end UnitIntervalMeasureStoneSpaceSection

/-! ### 3. The Connected `ccc` Cone over `UnitIntervalMeasureStoneSpace` -/

section UnitIntervalMeasureStoneConeSection

universe v

/-- Topological cone over `UnitIntervalMeasureStoneSpace` obtained by collapsing the top face
`{p | p.2 = 1}` of `UnitIntervalMeasureStoneSpace × unitInterval` to a single apex point. -/
@[expose] def UnitIntervalMeasureStoneCone : Type :=
  SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1}

/-- Definitional unfolding of `Papers.arxiv_2511_13850.UnitIntervalMeasureStoneCone`. -/
lemma unitIntervalMeasureStoneCone_def :
    UnitIntervalMeasureStoneCone =
      SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1} :=
  rfl

private lemma isClosed_unitIntervalMeasureStoneConeApex :
    IsClosed {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1} :=
  isClosed_singleton.preimage continuous_snd

private lemma isCompact_unitIntervalMeasureStoneConeApex :
    IsCompact {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1} :=
  isClosed_unitIntervalMeasureStoneConeApex.isCompact

/-- Quotient topology on `UnitIntervalMeasureStoneCone`. -/
instance instTopologicalSpaceUnitIntervalMeasureStoneCone :
    TopologicalSpace UnitIntervalMeasureStoneCone :=
  inferInstanceAs
    (TopologicalSpace
      (SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1}))

/-- Compactness of `UnitIntervalMeasureStoneCone`. -/
instance instCompactSpaceUnitIntervalMeasureStoneCone :
    CompactSpace UnitIntervalMeasureStoneCone :=
  inferInstanceAs
    (CompactSpace
      (SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1}))

/-- Hausdorff separation of `UnitIntervalMeasureStoneCone`. -/
instance instT2SpaceUnitIntervalMeasureStoneCone :
    T2Space UnitIntervalMeasureStoneCone := by
  change T2Space (SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1})
  exact SubspaceCollapse.t2Space isCompact_unitIntervalMeasureStoneConeApex

/-- Tychonoff separation of `UnitIntervalMeasureStoneCone`. -/
instance instT35SpaceUnitIntervalMeasureStoneCone :
    T35Space UnitIntervalMeasureStoneCone := by
  change T35Space (SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1})
  exact @T4Space.instT35Space _ _
    (SubspaceCollapse.t4Space isClosed_unitIntervalMeasureStoneConeApex)

/-- Nonemptiness of `UnitIntervalMeasureStoneCone`. -/
instance instNonemptyUnitIntervalMeasureStoneCone :
    Nonempty UnitIntervalMeasureStoneCone :=
  inferInstanceAs
    (Nonempty (SubspaceCollapse {p : UnitIntervalMeasureStoneSpace × unitInterval | p.2 = 1}))

/-- Connectedness of `UnitIntervalMeasureStoneCone`. -/
instance instConnectedSpaceUnitIntervalMeasureStoneCone :
    ConnectedSpace UnitIntervalMeasureStoneCone := by
  let A : Set (UnitIntervalMeasureStoneSpace × unitInterval) := {p | p.2 = 1}
  change ConnectedSpace (SubspaceCollapse A)
  let k₀ : UnitIntervalMeasureStoneSpace := Classical.arbitrary _
  let apex : SubspaceCollapse A := SubspaceCollapse.mk A (k₀, 1)
  let ray : UnitIntervalMeasureStoneSpace → Set (SubspaceCollapse A) := fun k ↦
    SubspaceCollapse.mk A '' ((fun t : unitInterval ↦ (k, t)) '' Set.univ)
  have hray_pre : ∀ k, IsPreconnected (ray k) := fun k ↦
    (isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn).image _
      (SubspaceCollapse.continuous_mk A).continuousOn
  have hapex_mem : ∀ k, apex ∈ ray k := fun k ↦
    ⟨(k, 1), ⟨1, Set.mem_univ 1, rfl⟩, SubspaceCollapse.mk_eq_mk_of_mem rfl rfl⟩
  have hcov : (⋃ k, ray k) = Set.univ := by
    refine Set.eq_univ_of_forall fun q ↦ ?_
    induction q using SubspaceCollapse.ind with
    | h p => exact Set.mem_iUnion.mpr ⟨p.1, p, ⟨p.2, Set.mem_univ p.2, rfl⟩, rfl⟩
  have hpre_univ : IsPreconnected (Set.univ : Set (SubspaceCollapse A)) := by
    rw [← hcov]
    exact isPreconnected_iUnion ⟨apex, Set.mem_iInter.mpr hapex_mem⟩ hray_pre
  exact @ConnectedSpace.mk _ _ ⟨hpre_univ⟩ inferInstance

/-- `UnitIntervalMeasureStoneCone` satisfies the Suslin property (`ccc`). -/
theorem hasSuslinProperty_unitIntervalMeasureStoneCone :
    HasSuslinProperty UnitIntervalMeasureStoneCone := by
  let A : Set (UnitIntervalMeasureStoneSpace × unitInterval) := {p | p.2 = 1}
  change HasSuslinProperty (SubspaceCollapse A)
  have hprod : HasSuslinProperty (UnitIntervalMeasureStoneSpace × unitInterval) :=
    hasSuslinProperty_prod_of_secondCountableTopology
      hasSuslinProperty_unitIntervalMeasureStoneSpace
  exact hprod.of_continuous_surjective (SubspaceCollapse.continuous_mk A)
    (SubspaceCollapse.mk_surjective A)

/-- `UnitIntervalMeasureStoneCone` has topological weight at most $\mathfrak{c}$. -/
theorem topologicalWeight_unitIntervalMeasureStoneCone_le_continuum :
    topologicalWeight UnitIntervalMeasureStoneCone ≤ (𝔠 : Cardinal.{0}) := by
  let A : Set (UnitIntervalMeasureStoneSpace × unitInterval) := {p | p.2 = 1}
  change topologicalWeight (SubspaceCollapse A) ≤ (𝔠 : Cardinal.{0})
  obtain ⟨BX, hBX_basis, hBX_card⟩ :=
    exists_isTopologicalBasis_card_eq_topologicalWeight UnitIntervalMeasureStoneSpace
  obtain ⟨BY, hBY_cnt, -, hBY_basis⟩ := exists_countable_basis unitInterval
  have : Countable ↥BY := hBY_cnt.to_subtype
  have hprod_basis : IsTopologicalBasis (Set.image2 (· ×ˢ ·) BX BY) := hBX_basis.prod hBY_basis
  have hprod_weight :
      topologicalWeight (UnitIntervalMeasureStoneSpace × unitInterval) ≤ (𝔠 : Cardinal.{0}) := by
    have himg : #(Set.image2 (· ×ˢ ·) BX BY) ≤ #↥BX * #↥BY := by
      have heq : Set.image2 (· ×ˢ ·) BX BY =
          Set.range (fun p : ↥BX × ↥BY ↦ p.1.1 ×ˢ p.2.1) := by
        ext s
        simp [Set.mem_image2]
      rw [heq]
      exact Cardinal.mk_range_le.trans
        (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id])
    refine (topologicalWeight_le_card_of_isTopologicalBasis hprod_basis).trans (himg.trans ?_)
    rw [hBX_card]
    calc
      topologicalWeight UnitIntervalMeasureStoneSpace * #↥BY ≤
          (𝔠 : Cardinal.{0}) * Cardinal.aleph0 :=
        mul_le_mul' topologicalWeight_unitIntervalMeasureStoneSpace_le_continuum
          Cardinal.mk_le_aleph0
      _ = (𝔠 : Cardinal.{0}) :=
        Cardinal.mul_eq_left Cardinal.aleph0_le_continuum Cardinal.aleph0_le_continuum
          Cardinal.aleph0_pos.ne'
  have : T2Space (SubspaceCollapse A) :=
    SubspaceCollapse.t2Space isCompact_unitIntervalMeasureStoneConeApex
  let X := UnitIntervalMeasureStoneSpace × unitInterval
  let q : X → SubspaceCollapse A := SubspaceCollapse.mk A
  have hq_cont : Continuous q := SubspaceCollapse.continuous_mk A
  have hq_surj : Function.Surjective q := SubspaceCollapse.mk_surjective A
  have hq_cl : IsClosedMap q := hq_cont.isClosedMap
  obtain ⟨B, hB_basis, hB_card⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  let Ufam : List ↥B → Set X := fun l ↦ ⋃ b ∈ l, b.1
  let Vfam : List ↥B → Set (SubspaceCollapse A) := fun l ↦ (q '' (Ufam l)ᶜ)ᶜ
  have hV_basis : IsTopologicalBasis (Set.range Vfam) := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨l, rfl⟩
      have hUo : IsOpen (Ufam l) :=
        isOpen_iUnion fun b ↦ isOpen_iUnion fun (_ : b ∈ l) ↦ hB_basis.isOpen b.2
      exact (hq_cl _ hUo.isClosed_compl).isOpen_compl
    · intro y W hyW hWo
      have hfib_comp : IsCompact (q ⁻¹' {y}) :=
        (isClosed_singleton.preimage hq_cont).isCompact
      have hpre_open : IsOpen (q ⁻¹' W) := hWo.preimage hq_cont
      have hcov : ∀ x : q ⁻¹' {y}, ∃ b : ↥B, x.1 ∈ b.1 ∧ b.1 ⊆ q ⁻¹' W := fun x ↦
        let ⟨b, hbB, hxb, hbW⟩ := hB_basis.exists_subset_of_mem_open
          (by rw [Set.mem_preimage]; have hx := Set.mem_singleton_iff.mp x.2; rwa [hx]) hpre_open
        ⟨⟨b, hbB⟩, hxb, hbW⟩
      choose b_of hx_b hb_sub using hcov
      obtain ⟨t, ht_cov⟩ := hfib_comp.elim_finite_subcover (fun x : q ⁻¹' {y} ↦ (b_of x).1)
        (fun x ↦ hB_basis.isOpen (b_of x).2) fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hx_b ⟨x, hx⟩⟩
      let l : List ↥B := t.toList.map b_of
      refine ⟨Vfam l, Set.mem_range_self l, ?_, ?_⟩
      · rintro ⟨x, hxU, hqx⟩
        apply hxU
        obtain ⟨z, hz_mem, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov hqx)
        exact Set.mem_iUnion₂.mpr
          ⟨b_of z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz_mem, rfl⟩, hxz⟩
      · intro y' hy'
        obtain ⟨x', rfl⟩ := hq_surj y'
        have hx'U : x' ∈ Ufam l := by
          by_contra hx'nU
          exact hy' (Set.mem_image_of_mem q hx'nU)
        obtain ⟨b, hbl, hxb⟩ := Set.mem_iUnion₂.mp hx'U
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hbl
        exact hb_sub z hxb
  have hle_list : topologicalWeight (SubspaceCollapse A) ≤ #(List ↥B) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hV_basis).trans Cardinal.mk_range_le
  have hle_max : #(List ↥B) ≤ max Cardinal.aleph0 #↥B := Cardinal.mk_list_le_max ↥B
  exact hle_list.trans
    (hle_max.trans (max_le Cardinal.aleph0_le_continuum (hB_card ▸ hprod_weight)))

/-- `UnitIntervalMeasureStoneCone` is nowhere separable: no nonempty open subset is separable. -/
theorem isNowhereSeparable_unitIntervalMeasureStoneCone :
    IsNowhereSeparable UnitIntervalMeasureStoneCone := by
  rw [isNowhereSeparable_iff]
  let A : Set (UnitIntervalMeasureStoneSpace × unitInterval) := {p | p.2 = 1}
  change ∀ W : Set (SubspaceCollapse A),
    IsOpen W → W.Nonempty → ¬ SeparableSpace W
  intro W hWo hWne hsepW
  let U_prod : Set (UnitIntervalMeasureStoneSpace × unitInterval) := SubspaceCollapse.mk A ⁻¹' W
  have hU_open : IsOpen U_prod := hWo.preimage (SubspaceCollapse.continuous_mk A)
  obtain ⟨q₀, hq₀W⟩ := hWne
  obtain ⟨⟨k₀, t₀⟩, hkt₀⟩ := SubspaceCollapse.mk_surjective A q₀
  have hkt₀_U : (k₀, t₀) ∈ U_prod := by
    change SubspaceCollapse.mk A (k₀, t₀) ∈ W
    rw [hkt₀]
    exact hq₀W
  have hV_ne : (U_prod ∩ Aᶜ).Nonempty := by
    by_cases ht₀ : t₀ = 1
    · subst ht₀
      rw [isOpen_prod_iff] at hU_open
      obtain ⟨O₁, O₂, hO₁, hO₂, hk₀O₁, ht₀O₂, hO_sub⟩ := hU_open k₀ 1 hkt₀_U
      have hne_pt : ∃ t₁ : unitInterval, t₁ ∈ O₂ ∧ t₁ ≠ 1 := by
        by_contra! hall
        have hsing : O₂ = {(1 : unitInterval)} := by
          ext t
          exact ⟨fun ht ↦ Set.mem_singleton_iff.mpr (hall t ht),
            fun ht ↦ Set.mem_singleton_iff.mp ht ▸ ht₀O₂⟩
        have hne_nb : (𝓝[≠] (1 : unitInterval)).NeBot := inferInstance
        exact hne_nb.ne
          ((isOpen_singleton_iff_punctured_nhds (1 : unitInterval)).mp (hsing ▸ hO₂))
      obtain ⟨t₁, ht₁O₂, ht₁_ne⟩ := hne_pt
      exact ⟨(k₀, t₁), hO_sub ⟨hk₀O₁, ht₁O₂⟩, ht₁_ne⟩
    · exact ⟨(k₀, t₀), hkt₀_U, ht₀⟩
  obtain ⟨⟨k₁, t₁⟩, hkt₁_U, hkt₁_Ac⟩ := hV_ne
  have hV_open : IsOpen (U_prod ∩ Aᶜ) :=
    hU_open.inter isClosed_unitIntervalMeasureStoneConeApex.isOpen_compl
  rw [isOpen_prod_iff] at hV_open
  obtain ⟨O₁, O₂, hO₁, hO₂, hk₁O₁, ht₁O₂, hO_sub⟩ := hV_open k₁ t₁ ⟨hkt₁_U, hkt₁_Ac⟩
  let R : Set (UnitIntervalMeasureStoneSpace × unitInterval) := O₁ ×ˢ O₂
  have hR_open : IsOpen R := hO₁.prod hO₂
  have hR_sub_U : R ⊆ U_prod := hO_sub.trans Set.inter_subset_left
  have hR_sub_Ac : R ⊆ Aᶜ := hO_sub.trans Set.inter_subset_right
  let restr : ↥(Aᶜ) → SubspaceCollapse A := Aᶜ.domRestrict (SubspaceCollapse.mk A)
  have hrestr_emb : IsOpenEmbedding restr :=
    SubspaceCollapse.isOpenEmbedding_domRestrict_mk isClosed_unitIntervalMeasureStoneConeApex
  let R_Ac : Set ↥(Aᶜ) := (Subtype.val : ↥(Aᶜ) → _) ⁻¹' R
  have hRAc_open : IsOpen R_Ac := hR_open.preimage continuous_subtype_val
  let V_cone : Set (SubspaceCollapse A) := restr '' R_Ac
  have hVcone_open : IsOpen V_cone := hrestr_emb.isOpenMap R_Ac hRAc_open
  have hVcone_sub_W : V_cone ⊆ W := by
    rintro _ ⟨p, hpR, rfl⟩
    exact hR_sub_U hpR
  let V_W : Set W := (Subtype.val : W → SubspaceCollapse A) ⁻¹' V_cone
  have hVW_open : IsOpen V_W := hVcone_open.preimage continuous_subtype_val
  have hsep_VW : SeparableSpace V_W := hVW_open.separableSpace
  let φ : R → V_W := fun p ↦
    ⟨⟨restr ⟨p.1, hR_sub_Ac p.2⟩, hVcone_sub_W ⟨⟨p.1, hR_sub_Ac p.2⟩, p.2, rfl⟩⟩,
      ⟨⟨p.1, hR_sub_Ac p.2⟩, p.2, rfl⟩⟩
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨q, hqW⟩, ⟨p, hpR, hpq⟩⟩
    exact ⟨⟨p.1, hpR⟩, Subtype.ext (Subtype.ext hpq)⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ := @exists_countable_dense V_W _ hsep_VW
  have : Countable D := hD_cnt.to_subtype
  let pOf : D → R := fun d ↦ (hφ_surj d.1).choose
  have hpOf : ∀ d : D, φ (pOf d) = d.1 := fun d ↦ (hφ_surj d.1).choose_spec
  let D₁ : Set O₁ := Set.range fun d : D ↦ ⟨(pOf d).1.1, (pOf d).2.1⟩
  have hD₁_cnt : D₁.Countable := Set.countable_range _
  have hD₁_dense : Dense D₁ := by
    rw [dense_iff_inter_open]
    intro G hGo ⟨k, hkG⟩
    let G₀ : Set UnitIntervalMeasureStoneSpace := Subtype.val '' G
    have hG₀_open : IsOpen G₀ := hO₁.isOpenMap_subtype_val G hGo
    have hG₀_sub : G₀ ⊆ O₁ := Subtype.coe_image_subset O₁ G
    let R' : Set (UnitIntervalMeasureStoneSpace × unitInterval) := G₀ ×ˢ O₂
    have hR'_open : IsOpen R' := hG₀_open.prod hO₂
    have hR'_sub_R : R' ⊆ R := Set.prod_mono hG₀_sub Subset.rfl
    let R'_Ac : Set ↥(Aᶜ) := (Subtype.val : ↥(Aᶜ) → _) ⁻¹' R'
    have hR'_Ac_open : IsOpen R'_Ac := hR'_open.preimage continuous_subtype_val
    let V' : Set (SubspaceCollapse A) := restr '' R'_Ac
    have hV'_open : IsOpen V' := hrestr_emb.isOpenMap R'_Ac hR'_Ac_open
    let V'_W : Set V_W := (fun v : V_W ↦ (v.1.1 : SubspaceCollapse A)) ⁻¹' V'
    have hV'_W_open : IsOpen V'_W :=
      hV'_open.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have hkt_R' : (k.1, t₁) ∈ R' := ⟨⟨k, hkG, rfl⟩, ht₁O₂⟩
    have hkt_R : (k.1, t₁) ∈ R := hR'_sub_R hkt_R'
    have hkt_Ac : (k.1, t₁) ∈ Aᶜ := hR_sub_Ac hkt_R
    have hV'_W_ne : V'_W.Nonempty :=
      ⟨φ ⟨(k.1, t₁), hkt_R⟩, ⟨⟨(k.1, t₁), hkt_Ac⟩, hkt_R', rfl⟩⟩
    obtain ⟨d_val, hdV, hdD⟩ := hD_dense.inter_open_nonempty V'_W hV'_W_open hV'_W_ne
    let d : D := ⟨d_val, hdD⟩
    have hd_mem : (φ (pOf d)).1.1 ∈ V' := by rw [hpOf d]; exact hdV
    obtain ⟨q_Ac, hq_Ac_mem, hq_eq⟩ := hd_mem
    have hpeq : (⟨(pOf d).1, hR_sub_Ac (pOf d).2⟩ : ↥(Aᶜ)) = q_Ac :=
      hrestr_emb.injective hq_eq.symm
    have hp_R' : (pOf d).1 ∈ R' := by
      have h1 : (⟨(pOf d).1, hR_sub_Ac (pOf d).2⟩ : ↥(Aᶜ)) ∈ R'_Ac := hpeq ▸ hq_Ac_mem
      exact h1
    obtain ⟨⟨k_mem, hk_G, hk_eq⟩, -⟩ := hp_R'
    refine ⟨⟨(pOf d).1.1, (pOf d).2.1⟩, ?_, Set.mem_range_self d⟩
    have hk_coe : (⟨(pOf d).1.1, (pOf d).2.1⟩ : O₁) = k_mem := Subtype.ext hk_eq.symm
    rwa [hk_coe]
  have hsep_O₁ : SeparableSpace O₁ := ⟨⟨D₁, hD₁_cnt, hD₁_dense⟩⟩
  exact isNowhereSeparable_unitIntervalMeasureStoneSpace O₁ hO₁ ⟨k₁, hk₁O₁⟩ hsep_O₁

/-- `UnitIntervalMeasureStoneCone` is infinite. -/
instance instInfiniteUnitIntervalMeasureStoneCone :
    Infinite UnitIntervalMeasureStoneCone :=
  IsNowhereSeparable.infinite isNowhereSeparable_unitIntervalMeasureStoneCone

/-- The countable topological sum `Σ _ : ℕ, UnitIntervalMeasureStoneCone` is a countable
topological sum of `ccc` continua that is infinite, locally compact, Tychonoff, and `ccc`
(`HasSuslinProperty`), condenses onto an infinite separable Tychonoff space of weight at most
$\mathfrak{c}$, and condenses onto no Hausdorff Baire separable space (in particular, onto no
compact separable Hausdorff space). -/
theorem sigma_nat_unitIntervalMeasureStoneCone_counterexample :
    LocallyCompactSpace (Σ _ : ℕ, UnitIntervalMeasureStoneCone) ∧
      T35Space (Σ _ : ℕ, UnitIntervalMeasureStoneCone) ∧
      HasSuslinProperty (Σ _ : ℕ, UnitIntervalMeasureStoneCone) ∧
      Infinite (Σ _ : ℕ, UnitIntervalMeasureStoneCone) ∧
      (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T35Space Y) (_ : SeparableSpace Y)
        (_ : Infinite Y),
        CondensesOnto (Σ _ : ℕ, UnitIntervalMeasureStoneCone) Y ∧
          topologicalWeight Y ≤ (𝔠 : Cardinal.{0})) ∧
      (∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [BaireSpace Z] [SeparableSpace Z],
        ¬ CondensesOnto (Σ _ : ℕ, UnitIntervalMeasureStoneCone) Z) := by
  have h := sigma_nat_condensesOnto_separable_not_compact_separable_of_isNowhereSeparable.{0, v}
    UnitIntervalMeasureStoneCone topologicalWeight_unitIntervalMeasureStoneCone_le_continuum
    isNowhereSeparable_unitIntervalMeasureStoneCone
  obtain ⟨hLC, hT35, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, -, hwYc⟩, hno⟩ := h
  have hccc : HasSuslinProperty (Σ _ : ℕ, UnitIntervalMeasureStoneCone) :=
    hasSuslinProperty_sigma_of_countable fun _ ↦ hasSuslinProperty_unitIntervalMeasureStoneCone
  exact ⟨hLC, hT35, hccc, hInf, ⟨Y, tY, hT35Y, hsepY, hinfY, hcond, hwYc⟩, hno⟩

end UnitIntervalMeasureStoneConeSection

end Papers.arxiv_2511_13850
