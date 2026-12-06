module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialiang He, Jintao Luo, Shuguo Zhang,
   "Ramsey regularity implies no MAD families without uniformization", arXiv:2510.17399v1,
   https://arxiv.org/abs/2510.17399. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Cardinal.IndependentFamily
public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Descriptive.GalvinPrikry
public import PaperLib.SetTheory.Descriptive.VitaliSet
public import PaperLib.Topology.SelectionPrinciples.MrowkaIsbell
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import TauCeti.Topology.MetricSpace.Polish.Pi

import Mathlib.LinearAlgebra.Basis.VectorSpace
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# Core Definitions, Good Pointclasses, and Ideal-MAD Carriers

This module develops the foundational definitions, pointclass closure properties, Ramsey
promotion theorems, and combinatorial carriers for the formalization of `arXiv:2510.17399v1` under
standard Lean axioms:

1. **Ramsey regularity** (`HasRamseyProperty`) on `[ℕ]^∞` (`Descriptive.InfSubNat`), together
   with bridges from `Descriptive.IsRamseySet` and `Descriptive.IsCompletelyRamsey`.
2. **Boldface and good pointclasses** (`Pointclass`, `IsBoldfacePointclass`, `IsGoodPointclass`,
   `PointclassHasRamseyProperty`), closure under finite products, finite unions, Borel sets, and
   analytic sets, the canonical analytic pointclass witness, the `InfSubNat.toCantor` transfer
   equivalence, and promotion of `PointclassHasRamseyProperty` to `Descriptive.IsRamseySet` and
   `Descriptive.IsCompletelyRamsey`.
3. **Dedekind-infinite sets and MAD families** (`IsDedekindInfinite`, `IsMadFamily`) on
   `Descriptive.InfSubNat`, with equivalence to `Topology.IsMaximalAlmostDisjointFamily`.
4. **Carriers for further regularity applications**: Hamel bases (`IsHamelBasis`) and their
   associated Vitali hyperplanes, maximal independent families (`IsMaximalIndependentFamily`,
   `IsMaximalIndependentCantorFamily`), proper ideals of subsets (`SetIdeal`), general
   `ℐ`-MAD families (`IsIdealAlmostDisjoint`, `IsIdealMadFamily`), `finSetIdeal`, and the
   eventually-different ideals `edIdeal` (`𝓔𝓓`) on `ℕ × ℕ` and `edFinIdeal` (`𝓔𝓓_fin`) below the
   diagonal (`UnderDiag`).

## Source correspondence

- `mybibtex.tex`:
  - Section 1, line 51 (Ramsey property): `HasRamseyProperty`, `PointclassHasRamseyProperty`.
  - Section 1, line 54 (MAD family): `IsMadFamily`.
  - Section 1, lines 59–60 (boldface and good pointclasses): `Pointclass`,
    `IsBoldfacePointclass`, `IsGoodPointclass`.
  - Section 2, line 82 (Dedekind-infinite sets): `IsDedekindInfinite`.
  - Section 3, lines 167–177 (Vitali sets, Hamel bases, maximal independent families,
    `ℐ`-MAD families, `𝓔𝓓`, and `𝓔𝓓_fin`): `IsHamelBasis`, `IsMaximalIndependentFamily`,
    `IsMaximalIndependentCantorFamily`, `SetIdeal`, `IsIdealAlmostDisjoint`, `IsIdealMadFamily`,
    `finSetIdeal`, `edIdeal`, `UnderDiag`, `edFinIdeal`.
-/

public section

namespace Papers.arxiv_2510_17399

universe u

/-! ### 1. Ramsey regularity on `[ℕ]^∞` -/

/-- A subset `X` of `[ℕ]^∞` (`Descriptive.InfSubNat`) has the **Ramsey property** (is Ramsey
regular) if there exists `w : Descriptive.InfSubNat` whose infinite cube `[w]^∞` is either
contained in `X` or disjoint from `X`. -/
def HasRamseyProperty (X : Set Descriptive.InfSubNat) : Prop :=
  ∃ w : Descriptive.InfSubNat,
    Descriptive.infSubCube w ⊆ X ∨ Disjoint (Descriptive.infSubCube w) X

lemma hasRamseyProperty_def (X : Set Descriptive.InfSubNat) :
    HasRamseyProperty X =
      (∃ w : Descriptive.InfSubNat,
        Descriptive.infSubCube w ⊆ X ∨ Disjoint (Descriptive.infSubCube w) X) := (rfl)

@[simp, grind =]
lemma hasRamseyProperty_iff {X : Set Descriptive.InfSubNat} :
    HasRamseyProperty X ↔
      ∃ w : Descriptive.InfSubNat,
        Descriptive.infSubCube w ⊆ X ∨ Disjoint (Descriptive.infSubCube w) X := Iff.rfl

/-- Reformulation of `HasRamseyProperty` using `infSubCube w ∩ X = ∅`. -/
lemma hasRamseyProperty_iff_inter_eq_empty {X : Set Descriptive.InfSubNat} :
    HasRamseyProperty X ↔
      ∃ w : Descriptive.InfSubNat,
        Descriptive.infSubCube w ⊆ X ∨ Descriptive.infSubCube w ∩ X = ∅ := by
  simp [hasRamseyProperty_iff, Set.disjoint_iff_inter_eq_empty]

@[grind .]
lemma hasRamseyProperty_empty : HasRamseyProperty ∅ :=
  ⟨Descriptive.InfSubNat.univ, Or.inr disjoint_bot_right⟩

@[grind .]
lemma hasRamseyProperty_univ : HasRamseyProperty Set.univ :=
  ⟨Descriptive.InfSubNat.univ, Or.inl (Set.subset_univ _)⟩

/-- `HasRamseyProperty` is closed under complementation. -/
lemma HasRamseyProperty.compl {X : Set Descriptive.InfSubNat} (h : HasRamseyProperty X) :
    HasRamseyProperty Xᶜ := by
  rw [hasRamseyProperty_iff] at h ⊢
  obtain ⟨w, hw | hw⟩ := h
  · exact ⟨w, Or.inr (Set.disjoint_compl_right_iff_subset.mpr hw)⟩
  · exact ⟨w, Or.inl (Set.subset_compl_iff_disjoint_right.mpr hw)⟩

lemma hasRamseyProperty_compl_iff {X : Set Descriptive.InfSubNat} :
    HasRamseyProperty Xᶜ ↔ HasRamseyProperty X :=
  ⟨fun h ↦ compl_compl X ▸ h.compl, HasRamseyProperty.compl⟩

/-- Every `Descriptive.IsRamseySet` has the Ramsey property. -/
theorem hasRamseyProperty_of_isRamseySet {X : Set Descriptive.InfSubNat}
    (h : Descriptive.IsRamseySet X) : HasRamseyProperty X := by
  obtain ⟨w, -, hw⟩ := Descriptive.isRamseySet_iff.mp h Descriptive.InfSubNat.univ
  exact hasRamseyProperty_iff.mpr ⟨w, hw⟩

/-- Every completely Ramsey set (`Descriptive.IsCompletelyRamsey`) has the Ramsey property. -/
theorem hasRamseyProperty_of_isCompletelyRamsey {X : Set Descriptive.InfSubNat}
    (h : Descriptive.IsCompletelyRamsey X) : HasRamseyProperty X :=
  hasRamseyProperty_of_isRamseySet h.isRamseySet

/-! ### 2. Boldface and good pointclasses -/

/-- A pointclass at universe level `u`, assigning a predicate on `Set X` to every topological
space `X : Type u`. -/
abbrev Pointclass : Type (u + 1) :=
  ∀ {X : Type u} [TopologicalSpace X], Set X → Prop

/-- A **boldface pointclass** contains all clopen subsets of Polish spaces and is closed under
continuous preimages between Polish spaces. -/
structure IsBoldfacePointclass (Γ : Pointclass.{u}) : Prop where
  /-- Every clopen subset of a Polish space belongs to `Γ`. -/
  clopen_mem :
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {U : Set X}, IsClopen U → Γ U
  /-- `Γ` is closed under continuous preimages between Polish spaces. -/
  preimage_mem :
    ∀ {X Y : Type u} [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      {f : X → Y} {B : Set Y}, Continuous f → Γ B → Γ (f ⁻¹' B)

/-- A **good pointclass** is a boldface pointclass that is additionally closed under countable
intersections and continuous images between Polish spaces. -/
structure IsGoodPointclass (Γ : Pointclass.{u}) : Prop extends IsBoldfacePointclass Γ where
  /-- `Γ` is closed under countable intersections in Polish spaces. -/
  iInter_mem :
    ∀ {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : ℕ → Set X},
      (∀ n : ℕ, Γ (A n)) → Γ (⋂ n : ℕ, A n)
  /-- `Γ` is closed under continuous images between Polish spaces. -/
  image_mem :
    ∀ {X Y : Type u} [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
      {f : X → Y} {A : Set X}, Continuous f → Γ A → Γ (f '' A)

/-- A good pointclass is closed under binary intersections in Polish spaces. -/
theorem IsGoodPointclass.inter_mem {Γ : Pointclass.{u}} (hΓ : IsGoodPointclass Γ)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] {A B : Set X} (hA : Γ A) (hB : Γ B) :
    Γ (A ∩ B) := by
  let F : ℕ → Set X := fun n ↦ if n = 0 then A else B
  have hF : ∀ n : ℕ, Γ (F n) := fun n ↦ by
    cases n with
    | zero => simpa [F] using hA
    | succ _ => simpa [F] using hB
  have hEq : (⋂ n : ℕ, F n) = A ∩ B := by
    ext x
    simp only [Set.mem_iInter, Set.mem_inter_iff, F]
    constructor
    · intro hx
      exact ⟨by simpa using hx 0, by simpa using hx 1⟩
    · rintro ⟨hxA, hxB⟩ n
      cases n with
      | zero => simpa using hxA
      | succ _ => simpa using hxB
  exact hEq ▸ hΓ.iInter_mem hF

/-- Every subset of `Descriptive.InfSubNat` belonging to `Γ` has the Ramsey property. -/
def PointclassHasRamseyProperty (Γ : Pointclass.{0}) : Prop :=
  ∀ X : Set Descriptive.InfSubNat, Γ X → HasRamseyProperty X

lemma pointclassHasRamseyProperty_def (Γ : Pointclass.{0}) :
    PointclassHasRamseyProperty Γ =
      (∀ X : Set Descriptive.InfSubNat, Γ X → HasRamseyProperty X) := (rfl)

@[simp, grind =]
lemma pointclassHasRamseyProperty_iff {Γ : Pointclass.{0}} :
    PointclassHasRamseyProperty Γ ↔
      ∀ X : Set Descriptive.InfSubNat, Γ X → HasRamseyProperty X := by
  rw [pointclassHasRamseyProperty_def]

/-- The empty set in any Polish space belongs to every boldface pointclass. -/
theorem IsBoldfacePointclass.empty_mem {Γ : Pointclass.{u}} (hΓ : IsBoldfacePointclass Γ)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] : Γ (∅ : Set X) :=
  hΓ.clopen_mem isClopen_empty

/-- The whole Polish space `Set.univ` belongs to every boldface pointclass. -/
theorem IsBoldfacePointclass.univ_mem {Γ : Pointclass.{u}} (hΓ : IsBoldfacePointclass Γ)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] : Γ (Set.univ : Set X) :=
  hΓ.clopen_mem isClopen_univ

/-- A good pointclass is closed under binary products of sets in Polish spaces. -/
theorem IsGoodPointclass.prod_mem {Γ : Pointclass.{u}} (hΓ : IsGoodPointclass Γ)
    {X Y : Type u} [TopologicalSpace X] [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y]
    {A : Set X} {B : Set Y} (hA : Γ A) (hB : Γ B) : Γ (A ×ˢ B) :=
  hΓ.inter_mem (hΓ.preimage_mem continuous_fst hA) (hΓ.preimage_mem continuous_snd hB)

private lemma polishSpace_ulift_bool : PolishSpace (ULift.{u} Bool) :=
  Homeomorph.ulift.isClosedEmbedding.polishSpace

private lemma polishSpace_ulift_nat : PolishSpace (ULift.{u} ℕ) :=
  Homeomorph.ulift.isClosedEmbedding.polishSpace

/-- A good pointclass is closed under binary unions of sets in Polish spaces. -/
theorem IsGoodPointclass.union_mem {Γ : Pointclass.{u}} (hΓ : IsGoodPointclass Γ)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] {A B : Set X} (hA : Γ A) (hB : Γ B) :
    Γ (A ∪ B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simpa using hA
  let _ : PolishSpace (ULift.{u} Bool) := polishSpace_ulift_bool
  let sel : ULift.{u} Bool × (X × X) → X := fun p ↦ cond p.1.down p.2.1 p.2.2
  have hsel : Continuous sel := by
    rw [continuous_prod_of_discrete_left]
    rintro ⟨b⟩
    cases b
    · exact continuous_snd
    · exact continuous_fst
  have hprod : Γ ((Set.univ : Set (ULift.{u} Bool)) ×ˢ (A ×ˢ B)) :=
    hΓ.prod_mem hΓ.univ_mem (hΓ.prod_mem hA hB)
  have himg : sel '' ((Set.univ : Set (ULift.{u} Bool)) ×ˢ (A ×ˢ B)) = A ∪ B := by
    ext x
    simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_union, Prod.exists,
      ULift.exists, Bool.exists_bool, sel]
    constructor
    · rintro (⟨x₁, x₂, ⟨_, hx₂⟩, rfl⟩ | ⟨x₁, x₂, ⟨hx₁, _⟩, rfl⟩)
      · exact Or.inr hx₂
      · exact Or.inl hx₁
    · rintro (hxA | hxB)
      · exact Or.inr ⟨x, b₀, ⟨hxA, hb₀⟩, rfl⟩
      · exact Or.inl ⟨a₀, x, ⟨ha₀, hxB⟩, rfl⟩
  exact himg ▸ hΓ.image_mem hsel hprod

/-- A good pointclass is closed under countable unions indexed by `ℕ` in Polish spaces. -/
theorem IsGoodPointclass.iUnion_mem {Γ : Pointclass.{u}} (hΓ : IsGoodPointclass Γ)
    {X : Type u} [TopologicalSpace X] [PolishSpace X] {A : ℕ → Set X}
    (hA : ∀ n : ℕ, Γ (A n)) : Γ (⋃ n : ℕ, A n) := by
  let _ : PolishSpace (ULift.{u} ℕ) := polishSpace_ulift_nat
  let piece : ℕ → Set (ULift.{u} ℕ × X) :=
    fun n ↦ ({ULift.up n}ᶜ ×ˢ (Set.univ : Set X)) ∪ ({ULift.up n} ×ˢ A n)
  have hpiece : ∀ n : ℕ, Γ (piece n) := fun n ↦ by
    refine hΓ.union_mem (hΓ.prod_mem ?_ hΓ.univ_mem) (hΓ.prod_mem ?_ (hA n))
    · exact hΓ.clopen_mem (isClopen_discrete _)
    · exact hΓ.clopen_mem (isClopen_discrete _)
  have hinter : Γ (⋂ n : ℕ, piece n) := hΓ.iInter_mem hpiece
  have himg : Prod.snd '' (⋂ n : ℕ, piece n) = ⋃ n : ℕ, A n := by
    ext x
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_union, Set.mem_prod, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.exists, ULift.exists, piece]
    constructor
    · rintro ⟨n, _, hx, rfl⟩
      rcases hx n with hne | ⟨_, hxn⟩
      · exact False.elim (hne rfl)
      · exact Set.mem_iUnion.mpr ⟨n, hxn⟩
    · intro hx
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hx
      refine ⟨n, x, fun m ↦ ?_, rfl⟩
      by_cases hmn : m = n
      · exact Or.inr ⟨by simp [hmn], hmn ▸ hxn⟩
      · exact Or.inl (fun hEq ↦ hmn (congrArg ULift.down hEq).symm)
  exact himg ▸ hΓ.image_mem continuous_snd hinter

/-- Every analytic subset (`MeasureTheory.AnalyticSet`) of a Polish space `X : Type` belongs to
every good pointclass `Γ : Pointclass.{0}`. -/
theorem IsGoodPointclass.analyticSet_mem {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {X : Type} [TopologicalSpace X] [PolishSpace X] {A : Set X}
    (hA : MeasureTheory.AnalyticSet A) : Γ A := by
  obtain ⟨β, hβ, hpol, f, hf, rfl⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hA
  let _ : TopologicalSpace β := hβ
  let _ : PolishSpace β := hpol
  simpa only [Set.image_univ] using hΓ.image_mem hf hΓ.univ_mem

/-- Every Borel-measurable subset of a Polish space `X : Type` belongs to every good pointclass
`Γ : Pointclass.{0}`. -/
theorem IsGoodPointclass.measurableSet_mem {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {X : Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) : Γ B :=
  hΓ.analyticSet_mem hB.analyticSet

/-- Every closed subset of a Polish space `X : Type` belongs to every good pointclass
`Γ : Pointclass.{0}`. -/
theorem IsGoodPointclass.isClosed_mem {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {X : Type} [TopologicalSpace X] [PolishSpace X] {F : Set X} (hF : IsClosed F) : Γ F :=
  hΓ.analyticSet_mem hF.analyticSet

/-- Every open subset of a Polish space `X : Type` belongs to every good pointclass
`Γ : Pointclass.{0}`. -/
theorem IsGoodPointclass.isOpen_mem {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {X : Type} [TopologicalSpace X] [PolishSpace X] {U : Set X} (hU : IsOpen U) : Γ U := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  exact hΓ.measurableSet_mem hU.measurableSet

/-- The pointclass of analytic sets (`MeasureTheory.AnalyticSet`) at universe `0` is a good
pointclass. -/
theorem IsGoodPointclass.isGoodPointclass_analyticSet :
    IsGoodPointclass.{0} (fun {X} [TopologicalSpace X] ↦ @MeasureTheory.AnalyticSet X _) where
  clopen_mem hU := hU.isClosed.analyticSet
  preimage_mem hf hB := by
    simpa only [Set.univ_inter] using isClosed_univ.analyticSet.inter_preimage hf hB
  iInter_mem hA := MeasureTheory.AnalyticSet.iInter hA
  image_mem hf hA := hA.image_of_continuous hf

/-- Embedding `𝒜 : Set Descriptive.InfSubNat` into Cantor space `ℕ → Bool` via
`Descriptive.InfSubNat.toCantor` preserves and reflects membership in any good pointclass. -/
theorem IsGoodPointclass.toCantor_image_iff {Γ : Pointclass.{0}} (hΓ : IsGoodPointclass Γ)
    {𝒜 : Set Descriptive.InfSubNat} :
    Γ (Descriptive.InfSubNat.toCantor '' 𝒜) ↔ Γ 𝒜 := by
  refine ⟨fun himg ↦ ?_, fun h𝒜 ↦ hΓ.image_mem Descriptive.InfSubNat.continuous_toCantor h𝒜⟩
  have hpre :
      Descriptive.InfSubNat.toCantor ⁻¹' (Descriptive.InfSubNat.toCantor '' 𝒜) = 𝒜 :=
    Set.preimage_image_eq 𝒜 Descriptive.InfSubNat.injective_toCantor
  exact hpre ▸ hΓ.preimage_mem Descriptive.InfSubNat.continuous_toCantor himg

private lemma image_infSubCubeMap_infSubCube (Y w : Descriptive.InfSubNat) :
    Descriptive.infSubCubeMap Y '' Descriptive.infSubCube w =
      Descriptive.infSubCube (Descriptive.infSubCubeMap Y w) := by
  ext T
  simp only [Set.mem_image, Descriptive.mem_infSubCube_iff]
  constructor
  · rintro ⟨U, hUw, rfl⟩
    rw [Descriptive.coe_infSubCubeMap, Descriptive.coe_infSubCubeMap]
    exact Set.image_mono hUw
  · intro hT
    have hTY : (T : Set ℕ) ⊆ (Y : Set ℕ) :=
      hT.trans (Descriptive.mem_infSubCube_iff.mp (Descriptive.infSubCubeMap_mem_infSubCube Y w))
    refine ⟨Descriptive.infSubCubeInvMap Y ⟨T, Descriptive.mem_infSubCube_iff.mpr hTY⟩, ?_,
      Descriptive.infSubCubeMap_infSubCubeInvMap Y ⟨T, Descriptive.mem_infSubCube_iff.mpr hTY⟩⟩
    rw [Descriptive.coe_infSubCubeInvMap]
    intro i hi
    have hmem : Y.enum i ∈ Y.enum '' (w : Set ℕ) := by
      rw [← Descriptive.coe_infSubCubeMap]
      exact hT hi
    rcases hmem with ⟨j, hj, hij⟩
    exact Y.enum_injective hij ▸ hj

private lemma continuous_appendFinset (s : Finset ℕ) :
    Continuous (Descriptive.InfSubNat.appendFinset s) := by
  rw [Descriptive.InfSubNat.continuous_iff_forall_continuous_toCantor]
  intro n
  have hEq :
      (fun V : Descriptive.InfSubNat ↦ (Descriptive.InfSubNat.appendFinset s V).toCantor n) =
        (fun b : Bool ↦ decide (n ∈ s) || b) ∘ (fun V : Descriptive.InfSubNat ↦ V.toCantor n) := by
    ext V
    cases h : (Descriptive.InfSubNat.appendFinset s V).toCantor n
    · simp only [Function.comp_apply]
      rw [Descriptive.InfSubNat.toCantor_eq_false_iff,
        Descriptive.InfSubNat.mem_appendFinset_iff, not_or] at h
      simp [h.1, (Descriptive.InfSubNat.toCantor_eq_false_iff V n).mpr h.2]
    · simp only [Function.comp_apply]
      rw [Descriptive.InfSubNat.toCantor_eq_true_iff,
        Descriptive.InfSubNat.mem_appendFinset_iff] at h
      rcases h with hns | hnV
      · simp [hns]
      · simp [(Descriptive.InfSubNat.toCantor_eq_true_iff V n).mpr hnV]
  rw [hEq]
  exact continuous_of_discreteTopology.comp (Descriptive.InfSubNat.continuous_toCantor_apply n)

private lemma image_appendFinset_infSubCube {s : Finset ℕ} {Z : Descriptive.InfSubNat}
    (hsZ : Descriptive.FinsetLtInfSub s Z) :
    Descriptive.InfSubNat.appendFinset s '' Descriptive.infSubCube Z =
      Descriptive.ellentuckSet s Z := by
  ext T
  simp only [Set.mem_image, Descriptive.mem_infSubCube_iff]
  constructor
  · rintro ⟨V, hVZ, rfl⟩
    exact Descriptive.ellentuckSet_mono_right s hVZ
      (Descriptive.appendFinset_mem_ellentuckSet (hsZ.mono_right hVZ))
  · intro hT
    rcases Descriptive.mem_ellentuckSet_iff.mp hT with ⟨hT₁, hT₂⟩
    have hdrop : (T.dropFinset s : Set ℕ) = (T : Set ℕ) \ ↑s := by
      ext n
      simp only [SetLike.mem_coe, Descriptive.InfSubNat.mem_dropFinset_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hnT, hgt⟩ ↦ ⟨hnT, fun hns ↦ (hgt n hns).false⟩,
        fun ⟨hnT, hns⟩ ↦ ⟨hnT, fun a ha ↦ hT₁.lt_of_notMem ha hnT hns⟩⟩
    refine ⟨T.dropFinset s, hdrop ▸ hT₂, SetLike.ext' ?_⟩
    rw [Descriptive.InfSubNat.coe_appendFinset, hdrop, Set.union_sdiff_cancel hT₁.subset]

/-- If `Γ` is a boldface pointclass satisfying `PointclassHasRamseyProperty Γ`, then every
`X ∈ Γ` is a Ramsey set (`Descriptive.IsRamseySet X`), i.e., Ramsey regularity relativizes to
every infinite cube `[Y]^∞`. -/
theorem IsBoldfacePointclass.isRamseySet_of_pointclassHasRamseyProperty
    {Γ : Pointclass.{0}} (hΓ : IsBoldfacePointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    {X : Set Descriptive.InfSubNat} (hX : Γ X) : Descriptive.IsRamseySet X := by
  rw [Descriptive.isRamseySet_iff]
  intro Y
  obtain ⟨w, hw⟩ :=
    hasRamseyProperty_iff.mp (hR _ (hΓ.preimage_mem (Descriptive.continuous_infSubCubeMap Y) hX))
  refine ⟨Descriptive.infSubCubeMap Y w,
    Descriptive.mem_infSubCube_iff.mp (Descriptive.infSubCubeMap_mem_infSubCube Y w), ?_⟩
  rw [← image_infSubCubeMap_infSubCube]
  rcases hw with hw | hw
  · exact Or.inl (Set.image_subset_iff.mpr hw)
  · exact Or.inr (Set.disjoint_image_left.mpr hw)

/-- If `Γ` is a boldface pointclass satisfying `PointclassHasRamseyProperty Γ`, then every
`X ∈ Γ` is completely Ramsey (`Descriptive.IsCompletelyRamsey X`). -/
theorem IsBoldfacePointclass.isCompletelyRamsey_of_pointclassHasRamseyProperty
    {Γ : Pointclass.{0}} (hΓ : IsBoldfacePointclass Γ) (hR : PointclassHasRamseyProperty Γ)
    {X : Set Descriptive.InfSubNat} (hX : Γ X) : Descriptive.IsCompletelyRamsey X := by
  rw [Descriptive.isCompletelyRamsey_iff]
  intro s Y hsY
  let Φ : Descriptive.InfSubNat → Descriptive.InfSubNat :=
    Descriptive.InfSubNat.appendFinset s ∘ Descriptive.infSubCubeMap Y
  have hΦ : Continuous Φ :=
    (continuous_appendFinset s).comp (Descriptive.continuous_infSubCubeMap Y)
  obtain ⟨w, hw⟩ := hasRamseyProperty_iff.mp (hR _ (hΓ.preimage_mem hΦ hX))
  have hZY : (Descriptive.infSubCubeMap Y w : Set ℕ) ⊆ (Y : Set ℕ) :=
    Descriptive.mem_infSubCube_iff.mp (Descriptive.infSubCubeMap_mem_infSubCube Y w)
  have himg :
      Φ '' Descriptive.infSubCube w =
        Descriptive.ellentuckSet s (Descriptive.infSubCubeMap Y w) := by
    rw [Set.image_comp, image_infSubCubeMap_infSubCube,
      image_appendFinset_infSubCube (hsY.mono_right hZY)]
  refine ⟨Descriptive.infSubCubeMap Y w, hZY, ?_⟩
  rw [← himg]
  rcases hw with hw | hw
  · exact Or.inl (Set.image_subset_iff.mpr hw)
  · exact Or.inr (Set.disjoint_image_left.mpr hw)

/-! ### 3. Dedekind-infinite sets and MAD families -/

/-- A set `S : Set α` is **Dedekind-infinite** if it admits an injective sequence `ℕ → S`. -/
def IsDedekindInfinite {α : Type*} (S : Set α) : Prop :=
  ∃ f : ℕ → S, Function.Injective f

lemma isDedekindInfinite_def {α : Type*} (S : Set α) :
    IsDedekindInfinite S = (∃ f : ℕ → S, Function.Injective f) := (rfl)

@[simp, grind =]
lemma isDedekindInfinite_iff {α : Type*} {S : Set α} :
    IsDedekindInfinite S ↔ ∃ f : ℕ → S, Function.Injective f := by
  rw [isDedekindInfinite_def]

/-- Under standard Lean axioms, `IsDedekindInfinite S` is equivalent to `S.Infinite`. -/
theorem isDedekindInfinite_iff_infinite {α : Type*} {S : Set α} :
    IsDedekindInfinite S ↔ S.Infinite := by
  rw [isDedekindInfinite_iff]
  constructor
  · rintro ⟨f, hf⟩
    exact Set.infinite_coe_iff.mp (Infinite.of_injective f hf)
  · intro hS
    have _ : Infinite S := Set.infinite_coe_iff.mpr hS
    exact ⟨Infinite.natEmbedding S, (Infinite.natEmbedding S).injective⟩

/-- An injective map preserves and reflects Dedekind-infinitude of images. -/
theorem isDedekindInfinite_image_iff {α β : Type*} {g : α → β} (hg : Function.Injective g)
    {S : Set α} : IsDedekindInfinite (g '' S) ↔ IsDedekindInfinite S := by
  rw [isDedekindInfinite_iff, isDedekindInfinite_iff]
  constructor
  · rintro ⟨f, hf⟩
    have hmem : ∀ n, ∃ x ∈ S, g x = (f n).1 := fun n ↦ (f n).2
    choose u huS hug using hmem
    refine ⟨fun n ↦ ⟨u n, huS n⟩, fun m n hmn ↦ ?_⟩
    have hval : g (u m) = g (u n) := congrArg g (congrArg Subtype.val hmn)
    rw [hug m, hug n] at hval
    exact hf (Subtype.ext hval)
  · rintro ⟨f, hf⟩
    refine ⟨fun n ↦ ⟨g (f n).1, Set.mem_image_of_mem g (f n).2⟩, fun m n hmn ↦ ?_⟩
    exact hf (Subtype.ext (hg (congrArg Subtype.val hmn)))

/-- A family `𝒜 : Set Descriptive.InfSubNat` is a **MAD family** (maximal almost disjoint
family) on `[ℕ]^∞` if `𝒜` is infinite, distinct members have finite intersection, and every
infinite subset `C : Descriptive.InfSubNat` has infinite intersection with some `A ∈ 𝒜`. -/
def IsMadFamily (𝒜 : Set Descriptive.InfSubNat) : Prop :=
  𝒜.Infinite ∧
    (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ((A : Set ℕ) ∩ (B : Set ℕ)).Finite) ∧
    ∀ C : Descriptive.InfSubNat, ∃ A ∈ 𝒜, ((C : Set ℕ) ∩ (A : Set ℕ)).Infinite

lemma isMadFamily_def (𝒜 : Set Descriptive.InfSubNat) :
    IsMadFamily 𝒜 =
      (𝒜.Infinite ∧
        (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ((A : Set ℕ) ∩ (B : Set ℕ)).Finite) ∧
        ∀ C : Descriptive.InfSubNat, ∃ A ∈ 𝒜, ((C : Set ℕ) ∩ (A : Set ℕ)).Infinite) := (rfl)

@[simp, grind =]
lemma isMadFamily_iff {𝒜 : Set Descriptive.InfSubNat} :
    IsMadFamily 𝒜 ↔
      𝒜.Infinite ∧
        (∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ≠ B → ((A : Set ℕ) ∩ (B : Set ℕ)).Finite) ∧
        ∀ C : Descriptive.InfSubNat, ∃ A ∈ 𝒜, ((C : Set ℕ) ∩ (A : Set ℕ)).Infinite := by
  rw [isMadFamily_def]

/-- Every MAD family is infinite. -/
theorem IsMadFamily.infinite {𝒜 : Set Descriptive.InfSubNat} (h : IsMadFamily 𝒜) : 𝒜.Infinite :=
  (isMadFamily_iff.mp h).1

/-- Under standard Lean axioms, every MAD family is Dedekind-infinite. -/
theorem IsMadFamily.isDedekindInfinite {𝒜 : Set Descriptive.InfSubNat} (h : IsMadFamily 𝒜) :
    IsDedekindInfinite 𝒜 :=
  isDedekindInfinite_iff_infinite.mpr h.infinite

/-- Distinct members of a MAD family have finite intersection. -/
theorem IsMadFamily.finite_inter {𝒜 : Set Descriptive.InfSubNat} (h : IsMadFamily 𝒜)
    {A B : Descriptive.InfSubNat} (hA : A ∈ 𝒜) (hB : B ∈ 𝒜) (hne : A ≠ B) :
    ((A : Set ℕ) ∩ (B : Set ℕ)).Finite :=
  (isMadFamily_iff.mp h).2.1 A hA B hB hne

/-- Maximality of a MAD family against any `C : Descriptive.InfSubNat`. -/
theorem IsMadFamily.exists_infinite_inter {𝒜 : Set Descriptive.InfSubNat} (h : IsMadFamily 𝒜)
    (C : Descriptive.InfSubNat) : ∃ A ∈ 𝒜, ((C : Set ℕ) ∩ (A : Set ℕ)).Infinite :=
  (isMadFamily_iff.mp h).2.2 C

/-- `IsMadFamily 𝒜` is equivalent to `Topology.IsMaximalAlmostDisjointFamily` on the underlying
subsets of `ℕ`. -/
theorem isMadFamily_iff_isMaximalAlmostDisjointFamily {𝒜 : Set Descriptive.InfSubNat} :
    IsMadFamily 𝒜 ↔
      Topology.IsMaximalAlmostDisjointFamily
        ((fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' 𝒜) := by
  rw [isMadFamily_iff, Topology.isMaximalAlmostDisjointFamily_iff,
    Set.infinite_image_iff SetLike.coe_injective.injOn]
  constructor
  · rintro ⟨hinf, hfin, hmax⟩
    refine ⟨⟨?_, ?_⟩, hinf, ?_⟩
    · rintro _ ⟨A, -, rfl⟩
      exact A.infinite
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      exact hfin A hA B hB (fun hEq ↦ hne (congrArg SetLike.coe hEq))
    · intro S hS
      obtain ⟨A, hA, hCA⟩ := hmax ⟨S, hS⟩
      exact ⟨A, Set.mem_image_of_mem _ hA, hCA⟩
  · rintro ⟨⟨-, hfin⟩, hinf, hmax⟩
    refine ⟨hinf, fun A hA B hB hne ↦ ?_, fun C ↦ ?_⟩
    · exact hfin A (Set.mem_image_of_mem _ hA) B (Set.mem_image_of_mem _ hB)
        (SetLike.coe_injective.ne hne)
    · obtain ⟨_, ⟨A, hA, rfl⟩, hCA⟩ := hmax C C.infinite
      exact ⟨A, hA, hCA⟩

/-- Existence of a MAD family on `Descriptive.InfSubNat` under standard Lean axioms. -/
theorem exists_isMadFamily : ∃ 𝒜 : Set Descriptive.InfSubNat, IsMadFamily 𝒜 := by
  obtain ⟨ℳ, hℳ⟩ := Topology.exists_isMaximalAlmostDisjointFamily
  let 𝒜 : Set Descriptive.InfSubNat :=
    (fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) ⁻¹' ℳ
  have himg : (fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' 𝒜 = ℳ := by
    ext S
    simp only [Set.mem_image, Set.mem_preimage, 𝒜]
    exact ⟨fun ⟨X, hX, hXS⟩ ↦ hXS ▸ hX,
      fun hS ↦ ⟨⟨S, hℳ.isAlmostDisjointFamily.infinite_of_mem hS⟩, hS, rfl⟩⟩
  exact ⟨𝒜, isMadFamily_iff_isMaximalAlmostDisjointFamily.mpr (himg ▸ hℳ)⟩

/-! ### 4. Hamel bases, maximal independent families, and `ℐ`-MAD families -/

/-- A subset `B : Set ℝ` is a **Hamel basis** of `ℝ` over `ℚ` if it is `ℚ`-linearly independent
and spans `ℝ` over `ℚ`. -/
def IsHamelBasis (B : Set ℝ) : Prop :=
  LinearIndependent ℚ ((↑) : B → ℝ) ∧ Submodule.span ℚ B = ⊤

lemma isHamelBasis_def (B : Set ℝ) :
    IsHamelBasis B = (LinearIndependent ℚ ((↑) : B → ℝ) ∧ Submodule.span ℚ B = ⊤) := (rfl)

@[simp, grind =]
lemma isHamelBasis_iff {B : Set ℝ} :
    IsHamelBasis B ↔ LinearIndependent ℚ ((↑) : B → ℝ) ∧ Submodule.span ℚ B = ⊤ := by
  rw [isHamelBasis_def]

theorem IsHamelBasis.linearIndependent {B : Set ℝ} (hB : IsHamelBasis B) :
    LinearIndependent ℚ ((↑) : B → ℝ) := (isHamelBasis_iff.mp hB).1

theorem IsHamelBasis.span_eq_top {B : Set ℝ} (hB : IsHamelBasis B) :
    Submodule.span ℚ B = ⊤ := (isHamelBasis_iff.mp hB).2

theorem IsHamelBasis.ne_zero_of_mem {B : Set ℝ} (hB : IsHamelBasis B) {b : ℝ} (hb : b ∈ B) :
    b ≠ 0 :=
  hB.linearIndependent.ne_zero ⟨b, hb⟩

theorem IsHamelBasis.nonempty {B : Set ℝ} (hB : IsHamelBasis B) : B.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : (1 : ℝ) ∈ (⊤ : Submodule ℚ ℝ) := Submodule.mem_top
  rw [← hB.span_eq_top, h, Submodule.span_empty] at h1
  exact one_ne_zero h1

/-- Existence of a Hamel basis of `ℝ` over `ℚ` under standard Lean axioms. -/
theorem exists_isHamelBasis : ∃ B : Set ℝ, IsHamelBasis B := by
  refine ⟨Module.Basis.ofVectorSpaceIndex ℚ ℝ, isHamelBasis_iff.mpr ?_⟩
  refine ⟨Module.Basis.ofVectorSpaceIndex.linearIndependent ℚ ℝ, ?_⟩
  rw [← Module.Basis.range_ofVectorSpace ℚ ℝ, (Module.Basis.ofVectorSpace ℚ ℝ).span_eq]

/-- Rescaling the `ℚ`-span of `B \ {b₀}` by `b₀⁻¹` for any element `b₀` of a Hamel basis `B`
yields a Vitali set (`Descriptive.IsVitaliSet`). -/
theorem IsHamelBasis.isVitaliSet_smul_span_diff {B : Set ℝ} (hB : IsHamelBasis B) {b₀ : ℝ}
    (hb₀ : b₀ ∈ B) :
    Descriptive.IsVitaliSet
      ((fun h : ℝ ↦ b₀⁻¹ * h) '' (Submodule.span ℚ (B \ {b₀}) : Set ℝ)) := by
  have hb₀_ne : b₀ ≠ 0 := hB.ne_zero_of_mem hb₀
  have hb₀_notMem : b₀ ∉ Submodule.span ℚ (B \ {b₀}) := by
    have hli := hB.linearIndependent.notMem_span_image
      (s := ({⟨b₀, hb₀⟩}ᶜ : Set B)) (x := ⟨b₀, hb₀⟩) (by simp)
    have himg : Subtype.val '' ({⟨b₀, hb₀⟩}ᶜ : Set B) = B \ {b₀} := by
      ext y
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_sdiff]
      exact ⟨fun ⟨hyB, hne⟩ ↦ ⟨hyB, fun hEq ↦ hne (Subtype.ext hEq)⟩,
        fun ⟨hyB, hne⟩ ↦ ⟨hyB, fun hEq ↦ hne (congrArg Subtype.val hEq)⟩⟩
    exact himg ▸ hli
  rw [Descriptive.isVitaliSet_iff]
  constructor
  · rw [Descriptive.isPartialVitaliSet_iff_injOn_vitaliRel]
    rintro _ ⟨h₁, hh₁, rfl⟩ _ ⟨h₂, hh₂, rfl⟩ hrel
    obtain ⟨q, hq⟩ := TauCeti.vitaliRel_iff.mp (Quotient.exact hrel)
    by_cases hq0 : q = 0
    · linarith [hq0 ▸ hq]
    · exfalso
      have hsub : h₁ - h₂ = -(q : ℝ) * b₀ := by
        calc
          h₁ - h₂ = b₀ * (b₀⁻¹ * h₁ - b₀⁻¹ * h₂) := by
            rw [mul_sub, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hb₀_ne, one_mul, one_mul]
          _ = -(q : ℝ) * b₀ := by
            have hdiff : b₀⁻¹ * h₁ - b₀⁻¹ * h₂ = -(q : ℝ) := by linarith
            rw [hdiff, mul_comm]
      have hmem : (-q⁻¹ : ℚ) • (h₁ - h₂) ∈ Submodule.span ℚ (B \ {b₀}) :=
        (Submodule.span ℚ (B \ {b₀})).smul_mem (-q⁻¹)
          ((Submodule.span ℚ (B \ {b₀})).sub_mem hh₁ hh₂)
      have hEq : (-q⁻¹ : ℚ) • (h₁ - h₂) = b₀ := by
        rw [hsub, Rat.smul_def, Rat.cast_neg, Rat.cast_inv, ← mul_assoc]
        have hqR : (q : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
        field_simp [hqR]
      exact hb₀_notMem (hEq ▸ hmem)
  · intro x
    have htop : b₀ * x ∈ Submodule.span ℚ (B \ {b₀}) ⊔ Submodule.span ℚ {b₀} := by
      rw [← Submodule.span_union, Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hb₀),
        hB.span_eq_top]
      exact Submodule.mem_top
    rcases Submodule.mem_sup.mp htop with ⟨h, hh, _, hspan, hsum⟩
    rcases Submodule.mem_span_singleton.mp hspan with ⟨q, rfl⟩
    refine ⟨b₀⁻¹ * h, ⟨h, hh, rfl⟩, q, ?_⟩
    have hxh : x - b₀⁻¹ * h = b₀⁻¹ * (b₀ * x - h) := by
      rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hb₀_ne, one_mul]
    rw [hxh, ← hsum, add_sub_cancel_left, Rat.smul_def, mul_comm (q : ℝ) b₀, ← mul_assoc,
      inv_mul_cancel₀ hb₀_ne, one_mul]

/-- Characteristic-function map identifying `x : S → Bool` with `{s : S | x s = true}`. -/
def boolToSet {S : Type*} (x : S → Bool) : Set S :=
  {s : S | x s = true}

lemma boolToSet_def {S : Type*} (x : S → Bool) :
    boolToSet x = {s : S | x s = true} := (rfl)

@[simp, grind =]
lemma mem_boolToSet_iff {S : Type*} {x : S → Bool} {s : S} :
    s ∈ boolToSet x ↔ x s = true := by
  rw [boolToSet_def, Set.mem_ofPred_eq]

/-- `boolToSet` is injective. -/
lemma boolToSet_injective {S : Type*} : Function.Injective (boolToSet (S := S)) := by
  intro x y h
  ext s
  have hs := Set.ext_iff.mp h s
  simp only [mem_boolToSet_iff] at hs
  cases hxs : x s <;> cases hys : y s <;> simp_all

/-- Inverse of `boolToSet`, sending `A : Set S` to `s ↦ decide (s ∈ A)`. -/
noncomputable def setToBool {S : Type*} (A : Set S) : S → Bool := by
  classical exact fun s ↦ decide (s ∈ A)

lemma setToBool_def {S : Type*} (A : Set S) :
    setToBool A = (by classical exact fun s ↦ decide (s ∈ A)) := (rfl)

@[simp, grind =]
lemma setToBool_eq_true_iff {S : Type*} (A : Set S) (s : S) :
    setToBool A s = true ↔ s ∈ A := by
  classical
  rw [setToBool_def]
  simp

@[simp, grind =]
lemma setToBool_eq_false_iff {S : Type*} (A : Set S) (s : S) :
    setToBool A s = false ↔ s ∉ A := by
  classical
  rw [setToBool_def]
  simp

@[simp, grind =]
lemma boolToSet_setToBool {S : Type*} (A : Set S) :
    boolToSet (setToBool A) = A := by
  ext s
  simp

@[simp, grind =]
lemma setToBool_boolToSet {S : Type*} (x : S → Bool) :
    setToBool (boolToSet x) = x := by
  ext s
  cases h : x s <;> simp [h]

/-- Canonical bijection `(S → Bool) ≃ Set S` induced by `boolToSet`. -/
noncomputable def boolToSetEquiv (S : Type*) : (S → Bool) ≃ Set S where
  toFun := boolToSet
  invFun := setToBool
  left_inv := setToBool_boolToSet
  right_inv := boolToSet_setToBool

@[simp, grind =]
lemma boolToSetEquiv_apply {S : Type*} (x : S → Bool) :
    boolToSetEquiv S x = boolToSet x := (rfl)

@[simp, grind =]
lemma boolToSetEquiv_symm_apply {S : Type*} (A : Set S) :
    (boolToSetEquiv S).symm A = setToBool A := (rfl)

@[simp, grind =]
lemma boolToSet_toCantor (X : Descriptive.InfSubNat) :
    boolToSet X.toCantor = (X : Set ℕ) := by
  ext n
  simp

/-- Specialization of `boolToSet` to Cantor space `ℕ → Bool`. -/
abbrev cantorToSet : (ℕ → Bool) → Set ℕ := boolToSet

/-- Every member of an independent family (`Set.IsIndependentFamily`) on an infinite type is
infinite. -/
theorem infinite_of_mem_isIndependentFamily {α : Type*} [Infinite α] {ℳ : Set (Set α)}
    (hℳ : Set.IsIndependentFamily ℳ) {S : Set α} (hS : S ∈ ℳ) : S.Infinite := by
  simpa using hℳ.infinite_inter_compl (A := {S}) (B := ∅) (by simpa using hS) (by simp) (by simp)

/-- A subset `ℱ : Set Descriptive.InfSubNat` is a **maximal independent family** on `[ℕ]^∞` if
its underlying family of subsets of `ℕ` is inclusion-maximal among `Set.IsIndependentFamily`. -/
def IsMaximalIndependentFamily (ℱ : Set Descriptive.InfSubNat) : Prop :=
  Maximal Set.IsIndependentFamily ((fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' ℱ)

lemma isMaximalIndependentFamily_def (ℱ : Set Descriptive.InfSubNat) :
    IsMaximalIndependentFamily ℱ =
      Maximal Set.IsIndependentFamily ((fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' ℱ) :=
  (rfl)

@[simp, grind =]
lemma isMaximalIndependentFamily_iff {ℱ : Set Descriptive.InfSubNat} :
    IsMaximalIndependentFamily ℱ ↔
      Maximal Set.IsIndependentFamily
        ((fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' ℱ) := by
  rw [isMaximalIndependentFamily_def]

/-- A subset `ℱ : Set (ℕ → Bool)` of Cantor space is a **maximal independent family** if
`cantorToSet '' ℱ` is inclusion-maximal among `Set.IsIndependentFamily`. -/
def IsMaximalIndependentCantorFamily (ℱ : Set (ℕ → Bool)) : Prop :=
  Maximal Set.IsIndependentFamily (cantorToSet '' ℱ)

lemma isMaximalIndependentCantorFamily_def (ℱ : Set (ℕ → Bool)) :
    IsMaximalIndependentCantorFamily ℱ =
      Maximal Set.IsIndependentFamily (cantorToSet '' ℱ) := (rfl)

@[simp, grind =]
lemma isMaximalIndependentCantorFamily_iff {ℱ : Set (ℕ → Bool)} :
    IsMaximalIndependentCantorFamily ℱ ↔
      Maximal Set.IsIndependentFamily (cantorToSet '' ℱ) := by
  rw [isMaximalIndependentCantorFamily_def]

/-- Every Cantor-space family whose image is independent lies inside
`Set.range Descriptive.InfSubNat.toCantor`. -/
theorem subset_range_toCantor_of_isIndependentFamily_image {ℱ : Set (ℕ → Bool)}
    (hℱ : Set.IsIndependentFamily (cantorToSet '' ℱ)) :
    ℱ ⊆ Set.range Descriptive.InfSubNat.toCantor := by
  intro x hx
  have hinf : (cantorToSet x).Infinite :=
    infinite_of_mem_isIndependentFamily hℱ (Set.mem_image_of_mem _ hx)
  refine ⟨⟨cantorToSet x, hinf⟩, ?_⟩
  ext n
  cases hxn : x n <;> simp [cantorToSet, hxn]

theorem isMaximalIndependentCantorFamily_image_toCantor_iff
    {ℱ : Set Descriptive.InfSubNat} :
    IsMaximalIndependentCantorFamily (Descriptive.InfSubNat.toCantor '' ℱ) ↔
      IsMaximalIndependentFamily ℱ := by
  have hEq :
      cantorToSet '' (Descriptive.InfSubNat.toCantor '' ℱ) =
        (fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' ℱ := by
    rw [← Set.image_comp]
    exact congrArg (· '' ℱ) (funext boolToSet_toCantor)
  rw [isMaximalIndependentCantorFamily_iff, isMaximalIndependentFamily_iff, hEq]

/-- For any good pointclass `Γ`, existence of a maximal independent family in `Γ` on
`Descriptive.InfSubNat` is equivalent to existence of one in `Γ` on Cantor space `ℕ → Bool`. -/
theorem exists_isMaximalIndependentFamily_in_pointclass_iff {Γ : Pointclass.{0}}
    (hΓ : IsGoodPointclass Γ) :
    (∃ ℱ : Set Descriptive.InfSubNat, IsMaximalIndependentFamily ℱ ∧ Γ ℱ) ↔
      ∃ ℱ' : Set (ℕ → Bool), IsMaximalIndependentCantorFamily ℱ' ∧ Γ ℱ' := by
  constructor
  · rintro ⟨ℱ, hmax, hΓℱ⟩
    exact ⟨Descriptive.InfSubNat.toCantor '' ℱ,
      isMaximalIndependentCantorFamily_image_toCantor_iff.mpr hmax,
      (hΓ.toCantor_image_iff).mpr hΓℱ⟩
  · rintro ⟨ℱ', hmax', hΓℱ'⟩
    have hsub : ℱ' ⊆ Set.range Descriptive.InfSubNat.toCantor :=
      subset_range_toCantor_of_isIndependentFamily_image hmax'.prop
    let ℱ : Set Descriptive.InfSubNat := Descriptive.InfSubNat.toCantor ⁻¹' ℱ'
    have himg : Descriptive.InfSubNat.toCantor '' ℱ = ℱ' := Set.image_preimage_eq_iff.mpr hsub
    exact ⟨ℱ, isMaximalIndependentCantorFamily_image_toCantor_iff.mp (himg ▸ hmax'),
      (hΓ.toCantor_image_iff).mp (himg ▸ hΓℱ')⟩

/-- Existence of a maximal independent family on `Descriptive.InfSubNat` under standard Lean
axioms. -/
theorem exists_isMaximalIndependentFamily :
    ∃ ℱ : Set Descriptive.InfSubNat, IsMaximalIndependentFamily ℱ := by
  have hzorn : ∃ ℳ : Set (Set ℕ), Maximal Set.IsIndependentFamily ℳ := by
    refine zorn_subset {ℳ : Set (Set ℕ) | Set.IsIndependentFamily ℳ} fun c hc hchain ↦
      ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases c.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.mem_ofPred_eq, Set.isIndependentFamily_iff]
      intro A B hA hB hdisj
      classical
      have hAB : ((A ∪ B : Finset (Set ℕ)) : Set (Set ℕ)) ⊆ ⋃ M ∈ c, M := by
        rw [Finset.coe_union, ← Set.sUnion_eq_biUnion]
        exact Set.union_subset hA hB
      obtain ⟨M, hMc, hMsub⟩ :=
        hchain.directedOn.exists_mem_subset_of_finset_subset_biUnion hne hAB
      rw [Finset.coe_union, Set.union_subset_iff] at hMsub
      exact Set.isIndependentFamily_iff.mp (hc hMc) A B hMsub.1 hMsub.2 hdisj
  obtain ⟨ℳ, hℳ⟩ := hzorn
  let ℱ : Set Descriptive.InfSubNat := (fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) ⁻¹' ℳ
  have himg : (fun X : Descriptive.InfSubNat ↦ (X : Set ℕ)) '' ℱ = ℳ := by
    ext S
    simp only [Set.mem_image, Set.mem_preimage, ℱ]
    exact ⟨fun ⟨X, hX, hXS⟩ ↦ hXS ▸ hX,
      fun hS ↦ ⟨⟨S, infinite_of_mem_isIndependentFamily hℳ.prop hS⟩, hS, rfl⟩⟩
  exact ⟨ℱ, isMaximalIndependentFamily_iff.mpr (himg ▸ hℳ)⟩

/-- A proper **set ideal** on `S`: a collection of subsets of `S` containing `∅`, downward
closed, closed under binary unions, and not containing `Set.univ`. -/
structure SetIdeal (S : Type*) where
  /-- Underlying family of `ℐ`-small subsets of `S`. -/
  carrier : Set (Set S)
  /-- The empty set belongs to the ideal. -/
  empty_mem' : ∅ ∈ carrier
  /-- Downward closure under subset inclusion. -/
  subset_mem' : ∀ {A B : Set S}, A ⊆ B → B ∈ carrier → A ∈ carrier
  /-- Closure under binary unions. -/
  union_mem' : ∀ {A B : Set S}, A ∈ carrier → B ∈ carrier → A ∪ B ∈ carrier
  /-- Properness: `Set.univ` does not belong to the ideal. -/
  univ_notMem' : Set.univ ∉ carrier

/-- `SetLike` instance identifying `ℐ : SetIdeal S` with its family of subsets of `S`. -/
instance instSetLikeSetIdeal (S : Type*) : SetLike (SetIdeal S) (Set S) where
  coe := SetIdeal.carrier
  coe_injective ℐ 𝒥 h := by cases ℐ; cases 𝒥; congr

@[ext]
lemma SetIdeal.ext {S : Type*} {ℐ 𝒥 : SetIdeal S} (h : ∀ A : Set S, A ∈ ℐ ↔ A ∈ 𝒥) :
    ℐ = 𝒥 :=
  SetLike.ext h

@[simp, grind =]
lemma SetIdeal.mem_carrier {S : Type*} {ℐ : SetIdeal S} {A : Set S} :
    A ∈ ℐ.carrier ↔ A ∈ ℐ := Iff.rfl

@[simp, grind =]
lemma SetIdeal.mem_mk {S : Type*} {c : Set (Set S)} {h₁ h₂ h₃ h₄} {A : Set S} :
    A ∈ (⟨c, h₁, h₂, h₃, h₄⟩ : SetIdeal S) ↔ A ∈ c := Iff.rfl

@[simp, grind .]
lemma SetIdeal.empty_mem {S : Type*} (ℐ : SetIdeal S) : ∅ ∈ ℐ := ℐ.empty_mem'

lemma SetIdeal.subset_mem {S : Type*} (ℐ : SetIdeal S) {A B : Set S} (hAB : A ⊆ B)
    (hB : B ∈ ℐ) : A ∈ ℐ :=
  ℐ.subset_mem' hAB hB

lemma SetIdeal.union_mem {S : Type*} (ℐ : SetIdeal S) {A B : Set S} (hA : A ∈ ℐ)
    (hB : B ∈ ℐ) : A ∪ B ∈ ℐ :=
  ℐ.union_mem' hA hB

@[simp]
lemma SetIdeal.univ_notMem {S : Type*} (ℐ : SetIdeal S) : Set.univ ∉ ℐ := ℐ.univ_notMem'

lemma SetIdeal.inter_mem_left {S : Type*} (ℐ : SetIdeal S) {A : Set S} (hA : A ∈ ℐ)
    (B : Set S) : A ∩ B ∈ ℐ :=
  ℐ.subset_mem Set.inter_subset_left hA

lemma SetIdeal.inter_mem_right {S : Type*} (ℐ : SetIdeal S) (A : Set S) {B : Set S}
    (hB : B ∈ ℐ) : A ∩ B ∈ ℐ :=
  ℐ.subset_mem Set.inter_subset_right hB

lemma SetIdeal.sdiff_mem {S : Type*} (ℐ : SetIdeal S) {A : Set S} (hA : A ∈ ℐ) (B : Set S) :
    A \ B ∈ ℐ :=
  ℐ.subset_mem Set.sdiff_subset hA

/-- Finite indexed unions preserve membership in a `SetIdeal`. -/
lemma SetIdeal.biUnion_finset_mem {S ι : Type*} (ℐ : SetIdeal S) (t : Finset ι) (f : ι → Set S)
    (hf : ∀ i ∈ t, f i ∈ ℐ) : (⋃ i ∈ t, f i) ∈ ℐ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.set_biUnion_insert]
    exact ℐ.union_mem (hf a (Finset.mem_insert_self a t))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Removing an `ℐ`-small set from an `ℐ`-positive set leaves an `ℐ`-positive set. -/
lemma SetIdeal.sdiff_notMem {S : Type*} (ℐ : SetIdeal S) {A B : Set S} (hA : A ∉ ℐ)
    (hB : B ∈ ℐ) : A \ B ∉ ℐ :=
  fun hdiff ↦ hA (ℐ.subset_mem (Set.subset_sdiff_union A B) (ℐ.union_mem hdiff hB))

/-- A family `𝒜 : Set (S → Bool)` is **`ℐ`-almost disjoint** if every member is `ℐ`-positive and
any two distinct members have intersection in `ℐ`. -/
def IsIdealAlmostDisjoint {S : Type*} (ℐ : SetIdeal S) (𝒜 : Set (S → Bool)) : Prop :=
  (∀ x ∈ 𝒜, boolToSet x ∉ ℐ) ∧
    ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y → boolToSet x ∩ boolToSet y ∈ ℐ

lemma isIdealAlmostDisjoint_def {S : Type*} (ℐ : SetIdeal S) (𝒜 : Set (S → Bool)) :
    IsIdealAlmostDisjoint ℐ 𝒜 =
      ((∀ x ∈ 𝒜, boolToSet x ∉ ℐ) ∧
        ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y → boolToSet x ∩ boolToSet y ∈ ℐ) := (rfl)

@[simp, grind =]
lemma isIdealAlmostDisjoint_iff {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)} :
    IsIdealAlmostDisjoint ℐ 𝒜 ↔
      (∀ x ∈ 𝒜, boolToSet x ∉ ℐ) ∧
        ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, x ≠ y → boolToSet x ∩ boolToSet y ∈ ℐ := by
  rw [isIdealAlmostDisjoint_def]

theorem IsIdealAlmostDisjoint.notMem_ideal {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealAlmostDisjoint ℐ 𝒜) {x : S → Bool} (hx : x ∈ 𝒜) : boolToSet x ∉ ℐ :=
  (isIdealAlmostDisjoint_iff.mp h).1 x hx

theorem IsIdealAlmostDisjoint.inter_mem_ideal {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealAlmostDisjoint ℐ 𝒜) {x y : S → Bool} (hx : x ∈ 𝒜) (hy : y ∈ 𝒜) (hne : x ≠ y) :
    boolToSet x ∩ boolToSet y ∈ ℐ :=
  (isIdealAlmostDisjoint_iff.mp h).2 x hx y hy hne

/-- A family `𝒜 : Set (S → Bool)` is an **`ℐ`-MAD family** if it is infinite, `ℐ`-almost
disjoint, and every `ℐ`-positive set `C : Set S` meets some `x ∈ 𝒜` in an `ℐ`-positive set. -/
def IsIdealMadFamily {S : Type*} (ℐ : SetIdeal S) (𝒜 : Set (S → Bool)) : Prop :=
  𝒜.Infinite ∧ IsIdealAlmostDisjoint ℐ 𝒜 ∧
    ∀ C : Set S, C ∉ ℐ → ∃ x ∈ 𝒜, C ∩ boolToSet x ∉ ℐ

lemma isIdealMadFamily_def {S : Type*} (ℐ : SetIdeal S) (𝒜 : Set (S → Bool)) :
    IsIdealMadFamily ℐ 𝒜 =
      (𝒜.Infinite ∧ IsIdealAlmostDisjoint ℐ 𝒜 ∧
        ∀ C : Set S, C ∉ ℐ → ∃ x ∈ 𝒜, C ∩ boolToSet x ∉ ℐ) := (rfl)

@[simp, grind =]
lemma isIdealMadFamily_iff {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)} :
    IsIdealMadFamily ℐ 𝒜 ↔
      𝒜.Infinite ∧ IsIdealAlmostDisjoint ℐ 𝒜 ∧
        ∀ C : Set S, C ∉ ℐ → ∃ x ∈ 𝒜, C ∩ boolToSet x ∉ ℐ := by
  rw [isIdealMadFamily_def]

theorem IsIdealMadFamily.infinite {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealMadFamily ℐ 𝒜) : 𝒜.Infinite := (isIdealMadFamily_iff.mp h).1

theorem IsIdealMadFamily.isDedekindInfinite {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealMadFamily ℐ 𝒜) : IsDedekindInfinite 𝒜 :=
  isDedekindInfinite_iff_infinite.mpr h.infinite

theorem IsIdealMadFamily.isIdealAlmostDisjoint {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealMadFamily ℐ 𝒜) : IsIdealAlmostDisjoint ℐ 𝒜 := (isIdealMadFamily_iff.mp h).2.1

theorem IsIdealMadFamily.exists_inter_notMem {S : Type*} {ℐ : SetIdeal S} {𝒜 : Set (S → Bool)}
    (h : IsIdealMadFamily ℐ 𝒜) {C : Set S} (hC : C ∉ ℐ) :
    ∃ x ∈ 𝒜, C ∩ boolToSet x ∉ ℐ :=
  (isIdealMadFamily_iff.mp h).2.2 C hC

/-- The Fréchet ideal `Fin` of all finite subsets of `ℕ`. -/
def finSetIdeal : SetIdeal ℕ where
  carrier := {A : Set ℕ | A.Finite}
  empty_mem' := Set.finite_empty
  subset_mem' hAB hB := hB.subset hAB
  union_mem' hA hB := hA.union hB
  univ_notMem' := Set.infinite_univ

lemma finSetIdeal_def :
    finSetIdeal =
      ⟨{A : Set ℕ | A.Finite}, Set.finite_empty, fun hAB hB ↦ hB.subset hAB,
        fun hA hB ↦ hA.union hB, Set.infinite_univ⟩ := (rfl)

@[simp, grind =]
lemma mem_finSetIdeal_iff {A : Set ℕ} : A ∈ finSetIdeal ↔ A.Finite := by
  change A ∈ finSetIdeal.carrier ↔ A.Finite
  rw [finSetIdeal_def]
  rfl

@[grind =]
lemma notMem_finSetIdeal_iff {A : Set ℕ} : A ∉ finSetIdeal ↔ A.Infinite := by
  rw [mem_finSetIdeal_iff, Set.not_finite]

/-- Every `finSetIdeal`-almost disjoint family in `ℕ → Bool` lies inside
`Set.range Descriptive.InfSubNat.toCantor`. -/
theorem subset_range_toCantor_of_isIdealAlmostDisjoint_finSetIdeal {𝒜 : Set (ℕ → Bool)}
    (h : IsIdealAlmostDisjoint finSetIdeal 𝒜) :
    𝒜 ⊆ Set.range Descriptive.InfSubNat.toCantor := by
  intro x hx
  have hinf : (boolToSet x).Infinite := notMem_finSetIdeal_iff.mp (h.notMem_ideal hx)
  refine ⟨⟨boolToSet x, hinf⟩, ?_⟩
  ext n
  cases hxn : x n <;> simp [hxn]

/-- `Descriptive.InfSubNat.toCantor` identifies `IsMadFamily` on `Descriptive.InfSubNat` with
`IsIdealMadFamily finSetIdeal` on `ℕ → Bool`. -/
theorem isIdealMadFamily_finSetIdeal_image_toCantor_iff {𝒜 : Set Descriptive.InfSubNat} :
    IsIdealMadFamily finSetIdeal (Descriptive.InfSubNat.toCantor '' 𝒜) ↔ IsMadFamily 𝒜 := by
  rw [isIdealMadFamily_iff, isIdealAlmostDisjoint_iff, isMadFamily_iff,
    Set.infinite_image_iff Descriptive.InfSubNat.injective_toCantor.injOn]
  constructor
  · rintro ⟨hinf, ⟨-, hdisj⟩, hmax⟩
    refine ⟨hinf, fun A hA B hB hne ↦ ?_, fun C ↦ ?_⟩
    · simpa [boolToSet_toCantor] using
        hdisj A.toCantor (Set.mem_image_of_mem _ hA) B.toCantor (Set.mem_image_of_mem _ hB)
          (Descriptive.InfSubNat.injective_toCantor.ne hne)
    · obtain ⟨_, ⟨A, hA, rfl⟩, hCA⟩ := hmax C (notMem_finSetIdeal_iff.mpr C.infinite)
      exact ⟨A, hA, by simpa [boolToSet_toCantor] using notMem_finSetIdeal_iff.mp hCA⟩
  · rintro ⟨hinf, hdisj, hmax⟩
    refine ⟨hinf, ⟨?_, ?_⟩, fun C hC ↦ ?_⟩
    · rintro _ ⟨A, -, rfl⟩
      simpa [boolToSet_toCantor] using A.infinite
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
      simpa [boolToSet_toCantor] using
        hdisj A hA B hB (fun hEq ↦ hne (congrArg Descriptive.InfSubNat.toCantor hEq))
    · obtain ⟨A, hA, hCA⟩ := hmax ⟨C, notMem_finSetIdeal_iff.mp hC⟩
      exact ⟨A.toCantor, Set.mem_image_of_mem _ hA, by simpa [boolToSet_toCantor] using hCA⟩

/-- Pulling back a `finSetIdeal`-MAD family along `Descriptive.InfSubNat.toCantor` yields a
MAD family on `Descriptive.InfSubNat`. -/
theorem isMadFamily_preimage_toCantor {𝒜' : Set (ℕ → Bool)}
    (h : IsIdealMadFamily finSetIdeal 𝒜') :
    IsMadFamily (Descriptive.InfSubNat.toCantor ⁻¹' 𝒜') := by
  have himg :
      Descriptive.InfSubNat.toCantor '' (Descriptive.InfSubNat.toCantor ⁻¹' 𝒜') = 𝒜' :=
    Set.image_preimage_eq_iff.mpr
      (subset_range_toCantor_of_isIdealAlmostDisjoint_finSetIdeal h.isIdealAlmostDisjoint)
  rw [← isIdealMadFamily_finSetIdeal_image_toCantor_iff, himg]
  exact h

/-! ### 5. The ideals `𝓔𝓓` (`edIdeal`) and `𝓔𝓓_fin` (`edFinIdeal`) -/

/-- The **eventually-different ideal** `𝓔𝓓` (`edIdeal`) on `ℕ × ℕ`, consisting of subsets `E`
whose vertical sections `{j : ℕ | (i, j) ∈ E}` are uniformly bounded in size for all
sufficiently large `i`. -/
def edIdeal : SetIdeal (ℕ × ℕ) where
  carrier :=
    {E : Set (ℕ × ℕ) |
      ∃ M K : ℕ, ∀ i ≥ M, {j : ℕ | (i, j) ∈ E}.Finite ∧ {j : ℕ | (i, j) ∈ E}.ncard ≤ K}
  empty_mem' := ⟨0, 0, fun _ _ ↦ ⟨Set.finite_empty, by simp⟩⟩
  subset_mem' {A B} hAB := by
    rintro ⟨M, K, hB⟩
    refine ⟨M, K, fun i hi ↦ ?_⟩
    obtain ⟨hfin, hcard⟩ := hB i hi
    have hsub : {j : ℕ | (i, j) ∈ A} ⊆ {j : ℕ | (i, j) ∈ B} := fun _ hj ↦ hAB hj
    exact ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hcard⟩
  union_mem' {A B} := by
    rintro ⟨M₁, K₁, hA⟩ ⟨M₂, K₂, hB⟩
    refine ⟨max M₁ M₂, K₁ + K₂, fun i hi ↦ ?_⟩
    obtain ⟨hfinA, hcardA⟩ := hA i ((le_max_left M₁ M₂).trans hi)
    obtain ⟨hfinB, hcardB⟩ := hB i ((le_max_right M₁ M₂).trans hi)
    have hEq :
        {j : ℕ | (i, j) ∈ A ∪ B} = {j : ℕ | (i, j) ∈ A} ∪ {j : ℕ | (i, j) ∈ B} := rfl
    rw [hEq]
    exact ⟨hfinA.union hfinB,
      (Set.ncard_union_le _ _).trans (Nat.add_le_add hcardA hcardB)⟩
  univ_notMem' := by
    rintro ⟨M, _, hM⟩
    exact Set.infinite_univ (by simpa using (hM M le_rfl).1)

lemma edIdeal_def :
    edIdeal.carrier =
      {E : Set (ℕ × ℕ) |
        ∃ M K : ℕ, ∀ i ≥ M, {j : ℕ | (i, j) ∈ E}.Finite ∧ {j : ℕ | (i, j) ∈ E}.ncard ≤ K} :=
  (rfl)

@[simp, grind =]
lemma mem_edIdeal_iff {E : Set (ℕ × ℕ)} :
    E ∈ edIdeal ↔
      ∃ M K : ℕ, ∀ i ≥ M, {j : ℕ | (i, j) ∈ E}.Finite ∧ {j : ℕ | (i, j) ∈ E}.ncard ≤ K := by
  rw [← SetIdeal.mem_carrier, edIdeal_def, Set.mem_ofPred_eq]

/-- Every finite subset of `ℕ × ℕ` belongs to `edIdeal`. -/
theorem finite_mem_edIdeal {E : Set (ℕ × ℕ)} (hE : E.Finite) : E ∈ edIdeal := by
  rw [mem_edIdeal_iff]
  refine ⟨0, E.ncard, fun i _ ↦ ?_⟩
  have hfin : {j : ℕ | (i, j) ∈ E}.Finite :=
    hE.preimage (Prod.mk_right_injective i).injOn
  have hinj : Set.InjOn (Prod.mk i) {j : ℕ | (i, j) ∈ E} :=
    (Prod.mk_right_injective i).injOn
  have hsub : Prod.mk i '' {j : ℕ | (i, j) ∈ E} ⊆ E := by
    rintro _ ⟨j, hj, rfl⟩
    exact hj
  exact ⟨hfin, (hinj.ncard_image).symm ▸ Set.ncard_le_ncard hsub hE⟩

/-- `E ∈ edIdeal` if and only if `E` is covered by finitely many vertical lines `{i} ×ˢ Set.univ`
and finitely many partial function graphs `{p : ℕ × ℕ | g k p.1 = some p.2}`. -/
theorem mem_edIdeal_iff_covered_by_vertical_and_partialGraphs {E : Set (ℕ × ℕ)} :
    E ∈ edIdeal ↔
      ∃ (V : Finset ℕ) (K : ℕ) (g : Fin K → ℕ → Option ℕ),
        E ⊆ (⋃ i ∈ V, ({i} : Set ℕ) ×ˢ Set.univ) ∪
          ⋃ k : Fin K, {p : ℕ × ℕ | g k p.1 = some p.2} := by
  rw [mem_edIdeal_iff]
  constructor
  · rintro ⟨M, K, hMK⟩
    classical
    let L : ℕ → List ℕ := fun i ↦
      if hi : i ≥ M then (hMK i hi).1.toFinset.toList else []
    refine ⟨Finset.range M, K, fun k i ↦ (L i)[k.1]?, ?_⟩
    rintro ⟨i, j⟩ hij
    by_cases hi : i < M
    · left
      exact Set.mem_biUnion (Finset.mem_range.mpr hi) ⟨rfl, trivial⟩
    · right
      have hiM : i ≥ M := Nat.le_of_not_lt hi
      have hLi : L i = (hMK i hiM).1.toFinset.toList := by simp [L, hiM]
      have hjL : j ∈ L i := by
        rw [hLi, Finset.mem_toList, Set.Finite.mem_toFinset]
        exact hij
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem hjL
      have hlen : (L i).length ≤ K := by
        rw [hLi, Finset.length_toList, ← Set.ncard_eq_toFinset_card _ (hMK i hiM).1]
        exact (hMK i hiM).2
      refine Set.mem_iUnion.mpr ⟨⟨idx, hidx_lt.trans_le hlen⟩, ?_⟩
      simp [List.getElem?_eq_getElem hidx_lt, hget]
  · rintro ⟨V, K, g, hsub⟩
    refine ⟨V.sup id + 1, K, fun i hi ↦ ?_⟩
    have hiV : i ∉ V := fun hmem ↦
      Nat.not_succ_le_self (V.sup id) (hi.trans (Finset.le_sup (f := id) hmem))
    let S : Set ℕ := ⋃ k : Fin K, {j : ℕ | g k i = some j}
    have hsubS : {j : ℕ | (i, j) ∈ E} ⊆ S := by
      intro j hj
      rcases hsub hj with hL | hR
      · simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
          and_true] at hL
        rcases hL with ⟨i', hi'V, rfl⟩
        exact False.elim (hiV hi'V)
      · simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hR
        rcases hR with ⟨k, hk⟩
        exact Set.mem_iUnion.mpr ⟨k, hk⟩
    have hSfin : S.Finite := Set.finite_iUnion fun k ↦ by
      cases hk : g k i with
      | none => simp
      | some v => simp
    have hScard : S.ncard ≤ K := by
      let f : Fin K → Set ℕ := fun k ↦ {j : ℕ | g k i = some j}
      have hbound : ∀ k : Fin K, (f k).ncard ≤ 1 := fun k ↦ by
        cases hk : g k i with
        | none => simp [f, hk]
        | some v =>
          have hEq : f k = {v} := by ext j; simp [f, hk, eq_comm]
          rw [hEq, Set.ncard_singleton]
      have hle : ∀ t : Finset (Fin K), (⋃ k ∈ t, f k).ncard ≤ ∑ k ∈ t, (f k).ncard := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      calc
        S.ncard ≤ (⋃ k ∈ (Finset.univ : Finset (Fin K)), f k).ncard := by
          simp [S, f]
        _ ≤ ∑ k : Fin K, (f k).ncard := hle Finset.univ
        _ ≤ ∑ _k : Fin K, 1 := Finset.sum_le_sum fun k _ ↦ hbound k
        _ = K := by simp
    exact ⟨hSfin.subset hsubS, (Set.ncard_le_ncard hsubS hSfin).trans hScard⟩

/-- Index type `UnderDiag` of pairs `(i, j) : ℕ × ℕ` on or below the diagonal (`j ≤ i`). -/
abbrev UnderDiag : Type := {p : ℕ × ℕ // p.2 ≤ p.1}

/-- Every vertical section of a subset `E : Set UnderDiag` is finite. -/
lemma finite_fiber_underDiag (E : Set UnderDiag) (i : ℕ) :
    {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}.Finite :=
  (Set.finite_Iic i).subset fun _ ⟨h, _⟩ ↦ h

/-- The **restricted eventually-different ideal** `𝓔𝓓_fin` (`edFinIdeal`) on `UnderDiag`,
consisting of subsets `E` whose finite vertical sections are uniformly bounded in size across
all `i : ℕ`. -/
def edFinIdeal : SetIdeal UnderDiag where
  carrier :=
    {E : Set UnderDiag |
      ∃ K : ℕ, ∀ i : ℕ, {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}.ncard ≤ K}
  empty_mem' := ⟨0, fun _ ↦ by simp⟩
  subset_mem' {A B} hAB := by
    rintro ⟨K, hB⟩
    refine ⟨K, fun i ↦ ?_⟩
    have hsub :
        {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ A} ⊆
          {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ B} :=
      fun _ ⟨h, hjA⟩ ↦ ⟨h, hAB hjA⟩
    exact (Set.ncard_le_ncard hsub (finite_fiber_underDiag B i)).trans (hB i)
  union_mem' {A B} := by
    rintro ⟨K₁, hA⟩ ⟨K₂, hB⟩
    refine ⟨K₁ + K₂, fun i ↦ ?_⟩
    have hEq :
        {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ A ∪ B} =
          {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ A} ∪
            {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ B} := by
      ext j
      simp [exists_or]
    rw [hEq]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hA i) (hB i))
  univ_notMem' := by
    rintro ⟨K, hK⟩
    have hIic :
        {j : ℕ | ∃ h : j ≤ K, (⟨(K, j), h⟩ : UnderDiag) ∈ (Set.univ : Set UnderDiag)} =
          (Finset.range (K + 1) : Set ℕ) := by
      ext j
      simp
    have hcard := hK K
    rw [hIic, Set.ncard_coe_finset, Finset.card_range] at hcard
    exact Nat.not_succ_le_self K hcard

lemma edFinIdeal_def :
    edFinIdeal.carrier =
      {E : Set UnderDiag |
        ∃ K : ℕ, ∀ i : ℕ, {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}.ncard ≤ K} :=
  (rfl)

@[simp, grind =]
lemma mem_edFinIdeal_iff {E : Set UnderDiag} :
    E ∈ edFinIdeal ↔
      ∃ K : ℕ, ∀ i : ℕ, {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}.ncard ≤ K := by
  rw [← SetIdeal.mem_carrier, edFinIdeal_def, Set.mem_ofPred_eq]

/-- Every finite subset of `UnderDiag` belongs to `edFinIdeal`. -/
theorem finite_mem_edFinIdeal {E : Set UnderDiag} (hE : E.Finite) : E ∈ edFinIdeal := by
  rw [mem_edFinIdeal_iff]
  refine ⟨E.ncard, fun i ↦ ?_⟩
  let S : Set ℕ := {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}
  let φ : ℕ → ℕ × ℕ := Prod.mk i
  have hinj : Set.InjOn φ S := (Prod.mk_right_injective i).injOn
  have himg : φ '' S ⊆ Subtype.val '' E := by
    rintro _ ⟨j, ⟨h, hjE⟩, rfl⟩
    exact ⟨⟨(i, j), h⟩, hjE, rfl⟩
  calc
    S.ncard = (φ '' S).ncard := hinj.ncard_image.symm
    _ ≤ (Subtype.val '' E).ncard := Set.ncard_le_ncard himg (hE.image Subtype.val)
    _ = E.ncard := Set.ncard_image_of_injective E Subtype.val_injective

/-- `E ∈ edFinIdeal` if and only if its image in `ℕ × ℕ` belongs to `edIdeal`. -/
theorem mem_edFinIdeal_iff_image_mem_edIdeal {E : Set UnderDiag} :
    E ∈ edFinIdeal ↔ (Subtype.val '' E : Set (ℕ × ℕ)) ∈ edIdeal := by
  rw [mem_edFinIdeal_iff, mem_edIdeal_iff]
  have hsec : ∀ i : ℕ,
      {j : ℕ | (i, j) ∈ (Subtype.val '' E : Set (ℕ × ℕ))} =
        {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E} := by
    intro i
    ext j
    simp [Subtype.exists]
  constructor
  · rintro ⟨K, hK⟩
    exact ⟨0, K, fun i _ ↦ by rw [hsec i]; exact ⟨finite_fiber_underDiag E i, hK i⟩⟩
  · rintro ⟨M, K, hMK⟩
    refine ⟨max M K, fun i ↦ ?_⟩
    by_cases hi : i ≥ M
    · have hcard := (hMK i hi).2
      rw [hsec i] at hcard
      exact hcard.trans (le_max_right M K)
    · have hlt : i < M := Nat.lt_of_not_ge hi
      have hsub :
          {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E} ⊆ (Finset.range M : Set ℕ) := by
        rintro j ⟨hji, -⟩
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_of_le_of_lt hji hlt))
      calc
        {j : ℕ | ∃ h : j ≤ i, (⟨(i, j), h⟩ : UnderDiag) ∈ E}.ncard
            ≤ (Finset.range M : Set ℕ).ncard :=
          Set.ncard_le_ncard hsub (Finset.range M).finite_toSet
        _ = (Finset.range M).card := Set.ncard_coe_finset (Finset.range M)
        _ = M := Finset.card_range M
        _ ≤ max M K := le_max_left M K

attribute [nolint defsWithUnderscore]
  HasRamseyProperty IsDedekindInfinite IsHamelBasis IsIdealAlmostDisjoint IsIdealMadFamily
  IsMadFamily IsMaximalIndependentCantorFamily IsMaximalIndependentFamily Pointclass
  PointclassHasRamseyProperty SetIdeal.carrier UnderDiag boolToSet boolToSetEquiv cantorToSet
  edFinIdeal edIdeal finSetIdeal instSetLikeSetIdeal setToBool

end Papers.arxiv_2510_17399
