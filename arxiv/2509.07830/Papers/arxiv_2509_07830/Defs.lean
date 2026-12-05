module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Order.FRing
public import PaperLib.RingTheory.Ideal.ReducedEssential
public import PaperLib.RingTheory.Ideal.ZZeroIdeal
public import PaperLib.RingTheory.Idempotents.Baer
public import PaperLib.RingTheory.QuasiFrobenius.Annihilator
public import PaperLib.Topology.Compactification.Realcompact
public import PaperLib.Topology.ContinuousMap.CEmbedded
public import PaperLib.Topology.ContinuousMap.FSpace
public import PaperLib.Topology.ContinuousMap.IntermediateRing
public import PaperLib.Topology.Separation.PSpace
public import PaperLib.Topology.Separation.ZEmbedded
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.ContinuousMap.Lattice

/-!
# Core Definitions for $WCF$-Spaces and Principally Wedded Rings

This module defines the paper-specific topological, ring-theoretic, and lattice-theoretic concepts
studied in A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces and its applications*
(`arXiv:2509.07830v1`), built on canonical `Mathlib` and `PaperLib` carriers:

- Canonical upstream carriers reused directly: `TopologicalSpace.zeroSets`,
  `TopologicalSpace.cozeroSets`, `TopologicalSpace.IsPSpace`, `TopologicalSpace.IsFSpace`,
  `TopologicalSpace.IsZEmbedded`, `TopologicalSpace.IsCStarEmbedded`,
  `TopologicalSpace.IsCEmbedded`, `TopologicalSpace.hewittRealcompactification`,
  `ContinuousMap.boundedSubring`, `Ideal.minimalPrimeInter`, `Ideal.maximalIdealInter`,
  `Ideal.IsZZeroIdeal`, `IsFormallyReal`, `Ring.leftAnnihilator`, `Ring.HasPropertyA`,
  `Ring.IsFRing`, `Ring.IsLeftPP`, and `Ring.IsBaer`.
- Paper-specific definitions:
  1. **Topological separation classes & example spaces (Sections 2.1 and 3)**:
     `IsZZeroSet`, `zZeroSets`, `AreSetSeparated`, `IsFamilySeparated`, `IsBasicallySeparated`,
     `IsWEDSpace`, `IsWCFSpace`, `IsCozeroComplemented`, `IsQuasiFSpace`, `IsFPrimeSpace`,
     `CardinalLindelof`, and `DenseExtension`.
  2. **Ring-theoretic and lattice definitions (Sections 2.2 and 4)**:
     `annihilator`, `elemAnnihilator`, `IsSemiprimitive`, `IsMcCoyRing`, `IsNRealRing`,
     `IsWRing`, `IsUWRing`, `IsPWRing`, `IsUPWRing`, `IsIdealFamilyWRing`, `IsIdealFamilyUWRing`,
     `zZeroClosure`, `HasStrongAnnihilatorCond`, `IsWSARing`, `IsINRing`, `HasBoundedInversion`,
     `boundedPart`, `IsCoNormalLattice`, `BZIdeal`, and `BZZZeroIdeal`.

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`, Sections 2, 3, and 4
  (`arXiv:2509.07830`).

## Formalization notes

In Section 2.2 (line 243), the informal prose defines a McCoy ring (Property (A) in Huckaba) as
having zero annihilator instead of nonzero annihilator; `IsMcCoyRing` implements the standard
Property (A) definition (nonzero annihilator). See `Papers/arxiv-2509.07830/README.md`
(`## Formalization Notes`) for counterexamples and sharp repairs to unguarded preprint claims.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped BoundedContinuousFunction Cardinal

/-! ### 1. Topological Definitions (Sections 2.1 and 3) -/

section SetSeparation

variable {X : Type*}

/-- Two subsets $F, H \subseteq X$ are *$\mathcal{B}$-separated* if there exist disjoint sets
$A, B \in \mathcal{B}$ with $F \subseteq A$ and $H \subseteq B$. -/
def AreSetSeparated (ℬ : Set (Set X)) (F H : Set X) : Prop :=
  ∃ A ∈ ℬ, ∃ B ∈ ℬ, Disjoint A B ∧ F ⊆ A ∧ H ⊆ B

lemma areSetSeparated_def (ℬ : Set (Set X)) (F H : Set X) :
    AreSetSeparated ℬ F H = (∃ A ∈ ℬ, ∃ B ∈ ℬ, Disjoint A B ∧ F ⊆ A ∧ H ⊆ B) := by
  rfl

@[grind =]
theorem areSetSeparated_iff {ℬ : Set (Set X)} {F H : Set X} :
    AreSetSeparated ℬ F H ↔ ∃ A ∈ ℬ, ∃ B ∈ ℬ, Disjoint A B ∧ F ⊆ A ∧ H ⊆ B := by
  exact Iff.rfl

/-- A family $\mathcal{D} \subseteq \mathcal{P}(X)$ is *$\mathcal{B}$-separated* (equivalently,
$X$ is *$\mathcal{D}$-$\mathcal{B}$-separated*) if every two disjoint members of $\mathcal{D}$ are
$\mathcal{B}$-separated. -/
def IsFamilySeparated (ℬ 𝒟 : Set (Set X)) : Prop :=
  ∀ ⦃D₁ D₂ : Set X⦄, D₁ ∈ 𝒟 → D₂ ∈ 𝒟 → Disjoint D₁ D₂ → AreSetSeparated ℬ D₁ D₂

lemma isFamilySeparated_def (ℬ 𝒟 : Set (Set X)) :
    IsFamilySeparated ℬ 𝒟 =
      (∀ ⦃D₁ D₂ : Set X⦄, D₁ ∈ 𝒟 → D₂ ∈ 𝒟 → Disjoint D₁ D₂ → AreSetSeparated ℬ D₁ D₂) := by
  rfl

@[grind =]
theorem isFamilySeparated_iff {ℬ 𝒟 : Set (Set X)} :
    IsFamilySeparated ℬ 𝒟 ↔
      ∀ ⦃D₁ D₂ : Set X⦄, D₁ ∈ 𝒟 → D₂ ∈ 𝒟 → Disjoint D₁ D₂ → AreSetSeparated ℬ D₁ D₂ := by
  exact Iff.rfl

end SetSeparation

section TopologicalDefs

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- A subset $U \subseteq X$ is a *$Z^\circ$-set* if it is the interior of a zero set of some
continuous real-valued function on $X$. -/
def IsZZeroSet (U : Set X) : Prop :=
  ∃ Z ∈ TopologicalSpace.zeroSets X, interior Z = U

lemma isZZeroSet_def (U : Set X) :
    IsZZeroSet X U = (∃ Z ∈ TopologicalSpace.zeroSets X, interior Z = U) := by
  rfl

@[grind =]
theorem isZZeroSet_iff {U : Set X} :
    IsZZeroSet X U ↔ ∃ f : C(X, ℝ), interior f.zeroSet = U := by
  simp only [isZZeroSet_def, TopologicalSpace.mem_zeroSets_iff, exists_exists_eq_and]

variable (X) in
/-- The collection $Z^\circ(X)$ of all $Z^\circ$-sets in $X$. -/
def zZeroSets : Set (Set X) :=
  {U : Set X | IsZZeroSet X U}

lemma zZeroSets_def : zZeroSets X = {U : Set X | IsZZeroSet X U} := by
  rfl

@[simp, grind =]
theorem mem_zZeroSets_iff {U : Set X} : U ∈ zZeroSets X ↔ IsZZeroSet X U := by
  exact Iff.rfl

theorem isOpen_of_isZZeroSet {U : Set X} (hU : IsZZeroSet X U) : IsOpen U := by
  rcases hU with ⟨_, _, rfl⟩
  exact isOpen_interior

@[simp]
theorem empty_isZZeroSet : IsZZeroSet X ∅ :=
  isZZeroSet_iff.mpr ⟨1, by
    have hz : (1 : C(X, ℝ)).zeroSet = ∅ := by ext x; simp
    rw [hz, interior_empty]⟩

@[simp]
theorem univ_isZZeroSet : IsZZeroSet X Set.univ :=
  isZZeroSet_iff.mpr ⟨0, by
    have hz : (0 : C(X, ℝ)).zeroSet = Set.univ := by ext x; simp
    rw [hz, interior_univ]⟩

/-- A topological space $X$ is *basically $\mathcal{B}$-separated* if there exists a topological
basis $\mathcal{D}$ of $X$ that is $\mathcal{B}$-separated. -/
def IsBasicallySeparated (ℬ : Set (Set X)) : Prop :=
  ∃ 𝒟 : Set (Set X), TopologicalSpace.IsTopologicalBasis 𝒟 ∧ IsFamilySeparated ℬ 𝒟

lemma isBasicallySeparated_def (ℬ : Set (Set X)) :
    IsBasicallySeparated ℬ =
      (∃ 𝒟 : Set (Set X), TopologicalSpace.IsTopologicalBasis 𝒟 ∧ IsFamilySeparated ℬ 𝒟) := by
  rfl

@[grind =]
theorem isBasicallySeparated_iff {ℬ : Set (Set X)} :
    IsBasicallySeparated ℬ ↔
      ∃ 𝒟 : Set (Set X), TopologicalSpace.IsTopologicalBasis 𝒟 ∧ IsFamilySeparated ℬ 𝒟 := by
  exact Iff.rfl

variable (X) in
/-- A topological space $X$ is a *$WED$-space* (weakly extremally disconnected) if every two
disjoint open subsets of $X$ can be separated by two disjoint $Z^\circ$-sets. -/
class IsWEDSpace : Prop where
  /-- Every two disjoint open subsets are separated by disjoint $Z^\circ$-sets. -/
  separated_open : ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → Disjoint U V →
    AreSetSeparated (zZeroSets X) U V

theorem isWEDSpace_iff :
    IsWEDSpace X ↔ ∀ ⦃U V : Set X⦄, IsOpen U → IsOpen V → Disjoint U V →
      AreSetSeparated (zZeroSets X) U V :=
  ⟨fun h ↦ h.separated_open, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- A topological space $X$ is a *$WCF$-space* if every two disjoint cozero-sets in $X$ can be
separated by two disjoint $Z^\circ$-sets. -/
class IsWCFSpace : Prop where
  /-- Every two disjoint cozero-sets are separated by disjoint $Z^\circ$-sets. -/
  separated_cozero : ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
    B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → AreSetSeparated (zZeroSets X) A B

theorem isWCFSpace_iff :
    IsWCFSpace X ↔ ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
      B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → AreSetSeparated (zZeroSets X) A B :=
  ⟨fun h ↦ h.separated_cozero, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- A topological space $X$ is *cozero-complemented* if for every $f \in C(X, \mathbb{R})$ there
exists $g \in C(X, \mathbb{R})$ such that $\mathrm{Coz}(f) \cap \mathrm{Coz}(g) = \emptyset$ and
$\mathrm{Coz}(f) \cup \mathrm{Coz}(g)$ is dense in $X$. -/
class IsCozeroComplemented : Prop where
  /-- Every cozero-set admits a disjoint cozero-set whose union with it is dense. -/
  exists_cozero_complement : ∀ f : C(X, ℝ), ∃ g : C(X, ℝ),
    Disjoint (f.zeroSetᶜ) (g.zeroSetᶜ) ∧ Dense (f.zeroSetᶜ ∪ g.zeroSetᶜ)

theorem isCozeroComplemented_iff :
    IsCozeroComplemented X ↔ ∀ f : C(X, ℝ), ∃ g : C(X, ℝ),
      Disjoint (f.zeroSetᶜ) (g.zeroSetᶜ) ∧ Dense (f.zeroSetᶜ ∪ g.zeroSetᶜ) :=
  ⟨fun h ↦ h.exists_cozero_complement, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- A topological space $X$ is a *quasi-$F$-space* if every dense cozero-set in $X$ is
$C^*$-embedded in $X$. -/
class IsQuasiFSpace : Prop where
  /-- Every dense cozero-set is $C^*$-embedded. -/
  isCStarEmbedded_of_dense_cozero :
    ∀ ⦃U : Set X⦄, U ∈ TopologicalSpace.cozeroSets X → Dense U →
      TopologicalSpace.IsCStarEmbedded U

theorem isQuasiFSpace_iff :
    IsQuasiFSpace X ↔
      ∀ ⦃U : Set X⦄, U ∈ TopologicalSpace.cozeroSets X → Dense U →
        TopologicalSpace.IsCStarEmbedded U :=
  ⟨fun h ↦ h.isCStarEmbedded_of_dense_cozero, fun h ↦ ⟨h⟩⟩

variable (X) in
/-- A topological space $X$ is an *$F'$-space* if any two disjoint cozero-sets in $X$ have
disjoint closures. -/
class IsFPrimeSpace : Prop where
  /-- Disjoint cozero-sets have disjoint closures. -/
  disjoint_closure_cozero : ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
    B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → Disjoint (closure A) (closure B)

theorem isFPrimeSpace_iff :
    IsFPrimeSpace X ↔ ∀ ⦃A B : Set X⦄, A ∈ TopologicalSpace.cozeroSets X →
      B ∈ TopologicalSpace.cozeroSets X → Disjoint A B → Disjoint (closure A) (closure B) :=
  ⟨fun h ↦ h.disjoint_closure_cozero, fun h ↦ ⟨h⟩⟩

end TopologicalDefs

/-! ### 2. Section 3 Example Spaces (`CardinalLindelof` and `DenseExtension`) -/

section ExampleSpaceDefs

/-- The carrier `Option D` equipped with the cardinal-complement topology for an infinite
cardinal $\alpha$: every `ofIsolated d` is isolated, and neighborhoods of `sigma` have complement
of cardinality at most $\alpha$ (**Example 3.10**). -/
@[ext]
structure CardinalLindelof (D : Type*) (_α : Cardinal) where
  /-- Underlying `Option D` point (`none` is $\sigma$, `some d` is $d \in D$). -/
  toOption : Option D

/-- The distinguished non-isolated point $\sigma$ of `CardinalLindelof D α`. -/
@[expose] def CardinalLindelof.sigma {D : Type*} {α : Cardinal} : CardinalLindelof D α :=
  ⟨Option.none⟩

/-- Embedding of an isolated point $d \in D$ into `CardinalLindelof D α`. -/
@[expose] def CardinalLindelof.ofIsolated {D : Type*} {α : Cardinal} (d : D) :
    CardinalLindelof D α :=
  ⟨Option.some d⟩

@[simp]
theorem CardinalLindelof.toOption_sigma {D : Type*} {α : Cardinal} :
    (CardinalLindelof.sigma : CardinalLindelof D α).toOption = Option.none :=
  rfl

@[simp]
theorem CardinalLindelof.toOption_ofIsolated {D : Type*} {α : Cardinal} (d : D) :
    (CardinalLindelof.ofIsolated d : CardinalLindelof D α).toOption = Option.some d :=
  rfl

@[simp]
theorem CardinalLindelof.sigma_ne_ofIsolated {D : Type*} {α : Cardinal} (d : D) :
    (CardinalLindelof.sigma : CardinalLindelof D α) ≠ CardinalLindelof.ofIsolated d := by
  intro h
  have h' : (Option.none : Option D) = Option.some d := congrArg CardinalLindelof.toOption h
  cases h'

@[simp]
theorem CardinalLindelof.ofIsolated_ne_sigma {D : Type*} {α : Cardinal} (d : D) :
    (CardinalLindelof.ofIsolated d : CardinalLindelof D α) ≠ CardinalLindelof.sigma :=
  (CardinalLindelof.sigma_ne_ofIsolated d).symm

@[simp]
theorem CardinalLindelof.ofIsolated_inj {D : Type*} {α : Cardinal} {d₁ d₂ : D} :
    (CardinalLindelof.ofIsolated d₁ : CardinalLindelof D α) = CardinalLindelof.ofIsolated d₂ ↔
      d₁ = d₂ :=
  ⟨fun h ↦ Option.some.inj (congrArg CardinalLindelof.toOption h), congrArg _⟩

instance instTopologicalSpaceCardinalLindelof (D : Type*) (α : Cardinal) [hα : Fact (ℵ₀ ≤ α)] :
    TopologicalSpace (CardinalLindelof D α) where
  IsOpen U := CardinalLindelof.sigma ∈ U → #{d : D | CardinalLindelof.ofIsolated d ∉ U} ≤ α
  isOpen_univ _ := by simp
  isOpen_inter s t hs ht hnone := by
    have hsub : {d : D | CardinalLindelof.ofIsolated d ∉ s ∩ t} ⊆
        {d : D | CardinalLindelof.ofIsolated d ∉ s} ∪
          {d : D | CardinalLindelof.ofIsolated d ∉ t} := by
      intro d hd; rw [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and_or] at hd; exact hd
    exact (Cardinal.mk_le_mk_of_subset hsub).trans
      ((Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hα.out (hs hnone.1) (ht hnone.2)))
  isOpen_sUnion S hS hnone := by
    rcases hnone with ⟨U, hUS, hnoneU⟩
    refine (Cardinal.mk_le_mk_of_subset ?_).trans (hS U hUS hnoneU)
    intro d hd hU
    exact hd ⟨U, hUS, hU⟩

theorem CardinalLindelof.isOpen_iff (D : Type*) (α : Cardinal) [Fact (ℵ₀ ≤ α)]
    (U : Set (CardinalLindelof D α)) :
    IsOpen U ↔
      (CardinalLindelof.sigma ∈ U → #{d : D | CardinalLindelof.ofIsolated d ∉ U} ≤ α) := by
  exact Iff.rfl

theorem isOpen_cardinalLindelof_iff (D : Type*) (α : Cardinal) [Fact (ℵ₀ ≤ α)]
    (U : Set (CardinalLindelof D α)) :
    IsOpen U ↔
      (CardinalLindelof.sigma ∈ U → #{d : D | CardinalLindelof.ofIsolated d ∉ U} ≤ α) :=
  CardinalLindelof.isOpen_iff D α U

/-- The space $X = Y \cup \{\sigma\}$ of **Example 3.12**, where every point of $Y$ is isolated
and open neighborhoods of $\sigma$ contain $\{\sigma\} \cup U$ for some dense open $U \subseteq Y$.
-/
@[ext]
structure DenseExtension (Y : Type*) where
  /-- Underlying `Option Y` point (`none` is $\sigma$, `some y` is $y \in Y$). -/
  toOption : Option Y

/-- The distinguished non-isolated point $\sigma$ of `DenseExtension Y`. -/
@[expose] def DenseExtension.sigma {Y : Type*} : DenseExtension Y := ⟨Option.none⟩

/-- Embedding of an isolated point $y \in Y$ into `DenseExtension Y`. -/
@[expose] def DenseExtension.ofPoint {Y : Type*} (y : Y) : DenseExtension Y := ⟨Option.some y⟩

@[simp]
theorem DenseExtension.toOption_sigma {Y : Type*} :
    (DenseExtension.sigma : DenseExtension Y).toOption = Option.none :=
  rfl

@[simp]
theorem DenseExtension.toOption_ofPoint {Y : Type*} (y : Y) :
    (DenseExtension.ofPoint y : DenseExtension Y).toOption = Option.some y :=
  rfl

@[simp]
theorem DenseExtension.sigma_ne_ofPoint {Y : Type*} (y : Y) :
    (DenseExtension.sigma : DenseExtension Y) ≠ DenseExtension.ofPoint y := by
  intro h
  have h' : (Option.none : Option Y) = Option.some y := congrArg DenseExtension.toOption h
  cases h'

@[simp]
theorem DenseExtension.ofPoint_ne_sigma {Y : Type*} (y : Y) :
    (DenseExtension.ofPoint y : DenseExtension Y) ≠ DenseExtension.sigma :=
  (DenseExtension.sigma_ne_ofPoint y).symm

@[simp]
theorem DenseExtension.ofPoint_inj {Y : Type*} {y₁ y₂ : Y} :
    (DenseExtension.ofPoint y₁ : DenseExtension Y) = DenseExtension.ofPoint y₂ ↔ y₁ = y₂ :=
  ⟨fun h ↦ Option.some.inj (congrArg DenseExtension.toOption h), congrArg _⟩

instance instTopologicalSpaceDenseExtension (Y : Type*) [TopologicalSpace Y] :
    TopologicalSpace (DenseExtension Y) where
  IsOpen U := DenseExtension.sigma ∈ U →
    Dense (interior (DenseExtension.ofPoint ⁻¹' U))
  isOpen_univ _ := by simp [dense_univ]
  isOpen_inter s t hs ht hnone := by
    rw [Set.preimage_inter, interior_inter]
    exact (hs hnone.1).inter_of_isOpen_left (ht hnone.2) isOpen_interior
  isOpen_sUnion S hS hnone := by
    rcases hnone with ⟨U, hUS, hnoneU⟩
    exact (hS U hUS hnoneU).mono (interior_mono (Set.preimage_mono (Set.subset_sUnion_of_mem hUS)))

theorem isOpen_denseExtension_iff {Y : Type*} [TopologicalSpace Y]
    {U : Set (DenseExtension Y)} :
    IsOpen U ↔ (DenseExtension.sigma ∈ U → Dense (interior (DenseExtension.ofPoint ⁻¹' U))) := by
  exact Iff.rfl

end ExampleSpaceDefs

/-! ### 3. Ring-Theoretic and Lattice Definitions (Sections 2.2 and 4) -/

section RingDefs

variable {R : Type*} [CommRing R]

variable (R) in
/-- The annihilator ideal $\mathrm{Ann}(S) = \{r \in R \mid \forall s \in S,\; r s = 0\}$ of a
subset $S \subseteq R$ (transparent alias for `Ring.leftAnnihilator`). -/
abbrev annihilator (S : Set R) : Ideal R :=
  Ring.leftAnnihilator S

lemma annihilator_def (S : Set R) : annihilator R S = Ring.leftAnnihilator S :=
  rfl

@[scoped grind =]
theorem mem_annihilator_iff {S : Set R} {r : R} :
    r ∈ annihilator R S ↔ ∀ s ∈ S, r * s = 0 :=
  Ring.mem_leftAnnihilator

variable (R) in
/-- The principal annihilator ideal $\mathrm{Ann}(a) = \mathrm{Ann}(\{a\})$ of an element
$a \in R$. -/
abbrev elemAnnihilator (a : R) : Ideal R :=
  annihilator R {a}

lemma elemAnnihilator_def (a : R) : elemAnnihilator R a = annihilator R {a} :=
  rfl

@[scoped grind =]
theorem mem_elemAnnihilator_iff {a r : R} :
    r ∈ elemAnnihilator R a ↔ r * a = 0 := by
  simp [elemAnnihilator_def]

variable (R) in
/-- A commutative ring $R$ is *semiprimitive* if its Jacobson radical vanishes: $J(R) = 0$. -/
class IsSemiprimitive : Prop where
  /-- The Jacobson radical of the zero ideal is zero. -/
  jacobson_bot : Ideal.jacobson (⊥ : Ideal R) = ⊥

theorem isSemiprimitive_iff :
    IsSemiprimitive R ↔ Ideal.jacobson (⊥ : Ideal R) = ⊥ :=
  ⟨fun h ↦ h.jacobson_bot, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A commutative ring $R$ is a *McCoy ring* (satisfies Property (A) in Huckaba) if every finitely
generated ideal consisting entirely of zero divisors has nonzero annihilator (transparent alias
for `Ring.HasPropertyA`). -/
abbrev IsMcCoyRing : Prop :=
  Ring.HasPropertyA R

theorem isMcCoyRing_iff :
    IsMcCoyRing R ↔ ∀ I : Ideal R, I.FG → (↑I ⊆ Ring.zeroDivisors R) →
      annihilator R (I : Set R) ≠ ⊥ :=
  Ring.hasPropertyA_iff

variable (R) in
/-- A commutative ring $R$ is *$n$-real* if $a_1^2 + \dots + a_n^2 = 0$ implies
$a_1 = \dots = a_n = 0$. -/
def IsNRealRing (n : ℕ) : Prop :=
  ∀ a : Fin n → R, (∑ i, a i ^ 2) = 0 → ∀ i, a i = 0

lemma isNRealRing_def (n : ℕ) :
    IsNRealRing R n = (∀ a : Fin n → R, (∑ i, a i ^ 2) = 0 → ∀ i, a i = 0) := by
  rfl

@[grind =]
theorem isNRealRing_iff (n : ℕ) :
    IsNRealRing R n ↔ ∀ a : Fin n → R, (∑ i, a i ^ 2) = 0 → ∀ i, a i = 0 := by
  exact Iff.rfl

variable (R) in
/-- A commutative ring $R$ is a *$W$-ring* if for every pair of ideals $I, J$ with $I \cap J = 0$,
the sum $\mathrm{Ann}(I) + \mathrm{Ann}(J)$ contains a regular element (`nonZeroDivisors R`). -/
class IsWRing : Prop where
  /-- Existence of a regular element in $\mathrm{Ann}(I) + \mathrm{Ann}(J)$ for disjoint ideals. -/
  exists_regular_add_annihilator : ∀ ⦃I J : Ideal R⦄, I ⊓ J = ⊥ →
    ∃ r ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), r ∈ nonZeroDivisors R

theorem isWRing_iff :
    IsWRing R ↔ ∀ ⦃I J : Ideal R⦄, I ⊓ J = ⊥ →
      ∃ r ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), r ∈ nonZeroDivisors R :=
  ⟨fun h ↦ h.exists_regular_add_annihilator, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A commutative ring $R$ is a *$UW$-ring* if for every pair of ideals $I, J$ with $I \cap J = 0$,
$\mathrm{Ann}(I) + \mathrm{Ann}(J) = R$ (equivalently, contains a unit). -/
class IsUWRing : Prop where
  /-- Existence of a unit in $\mathrm{Ann}(I) + \mathrm{Ann}(J)$ for disjoint ideals. -/
  exists_isUnit_add_annihilator : ∀ ⦃I J : Ideal R⦄, I ⊓ J = ⊥ →
    ∃ u ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), IsUnit u

theorem isUWRing_iff :
    IsUWRing R ↔ ∀ ⦃I J : Ideal R⦄, I ⊓ J = ⊥ →
      ∃ u ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), IsUnit u :=
  ⟨fun h ↦ h.exists_isUnit_add_annihilator, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A commutative ring $R$ is a *principally wedded ring* (*$PW$-ring*) if for all $a, b \in R$
with $a R \cap b R = 0$, $\mathrm{Ann}(a) + \mathrm{Ann}(b)$ contains a regular element. -/
class IsPWRing : Prop where
  /-- Existence of a regular element in $\mathrm{Ann}(a) + \mathrm{Ann}(b)$ for $aR \cap bR = 0$. -/
  exists_regular_add_elemAnnihilator : ∀ ⦃a b : R⦄, Ideal.span {a} ⊓ Ideal.span {b} = ⊥ →
    ∃ r ∈ elemAnnihilator R a ⊔ elemAnnihilator R b, r ∈ nonZeroDivisors R

theorem isPWRing_iff :
    IsPWRing R ↔ ∀ ⦃a b : R⦄, Ideal.span {a} ⊓ Ideal.span {b} = ⊥ →
      ∃ r ∈ elemAnnihilator R a ⊔ elemAnnihilator R b, r ∈ nonZeroDivisors R :=
  ⟨fun h ↦ h.exists_regular_add_elemAnnihilator, fun h ↦ ⟨h⟩⟩

variable (R) in
/-- A commutative ring $R$ is a *$UPW$-ring* if for all $a, b \in R$ with $a R \cap b R = 0$,
$\mathrm{Ann}(a) + \mathrm{Ann}(b)$ contains a unit. -/
class IsUPWRing : Prop where
  /-- Existence of a unit in $\mathrm{Ann}(a) + \mathrm{Ann}(b)$ when $aR \cap bR = 0$. -/
  exists_isUnit_add_elemAnnihilator : ∀ ⦃a b : R⦄, Ideal.span {a} ⊓ Ideal.span {b} = ⊥ →
    ∃ u ∈ elemAnnihilator R a ⊔ elemAnnihilator R b, IsUnit u

theorem isUPWRing_iff :
    IsUPWRing R ↔ ∀ ⦃a b : R⦄, Ideal.span {a} ⊓ Ideal.span {b} = ⊥ →
      ∃ u ∈ elemAnnihilator R a ⊔ elemAnnihilator R b, IsUnit u :=
  ⟨fun h ↦ h.exists_isUnit_add_elemAnnihilator, fun h ↦ ⟨h⟩⟩

/-- Relative to a family $\mathcal{D}$ of ideals of $R$, $R$ is a *$\mathcal{D}$-$W$-ring* if
for all $I, J \in \mathcal{D}$ with $I \cap J = 0$, $\mathrm{Ann}(I) + \mathrm{Ann}(J)$ contains a
regular element. -/
def IsIdealFamilyWRing (𝒟 : Set (Ideal R)) : Prop :=
  ∀ ⦃I J : Ideal R⦄, I ∈ 𝒟 → J ∈ 𝒟 → I ⊓ J = ⊥ →
    ∃ r ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), r ∈ nonZeroDivisors R

lemma isIdealFamilyWRing_def (𝒟 : Set (Ideal R)) :
    IsIdealFamilyWRing 𝒟 = (∀ ⦃I J : Ideal R⦄, I ∈ 𝒟 → J ∈ 𝒟 → I ⊓ J = ⊥ →
      ∃ r ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), r ∈ nonZeroDivisors R) := by
  rfl

/-- Relative to a family $\mathcal{D}$ of ideals of $R$, $R$ is a *$\mathcal{D}$-$UW$-ring* if
for all $I, J \in \mathcal{D}$ with $I \cap J = 0$, $\mathrm{Ann}(I) + \mathrm{Ann}(J)$ contains a
unit. -/
def IsIdealFamilyUWRing (𝒟 : Set (Ideal R)) : Prop :=
  ∀ ⦃I J : Ideal R⦄, I ∈ 𝒟 → J ∈ 𝒟 → I ⊓ J = ⊥ →
    ∃ u ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), IsUnit u

lemma isIdealFamilyUWRing_def (𝒟 : Set (Ideal R)) :
    IsIdealFamilyUWRing 𝒟 = (∀ ⦃I J : Ideal R⦄, I ∈ 𝒟 → J ∈ 𝒟 → I ⊓ J = ⊥ →
      ∃ u ∈ annihilator R (I : Set R) ⊔ annihilator R (J : Set R), IsUnit u) := by
  rfl

variable (R) in
/-- The smallest $z^\circ$-ideal $I_\circ$ of $R$ containing an ideal $I$. -/
def zZeroClosure (I : Ideal R) : Ideal R :=
  sInf {J : Ideal R | J.IsZZeroIdeal ∧ I ≤ J}

lemma zZeroClosure_def (I : Ideal R) :
    zZeroClosure R I = sInf {J : Ideal R | J.IsZZeroIdeal ∧ I ≤ J} := by
  rfl

theorem zZeroClosure_isZZeroIdeal (I : Ideal R) : (zZeroClosure R I).IsZZeroIdeal :=
  Ideal.IsZZeroIdeal.sInf fun _ hJ ↦ hJ.1

theorem le_zZeroClosure (I : Ideal R) : I ≤ zZeroClosure R I :=
  le_sInf fun _ hJ ↦ hJ.2

theorem zZeroClosure_le_of_isZZeroIdeal {I J : Ideal R} (hJ : J.IsZZeroIdeal) (hIJ : I ≤ J) :
    zZeroClosure R I ≤ J :=
  sInf_le ⟨hJ, hIJ⟩

variable (R) in
/-- A commutative ring $R$ satisfies the *strong annihilator condition* ($s.a.c.$) if for every
finitely generated ideal $I$ there exists $b \in I$ with $\mathrm{Ann}(I) = \mathrm{Ann}(b)$. -/
class HasStrongAnnihilatorCond : Prop where
  /-- Every finitely generated ideal has a single element with the same annihilator. -/
  exists_annihilator_eq : ∀ I : Ideal R, I.FG →
    ∃ b ∈ I, annihilator R (I : Set R) = elemAnnihilator R b

variable (R) in
/-- A commutative ring $R$ is a *$WSA$-ring* if for every pair of ideals $I, J$ with $I \cap J = 0$,
$(\mathrm{Ann}(I) + \mathrm{Ann}(J))_\circ = R$. -/
class IsWSARing : Prop where
  /-- $(\mathrm{Ann}(I) + \mathrm{Ann}(J))_\circ = \top$ whenever $I \cap J = 0$. -/
  zZeroClosure_add_annihilator_eq_top : ∀ ⦃I J : Ideal R⦄, I ⊓ J = ⊥ →
    zZeroClosure R (annihilator R (I : Set R) ⊔ annihilator R (J : Set R)) = ⊤

variable (R) in
/-- A commutative ring $R$ is an *Ikeda--Nakayama ring* (*$IN$-ring*) if
$\mathrm{Ann}(I \cap J) = \mathrm{Ann}(I) + \mathrm{Ann}(J)$ for every pair of ideals
$I, J$ of $R$. -/
class IsINRing : Prop where
  /-- Annihilator of an intersection of two ideals equals the sum of their annihilators. -/
  annihilator_inf : ∀ I J : Ideal R,
    annihilator R ((I ⊓ J : Ideal R) : Set R) =
      annihilator R (I : Set R) ⊔ annihilator R (J : Set R)

theorem isINRing_iff :
    IsINRing R ↔ ∀ I J : Ideal R,
      annihilator R ((I ⊓ J : Ideal R) : Set R) =
        annihilator R (I : Set R) ⊔ annihilator R (J : Set R) :=
  ⟨fun h ↦ h.annihilator_inf, fun h ↦ ⟨h⟩⟩

end RingDefs

/-! ### 4. Bounded Inversion, Bounded Subring $R^*$, and Co-Normal Lattices -/

section BoundedPartAndCoNormal

/-- A lattice-ordered commutative ring $R$ has *bounded inversion* if every element $a \ge 1$ is
invertible (`IsUnit a`). -/
class HasBoundedInversion (R : Type*) [CommRing R] [Lattice R] : Prop where
  /-- Every element `a ≥ 1` is a unit. -/
  isUnit_of_one_le : ∀ a : R, 1 ≤ a → IsUnit a

private lemma abs_mul_le_of_isFRing {A : Type*} [CommRing A] [Lattice A] [Ring.IsFRing A]
    (x y : A) : |x * y| ≤ |x| * |y| := by
  have hpos : x * y ≤ |x| * |y| := by
    have h0 : 0 ≤ x⁺ * y⁻ + x⁻ * y⁺ := add_nonneg
      (mul_nonneg (posPart_nonneg x) (negPart_nonneg y))
      (mul_nonneg (negPart_nonneg x) (posPart_nonneg y))
    calc x * y = (x⁺ - x⁻) * (y⁺ - y⁻) := by rw [posPart_sub_negPart, posPart_sub_negPart]
      _ = (x⁺ * y⁺ + x⁻ * y⁻) - (x⁺ * y⁻ + x⁻ * y⁺) := by ring
      _ ≤ x⁺ * y⁺ + x⁻ * y⁻ := sub_le_self _ h0
      _ ≤ (x⁺ * y⁺ + x⁻ * y⁻) + (x⁺ * y⁻ + x⁻ * y⁺) := le_add_of_nonneg_right h0
      _ = (x⁺ + x⁻) * (y⁺ + y⁻) := by ring
      _ = |x| * |y| := by rw [posPart_add_negPart, posPart_add_negPart]
  have hneg : -(x * y) ≤ |x| * |y| := by
    have h0 : 0 ≤ (-x)⁺ * y⁻ + (-x)⁻ * y⁺ := add_nonneg
      (mul_nonneg (posPart_nonneg (-x)) (negPart_nonneg y))
      (mul_nonneg (negPart_nonneg (-x)) (posPart_nonneg y))
    calc -(x * y) = ((-x)⁺ - (-x)⁻) * (y⁺ - y⁻) := by
          rw [← neg_mul, posPart_sub_negPart, posPart_sub_negPart]
      _ = ((-x)⁺ * y⁺ + (-x)⁻ * y⁻) - ((-x)⁺ * y⁻ + (-x)⁻ * y⁺) := by ring
      _ ≤ (-x)⁺ * y⁺ + (-x)⁻ * y⁻ := sub_le_self _ h0
      _ ≤ ((-x)⁺ * y⁺ + (-x)⁻ * y⁻) + ((-x)⁺ * y⁻ + (-x)⁻ * y⁺) := le_add_of_nonneg_right h0
      _ = ((-x)⁺ + (-x)⁻) * (y⁺ + y⁻) := by ring
      _ = |-x| * |y| := by rw [posPart_add_negPart, posPart_add_negPart]
      _ = |x| * |y| := by rw [abs_neg]
  exact sup_le hpos hneg

/-- The bounded subring $R^* = \{a \in R \mid \exists n : \mathbb{N},\; |a| \le n \cdot 1\}$ of a
commutative $f$-ring $R$. -/
def boundedPart (R : Type*) [CommRing R] [Lattice R] [Ring.IsFRing R] : Subring R where
  carrier := {a : R | ∃ n : ℕ, |a| ≤ (n : R)}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n * m, ?_⟩
    rw [Nat.cast_mul]
    calc |a * b| ≤ |a| * |b| := abs_mul_le_of_isFRing a b
      _ ≤ |a| * (m : R) := mul_le_mul_of_nonneg_left hm (abs_nonneg a)
      _ ≤ (n : R) * (m : R) := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m)
  one_mem' := ⟨1, by rw [Nat.cast_one, abs_of_nonneg zero_le_one]⟩
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    push_cast
    exact (abs_add_le a b).trans (add_le_add hn hm)
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨n, hn⟩
    exact ⟨n, by simpa [abs_neg] using hn⟩

@[simp, grind =]
theorem mem_boundedPart_iff {R : Type*} [CommRing R] [Lattice R] [Ring.IsFRing R] {a : R} :
    a ∈ boundedPart R ↔ ∃ n : ℕ, |a| ≤ (n : R) := by
  exact Iff.rfl

/-- A bounded distributive lattice $L$ is *co-normal* if whenever $a \wedge b = \bot$, there exist
$x, y \in L$ such that $x \vee y = \top$, $x \wedge a = \bot$, and $y \wedge b = \bot$. -/
class IsCoNormalLattice (L : Type*) [DistribLattice L] [BoundedOrder L] : Prop where
  /-- Disjoint elements admit complementary-join separating elements. -/
  exists_disjoint_sup_eq_top : ∀ ⦃a b : L⦄, a ⊓ b = ⊥ →
    ∃ x y : L, x ⊔ y = ⊤ ∧ x ⊓ a = ⊥ ∧ y ⊓ b = ⊥

theorem isCoNormalLattice_iff {L : Type*} [DistribLattice L] [BoundedOrder L] :
    IsCoNormalLattice L ↔ ∀ ⦃a b : L⦄, a ⊓ b = ⊥ →
      ∃ x y : L, x ⊔ y = ⊤ ∧ x ⊓ a = ⊥ ∧ y ⊓ b = ⊥ :=
  ⟨fun h ↦ h.exists_disjoint_sup_eq_top, fun h ↦ ⟨h⟩⟩

/-- The set $BZ(R) = \{M_a \mid a \in R\}$ of basic maximal-ideal intersections of $R$, ordered
by ideal inclusion. -/
@[expose] def BZIdeal (R : Type*) [CommRing R] : Type _ :=
  {I : Ideal R // ∃ a : R, I = Ideal.maximalIdealInter a}

/-- The set $BZ^\circ(R) = \{P_a \mid a \in R\}$ of basic minimal-prime intersections of $R$,
ordered by ideal inclusion. -/
@[expose] def BZZZeroIdeal (R : Type*) [CommRing R] : Type _ :=
  {I : Ideal R // ∃ a : R, I = Ideal.minimalPrimeInter a}

end BoundedPartAndCoNormal

end Papers.arxiv_2509_07830
