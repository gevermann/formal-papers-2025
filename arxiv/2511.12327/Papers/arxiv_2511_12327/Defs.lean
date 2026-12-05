module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Szeptycki, Hongwei Wen, "Normality in
   the square of the Sorgenfrey line", arXiv:2511.12327, https://arxiv.org/abs/2511.12327v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Order.SorgenfreyLine
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.Topology.Separation.SeparatedNhds

import PaperLib.Topology.Order.SorgenfreyPlane

/-!
# Core Carriers and Topological Definitions for the Sorgenfrey Square

This module develops the topological carriers and covering/graph definitions needed to study
normality and pseudonormality in squares of subspaces of the Sorgenfrey line, proved under
standard Lean axioms:

- `SorgenfreySubspace` and `SorgenfreySquare`: for any $X \subseteq \mathbb{R}$, the subspace
  $X[\leq]$ carrying the lower-limit topology induced from `TopologicalSpace.SorgenfreyLine`, its
  hereditary Lindelöfness, separation and countability instances, Euclidean-open pullback
  (`isOpen_sorgenfreySubspace_of_isOpen_euclidean`), and its product square $(X[\leq])^2$ with
  countable-slice Lindelöfness.
- `HasCoveringProperty`, `sorgenfreyBasicNhds`, `sorgenfreySquareBasicNhds`, `realGraph`, and
  `sorgenfreyGraph`: separating countable open covers (and shoelace equivalence with
  `SeparatedNhds`), clopen rectangular basic Sorgenfrey neighborhoods $U(z, r)$, Lindelöf covering
  against closed sets, and closedness and discreteness of graphs of strictly decreasing maps in
  $(X[\leq])^2$.

## Main declarations

- `Papers.arxiv_2511_12327.SorgenfreySubspace`,
  `Papers.arxiv_2511_12327.isOpen_sorgenfreySubspace_of_isOpen_euclidean`,
  `Papers.arxiv_2511_12327.isLindelof_sorgenfreyLine`,
  `Papers.arxiv_2511_12327.instHereditarilyLindelofSpaceSorgenfreySubspace`,
  `Papers.arxiv_2511_12327.SorgenfreySquare`,
  `Papers.arxiv_2511_12327.isLindelof_fst_mem_of_countable`,
  `Papers.arxiv_2511_12327.isLindelof_snd_mem_of_countable`
- `Papers.arxiv_2511_12327.HasCoveringProperty`,
  `Papers.arxiv_2511_12327.separatedNhds_iff_hasCoveringProperty`,
  `Papers.arxiv_2511_12327.sorgenfreyBasicNhds`,
  `Papers.arxiv_2511_12327.sorgenfreySquareBasicNhds`,
  `Papers.arxiv_2511_12327.IsLindelof.hasCoveringProperty_sorgenfreySquare`,
  `Papers.arxiv_2511_12327.Set.Countable.hasCoveringProperty_sorgenfreySquare`,
  `Papers.arxiv_2511_12327.realGraph`, `Papers.arxiv_2511_12327.sorgenfreyGraph`,
  `Papers.arxiv_2511_12327.isClosed_sorgenfreyGraph_of_strictAnti`,
  `Papers.arxiv_2511_12327.isDiscrete_sorgenfreyGraph_of_strictAnti`,
  `Papers.arxiv_2511_12327.isClosed_of_subset_sorgenfreyGraph_of_strictAnti`

## Source correspondence

- Section 1 (`main.tex`, lines 249–280): $X[\leq]$ and
  $(X[\leq])^2$ (`main.tex:249`, `SorgenfreySubspace`, `SorgenfreySquare`), covering property
  (`main.tex:265-267`, `HasCoveringProperty`), basic Sorgenfrey neighborhoods (`main.tex:268-270`,
  `sorgenfreyBasicNhds`, `sorgenfreySquareBasicNhds`), Sorgenfrey fineness over the Euclidean
  topology (`main.tex:275`, `isOpen_sorgenfreySubspace_of_isOpen_euclidean`), and graphs in
  $\mathbb{R}^2$ and $(X[\leq])^2$ (`main.tex:277-279`, `realGraph`, `sorgenfreyGraph`).
- Section 3 (`main.tex`, line 625): Lindelöf covering property
  (`IsLindelof.hasCoveringProperty_sorgenfreySquare`,
  `Set.Countable.hasCoveringProperty_sorgenfreySquare`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_12327

open Filter Set Topology

/-! ### Sorgenfrey Subspace $X[\leq]$ and Hereditary Lindelöfness -/

/-- For a subset $X \subseteq \mathbb{R}$, `SorgenfreySubspace X` (denoted $X[\leq]$) is the type
of points of `TopologicalSpace.SorgenfreyLine` whose real coordinate lies in $X$, equipped with the
subspace topology induced from `TopologicalSpace.SorgenfreyLine`. -/
@[ext]
structure SorgenfreySubspace (X : Set ℝ) where
  /-- The underlying point in `TopologicalSpace.SorgenfreyLine`. -/
  point : TopologicalSpace.SorgenfreyLine
  /-- Proof that the underlying real coordinate belongs to $X$. -/
  mem : point.toReal ∈ X

namespace SorgenfreySubspace

/-- Construct a point of `SorgenfreySubspace X` from $x \in \mathbb{R}$ and $x \in X$. -/
def mkOfMem {X : Set ℝ} (x : ℝ) (hx : x ∈ X) : SorgenfreySubspace X :=
  ⟨TopologicalSpace.SorgenfreyLine.ofReal x, hx⟩

/-- Underlying real coordinate of a point in `SorgenfreySubspace X`. -/
def valReal {X : Set ℝ} (p : SorgenfreySubspace X) : ℝ := p.point.toReal

/-- Canonical forgetful map from `SorgenfreySubspace X` to the Euclidean subspace $X$. -/
def toEuclideanSubspace {X : Set ℝ} (p : SorgenfreySubspace X) : X := ⟨p.point.toReal, p.mem⟩

@[simp] lemma point_mkOfMem {X : Set ℝ} (x : ℝ) (hx : x ∈ X) :
    (mkOfMem x hx).point = TopologicalSpace.SorgenfreyLine.ofReal x := rfl

lemma valReal_def {X : Set ℝ} (p : SorgenfreySubspace X) : p.valReal = p.point.toReal := rfl

@[simp] lemma valReal_mkOfMem {X : Set ℝ} (x : ℝ) (hx : x ∈ X) : (mkOfMem x hx).valReal = x := rfl

@[simp] lemma valReal_mem {X : Set ℝ} (p : SorgenfreySubspace X) : p.valReal ∈ X := p.mem

@[simp] lemma mkOfMem_valReal {X : Set ℝ} (p : SorgenfreySubspace X) :
    mkOfMem p.valReal p.valReal_mem = p := by ext; rfl

@[simp] lemma coe_toEuclideanSubspace {X : Set ℝ} (p : SorgenfreySubspace X) :
    (p.toEuclideanSubspace : ℝ) = p.valReal := rfl

@[simp] lemma toEuclideanSubspace_mkOfMem {X : Set ℝ} (x : ℝ) (hx : x ∈ X) :
    (mkOfMem x hx).toEuclideanSubspace = ⟨x, hx⟩ := rfl

/-- `SorgenfreySubspace.point` is injective. -/
lemma point_injective {X : Set ℝ} :
    Function.Injective (SorgenfreySubspace.point :
      SorgenfreySubspace X → TopologicalSpace.SorgenfreyLine) :=
  fun _ _ h ↦ SorgenfreySubspace.ext h

/-- `SorgenfreySubspace.valReal` is injective. -/
lemma valReal_injective {X : Set ℝ} : Function.Injective (valReal : SorgenfreySubspace X → ℝ) :=
  fun _ _ h ↦ SorgenfreySubspace.ext (TopologicalSpace.SorgenfreyLine.ext h)

/-- `SorgenfreySubspace.toEuclideanSubspace` is injective. -/
lemma toEuclideanSubspace_injective {X : Set ℝ} :
    Function.Injective (toEuclideanSubspace : SorgenfreySubspace X → X) :=
  fun _ _ h ↦ valReal_injective (congrArg Subtype.val h)

@[simp] lemma mkOfMem_inj {X : Set ℝ} {x y : ℝ} {hx : x ∈ X} {hy : y ∈ X} :
    mkOfMem x hx = mkOfMem y hy ↔ x = y :=
  ⟨fun h ↦ by simpa using congrArg valReal h, fun h ↦ by subst h; rfl⟩

/-- The lower-limit subspace topology on `SorgenfreySubspace X`, induced from
`TopologicalSpace.SorgenfreyLine` via `SorgenfreySubspace.point`. -/
instance instTopologicalSpace (X : Set ℝ) : TopologicalSpace (SorgenfreySubspace X) :=
  TopologicalSpace.induced SorgenfreySubspace.point inferInstance

/-- `SorgenfreySubspace.point` is a topological inducing map into `SorgenfreyLine`. -/
theorem isInducing_point {X : Set ℝ} :
    Topology.IsInducing (SorgenfreySubspace.point :
      SorgenfreySubspace X → TopologicalSpace.SorgenfreyLine) := ⟨rfl⟩

/-- `SorgenfreySubspace.point` is a topological embedding into `SorgenfreyLine`. -/
theorem isEmbedding_point {X : Set ℝ} :
    Topology.IsEmbedding (SorgenfreySubspace.point :
      SorgenfreySubspace X → TopologicalSpace.SorgenfreyLine) :=
  ⟨isInducing_point, point_injective⟩

/-- Canonical homeomorphism between `SorgenfreySubspace X` and the subspace
`TopologicalSpace.SorgenfreyLine.ofReal '' X` of `TopologicalSpace.SorgenfreyLine`. -/
def homeomorphImage (X : Set ℝ) :
    SorgenfreySubspace X ≃ₜ (TopologicalSpace.SorgenfreyLine.ofReal '' X) where
  toFun p := ⟨p.point, ⟨p.point.toReal, p.mem, TopologicalSpace.SorgenfreyLine.ofReal_toReal _⟩⟩
  invFun q := ⟨q.1, by rcases q.2 with ⟨x, hxX, hxeq⟩; rw [← hxeq]; simpa using hxX⟩
  left_inv p := by ext; rfl
  right_inv q := by ext; rfl
  continuous_toFun := by exact isInducing_point.continuous.subtype_mk _
  continuous_invFun := by exact isInducing_point.continuous_iff.mpr continuous_subtype_val

@[simp] lemma coe_homeomorphImage (X : Set ℝ) (p : SorgenfreySubspace X) :
    ((homeomorphImage X p : TopologicalSpace.SorgenfreyLine.ofReal '' X) :
      TopologicalSpace.SorgenfreyLine) = p.point := rfl

@[simp] lemma point_homeomorphImage_symm (X : Set ℝ)
    (q : TopologicalSpace.SorgenfreyLine.ofReal '' X) :
    ((homeomorphImage X).symm q).point = (q : TopologicalSpace.SorgenfreyLine) := rfl

/-- Linear order on `SorgenfreySubspace X` induced from $\mathbb{R}$ via `valReal`. -/
noncomputable instance instLinearOrder (X : Set ℝ) : LinearOrder (SorgenfreySubspace X) where
  le p q := p.valReal ≤ q.valReal
  lt p q := p.valReal < q.valReal
  le_refl p := le_refl p.valReal
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ hpq hqp := valReal_injective (le_antisymm hpq hqp)
  le_total p q := le_total p.valReal q.valReal
  toDecidableLE p q := Classical.dec (p.valReal ≤ q.valReal)

@[simp] lemma valReal_le_valReal {X : Set ℝ} {p q : SorgenfreySubspace X} :
    p.valReal ≤ q.valReal ↔ p ≤ q := Iff.rfl

@[simp] lemma valReal_lt_valReal {X : Set ℝ} {p q : SorgenfreySubspace X} :
    p.valReal < q.valReal ↔ p < q := Iff.rfl

@[simp] lemma point_le_point {X : Set ℝ} {p q : SorgenfreySubspace X} :
    p.point ≤ q.point ↔ p ≤ q := Iff.rfl

@[simp] lemma point_lt_point {X : Set ℝ} {p q : SorgenfreySubspace X} :
    p.point < q.point ↔ p < q := Iff.rfl

@[simp] lemma mkOfMem_le_mkOfMem {X : Set ℝ} {x y : ℝ} {hx : x ∈ X} {hy : y ∈ X} :
    mkOfMem x hx ≤ mkOfMem y hy ↔ x ≤ y := Iff.rfl

@[simp] lemma mkOfMem_lt_mkOfMem {X : Set ℝ} {x y : ℝ} {hx : x ∈ X} {hy : y ∈ X} :
    mkOfMem x hx < mkOfMem y hy ↔ x < y := Iff.rfl

/-- `valReal : SorgenfreySubspace X → ℝ` is continuous into Euclidean $\mathbb{R}$. -/
theorem continuous_valReal {X : Set ℝ} : Continuous (valReal : SorgenfreySubspace X → ℝ) :=
  TopologicalSpace.SorgenfreyLine.continuous_toReal.comp isInducing_point.continuous

/-- `toEuclideanSubspace : SorgenfreySubspace X → X` is continuous into Euclidean $X$. -/
theorem continuous_toEuclideanSubspace {X : Set ℝ} :
    Continuous (toEuclideanSubspace : SorgenfreySubspace X → X) :=
  continuous_valReal.subtype_mk _

/-- `SorgenfreySubspace X` is Hausdorff (`T2Space`). -/
instance instT2Space (X : Set ℝ) : T2Space (SorgenfreySubspace X) := isEmbedding_point.t2Space

/-- `SorgenfreySubspace X` is a $T_1$-space. -/
instance instT1Space (X : Set ℝ) : T1Space (SorgenfreySubspace X) := inferInstance

/-- `SorgenfreySubspace X` is regular. -/
instance instRegularSpace (X : Set ℝ) : RegularSpace (SorgenfreySubspace X) :=
  isEmbedding_point.regularSpace

/-- `SorgenfreySubspace X` is zero-dimensional, inheriting a clopen neighborhood basis from
`TopologicalSpace.SorgenfreyLine`. -/
instance instZeroDimensionalSpace (X : Set ℝ) : ZeroDimensionalSpace (SorgenfreySubspace X) := by
  refine ZeroDimensionalSpace.of_hasBasis fun p ↦
    ⟨TopologicalSpace.SorgenfreyLine, fun b ↦ p.point < b,
      fun b ↦ SorgenfreySubspace.point ⁻¹' Set.Ico p.point b,
      fun b _ ↦ (TopologicalSpace.SorgenfreyLine.isClopen_Ico p.point b).preimage
        isInducing_point.continuous, ?_⟩
  rw [isInducing_point.nhds_eq_comap]
  exact (TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico p.point).comap _

/-- `SorgenfreySubspace X` is first-countable. -/
instance instFirstCountableTopology (X : Set ℝ) :
    FirstCountableTopology (SorgenfreySubspace X) where
  nhds_generated_countable p := by
    rw [isInducing_point.nhds_eq_comap]
    exact ((TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico_nat p.point).comap _
      ).isCountablyGenerated

end SorgenfreySubspace

export SorgenfreySubspace (mkOfMem valReal toEuclideanSubspace isInducing_point isEmbedding_point
  homeomorphImage continuous_valReal continuous_toEuclideanSubspace)

/-- Every Euclidean-open subset $U \subseteq X$ pulls back along `toEuclideanSubspace` to an open
subset of `SorgenfreySubspace X`. -/
theorem isOpen_sorgenfreySubspace_of_isOpen_euclidean {X : Set ℝ} {U : Set X} (hU : IsOpen U) :
    IsOpen (toEuclideanSubspace ⁻¹' U) :=
  hU.preimage continuous_toEuclideanSubspace

/-- Every subset $S$ of `TopologicalSpace.SorgenfreyLine` is Lindelöf (the Sorgenfrey line is
hereditarily Lindelöf, recalled from `PaperLib.Topology.Order.SorgenfreyPlane`). -/
theorem isLindelof_sorgenfreyLine (S : Set TopologicalSpace.SorgenfreyLine) : IsLindelof S :=
  HereditarilyLindelofSpace.isLindelof S

/-- Every subspace $X[\leq]$ (`SorgenfreySubspace X`) of the Sorgenfrey line is hereditarily
Lindelöf. -/
instance instHereditarilyLindelofSpaceSorgenfreySubspace (X : Set ℝ) :
    HereditarilyLindelofSpace (SorgenfreySubspace X) where
  isHereditarilyLindelof_univ s _ :=
    isInducing_point.isLindelof_iff.mpr (isLindelof_sorgenfreyLine (SorgenfreySubspace.point '' s))

/-! ### The Sorgenfrey Square $(X[\leq])^2$ and Countable Slices -/

/-- The square $(X[\leq])^2$ of `SorgenfreySubspace X`, equipped with the product topology. -/
abbrev SorgenfreySquare (X : Set ℝ) : Type := SorgenfreySubspace X × SorgenfreySubspace X

namespace SorgenfreySquare

/-- Canonical forgetful bijection from `SorgenfreySquare X` to the Euclidean square $X \times X$. -/
def toEuclideanSquare (X : Set ℝ) (z : SorgenfreySquare X) : X × X :=
  (z.1.toEuclideanSubspace, z.2.toEuclideanSubspace)

/-- Coordinate pair in $\mathbb{R} \times \mathbb{R}$ of a point in `SorgenfreySquare X`. -/
def valRealPair {X : Set ℝ} (z : SorgenfreySquare X) : ℝ × ℝ := (z.1.valReal, z.2.valReal)

@[simp] lemma fst_toEuclideanSquare (X : Set ℝ) (z : SorgenfreySquare X) :
    (toEuclideanSquare X z).1 = z.1.toEuclideanSubspace := rfl

@[simp] lemma snd_toEuclideanSquare (X : Set ℝ) (z : SorgenfreySquare X) :
    (toEuclideanSquare X z).2 = z.2.toEuclideanSubspace := rfl

@[simp] lemma fst_valRealPair {X : Set ℝ} (z : SorgenfreySquare X) :
    (valRealPair z).1 = z.1.valReal := rfl

@[simp] lemma snd_valRealPair {X : Set ℝ} (z : SorgenfreySquare X) :
    (valRealPair z).2 = z.2.valReal := rfl

@[simp] lemma valRealPair_mk {X : Set ℝ} (p q : SorgenfreySubspace X) :
    valRealPair (p, q) = (p.valReal, q.valReal) := rfl

/-- `toEuclideanSquare X` is continuous into Euclidean $X \times X$. -/
theorem continuous_toEuclideanSquare {X : Set ℝ} : Continuous (toEuclideanSquare X) :=
  continuous_toEuclideanSubspace.prodMap continuous_toEuclideanSubspace

/-- `valRealPair : SorgenfreySquare X → ℝ × ℝ` is continuous into Euclidean $\mathbb{R}^2$. -/
theorem continuous_valRealPair {X : Set ℝ} :
    Continuous (valRealPair : SorgenfreySquare X → ℝ × ℝ) :=
  continuous_valReal.prodMap continuous_valReal

/-- `toEuclideanSquare X` is injective. -/
theorem toEuclideanSquare_injective {X : Set ℝ} : Function.Injective (toEuclideanSquare X) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  exact Prod.ext (SorgenfreySubspace.toEuclideanSubspace_injective (congrArg Prod.fst h))
    (SorgenfreySubspace.toEuclideanSubspace_injective (congrArg Prod.snd h))

/-- `valRealPair` is injective. -/
theorem valRealPair_injective {X : Set ℝ} :
    Function.Injective (valRealPair : SorgenfreySquare X → ℝ × ℝ) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  exact Prod.ext (SorgenfreySubspace.valReal_injective (congrArg Prod.fst h))
    (SorgenfreySubspace.valReal_injective (congrArg Prod.snd h))

end SorgenfreySquare

export SorgenfreySquare (toEuclideanSquare valRealPair continuous_toEuclideanSquare
  continuous_valRealPair toEuclideanSquare_injective valRealPair_injective)

private lemma countable_preimage_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {C : Set β} (hC : C.Countable) : (f ⁻¹' C).Countable := by
  have : Countable C := hC.to_subtype
  let g : (f ⁻¹' C) → C := fun x ↦ ⟨f x.1, x.2⟩
  have hg : Function.Injective g := fun x y h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  have : Countable (f ⁻¹' C) := hg.countable
  exact Set.to_countable _

/-- Any subset $S$ of `SorgenfreySquare X` whose first real coordinates lie in a countable set
$C \subseteq \mathbb{R}$ is Lindelöf. -/
theorem isLindelof_fst_mem_of_countable {X : Set ℝ} {S : Set (SorgenfreySquare X)} {C : Set ℝ}
    (hC : C.Countable) (hS : ∀ z ∈ S, z.1.valReal ∈ C) : IsLindelof S := by
  let C' : Set (SorgenfreySubspace X) := SorgenfreySubspace.valReal ⁻¹' C
  have hC' : C'.Countable :=
    countable_preimage_of_injective SorgenfreySubspace.valReal_injective hC
  have hcov : S = ⋃ x ∈ C', (S ∩ {z | z.1 = x}) := by
    ext z
    simp only [C', Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨z.1, hS z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
  rw [hcov, Set.biUnion_eq_iUnion]
  have : Countable C' := hC'.to_subtype
  refine isLindelof_iUnion fun x ↦ ?_
  have himg : S ∩ {z | z.1 = (x : SorgenfreySubspace X)} =
      (fun y : SorgenfreySubspace X ↦ ((x : SorgenfreySubspace X), y)) ''
        (Prod.snd '' (S ∩ {z | z.1 = (x : SorgenfreySubspace X)})) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨huv, rfl⟩
      exact ⟨v, ⟨(_, v), ⟨huv, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨⟨u', v'⟩, ⟨hu'S, rfl⟩, rfl⟩, hmk⟩
      cases hmk
      exact ⟨hu'S, rfl⟩
  rw [himg]
  exact (HereditarilyLindelofSpace.isLindelof _).image (continuous_const.prodMk continuous_id)

/-- Any subset $S$ of `SorgenfreySquare X` whose second real coordinates lie in a countable set
$C \subseteq \mathbb{R}$ is Lindelöf. -/
theorem isLindelof_snd_mem_of_countable {X : Set ℝ} {S : Set (SorgenfreySquare X)} {C : Set ℝ}
    (hC : C.Countable) (hS : ∀ z ∈ S, z.2.valReal ∈ C) : IsLindelof S := by
  have himg : S = Prod.swap '' (Prod.swap ⁻¹' S) := by
    ext ⟨u, v⟩
    exact ⟨fun h ↦ ⟨(v, u), h, rfl⟩, fun ⟨⟨a, b⟩, hab, heq⟩ ↦ by cases heq; exact hab⟩
  rw [himg]
  exact (isLindelof_fst_mem_of_countable hC fun z hz ↦ hS (Prod.swap z) hz).image continuous_swap

/-! ### Covering Property, Basic Sorgenfrey Neighborhoods, and Graphs -/

/-- A subset $A$ of a topological space $Y$ has the **covering property with respect to $B$** if
there exists a sequence of open sets $(U_n)_{n \in \mathbb{N}}$ covering $A$ such that
$\overline{U_n} \cap B = \emptyset$ for every $n$. -/
def HasCoveringProperty {Y : Type*} [TopologicalSpace Y] (A B : Set Y) : Prop :=
  ∃ U : ℕ → Set Y, A ⊆ ⋃ n, U n ∧ ∀ n, IsOpen (U n) ∧ closure (U n) ∩ B = ∅

lemma hasCoveringProperty_def {Y : Type*} [TopologicalSpace Y] (A B : Set Y) :
    HasCoveringProperty A B =
      (∃ U : ℕ → Set Y, A ⊆ ⋃ n, U n ∧ ∀ n, IsOpen (U n) ∧ closure (U n) ∩ B = ∅) := rfl

@[simp, grind =] lemma hasCoveringProperty_iff {Y : Type*} [TopologicalSpace Y] {A B : Set Y} :
    HasCoveringProperty A B ↔
      ∃ U : ℕ → Set Y, A ⊆ ⋃ n, U n ∧ ∀ n, IsOpen (U n) ∧ closure (U n) ∩ B = ∅ := Iff.rfl

/-- `HasCoveringProperty A B` is equivalent to Mathlib's `HasSeparatingCover A B`. -/
theorem hasCoveringProperty_iff_hasSeparatingCover {Y : Type*} [TopologicalSpace Y]
    {A B : Set Y} : HasCoveringProperty A B ↔ HasSeparatingCover A B := by
  simp only [hasCoveringProperty_iff, HasSeparatingCover, Set.disjoint_iff_inter_eq_empty]

/-- `HasCoveringProperty` is downward monotone in both arguments. -/
theorem HasCoveringProperty.mono {Y : Type*} [TopologicalSpace Y] {A₁ A₂ B₁ B₂ : Set Y}
    (h : HasCoveringProperty A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    HasCoveringProperty A₁ B₁ := by
  rw [hasCoveringProperty_iff_hasSeparatingCover] at h ⊢
  exact h.mono hA hB

/-- The empty set has the covering property with respect to every set. -/
theorem hasCoveringProperty_empty_left {Y : Type*} [TopologicalSpace Y] (B : Set Y) :
    HasCoveringProperty ∅ B :=
  hasCoveringProperty_iff_hasSeparatingCover.mpr (Set.hasSeparatingCover_empty_left B)

/-- Every set has the covering property with respect to the empty set. -/
theorem hasCoveringProperty_empty_right {Y : Type*} [TopologicalSpace Y] (A : Set Y) :
    HasCoveringProperty A ∅ :=
  hasCoveringProperty_iff_hasSeparatingCover.mpr (Set.hasSeparatingCover_empty_right A)

/-- Binary union stability in the first argument of `HasCoveringProperty`. -/
theorem HasCoveringProperty.union {Y : Type*} [TopologicalSpace Y] {A₁ A₂ B : Set Y}
    (h₁ : HasCoveringProperty A₁ B) (h₂ : HasCoveringProperty A₂ B) :
    HasCoveringProperty (A₁ ∪ A₂) B := by
  rcases h₁ with ⟨U₁, hcov₁, hU₁⟩
  rcases h₂ with ⟨U₂, hcov₂, hU₂⟩
  refine ⟨fun n ↦ if n % 2 = 0 then U₁ (n / 2) else U₂ (n / 2), ?_, fun n ↦ ?_⟩
  · rintro x (hx₁ | hx₂)
    · rcases Set.mem_iUnion.mp (hcov₁ hx₁) with ⟨k, hxk⟩
      exact Set.mem_iUnion.mpr ⟨2 * k, by simp [hxk]⟩
    · rcases Set.mem_iUnion.mp (hcov₂ hx₂) with ⟨k, hxk⟩
      refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [hmod, hdiv, hxk]
  · dsimp only
    split_ifs
    · exact hU₁ (n / 2)
    · exact hU₂ (n / 2)

/-- Countable $\mathbb{N}$-indexed union stability in the first argument of
`HasCoveringProperty`. -/
theorem HasCoveringProperty.iUnion_nat {Y : Type*} [TopologicalSpace Y] {A : ℕ → Set Y}
    {B : Set Y} (h : ∀ k, HasCoveringProperty (A k) B) :
    HasCoveringProperty (⋃ k, A k) B := by
  choose U hcov hU using h
  refine ⟨fun n ↦ U (Nat.unpair n).1 (Nat.unpair n).2, ?_, fun n ↦ hU _ _⟩
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨k, hxk⟩
  rcases Set.mem_iUnion.mp (hcov k hxk) with ⟨m, hxm⟩
  exact Set.mem_iUnion.mpr ⟨Nat.pair k m, by simpa [Nat.unpair_pair] using hxm⟩

/-- Countable bounded union stability in the first argument of `HasCoveringProperty`. -/
theorem HasCoveringProperty.biUnion_countable {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    {I : Set ι} (hI : I.Countable) {A : ι → Set Y} {B : Set Y}
    (h : ∀ i ∈ I, HasCoveringProperty (A i) B) :
    HasCoveringProperty (⋃ i ∈ I, A i) B := by
  rcases I.eq_empty_or_nonempty with rfl | hIne
  · simpa using hasCoveringProperty_empty_left B
  · obtain ⟨g, rfl⟩ := hI.exists_eq_range hIne
    rw [Set.biUnion_range]
    exact HasCoveringProperty.iUnion_nat fun n ↦ h (g n) ⟨n, rfl⟩

/-- Countable indexed union stability in the first argument of `HasCoveringProperty`. -/
theorem HasCoveringProperty.iUnion_countable {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    [Countable ι] {A : ι → Set Y} {B : Set Y} (h : ∀ i, HasCoveringProperty (A i) B) :
    HasCoveringProperty (⋃ i, A i) B := by
  simpa using HasCoveringProperty.biUnion_countable Set.countable_univ (fun i _ ↦ h i)

/-- **Shoelace equivalence**: two subsets $A, B$ of a topological space $Y$ have separated
neighborhoods (`SeparatedNhds A B`) if and only if each has the covering property with respect to
the other. -/
theorem separatedNhds_iff_hasCoveringProperty {Y : Type*} [TopologicalSpace Y] {A B : Set Y} :
    SeparatedNhds A B ↔ HasCoveringProperty A B ∧ HasCoveringProperty B A := by
  rw [← hasSeparatingCovers_iff_separatedNhds, hasCoveringProperty_iff_hasSeparatingCover,
    hasCoveringProperty_iff_hasSeparatingCover]

/-- The basic Sorgenfrey rectangle $U(z, r) = [z_1, z_1 + r) \times [z_2, z_2 + r)$ in
$\mathbb{R} \times \mathbb{R}$. -/
def sorgenfreyBasicNhds (z : ℝ × ℝ) (r : ℝ) : Set (ℝ × ℝ) :=
  Set.Ico z.1 (z.1 + r) ×ˢ Set.Ico z.2 (z.2 + r)

lemma sorgenfreyBasicNhds_def (z : ℝ × ℝ) (r : ℝ) :
    sorgenfreyBasicNhds z r = Set.Ico z.1 (z.1 + r) ×ˢ Set.Ico z.2 (z.2 + r) := rfl

@[simp, grind =] lemma mem_sorgenfreyBasicNhds_iff {z p : ℝ × ℝ} {r : ℝ} :
    p ∈ sorgenfreyBasicNhds z r ↔
      (z.1 ≤ p.1 ∧ p.1 < z.1 + r) ∧ (z.2 ≤ p.2 ∧ p.2 < z.2 + r) := Iff.rfl

/-- The basic Sorgenfrey neighborhood $U(z, r) \cap X^2$ inside `SorgenfreySquare X`. -/
def sorgenfreySquareBasicNhds (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) : Set (SorgenfreySquare X) :=
  {w | w.valRealPair ∈ sorgenfreyBasicNhds z r}

lemma sorgenfreySquareBasicNhds_def (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    sorgenfreySquareBasicNhds X z r = {w | w.valRealPair ∈ sorgenfreyBasicNhds z r} := rfl

@[simp, grind =] lemma mem_sorgenfreySquareBasicNhds_iff {X : Set ℝ} {z : ℝ × ℝ} {r : ℝ}
    {w : SorgenfreySquare X} :
    w ∈ sorgenfreySquareBasicNhds X z r ↔
      (z.1 ≤ w.1.valReal ∧ w.1.valReal < z.1 + r) ∧
        (z.2 ≤ w.2.valReal ∧ w.2.valReal < z.2 + r) := Iff.rfl

private lemma sorgenfreySquareBasicNhds_eq_prod (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    sorgenfreySquareBasicNhds X z r =
      (SorgenfreySubspace.point ⁻¹'
        Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal z.1)
          (TopologicalSpace.SorgenfreyLine.ofReal (z.1 + r))) ×ˢ
      (SorgenfreySubspace.point ⁻¹'
        Set.Ico (TopologicalSpace.SorgenfreyLine.ofReal z.2)
          (TopologicalSpace.SorgenfreyLine.ofReal (z.2 + r))) := by
  ext ⟨p, q⟩
  simp [← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
    ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal, SorgenfreySubspace.valReal_def]

/-- Every basic Sorgenfrey neighborhood `sorgenfreySquareBasicNhds X z r` is open in
`SorgenfreySquare X`. -/
theorem isOpen_sorgenfreySquareBasicNhds (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    IsOpen (sorgenfreySquareBasicNhds X z r) := by
  rw [sorgenfreySquareBasicNhds_eq_prod]
  exact ((TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).preimage
    isInducing_point.continuous).prod
    ((TopologicalSpace.SorgenfreyLine.isOpen_Ico _ _).preimage isInducing_point.continuous)

/-- Every basic Sorgenfrey neighborhood `sorgenfreySquareBasicNhds X z r` is closed in
`SorgenfreySquare X`. -/
theorem isClosed_sorgenfreySquareBasicNhds (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    IsClosed (sorgenfreySquareBasicNhds X z r) := by
  rw [sorgenfreySquareBasicNhds_eq_prod]
  exact ((TopologicalSpace.SorgenfreyLine.isClosed_Ico _ _).preimage
    isInducing_point.continuous).prod
    ((TopologicalSpace.SorgenfreyLine.isClosed_Ico _ _).preimage isInducing_point.continuous)

/-- Every basic Sorgenfrey neighborhood `sorgenfreySquareBasicNhds X z r` is clopen in
`SorgenfreySquare X`. -/
theorem isClopen_sorgenfreySquareBasicNhds (X : Set ℝ) (z : ℝ × ℝ) (r : ℝ) :
    IsClopen (sorgenfreySquareBasicNhds X z r) :=
  ⟨isClosed_sorgenfreySquareBasicNhds X z r, isOpen_sorgenfreySquareBasicNhds X z r⟩

/-- For $r > 0$, every point $w \in (X[\leq])^2$ belongs to `sorgenfreySquareBasicNhds X` centered
at `w.valRealPair` of radius $r$. -/
theorem mem_sorgenfreySquareBasicNhds_self {X : Set ℝ} (w : SorgenfreySquare X) {r : ℝ}
    (hr : 0 < r) : w ∈ sorgenfreySquareBasicNhds X w.valRealPair r := by
  simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
    SorgenfreySquare.snd_valRealPair, le_rfl, true_and]
  exact ⟨by linarith, by linarith⟩

/-- Monotonicity of `sorgenfreySquareBasicNhds` in the radius $r$. -/
theorem sorgenfreySquareBasicNhds_mono {X : Set ℝ} {z : ℝ × ℝ} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    sorgenfreySquareBasicNhds X z r₁ ⊆ sorgenfreySquareBasicNhds X z r₂ := by
  intro w hw
  simp only [mem_sorgenfreySquareBasicNhds_iff] at hw ⊢
  exact ⟨⟨hw.1.1, by linarith⟩, ⟨hw.2.1, by linarith⟩⟩

/-- At every point $w \in (X[\leq])^2$, the squares `sorgenfreySquareBasicNhds X w.valRealPair r`
($r > 0$) form a neighborhood basis of $w$. -/
theorem hasBasis_nhds_sorgenfreySquareBasicNhds {X : Set ℝ} (w : SorgenfreySquare X) :
    (𝓝 w).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ sorgenfreySquareBasicNhds X w.valRealPair r) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [nhds_prod_eq, isInducing_point.nhds_eq_comap, isInducing_point.nhds_eq_comap,
    ((TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico w.1.point).comap _).prod
      ((TopologicalSpace.SorgenfreyLine.hasBasis_nhds_Ico w.2.point).comap _) |>.mem_iff]
  constructor
  · rintro ⟨⟨b₁, b₂⟩, ⟨hb₁, hb₂⟩, hsub⟩
    let r : ℝ := min (b₁.toReal - w.1.valReal) (b₂.toReal - w.2.valReal)
    refine ⟨r, lt_min (sub_pos.mpr hb₁) (sub_pos.mpr hb₂), fun u hu ↦ hsub ⟨?_, ?_⟩⟩
    · simp only [Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal]
      have hle : r ≤ b₁.toReal - w.1.valReal := min_le_left _ _
      exact ⟨hu.1.1, by have := hu.1.2; dsimp [SorgenfreySubspace.valReal] at *; linarith⟩
    · simp only [Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal]
      have hle : r ≤ b₂.toReal - w.2.valReal := min_le_right _ _
      exact ⟨hu.2.1, by have := hu.2.2; dsimp [SorgenfreySubspace.valReal] at *; linarith⟩
  · rintro ⟨r, hr, hsub⟩
    refine ⟨(w.1.point + TopologicalSpace.SorgenfreyLine.ofReal r,
        w.2.point + TopologicalSpace.SorgenfreyLine.ofReal r), ⟨?_, ?_⟩, ?_⟩
    · rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    · rw [← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add, TopologicalSpace.SorgenfreyLine.toReal_ofReal]
      linarith
    · intro u hu
      apply hsub
      simp only [Set.mem_prod, Set.mem_preimage, Set.mem_Ico,
        ← TopologicalSpace.SorgenfreyLine.toReal_le_toReal,
        ← TopologicalSpace.SorgenfreyLine.toReal_lt_toReal,
        TopologicalSpace.SorgenfreyLine.toReal_add,
        TopologicalSpace.SorgenfreyLine.toReal_ofReal] at hu
      exact hu

/-- Countable neighborhood basis of $w \in (X[\leq])^2$ with radii $\frac{1}{n + 1}$
($n \in \mathbb{N}$). -/
theorem hasBasis_nhds_sorgenfreySquareBasicNhds_nat {X : Set ℝ} (w : SorgenfreySquare X) :
    (𝓝 w).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ sorgenfreySquareBasicNhds X w.valRealPair (1 / ((n : ℝ) + 1))) := by
  rw [Filter.hasBasis_iff]
  intro s
  rw [(hasBasis_nhds_sorgenfreySquareBasicNhds w).mem_iff]
  constructor
  · rintro ⟨r, hr, hsub⟩
    rcases exists_nat_one_div_lt hr with ⟨n, hn⟩
    exact ⟨n, trivial, (sorgenfreySquareBasicNhds_mono hn.le).trans hsub⟩
  · rintro ⟨n, -, hsub⟩
    exact ⟨1 / ((n : ℝ) + 1), by positivity, hsub⟩

/-- Openness in `SorgenfreySquare X` characterized via positive-radius basic Sorgenfrey squares. -/
theorem isOpen_sorgenfreySquare_iff {X : Set ℝ} {U : Set (SorgenfreySquare X)} :
    IsOpen U ↔ ∀ w ∈ U, ∃ r > 0, sorgenfreySquareBasicNhds X w.valRealPair r ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  exact forall₂_congr fun w _ ↦ by simpa using (hasBasis_nhds_sorgenfreySquareBasicNhds w).mem_iff

/-- Openness in `SorgenfreySquare X` characterized via basic Sorgenfrey squares of radius
$\frac{1}{n + 1}$ ($n \in \mathbb{N}$). -/
theorem isOpen_sorgenfreySquare_iff_nat {X : Set ℝ} {U : Set (SorgenfreySquare X)} :
    IsOpen U ↔
      ∀ w ∈ U, ∃ n : ℕ, sorgenfreySquareBasicNhds X w.valRealPair (1 / ((n : ℝ) + 1)) ⊆ U := by
  rw [isOpen_iff_mem_nhds]
  refine forall₂_congr fun w _ ↦ ?_
  simpa using (hasBasis_nhds_sorgenfreySquareBasicNhds_nat w).mem_iff

/-- Closure membership in `SorgenfreySquare X` characterized via basic Sorgenfrey squares. -/
theorem mem_closure_sorgenfreySquare_iff {X : Set ℝ} {S : Set (SorgenfreySquare X)}
    {w : SorgenfreySquare X} :
    w ∈ closure S ↔ ∀ r > 0, (sorgenfreySquareBasicNhds X w.valRealPair r ∩ S).Nonempty := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_sorgenfreySquareBasicNhds w)]
  refine forall₂_congr fun r _ ↦ ?_
  simp only [Set.Nonempty, Set.mem_inter_iff, and_comm]

/-- Closure membership in `SorgenfreySquare X` characterized via radii $\frac{1}{n + 1}$. -/
theorem mem_closure_sorgenfreySquare_iff_nat {X : Set ℝ} {S : Set (SorgenfreySquare X)}
    {w : SorgenfreySquare X} :
    w ∈ closure S ↔
      ∀ n : ℕ, (sorgenfreySquareBasicNhds X w.valRealPair (1 / ((n : ℝ) + 1)) ∩ S).Nonempty := by
  rw [mem_closure_iff_nhds_basis (hasBasis_nhds_sorgenfreySquareBasicNhds_nat w)]
  refine ⟨fun h n ↦ ?_, fun h n _ ↦ ?_⟩
  · rcases h n trivial with ⟨y, hyS, hyU⟩
    exact ⟨y, hyU, hyS⟩
  · rcases h n with ⟨y, hyU, hyS⟩
    exact ⟨y, hyS, hyU⟩

/-- In any regular space $Y$, every Lindelöf subset $A'$ disjoint from a closed set $B$ has the
covering property with respect to $B$. -/
theorem IsLindelof.hasCoveringProperty {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {A' B : Set Y} (hA' : IsLindelof A') (hB : IsClosed B) (hdisj : Disjoint A' B) :
    HasCoveringProperty A' B := by
  have hex : ∀ x : A', ∃ V : Set Y, IsOpen V ∧ x.1 ∈ V ∧ closure V ∩ B = ∅ := fun x ↦ by
    have hxB : x.1 ∈ Bᶜ := Disjoint.subset_compl_right hdisj x.2
    rcases (closed_nhds_basis x.1).mem_iff.mp (hB.isOpen_compl.mem_nhds hxB) with
      ⟨K, ⟨hKnhds, hKclosed⟩, hKB⟩
    refine ⟨interior K, isOpen_interior, mem_interior_iff_mem_nhds.mpr hKnhds, ?_⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzcl, hzB⟩ ↦
      hKB (closure_minimal interior_subset hKclosed hzcl) hzB
  choose V hVopen hxV hVcl using hex
  let W : Option A' → Set Y := Option.elim' ∅ V
  have hWopen : ∀ i : Option A', IsOpen (W i) := by
    rintro (_ | x)
    · exact isOpen_empty
    · exact hVopen x
  have hcov : A' ⊆ ⋃ i : Option A', W i := fun x hx ↦
    Set.mem_iUnion.mpr ⟨some ⟨x, hx⟩, hxV ⟨x, hx⟩⟩
  obtain ⟨f, hf⟩ := hA'.indexed_countable_subcover W hWopen hcov
  refine ⟨fun n ↦ W (f n), hf, fun n ↦ ⟨hWopen (f n), ?_⟩⟩
  dsimp only [W]
  cases f n with
  | none => simp
  | some x => exact hVcl x

/-- Every Lindelöf subset $A'$ of `SorgenfreySquare X` disjoint from a closed set $B$ has the
covering property with respect to $B$. -/
theorem IsLindelof.hasCoveringProperty_sorgenfreySquare {X : Set ℝ}
    {A' B : Set (SorgenfreySquare X)} (hA' : IsLindelof A') (hB : IsClosed B)
    (hdisj : Disjoint A' B) : HasCoveringProperty A' B :=
  IsLindelof.hasCoveringProperty hA' hB hdisj

/-- Every countable subset $A'$ of `SorgenfreySquare X` disjoint from a closed set $B$ has the
covering property with respect to $B$. -/
theorem Set.Countable.hasCoveringProperty_sorgenfreySquare {X : Set ℝ}
    {A' B : Set (SorgenfreySquare X)} (hA' : A'.Countable) (hB : IsClosed B)
    (hdisj : Disjoint A' B) : HasCoveringProperty A' B :=
  IsLindelof.hasCoveringProperty_sorgenfreySquare hA'.isLindelof hB hdisj

/-- The graph $G_f = \{(a, f(a)) \mid a \in A\} \subseteq \mathbb{R}^2$ of a function
$f : A \to B$ between subsets of $\mathbb{R}$. -/
def realGraph {A B : Set ℝ} (f : A → B) : Set (ℝ × ℝ) :=
  {p | ∃ a : A, p = ((a : ℝ), (f a : ℝ))}

lemma realGraph_def {A B : Set ℝ} (f : A → B) :
    realGraph f = {p | ∃ a : A, p = ((a : ℝ), (f a : ℝ))} := rfl

@[simp, grind =] lemma mem_realGraph_iff {A B : Set ℝ} {f : A → B} {p : ℝ × ℝ} :
    p ∈ realGraph f ↔ ∃ a : A, p = ((a : ℝ), (f a : ℝ)) := Iff.rfl

/-- The graph $G_f = \{(a, f(a)) \mid a \in A\}$ inside `SorgenfreySquare X` of a function
$f : A \to \mathbb{R}$ with $A \subseteq X$ and $f(A) \subseteq X$. -/
def sorgenfreyGraph {X A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ) (hfX : ∀ a : A, f a ∈ X) :
    Set (SorgenfreySquare X) :=
  {z | ∃ a : A, z = (mkOfMem a.1 (hAX a.2), mkOfMem (f a) (hfX a))}

lemma sorgenfreyGraph_def {X A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ) (hfX : ∀ a : A, f a ∈ X) :
    sorgenfreyGraph hAX f hfX =
      {z | ∃ a : A, z = (mkOfMem a.1 (hAX a.2), mkOfMem (f a) (hfX a))} := rfl

@[simp, grind =] lemma mem_sorgenfreyGraph_iff {X A : Set ℝ} {hAX : A ⊆ X} {f : A → ℝ}
    {hfX : ∀ a : A, f a ∈ X} {z : SorgenfreySquare X} :
    z ∈ sorgenfreyGraph hAX f hfX ↔ ∃ a : A, z.1.valReal = a.1 ∧ z.2.valReal = f a := by
  simp only [sorgenfreyGraph, Set.mem_ofPred_eq]
  refine exists_congr fun a ↦ ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  exact Prod.ext (SorgenfreySubspace.valReal_injective h₁)
    (SorgenfreySubspace.valReal_injective h₂)

/-- The pair `(mkOfMem a, mkOfMem (f a))` belongs to `sorgenfreyGraph hAX f hfX`. -/
lemma mkOfMem_mem_sorgenfreyGraph {X A : Set ℝ} (hAX : A ⊆ X) (f : A → ℝ)
    (hfX : ∀ a : A, f a ∈ X) (a : A) :
    (mkOfMem a.1 (hAX a.2), mkOfMem (f a) (hfX a)) ∈ sorgenfreyGraph hAX f hfX := ⟨a, rfl⟩

/-- For any strictly decreasing function $f : Y \to \mathbb{R}$ with $Y \subseteq X$ and
$f(Y) \subseteq X$, its graph `sorgenfreyGraph hYX f hfX` is a discrete subset of
`SorgenfreySquare X`. -/
theorem isDiscrete_sorgenfreyGraph_of_strictAnti {X Y : Set ℝ} (hYX : Y ⊆ X) {f : Y → ℝ}
    (hfX : ∀ y : Y, f y ∈ X) (hf : StrictAnti f) :
    IsDiscrete (sorgenfreyGraph hYX f hfX) := by
  rw [isDiscrete_iff_forall_mem_exists_isOpen]
  intro z hz
  rcases mem_sorgenfreyGraph_iff.mp hz with ⟨a, hza₁, hza₂⟩
  refine ⟨sorgenfreySquareBasicNhds X z.valRealPair 1,
    isOpen_sorgenfreySquareBasicNhds X z.valRealPair 1, ?_⟩
  ext w
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwU, hwG⟩
    rcases mem_sorgenfreyGraph_iff.mp hwG with ⟨b, hwb₁, hwb₂⟩
    simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
      SorgenfreySquare.snd_valRealPair] at hwU
    have hab : a.1 ≤ b.1 := by linarith [hwU.1.1]
    have hfab : f a ≤ f b := by linarith [hwU.2.1]
    have haeqb : a = b := by
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact absurd (hf hlt) (not_lt.mpr hfab)
      · exact heq
      · have hgt' : b.1 < a.1 := hgt
        linarith
    subst haeqb
    exact Prod.ext (SorgenfreySubspace.valReal_injective (hwb₁.trans hza₁.symm))
      (SorgenfreySubspace.valReal_injective (hwb₂.trans hza₂.symm))
  · intro hw
    subst hw
    exact ⟨mem_sorgenfreySquareBasicNhds_self w zero_lt_one, hz⟩

/-- For any strictly decreasing function $f : Y \to \mathbb{R}$ with $Y \subseteq X$ and
$f(Y) \subseteq X$ (not necessarily Euclidean continuous), its graph `sorgenfreyGraph hYX f hfX`
is closed in `SorgenfreySquare X`. -/
theorem isClosed_sorgenfreyGraph_of_strictAnti {X Y : Set ℝ} (hYX : Y ⊆ X) {f : Y → ℝ}
    (hfX : ∀ y : Y, f y ∈ X) (hf : StrictAnti f) :
    IsClosed (sorgenfreyGraph hYX f hfX) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro p hpcl
  by_contra hpG
  let r₁ : ℝ :=
    if hpx : p.1.valReal ∈ Y then
      if p.2.valReal < f ⟨p.1.valReal, hpx⟩ then f ⟨p.1.valReal, hpx⟩ - p.2.valReal else 1
    else 1
  have hr₁_pos : 0 < r₁ := by
    dsimp only [r₁]; split_ifs with _ hlt
    · linarith
    · exact zero_lt_one
    · exact zero_lt_one
  let r₂ : ℝ :=
    if hpy : ∃ x₀ : Y, f x₀ = p.2.valReal then
      if p.1.valReal < hpy.choose.1 then hpy.choose.1 - p.1.valReal else 1
    else 1
  have hr₂_pos : 0 < r₂ := by
    dsimp only [r₂]; split_ifs with _ hlt
    · linarith
    · exact zero_lt_one
    · exact zero_lt_one
  let ε₁ : ℝ := min r₁ r₂
  rcases mem_closure_sorgenfreySquare_iff.mp hpcl ε₁ (lt_min hr₁_pos hr₂_pos) with
    ⟨w₁, hw₁U, hw₁G⟩
  rcases mem_sorgenfreyGraph_iff.mp hw₁G with ⟨x₁, hwx₁, hwy₁⟩
  simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
    SorgenfreySquare.snd_valRealPair] at hw₁U
  have hx₁_gt : p.1.valReal < x₁.1 := by
    rcases eq_or_lt_of_le (hw₁U.1.1.trans_eq hwx₁) with heq | hlt
    · exfalso
      have hpx : p.1.valReal ∈ Y := heq ▸ x₁.2
      have hx₁_eq : (⟨p.1.valReal, hpx⟩ : Y) = x₁ := Subtype.ext heq
      have hne_y : f ⟨p.1.valReal, hpx⟩ ≠ p.2.valReal := fun hy ↦
        hpG (mem_sorgenfreyGraph_iff.mpr ⟨⟨p.1.valReal, hpx⟩, rfl, hy.symm⟩)
      have hge_y : p.2.valReal ≤ f ⟨p.1.valReal, hpx⟩ := by rw [hx₁_eq, ← hwy₁]; exact hw₁U.2.1
      have hlt_y : p.2.valReal < f ⟨p.1.valReal, hpx⟩ := lt_of_le_of_ne hge_y hne_y.symm
      have hr₁_eq : r₁ = f ⟨p.1.valReal, hpx⟩ - p.2.valReal := by
        dsimp only [r₁]
        split_ifs
        rfl
      have hε₁_le : ε₁ ≤ f ⟨p.1.valReal, hpx⟩ - p.2.valReal :=
        (min_le_left r₁ r₂).trans_eq hr₁_eq
      have hlt_ub : f ⟨p.1.valReal, hpx⟩ < p.2.valReal + ε₁ := by
        rw [hx₁_eq, ← hwy₁]; exact hw₁U.2.2
      linarith
    · exact hlt
  have hy₁_gt : p.2.valReal < f x₁ := by
    rcases eq_or_lt_of_le (hw₁U.2.1.trans_eq hwy₁) with heq | hlt
    · exfalso
      have hpy : ∃ x₀ : Y, f x₀ = p.2.valReal := ⟨x₁, heq.symm⟩
      have hx₀_eq : hpy.choose = x₁ := hf.injective (hpy.choose_spec.trans heq)
      have hlt_x : p.1.valReal < hpy.choose.1 := hx₀_eq.symm ▸ hx₁_gt
      have hr₂_eq : r₂ = x₁.1 - p.1.valReal := by
        dsimp only [r₂]
        split_ifs
        rw [hx₀_eq]
      have hε₁_le : ε₁ ≤ x₁.1 - p.1.valReal := (min_le_right r₁ r₂).trans_eq hr₂_eq
      have hlt_ub : x₁.1 < p.1.valReal + ε₁ := hwx₁ ▸ hw₁U.1.2
      linarith
    · exact hlt
  let ε₂ : ℝ := min (x₁.1 - p.1.valReal) (f x₁ - p.2.valReal)
  have hε₂_pos : 0 < ε₂ := lt_min (sub_pos.mpr hx₁_gt) (sub_pos.mpr hy₁_gt)
  rcases mem_closure_sorgenfreySquare_iff.mp hpcl ε₂ hε₂_pos with ⟨w₂, hw₂U, hw₂G⟩
  rcases mem_sorgenfreyGraph_iff.mp hw₂G with ⟨x₂, hwx₂, hwy₂⟩
  simp only [mem_sorgenfreySquareBasicNhds_iff, SorgenfreySquare.fst_valRealPair,
    SorgenfreySquare.snd_valRealPair] at hw₂U
  have hx₂_lt_x₁ : x₂ < x₁ := by
    rw [← Subtype.coe_lt_coe]
    have h₁ : ε₂ ≤ x₁.1 - p.1.valReal := min_le_left _ _
    have h₂ : x₂.1 < p.1.valReal + ε₂ := hwx₂ ▸ hw₂U.1.2
    linarith
  have hfx₂_lt_fx₁ : f x₂ < f x₁ := by
    have h₁ : ε₂ ≤ f x₁ - p.2.valReal := min_le_right _ _
    have h₂ : f x₂ < p.2.valReal + ε₂ := hwy₂ ▸ hw₂U.2.2
    linarith
  exact lt_irrefl (f x₁) ((hf hx₂_lt_x₁).trans hfx₂_lt_fx₁)

/-- Every subset $G'$ of the Sorgenfrey graph of a strictly decreasing map $f : Y \to \mathbb{R}$
($Y \subseteq X$, $f(Y) \subseteq X$) is closed in `SorgenfreySquare X`. -/
theorem isClosed_of_subset_sorgenfreyGraph_of_strictAnti {X Y : Set ℝ} (hYX : Y ⊆ X)
    {f : Y → ℝ} (hfX : ∀ y : Y, f y ∈ X) (hf : StrictAnti f)
    {G' : Set (SorgenfreySquare X)} (hG' : G' ⊆ sorgenfreyGraph hYX f hfX) :
    IsClosed G' := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hzG : z ∈ sorgenfreyGraph hYX f hfX :=
    (isClosed_sorgenfreyGraph_of_strictAnti hYX hfX hf).closure_eq ▸ closure_mono hG' hz
  rcases isDiscrete_iff_forall_mem_exists_isOpen.mp
    (isDiscrete_sorgenfreyGraph_of_strictAnti hYX hfX hf) z hzG with ⟨U, hUopen, hUG⟩
  have hzU : z ∈ U := ((Set.ext_iff.mp hUG z).mpr rfl).1
  rcases mem_closure_iff.mp hz U hUopen hzU with ⟨w, hwU, hwG'⟩
  have hwz : w = z := (Set.ext_iff.mp hUG w).mp ⟨hwU, hG' hwG'⟩
  exact hwz ▸ hwG'

end Papers.arxiv_2511_12327

