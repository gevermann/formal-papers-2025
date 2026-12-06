module

/- Source paper attribution (adapted work):
   Adapted from: Manisha Garg and Igor Mineyev,
   "On zero-divisors and units in group rings of torsion-free CAT(0) groups",
   arXiv:2501.07646 (v2, 2025-09-08), https://arxiv.org/abs/2501.07646v2.
   Copyright (c) 2025 Manisha Garg and Igor Mineyev, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0, Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original authors is implied.
-/

public import PaperLib.GroupTheory.Geometric.L2BettiNumbers
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Papers.arxiv_2501_07646.MiddleLink
public import TauCeti.Algebra.MonoidAlgebra.Units

/-!
# Group-Ring Product Fibers, Universal Presentations, and the Four-by-Four Taiko

Algebraic correspondence between products in group rings over `ZMod 2` and product substructures,
universal group presentations and canonical group-ring elements associated to even and odd full
partitions, reductions to Kaplansky's zero-divisor and unit problems over torsion-free universal
groups, and the concrete `4 × 4` even taiko product structure with `4` colors and girth pair
`(3, 3)`, following Section 2 and Section 5.2 of Manisha Garg and
Igor Mineyev, *"On zero-divisors and units in group rings of torsion-free CAT(0) groups"*,
`arXiv:2501.07646v2` under standard Lean axioms.

## Main declarations

- **Group-ring product fibers over `ZMod 2`**: `eq_sum_support_single_one`, `productFiber`,
  `supportProductSubstructure`, `isFullPartition_supportProductSubstructure`,
  `coeff_mul_eq_card_productFiber`, `isEven_supportProductSubstructure_of_mul_eq_zero`,
  `isOdd_supportProductSubstructure_of_mul_eq_one`.
- **Universal group presentations and Theorem 16 (`Mineyev 2024`) bridge**:
  `ProductSubstructure.UniversalGroup`,
  `ProductSubstructure.elemA`, `ProductSubstructure.elemB`,
  `ProductSubstructure.IsNondegenerateGenerators`,
  `ProductSubstructure.elemA_mul_elemB_eq_zero_of_isEven`,
  `ProductSubstructure.elemA_mul_elemB_eq_one_of_isOdd`,
  `ProductSubstructure.not_kaplanskyZeroDivisorConjecture_of_isEven`,
  `ProductSubstructure.exists_nontrivial_unit_of_isOdd`,
  `ProductSubstructure.not_unitsSingle_surjective_of_isOdd`,
  `Mineyev2024Theorem27Hypothesis`,
  `ProductSubstructure.not_kaplanskyZeroDivisorConjecture_of_isValid`,
  `ProductSubstructure.exists_nontrivial_unit_of_isValid`.
- **Concrete `4 × 4` taiko**: `exampleTaiko4x4`, `exampleTaiko4x4Orientation`,
  `exampleTaiko4x4ColorEquiv`, `numColors_exampleTaiko4x4`,
  `hasNoFold_exampleTaiko4x4Orientation`, `hasNoPattern_exampleTaiko4x4Orientation`,
  `halfGirth_middleLink_exampleTaiko4x4Orientation`, `hasGirthPair_exampleTaiko4x4Orientation`,
  `not_isValid_exampleTaiko4x4`.

## Source correspondence

- `main.tex` (`arXiv:2501.07646v2`):
  - Section 2 (Equation (2), lines 190--203): `eq_sum_support_single_one`,
    `productFiber`, `supportProductSubstructure`, `coeff_mul_eq_card_productFiber`,
    `isEven_supportProductSubstructure_of_mul_eq_zero`,
    `isOdd_supportProductSubstructure_of_mul_eq_one`.
  - Section 2.6 (Theorem 16, lines 635--638): `universalRelators`, `UniversalGroup`, `ofA`,
    `ofB`, `elemA`, `elemB`, `IsNondegenerateGenerators`, `elemA_mul_elemB_eq_zero_of_isEven`,
    `elemA_mul_elemB_eq_one_of_isOdd`, `not_kaplanskyZeroDivisorConjecture_of_isEven`,
    `exists_nontrivial_unit_of_isOdd`, `not_unitsSingle_surjective_of_isOdd`,
    `Mineyev2024Theorem27Hypothesis`, `not_kaplanskyZeroDivisorConjecture_of_isValid`,
    `exists_nontrivial_unit_of_isValid`.
  - Section 2.4--2.5 (Example 10, lines 336--357,
    467--484) and Section 5.2 (line 1772): `exampleTaiko4x4`, `exampleTaiko4x4Orientation`,
    `exampleTaiko4x4ColorEquiv`, `numColors_exampleTaiko4x4`,
    `hasGirthPair_exampleTaiko4x4Orientation`, `not_isValid_exampleTaiko4x4`.

## Source discrepancies

- In Example 10 (`main.tex` lines 349 and 353), the prose lists $(a_3, a_4)$ in
  the blue class alongside $(a_1, a_4)$ (and line 349 lists $(b_1, b_3)$, $(b_1, b_4)$,
  $(b_2, b_4)$ before line 353 writes $(b_3, b_1)$, $(b_4, b_1)$, $(b_4, b_2)$). Compatibility
  across $C_4 = \{(a_1, b_3), (a_4, b_4)\}$ and $C_8 = \{(a_4, b_3), (a_3, b_4)\}$ forbids
  directing both $a_1 \to a_4$ and $a_3 \to a_4$
  (`not_exists_orientation_exampleTaiko4x4_adj_zero_three_two_three`), matching the compiled TikZ
  figures `taiko_example.tex` (line 65, $a_4 \to a_3$) and `taiko_example_middle_link.tex`
  (lines 91 and 95).
-/

public section

open scoped ENNReal Pointwise Sym2

namespace Papers.arxiv_2501_07646

section GroupRingFibers
private lemma zmod2_eq_one_of_ne_zero : ∀ {c : ZMod 2}, c ≠ 0 → c = 1 := by decide
private lemma noZeroDivisors_zmod2 : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
private lemma zmod2_add_self : ∀ c : ZMod 2, c + c = 0 := by decide

private lemma coeff_finset_sum {ι M R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → MonoidAlgebra R M) (g : M) : (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, ih,
      Finset.sum_insert hni]

/-- Every nonzero coefficient of an element of `MonoidAlgebra (ZMod 2) M` equals `1`. -/
theorem coeff_eq_one_of_mem_support {M : Type*} {x : MonoidAlgebra (ZMod 2) M} {g : M}
    (hg : g ∈ x.coeff.support) : x.coeff g = 1 :=
  zmod2_eq_one_of_ne_zero (Finsupp.mem_support_iff.mp hg)

/-- Over `ZMod 2`, every monoid-algebra element equals the sum of `single g 1` over its
support. -/
theorem eq_sum_support_single_one {M : Type*} (x : MonoidAlgebra (ZMod 2) M) :
    x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g 1 := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single x]
  rw [Finsupp.sum]; exact Finset.sum_congr rfl fun g hg ↦ by rw [coeff_eq_one_of_mem_support hg]

variable {G : Type*} [Group G]

private lemma add_self_monoidAlgebra_zmod2 (x : MonoidAlgebra (ZMod 2) G) : x + x = 0 := by
  ext g; simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero, Finsupp.coe_add,
    Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply]; exact zmod2_add_self (x.coeff g)

/-- Product fiber of `g : G` in `↥α.coeff.support × ↥β.coeff.support`, consisting of pairs
`(a, b)` with `(a : G) * (b : G) = g`. -/
noncomputable def productFiber (α β : MonoidAlgebra (ZMod 2) G) (g : G) :
    Finset (↥α.coeff.support × ↥β.coeff.support) := by
  classical exact Finset.univ.filter fun e ↦ (e.1 : G) * (e.2 : G) = g
lemma productFiber_def (α β : MonoidAlgebra (ZMod 2) G) (g : G) [DecidableEq G] :
    productFiber α β g = Finset.univ.filter fun e ↦ (e.1 : G) * (e.2 : G) = g := by
  rw [productFiber]; congr!
@[simp, grind =] theorem mem_productFiber_iff {α β : MonoidAlgebra (ZMod 2) G} {g : G}
    {e : ↥α.coeff.support × ↥β.coeff.support} :
    e ∈ productFiber α β g ↔ (e.1 : G) * (e.2 : G) = g := by classical simp [productFiber_def]

/-- Every group-ring product fiber satisfies `IsDisjointVertexCell` by group cancellation. -/
theorem isDisjointVertexCell_productFiber (α β : MonoidAlgebra (ZMod 2) G) (g : G) :
    IsDisjointVertexCell (productFiber α β g) := by
  rw [isDisjointVertexCell_iff]; intro e₁ he₁ e₂ he₂ hne
  have hmul : (e₁.1 : G) * (e₁.2 : G) = (e₂.1 : G) * (e₂.2 : G) :=
    (mem_productFiber_iff.mp he₁).trans (mem_productFiber_iff.mp he₂).symm
  exact
    ⟨fun h1 ↦ hne (Prod.ext h1 (Subtype.ext (mul_left_cancel (congrArg Subtype.val h1 ▸ hmul)))),
     fun h2 ↦ hne (Prod.ext (Subtype.ext (mul_right_cancel (congrArg Subtype.val h2 ▸ hmul))) h2)⟩

/-- Full product substructure on `↥α.coeff.support` and `↥β.coeff.support` whose cells are the
nonempty product fibers `productFiber α β g` for `g ∈ α.coeff.support * β.coeff.support`. -/
noncomputable def supportProductSubstructure (α β : MonoidAlgebra (ZMod 2) G) :
    ProductSubstructure ↥α.coeff.support ↥β.coeff.support := by
  classical
  refine ⟨(α.coeff.support ×ˢ β.coeff.support).image fun p ↦ productFiber α β (p.1 * p.2),
    fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hC₁ hC₂
    obtain ⟨⟨a₁, b₁⟩, _, rfl⟩ := hC₁; obtain ⟨⟨a₂, b₂⟩, _, rfl⟩ := hC₂
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ hne ?_
    dsimp only [id] at he₁ he₂; rw [mem_productFiber_iff] at he₁ he₂; rw [← he₁, he₂]
  · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.mp hC
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), mem_productFiber_iff.mpr rfl⟩
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hC
    exact isDisjointVertexCell_productFiber α β (p.1 * p.2)

lemma supportProductSubstructure_cells_def (α β : MonoidAlgebra (ZMod 2) G) [DecidableEq G] :
    (supportProductSubstructure α β).cells =
      (α.coeff.support ×ˢ β.coeff.support).image fun p ↦ productFiber α β (p.1 * p.2) := by
  rw [supportProductSubstructure]; congr!

/-- The cells of `supportProductSubstructure α β` equal the image of `productFiber α β` over
`α.coeff.support * β.coeff.support`. -/
theorem cells_supportProductSubstructure_eq_image_mul (α β : MonoidAlgebra (ZMod 2) G)
    [DecidableEq G] : (supportProductSubstructure α β).cells =
      (α.coeff.support * β.coeff.support).image (productFiber α β) := by
  rw [supportProductSubstructure_cells_def]; ext C
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_mul, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hC⟩ ↦ ⟨a * b, ⟨a, ha, b, hb, rfl⟩, hC⟩,
    fun ⟨_, ⟨a, ha, b, hb, rfl⟩, hC⟩ ↦ ⟨a, b, ⟨ha, hb⟩, hC⟩⟩

@[simp, grind =] theorem mem_cells_supportProductSubstructure_iff
    {α β : MonoidAlgebra (ZMod 2) G} {C : Finset (↥α.coeff.support × ↥β.coeff.support)} :
    C ∈ (supportProductSubstructure α β).cells ↔
      ∃ g : G, (productFiber α β g).Nonempty ∧ productFiber α β g = C := by
  classical
  rw [supportProductSubstructure_cells_def]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  refine ⟨fun ⟨a, b, ⟨ha, hb⟩, hC⟩ ↦
    ⟨a * b, ⟨(⟨a, ha⟩, ⟨b, hb⟩), mem_productFiber_iff.mpr rfl⟩, hC⟩, ?_⟩
  rintro ⟨g, ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, he⟩, rfl⟩
  exact ⟨a, b, ⟨ha, hb⟩, congrArg (productFiber α β) (mem_productFiber_iff.mp he)⟩

/-- The product fibers of `α` and `β` form a full partition of the support product. -/
theorem isFullPartition_supportProductSubstructure (α β : MonoidAlgebra (ZMod 2) G) :
    (supportProductSubstructure α β).IsFullPartition :=
  ProductSubstructure.isFullPartition_iff.mpr fun e ↦
    ⟨productFiber α β ((e.1 : G) * (e.2 : G)),
      mem_cells_supportProductSubstructure_iff.mpr ⟨_, ⟨e, mem_productFiber_iff.mpr rfl⟩, rfl⟩,
      mem_productFiber_iff.mpr rfl⟩

private lemma card_support_mul_eq_sum_cells (α β : MonoidAlgebra (ZMod 2) G) :
    α.coeff.support.card * β.coeff.support.card =
      ∑ C ∈ (supportProductSubstructure α β).cells, C.card := by
  classical
  let P := supportProductSubstructure α β
  have hbi : P.cells.biUnion id = Finset.univ := by
    ext e; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ProductSubstructure.isFullPartition_iff.mp
      (isFullPartition_supportProductSubstructure α β) e
  have hc := Finset.card_biUnion P.pairwiseDisjoint
  rwa [hbi, Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at hc

/-- Over `ZMod 2`, `(α * β).coeff g` equals `((productFiber α β g).card : ZMod 2)`. -/
theorem coeff_mul_eq_card_productFiber (α β : MonoidAlgebra (ZMod 2) G) (g : G) :
    (α * β).coeff g = ((productFiber α β g).card : ZMod 2) := by
  classical
  have hsum (x : MonoidAlgebra (ZMod 2) G) :
      x = ∑ a : ↥x.coeff.support, MonoidAlgebra.single (a : G) (1 : ZMod 2) :=
    (eq_sum_support_single_one x).trans
      (Finset.sum_coe_sort x.coeff.support fun y ↦ MonoidAlgebra.single y (1 : ZMod 2)).symm
  have hprod : α * β = ∑ e : ↥α.coeff.support × ↥β.coeff.support,
      MonoidAlgebra.single ((e.1 : G) * (e.2 : G)) (1 : ZMod 2) := by
    conv_lhs => rw [hsum α, hsum β, Fintype.sum_mul_sum]
    simp_rw [MonoidAlgebra.single_mul_single, one_mul]
    exact (Fintype.sum_prod_type fun e : ↥α.coeff.support × ↥β.coeff.support ↦
      MonoidAlgebra.single ((e.1 : G) * (e.2 : G)) (1 : ZMod 2)).symm
  rw [hprod, coeff_finset_sum]; simp_rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [productFiber_def, ← Finset.sum_filter]; simp

/-- When `α * β = 0` in `MonoidAlgebra (ZMod 2) G`, every product fiber has even cardinality. -/
theorem even_card_productFiber_of_mul_eq_zero {α β : MonoidAlgebra (ZMod 2) G} (h : α * β = 0)
    (g : G) : Even (productFiber α β g).card := by
  rw [← ZMod.natCast_eq_zero_iff_even, ← coeff_mul_eq_card_productFiber, h,
    MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- When `α * β = 0`, every cell of `supportProductSubstructure α β` has even card `≥ 2`. -/
theorem even_and_two_le_card_cell_of_mul_eq_zero {α β : MonoidAlgebra (ZMod 2) G} (h : α * β = 0)
    {C : Finset (↥α.coeff.support × ↥β.coeff.support)}
    (hC : C ∈ (supportProductSubstructure α β).cells) : Even C.card ∧ 2 ≤ C.card := by
  obtain ⟨g, hne, rfl⟩ := mem_cells_supportProductSubstructure_iff.mp hC
  have := Finset.card_pos.mpr hne
  obtain ⟨k, hk⟩ := even_card_productFiber_of_mul_eq_zero h g; exact ⟨⟨k, hk⟩, by omega⟩

/-- When `α * β = 0` in `MonoidAlgebra (ZMod 2) G`, `|supp(α)| * |supp(β)|` is even. -/
theorem even_card_support_mul_of_mul_eq_zero {α β : MonoidAlgebra (ZMod 2) G} (h : α * β = 0) :
    Even (α.coeff.support.card * β.coeff.support.card) :=
  card_support_mul_eq_sum_cells α β ▸
    Finset.even_sum _ fun _ hC ↦ (even_and_two_le_card_cell_of_mul_eq_zero h hC).1

/-- When `α * β = 0` and every product fiber has card `≤ 2`, `supportProductSubstructure α β` is
even and `|supp(α)| * |supp(β)|` is even. -/
theorem isEven_supportProductSubstructure_of_mul_eq_zero {α β : MonoidAlgebra (ZMod 2) G}
    (h : α * β = 0) (hle : ∀ g : G, (productFiber α β g).card ≤ 2) :
    (supportProductSubstructure α β).IsEven ∧
      Even (α.coeff.support.card * β.coeff.support.card) := by
  refine ⟨ProductSubstructure.isEven_iff.mpr fun C hC ↦ ?_,
    even_card_support_mul_of_mul_eq_zero h⟩
  have hge := (even_and_two_le_card_cell_of_mul_eq_zero h hC).2
  obtain ⟨g, _, rfl⟩ := mem_cells_supportProductSubstructure_iff.mp hC
  exact le_antisymm (hle g) hge

/-- When `α * β = 1` in `MonoidAlgebra (ZMod 2) G`, `productFiber α β 1` has odd cardinality and
every fiber `productFiber α β g` with `g ≠ 1` has even cardinality. -/
theorem odd_card_one_and_even_card_ne_one_of_mul_eq_one {α β : MonoidAlgebra (ZMod 2) G}
    (h : α * β = 1) :
    Odd (productFiber α β 1).card ∧ ∀ g : G, g ≠ 1 → Even (productFiber α β g).card := by
  classical
  exact ⟨by rw [← ZMod.natCast_eq_one_iff_odd, ← coeff_mul_eq_card_productFiber, h,
              MonoidAlgebra.coeff_one_one],
    fun g hg ↦ by rw [← ZMod.natCast_eq_zero_iff_even, ← coeff_mul_eq_card_productFiber, h,
                    MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
                    ite_eq_right_iff.mpr fun h1g ↦ (hg h1g.symm).elim]⟩

/-- When `α * β = 1` in `MonoidAlgebra (ZMod 2) G`, `|supp(α)| * |supp(β)|` is odd. -/
theorem odd_card_support_mul_of_mul_eq_one {α β : MonoidAlgebra (ZMod 2) G} (h : α * β = 1) :
    Odd (α.coeff.support.card * β.coeff.support.card) := by
  classical
  obtain ⟨hodd1, heven⟩ := odd_card_one_and_even_card_ne_one_of_mul_eq_one h
  have hne1 : (productFiber α β 1).Nonempty := by
    obtain ⟨k, hk⟩ := hodd1; exact Finset.card_pos.mp (by omega)
  have hmem1 := mem_cells_supportProductSubstructure_iff.mpr ⟨1, hne1, rfl⟩
  rw [card_support_mul_eq_sum_cells, ← Finset.add_sum_erase _ _ hmem1]
  refine hodd1.add_even (Finset.even_sum _ fun C hC ↦ ?_)
  rcases Finset.mem_erase.mp hC with ⟨hneC, hmC⟩
  obtain ⟨g, _, rfl⟩ := mem_cells_supportProductSubstructure_iff.mp hmC
  exact heven g fun hg1 ↦ hneC (congrArg (productFiber α β) hg1)

/-- When `α * β = 1` and every product fiber has card `≤ 2`, `supportProductSubstructure α β` is
odd and `|supp(α)| * |supp(β)|` is odd. -/
theorem isOdd_supportProductSubstructure_of_mul_eq_one {α β : MonoidAlgebra (ZMod 2) G}
    (h : α * β = 1) (hle : ∀ g : G, (productFiber α β g).card ≤ 2) :
    (supportProductSubstructure α β).IsOdd ∧
      Odd (α.coeff.support.card * β.coeff.support.card) := by
  obtain ⟨hodd1, heven⟩ := odd_card_one_and_even_card_ne_one_of_mul_eq_one h
  have hc1 : (productFiber α β 1).card = 1 := by
    have := hle 1; obtain ⟨k, hk⟩ := hodd1; omega
  have hmem1 : productFiber α β 1 ∈ (supportProductSubstructure α β).cells :=
    mem_cells_supportProductSubstructure_iff.mpr ⟨1, Finset.card_pos.mp (by omega), rfl⟩
  have hcell2 {C : Finset (↥α.coeff.support × ↥β.coeff.support)}
      (hC : C ∈ (supportProductSubstructure α β).cells) (hne : C ≠ productFiber α β 1) :
      C.card = 2 := by
    obtain ⟨g, hne_g, rfl⟩ := mem_cells_supportProductSubstructure_iff.mp hC
    have := Finset.card_pos.mpr hne_g; have := hle g
    obtain ⟨k, hk⟩ := heven g (fun hg ↦ hne (congrArg (productFiber α β) hg)); omega
  refine ⟨ProductSubstructure.isOdd_iff.mpr ⟨⟨productFiber α β 1, ⟨hmem1, hc1⟩, fun C ⟨hC, hcC⟩ ↦
    by by_contra hne; have := hcell2 hC hne; omega⟩, fun C hC ↦ ?_⟩,
    odd_card_support_mul_of_mul_eq_one h⟩
  by_cases hne : C = productFiber α β 1
  exacts [.inl (hne ▸ hc1), .inr (hcell2 hC hne)]
end GroupRingFibers

namespace ProductSubstructure
section UniversalPresentation
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Defining relators in `FreeGroup (A ⊕ B)` of the full universal group of `P`. -/
def universalRelators (P : ProductSubstructure A B) : Set (FreeGroup (A ⊕ B)) :=
  {r | (∃ C ∈ P.cells, C.card = 2 ∧ ∃ (a a' : A) (b b' : B), (a, b) ∈ C ∧ (a', b') ∈ C ∧
      (a, b) ≠ (a', b') ∧ r = (FreeGroup.of (.inl a))⁻¹ * FreeGroup.of (.inl a') *
        FreeGroup.of (.inr b') * (FreeGroup.of (.inr b))⁻¹) ∨
    (∃ C ∈ P.cells, C.card = 1 ∧ ∃ (a : A) (b : B), (a, b) ∈ C ∧
      r = FreeGroup.of (.inl a) * FreeGroup.of (.inr b))}
lemma universalRelators_def (P : ProductSubstructure A B) :
    P.universalRelators =
      {r | (∃ C ∈ P.cells, C.card = 2 ∧ ∃ (a a' : A) (b b' : B), (a, b) ∈ C ∧ (a', b') ∈ C ∧
          (a, b) ≠ (a', b') ∧ r = (FreeGroup.of (.inl a))⁻¹ * FreeGroup.of (.inl a') *
            FreeGroup.of (.inr b') * (FreeGroup.of (.inr b))⁻¹) ∨
        (∃ C ∈ P.cells, C.card = 1 ∧ ∃ (a : A) (b : B), (a, b) ∈ C ∧
          r = FreeGroup.of (.inl a) * FreeGroup.of (.inr b))} := by rfl
@[simp, grind =] theorem mem_universalRelators_iff {P : ProductSubstructure A B}
    {r : FreeGroup (A ⊕ B)} : r ∈ P.universalRelators ↔
      (∃ C ∈ P.cells, C.card = 2 ∧ ∃ (a a' : A) (b b' : B), (a, b) ∈ C ∧ (a', b') ∈ C ∧
        (a, b) ≠ (a', b') ∧ r = (FreeGroup.of (.inl a))⁻¹ * FreeGroup.of (.inl a') *
          FreeGroup.of (.inr b') * (FreeGroup.of (.inr b))⁻¹) ∨
      (∃ C ∈ P.cells, C.card = 1 ∧ ∃ (a : A) (b : B), (a, b) ∈ C ∧
        r = FreeGroup.of (.inl a) * FreeGroup.of (.inr b)) := by rfl

/-- Full universal group `PresentedGroup P.universalRelators` associated to `P`. -/
abbrev UniversalGroup (P : ProductSubstructure A B) : Type _ := PresentedGroup P.universalRelators

/-- Canonical left generator map `A → P.UniversalGroup`. -/
def ofA (P : ProductSubstructure A B) (a : A) : P.UniversalGroup := PresentedGroup.of (Sum.inl a)
lemma ofA_def (P : ProductSubstructure A B) :
    P.ofA = fun a ↦ PresentedGroup.of (Sum.inl a) := by rfl
@[simp, grind =] theorem ofA_apply (P : ProductSubstructure A B) (a : A) :
    P.ofA a = PresentedGroup.of (Sum.inl a) := by rfl

/-- Canonical right generator map `B → P.UniversalGroup`. -/
def ofB (P : ProductSubstructure A B) (b : B) : P.UniversalGroup := PresentedGroup.of (Sum.inr b)
lemma ofB_def (P : ProductSubstructure A B) :
    P.ofB = fun b ↦ PresentedGroup.of (Sum.inr b) := by rfl
@[simp, grind =] theorem ofB_apply (P : ProductSubstructure A B) (b : B) :
    P.ofB b = PresentedGroup.of (Sum.inr b) := by rfl

/-- Canonical left group-ring element `∑ a : A, single (P.ofA a) 1` over `ZMod 2`. -/
noncomputable def elemA (P : ProductSubstructure A B) : MonoidAlgebra (ZMod 2) P.UniversalGroup :=
  ∑ a : A, MonoidAlgebra.single (P.ofA a) 1
lemma elemA_def (P : ProductSubstructure A B) :
    P.elemA = ∑ a : A, MonoidAlgebra.single (P.ofA a) 1 := by rfl

/-- Canonical right group-ring element `∑ b : B, single (P.ofB b) 1` over `ZMod 2`. -/
noncomputable def elemB (P : ProductSubstructure A B) : MonoidAlgebra (ZMod 2) P.UniversalGroup :=
  ∑ b : B, MonoidAlgebra.single (P.ofB b) 1
lemma elemB_def (P : ProductSubstructure A B) :
    P.elemB = ∑ b : B, MonoidAlgebra.single (P.ofB b) 1 := by rfl

/-- Non-degeneracy of the canonical generator maps `P.ofA` and `P.ofB` into `P.UniversalGroup`. -/
def IsNondegenerateGenerators (P : ProductSubstructure A B) : Prop :=
  Function.Injective P.ofA ∧ Function.Injective P.ofB
lemma isNondegenerateGenerators_def (P : ProductSubstructure A B) :
    P.IsNondegenerateGenerators = (Function.Injective P.ofA ∧ Function.Injective P.ofB) := by rfl
@[simp, grind =] theorem isNondegenerateGenerators_iff {P : ProductSubstructure A B} :
    P.IsNondegenerateGenerators ↔ Function.Injective P.ofA ∧ Function.Injective P.ofB := by rfl

/-- Any two vertical edges `(a, b)` and `(a', b')` in a `2`-cell of `P` satisfy
`P.ofA a * P.ofB b = P.ofA a' * P.ofB b'` in `P.UniversalGroup`. -/
theorem ofA_mul_ofB_eq_of_mem_twoCell {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 2) {a a' : A} {b b' : B}
    (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) : P.ofA a * P.ofB b = P.ofA a' * P.ofB b' := by
  by_cases hne : (a, b) = (a', b')
  · rcases Prod.mk.inj hne with ⟨rfl, rfl⟩; rfl
  · have hone : (P.ofA a)⁻¹ * P.ofA a' * P.ofB b' * (P.ofB b)⁻¹ = 1 := by
      simpa only [map_mul, map_inv, ofA, ofB, PresentedGroup.of] using PresentedGroup.one_of_mem
        (mem_universalRelators_iff.mpr (.inl ⟨C, hC, hc, a, a', b, b', h1, h2, hne, rfl⟩))
    calc P.ofA a * P.ofB b
      _ = P.ofA a * ((P.ofA a)⁻¹ * P.ofA a' * P.ofB b' * (P.ofB b)⁻¹) * P.ofB b := by
        rw [hone, mul_one]
      _ = (P.ofA a * (P.ofA a)⁻¹) * (P.ofA a' * P.ofB b') * ((P.ofB b)⁻¹ * P.ofB b) := by
        simp only [mul_assoc]
      _ = P.ofA a' * P.ofB b' := by simp

/-- Every vertical edge `(a, b)` in a `1`-cell of `P` satisfies `P.ofA a * P.ofB b = 1`. -/
theorem ofA_mul_ofB_eq_one_of_mem_oneCell {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 1) {a : A} {b : B} (h1 : (a, b) ∈ C) :
    P.ofA a * P.ofB b = 1 := by
  rw [ofA_apply, ofB_apply]
  simpa only [map_mul, PresentedGroup.of] using
    PresentedGroup.one_of_mem (mem_universalRelators_iff.mpr (.inr ⟨C, hC, hc, a, b, h1, rfl⟩))

private lemma elemA_mul_elemB_eq_sum_cells {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) : P.elemA * P.elemB =
      ∑ C ∈ P.cells, ∑ e ∈ C, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) 1 := by
  classical
  have hbi : P.cells.biUnion id = (Finset.univ : Finset (A × B)) := by
    ext e; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact isFullPartition_iff.mp hfull e
  calc P.elemA * P.elemB
    _ = ∑ e : A × B, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) (1 : ZMod 2) := by
      rw [elemA_def, elemB_def, Fintype.sum_mul_sum]
      simp_rw [MonoidAlgebra.single_mul_single, one_mul]
      exact (Fintype.sum_prod_type fun e : A × B ↦
        MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) (1 : ZMod 2)).symm
    _ = ∑ e ∈ P.cells.biUnion id, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) 1 := by rw [hbi]
    _ = ∑ C ∈ P.cells, ∑ e ∈ C, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) 1 :=
      Finset.sum_biUnion P.pairwiseDisjoint

private lemma sum_twoCell_eq_zero {P : ProductSubstructure A B} {C : Finset (A × B)}
    (hC : C ∈ P.cells) (hc : C.card = 2) :
    (∑ e ∈ C, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) (1 : ZMod 2)) = 0 := by
  classical
  obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hc
  have heq := P.ofA_mul_ofB_eq_of_mem_twoCell hC hc (Finset.mem_insert_self e₁ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
  rw [Finset.sum_pair hne, heq, ← MonoidAlgebra.single_add,
    show (1 + 1 : ZMod 2) = 0 by decide, MonoidAlgebra.single_zero]

/-- For an even full partition `P`, `P.elemA * P.elemB = 0`. -/
theorem elemA_mul_elemB_eq_zero_of_isEven {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (heven : P.IsEven) : P.elemA * P.elemB = 0 := by
  rw [elemA_mul_elemB_eq_sum_cells hfull]
  exact Finset.sum_eq_zero fun C hC ↦ sum_twoCell_eq_zero hC (isEven_iff.mp heven C hC)

/-- For an odd full partition `P`, `P.elemA * P.elemB = 1`. -/
theorem elemA_mul_elemB_eq_one_of_isOdd {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (hodd : P.IsOdd) : P.elemA * P.elemB = 1 := by
  classical
  obtain ⟨⟨C₀, ⟨hC₀, hc₀⟩, huniq⟩, hcards⟩ := isOdd_iff.mp hodd
  rw [elemA_mul_elemB_eq_sum_cells hfull, ← Finset.add_sum_erase _ _ hC₀]
  obtain ⟨e₀, hC₀_eq⟩ := Finset.card_eq_one.mp hc₀
  have h1 : (∑ e ∈ C₀, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) (1 : ZMod 2)) = 1 := by
    rw [hC₀_eq, Finset.sum_singleton, P.ofA_mul_ofB_eq_one_of_mem_oneCell hC₀ hc₀
      (hC₀_eq ▸ Finset.mem_singleton_self e₀), MonoidAlgebra.one_def]
  have hrest : (∑ C ∈ P.cells.erase C₀,
      ∑ e ∈ C, MonoidAlgebra.single (P.ofA e.1 * P.ofB e.2) (1 : ZMod 2)) = 0 :=
    Finset.sum_eq_zero fun C hC ↦
      let ⟨hne, hmem⟩ := Finset.mem_erase.mp hC
      sum_twoCell_eq_zero hmem ((hcards C hmem).resolve_left fun h1' ↦ hne (huniq C ⟨hmem, h1'⟩))
  rw [h1, hrest, add_zero]

private lemma card_support_sum_single_one_of_injective {ι H : Type*} [Fintype ι]
    {f : ι → H} (hf : Function.Injective f) :
    (∑ i : ι, MonoidAlgebra.single (f i) (1 : ZMod 2)).coeff.support.card = Fintype.card ι := by
  classical
  have hsupp : (∑ i : ι, MonoidAlgebra.single (f i) (1 : ZMod 2)).coeff.support =
      Finset.univ.image f := by
    ext g; rw [Finsupp.mem_support_iff, coeff_finset_sum]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hne ↦ by
      by_contra hno; push Not at hno
      exact hne (Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ (hno i h).elim), ?_⟩
    rintro ⟨i₀, rfl⟩
    rw [Finset.sum_congr rfl fun i _ ↦ (by simp [hf.eq_iff] :
      (if f i = f i₀ then (1 : ZMod 2) else 0) = if i = i₀ then 1 else 0)]; simp
  rw [hsupp, Finset.card_image_of_injective _ hf, Finset.card_univ]

/-- Under `P.IsNondegenerateGenerators`, `(P.elemA).coeff.support.card = Fintype.card A`. -/
theorem card_support_elemA {P : ProductSubstructure A B} (hnd : P.IsNondegenerateGenerators) :
    (P.elemA).coeff.support.card = Fintype.card A :=
  P.elemA_def ▸ card_support_sum_single_one_of_injective (isNondegenerateGenerators_iff.mp hnd).1

/-- Under `P.IsNondegenerateGenerators`, `(P.elemB).coeff.support.card = Fintype.card B`. -/
theorem card_support_elemB {P : ProductSubstructure A B} (hnd : P.IsNondegenerateGenerators) :
    (P.elemB).coeff.support.card = Fintype.card B :=
  P.elemB_def ▸ card_support_sum_single_one_of_injective (isNondegenerateGenerators_iff.mp hnd).2

/-- Under `P.IsNondegenerateGenerators` and `1 ≤ Fintype.card A`, `P.elemA ≠ 0`. -/
theorem elemA_ne_zero {P : ProductSubstructure A B} (hnd : P.IsNondegenerateGenerators)
    (hA : 1 ≤ Fintype.card A) : P.elemA ≠ 0 := fun h0 ↦ by
  have hc := P.card_support_elemA hnd
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty] at hc; omega

/-- Under `P.IsNondegenerateGenerators` and `1 ≤ Fintype.card B`, `P.elemB ≠ 0`. -/
theorem elemB_ne_zero {P : ProductSubstructure A B} (hnd : P.IsNondegenerateGenerators)
    (hB : 1 ≤ Fintype.card B) : P.elemB ≠ 0 := fun h0 ↦ by
  have hc := P.card_support_elemB hnd
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty] at hc; omega

private lemma notMem_range_unitsSingle_of_two_le_card_support {H : Type*} [Group H]
    {x : MonoidAlgebra (ZMod 2) H} (hx : 2 ≤ x.coeff.support.card) :
    x ∉ Set.range (fun u : (ZMod 2)ˣ × Hˣ ↦
      (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) H)) := by
  rintro ⟨u, hu⟩; dsimp only at hu
  rw [← hu, MonoidAlgebra.coe_unitsSingle, MonoidAlgebra.coeff_single] at hx
  have hle := (Finset.card_le_card (Finsupp.support_single_subset (a := (u.2 : H))
    (b := (u.1 : ZMod 2)))).trans (Finset.card_singleton _).le
  omega

/-- Under `P.IsNondegenerateGenerators` and `2 ≤ Fintype.card A`, `P.elemA` is not a monomial
unit in `Set.range MonoidAlgebra.unitsSingle`. -/
theorem elemA_notMem_range_unitsSingle {P : ProductSubstructure A B}
    (hnd : P.IsNondegenerateGenerators) (hA : 2 ≤ Fintype.card A) :
    P.elemA ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
      (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) :=
  notMem_range_unitsSingle_of_two_le_card_support (P.card_support_elemA hnd ▸ hA)

/-- Under `P.IsNondegenerateGenerators` and `2 ≤ Fintype.card B`, `P.elemB` is not a monomial
unit in `Set.range MonoidAlgebra.unitsSingle`. -/
theorem elemB_notMem_range_unitsSingle {P : ProductSubstructure A B}
    (hnd : P.IsNondegenerateGenerators) (hB : 2 ≤ Fintype.card B) :
    P.elemB ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
      (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) :=
  notMem_range_unitsSingle_of_two_le_card_support (P.card_support_elemB hnd ▸ hB)

/-- An even full partition `P` with `2 ≤ |A|`, `2 ≤ |B|`, non-degenerate generators, and
torsion-free universal group refutes `Group.KaplanskyZeroDivisorConjecture (ZMod 2)
P.UniversalGroup`. -/
theorem not_kaplanskyZeroDivisorConjecture_of_isEven {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (heven : P.IsEven) (hA : 2 ≤ Fintype.card A)
    (hB : 2 ≤ Fintype.card B) (hnd : P.IsNondegenerateGenerators)
    (htf : IsMulTorsionFree P.UniversalGroup) :
    ¬ Group.KaplanskyZeroDivisorConjecture (ZMod 2) P.UniversalGroup := fun hkz ↦ by
  have : NoZeroDivisors (MonoidAlgebra (ZMod 2) P.UniversalGroup) :=
    (Group.kaplanskyZeroDivisorConjecture_iff.mp hkz) noZeroDivisors_zmod2 htf
  rcases mul_eq_zero.mp (P.elemA_mul_elemB_eq_zero_of_isEven hfull heven) with hA0 | hB0
  exacts [P.elemA_ne_zero hnd (by omega) hA0, P.elemB_ne_zero hnd (by omega) hB0]

/-- An odd full partition `P` with `2 ≤ |A|`, `2 ≤ |B|`, non-degenerate generators, and
torsion-free universal group satisfies `P.elemA * P.elemB = 1` with neither `P.elemA` nor
`P.elemB` trivial, and yields a genuine two-sided non-trivial unit in
`MonoidAlgebra (ZMod 2) P.UniversalGroup`. -/
theorem exists_nontrivial_unit_of_isOdd {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (hodd : P.IsOdd) (hA : 2 ≤ Fintype.card A)
    (hB : 2 ≤ Fintype.card B) (hnd : P.IsNondegenerateGenerators)
    (htf : IsMulTorsionFree P.UniversalGroup) :
    P.elemA * P.elemB = 1 ∧
      P.elemA ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
        (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) ∧
      P.elemB ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
        (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) ∧
      ∃ u : MonoidAlgebra (ZMod 2) P.UniversalGroup, IsUnit u ∧
        u ∉ Set.range (fun v : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
          (MonoidAlgebra.unitsSingle v : MonoidAlgebra (ZMod 2) P.UniversalGroup)) := by
  have hab := P.elemA_mul_elemB_eq_one_of_isOdd hfull hodd
  refine ⟨hab, P.elemA_notMem_range_unitsSingle hnd hA,
    P.elemB_notMem_range_unitsSingle hnd hB, ?_⟩
  by_cases hba : P.elemB * P.elemA = 1
  · exact ⟨P.elemA, ⟨⟨P.elemA, P.elemB, hab, hba⟩, rfl⟩,
      P.elemA_notMem_range_unitsSingle hnd hA⟩
  · let n : MonoidAlgebra (ZMod 2) P.UniversalGroup := (1 - P.elemB * P.elemA) * P.elemA
    have ha_kill : P.elemA * (1 - P.elemB * P.elemA) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, hab, one_mul, sub_self]
    have hnsq : n * n = 0 := by
      calc n * n = (1 - P.elemB * P.elemA) * (P.elemA * (1 - P.elemB * P.elemA)) * P.elemA := by
            simp only [n, mul_assoc]
        _ = 0 := by rw [ha_kill, mul_zero, zero_mul]
    have hn_ne : n ≠ 0 := fun hn0 ↦ hba (sub_eq_zero.mp (by
      have hnb : n * P.elemB = 0 := by rw [hn0, zero_mul]
      rwa [mul_assoc, hab, mul_one] at hnb)).symm
    have hu_sq : (1 + n) * (1 + n) = 1 := by
      calc (1 + n) * (1 + n) = 1 + (n + n) + n * n := by noncomm_ring
        _ = 1 := by rw [add_self_monoidAlgebra_zmod2, hnsq, add_zero, add_zero]
    refine ⟨1 + n, ⟨⟨1 + n, 1 + n, hu_sq, hu_sq⟩, rfl⟩, fun ⟨⟨c, g⟩, hcg⟩ ↦ ?_⟩
    dsimp only at hcg
    have hu_single : 1 + n = MonoidAlgebra.single (g : P.UniversalGroup) 1 := by
      rw [← hcg, MonoidAlgebra.coe_unitsSingle, Subsingleton.elim c 1, Units.val_one]
    have hg_sq : (g : P.UniversalGroup) ^ 2 = 1 :=
      (MonoidAlgebra.single_left_inj (by decide : (1 : ZMod 2) ≠ 0)).mp (by
        rw [sq, ← one_mul (1 : ZMod 2), ← MonoidAlgebra.single_mul_single, ← hu_single, hu_sq,
          MonoidAlgebra.one_def, one_mul])
    have hg1 : (g : P.UniversalGroup) = 1 := by
      by_contra hg_ne; exact isMulTorsionFree_iff_not_isOfFinOrder.mp htf hg_ne
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, hg_sq⟩)
    rw [hg1, ← MonoidAlgebra.one_def] at hu_single
    exact hn_ne (add_left_cancel (hu_single.trans (add_zero 1).symm))

/-- An odd full partition `P` with `2 ≤ |A|`, `2 ≤ |B|`, non-degenerate generators, and
torsion-free universal group refutes surjectivity of `MonoidAlgebra.unitsSingle` on
`MonoidAlgebra (ZMod 2) P.UniversalGroup`. -/
theorem not_unitsSingle_surjective_of_isOdd {P : ProductSubstructure A B}
    (hfull : P.IsFullPartition) (hodd : P.IsOdd) (hA : 2 ≤ Fintype.card A)
    (hB : 2 ≤ Fintype.card B) (hnd : P.IsNondegenerateGenerators)
    (htf : IsMulTorsionFree P.UniversalGroup) :
    ¬ Function.Surjective (MonoidAlgebra.unitsSingle (R := ZMod 2) (M := P.UniversalGroup)) :=
  fun hsurj ↦ by
    obtain ⟨_, _, _, _, ⟨u, rfl⟩, hnot⟩ :=
      P.exists_nontrivial_unit_of_isOdd hfull hodd hA hB hnd htf
    obtain ⟨p, hp⟩ := hsurj u; exact hnot ⟨p, congrArg Units.val hp⟩
end UniversalPresentation
end ProductSubstructure

/-- Explicit `Prop` hypothesis representing the geometric CAT(0) reduction of Mineyev (2024,
Theorem 27; cited as Theorem 16 in `main.tex:620--638`, unpublished manuscript): every valid full
even-or-odd product structure `P` has non-degenerate generators and torsion-free universal group
`P.UniversalGroup`. -/
def Mineyev2024Theorem27Hypothesis.{u, v} : Prop :=
  ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B] (P : ProductSubstructure A B),
    P.IsFullPartition → P.IsEvenOrOdd → P.IsValid →
      P.IsNondegenerateGenerators ∧ IsMulTorsionFree P.UniversalGroup

/-- Unfolding characterization of `Mineyev2024Theorem27Hypothesis`. -/
lemma mineyev2024Theorem27Hypothesis_iff.{u, v} :
    Mineyev2024Theorem27Hypothesis.{u, v} ↔
      ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B] (P : ProductSubstructure A B),
        P.IsFullPartition → P.IsEvenOrOdd → P.IsValid →
          P.IsNondegenerateGenerators ∧ IsMulTorsionFree P.UniversalGroup := by rfl

/-- Conditional on `Mineyev2024Theorem27Hypothesis`, every valid even full partition `P` on finite
types `A, B` with `2 ≤ |A|` and `2 ≤ |B|` refutes `Group.KaplanskyZeroDivisorConjecture`
over `ZMod 2` for `P.UniversalGroup`. -/
theorem ProductSubstructure.not_kaplanskyZeroDivisorConjecture_of_isValid.{u, v}
    (h27 : Mineyev2024Theorem27Hypothesis.{u, v}) {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hfull : P.IsFullPartition) (heven : P.IsEven)
    (hval : P.IsValid) (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    ¬ Group.KaplanskyZeroDivisorConjecture (ZMod 2) P.UniversalGroup :=
  let ⟨hnd, htf⟩ := h27 P hfull (P.isEvenOrOdd_iff.mpr (.inl heven)) hval
  P.not_kaplanskyZeroDivisorConjecture_of_isEven hfull heven hA hB hnd htf

/-- Conditional on `Mineyev2024Theorem27Hypothesis`, every valid odd full partition `P` on finite
types `A, B` with `2 ≤ |A|` and `2 ≤ |B|` yields a non-trivial unit in
`MonoidAlgebra (ZMod 2) P.UniversalGroup`. -/
theorem ProductSubstructure.exists_nontrivial_unit_of_isValid.{u, v}
    (h27 : Mineyev2024Theorem27Hypothesis.{u, v}) {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    {P : ProductSubstructure A B} (hfull : P.IsFullPartition) (hodd : P.IsOdd)
    (hval : P.IsValid) (hA : 2 ≤ Fintype.card A) (hB : 2 ≤ Fintype.card B) :
    P.elemA * P.elemB = 1 ∧
      P.elemA ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
        (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) ∧
      P.elemB ∉ Set.range (fun u : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
        (MonoidAlgebra.unitsSingle u : MonoidAlgebra (ZMod 2) P.UniversalGroup)) ∧
      ∃ u : MonoidAlgebra (ZMod 2) P.UniversalGroup, IsUnit u ∧
        u ∉ Set.range (fun v : (ZMod 2)ˣ × (P.UniversalGroup)ˣ ↦
          (MonoidAlgebra.unitsSingle v : MonoidAlgebra (ZMod 2) P.UniversalGroup)) :=
  let ⟨hnd, htf⟩ := h27 P hfull (P.isEvenOrOdd_iff.mpr (.inr hodd)) hval
  P.exists_nontrivial_unit_of_isOdd hfull hodd hA hB hnd htf

section ExampleTaiko4x4
private def taiko4x4Pair₁ : Fin 8 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (1, 0) | 3 => (0, 2)
  | 4 => (1, 2) | 5 => (0, 3) | 6 => (1, 3) | 7 => (3, 2)
private def taiko4x4Pair₂ : Fin 8 → Fin 4 × Fin 4
  | 0 => (1, 1) | 1 => (2, 2) | 2 => (2, 1) | 3 => (3, 3)
  | 4 => (3, 0) | 5 => (2, 0) | 6 => (3, 1) | 7 => (2, 3)

/-- The eight `2`-cells of the `4 × 4` taiko example indexed by `Fin 8`. -/
def taiko4x4Cell (i : Fin 8) : Finset (Fin 4 × Fin 4) := {taiko4x4Pair₁ i, taiko4x4Pair₂ i}
lemma taiko4x4Cell_def (i : Fin 8) :
    taiko4x4Cell i = match i with
      | 0 => {(0, 0), (1, 1)} | 1 => {(0, 1), (2, 2)} | 2 => {(1, 0), (2, 1)}
      | 3 => {(0, 2), (3, 3)} | 4 => {(1, 2), (3, 0)} | 5 => {(0, 3), (2, 0)}
      | 6 => {(1, 3), (3, 1)} | 7 => {(3, 2), (2, 3)} := by revert i; decide
private lemma taiko4x4Pair_ne (i : Fin 8) : taiko4x4Pair₁ i ≠ taiko4x4Pair₂ i := by
  revert i; decide
@[simp, grind =] theorem card_taiko4x4Cell (i : Fin 8) : (taiko4x4Cell i).card = 2 :=
  Finset.card_pair (taiko4x4Pair_ne i)

/-- Concrete `4 × 4` even full product structure on `Fin 4 × Fin 4` consisting of eight `2`-cells
partitioned into four horizontal color classes. -/
def exampleTaiko4x4 : ProductSubstructure (Fin 4) (Fin 4) where
  cells := Finset.univ.image taiko4x4Cell
  pairwiseDisjoint X hX Y hY hne := by
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hX hY
    obtain ⟨i, rfl⟩ := hX; obtain ⟨j, rfl⟩ := hY
    have hij : i ≠ j := fun h ↦ hne (congrArg taiko4x4Cell h)
    change Disjoint (taiko4x4Cell i) (taiko4x4Cell j); revert i j hij; decide
  nonempty_of_mem C hC := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨taiko4x4Pair₁ i, Finset.mem_insert_self _ _⟩
  disjointVertex C hC := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact isDisjointVertexCell_pair (by revert i; decide) (by revert i; decide)
lemma exampleTaiko4x4_cells_def : exampleTaiko4x4.cells = Finset.univ.image taiko4x4Cell := by rfl
@[simp, grind =] theorem mem_cells_exampleTaiko4x4_iff {C : Finset (Fin 4 × Fin 4)} :
    C ∈ exampleTaiko4x4.cells ↔ ∃ i : Fin 8, taiko4x4Cell i = C := by
  simp [exampleTaiko4x4_cells_def]

/-- `exampleTaiko4x4` is a full partition of `Fin 4 × Fin 4`. -/
theorem isFullPartition_exampleTaiko4x4 : exampleTaiko4x4.IsFullPartition := by
  rw [ProductSubstructure.isFullPartition_iff]
  intro e; simp only [mem_cells_exampleTaiko4x4_iff, exists_exists_eq_and]; revert e; decide

/-- `exampleTaiko4x4` is an even product structure. -/
theorem isEven_exampleTaiko4x4 : exampleTaiko4x4.IsEven := by
  rw [ProductSubstructure.isEven_iff]
  intro C hC; obtain ⟨i, rfl⟩ := mem_cells_exampleTaiko4x4_iff.mp hC; exact card_taiko4x4Cell i

/-- The undirected horizontal graph of `exampleTaiko4x4` on `A = Fin 4` is `⊤`. -/
theorem undirHorizGraphA_exampleTaiko4x4 : exampleTaiko4x4.undirHorizGraphA = ⊤ := by
  ext a a'; simp only [ProductSubstructure.undirHorizGraphA_adj, mem_cells_exampleTaiko4x4_iff,
    exists_exists_eq_and, card_taiko4x4Cell, true_and, SimpleGraph.top_adj]; revert a a'; decide

/-- The undirected horizontal graph of `exampleTaiko4x4` on `B = Fin 4` is `⊤`. -/
theorem undirHorizGraphB_exampleTaiko4x4 : exampleTaiko4x4.undirHorizGraphB = ⊤ := by
  ext b b'; simp only [ProductSubstructure.undirHorizGraphB_adj, mem_cells_exampleTaiko4x4_iff,
    exists_exists_eq_and, card_taiko4x4Cell, true_and, SimpleGraph.top_adj]; revert b b'; decide

/-- No orientation of `exampleTaiko4x4` can direct both `{0, 3}` as `0 → 3` and `{2, 3}` as
`2 → 3` on `Fin 4`, since compatibility across `{(0, 2), (3, 3)}` and `{(3, 2), (2, 3)}` forces
opposite directions at `3`. -/
theorem not_exists_orientation_exampleTaiko4x4_adj_zero_three_two_three :
    ¬ ∃ O : exampleTaiko4x4.Orientation, O.horizA.Adj 0 3 ∧ O.horizA.Adj 2 3 := by
  rintro ⟨O, h03, h23⟩
  have hb23 : O.horizB.Adj 2 3 :=
    (O.compat (mem_cells_exampleTaiko4x4_iff.mpr ⟨3, rfl⟩) (card_taiko4x4Cell 3)
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (by decide)).elim And.right fun ⟨ha, _⟩ ↦
        (O.isOrientationA.isOriented.not_adj_symm h03 ha).elim
  have hb32 : O.horizB.Adj 3 2 :=
    (O.compat (mem_cells_exampleTaiko4x4_iff.mpr ⟨7, rfl⟩) (card_taiko4x4Cell 7)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (Finset.mem_insert_self _ _)
      (by decide)).elim And.right fun ⟨ha, _⟩ ↦
        (O.isOrientationA.isOriented.not_adj_symm h23 ha).elim
  exact O.isOrientationB.isOriented.not_adj_symm hb23 hb32

private abbrev taiko4x4AdjA (a a' : Fin 4) : Prop :=
  (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2) ∨ (a = 0 ∧ a' = 2) ∨
    (a = 0 ∧ a' = 3) ∨ (a = 1 ∧ a' = 3) ∨ (a = 3 ∧ a' = 2)
private abbrev taiko4x4AdjB (b b' : Fin 4) : Prop :=
  (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 0) ∨
    (b = 3 ∧ b' = 0) ∨ (b = 3 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3)
private def taiko4x4CompatBool (i : Fin 8) (a a' b b' : Fin 4) : Bool :=
  !decide ((a, b) = taiko4x4Pair₁ i ∨ (a, b) = taiko4x4Pair₂ i) ||
    !decide ((a', b') = taiko4x4Pair₁ i ∨ (a', b') = taiko4x4Pair₂ i) ||
    decide ((a, b) = (a', b')) || (decide (taiko4x4AdjA a a') && decide (taiko4x4AdjB b b')) ||
    (decide (taiko4x4AdjA a' a) && decide (taiko4x4AdjB b' b))

/-- Compatible orientation on `exampleTaiko4x4` directing `0 → 1`, `1 → 2`, `0 → 2`, `0 → 3`,
`1 → 3`, `3 → 2` on `A = Fin 4` and `0 → 1`, `1 → 2`, `2 → 0`, `3 → 0`, `3 → 1`, `2 → 3` on
`B = Fin 4`. -/
def exampleTaiko4x4Orientation : exampleTaiko4x4.Orientation where
  horizA := ⟨taiko4x4AdjA⟩
  horizB := ⟨taiko4x4AdjB⟩
  isOrientationA := by
    rw [undirHorizGraphA_exampleTaiko4x4, Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    exact ⟨by
      ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      revert x y; decide,
      by
      ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
        SimpleGraph.top_adj]
      revert x y; decide⟩
  isOrientationB := by
    rw [undirHorizGraphB_exampleTaiko4x4, Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    exact ⟨by
      ext x y; simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj]
      revert x y; decide,
      by
      ext x y; simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj,
        SimpleGraph.top_adj]
      revert x y; decide⟩
  compat C hC _ a a' b b' h1 h2 hne := by
    have hdec : ∀ (i : Fin 8) (a a' b b' : Fin 4), taiko4x4CompatBool i a a' b b' = true := by
      decide
    obtain ⟨i, rfl⟩ := mem_cells_exampleTaiko4x4_iff.mp hC
    have h1' : (a, b) = taiko4x4Pair₁ i ∨ (a, b) = taiko4x4Pair₂ i := by
      simpa [taiko4x4Cell] using h1
    have h2' : (a', b') = taiko4x4Pair₁ i ∨ (a', b') = taiko4x4Pair₂ i := by
      simpa [taiko4x4Cell] using h2
    simpa [taiko4x4CompatBool, h1', h2', hne] using hdec i a a' b b'

@[simp, grind =] theorem exampleTaiko4x4Orientation_horizA_adj (a a' : Fin 4) :
    exampleTaiko4x4Orientation.horizA.Adj a a' ↔
      (a = 0 ∧ a' = 1) ∨ (a = 1 ∧ a' = 2) ∨ (a = 0 ∧ a' = 2) ∨
        (a = 0 ∧ a' = 3) ∨ (a = 1 ∧ a' = 3) ∨ (a = 3 ∧ a' = 2) := by rfl
@[simp, grind =] theorem exampleTaiko4x4Orientation_horizB_adj (b b' : Fin 4) :
    exampleTaiko4x4Orientation.horizB.Adj b b' ↔
      (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 2) ∨ (b = 2 ∧ b' = 0) ∨
        (b = 3 ∧ b' = 0) ∨ (b = 3 ∧ b' = 1) ∨ (b = 2 ∧ b' = 3) := by rfl

/-- `exampleTaiko4x4` is orientable. -/
theorem isOrientable_exampleTaiko4x4 : exampleTaiko4x4.IsOrientable :=
  ⟨exampleTaiko4x4Orientation⟩

/-- The underlying horizontal extended girth of `exampleTaiko4x4Orientation` equals `3`. -/
theorem ugirth_horizAB_exampleTaiko4x4Orientation :
    ugirth exampleTaiko4x4Orientation.horizAB = 3 := by
  have hcard : (3 : ℕ∞) ≤ ENat.card (Fin 4) := by
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_ofNat]; decide
  rw [exampleTaiko4x4Orientation.ugirth_horizAB, undirHorizGraphA_exampleTaiko4x4,
    undirHorizGraphB_exampleTaiko4x4, SimpleGraph.egirth_top hcard, min_self]

private def taiko4x4SymColorA (e : Sym2 (Fin 4)) : Fin 4 :=
  if e = s(0, 1) ∨ e = s(1, 2) then 0 else if e = s(0, 2) then 1 else if e = s(1, 3) then 2 else 3
private def taiko4x4SymColorB (e : Sym2 (Fin 4)) : Fin 4 :=
  if e = s(0, 1) then 0 else if e = s(0, 3) ∨ e = s(1, 2) then 1
  else if e = s(0, 2) ∨ e = s(1, 3) then 2 else 3
private def taiko4x4RawColor : exampleTaiko4x4.HorizEdge → Fin 4
  | Sum.inl e => taiko4x4SymColorA e.1 | Sum.inr e => taiko4x4SymColorB e.1
private def taiko4x4ColorCellBool (i : Fin 8) (a a' b b' : Fin 4) : Bool :=
  !decide ((a, b) = taiko4x4Pair₁ i ∨ (a, b) = taiko4x4Pair₂ i) ||
    !decide ((a', b') = taiko4x4Pair₁ i ∨ (a', b') = taiko4x4Pair₂ i) ||
    decide ((a, b) = (a', b')) || decide (taiko4x4SymColorA s(a, a') = taiko4x4SymColorB s(b, b'))

private lemma taiko4x4RawColor_eq_of_eqvGen {e₁ e₂ : exampleTaiko4x4.HorizEdge}
    (h : Relation.EqvGen exampleTaiko4x4.CellLinked e₁ e₂) :
    taiko4x4RawColor e₁ = taiko4x4RawColor e₂ := by
  have hdec : ∀ (i : Fin 8) (a a' b b' : Fin 4), taiko4x4ColorCellBool i a a' b b' = true := by
    decide
  have hstep_eq {C : Finset (Fin 4 × Fin 4)} (hC : C ∈ exampleTaiko4x4.cells) {a a' b b' : Fin 4}
      (h1 : (a, b) ∈ C) (h2 : (a', b') ∈ C) (hne : (a, b) ≠ (a', b')) :
      taiko4x4SymColorA s(a, a') = taiko4x4SymColorB s(b, b') := by
    obtain ⟨i, rfl⟩ := mem_cells_exampleTaiko4x4_iff.mp hC
    have h1' : (a, b) = taiko4x4Pair₁ i ∨ (a, b) = taiko4x4Pair₂ i := by
      simpa [taiko4x4Cell] using h1
    have h2' : (a', b') = taiko4x4Pair₁ i ∨ (a', b') = taiko4x4Pair₂ i := by
      simpa [taiko4x4Cell] using h2
    simpa [taiko4x4ColorCellBool, h1', h2', hne] using hdec i a a' b b'
  induction h with
  | rel _ _ hstep =>
    rw [ProductSubstructure.cellLinked_def] at hstep
    rcases hstep with ⟨_, _, _, _, _, hC, _, h1, h2, hne, rfl, rfl⟩ |
        ⟨_, _, _, _, _, hC, _, h1, h2, hne, rfl, rfl⟩
    exacts [hstep_eq hC h1 h2 hne, (hstep_eq hC h1 h2 hne).symm]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private def taiko4x4FromColor : exampleTaiko4x4.Color → Fin 4 :=
  Quotient.lift taiko4x4RawColor fun _ _ ↦ taiko4x4RawColor_eq_of_eqvGen
private lemma adjA_taiko4x4 {a a' : Fin 4} (h : a ≠ a') :
    exampleTaiko4x4.undirHorizGraphA.Adj a a' := by
  rwa [undirHorizGraphA_exampleTaiko4x4, SimpleGraph.top_adj]
private lemma adjB_taiko4x4 {b b' : Fin 4} (h : b ≠ b') :
    exampleTaiko4x4.undirHorizGraphB.Adj b b' := by
  rwa [undirHorizGraphB_exampleTaiko4x4, SimpleGraph.top_adj]
private def taiko4x4ToColor : Fin 4 → exampleTaiko4x4.Color
  | 0 => exampleTaiko4x4.colorMap (.inr ⟨s(0, 1), adjB_taiko4x4 (by decide)⟩)
  | 1 => exampleTaiko4x4.colorMap (.inl ⟨s(0, 2), adjA_taiko4x4 (by decide)⟩)
  | 2 => exampleTaiko4x4.colorMap (.inl ⟨s(1, 3), adjA_taiko4x4 (by decide)⟩)
  | 3 => exampleTaiko4x4.colorMap (.inr ⟨s(2, 3), adjB_taiko4x4 (by decide)⟩)

private lemma colorMap_taiko4x4Cell (i : Fin 8) :
    let p₁ := taiko4x4Pair₁ i; let p₂ := taiko4x4Pair₂ i
    have hm : taiko4x4Cell i ∈ exampleTaiko4x4.cells := mem_cells_exampleTaiko4x4_iff.mpr ⟨i, rfl⟩
    have h1 : p₁ ∈ taiko4x4Cell i := Finset.mem_insert_self _ _
    have h2 : p₂ ∈ taiko4x4Cell i := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exampleTaiko4x4.colorMap (.inl ⟨s(p₁.1, p₂.1),
        ⟨p₁.2, p₂.2, _, hm, card_taiko4x4Cell i, h1, h2, taiko4x4Pair_ne i⟩⟩) =
      exampleTaiko4x4.colorMap (.inr ⟨s(p₁.2, p₂.2),
        ⟨p₁.1, p₂.1, _, hm, card_taiko4x4Cell i, h1, h2, taiko4x4Pair_ne i⟩⟩) :=
  exampleTaiko4x4.colorMap_inl_eq_inr_of_mem_cell (mem_cells_exampleTaiko4x4_iff.mpr ⟨i, rfl⟩)
    (card_taiko4x4Cell i) (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (taiko4x4Pair_ne i)

private lemma sym2_fin4_ne_cases {x y : Fin 4} (hne : x ≠ y) :
    s(x, y) = s(0, 1) ∨ s(x, y) = s(1, 2) ∨ s(x, y) = s(0, 2) ∨
      s(x, y) = s(1, 3) ∨ s(x, y) = s(0, 3) ∨ s(x, y) = s(2, 3) := by revert x y hne; decide

private lemma taiko4x4_left_inv (c : exampleTaiko4x4.Color) :
    taiko4x4ToColor (taiko4x4FromColor c) = c := by
  induction c using Quotient.ind with | _ e =>
  change taiko4x4ToColor (taiko4x4RawColor e) = exampleTaiko4x4.colorMap e
  let cm := colorMap_taiko4x4Cell
  have eqA {u v x y : Fin 4} {h₁ : exampleTaiko4x4.undirHorizGraphA.Adj u v}
      {h₂ : exampleTaiko4x4.undirHorizGraphA.Adj x y} (he : s(u, v) = s(x, y)) :=
    congrArg (exampleTaiko4x4.colorMap ∘ Sum.inl) (Subtype.ext he : (⟨s(u, v), h₁⟩ : _) = ⟨_, h₂⟩)
  have eqB {u v x y : Fin 4} {h₁ : exampleTaiko4x4.undirHorizGraphB.Adj u v}
      {h₂ : exampleTaiko4x4.undirHorizGraphB.Adj x y} (he : s(u, v) = s(x, y)) :=
    congrArg (exampleTaiko4x4.colorMap ∘ Sum.inr) (Subtype.ext he : (⟨s(u, v), h₁⟩ : _) = ⟨_, h₂⟩)
  have sc (j : Fin 4) {k : Fin 4} {r : exampleTaiko4x4.Color} (hk : k = j)
      (hr : taiko4x4ToColor j = r) : taiko4x4ToColor k = r :=
    (congrArg taiko4x4ToColor hk).trans hr
  rcases e with ⟨eA, heA⟩ | ⟨eB, heB⟩
  · induction eA using Sym2.ind with | h a a' =>
    change taiko4x4ToColor (taiko4x4SymColorA s(a, a')) =
      exampleTaiko4x4.colorMap (.inl ⟨s(a, a'), heA⟩)
    have hneA : a ≠ a' := (by rwa [SimpleGraph.mem_edgeSet] at heA :
      exampleTaiko4x4.undirHorizGraphA.Adj a a').ne
    rcases sym2_fin4_ne_cases hneA with h | h | h | h | h | h
    · exact sc 0 (by rw [h]; decide) ((eqB rfl).trans ((cm 0).symm.trans (eqA h.symm)))
    · exact sc 0 (by rw [h]; decide) ((eqB rfl).trans ((cm 2).symm.trans (eqA h.symm)))
    · exact sc 1 (by rw [h]; decide) (eqA h.symm)
    · exact sc 2 (by rw [h]; decide) (eqA h.symm)
    · exact sc 3 (by rw [h]; decide) ((eqB rfl).trans ((cm 3).symm.trans (eqA h.symm)))
    · exact sc 3 (by rw [h]; decide)
        ((eqB rfl).trans ((cm 7).symm.trans (eqA (Sym2.eq_swap.trans h.symm))))
  · induction eB using Sym2.ind with | h b b' =>
    change taiko4x4ToColor (taiko4x4SymColorB s(b, b')) =
      exampleTaiko4x4.colorMap (.inr ⟨s(b, b'), heB⟩)
    have hneB : b ≠ b' := (by rwa [SimpleGraph.mem_edgeSet] at heB :
      exampleTaiko4x4.undirHorizGraphB.Adj b b').ne
    rcases sym2_fin4_ne_cases hneB with h | h | h | h | h | h
    · exact sc 0 (by rw [h]; decide) (eqB h.symm)
    · exact sc 1 (by rw [h]; decide) ((eqA rfl).trans ((cm 1).trans (eqB h.symm)))
    · exact sc 2 (by rw [h]; decide)
        ((eqA rfl).trans ((cm 4).trans (eqB (Sym2.eq_swap.trans h.symm))))
    · exact sc 2 (by rw [h]; decide)
        ((eqA rfl).trans ((cm 6).trans (eqB (Sym2.eq_swap.trans h.symm))))
    · exact sc 1 (by rw [h]; decide)
        ((eqA rfl).trans ((cm 5).trans (eqB (Sym2.eq_swap.trans h.symm))))
    · exact sc 3 (by rw [h]; decide) (eqB h.symm)

/-- Explicit bijection between horizontal edge color classes of `exampleTaiko4x4` and `Fin 4`
(`0 = orange`, `1 = green`, `2 = purple`, `3 = blue`). -/
def exampleTaiko4x4ColorEquiv : exampleTaiko4x4.Color ≃ Fin 4 :=
  ⟨taiko4x4FromColor, taiko4x4ToColor, taiko4x4_left_inv, fun i ↦ by
    rcases i with ⟨_ | _ | _ | _ | _, _⟩ <;> first | rfl | omega⟩

private lemma exampleTaiko4x4ColorEquiv_colorMap (e : exampleTaiko4x4.HorizEdge) :
    exampleTaiko4x4ColorEquiv (exampleTaiko4x4.colorMap e) = taiko4x4RawColor e := rfl

/-- `exampleTaiko4x4` has exactly `4` horizontal edge color classes. -/
theorem numColors_exampleTaiko4x4 : exampleTaiko4x4.numColors = 4 := by
  rw [ProductSubstructure.numColors_def, Fintype.card_congr exampleTaiko4x4ColorEquiv,
    Fintype.card_fin]

private def middleDirBool : MiddleDir → Bool | .inDir => false | .outDir => true
private def taiko4x4ArcTag : (Fin 4 ⊕ Fin 4) → (Fin 4 ⊕ Fin 4) → Option (Fin 4 × Bool)
  | .inl a, .inl a' =>
    if taiko4x4AdjA a a' then some (taiko4x4SymColorA s(a, a'), true)
    else if taiko4x4AdjA a' a then some (taiko4x4SymColorA s(a', a), false) else none
  | .inr b, .inr b' =>
    if taiko4x4AdjB b b' then some (taiko4x4SymColorB s(b, b'), true)
    else if taiko4x4AdjB b' b then some (taiko4x4SymColorB s(b', b), false) else none
  | _, _ => none

private lemma hasIncidentArcTag_exampleTaiko4x4_imp {v w : Fin 4 ⊕ Fin 4}
    {m : exampleTaiko4x4.MiddleVert}
    (ht : exampleTaiko4x4Orientation.HasIncidentArcTag v w m) :
    taiko4x4ArcTag v w = some (exampleTaiko4x4ColorEquiv m.1, middleDirBool m.2) := by
  rcases v with a | b <;> rcases w with a' | b' <;> rcases m with ⟨_, _ | _⟩
  · rcases ht with ⟨_, hadj, rfl⟩
    have hnot := exampleTaiko4x4Orientation.isOrientationA.isOriented.not_adj_symm hadj
    change taiko4x4ArcTag (.inl a) (.inl a') = some (taiko4x4SymColorA s(a', a), false)
    rw [exampleTaiko4x4Orientation_horizA_adj] at hadj hnot
    simp [taiko4x4ArcTag, taiko4x4AdjA, hnot, hadj]
  · rcases ht with ⟨_, hadj, rfl⟩
    change taiko4x4ArcTag (.inl a) (.inl a') = some (taiko4x4SymColorA s(a, a'), true)
    rw [exampleTaiko4x4Orientation_horizA_adj] at hadj; simp [taiko4x4ArcTag, taiko4x4AdjA, hadj]
  all_goals try exact ht.elim
  · rcases ht with ⟨_, hadj, rfl⟩
    have hnot := exampleTaiko4x4Orientation.isOrientationB.isOriented.not_adj_symm hadj
    change taiko4x4ArcTag (.inr b) (.inr b') = some (taiko4x4SymColorB s(b', b), false)
    rw [exampleTaiko4x4Orientation_horizB_adj] at hadj hnot
    simp [taiko4x4ArcTag, taiko4x4AdjB, hnot, hadj]
  · rcases ht with ⟨_, hadj, rfl⟩
    change taiko4x4ArcTag (.inr b) (.inr b') = some (taiko4x4SymColorB s(b, b'), true)
    rw [exampleTaiko4x4Orientation_horizB_adj] at hadj; simp [taiko4x4ArcTag, taiko4x4AdjB, hadj]

/-- `exampleTaiko4x4Orientation` satisfies the no-fold condition. -/
theorem hasNoFold_exampleTaiko4x4Orientation : exampleTaiko4x4Orientation.HasNoFold := by
  rw [ProductSubstructure.Orientation.hasNoFold_iff_arcTag_inj]
  have hdec : ∀ v w₁ w₂ : Fin 4 ⊕ Fin 4, ∀ t : Fin 4 × Bool,
      taiko4x4ArcTag v w₁ = some t → taiko4x4ArcTag v w₂ = some t → w₁ = w₂ := by decide
  exact fun _ _ _ m ht₁ ht₂ ↦ hdec _ _ _ (exampleTaiko4x4ColorEquiv m.1, middleDirBool m.2)
    (hasIncidentArcTag_exampleTaiko4x4_imp ht₁) (hasIncidentArcTag_exampleTaiko4x4_imp ht₂)

/-- `exampleTaiko4x4` admits a fold-free compatible orientation. -/
theorem satisfiesT2_exampleTaiko4x4 : exampleTaiko4x4.SatisfiesT2 :=
  ⟨exampleTaiko4x4Orientation, hasNoFold_exampleTaiko4x4Orientation⟩

private def taiko4x4HasTagPair (t₁ t₂ : Fin 4 × Bool) (v u₁ u₂ : Fin 4 ⊕ Fin 4) : Bool :=
  decide (u₁ ≠ u₂) && decide (taiko4x4ArcTag v u₁ = some t₁) &&
    decide (taiko4x4ArcTag v u₂ = some t₂)
private def taiko4x4NoOtherVert (t₁ t₂ : Fin 4 × Bool) (v₁ : Fin 4 ⊕ Fin 4) : Bool :=
  decide (∀ v₂ u₁ u₂ : Fin 4 ⊕ Fin 4, taiko4x4HasTagPair t₁ t₂ v₂ u₁ u₂ = true → v₁ = v₂)

/-- `exampleTaiko4x4Orientation` satisfies the no-pattern condition. -/
theorem hasNoPattern_exampleTaiko4x4Orientation : exampleTaiko4x4Orientation.HasNoPattern := by
  rw [ProductSubstructure.Orientation.hasNoPattern_def]
  have hdec : ∀ (t₁ t₂ : Fin 4 × Bool) (v₁ w₁ w₂ : Fin 4 ⊕ Fin 4),
      taiko4x4HasTagPair t₁ t₂ v₁ w₁ w₂ = true → taiko4x4NoOtherVert t₁ t₂ v₁ = true := by decide
  let tagOf (m : exampleTaiko4x4.MiddleVert) : Fin 4 × Bool :=
    (exampleTaiko4x4ColorEquiv m.1, middleDirBool m.2)
  intro v₁ v₂ p ⟨w₁, w₂, hw, m₁, m₂, hp₁, ht₁, ht₂⟩ ⟨u₁, u₂, hu, n₁, n₂, hp₂, hs₁, hs₂⟩
  have h1 := of_decide_eq_true (hdec (tagOf m₁) (tagOf m₂) v₁ w₁ w₂ (by
    simp [taiko4x4HasTagPair, tagOf, hw, hasIncidentArcTag_exampleTaiko4x4_imp ht₁,
      hasIncidentArcTag_exampleTaiko4x4_imp ht₂]))
  rcases Sym2.eq_iff.mp (hp₁.symm.trans hp₂) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h1 v₂ u₁ u₂ (by simp [taiko4x4HasTagPair, tagOf, hu,
      hasIncidentArcTag_exampleTaiko4x4_imp hs₁, hasIncidentArcTag_exampleTaiko4x4_imp hs₂])
  · exact h1 v₂ u₂ u₁ (by simp [taiko4x4HasTagPair, tagOf, hu.symm,
      hasIncidentArcTag_exampleTaiko4x4_imp hs₂, hasIncidentArcTag_exampleTaiko4x4_imp hs₁])

private lemma bipartite_egirth_le_six {U W : Type*} {G : SimpleGraph (U ⊕ W)}
    {u₀ u₁ u₂ : U} {m₀ m₁ m₂ : W} (hu01 : u₀ ≠ u₁) (hu02 : u₀ ≠ u₂) (hu12 : u₁ ≠ u₂)
    (hm01 : m₀ ≠ m₁) (hm02 : m₀ ≠ m₂) (hm12 : m₁ ≠ m₂)
    (h1 : G.Adj (.inl u₀) (.inr m₀)) (h2 : G.Adj (.inr m₀) (.inl u₁))
    (h3 : G.Adj (.inl u₁) (.inr m₁)) (h4 : G.Adj (.inr m₁) (.inl u₂))
    (h5 : G.Adj (.inl u₂) (.inr m₂)) (h6 : G.Adj (.inr m₂) (.inl u₀)) : G.egirth ≤ 6 := by
  let w : G.Walk (.inl u₀) (.inl u₀) :=
    .cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 (.cons h6 .nil)))))
  have hw : w.IsCycle :=
    { edges_nodup := by simp [w, hu01, hu02, hu12, hu01.symm, hu02.symm, hm01, hm02, hm12]
      ne_nil := by simp [w]
      support_nodup := by simp [w, hu12, hu01.symm, hu02.symm, hm01, hm02, hm12] }
  simpa [w] using hw.egirth_le_length

/-- The middle-link simple graph of `exampleTaiko4x4Orientation` has extended girth `6`. -/
theorem egirth_middleLink_exampleTaiko4x4Orientation :
    exampleTaiko4x4Orientation.middleLink.egirth = 6 := by
  refine le_antisymm ?_ (hasNoFold_exampleTaiko4x4Orientation.hasNoPattern_iff_six_le_egirth.mp
    hasNoPattern_exampleTaiko4x4Orientation)
  let hA := exampleTaiko4x4Orientation_horizA_adj
  let hB := exampleTaiko4x4Orientation_horizB_adj
  have hcolA {a a' : Fin 4} (h : exampleTaiko4x4.undirHorizGraphA.Adj a a') (i : Fin 4)
      (hi : taiko4x4SymColorA s(a, a') = i) :
      exampleTaiko4x4.colorMap (.inl ⟨s(a, a'), h⟩) = exampleTaiko4x4ColorEquiv.symm i :=
    exampleTaiko4x4ColorEquiv.injective
      (by simp [exampleTaiko4x4ColorEquiv_colorMap, taiko4x4RawColor, hi])
  have hcolB {b b' : Fin 4} (h : exampleTaiko4x4.undirHorizGraphB.Adj b b') (i : Fin 4)
      (hi : taiko4x4SymColorB s(b, b') = i) :
      exampleTaiko4x4.colorMap (.inr ⟨s(b, b'), h⟩) = exampleTaiko4x4ColorEquiv.symm i :=
    exampleTaiko4x4ColorEquiv.injective
      (by simp [exampleTaiko4x4ColorEquiv_colorMap, taiko4x4RawColor, hi])
  have hneC {i j : Fin 4} (hij : i ≠ j) {d₁ d₂ : MiddleDir} :
      (exampleTaiko4x4ColorEquiv.symm i, d₁) ≠ (exampleTaiko4x4ColorEquiv.symm j, d₂) :=
    fun h ↦ hij (exampleTaiko4x4ColorEquiv.symm.injective (Prod.mk.inj h).1)
  exact bipartite_egirth_le_six (u₀ := .inl 0) (u₁ := .inr 1) (u₂ := .inl 3)
    (m₀ := (exampleTaiko4x4ColorEquiv.symm 1, .outDir))
    (m₁ := (exampleTaiko4x4ColorEquiv.symm 2, .inDir))
    (m₂ := (exampleTaiko4x4ColorEquiv.symm 3, .outDir))
    (by decide) (by decide) (by decide) (hneC (by decide)) (hneC (by decide)) (hneC (by decide))
    ⟨2, adjA_taiko4x4 (by decide), (hA 0 2).mpr (by decide), hcolA _ 1 (by decide)⟩
    ⟨2, adjB_taiko4x4 (by decide), (hB 1 2).mpr (by decide), hcolB _ 1 (by decide)⟩
    ⟨3, adjB_taiko4x4 (by decide), (hB 3 1).mpr (by decide), hcolB _ 2 (by decide)⟩
    ⟨1, adjA_taiko4x4 (by decide), (hA 1 3).mpr (by decide), hcolA _ 2 (by decide)⟩
    ⟨2, adjA_taiko4x4 (by decide), (hA 3 2).mpr (by decide), hcolA _ 3 (by decide)⟩
    ⟨3, adjA_taiko4x4 (by decide), (hA 0 3).mpr (by decide), hcolA _ 3 (by decide)⟩

/-- The middle-link simple graph of `exampleTaiko4x4Orientation` has extended half-girth `3`. -/
theorem halfGirth_middleLink_exampleTaiko4x4Orientation :
    halfGirth exampleTaiko4x4Orientation.middleLink = 3 :=
  le_antisymm
    (halfGirth_le_natCast_iff.mpr (by rw [egirth_middleLink_exampleTaiko4x4Orientation]; rfl))
    (natCast_le_halfGirth_iff.mpr (by rw [egirth_middleLink_exampleTaiko4x4Orientation]; rfl))

/-- `exampleTaiko4x4Orientation` achieves girth pair `(3, 3)`. -/
theorem hasGirthPair_exampleTaiko4x4Orientation :
    exampleTaiko4x4Orientation.HasGirthPair 3 3 := by
  rw [ProductSubstructure.Orientation.hasGirthPair_def,
    ugirth_horizAB_exampleTaiko4x4Orientation, halfGirth_middleLink_exampleTaiko4x4Orientation]
  exact ⟨le_rfl, le_rfl⟩

/-- `exampleTaiko4x4` satisfies orientability, no-fold, and no-pattern with girth pair `(3, 3)`,
but fails the triple-girth condition (`¬ exampleTaiko4x4.IsValid`). -/
theorem not_isValid_exampleTaiko4x4 : ¬ exampleTaiko4x4.IsValid := by
  rintro ⟨O, _, _, htg⟩
  have htg' := (O.hasTripleGirth_iff exampleTaiko4x4Orientation).mp htg
  rw [ProductSubstructure.Orientation.hasTripleGirth_def,
    ProductSubstructure.Orientation.hasGirthPair_def,
    ProductSubstructure.Orientation.hasGirthPair_def,
    ProductSubstructure.Orientation.hasGirthPair_def,
    ugirth_horizAB_exampleTaiko4x4Orientation,
    halfGirth_middleLink_exampleTaiko4x4Orientation] at htg'
  rcases htg' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
  exacts [absurd (Nat.cast_le.mp h : 6 ≤ 3) (by decide),
    absurd (Nat.cast_le.mp h : 4 ≤ 3) (by decide), absurd (Nat.cast_le.mp h : 6 ≤ 3) (by decide)]
end ExampleTaiko4x4

end Papers.arxiv_2501_07646
