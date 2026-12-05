module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleks Kleyn, "Continuous Group of
   Transformations", arXiv:2510.15925 (v1), https://arxiv.org/abs/2510.15925. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Algebra.Field.Opposite
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Ring.Associator
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssociative.Division

/-!
# Linear Algebra over Rings and Division Algebras (Chapter 3, Sections 3.1-3.6)

Formalization of Chapter 3, Sections 3.1-3.6 of Aleks Kleyn, *Continuous Group of Transformations*
(`arXiv:2510.15925v1`): modules over commutative rings, generating sets, quasibases, bases,
column/row coordinate types, semilinear and linear maps, categorical products and tensor products
of modules, nonassociative and division algebras (including the repaired scalar-embedding theorem),
and left/right vector spaces over associative division algebras.

## Main declarations

- Section 3.1: `IsEffectiveModule`, `moduleOfEndHom`, `LinearCombination`,
  `ModuleGeneratingSet`, `ModuleQuasibasis`, `ModuleBasis`, `quasibasisRelSubmodule`,
  `quasibasis_iff`, `linearly_depends_on_rest`, `quasibasis_linear_dependence`,
  `coordinates_of_vector_with_linear_dependence`, `basis_of_quasibasis`,
  `vectorSpace_exists_basis`, `coordinates_of_vector`, `ColVec`, `RowVec`, `colVecLinearEquiv`,
  `rowVecLinearEquiv`, `colOfBasis`, `rowOfBasis`, `vector_eq_sum_colOfBasis`,
  `vector_eq_sum_rowOfBasis`.
- Section 3.2: `semilinearMap_iff_repMorphism`, `semilinearMap_props`, `linearMap_module`,
  `endAlgebra`, `ker_eq_setOf_map_eq_zero`.
- Section 3.3: `prod_universal`, `tensorProduct_universal`, `tensorProduct_span_tmul`,
  `tensorProduct_eq_sum_tmul`.
- Section 3.4: `algCommutator`, `algAssociator`, `AlgNucleus`, `AlgCenter`, `IsDivisionAlgebra`,
  `alg_distributive`, `bilinAlg_distributive`, `alg_unit_unique`, `alg_commutative_iff`,
  `alg_associative_iff`, `assoc_cocycle`, `algNucleus_add_mem`, `algNucleus_neg_mem`,
  `algNucleus_mul_mem`, `algNucleus_mul_assoc`, `algCenter_comm_assoc`,
  `existsUnique_one_of_isDivisionAlgebra`, `scalarCenterHom`, `scalarCenterHom_injective`,
  `division_mul_left_cancel`, `division_mul_right_cancel`.
- Sections 3.5-3.6: `left_module_properties`, `left_smul_comm_algebra`, `left_submodule_closed`,
  `left_linearly_depends_on_rest`, `left_quasibasis_is_basis`, `left_basis_exists`,
  `left_coords_unique`, `right_module_properties`, `right_smul_comm_algebra`,
  `right_submodule_closed`, `right_linearly_depends_on_rest`, `right_quasibasis_is_basis`,
  `right_basis_exists`, `right_coords_unique`.

## Formalization notes

- Section 3.3 (`Tensor Product of Modules`): the source refers to `V₁ ⊗[D] V₂` as the categorical
  product of modules; `V₁ × V₂` is the categorical product of linear maps (`prod_universal`),
  while `V₁ ⊗[D] V₂` classifies bilinear maps (`tensorProduct_universal`).
- Section 3.4 (`division algebra has unit`): for nonassociative division algebras a solution to
  `a * x = a` depends on `a`; a unique global unit follows under associativity
  (`existsUnique_one_of_isDivisionAlgebra`).
- Section 3.4 (`division D algebra, ring D is the field`): `D` need not be a field in general
  (e.g. `D = ℤ, A = ℚ`). Over any commutative ring `D` with effective scalar action
  (`IsEffectiveModule D A`), `scalarCenterHom_injective` proves `d ↦ d • (1 : A)` injects `D`
  into `AlgCenter D A`, and `noZeroDivisors_of_isDivisionAlgebra` proves `NoZeroDivisors D`.
-/

@[expose] public section

namespace Papers.arxiv_2510_15925

open Function Set Submodule
open scoped TensorProduct

/-! ### Section 3.1: Modules over a Commutative Ring, Quasibases, Bases, and Coordinates -/

section ModuleTheory

variable {D A V : Type*}

/-- A `D`-module `V` is *effective* (faithful) if only `0 : D` annihilates every vector. -/
def IsEffectiveModule (D V : Type*) [Semiring D] [AddCommMonoid V] [Module D V] : Prop :=
  ∀ d : D, (∀ v : V, d • v = 0) → d = 0

@[simp, grind =]
theorem isEffectiveModule_iff [Semiring D] [AddCommMonoid V] [Module D V] :
    IsEffectiveModule D V ↔ ∀ d : D, (∀ v : V, d • v = 0) → d = 0 := Iff.rfl

/-- Effective modules correspond to injective `Module.toAddMonoidEnd D V`. -/
theorem isEffectiveModule_iff_injective_toAddMonoidEnd [Ring D] [AddCommGroup V] [Module D V] :
    IsEffectiveModule D V ↔ Function.Injective (Module.toAddMonoidEnd D V) := by
  refine ⟨fun h d₁ d₂ hd ↦ sub_eq_zero.mp (h (d₁ - d₂) fun v ↦ ?_), fun hinj d hd ↦ hinj ?_⟩
  · have hv : d₁ • v = d₂ • v := congrArg (fun f : AddMonoid.End V ↦ f v) hd
    rw [sub_smul, hv, sub_self]
  · rw [map_zero]; ext v; exact hd v

/-- An effective module over a ring is equivalent to Mathlib's `FaithfulSMul D V`. -/
theorem isEffectiveModule_iff_faithfulSMul [Ring D] [AddCommGroup V] [Module D V] :
    IsEffectiveModule D V ↔ FaithfulSMul D V := by
  refine ⟨fun h ↦ ⟨fun heq ↦ isEffectiveModule_iff_injective_toAddMonoidEnd.mp h ?_⟩,
    fun h d hd ↦ @FaithfulSMul.eq_of_smul_eq_smul D V _ h d 0 fun v ↦ ?_⟩
  · ext v; exact heq v
  · rw [zero_smul]; exact hd v

/-- Construct a `Module D V` structure from a ring homomorphism `φ : D →+* AddMonoid.End V`. -/
@[instance_reducible]
def moduleOfEndHom (D V : Type*) [Semiring D] [AddCommMonoid V]
    (φ : D →+* AddMonoid.End V) : Module D V := Module.compHom V φ

/-- Recovering `Module.toAddMonoidEnd` from `moduleOfEndHom` returns `φ`. -/
theorem toAddMonoidEnd_moduleOfEndHom (D V : Type*) [Semiring D] [AddCommMonoid V]
    (φ : D →+* AddMonoid.End V) :
    @Module.toAddMonoidEnd D V _ _ (moduleOfEndHom D V φ) = φ :=
  RingHom.ext fun _ ↦ AddMonoidHom.ext fun _ ↦ rfl

/-- Module action properties (`definition of A module, property`). -/
theorem module_axioms [CommRing D] [AddCommGroup V] [Module D V] (p q : D) (v w : V) :
    v + w = w + v ∧ (p * q) • v = p • (q • v) ∧
      (p • (v + w) = p • v + p • w ∧ (p + q) • v = p • v + q • v) ∧ (1 : D) • v = v :=
  ⟨add_comm v w, mul_smul p q v, ⟨smul_add p v w, add_smul p q v⟩, one_smul D v⟩

/-- Finitely supported `D`-linear combination map (`linear combination of vectors`). -/
noncomputable abbrev LinearCombination (D : Type*) {V : Type*} [Semiring D] [AddCommMonoid V]
    [Module D V] {ι : Type*} (v : ι → V) : (ι →₀ D) →ₗ[D] V :=
  Finsupp.linearCombination D v

/-- A set `S ⊆ V` is a *generating set* of a `D`-module `V` if its `D`-span is `⊤`. -/
def ModuleGeneratingSet (D : Type*) {V : Type*} [Semiring D] [AddCommMonoid V] [Module D V]
    (S : Set V) : Prop := Submodule.span D S = ⊤

@[simp, grind =]
theorem moduleGeneratingSet_iff [Semiring D] [AddCommMonoid V] [Module D V] (S : Set V) :
    ModuleGeneratingSet D S ↔ Submodule.span D S = ⊤ := Iff.rfl

/-- A set `S ⊆ V` is a *quasibasis* of a `D`-module `V` if it is a minimal generating set. -/
def ModuleQuasibasis (D : Type*) {V : Type*} [Semiring D] [AddCommMonoid V] [Module D V]
    (S : Set V) : Prop :=
  ModuleGeneratingSet D S ∧ ∀ T : Set V, T ⊆ S → ModuleGeneratingSet D T → T = S

@[simp, grind =]
theorem moduleQuasibasis_iff [Semiring D] [AddCommMonoid V] [Module D V] (S : Set V) :
    ModuleQuasibasis D S ↔
      ModuleGeneratingSet D S ∧ ∀ T : Set V, T ⊆ S → ModuleGeneratingSet D T → T = S := Iff.rfl

/-- A set `S ⊆ V` is a *basis* of a `D`-module `V` if it spans `V` and is linearly independent. -/
def ModuleBasis (D : Type*) {V : Type*} [Semiring D] [AddCommMonoid V] [Module D V]
    (S : Set V) : Prop :=
  ModuleGeneratingSet D S ∧ LinearIndependent D (Subtype.val : S → V)

@[simp, grind =]
theorem moduleBasis_iff [Semiring D] [AddCommMonoid V] [Module D V] (S : Set V) :
    ModuleBasis D S ↔ ModuleGeneratingSet D S ∧ LinearIndependent D (Subtype.val : S → V) := Iff.rfl

/-- Characterization of quasibases (`quasibasis of module`): `S` is a minimal generating set iff
`S` spans `V` and no `x ∈ S` lies in `Submodule.span D (S \ {x})`. -/
theorem quasibasis_iff [Semiring D] [AddCommMonoid V] [Module D V] (S : Set V) :
    ModuleQuasibasis D S ↔
      Submodule.span D S = ⊤ ∧ ∀ x ∈ S, x ∉ Submodule.span D (S \ {x}) := by
  constructor
  · rintro ⟨hspan, hmin⟩
    refine ⟨hspan, fun x hx hmem ↦ ?_⟩
    have hle : Submodule.span D S ≤ Submodule.span D (S \ {x}) := by
      refine Submodule.span_le.mpr fun y hy ↦ ?_
      by_cases hyx : y = x
      · exact hyx ▸ hmem
      · exact Submodule.subset_span ⟨hy, hyx⟩
    have heq := hmin (S \ {x}) Set.sdiff_subset (top_le_iff.mp (hspan.symm.le.trans hle))
    have : x ∈ S \ {x} := heq.symm ▸ hx
    exact this.2 rfl
  · rintro ⟨hspan, hnot⟩
    refine ⟨hspan, fun T hTS hTgen ↦ Set.Subset.antisymm hTS fun x hx ↦ ?_⟩
    by_contra hxT
    have hTdiff : T ⊆ S \ {x} := fun y hy ↦ ⟨hTS hy, fun hyx ↦ hxT (hyx ▸ hy)⟩
    have htop := top_le_iff.mp (hTgen.symm.le.trans (Submodule.span_mono hTdiff))
    exact hnot x hx (htop ▸ Submodule.mem_top)

/-- In a finite relation `∑ i, c i • v i = 0` over a ring `R`, if `c j` is a unit then `v j`
lies in the `R`-span of `{v i | i ≠ j}`. -/
theorem linearly_depends_on_rest_of_isUnit {R ι : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [Fintype ι] {v : ι → V} {c : ι → R} {j : ι}
    (hsum : ∑ i : ι, c i • v i = 0) (hu : IsUnit (c j)) :
    v j ∈ Submodule.span R (v '' {i : ι | i ≠ j}) := by
  classical
  obtain ⟨u, huj⟩ := hu
  have hj : (u : R) • v j = - ∑ i ∈ Finset.univ.erase j, c i • v i := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ c i • v i) (Finset.mem_univ j), ← huj] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hvj : v j = ∑ i ∈ Finset.univ.erase j, (-(u⁻¹ : Rˣ).val * c i) • v i := by
    calc
      v j = (u⁻¹ : Rˣ).val • ((u : R) • v j) := by rw [← mul_smul, u.inv_mul, one_smul]
      _ = (u⁻¹ : Rˣ).val • (- ∑ i ∈ Finset.univ.erase j, c i • v i) := by rw [hj]
      _ = ∑ i ∈ Finset.univ.erase j, (-(u⁻¹ : Rˣ).val * c i) • v i := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_mul, neg_smul, mul_smul]
  rw [hvj]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, Finset.ne_of_mem_erase hi, rfl⟩)

/-- Over a division ring `K`, `∑ i, c i • v i = 0` with `c j ≠ 0` implies
`v j ∈ Submodule.span K (v '' {i | i ≠ j})` (`linearly depends on rest of vectors`). -/
theorem linearly_depends_on_rest {K ι : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [Fintype ι] {v : ι → V} {c : ι → K} {j : ι}
    (hsum : ∑ i : ι, c i • v i = 0) (hcj : c j ≠ 0) :
    v j ∈ Submodule.span K (v '' {i : ι | i ≠ j}) :=
  linearly_depends_on_rest_of_isUnit hsum (Ne.isUnit hcj)

/-- The `D`-submodule of linear-dependence coordinate relations among elements of `S ⊆ V`. -/
noncomputable def quasibasisRelSubmodule (D : Type*) {V : Type*} [Ring D] [AddCommGroup V]
    [Module D V] (S : Set V) : Submodule D (S →₀ D) :=
  LinearMap.ker (LinearCombination D (Subtype.val : S → V))

@[simp, grind =]
theorem mem_quasibasisRelSubmodule_iff [Ring D] [AddCommGroup V] [Module D V]
    (S : Set V) (c : S →₀ D) :
    c ∈ quasibasisRelSubmodule D S ↔ LinearCombination D (Subtype.val : S → V) c = 0 := Iff.rfl

/-- Theorem (`linear dependence between vectors of basis`): in any nontrivial linear relation on a
quasibasis `S`, no nonzero coefficient `c j` is a unit of `D`, and the relations form
`quasibasisRelSubmodule D S`. -/
theorem quasibasis_linear_dependence [CommRing D] [AddCommGroup V] [Module D V]
    {S : Set V} (hS : ModuleQuasibasis D S) (c : S →₀ D)
    (hc : LinearCombination D (Subtype.val : S → V) c = 0) :
    (∀ j : S, c j ≠ 0 → ¬ IsUnit (c j)) ∧ c ∈ quasibasisRelSubmodule D S := by
  classical
  refine ⟨fun j _ hu ↦ ?_, hc⟩
  obtain ⟨u, huj⟩ := hu
  have hsum : ∑ i ∈ insert j c.support, c i • (i : V) = 0 := by
    rw [Finsupp.linearCombination_apply] at hc
    rw [← Finset.sum_subset (Finset.subset_insert j c.support) fun i _ hi ↦ by
      rw [Finsupp.notMem_support_iff.mp hi, zero_smul]]
    exact hc
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self j c.support), ← huj] at hsum
  have hj_eq : (u : D) • (j : V) = - ∑ i ∈ (insert j c.support).erase j, c i • (i : V) :=
    eq_neg_of_add_eq_zero_left hsum
  have hj_repr : (j : V) =
      ∑ i ∈ (insert j c.support).erase j, (-(u⁻¹ : Dˣ).val * c i) • (i : V) := by
    calc
      (j : V) = (u⁻¹ : Dˣ).val • ((u : D) • (j : V)) := by rw [← mul_smul, u.inv_mul, one_smul]
      _ = (u⁻¹ : Dˣ).val • (- ∑ i ∈ (insert j c.support).erase j, c i • (i : V)) := by rw [hj_eq]
      _ = ∑ i ∈ (insert j c.support).erase j, (-(u⁻¹ : Dˣ).val * c i) • (i : V) := by
        rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [neg_mul, neg_smul, mul_smul]
  have hspan : (∑ i ∈ (insert j c.support).erase j, (-(u⁻¹ : Dˣ).val * c i) • (i : V)) ∈
      Submodule.span D (S \ {(j : V)}) :=
    Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨i.2, fun hij ↦ Finset.ne_of_mem_erase hi (Subtype.ext hij)⟩)
  exact ((quasibasis_iff S).mp hS).2 j.1 j.2 (hj_repr.symm ▸ hspan)

/-- Theorem (`coordinates of vector with linear dependence`): coordinates of `v : V` relative to
a quasibasis `S` exist and are unique modulo `quasibasisRelSubmodule D S`. -/
theorem coordinates_of_vector_with_linear_dependence [CommRing D] [AddCommGroup V] [Module D V]
    {S : Set V} (hS : ModuleQuasibasis D S) (v : V) :
    (∃ c : S →₀ D, LinearCombination D (Subtype.val : S → V) c = v) ∧
      ∀ c₁ c₂ : S →₀ D,
        LinearCombination D (Subtype.val : S → V) c₁ = v →
        LinearCombination D (Subtype.val : S → V) c₂ = v →
        c₁ - c₂ ∈ quasibasisRelSubmodule D S := by
  refine ⟨?_, fun c₁ c₂ h₁ h₂ ↦ ?_⟩
  · exact (Finsupp.mem_span_iff_linearCombination D S v).mp (hS.1.symm ▸ Submodule.mem_top)
  · rw [mem_quasibasisRelSubmodule_iff, map_sub, h₁, h₂, sub_self]

/-- Construct a `Module.Basis S D V` from a linearly independent quasibasis `S`. -/
noncomputable def basisOfQuasibasis [Semiring D] [AddCommMonoid V] [Module D V]
    {S : Set V} (hS : ModuleQuasibasis D S) (hli : LinearIndependent D (Subtype.val : S → V)) :
    Module.Basis S D V :=
  Module.Basis.mk hli <| by rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hS.1]

/-- Theorem (`quasibasis of module is basis`): a linearly independent quasibasis `S` is a basis
with unique finitely supported coordinates. -/
theorem basis_of_quasibasis [Semiring D] [AddCommMonoid V] [Module D V]
    {S : Set V} (hS : ModuleQuasibasis D S) (hli : LinearIndependent D (Subtype.val : S → V)) :
    ModuleBasis D S ∧ ∀ v : V, ∃! c : S →₀ D,
      LinearCombination D (Subtype.val : S → V) c = v := by
  refine ⟨⟨hS.1, hli⟩, fun v ↦ ?_⟩
  let b := basisOfQuasibasis hS hli
  have hb : (⇑b : S → V) = Subtype.val := by ext x; simp [b, basisOfQuasibasis]
  refine ⟨b.repr v, by simpa [hb] using b.linearCombination_repr v, fun c hc ↦ ?_⟩
  rw [← hb] at hc
  have hrep := congrArg b.repr hc
  rwa [b.repr_linearCombination] at hrep

/-- Theorem (`vector space is free module`): every vector space `V` over a division ring `K` is
a free `K`-module and admits a basis `S ⊆ V`. -/
theorem vectorSpace_exists_basis (K V : Type*) [DivisionRing K] [AddCommGroup V] [Module K V] :
    Module.Free K V ∧ ∃ S : Set V, ModuleBasis K S := by
  refine ⟨Module.Free.of_divisionRing K V, ?_⟩
  let b := Module.Basis.ofVectorSpace K V
  refine ⟨Set.range b, b.span_eq, ?_⟩
  have hli := b.linearIndependent
  let e := (Equiv.ofInjective (⇑b) hli.injective).symm
  have hsub : (Subtype.val : Set.range b → V) = b ∘ e := by
    ext ⟨y, hy⟩
    exact (Equiv.apply_ofInjective_symm hli.injective ⟨y, hy⟩).symm
  rw [hsub]
  exact hli.comp e e.injective

/-- Theorem (`coordinates of vector`): relative to a basis `b : Module.Basis ι R V`, every vector
`v : V` has a unique coordinate family `c = b.repr v`. -/
theorem coordinates_of_vector {R ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    (b : Module.Basis ι R V) (v : V) :
    (∃! c : ι →₀ R, LinearCombination R b c = v) ∧
      ∀ c₁ c₂ : ι →₀ R, LinearCombination R b c₁ = LinearCombination R b c₂ → c₁ = c₂ := by
  refine ⟨⟨b.repr v, b.linearCombination_repr v, fun c hc ↦ ?_⟩, fun c₁ c₂ h ↦ ?_⟩
  · have hrep := congrArg b.repr hc; rwa [b.repr_linearCombination] at hrep
  · have hrep := congrArg b.repr h; simpa [b.repr_linearCombination] using hrep

/-- Column vector type `ColVec n A = Matrix (Fin n) (Fin 1) A` over `A`. -/
abbrev ColVec (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin 1) A

/-- Row vector type `RowVec n A = Matrix (Fin 1) (Fin n) A` over `A`. -/
abbrev RowVec (n : ℕ) (A : Type*) := Matrix (Fin 1) (Fin n) A

/-- Linear equivalence identifying `ColVec n A` with `Fin n → A`. -/
def colVecLinearEquiv (D A : Type*) (n : ℕ) [Semiring D] [AddCommMonoid A] [Module D A] :
    ColVec n A ≃ₗ[D] (Fin n → A) where
  toFun v i := v i 0
  invFun f := Matrix.of fun i _ ↦ f i
  left_inv v := by ext i j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem colVecLinearEquiv_apply [Semiring D] [AddCommMonoid A] [Module D A] {n : ℕ}
    (v : ColVec n A) (i : Fin n) : colVecLinearEquiv D A n v i = v i 0 := rfl

@[simp, grind =]
theorem colVecLinearEquiv_symm_apply [Semiring D] [AddCommMonoid A] [Module D A] {n : ℕ}
    (f : Fin n → A) (i : Fin n) (j : Fin 1) :
    (colVecLinearEquiv D A n).symm f i j = f i := rfl

/-- Linear equivalence identifying `RowVec n A` with `Fin n → A`. -/
def rowVecLinearEquiv (D A : Type*) (n : ℕ) [Semiring D] [AddCommMonoid A] [Module D A] :
    RowVec n A ≃ₗ[D] (Fin n → A) where
  toFun v j := v 0 j
  invFun f := Matrix.of fun _ j ↦ f j
  left_inv v := by ext i j; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem rowVecLinearEquiv_apply [Semiring D] [AddCommMonoid A] [Module D A] {n : ℕ}
    (v : RowVec n A) (j : Fin n) : rowVecLinearEquiv D A n v j = v 0 j := rfl

@[simp, grind =]
theorem rowVecLinearEquiv_symm_apply [Semiring D] [AddCommMonoid A] [Module D A] {n : ℕ}
    (f : Fin n → A) (i : Fin 1) (j : Fin n) :
    (rowVecLinearEquiv D A n).symm f i j = f j := rfl

/-- Coordinate column matrix of `v : V` relative to a finite basis `b`. -/
noncomputable def colOfBasis [Semiring D] [AddCommMonoid V] [Module D V] {n : ℕ}
    (b : Module.Basis (Fin n) D V) (v : V) : ColVec n D :=
  (colVecLinearEquiv D D n).symm (fun i ↦ b.repr v i)

/-- Coordinate row matrix of `v : V` relative to a finite basis `b`. -/
noncomputable def rowOfBasis [Semiring D] [AddCommMonoid V] [Module D V] {n : ℕ}
    (b : Module.Basis (Fin n) D V) (v : V) : RowVec n D :=
  (rowVecLinearEquiv D D n).symm (fun i ↦ b.repr v i)

/-- Theorem (`coordinate matrix of vector`, column form): `v = ∑ i, colOfBasis b v i 0 • b i`,
with unique coordinate column matrix. -/
theorem vector_eq_sum_colOfBasis [Semiring D] [AddCommMonoid V] [Module D V] {n : ℕ}
    (b : Module.Basis (Fin n) D V) (v : V) :
    v = ∑ i : Fin n, colOfBasis b v i 0 • b i ∧
      ∀ c : ColVec n D, (∑ i : Fin n, c i 0 • b i = v) → c = colOfBasis b v := by
  refine ⟨(b.sum_repr v).symm, fun c hc ↦ ?_⟩
  ext i j; fin_cases j
  have hi := congrArg (b.coord i) hc
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hi
  simpa [colOfBasis] using hi

/-- Coordinate row matrix theorem: `v = ∑ i, rowOfBasis b v 0 i • b i`, uniquely. -/
theorem vector_eq_sum_rowOfBasis [Semiring D] [AddCommMonoid V] [Module D V] {n : ℕ}
    (b : Module.Basis (Fin n) D V) (v : V) :
    v = ∑ i : Fin n, rowOfBasis b v 0 i • b i ∧
      ∀ r : RowVec n D, (∑ i : Fin n, r 0 i • b i = v) → r = rowOfBasis b v := by
  refine ⟨(b.sum_repr v).symm, fun r hr ↦ ?_⟩
  ext i j; fin_cases i
  have hj := congrArg (b.coord j) hr
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hj
  simpa [rowOfBasis] using hj

end ModuleTheory

/-! ### Section 3.2: Linear and Semilinear Maps of `D`-Modules -/

section LinearMapTheory

variable {D D₁ D₂ V V₁ V₂ : Type*}

/-- Characterization of a semilinear map `f : V₁ →ₛₗ[h] V₂` (`linear map of D module`) as a
morphism of representations intertwining `Module.toAddMonoidEnd`. -/
theorem semilinearMap_iff_repMorphism [Ring D₁] [Ring D₂] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] (h : D₁ →+* D₂) (f : V₁ →+ V₂) :
    (∀ (d : D₁) (v : V₁), f (d • v) = h d • f v) ↔
      ∀ (d : D₁) (v : V₁),
        f (Module.toAddMonoidEnd D₁ V₁ d v) = Module.toAddMonoidEnd D₂ V₂ (h d) (f v) := Iff.rfl

/-- Additivity, semilinearity, and zero preservation for `f : V₁ →ₛₗ[h] V₂`. -/
theorem semilinearMap_props [Ring D₁] [Ring D₂] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D₁ V₁] [Module D₂ V₂] {h : D₁ →+* D₂} (f : V₁ →ₛₗ[h] V₂) (d : D₁) (v w : V₁) :
    f (v + w) = f v + f w ∧ f (d • v) = h d • f v ∧ f 0 = 0 :=
  ⟨map_add f v w, map_smulₛₗ f d v, map_zero f⟩

/-- For a commutative ring `D`, `V₁ →ₗ[D] V₂` carries a canonical `D`-module structure. -/
@[instance_reducible]
noncomputable def linearMap_module [CommRing D] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D V₁] [Module D V₂] : Module D (V₁ →ₗ[D] V₂) := inferInstance

/-- For a commutative ring `D`, `Module.End D V` is an associative unital `D`-algebra. -/
@[instance_reducible]
noncomputable def endAlgebra [CommRing D] [AddCommGroup V] [Module D V] :
    Algebra D (Module.End D V) := inferInstance

/-- The kernel of `f : V₁ →ₗ[D] V₂` as a `D`-submodule of `V₁`. -/
theorem ker_eq_setOf_map_eq_zero [CommRing D] [AddCommGroup V₁] [AddCommGroup V₂]
    [Module D V₁] [Module D V₂] (f : V₁ →ₗ[D] V₂) :
    (LinearMap.ker f : Set V₁) = {v : V₁ | f v = 0} := rfl

end LinearMapTheory

/-! ### Section 3.3: Categorical Product and Tensor Product of Modules -/

section TensorProductTheory

/-- Universal property of the categorical product `V₁ × V₂` in the category of `D`-modules and
`D`-linear maps (`product in category`). -/
theorem prod_universal {D V₁ V₂ W : Type*} [Semiring D] [AddCommMonoid V₁] [AddCommMonoid V₂]
    [AddCommMonoid W] [Module D V₁] [Module D V₂] [Module D W]
    (f₁ : W →ₗ[D] V₁) (f₂ : W →ₗ[D] V₂) :
    ∃! h : W →ₗ[D] V₁ × V₂,
      LinearMap.fst D V₁ V₂ ∘ₗ h = f₁ ∧ LinearMap.snd D V₁ V₂ ∘ₗ h = f₂ := by
  refine ⟨f₁.prod f₂, ⟨rfl, rfl⟩, fun h ⟨h₁, h₂⟩ ↦ ?_⟩
  ext w
  · exact LinearMap.congr_fun h₁ w
  · exact LinearMap.congr_fun h₂ w

/-- Universal property of `V₁ ⊗[D] V₂` (`Tensor Product of Modules`), classifying `D`-bilinear
maps `B : V₁ →ₗ[D] V₂ →ₗ[D] W`. -/
theorem tensorProduct_universal {D V₁ V₂ W : Type*} [CommSemiring D] [AddCommMonoid V₁]
    [AddCommMonoid V₂] [AddCommMonoid W] [Module D V₁] [Module D V₂] [Module D W]
    (B : V₁ →ₗ[D] V₂ →ₗ[D] W) :
    ∃! h : V₁ ⊗[D] V₂ →ₗ[D] W, ∀ (v₁ : V₁) (v₂ : V₂), h (v₁ ⊗ₜ[D] v₂) = B v₁ v₂ :=
  ⟨TensorProduct.lift B, fun v₁ v₂ ↦ TensorProduct.lift.tmul v₁ v₂,
    fun _ hh ↦ TensorProduct.lift.unique hh⟩

/-- Elementary tensors `v₁ ⊗ₜ[D] v₂` span `V₁ ⊗[D] V₂` over `D`. -/
theorem tensorProduct_span_tmul {D V₁ V₂ : Type*} [CommSemiring D] [AddCommMonoid V₁]
    [AddCommMonoid V₂] [Module D V₁] [Module D V₂] :
    Submodule.span D {z : V₁ ⊗[D] V₂ | ∃ (v₁ : V₁) (v₂ : V₂), z = v₁ ⊗ₜ[D] v₂} = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact Submodule.subset_span ⟨x, y, rfl⟩
  | add _ _ hx hy => exact Submodule.add_mem _ hx hy

/-- Every element of `V₁ ⊗[D] V₂` is a finite sum of elementary tensors `a i ⊗ₜ[D] b i`. -/
theorem tensorProduct_eq_sum_tmul {D V₁ V₂ : Type*} [CommSemiring D] [AddCommMonoid V₁]
    [AddCommMonoid V₂] [Module D V₁] [Module D V₂] (z : V₁ ⊗[D] V₂) :
    ∃ (n : ℕ) (a : Fin n → V₁) (b : Fin n → V₂), z = ∑ i : Fin n, a i ⊗ₜ[D] b i := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact ⟨1, fun _ ↦ x, fun _ ↦ y, by simp⟩
  | add _ _ hx hy =>
    obtain ⟨n, a₁, b₁, rfl⟩ := hx
    obtain ⟨m, a₂, b₂, rfl⟩ := hy
    exact ⟨n + m, Fin.append a₁ a₂, Fin.append b₁ b₂, by simp [Fin.sum_univ_add]⟩

end TensorProductTheory

/-! ### Section 3.4: Nonassociative Algebras, Nuclei, Centers, and Division Algebras -/

section AlgebraTheory

/-- Commutator `[a, b] = a * b - b * a` (`commutator of algebra`). -/
def algCommutator {A : Type*} [Sub A] [Mul A] (a b : A) : A := a * b - b * a

/-- Associator `(a, b, c) = (a * b) * c - a * (b * c)` (`associator of algebra`). -/
def algAssociator {A : Type*} [Sub A] [Mul A] (a b c : A) : A := (a * b) * c - a * (b * c)

/-- `algCommutator` coincides with `LinearMap.commBracket (LinearMap.mul D A)`. -/
theorem algCommutator_eq_commBracket {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A]
    [Module D A] [SMulCommClass D A A] [IsScalarTower D A A] (a b : A) :
    algCommutator a b = LinearMap.commBracket (LinearMap.mul D A) a b := rfl

/-- `algAssociator` coincides with Mathlib's `associator`. -/
theorem algAssociator_eq_associator {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    algAssociator a b c = associator a b c := rfl

/-- `algAssociator` coincides with `LinearMap.mulAssociator (LinearMap.mul D A)`. -/
theorem algAssociator_eq_mulAssociator {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A]
    [Module D A] [SMulCommClass D A A] [IsScalarTower D A A] (a b c : A) :
    algAssociator a b c = LinearMap.mulAssociator (LinearMap.mul D A) a b c := rfl

/-- Theorem (`multiplication in algebra is distributive over addition`). -/
theorem alg_distributive {A : Type*} [NonUnitalNonAssocRing A] (a b c : A) :
    (a + b) * c = a * c + b * c ∧ a * (b + c) = a * b + a * c :=
  ⟨add_mul a b c, mul_add a b c⟩

/-- Distributivity derived from a `D`-bilinear product via `LinearMap.BilinAlg`. -/
theorem bilinAlg_distributive {D U : Type*} [CommRing D] [AddCommGroup U] [Module D U]
    (mul : U →ₗ[D] U →ₗ[D] U) (a b c : LinearMap.BilinAlg mul) :
    (a + b) * c = a * c + b * c ∧ a * (b + c) = a * b + a * c :=
  ⟨add_mul a b c, mul_add a b c⟩

/-- Uniqueness of the unit element in a unital algebra (`unital algebra`). -/
theorem alg_unit_unique {A : Type*} [MulOneClass A] (e : A) (hl : ∀ a : A, e * a = a) : e = 1 :=
  (mul_one e).symm.trans (hl 1)

/-- An algebra is commutative iff its commutator vanishes identically. -/
theorem alg_commutative_iff {A : Type*} [NonUnitalNonAssocRing A] :
    (∀ a b : A, algCommutator a b = 0) ↔ ∀ a b : A, a * b = b * a := by
  simp only [algCommutator, sub_eq_zero]

/-- An algebra is associative iff its associator vanishes identically. -/
theorem alg_associative_iff {A : Type*} [NonUnitalNonAssocRing A] :
    (∀ a b c : A, algAssociator a b c = 0) ↔ ∀ a b c : A, (a * b) * c = a * (b * c) := by
  simp only [algAssociator, sub_eq_zero]

/-- Associativity characterized via `LinearMap.IsAssociative (LinearMap.mul D A)`. -/
theorem alg_associative_iff_mulAssociator {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A]
    [Module D A] [SMulCommClass D A A] [IsScalarTower D A A] :
    LinearMap.IsAssociative (LinearMap.mul D A) ↔ ∀ a b c : A, algAssociator a b c = 0 :=
  LinearMap.isAssociative_iff_mulAssociator_eq_zero (LinearMap.mul D A)

/-- Teichmüller associator cocycle identity (Schafer 2.4). -/
theorem assoc_cocycle {A : Type*} [NonUnitalNonAssocRing A] (a b c d : A) :
    a * algAssociator b c d + algAssociator a b c * d =
      algAssociator (a * b) c d - algAssociator a (b * c) d + algAssociator a b (c * d) := by
  have h := associator_cocycle a b c d
  simp only [← algAssociator_eq_associator] at h
  apply sub_eq_zero.mp
  rw [← h]
  abel

/-- The *nucleus* `N(A)` (`nucleus of algebra`), given by `NonAssocRing.nucleusSubalgebra D A`. -/
abbrev AlgNucleus (D A : Type*) [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] : NonUnitalSubalgebra D A :=
  NonAssocRing.nucleusSubalgebra D A

/-- Membership characterization of `AlgNucleus D A` via vanishing of all three associator slots. -/
theorem mem_algNucleus_iff {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] {a : A} :
    a ∈ AlgNucleus D A ↔
      ∀ b c : A, algAssociator a b c = 0 ∧ algAssociator b a c = 0 ∧ algAssociator b c a = 0 := by
  rw [NonAssocRing.mem_nucleusSubalgebra_iff, NonAssocRing.mem_nucleus_iff,
    NonAssocRing.mem_leftNucleus_iff, NonAssocRing.mem_middleNucleus_iff,
    NonAssocRing.mem_rightNucleus_iff]
  simp only [algAssociator_eq_associator, forall_and]

/-- `AlgNucleus D A` is closed under addition. -/
theorem algNucleus_add_mem {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] {a b : A}
    (ha : a ∈ AlgNucleus D A) (hb : b ∈ AlgNucleus D A) : a + b ∈ AlgNucleus D A := add_mem ha hb

/-- `AlgNucleus D A` is closed under negation. -/
theorem algNucleus_neg_mem {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] {a : A} (ha : a ∈ AlgNucleus D A) :
    -a ∈ AlgNucleus D A := neg_mem ha

/-- `AlgNucleus D A` is closed under multiplication. -/
theorem algNucleus_mul_mem {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] {a b : A}
    (ha : a ∈ AlgNucleus D A) (hb : b ∈ AlgNucleus D A) : a * b ∈ AlgNucleus D A := mul_mem ha hb

/-- Multiplication in `AlgNucleus D A` is associative. -/
theorem algNucleus_mul_assoc {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] (a b c : AlgNucleus D A) :
    (a * b) * c = a * (b * c) := mul_assoc a b c

/-- The *center* `Z(A)` (`center of algebra`), canonically `NonAssocRing.assocCenterSubalgebra`. -/
abbrev AlgCenter (D A : Type*) [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] : NonUnitalSubalgebra D A :=
  NonAssocRing.assocCenterSubalgebra D A

/-- Membership characterization of `AlgCenter D A` as nuclear elements commuting with all of `A`. -/
theorem mem_algCenter_iff {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] {a : A} :
    a ∈ AlgCenter D A ↔ a ∈ AlgNucleus D A ∧ ∀ b : A, a * b = b * a := by
  rw [NonAssocRing.mem_assocCenterSubalgebra_iff, NonAssocRing.mem_assocCenter_iff,
    NonAssocRing.mem_nucleusSubalgebra_iff]

/-- `AlgCenter D A` is commutative and associative. -/
theorem algCenter_comm_assoc {D A : Type*} [CommRing D] [NonUnitalNonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] (a b c : AlgCenter D A) :
    a * b = b * a ∧ (a * b) * c = a * (b * c) := ⟨mul_comm a b, mul_assoc a b c⟩

/-- A ring `A` is a *division algebra* (`division algebra`) when left and right multiplication by
every nonzero element are bijective. -/
abbrev IsDivisionAlgebra (A : Type*) [NonUnitalNonAssocRing A] : Prop :=
  NonAssocRing.IsDivisionRing A

/-- Characterization of `IsDivisionAlgebra A` by unique left and right quotients. -/
theorem isDivisionAlgebra_iff {A : Type*} [NonUnitalNonAssocRing A] :
    IsDivisionAlgebra A ↔
      Nontrivial A ∧ ∀ a : A, a ≠ 0 →
        (∀ b : A, ∃! x : A, a * x = b) ∧ ∀ b : A, ∃! y : A, y * a = b := by
  dsimp only [IsDivisionAlgebra]
  rw [NonAssocRing.isDivisionRing_iff, NonAssocRing.isLeftDivisionRing_iff,
    NonAssocRing.isRightDivisionRing_iff]
  simp only [Function.bijective_iff_existsUnique]
  exact ⟨fun ⟨⟨hnt, hl⟩, ⟨_, hr⟩⟩ ↦ ⟨hnt, fun a ha ↦ ⟨hl a ha, hr a ha⟩⟩,
    fun ⟨hnt, h⟩ ↦ ⟨⟨hnt, fun a ha ↦ (h a ha).1⟩, ⟨hnt, fun a ha ↦ (h a ha).2⟩⟩⟩

/-- Repaired Theorem (`division algebra has unit`): an associative division algebra has a unique
two-sided multiplicative identity element. -/
theorem existsUnique_one_of_isDivisionAlgebra {A : Type*} [NonUnitalRing A]
    [hdiv : IsDivisionAlgebra A] :
    ∃! e : A, ∀ x : A, e * x = x ∧ x * e = x := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : A)
  obtain ⟨e, he_mul⟩ := (hdiv.bijective_mul_right a₀ ha₀).2 a₀
  dsimp only at he_mul
  have hmul_e : ∀ x : A, x * e = x := fun x ↦
    (hdiv.bijective_mul_right a₀ ha₀).1 (by dsimp only; rw [mul_assoc, he_mul])
  have he_mul_left : ∀ y : A, e * y = y := fun y ↦ by
    have h0 : a₀ * (e * y - y) = 0 := by rw [mul_sub, ← mul_assoc, hmul_e a₀, sub_self]
    exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero h0).resolve_left ha₀)
  exact ⟨e, fun x ↦ ⟨he_mul_left x, hmul_e x⟩, fun e' he' ↦ (hmul_e e').symm.trans (he' e).1⟩

/-- Canonical ring homomorphism `d ↦ d • (1 : A)` embedding `D` into `AlgCenter D A`. -/
def scalarCenterHom (D A : Type*) [CommRing D] [NonAssocRing A] [Module D A]
    [IsScalarTower D A A] [SMulCommClass D A A] : D →+* AlgCenter D A where
  toFun d := ⟨d • (1 : A), NonAssocRing.mem_assocCenterSubalgebra_iff.mpr
    (NonAssocRing.smul_mem_assocCenter d NonAssocRing.one_mem_assocCenter)⟩
  map_one' := Subtype.ext (one_smul D (1 : A))
  map_mul' d₁ d₂ := Subtype.ext <| by
    change (d₁ * d₂) • (1 : A) = (d₁ • (1 : A)) * (d₂ • (1 : A))
    rw [smul_mul_assoc, mul_smul_comm, mul_one, mul_smul]
  map_zero' := Subtype.ext (zero_smul D (1 : A))
  map_add' d₁ d₂ := Subtype.ext (add_smul d₁ d₂ (1 : A))

/-- Repaired Theorem (`division D algebra, ring D is the field`, part 1): over any commutative
ring `D`, when `A` is a unital nonassociative `D`-algebra with effective scalar action
(`IsEffectiveModule D A`, Kleyn's standing hypothesis from Section 3.1),
`scalarCenterHom D A : D →+* AlgCenter D A` is injective. -/
theorem scalarCenterHom_injective (D A : Type*) [CommRing D] [NonAssocRing A]
    [Module D A] [IsScalarTower D A A] [SMulCommClass D A A]
    (heff : IsEffectiveModule D A) :
    Function.Injective (scalarCenterHom D A) := by
  intro d₁ d₂ h
  have hsub : (d₁ - d₂) • (1 : A) = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact congrArg Subtype.val h
  have hall : ∀ a : A, (d₁ - d₂) • a = 0 := fun a ↦ by
    rw [← one_mul a, ← smul_mul_assoc, hsub, zero_mul]
  exact sub_eq_zero.mp (heff (d₁ - d₂) hall)

/-- Repaired Theorem (`division D algebra, ring D is the field`, part 2): when `A` is a unital
division `D`-algebra over a commutative ring `D` with effective scalar action
(`IsEffectiveModule D A`), the base ring `D` is an integral domain (`NoZeroDivisors D`) embedding
into `AlgCenter D A` (though `D` need not be a field; see
`divisionAlgebra_baseRing_need_not_be_field`). -/
theorem noZeroDivisors_of_isDivisionAlgebra (D A : Type*) [CommRing D] [NonAssocRing A]
    [IsDivisionAlgebra A] [Module D A] [IsScalarTower D A A] [SMulCommClass D A A]
    (heff : IsEffectiveModule D A) :
    NoZeroDivisors D where
  eq_zero_or_eq_zero_of_mul_eq_zero {d₁ d₂} hmul := by
    have hmap : scalarCenterHom D A d₁ * scalarCenterHom D A d₂ = 0 := by
      rw [← map_mul, hmul, map_zero]
    have hval : (d₁ • (1 : A)) * (d₂ • (1 : A)) = 0 := congrArg Subtype.val hmap
    rcases eq_zero_or_eq_zero_of_mul_eq_zero hval with h1 | h2
    · left
      exact scalarCenterHom_injective D A heff
        (Subtype.ext (h1.trans (zero_smul D (1 : A)).symm))
    · right
      exact scalarCenterHom_injective D A heff
        (Subtype.ext (h2.trans (zero_smul D (1 : A)).symm))

/-- Left cancellation in any division algebra (`division algebra`): `a ≠ 0 → a * b = a * c → b = c`.
Applies automatically to every `[DivisionRing A]`. -/
theorem division_mul_left_cancel {A : Type*} [NonUnitalNonAssocRing A] [hdiv : IsDivisionAlgebra A]
    {a b c : A} (ha : a ≠ 0) (h : a * b = a * c) : b = c :=
  (hdiv.bijective_mul_left a ha).1 h

/-- Right cancellation in any division algebra: `a ≠ 0 → b * a = c * a → b = c`. -/
theorem division_mul_right_cancel {A : Type*} [NonUnitalNonAssocRing A] [hdiv : IsDivisionAlgebra A]
    {a b c : A} (ha : a ≠ 0) (h : b * a = c * a) : b = c :=
  (hdiv.bijective_mul_right a ha).1 h

end AlgebraTheory

/-! ### Section 3.5: Left Vector Spaces over an Associative Division `D`-Algebra -/

section LeftVectorSpace

variable {D A V : Type*} [CommRing D] [DivisionRing A] [Algebra D A]
  [AddCommGroup V] [Module D V] [Module A V] [IsScalarTower D A V]

/-- Module axioms for a left `A`-vector space `V`. -/
theorem left_module_properties (a b : A) (v w : V) :
    v + w = w + v ∧ (a * b) • v = a • (b • v) ∧
      (a • (v + w) = a • v + a • w ∧ (a + b) • v = a • v + b • v) ∧ (1 : A) • v = v :=
  ⟨add_comm v w, mul_smul a b v, ⟨smul_add a v w, add_smul a b v⟩, one_smul A v⟩

/-- Commutativity of the `D`-action and left `A`-action (`vector space over algebra`). -/
theorem left_smul_comm_algebra (d : D) (a : A) (v : V) :
    (d • a) • v = d • (a • v) ∧ d • (a • v) = a • (d • v) := by
  refine ⟨smul_assoc d a v, ?_⟩
  have hd : ∀ x : V, d • x = algebraMap D A d • x := fun x ↦ by
    calc
      d • x = d • ((1 : A) • x) := by rw [one_smul]
      _ = (d • (1 : A)) • x := (smul_assoc d (1 : A) x).symm
      _ = algebraMap D A d • x := by rw [Algebra.smul_def, mul_one]
  rw [hd (a • v), hd v, ← mul_smul, ← mul_smul, Algebra.commutes d a]

/-- Closure of a left `A`-subspace `W` under finite `A`-linear combinations (`submodule`). -/
theorem left_submodule_closed (W : Submodule A V) {ι : Type*} [Fintype ι]
    (v : ι → V) (c : ι → A) (hv : ∀ i : ι, v i ∈ W) : ∑ i : ι, c i • v i ∈ W :=
  W.sum_mem fun i _ ↦ W.smul_mem (c i) (hv i)

/-- Over an associative division `D`-algebra `A`, `∑ i, c i • v i = 0` with `c j ≠ 0` implies
`v j ∈ Submodule.span A (v '' {i | i ≠ j})`. -/
theorem left_linearly_depends_on_rest {ι : Type*} [Fintype ι]
    {v : ι → V} {c : ι → A} {j : ι} (hsum : ∑ i : ι, c i • v i = 0) (hcj : c j ≠ 0) :
    v j ∈ Submodule.span A (v '' {i : ι | i ≠ j}) :=
  linearly_depends_on_rest hsum hcj

/-- Any linearly independent quasibasis of a left `A`-vector space is a basis. -/
theorem left_quasibasis_is_basis {S : Set V}
    (hS : ModuleQuasibasis A S) (hli : LinearIndependent A (Subtype.val : S → V)) :
    ModuleBasis A S ∧ ∀ v : V, ∃! c : S →₀ A,
      LinearCombination A (Subtype.val : S → V) c = v :=
  basis_of_quasibasis hS hli

/-- Every left `A`-vector space is free and admits a basis (`basis over division algebra`). -/
theorem left_basis_exists : Module.Free A V ∧ ∃ S : Set V, ModuleBasis A S :=
  vectorSpace_exists_basis A V

/-- Coordinates relative to a basis of a left `A`-vector space are unique. -/
theorem left_coords_unique {ι : Type*} (b : Module.Basis ι A V) (v : V) :
    (∃! c : ι →₀ A, LinearCombination A b c = v) ∧
      ∀ c₁ c₂ : ι →₀ A, LinearCombination A b c₁ = LinearCombination A b c₂ → c₁ = c₂ :=
  coordinates_of_vector b v

end LeftVectorSpace

/-! ### Section 3.6: Right Vector Spaces over an Associative Division `D`-Algebra -/

section RightVectorSpace

variable {D A V : Type*} [CommRing D] [DivisionRing A] [Algebra D A]
  [AddCommGroup V] [Module D V] [Module Aᵐᵒᵖ V] [IsScalarTower D Aᵐᵒᵖ V]

/-- Module axioms for a right `A`-vector space `V` modeled via `[Module Aᵐᵒᵖ V]`, exhibiting
`(v ◁ a) ◁ b = v ◁ (a * b)`. -/
theorem right_module_properties (a b : A) (v w : V) :
    v + w = w + v ∧ MulOpposite.op b • (MulOpposite.op a • v) = MulOpposite.op (a * b) • v ∧
      (MulOpposite.op a • (v + w) = MulOpposite.op a • v + MulOpposite.op a • w ∧
        MulOpposite.op (a + b) • v = MulOpposite.op a • v + MulOpposite.op b • v) ∧
      MulOpposite.op (1 : A) • v = v := by
  refine ⟨add_comm v w, ?_, ⟨smul_add _ v w, ?_⟩, ?_⟩
  · rw [← mul_smul, ← MulOpposite.op_mul]
  · rw [MulOpposite.op_add, add_smul]
  · rw [MulOpposite.op_one, one_smul]

/-- Commutativity of the `D`-action and right `A`-action (`vector space over algebra`). -/
theorem right_smul_comm_algebra (d : D) (a : A) (v : V) :
    MulOpposite.op (d • a) • v = d • (MulOpposite.op a • v) ∧
      d • (MulOpposite.op a • v) = MulOpposite.op a • (d • v) := by
  have hsmul : MulOpposite.op (d • a) = d • MulOpposite.op a := rfl
  refine ⟨by rw [hsmul, smul_assoc], ?_⟩
  have hd : ∀ x : V, d • x = algebraMap D Aᵐᵒᵖ d • x := fun x ↦ by
    calc
      d • x = d • ((1 : Aᵐᵒᵖ) • x) := by rw [one_smul]
      _ = (d • (1 : Aᵐᵒᵖ)) • x := (smul_assoc d (1 : Aᵐᵒᵖ) x).symm
      _ = algebraMap D Aᵐᵒᵖ d • x := by rw [Algebra.smul_def, mul_one]
  rw [hd (MulOpposite.op a • v), hd v, ← mul_smul, ← mul_smul]
  rw [Algebra.commutes d (MulOpposite.op a)]

/-- Closure of a right `A`-subspace `W : Submodule Aᵐᵒᵖ V` under finite combinations. -/
theorem right_submodule_closed (W : Submodule Aᵐᵒᵖ V) {ι : Type*} [Fintype ι]
    (v : ι → V) (c : ι → A) (hv : ∀ i : ι, v i ∈ W) :
    ∑ i : ι, MulOpposite.op (c i) • v i ∈ W :=
  W.sum_mem fun i _ ↦ W.smul_mem (MulOpposite.op (c i)) (hv i)

/-- Over an associative division `D`-algebra `A`, `∑ i, MulOpposite.op (c i) • v i = 0` with
`c j ≠ 0` implies `v j ∈ Submodule.span Aᵐᵒᵖ (v '' {i | i ≠ j})`. -/
theorem right_linearly_depends_on_rest {ι : Type*} [Fintype ι]
    {v : ι → V} {c : ι → A} {j : ι}
    (hsum : ∑ i : ι, MulOpposite.op (c i) • v i = 0) (hcj : c j ≠ 0) :
    v j ∈ Submodule.span Aᵐᵒᵖ (v '' {i : ι | i ≠ j}) :=
  linearly_depends_on_rest hsum fun h ↦
    hcj (MulOpposite.op_injective (h.trans MulOpposite.op_zero.symm))

/-- Any linearly independent quasibasis of a right `A`-vector space is a basis. -/
theorem right_quasibasis_is_basis {S : Set V}
    (hS : ModuleQuasibasis Aᵐᵒᵖ S) (hli : LinearIndependent Aᵐᵒᵖ (Subtype.val : S → V)) :
    ModuleBasis Aᵐᵒᵖ S ∧ ∀ v : V, ∃! c : S →₀ Aᵐᵒᵖ,
      LinearCombination Aᵐᵒᵖ (Subtype.val : S → V) c = v :=
  basis_of_quasibasis hS hli

/-- Every right `A`-vector space is free over `Aᵐᵒᵖ` and admits a basis. -/
theorem right_basis_exists : Module.Free Aᵐᵒᵖ V ∧ ∃ S : Set V, ModuleBasis Aᵐᵒᵖ S :=
  vectorSpace_exists_basis Aᵐᵒᵖ V

/-- Coordinates relative to a basis of a right `A`-vector space are unique. -/
theorem right_coords_unique {ι : Type*} (b : Module.Basis ι Aᵐᵒᵖ V) (v : V) :
    (∃! c : ι →₀ Aᵐᵒᵖ, LinearCombination Aᵐᵒᵖ b c = v) ∧
      ∀ c₁ c₂ : ι →₀ Aᵐᵒᵖ, LinearCombination Aᵐᵒᵖ b c₁ = LinearCombination Aᵐᵒᵖ b c₂ → c₁ = c₂ :=
  coordinates_of_vector b v

end RightVectorSpace

end Papers.arxiv_2510_15925

end
