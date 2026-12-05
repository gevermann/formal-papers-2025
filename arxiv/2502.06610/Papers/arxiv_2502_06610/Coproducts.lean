module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Campanini, Laura Cossu, Salvatore
   Tringali, "The Category of Atomic Monoids: Universal Constructions and Arithmetic
   Properties", arXiv:2502.06610 (v1), https://arxiv.org/abs/2502.06610v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06610.Category
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Creates
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.WalkingPair
public import Mathlib.GroupTheory.CoprodI

import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Coproducts in the Category `AtoMon` of Atomic Monoids

This module formalizes the universal construction and structural properties of coproducts in
`\label{sec: coproducts}` (together with the remark following `\label{prop: adjunction}`) of
Campanini, Cossu, and Tringali's *The Category of Atomic Monoids: Universal Constructions and
Arithmetic Properties* (`arXiv:2502.06610v1`):

1. **Congruence, reduced words, and index-block decompositions**: the free-product congruence
   `coprodCongr`, quotient map `coprodMk`, canonical reduced-word bijection `coprodEquivWord`,
   reduced form `reducedWord`, existence and uniqueness of index-block decompositions, and
   no-cascade boundary reduction lemmas.
2. **Units and atoms of the free product**: complete characterization of units and Dedekind
   finiteness, and complete characterization of irreducible
   elements and atomicity.
3. **Categorical coproducts in `AtoMon`**: arbitrary small coproducts in `AtoMon` coincide with
   those in `MonCat`, giving `HasCoproducts AtoMon`,
   preservation, and creation of discrete colimits by `AtoMon.incl`.
4. **Failure of colimit preservation for `AtoMon.atomFunctor`**: binary coproduct counterexample
and non-existence of a right adjoint
   (the remark following `\label{prop: adjunction}`).
5. **Preservation of cancellativity classes**: acyclicity, unit-cancellativity, and cancellativity
   are inherited by free products.

All declarations are proved under standard Lean axioms.

## Main declarations

- `coprodCongr`, `coprodMk`, `coprodEquivWord`, `reducedWord`, `IsIndexBlockDecomp`.
- `isUnit_of_coprodMk_eq_one`, `exists_isIndexBlockDecomp`,
  `IsIndexBlockDecomp.forall₂_coprodMk_eq`, `isUnit_of_coprodMk_eq_of`.
- `isUnit_coprodMk_iff`, `isUnit_word_prod_iff`, `isDedekindFiniteMonoid_coprodI`,
  `irreducible_coprodMk_iff`, `irreducible_coprodI_iff`, `isAtomicMulMonoid_coprodI`.
- `AtoMon.coprodObj`, `AtoMon.coprodInl`, `AtoMon.coprodCofan`, `AtoMon.coprodCofanIsColimit`,
  `AtoMon.inclMapCoprodCofanIsColimit`, `AtoMon.instHasCoproducts`,
  `AtoMon.instPreservesCoproductsIncl`, `AtoMon.createsCoproductsIncl`.
- `infinite_atomSet_coprodI_of_isUnit_of_irreducible`,
  `AtoMon.infinite_atomSet_coprodObj_group_of_not_all_isUnit`,
  `AtoMon.not_preservesBinaryCoproducts_atomFunctor`,
  `AtoMon.not_isLeftAdjoint_atomFunctor`.
- `isAcyclicMonoid_coprodI`, `isUnitCancellativeMonoid_coprodI`, `isCancelMul_coprodI`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`):
- Remark after `\label{prop: adjunction}` (`main.tex` lines 209–211):
  `AtoMon.not_isLeftAdjoint_atomFunctor`.
- `\label{lem: index-block_decomposition existence}` and the definition of index-block
  decomposition (`main.tex` lines 233–264): `isUnit_of_coprodMk_eq_one`, `IsIndexBlockDecomp`,
  `exists_isIndexBlockDecomp`.
- `\label{lem: index-block_decomposition uniqueness}` (`main.tex` lines 269–275):
  `IsIndexBlockDecomp.forall₂_coprodMk_eq`, `IsIndexBlockDecomp.length_eq`,
  `isUnit_of_coprodMk_eq_of`.
- `\label{lem: units coproduct}` (`main.tex` lines 279–289): `isUnit_coprodMk_iff`,
  `isUnit_word_prod_iff`, `isDedekindFiniteMonoid_coprodI`.
- `\label{lem: atom coproduct}` (`main.tex` lines 291–306): `irreducible_coprodMk_iff`,
  `irreducible_coprodI_iff`, `isAtomicMulMonoid_coprodI`.
- `\label{thm:non-empty-coproducts}` (`main.tex` lines 310–315): `AtoMon.coprodObj`,
  `AtoMon.coprodCofanIsColimit`, `AtoMon.inclMapCoprodCofanIsColimit`,
  `AtoMon.instHasCoproducts`, `AtoMon.createsCoproductsIncl`.
- `\label{example: coproducts not preserved}` (`main.tex` lines 319–321):
  `infinite_atomSet_coprodI_of_isUnit_of_irreducible`,
  `AtoMon.infinite_atomSet_coprodObj_group_of_not_all_isUnit`,
  `AtoMon.infinite_atomSet_coprodObj_int_termAtoMon`,
  `AtoMon.not_preservesBinaryCoproducts_atomFunctor`.
- `\label{prop: preserved properties coproduct}` (`main.tex` lines 324–346):
  `isAcyclicMonoid_coprodI`, `isUnitCancellativeMonoid_coprodI`, `isCancelMul_coprodI`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06610

universe u

open CategoryTheory CategoryTheory.Limits Monoid

/-! ### Free-Product Congruence, Quotient Map, and Reduced Words -/

section FreeProductAPI

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]

variable (H) in
/-- The free-product congruence on `FreeMonoid (Σ i, H i)` generated by `Monoid.CoprodI.Rel H`. -/
def coprodCongr : Con (FreeMonoid (Σ i, H i)) := conGen (Monoid.CoprodI.Rel H)

/-- Definitional unfolding of `coprodCongr`. -/
theorem coprodCongr_def (H : I → Type*) [∀ i, Monoid (H i)] :
    coprodCongr H = conGen (Monoid.CoprodI.Rel H) := by rfl

/-- Characterization of `coprodCongr H w₁ w₂` via `Con.eq`. -/
theorem coprodCongr_iff {w₁ w₂ : FreeMonoid (Σ i, H i)} :
    coprodCongr H w₁ w₂ ↔
      (Con.mk' (conGen (Monoid.CoprodI.Rel H)) w₁ : Monoid.CoprodI H) =
        Con.mk' (conGen (Monoid.CoprodI.Rel H)) w₂ := by
  rw [coprodCongr_def]; exact (Con.eq (conGen (Monoid.CoprodI.Rel H))).symm

/-- The canonical quotient monoid homomorphism from `FreeMonoid (Σ i, H i)` onto the free product
`Monoid.CoprodI H`. -/
def coprodMk : FreeMonoid (Σ i, H i) →* Monoid.CoprodI H :=
  FreeMonoid.lift fun p ↦ Monoid.CoprodI.of p.2

/-- Definitional unfolding of `coprodMk`. -/
theorem coprodMk_def : coprodMk (H := H) = FreeMonoid.lift fun p ↦ Monoid.CoprodI.of p.2 := by rfl

/-- `coprodMk` evaluates a generator `FreeMonoid.of ⟨i, a⟩` to `Monoid.CoprodI.of a`. -/
@[simp, grind =]
theorem coprodMk_of {i : I} (a : H i) :
    coprodMk (FreeMonoid.of (⟨i, a⟩ : Σ i, H i)) = Monoid.CoprodI.of a := by
  rw [coprodMk_def]; exact FreeMonoid.lift_eval_of _ _

/-- `coprodMk` evaluates a formal word to the ordered product of its letter images. -/
theorem coprodMk_apply (w : FreeMonoid (Σ i, H i)) :
    coprodMk w = (w.toList.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
  rw [coprodMk_def]; exact FreeMonoid.lift_apply _ w

/-- `coprodMk` agrees with the congruence quotient projection `Con.mk' (coprodCongr H)`. -/
theorem coprodMk_eq_conMk (w : FreeMonoid (Σ i, H i)) :
    coprodMk w = Con.mk' (conGen (Monoid.CoprodI.Rel H)) w := by
  refine DFunLike.congr_fun (FreeMonoid.hom_eq fun ⟨i, a⟩ ↦ ?_) w
  rw [coprodMk_of, Monoid.CoprodI.of_apply]; rfl

/-- `coprodMk` is surjective onto `Monoid.CoprodI H`. -/
theorem coprodMk_surjective : Function.Surjective (coprodMk (H := H)) := fun x ↦ by
  obtain ⟨w, rfl⟩ := Con.mk'_surjective x; exact ⟨w, coprodMk_eq_conMk w⟩

/-- Two formal words have the same image in `Monoid.CoprodI H` if and only if they are congruent
modulo `coprodCongr H`. -/
theorem coprodMk_eq_iff_coprodCongr {w₁ w₂ : FreeMonoid (Σ i, H i)} :
    coprodMk w₁ = coprodMk w₂ ↔ coprodCongr H w₁ w₂ := by
  rw [coprodMk_eq_conMk, coprodMk_eq_conMk, coprodCongr_iff]; rfl

/-- The canonical bijection between `Monoid.CoprodI H` and reduced words `Monoid.CoprodI.Word H`,
without decidable-equality typeclass arguments. -/
noncomputable def coprodEquivWord : Monoid.CoprodI H ≃ Monoid.CoprodI.Word H := by
  classical exact Monoid.CoprodI.Word.equiv

/-- Unfolding of the inverse of `coprodEquivWord` as `Monoid.CoprodI.Word.prod`. -/
theorem coprodEquivWord_symm_def :
    ⇑(coprodEquivWord (H := H)).symm = Monoid.CoprodI.Word.prod := by
  ext x; unfold coprodEquivWord; classical rfl

/-- Applying `coprodEquivWord.symm` computes `Monoid.CoprodI.Word.prod`. -/
@[simp, grind =]
theorem coprodEquivWord_symm_apply (w : Monoid.CoprodI.Word H) :
    (coprodEquivWord (H := H)).symm w = w.prod :=
  congrFun coprodEquivWord_symm_def w

/-- Evaluating `Word.prod` on `coprodEquivWord x` recovers `x`. -/
@[simp, grind =]
theorem prod_coprodEquivWord (x : Monoid.CoprodI H) : (coprodEquivWord x).prod = x := by
  rw [← coprodEquivWord_symm_apply, Equiv.symm_apply_apply]

/-- `coprodEquivWord` sends `w.prod` back to the reduced word `w`. -/
@[simp, grind =]
theorem coprodEquivWord_prod (w : Monoid.CoprodI.Word H) : coprodEquivWord w.prod = w := by
  rw [← coprodEquivWord_symm_apply, Equiv.apply_symm_apply]

/-- `Monoid.CoprodI.Word.prod` is injective. -/
theorem word_prod_injective : Function.Injective (Monoid.CoprodI.Word.prod (M := H)) := by
  rw [← coprodEquivWord_symm_def]; exact (coprodEquivWord (H := H)).symm.injective

/-- Two reduced words have equal product in `Monoid.CoprodI H` if and only if they are equal. -/
@[scoped simp]
theorem word_prod_eq_iff {w₁ w₂ : Monoid.CoprodI.Word H} : w₁.prod = w₂.prod ↔ w₁ = w₂ :=
  word_prod_injective.eq_iff

/-- A reduced word evaluates to `1` if and only if it is the empty reduced word. -/
@[scoped simp]
theorem word_prod_eq_one_iff {w : Monoid.CoprodI.Word H} : w.prod = 1 ↔ w = .empty := by
  rw [← Monoid.CoprodI.Word.prod_empty, word_prod_eq_iff]

/-- The reduced word representing `1 : Monoid.CoprodI H` is `Word.empty`. -/
@[simp]
theorem coprodEquivWord_one : coprodEquivWord (1 : Monoid.CoprodI H) = .empty := by
  rw [← Monoid.CoprodI.Word.prod_empty, coprodEquivWord_prod]

/-- The reduced word of `Monoid.CoprodI.of a` for `a ≠ 1` is the singleton `[⟨i, a⟩]`. -/
theorem toList_coprodEquivWord_of_of_ne_one {i : I} {a : H i} (ha : a ≠ 1) :
    (coprodEquivWord (Monoid.CoprodI.of a)).toList = [⟨i, a⟩] := by
  let w : Monoid.CoprodI.Word H :=
    Monoid.CoprodI.Word.cons a .empty (by simp [Monoid.CoprodI.Word.fstIdx]) ha
  have hw : w.prod = Monoid.CoprodI.of a := by simp [w]
  rw [← hw, coprodEquivWord_prod]; rfl

/-- The reduced form of a formal word `w : FreeMonoid (Σ i, H i)` in `Monoid.CoprodI.Word H`. -/
noncomputable def reducedWord (w : FreeMonoid (Σ i, H i)) : Monoid.CoprodI.Word H :=
  coprodEquivWord (coprodMk w)

/-- Definitional unfolding of `reducedWord`. -/
theorem reducedWord_def (w : FreeMonoid (Σ i, H i)) :
    reducedWord w = coprodEquivWord (coprodMk w) := by rfl

/-- Evaluating `Word.prod` on `reducedWord w` recovers `coprodMk w`. -/
@[simp, grind =]
theorem prod_reducedWord (w : FreeMonoid (Σ i, H i)) : (reducedWord w).prod = coprodMk w := by
  rw [reducedWord_def, prod_coprodEquivWord]

/-- Two formal words have the same reduced word if and only if they have the same image under
`coprodMk`. -/
theorem reducedWord_eq_iff {w₁ w₂ : FreeMonoid (Σ i, H i)} :
    reducedWord w₁ = reducedWord w₂ ↔ coprodMk w₁ = coprodMk w₂ := by
  rw [reducedWord_def, reducedWord_def]; exact (coprodEquivWord (H := H)).apply_eq_iff_eq

/-- The reduced word of `1` is `Word.empty`. -/
@[simp]
theorem reducedWord_one : reducedWord (1 : FreeMonoid (Σ i, H i)) = .empty := by
  rw [reducedWord_def, map_one, coprodEquivWord_one]

/-- A formal word has empty reduced form if and only if its image in `Monoid.CoprodI H` is `1`. -/
@[simp]
theorem reducedWord_eq_empty_iff {w : FreeMonoid (Σ i, H i)} :
    reducedWord w = .empty ↔ coprodMk w = 1 := by
  rw [← reducedWord_one, reducedWord_eq_iff, map_one]

/-- Embedding a reduced word back into `FreeMonoid (Σ i, H i)` via its underlying list. -/
def wordToFreeMonoid (w : Monoid.CoprodI.Word H) : FreeMonoid (Σ i, H i) :=
  FreeMonoid.ofList w.toList

/-- Definitional unfolding of `wordToFreeMonoid`. -/
theorem wordToFreeMonoid_def (w : Monoid.CoprodI.Word H) :
    wordToFreeMonoid w = FreeMonoid.ofList w.toList := by rfl

/-- Underlying list of `wordToFreeMonoid w`. -/
@[simp, grind =]
theorem toList_wordToFreeMonoid (w : Monoid.CoprodI.Word H) :
    (wordToFreeMonoid w).toList = w.toList := by
  rw [wordToFreeMonoid_def, FreeMonoid.toList_ofList]

/-- `coprodMk` maps `wordToFreeMonoid w` to `w.prod`. -/
@[simp, grind =]
theorem coprodMk_wordToFreeMonoid (w : Monoid.CoprodI.Word H) :
    coprodMk (wordToFreeMonoid w) = w.prod := by
  rw [coprodMk_apply, toList_wordToFreeMonoid, Monoid.CoprodI.Word.prod]

/-- `reducedWord` of `wordToFreeMonoid w` is `w`. -/
@[simp]
theorem reducedWord_wordToFreeMonoid (w : Monoid.CoprodI.Word H) :
    reducedWord (wordToFreeMonoid w) = w := by
  rw [reducedWord_def, coprodMk_wordToFreeMonoid, coprodEquivWord_prod]

/-- If a list `l : List (Σ i, H i)` has no trivial letters and adjacent entries have distinct
indices, then `l` is already the reduced-word list of the product of its letter images. -/
theorem toList_coprodEquivWord_list_prod {l : List (Σ i, H i)}
    (h1 : ∀ p ∈ l, p.2 ≠ 1) (hc : l.IsChain fun p q ↦ p.1 ≠ q.1) :
    (coprodEquivWord ((l.map fun p ↦ Monoid.CoprodI.of p.2).prod)).toList = l := by
  let w : Monoid.CoprodI.Word H := ⟨l, h1, hc⟩
  have hw : w.prod = (l.map fun p ↦ Monoid.CoprodI.of p.2).prod := rfl
  rw [← hw, coprodEquivWord_prod]

/-- The canonical retraction `Monoid.CoprodI H →* H i` sending `H i` identically to itself and all
other summands `H j` (`j ≠ i`) to `1`. -/
noncomputable def coprodProj (i : I) : Monoid.CoprodI H →* H i := by
  classical exact Monoid.CoprodI.lift (Pi.mulSingle i (MonoidHom.id (H i)))

/-- `coprodProj i` acts as the identity on `Monoid.CoprodI.of (a : H i)`. -/
@[simp, grind =]
theorem coprodProj_of_same (i : I) (a : H i) : coprodProj i (Monoid.CoprodI.of a) = a := by
  unfold coprodProj; classical simp

/-- `coprodProj i` sends `Monoid.CoprodI.of (a : H j)` to `1` whenever `j ≠ i`. -/
@[simp, grind =]
theorem coprodProj_of_ne {i j : I} (hji : j ≠ i) (a : H j) :
    coprodProj i (Monoid.CoprodI.of a) = 1 := by
  unfold coprodProj; classical simp [Pi.mulSingle_eq_of_ne hji]

/-- `Monoid.CoprodI.of a = 1` if and only if `a = 1`. -/
@[scoped simp]
theorem coprodI_of_eq_one_iff {i : I} {a : H i} :
    Monoid.CoprodI.of (M := H) a = 1 ↔ a = 1 :=
  ⟨fun h ↦ Monoid.CoprodI.of_injective i (h.trans (map_one _).symm), fun h ↦ h ▸ map_one _⟩

/-- `Monoid.CoprodI.of a` is a unit in `Monoid.CoprodI H` if and only if `a` is a unit in
`H i`. -/
@[scoped simp]
theorem isUnit_coprodI_of_iff {i : I} {a : H i} :
    IsUnit (Monoid.CoprodI.of (M := H) a) ↔ IsUnit a :=
  ⟨fun h ↦ coprodProj_of_same i a ▸ h.map (coprodProj i), fun h ↦ h.map Monoid.CoprodI.of⟩

end FreeProductAPI

/-! ### Index-Block Decompositions and Unit Characterization -/

section IndexBlockAndUnits

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]

private lemma isUnit_of_coprodProj_coprodMk [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : FreeMonoid (Σ i, H i)} {k : I} (hk : IsUnit (coprodProj k (coprodMk w))) :
    ∀ p ∈ w.toList, p.1 = k → IsUnit p.2 := by
  rw [coprodMk_apply, map_list_prod, List.map_map] at hk
  rcases eq_or_ne w.toList [] with hnil | hne
  · simp [hnil]
  · have hmap_ne : List.map ((coprodProj k) ∘ fun p : Σ i, H i ↦ Monoid.CoprodI.of p.2)
        w.toList ≠ [] := mt List.map_eq_nil_iff.mp hne
    rw [IsDedekindFiniteMonoid.isUnit_list_prod_iff hmap_ne] at hk
    rintro ⟨i, a⟩ hp rfl
    have hmem := List.mem_map_of_mem (f := (coprodProj i) ∘ fun p : Σ j, H j ↦
      Monoid.CoprodI.of p.2) hp
    simpa [Function.comp_apply] using hk _ hmem

/-- If a formal word `w` is congruent to the empty word (`coprodMk w = 1`) over Dedekind-finite
summands, then every letter of `w` is a unit in its summand. -/
theorem isUnit_of_coprodMk_eq_one [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : FreeMonoid (Σ i, H i)} (hw : coprodMk w = 1) :
    ∀ p ∈ w.toList, IsUnit p.2 := fun p hp ↦
  isUnit_of_coprodProj_coprodMk (k := p.1) (by rw [hw, map_one]; exact isUnit_one) p hp rfl

/-- A nonempty list of formal words `B : List (FreeMonoid (Σ i, H i))` is an *index-block
decomposition* of `w` (with `coprodMk w ≠ 1`) if every block has non-trivial image in
`Monoid.CoprodI H`, `B.prod` is congruent to `w`, each block is nonempty and monochromatic, and
consecutive blocks lie in distinct summands. -/
def IsIndexBlockDecomp (w : FreeMonoid (Σ i, H i))
    (B : List (FreeMonoid (Σ i, H i))) : Prop :=
  coprodMk w ≠ 1 ∧ B ≠ [] ∧ (∀ b ∈ B, coprodMk b ≠ 1) ∧ coprodMk w = coprodMk B.prod ∧
    (∀ b ∈ B, b ≠ 1 ∧ ∃ i : I, ∀ p ∈ b.toList, p.1 = i) ∧
    B.IsChain fun b₁ b₂ ↦ ∀ p ∈ b₁.toList, ∀ q ∈ b₂.toList, p.1 ≠ q.1

/-- Definitional unfolding of `IsIndexBlockDecomp`. -/
theorem isIndexBlockDecomp_def (w : FreeMonoid (Σ i, H i))
    (B : List (FreeMonoid (Σ i, H i))) :
    IsIndexBlockDecomp w B =
      (coprodMk w ≠ 1 ∧ B ≠ [] ∧ (∀ b ∈ B, coprodMk b ≠ 1) ∧ coprodMk w = coprodMk B.prod ∧
        (∀ b ∈ B, b ≠ 1 ∧ ∃ i : I, ∀ p ∈ b.toList, p.1 = i) ∧
        B.IsChain fun b₁ b₂ ↦ ∀ p ∈ b₁.toList, ∀ q ∈ b₂.toList, p.1 ≠ q.1) := by rfl

/-- Explicit equivalence for `IsIndexBlockDecomp w B`. -/
@[simp]
theorem isIndexBlockDecomp_iff {w : FreeMonoid (Σ i, H i)}
    {B : List (FreeMonoid (Σ i, H i))} :
    IsIndexBlockDecomp w B ↔
      coprodMk w ≠ 1 ∧ B ≠ [] ∧ (∀ b ∈ B, coprodMk b ≠ 1) ∧ coprodMk w = coprodMk B.prod ∧
        (∀ b ∈ B, b ≠ 1 ∧ ∃ i : I, ∀ p ∈ b.toList, p.1 = i) ∧
        B.IsChain fun b₁ b₂ ↦ ∀ p ∈ b₁.toList, ∀ q ∈ b₂.toList, p.1 ≠ q.1 := by
  rw [isIndexBlockDecomp_def]

/-- Every formal word not congruent to the empty word admits an index-block decomposition. -/
theorem exists_isIndexBlockDecomp {w : FreeMonoid (Σ i, H i)} (hw : coprodMk w ≠ 1) :
    ∃ B : List (FreeMonoid (Σ i, H i)), IsIndexBlockDecomp w B := by
  let rw := reducedWord w
  refine ⟨rw.toList.map FreeMonoid.of, ?_⟩
  rw [isIndexBlockDecomp_iff]
  refine ⟨hw, fun hnil ↦ hw (reducedWord_eq_empty_iff.mp
    (Monoid.CoprodI.Word.ext (List.map_eq_nil_iff.mp hnil))), ?_, ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨⟨i, a⟩, hp, rfl⟩ := List.mem_map.mp hb
    rw [coprodMk_of, ne_eq, coprodI_of_eq_one_iff]; exact rw.ne_one ⟨i, a⟩ hp
  · have hprod : coprodMk (rw.toList.map FreeMonoid.of).prod = rw.prod := by
      rw [map_list_prod, List.map_map]; rfl
    rw [hprod, prod_reducedWord]
  · intro b hb
    obtain ⟨⟨i, a⟩, _, rfl⟩ := List.mem_map.mp hb
    exact ⟨FreeMonoid.of_ne_one _, i, fun p hp ↦ by
      simp only [FreeMonoid.toList_of, List.mem_singleton] at hp; rw [hp]⟩
  · rw [List.isChain_map]
    refine rw.chain_ne.imp fun {p q} hpq x hx y hy ↦ ?_
    simp only [FreeMonoid.toList_of, List.mem_singleton] at hx hy; rwa [hx, hy]

private lemma coprodMk_eq_of_monochromatic {b : FreeMonoid (Σ i, H i)} {i : I}
    (hmono : ∀ p ∈ b.toList, p.1 = i) :
    ∃ a : H i, coprodMk b = Monoid.CoprodI.of a := by
  induction b using FreeMonoid.inductionOn' with
  | one => exact ⟨1, by simp⟩
  | of_mul p w ih =>
    have hp : p.1 = i := hmono p (by simp)
    obtain ⟨a, ha⟩ := ih fun q hq ↦ hmono q (by simp [hq])
    rcases p with ⟨j, x⟩; dsimp only at hp; subst hp
    exact ⟨x * a, by rw [map_mul, coprodMk_of, ha, ← map_mul]⟩

private lemma toList_reducedWord_of_monochromatic {b : FreeMonoid (Σ i, H i)}
    (hb1 : coprodMk b ≠ 1) {i : I} (hmono : ∀ p ∈ b.toList, p.1 = i) :
    ∃ a : H i, a ≠ 1 ∧ coprodMk b = Monoid.CoprodI.of a ∧
      (reducedWord b).toList = [⟨i, a⟩] := by
  obtain ⟨a, ha⟩ := coprodMk_eq_of_monochromatic hmono
  have hane : a ≠ 1 := fun h ↦ hb1 (by simp [ha, h])
  exact ⟨a, hane, ha, by rw [reducedWord_def, ha, toList_coprodEquivWord_of_of_ne_one hane]⟩

/-- For an index-block decomposition `B` of `w`, each block `b ∈ B` reduces to a single letter in
`Monoid.CoprodI.Word H`, and `(reducedWord w).toList` is the concatenation of those singletons;
in particular `B` and `(reducedWord w).toList` are in `List.Forall₂` correspondence via
`coprodMk b = Monoid.CoprodI.of p.2`. -/
theorem IsIndexBlockDecomp.forall₂_reducedWord {w : FreeMonoid (Σ i, H i)}
    {B : List (FreeMonoid (Σ i, H i))} (hB : IsIndexBlockDecomp w B) :
    List.Forall₂ (fun b (p : Σ i, H i) ↦
      (∀ q ∈ b.toList, q.1 = p.1) ∧ coprodMk b = Monoid.CoprodI.of p.2)
      B (reducedWord w).toList := by
  rw [isIndexBlockDecomp_iff] at hB
  rcases hB with ⟨_, _, hb_ne1, hw_eq, hb_mono, hb_chain⟩
  have hex : ∀ b ∈ B, ∃ p : Σ i, H i,
      p.2 ≠ 1 ∧ (∀ q ∈ b.toList, q.1 = p.1) ∧ coprodMk b = Monoid.CoprodI.of p.2 := fun b hb ↦ by
    obtain ⟨_, i, hi⟩ := hb_mono b hb
    obtain ⟨a, ha1, hab, _⟩ := toList_reducedWord_of_monochromatic (hb_ne1 b hb) hi
    exact ⟨⟨i, a⟩, ha1, hi, hab⟩
  choose f hf_ne1 hf_idx hf_mk using hex
  let l : List (Σ i, H i) := B.attach.map fun x ↦ f x.1 x.2
  have hl_ne1 : ∀ p ∈ l, p.2 ≠ 1 := by
    intro p hp; obtain ⟨⟨b, hb⟩, _, rfl⟩ := List.mem_map.mp hp; exact hf_ne1 b hb
  have hl_chain : l.IsChain fun p q ↦ p.1 ≠ q.1 := by
    rw [List.isChain_map]
    have hattach_chain : B.attach.IsChain fun x y ↦
        ∀ p ∈ x.1.toList, ∀ q ∈ y.1.toList, p.1 ≠ q.1 :=
      (List.isChain_map (f := Subtype.val)).mp (by rwa [List.attach_map_subtype_val])
    refine hattach_chain.imp fun {x y} hxy ↦ ?_
    obtain ⟨px, hpx⟩ := List.exists_mem_of_ne_nil x.1.toList
      (fun h ↦ (hb_mono x.1 x.2).1 (FreeMonoid.ext h))
    obtain ⟨py, hpy⟩ := List.exists_mem_of_ne_nil y.1.toList
      (fun h ↦ (hb_mono y.1 y.2).1 (FreeMonoid.ext h))
    rw [← hf_idx x.1 x.2 px hpx, ← hf_idx y.1 y.2 py hpy]; exact hxy px hpx py hpy
  have hl_prod : (l.map fun p ↦ Monoid.CoprodI.of p.2).prod = coprodMk w := by
    rw [hw_eq, map_list_prod]; congr 1; rw [List.map_map]
    conv_rhs => rw [← List.attach_map_subtype_val B, List.map_map]
    exact List.map_congr_left fun ⟨b, hb⟩ _ ↦ (hf_mk b hb).symm
  have hl_eq : (reducedWord w).toList = l := by
    rw [reducedWord_def, ← hl_prod, toList_coprodEquivWord_list_prod hl_ne1 hl_chain]
  rw [hl_eq]
  have hrel : List.Forall₂ (fun b (p : Σ i, H i) ↦
      (∀ q ∈ b.toList, q.1 = p.1) ∧ coprodMk b = Monoid.CoprodI.of p.2)
      (B.attach.map Subtype.val) l := by
    dsimp only [l]; rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff]
    exact List.forall₂_same.mpr fun ⟨b, hb⟩ _ ↦ ⟨hf_idx b hb, hf_mk b hb⟩
  rwa [List.attach_map_subtype_val] at hrel

/-- Uniqueness of index-block decompositions up to congruence: any two index-block decompositions
of `w` have the same length and pairwise congruent blocks. -/
theorem IsIndexBlockDecomp.forall₂_coprodMk_eq {w : FreeMonoid (Σ i, H i)}
    {B B' : List (FreeMonoid (Σ i, H i))}
    (hB : IsIndexBlockDecomp w B) (hB' : IsIndexBlockDecomp w B') :
    List.Forall₂ (fun b b' ↦ coprodMk b = coprodMk b') B B' := by
  have h1 := List.forall₂_iff_get.mp hB.forall₂_reducedWord
  have h2 := List.forall₂_iff_get.mp hB'.forall₂_reducedWord
  refine List.forall₂_iff_get.mpr ⟨h1.1.trans h2.1.symm, fun j hj hj' ↦ ?_⟩
  have hlen : j < (reducedWord w).toList.length := h1.1 ▸ hj
  exact (h1.2 j hj hlen).2.trans (h2.2 j hj' hlen).2.symm

/-- Two index-block decompositions of `w` have equal length. -/
theorem IsIndexBlockDecomp.length_eq {w : FreeMonoid (Σ i, H i)}
    {B B' : List (FreeMonoid (Σ i, H i))}
    (hB : IsIndexBlockDecomp w B) (hB' : IsIndexBlockDecomp w B') :
    B.length = B'.length := (hB.forall₂_coprodMk_eq hB').length_eq

/-- Matching blocks of two index-block decompositions of `w` have equal image in
`Monoid.CoprodI H` (hence are congruent modulo `coprodCongr H`). -/
theorem IsIndexBlockDecomp.coprodMk_getElem_eq {w : FreeMonoid (Σ i, H i)}
    {B B' : List (FreeMonoid (Σ i, H i))}
    (hB : IsIndexBlockDecomp w B) (hB' : IsIndexBlockDecomp w B')
    (j : ℕ) (hj : j < B.length) (hj' : j < B'.length) :
    coprodMk B[j] = coprodMk B'[j] :=
  (List.forall₂_iff_get.mp (hB.forall₂_coprodMk_eq hB')).2 j hj hj'

/-- If `w` is congruent to a single-letter word `(b, k)`, then every letter `(a_j, i_j)` of `w`
with `i_j ≠ k` is a unit in `H i_j`. -/
theorem isUnit_of_coprodMk_eq_of [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : FreeMonoid (Σ i, H i)} {k : I} {b : H k}
    (hw : coprodMk w = Monoid.CoprodI.of b) :
    ∀ p ∈ w.toList, p.1 ≠ k → IsUnit p.2 := fun p hp hpk ↦
  isUnit_of_coprodProj_coprodMk (k := p.1)
    (by rw [hw, coprodProj_of_ne hpk.symm]; exact isUnit_one) p hp rfl

/-- The congruence class of `w` in `Monoid.CoprodI H` is a unit if and only if every letter of `w`
is a unit in its summand. -/
theorem isUnit_coprodMk_iff [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : FreeMonoid (Σ i, H i)} :
    IsUnit (coprodMk w) ↔ ∀ p ∈ w.toList, IsUnit p.2 := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨v, hv⟩ := coprodMk_surjective (↑u⁻¹ : Monoid.CoprodI H)
    have h1 : coprodMk (w * v) = 1 := by rw [map_mul, ← hu, hv, Units.mul_inv]
    exact fun p hp ↦ isUnit_of_coprodMk_eq_one h1 p (by simp [hp])
  · rw [coprodMk_apply]; generalize w.toList = l
    induction l with
    | nil => simp
    | cons p tl ih =>
      intro hp; rw [List.map_cons, List.prod_cons]
      exact (isUnit_coprodI_of_iff.mpr (hp p List.mem_cons_self)).mul
        (ih fun q hq ↦ hp q (List.mem_cons_of_mem _ hq))

/-- For a reduced word `w`, `w.prod` is a unit in `Monoid.CoprodI H` if and only if every letter
of `w` is a unit in its summand. -/
theorem isUnit_word_prod_iff [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : Monoid.CoprodI.Word H} :
    IsUnit w.prod ↔ ∀ p ∈ w.toList, IsUnit p.2 := by
  rw [← coprodMk_wordToFreeMonoid, isUnit_coprodMk_iff, toList_wordToFreeMonoid]

/-- The free product of Dedekind-finite monoids is Dedekind-finite. -/
theorem isDedekindFiniteMonoid_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsDedekindFiniteMonoid (H i)] :
    IsDedekindFiniteMonoid (Monoid.CoprodI H) where
  mul_eq_one_symm {x y} hxy := by
    obtain ⟨wx, rfl⟩ := coprodMk_surjective x; obtain ⟨wy, rfl⟩ := coprodMk_surjective y
    rw [← map_mul] at hxy
    have hall := isUnit_of_coprodMk_eq_one hxy
    obtain ⟨u, hu⟩ := (isUnit_coprodMk_iff (w := wx)).mpr fun p hp ↦ hall p (by simp [hp])
    have hy : coprodMk wy = (u⁻¹ : (Monoid.CoprodI H)ˣ) := by
      calc
        coprodMk wy = (u⁻¹ : (Monoid.CoprodI H)ˣ) * ((u : Monoid.CoprodI H) * coprodMk wy) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (u⁻¹ : (Monoid.CoprodI H)ˣ) := by rw [hu, ← map_mul, hxy, mul_one]
    rw [hy, ← hu, Units.inv_mul]

end IndexBlockAndUnits

/-! ### No-Cascade Boundary Reductions for Reduced Words -/

section NoCascade

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]

/-- Split a reduced word `w : Monoid.CoprodI.Word H` at index `i` on the left into `(m, rest)`
with `m : H i`, `rest : List (Σ k, H k)` not starting at index `i`, and
`w.prod = of m * (rest.map of).prod`. -/
noncomputable def wordSplitFirst (i : I) (w : Monoid.CoprodI.Word H) :
    H i × List (Σ k, H k) := by
  classical
  exact match w.toList with
    | [] => (1, [])
    | ⟨j, x⟩ :: tl => if h : j = i then (h ▸ x, tl) else (1, ⟨j, x⟩ :: tl)

/-- Properties of `wordSplitFirst i w`: factorization of `w.prod`, reducedness of the tail list,
and absence of index `i` at its head. -/
theorem wordSplitFirst_spec (i : I) (w : Monoid.CoprodI.Word H) :
    let mr := wordSplitFirst i w
    w.prod = Monoid.CoprodI.of mr.1 * (mr.2.map fun p ↦ Monoid.CoprodI.of p.2).prod ∧
      (∀ p ∈ mr.2, p.2 ≠ 1) ∧
      (mr.2.IsChain fun p q ↦ p.1 ≠ q.1) ∧
      (∀ p ∈ mr.2.head?, p.1 ≠ i) := by
  classical
  dsimp only [wordSplitFirst]
  rcases hw : w.toList with _ | ⟨⟨j, x⟩, tl⟩
  · simp [Monoid.CoprodI.Word.prod, hw]
  · have hne1 := hw ▸ w.ne_one
    have hch := hw ▸ w.chain_ne
    by_cases h : j = i
    · subst h; simp only [↓reduceDIte]
      refine ⟨by simp [Monoid.CoprodI.Word.prod, hw],
        fun p hp ↦ hne1 p (List.mem_cons_of_mem _ hp), hch.tail,
        fun p hp ↦ ((List.isChain_cons.mp hch).1 p hp).symm⟩
    · simp only [h, ↓reduceDIte]
      refine ⟨by simp [Monoid.CoprodI.Word.prod, hw], hne1, hch, fun p hp ↦ ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
      exact hp ▸ h

/-- Split a reduced word `w : Monoid.CoprodI.Word H` at index `i` on the right into `(init, m)`
with `init : List (Σ k, H k)` not ending at index `i`, `m : H i`, and
`w.prod = (init.map of).prod * of m`. -/
noncomputable def wordSplitLast (i : I) (w : Monoid.CoprodI.Word H) :
    List (Σ k, H k) × H i := by
  classical
  exact if hne : w.toList = [] then ([], 1)
    else
      let p := w.toList.getLast hne
      if h : p.1 = i then (w.toList.dropLast, h ▸ p.2) else (w.toList, 1)

/-- Properties of `wordSplitLast i w`: factorization of `w.prod`, reducedness of the prefix list,
and absence of index `i` at its last entry. -/
theorem wordSplitLast_spec (i : I) (w : Monoid.CoprodI.Word H) :
    let im := wordSplitLast i w
    w.prod = (im.1.map fun p ↦ Monoid.CoprodI.of p.2).prod * Monoid.CoprodI.of im.2 ∧
      (∀ p ∈ im.1, p.2 ≠ 1) ∧
      (im.1.IsChain fun p q ↦ p.1 ≠ q.1) ∧
      (∀ p ∈ im.1.getLast?, p.1 ≠ i) := by
  classical
  dsimp only [wordSplitLast]
  by_cases hne : w.toList = []
  · simp [Monoid.CoprodI.Word.prod, hne]
  · simp only [hne, ↓reduceDIte]
    have hsplit : w.toList = w.toList.dropLast ++ [w.toList.getLast hne] :=
      (List.dropLast_append_getLast hne).symm
    have hne1 := w.ne_one
    have hch := w.chain_ne
    rcases hp : w.toList.getLast hne with ⟨j, x⟩
    rw [hp] at hsplit
    by_cases h : j = i
    · subst h; simp only [↓reduceDIte]
      have hch' := hsplit ▸ hch
      have hw_prod : w.prod =
          (w.toList.dropLast.map fun p ↦ Monoid.CoprodI.of p.2).prod * Monoid.CoprodI.of x := by
        rw [Monoid.CoprodI.Word.prod]
        refine Eq.trans (congrArg (fun l : List (Σ k, H k) ↦
          (l.map fun p ↦ Monoid.CoprodI.of p.2).prod) hsplit) ?_
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
      refine ⟨hw_prod, fun q hq ↦ hne1 q (List.mem_of_mem_dropLast hq), hch'.left_of_append,
        fun q hq ↦ (List.isChain_append.mp hch').2.2 q hq ⟨j, x⟩ (by simp)⟩
    · simp only [h, ↓reduceDIte]
      refine ⟨by simp [Monoid.CoprodI.Word.prod], hne1, hch, fun q hq ↦ ?_⟩
      rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq, hp] at hq
      exact hq ▸ h

/-- Right no-cascade reduction: if a reduced list `l` ends with a non-unit `⟨i, x⟩`, multiplying
by `w.prod` on the right merges at most the first letter of `w` into `⟨i, x * m⟩` (which remains
a non-unit) with zero further cancellations. -/
theorem toList_coprodEquivWord_mul_right [∀ k, IsDedekindFiniteMonoid (H k)]
    {init : List (Σ k, H k)} {i : I} {x : H i}
    (h1 : ∀ p ∈ init ++ [(⟨i, x⟩ : Σ k, H k)], p.2 ≠ 1)
    (hc : (init ++ [(⟨i, x⟩ : Σ k, H k)]).IsChain fun p q ↦ p.1 ≠ q.1)
    (hx : ¬IsUnit x) (w : Monoid.CoprodI.Word H) :
    (coprodEquivWord (((init ++ [(⟨i, x⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod *
      w.prod)).toList =
      init ++ (⟨i, x * (wordSplitFirst i w).1⟩ :: (wordSplitFirst i w).2) ∧
    ¬IsUnit (x * (wordSplitFirst i w).1) := by
  obtain ⟨hw_prod, hr_ne1, hr_ch, hr_head⟩ := wordSplitFirst_spec i w
  set m := (wordSplitFirst i w).1
  set rest := (wordSplitFirst i w).2
  have hxm_nu : ¬IsUnit (x * m) := fun hu ↦ hx (IsUnit.mul_iff.mp hu).1
  have hl_ne1 : ∀ p ∈ init ++ (⟨i, x * m⟩ :: rest), p.2 ≠ 1 := by
    rintro p hp
    rcases List.mem_append.mp hp with hpi | hpt
    · exact h1 p (List.mem_append_left _ hpi)
    · rcases List.mem_cons.mp hpt with rfl | hpr
      · exact fun (h : x * m = 1) ↦ hxm_nu (h ▸ isUnit_one)
      · exact hr_ne1 p hpr
  have hl_ch : (init ++ (⟨i, x * m⟩ :: rest)).IsChain fun p q ↦ p.1 ≠ q.1 := by
    rw [List.isChain_append] at hc ⊢
    refine ⟨hc.1, List.isChain_cons.mpr ⟨fun q hq ↦ (hr_head q hq).symm, hr_ch⟩,
      fun p hp q hq ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    exact hq ▸ hc.2.2 p hp ⟨i, x⟩ (by simp)
  have hprod : (((init ++ [(⟨i, x⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod *
      w.prod) = ((init ++ (⟨i, x * m⟩ :: rest)).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
    rw [hw_prod]; simp [mul_assoc]
  exact ⟨hprod ▸ toList_coprodEquivWord_list_prod hl_ne1 hl_ch, hxm_nu⟩

/-- Left no-cascade reduction: if a reduced list `l` starts with a non-unit `⟨i, x⟩`, multiplying
by `w.prod` on the left merges at most the last letter of `w` into `⟨i, m * x⟩` (which remains
a non-unit) with zero further cancellations. -/
theorem toList_coprodEquivWord_mul_left [∀ k, IsDedekindFiniteMonoid (H k)]
    {i : I} {x : H i} {tl : List (Σ k, H k)}
    (h1 : ∀ p ∈ (⟨i, x⟩ : Σ k, H k) :: tl, p.2 ≠ 1)
    (hc : ((⟨i, x⟩ : Σ k, H k) :: tl).IsChain fun p q ↦ p.1 ≠ q.1)
    (hx : ¬IsUnit x) (w : Monoid.CoprodI.Word H) :
    (coprodEquivWord (w.prod *
      (((⟨i, x⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod))).toList =
      (wordSplitLast i w).1 ++ (⟨i, (wordSplitLast i w).2 * x⟩ :: tl) ∧
    ¬IsUnit ((wordSplitLast i w).2 * x) := by
  obtain ⟨hw_prod, hi_ne1, hi_ch, hi_last⟩ := wordSplitLast_spec i w
  set init := (wordSplitLast i w).1
  set m := (wordSplitLast i w).2
  have hmx_nu : ¬IsUnit (m * x) := fun hu ↦ hx (IsUnit.mul_iff.mp hu).2
  have hl_ne1 : ∀ p ∈ init ++ (⟨i, m * x⟩ :: tl), p.2 ≠ 1 := by
    rintro p hp
    rcases List.mem_append.mp hp with hpi | hpt
    · exact hi_ne1 p hpi
    · rcases List.mem_cons.mp hpt with rfl | hpr
      · exact fun (h : m * x = 1) ↦ hmx_nu (h ▸ isUnit_one)
      · exact h1 p (List.mem_cons_of_mem _ hpr)
  have hl_ch : (init ++ (⟨i, m * x⟩ :: tl)).IsChain fun p q ↦ p.1 ≠ q.1 := by
    rw [List.isChain_cons] at hc; rw [List.isChain_append]
    refine ⟨hi_ch, List.isChain_cons.mpr ⟨hc.1, hc.2⟩, fun p hp q hq ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
    exact hq ▸ hi_last p hp
  have hprod : (w.prod * (((⟨i, x⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod)) =
      ((init ++ (⟨i, m * x⟩ :: tl)).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
    rw [hw_prod]; simp [mul_assoc]
  exact ⟨hprod ▸ toList_coprodEquivWord_list_prod hl_ne1 hl_ch, hmx_nu⟩

/-- Every non-unit reduced word splits as a reduced prefix ending in a non-unit followed by a
reduced unit suffix. -/
theorem exists_word_split_last_not_isUnit [∀ k, IsDedekindFiniteMonoid (H k)]
    {w : Monoid.CoprodI.Word H} (hw : ¬IsUnit w.prod) :
    ∃ (init : List (Σ k, H k)) (i : I) (x : H i) (u : Monoid.CoprodI.Word H),
      ¬IsUnit x ∧ IsUnit u.prod ∧
      (∀ p ∈ init ++ [(⟨i, x⟩ : Σ k, H k)], p.2 ≠ 1) ∧
      ((init ++ [(⟨i, x⟩ : Σ k, H k)]).IsChain fun p q ↦ p.1 ≠ q.1) ∧
      w.toList = init ++ [(⟨i, x⟩ : Σ k, H k)] ++ u.toList ∧
      w.prod = ((init ++ [(⟨i, x⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod *
        u.prod := by
  have hSplit : ∀ l : List (Σ k, H k), (∃ p ∈ l, ¬IsUnit p.2) →
      ∃ (init : List (Σ k, H k)) (i : I) (x : H i) (suf : List (Σ k, H k)),
        ¬IsUnit x ∧ (∀ p ∈ suf, IsUnit p.2) ∧ l = init ++ [(⟨i, x⟩ : Σ k, H k)] ++ suf := by
    intro l; induction l with
    | nil => rintro ⟨_, hp, _⟩; cases hp
    | cons hd tl ih =>
      intro hex
      by_cases htl : ∃ p ∈ tl, ¬IsUnit p.2
      · obtain ⟨init, i, x, suf, hx, hsuf, htl_eq⟩ := ih htl
        exact ⟨hd :: init, i, x, suf, hx, hsuf, by simp [htl_eq]⟩
      · push Not at htl; rcases hd with ⟨i, x⟩
        refine ⟨[], i, x, tl, ?_, htl, rfl⟩
        rcases hex with ⟨p, hp, hnp⟩
        rcases List.mem_cons.mp hp with rfl | hm
        · exact hnp
        · exact absurd (htl p hm) hnp
  have hex : ∃ p ∈ w.toList, ¬IsUnit p.2 := by
    by_contra h; push Not at h; exact hw (isUnit_word_prod_iff.mpr h)
  obtain ⟨init, i, x, suf, hx, hsuf, hlist⟩ := hSplit w.toList hex
  have hch_all := hlist ▸ w.chain_ne
  let u : Monoid.CoprodI.Word H :=
    ⟨suf, fun p hp ↦ w.ne_one p (hlist ▸ List.mem_append_right _ hp), hch_all.right_of_append⟩
  refine ⟨init, i, x, u, hx, isUnit_word_prod_iff.mpr hsuf,
    fun p hp ↦ w.ne_one p (hlist ▸ List.mem_append_left _ hp), hch_all.left_of_append, hlist, ?_⟩
  conv_lhs => rw [Monoid.CoprodI.Word.prod, hlist]
  simp [Monoid.CoprodI.Word.prod, u, mul_assoc]

/-- Every non-unit reduced word splits as a reduced unit prefix followed by a reduced suffix
starting with a non-unit. -/
theorem exists_word_split_first_not_isUnit [∀ k, IsDedekindFiniteMonoid (H k)]
    {w : Monoid.CoprodI.Word H} (hw : ¬IsUnit w.prod) :
    ∃ (u : Monoid.CoprodI.Word H) (i : I) (x : H i) (tl : List (Σ k, H k)),
      IsUnit u.prod ∧ ¬IsUnit x ∧
      (∀ p ∈ (⟨i, x⟩ : Σ k, H k) :: tl, p.2 ≠ 1) ∧
      (((⟨i, x⟩ : Σ k, H k) :: tl).IsChain fun p q ↦ p.1 ≠ q.1) ∧
      w.toList = u.toList ++ (⟨i, x⟩ :: tl) ∧
      w.prod = u.prod * (((⟨i, x⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod) := by
  have hSplit : ∀ l : List (Σ k, H k), (∃ p ∈ l, ¬IsUnit p.2) →
      ∃ (pre : List (Σ k, H k)) (i : I) (x : H i) (tl : List (Σ k, H k)),
        (∀ p ∈ pre, IsUnit p.2) ∧ ¬IsUnit x ∧ l = pre ++ (⟨i, x⟩ :: tl) := by
    intro l; induction l with
    | nil => rintro ⟨_, hp, _⟩; cases hp
    | cons hd rest ih =>
      intro hex
      by_cases hhd : IsUnit hd.2
      · have hrest : ∃ p ∈ rest, ¬IsUnit p.2 := by
          rcases hex with ⟨p, hp, hnp⟩
          exact (List.mem_cons.mp hp).elim (fun h ↦ absurd (h ▸ hhd) hnp) fun hm ↦ ⟨p, hm, hnp⟩
        obtain ⟨pre, i, x, tl, hpre, hx, hrest_eq⟩ := ih hrest
        refine ⟨hd :: pre, i, x, tl, fun p hp ↦ ?_, hx, by simp [hrest_eq]⟩
        exact (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hhd) (hpre p)
      · rcases hd with ⟨i, x⟩; exact ⟨[], i, x, rest, by simp, hhd, rfl⟩
  have hex : ∃ p ∈ w.toList, ¬IsUnit p.2 := by
    by_contra h; push Not at h; exact hw (isUnit_word_prod_iff.mpr h)
  obtain ⟨pre, i, x, tl, hpre, hx, hlist⟩ := hSplit w.toList hex
  have hch_all := hlist ▸ w.chain_ne
  let u : Monoid.CoprodI.Word H :=
    ⟨pre, fun p hp ↦ w.ne_one p (hlist ▸ List.mem_append_left _ hp), hch_all.left_of_append⟩
  refine ⟨u, i, x, tl, isUnit_word_prod_iff.mpr hpre, hx,
    fun p hp ↦ w.ne_one p (hlist ▸ List.mem_append_right _ hp), hch_all.right_of_append,
    hlist, ?_⟩
  conv_lhs => rw [Monoid.CoprodI.Word.prod, hlist]
  simp [Monoid.CoprodI.Word.prod, u]

end NoCascade

/-! ### Atom Characterization and Atomicity of the Free Product -/

section AtomsAndAtomicity

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]

/-- An atom `a : H i` embeds via `Monoid.CoprodI.of` as an atom of `Monoid.CoprodI H` when all
summands are Dedekind-finite. -/
theorem irreducible_coprodI_of_of_irreducible [∀ i, IsDedekindFiniteMonoid (H i)]
    {i : I} {a : H i} (ha : Irreducible a) :
    Irreducible (Monoid.CoprodI.of (M := H) a) := by
  have := isDedekindFiniteMonoid_coprodI H
  refine ⟨isUnit_coprodI_of_iff.not.mpr ha.not_isUnit, fun b c hbc ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hnb, hnc⟩
  have hnb_w : ¬IsUnit (coprodEquivWord b).prod := by rwa [prod_coprodEquivWord]
  obtain ⟨init_b, j, x, u, hx, _, h1_b, hch_b, _, hb_prod⟩ :=
    exists_word_split_last_not_isUnit hnb_w
  rw [prod_coprodEquivWord] at hb_prod
  let d : Monoid.CoprodI H := u.prod * c
  have hnd : ¬IsUnit d := fun hd ↦ hnc (IsUnit.mul_iff.mp hd).2
  let wd := coprodEquivWord d
  have hmul : Monoid.CoprodI.of a =
      ((init_b ++ [(⟨j, x⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod * wd.prod := by
    rw [prod_coprodEquivWord, hbc, hb_prod, mul_assoc]
  obtain ⟨htoList, _⟩ := toList_coprodEquivWord_mul_right h1_b hch_b hx wd
  rw [← hmul, toList_coprodEquivWord_of_of_ne_one ha.ne_one] at htoList
  have hlen := congrArg List.length htoList
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hinit_nil : init_b = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hrest_nil : (wordSplitFirst j wd).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hd_eq : d = Monoid.CoprodI.of (wordSplitFirst j wd).1 := by
    have hspec := (wordSplitFirst_spec j wd).1
    rw [prod_coprodEquivWord, hrest_nil] at hspec
    simpa using hspec
  have hnm : ¬IsUnit (wordSplitFirst j wd).1 := by
    rw [← isUnit_coprodI_of_iff, ← hd_eq]
    exact hnd
  rw [hinit_nil, hrest_nil, List.nil_append, List.singleton_inj] at htoList
  rcases Sigma.mk.inj htoList with ⟨hji, hxa⟩
  subst hji
  rw [heq_eq_eq] at hxa
  exact (ha.isUnit_or_isUnit hxa).elim hx hnm

/-- `Monoid.CoprodI.of a` is irreducible in `Monoid.CoprodI H` if and only if `a` is irreducible
in `H i` (over Dedekind-finite summands). -/
@[scoped simp]
theorem irreducible_coprodI_of_iff [∀ i, IsDedekindFiniteMonoid (H i)]
    {i : I} {a : H i} :
    Irreducible (Monoid.CoprodI.of (M := H) a) ↔ Irreducible a := by
  refine ⟨fun h ↦ ⟨isUnit_coprodI_of_iff.mpr.mt h.not_isUnit, fun x y hxy ↦ ?_⟩,
    irreducible_coprodI_of_of_irreducible⟩
  subst hxy
  rcases h.isUnit_or_isUnit (map_mul Monoid.CoprodI.of x y) with hx | hy
  · exact Or.inl (isUnit_coprodI_of_iff.mp hx)
  · exact Or.inr (isUnit_coprodI_of_iff.mp hy)

/-- Reduced-word atom characterization: for `w : Monoid.CoprodI.Word H`, `w.prod` is irreducible
if and only if `w.toList` decomposes as `u.toList ++ [⟨i, a⟩] ++ v.toList` for reduced unit words
`u, v` and an atom `a : H i`. -/
theorem irreducible_word_prod_iff_toList [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : Monoid.CoprodI.Word H} :
    Irreducible w.prod ↔
      ∃ (u v : Monoid.CoprodI.Word H) (i : I) (a : H i),
        IsUnit u.prod ∧ IsUnit v.prod ∧ Irreducible a ∧
        w.toList = u.toList ++ [(⟨i, a⟩ : Σ k, H k)] ++ v.toList := by
  have := isDedekindFiniteMonoid_coprodI H
  constructor
  · intro hw
    obtain ⟨u, i, a, tl, hu, hna, h1_suf, hch_suf, hw_eq, hw_prod⟩ :=
      exists_word_split_first_not_isUnit hw.not_isUnit
    let w_tl : Monoid.CoprodI.Word H :=
      ⟨tl, fun p hp ↦ h1_suf p (List.mem_cons_of_mem _ hp), hch_suf.tail⟩
    have htl_prod : (((⟨i, a⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod) =
        Monoid.CoprodI.of a * w_tl.prod := by
      simp [Monoid.CoprodI.Word.prod, w_tl]
    rw [htl_prod] at hw_prod
    have hirr_av : Irreducible (Monoid.CoprodI.of a * w_tl.prod) := by
      obtain ⟨uu, huu⟩ := hu
      rw [← huu] at hw_prod
      exact (irreducible_units_mul uu).mp (hw_prod ▸ hw)
    have hv : IsUnit w_tl.prod := by
      rcases hirr_av.isUnit_or_isUnit rfl with ha_u | hv_u
      · exact absurd (isUnit_coprodI_of_iff.mp ha_u) hna
      · exact hv_u
    have hirr_a : Irreducible a := by
      obtain ⟨uv, huv⟩ := hv
      rw [← huv, irreducible_mul_units uv, irreducible_coprodI_of_iff] at hirr_av
      exact hirr_av
    refine ⟨u, w_tl, i, a, hu, hv, hirr_a, ?_⟩
    simp [hw_eq, w_tl]
  · rintro ⟨u, v, i, a, hu, hv, ha, hw_eq⟩
    have hw_prod : w.prod = u.prod * Monoid.CoprodI.of a * v.prod := by
      conv_lhs => rw [Monoid.CoprodI.Word.prod, hw_eq]
      simp [Monoid.CoprodI.Word.prod, mul_assoc]
    obtain ⟨uu, huu⟩ := hu
    obtain ⟨uv, huv⟩ := hv
    rw [hw_prod, ← huu, ← huv]
    exact (irreducible_units_mul_units_iff.mp (irreducible_coprodI_of_of_irreducible ha)) uu uv

/-- Element-level characterization of irreducible elements in `Monoid.CoprodI H`. -/
theorem irreducible_coprodI_iff [∀ i, IsDedekindFiniteMonoid (H i)]
    {x : Monoid.CoprodI H} :
    Irreducible x ↔
      ∃ (u v : Monoid.CoprodI H) (i : I) (a : H i),
        IsUnit u ∧ IsUnit v ∧ Irreducible a ∧ x = u * Monoid.CoprodI.of a * v := by
  have := isDedekindFiniteMonoid_coprodI H
  constructor
  · intro hx
    rw [← prod_coprodEquivWord x] at hx
    obtain ⟨wu, wv, i, a, hu, hv, ha, hlist⟩ := irreducible_word_prod_iff_toList.mp hx
    refine ⟨wu.prod, wv.prod, i, a, hu, hv, ha, ?_⟩
    conv_lhs => rw [← prod_coprodEquivWord x, Monoid.CoprodI.Word.prod, hlist]
    simp [Monoid.CoprodI.Word.prod, mul_assoc]
  · rintro ⟨u, v, i, a, ⟨uu, rfl⟩, ⟨uv, rfl⟩, ha, rfl⟩
    exact (irreducible_units_mul_units_iff.mp (irreducible_coprodI_of_of_irreducible ha)) uu uv

/-- Formal-word characterization of irreducible elements in `Monoid.CoprodI H`. -/
theorem irreducible_coprodMk_iff [∀ i, IsDedekindFiniteMonoid (H i)]
    {w : FreeMonoid (Σ i, H i)} :
    Irreducible (coprodMk w) ↔
      ∃ (u v : FreeMonoid (Σ i, H i)) (i : I) (a : H i),
        IsUnit (coprodMk u) ∧ IsUnit (coprodMk v) ∧ Irreducible a ∧
        coprodMk w = coprodMk (u * FreeMonoid.of ⟨i, a⟩ * v) := by
  rw [irreducible_coprodI_iff]
  constructor
  · rintro ⟨u, v, i, a, hu, hv, ha, h_eq⟩
    obtain ⟨wu, rfl⟩ := coprodMk_surjective u
    obtain ⟨wv, rfl⟩ := coprodMk_surjective v
    refine ⟨wu, wv, i, a, hu, hv, ha, ?_⟩
    simpa [map_mul] using h_eq
  · rintro ⟨wu, wv, i, a, hu, hv, ha, h_eq⟩
    refine ⟨coprodMk wu, coprodMk wv, i, a, hu, hv, ha, ?_⟩
    simpa [map_mul] using h_eq

private lemma lengthSet_coprodI_of_nonempty [∀ i, IsAtomicMulMonoid (H i)]
    {i : I} {a : H i} (ha : ¬IsUnit a) :
    (Monoid.lengthSet (Monoid.CoprodI.of (M := H) a)).Nonempty := by
  have := isDedekindFiniteMonoid_coprodI H
  obtain ⟨z, hz⟩ := IsAtomicMulMonoid.exists_factorization a ha
  let f : {b : H i // Irreducible b} → {y : Monoid.CoprodI H // Irreducible y} :=
    fun b ↦ ⟨Monoid.CoprodI.of b.1, irreducible_coprodI_of_of_irreducible b.2⟩
  refine ⟨(FreeMonoid.map f z).toList.length, FreeMonoid.map f z, ?_, rfl⟩
  rw [Monoid.mem_atomicFactorizationsOf_iff] at hz ⊢
  rw [Monoid.atomicFactorizationMap_apply, FreeMonoid.toList_map, List.map_map]
  have hcomp : (Subtype.val ∘ f) = (Monoid.CoprodI.of (M := H) ∘ Subtype.val) := rfl
  rw [hcomp, ← List.map_map, ← map_list_prod, ← Monoid.atomicFactorizationMap_apply, hz]

/-- The free product of atomic multiplicative monoids is an atomic multiplicative monoid. -/
theorem isAtomicMulMonoid_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] :
    IsAtomicMulMonoid (Monoid.CoprodI H) := by
  have := isDedekindFiniteMonoid_coprodI H
  rw [isAtomicMulMonoid_iff]
  have hWord : ∀ (n : ℕ) (w : Monoid.CoprodI.Word H),
      w.toList.length = n → ¬IsUnit w.prod → (Monoid.lengthSet w.prod).Nonempty := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hlen hnw
      obtain ⟨u, i, a, tl, hu, hna, h1, hch, hw_eq, hw_prod⟩ :=
        exists_word_split_first_not_isUnit hnw
      let w_tl : Monoid.CoprodI.Word H :=
        ⟨tl, fun p hp ↦ h1 p (List.mem_cons_of_mem _ hp), hch.tail⟩
      have hprod : w.prod = u.prod * Monoid.CoprodI.of a * w_tl.prod := by
        rw [hw_prod]; simp [Monoid.CoprodI.Word.prod, w_tl, mul_assoc]
      have hna_of : ¬IsUnit (Monoid.CoprodI.of (M := H) a) :=
        isUnit_coprodI_of_iff.not.mpr hna
      by_cases hr : IsUnit w_tl.prod
      · rw [hprod, Monoid.lengthSet_units_mul_units hna_of hu hr]
        exact lengthSet_coprodI_of_nonempty hna
      · have hlt : w_tl.toList.length < n := by
          rw [← hlen, hw_eq]; simp [w_tl]; omega
        obtain ⟨k₁, hk₁⟩ : (Monoid.lengthSet (u.prod * Monoid.CoprodI.of a)).Nonempty := by
          rw [Monoid.lengthSet_isUnit_mul hu hna_of]
          exact lengthSet_coprodI_of_nonempty hna
        obtain ⟨k₂, hk₂⟩ := ih w_tl.toList.length hlt w_tl rfl hr
        exact ⟨k₁ + k₂, hprod ▸ Monoid.add_mem_lengthSet_mul hk₁ hk₂⟩
  intro x hx
  have hwx : ¬IsUnit (coprodEquivWord x).prod := by rwa [prod_coprodEquivWord]
  obtain ⟨_, z, hz, _⟩ := hWord _ (coprodEquivWord x) rfl hwx
  rw [prod_coprodEquivWord] at hz
  exact ⟨z, hz⟩

end AtomsAndAtomicity

/-! ### Preservation of Cancellativity Properties -/

section CancellativityProperties

variable {I : Type*}

private lemma isDedekindFiniteMonoid_of_isUnitCancellative (M : Type*) [Monoid M]
    [IsUnitCancellativeMonoid M] : IsDedekindFiniteMonoid M where
  mul_eq_one_symm {x y} hxy := by
    obtain ⟨u, hu_eq⟩ := IsUnitCancellativeMonoid.isUnit_of_mul_eq_left x (y * x)
      (by rw [← mul_assoc, hxy, one_mul])
    have hsq : (u : M) * (u : M) = (u : M) := by
      calc
        (u : M) * (u : M) = y * ((x * y) * x) := by rw [hu_eq]; simp [mul_assoc]
        _ = (u : M) := by rw [hxy, one_mul, ← hu_eq]
    have hu1 : (u : M) = 1 := by
      calc
        (u : M) = (u⁻¹ : Mˣ) * ((u : M) * (u : M)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = 1 := by rw [hsq, Units.inv_mul]
    rw [← hu_eq, hu1]

private lemma isUnit_conj_iff {M : Type*} [Monoid M] (u : Mˣ) (x : M) :
    IsUnit ((u : M) * x * (u⁻¹ : Mˣ)) ↔ IsUnit x :=
  ⟨fun h ↦ by simpa [mul_assoc] using (u⁻¹.isUnit.mul h).mul u.isUnit,
   fun h ↦ (u.isUnit.mul h).mul u⁻¹.isUnit⟩

private lemma isUnit_inv_conj_iff {M : Type*} [Monoid M] (u : Mˣ) (x : M) :
    IsUnit ((u⁻¹ : Mˣ) * x * (u : M)) ↔ IsUnit x :=
  isUnit_conj_iff u⁻¹ x

private lemma core_sandwich_eq {H : I → Type*} [∀ i, Monoid (H i)]
    [∀ i, IsDedekindFiniteMonoid (H i)] {x y z : Monoid.CoprodI H}
    (hx : ¬IsUnit x) (hxyz : y * x * z = x) :
    ∃ uu₁ uu₂ : (Monoid.CoprodI H)ˣ,
      (∃ (i : I) (a my mz : H i), ¬IsUnit a ∧
        (uu₁⁻¹ : (Monoid.CoprodI H)ˣ) * y * uu₁ = Monoid.CoprodI.of my ∧
        (uu₂ : Monoid.CoprodI H) * z * (uu₂⁻¹ : (Monoid.CoprodI H)ˣ) = Monoid.CoprodI.of mz ∧
        my * a * mz = a) ∨
      (∃ (i₁ i₂ : I) (a₁ my : H i₁) (a₂ mz : H i₂), ¬IsUnit a₁ ∧ ¬IsUnit a₂ ∧
        (uu₁⁻¹ : (Monoid.CoprodI H)ˣ) * y * uu₁ = Monoid.CoprodI.of my ∧
        (uu₂ : Monoid.CoprodI H) * z * (uu₂⁻¹ : (Monoid.CoprodI H)ˣ) = Monoid.CoprodI.of mz ∧
        my * a₁ = a₁ ∧ a₂ * mz = a₂) := by
  have := isDedekindFiniteMonoid_coprodI H
  have hwx : ¬IsUnit (coprodEquivWord x).prod := by rwa [prod_coprodEquivWord]
  obtain ⟨u₁, i₁, a₁, tl₁, ⟨uu₁, huu₁⟩, hna₁, h1_1, hch_1, _, hx_eq₁⟩ :=
    exists_word_split_first_not_isUnit hwx
  rw [prod_coprodEquivWord] at hx_eq₁
  let w_s : Monoid.CoprodI.Word H := ⟨⟨i₁, a₁⟩ :: tl₁, h1_1, hch_1⟩
  have hws_nu : ¬IsUnit w_s.prod := fun hs ↦
    hna₁ (isUnit_word_prod_iff.mp hs ⟨i₁, a₁⟩ List.mem_cons_self)
  obtain ⟨init_m, i_n, a_n, u₂, hna_n, ⟨uu₂, huu₂⟩, h1_m, hch_m, hws_eq, hws_prod⟩ :=
    exists_word_split_last_not_isUnit hws_nu
  set xm : Monoid.CoprodI H :=
    ((init_m ++ [(⟨i_n, a_n⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod
  have hx_decomp : x = (uu₁ : Monoid.CoprodI H) * xm * (uu₂ : Monoid.CoprodI H) := by
    rw [hx_eq₁]; change u₁.prod * w_s.prod = _
    rw [hws_prod, ← huu₁, ← huu₂]; simp [xm, mul_assoc]
  set y' : Monoid.CoprodI H := (uu₁⁻¹ : _) * y * uu₁
  set z' : Monoid.CoprodI H := uu₂ * z * (uu₂⁻¹ : _)
  have hyz' : y' * xm * z' = xm := by
    calc
      y' * xm * z' = (uu₁⁻¹ : _) * (y * ((uu₁ : _) * xm * uu₂) * z) * (uu₂⁻¹ : _) := by
        simp [y', z', mul_assoc]
      _ = xm := by rw [← hx_decomp, hxyz, hx_decomp]; simp [mul_assoc]
  let wy := coprodEquivWord y'; let wz := coprodEquivWord z'
  have hmid_eq : (⟨i₁, a₁⟩ : Σ k, H k) :: tl₁ =
      (init_m ++ [(⟨i_n, a_n⟩ : Σ k, H k)]) ++ u₂.toList := hws_eq
  refine ⟨uu₁, uu₂, ?_⟩
  rcases init_m with _ | ⟨hd_m, tl_m⟩
  · simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hmid_eq
    rcases Sigma.mk.inj hmid_eq.1 with ⟨rfl, ha_eq⟩; rw [heq_eq_eq] at ha_eq; subst ha_eq
    have ha₁_ne1 : a₁ ≠ 1 := fun h ↦ hna₁ (h ▸ isUnit_one)
    have hxm_single : xm = Monoid.CoprodI.of a₁ := by simp [xm]
    have hl_left := (toList_coprodEquivWord_mul_left (tl := [])
      (by simp [ha₁_ne1]) (List.isChain_singleton _) hna₁ wy).1
    set init_y := (wordSplitLast i₁ wy).1; set my := (wordSplitLast i₁ wy).2
    have hyxm_list : (coprodEquivWord (y' * xm)).toList =
        init_y ++ [(⟨i₁, my * a₁⟩ : Σ k, H k)] := by
      rw [prod_coprodEquivWord] at hl_left; simpa [hxm_single, init_y, my] using hl_left
    have hyxm_prod : y' * xm =
        ((init_y ++ [(⟨i₁, my * a₁⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
      rw [← prod_coprodEquivWord (y' * xm), Monoid.CoprodI.Word.prod, hyxm_list]
    have hmya_nu : ¬IsUnit (my * a₁) := fun hu ↦ hna₁ (IsUnit.mul_iff.mp hu).2
    have h1_yx := hyxm_list ▸ (coprodEquivWord (y' * xm)).ne_one
    have hch_yx := hyxm_list ▸ (coprodEquivWord (y' * xm)).chain_ne
    have hl_both := (toList_coprodEquivWord_mul_right h1_yx hch_yx hmya_nu wz).1
    rw [← hyxm_prod, prod_coprodEquivWord, hyz', hxm_single,
      toList_coprodEquivWord_of_of_ne_one ha₁_ne1] at hl_both
    have hlen := congrArg List.length hl_both
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hiy_nil : init_y = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrz_nil : (wordSplitFirst i₁ wz).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [hiy_nil, hrz_nil, List.nil_append, List.singleton_inj] at hl_both
    rcases Sigma.mk.inj hl_both with ⟨_, heq⟩; rw [heq_eq_eq] at heq
    have hy'_eq : y' = Monoid.CoprodI.of my := by
      have hs := (wordSplitLast_spec i₁ wy).1
      rw [prod_coprodEquivWord] at hs; simpa [init_y, my, hiy_nil] using hs
    have hz'_eq : z' = Monoid.CoprodI.of (wordSplitFirst i₁ wz).1 := by
      have hs := (wordSplitFirst_spec i₁ wz).1
      rw [prod_coprodEquivWord, hrz_nil] at hs; simpa using hs
    exact Or.inl ⟨i₁, a₁, my, (wordSplitFirst i₁ wz).1, hna₁, hy'_eq, hz'_eq, heq.symm⟩
  · simp only [List.cons_append, List.cons.injEq] at hmid_eq
    rcases hmid_eq with ⟨rfl, _⟩
    have hl_left := (toList_coprodEquivWord_mul_left h1_m hch_m hna₁ wy).1
    set init_y := (wordSplitLast i₁ wy).1; set my := (wordSplitLast i₁ wy).2
    let init_yx := init_y ++ (⟨i₁, my * a₁⟩ :: tl_m)
    have hyxm_list : (coprodEquivWord (y' * xm)).toList =
        init_yx ++ [(⟨i_n, a_n⟩ : Σ k, H k)] := by
      rw [prod_coprodEquivWord] at hl_left
      simpa [xm, init_yx, List.append_assoc] using hl_left
    have hyxm_prod : y' * xm =
        ((init_yx ++ [(⟨i_n, a_n⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
      rw [← prod_coprodEquivWord (y' * xm), Monoid.CoprodI.Word.prod, hyxm_list]
    have h1_yx := hyxm_list ▸ (coprodEquivWord (y' * xm)).ne_one
    have hch_yx := hyxm_list ▸ (coprodEquivWord (y' * xm)).chain_ne
    have hl_both := (toList_coprodEquivWord_mul_right h1_yx hch_yx hna_n wz).1
    rw [← hyxm_prod, prod_coprodEquivWord, hyz',
      toList_coprodEquivWord_list_prod h1_m hch_m] at hl_both
    have hlen := congrArg List.length hl_both
    simp only [init_yx, List.length_append, List.length_cons, List.length_nil] at hlen
    have hiy_nil : init_y = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hrz_nil : (wordSplitFirst i_n wz).2 = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp only [init_yx, hiy_nil, hrz_nil, List.nil_append, List.cons_append,
      List.cons.injEq] at hl_both
    rcases Sigma.mk.inj hl_both.1 with ⟨_, hhead_eq⟩; rw [heq_eq_eq] at hhead_eq
    have hlast_eq := List.singleton_inj.mp (List.append_inj_right' hl_both.2 (by simp))
    rcases Sigma.mk.inj hlast_eq with ⟨_, hlast_val⟩; rw [heq_eq_eq] at hlast_val
    have hy'_eq : y' = Monoid.CoprodI.of my := by
      have hs := (wordSplitLast_spec i₁ wy).1
      rw [prod_coprodEquivWord] at hs; simpa [init_y, my, hiy_nil] using hs
    have hz'_eq : z' = Monoid.CoprodI.of (wordSplitFirst i_n wz).1 := by
      have hs := (wordSplitFirst_spec i_n wz).1
      rw [prod_coprodEquivWord, hrz_nil] at hs; simpa using hs
    exact Or.inr ⟨i₁, i_n, a₁, my, a_n, (wordSplitFirst i_n wz).1, hna₁, hna_n, hy'_eq, hz'_eq,
      hhead_eq.symm, hlast_val.symm⟩

/-- The free product of acyclic monoids is acyclic. -/
theorem isAcyclicMonoid_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAcyclicMonoid (H i)] :
    IsAcyclicMonoid (Monoid.CoprodI H) where
  isUnit_of_mul_eq_self x y z hxyz := by
    have := isDedekindFiniteMonoid_coprodI H
    by_cases hx : IsUnit x
    · obtain ⟨ux, rfl⟩ := hx
      have h1 : ((ux⁻¹ : (Monoid.CoprodI H)ˣ) * y * ux) * z = 1 := by
        calc
          ((ux⁻¹ : (Monoid.CoprodI H)ˣ) * y * ux) * z =
              (ux⁻¹ : (Monoid.CoprodI H)ˣ) * (y * ux * z) := by simp [mul_assoc]
          _ = 1 := by rw [hxyz, Units.inv_mul]
      obtain ⟨hy', hz⟩ := IsUnit.mul_iff.mp (h1 ▸ isUnit_one)
      exact ⟨(isUnit_inv_conj_iff ux y).mp hy', hz⟩
    · obtain ⟨uu₁, uu₂, hcase⟩ := core_sandwich_eq hx hxyz
      rw [← isUnit_inv_conj_iff uu₁ y, ← isUnit_conj_iff uu₂ z]
      rcases hcase with ⟨i, a, my, mz, _, hy', hz', heq⟩ |
        ⟨i₁, i₂, a₁, my, a₂, mz, _, _, hy', hz', heq₁, heq₂⟩
      · obtain ⟨hmy, hmz⟩ := IsAcyclicMonoid.isUnit_of_mul_eq_self a my mz heq
        rw [hy', hz']; exact ⟨isUnit_coprodI_of_iff.mpr hmy, isUnit_coprodI_of_iff.mpr hmz⟩
      · rw [hy', hz']
        exact ⟨isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_right a₁ my
          heq₁), isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_left a₂ mz
          heq₂)⟩

/-- The free product of unit-cancellative monoids is unit-cancellative. -/
theorem isUnitCancellativeMonoid_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsUnitCancellativeMonoid (H i)] :
    IsUnitCancellativeMonoid (Monoid.CoprodI H) := by
  have : ∀ i, IsDedekindFiniteMonoid (H i) := fun i ↦
    isDedekindFiniteMonoid_of_isUnitCancellative (H i)
  refine ⟨fun x z hxz ↦ ?_, fun x y hyx ↦ ?_⟩
  · by_cases hx : IsUnit x
    · obtain ⟨ux, rfl⟩ := hx
      exact ((Units.mul_right_inj ux).mp (hxz.trans (mul_one _).symm)) ▸ isUnit_one
    · obtain ⟨uu₁, uu₂, hcase⟩ := core_sandwich_eq hx (y := 1) (by simpa using hxz)
      rw [← isUnit_conj_iff uu₂ z]
      rcases hcase with ⟨i, a, my, mz, _, hy', hz', heq⟩ |
        ⟨_, _, _, _, a₂, mz, _, _, _, hz', _, heq₂⟩
      · simp only [mul_one, Units.inv_mul] at hy'
        rw [coprodI_of_eq_one_iff.mp hy'.symm, one_mul] at heq; rw [hz']
        exact isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_left a mz heq)
      · rw [hz']
        exact isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_left a₂ mz
          heq₂)
  · by_cases hx : IsUnit x
    · obtain ⟨ux, rfl⟩ := hx
      exact ((Units.mul_left_inj ux).mp (hyx.trans (one_mul _).symm)) ▸ isUnit_one
    · obtain ⟨uu₁, uu₂, hcase⟩ := core_sandwich_eq hx (z := 1) (by simpa using hyx)
      rw [← isUnit_inv_conj_iff uu₁ y]
      rcases hcase with ⟨i, a, my, mz, _, hy', hz', heq⟩ |
        ⟨_, _, a₁, my, _, _, _, _, hy', _, heq₁, _⟩
      · simp only [mul_one, Units.mul_inv] at hz'
        rw [coprodI_of_eq_one_iff.mp hz'.symm, mul_one] at heq; rw [hy']
        exact isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_right a my heq)
      · rw [hy']
        exact isUnit_coprodI_of_iff.mpr (IsUnitCancellativeMonoid.isUnit_of_mul_eq_right a₁ my
          heq₁)

/-- The free product of cancellative monoids is cancellative. -/
theorem isCancelMul_coprodI (H : I → Type*) [∀ i, Monoid (H i)] [∀ i, IsCancelMul (H i)] :
    IsCancelMul (Monoid.CoprodI H) := by
  have : ∀ i, IsDedekindFiniteMonoid (H i) := fun i ↦
    isDedekindFiniteMonoid_of_isUnitCancellative (H i)
  have := isDedekindFiniteMonoid_coprodI H
  refine { mul_left_cancel := ?_, mul_right_cancel := ?_ }
  · intro a b c (habc : a * b = a * c)
    by_cases ha : IsUnit a
    · obtain ⟨ua, rfl⟩ := ha; exact (Units.mul_right_inj ua).mp habc
    · have hwa : ¬IsUnit (coprodEquivWord a).prod := by rwa [prod_coprodEquivWord]
      obtain ⟨init_a, i, x, u, hnx, ⟨uu, huu⟩, h1_a, hch_a, _, ha_prod⟩ :=
        exists_word_split_last_not_isUnit hwa
      rw [prod_coprodEquivWord] at ha_prod
      let a' : Monoid.CoprodI H :=
        ((init_a ++ [(⟨i, x⟩ : Σ k, H k)]).map fun p ↦ Monoid.CoprodI.of p.2).prod
      have hau : a' * (uu : Monoid.CoprodI H) = a := by rw [ha_prod, ← huu]
      let b' : Monoid.CoprodI H := uu * b; let c' : Monoid.CoprodI H := uu * c
      have habc' : a' * b' = a' * c' := by
        calc
          a' * b' = (a' * uu) * b := by simp [b', mul_assoc]
          _ = a' * c' := by rw [hau, habc, ← hau]; simp [c', mul_assoc]
      let wb := coprodEquivWord b'; let wc := coprodEquivWord c'
      have hlb := (toList_coprodEquivWord_mul_right h1_a hch_a hnx wb).1
      have hlc := (toList_coprodEquivWord_mul_right h1_a hch_a hnx wc).1
      rw [prod_coprodEquivWord] at hlb hlc
      have htail := List.append_cancel_left (hlb.symm.trans (habc' ▸ hlc))
      rw [List.cons.injEq] at htail
      rcases Sigma.mk.inj htail.1 with ⟨_, hm_eq⟩; rw [heq_eq_eq] at hm_eq
      have hm : (wordSplitFirst i wb).1 = (wordSplitFirst i wc).1 := mul_left_cancel hm_eq
      have hbc' : b' = c' := by
        have hsb := (wordSplitFirst_spec i wb).1; have hsc := (wordSplitFirst_spec i wc).1
        rw [prod_coprodEquivWord] at hsb hsc; rw [hsb, hsc, hm, htail.2]
      exact (Units.mul_right_inj uu).mp hbc'
  · intro a b c (habc : b * a = c * a)
    by_cases ha : IsUnit a
    · obtain ⟨ua, rfl⟩ := ha; exact (Units.mul_left_inj ua).mp habc
    · have hwa : ¬IsUnit (coprodEquivWord a).prod := by rwa [prod_coprodEquivWord]
      obtain ⟨u, i, x, tl_a, ⟨uu, huu⟩, hnx, h1_a, hch_a, _, ha_prod⟩ :=
        exists_word_split_first_not_isUnit hwa
      rw [prod_coprodEquivWord] at ha_prod
      let a' : Monoid.CoprodI H := (((⟨i, x⟩ :: tl_a).map fun p ↦ Monoid.CoprodI.of p.2).prod)
      let b' : Monoid.CoprodI H := b * uu; let c' : Monoid.CoprodI H := c * uu
      have hua' : (uu : Monoid.CoprodI H) * a' = a := by rw [ha_prod, ← huu]
      have habc' : b' * a' = c' * a' := by
        calc
          b' * a' = b * ((uu : _) * a') := by simp [b', mul_assoc]
          _ = c' * a' := by rw [hua', habc, ← hua']; simp [c', mul_assoc]
      let wb := coprodEquivWord b'; let wc := coprodEquivWord c'
      have hlb := (toList_coprodEquivWord_mul_left h1_a hch_a hnx wb).1
      have hlc := (toList_coprodEquivWord_mul_left h1_a hch_a hnx wc).1
      rw [prod_coprodEquivWord] at hlb hlc
      have heq : ((wordSplitLast i wb).1 ++ [(⟨i, (wordSplitLast i wb).2 * x⟩ : Σ k, H k)]) ++
            tl_a =
          ((wordSplitLast i wc).1 ++ [(⟨i, (wordSplitLast i wc).2 * x⟩ : Σ k, H k)]) ++ tl_a := by
        simpa [List.append_assoc] using hlb.symm.trans (habc' ▸ hlc)
      have hpre := List.append_inj_left' heq rfl
      have hinit := List.append_inj_left' hpre rfl
      have hlast := List.singleton_inj.mp (List.append_inj_right' hpre rfl)
      rcases Sigma.mk.inj hlast with ⟨_, hm_eq⟩; rw [heq_eq_eq] at hm_eq
      have hm : (wordSplitLast i wb).2 = (wordSplitLast i wc).2 := mul_right_cancel hm_eq
      have hbc' : b' = c' := by
        have hsb := (wordSplitLast_spec i wb).1; have hsc := (wordSplitLast_spec i wc).1
        rw [prod_coprodEquivWord] at hsb hsc; rw [hsb, hsc, hinit, hm]
      exact (Units.mul_left_inj uu).mp hbc'

end CancellativityProperties

/-! ### Categorical Coproducts in `AtoMon` -/

namespace AtoMon

/-- The bundled coproduct object in `AtoMon` of an `I`-indexed family `H : I → AtoMon.{u}`,
carried by the free product `Monoid.CoprodI (fun i ↦ H i)`. -/
@[expose]
def coprodObj {I : Type u} (H : I → AtoMon.{u}) : AtoMon.{u} :=
  @AtoMon.mk (Monoid.CoprodI fun i ↦ H i) inferInstance
    (isAtomicMulMonoid_coprodI fun i ↦ H i)

/-- The underlying carrier of `AtoMon.coprodObj H` is `Monoid.CoprodI (fun i ↦ H i)`. -/
theorem coe_coprodObj {I : Type u} (H : I → AtoMon.{u}) :
    (coprodObj H : Type u) = Monoid.CoprodI (fun i ↦ H i) := by rfl

/-- Coproducts of acyclic objects in `AtoMon` are acyclic. -/
instance instIsAcyclicMonoidCoprodObj {I : Type u} (H : I → AtoMon.{u})
    [∀ i, IsAcyclicMonoid (H i)] : IsAcyclicMonoid (coprodObj H) :=
  isAcyclicMonoid_coprodI fun i ↦ H i

/-- Coproducts of unit-cancellative objects in `AtoMon` are unit-cancellative. -/
instance instIsUnitCancellativeMonoidCoprodObj {I : Type u} (H : I → AtoMon.{u})
    [∀ i, IsUnitCancellativeMonoid (H i)] : IsUnitCancellativeMonoid (coprodObj H) :=
  isUnitCancellativeMonoid_coprodI fun i ↦ H i

/-- Coproducts of cancellative objects in `AtoMon` are cancellative. -/
instance instIsCancelMulCoprodObj {I : Type u} (H : I → AtoMon.{u})
    [∀ i, IsCancelMul (H i)] : IsCancelMul (coprodObj H) :=
  isCancelMul_coprodI fun i ↦ H i

/-- The `i`-th canonical coprojection `H i ⟶ coprodObj H` in `AtoMon`. -/
def coprodInl {I : Type u} (H : I → AtoMon.{u}) (i : I) : H i ⟶ coprodObj H :=
  ConcreteCategory.ofHom ⟨Monoid.CoprodI.of (M := fun j ↦ H j) (i := i), fun _ ha ↦
    irreducible_coprodI_of_of_irreducible (H := fun j ↦ H j) ha⟩

/-- Underlying `MonoidHom` of `AtoMon.coprodInl H i`. -/
@[simp]
theorem coprodInl_hom {I : Type u} (H : I → AtoMon.{u}) (i : I) :
    (coprodInl H i).hom = Monoid.CoprodI.of (M := fun j ↦ H j) (i := i) := by rfl

/-- Pointwise evaluation of `AtoMon.coprodInl H i`. -/
@[simp, grind =]
theorem coprodInl_apply {I : Type u} (H : I → AtoMon.{u}) (i : I) (x : H i) :
    coprodInl H i x = Monoid.CoprodI.of (M := fun j ↦ H j) x := by rfl

private lemma irreducible_coprodI_lift_of_hom {I : Type u} {H : I → AtoMon.{u}} {K : AtoMon.{u}}
    (φ : ∀ i, H i ⟶ K) {x : Monoid.CoprodI fun j ↦ H j} (hx : Irreducible x) :
    Irreducible ((Monoid.CoprodI.lift fun i ↦ (φ i).hom) x) := by
  obtain ⟨u, v, i, a, ⟨uu, rfl⟩, ⟨uv, rfl⟩, ha, rfl⟩ :=
    (irreducible_coprodI_iff (H := fun j ↦ H j)).mp hx
  let σ := Monoid.CoprodI.lift fun j ↦ (φ j).hom
  obtain ⟨uuK, huuK⟩ := uu.isUnit.map σ; obtain ⟨uvK, huvK⟩ := uv.isUnit.map σ
  rw [map_mul, map_mul, Monoid.CoprodI.lift_of, ← huuK, ← huvK]
  exact (irreducible_units_mul_units_iff.mp ((φ i).map_irreducible ha)) uuK uvK

/-- Universal morphism `coprodObj H ⟶ K` in `AtoMon` induced by a family `φ : ∀ i, H i ⟶ K`. -/
def coprodDesc {I : Type u} {H : I → AtoMon.{u}} {K : AtoMon.{u}}
    (φ : ∀ i, H i ⟶ K) : coprodObj H ⟶ K :=
  ConcreteCategory.ofHom ⟨Monoid.CoprodI.lift fun i ↦ (φ i).hom,
    fun _ hx ↦ irreducible_coprodI_lift_of_hom φ hx⟩

/-- Underlying `MonoidHom` of `AtoMon.coprodDesc φ`. -/
@[simp]
theorem coprodDesc_hom {I : Type u} {H : I → AtoMon.{u}} {K : AtoMon.{u}}
    (φ : ∀ i, H i ⟶ K) :
    (coprodDesc φ).hom = Monoid.CoprodI.lift fun i ↦ (φ i).hom := by rfl

/-- `coprodInl H i ≫ coprodDesc φ = φ i`. -/
@[simp]
theorem coprodInl_comp_coprodDesc {I : Type u} {H : I → AtoMon.{u}} {K : AtoMon.{u}}
    (φ : ∀ i, H i ⟶ K) (i : I) :
    coprodInl H i ≫ coprodDesc φ = φ i := by
  ext x; exact Monoid.CoprodI.lift_of (fun j ↦ (φ j).hom) x

/-- The canonical coproduct cofan of `H : I → AtoMon.{u}` in `AtoMon`. -/
@[expose]
def coprodCofan {I : Type u} (H : I → AtoMon.{u}) : Cofan H :=
  Cofan.mk (coprodObj H) (coprodInl H)

/-- Point of `coprodCofan H`. -/
@[simp]
theorem coprodCofan_pt {I : Type u} (H : I → AtoMon.{u}) :
    (coprodCofan H).pt = coprodObj H := by rfl

/-- Injection maps of `coprodCofan H`. -/
@[simp]
theorem coprodCofan_inj {I : Type u} (H : I → AtoMon.{u}) (i : I) :
    (coprodCofan H).inj i = coprodInl H i := by rfl

/-- `coprodCofan H` is a colimit cofan in `AtoMon`. -/
def coprodCofanIsColimit {I : Type u} (H : I → AtoMon.{u}) :
    IsColimit (coprodCofan H) :=
  Cofan.IsColimit.mk (Cofan.mk (coprodObj H) (coprodInl H))
    (fun s ↦ coprodDesc s.inj)
    (fun s i ↦ coprodInl_comp_coprodDesc s.inj i)
    (fun s _ hm ↦ hom_ext <| Monoid.CoprodI.ext_hom _ _ fun i ↦
      (congrArg Hom.hom (hm i)).trans
        (Monoid.CoprodI.lift_comp_of (fun j ↦ (s.inj j).hom) i).symm)

/-- The image of `coprodCofan H` under `AtoMon.incl` is a colimit cocone in `MonCat` (so
coproducts in `AtoMon` coincide with coproducts in `MonCat`). -/
def inclMapCoprodCofanIsColimit {I : Type u} (H : I → AtoMon.{u}) :
    IsColimit (incl.mapCocone (coprodCofan H)) :=
  (isColimitMapCoconeCofanMkEquiv incl H (coprodInl H)).symm <|
    Cofan.IsColimit.mk _
      (fun s ↦ MonCat.ofHom (Monoid.CoprodI.lift fun i ↦ (s.inj i).hom))
      (fun s i ↦ MonCat.hom_ext <| Monoid.CoprodI.lift_comp_of (fun j ↦ (s.inj j).hom) i)
      (fun s _ hm ↦ MonCat.hom_ext <| Monoid.CoprodI.ext_hom _ _ fun i ↦
        (congrArg MonCat.Hom.hom (hm i)).trans
          (Monoid.CoprodI.lift_comp_of (fun j ↦ (s.inj j).hom) i).symm)

/-- `AtoMon` has arbitrary small coproducts. -/
instance instHasCoproducts : HasCoproducts.{u} AtoMon.{u} :=
  hasCoproducts_of_colimit_cofans coprodCofan coprodCofanIsColimit

/-- `AtoMon.incl` preserves colimits of `Discrete.functor H`. -/
instance instPreservesColimitDiscreteFunctorIncl {I : Type u} (H : I → AtoMon.{u}) :
    PreservesColimit (Discrete.functor H) incl.{u} :=
  preservesColimit_of_preserves_colimit_cocone (coprodCofanIsColimit H)
    (inclMapCoprodCofanIsColimit H)

/-- `AtoMon.incl` preserves all small discrete colimits (coproducts). -/
instance instPreservesCoproductsIncl (J : Type u) :
    PreservesColimitsOfShape (Discrete J) incl.{u} :=
  preservesColimitsOfShape_of_discrete incl.{u}

/-- `AtoMon.incl` creates all small discrete colimits (coproducts). -/
@[instance_reducible]
noncomputable def createsCoproductsIncl (J : Type u) :
    CreatesColimitsOfShape (Discrete J) incl.{u} where
  CreatesColimit {K} :=
    let H : J → AtoMon.{u} := K.obj ∘ Discrete.mk
    have : HasColimit (Discrete.functor H) :=
      HasColimit.mk ⟨coprodCofan H, coprodCofanIsColimit H⟩
    have : CreatesColimit (Discrete.functor H) incl.{u} :=
      createsColimitOfReflectsIsomorphismsOfPreserves
    createsColimitOfIsoDiagram incl.{u} Discrete.natIsoFunctor.symm

end AtoMon

/-! ### Failure of Colimit Preservation and Absence of a Right Adjoint -/

section CounterexampleColimits

/-- If every element of `H i₁` is a unit, `H i₁` is infinite, and `H i₂` (`i₁ ≠ i₂`) contains at
least one atom `a` over Dedekind-finite summands, then `Monoid.atomSet (Monoid.CoprodI H)` is
infinite. -/
theorem infinite_atomSet_coprodI_of_isUnit_of_irreducible {I : Type*} {H : I → Type*}
    [∀ i, Monoid (H i)] [∀ i, IsDedekindFiniteMonoid (H i)]
    {i₁ i₂ : I} (hne : i₁ ≠ i₂) (hunit : ∀ g : H i₁, IsUnit g) [Infinite (H i₁)]
    {a : H i₂} (ha : Irreducible a) :
    (Monoid.atomSet (Monoid.CoprodI H)).Infinite := by
  have := isDedekindFiniteMonoid_coprodI H
  let emb : H i₁ → Monoid.atomSet (Monoid.CoprodI H) := fun g ↦
    ⟨Monoid.CoprodI.of g * Monoid.CoprodI.of a, by
      rw [Monoid.mem_atomSet_iff]
      obtain ⟨ug, hug⟩ := isUnit_coprodI_of_iff (H := H).mpr (hunit g)
      rw [← hug]
      exact (irreducible_units_mul ug).mpr (irreducible_coprodI_of_of_irreducible ha)⟩
  have hemb_inj : Function.Injective emb := fun g₁ g₂ h ↦ by
    have hp := congrArg (coprodProj i₁) (congrArg Subtype.val h)
    simpa [emb, coprodProj_of_ne hne.symm] using hp
  exact Set.infinite_coe_iff.mp (Infinite.of_injective emb hemb_inj)

namespace AtoMon

/-- Two-object family indexed by `ULift.{u} WalkingPair` in `AtoMon`. -/
@[expose]
def pairFamily (A B : AtoMon.{u}) : ULift.{u} WalkingPair → AtoMon.{u}
  | ⟨.left⟩ => A
  | ⟨.right⟩ => B

/-- Left summand of `AtoMon.pairFamily`. -/
@[simp]
theorem pairFamily_left (A B : AtoMon.{u}) : pairFamily A B ⟨.left⟩ = A := by rfl

/-- Right summand of `AtoMon.pairFamily`. -/
@[simp]
theorem pairFamily_right (A B : AtoMon.{u}) : pairFamily A B ⟨.right⟩ = B := by rfl

/-- For any infinite group `G` and any finite atomic monoid `K` that is not a group
(`¬∀ x : K, IsUnit x`), the coproduct of `AtoMon.of G` and `K` in `AtoMon` has infinitely many
atoms even though `atomFunctor` sends `AtoMon.of G` to an empty type and `K` to a finite type. -/
theorem infinite_atomSet_coprodObj_group_of_not_all_isUnit (G : Type u) [Group G] [Infinite G]
    (K : AtoMon.{u}) [Finite K] (hK : ¬∀ x : K, IsUnit x) :
    IsEmpty (atomFunctor.{u}.obj (AtoMon.of G)) ∧
      Finite (atomFunctor.{u}.obj K) ∧
      (Monoid.atomSet (coprodObj (pairFamily (AtoMon.of G) K))).Infinite := by
  refine ⟨⟨fun x ↦ x.2.not_isUnit (Group.isUnit x.1)⟩, Subtype.finite (α := K), ?_⟩
  push Not at hK; obtain ⟨x, hx⟩ := hK
  obtain ⟨l, hl_ne, hl_irr, _⟩ :=
    (isAtomicMulMonoid_iff_exists_list K).mp inferInstance x hx
  obtain ⟨a, ha_mem⟩ := List.exists_mem_of_ne_nil l hl_ne
  have : Infinite (pairFamily (AtoMon.of G) K ⟨.left⟩) := ‹Infinite G›
  exact infinite_atomSet_coprodI_of_isUnit_of_irreducible
    (H := fun j ↦ pairFamily (AtoMon.of G) K j) (i₁ := ⟨.left⟩) (i₂ := ⟨.right⟩) (by decide)
    (fun g : G ↦ Group.isUnit g) (hl_irr a ha_mem)

private instance instInfiniteMultULiftInt : Infinite (Multiplicative (ULift.{u} ℤ)) :=
  Infinite.of_injective (fun n : ℤ ↦ Multiplicative.ofAdd (ULift.up n))
    fun _ _ h ↦ congrArg (ULift.down ∘ Multiplicative.toAdd) h

private instance instFiniteTermAtoMon : Finite TermAtoMon := by
  refine Finite.of_surjective (fun n : Fin 3 ↦ match n with
    | 0 => .one | 1 => .atom | 2 => .zero) ?_
  rintro (_ | _ | _) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]

private instance instFiniteTerminalObj : Finite terminalObj.{u} :=
  Finite.of_equiv TermAtoMon Equiv.ulift.symm

private lemma not_forall_isUnit_terminalObj : ¬∀ x : terminalObj.{u}, IsUnit x := fun hall ↦ by
  have hu : IsUnit TermAtoMon.atom :=
    (MulEquiv.isUnit_map (MulEquiv.ulift (α := TermAtoMon))).mpr (hall (ULift.up .atom))
  simp at hu

/-- The binary family `(Multiplicative (ULift ℤ), terminalObj)` whose coproduct has infinitely
many atoms. -/
@[expose]
def intTermPair : ULift.{u} WalkingPair → AtoMon.{u} :=
  pairFamily (AtoMon.of (Multiplicative (ULift.{u} ℤ))) terminalObj.{u}

/-- Definitional unfolding of `AtoMon.intTermPair`. -/
theorem intTermPair_def :
    intTermPair.{u} =
      pairFamily (AtoMon.of (Multiplicative (ULift.{u} ℤ))) terminalObj.{u} := by rfl

/-- The coproduct of `Multiplicative (ULift ℤ)` and `terminalObj` (`ULift TermAtoMon`) in `AtoMon`
has infinitely many atoms. -/
theorem infinite_atomSet_coprodObj_int_termAtoMon :
    (Monoid.atomSet (coprodObj intTermPair.{u})).Infinite :=
  (infinite_atomSet_coprodObj_group_of_not_all_isUnit
    (Multiplicative (ULift.{u} ℤ)) terminalObj.{u} not_forall_isUnit_terminalObj).2.2

/-- The atom functor `AtoMon.atomFunctor` does not preserve binary coproducts. -/
theorem not_preservesBinaryCoproducts_atomFunctor :
    ¬PreservesColimitsOfShape (Discrete WalkingPair) atomFunctor.{u} := by
  intro hpres
  have : PreservesColimitsOfShape (Discrete (ULift.{u} WalkingPair)) atomFunctor.{u} :=
    preservesColimitsOfShape_of_equiv
      (Discrete.equivalence (Equiv.ulift (α := WalkingPair)).symm) atomFunctor.{u}
  let F := intTermPair.{u}
  let hc_cofan : IsColimit (Cofan.mk (atomFunctor.{u}.obj (coprodObj F))
      fun j ↦ atomFunctor.{u}.map (coprodInl F j)) :=
    (isColimitMapCoconeCofanMkEquiv atomFunctor.{u} F (coprodInl F))
      (isColimitOfPreserves atomFunctor.{u} (coprodCofanIsColimit F))
  have hbij := (Cofan.nonempty_isColimit_iff_bijective_fromSigma _).mp ⟨hc_cofan⟩
  obtain ⟨hEmpty, hFinR, hInf⟩ := infinite_atomSet_coprodObj_group_of_not_all_isUnit
    (Multiplicative (ULift.{u} ℤ)) terminalObj.{u} not_forall_isUnit_terminalObj
  have hsurj : Function.Surjective (fun x : atomFunctor.{u}.obj (F ⟨.right⟩) ↦
      (⟨⟨.right⟩, x⟩ : Σ j : ULift.{u} WalkingPair, atomFunctor.{u}.obj (F j))) := by
    rintro ⟨⟨_ | _⟩, x⟩
    · exact hEmpty.elim x
    · exact ⟨x, rfl⟩
  have : Finite (atomFunctor.{u}.obj (F ⟨.right⟩)) := hFinR
  have : Finite (Σ j : ULift.{u} WalkingPair, atomFunctor.{u}.obj (F j)) :=
    Finite.of_surjective _ hsurj
  have : Finite (atomFunctor.{u}.obj (coprodObj F)) := Finite.of_surjective _ hbij.2
  have : Infinite (atomFunctor.{u}.obj (coprodObj F)) := Set.infinite_coe_iff.mpr hInf
  exact not_finite (atomFunctor.{u}.obj (coprodObj F))

/-- The atom functor `AtoMon.atomFunctor` does not admit a right adjoint (it is not a left
adjoint), because it fails to preserve binary coproducts. -/
theorem not_isLeftAdjoint_atomFunctor : ¬atomFunctor.{u}.IsLeftAdjoint := fun _ ↦
  not_preservesBinaryCoproducts_atomFunctor.{u} inferInstance

end AtoMon

end CounterexampleColimits

end Papers.arxiv_2502_06610
