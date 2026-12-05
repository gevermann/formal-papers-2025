module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, Elena Caviglia, Luca
   Mesiti, "Primitive quantales", arXiv:2506.08124, https://arxiv.org/abs/2506.08124. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Embedding.Basic
public import Papers.arxiv_2506_08124.PrimitiveQuantales
public import Papers.arxiv_2506_08124.QuantaleModules
public import Papers.arxiv_2506_08124.WeakBasis

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Density Theorem for Strongly Primitive Quantales

This file formalizes weakly dense and dense quantales of linear operators on a module over a unital
quantale, finite subsets completable to a basis and the powerset counterexample to completability,
the implication from density to weak density over division quantales, density of the full
endomorphism quantale, the powerset obstruction to extending assignments on cyclicly independent
pairs, the Jacobson-type density theorem characterizing strongly primitive quantales via weakly
dense operator quantales and double centralizers, endomorphism properties of simple quantale
modules, and noncommutative finite and infinite operator-quantale witnesses in Lean with standard
axioms, following Goswami, Caviglia, and Mesiti, *Primitive quantales* (`arXiv:2506.08124`).

## Main declarations

- `Papers.arxiv_2506_08124.IsWeaklyDenseSubquantale`,
  `Papers.arxiv_2506_08124.IsCompletableFinsetToBasis`,
  `Papers.arxiv_2506_08124.IsDenseSubquantale`,
  `Papers.arxiv_2506_08124.isDenseSubquantale_iff_forall_fin`: weakly dense and dense
  subquantales of `QuantaleModuleHom Q M M`, finite subsets completable to a basis, and equivalence
  with injective `Fin n`-indexed tuples.
- `Papers.arxiv_2506_08124.eq_range_singleton_of_isWeakBasis_set`,
  `Papers.arxiv_2506_08124.not_isCompletableFinsetToBasis_pair_fin3`,
  `Papers.arxiv_2506_08124.hasBasis_and_not_isCompletableFinsetToBasis_set_fin3`: uniqueness of
  the singleton weak basis of `Set X` over `TruthQuantale` and proof that `{0, 1}` in `Set (Fin 3)`
  cannot be completed to a basis.
- `Papers.arxiv_2506_08124.isWeaklyDenseSubquantale_of_isDenseSubquantale`,
  `Papers.arxiv_2506_08124.isDenseSubquantale_top`,
  `Papers.arxiv_2506_08124.isWeaklyDenseSubquantale_top_of_hasWeakBasis`: every dense operator
  subquantale on a module with a basis over a division quantale is weakly dense, and the full
  endomorphism quantale is always dense (and weakly dense when a weak basis exists over a division
  quantale).
- `Papers.arxiv_2506_08124.cyclicSubmodule_pair_inf_singleton_fin3`,
  `Papers.arxiv_2506_08124.not_exists_truthQuantale_hom_pair_singleton_fin3`: `{0, 1}` and `{0}`
  generate trivially intersecting cyclic submodules of `Set (Fin 3)` over `TruthQuantale`, yet admit
  no module endomorphism sending `{0, 1} ↦ {0}` and `{0} ↦ {1}`.
- `Papers.arxiv_2506_08124.isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale`,
  `Papers.arxiv_2506_08124.isStronglyPrimitiveQuantale_of_isDenseSubquantale`,
  `Papers.arxiv_2506_08124.doubleCentralizerHom`,
  `Papers.arxiv_2506_08124.doubleCentralizerEquiv`,
  `Papers.arxiv_2506_08124.isWeaklyDenseSubquantale_doubleCentralizerHom_range`,
  `Papers.arxiv_2506_08124.exists_weaklyDense_of_isStronglyPrimitiveQuantale`,
  `Papers.arxiv_2506_08124.isStronglyPrimitiveQuantale_iff_exists_weaklyDense`: the density
  theorem for strongly primitive quantales in both directions.
- `Papers.arxiv_2506_08124.surjective_of_ne_bot_of_isSimpleQuantaleModule`,
  `Papers.arxiv_2506_08124.exists_ker_eq_bot_and_not_injective`,
  `Papers.arxiv_2506_08124.eq_one_of_ne_bot_of_isSimpleQuantaleModule`,
  `Papers.arxiv_2506_08124.properWeaklyDenseSubquantaleFin2`: surjectivity and rigidity of
  nonzero endomorphisms of simple quantale modules, failure of zero kernel to imply injectivity in
  general, and a proper noncommutative weakly dense (yet non-dense) operator subquantale on
  `Set (Fin 2)`.

## Source correspondence

Corresponds to `paper.tex`, Section `\label{dtq}` (lines 426--498):
- `\label{defdense}` (lines 428--435): `IsWeaklyDenseSubquantale`, `isWeaklyDenseSubquantale_def`,
  `isWeaklyDenseSubquantale_iff`, `IsCompletableFinsetToBasis`, `isCompletableFinsetToBasis_def`,
  `isCompletableFinsetToBasis_iff`, `IsDenseSubquantale`, `isDenseSubquantale_def`,
  `isDenseSubquantale_iff`, `isDenseSubquantale_iff_forall_fin`.
- `\label{remnoteveryelemcompletable}` (lines 437--439): `eq_range_singleton_of_isWeakBasis_set`,
  `not_isCompletableFinsetToBasis_pair_fin3`,
  `hasBasis_and_not_isCompletableFinsetToBasis_set_fin3`.
- `\label{propdenseimpliesweaklydense}` (lines 443--454):
  `isWeaklyDenseSubquantale_of_isDenseSubquantale`.
- Lines 456--462: `isDenseSubquantale_top`, `isWeaklyDenseSubquantale_top_of_hasBasis`,
  `isWeaklyDenseSubquantale_top_of_hasWeakBasis` (note `isDenseSubquantale_top` holds without any
  weak-basis hypothesis because `IsDenseSubquantale` quantifies directly over finite subsets
  completable to a basis).
- Lines 464--473: `coe_cyclicSubmodule_truthQuantale`, `cyclicSubmodule_pair_inf_singleton_fin3`,
  `not_exists_truthQuantale_hom_pair_singleton_fin3`.
- Lines 477--494: `instIsStronglyFaithfulSubquantaleEnd`,
  `isSimpleQuantaleModule_iff_isWeaklyDenseSubquantale`,
  `isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale`,
  `isPrimitiveQuantale_of_isWeaklyDenseSubquantale`,
  `isStronglyPrimitiveQuantale_of_isDenseSubquantale`,
  `isPrimitiveQuantale_of_isDenseSubquantale`, `doubleCentralizerHom`,
  `toEndHom_eq_comp_doubleCentralizerHom`, `doubleCentralizerHom_injective_iff`,
  `doubleCentralizerEquiv`, `isWeaklyDenseSubquantale_doubleCentralizerHom_range`,
  `exists_weaklyDense_of_isStronglyPrimitiveQuantale`,
  `isStronglyPrimitiveQuantale_iff_exists_weaklyDense`.
- Lines 496--498: `surjective_of_ne_bot_of_isSimpleQuantaleModule`,
  `surjective_end_of_ne_bot_of_isSimpleQuantaleModule`, `exists_ker_eq_bot_and_not_injective`,
  `eq_one_of_ne_bot_of_isSimpleQuantaleModule`, `isDivisionQuantale_end_of_isSimpleQuantaleModule`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_08124

open scoped PaperLib.sSupHom Papers.arxiv_2506_08124

universe u v

/-! ### Top Subquantale Equivalence -/

/-- Canonical quantale isomorphism between `(⊤ : Subquantale Q)` and `Q`. -/
def Subquantale.topEquiv (Q : Type*) [Monoid Q] [CompleteLattice Q] :
    QuantaleEquiv (⊤ : Subquantale Q) Q where
  toEquiv :=
    { toFun := fun x ↦ x.1
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := Iff.rfl
  map_mul' _ _ := rfl

@[simp]
lemma Subquantale.topEquiv_apply {Q : Type*} [Monoid Q] [CompleteLattice Q]
    (x : (⊤ : Subquantale Q)) : Subquantale.topEquiv Q x = (x : Q) := rfl

@[simp]
lemma Subquantale.coe_topEquiv_symm_apply {Q : Type*} [Monoid Q] [CompleteLattice Q] (x : Q) :
    ((Subquantale.topEquiv Q).symm x : Q) = x := rfl

/-! ### Weakly Dense and Dense Quantales of Linear Operators -/

/-- A subquantale `D` of `QuantaleModuleHom Q M M` is a *weakly dense quantale of linear operators*
of `M` if for every `t, m : M` with `t ≠ ⊥` there exists `f ∈ D` such that `f t = m`. -/
def IsWeaklyDenseSubquantale {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (D : Subquantale (QuantaleModuleHom Q M M)) : Prop :=
  ∀ ⦃t m : M⦄, t ≠ ⊥ → ∃ f ∈ D, f t = m

/-- Definitional expansion of `IsWeaklyDenseSubquantale`. -/
lemma isWeaklyDenseSubquantale_def {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (D : Subquantale (QuantaleModuleHom Q M M)) :
    IsWeaklyDenseSubquantale D = ∀ ⦃t m : M⦄, t ≠ ⊥ → ∃ f ∈ D, f t = m := rfl

/-- Unfolding characterization of `IsWeaklyDenseSubquantale`. -/
theorem isWeaklyDenseSubquantale_iff {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} :
    IsWeaklyDenseSubquantale D ↔ ∀ ⦃t m : M⦄, t ≠ ⊥ → ∃ f ∈ D, f t = m := Iff.rfl

/-- Weak density is upward-closed with respect to subquantale inclusion. -/
lemma IsWeaklyDenseSubquantale.mono {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D₁ D₂ : Subquantale (QuantaleModuleHom Q M M)} (h : D₁ ≤ D₂)
    (hD₁ : IsWeaklyDenseSubquantale D₁) : IsWeaklyDenseSubquantale D₂ :=
  fun _ _ ht ↦ let ⟨f, hf, hft⟩ := hD₁ ht; ⟨f, h hf, hft⟩

/-- A finite subset `S : Finset M` of a `Q`-module `M` is *completable to a basis* if it is
contained in some subset `B : Set M` that forms a basis of `M` over `Q`. -/
def IsCompletableFinsetToBasis (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M] [SMul Q M]
    (S : Finset M) : Prop :=
  ∃ B : Set M, IsBasis Q (Subtype.val : B → M) ∧ (S : Set M) ⊆ B

/-- Definitional expansion of `IsCompletableFinsetToBasis`. -/
lemma isCompletableFinsetToBasis_def (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M]
    [SMul Q M] (S : Finset M) :
    IsCompletableFinsetToBasis Q S =
      ∃ B : Set M, IsBasis Q (Subtype.val : B → M) ∧ (S : Set M) ⊆ B := rfl

/-- Unfolding characterization of `IsCompletableFinsetToBasis`. -/
theorem isCompletableFinsetToBasis_iff (Q : Type*) [Bot Q] {M : Type*} [CompleteLattice M]
    [SMul Q M] {S : Finset M} :
    IsCompletableFinsetToBasis Q S ↔
      ∃ B : Set M, IsBasis Q (Subtype.val : B → M) ∧ (S : Set M) ⊆ B := Iff.rfl

/-- Any module admitting a finite subset completable to a basis has a basis. -/
lemma IsCompletableFinsetToBasis.hasBasis {Q M : Type*} [Bot Q] [CompleteLattice M] [SMul Q M]
    {S : Finset M} (hS : IsCompletableFinsetToBasis Q S) : HasBasis Q M :=
  let ⟨B, hB, _⟩ := hS; ⟨B, hB⟩

/-- Completability to a basis is downward-closed under finite-subset inclusion. -/
lemma IsCompletableFinsetToBasis.subset {Q M : Type*} [Bot Q] [CompleteLattice M] [SMul Q M]
    {S₁ S₂ : Finset M} (hsub : S₁ ⊆ S₂) (hS₂ : IsCompletableFinsetToBasis Q S₂) :
    IsCompletableFinsetToBasis Q S₁ :=
  let ⟨B, hB, hSB⟩ := hS₂; ⟨B, hB, (Finset.coe_subset.mpr hsub).trans hSB⟩

/-- The empty finite subset of `M` is completable to a basis if and only if `M` has a basis. -/
theorem isCompletableFinsetToBasis_empty_iff (Q M : Type*) [Bot Q] [CompleteLattice M]
    [SMul Q M] :
    IsCompletableFinsetToBasis Q (∅ : Finset M) ↔ HasBasis Q M :=
  ⟨IsCompletableFinsetToBasis.hasBasis, fun ⟨B, hB⟩ ↦ ⟨B, hB, by simp⟩⟩

/-- Over a nontrivial quantale `Q`, every element of a finite subset completable to a basis is
distinct from `⊥`. -/
lemma IsCompletableFinsetToBasis.ne_bot_of_mem {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [Nontrivial Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {S : Finset M} (hS : IsCompletableFinsetToBasis Q S) {t : M} (ht : t ∈ S) : t ≠ ⊥ := by
  obtain ⟨B, hB, hSB⟩ := hS
  exact hB.isWeakBasis.ne_bot ⟨t, hSB ht⟩

/-- A subquantale `D` of `QuantaleModuleHom Q M M` is a *dense quantale of linear operators* of `M`
if for every finite subset `S : Finset M` completable to a basis of `M` over `Q` and every
assignment `m : S → M`, there exists `f ∈ D` such that `f t.1 = m t` for all `t : S`. -/
def IsDenseSubquantale {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (D : Subquantale (QuantaleModuleHom Q M M)) : Prop :=
  ∀ (S : Finset M), IsCompletableFinsetToBasis Q S → ∀ m : S → M, ∃ f ∈ D, ∀ t : S, f t.1 = m t

/-- Definitional expansion of `IsDenseSubquantale`. -/
lemma isDenseSubquantale_def {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (D : Subquantale (QuantaleModuleHom Q M M)) :
    IsDenseSubquantale D = ∀ (S : Finset M), IsCompletableFinsetToBasis Q S →
      ∀ m : S → M, ∃ f ∈ D, ∀ t : S, f t.1 = m t := rfl

/-- Unfolding characterization of `IsDenseSubquantale`. -/
theorem isDenseSubquantale_iff {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} :
    IsDenseSubquantale D ↔ ∀ (S : Finset M), IsCompletableFinsetToBasis Q S →
      ∀ m : S → M, ∃ f ∈ D, ∀ t : S, f t.1 = m t := Iff.rfl

/-- Density is upward-closed with respect to subquantale inclusion. -/
lemma IsDenseSubquantale.mono {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D₁ D₂ : Subquantale (QuantaleModuleHom Q M M)} (h : D₁ ≤ D₂)
    (hD₁ : IsDenseSubquantale D₁) : IsDenseSubquantale D₂ :=
  fun S hS m ↦ let ⟨f, hf, hfm⟩ := hD₁ S hS m; ⟨f, h hf, hfm⟩

/-- Tuple-indexed interpolation from `IsDenseSubquantale`: if `t : Fin n ↪ M` has range contained
in a basis `B : Set M`, then any target tuple `m : Fin n → M` is realized by an operator in `D`. -/
theorem IsDenseSubquantale.exists_apply_eq_of_embedding {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} (hD : IsDenseSubquantale D)
    {n : ℕ} (t : Fin n ↪ M)
    (hB : ∃ B : Set M, IsBasis Q (Subtype.val : B → M) ∧ Set.range t ⊆ B)
    (m : Fin n → M) : ∃ f ∈ D, ∀ i : Fin n, f (t i) = m i := by
  let S : Finset M := Finset.univ.map t
  have hS_coe : (S : Set M) = Set.range t := by
    ext x
    simp [S]
  obtain ⟨B, hb, hrange⟩ := hB
  have hS : IsCompletableFinsetToBasis Q S := ⟨B, hb, hS_coe ▸ hrange⟩
  let e : Fin n ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨t i, Finset.mem_map_of_mem t (Finset.mem_univ i)⟩)
      ⟨fun i₁ i₂ h ↦ t.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
        exact ⟨i, rfl⟩⟩
  obtain ⟨f, hfD, hf⟩ := hD S hS (m ∘ e.symm)
  refine ⟨f, hfD, fun i ↦ ?_⟩
  have hi := hf (e i)
  change f (t i) = m (e.symm (e i)) at hi
  rwa [e.symm_apply_apply] at hi

/-- Equivalence of `IsDenseSubquantale` with interpolation on injective finite tuples `Fin n ↪ M`
whose range extends to a basis. -/
theorem isDenseSubquantale_iff_forall_fin {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} :
    IsDenseSubquantale D ↔
      ∀ (n : ℕ) (t : Fin n ↪ M),
        (∃ B : Set M, IsBasis Q (Subtype.val : B → M) ∧ Set.range t ⊆ B) →
        ∀ m : Fin n → M, ∃ f ∈ D, ∀ i : Fin n, f (t i) = m i := by
  refine ⟨fun hD n t hB m ↦ hD.exists_apply_eq_of_embedding t hB m, fun h S hS m ↦ ?_⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  let t : Fin S.card ↪ M :=
    ⟨fun i ↦ (e i).1, fun i₁ i₂ heq ↦ e.injective (Subtype.ext heq)⟩
  obtain ⟨B, hb, hSB⟩ := hS
  have hrange : Set.range t ⊆ B := by
    rintro _ ⟨i, rfl⟩
    exact hSB (e i).2
  obtain ⟨f, hfD, hf⟩ := h S.card t ⟨B, hb, hrange⟩ (fun i ↦ m (e i))
  refine ⟨f, hfD, fun s ↦ ?_⟩
  have hs := hf (e.symm s)
  change f (e (e.symm s)).1 = m (e (e.symm s)) at hs
  rwa [e.apply_symm_apply] at hs

/-! ### Uniqueness of Singleton Bases on Powersets and Non-Completability -/

/-- Over `TruthQuantale`, the set of singletons `{ {x} | x : X }` is the unique subset of `Set X`
forming a weak basis of `Set X`. -/
theorem eq_range_singleton_of_isWeakBasis_set {X : Type*} {B : Set (Set X)}
    (hB : IsWeakBasis TruthQuantale (Subtype.val : B → Set X)) :
    B = Set.range (fun x : X ↦ ({x} : Set X)) := by
  have hBiff := isWeakBasis_truthQuantale_iff.mp hB
  have hsing_mem : ∀ x : X, ({x} : Set X) ∈ B := fun x ↦ by
    obtain ⟨J, hJ, _⟩ := hBiff {x}
    have hJ_ne : J.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot] at hJ
      exact Set.singleton_ne_empty x hJ
    obtain ⟨b, hbJ⟩ := hJ_ne
    have hb_sub : (b : Set X) ⊆ {x} :=
      (le_iSup₂ (f := fun (j : B) (_ : j ∈ J) ↦ (j : Set X)) b hbJ).trans hJ.symm.le
    have hb_ne : (b : Set X) ≠ ∅ := hB.ne_bot b
    have hb_eq : (b : Set X) = {x} :=
      (Set.subset_singleton_iff_eq.mp hb_sub).resolve_left hb_ne
    exact hb_eq ▸ b.2
  ext s
  refine ⟨fun hs ↦ ?_, ?_⟩
  · have hs_ne : s ≠ ∅ := hB.ne_bot ⟨s, hs⟩
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hs_ne
    let b₀ : B := ⟨s, hs⟩
    let J₁ : Set B := {b₀}
    let J₂ : Set B := {b : B | ∃ x ∈ s, (b : Set X) = {x}}
    have hrep₁ : s = ⨆ b ∈ J₁, (b : Set X) := by simp [J₁, b₀]
    have hrep₂ : s = ⨆ b ∈ J₂, (b : Set X) := by
      refine le_antisymm (fun x hx ↦ ?_) (iSup₂_le fun b ⟨x, hx, hbx⟩ ↦ ?_)
      · have hmem : (⟨{x}, hsing_mem x⟩ : B) ∈ J₂ := ⟨x, hx, rfl⟩
        exact le_iSup₂ (f := fun (b : B) (_ : b ∈ J₂) ↦ (b : Set X))
          ⟨{x}, hsing_mem x⟩ hmem (Set.mem_singleton x)
      · rw [hbx]
        exact Set.singleton_subset_iff.mpr hx
    obtain ⟨_, _, huniq⟩ := hBiff s
    have hJ_eq : J₁ = J₂ := (huniq J₁ hrep₁).trans (huniq J₂ hrep₂).symm
    have hx₀_mem : (⟨{x₀}, hsing_mem x₀⟩ : B) ∈ J₁ := by
      rw [hJ_eq]
      exact ⟨x₀, hx₀, rfl⟩
    have hb_eq : ({x₀} : Set X) = s :=
      congrArg Subtype.val (Set.mem_singleton_iff.mp hx₀_mem)
    exact ⟨x₀, hb_eq⟩
  · rintro ⟨x, rfl⟩
    exact hsing_mem x

/-- For an infinite type `X`, the powerset `Set X` has a weak basis over `TruthQuantale`
(given by singletons) but admits no basis over `TruthQuantale`. -/
theorem not_hasBasis_set_of_infinite (X : Type*) [Infinite X] :
    ¬ HasBasis TruthQuantale (Set X) := by
  rintro ⟨B, hB⟩
  have hB_eq : B = Set.range (fun x : X ↦ ({x} : Set X)) :=
    eq_range_singleton_of_isWeakBasis_set hB.isWeakBasis
  have hfin : (Set.univ : Set B).Finite :=
    (isBasis_truthQuantale_iff.mp hB).2 Set.univ Set.univ
      (le_antisymm
        (fun x _ ↦ le_iSup₂ (f := fun (b : B) (_ : b ∈ (Set.univ : Set B)) ↦ (b : Set X))
          ⟨{x}, hB_eq ▸ ⟨x, rfl⟩⟩ trivial (Set.mem_singleton x))
        (fun _ _ ↦ trivial))
  have hinj : Function.Injective (fun x : X ↦ (⟨{x}, hB_eq ▸ ⟨x, rfl⟩⟩ : B)) :=
    fun x₁ x₂ h ↦ Set.singleton_eq_singleton_iff.mp (congrArg Subtype.val h)
  have _ : Finite B := Set.finite_univ_iff.mp hfin
  have _ : Finite X := Finite.of_injective _ hinj
  exact not_finite X

/-- Concrete countable separation: `Set ℕ` has a weak basis over `TruthQuantale` yet has no basis
over `TruthQuantale`. -/
theorem hasWeakBasis_and_not_hasBasis_set_nat :
    HasWeakBasis TruthQuantale (Set ℕ) ∧ ¬ HasBasis TruthQuantale (Set ℕ) :=
  ⟨hasWeakBasis_set ℕ, not_hasBasis_set_of_infinite ℕ⟩

/-- For a finite type `X`, a finite subset `S : Finset (Set X)` is completable to a basis of `Set X`
over `TruthQuantale` if and only if every member of `S` is a singleton. -/
theorem isCompletableFinsetToBasis_set_iff {X : Type*} [Finite X] (S : Finset (Set X)) :
    IsCompletableFinsetToBasis TruthQuantale S ↔ ∀ s ∈ S, ∃ x : X, s = {x} := by
  refine ⟨fun ⟨B, hB, hSB⟩ s hs ↦ ?_, fun h ↦ ?_⟩
  · have hB_eq := eq_range_singleton_of_isWeakBasis_set hB.isWeakBasis
    obtain ⟨x, hx⟩ := hB_eq ▸ hSB hs
    exact ⟨x, hx.symm⟩
  · refine ⟨Set.range (fun x : X ↦ ({x} : Set X)), ?_, fun s hs ↦ ?_⟩
    · obtain ⟨B, hB⟩ := hasBasis_set_of_finite X
      rwa [← eq_range_singleton_of_isWeakBasis_set hB.isWeakBasis]
    · obtain ⟨x, rfl⟩ := h s hs
      exact ⟨x, rfl⟩

/-- In the `TruthQuantale`-module `Set (Fin 3)`, the two-element subset `{0, 1}` cannot be completed
to a basis. -/
theorem not_isCompletableFinsetToBasis_pair_fin3 :
    ¬ IsCompletableFinsetToBasis TruthQuantale ({({0, 1} : Set (Fin 3))} : Finset (Set (Fin 3))) :=
  by
  rw [isCompletableFinsetToBasis_set_iff]
  intro h
  obtain ⟨x, hx⟩ := h {0, 1} (Finset.mem_singleton_self _)
  have h0 : (0 : Fin 3) = x := Set.mem_singleton_iff.mp (hx ▸ by simp)
  have h1 : (1 : Fin 3) = x := Set.mem_singleton_iff.mp (hx ▸ by simp)
  have h01 : (0 : Fin 3) = 1 := h0.trans h1.symm
  exact Fin.zero_ne_one h01

/-- Complete package for non-completability in `Set (Fin 3)` over `TruthQuantale`: `Set (Fin 3)` has
a basis, `{0, 1}` is nonzero, and `{{0, 1}}` is not completable to a basis. -/
theorem hasBasis_and_not_isCompletableFinsetToBasis_set_fin3 :
    HasBasis TruthQuantale (Set (Fin 3)) ∧
      ({0, 1} : Set (Fin 3)) ≠ ⊥ ∧
      ¬ IsCompletableFinsetToBasis TruthQuantale
          ({({0, 1} : Set (Fin 3))} : Finset (Set (Fin 3))) :=
  ⟨hasBasis_set_of_finite (Fin 3),
   Set.Nonempty.ne_empty ⟨0, by simp⟩,
   not_isCompletableFinsetToBasis_pair_fin3⟩

/-! ### Dense Implies Weakly Dense and Density of Full Endomorphism Quantales -/

/-- On a module `M` with a basis over a division quantale `Q`, every dense quantale of linear
operators of `M` is also weakly dense. -/
theorem isWeaklyDenseSubquantale_of_isDenseSubquantale {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsDivisionQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (hB : HasBasis Q M) {D : Subquantale (QuantaleModuleHom Q M M)}
    (hD : IsDenseSubquantale D) : IsWeaklyDenseSubquantale D := by
  classical
  obtain ⟨B, hb⟩ := hB
  intro t m ht
  let c : B → Q := hb.isWeakBasis.repr t
  have hex : ∃ b₀ : B, c b₀ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have ht_eq : t = ⊥ := by
      rw [← hb.isWeakBasis.iSup_repr_smul t]
      change (⨆ b : B, c b • (b : M)) = ⊥
      simp [hall]
    exact ht ht_eq
  obtain ⟨b₀, hb₀⟩ := hex
  have hfin : {b : B | c b ≠ ⊥}.Finite := hb.finite_support_repr t
  let S : Finset M := hfin.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
  have hSB : (S : Set M) ⊆ B := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
    exact b.2
  have hS_comp : IsCompletableFinsetToBasis Q S := ⟨B, hb, hSB⟩
  have hb₀_mem : (b₀ : M) ∈ S :=
    Finset.mem_map.mpr ⟨b₀, hfin.mem_toFinset.mpr hb₀, rfl⟩
  let s₀ : S := ⟨(b₀ : M), hb₀_mem⟩
  obtain ⟨a_inv, ha_inv, _⟩ := IsDivisionQuantale.exists_inv_of_ne_bot hb₀
  let target : S → M := fun s ↦ if s = s₀ then a_inv • m else ⊥
  obtain ⟨f, hfD, hf⟩ := hD S hS_comp target
  refine ⟨f, hfD, ?_⟩
  calc f t
    _ = f (⨆ b : B, c b • (b : M)) := by rw [hb.isWeakBasis.iSup_repr_smul]
    _ = ⨆ b : B, c b • f (b : M) := by simp only [map_iSup, map_smul]
    _ = m := by
      have h_at_b₀ : c b₀ • f (b₀ : M) = m := by
        have hfb₀ : f (b₀ : M) = a_inv • m := by
          have := hf s₀
          simpa [target, s₀] using this
        rw [hfb₀, ← mul_smul, ha_inv, one_smul]
      refine le_antisymm (iSup_le fun b ↦ ?_) ?_
      · by_cases hbb₀ : b = b₀
        · rw [hbb₀, h_at_b₀]
        · by_cases hcb : c b = ⊥
          · rw [hcb, bot_smul]
            exact bot_le
          · have hb_mem : (b : M) ∈ S :=
              Finset.mem_map.mpr ⟨b, hfin.mem_toFinset.mpr hcb, rfl⟩
            have hs_ne : (⟨(b : M), hb_mem⟩ : S) ≠ s₀ := fun h ↦
              hbb₀ (Subtype.ext (congrArg (Subtype.val : S → M) h))
            have hfb : f (b : M) = ⊥ := by
              have := hf ⟨(b : M), hb_mem⟩
              simpa [target, hs_ne] using this
            rw [hfb, smul_bot]
            exact bot_le
      · exact h_at_b₀ ▸ le_iSup (fun b : B ↦ c b • f (b : M)) b₀

/-- For any `Q`-module `M`, the full endomorphism quantale
`(⊤ : Subquantale (QuantaleModuleHom Q M M))` is a dense quantale of linear operators of `M`. -/
theorem isDenseSubquantale_top {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    IsDenseSubquantale (⊤ : Subquantale (QuantaleModuleHom Q M M)) := by
  classical
  intro S ⟨B, hb, hSB⟩ m
  let m_ext : B → M := fun b ↦ if hbS : (b : M) ∈ S then m ⟨b.1, hbS⟩ else ⊥
  refine ⟨hb.isWeakBasis.extend m_ext, trivial, fun t ↦ ?_⟩
  have htB : t.1 ∈ B := hSB t.2
  have hext := hb.isWeakBasis.extend_apply_basis m_ext ⟨t.1, htB⟩
  simpa [m_ext, t.2] using hext

/-- On a module `M` with a basis over a division quantale `Q`, the full endomorphism subquantale
`⊤` is weakly dense. -/
theorem isWeaklyDenseSubquantale_top_of_hasBasis {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsDivisionQuantale Q] [CompleteLattice M] [MulAction Q M]
    [IsQuantaleModule Q M] (hB : HasBasis Q M) :
    IsWeaklyDenseSubquantale (⊤ : Subquantale (QuantaleModuleHom Q M M)) :=
  isWeaklyDenseSubquantale_of_isDenseSubquantale hB isDenseSubquantale_top

/-- On a module `M` with a weak basis over a division quantale `Q`, the full endomorphism
subquantale `⊤` is weakly dense (even when `M` has no finite-support basis). -/
theorem isWeaklyDenseSubquantale_top_of_hasWeakBasis {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [IsDivisionQuantale Q] [CompleteLattice M] [MulAction Q M]
    [IsQuantaleModule Q M] (hW : HasWeakBasis Q M) :
    IsWeaklyDenseSubquantale (⊤ : Subquantale (QuantaleModuleHom Q M M)) := by
  classical
  obtain ⟨B, hB⟩ := hW
  intro t m ht
  let c : B → Q := hB.repr t
  have hex : ∃ b₀ : B, c b₀ ≠ ⊥ := by
    by_contra hall
    push Not at hall
    have ht_eq : t = ⊥ := by
      rw [← hB.iSup_repr_smul t]
      change (⨆ b : B, c b • (b : M)) = ⊥
      simp [hall]
    exact ht ht_eq
  obtain ⟨b₀, hb₀⟩ := hex
  obtain ⟨a_inv, ha_inv, _⟩ := IsDivisionQuantale.exists_inv_of_ne_bot hb₀
  let f : QuantaleModuleHom Q M M := hB.extend (fun b ↦ if b = b₀ then a_inv • m else ⊥)
  refine ⟨f, trivial, ?_⟩
  calc f t
    _ = f (⨆ b : B, c b • (b : M)) := by rw [hB.iSup_repr_smul]
    _ = ⨆ b : B, c b • f (b : M) := by simp only [map_iSup, map_smul]
    _ = m := by
      have hfb : ∀ b : B, f (b : M) = if b = b₀ then a_inv • m else ⊥ :=
        hB.extend_apply_basis _
      simp_rw [hfb]
      have h_at_b₀ : c b₀ • (if b₀ = b₀ then a_inv • m else ⊥) = m := by
        simp [← mul_smul, ha_inv]
      refine le_antisymm (iSup_le fun b ↦ ?_) ?_
      · split_ifs with h
        · rw [h, ← mul_smul, ha_inv, one_smul]
        · rw [smul_bot]
          exact bot_le
      · calc m
          _ = c b₀ • (if b₀ = b₀ then a_inv • m else ⊥) := h_at_b₀.symm
          _ ≤ ⨆ b : B, c b • (if b = b₀ then a_inv • m else ⊥) :=
            le_iSup (fun b : B ↦ c b • (if b = b₀ then a_inv • m else ⊥)) b₀

/-! ### Cyclic Independence vs. Basis Completability on `Set (Fin 3)` -/

/-- Over `TruthQuantale`, the cyclic submodule generated by any element `m : M` consists strictly of
`{⊥, m}`. -/
theorem coe_cyclicSubmodule_truthQuantale {M : Type*} [CompleteLattice M] (m : M) :
    (cyclicSubmodule TruthQuantale m : Set M) = {⊥, m} := by
  ext x
  rw [SetLike.mem_coe, mem_cyclicSubmodule_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, ?_⟩
  · rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · exact Or.inl (by simpa using hq.symm)
    · exact Or.inr (by simpa using hq.symm)
  · rintro (hx | hx) <;> subst hx
    · exact ⟨⊥, bot_smul m⟩
    · exact ⟨⊤, truthQuantale_top_smul x⟩

/-- In `Set (Fin 3)` over `TruthQuantale`, the cyclic submodules generated by `{0, 1}` and `{0}`
intersect trivially (`= ⊥`). -/
theorem cyclicSubmodule_pair_inf_singleton_fin3 :
    cyclicSubmodule TruthQuantale ({0, 1} : Set (Fin 3)) ⊓
      cyclicSubmodule TruthQuantale ({0} : Set (Fin 3)) = ⊥ := by
  refine QuantaleSubmodule.eq_bot_iff.mpr fun s ⟨hs₁, hs₂⟩ ↦ ?_
  have h₁ : s = ∅ ∨ s = {0, 1} := by
    simpa [coe_cyclicSubmodule_truthQuantale] using (show s ∈ (cyclicSubmodule TruthQuantale
      ({0, 1} : Set (Fin 3)) : Set (Set (Fin 3))) from hs₁)
  have h₂ : s = ∅ ∨ s = {0} := by
    simpa [coe_cyclicSubmodule_truthQuantale] using (show s ∈ (cyclicSubmodule TruthQuantale
      ({0} : Set (Fin 3)) : Set (Set (Fin 3))) from hs₂)
  rcases h₁ with rfl | rfl
  · rfl
  · rcases h₂ with h_emp | h_eq
    · exact h_emp
    · exfalso
      have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h_eq ▸ by simp
      exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem).symm

/-- Despite having disjoint cyclic submodules, there is no `TruthQuantale`-module endomorphism of
`Set (Fin 3)` sending `{0, 1} ↦ {0}` and `{0} ↦ {1}`. -/
theorem not_exists_truthQuantale_hom_pair_singleton_fin3 :
    ¬ ∃ f : QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3)),
        f {0, 1} = {0} ∧ f {0} = {1} := by
  rintro ⟨f, hf01, hf0⟩
  have hunion : ({0, 1} : Set (Fin 3)) = {0} ⊔ {1} := by
    ext x
    simp [or_comm]
  have hcalc : ({0} : Set (Fin 3)) = {1} ⊔ f {1} := by
    calc ({0} : Set (Fin 3))
      _ = f {0, 1} := hf01.symm
      _ = f ({0} ⊔ {1}) := by rw [hunion]
      _ = f {0} ⊔ f {1} := map_sup f {0} {1}
      _ = {1} ⊔ f {1} := by rw [hf0]
  have hmem : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := by
    rw [hcalc]
    exact Or.inl rfl
  exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem).symm

/-! ### The Density Theorem for Strongly Primitive Quantales -/

/-- Every `Q`-module `M` is strongly faithful as a module over any subquantale `D` of
`QuantaleModuleHom Q M M`. -/
instance instIsStronglyFaithfulSubquantaleEnd {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (D : Subquantale (QuantaleModuleHom Q M M)) :
    IsStronglyFaithfulQuantaleModule D M where
  eq_of_forall_smul_eq _ _ hfg := Subtype.ext (QuantaleModuleHom.ext fun m ↦ hfg m)

/-- A `Q`-module `M` is simple as a module over a subquantale `D` of `QuantaleModuleHom Q M M` if
and only if `D` is weakly dense. -/
theorem isSimpleQuantaleModule_iff_isWeaklyDenseSubquantale {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} :
    IsSimpleQuantaleModule D M ↔ IsWeaklyDenseSubquantale D := by
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
  refine ⟨fun h t m ht ↦ ?_, fun hD t ht ↦ ?_⟩
  · have hmem : m ∈ cyclicSubmodule D t := by
      rw [h t ht]
      trivial
    obtain ⟨f, hf⟩ := mem_cyclicSubmodule_iff.mp hmem
    exact ⟨f.1, f.2, hf⟩
  · refine QuantaleSubmodule.eq_top_iff.mpr fun m ↦ ?_
    obtain ⟨f, hfD, hft⟩ := hD ht
    exact mem_cyclicSubmodule_iff.mpr ⟨⟨f, hfD⟩, hft⟩

/-- If `D` is a weakly dense subquantale of `QuantaleModuleHom Q M M`, then `M` is a simple
`D`-module. -/
lemma IsWeaklyDenseSubquantale.isSimpleQuantaleModule {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    {D : Subquantale (QuantaleModuleHom Q M M)} (hD : IsWeaklyDenseSubquantale D) :
    IsSimpleQuantaleModule D M :=
  isSimpleQuantaleModule_iff_isWeaklyDenseSubquantale.mpr hD

/-- First half of the density theorem: every weakly dense quantale of linear operators of a
`Q`-module `M` is strongly primitive. -/
theorem isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M]
    [IsQuantaleModule Q M] {D : Subquantale (QuantaleModuleHom Q M M)}
    (hD : IsWeaklyDenseSubquantale D) : IsStronglyPrimitiveQuantale D := by
  have _ : IsSimpleQuantaleModule D M := hD.isSimpleQuantaleModule
  exact IsStronglyPrimitiveQuantale.of_module D M

/-- Every weakly dense quantale of linear operators of a `Q`-module `M` is primitive. -/
theorem isPrimitiveQuantale_of_isWeaklyDenseSubquantale {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M]
    [IsQuantaleModule Q M] {D : Subquantale (QuantaleModuleHom Q M M)}
    (hD : IsWeaklyDenseSubquantale D) : IsPrimitiveQuantale D := by
  have _ : IsStronglyPrimitiveQuantale D :=
    isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale hD
  infer_instance

/-- Every dense quantale of linear operators of a module `M` with a basis over a division quantale
`Q` is strongly primitive. -/
theorem isStronglyPrimitiveQuantale_of_isDenseSubquantale {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [IsDivisionQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (hB : HasBasis Q M) {D : Subquantale (QuantaleModuleHom Q M M)}
    (hD : IsDenseSubquantale D) : IsStronglyPrimitiveQuantale D :=
  isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale
    (isWeaklyDenseSubquantale_of_isDenseSubquantale hB hD)

/-- Every dense quantale of linear operators of a module `M` with a basis over a division quantale
`Q` is primitive. -/
theorem isPrimitiveQuantale_of_isDenseSubquantale {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [IsDivisionQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (hB : HasBasis Q M) {D : Subquantale (QuantaleModuleHom Q M M)}
    (hD : IsDenseSubquantale D) : IsPrimitiveQuantale D := by
  have _ : IsStronglyPrimitiveQuantale D :=
    isStronglyPrimitiveQuantale_of_isDenseSubquantale hB hD
  infer_instance

/-- If `M` has a weak basis over a division quantale `Q`, then its full endomorphism quantale
`QuantaleModuleHom Q M M` is strongly primitive. -/
theorem isStronglyPrimitiveQuantale_end_of_hasWeakBasis {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [IsDivisionQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (hW : HasWeakBasis Q M) : IsStronglyPrimitiveQuantale (QuantaleModuleHom Q M M) := by
  have _ : IsStronglyPrimitiveQuantale (⊤ : Subquantale (QuantaleModuleHom Q M M)) :=
    isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale
      (isWeaklyDenseSubquantale_top_of_hasWeakBasis hW)
  exact (Subquantale.topEquiv (QuantaleModuleHom Q M M)).isStronglyPrimitiveQuantale_iff.mp ‹_›

/-- If `M` has a basis over a division quantale `Q`, then its full endomorphism quantale
`QuantaleModuleHom Q M M` is strongly primitive. -/
theorem isStronglyPrimitiveQuantale_end_of_hasBasis {Q : Type u} {M : Type v}
    [Monoid Q] [CompleteLattice Q] [IsQuantale Q] [IsDivisionQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    (hB : HasBasis Q M) : IsStronglyPrimitiveQuantale (QuantaleModuleHom Q M M) :=
  isStronglyPrimitiveQuantale_end_of_hasWeakBasis hB.hasWeakBasis

section DoubleCentralizer

/-- The canonical double-centralizer quantale homomorphism
`ψ : Q → End_{End_Q(M)}(M)` sending `a : Q` to left scalar multiplication `m ↦ a • m`, viewed as an
endomorphism of `M` over `QuantaleModuleHom Q M M`. -/
noncomputable def doubleCentralizerHom (Q M : Type*) [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    QuantaleHom Q (QuantaleModuleHom (QuantaleModuleHom Q M M) M M) where
  toFun a :=
    { tosSupHom := toEndHom Q M a
      map_smul' := fun f m ↦ (map_smul f a m).symm }
  map_sSup' S := by
    ext m
    change sSup S • m = (sSup (_ '' S) : QuantaleModuleHom (QuantaleModuleHom Q M M) M M) m
    rw [IsQuantaleModule.sSup_smul, QuantaleModuleHom.sSup_apply, iSup_image]
    rfl
  map_one' := by ext m; exact one_smul Q m
  map_mul' a b := by ext m; exact mul_smul a b m

@[simp, grind =]
lemma doubleCentralizerHom_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q] [IsQuantale Q]
    [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] (a : Q) (m : M) :
    doubleCentralizerHom Q M a m = a • m := rfl

/-- The action representation `toEndHom Q M : Q → sSupHom M M` factors through the double
centralizer `QuantaleModuleHom (QuantaleModuleHom Q M M) M M`. -/
theorem toEndHom_eq_comp_doubleCentralizerHom (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    toEndHom Q M =
      ((moduleEndSubquantale (QuantaleModuleHom Q M M) M).subtype.comp
        (moduleEndEquivSubquantale (QuantaleModuleHom Q M M) M).toUnitalHom).comp
          (doubleCentralizerHom Q M) := rfl

/-- `doubleCentralizerHom Q M` is injective if and only if `M` is strongly faithful over `Q`. -/
theorem doubleCentralizerHom_injective_iff (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    Function.Injective (doubleCentralizerHom Q M) ↔ IsStronglyFaithfulQuantaleModule Q M := by
  rw [isStronglyFaithfulQuantaleModule_iff_injective_toEndHom]
  simp [Function.Injective, QuantaleModuleHom.ext_iff, sSupHom.ext_iff]

/-- When `M` is a strongly faithful `Q`-module, `doubleCentralizerHom Q M` is injective. -/
theorem doubleCentralizerHom_injective (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsStronglyFaithfulQuantaleModule Q M] :
    Function.Injective (doubleCentralizerHom Q M) :=
  (doubleCentralizerHom_injective_iff Q M).mpr ‹_›

/-- When `M` is a strongly faithful `Q`-module, `doubleCentralizerHom Q M` induces a quantale
isomorphism from `Q` onto its image subquantale inside
`QuantaleModuleHom (QuantaleModuleHom Q M M) M M`. -/
noncomputable def doubleCentralizerEquiv (Q M : Type*) [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsStronglyFaithfulQuantaleModule Q M] :
    QuantaleEquiv Q (doubleCentralizerHom Q M).range :=
  (doubleCentralizerHom Q M).equivRangeOfInjective (doubleCentralizerHom_injective Q M)

@[simp]
lemma coe_doubleCentralizerEquiv_apply {Q M : Type*} [Monoid Q] [CompleteLattice Q]
    [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsStronglyFaithfulQuantaleModule Q M] (a : Q) :
    (doubleCentralizerEquiv Q M a : QuantaleModuleHom (QuantaleModuleHom Q M M) M M) =
      doubleCentralizerHom Q M a := rfl

/-- The image `(doubleCentralizerHom Q M).range` is a weakly dense subquantale of
`QuantaleModuleHom (QuantaleModuleHom Q M M) M M` if and only if `M` is a simple `Q`-module. -/
theorem isWeaklyDenseSubquantale_doubleCentralizerHom_range_iff (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M] :
    IsWeaklyDenseSubquantale (doubleCentralizerHom Q M).range ↔ IsSimpleQuantaleModule Q M := by
  rw [isSimpleQuantaleModule_iff_forall_cyclicSubmodule_eq_top]
  refine ⟨fun hD t ht ↦ ?_, fun hS t m ht ↦ ?_⟩
  · refine QuantaleSubmodule.eq_top_iff.mpr fun m ↦ ?_
    obtain ⟨f, ⟨a, rfl⟩, hft⟩ := hD ht (m := m)
    exact mem_cyclicSubmodule_iff.mpr ⟨a, hft⟩
  · have hmem : m ∈ cyclicSubmodule Q t := by
      rw [hS t ht]
      trivial
    obtain ⟨a, ha⟩ := mem_cyclicSubmodule_iff.mp hmem
    exact ⟨doubleCentralizerHom Q M a, ⟨a, rfl⟩, ha⟩

/-- When `M` is a simple `Q`-module, `(doubleCentralizerHom Q M).range` is a weakly dense quantale
of linear operators of `M` over `QuantaleModuleHom Q M M`. -/
theorem isWeaklyDenseSubquantale_doubleCentralizerHom_range (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsSimpleQuantaleModule Q M] :
    IsWeaklyDenseSubquantale (doubleCentralizerHom Q M).range :=
  (isWeaklyDenseSubquantale_doubleCentralizerHom_range_iff Q M).mpr ‹_›

/-- Second half of the density theorem: every strongly primitive quantale `Q : Type u` is
isomorphic to a weakly dense quantale of linear operators of a module `M : Type u` (explicitly
realized over the endomorphism quantale `QuantaleModuleHom Q M M` of a strongly faithful simple
`Q`-module `M`). -/
theorem exists_weaklyDense_of_isStronglyPrimitiveQuantale (Q : Type u) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [IsStronglyPrimitiveQuantale Q] :
    ∃ (R M : Type u) (instMR : Monoid R) (instLR : CompleteLattice R) (instLM : CompleteLattice M),
      let _ := instMR; let _ := instLR; let _ := instLM
      ∃ (instQR : IsQuantale R) (instAct : MulAction R M),
        let _ := instQR; let _ := instAct
        ∃ (instQM : IsQuantaleModule R M),
          let _ := instQM
          ∃ D : Subquantale (QuantaleModuleHom R M M),
            IsWeaklyDenseSubquantale D ∧ Nonempty (QuantaleEquiv Q D) := by
  obtain ⟨M, instLM, instActQ, instQMQ, hS, hSF⟩ :=
    ‹IsStronglyPrimitiveQuantale Q›.exists_simple_stronglyFaithful
  let _ : CompleteLattice M := instLM
  let _ : MulAction Q M := instActQ
  let _ : IsQuantaleModule Q M := instQMQ
  have _ : IsSimpleQuantaleModule Q M := hS
  have _ : IsStronglyFaithfulQuantaleModule Q M := hSF
  refine ⟨QuantaleModuleHom Q M M, M, inferInstance, inferInstance, instLM,
    inferInstance, inferInstance, inferInstance, (doubleCentralizerHom Q M).range,
    isWeaklyDenseSubquantale_doubleCentralizerHom_range Q M, ⟨doubleCentralizerEquiv Q M⟩⟩

/-- Full density-theorem characterization: a unital quantale `Q : Type u` is strongly primitive if
and only if `Q` is isomorphic to a weakly dense quantale of linear operators of some module. -/
theorem isStronglyPrimitiveQuantale_iff_exists_weaklyDense (Q : Type u) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] :
    IsStronglyPrimitiveQuantale Q ↔
      ∃ (R M : Type u) (instMR : Monoid R) (instLR : CompleteLattice R)
        (instLM : CompleteLattice M),
        let _ := instMR; let _ := instLR; let _ := instLM
        ∃ (instQR : IsQuantale R) (instAct : MulAction R M),
          let _ := instQR; let _ := instAct
          ∃ (instQM : IsQuantaleModule R M),
            let _ := instQM
            ∃ D : Subquantale (QuantaleModuleHom R M M),
              IsWeaklyDenseSubquantale D ∧ Nonempty (QuantaleEquiv Q D) := by
  refine ⟨fun _ ↦ exists_weaklyDense_of_isStronglyPrimitiveQuantale Q, ?_⟩
  rintro ⟨R, M, instMR, instLR, instLM, instQR, instAct, instQM, D, hD, ⟨e⟩⟩
  let _ := instMR; let _ := instLR; let _ := instLM
  let _ := instQR; let _ := instAct; let _ := instQM
  have _ : IsStronglyPrimitiveQuantale D :=
    isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale hD
  exact e.isStronglyPrimitiveQuantale_iff.mpr ‹_›

end DoubleCentralizer

/-! ### Endomorphisms of Simple Quantale Modules and Zero-Kernel Non-Injectivity -/

/-- Every nonzero `Q`-module homomorphism into a simple `Q`-module `N` is surjective. -/
theorem surjective_of_ne_bot_of_isSimpleQuantaleModule {Q M N : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [CompleteLattice N] [MulAction Q N] [IsQuantaleModule Q N] [IsSimpleQuantaleModule Q N]
    {f : QuantaleModuleHom Q M N} (hf : f ≠ ⊥) : Function.Surjective f := by
  have hrange_ne_bot : f.range ≠ ⊥ := by
    intro hbot
    apply hf
    ext m
    exact QuantaleSubmodule.eq_bot_iff.mp hbot (f m) ⟨m, rfl⟩
  have hrange_top : f.range = ⊤ :=
    (IsSimpleQuantaleModule.eq_bot_or_eq_top f.range).resolve_left hrange_ne_bot
  intro n
  exact QuantaleModuleHom.mem_range.mp (hrange_top ▸ QuantaleSubmodule.mem_top n)

/-- Every nonzero endomorphism of a simple `Q`-module `M` is surjective. -/
theorem surjective_end_of_ne_bot_of_isSimpleQuantaleModule {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsSimpleQuantaleModule Q M] {f : QuantaleModuleHom Q M M} (hf : f ≠ ⊥) :
    Function.Surjective f :=
  surjective_of_ne_bot_of_isSimpleQuantaleModule hf

/-- A `Q`-module homomorphism having trivial kernel `f.ker = ⊥` need not be injective: on
`Set (Fin 2)` over `TruthQuantale`, sending every nonempty subset to `Set.univ` has trivial kernel
yet identifies `{0}` and `{1}`. -/
theorem exists_ker_eq_bot_and_not_injective :
    ∃ f : QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2)),
      f.ker = ⊥ ∧ ¬ Function.Injective f := by
  let f : QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2)) :=
    { toFun := fun s ↦ ⋃ _ ∈ s, (Set.univ : Set (Fin 2))
      map_sSup' := fun S ↦ by ext x; simp
      map_smul' := fun q s ↦ by
        rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
        · change (⋃ _ ∈ ((⊥ : TruthQuantale) • s), Set.univ) =
            (⊥ : TruthQuantale) • ⋃ _ ∈ s, Set.univ
          rw [truthQuantale_bot_smul, truthQuantale_bot_smul]
          simp
        · change (⋃ _ ∈ ((⊤ : TruthQuantale) • s), Set.univ) =
            (⊤ : TruthQuantale) • ⋃ _ ∈ s, Set.univ
          rw [truthQuantale_top_smul, truthQuantale_top_smul] }
  refine ⟨f, QuantaleSubmodule.eq_bot_iff.mpr fun s hs ↦ ?_, fun hinj ↦ ?_⟩
  · by_contra hs_ne
    obtain ⟨x, hxs⟩ := Set.nonempty_iff_ne_empty.mpr hs_ne
    have hmem : (0 : Fin 2) ∈ f s := Set.mem_biUnion hxs trivial
    rw [QuantaleModuleHom.mem_ker.mp hs] at hmem
    exact hmem
  · have heq : f {0} = f {1} := by ext x; simp [f]
    have h01 : ({0} : Set (Fin 2)) = {1} := hinj heq
    have hmem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := h01 ▸ Set.mem_singleton 0
    exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem)

/-- Schur-type rigidity for simple quantale modules: every nonzero `Q`-module endomorphism of a
simple `Q`-module `M` equals the identity `1` (since surjectivity forces `f ⊤ = ⊤`, and `⊤`
cyclically generates `M` whenever `M` is nontrivial). -/
theorem eq_one_of_ne_bot_of_isSimpleQuantaleModule {Q M : Type*} [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsSimpleQuantaleModule Q M] {f : QuantaleModuleHom Q M M} (hf : f ≠ ⊥) :
    f = 1 := by
  by_cases htop : (⊤ : M) = ⊥
  · exfalso
    apply hf
    ext m
    exact le_antisymm (le_top.trans htop.le) bot_le
  · have hsurj : Function.Surjective f := surjective_end_of_ne_bot_of_isSimpleQuantaleModule hf
    have hftop : f ⊤ = ⊤ := by
      calc f ⊤
        _ = f (sSup Set.univ) := by rw [sSup_univ]
        _ = sSup (f '' Set.univ) := map_sSup f Set.univ
        _ = sSup Set.univ := by rw [Set.image_univ, hsurj.range_eq]
        _ = ⊤ := sSup_univ
    ext m
    obtain ⟨a, rfl⟩ := IsSimpleQuantaleModule.exists_smul_eq (Q := Q) htop m
    rw [map_smul, hftop, QuantaleModuleHom.one_apply]

/-- For every simple `Q`-module `M`, the endomorphism quantale `QuantaleModuleHom Q M M` is a
division quantale. -/
theorem isDivisionQuantale_end_of_isSimpleQuantaleModule (Q M : Type*) [Monoid Q]
    [CompleteLattice Q] [IsQuantale Q] [CompleteLattice M] [MulAction Q M] [IsQuantaleModule Q M]
    [IsSimpleQuantaleModule Q M] : IsDivisionQuantale (QuantaleModuleHom Q M M) where
  exists_inv_of_ne_bot f hf := by
    rw [eq_one_of_ne_bot_of_isSimpleQuantaleModule hf]
    exact ⟨1, mul_one 1, mul_one 1⟩

/-! ### Noncommutative Witnesses and Strict Separation of Weakly Dense vs. Dense -/

/-- Helper `TruthQuantale`-module endomorphism of `Set X` sending every nonempty subset to `A` and
`∅` to `∅`. -/
private def constSetHom {X : Type*} (A : Set X) :
    QuantaleModuleHom TruthQuantale (Set X) (Set X) where
  toFun s := ⋃ _ ∈ s, A
  map_sSup' _ := by ext y; simp
  map_smul' q s := by
    rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
    · change (⋃ _ ∈ ((⊥ : TruthQuantale) • s), A) = (⊥ : TruthQuantale) • ⋃ _ ∈ s, A
      rw [truthQuantale_bot_smul, truthQuantale_bot_smul]
      simp
    · change (⋃ _ ∈ ((⊤ : TruthQuantale) • s), A) = (⊤ : TruthQuantale) • ⋃ _ ∈ s, A
      rw [truthQuantale_top_smul, truthQuantale_top_smul]

@[simp]
private lemma constSetHom_apply {X : Type*} (A s : Set X) :
    constSetHom A s = ⋃ _ ∈ s, A := rfl

private lemma constSetHom_apply_of_ne_empty {X : Type*} (A : Set X) {s : Set X} (hs : s ≠ ∅) :
    constSetHom A s = A := by
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs
  ext y
  rw [constSetHom_apply]
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨x, hx, hy⟩⟩

private lemma apply_eq_of_singleton_eq_fin2
    {f : QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2))}
    (hf : f {0} = f {1}) {s : Set (Fin 2)} (hs : s ≠ ∅) : f s = f {0} := by
  refine le_antisymm ?_ ?_
  · have hsub : s ≤ ({0} : Set (Fin 2)) ⊔ {1} := fun x _ ↦ by
      fin_cases x <;> simp
    calc f s
      _ ≤ f ({0} ⊔ {1}) := f.monotone hsub
      _ = f {0} ⊔ f {1} := map_sup f {0} {1}
      _ = f {0} := by rw [hf, sup_idem]
  · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hs
    fin_cases x
    · exact f.monotone (Set.singleton_subset_iff.mpr hx)
    · rw [hf]
      exact f.monotone (Set.singleton_subset_iff.mpr hx)

/-- Proper subquantale of `QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2))` consisting
of operators `f` satisfying `1 ≤ f ∨ f {0} = f {1}`. -/
def properWeaklyDenseSubquantaleFin2 :
    Subquantale (QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2))) where
  carrier := {f | 1 ≤ f ∨ f {0} = f {1}}
  one_mem' := Or.inl le_rfl
  mul_mem' {f g} hf hg := by
    rcases hf with hf1 | hfeq
    · rcases hg with hg1 | hgeq
      · exact Or.inl fun s x hx ↦ hf1 (g s) (hg1 s hx)
      · exact Or.inr (congrArg f hgeq)
    · rcases hg with hg1 | hgeq
      · have hg0 : g {0} ≠ ∅ := Set.Nonempty.ne_empty ⟨0, hg1 {0} (Set.mem_singleton 0)⟩
        have hg1' : g {1} ≠ ∅ := Set.Nonempty.ne_empty ⟨1, hg1 {1} (Set.mem_singleton 1)⟩
        exact Or.inr ((apply_eq_of_singleton_eq_fin2 hfeq hg0).trans
          (apply_eq_of_singleton_eq_fin2 hfeq hg1').symm)
      · exact Or.inr (congrArg f hgeq)
  sSup_mem' {T} hT := by
    classical
    by_cases hex : ∃ f ∈ T, 1 ≤ f
    · obtain ⟨f, hfT, hf1⟩ := hex
      exact Or.inl (hf1.trans (le_sSup hfT))
    · push Not at hex
      refine Or.inr ?_
      change (⨆ f ∈ T, f {0}) = ⨆ f ∈ T, f {1}
      exact iSup_congr fun f ↦ iSup_congr fun hf ↦ (hT hf).resolve_left (hex f hf)

/-- Strict converse separation and noncommutative witness on `Set (Fin 2)` over `TruthQuantale`:
`properWeaklyDenseSubquantaleFin2` is a proper (`< ⊤`), noncommutative, strongly primitive, weakly
dense quantale of linear operators that is *not* dense, even though `Set (Fin 2)` has a finite basis
over the field quantale `TruthQuantale`. -/
theorem isWeaklyDense_and_not_isDense_properWeaklyDenseSubquantaleFin2 :
    IsWeaklyDenseSubquantale properWeaklyDenseSubquantaleFin2 ∧
      ¬ IsDenseSubquantale properWeaklyDenseSubquantaleFin2 ∧
      properWeaklyDenseSubquantaleFin2 < ⊤ ∧
      IsStronglyPrimitiveQuantale properWeaklyDenseSubquantaleFin2 ∧
      ∃ x y : properWeaklyDenseSubquantaleFin2, x * y ≠ y * x := by
  have hwd : IsWeaklyDenseSubquantale properWeaklyDenseSubquantaleFin2 := fun t m ht ↦ by
    refine ⟨constSetHom m, Or.inr ?_, constSetHom_apply_of_ne_empty m ht⟩
    rw [constSetHom_apply_of_ne_empty m (Set.singleton_ne_empty 0),
      constSetHom_apply_of_ne_empty m (Set.singleton_ne_empty 1)]
  have hnd : ¬ IsDenseSubquantale properWeaklyDenseSubquantaleFin2 := by
    classical
    intro hd
    let S : Finset (Set (Fin 2)) := {{0}, {1}}
    have hS : IsCompletableFinsetToBasis TruthQuantale S := by
      rw [isCompletableFinsetToBasis_set_iff]
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs'
      · exact ⟨0, rfl⟩
      · exact ⟨1, Finset.mem_singleton.mp hs'⟩
    let target : S → Set (Fin 2) := fun s ↦ if s.1 = {0} then {0} else ∅
    obtain ⟨f, hfD, hf⟩ := hd S hS target
    have hf0 : f {0} = {0} := by
      have := hf ⟨{0}, by simp [S]⟩
      simpa [target] using this
    have h1_ne_0 : ({1} : Set (Fin 2)) ≠ {0} := fun h ↦
      Fin.zero_ne_one (Set.mem_singleton_iff.mp (h ▸ Set.mem_singleton 1)).symm
    have hf1 : f {1} = ∅ := by
      have := hf ⟨{1}, by simp [S]⟩
      simpa [target, h1_ne_0] using this
    rcases hfD with h1le | heq
    · have hmem : (1 : Fin 2) ∈ (∅ : Set (Fin 2)) := hf1 ▸ h1le {1} (Set.mem_singleton 1)
      exact hmem
    · have h0_emp : ({0} : Set (Fin 2)) = ∅ := hf0.symm.trans (heq.trans hf1)
      exact Set.singleton_ne_empty (0 : Fin 2) h0_emp
  have hlt : properWeaklyDenseSubquantaleFin2 < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    let proj0 : QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2)) :=
      { toFun := fun s ↦ s ∩ {0}
        map_sSup' := fun U ↦ by
          ext x
          simp only [Set.sSup_eq_sUnion, Set.mem_inter_iff, Set.mem_sUnion]
          exact ⟨fun ⟨⟨t, htU, hxt⟩, hx0⟩ ↦ ⟨t ∩ {0}, ⟨t, htU, rfl⟩, hxt, hx0⟩,
            fun ⟨_, ⟨t, htU, rfl⟩, hxt, hx0⟩ ↦ ⟨⟨t, htU, hxt⟩, hx0⟩⟩
        map_smul' := fun q s ↦ by
          rcases truthQuantale_eq_bot_or_eq_top q with rfl | rfl
          · rw [truthQuantale_bot_smul, truthQuantale_bot_smul]
            simp
          · rw [truthQuantale_top_smul, truthQuantale_top_smul] }
    have hmem : proj0 ∈ properWeaklyDenseSubquantaleFin2 := htop ▸ trivial
    rcases hmem with h1le | heq
    · have h1 : (1 : Fin 2) ∈ proj0 {1} := h1le {1} (Set.mem_singleton 1)
      exact Fin.zero_ne_one (Set.mem_singleton_iff.mp h1.2).symm
    · have h0 : (0 : Fin 2) ∈ proj0 {1} := heq ▸ ⟨Set.mem_singleton 0, Set.mem_singleton 0⟩
      exact Fin.zero_ne_one (Set.mem_singleton_iff.mp h0.1)
  have hsp : IsStronglyPrimitiveQuantale properWeaklyDenseSubquantaleFin2 :=
    isStronglyPrimitiveQuantale_of_isWeaklyDenseSubquantale hwd
  have hnc : ∃ x y : properWeaklyDenseSubquantaleFin2, x * y ≠ y * x := by
    let x : properWeaklyDenseSubquantaleFin2 := ⟨constSetHom {0}, Or.inr (by
      rw [constSetHom_apply_of_ne_empty _ (Set.singleton_ne_empty 0),
        constSetHom_apply_of_ne_empty _ (Set.singleton_ne_empty 1)])⟩
    let y : properWeaklyDenseSubquantaleFin2 := ⟨constSetHom {1}, Or.inr (by
      rw [constSetHom_apply_of_ne_empty _ (Set.singleton_ne_empty 0),
        constSetHom_apply_of_ne_empty _ (Set.singleton_ne_empty 1)])⟩
    refine ⟨x, y, fun hxy ↦ ?_⟩
    have heval : ((x * y : properWeaklyDenseSubquantaleFin2) :
        QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2))) {0} =
      ((y * x : properWeaklyDenseSubquantaleFin2) :
        QuantaleModuleHom TruthQuantale (Set (Fin 2)) (Set (Fin 2))) {0} :=
      congrArg (fun z : properWeaklyDenseSubquantaleFin2 ↦ z.1 {0}) hxy
    change constSetHom {0} (constSetHom {1} {0}) =
      constSetHom {1} (constSetHom {0} {0}) at heval
    rw [constSetHom_apply_of_ne_empty {1} (Set.singleton_ne_empty 0),
      constSetHom_apply_of_ne_empty {0} (Set.singleton_ne_empty 1),
      constSetHom_apply_of_ne_empty {0} (Set.singleton_ne_empty 0),
      constSetHom_apply_of_ne_empty {1} (Set.singleton_ne_empty 0)] at heval
    have hmem : (0 : Fin 2) ∈ ({1} : Set (Fin 2)) := heval ▸ Set.mem_singleton 0
    exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem)
  exact ⟨hwd, hnd, hlt, hsp, hnc⟩

/-- Joint intended-domain benchmark on `Set (Fin 3)` over `TruthQuantale`:
`QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3))` is nontrivial, strongly primitive,
noncommutative, and *not* a division quantale (contrasting with the commutative collapse of strongly
primitive quantales to field quantales). -/
theorem isStronglyPrimitive_and_not_isDivision_end_set_fin3 :
    Nontrivial (QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3))) ∧
      IsStronglyPrimitiveQuantale (QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3))) ∧
      (∃ f g : QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3)), f * g ≠ g * f) ∧
      ¬ IsDivisionQuantale (QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3))) := by
  refine ⟨inferInstance, isStronglyPrimitiveQuantale_end_of_hasBasis (hasBasis_set_of_finite _),
    ?_, ?_⟩
  · refine ⟨constSetHom {0}, constSetHom {1}, fun hfg ↦ ?_⟩
    have heval := congrArg (fun h :
      QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3)) ↦ h {0}) hfg
    change constSetHom {0} (constSetHom {1} {0}) =
      constSetHom {1} (constSetHom {0} {0}) at heval
    rw [constSetHom_apply_of_ne_empty {1} (Set.singleton_ne_empty 0),
      constSetHom_apply_of_ne_empty {0} (Set.singleton_ne_empty 1),
      constSetHom_apply_of_ne_empty {0} (Set.singleton_ne_empty 0),
      constSetHom_apply_of_ne_empty {1} (Set.singleton_ne_empty 0)] at heval
    have hmem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := heval ▸ Set.mem_singleton 0
    exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem)
  · intro hdiv
    have hne : (constSetHom ({0} : Set (Fin 3))) ≠ ⊥ := fun hbot ↦ by
      have heval := congrArg (fun h :
        QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3)) ↦ h {0}) hbot
      rw [constSetHom_apply_of_ne_empty {0} (Set.singleton_ne_empty 0),
        QuantaleModuleHom.bot_apply] at heval
      exact Set.singleton_ne_empty (0 : Fin 3) heval
    obtain ⟨g, hg, _⟩ := hdiv.exists_inv_of_ne_bot hne
    have heval := congrArg (fun h :
      QuantaleModuleHom TruthQuantale (Set (Fin 3)) (Set (Fin 3)) ↦ h {1}) hg
    change constSetHom {0} (g {1}) = {1} at heval
    have hg1_ne : g {1} ≠ ∅ := fun hemp ↦ by
      have h0 : constSetHom ({0} : Set (Fin 3)) ∅ = ∅ := by simp [constSetHom]
      rw [hemp, h0] at heval
      exact Set.singleton_ne_empty (1 : Fin 3) heval.symm
    rw [constSetHom_apply_of_ne_empty {0} hg1_ne] at heval
    have hmem : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := heval ▸ Set.mem_singleton 0
    exact Fin.zero_ne_one (Set.mem_singleton_iff.mp hmem)

/-- Infinite operator-quantale witness: `QuantaleModuleHom TruthQuantale (Set ℕ) (Set ℕ)` is
nontrivial and strongly primitive via the singleton weak basis of `Set ℕ`, even though `Set ℕ` has
no basis over `TruthQuantale`. -/
theorem isStronglyPrimitive_end_set_nat :
    Nontrivial (QuantaleModuleHom TruthQuantale (Set ℕ) (Set ℕ)) ∧
      IsStronglyPrimitiveQuantale (QuantaleModuleHom TruthQuantale (Set ℕ) (Set ℕ)) :=
  ⟨inferInstance, isStronglyPrimitiveQuantale_end_of_hasWeakBasis (hasWeakBasis_set ℕ)⟩

end Papers.arxiv_2506_08124
