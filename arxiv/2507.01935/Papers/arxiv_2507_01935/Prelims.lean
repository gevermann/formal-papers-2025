module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ladra, Andrés Pérez-Rodríguez, "A
   Frattini theory for evolution algebras", arXiv:2507.01935, https://arxiv.org/abs/2507.01935v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Supersolvable
public import PaperLib.Algebra.EvolutionAlgebra.Support
public import PaperLib.Algebra.EvolutionAlgebra.Structure

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Preliminaries for Evolution Algebras and Family `𝒯_K`

Formalization of Section 2 of Manuel Ladra and Andrés Pérez-Rodríguez,
*A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`.

## Main declarations

- **Annihilator, support ideals, and basic ideals**: `annihilatorIdeal`,
  `annihilator_eq_span_mul_self_eq_zero`, `supportIdeal`, `le_supportIdeal`, `IsBasicIdeal`,
  `isBasicIdeal_iff_eq_span_image`, `isBasicIdeal_supportIdeal`, `isBasicIdeal_annihilatorIdeal`.
- **Semiprime, semisimple, supersolvable, and nilpotent basics**: `IsSemiprime`, `IsSemisimple`,
  `IsSemisimple.isSemiprime`, `IsSemisimple.not_of_isIndecomposable`,
  `isSupersolvable_of_finrank_squareSubmodule_le_one`, `isRightNilpotent_iff_isNilpotent_of_comm`.
- **Family `𝒯_K` & Section 2.3**: see `Papers.arxiv_2507_01935.FamilyT`.
- **Frattini lemmas**: `lem_frat1`, `lem_frat2`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  - L177: `annihilator_eq_span_mul_self_eq_zero`.
  -  (L181–183): `supportIdeal`, `le_supportIdeal`, `isBasicIdeal_supportIdeal`.
  - L185: `IsBasicIdeal`, `NonAssocAlgebra.IsAbelian`, `NonAssocAlgebra.IsAlmostAbelian`.
  - L187–199: `IsSemiprime`, `IsSemisimple`, `IsSemisimple.isSemiprime`,
    `NonAssocAlgebra.IsSupersolvable`, `NonAssocAlgebra.IsRelativeSupersolvable`.
  - L221: `isRightNilpotent_iff_isNilpotent_of_comm`.
  -  (L259–261): `lem_frat1`.
  -  (L262–264): `lem_frat2`.

## Formalization Notes

None in Section 2.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Annihilator ideal, support ideal, and basic ideals -/

section AnnihilatorAndSupport

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A]

/-- The two-sided annihilator `ann(A)` packaged as a two-sided `K`-algebra ideal of `A`. -/
def annihilatorIdeal : Ideal K A :=
  Ideal.ofMulMem (annihilator K A)
    (fun _ _ hx ↦ by
      rw [mem_annihilator_iff] at hx ⊢
      intro y
      rw [(hx _).2, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)
    (fun _ hx _ ↦ by
      rw [mem_annihilator_iff] at hx ⊢
      intro y
      rw [(hx _).1, zero_mul, mul_zero]; exact ⟨rfl, rfl⟩)

/-- Unfolding characterization of `annihilatorIdeal`. -/
@[simp, grind =] theorem toSubmodule_annihilatorIdeal :
    (annihilatorIdeal K A).toSubmodule = annihilator K A := by
  rw [annihilatorIdeal, Ideal.toSubmodule_ofMulMem]

@[simp, grind =] theorem mem_annihilatorIdeal_iff {x : A} :
    x ∈ annihilatorIdeal K A ↔ ∀ y : A, x * y = 0 ∧ y * x = 0 := .rfl

variable {K A} in
/-- `annihilatorIdeal K A` is an abelian ideal. -/
theorem isAbelian_annihilatorIdeal :
    ∀ x ∈ annihilatorIdeal K A, ∀ y ∈ annihilatorIdeal K A, x * y = 0 := fun _ hx y _ ↦ (hx y).1

/-- In an evolution algebra with natural basis `b`, `ann(A)` is spanned by `{b i | b i * b i = 0}`.
-/
theorem annihilator_eq_span_mul_self_eq_zero {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) :
    annihilator K A = Submodule.span K (b '' {i : ι | b i * b i = 0}) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    rw [mem_annihilator_iff] at hx
    rw [mem_span_image_iff_support_subset]
    intro i hi
    rw [Finset.mem_coe, mem_support_iff] at hi
    have hmul : x * b i = 0 := (hx (b i)).1
    rw [hb.mul_basis_eq_smul_mul_self] at hmul
    exact smul_eq_zero.mp hmul |>.resolve_left hi
  · rintro _ ⟨i, hi, rfl⟩
    rw [Set.mem_ofPred_eq] at hi
    change b i ∈ annihilator K A
    rw [mem_annihilator_iff]
    intro y
    have h1 : y * b i = 0 := by rw [hb.mul_basis_eq_smul_mul_self, hi, smul_zero]
    exact ⟨hb.comm (b i) y ▸ h1, h1⟩

/-- Coordinate criterion for membership in `ann(A)` along a natural basis. -/
theorem mem_annihilator_iff_support_subset {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) {x : A} :
    x ∈ annihilator K A ↔ ∀ i ∈ support b x, b i * b i = 0 := by
  rw [annihilator_eq_span_mul_self_eq_zero K A b hb, mem_span_image_iff_support_subset]
  rfl

variable {K A}

/-- In an evolution algebra with finite natural basis `b`, every two-sided ideal `I` induces the
basic ideal `supportIdeal b I` spanned by `{b i | i ∈ supp(I)}`. -/
noncomputable def supportIdeal {ι : Type*} [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (I : Ideal K A) : Ideal K A :=
  Ideal.ofMulMem (Submodule.span K (b '' (submoduleSupport b I.toSubmodule : Set ι)))
    (fun a x hx ↦ by
      rw [hb.comm]
      rw [mem_span_coe_finset_iff_support_subset] at hx ⊢
      intro j hj
      have hxa : x * a ∈ Submodule.span K (b '' (submoduleSupport b I.toSubmodule : Set ι)) := by
        rw [hb.mul_eq_sum_support]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        have hiI : i ∈ submoduleSupport b I.toSubmodule := hx hi
        obtain ⟨y, hyI, hyi⟩ := mem_submoduleSupport_iff.mp hiI
        have hyi0 : b.repr y i ≠ 0 := mem_support_iff.mp hyi
        have hsq_in_I : b i * b i ∈ I := by
          have hmul : b.repr y i • (b i * b i) ∈ I :=
            hb.mul_basis_eq_smul_mul_self y i ▸ I.mul_mem_right hyI (b i)
          simpa [inv_smul_smul₀ hyi0] using I.smul_mem (b.repr y i)⁻¹ hmul
        rw [mem_span_coe_finset_iff_support_subset]
        intro k hk
        exact mem_submoduleSupport_iff.mpr ⟨b i * b i, hsq_in_I, hk⟩
      exact (mem_span_coe_finset_iff_support_subset b _ (x * a)).mp hxa hj)
    (fun x hx a ↦ by
      rw [mem_span_coe_finset_iff_support_subset] at hx ⊢
      intro j hj
      have hxa : x * a ∈ Submodule.span K (b '' (submoduleSupport b I.toSubmodule : Set ι)) := by
        rw [hb.mul_eq_sum_support]
        refine Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_
        have hiI : i ∈ submoduleSupport b I.toSubmodule := hx hi
        obtain ⟨y, hyI, hyi⟩ := mem_submoduleSupport_iff.mp hiI
        have hyi0 : b.repr y i ≠ 0 := mem_support_iff.mp hyi
        have hsq_in_I : b i * b i ∈ I := by
          have hmul : b.repr y i • (b i * b i) ∈ I :=
            hb.mul_basis_eq_smul_mul_self y i ▸ I.mul_mem_right hyI (b i)
          simpa [inv_smul_smul₀ hyi0] using I.smul_mem (b.repr y i)⁻¹ hmul
        rw [mem_span_coe_finset_iff_support_subset]
        intro k hk
        exact mem_submoduleSupport_iff.mpr ⟨b i * b i, hsq_in_I, hk⟩
      exact (mem_span_coe_finset_iff_support_subset b _ (x * a)).mp hxa hj)

/-- Unfolding characterization of `supportIdeal`. -/
@[simp, grind =] theorem toSubmodule_supportIdeal {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (I : Ideal K A) :
    (supportIdeal b hb I).toSubmodule =
      Submodule.span K (b '' (submoduleSupport b I.toSubmodule : Set ι)) := by
  rw [supportIdeal, Ideal.toSubmodule_ofMulMem]

/-- Every ideal `I` is contained in its support ideal `supportIdeal b hb I`. -/
theorem le_supportIdeal {ι : Type*} [Finite ι] (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (I : Ideal K A) : I ≤ supportIdeal b hb I := fun x hx ↦ by
  change x ∈ (supportIdeal b hb I).toSubmodule
  rw [toSubmodule_supportIdeal, mem_span_coe_finset_iff_support_subset]
  intro i hi
  exact mem_submoduleSupport_iff.mpr ⟨x, hx, hi⟩

end AnnihilatorAndSupport

section BasicIdeals

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- An ideal `I` is a basic ideal relative to `b` if `I` admits a natural basis consisting of
elements from `range b`. -/
def IsBasicIdeal {ι : Type*} (b : Module.Basis ι K A) (I : Ideal K A) : Prop :=
  ∃ (s : Set I) (c : Module.Basis s K I), IsNaturalBasis c ∧ ∀ x : s, (c x : A) ∈ Set.range b

/-- Unfolding characterization of `IsBasicIdeal`. -/
theorem isBasicIdeal_def {ι : Type*} (b : Module.Basis ι K A) (I : Ideal K A) :
    IsBasicIdeal b I =
      (∃ (s : Set I) (c : Module.Basis s K I),
        IsNaturalBasis c ∧ ∀ x : s, (c x : A) ∈ Set.range b) := by
  rfl

/-- A two-sided ideal `I` is basic relative to `b` if and only if `I.toSubmodule` is spanned by
`b '' S` for some subset `S : Set ι`. -/
theorem isBasicIdeal_iff_eq_span_image {ι : Type*} (b : Module.Basis ι K A)
    (hb : IsNaturalBasis b) (I : Ideal K A) :
    IsBasicIdeal b I ↔ ∃ S : Set ι, I.toSubmodule = Submodule.span K (b '' S) := by
  constructor
  · rintro ⟨s, c, _, hrange⟩
    refine ⟨{i : ι | ∃ x : s, (c x : A) = b i}, le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
    · intro y hy
      have hy_sum : y = ∑ x ∈ (c.repr ⟨y, hy⟩).support, c.repr ⟨y, hy⟩ x • (c x : A) := by
        have hy_rep : (⟨y, hy⟩ : I) =
            ∑ x ∈ (c.repr ⟨y, hy⟩).support, c.repr ⟨y, hy⟩ x • c x := by
          simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
            (c.linearCombination_repr ⟨y, hy⟩).symm
        simpa using congrArg Subtype.val hy_rep
      rw [hy_sum]
      refine Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      obtain ⟨i, hi⟩ := hrange x
      exact ⟨i, ⟨x, hi.symm⟩, hi⟩
    · rintro _ ⟨i, ⟨x, hxi⟩, rfl⟩
      exact hxi ▸ (c x).2
  · rintro ⟨S, hI⟩
    have hmem : ∀ i ∈ S, b i ∈ I := fun i hi ↦ by
      change b i ∈ I.toSubmodule
      rw [hI]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    let s : Set I := {x : I | ∃ i ∈ S, (x : A) = b i}
    let e : S ≃ s :=
      { toFun := fun i ↦ ⟨⟨b i.1, hmem i.1 i.2⟩, ⟨i.1, i.2, rfl⟩⟩
        invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
        left_inv := fun i ↦ by
          ext
          exact b.injective ((Classical.choose_spec (⟨i.1, i.2, rfl⟩ :
            ∃ j ∈ S, b i.1 = b j)).2.symm)
        right_inv := fun x ↦ by
          apply Subtype.ext
          apply Subtype.ext
          exact (Classical.choose_spec x.2).2.symm }
    have hli_S : LinearIndependent K (fun i : S ↦ (⟨b i.1, hmem i.1 i.2⟩ : I)) :=
      LinearIndependent.of_comp (Ideal.homToLinearMap I.subtype)
        (b.linearIndependent.comp Subtype.val Subtype.val_injective)
    have hsp_S : ⊤ ≤ Submodule.span K (Set.range fun i : S ↦ (⟨b i.1, hmem i.1 i.2⟩ : I)) := by
      have hsub : ∀ z ∈ Submodule.span K (b '' S),
          ∃ hz : z ∈ I, (⟨z, hz⟩ : I) ∈ Submodule.span K
            (Set.range fun i : S ↦ (⟨b i.1, hmem i.1 i.2⟩ : I)) := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem _ h =>
          rcases h with ⟨i, hi, rfl⟩
          exact ⟨hmem i hi, Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩⟩
        | zero => exact ⟨I.zero_mem, Submodule.zero_mem _⟩
        | add _ _ _ _ ha hb' =>
          rcases ha with ⟨haI, haS⟩
          rcases hb' with ⟨hbI, hbS⟩
          exact ⟨I.add_mem haI hbI, Submodule.add_mem _ haS hbS⟩
        | smul r _ _ ha =>
          rcases ha with ⟨haI, haS⟩
          exact ⟨I.smul_mem r haI, Submodule.smul_mem _ r haS⟩
      rintro ⟨y, hy⟩ _
      change y ∈ I.toSubmodule at hy
      rw [hI] at hy
      obtain ⟨_, hyS⟩ := hsub y hy
      exact hyS
    let c₀ : Module.Basis S K I := Module.Basis.mk hli_S hsp_S
    let c : Module.Basis s K I := c₀.reindex e
    have hc_val : ∀ x : s, (c x : A) = (x.1 : A) := fun x ↦ by
      have hc0 : ∀ i : S, c₀ i = ⟨b i.1, hmem i.1 i.2⟩ := fun i ↦ by simp [c₀]
      have h1 : c x = c₀ (e.symm x) := by simp [c]
      rw [h1, hc0]
      exact (Classical.choose_spec x.2).2.symm
    refine ⟨s, c, fun x y hxy ↦ Subtype.ext ?_, fun x ↦ ?_⟩
    · change (c x : A) * (c y : A) = 0
      rw [hc_val x, hc_val y]
      obtain ⟨i, _, hi⟩ := x.2
      obtain ⟨j, _, hj⟩ := y.2
      rw [hi, hj]
      refine hb i j fun hij ↦ hxy ?_
      apply Subtype.ext
      apply Subtype.ext
      rw [hi, hj, hij]
    · obtain ⟨i, _, hi⟩ := x.2
      rw [hc_val]
      exact ⟨i, hi.symm⟩

/-- Every `supportIdeal b hb I` is a basic ideal relative to `b`. -/
theorem isBasicIdeal_supportIdeal [IsScalarTower K A A] [SMulCommClass K A A]
    {ι : Type*} [Finite ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (I : Ideal K A) :
    IsBasicIdeal b (supportIdeal b hb I) :=
  (isBasicIdeal_iff_eq_span_image b hb _).mpr ⟨(submoduleSupport b I.toSubmodule : Set ι), by
    rw [toSubmodule_supportIdeal]⟩

/-- An ideal of a finite-dimensional evolution algebra is basic iff `I = supportIdeal b hb I`. -/
theorem isBasicIdeal_iff_eq_supportIdeal [IsScalarTower K A A] [SMulCommClass K A A]
    {ι : Type*} [Finite ι] (b : Module.Basis ι K A) (hb : IsNaturalBasis b) (I : Ideal K A) :
    IsBasicIdeal b I ↔ I = supportIdeal b hb I := by
  refine ⟨fun hI ↦ ?_, fun hEq ↦ hEq ▸ isBasicIdeal_supportIdeal b hb I⟩
  obtain ⟨S, hS⟩ := (isBasicIdeal_iff_eq_span_image b hb I).mp hI
  refine le_antisymm (le_supportIdeal b hb I) ?_
  change (supportIdeal b hb I).toSubmodule ≤ I.toSubmodule
  rw [toSubmodule_supportIdeal, hS]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  obtain ⟨x, hxI, hxi⟩ := mem_submoduleSupport_iff.mp (Finset.mem_coe.mp hi)
  have hxS : x ∈ Submodule.span K (b '' S) := hS ▸ hxI
  rw [mem_span_image_iff_support_subset] at hxS
  exact Submodule.subset_span ⟨i, hxS hxi, rfl⟩

/-- `annihilatorIdeal K A` is a basic ideal relative to every natural basis `b`. -/
theorem isBasicIdeal_annihilatorIdeal [IsScalarTower K A A] [SMulCommClass K A A]
    {ι : Type*} (b : Module.Basis ι K A) (hb : IsNaturalBasis b) :
    IsBasicIdeal b (annihilatorIdeal K A) :=
  (isBasicIdeal_iff_eq_span_image b hb _).mpr
    ⟨{i : ι | b i * b i = 0}, by rw [toSubmodule_annihilatorIdeal]; exact
      annihilator_eq_span_mul_self_eq_zero K A b hb⟩

end BasicIdeals

/-! ### 2. Semiprime, semisimple, supersolvable, and commutative right-nilpotent algebras -/

section StructuralProps

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A non-associative `K`-algebra `A` is semiprime if it has no nonzero abelian ideals. -/
def IsSemiprime : Prop := ∀ I : Ideal K A, (∀ x ∈ I, ∀ y ∈ I, x * y = 0) → I = ⊥

/-- Unfolding characterization of `IsSemiprime`. -/
theorem isSemiprime_def :
    IsSemiprime K A = (∀ I : Ideal K A, (∀ x ∈ I, ∀ y ∈ I, x * y = 0) → I = ⊥) := by rfl

@[simp, grind =] theorem isSemiprime_iff :
    IsSemiprime K A ↔ ∀ I : Ideal K A, (∀ x ∈ I, ∀ y ∈ I, x * y = 0) → I = ⊥ := by
  rw [isSemiprime_def]

/-- An evolution algebra `A` is semisimple if it decomposes as an internal direct sum of simple
two-sided evolution ideals. -/
def IsSemisimple : Prop :=
  ∃ (S : Set (Ideal K A)) (_ : DecidableEq S),
    DirectSum.IsInternal (fun I : S ↦ I.1.toSubmodule) ∧
      ∀ I : S, NonAssocAlgebra.IsSimple K I.1 ∧ IsEvolutionAlgebra K I.1

/-- Unfolding characterization of `IsSemisimple`. -/
theorem isSemisimple_def :
    IsSemisimple K A =
      (∃ (S : Set (Ideal K A)) (_ : DecidableEq S),
        DirectSum.IsInternal (fun I : S ↦ I.1.toSubmodule) ∧
          ∀ I : S, NonAssocAlgebra.IsSimple K I.1 ∧ IsEvolutionAlgebra K I.1) := by rfl

variable {K A}

/-- Every semisimple algebra (in particular every direct sum of simple evolution algebras) is
semiprime. -/
theorem IsSemisimple.isSemiprime [SMulCommClass K A A] [IsScalarTower K A A]
    (h : IsSemisimple K A) : IsSemiprime K A := by
  rcases h with ⟨S, _, hInt, hSimp⟩
  rw [isSemiprime_iff]
  intro I hIab
  let e := idealOrderIsoSet (I := fun J : S ↦ J.1) hInt fun J ↦ (hSimp J).1
  apply e.injective
  rw [map_bot]
  refine Set.eq_empty_of_forall_notMem fun J hJI ↦ ?_
  have hJI_le : J.1 ≤ I := hJI
  rcases ((isSimple_iff K J.1).mp (hSimp J).1).1 with ⟨x, y, hxy⟩
  exact hxy (Subtype.ext (hIab x.1 (hJI_le x.2) y.1 (hJI_le y.2)))

/-- An indecomposable non-simple nontrivial algebra cannot be semisimple. -/
theorem IsSemisimple.not_of_isIndecomposable (hnt : Nontrivial A) (hind : IsIndecomposable K A)
    (hns : ¬ IsSimple K A) : ¬ IsSemisimple K A := by
  classical
  rintro ⟨S, _, hInt, hSimp⟩
  by_cases hS : S.Subsingleton
  · have htop : (⊤ : Submodule K A) = ⨆ J : S, J.1.toSubmodule := by
      refine le_antisymm ?_ le_top
      intro x _
      rcases hInt.2 x with ⟨w, rfl⟩
      rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
      exact Submodule.sum_mem _ fun J _ ↦ Submodule.mem_iSup_of_mem J (w J).2
    rcases S.eq_empty_or_nonempty with rfl | ⟨J, hJS⟩
    · have hbot : (⊤ : Submodule K A) = ⊥ := by
        rw [htop]
        exact iSup_of_empty _
      obtain ⟨x, hx⟩ := exists_ne (0 : A)
      exact hx ((Submodule.mem_bot K).mp (hbot ▸ Submodule.mem_top))
    · have hS_eq : S = {J} := Set.eq_singleton_iff_unique_mem.mpr ⟨hJS, fun L hL ↦ hS hL hJS⟩
      have hJtop : J.toSubmodule = ⊤ := by
        rw [eq_top_iff, htop]
        refine iSup_le fun L ↦ ?_
        have hLJ : L.1 = J := by simpa [hS_eq] using L.2
        exact hLJ ▸ le_rfl
      have hmem_J : ∀ x : A, x ∈ J := fun x ↦ by
        rw [← Ideal.mem_toSubmodule, hJtop]
        exact Submodule.mem_top
      have he : J ≃ₙₐ[K] A :=
        { toFun := fun x ↦ x.1
          invFun := fun x ↦ ⟨x, hmem_J x⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact hns ((isSimple_congr he).mp (hSimp ⟨J, hJS⟩).1)
  · rw [Set.not_subsingleton_iff] at hS
    rcases hS with ⟨J₁, hJ₁, J₂, hJ₂, hne⟩
    have hlt_all : ∀ L : S, L.1 < ⊤ := fun L ↦ by
      rw [lt_top_iff_ne_top]
      intro hLtop
      obtain ⟨M, hML⟩ : ∃ M : S, L ≠ M :=
        if h : L.1 = J₁ then ⟨⟨J₂, hJ₂⟩, fun heq ↦ hne (h.symm.trans (congrArg Subtype.val heq))⟩
        else ⟨⟨J₁, hJ₁⟩, fun heq ↦ h (congrArg Subtype.val heq)⟩
      have hd := hInt.submodule_iSupIndep.pairwiseDisjoint hML
      dsimp only [Function.onFun] at hd
      rw [show L.1.toSubmodule = ⊤ from congrArg Ideal.toSubmodule hLtop, top_disjoint] at hd
      have hMbot : M.1 = ⊥ := Ideal.toSubmodule_injective hd
      rcases ((isSimple_iff K M.1).mp (hSimp M).1).1 with ⟨x, y, hxy⟩
      have hx_mem : x.1 ∈ (⊥ : Ideal K A).toSubmodule := congrArg Ideal.toSubmodule hMbot ▸ x.2
      rw [Ideal.toSubmodule_bot, Submodule.mem_bot] at hx_mem
      have hx0 : x = 0 := Subtype.ext hx_mem
      exact hxy (by rw [hx0, zero_mul])
    apply (isIndecomposable_iff K A).mp hind
    rw [← top_le_iff]
    intro x _
    change x ∈ (⨆ (I : Ideal K A) (_ : I < ⊤), I).toSubmodule
    rw [Ideal.toSubmodule_iSup]
    rcases hInt.2 x with ⟨w, rfl⟩
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum]
    refine Submodule.sum_mem _ fun L _ ↦ ?_
    refine Submodule.mem_iSup_of_mem L.1 ?_
    rw [Ideal.toSubmodule_iSup]
    exact Submodule.mem_iSup_of_mem (hlt_all L) (w L).2

/-- Any finite-dimensional algebra with `dim(A²) ≤ 1` is supersolvable: every subspace containing
`A²` is automatically a two-sided ideal. -/
theorem isSupersolvable_of_finrank_squareSubmodule_le_one [FiniteDimensional K A]
    (hsq : Module.finrank K (squareSubmodule K A) ≤ 1) : IsSupersolvable K A := by
  have hsq_rel : IsRelativeSupersolvable K (squareIdeal K A) := by
    rcases Nat.lt_or_eq_of_le hsq with h0 | h1
    · have hfin_sq : FiniteDimensional K (squareIdeal K A).toSubmodule := inferInstance
      have hbot : squareIdeal K A = ⊥ := by
        apply Ideal.toSubmodule_injective
        rw [Ideal.toSubmodule_bot]
        exact Submodule.finrank_eq_zero.mp (by rw [squareIdeal_def]; omega)
      rw [hbot]
      exact isRelativeSupersolvable_bot K
    · exact isRelativeSupersolvable_oneDim K (by rwa [squareIdeal_def])
  rw [isSupersolvable_iff_isRelativeSupersolvable_top]
  refine IsRelativeSupersolvable.of_quotient le_top hsq_rel ?_
  have hQ_ab : ∀ x y : A ⧸ squareIdeal K A, x * y = 0 := by
    rintro ⟨x⟩ ⟨y⟩
    change (squareIdeal K A).mkQ (x * y) = 0
    exact (Ideal.mkQ_eq_zero_iff).mpr (mem_squareIdeal_iff.mpr (mul_mem_squareSubmodule x y))
  have hQ_fin : FiniteDimensional K (A ⧸ squareIdeal K A) :=
    inferInstanceAs (FiniteDimensional K (A ⧸ (squareIdeal K A).toSubmodule))
  have hbuild : ∀ (m : ℕ) (M : Submodule K (A ⧸ squareIdeal K A)),
      Module.finrank K M = m →
      IsRelativeSupersolvable K
        (Ideal.ofMulMem M (fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem)
          fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem) := by
    intro m
    induction m with
    | zero =>
      intro M hm
      have hM : M = ⊥ := Submodule.finrank_eq_zero.mp hm
      have hI : Ideal.ofMulMem M (fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem)
          (fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem) = ⊥ :=
        Ideal.toSubmodule_injective (by rw [Ideal.toSubmodule_ofMulMem, Ideal.toSubmodule_bot, hM])
      rw [hI]
      exact isRelativeSupersolvable_bot K
    | succ m ih =>
      intro M hm
      have hMne : M ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hm; omega
      obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
      let V : Submodule K (A ⧸ squareIdeal K A) := Submodule.span K {v}
      have hVM : V ≤ M := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvM)
      let I_V : Ideal K (A ⧸ squareIdeal K A) :=
        Ideal.ofMulMem V (fun _ _ _ ↦ by rw [hQ_ab]; exact V.zero_mem)
          fun _ _ _ ↦ by rw [hQ_ab]; exact V.zero_mem
      let I_M : Ideal K (A ⧸ squareIdeal K A) :=
        Ideal.ofMulMem M (fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem)
          fun _ _ _ ↦ by rw [hQ_ab]; exact M.zero_mem
      have hIV_dim : Module.finrank K I_V.toSubmodule = 1 := by
        rw [Ideal.toSubmodule_ofMulMem]; exact finrank_span_singleton hv0
      obtain ⟨C₀, hC₀⟩ := Submodule.exists_isCompl (V.comap M.subtype)
      let C : Submodule K (A ⧸ squareIdeal K A) := C₀.map M.subtype
      have hCV : V ⊓ C = ⊥ := by
        rw [eq_bot_iff]
        rintro x ⟨hxV, hxC⟩
        rcases Submodule.mem_map.mp hxC with ⟨⟨y, hyM⟩, hyC₀, rfl⟩
        have hy_inf : (⟨y, hyM⟩ : M) ∈ V.comap M.subtype ⊓ C₀ := ⟨hxV, hyC₀⟩
        rw [hC₀.inf_eq_bot, Submodule.mem_bot] at hy_inf
        simp [hy_inf]
      have hVC_eq : V ⊔ C = M := by
        refine le_antisymm (sup_le hVM (Submodule.map_le_iff_le_comap.mpr fun x _ ↦ x.2))
          fun x hxM ↦ ?_
        have hx_sup : (⟨x, hxM⟩ : M) ∈ V.comap M.subtype ⊔ C₀ := hC₀.sup_eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hx_sup with ⟨a, ha, b, hb, hab⟩
        exact Submodule.mem_sup.mpr ⟨a.1, ha, b.1, Submodule.mem_map.mpr ⟨b, hb, rfl⟩,
          congrArg Subtype.val hab⟩
      have hC_dim : Module.finrank K C = m := by
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq V C
        rw [hVC_eq, hCV, finrank_bot, add_zero, hm] at hsum
        have hV1 : Module.finrank K V = 1 := finrank_span_singleton hv0
        omega
      let I_C : Ideal K (A ⧸ squareIdeal K A) :=
        Ideal.ofMulMem C (fun _ _ _ ↦ by rw [hQ_ab]; exact C.zero_mem)
          fun _ _ _ ↦ by rw [hQ_ab]; exact C.zero_mem
      have hI_sup : I_V ⊔ I_C = I_M := Ideal.toSubmodule_injective (by
        rw [Ideal.toSubmodule_sup, Ideal.toSubmodule_ofMulMem, Ideal.toSubmodule_ofMulMem,
          Ideal.toSubmodule_ofMulMem, hVC_eq])
      change IsRelativeSupersolvable K I_M
      rw [← hI_sup]
      exact (isRelativeSupersolvable_oneDim K hIV_dim).sup (ih C hC_dim)
  have htop_eq : (⊤ : Ideal K A).mapOfSurjective (squareIdeal K A).mkQ_surjective =
      Ideal.ofMulMem ⊤ (fun _ _ _ ↦ by rw [hQ_ab]; exact Submodule.mem_top)
        (fun _ _ _ ↦ by rw [hQ_ab]; exact Submodule.mem_top) := by
    ext y
    obtain ⟨x, rfl⟩ := (squareIdeal K A).mkQ_surjective y
    refine ⟨fun _ ↦ Submodule.mem_top, fun _ ↦
      Ideal.mem_mapOfSurjective.mpr ⟨x, Ideal.mem_top x, rfl⟩⟩
  rw [htop_eq]
  exact hbuild _ ⊤ rfl

/-- **Commutative right-nilpotent ↔ nilpotent (`[ZSSS_82, Ch. 4 Prop. 1]`)**: over any
commutative ring, a commutative non-associative algebra is right-nilpotent iff it is nilpotent. -/
theorem isRightNilpotent_iff_isNilpotent_of_comm {R B : Type*} [CommSemiring R]
    [NonUnitalNonAssocCommRing B] [Module R B] :
    IsRightNilpotent R B ↔ IsNilpotent R B := by
  refine ⟨fun ⟨n, hn, hbot⟩ ↦ ?_, IsNilpotent.isRightNilpotent⟩
  have hsucc : ∀ k ≥ 1, rightPower R B (k + 1) ≤ rightPower R B k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · rw [rightPower_succ R B (by omega), rightPower_one]
        exact le_top
      · rw [rightPower_succ R B (by omega), rightPower_succ R B (by omega)]
        exact mulSubmodule_mono (ih (by omega)) le_rfl
  have hanti : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → rightPower R B b ≤ rightPower R B a := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact le_trans (hsucc (a + d) (by omega)) ih
  have hlower_le : ∀ m ≥ 1, ∀ k ≥ 2 ^ (m - 1), lowerPower R B k ≤ rightPower R B m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · intro k hk
        rw [rightPower_one]
        exact le_top
      · intro k hk
        have hpow_ge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        have hpow_ge2 : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by ring
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hk2 : 2 ≤ k := le_trans hpow_ge2 (by simpa using hk)
        rw [lowerPower_eq_iSup R B hk2]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        rw [rightPower_succ R B (by omega), mulSubmodule_le_iff]
        intro x hx y hy
        by_cases hik : 2 ^ m ≤ i
        · exact mul_mem_mulSubmodule (hanti (by omega) le_rfl (ih (by omega) i hik hx))
            Submodule.mem_top
        · have hpow_split : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
          have hk' : 2 ^ m + 2 ^ m ≤ k := by simpa [hpow_split] using hk
          have hjk : 2 ^ m ≤ k - i := by omega
          rw [mul_comm]
          exact mul_mem_mulSubmodule (ih (by omega) (k - i) hjk hy) Submodule.mem_top
  refine ⟨2 ^ (n - 1), Nat.one_le_pow _ _ (by omega), ?_⟩
  exact le_bot_iff.mp ((hlower_le n hn (2 ^ (n - 1)) le_rfl).trans (hbot ▸ le_rfl))

end StructuralProps

/-! ### 3. Frattini preliminaries (`lem:frat1` and `lem:frat2`) -/

section FrattiniPrelims

variable {K A : Type*} [Field K] [NonUnitalNonAssocRing A] [Module K A]
  [IsScalarTower K A A] [SMulCommClass K A A] [FiniteDimensional K A]

/-- **Lemma `lem:frat1`** (`frattini_evolution.tex:259-261`, citing Towers Lemma 4.1):
if `U` is a subalgebra of `A` and `I` is an ideal of `A` contained in `F(U)`, then `I ≤ F(A)`
(and hence `I ≤ φ(A)`). -/
theorem lem_frat1 (U : NonUnitalSubalgebra K A) (I : Ideal K A)
    (hI : I.toNonUnitalSubalgebra ≤
      (frattiniSubalgebra K U).map (NonUnitalSubalgebraClass.subtype U)) :
    I.toNonUnitalSubalgebra ≤ frattiniSubalgebra K A ∧ I ≤ frattiniIdeal K A :=
  ⟨ideal_le_frattiniSubalgebra_of_le_subalgebra U I hI,
    ideal_le_frattiniIdeal_of_le_subalgebra U I hI⟩

/-- **Lemma `lem:frat2`** (`frattini_evolution.tex:262-264`, citing Towers Lemma 7.2): if `I` is an
abelian ideal of `A` such that `φ(A) ⊓ I = ⊥`, then `A = U ⊕ I` for a subalgebra `U`. -/
theorem lem_frat2 (I : Ideal K A) (hIab : ∀ x ∈ I, ∀ y ∈ I, x * y = 0)
    (hinf : frattiniIdeal K A ⊓ I = ⊥) :
    ∃ U : NonUnitalSubalgebra K A, IsCompl U.toSubmodule I.toSubmodule :=
  exists_compl_subalgebra_of_inf_frattiniIdeal_eq_bot I hIab hinf

end FrattiniPrelims

end Papers.arxiv_2507_01935
