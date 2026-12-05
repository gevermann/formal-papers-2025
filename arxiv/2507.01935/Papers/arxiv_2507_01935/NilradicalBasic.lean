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

public import Papers.arxiv_2507_01935.FamilyTProps

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Maximal Nilpotent Ideals, the Nilradical, and Example 1

Formalization of the opening of Section 3 of Manuel Ladra and Andrés Pérez-Rodríguez,
*A Frattini theory for evolution algebras*, `arXiv:2507.01935v1`.

## Main declarations

- **Maximal nilpotent ideals and the nilradical**: `IsMaximalNilpotentIdeal`,
  `HasUniqueMaximalNilpotentIdeal`, `nilradical`, `exists_isMaximalNilpotentIdeal_le`,
  `le_nilradical_of_isNilpotent`, `hasUniqueMaximalNilpotentIdeal_of_isNilpotent`,
  `nilradical_eq_top_of_isNilpotent`, `hasUniqueMaximalNilpotentIdeal_congr`, `nilradical_map`.
- **Two distinct maximal nilpotent ideals (`ex:1`)**: `ex1Matrix`, `ex1Ideal1`, `ex1Ideal2`,
  `ex1_two_maximal_nilpotent_ideals`, `ex1_not_hasUniqueMaximalNilpotentIdeal`.

## Source correspondence

- `frattini_evolution.tex` (, `arXiv:2507.01935v1`):
  -  (L270–272): `ex1Matrix`, `ex1Ideal1`, `ex1Ideal2`,
    `ex1_two_maximal_nilpotent_ideals`, `ex1_not_hasUniqueMaximalNilpotentIdeal`.
  - Remark L274–276: `IsMaximalNilpotentIdeal`, `HasUniqueMaximalNilpotentIdeal`, `nilradical`.

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2507_01935

open EvolutionAlgebra NonAssocAlgebra

/-! ### 1. Maximal nilpotent ideals and the nilradical -/

section MaximalNilpotentIdeals

variable (K A : Type*) [Field K] [NonUnitalNonAssocRing A] [Module K A]

/-- A two-sided ideal `I` of `A` is a maximal nilpotent ideal if it is nilpotent and not properly
contained in any nilpotent ideal of `A`. -/
def IsMaximalNilpotentIdeal (I : Ideal K A) : Prop :=
  NonAssocAlgebra.IsNilpotent K I ∧
    ∀ J : Ideal K A, NonAssocAlgebra.IsNilpotent K J → I ≤ J → J = I

/-- Unfolding characterization of `IsMaximalNilpotentIdeal`. -/
theorem isMaximalNilpotentIdeal_def (I : Ideal K A) :
    IsMaximalNilpotentIdeal K A I =
      (NonAssocAlgebra.IsNilpotent K I ∧
        ∀ J : Ideal K A, NonAssocAlgebra.IsNilpotent K J → I ≤ J → J = I) := by
  simp only [IsMaximalNilpotentIdeal]

@[simp, grind =] theorem isMaximalNilpotentIdeal_iff (I : Ideal K A) :
    IsMaximalNilpotentIdeal K A I ↔
      NonAssocAlgebra.IsNilpotent K I ∧
        ∀ J : Ideal K A, NonAssocAlgebra.IsNilpotent K J → I ≤ J → J = I := by
  simp only [IsMaximalNilpotentIdeal]

/-- An algebra `A` has a unique maximal nilpotent ideal. -/
def HasUniqueMaximalNilpotentIdeal : Prop :=
  ∃! I : Ideal K A, IsMaximalNilpotentIdeal K A I

/-- Unfolding characterization of `HasUniqueMaximalNilpotentIdeal`. -/
theorem hasUniqueMaximalNilpotentIdeal_def :
    HasUniqueMaximalNilpotentIdeal K A =
      (∃! I : Ideal K A, IsMaximalNilpotentIdeal K A I) := by
  simp only [HasUniqueMaximalNilpotentIdeal]

@[simp, grind =] theorem hasUniqueMaximalNilpotentIdeal_iff :
    HasUniqueMaximalNilpotentIdeal K A ↔ ∃! I : Ideal K A, IsMaximalNilpotentIdeal K A I := by
  simp only [HasUniqueMaximalNilpotentIdeal]

/-- The nilradical of `A`, defined as the unique maximal nilpotent ideal when one exists (and `⊥`
otherwise). -/
noncomputable def nilradical : Ideal K A := by
  classical
  exact if h : HasUniqueMaximalNilpotentIdeal K A then h.choose else ⊥

variable {K A}

/-- When `A` has a unique maximal nilpotent ideal, `nilradical K A` is maximal nilpotent. -/
theorem isMaximalNilpotentIdeal_nilradical (h : HasUniqueMaximalNilpotentIdeal K A) :
    IsMaximalNilpotentIdeal K A (nilradical K A) := by
  rw [nilradical]
  split_ifs
  exact h.choose_spec.1

/-- Any maximal nilpotent ideal equals `nilradical K A` when the latter is unique. -/
theorem nilradical_eq_of_isMaximalNilpotentIdeal (h : HasUniqueMaximalNilpotentIdeal K A)
    {I : Ideal K A} (hI : IsMaximalNilpotentIdeal K A I) : nilradical K A = I := by
  rw [nilradical]
  split_ifs
  exact (h.choose_spec.2 I hI).symm

/-- In a finite-dimensional algebra, every nilpotent ideal is contained in a maximal nilpotent
ideal. -/
theorem exists_isMaximalNilpotentIdeal_le [FiniteDimensional K A] {I : Ideal K A}
    (hI : NonAssocAlgebra.IsNilpotent K I) :
    ∃ M : Ideal K A, I ≤ M ∧ IsMaximalNilpotentIdeal K A M := by
  suffices h : ∀ d : ℕ, ∀ I : Ideal K A,
      Module.finrank K A - Module.finrank K I.toSubmodule ≤ d →
      NonAssocAlgebra.IsNilpotent K I →
      ∃ M : Ideal K A, I ≤ M ∧ IsMaximalNilpotentIdeal K A M from
    h (Module.finrank K A - Module.finrank K I.toSubmodule) I le_rfl hI
  intro d
  induction d with
  | zero =>
    intro I hd hIn
    refine ⟨I, le_rfl, hIn, fun J _ hIJ ↦ ?_⟩
    have hle : I.toSubmodule ≤ J.toSubmodule := hIJ
    have hfinA : Module.finrank K J.toSubmodule ≤ Module.finrank K A :=
      Submodule.finrank_le J.toSubmodule
    have hfinI : Module.finrank K A ≤ Module.finrank K I.toSubmodule := by omega
    exact (Ideal.toSubmodule_injective
      (Submodule.eq_of_le_of_finrank_le hle (hfinA.trans hfinI))).symm
  | succ d ih =>
    intro I hd hIn
    by_cases hmax : ∀ J : Ideal K A, NonAssocAlgebra.IsNilpotent K J → I ≤ J → J = I
    · exact ⟨I, le_rfl, hIn, hmax⟩
    · push Not at hmax
      obtain ⟨J, hJn, hIJ, hne⟩ := hmax
      have hlt : I.toSubmodule < J.toSubmodule :=
        lt_of_le_of_ne hIJ fun hEq ↦ hne (Ideal.toSubmodule_injective hEq.symm)
      have hfin_lt : Module.finrank K I.toSubmodule < Module.finrank K J.toSubmodule :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hfin_le : Module.finrank K J.toSubmodule ≤ Module.finrank K A :=
        Submodule.finrank_le J.toSubmodule
      obtain ⟨M, hJM, hMmax⟩ := ih J (by omega) hJn
      exact ⟨M, hIJ.trans hJM, hMmax⟩

/-- In a finite-dimensional algebra with a unique maximal nilpotent ideal, every nilpotent ideal
is contained in `nilradical K A`. -/
theorem le_nilradical_of_isNilpotent [FiniteDimensional K A]
    (h : HasUniqueMaximalNilpotentIdeal K A) {I : Ideal K A}
    (hI : NonAssocAlgebra.IsNilpotent K I) : I ≤ nilradical K A := by
  obtain ⟨M, hIM, hM⟩ := exists_isMaximalNilpotentIdeal_le hI
  rwa [nilradical_eq_of_isMaximalNilpotentIdeal h hM]

private def topIdealEquiv : (⊤ : Ideal K A) ≃ₙₐ[K] A where
  toFun := fun x ↦ x.1
  invFun := fun x ↦ ⟨x, Ideal.mem_top x⟩
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl
  map_mul' := fun _ _ ↦ rfl
  map_add' := fun _ _ ↦ rfl
  map_smul' := fun _ _ ↦ rfl

/-- The top ideal `⊤` is nilpotent if and only if the ambient algebra `A` is nilpotent. -/
theorem isNilpotent_top_iff :
    NonAssocAlgebra.IsNilpotent K (⊤ : Ideal K A) ↔ NonAssocAlgebra.IsNilpotent K A :=
  isNilpotent_congr (topIdealEquiv (K := K) (A := A))

/-- If every product with a factor in `lowerPower K A 2` vanishes, then `A` is nilpotent of index
at most `3`. -/
theorem isNilpotent_of_lowerPower_two_mul_eq_zero
    (hleft : ∀ x ∈ lowerPower K A 2, ∀ y : A, x * y = 0)
    (hright : ∀ x : A, ∀ y ∈ lowerPower K A 2, x * y = 0) :
    NonAssocAlgebra.IsNilpotent K A := by
  refine ⟨3, by omega, ?_⟩
  rw [eq_bot_iff, lowerPower_eq_iSup K A (by omega)]
  refine iSup₂_le fun i hi ↦ ?_
  simp only [Finset.mem_Ico] at hi
  rw [mulSubmodule_le_iff]
  intro x hx y hy
  rw [Submodule.mem_bot]
  have hi_cases : i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl
  · exact hright x y hy
  · exact hleft x hx y

/-- Every nilpotent algebra has a unique maximal nilpotent ideal (namely `⊤`). -/
theorem hasUniqueMaximalNilpotentIdeal_of_isNilpotent (h : NonAssocAlgebra.IsNilpotent K A) :
    HasUniqueMaximalNilpotentIdeal K A := by
  have htop : NonAssocAlgebra.IsNilpotent K (⊤ : Ideal K A) := isNilpotent_top_iff.mpr h
  refine ⟨⊤, ⟨htop, fun J _ hle ↦ top_unique hle⟩, fun I hI ↦ ?_⟩
  exact (hI.2 ⊤ htop le_top).symm

/-- For a nilpotent algebra, `nilradical K A = ⊤`. -/
theorem nilradical_eq_top_of_isNilpotent (h : NonAssocAlgebra.IsNilpotent K A) :
    nilradical K A = ⊤ := by
  have hu := hasUniqueMaximalNilpotentIdeal_of_isNilpotent h
  exact nilradical_eq_of_isMaximalNilpotentIdeal hu
    ⟨isNilpotent_top_iff.mpr h, fun J _ hle ↦ top_unique hle⟩

private def idealMapEquiv {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (I : Ideal K A) :
    I ≃ₙₐ[K] (I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) where
  toFun := fun x ↦ ⟨e x.1, Ideal.mem_mapOfSurjective.mpr ⟨x.1, x.2, rfl⟩⟩
  invFun := fun y ↦
    ⟨e.symm y.1, by
      rcases Ideal.mem_mapOfSurjective.mp y.2 with ⟨x, hx, hxy⟩
      have hx' : e.symm y.1 = x := by
        rw [← hxy]; exact e.symm_apply_apply x
      rwa [hx']⟩
  left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
  right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
  map_mul' := fun x y ↦ Subtype.ext (e.map_mul x.1 y.1)
  map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
  map_smul' := fun r x ↦ Subtype.ext (map_smul e r x.1)

private theorem ideal_map_symm_map {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (J : Ideal K B) :
    (J.mapOfSurjective (f := e.symm.toNonUnitalAlgHom) e.symm.surjective).mapOfSurjective
      (f := e.toNonUnitalAlgHom) e.surjective = J := by
  ext y
  constructor
  · intro hy
    rcases Ideal.mem_mapOfSurjective.mp hy with ⟨_, hx, rfl⟩
    rcases Ideal.mem_mapOfSurjective.mp hx with ⟨b, hb, rfl⟩
    simpa using hb
  · intro hy
    exact Ideal.mem_mapOfSurjective.mpr
      ⟨e.symm y, Ideal.mem_mapOfSurjective.mpr ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

private theorem ideal_map_le_iff {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (I₁ I₂ : Ideal K A) :
    I₁.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective ≤
      I₂.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective ↔ I₁ ≤ I₂ := by
  constructor
  · intro h x hx
    have hmem : e x ∈ I₂.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective :=
      h (Ideal.mem_mapOfSurjective.mpr ⟨x, hx, rfl⟩)
    rcases Ideal.mem_mapOfSurjective.mp hmem with ⟨y, hy, hyx⟩
    exact (e.injective hyx) ▸ hy
  · intro h y hy
    rcases Ideal.mem_mapOfSurjective.mp hy with ⟨x, hx, rfl⟩
    exact Ideal.mem_mapOfSurjective.mpr ⟨x, h hx, rfl⟩

private theorem isMaximalNilpotentIdeal_map_iff {B : Type*} [NonUnitalNonAssocRing B]
    [Module K B] (e : A ≃ₙₐ[K] B) (I : Ideal K A) :
    IsMaximalNilpotentIdeal K B (I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) ↔
      IsMaximalNilpotentIdeal K A I := by
  have hnil : NonAssocAlgebra.IsNilpotent K
      (I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) ↔
      NonAssocAlgebra.IsNilpotent K I :=
    (isNilpotent_congr (idealMapEquiv e I)).symm
  constructor
  · rintro ⟨hIn, hmax⟩
    refine ⟨hnil.mp hIn, fun J hJn hIJ ↦ ?_⟩
    have hJmap : NonAssocAlgebra.IsNilpotent K
        (J.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) :=
      (isNilpotent_congr (idealMapEquiv e J)).mp hJn
    have hEq := hmax _ hJmap ((ideal_map_le_iff e I J).mpr hIJ)
    have hle : J ≤ I := (ideal_map_le_iff e J I).mp hEq.le
    exact le_antisymm hle hIJ
  · rintro ⟨hIn, hmax⟩
    refine ⟨hnil.mpr hIn, fun J hJn hIJ ↦ ?_⟩
    let I' := J.mapOfSurjective (f := e.symm.toNonUnitalAlgHom) e.symm.surjective
    have hI'map : I'.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective = J :=
      ideal_map_symm_map e J
    have hI'n : NonAssocAlgebra.IsNilpotent K I' :=
      (isNilpotent_congr (idealMapEquiv e.symm J)).mp hJn
    have hII' : I ≤ I' := (ideal_map_le_iff e I I').mp (hI'map.symm ▸ hIJ)
    have hEq := hmax I' hI'n hII'
    rw [← hI'map, hEq]

/-- Having a unique maximal nilpotent ideal is invariant under non-unital algebra isomorphism. -/
theorem hasUniqueMaximalNilpotentIdeal_congr {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) :
    HasUniqueMaximalNilpotentIdeal K A ↔ HasUniqueMaximalNilpotentIdeal K B := by
  constructor
  · rintro ⟨I, hI, huniq⟩
    refine ⟨I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective,
      (isMaximalNilpotentIdeal_map_iff e I).mpr hI, fun J hJ ↦ ?_⟩
    let I' := J.mapOfSurjective (f := e.symm.toNonUnitalAlgHom) e.symm.surjective
    have hI'map : I'.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective = J :=
      ideal_map_symm_map e J
    have hI' : IsMaximalNilpotentIdeal K A I' :=
      (isMaximalNilpotentIdeal_map_iff e I').mp (hI'map.symm ▸ hJ)
    rw [← hI'map, huniq I' hI']
  · rintro ⟨J, hJ, huniq⟩
    let I := J.mapOfSurjective (f := e.symm.toNonUnitalAlgHom) e.symm.surjective
    have hImap : I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective = J :=
      ideal_map_symm_map e J
    refine ⟨I, (isMaximalNilpotentIdeal_map_iff e I).mp (hImap.symm ▸ hJ), fun I' hI' ↦ ?_⟩
    have hEq : I'.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective =
        I.mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective := by
      rw [hImap]
      exact huniq _ ((isMaximalNilpotentIdeal_map_iff e I').mpr hI')
    exact le_antisymm ((ideal_map_le_iff e I' I).mp hEq.le) ((ideal_map_le_iff e I I').mp hEq.ge)

/-- The nilradical transports functorially along non-unital algebra isomorphisms. -/
theorem nilradical_map {B : Type*} [NonUnitalNonAssocRing B] [Module K B]
    (e : A ≃ₙₐ[K] B) (h : HasUniqueMaximalNilpotentIdeal K A) :
    (nilradical K A).mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective =
      nilradical K B := by
  have hB : HasUniqueMaximalNilpotentIdeal K B := (hasUniqueMaximalNilpotentIdeal_congr e).mp h
  have hmax : IsMaximalNilpotentIdeal K B
      ((nilradical K A).mapOfSurjective (f := e.toNonUnitalAlgHom) e.surjective) :=
    (isMaximalNilpotentIdeal_map_iff e (nilradical K A)).mpr (isMaximalNilpotentIdeal_nilradical h)
  exact (nilradical_eq_of_isMaximalNilpotentIdeal hB hmax).symm

end MaximalNilpotentIdeals

/-! ### 2. Example with two distinct maximal nilpotent ideals (`ex:1`) -/

section Example1

/-- Structure matrix for the 4-dimensional evolution algebra with `e_1^2 = -e_2^2 = e_3 + e_4` and
`e_3^2 = -e_4^2 = e_1 + e_2` (0-indexed). -/
def ex1Matrix (K : Type*) [Ring K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of ![![0, 0, 1, 1], ![0, 0, -1, -1], ![1, 1, 0, 0], ![-1, -1, 0, 0]]

/-- Unfolding characterization of `ex1Matrix`. -/
theorem ex1Matrix_def (K : Type*) [Ring K] :
    ex1Matrix K =
      Matrix.of ![![0, 0, 1, 1], ![0, 0, -1, -1], ![1, 1, 0, 0], ![-1, -1, 0, 0]] := by
  rw [ex1Matrix]

@[simp, grind =] theorem ex1Matrix_apply (K : Type*) [Ring K] (i j : Fin 4) :
    ex1Matrix K i j = ![![0, 0, 1, 1], ![0, 0, -1, -1], ![1, 1, 0, 0], ![-1, -1, 0, 0]] i j := by
  simp only [ex1Matrix, Matrix.of_apply]

private theorem ex1_mul_apply {K : Type*} [Field K] (x y : OfMatrix (ex1Matrix K)) :
    (x * y) 0 = x 2 * y 2 - x 3 * y 3 ∧
    (x * y) 1 = x 2 * y 2 - x 3 * y 3 ∧
    (x * y) 2 = x 0 * y 0 - x 1 * y 1 ∧
    (x * y) 3 = x 0 * y 0 - x 1 * y 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (change ∑ i : Fin 4, ex1Matrix K i _ * (x i * y i) = _;
     simp [Fin.sum_univ_four, ex1Matrix_apply]; ring)

/-- First maximal nilpotent ideal `span {e_0, e_1, e_2 + e_3} = {x | x 2 = x 3}`. -/
def ex1Ideal1 (K : Type*) [Field K] : Ideal K (OfMatrix (ex1Matrix K)) :=
  Ideal.ofMulMem
    { carrier := {x : OfMatrix (ex1Matrix K) | x 2 = x 3}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b : OfMatrix (ex1Matrix K)) 2 = (a + b : OfMatrix (ex1Matrix K)) 3
        simp only [ofMatrix_add_apply]; rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun r x hx ↦ by
        change (r • x : OfMatrix (ex1Matrix K)) 2 = (r • x : OfMatrix (ex1Matrix K)) 3
        simp only [ofMatrix_smul_apply]; rw [hx] }
    (fun a x _ ↦ by
      have h := ex1_mul_apply a x
      change (a * x) 2 = (a * x) 3
      rw [h.2.2.1, h.2.2.2])
    (fun x _ a ↦ by
      have h := ex1_mul_apply x a
      change (x * a) 2 = (x * a) 3
      rw [h.2.2.1, h.2.2.2])

/-- Second maximal nilpotent ideal `span {e_2, e_3, e_0 + e_1} = {x | x 0 = x 1}`. -/
def ex1Ideal2 (K : Type*) [Field K] : Ideal K (OfMatrix (ex1Matrix K)) :=
  Ideal.ofMulMem
    { carrier := {x : OfMatrix (ex1Matrix K) | x 0 = x 1}
      add_mem' := fun {a b} ha hb ↦ by
        change (a + b : OfMatrix (ex1Matrix K)) 0 = (a + b : OfMatrix (ex1Matrix K)) 1
        simp only [ofMatrix_add_apply]; rw [ha, hb]
      zero_mem' := rfl
      smul_mem' := fun r x hx ↦ by
        change (r • x : OfMatrix (ex1Matrix K)) 0 = (r • x : OfMatrix (ex1Matrix K)) 1
        simp only [ofMatrix_smul_apply]; rw [hx] }
    (fun a x _ ↦ by
      have h := ex1_mul_apply a x
      change (a * x) 0 = (a * x) 1
      rw [h.1, h.2.1])
    (fun x _ a ↦ by
      have h := ex1_mul_apply x a
      change (x * a) 0 = (x * a) 1
      rw [h.1, h.2.1])

@[simp, grind =] theorem mem_ex1Ideal1_iff {K : Type*} [Field K]
    (x : OfMatrix (ex1Matrix K)) : x ∈ ex1Ideal1 K ↔ x 2 = x 3 := by
  rw [ex1Ideal1]
  rfl

@[simp, grind =] theorem mem_ex1Ideal2_iff {K : Type*} [Field K]
    (x : OfMatrix (ex1Matrix K)) : x ∈ ex1Ideal2 K ↔ x 0 = x 1 := by
  rw [ex1Ideal2]
  rfl

/-- `ex1Ideal1 K` is spanned by `{e_0, e_1, e_2 + e_3}`. -/
theorem toSubmodule_ex1Ideal1_eq_span (K : Type*) [Field K] :
    (ex1Ideal1 K).toSubmodule =
      Submodule.span K ({stdBasis (ex1Matrix K) 0, stdBasis (ex1Matrix K) 1,
        stdBasis (ex1Matrix K) 2 + stdBasis (ex1Matrix K) 3} : Set _) := by
  let b := stdBasis (ex1Matrix K)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have hx' : x 2 = x 3 := (mem_ex1Ideal1_iff x).mp hx
    have hdecomp : x = x 0 • b 0 + x 1 • b 1 + x 2 • (b 2 + b 3) := by
      funext i
      fin_cases i <;> simp [b, stdBasis_apply, ofMatrix_add_apply, ofMatrix_smul_apply, hx']
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b])))
  · intro x hx
    rcases hx with rfl | rfl | rfl <;>
      simp [mem_ex1Ideal1_iff, stdBasis_apply, ofMatrix_add_apply]

/-- `ex1Ideal2 K` is spanned by `{e_2, e_3, e_0 + e_1}`. -/
theorem toSubmodule_ex1Ideal2_eq_span (K : Type*) [Field K] :
    (ex1Ideal2 K).toSubmodule =
      Submodule.span K ({stdBasis (ex1Matrix K) 2, stdBasis (ex1Matrix K) 3,
        stdBasis (ex1Matrix K) 0 + stdBasis (ex1Matrix K) 1} : Set _) := by
  let b := stdBasis (ex1Matrix K)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro x hx
    have hx' : x 0 = x 1 := (mem_ex1Ideal2_iff x).mp hx
    have hdecomp : x = x 2 • b 2 + x 3 • b 3 + x 0 • (b 0 + b 1) := by
      funext i
      fin_cases i <;> simp [b, stdBasis_apply, ofMatrix_add_apply, ofMatrix_smul_apply, hx']
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b]))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [b])))
  · intro x hx
    rcases hx with rfl | rfl | rfl <;>
      simp [mem_ex1Ideal2_iff, stdBasis_apply, ofMatrix_add_apply]

private theorem ex1_not_isNilpotent (K : Type*) [Field K] :
    ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix (ex1Matrix K)) := by
  let b := stdBasis (ex1Matrix K)
  let u : OfMatrix (ex1Matrix K) := b 0 + b 1
  let v : OfMatrix (ex1Matrix K) := b 2 + b 3
  have huv : u * b 0 = v := by
    funext i
    have h := ex1_mul_apply u (b 0)
    fin_cases i
    · change (u * b 0) 0 = v 0; rw [h.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (u * b 0) 1 = v 1; rw [h.2.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (u * b 0) 2 = v 2; rw [h.2.2.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (u * b 0) 3 = v 3; rw [h.2.2.2]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
  have hvu : v * b 2 = u := by
    funext i
    have h := ex1_mul_apply v (b 2)
    fin_cases i
    · change (v * b 2) 0 = u 0; rw [h.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (v * b 2) 1 = u 1; rw [h.2.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (v * b 2) 2 = u 2; rw [h.2.2.1]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
    · change (v * b 2) 3 = u 3; rw [h.2.2.2]; simp [u, v, b, stdBasis_apply, ofMatrix_add_apply]
  have hrp : ∀ r ≥ 1,
      u ∈ rightPower K (OfMatrix (ex1Matrix K)) r ∧
        v ∈ rightPower K (OfMatrix (ex1Matrix K)) r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      rcases r with _ | r
      · rw [rightPower_one]; exact ⟨Submodule.mem_top, Submodule.mem_top⟩
      · obtain ⟨hu, hv⟩ := ih (by omega)
        rw [rightPower_succ K (OfMatrix (ex1Matrix K)) (by omega)]
        exact ⟨hvu ▸ mul_mem_mulSubmodule hv Submodule.mem_top,
          huv ▸ mul_mem_mulSubmodule hu Submodule.mem_top⟩
  intro hnil
  obtain ⟨m, hm1, hm⟩ := hnil.isRightNilpotent
  have hu0 : u = 0 := (Submodule.mem_bot K).mp (hm ▸ (hrp m hm1).1)
  have h0 : u 0 = 0 := by rw [hu0]; rfl
  simp [u, b, stdBasis_apply, ofMatrix_add_apply] at h0

private theorem ex1_isNilpotent_of_coords {K : Type*} [Field K]
    (I : Ideal K (OfMatrix (ex1Matrix K))) (p q : Fin 4)
    (hsq_mul : ∀ a b : I, (a.1 * b.1) p = 0 ∧ (a.1 * b.1) q = 0)
    (hmul : ∀ u v : I, u.1 p = 0 → u.1 q = 0 → u * v = 0) :
    NonAssocAlgebra.IsNilpotent K I := by
  let S : Submodule K I :=
    { carrier := {w : I | w.1 p = 0 ∧ w.1 q = 0}
      add_mem' := fun {a b} ha hb ↦
        ⟨by change (a.1 + b.1) p = 0; simp [ofMatrix_add_apply, ha.1, hb.1],
         by change (a.1 + b.1) q = 0; simp [ofMatrix_add_apply, ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r w hw ↦
        ⟨by change (r • w.1) p = 0; simp [ofMatrix_smul_apply, hw.1],
         by change (r • w.1) q = 0; simp [ofMatrix_smul_apply, hw.2]⟩ }
  have hsq : lowerPower K I 2 ≤ S := by
    rw [lowerPower_two, squareSubmodule_def, mulSubmodule_le_iff]
    exact fun a _ b _ ↦ hsq_mul a b
  have hcomm : ∀ u v : I, u * v = v * u := fun u v ↦
    Subtype.ext ((isNaturalBasis_stdBasis (ex1Matrix K)).comm u.1 v.1)
  exact isNilpotent_of_lowerPower_two_mul_eq_zero
    (fun x hx y ↦ hmul x y (hsq hx).1 (hsq hx).2)
    (fun x y hy ↦ by rw [hcomm]; exact hmul y x (hsq hy).1 (hsq hy).2)

private theorem ex1_isNilpotent_ideal1 (K : Type*) [Field K] :
    NonAssocAlgebra.IsNilpotent K (ex1Ideal1 K) := by
  refine ex1_isNilpotent_of_coords (ex1Ideal1 K) 0 1 (fun a b ↦ ?_) (fun u v hu0 hu1 ↦ ?_)
  · have ha : a.1 2 = a.1 3 := (mem_ex1Ideal1_iff a.1).mp a.2
    have hb : b.1 2 = b.1 3 := (mem_ex1Ideal1_iff b.1).mp b.2
    have hm := ex1_mul_apply a.1 b.1
    exact ⟨by rw [hm.1, ha, hb, sub_self], by rw [hm.2.1, ha, hb, sub_self]⟩
  · apply Subtype.ext
    funext r
    have hu : u.1 2 = u.1 3 := (mem_ex1Ideal1_iff u.1).mp u.2
    have hv : v.1 2 = v.1 3 := (mem_ex1Ideal1_iff v.1).mp v.2
    have hm := ex1_mul_apply u.1 v.1
    fin_cases r <;> dsimp only
    · change (u.1 * v.1) 0 = 0; rw [hm.1, hu, hv, sub_self]
    · change (u.1 * v.1) 1 = 0; rw [hm.2.1, hu, hv, sub_self]
    · change (u.1 * v.1) 2 = 0; rw [hm.2.2.1, hu0, hu1]; ring
    · change (u.1 * v.1) 3 = 0; rw [hm.2.2.2, hu0, hu1]; ring

private theorem ex1_isNilpotent_ideal2 (K : Type*) [Field K] :
    NonAssocAlgebra.IsNilpotent K (ex1Ideal2 K) := by
  refine ex1_isNilpotent_of_coords (ex1Ideal2 K) 2 3 (fun a b ↦ ?_) (fun u v hu2 hu3 ↦ ?_)
  · have ha : a.1 0 = a.1 1 := (mem_ex1Ideal2_iff a.1).mp a.2
    have hb : b.1 0 = b.1 1 := (mem_ex1Ideal2_iff b.1).mp b.2
    have hm := ex1_mul_apply a.1 b.1
    exact ⟨by rw [hm.2.2.1, ha, hb, sub_self], by rw [hm.2.2.2, ha, hb, sub_self]⟩
  · apply Subtype.ext
    funext r
    have hu : u.1 0 = u.1 1 := (mem_ex1Ideal2_iff u.1).mp u.2
    have hv : v.1 0 = v.1 1 := (mem_ex1Ideal2_iff v.1).mp v.2
    have hm := ex1_mul_apply u.1 v.1
    fin_cases r <;> dsimp only
    · change (u.1 * v.1) 0 = 0; rw [hm.1, hu2, hu3]; ring
    · change (u.1 * v.1) 1 = 0; rw [hm.2.1, hu2, hu3]; ring
    · change (u.1 * v.1) 2 = 0; rw [hm.2.2.1, hu, hv, sub_self]
    · change (u.1 * v.1) 3 = 0; rw [hm.2.2.2, hu, hv, sub_self]

private theorem ex1_isMaximal_of_eq_coords {K : Type*} [Field K]
    (I : Ideal K (OfMatrix (ex1Matrix K))) (p q : Fin 4)
    (hmem : ∀ x : OfMatrix (ex1Matrix K), x ∈ I ↔ x p = x q)
    (hIn : NonAssocAlgebra.IsNilpotent K I) :
    IsMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) I := by
  refine ⟨hIn, fun J hJn hle ↦ ?_⟩
  by_contra hne
  have hex : ∃ y ∈ J, y ∉ I := by
    by_contra hall
    push Not at hall
    exact hne (le_antisymm (fun y hy ↦ hall y hy) hle)
  obtain ⟨y, hyJ, hyI⟩ := hex
  rw [hmem] at hyI
  have hdiff : y p - y q ≠ 0 := sub_ne_zero.mpr hyI
  have hJtop : J = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let c : K := (x p - x q) / (y p - y q)
    have hsub : x - c • y ∈ I := by
      rw [hmem]
      simp only [ofMatrix_sub_apply, ofMatrix_smul_apply, c]
      field_simp [hdiff]
      ring
    have hadd : x = (x - c • y) + c • y := by abel
    rw [hadd]
    exact J.add_mem (hle hsub) (J.smul_mem c hyJ)
  exact ex1_not_isNilpotent K (isNilpotent_top_iff.mp (hJtop ▸ hJn))

/-- Over any field `K`, `ex1Ideal1 K` and `ex1Ideal2 K` are two distinct maximal nilpotent ideals
of `OfMatrix (ex1Matrix K)` whose sum is `⊤`, while `OfMatrix (ex1Matrix K)` is not nilpotent. -/
theorem ex1_two_maximal_nilpotent_ideals (K : Type*) [Field K] :
    IsMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) (ex1Ideal1 K) ∧
    IsMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) (ex1Ideal2 K) ∧
    ex1Ideal1 K ≠ ex1Ideal2 K ∧
    ex1Ideal1 K ⊔ ex1Ideal2 K = ⊤ ∧
    ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix (ex1Matrix K)) := by
  have hnot : ¬ NonAssocAlgebra.IsNilpotent K (OfMatrix (ex1Matrix K)) := ex1_not_isNilpotent K
  have hmax1 : IsMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) (ex1Ideal1 K) :=
    ex1_isMaximal_of_eq_coords (ex1Ideal1 K) 2 3 mem_ex1Ideal1_iff (ex1_isNilpotent_ideal1 K)
  have hmax2 : IsMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) (ex1Ideal2 K) :=
    ex1_isMaximal_of_eq_coords (ex1Ideal2 K) 0 1 mem_ex1Ideal2_iff (ex1_isNilpotent_ideal2 K)
  have hne : ex1Ideal1 K ≠ ex1Ideal2 K := by
    intro heq
    have h0 : stdBasis (ex1Matrix K) 0 ∈ ex1Ideal1 K := by
      rw [mem_ex1Ideal1_iff]; simp [stdBasis_apply]
    rw [heq, mem_ex1Ideal2_iff] at h0
    simp [stdBasis_apply] at h0
  have hsup : ex1Ideal1 K ⊔ ex1Ideal2 K = ⊤ := by
    rw [eq_top_iff]
    intro x _
    let b := stdBasis (ex1Matrix K)
    let x₁ : OfMatrix (ex1Matrix K) := x 0 • b 0 + x 1 • b 1
    let x₂ : OfMatrix (ex1Matrix K) := x 2 • b 2 + x 3 • b 3
    have hx1 : x₁ ∈ ex1Ideal1 K := by
      rw [mem_ex1Ideal1_iff]
      simp [x₁, b, stdBasis_apply, ofMatrix_add_apply, ofMatrix_smul_apply]
    have hx2 : x₂ ∈ ex1Ideal2 K := by
      rw [mem_ex1Ideal2_iff]
      simp [x₂, b, stdBasis_apply, ofMatrix_add_apply, ofMatrix_smul_apply]
    have hdecomp : x = x₁ + x₂ := by
      funext i
      fin_cases i <;> simp [x₁, x₂, b, stdBasis_apply, ofMatrix_add_apply, ofMatrix_smul_apply]
    rw [hdecomp]
    have h1 : ex1Ideal1 K ≤ ex1Ideal1 K ⊔ ex1Ideal2 K := le_sup_left
    have h2 : ex1Ideal2 K ≤ ex1Ideal1 K ⊔ ex1Ideal2 K := le_sup_right
    exact (ex1Ideal1 K ⊔ ex1Ideal2 K).add_mem (h1 hx1) (h2 hx2)
  exact ⟨hmax1, hmax2, hne, hsup, hnot⟩

/-- `OfMatrix (ex1Matrix K)` does not have a unique maximal nilpotent ideal. -/
theorem ex1_not_hasUniqueMaximalNilpotentIdeal (K : Type*) [Field K] :
    ¬ HasUniqueMaximalNilpotentIdeal K (OfMatrix (ex1Matrix K)) := by
  intro h
  obtain ⟨h1, h2, hne, _, _⟩ := ex1_two_maximal_nilpotent_ideals K
  exact hne ((nilradical_eq_of_isMaximalNilpotentIdeal h h1).symm.trans
    (nilradical_eq_of_isMaximalNilpotentIdeal h h2))

end Example1

end Papers.arxiv_2507_01935
