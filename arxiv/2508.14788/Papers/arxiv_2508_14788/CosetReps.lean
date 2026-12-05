module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan McDowell, "An explicit construction
   of the Weyl module as a quotient of symmetric tensors by dual Garnir relations",
   arXiv:2508.14788v1, https://arxiv.org/abs/2508.14788v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Coset Representative Decompositions

This module formalizes coset and double-coset transversal decompositions inside an arbitrary
subgroup of a group, together with the corresponding finite-sum reindexing identities, under
standard Lean axioms.

## Main declarations

- `IsRightTransversalIn`, `IsDoubleTransversalIn`, `IsLeftTransversalIn`: predicates for sets
  of right, double, and left coset representatives inside a subgroup `H`.
- `conjSubgroup`: the conjugate subgroup `g⁻¹ I g` (denoted `I^g` in the source).
- `isRightTransversalIn_doubleCoset`, `sum_rightTransversal_eq_doubleCoset`: double-coset
  expansion of right coset transversals and sums.
- `isRightTransversalIn_mul_of_le`, `sum_rightTransversal_eq_mul_of_le`,
  `IsRightTransversalIn.card_eq_relIndex`, `sum_rightTransversal_eq_relIndex_smul`:
  tower factorization of right coset transversals and relative-index scaling.
- `isRightTransversalIn_commuting_prod`, `split_of_isRightTransversalIn_commuting_prod`,
  `sum_rightTransversal_eq_commuting_prod`, `cosetRep_commuting_prod_counterexample`:
  factorization of right coset transversals for commuting disjoint subgroups, necessity of the
  splitting condition, and a concrete counterexample without it.
- `sum_leftTransversal_eq_of_right_inv`, `sum_subgroup_eq_sum_leftTransversal`: left-coset
  sum invariance and subgroup-sum decomposition.

## Source correspondence

- Lemma 5.1 (`lemma:coset_rep_expressions`, `dual_Garnir_relations-arXiv.tex:1202-1252`):
  - Part (i) (`eq:double_coset_expansion`): `isRightTransversalIn_doubleCoset`,
    `sum_rightTransversal_eq_doubleCoset`.
  - Part (ii) (`eq:intermediate_row_perms`): `isRightTransversalIn_mul_of_le`,
    `sum_rightTransversal_eq_mul_of_le`, `sum_rightTransversal_eq_relIndex_smul`.
  - Part (iii) (`eq:expand_product_of_commuting_subgroups`, repaired):
    `isRightTransversalIn_commuting_prod`, `sum_rightTransversal_eq_commuting_prod`.

## Formalization notes

In `lemma:coset_rep_expressions` part (iii) (`dual_Garnir_relations-arXiv.tex:1230-1246`), the
equality `(L ∩ (I × J)) \ (I × J) = ((L ∩ I) \ I)((L ∩ J) \ J)` is stated assuming only that
`I` and `J` commute elementwise and are disjoint. Without the additional splitting condition
`∀ x ∈ I, ∀ y ∈ J, x * y ∈ L → x ∈ L ∧ y ∈ L` (equivalently `L ∩ (I · J) = (L ∩ I) · (L ∩ J)`),
the statement fails for diagonal subgroups such as `I = ⟨(0 1)⟩`, `J = ⟨(2 3)⟩`,
`L = ⟨(0 1)(2 3)⟩` in `Equiv.Perm (Fin 4)` (`cosetRep_commuting_prod_counterexample`), where the
left-hand side has cardinality `2` and the right-hand side has cardinality `4`. This splitting
condition is both necessary and sufficient (`split_of_isRightTransversalIn_commuting_prod`,
`isRightTransversalIn_commuting_prod`), and it holds in the paper's application in
`prop:row_Garnir_relations_evaluate_to_zero` because the two commuting subgroups act on disjoint
sets of boxes.
-/

public section

namespace Papers.arxiv_2508_14788

variable {Γ : Type*} [Group Γ]

/-! ### Transversal predicates and conjugate subgroups -/

/-- `T` is a set of right coset representatives for `I` in `H`: `T ⊆ H` and every `h ∈ H`
determines a unique `t ∈ T` with `h * t⁻¹ ∈ I` (equivalently `I * h = I * t`). -/
def IsRightTransversalIn (I H : Subgroup Γ) (T : Set Γ) : Prop :=
  T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, h * t⁻¹ ∈ I

/-- Unfolding characterization of `IsRightTransversalIn`. -/
theorem isRightTransversalIn_def (I H : Subgroup Γ) (T : Set Γ) :
    IsRightTransversalIn I H T ↔ T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, h * t⁻¹ ∈ I :=
  Iff.rfl

/-- Elements of a right transversal inside `H` lie in `H`. -/
theorem IsRightTransversalIn.subset {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsRightTransversalIn I H T) : T ⊆ (H : Set Γ) :=
  hT.1

/-- Every element of `H` has a unique right coset representative in `T`. -/
theorem IsRightTransversalIn.existsUnique {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsRightTransversalIn I H T) {h : Γ} (hh : h ∈ H) :
    ∃! t ∈ T, h * t⁻¹ ∈ I :=
  hT.2 h hh

/-- Two elements of a right transversal representing the same right coset are equal. -/
theorem IsRightTransversalIn.eq_of_mul_inv_mem {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsRightTransversalIn I H T) {t₁ t₂ : Γ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hmem : t₁ * t₂⁻¹ ∈ I) : t₁ = t₂ :=
  (hT.2 t₁ (hT.1 ht₁)).unique ⟨ht₁, by simp⟩ ⟨ht₂, hmem⟩

/-- Every pair of subgroups `I, H` admits a set of right coset representatives for `I` in `H`. -/
theorem exists_isRightTransversalIn (I H : Subgroup Γ) :
    ∃ T : Set Γ, IsRightTransversalIn I H T := by
  let r : Setoid H :=
    { r := fun a b ↦ (a : Γ) * (b : Γ)⁻¹ ∈ I
      iseqv :=
        { refl := fun a ↦ by simp
          symm := fun hab ↦ by simpa using I.inv_mem hab
          trans := fun hab hbc ↦ by
            have h := I.mul_mem hab hbc
            simpa [mul_assoc] using h } }
  refine ⟨Set.range (fun q : Quotient r ↦ (q.out : Γ)), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro h hh
    let q : Quotient r := Quotient.mk r ⟨h, hh⟩
    refine ⟨(q.out : Γ), ⟨⟨q, rfl⟩, ?_⟩, ?_⟩
    · have hrel : r.r q.out ⟨h, hh⟩ := Quotient.exact (Quotient.out_eq q)
      simpa using I.inv_mem hrel
    · rintro t ⟨⟨q', rfl⟩, hmem⟩
      have hqq : q = q' := by
        calc
          q = Quotient.mk r q'.out := Quotient.sound hmem
          _ = q' := Quotient.out_eq q'
      rw [hqq]

/-- In a finite group, right coset representatives can be chosen as a `Finset`. -/
theorem isRightTransversalIn_finset [Finite Γ] (I H : Subgroup Γ) :
    ∃ T : Finset Γ, IsRightTransversalIn I H (T : Set Γ) := by
  classical
  obtain ⟨T, hT⟩ := exists_isRightTransversalIn I H
  exact ⟨T.toFinite.toFinset, by simpa using hT⟩

/-- Intersecting the left subgroup with `H` does not change right transversals inside `H`. -/
theorem isRightTransversalIn_inf_right_iff (I H : Subgroup Γ) (T : Set Γ) :
    IsRightTransversalIn (I ⊓ H) H T ↔ IsRightTransversalIn I H T := by
  constructor <;> rintro ⟨hsub, huniq⟩ <;> refine ⟨hsub, fun h hh ↦ ?_⟩
  · obtain ⟨t, ⟨ht, hmem⟩, hu⟩ := huniq h hh
    exact ⟨t, ⟨ht, hmem.1⟩, fun t' ⟨ht', hm'⟩ ↦
      hu t' ⟨ht', hm', H.mul_mem hh (H.inv_mem (hsub ht'))⟩⟩
  · obtain ⟨t, ⟨ht, hmem⟩, hu⟩ := huniq h hh
    exact ⟨t, ⟨ht, hmem, H.mul_mem hh (H.inv_mem (hsub ht))⟩,
      fun t' ⟨ht', hm'⟩ ↦ hu t' ⟨ht', hm'.1⟩⟩

/-- `T` is a set of `(I, J)`-double coset representatives in `H`: `T ⊆ H` and every `h ∈ H`
can be written as `i * t * j` (`i ∈ I`, `j ∈ J`) for a unique `t ∈ T`. -/
def IsDoubleTransversalIn (I J H : Subgroup Γ) (T : Set Γ) : Prop :=
  T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, ∃ i ∈ I, ∃ j ∈ J, h = i * t * j

/-- Unfolding characterization of `IsDoubleTransversalIn`. -/
theorem isDoubleTransversalIn_def (I J H : Subgroup Γ) (T : Set Γ) :
    IsDoubleTransversalIn I J H T ↔
      T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, ∃ i ∈ I, ∃ j ∈ J, h = i * t * j :=
  Iff.rfl

/-- Elements of a double coset transversal inside `H` lie in `H`. -/
theorem IsDoubleTransversalIn.subset {I J H : Subgroup Γ} {T : Set Γ}
    (hT : IsDoubleTransversalIn I J H T) : T ⊆ (H : Set Γ) :=
  hT.1

/-- Every element of `H` has a unique `(I, J)`-double coset representative in `T`. -/
theorem IsDoubleTransversalIn.existsUnique {I J H : Subgroup Γ} {T : Set Γ}
    (hT : IsDoubleTransversalIn I J H T) {h : Γ} (hh : h ∈ H) :
    ∃! t ∈ T, ∃ i ∈ I, ∃ j ∈ J, h = i * t * j :=
  hT.2 h hh

/-- Every triple of subgroups `I, J, H` admits a set of `(I, J)`-double coset representatives
inside `H`. -/
theorem exists_isDoubleTransversalIn (I J H : Subgroup Γ) :
    ∃ T : Set Γ, IsDoubleTransversalIn I J H T := by
  let r : Setoid H :=
    { r := fun a b ↦ ∃ i ∈ I, ∃ j ∈ J, (a : Γ) = i * (b : Γ) * j
      iseqv :=
        { refl := fun a ↦ ⟨1, I.one_mem, 1, J.one_mem, by simp⟩
          symm := by
            rintro a b ⟨i, hi, j, hj, hab⟩
            exact ⟨i⁻¹, I.inv_mem hi, j⁻¹, J.inv_mem hj, by rw [hab]; group⟩
          trans := by
            rintro a b c ⟨i₁, hi₁, j₁, hj₁, hab⟩ ⟨i₂, hi₂, j₂, hj₂, hbc⟩
            exact ⟨i₁ * i₂, I.mul_mem hi₁ hi₂, j₂ * j₁, J.mul_mem hj₂ hj₁,
              by rw [hab, hbc]; group⟩ } }
  refine ⟨Set.range (fun q : Quotient r ↦ (q.out : Γ)), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro h hh
    let q : Quotient r := Quotient.mk r ⟨h, hh⟩
    refine ⟨(q.out : Γ), ⟨⟨q, rfl⟩, ?_⟩, ?_⟩
    · exact r.symm (Quotient.exact (Quotient.out_eq q))
    · rintro t ⟨⟨q', rfl⟩, hrel⟩
      have hqq : q = q' := by
        calc
          q = Quotient.mk r q'.out := Quotient.sound hrel
          _ = q' := Quotient.out_eq q'
      rw [hqq]

/-- In a finite group, double coset representatives can be chosen as a `Finset`. -/
theorem isDoubleTransversalIn_finset [Finite Γ] (I J H : Subgroup Γ) :
    ∃ T : Finset Γ, IsDoubleTransversalIn I J H (T : Set Γ) := by
  classical
  obtain ⟨T, hT⟩ := exists_isDoubleTransversalIn I J H
  exact ⟨T.toFinite.toFinset, by simpa using hT⟩

/-- When `J ≤ H`, intersecting `I` with `H` does not change `(I, J)`-double transversals in `H`. -/
theorem isDoubleTransversalIn_inf_right_iff {I J H : Subgroup Γ} (hJ : J ≤ H) (T : Set Γ) :
    IsDoubleTransversalIn (I ⊓ H) J H T ↔ IsDoubleTransversalIn I J H T := by
  constructor <;> rintro ⟨hsub, huniq⟩ <;> refine ⟨hsub, fun h hh ↦ ?_⟩
  · obtain ⟨t, ⟨ht, i, hi, j, hj, heq⟩, hu⟩ := huniq h hh
    refine ⟨t, ⟨ht, i, hi.1, j, hj, heq⟩, ?_⟩
    rintro t' ⟨ht', i', hi', j', hj', heq'⟩
    have hi'H : i' ∈ H := by
      have hi'eq : i' = h * j'⁻¹ * t'⁻¹ := by rw [heq']; group
      rw [hi'eq]
      exact H.mul_mem (H.mul_mem hh (H.inv_mem (hJ hj'))) (H.inv_mem (hsub ht'))
    exact hu t' ⟨ht', i', ⟨hi', hi'H⟩, j', hj', heq'⟩
  · obtain ⟨t, ⟨ht, i, hi, j, hj, heq⟩, hu⟩ := huniq h hh
    have hiH : i ∈ H := by
      have hieq : i = h * j⁻¹ * t⁻¹ := by rw [heq]; group
      rw [hieq]
      exact H.mul_mem (H.mul_mem hh (H.inv_mem (hJ hj))) (H.inv_mem (hsub ht))
    refine ⟨t, ⟨ht, i, ⟨hi, hiH⟩, j, hj, heq⟩, ?_⟩
    rintro t' ⟨ht', i', hi', j', hj', heq'⟩
    exact hu t' ⟨ht', i', hi'.1, j', hj', heq'⟩

/-- The conjugate subgroup `g⁻¹ I g`. -/
def conjSubgroup (I : Subgroup Γ) (g : Γ) : Subgroup Γ :=
  Subgroup.map (MulAut.conj g⁻¹).toMonoidHom I

/-- Unfolding characterization of `conjSubgroup`. -/
theorem conjSubgroup_def (I : Subgroup Γ) (g : Γ) :
    conjSubgroup I g = Subgroup.map (MulAut.conj g⁻¹).toMonoidHom I := by
  rfl

/-- Membership in `conjSubgroup I g` is characterized by conjugation by `g`. -/
@[simp]
theorem mem_conjSubgroup {I : Subgroup Γ} {g x : Γ} :
    x ∈ conjSubgroup I g ↔ g * x * g⁻¹ ∈ I := by
  rw [conjSubgroup_def, Subgroup.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa [mul_assoc] using hi
  · intro h
    refine ⟨g * x * g⁻¹, h, ?_⟩
    simp [mul_assoc]

/-- Conjugating a subgroup by `1` leaves it unchanged. -/
@[simp]
theorem conjSubgroup_one (I : Subgroup Γ) : conjSubgroup I 1 = I := by
  ext x
  simp

/-- Conjugation of subgroups respects multiplication as a right action. -/
theorem conjSubgroup_mul (I : Subgroup Γ) (g h : Γ) :
    conjSubgroup I (g * h) = conjSubgroup (conjSubgroup I g) h := by
  ext x
  simp [mul_assoc]

/-- Conjugation distributes over subgroup intersections. -/
theorem conjSubgroup_inf (I K : Subgroup Γ) (g : Γ) :
    conjSubgroup (I ⊓ K) g = conjSubgroup I g ⊓ conjSubgroup K g := by
  ext x
  simp

/-! ### Invariance of sums over right transversals -/

/-- Any two finite right transversals of `I` in `H` give the same sum for a left-`I`-invariant
function on `H`. -/
theorem sum_rightTransversal_eq_of_left_inv {M : Type*} [AddCommMonoid M]
    {I H : Subgroup Γ} {R₁ R₂ : Finset Γ}
    (hR₁ : IsRightTransversalIn I H (R₁ : Set Γ))
    (hR₂ : IsRightTransversalIn I H (R₂ : Set Γ))
    {f : Γ → M} (hf : ∀ i ∈ I, ∀ x ∈ H, f (i * x) = f x) :
    ∑ x ∈ R₁, f x = ∑ y ∈ R₂, f y := by
  classical
  refine Finset.sum_bij (fun a ha ↦ (hR₂.2 a (hR₁.1 ha)).exists.choose) ?_ ?_ ?_ ?_
  · intro a ha
    exact (hR₂.2 a (hR₁.1 ha)).exists.choose_spec.1
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := (hR₂.2 a₁ (hR₁.1 ha₁)).exists.choose_spec.2
    have h₂ := (hR₂.2 a₂ (hR₁.1 ha₂)).exists.choose_spec.2
    rw [heq] at h₁
    have hmem : a₁ * a₂⁻¹ ∈ I := by
      have hmul := I.mul_mem h₁ (I.inv_mem h₂)
      simpa [mul_assoc] using hmul
    exact hR₁.eq_of_mul_inv_mem ha₁ ha₂ hmem
  · intro b hb
    obtain ⟨a, ⟨ha, hba⟩, _⟩ := hR₁.2 b (hR₂.1 hb)
    refine ⟨a, ha, ?_⟩
    have hab : a * b⁻¹ ∈ I := by simpa using I.inv_mem hba
    exact (hR₂.2 a (hR₁.1 ha)).unique (hR₂.2 a (hR₁.1 ha)).exists.choose_spec ⟨hb, hab⟩
  · intro a ha
    set b := (hR₂.2 a (hR₁.1 ha)).exists.choose
    have hb : b ∈ R₂ := (hR₂.2 a (hR₁.1 ha)).exists.choose_spec.1
    have hab : a * b⁻¹ ∈ I := (hR₂.2 a (hR₁.1 ha)).exists.choose_spec.2
    have haeq : (a * b⁻¹) * b = a := by group
    rw [← haeq, hf (a * b⁻¹) hab b (hR₂.1 hb)]

/-! ### Double-coset expansion of right transversals -/

/-- A double coset transversal `S` of `I \ H / J` combined with right transversals `T g` of
`(I^g ∩ J) \ J` yields a bijection onto a right transversal of `I \ H`. -/
theorem isRightTransversalIn_doubleCoset {I J H : Subgroup Γ} (hJ : J ≤ H)
    {S : Set Γ} {T : Γ → Set Γ}
    (hS : IsDoubleTransversalIn I J H S)
    (hT : ∀ g ∈ S, IsRightTransversalIn (conjSubgroup I g ⊓ J) J (T g)) :
    Set.InjOn (fun p : Γ × Γ ↦ p.1 * p.2) {p | p.1 ∈ S ∧ p.2 ∈ T p.1} ∧
      IsRightTransversalIn I H {x | ∃ g ∈ S, ∃ h ∈ T g, x = g * h} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨g₁, h₁⟩ ⟨hg₁, hh₁⟩ ⟨g₂, h₂⟩ ⟨hg₂, hh₂⟩ heq
    dsimp only at heq
    have hh₁J : h₁ ∈ J := (hT g₁ hg₁).1 hh₁
    have hh₂J : h₂ ∈ J := (hT g₂ hg₂).1 hh₂
    have hg : g₁ = g₂ := (hS.2 g₁ (hS.1 hg₁)).unique
      ⟨hg₁, 1, I.one_mem, 1, J.one_mem, by simp⟩
      ⟨hg₂, 1, I.one_mem, h₂ * h₁⁻¹, J.mul_mem hh₂J (J.inv_mem hh₁J), by
        rw [one_mul, ← mul_assoc, ← heq]; group⟩
    subst hg
    exact Prod.ext rfl (mul_left_cancel heq)
  · rintro _ ⟨g, hg, h, hh, rfl⟩
    exact H.mul_mem (hS.1 hg) (hJ ((hT g hg).1 hh))
  · intro u hu
    obtain ⟨g, ⟨hg, i, hi, j, hj, huj⟩, hguniq⟩ := hS.2 u hu
    obtain ⟨h, ⟨hh, hhj⟩, _⟩ := (hT g hg).2 j hj
    have hconj : g * (j * h⁻¹) * g⁻¹ ∈ I := (mem_conjSubgroup).mp hhj.1
    have hmem : u * (g * h)⁻¹ ∈ I := by
      have heq : u * (g * h)⁻¹ = i * (g * (j * h⁻¹) * g⁻¹) := by rw [huj]; group
      rw [heq]
      exact I.mul_mem hi hconj
    refine ⟨g * h, ⟨⟨g, hg, h, hh, rfl⟩, hmem⟩, ?_⟩
    rintro _ ⟨⟨g', hg', h', hh', rfl⟩, hmem'⟩
    have hg'eq : g' = g := hguniq g' ⟨hg', u * (g' * h')⁻¹, hmem', h', (hT g' hg').1 hh',
      by group⟩
    subst g'
    have hdiffI : g * (h' * h⁻¹) * g⁻¹ ∈ I := by
      have heq : g * (h' * h⁻¹) * g⁻¹ = (u * (g * h')⁻¹)⁻¹ * (u * (g * h)⁻¹) := by group
      rw [heq]
      exact I.mul_mem (I.inv_mem hmem') hmem
    have hdiffJ : h' * h⁻¹ ∈ J := J.mul_mem ((hT g hg).1 hh') (J.inv_mem ((hT g hg).1 hh))
    have hh'eq : h' = h := (hT g hg).eq_of_mul_inv_mem hh' hh ⟨mem_conjSubgroup.mpr hdiffI, hdiffJ⟩
    rw [hh'eq]

/-- Finite-sum form of the double-coset expansion for a left-`I`-invariant function. -/
theorem sum_rightTransversal_eq_doubleCoset {M : Type*} [AddCommMonoid M]
    {I J H : Subgroup Γ} (hJ : J ≤ H)
    {R S : Finset Γ} {T : Γ → Finset Γ}
    (hR : IsRightTransversalIn I H (R : Set Γ))
    (hS : IsDoubleTransversalIn I J H (S : Set Γ))
    (hT : ∀ g ∈ S, IsRightTransversalIn (conjSubgroup I g ⊓ J) J (T g : Set Γ))
    {f : Γ → M} (hf : ∀ i ∈ I, ∀ x ∈ H, f (i * x) = f x) :
    ∑ x ∈ R, f x = ∑ g ∈ S, ∑ h ∈ T g, f (g * h) := by
  classical
  obtain ⟨hinj, hprod⟩ := isRightTransversalIn_doubleCoset hJ hS hT
  let P : Finset Γ := (S.sigma T).image (fun p ↦ p.1 * p.2)
  have hPset : (P : Set Γ) = {x | ∃ g ∈ S, ∃ h ∈ T g, x = g * h} := by
    ext x
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_sigma,
      Set.mem_ofPred_eq, Sigma.exists]
    constructor
    · rintro ⟨g, h, ⟨hg, hh⟩, rfl⟩
      exact ⟨g, hg, h, hh, rfl⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact ⟨g, h, ⟨hg, hh⟩, rfl⟩
  have hP : IsRightTransversalIn I H (P : Set Γ) := hPset ▸ hprod
  rw [sum_rightTransversal_eq_of_left_inv hR hP hf]
  rw [Finset.sum_image]
  · rw [Finset.sum_sigma]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, Finset.mem_sigma] at hp₁ hp₂
    have hpair : (p₁.1, p₁.2) = (p₂.1, p₂.2) := hinj hp₁ hp₂ heq
    exact Sigma.ext (congrArg Prod.fst hpair) (heq_of_eq (congrArg Prod.snd hpair))

/-! ### Tower factorization and relative index -/

/-- For a tower `I ≤ J ≤ H`, the pointwise product of right transversals of `I \ J` and `J \ H`
injects onto a right transversal of `I \ H`. -/
theorem isRightTransversalIn_mul_of_le {I J H : Subgroup Γ} (hIJ : I ≤ J) (hJH : J ≤ H)
    {T₁ T₂ : Set Γ}
    (hT₁ : IsRightTransversalIn I J T₁)
    (hT₂ : IsRightTransversalIn J H T₂) :
    Set.InjOn (fun p : Γ × Γ ↦ p.1 * p.2) (T₁ ×ˢ T₂) ∧
      IsRightTransversalIn I H {x | ∃ u ∈ T₁, ∃ v ∈ T₂, x = u * v} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq
    dsimp only at heq
    have hvJ : v₁ * v₂⁻¹ ∈ J := by
      have hveq : v₁ * v₂⁻¹ = u₁⁻¹ * u₂ := by
        have h := congrArg (fun x ↦ u₁⁻¹ * x * v₂⁻¹) heq
        simpa [mul_assoc] using h
      rw [hveq]
      exact J.mul_mem (J.inv_mem (hT₁.1 hu₁)) (hT₁.1 hu₂)
    have hv : v₁ = v₂ := hT₂.eq_of_mul_inv_mem hv₁ hv₂ hvJ
    subst hv
    exact Prod.ext (mul_right_cancel heq) rfl
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact H.mul_mem (hJH (hT₁.1 hu)) (hT₂.1 hv)
  · intro h hh
    obtain ⟨v, ⟨hv, hhv⟩, hvuniq⟩ := hT₂.2 h hh
    obtain ⟨u, ⟨hu, huI⟩, huuniq⟩ := hT₁.2 (h * v⁻¹) hhv
    have hmem : h * (u * v)⁻¹ ∈ I := by
      have heq : h * (u * v)⁻¹ = h * v⁻¹ * u⁻¹ := by group
      rwa [heq]
    refine ⟨u * v, ⟨⟨u, hu, v, hv, rfl⟩, hmem⟩, ?_⟩
    rintro _ ⟨⟨u', hu', v', hv', rfl⟩, hmem'⟩
    have hv'J : h * v'⁻¹ ∈ J := by
      have heq : h * v'⁻¹ = (h * (u' * v')⁻¹) * u' := by group
      rw [heq]
      exact J.mul_mem (hIJ hmem') (hT₁.1 hu')
    have hv'eq : v' = v := hvuniq v' ⟨hv', hv'J⟩
    subst v'
    have hu'I : h * v⁻¹ * u'⁻¹ ∈ I := by
      have heq : h * v⁻¹ * u'⁻¹ = h * (u' * v)⁻¹ := by group
      rwa [heq]
    have hu'eq : u' = u := huuniq u' ⟨hu', hu'I⟩
    rw [hu'eq]

/-- Finite-sum form of the tower factorization `I ≤ J ≤ H` for a left-`I`-invariant function. -/
theorem sum_rightTransversal_eq_mul_of_le {M : Type*} [AddCommMonoid M]
    {I J H : Subgroup Γ} (hIJ : I ≤ J) (hJH : J ≤ H)
    {R T₁ T₂ : Finset Γ}
    (hR : IsRightTransversalIn I H (R : Set Γ))
    (hT₁ : IsRightTransversalIn I J (T₁ : Set Γ))
    (hT₂ : IsRightTransversalIn J H (T₂ : Set Γ))
    {f : Γ → M} (hf : ∀ i ∈ I, ∀ x ∈ H, f (i * x) = f x) :
    ∑ x ∈ R, f x = ∑ u ∈ T₁, ∑ v ∈ T₂, f (u * v) := by
  classical
  obtain ⟨hinj, hprod⟩ := isRightTransversalIn_mul_of_le hIJ hJH hT₁ hT₂
  let P : Finset Γ := (T₁ ×ˢ T₂).image (fun p ↦ p.1 * p.2)
  have hPset : (P : Set Γ) = {x | ∃ u ∈ T₁, ∃ v ∈ T₂, x = u * v} := by
    ext x
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
  have hP : IsRightTransversalIn I H (P : Set Γ) := hPset ▸ hprod
  rw [sum_rightTransversal_eq_of_left_inv hR hP hf]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product] at hp₁ hp₂
    exact hinj hp₁ hp₂ heq

/-- The cardinality of a finite right transversal of `I` in `J` equals the relative index
`I.relIndex J`. -/
theorem IsRightTransversalIn.card_eq_relIndex {I J : Subgroup Γ} {T : Finset Γ}
    (hT : IsRightTransversalIn I J (T : Set Γ)) :
    T.card = I.relIndex J := by
  let φ : T → J ⧸ I.subgroupOf J := fun t ↦ QuotientGroup.mk (⟨t.1, hT.1 t.2⟩ : J)⁻¹
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro t₁ t₂ h
      have hmem : t₁.1 * t₂.1⁻¹ ∈ I := by
        have h' := QuotientGroup.eq.mp h
        simpa [Subgroup.mem_subgroupOf] using h'
      exact Subtype.ext (hT.eq_of_mul_inv_mem t₁.2 t₂.2 hmem)
    · intro q
      refine Quotient.inductionOn' q fun j ↦ ?_
      obtain ⟨t, ⟨ht, hmem⟩, _⟩ := hT.2 (j⁻¹ : J).1 (j⁻¹ : J).2
      refine ⟨⟨t, ht⟩, QuotientGroup.eq.mpr ?_⟩
      have hinv : t * j.1 ∈ I := by simpa using I.inv_mem hmem
      simpa [Subgroup.mem_subgroupOf] using hinv
  have hcard := Nat.card_congr (Equiv.ofBijective φ hbij)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact hcard

/-- If `I ≤ J ≤ H` and `f` is left-`J`-invariant on `H`, summing `f` over a right transversal of
`I` in `H` multiplies the sum over a right transversal of `J` in `H` by `I.relIndex J`. -/
theorem sum_rightTransversal_eq_relIndex_smul {M : Type*} [AddCommMonoid M]
    {I J H : Subgroup Γ} (hIJ : I ≤ J) (hJH : J ≤ H)
    {R T₂ : Finset Γ}
    (hR : IsRightTransversalIn I H (R : Set Γ))
    (hT₂ : IsRightTransversalIn J H (T₂ : Set Γ))
    {f : Γ → M} (hf : ∀ j ∈ J, ∀ x ∈ H, f (j * x) = f x) :
    ∑ x ∈ R, f x = I.relIndex J • ∑ v ∈ T₂, f v := by
  classical
  obtain ⟨T₁_set, hT₁_set⟩ := exists_isRightTransversalIn I J
  have hfin : T₁_set.Finite := by
    let ψ : T₁_set → R := fun t ↦
      ⟨(hR.2 t.1 (hJH (hT₁_set.1 t.2))).exists.choose,
        (hR.2 t.1 (hJH (hT₁_set.1 t.2))).exists.choose_spec.1⟩
    have hψinj : Function.Injective ψ := by
      intro t₁ t₂ heq
      have h₁ := (hR.2 t₁.1 (hJH (hT₁_set.1 t₁.2))).exists.choose_spec.2
      have h₂ := (hR.2 t₂.1 (hJH (hT₁_set.1 t₂.2))).exists.choose_spec.2
      have hval : (ψ t₁ : Γ) = (ψ t₂ : Γ) := congrArg Subtype.val heq
      change t₁.1 * (ψ t₁ : Γ)⁻¹ ∈ I at h₁
      change t₂.1 * (ψ t₂ : Γ)⁻¹ ∈ I at h₂
      rw [hval] at h₁
      have hmem : t₁.1 * t₂.1⁻¹ ∈ I := by
        have hmul := I.mul_mem h₁ (I.inv_mem h₂)
        simpa [mul_assoc] using hmul
      exact Subtype.ext (hT₁_set.eq_of_mul_inv_mem t₁.2 t₂.2 hmem)
    exact Set.finite_coe_iff.mp (Finite.of_injective ψ hψinj)
  let T₁ : Finset Γ := hfin.toFinset
  have hT₁ : IsRightTransversalIn I J (T₁ : Set Γ) := by simpa [T₁] using hT₁_set
  rw [sum_rightTransversal_eq_mul_of_le hIJ hJH hR hT₁ hT₂ (fun i hi x hx ↦ hf i (hIJ hi) x hx)]
  have hinner : ∀ u ∈ T₁, ∑ v ∈ T₂, f (u * v) = ∑ v ∈ T₂, f v := by
    intro u hu
    refine Finset.sum_congr rfl fun v hv ↦ hf u (hT₁.1 hu) v (hT₂.1 hv)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, hT₁.card_eq_relIndex]

/-! ### Commuting disjoint subgroups: repaired factorization and counterexample -/

/-- When `I` and `J` commute elementwise, `I ⊔ J` consists precisely of products `x * y` with
`x ∈ I` and `y ∈ J`. -/
theorem mem_sup_of_commute {I J : Subgroup Γ} (hcomm : ∀ x ∈ I, ∀ y ∈ J, x * y = y * x) {g : Γ} :
    g ∈ I ⊔ J ↔ ∃ x ∈ I, ∃ y ∈ J, g = x * y := by
  constructor
  · intro hg
    let K : Subgroup Γ :=
      { carrier := {g | ∃ x ∈ I, ∃ y ∈ J, g = x * y}
        one_mem' := ⟨1, I.one_mem, 1, J.one_mem, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
          refine ⟨x₁ * x₂, I.mul_mem hx₁ hx₂, y₁ * y₂, J.mul_mem hy₁ hy₂, ?_⟩
          rw [mul_assoc, ← mul_assoc y₁ x₂ y₂, ← hcomm x₂ hx₂ y₁ hy₁, mul_assoc, mul_assoc]
        inv_mem' := by
          rintro _ ⟨x, hx, y, hy, rfl⟩
          refine ⟨x⁻¹, I.inv_mem hx, y⁻¹, J.inv_mem hy, ?_⟩
          rw [mul_inv_rev, hcomm x⁻¹ (I.inv_mem hx) y⁻¹ (J.inv_mem hy)] }
    have hle : I ⊔ J ≤ K := sup_le
      (fun x hx ↦ ⟨x, hx, 1, J.one_mem, (mul_one x).symm⟩)
      (fun y hy ↦ ⟨1, I.one_mem, y, hy, (one_mul y).symm⟩)
    exact hle hg
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact (I ⊔ J).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)

/-- Repaired sharp factorization for commuting disjoint subgroups: assuming the splitting
condition `∀ x ∈ I, ∀ y ∈ J, x * y ∈ L → x ∈ L ∧ y ∈ L`, the pointwise product of right
transversals for `(L ⊓ I) \ I` and `(L ⊓ J) \ J` injects onto a right transversal for
`(L ⊓ (I ⊔ J)) \ (I ⊔ J)`. -/
theorem isRightTransversalIn_commuting_prod {I J L : Subgroup Γ}
    (hcomm : ∀ x ∈ I, ∀ y ∈ J, x * y = y * x)
    (hdisj : I ⊓ J = ⊥)
    (hsplit : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ L → x ∈ L ∧ y ∈ L)
    {T_I T_J : Set Γ}
    (hT_I : IsRightTransversalIn (L ⊓ I) I T_I)
    (hT_J : IsRightTransversalIn (L ⊓ J) J T_J) :
    Set.InjOn (fun p : Γ × Γ ↦ p.1 * p.2) (T_I ×ˢ T_J) ∧
      IsRightTransversalIn (L ⊓ (I ⊔ J)) (I ⊔ J) {x | ∃ u ∈ T_I, ∃ v ∈ T_J, x = u * v} := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ heq
    dsimp only at heq
    have hmem : u₂⁻¹ * u₁ ∈ I ⊓ J := by
      refine ⟨I.mul_mem (I.inv_mem (hT_I.1 hu₂)) (hT_I.1 hu₁), ?_⟩
      have hveq : u₂⁻¹ * u₁ = v₂ * v₁⁻¹ := by
        have h := congrArg (fun z ↦ u₂⁻¹ * z * v₁⁻¹) heq
        simpa [mul_assoc] using h
      rw [hveq]
      exact J.mul_mem (hT_J.1 hv₂) (J.inv_mem (hT_J.1 hv₁))
    rw [hdisj, Subgroup.mem_bot] at hmem
    have hu : u₁ = u₂ := by
      have h := congrArg (u₂ * ·) hmem
      simpa [mul_assoc] using h
    subst hu
    exact Prod.ext rfl (mul_left_cancel heq)
  · rintro _ ⟨u, hu, v, hv, rfl⟩
    exact (I ⊔ J).mul_mem (Subgroup.mem_sup_left (hT_I.1 hu)) (Subgroup.mem_sup_right (hT_J.1 hv))
  · intro g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := (mem_sup_of_commute hcomm).mp hg
    obtain ⟨u, ⟨hu, hxu⟩, huuniq⟩ := hT_I.2 x hx
    obtain ⟨v, ⟨hv, hyv⟩, hvuniq⟩ := hT_J.2 y hy
    have hfactor : ∀ a ∈ I, ∀ b ∈ J, (x * y) * (a * b)⁻¹ = (x * a⁻¹) * (y * b⁻¹) := by
      intro a ha b hb
      have hc := hcomm a⁻¹ (I.inv_mem ha) (y * b⁻¹) (J.mul_mem hy (J.inv_mem hb))
      calc
        (x * y) * (a * b)⁻¹ = x * ((y * b⁻¹) * a⁻¹) := by group
        _ = x * (a⁻¹ * (y * b⁻¹)) := by rw [hc]
        _ = (x * a⁻¹) * (y * b⁻¹) := by group
    have hmem : (x * y) * (u * v)⁻¹ ∈ L ⊓ (I ⊔ J) := by
      rw [hfactor u (hT_I.1 hu) v (hT_J.1 hv)]
      exact ⟨L.mul_mem hxu.1 hyv.1,
        (I ⊔ J).mul_mem (Subgroup.mem_sup_left hxu.2) (Subgroup.mem_sup_right hyv.2)⟩
    refine ⟨u * v, ⟨⟨u, hu, v, hv, rfl⟩, hmem⟩, ?_⟩
    rintro _ ⟨⟨u', hu', v', hv', rfl⟩, hmem'⟩
    rw [hfactor u' (hT_I.1 hu') v' (hT_J.1 hv')] at hmem'
    have hxu'I : x * u'⁻¹ ∈ I := I.mul_mem hx (I.inv_mem (hT_I.1 hu'))
    have hyv'J : y * v'⁻¹ ∈ J := J.mul_mem hy (J.inv_mem (hT_J.1 hv'))
    obtain ⟨hxu'L, hyv'L⟩ := hsplit _ hxu'I _ hyv'J hmem'.1
    have hu'eq : u' = u := huuniq u' ⟨hu', hxu'L, hxu'I⟩
    have hv'eq : v' = v := hvuniq v' ⟨hv', hyv'L, hyv'J⟩
    rw [hu'eq, hv'eq]

/-- Necessity of the splitting hypothesis: if `I` and `J` commute and are disjoint, and the
product of right transversals of `(L ⊓ I) \ I` and `(L ⊓ J) \ J` is a right transversal of
`(L ⊓ (I ⊔ J)) \ (I ⊔ J)`, then `L` splits over `I` and `J`. -/
theorem split_of_isRightTransversalIn_commuting_prod {I J L : Subgroup Γ}
    (hcomm : ∀ x ∈ I, ∀ y ∈ J, x * y = y * x)
    (hdisj : I ⊓ J = ⊥)
    {T_I T_J : Set Γ}
    (hT_I : IsRightTransversalIn (L ⊓ I) I T_I)
    (hT_J : IsRightTransversalIn (L ⊓ J) J T_J)
    (hprod : IsRightTransversalIn (L ⊓ (I ⊔ J)) (I ⊔ J)
      {x | ∃ u ∈ T_I, ∃ v ∈ T_J, x = u * v}) :
    ∀ x ∈ I, ∀ y ∈ J, x * y ∈ L → x ∈ L ∧ y ∈ L := by
  intro x hx y hy hxyL
  obtain ⟨u₀, ⟨hu₀, h1u₀⟩, _⟩ := hT_I.2 1 I.one_mem
  obtain ⟨v₀, ⟨hv₀, h1v₀⟩, _⟩ := hT_J.2 1 J.one_mem
  have hu₀L : u₀ ∈ L := by simpa using L.inv_mem h1u₀.1
  have hv₀L : v₀ ∈ L := by simpa using L.inv_mem h1v₀.1
  obtain ⟨u, ⟨hu, hxu⟩, _⟩ := hT_I.2 x hx
  obtain ⟨v, ⟨hv, hyv⟩, _⟩ := hT_J.2 y hy
  have hxySup : x * y ∈ I ⊔ J :=
    (I ⊔ J).mul_mem (Subgroup.mem_sup_left hx) (Subgroup.mem_sup_right hy)
  have hmem₀ : (x * y) * (u₀ * v₀)⁻¹ ∈ L ⊓ (I ⊔ J) :=
    ⟨L.mul_mem hxyL (L.inv_mem (L.mul_mem hu₀L hv₀L)),
      (I ⊔ J).mul_mem hxySup ((I ⊔ J).inv_mem ((I ⊔ J).mul_mem
        (Subgroup.mem_sup_left (hT_I.1 hu₀)) (Subgroup.mem_sup_right (hT_J.1 hv₀))))⟩
  have hmem₁ : (x * y) * (u * v)⁻¹ ∈ L ⊓ (I ⊔ J) := by
    have hc := hcomm u⁻¹ (I.inv_mem (hT_I.1 hu)) (y * v⁻¹) (J.mul_mem hy (J.inv_mem (hT_J.1 hv)))
    have hfac : (x * y) * (u * v)⁻¹ = (x * u⁻¹) * (y * v⁻¹) := by
      calc
        (x * y) * (u * v)⁻¹ = x * ((y * v⁻¹) * u⁻¹) := by group
        _ = x * (u⁻¹ * (y * v⁻¹)) := by rw [hc]
        _ = (x * u⁻¹) * (y * v⁻¹) := by group
    rw [hfac]
    exact ⟨L.mul_mem hxu.1 hyv.1,
      (I ⊔ J).mul_mem (Subgroup.mem_sup_left hxu.2) (Subgroup.mem_sup_right hyv.2)⟩
  have huv : u * v = u₀ * v₀ := (hprod.2 (x * y) hxySup).unique
    ⟨⟨u, hu, v, hv, rfl⟩, hmem₁⟩ ⟨⟨u₀, hu₀, v₀, hv₀, rfl⟩, hmem₀⟩
  have hu_eq : u = u₀ := by
    have hbot : u₀⁻¹ * u ∈ I ⊓ J := by
      refine ⟨I.mul_mem (I.inv_mem (hT_I.1 hu₀)) (hT_I.1 hu), ?_⟩
      have heq : u₀⁻¹ * u = v₀ * v⁻¹ := by
        have h := congrArg (fun z ↦ u₀⁻¹ * z * v⁻¹) huv
        simpa [mul_assoc] using h
      rw [heq]
      exact J.mul_mem (hT_J.1 hv₀) (J.inv_mem (hT_J.1 hv))
    rw [hdisj, Subgroup.mem_bot] at hbot
    have h := congrArg (u₀ * ·) hbot
    simpa [mul_assoc] using h
  have hv_eq : v = v₀ := mul_left_cancel (hu_eq ▸ huv)
  refine ⟨?_, ?_⟩
  · have hx' : (x * u⁻¹) * u = x := by group
    rw [← hx', hu_eq]
    exact L.mul_mem (hu_eq ▸ hxu.1) hu₀L
  · have hy' : (y * v⁻¹) * v = y := by group
    rw [← hy', hv_eq]
    exact L.mul_mem (hv_eq ▸ hyv.1) hv₀L

/-- Finite-sum form of the repaired commuting-product factorization. -/
theorem sum_rightTransversal_eq_commuting_prod {M : Type*} [AddCommMonoid M]
    {I J L : Subgroup Γ}
    (hcomm : ∀ x ∈ I, ∀ y ∈ J, x * y = y * x)
    (hdisj : I ⊓ J = ⊥)
    (hsplit : ∀ x ∈ I, ∀ y ∈ J, x * y ∈ L → x ∈ L ∧ y ∈ L)
    {R T_I T_J : Finset Γ}
    (hR : IsRightTransversalIn (L ⊓ (I ⊔ J)) (I ⊔ J) (R : Set Γ))
    (hT_I : IsRightTransversalIn (L ⊓ I) I (T_I : Set Γ))
    (hT_J : IsRightTransversalIn (L ⊓ J) J (T_J : Set Γ))
    {f : Γ → M} (hf : ∀ g ∈ L ⊓ (I ⊔ J), ∀ x ∈ I ⊔ J, f (g * x) = f x) :
    ∑ x ∈ R, f x = ∑ u ∈ T_I, ∑ v ∈ T_J, f (u * v) := by
  classical
  obtain ⟨hinj, hprod⟩ := isRightTransversalIn_commuting_prod hcomm hdisj hsplit hT_I hT_J
  let P : Finset Γ := (T_I ×ˢ T_J).image (fun p ↦ p.1 * p.2)
  have hPset : (P : Set Γ) = {x | ∃ u ∈ T_I, ∃ v ∈ T_J, x = u * v} := by
    ext x
    simp only [P, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, rfl⟩
      exact ⟨u, hu, v, hv, rfl⟩
    · rintro ⟨u, hu, v, hv, rfl⟩
      exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
  have hP : IsRightTransversalIn (L ⊓ (I ⊔ J)) (I ⊔ J) (P : Set Γ) := hPset ▸ hprod
  rw [sum_rightTransversal_eq_of_left_inv hR hP hf]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.coe_product] at hp₁ hp₂
    exact hinj hp₁ hp₂ heq

private lemma mem_zpowers_of_mul_self_eq_one {g x : Γ} (hg : g * g = 1)
    (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have htwo : g ^ (2 : ℤ) = 1 := by
    change g ^ ((2 : ℕ) : ℤ) = 1
    rw [zpow_natCast, sq, hg]
  have hk : 2 * (k / 2) + k % 2 = k := by omega
  have hsplit : g ^ k = g ^ (k % 2) := by
    conv_lhs => rw [← hk]
    rw [zpow_add, zpow_mul, htwo, one_zpow, one_mul]
  rw [hsplit]
  have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

/-- Counterexample showing that the commuting-product coset factorization fails in general
without the splitting hypothesis `L ∩ (I · J) = (L ∩ I) · (L ∩ J)`: in `Equiv.Perm (Fin 4)`
with `I = ⟨(0 1)⟩`, `J = ⟨(2 3)⟩`, and `L = ⟨(0 1)(2 3)⟩`, no choice of transversals for
`(L ⊓ I) \ I` and `(L ⊓ J) \ J` multiplies to a transversal for `(L ⊓ (I ⊔ J)) \ (I ⊔ J)`. -/
theorem cosetRep_commuting_prod_counterexample :
    ∃ (I J L : Subgroup (Equiv.Perm (Fin 4))),
      (∀ x ∈ I, ∀ y ∈ J, x * y = y * x) ∧
      I ⊓ J = ⊥ ∧
      ∀ T_I T_J,
        IsRightTransversalIn (L ⊓ I) I T_I →
        IsRightTransversalIn (L ⊓ J) J T_J →
        ¬ IsRightTransversalIn (L ⊓ (I ⊔ J)) (I ⊔ J)
          {x | ∃ u ∈ T_I, ∃ v ∈ T_J, x = u * v} := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hσ2 : σ * σ = 1 := by ext i; fin_cases i <;> decide
  have hτ2 : τ * τ = 1 := by ext i; fin_cases i <;> decide
  have hστ : σ * τ = τ * σ := by ext i; fin_cases i <;> decide
  have hστ2 : (σ * τ) * (σ * τ) = 1 := by ext i; fin_cases i <;> decide
  have hne : σ ≠ τ := by intro h; have := congrArg (· 0) h; revert this; decide
  have hσ_ne_one : σ ≠ 1 := by intro h; have := congrArg (· 0) h; revert this; decide
  have hσ_ne_στ : σ ≠ σ * τ := by intro h; have := congrArg (· 2) h; revert this; decide
  let I : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers σ
  let J : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers τ
  let L : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers (σ * τ)
  have hcomm : ∀ x ∈ I, ∀ y ∈ J, x * y = y * x := by
    intro x hx y hy
    rcases mem_zpowers_of_mul_self_eq_one hσ2 hx with rfl | rfl <;>
      rcases mem_zpowers_of_mul_self_eq_one hτ2 hy with rfl | rfl <;>
      simp [hστ]
  have hdisj : I ⊓ J = ⊥ := by
    ext x
    simp only [Subgroup.mem_inf, Subgroup.mem_bot]
    refine ⟨?_, fun h ↦ h ▸ ⟨I.one_mem, J.one_mem⟩⟩
    rintro ⟨hxI, hxJ⟩
    rcases mem_zpowers_of_mul_self_eq_one hσ2 hxI with rfl | rfl
    · rfl
    · rcases mem_zpowers_of_mul_self_eq_one hτ2 hxJ with h1 | h2
      · exact h1
      · exact (hne h2).elim
  refine ⟨I, J, L, hcomm, hdisj, ?_⟩
  intro T_I T_J hT_I hT_J hprod
  have hsplit := split_of_isRightTransversalIn_commuting_prod hcomm hdisj hT_I hT_J hprod
  have hσL : σ ∈ L :=
    (hsplit σ (Subgroup.mem_zpowers σ) τ (Subgroup.mem_zpowers τ)
      (Subgroup.mem_zpowers (σ * τ))).1
  rcases mem_zpowers_of_mul_self_eq_one hστ2 hσL with h1 | h2
  · exact hσ_ne_one h1
  · exact hσ_ne_στ h2

/-! ### Left coset transversals -/

/-- `T` is a set of left coset representatives for `I` in `H`: `T ⊆ H` and every `h ∈ H`
determines a unique `t ∈ T` with `t⁻¹ * h ∈ I` (equivalently `h * I = t * I`). -/
def IsLeftTransversalIn (I H : Subgroup Γ) (T : Set Γ) : Prop :=
  T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, t⁻¹ * h ∈ I

/-- Unfolding characterization of `IsLeftTransversalIn`. -/
theorem isLeftTransversalIn_def (I H : Subgroup Γ) (T : Set Γ) :
    IsLeftTransversalIn I H T ↔ T ⊆ (H : Set Γ) ∧ ∀ h ∈ H, ∃! t ∈ T, t⁻¹ * h ∈ I :=
  Iff.rfl

/-- Elements of a left transversal inside `H` lie in `H`. -/
theorem IsLeftTransversalIn.subset {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsLeftTransversalIn I H T) : T ⊆ (H : Set Γ) :=
  hT.1

/-- Every element of `H` has a unique left coset representative in `T`. -/
theorem IsLeftTransversalIn.existsUnique {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsLeftTransversalIn I H T) {h : Γ} (hh : h ∈ H) :
    ∃! t ∈ T, t⁻¹ * h ∈ I :=
  hT.2 h hh

/-- Two elements of a left transversal representing the same left coset are equal. -/
theorem IsLeftTransversalIn.eq_of_inv_mul_mem {I H : Subgroup Γ} {T : Set Γ}
    (hT : IsLeftTransversalIn I H T) {t₁ t₂ : Γ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T)
    (hmem : t₁⁻¹ * t₂ ∈ I) : t₁ = t₂ :=
  (hT.2 t₂ (hT.1 ht₂)).unique ⟨ht₁, hmem⟩ ⟨ht₂, by simp⟩

/-- Every pair of subgroups `I, H` admits a set of left coset representatives for `I` in `H`. -/
theorem exists_isLeftTransversalIn (I H : Subgroup Γ) :
    ∃ T : Set Γ, IsLeftTransversalIn I H T := by
  let r : Setoid H :=
    { r := fun a b ↦ (a : Γ)⁻¹ * (b : Γ) ∈ I
      iseqv :=
        { refl := fun a ↦ by simp
          symm := fun hab ↦ by simpa using I.inv_mem hab
          trans := fun hab hbc ↦ by
            have h := I.mul_mem hab hbc
            simpa [mul_assoc] using h } }
  refine ⟨Set.range (fun q : Quotient r ↦ (q.out : Γ)), ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · intro h hh
    let q : Quotient r := Quotient.mk r ⟨h, hh⟩
    refine ⟨(q.out : Γ), ⟨⟨q, rfl⟩, Quotient.exact (Quotient.out_eq q)⟩, ?_⟩
    rintro t ⟨⟨q', rfl⟩, hmem⟩
    have hqq : q' = q := by
      calc
        q' = Quotient.mk r q'.out := (Quotient.out_eq q').symm
        _ = q := Quotient.sound hmem
    rw [hqq]

/-- In a finite group, left coset representatives can be chosen as a `Finset`. -/
theorem isLeftTransversalIn_finset [Finite Γ] (I H : Subgroup Γ) :
    ∃ T : Finset Γ, IsLeftTransversalIn I H (T : Set Γ) := by
  classical
  obtain ⟨T, hT⟩ := exists_isLeftTransversalIn I H
  exact ⟨T.toFinite.toFinset, by simpa using hT⟩

/-- Any two finite left transversals of `I` in `H` give the same sum for a right-`I`-invariant
function on `H`. -/
theorem sum_leftTransversal_eq_of_right_inv {M : Type*} [AddCommMonoid M]
    {I H : Subgroup Γ} {T₁ T₂ : Finset Γ}
    (hT₁ : IsLeftTransversalIn I H (T₁ : Set Γ))
    (hT₂ : IsLeftTransversalIn I H (T₂ : Set Γ))
    {f : Γ → M} (hf : ∀ x ∈ H, ∀ i ∈ I, f (x * i) = f x) :
    ∑ x ∈ T₁, f x = ∑ y ∈ T₂, f y := by
  classical
  refine Finset.sum_bij (fun a ha ↦ (hT₂.2 a (hT₁.1 ha)).exists.choose) ?_ ?_ ?_ ?_
  · intro a ha
    exact (hT₂.2 a (hT₁.1 ha)).exists.choose_spec.1
  · intro a₁ ha₁ a₂ ha₂ heq
    have h₁ := (hT₂.2 a₁ (hT₁.1 ha₁)).exists.choose_spec.2
    have h₂ := (hT₂.2 a₂ (hT₁.1 ha₂)).exists.choose_spec.2
    rw [heq] at h₁
    have hmem : a₁⁻¹ * a₂ ∈ I := by
      have hmul := I.mul_mem (I.inv_mem h₁) h₂
      simpa [mul_assoc] using hmul
    exact hT₁.eq_of_inv_mul_mem ha₁ ha₂ hmem
  · intro b hb
    obtain ⟨a, ⟨ha, hab⟩, _⟩ := hT₁.2 b (hT₂.1 hb)
    refine ⟨a, ha, ?_⟩
    have hba : b⁻¹ * a ∈ I := by simpa using I.inv_mem hab
    exact (hT₂.2 a (hT₁.1 ha)).unique (hT₂.2 a (hT₁.1 ha)).exists.choose_spec ⟨hb, hba⟩
  · intro a ha
    set b := (hT₂.2 a (hT₁.1 ha)).exists.choose
    have hb : b ∈ T₂ := (hT₂.2 a (hT₁.1 ha)).exists.choose_spec.1
    have hba : b⁻¹ * a ∈ I := (hT₂.2 a (hT₁.1 ha)).exists.choose_spec.2
    have haeq : b * (b⁻¹ * a) = a := by group
    rw [← haeq, hf b (hT₂.1 hb) (b⁻¹ * a) hba]

/-- Summing a function over a finite subgroup `H` splits as a double sum over a left transversal
`T` of `I` in `H` and over `I`. -/
theorem sum_subgroup_eq_sum_leftTransversal {M : Type*} [AddCommMonoid M]
    {I H : Subgroup Γ} (hIH : I ≤ H) {T : Finset Γ}
    (hT : IsLeftTransversalIn I H (T : Set Γ))
    [Fintype I] [Fintype H] (f : Γ → M) :
    ∑ x : H, f x = ∑ t ∈ T, ∑ i : I, f (t * i) := by
  let φ : T × I → H := fun p ↦ ⟨p.1.1 * p.2.1, H.mul_mem (hT.1 p.1.2) (hIH p.2.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨t₁, ht₁⟩, ⟨i₁, hi₁⟩⟩ ⟨⟨t₂, ht₂⟩, ⟨i₂, hi₂⟩⟩ heq
      have hmul : t₁ * i₁ = t₂ * i₂ := congrArg Subtype.val heq
      have htI : t₁⁻¹ * t₂ ∈ I := by
        have h : t₁⁻¹ * t₂ = i₁ * i₂⁻¹ := by
          have h' : i₁ * i₂⁻¹ = t₁⁻¹ * t₂ := by
            have h0 := congrArg (fun z ↦ t₁⁻¹ * z * i₂⁻¹) hmul
            simpa [mul_assoc] using h0
          exact h'.symm
        rw [h]
        exact I.mul_mem hi₁ (I.inv_mem hi₂)
      have ht : t₁ = t₂ := hT.eq_of_inv_mul_mem ht₁ ht₂ htI
      subst ht
      have hi : i₁ = i₂ := mul_left_cancel hmul
      subst hi
      rfl
    · intro x
      obtain ⟨t, ⟨ht, hmem⟩, _⟩ := hT.2 x.1 x.2
      refine ⟨(⟨t, ht⟩, ⟨t⁻¹ * x.1, hmem⟩), Subtype.ext ?_⟩
      simp [φ]
  rw [← Fintype.sum_equiv (Equiv.ofBijective φ hbij) (fun p ↦ f (φ p)) (fun x ↦ f x)
    (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_coe_sort T (fun t ↦ ∑ i : I, f (t * i))

end Papers.arxiv_2508_14788
