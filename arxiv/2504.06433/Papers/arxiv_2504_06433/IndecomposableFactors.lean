module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Padé, Stephen Fenner, Daniel Grier,
   Thomas Thierauf, "Tight bounds on depth-2 QAC-circuits computing parity", arXiv:2504.06433
   (v1), https://arxiv.org/abs/2504.06433. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.Supported
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Basic.Complex.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Multivariate Polynomial Indecomposability and Shpilka–Volkovich Criterion

Formalizes the algebraic preliminaries and multivariate polynomial irreducibility results for
multiqubit controlled-$Z$ gates in depth-2 $\mathrm{QAC}$ circuits (`sec:alg-prelims` and
`sec:irred-results` of `main.tex`, `arXiv:2504.06433v1`).

## Main declarations

- `IsConstPoly`, `isConstPoly_def`, `isConstPoly_iff_exists_C`, `isConstPoly_zero`,
  `isConstPoly_C`, `vars_mul_of_field`, `IsMultilinearPoly`, `isMultilinearPoly_def`,
  `IsMultilinearPoly.irreducible_of_indecomposable`
- `DependsOnVar`, `varSet`, `dependsOnVar_iff_mem_vars`, `IsJustifyingAssignment`,
  `isJustifyingAssignment_def`
- `IsDecomposablePoly`, `isDecomposablePoly_def`, `IsIndecomposablePoly`,
  `isIndecomposablePoly_def`, `isIndecomposablePoly_iff_not_decomposable`

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 2.1.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

/-! ### 1. Algebraic preliminaries on multivariate polynomials -/

section AlgebraicPreliminaries

/-- A multivariate polynomial is constant when its active variable set `f.vars` is empty. -/
@[expose] def IsConstPoly {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  f.vars = ∅

/-- Definitional unfolding of `IsConstPoly`. -/
theorem isConstPoly_def {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) :
    IsConstPoly f ↔ f.vars = ∅ :=
  Iff.rfl

/-- A multivariate polynomial over a field (or commutative semiring) is constant iff it equals
`MvPolynomial.C c` for some scalar `c`. -/
theorem isConstPoly_iff_exists_C {σ F : Type*} [CommSemiring F] {f : MvPolynomial σ F} :
    IsConstPoly f ↔ ∃ c : F, f = MvPolynomial.C c := by
  rw [isConstPoly_def, MvPolynomial.vars_eq_empty_iff_eq_C]
  exact ⟨fun h ↦ ⟨f.coeff 0, h⟩, by rintro ⟨c, rfl⟩; simp⟩

/-- The zero polynomial is constant. -/
@[simp]
theorem isConstPoly_zero {σ F : Type*} [CommSemiring F] :
    IsConstPoly (0 : MvPolynomial σ F) :=
  MvPolynomial.vars_0

/-- Every scalar constant polynomial `MvPolynomial.C c` is constant. -/
@[simp]
theorem isConstPoly_C {σ F : Type*} [CommSemiring F] (c : F) :
    IsConstPoly (MvPolynomial.C c : MvPolynomial σ F) :=
  MvPolynomial.vars_C

/-- Over a nontrivial semiring, an indeterminate `MvPolynomial.X i` is never constant. -/
@[simp]
theorem isConstPoly_X {σ F : Type*} [CommSemiring F] [Nontrivial F] (i : σ) :
    ¬ IsConstPoly (MvPolynomial.X i : MvPolynomial σ F) := by
  rw [isConstPoly_def, MvPolynomial.vars_X]
  exact Finset.singleton_ne_empty i

/-- Over a field, a polynomial is a unit iff it is nonzero and constant. -/
theorem isUnit_iff_ne_zero_and_isConstPoly {σ F : Type*} [Field F] {f : MvPolynomial σ F} :
    IsUnit f ↔ f ≠ 0 ∧ IsConstPoly f := by
  classical
  rw [MvPolynomial.isUnit_iff, isConstPoly_iff_exists_C]
  constructor
  · rintro ⟨hu, hnil⟩
    have hf : f = MvPolynomial.C (f.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · have h0 : f.coeff m = 0 := isNilpotent_iff_eq_zero.mp (hnil m hm)
        simp [h0, Ne.symm hm]
    refine ⟨?_, f.coeff 0, hf⟩
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero] at hu
    exact not_isUnit_zero hu
  · rintro ⟨hf, c, rfl⟩
    have hc : c ≠ 0 := fun h ↦ hf (by rw [h, map_zero])
    exact ⟨by simpa using hc.isUnit, fun m hm ↦ by simp [Ne.symm hm]⟩

/-- A multivariate polynomial is multilinear if every variable has individual degree at most `1`. -/
@[expose] def IsMultilinearPoly {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  ∀ i : σ, f.degreeOf i ≤ 1

/-- Definitional unfolding of `IsMultilinearPoly`. -/
theorem isMultilinearPoly_def {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) :
    IsMultilinearPoly f ↔ ∀ i : σ, f.degreeOf i ≤ 1 :=
  Iff.rfl

private lemma isMultilinearPoly_zero {σ F : Type*} [CommSemiring F] :
    IsMultilinearPoly (0 : MvPolynomial σ F) := fun i ↦ by simp

lemma isMultilinearPoly_X {σ F : Type*} [CommSemiring F] (i : σ) :
    IsMultilinearPoly (MvPolynomial.X i : MvPolynomial σ F) := by
  intro j
  rcases subsingleton_or_nontrivial F with _ | _
  · simp [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ F) 0]
  · by_cases h : i = j
    · subst h; exact (MvPolynomial.degreeOf_X_self i).le
    · rw [MvPolynomial.degreeOf_X_of_ne (i := j) (j := i) (Ne.symm h)]; simp

private lemma isMultilinearPoly_add {σ F : Type*} [CommSemiring F] {p q : MvPolynomial σ F}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q) : IsMultilinearPoly (p + q) :=
  fun i ↦ (MvPolynomial.degreeOf_add_le i p q).trans (max_le (hp i) (hq i))

lemma isMultilinearPoly_sub {σ F : Type*} [CommRing F] {p q : MvPolynomial σ F}
    (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q) : IsMultilinearPoly (p - q) := by
  rw [sub_eq_add_neg]
  exact isMultilinearPoly_add hp fun i ↦ by simpa using hq i

lemma isMultilinearPoly_sum {σ F ι : Type*} [CommSemiring F] (s : Finset ι)
    (f : ι → MvPolynomial σ F) (hf : ∀ k ∈ s, IsMultilinearPoly (f k)) :
    IsMultilinearPoly (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isMultilinearPoly_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isMultilinearPoly_add (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma degreeOf_eq_zero_iff_notMem_vars {σ F : Type*} [CommSemiring F]
    (p : MvPolynomial σ F) (i : σ) : p.degreeOf i = 0 ↔ i ∉ p.vars := by
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero, not_not]

lemma isMultilinearPoly_mul_of_disjoint_vars {σ F : Type*} [CommSemiring F]
    {p q : MvPolynomial σ F} (hp : IsMultilinearPoly p) (hq : IsMultilinearPoly q)
    (hdisj : Disjoint p.vars q.vars) : IsMultilinearPoly (p * q) := by
  intro i
  refine (MvPolynomial.degreeOf_mul_le i p q).trans ?_
  by_cases hip : i ∈ p.vars
  · have hiq : i ∉ q.vars := Finset.disjoint_left.mp hdisj hip
    rw [(degreeOf_eq_zero_iff_notMem_vars q i).mpr hiq, add_zero]
    exact hp i
  · rw [(degreeOf_eq_zero_iff_notMem_vars p i).mpr hip, zero_add]
    exact hq i

/-- `f` depends semantically on variable `i` if some specialization of all other variables yields a
nonconstant univariate polynomial in `X i`. -/
@[expose] def DependsOnVar {σ F : Type*} [CommRing F] (f : MvPolynomial σ F) (i : σ) : Prop :=
  ∃ a : σ → F, ¬ IsConstPoly (MvPolynomial.specializeCompl {i} a f)

/-- Definitional unfolding of `DependsOnVar`. -/
theorem dependsOnVar_def {σ F : Type*} [CommRing F] (f : MvPolynomial σ F) (i : σ) :
    DependsOnVar f i ↔ ∃ a : σ → F, ¬ IsConstPoly (MvPolynomial.specializeCompl {i} a f) :=
  Iff.rfl

/-- The finite set of variables on which `f` semantically depends. -/
noncomputable def varSet {σ F : Type*} [CommRing F] [Fintype σ]
    (f : MvPolynomial σ F) : Finset σ := by
  classical
  exact Finset.univ.filter (DependsOnVar f)

/-- Definitional unfolding of `varSet`. -/
theorem varSet_def {σ F : Type*} [CommRing F] [Fintype σ] (f : MvPolynomial σ F)
    [DecidablePred (DependsOnVar f)] : varSet f = Finset.univ.filter (DependsOnVar f) := by
  unfold varSet
  convert rfl

@[simp]
theorem mem_varSet_iff {σ F : Type*} [CommRing F] [Fintype σ] (f : MvPolynomial σ F) (i : σ) :
    i ∈ varSet f ↔ DependsOnVar f i := by
  classical
  simp [varSet_def]

/-- An assignment `a : σ → F` is justifying for `f` if specializing all variables other than `i` to
`a` leaves a nonconstant polynomial for every variable `i` on which `f` depends. -/
@[expose] def IsJustifyingAssignment {σ F : Type*} [CommRing F] (f : MvPolynomial σ F) (a : σ → F) :
    Prop :=
  ∀ i : σ, DependsOnVar f i → ¬ IsConstPoly (MvPolynomial.specializeCompl {i} a f)

/-- Definitional unfolding of `IsJustifyingAssignment`. -/
theorem isJustifyingAssignment_def {σ F : Type*} [CommRing F] (f : MvPolynomial σ F) (a : σ → F) :
    IsJustifyingAssignment f a ↔
      ∀ i : σ, DependsOnVar f i → ¬ IsConstPoly (MvPolynomial.specializeCompl {i} a f) :=
  Iff.rfl

/-- A multivariate polynomial is decomposable if it factors as `g * h` for two nonconstant
polynomials `g` and `h` over disjoint variable sets. -/
@[expose] def IsDecomposablePoly {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  ∃ g h : MvPolynomial σ F, ¬ IsConstPoly g ∧ ¬ IsConstPoly h ∧ Disjoint g.vars h.vars ∧ f = g * h

/-- Definitional unfolding of `IsDecomposablePoly`. -/
theorem isDecomposablePoly_def {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) :
    IsDecomposablePoly f ↔
      ∃ g h : MvPolynomial σ F,
        ¬ IsConstPoly g ∧ ¬ IsConstPoly h ∧ Disjoint g.vars h.vars ∧ f = g * h :=
  Iff.rfl

/-- A multivariate polynomial is indecomposable if it is not decomposable. -/
@[expose] def IsIndecomposablePoly {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) : Prop :=
  ¬ IsDecomposablePoly f

/-- Definitional unfolding of `IsIndecomposablePoly`. -/
theorem isIndecomposablePoly_def {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F) :
    IsIndecomposablePoly f ↔ ¬ IsDecomposablePoly f :=
  Iff.rfl

/-- Over a field, every irreducible polynomial is indecomposable. -/
theorem IsIndecomposablePoly.of_irreducible {σ F : Type*} [Field F] {f : MvPolynomial σ F}
    (hf : Irreducible f) : IsIndecomposablePoly f := by
  rintro ⟨g, h, hg, hh, _, rfl⟩
  rcases hf.isUnit_or_isUnit rfl with hgu | hhu
  · exact hg (isUnit_iff_ne_zero_and_isConstPoly.mp hgu).2
  · exact hh (isUnit_iff_ne_zero_and_isConstPoly.mp hhu).2

/-- Over a field, every nonconstant multilinear indecomposable polynomial is irreducible. -/
theorem IsMultilinearPoly.irreducible_of_indecomposable {σ F : Type*} [Field F]
    {f : MvPolynomial σ F} (hmulti : IsMultilinearPoly f) (hconst : ¬ IsConstPoly f)
    (hindec : IsIndecomposablePoly f) : Irreducible f := by
  refine ⟨fun hu ↦ hconst (isUnit_iff_ne_zero_and_isConstPoly.mp hu).2, ?_⟩
  intro g h hgh
  have hf0 : f ≠ 0 := fun h0 ↦ hconst (h0 ▸ isConstPoly_zero)
  have hg0 : g ≠ 0 := fun h0 ↦ hf0 (by rw [hgh, h0, zero_mul])
  have hh0 : h ≠ 0 := fun h0 ↦ hf0 (by rw [hgh, h0, mul_zero])
  have hdisj : Disjoint g.vars h.vars := by
    rw [Finset.disjoint_left]
    intro i hig hih
    have hdeg := hmulti i
    rw [hgh, MvPolynomial.degreeOf_mul_eq hg0 hh0] at hdeg
    have h1 : 0 < g.degreeOf i :=
      Nat.pos_of_ne_zero (mt (degreeOf_eq_zero_iff_notMem_vars g i).mp (not_not.mpr hig))
    have h2 : 0 < h.degreeOf i :=
      Nat.pos_of_ne_zero (mt (degreeOf_eq_zero_iff_notMem_vars h i).mp (not_not.mpr hih))
    omega
  by_cases hg : IsConstPoly g
  · exact Or.inl (isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨hg0, hg⟩)
  · by_cases hh : IsConstPoly h
    · exact Or.inr (isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨hh0, hh⟩)
    · exact False.elim (hindec ⟨g, h, hg, hh, hdisj, hgh⟩)

lemma vars_subset_of_dvd {σ F : Type*} [Field F] {p g : MvPolynomial σ F}
    (hg : g ≠ 0) (hpg : p ∣ g) : p.vars ⊆ g.vars := by
  obtain ⟨r, rfl⟩ := hpg
  have hp0 : p ≠ 0 := fun h ↦ hg (by rw [h, zero_mul])
  have hr0 : r ≠ 0 := fun h ↦ hg (by rw [h, mul_zero])
  intro i hi
  by_contra hig
  have h1 : p.degreeOf i = 0 := by
    have hmul := MvPolynomial.degreeOf_mul_eq hp0 hr0 (n := i)
    rw [(degreeOf_eq_zero_iff_notMem_vars (p * r) i).mpr hig] at hmul
    omega
  exact (degreeOf_eq_zero_iff_notMem_vars p i).mp h1 hi

lemma vars_mul_of_field {σ F : Type*} [Field F] [DecidableEq σ] {p q : MvPolynomial σ F}
    (hp : p ≠ 0) (hq : q ≠ 0) : (p * q).vars = p.vars ∪ q.vars := by
  ext x
  simp only [Finset.mem_union]
  exact ⟨fun hx ↦ Finset.mem_union.mp (MvPolynomial.vars_mul p q hx),
    fun hx ↦ hx.elim
      (fun h ↦ vars_subset_of_dvd (mul_ne_zero hp hq) (dvd_mul_right p q) h)
      (fun h ↦ vars_subset_of_dvd (mul_ne_zero hp hq) (dvd_mul_left q p) h)⟩

lemma vars_specializeCompl_subset {σ F : Type*} [CommSemiring F] (s : Set σ)
    (a : σ → F) (f : MvPolynomial σ F) :
    (MvPolynomial.specializeCompl s a f).vars ⊆ f.vars ∧
      ((MvPolynomial.specializeCompl s a f).vars : Set σ) ⊆ s := by
  classical
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [f.as_sum, map_sum] at hj
    obtain ⟨m, hm, hmj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hj)
    rw [MvPolynomial.specializeCompl_monomial_eq_monomial] at hmj
    by_cases hc0 : f.coeff m * ∏ i ∈ m.support with i ∉ s, a i ^ m i = 0
    · rw [hc0, MvPolynomial.monomial_zero, MvPolynomial.vars_0] at hmj
      exact False.elim (Finset.notMem_empty j hmj)
    · rw [MvPolynomial.vars_monomial hc0, Finsupp.support_filter, Finset.mem_filter] at hmj
      exact (MvPolynomial.mem_vars_iff_mem_support j).mpr ⟨m, hm, hmj.1⟩
  · rw [← MvPolynomial.mem_supported]
    exact MvPolynomial.specializeCompl_mem_supported s a f

lemma specializeCompl_eq_C_eval_of_disjoint {σ F : Type*} [CommSemiring F] (s : Set σ)
    (a : σ → F) {g : MvPolynomial σ F} (h : Disjoint (g.vars : Set σ) s) :
    MvPolynomial.specializeCompl s a g = MvPolynomial.C (g.eval a) := by
  have hg : g ∈ MvPolynomial.supported F sᶜ :=
    MvPolynomial.mem_supported.mpr (Set.disjoint_left.mp h)
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨i, hi, rfl⟩
    rw [MvPolynomial.specializeCompl_X_of_notMem a hi, MvPolynomial.eval_X]
  · intro r
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.specializeCompl_C, MvPolynomial.eval_C]
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, map_add, map_add]
  · intro x y _ _ hx hy
    rw [map_mul, hx, hy, map_mul, map_mul]

lemma vars_rename_of_injective' {σ' σ F : Type*} [CommSemiring F] [DecidableEq σ]
    {ι : σ' → σ} (hι : Function.Injective ι) (q : MvPolynomial σ' F) :
    (MvPolynomial.rename ι q).vars = q.vars.image ι := by
  classical
  ext y
  simp only [Finset.mem_image]
  constructor
  · intro hy; exact Finset.mem_image.mp (MvPolynomial.vars_rename ι q hy)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hxm⟩ := (MvPolynomial.mem_vars_iff_mem_support x).mp hx
    refine (MvPolynomial.mem_vars_iff_mem_support (ι x)).mpr ⟨m.mapDomain ι, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_rename_mapDomain ι hι q m]
      exact MvPolynomial.mem_support_iff.mp hm
    · rw [Finsupp.mem_support_iff]
      simpa [hι] using Finsupp.mem_support_iff.mp hxm

/-- Restrict a multivariate polynomial on `σ` whose variables lie in `s : Finset σ` to a
polynomial on the subtype `s`. -/
noncomputable def restrictVars {σ F : Type*} [CommRing F] (s : Finset σ)
    (p : MvPolynomial σ F) : MvPolynomial s F := by
  classical
  exact if h : (p.vars : Set σ) ⊆ Set.range (Subtype.val : s → σ)
    then Classical.choose (MvPolynomial.exists_rename_eq_of_vars_subset_range
      p Subtype.val Subtype.val_injective h)
    else 0

lemma rename_restrictVars {σ F : Type*} [CommRing F] {s : Finset σ}
    {p : MvPolynomial σ F} (hp : (p.vars : Set σ) ⊆ Set.range (Subtype.val : s → σ)) :
    MvPolynomial.rename Subtype.val (restrictVars s p) = p := by
  classical
  rw [restrictVars]
  split_ifs
  exact Classical.choose_spec (MvPolynomial.exists_rename_eq_of_vars_subset_range
    p Subtype.val Subtype.val_injective hp)

lemma isIndecomposablePoly_rename_iff_of_injective {σ' σ F : Type*} [Field F]
    {ι : σ' → σ} (hι : Function.Injective ι) (q : MvPolynomial σ' F) :
    IsIndecomposablePoly (MvPolynomial.rename ι q) ↔ IsIndecomposablePoly q := by
  classical
  simp only [isIndecomposablePoly_def, isDecomposablePoly_def]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨G, H, hG, hH, hdisj, hGH⟩
    have hq0 : MvPolynomial.rename ι q ≠ 0 := by
      intro h0
      rw [h0] at hGH
      rcases mul_eq_zero.mp hGH.symm with rfl | rfl
      · exact hG isConstPoly_zero
      · exact hH isConstPoly_zero
    have hG0 : G ≠ 0 := fun h0 ↦ hq0 (by rw [hGH, h0, zero_mul])
    have hH0 : H ≠ 0 := fun h0 ↦ hq0 (by rw [hGH, h0, mul_zero])
    have hvars : (G.vars ∪ H.vars : Set σ) ⊆ Set.range ι := by
      rw [← Finset.coe_union, ← vars_mul_of_field hG0 hH0, ← hGH,
        vars_rename_of_injective' hι q]
      intro x hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨y, rfl⟩
    obtain ⟨g, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range G ι hι
      (Set.Subset.trans Set.subset_union_left hvars)
    obtain ⟨h, rfl⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range H ι hι
      (Set.Subset.trans Set.subset_union_right hvars)
    refine ⟨g, h, ?_, ?_, ?_, ?_⟩
    · intro hg
      obtain ⟨c, rfl⟩ := isConstPoly_iff_exists_C.mp hg
      exact hG (by rw [MvPolynomial.rename_C]; exact isConstPoly_C c)
    · intro hh
      obtain ⟨c, rfl⟩ := isConstPoly_iff_exists_C.mp hh
      exact hH (by rw [MvPolynomial.rename_C]; exact isConstPoly_C c)
    · rw [Finset.disjoint_left] at hdisj ⊢
      intro y hyg hyh
      exact hdisj (vars_rename_of_injective' hι g ▸ Finset.mem_image_of_mem ι hyg)
        (vars_rename_of_injective' hι h ▸ Finset.mem_image_of_mem ι hyh)
    · exact MvPolynomial.rename_injective ι hι (by simpa [map_mul] using hGH)
  · rintro ⟨g, h, hg, hh, hdisj, rfl⟩
    refine ⟨MvPolynomial.rename ι g, MvPolynomial.rename ι h, ?_, ?_, ?_, map_mul _ _ _⟩
    · intro hg'
      obtain ⟨c, hc⟩ := isConstPoly_iff_exists_C.mp hg'
      rw [← MvPolynomial.rename_C ι c] at hc
      exact hg (isConstPoly_iff_exists_C.mpr ⟨c, MvPolynomial.rename_injective ι hι hc⟩)
    · intro hh'
      obtain ⟨c, hc⟩ := isConstPoly_iff_exists_C.mp hh'
      rw [← MvPolynomial.rename_C ι c] at hc
      exact hh (isConstPoly_iff_exists_C.mpr ⟨c, MvPolynomial.rename_injective ι hι hc⟩)
    · rw [vars_rename_of_injective' hι g, vars_rename_of_injective' hι h,
        Finset.disjoint_image hι]
      exact hdisj

end AlgebraicPreliminaries

/-! ### 2. Justifying assignments, variable partitions, and Shpilka–Volkovich -/

section ShpilkaVolkovich

private noncomputable def singleVarEquiv {σ F : Type*} [Field F] [DecidableEq σ] (i : σ) :
    MvPolynomial σ F ≃ₐ[F] Polynomial (MvPolynomial {j : σ // j ≠ i} F) :=
  (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i})

private lemma optionEquivLeft_rename_some {α F : Type*} [CommSemiring F]
    (q : MvPolynomial α F) :
    MvPolynomial.optionEquivLeft F α (MvPolynomial.rename some q) = Polynomial.C q := by
  have h : (MvPolynomial.optionEquivLeft F α).toAlgHom.comp (MvPolynomial.rename some) =
      Polynomial.CAlgHom :=
    MvPolynomial.algHom_ext fun x ↦ by simp
  exact DFunLike.congr_fun h q

/-- Over an infinite field, a polynomial `f` depends semantically on `i` iff `i ∈ f.vars`. -/
theorem dependsOnVar_iff_mem_vars {σ F : Type*} [Field F] [Infinite F]
    (f : MvPolynomial σ F) (i : σ) : DependsOnVar f i ↔ i ∈ f.vars := by
  classical
  constructor
  · rintro ⟨a, ha⟩
    by_contra hi
    apply ha
    rw [isConstPoly_def, ← Finset.subset_empty]
    intro j hj
    obtain ⟨hjf, hjs⟩ := vars_specializeCompl_subset ({i} : Set σ) a f
    exact absurd (Set.mem_singleton_iff.mp (hjs hj) ▸ hjf hj) hi
  · intro hi
    let e := singleVarEquiv (F := F) i
    let p : Polynomial (MvPolynomial {j : σ // j ≠ i} F) := e f
    have hdeg : p.natDegree ≠ 0 := by
      intro h0
      have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hren : MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f =
          MvPolynomial.rename some (p.coeff 0) :=
        (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i}).injective
          (by simpa [p, e, singleVarEquiv, optionEquivLeft_rename_some] using hpC)
      have hf_eq : f = MvPolynomial.rename Subtype.val (p.coeff 0) := by
        calc
          f = MvPolynomial.rename (Equiv.optionSubtypeNe i)
              (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f) := by
            rw [MvPolynomial.rename_rename]
            simp
          _ = MvPolynomial.rename (Equiv.optionSubtypeNe i)
              (MvPolynomial.rename some (p.coeff 0)) := by
            rw [hren]
          _ = MvPolynomial.rename Subtype.val (p.coeff 0) := by
            rw [MvPolynomial.rename_rename]
            rfl
      rw [hf_eq] at hi
      obtain ⟨⟨j, hij⟩, _, hji⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hi)
      exact hij hji
    have hp0 : p ≠ 0 := fun h0 ↦ hdeg (by rw [h0, Polynomial.natDegree_zero])
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hex : ∃ a₀ : {j : σ // j ≠ i} → F, MvPolynomial.eval a₀ p.leadingCoeff ≠ 0 := by
      by_contra! hzero
      exact hlc (MvPolynomial.funext fun x ↦ by simpa using hzero x)
    obtain ⟨a₀, ha₀⟩ := hex
    let a : σ → F := fun j ↦ if h : j = i then 0 else a₀ ⟨j, h⟩
    refine ⟨a, fun hconst ↦ ?_⟩
    obtain ⟨c, hc⟩ := isConstPoly_iff_exists_C.mp hconst
    have hmap : (e (MvPolynomial.specializeCompl {i} a f)).map
        (MvPolynomial.eval a₀ : MvPolynomial {j : σ // j ≠ i} F →+* F) =
        p.map (MvPolynomial.eval a₀ : MvPolynomial {j : σ // j ≠ i} F →+* F) := by
      have h1 : (Polynomial.mapRingHom (MvPolynomial.eval a₀)).comp
          (e.toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom) =
          (Polynomial.mapRingHom (MvPolynomial.eval a₀)).comp e.toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [e, singleVarEquiv]
        · intro j
          by_cases hj : j = i
          · subst hj; simp [e, singleVarEquiv]
          · have hsym : (Equiv.optionSubtypeNe i).symm j = some ⟨j, hj⟩ :=
              (Equiv.optionSubtypeNe i).symm_apply_eq.mpr rfl
            have haj : a j = a₀ ⟨j, hj⟩ := by simp [a, hj]
            have hjmem : j ∉ ({i} : Set σ) := by simpa using hj
            have hL : ((e.toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom)
                (MvPolynomial.X j)).map (MvPolynomial.eval a₀) = Polynomial.C (a j) := by
              simp [e, singleVarEquiv, MvPolynomial.specializeCompl_X_of_notMem a hjmem]
            have hR : (e.toRingHom (MvPolynomial.X j)).map (MvPolynomial.eval a₀) =
                Polynomial.C (a₀ ⟨j, hj⟩) := by
              have heX : e (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := by
                change MvPolynomial.optionEquivLeft F _
                  (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe i).symm (MvPolynomial.X j)) = _
                rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsym,
                  MvPolynomial.optionEquivLeft_X_some]
              change (e (MvPolynomial.X j)).map (MvPolynomial.eval a₀) = _
              rw [heX, Polynomial.map_C, MvPolynomial.eval_X]
            change ((e.toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom)
                (MvPolynomial.X j)).map (MvPolynomial.eval a₀) =
              (e.toRingHom (MvPolynomial.X j)).map (MvPolynomial.eval a₀)
            rw [hL, hR, haj]
      exact DFunLike.congr_fun h1 f
    have hcoeff := congrArg (fun q : Polynomial F ↦ q.coeff p.natDegree) hmap
    have hec : e (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
      simp [e, singleVarEquiv]
    rw [hc, hec, Polynomial.map_C, Polynomial.coeff_C_of_ne_zero hdeg,
      Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hcoeff
    exact ha₀ hcoeff.symm

/-- Over an infinite field, `varSet f` coincides with `f.vars`. -/
@[simp]
theorem varSet_eq_vars {σ F : Type*} [Field F] [Infinite F] [Fintype σ]
    (f : MvPolynomial σ F) : varSet f = f.vars := by
  ext i
  rw [mem_varSet_iff, dependsOnVar_iff_mem_vars]

/-- Over an infinite field, `a` is a justifying assignment for `f` iff `specializeCompl {i} a f`
is nonconstant for every `i ∈ f.vars`. -/
theorem isJustifyingAssignment_iff_mem_vars {σ F : Type*} [Field F] [Infinite F]
    (f : MvPolynomial σ F) (a : σ → F) :
    IsJustifyingAssignment f a ↔
      ∀ i ∈ f.vars, ¬ IsConstPoly (MvPolynomial.specializeCompl {i} a f) := by
  simp only [isJustifyingAssignment_def, dependsOnVar_iff_mem_vars]

/-- A variable-disjoint indecomposable factorization of `f` consists of a nonzero scalar `c` and a
list `gs` of nonconstant indecomposable polynomials with pairwise disjoint variable sets such that
`f = C c * gs.prod`. -/
@[expose] def IsIndecomposableFactorization {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F)
    (c : F) (gs : List (MvPolynomial σ F)) : Prop :=
  c ≠ 0 ∧ (∀ g ∈ gs, ¬ IsConstPoly g ∧ IsIndecomposablePoly g) ∧
    gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.vars g₂.vars) ∧ f = MvPolynomial.C c * gs.prod

/-- Definitional unfolding of `IsIndecomposableFactorization`. -/
theorem isIndecomposableFactorization_def {σ F : Type*} [CommSemiring F] (f : MvPolynomial σ F)
    (c : F) (gs : List (MvPolynomial σ F)) :
    IsIndecomposableFactorization f c gs ↔
      c ≠ 0 ∧ (∀ g ∈ gs, ¬ IsConstPoly g ∧ IsIndecomposablePoly g) ∧
        gs.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.vars g₂.vars) ∧ f = MvPolynomial.C c * gs.prod :=
  Iff.rfl


end ShpilkaVolkovich

end Papers.arxiv_2504_06433
