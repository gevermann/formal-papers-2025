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

public import Papers.arxiv_2504_06433.IndecomposableFactors
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Fintype.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.Algebra.MvPolynomial.Variables

/-!
# Variable Partitions, Unique Indecomposable Factorization, and Shpilka–Volkovich Criterion

Formalizes variable partitions (`varPartition`, `varPartition_spec`), existence and uniqueness of
variable-disjoint indecomposable factorizations (`exists_indecomposable_factorization`,
`unique_indecomposable_factorization`), justifying assignments (`IsJustifyingAssignment`,
`exists_justifyingAssignment`), and the Shpilka–Volkovich factorization criterion
(`shpilka_volkovich`, `indecomposable_of_justifying_eval_eq_zero`).

## Source correspondence

- `main.tex` (`arXiv:2504.06433v1`): Section 2.1 and Section 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_06433

open Finset MvPolynomial

section ShpilkaVolkovich

private def varAdj {σ F : Type*} [Field F] (f : MvPolynomial σ F) (i j : σ) : Prop :=
  ∃ p ∈ UniqueFactorizationMonoid.factors f, i ∈ p.vars ∧ j ∈ p.vars

private def varEqv {σ F : Type*} [Field F] (f : MvPolynomial σ F) (i j : σ) : Prop :=
  Relation.EqvGen (varAdj f) i j

private lemma varEqv_equivalence {σ F : Type*} [Field F] (f : MvPolynomial σ F) :
    Equivalence (varEqv f) :=
  Relation.EqvGen.is_equivalence (varAdj f)

private noncomputable def varPart {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) (i : σ) : Finset σ := by
  classical
  exact Finset.univ.filter (varEqv f i)

private lemma mem_varPart_iff {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) (i j : σ) : j ∈ varPart f i ↔ varEqv f i j := by
  classical
  simp [varPart]

/-- The canonical partition of `Finset.univ : Finset σ` induced by the variable sets of the
indecomposable factors of `f`, extended by singletons `{i}` for `i ∉ varSet f`. -/
noncomputable def varPartition {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) : Finset (Finset σ) := by
  classical
  exact Finset.univ.image (varPart f)

private lemma mem_varPartition_iff {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) (B : Finset σ) :
    B ∈ varPartition f ↔ ∃ i : σ, B = varPart f i := by
  classical
  rw [varPartition, Finset.mem_image]
  exact ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi.symm⟩⟩

private lemma varPartition_biUnion {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) : (varPartition f).biUnion id = Finset.univ := by
  classical
  ext i
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨varPart f i, (mem_varPartition_iff f _).mpr ⟨i, rfl⟩,
    (mem_varPart_iff f i i).mpr ((varEqv_equivalence f).refl i)⟩

private lemma varPartition_pairwiseDisjoint {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) : (varPartition f : Set (Finset σ)).PairwiseDisjoint id := by
  classical
  intro B₁ hB₁ B₂ hB₂ hne
  obtain ⟨i₁, rfl⟩ := (mem_varPartition_iff f B₁).mp hB₁
  obtain ⟨i₂, rfl⟩ := (mem_varPartition_iff f B₂).mp hB₂
  rw [Function.onFun, id_eq, Finset.disjoint_left]
  intro k hk₁ hk₂
  dsimp at hk₁ hk₂
  rw [mem_varPart_iff] at hk₁ hk₂
  apply hne
  ext x
  simp only [mem_varPart_iff]
  have h12 : varEqv f i₁ i₂ := (varEqv_equivalence f).trans hk₁ ((varEqv_equivalence f).symm hk₂)
  exact ⟨fun h ↦ (varEqv_equivalence f).trans ((varEqv_equivalence f).symm h12) h,
    fun h ↦ (varEqv_equivalence f).trans h12 h⟩

private lemma varPartition_nonempty {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) : ∀ B ∈ varPartition f, B.Nonempty := by
  intro B hB
  obtain ⟨i, rfl⟩ := (mem_varPartition_iff f B).mp hB
  exact ⟨i, (mem_varPart_iff f i i).mpr ((varEqv_equivalence f).refl i)⟩

private lemma varEqv_mem_vars_iff {σ F : Type*} [Field F] {f : MvPolynomial σ F} (hf : f ≠ 0)
    {i j : σ} (hij : varEqv f i j) : i ∈ f.vars ↔ j ∈ f.vars := by
  change Relation.EqvGen (varAdj f) i j at hij
  induction hij with
  | rel x y hxy =>
    obtain ⟨p, hp, hx, hy⟩ := hxy
    have hpf : p ∣ f :=
      (Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hf).dvd
    exact ⟨fun _ ↦ vars_subset_of_dvd hf hpf hy, fun _ ↦ vars_subset_of_dvd hf hpf hx⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma varEqv_eq_of_notMem_vars {σ F : Type*} [Field F] {f : MvPolynomial σ F}
    {a b : σ} (hab : varEqv f a b) (ha : a ∉ f.vars) : a = b := by
  classical
  change Relation.EqvGen (varAdj f) a b at hab
  revert ha
  induction hab with
  | rel x y hxy =>
    intro hx
    obtain ⟨p, hp, hxp, _⟩ := hxy
    by_cases hf : f = 0
    · simp [hf] at hp
    · exact False.elim (hx (vars_subset_of_dvd hf
        ((Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hf).dvd) hxp))
  | refl _ => intro _; rfl
  | symm x y hxy ih =>
    intro hy
    by_cases hx : x ∈ f.vars
    · exact False.elim (hy ((varEqv_mem_vars_iff (fun hf ↦ by
        rw [hf, MvPolynomial.vars_0] at hx; exact Finset.notMem_empty x hx) hxy).mp hx))
    · exact (ih hx).symm
  | trans x y z _ _ ih₁ ih₂ =>
    intro hx
    have hxy := ih₁ hx
    exact hxy.trans (ih₂ (hxy ▸ hx))

private lemma varPart_eq_singleton_of_notMem_vars {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) {i : σ} (hi : i ∉ f.vars) : varPart f i = {i} := by
  classical
  ext j
  rw [mem_varPart_iff, Finset.mem_singleton, eq_comm]
  exact ⟨fun hij ↦ varEqv_eq_of_notMem_vars hij hi,
    fun h ↦ h ▸ (varEqv_equivalence f).refl i⟩

private lemma factor_vars_nonempty {σ F : Type*} [Field F] {f p : MvPolynomial σ F}
    (hp : p ∈ UniqueFactorizationMonoid.factors f) : p.vars.Nonempty := by
  have hirr := UniqueFactorizationMonoid.irreducible_of_factor p hp
  by_contra hempty
  have hempty' : p.vars = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
  exact hirr.not_isUnit (isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨hirr.ne_zero, hempty'⟩)

private lemma factor_vars_subset_unique_part {σ F : Type*} [Field F] [Fintype σ]
    (f : MvPolynomial σ F) {p : MvPolynomial σ F}
    (hp : p ∈ UniqueFactorizationMonoid.factors f) :
    ∃! B ∈ varPartition f, p.vars ⊆ B := by
  classical
  obtain ⟨i, hi⟩ := factor_vars_nonempty hp
  have hB₀ : varPart f i ∈ varPartition f := (mem_varPartition_iff f _).mpr ⟨i, rfl⟩
  have hsub : p.vars ⊆ varPart f i := fun j hj ↦
    (mem_varPart_iff f i j).mpr (Relation.EqvGen.rel i j ⟨p, hp, hi, hj⟩)
  refine ⟨varPart f i, ⟨hB₀, hsub⟩, ?_⟩
  rintro B ⟨hB, hsubB⟩
  by_contra hne
  exact Finset.disjoint_left.mp (varPartition_pairwiseDisjoint f hB hB₀ hne) (hsubB hi) (hsub hi)

private lemma associated_iff_exists_C_mul {σ F : Type*} [Field F] {p q : MvPolynomial σ F} :
    Associated p q ↔ ∃ c : F, c ≠ 0 ∧ q = MvPolynomial.C c * p := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨hu0, hconst⟩ := isUnit_iff_ne_zero_and_isConstPoly.mp u.isUnit
    obtain ⟨c, hc⟩ := isConstPoly_iff_exists_C.mp hconst
    exact ⟨c, fun h ↦ hu0 (by rw [hc, h, map_zero]), by rw [← hu, ← hc, mul_comm]⟩
  · rintro ⟨c, hc, hq⟩
    have hu : IsUnit (MvPolynomial.C c : MvPolynomial σ F) :=
      isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨by simpa using hc, isConstPoly_C c⟩
    exact ⟨hu.unit, by rw [hq, mul_comm, IsUnit.unit_spec]⟩

private lemma vars_eq_of_associated {σ F : Type*} [Field F]
    {p q : MvPolynomial σ F} (h : Associated p q) : p.vars = q.vars := by
  classical
  obtain ⟨c, hc0, rfl⟩ := associated_iff_exists_C_mul.mp h
  by_cases hp : p = 0
  · subst hp; simp
  · rw [vars_mul_of_field (MvPolynomial.C_ne_zero.mpr hc0) hp,
      MvPolynomial.vars_C, Finset.empty_union]

lemma multiset_prod_ne_zero_of_ne_zero {α : Type*} [CommRing α] [IsDomain α]
    (M : Multiset α) (hM : ∀ x ∈ M, x ≠ 0) : M.prod ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    rw [Multiset.prod_cons]
    exact mul_ne_zero (hM a (Multiset.mem_cons_self a M))
      (ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx))

lemma mem_vars_multiset_prod_iff {σ F : Type*} [Field F]
    (M : Multiset (MvPolynomial σ F)) (hM : ∀ p ∈ M, p ≠ 0) (i : σ) :
    i ∈ M.prod.vars ↔ ∃ p ∈ M, i ∈ p.vars := by
  classical
  induction M using Multiset.induction_on with
  | empty => simp
  | cons p M ih =>
    have hp : p ≠ 0 := hM p (Multiset.mem_cons_self p M)
    have hM' : ∀ q ∈ M, q ≠ 0 := fun q hq ↦ hM q (Multiset.mem_cons_of_mem hq)
    rw [Multiset.prod_cons, vars_mul_of_field hp (multiset_prod_ne_zero_of_ne_zero M hM'),
      Finset.mem_union, ih hM']
    simp

private noncomputable def partPoly {σ F : Type*} [Field F]
    (f : MvPolynomial σ F) (B : Finset σ) : MvPolynomial σ F := by
  classical
  exact ((UniqueFactorizationMonoid.factors f).filter
    (fun p : MvPolynomial σ F ↦ p.vars ⊆ B)).prod

private lemma prod_partPoly_associated {σ F : Type*} [Field F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f ≠ 0) :
    Associated (∏ B ∈ varPartition f, partPoly f B) f := by
  classical
  let P : Multiset (MvPolynomial σ F) → Prop := fun M ↦
    (∀ p ∈ M, p ∈ UniqueFactorizationMonoid.factors f) →
      (∏ B ∈ varPartition f, (M.filter (fun p : MvPolynomial σ F ↦ p.vars ⊆ B)).prod) = M.prod
  have hP : P (UniqueFactorizationMonoid.factors f) := by
    refine Multiset.induction_on (UniqueFactorizationMonoid.factors f) (fun _ ↦ by simp) ?_
    intro p M ih hpM
    have hp : p ∈ UniqueFactorizationMonoid.factors f := hpM p (Multiset.mem_cons_self p M)
    obtain ⟨B₀, ⟨hB₀, hsub₀⟩, huniq⟩ := factor_vars_subset_unique_part f hp
    have hterm : ∀ B ∈ varPartition f,
        ((p ::ₘ M).filter (fun q : MvPolynomial σ F ↦ q.vars ⊆ B)).prod =
          (if B = B₀ then p else 1) *
            (M.filter (fun q : MvPolynomial σ F ↦ q.vars ⊆ B)).prod := by
      intro B hB
      by_cases hBB₀ : B = B₀
      · subst hBB₀
        rw [Multiset.filter_cons_of_pos M hsub₀, Multiset.prod_cons, ite_eq_left rfl]
      · have hnsub : ¬ (p.vars ⊆ B) := fun hsub ↦ hBB₀ (huniq B ⟨hB, hsub⟩)
        rw [Multiset.filter_cons_of_neg M hnsub, ite_eq_right hBB₀, one_mul]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib,
      ih fun q hq ↦ hpM q (Multiset.mem_cons_of_mem hq), Multiset.prod_cons]
    congr 1
    rw [← Finset.mul_prod_erase (varPartition f) (fun x ↦ if x = B₀ then p else 1) hB₀,
      ite_eq_left rfl,
      Finset.prod_eq_one fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1, mul_one]
  have hprod : (∏ B ∈ varPartition f, partPoly f B) = (UniqueFactorizationMonoid.factors f).prod :=
    hP fun _ h ↦ h
  exact hprod ▸ UniqueFactorizationMonoid.factors_prod hf

private lemma partPoly_ne_zero {σ F : Type*} [Field F]
    (f : MvPolynomial σ F) (B : Finset σ) : partPoly f B ≠ 0 := by
  classical
  refine multiset_prod_ne_zero_of_ne_zero _ ?_
  intro p hp
  exact (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero

private lemma vars_partPoly_subset {σ F : Type*} [Field F]
    (f : MvPolynomial σ F) (B : Finset σ) : (partPoly f B).vars ⊆ B := by
  classical
  intro j hj
  rw [partPoly, mem_vars_multiset_prod_iff _ fun p hp ↦
    (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero] at hj
  obtain ⟨p, hp, hjp⟩ := hj
  exact (Multiset.mem_filter.mp hp).2 hjp

private lemma vars_partPoly_eq {σ F : Type*} [Field F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f ≠ 0) {B : Finset σ} (hB : B ∈ varPartition f)
    (hBf : B ⊆ f.vars) : (partPoly f B).vars = B := by
  classical
  refine Finset.Subset.antisymm (vars_partPoly_subset f B) fun j hj ↦ ?_
  have hjf : j ∈ f.vars := hBf hj
  have hprod_vars : ((UniqueFactorizationMonoid.factors f).prod).vars = f.vars := by
    obtain ⟨c, hc0, hfc⟩ :=
      associated_iff_exists_C_mul.mp (UniqueFactorizationMonoid.factors_prod hf)
    have h1 : (UniqueFactorizationMonoid.factors f).prod ≠ 0 :=
      multiset_prod_ne_zero_of_ne_zero _ fun p hp ↦
        (UniqueFactorizationMonoid.irreducible_of_factor p hp).ne_zero
    conv_rhs => rw [hfc]
    rw [vars_mul_of_field (by simpa using hc0) h1, MvPolynomial.vars_C, Finset.empty_union]
  rw [← hprod_vars, mem_vars_multiset_prod_iff _ fun p hp ↦
    (UniqueFactorizationMonoid.irreducible_of_factor p hp).ne_zero] at hjf
  obtain ⟨p, hpM, hjp⟩ := hjf
  obtain ⟨B', ⟨hB', hsub'⟩, _⟩ := factor_vars_subset_unique_part f hpM
  have hBB' : B = B' := by
    by_contra hne
    exact Finset.disjoint_left.mp (varPartition_pairwiseDisjoint f hB hB' hne) hj (hsub' hjp)
  subst hBB'
  exact vars_subset_of_dvd (partPoly_ne_zero f B)
    (Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hpM, hsub'⟩)) hjp

private lemma partPoly_indecomposable {σ F : Type*} [Field F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f ≠ 0) {B : Finset σ} (hB : B ∈ varPartition f)
    (hBf : B ⊆ f.vars) : IsIndecomposablePoly (partPoly f B) := by
  classical
  rintro ⟨u, v, hu, hv, huv, heq⟩
  have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ isConstPoly_zero)
  have hv0 : v ≠ 0 := fun h0 ↦ hv (h0 ▸ isConstPoly_zero)
  have hvars_uv : u.vars ∪ v.vars = B := by
    rw [← vars_mul_of_field hu0 hv0, ← heq, vars_partPoly_eq hf hB hBf]
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hu
  obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hv
  have hxB : x ∈ B := hvars_uv ▸ Finset.mem_union_left _ hx
  have hyB : y ∈ B := hvars_uv ▸ Finset.mem_union_right _ hy
  obtain ⟨i, rfl⟩ := (mem_varPartition_iff f B).mp hB
  rw [mem_varPart_iff] at hxB hyB
  have hxy : varEqv f x y := (varEqv_equivalence f).trans ((varEqv_equivalence f).symm hxB) hyB
  have hinv : ∀ a b : σ, varEqv f a b → a ∈ varPart f i → (a ∈ u.vars ↔ b ∈ u.vars) := by
    intro a b hab
    change Relation.EqvGen (varAdj f) a b at hab
    induction hab with
    | rel a' b' hr =>
      intro ha'B
      obtain ⟨p, hpM, ha', hb'⟩ := hr
      obtain ⟨B', ⟨hB', hsub'⟩, _⟩ := factor_vars_subset_unique_part f hpM
      have hBB' : varPart f i = B' := by
        by_contra hne
        exact Finset.disjoint_left.mp
          (varPartition_pairwiseDisjoint f ((mem_varPartition_iff f _).mpr ⟨i, rfl⟩) hB' hne)
          ha'B (hsub' ha')
      have hp_dvd : p ∣ u * v :=
        heq ▸ Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨hpM, hBB' ▸ hsub'⟩)
      have hp_prime : Prime p :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_factor p hpM)
      rcases hp_prime.dvd_or_dvd hp_dvd with hpu | hpv
      · have hsubu := vars_subset_of_dvd hu0 hpu
        simp [hsubu ha', hsubu hb']
      · have hsubv := vars_subset_of_dvd hv0 hpv
        simp [Finset.disjoint_right.mp huv (hsubv ha'),
          Finset.disjoint_right.mp huv (hsubv hb')]
    | refl _ => intro _; rfl
    | symm a' b' hab ih =>
      intro hb'B
      have ha'B : a' ∈ varPart f i := (mem_varPart_iff f i a').mpr
        ((varEqv_equivalence f).trans ((mem_varPart_iff f i b').mp hb'B)
          ((varEqv_equivalence f).symm hab))
      exact (ih ha'B).symm
    | trans a' b' c' hab hbc iha ihb =>
      intro ha'B
      have hb'B : b' ∈ varPart f i :=
        (mem_varPart_iff f i b').mpr
          ((varEqv_equivalence f).trans ((mem_varPart_iff f i a').mp ha'B) hab)
      exact (iha ha'B).trans (ihb hb'B)
  exact Finset.disjoint_left.mp huv
    ((hinv x y hxy ((mem_varPart_iff f i x).mpr hxB)).mp hx) hy

private lemma partPoly_eq_one_of_not_subset_vars {σ F : Type*} [Field F] [Fintype σ]
    {f : MvPolynomial σ F} (hf : f ≠ 0) {B : Finset σ} (hB : B ∈ varPartition f)
    (hnBf : ¬ (B ⊆ f.vars)) : (∃ i ∉ f.vars, B = {i}) ∧ partPoly f B = 1 := by
  classical
  obtain ⟨i, rfl⟩ := (mem_varPartition_iff f B).mp hB
  have hi : i ∉ f.vars := fun hif ↦
    hnBf fun j hj ↦ (varEqv_mem_vars_iff hf ((mem_varPart_iff f i j).mp hj)).mp hif
  have hsing : varPart f i = {i} := varPart_eq_singleton_of_notMem_vars f hi
  refine ⟨⟨i, hi, hsing⟩, ?_⟩
  rw [partPoly, hsing]
  have hempty : (UniqueFactorizationMonoid.factors f).filter
      (fun p : MvPolynomial σ F ↦ p.vars ⊆ {i}) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp hsub
    have hpf : p ∣ f :=
      (Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hf).dvd
    obtain ⟨j, hj⟩ := factor_vars_nonempty hp
    exact hi ((Finset.mem_singleton.mp (hsub hj)) ▸ vars_subset_of_dvd hf hpf hj)
  rw [hempty, Multiset.prod_zero]

private lemma exists_indecomposable_factorization_finite {σ F : Type*} [Field F] [Finite σ]
    {f : MvPolynomial σ F} (hf : f ≠ 0) :
    ∃ (c : F) (gs : List (MvPolynomial σ F)), IsIndecomposableFactorization f c gs := by
  classical
  have := Fintype.ofFinite σ
  let parts := (varPartition f).filter fun B ↦ B ⊆ f.vars
  have hprod_eq : ∏ B ∈ varPartition f, partPoly f B = ∏ B ∈ parts, partPoly f B := by
    rw [← Finset.prod_filter_mul_prod_filter_not (varPartition f) (fun B ↦ B ⊆ f.vars),
      Finset.prod_eq_one fun B hB ↦
        (partPoly_eq_one_of_not_subset_vars hf (Finset.mem_filter.mp hB).1
          (Finset.mem_filter.mp hB).2).2,
      mul_one]
  obtain ⟨c, hc0, hfc⟩ := associated_iff_exists_C_mul.mp (prod_partPoly_associated hf)
  have hprod_list : ∏ B ∈ parts, partPoly f B = (parts.toList.map (partPoly f)).prod := by
    rw [Finset.prod_eq_multiset_prod, ← parts.coe_toList, Multiset.map_coe, Multiset.prod_coe]
  rw [hprod_eq, hprod_list] at hfc
  refine ⟨c, parts.toList.map (partPoly f), hc0, ?_, ?_, hfc⟩
  · intro g hg
    obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hg
    rw [Finset.mem_toList, Finset.mem_filter] at hB
    refine ⟨?_, partPoly_indecomposable hf hB.1 hB.2⟩
    intro hconst
    obtain ⟨i, hi⟩ := varPartition_nonempty f B hB.1
    rw [isConstPoly_def, vars_partPoly_eq hf hB.1 hB.2] at hconst
    exact Finset.notMem_empty i (hconst ▸ hi)
  · rw [List.pairwise_map]
    refine (parts.nodup_toList).imp_of_mem fun {B₁ B₂} hB₁ hB₂ hne ↦ ?_
    rw [Finset.mem_toList, Finset.mem_filter] at hB₁ hB₂
    rw [vars_partPoly_eq hf hB₁.1 hB₁.2, vars_partPoly_eq hf hB₂.1 hB₂.2]
    exact varPartition_pairwiseDisjoint f hB₁.1 hB₂.1 hne

/-- Every nonzero polynomial `f : MvPolynomial σ F` over a field admits a variable-disjoint
indecomposable factorization `f = C c * gs.prod`. -/
theorem exists_indecomposable_factorization {σ F : Type*} [Field F]
    {f : MvPolynomial σ F} (hf : f ≠ 0) :
    ∃ (c : F) (gs : List (MvPolynomial σ F)), IsIndecomposableFactorization f c gs := by
  classical
  obtain ⟨s, f', rfl⟩ := MvPolynomial.exists_finset_rename f
  have hf' : f' ≠ 0 := fun h ↦ hf (by rw [h, map_zero])
  obtain ⟨c, gs', hc0, hgs', hdisj', hprod'⟩ :=
    exists_indecomposable_factorization_finite hf'
  refine ⟨c, gs'.map (MvPolynomial.rename Subtype.val), hc0, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    refine ⟨?_, (isIndecomposablePoly_rename_iff_of_injective Subtype.val_injective g').mpr
      (hgs' g' hg').2⟩
    intro hconst
    rw [isConstPoly_def, vars_rename_of_injective' Subtype.val_injective,
      Finset.image_eq_empty] at hconst
    exact (hgs' g' hg').1 hconst
  · rw [List.pairwise_map]
    refine hdisj'.imp_of_mem fun {g₁ g₂} _ _ hd ↦ ?_
    rw [vars_rename_of_injective' Subtype.val_injective,
      vars_rename_of_injective' Subtype.val_injective,
      Finset.disjoint_image Subtype.val_injective]
    exact hd
  · rw [hprod', map_mul, MvPolynomial.rename_C, map_list_prod]

private lemma multiset_rel_filter_of_respects {α : Type*} {r : α → α → Prop}
    (P : α → Prop) [DecidablePred P] (hP : ∀ {a b}, r a b → (P a ↔ P b))
    {s t : Multiset α} (hst : Multiset.Rel r s t) :
    Multiset.Rel r (s.filter P) (t.filter P) := by
  induction hst with
  | zero => simp
  | @cons a b s t hab _ ih =>
    by_cases ha : P a
    · have hb : P b := (hP hab).mp ha
      rw [Multiset.filter_cons_of_pos s ha, Multiset.filter_cons_of_pos t hb]
      exact Multiset.Rel.cons hab ih
    · have hb : ¬ P b := fun h ↦ ha ((hP hab).mpr h)
      rw [Multiset.filter_cons_of_neg s ha, Multiset.filter_cons_of_neg t hb]
      exact ih

private lemma prime_dvd_list_prod {α : Type*} [CommRing α] {p : α} (hp : Prime p)
    {l : List α} (hl : p ∣ l.prod) : ∃ a ∈ l, p ∣ a := by
  induction l with
  | nil => simp only [List.prod_nil] at hl; exact False.elim (hp.not_isUnit (isUnit_of_dvd_one hl))
  | cons a l ih =>
    rw [List.prod_cons] at hl
    rcases hp.dvd_or_dvd hl with hpa | hpl
    · exact ⟨a, List.mem_cons_self .., hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hpl; exact ⟨b, List.mem_cons_of_mem _ hb, hpb⟩

private lemma prime_dvd_multiset_prod {α : Type*} [CommRing α] {p : α} (hp : Prime p)
    {m : Multiset α} (hm : p ∣ m.prod) : ∃ a ∈ m, p ∣ a := by
  induction m using Multiset.induction_on with
  | empty =>
    simp only [Multiset.prod_zero] at hm
    exact False.elim (hp.not_isUnit (isUnit_of_dvd_one hm))
  | cons a m ih =>
    rw [Multiset.prod_cons] at hm
    rcases hp.dvd_or_dvd hm with hpa | hpm
    · exact ⟨a, Multiset.mem_cons_self a m, hpa⟩
    · obtain ⟨b, hb, hpb⟩ := ih hpm; exact ⟨b, Multiset.mem_cons_of_mem hb, hpb⟩

private lemma indecomposable_factor_vars_eq {σ F : Type*} [Field F] [Fintype σ]
    {f : MvPolynomial σ F} {c : F} {gs : List (MvPolynomial σ F)}
    (hfac : IsIndecomposableFactorization f c gs) {g : MvPolynomial σ F} (hg : g ∈ gs) :
    g.vars ∈ varPartition f ∧ g.vars ⊆ f.vars := by
  classical
  rcases hfac with ⟨hc0, hgs, hdisj, hf_eq⟩
  have hg_prop := hgs g hg
  have hg0 : g ≠ 0 := fun h0 ↦ hg_prop.1 (h0 ▸ isConstPoly_zero)
  have hgs_ne : ∀ g' ∈ gs, g' ≠ 0 := fun g' hg' h0 ↦ (hgs g' hg').1 (h0 ▸ isConstPoly_zero)
  have hC0 : (MvPolynomial.C c : MvPolynomial σ F) ≠ 0 := by simpa using hc0
  have hf0 : f ≠ 0 := hf_eq ▸ mul_ne_zero hC0 (List.prod_ne_zero (fun h0 ↦ hgs_ne 0 h0 rfl))
  have hgf : g ∣ f := hf_eq ▸ dvd_mul_of_dvd_right (List.dvd_prod hg) _
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hg_prop.1
  let B := varPart f x
  have hB : B ∈ varPartition f := (mem_varPartition_iff f B).mpr ⟨x, rfl⟩
  have hBf : B ⊆ f.vars := fun y hy ↦
    (varEqv_mem_vars_iff hf0 ((mem_varPart_iff f x y).mp hy)).mp (vars_subset_of_dvd hf0 hgf hx)
  have hinv : ∀ a b : σ, varEqv f a b → (a ∈ g.vars ↔ b ∈ g.vars) := by
    intro a b hab
    change Relation.EqvGen (varAdj f) a b at hab
    induction hab with
    | rel a' b' hr =>
      obtain ⟨p, hpM, ha', hb'⟩ := hr
      have hp_dvd : p ∣ MvPolynomial.C c * gs.prod :=
        hf_eq ▸ (Multiset.dvd_prod hpM).trans (UniqueFactorizationMonoid.factors_prod hf0).dvd
      have hp_prime : Prime p :=
        UniqueFactorizationMonoid.irreducible_iff_prime.mp
          (UniqueFactorizationMonoid.irreducible_of_factor p hpM)
      rcases hp_prime.dvd_or_dvd hp_dvd with hpc | hpprod
      · exact False.elim (hp_prime.not_isUnit
          (isUnit_of_dvd_unit hpc (isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨hC0, isConstPoly_C c⟩)))
      · obtain ⟨g', hg', hpg'⟩ := prime_dvd_list_prod hp_prime hpprod
        have hsub' := vars_subset_of_dvd (hgs_ne g' hg') hpg'
        by_cases hgg' : g' = g
        · subst hgg'; simp [hsub' ha', hsub' hb']
        · have hd := hdisj.forall hg hg' (Ne.symm hgg')
          simp [Finset.disjoint_right.mp hd (hsub' ha'), Finset.disjoint_right.mp hd (hsub' hb')]
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hBg : B ⊆ g.vars := fun y hy ↦ (hinv x y ((mem_varPart_iff f x y).mp hy)).mp hx
  have hgB : g.vars = B := by
    refine Finset.Subset.antisymm (fun y hy ↦ ?_) hBg
    by_contra hyB
    let B' := varPart f y
    have hB' : B' ∈ varPartition f := (mem_varPartition_iff f B').mpr ⟨y, rfl⟩
    have hBB' : B ≠ B' := fun h ↦ hyB (h ▸ (mem_varPart_iff f y y).mpr
      ((varEqv_equivalence f).refl y))
    have hB'g : B' ⊆ g.vars := fun z hz ↦ (hinv y z ((mem_varPart_iff f y z).mp hz)).mp hy
    let M₁ := (UniqueFactorizationMonoid.factors g).filter (fun p : MvPolynomial σ F ↦ p.vars ⊆ B)
    let M₂ := (UniqueFactorizationMonoid.factors g).filter
      (fun p : MvPolynomial σ F ↦ ¬ (p.vars ⊆ B))
    have hsplit_g : Associated (M₁.prod * M₂.prod) g := by
      rw [← Multiset.prod_add,
        Multiset.filter_add_not (fun p : MvPolynomial σ F ↦ p.vars ⊆ B)]
      exact UniqueFactorizationMonoid.factors_prod hg0
    obtain ⟨α, hα0, hg_eq⟩ := associated_iff_exists_C_mul.mp hsplit_g
    rw [← mul_assoc] at hg_eq
    have hM1_ne : M₁.prod ≠ 0 := multiset_prod_ne_zero_of_ne_zero _ fun p hp ↦
      (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero
    have hM2_ne : M₂.prod ≠ 0 := multiset_prod_ne_zero_of_ne_zero _ fun p hp ↦
      (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero
    have hCα_ne : (MvPolynomial.C α : MvPolynomial σ F) ≠ 0 := by simpa using hα0
    have hvars1 : (MvPolynomial.C α * M₁.prod).vars ⊆ B := by
      rw [vars_mul_of_field hCα_ne hM1_ne, MvPolynomial.vars_C, Finset.empty_union]
      intro z hz
      rw [mem_vars_multiset_prod_iff _ fun p hp ↦
        (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero]
        at hz
      obtain ⟨p, hp, hzp⟩ := hz
      exact (Multiset.mem_filter.mp hp).2 hzp
    have hdisj2 : Disjoint M₂.prod.vars B := by
      rw [Finset.disjoint_left]
      intro z hz2 hzB
      rw [mem_vars_multiset_prod_iff _ fun p hp ↦
        (UniqueFactorizationMonoid.irreducible_of_factor p (Multiset.mem_filter.mp hp).1).ne_zero]
        at hz2
      obtain ⟨p, hpM2, hzp⟩ := hz2
      have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p
        (Multiset.mem_filter.mp hpM2).1
      have hp_dvd : p ∣ (UniqueFactorizationMonoid.factors f).prod :=
        (UniqueFactorizationMonoid.factors_prod hf0).dvd_iff_dvd_right.mpr
          ((Multiset.dvd_prod (Multiset.mem_filter.mp hpM2).1).trans
            ((UniqueFactorizationMonoid.factors_prod hg0).dvd.trans hgf))
      obtain ⟨q, hqM, hpq⟩ := prime_dvd_multiset_prod
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr) hp_dvd
      have hpp' : Associated p q :=
        (((UniqueFactorizationMonoid.irreducible_of_factor q hqM).dvd_iff.mp hpq).resolve_left
          hp_irr.not_isUnit).symm
      have hpvars : q.vars = p.vars := (vars_eq_of_associated hpp').symm
      obtain ⟨B'', ⟨hB'', hsub''⟩, _⟩ := factor_vars_subset_unique_part _ hqM
      have hne'' : B'' ≠ B := fun h ↦ (Multiset.mem_filter.mp hpM2).2 (hpvars ▸ h ▸ hsub'')
      exact Finset.disjoint_left.mp (varPartition_pairwiseDisjoint _ hB'' hB hne'')
        (hsub'' (hpvars ▸ hzp)) hzB
    have hvars_eq : (MvPolynomial.C α * M₁.prod).vars ∪ M₂.prod.vars = g.vars := by
      rw [← vars_mul_of_field (mul_ne_zero hCα_ne hM1_ne) hM2_ne, ← hg_eq]
    have hx1 : x ∈ (MvPolynomial.C α * M₁.prod).vars :=
      (Finset.mem_union.mp (hvars_eq ▸ hBg ((mem_varPart_iff f x x).mpr
        ((varEqv_equivalence f).refl x)))).resolve_right fun hx2 ↦
        Finset.disjoint_left.mp hdisj2 hx2
          ((mem_varPart_iff f x x).mpr ((varEqv_equivalence f).refl x))
    have hy2 : y ∈ M₂.prod.vars :=
      (Finset.mem_union.mp (hvars_eq ▸ hB'g ((mem_varPart_iff f y y).mpr
        ((varEqv_equivalence f).refl y)))).resolve_left fun hy1 ↦
        Finset.disjoint_left.mp (varPartition_pairwiseDisjoint _ hB hB' hBB') (hvars1 hy1)
          ((mem_varPart_iff f y y).mpr ((varEqv_equivalence f).refl y))
    exact hg_prop.2 ⟨MvPolynomial.C α * M₁.prod, M₂.prod, Finset.ne_empty_of_mem hx1,
      Finset.ne_empty_of_mem hy2, Finset.disjoint_of_subset_left hvars1 hdisj2.symm, hg_eq⟩
  exact ⟨hgB ▸ hB, hgB ▸ hBf⟩

private lemma nodup_map_vars {σ F : Type*} [CommSemiring F] {gs : List (MvPolynomial σ F)}
    (hnc : ∀ g ∈ gs, ¬ IsConstPoly g)
    (hd : gs.Pairwise (fun a b ↦ Disjoint a.vars b.vars)) :
    (gs.map MvPolynomial.vars).Nodup := by
  have hnodup : gs.Nodup := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.pairwise_cons] at hd
      rw [List.nodup_cons]
      refine ⟨fun hg ↦ ?_, ih (fun g' hg' ↦ hnc g' (List.mem_cons_of_mem _ hg')) hd.2⟩
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hnc g (List.mem_cons_self ..))
      exact Finset.disjoint_left.mp (hd.1 g hg) hx hx
  rw [List.nodup_map_iff_inj_on hnodup]
  intro a ha b hb hab
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr (hnc a ha)
  exact Finset.disjoint_left.mp (hd.forall ha hb hne) hx (hab ▸ hx)

private lemma indecomposable_factor_associated_partPoly {σ F : Type*} [Field F]
    {f : MvPolynomial σ F} {c : F} {gs : List (MvPolynomial σ F)}
    (hfac : IsIndecomposableFactorization f c gs) {g : MvPolynomial σ F} (hg : g ∈ gs) :
    Associated g (partPoly f g.vars) := by
  classical
  rcases hfac with ⟨hc0, hgs, hdisj, hf_eq⟩
  have hg0 : g ≠ 0 := fun h0 ↦ (hgs g hg).1 (h0 ▸ isConstPoly_zero)
  have hgs_ne : ∀ g' ∈ gs, g' ≠ 0 := fun g' hg' h0 ↦ (hgs g' hg').1 (h0 ▸ isConstPoly_zero)
  have hC0 : (MvPolynomial.C c : MvPolynomial σ F) ≠ 0 := by simpa using hc0
  have hnodup : gs.Nodup := by
    clear hg hgs_ne hf_eq
    induction gs with
    | nil => simp
    | cons g₀ gs₀ ih =>
      rw [List.pairwise_cons] at hdisj
      rw [List.nodup_cons]
      refine ⟨fun hg₀ ↦ ?_, ih (fun g' hg' ↦ hgs g' (List.mem_cons_of_mem _ hg')) hdisj.2⟩
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr (hgs g₀ (List.mem_cons_self ..)).1
      exact Finset.disjoint_left.mp (hdisj.1 g₀ hg₀) hz hz
  let rest : MvPolynomial σ F :=
    MvPolynomial.C c * ((↑gs : Multiset (MvPolynomial σ F)).erase g).prod
  have hrest_ne : rest ≠ 0 := mul_ne_zero hC0 (multiset_prod_ne_zero_of_ne_zero _ fun g' hg' ↦
    hgs_ne g' (Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hg')))
  have hf₀_split : f = g * rest := by
    obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.mp hg
    have herase : ((↑(l₁ ++ g :: l₂) : Multiset (MvPolynomial σ F)).erase g).prod =
        (l₁ ++ l₂).prod := by
      have hcoe : (↑(l₁ ++ g :: l₂) : Multiset (MvPolynomial σ F)) =
          g ::ₘ ↑(l₁ ++ l₂) :=
        Multiset.coe_eq_coe.mpr List.perm_middle
      rw [hcoe, Multiset.erase_cons_head, Multiset.prod_coe]
    have hrest_eq : rest = MvPolynomial.C c * (l₁ ++ l₂).prod :=
      congrArg (MvPolynomial.C c * ·) herase
    rw [hrest_eq, hf_eq, List.prod_append, List.prod_cons, List.prod_append]
    ring
  have hrel_filt := multiset_rel_filter_of_respects (fun p : MvPolynomial σ F ↦ p.vars ⊆ g.vars)
    (fun hab ↦ by rw [vars_eq_of_associated hab])
    (hf₀_split ▸ UniqueFactorizationMonoid.factors_mul hg0 hrest_ne)
  have hg_filt : (UniqueFactorizationMonoid.factors g).filter
      (fun p : MvPolynomial σ F ↦ p.vars ⊆ g.vars) = UniqueFactorizationMonoid.factors g :=
    Multiset.filter_eq_self.mpr fun p hp ↦ vars_subset_of_dvd hg0
      ((Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hg0).dvd)
  have hrest_filt : (UniqueFactorizationMonoid.factors rest).filter
      (fun p : MvPolynomial σ F ↦ p.vars ⊆ g.vars) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro p hp hsub
    have hp_irr := UniqueFactorizationMonoid.irreducible_of_factor p hp
    have hp_prime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    rcases hp_prime.dvd_or_dvd
      ((Multiset.dvd_prod hp).trans (UniqueFactorizationMonoid.factors_prod hrest_ne).dvd) with
      hpc | hperase
    · exact hp_irr.not_isUnit
        (isUnit_of_dvd_unit hpc (isUnit_iff_ne_zero_and_isConstPoly.mpr ⟨hC0, isConstPoly_C c⟩))
    · obtain ⟨g', hg', hpg'⟩ := prime_dvd_multiset_prod hp_prime hperase
      have hne_g' : g' ≠ g := fun heq ↦
        (Multiset.coe_nodup.mpr hnodup).notMem_erase (heq ▸ hg')
      have hg'gs : g' ∈ gs := Multiset.mem_coe.mp (Multiset.mem_of_mem_erase hg')
      obtain ⟨z, hz⟩ := factor_vars_nonempty hp
      exact Finset.disjoint_left.mp (hdisj.forall hg hg'gs hne_g'.symm)
        (hsub hz) (vars_subset_of_dvd (hgs_ne g' hg'gs) hpg' hz)
  rw [Multiset.filter_add, hg_filt, hrest_filt, add_zero] at hrel_filt
  have hprod_rel : Associated (UniqueFactorizationMonoid.factors g).prod
      (partPoly f g.vars) := by
    rw [partPoly]
    generalize UniqueFactorizationMonoid.factors g = M₁ at hrel_filt ⊢
    generalize (UniqueFactorizationMonoid.factors f).filter
      (fun p : MvPolynomial σ F ↦ p.vars ⊆ g.vars) = M₂ at hrel_filt ⊢
    induction hrel_filt with
    | zero => exact Associated.refl 1
    | @cons a b s t hab _ ih =>
      rw [Multiset.prod_cons, Multiset.prod_cons]
      exact hab.symm.mul_mul ih
  exact (UniqueFactorizationMonoid.factors_prod hg0).symm.trans hprod_rel

private lemma filter_varPartition_eq_image_vars {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ F} {c : F} {gs : List (MvPolynomial σ F)}
    (hfac : IsIndecomposableFactorization f c gs) :
    (varPartition f).filter (fun B ↦ B ⊆ f.vars) = (gs.map MvPolynomial.vars).toFinset := by
  classical
  have hC0 : (MvPolynomial.C c : MvPolynomial σ F) ≠ 0 := by simpa using hfac.1
  ext B
  rw [Finset.mem_filter, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨hB, hBf⟩
    obtain ⟨x, hx⟩ := varPartition_nonempty f B hB
    have hxf : x ∈ f.vars := hBf hx
    rw [hfac.2.2.2, vars_mul_of_field hC0
      (List.prod_ne_zero fun h0 ↦ (hfac.2.1 0 h0).1 isConstPoly_zero),
      MvPolynomial.vars_C, Finset.empty_union, ← Multiset.prod_coe,
      mem_vars_multiset_prod_iff _ fun g hg ↦
        fun h0 ↦ (hfac.2.1 g (Multiset.mem_coe.mp hg)).1 (h0 ▸ isConstPoly_zero)] at hxf
    obtain ⟨g, hg, hxg⟩ := hxf
    rw [Multiset.mem_coe] at hg
    have hgB : g.vars = B := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (varPartition_pairwiseDisjoint f (indecomposable_factor_vars_eq hfac hg).1 hB hne) hxg hx
    exact ⟨g, hg, hgB⟩
  · rintro ⟨g, hg, rfl⟩
    exact indecomposable_factor_vars_eq hfac hg

private lemma perm_map_exists {α β : Type*} (f : α → β) {l : List α} {m : List β}
    (h : (l.map f).Perm m) : ∃ l', l.Perm l' ∧ l'.map f = m := by
  classical
  induction m generalizing l with
  | nil =>
    rw [List.perm_nil, List.map_eq_nil_iff] at h
    exact ⟨[], h ▸ List.Perm.refl [], by simp⟩
  | cons b m ih =>
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h.mem_iff.mpr (List.mem_cons_self ..))
    have h1 : ((l.erase a).map f).Perm m := by
      have h0 : (a :: l.erase a).Perm l := (List.perm_cons_erase ha).symm
      have h2 : (f a :: (l.erase a).map f).Perm (f a :: m) := by
        simpa [List.map_cons] using (h0.map f).trans h
      exact (List.perm_cons (f a)).mp h2
    obtain ⟨l', hl', rfl⟩ := ih h1
    exact ⟨a :: l', (List.perm_cons_erase ha).trans (List.Perm.cons a hl'), rfl⟩

private lemma forall₂_of_map_eq {α β : Type*} (f : α → β) {R : α → α → Prop}
    {l₁ l₂ : List α} (hmap : l₁.map f = l₂.map f)
    (hR : ∀ a ∈ l₁, ∀ b ∈ l₂, f a = f b → R a b) : List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp at hmap ⊢
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hmap
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      exact List.Forall₂.cons (hR a (List.mem_cons_self ..) b (List.mem_cons_self ..) hmap.1)
        (ih hmap.2 fun a' ha' b' hb' ↦
          hR a' (List.mem_cons_of_mem _ ha') b' (List.mem_cons_of_mem _ hb'))

private lemma unique_indecomposable_factorization_finite {σ F : Type*}
    [Field F] [Finite σ] [DecidableEq σ]
    {f : MvPolynomial σ F} {c₁ c₂ : F} {gs₁ gs₂ : List (MvPolynomial σ F)}
    (h₁ : IsIndecomposableFactorization f c₁ gs₁)
    (h₂ : IsIndecomposableFactorization f c₂ gs₂) :
    (∃ gs₁', gs₁.Perm gs₁' ∧
      List.Forall₂ (fun g₁ g₂ ↦ ∃ u : F, u ≠ 0 ∧ g₁ = MvPolynomial.C u * g₂) gs₁' gs₂) ∧
      (gs₁.map MvPolynomial.vars).toFinset = (gs₂.map MvPolynomial.vars).toFinset := by
  classical
  have := Fintype.ofFinite σ
  have hset : (gs₁.map MvPolynomial.vars).toFinset = (gs₂.map MvPolynomial.vars).toFinset :=
    (filter_varPartition_eq_image_vars h₁).symm.trans (filter_varPartition_eq_image_vars h₂)
  have hperm_vars : (gs₁.map MvPolynomial.vars).Perm (gs₂.map MvPolynomial.vars) :=
    (List.perm_ext_iff_of_nodup
      (nodup_map_vars (fun g hg ↦ (h₁.2.1 g hg).1) h₁.2.2.1)
      (nodup_map_vars (fun g hg ↦ (h₂.2.1 g hg).1) h₂.2.2.1)).mpr fun B ↦ by
      simpa using Finset.ext_iff.mp hset B
  obtain ⟨gs₁', hperm, hmap⟩ := perm_map_exists MvPolynomial.vars hperm_vars
  refine ⟨⟨gs₁', hperm, forall₂_of_map_eq MvPolynomial.vars hmap fun g₁ hg₁ g₂ hg₂ hvars ↦ ?_⟩,
    hset⟩
  exact associated_iff_exists_C_mul.mp
    ((indecomposable_factor_associated_partPoly h₂ (g := g₂) hg₂).trans
      (hvars ▸ (indecomposable_factor_associated_partPoly h₁ (g := g₁)
        ((hperm.mem_iff (a := g₁)).mpr hg₁)).symm))

/-- Variable-disjoint indecomposable factorizations of `f : MvPolynomial σ F` are unique up to
order and multiplication by nonzero scalars, and determine the same set of variable blocks. -/
theorem unique_indecomposable_factorization {σ F : Type*} [Field F] [DecidableEq σ]
    {f : MvPolynomial σ F} {c₁ c₂ : F} {gs₁ gs₂ : List (MvPolynomial σ F)}
    (h₁ : IsIndecomposableFactorization f c₁ gs₁)
    (h₂ : IsIndecomposableFactorization f c₂ gs₂) :
    (∃ gs₁', gs₁.Perm gs₁' ∧
      List.Forall₂ (fun g₁ g₂ ↦ ∃ u : F, u ≠ 0 ∧ g₁ = MvPolynomial.C u * g₂) gs₁' gs₂) ∧
      (gs₁.map MvPolynomial.vars).toFinset = (gs₂.map MvPolynomial.vars).toFinset := by
  classical
  have hf0 : f ≠ 0 := by
    rw [h₁.2.2.2]
    exact mul_ne_zero (MvPolynomial.C_ne_zero.mpr h₁.1)
      (List.prod_ne_zero fun h0 ↦ (h₁.2.1 0 h0).1 isConstPoly_zero)
  let s := f.vars
  have hsub_f : (f.vars : Set σ) ⊆ Set.range (Subtype.val : s → σ) :=
    fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩
  have hpull : ∀ (c : F) (gs : List (MvPolynomial σ F)),
      IsIndecomposableFactorization f c gs →
      ∃ gs' : List (MvPolynomial s F),
        gs = gs'.map (MvPolynomial.rename Subtype.val) ∧
        IsIndecomposableFactorization (restrictVars s f) c gs' := by
    intro c gs hfac
    have hsub : ∀ g ∈ gs, (g.vars : Set σ) ⊆ Set.range (Subtype.val : s → σ) :=
      fun g hg x hxg ↦ ⟨⟨x, vars_subset_of_dvd hf0
        (hfac.2.2.2 ▸ dvd_mul_of_dvd_right (List.dvd_prod hg) _) hxg⟩, rfl⟩
    let gs' : List (MvPolynomial s F) := gs.attach.map fun ⟨g, _⟩ ↦ restrictVars s g
    have hmap : gs'.map (MvPolynomial.rename Subtype.val) = gs := by
      dsimp [gs']
      rw [List.map_map, Function.comp_def, List.attach_map_val (l := gs)
        (f := fun g ↦ MvPolynomial.rename Subtype.val (restrictVars s g))]
      exact (List.map_congr_left fun g hg ↦ rename_restrictVars (hsub g hg)).trans
        (List.map_id _)
    refine ⟨gs', hmap.symm, hfac.1, ?_, ?_, ?_⟩
    · intro g' hg'
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hg'
      have hren := rename_restrictVars (hsub x.1 x.2)
      refine ⟨fun hconst ↦ (hfac.2.1 x.1 x.2).1 ?_,
        (isIndecomposablePoly_rename_iff_of_injective Subtype.val_injective _).mp
          (hren ▸ (hfac.2.1 x.1 x.2).2)⟩
      rw [← hren, isConstPoly_def, vars_rename_of_injective' Subtype.val_injective, hconst,
        Finset.image_empty]
    · have hpair : (gs'.map (MvPolynomial.rename Subtype.val)).Pairwise
          (fun g₁ g₂ ↦ Disjoint g₁.vars g₂.vars) := hmap ▸ hfac.2.2.1
      rw [List.pairwise_map] at hpair
      refine hpair.imp_of_mem fun {a b} _ _ hd ↦ ?_
      rw [vars_rename_of_injective' Subtype.val_injective,
        vars_rename_of_injective' Subtype.val_injective,
        Finset.disjoint_image Subtype.val_injective] at hd
      exact hd
    · apply MvPolynomial.rename_injective (Subtype.val : s → σ) Subtype.val_injective
      rw [rename_restrictVars hsub_f, map_mul, MvPolynomial.rename_C, map_list_prod,
        hmap, hfac.2.2.2]
  obtain ⟨gs₁', rfl, hfac₁'⟩ := hpull c₁ gs₁ h₁
  obtain ⟨gs₂', rfl, hfac₂'⟩ := hpull c₂ gs₂ h₂
  obtain ⟨⟨gs₁'', hperm'', hfa''⟩, hset'⟩ :=
    unique_indecomposable_factorization_finite hfac₁' hfac₂'
  refine ⟨⟨gs₁''.map (MvPolynomial.rename Subtype.val), hperm''.map _, ?_⟩, ?_⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hfa''.imp fun a b ⟨u, hu, hab⟩ ↦ ⟨u, hu, by rw [hab, map_mul, MvPolynomial.rename_C]⟩
  · have himg_ren : ∀ L : List (MvPolynomial s F),
        ((L.map (MvPolynomial.rename Subtype.val)).map MvPolynomial.vars).toFinset =
          ((L.map MvPolynomial.vars).toFinset).image (Finset.image Subtype.val) := by
      intro L; ext B
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
      exact ⟨by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g.vars, ⟨g, hg, rfl⟩,
        (vars_rename_of_injective' Subtype.val_injective g).symm⟩,
        by rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨MvPolynomial.rename Subtype.val g, ⟨g, hg, rfl⟩,
          vars_rename_of_injective' Subtype.val_injective g⟩⟩
    rw [himg_ren gs₁', himg_ren gs₂', hset']

/-- Specification of `varPartition f`: it partitions `Finset.univ` into nonempty blocks, assigns
singleton `{i}` to every variable `i ∉ varSet f`, and for nonzero `f` matches the variable sets
of any variable-disjoint indecomposable factorization on `varSet f`. -/
theorem varPartition_spec {σ F : Type*} [Field F] [Infinite F] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) :
    (varPartition f).biUnion id = Finset.univ ∧
      (varPartition f : Set (Finset σ)).PairwiseDisjoint id ∧
      (∀ B ∈ varPartition f, B.Nonempty) ∧
      (∀ i ∉ varSet f, ({i} : Finset σ) ∈ varPartition f) ∧
      (∀ (c : F) (gs : List (MvPolynomial σ F)),
        IsIndecomposableFactorization f c gs →
          (varPartition f).filter (fun B ↦ B ⊆ varSet f) =
            (gs.map MvPolynomial.vars).toFinset) := by
  classical
  refine ⟨by convert varPartition_biUnion f, by convert varPartition_pairwiseDisjoint f,
    varPartition_nonempty f,
    fun i hi ↦ varPart_eq_singleton_of_notMem_vars f (varSet_eq_vars f ▸ hi) ▸
      (mem_varPartition_iff f _).mpr ⟨i, rfl⟩, fun c gs hfac ↦ ?_⟩
  rw [varSet_eq_vars]
  convert filter_varPartition_eq_image_vars hfac

private lemma exists_subset_varPartition_biUnion_iff {σ F : Type*}
    [Field F] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) (I : Finset σ) :
    (∃ Q ⊆ varPartition f, I = Q.biUnion id) ↔
      ∀ B ∈ varPartition f, B ⊆ I ∨ Disjoint B I := by
  classical
  constructor
  · rintro ⟨Q, hQ, rfl⟩ B hB
    by_cases hBQ : B ∈ Q
    · exact Or.inl (Finset.subset_biUnion_of_mem id hBQ)
    · refine Or.inr (Finset.disjoint_left.mpr fun x hxB hxQ ↦ ?_)
      obtain ⟨B', hB', hxB'⟩ := Finset.mem_biUnion.mp hxQ
      exact Finset.disjoint_left.mp
        (varPartition_pairwiseDisjoint f hB (hQ hB') (fun h ↦ hBQ (h ▸ hB'))) hxB hxB'
  · intro hsplit
    refine ⟨(varPartition f).filter (fun B ↦ B ⊆ I), Finset.filter_subset _ _, ?_⟩
    ext x
    rw [Finset.mem_biUnion]
    constructor
    · intro hx
      obtain ⟨B, hB, hxB⟩ :=
        Finset.mem_biUnion.mp ((varPartition_biUnion f).symm ▸ Finset.mem_univ x)
      rcases hsplit B hB with hsub | hdisj
      · exact ⟨B, Finset.mem_filter.mpr ⟨hB, hsub⟩, hxB⟩
      · exact False.elim (Finset.disjoint_left.mp hdisj hxB hx)
    · rintro ⟨B, hB, hxB⟩
      exact (Finset.mem_filter.mp hB).2 hxB

private lemma specializeCompl_ne_zero_of_isJustifying {σ F : Type*} [Field F] [Infinite F]
    {f : MvPolynomial σ F} {a : σ → F} (ha : IsJustifyingAssignment f a)
    {s : Set σ} (hs : ∃ z ∈ f.vars, z ∈ s) : MvPolynomial.specializeCompl s a f ≠ 0 := by
  obtain ⟨z, hzf, hzs⟩ := hs
  have hnc : ¬ IsConstPoly (MvPolynomial.specializeCompl {z} a f) :=
    ha z ((dependsOnVar_iff_mem_vars f z).mpr hzf)
  have hne0 : MvPolynomial.specializeCompl {z} a f ≠ 0 := fun h0 ↦ hnc (h0 ▸ isConstPoly_zero)
  have hinter : ({z} : Set σ) ∩ s = {z} :=
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hzs)
  intro hs0
  apply hne0
  rw [← hinter, ← MvPolynomial.specializeCompl_specializeCompl, hs0, map_zero]

private lemma reflTransGen_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a)
    {a b : α} (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hr _ _ hbc)).trans ih

private lemma varEqv_to_reflTransGen {σ F : Type*} [Field F] {f : MvPolynomial σ F}
    {x y : σ} (hxy : varEqv f x y) : Relation.ReflTransGen (varAdj f) x y := by
  change Relation.EqvGen (varAdj f) x y at hxy
  induction hxy with
  | rel _ _ hr => exact Relation.ReflTransGen.single hr
  | refl _ => exact Relation.ReflTransGen.refl
  | symm _ _ _ ih => exact reflTransGen_symm (fun _ _ ⟨p, hp, hu, hv⟩ ↦ ⟨p, hp, hv, hu⟩) ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma varEqv_exists_adj_split {σ F : Type*} [Field F] {f : MvPolynomial σ F}
    (I : Finset σ) {x y : σ} (hxy : varEqv f x y) (hx : x ∈ I) (hy : y ∉ I) :
    ∃ u v : σ, varAdj f u v ∧ u ∈ I ∧ v ∉ I := by
  have hrt := varEqv_to_reflTransGen hxy
  clear hxy
  induction hrt with
  | refl => exact False.elim (hy hx)
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ I
    · exact ⟨b, c, hbc, hb, hy⟩
    · exact ih hb

/-- **Shpilka–Volkovich Criterion**: For a justifying assignment `a` of `f : MvPolynomial σ F`,
`C (f.eval a) * f = specializeCompl Iᶜ a f * specializeCompl I a f` holds if and only if `I` is a
union of parts from `varPartition f`. -/
theorem shpilka_volkovich {σ F : Type*} [Field F] [Infinite F] [Fintype σ] [DecidableEq σ]
    (f : MvPolynomial σ F) (a : σ → F) (ha : IsJustifyingAssignment f a) (I : Finset σ) :
    MvPolynomial.C (f.eval a) * f =
      MvPolynomial.specializeCompl (Iᶜ : Set σ) a f *
        MvPolynomial.specializeCompl (I : Set σ) a f ↔
      ∃ Q ⊆ varPartition f, I = Q.biUnion id := by
  classical
  have hexists : (∃ Q ⊆ varPartition f, I = Q.biUnion id) ↔
      ∀ B ∈ varPartition f, B ⊆ I ∨ Disjoint B I := by
    convert exists_subset_varPartition_biUnion_iff f I
  rw [hexists]
  constructor
  · intro heq B hB
    by_cases hBf : B ⊆ f.vars
    · by_contra! hsplit
      obtain ⟨hnI, hndisj⟩ := hsplit
      obtain ⟨u₀, hu₀B, hu₀I⟩ := Finset.not_subset.mp hnI
      obtain ⟨v₀, hv₀B, hv₀I⟩ := Finset.not_disjoint_iff.mp hndisj
      have hne_I : MvPolynomial.specializeCompl (I : Set σ) a f ≠ 0 :=
        specializeCompl_ne_zero_of_isJustifying ha ⟨v₀, hBf hv₀B, hv₀I⟩
      have hne_Ic : MvPolynomial.specializeCompl (Iᶜ : Set σ) a f ≠ 0 :=
        specializeCompl_ne_zero_of_isJustifying ha ⟨u₀, hBf hu₀B, by simpa using hu₀I⟩
      have hprod_ne : MvPolynomial.specializeCompl (Iᶜ : Set σ) a f *
          MvPolynomial.specializeCompl (I : Set σ) a f ≠ 0 := mul_ne_zero hne_Ic hne_I
      rw [← heq] at hprod_ne
      have hf0 : f ≠ 0 := right_ne_zero_of_mul hprod_ne
      obtain ⟨i, rfl⟩ := (mem_varPartition_iff f B).mp hB
      rw [mem_varPart_iff] at hu₀B hv₀B
      have hvu : varEqv f v₀ u₀ :=
        (varEqv_equivalence f).trans ((varEqv_equivalence f).symm hv₀B) hu₀B
      obtain ⟨u, v, ⟨p, hpM, hu_p, hv_p⟩, huI, hvI⟩ :=
        varEqv_exists_adj_split I hvu hv₀I hu₀I
      have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (UniqueFactorizationMonoid.irreducible_of_factor p hpM)
      have hpf : p ∣ f :=
        (Multiset.dvd_prod hpM).trans (UniqueFactorizationMonoid.factors_prod hf0).dvd
      have hp_prod : p ∣ MvPolynomial.specializeCompl (Iᶜ : Set σ) a f *
          MvPolynomial.specializeCompl (I : Set σ) a f :=
        heq ▸ dvd_mul_of_dvd_right hpf _
      rcases hprime.dvd_or_dvd hp_prod with hpIc | hpI
      · have huIc : u ∈ (Iᶜ : Set σ) :=
          (vars_specializeCompl_subset (Iᶜ : Set σ) a f).2 ((vars_subset_of_dvd hne_Ic hpIc) hu_p)
        exact huIc huI
      · exact hvI
          ((vars_specializeCompl_subset (I : Set σ) a f).2 ((vars_subset_of_dvd hne_I hpI) hv_p))
    · by_cases hf0 : f = 0
      · subst hf0
        obtain ⟨i, rfl⟩ := (mem_varPartition_iff (0 : MvPolynomial σ F) B).mp hB
        rw [varPart_eq_singleton_of_notMem_vars 0 (by simp)]
        by_cases hiI : i ∈ I
        · exact Or.inl (Finset.singleton_subset_iff.mpr hiI)
        · exact Or.inr (Finset.disjoint_singleton_left.mpr hiI)
      · obtain ⟨⟨i, _, rfl⟩, _⟩ := partPoly_eq_one_of_not_subset_vars hf0 hB hBf
        by_cases hiI : i ∈ I
        · exact Or.inl (Finset.singleton_subset_iff.mpr hiI)
        · exact Or.inr (Finset.disjoint_singleton_left.mpr hiI)
  · intro hsplit
    by_cases hf0 : f = 0
    · simp [hf0]
    obtain ⟨c, _, hfc⟩ := associated_iff_exists_C_mul.mp (prod_partPoly_associated hf0)
    have hspec_part : ∀ B ∈ varPartition f,
        MvPolynomial.specializeCompl (Iᶜ : Set σ) a (partPoly f B) *
          MvPolynomial.specializeCompl (I : Set σ) a (partPoly f B) =
          MvPolynomial.C ((partPoly f B).eval a) * partPoly f B := by
      intro B hB
      rcases hsplit B hB with hsub | hdisj
      · have hmem : partPoly f B ∈ MvPolynomial.supported F (I : Set σ) :=
          MvPolynomial.mem_supported.mpr ((vars_partPoly_subset f B).trans hsub)
        have hdisj_Ic : Disjoint ((partPoly f B).vars : Set σ) (Iᶜ : Set σ) :=
          Set.disjoint_compl_right_iff_subset.mpr
            (Finset.coe_subset.mpr ((vars_partPoly_subset f B).trans hsub))
        rw [MvPolynomial.specializeCompl_eq_self_of_mem_supported a hmem,
          specializeCompl_eq_C_eval_of_disjoint (Iᶜ : Set σ) a hdisj_Ic]
      · have hsub_Ic : ((partPoly f B).vars : Set σ) ⊆ (Iᶜ : Set σ) :=
          Set.subset_compl_iff_disjoint_right.mpr
            (Finset.disjoint_coe.mpr (Disjoint.mono_left (vars_partPoly_subset f B) hdisj))
        have hdisj_I : Disjoint ((partPoly f B).vars : Set σ) (I : Set σ) :=
          Finset.disjoint_coe.mpr (Disjoint.mono_left (vars_partPoly_subset f B) hdisj)
        rw [MvPolynomial.specializeCompl_eq_self_of_mem_supported a
            (MvPolynomial.mem_supported.mpr hsub_Ic),
          specializeCompl_eq_C_eval_of_disjoint (I : Set σ) a hdisj_I, mul_comm]
    have hprod_spec :
        (∏ B ∈ varPartition f,
          MvPolynomial.specializeCompl (Iᶜ : Set σ) a (partPoly f B)) *
          (∏ B ∈ varPartition f,
            MvPolynomial.specializeCompl (I : Set σ) a (partPoly f B)) =
        (∏ B ∈ varPartition f, MvPolynomial.C ((partPoly f B).eval a)) *
          (∏ B ∈ varPartition f, partPoly f B) := by
      rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hspec_part, Finset.prod_mul_distrib]
    have hfc' : (MvPolynomial.C (f.eval a) : MvPolynomial σ F) =
        MvPolynomial.C c * ∏ B ∈ varPartition f, MvPolynomial.C ((partPoly f B).eval a) := by
      conv_lhs => rw [hfc]
      simp only [map_mul, MvPolynomial.eval_C, map_prod]
    have hfcL : MvPolynomial.specializeCompl (Iᶜ : Set σ) a f =
        MvPolynomial.C c *
          ∏ B ∈ varPartition f, MvPolynomial.specializeCompl (Iᶜ : Set σ) a (partPoly f B) := by
      conv_lhs => rw [hfc]
      simp only [map_mul, MvPolynomial.specializeCompl_C, map_prod]
    have hfcR : MvPolynomial.specializeCompl (I : Set σ) a f =
        MvPolynomial.C c *
          ∏ B ∈ varPartition f, MvPolynomial.specializeCompl (I : Set σ) a (partPoly f B) := by
      conv_lhs => rw [hfc]
      simp only [map_mul, MvPolynomial.specializeCompl_C, map_prod]
    rw [hfc', hfcL, hfcR]
    conv_lhs => arg 2; rw [hfc]
    calc
      (MvPolynomial.C c * ∏ B ∈ varPartition f, MvPolynomial.C ((partPoly f B).eval a)) *
          (MvPolynomial.C c * ∏ B ∈ varPartition f, partPoly f B) =
        MvPolynomial.C c * MvPolynomial.C c *
          ((∏ B ∈ varPartition f, MvPolynomial.C ((partPoly f B).eval a)) *
            (∏ B ∈ varPartition f, partPoly f B)) := by ring
      _ = MvPolynomial.C c * MvPolynomial.C c *
          ((∏ B ∈ varPartition f,
            MvPolynomial.specializeCompl (Iᶜ : Set σ) a (partPoly f B)) *
            (∏ B ∈ varPartition f,
              MvPolynomial.specializeCompl (I : Set σ) a (partPoly f B))) := by rw [hprod_spec]
      _ = (MvPolynomial.C c *
            ∏ B ∈ varPartition f, MvPolynomial.specializeCompl (Iᶜ : Set σ) a (partPoly f B)) *
          (MvPolynomial.C c *
            ∏ B ∈ varPartition f, MvPolynomial.specializeCompl (I : Set σ) a (partPoly f B)) := by
        ring

/-- **Zero-Assignment Indecomposability Criterion**: If `a` is a justifying assignment for `f` such
that `f.eval a = 0`, then `f` is indecomposable. -/
theorem indecomposable_of_justifying_eval_eq_zero {σ F : Type*} [Field F] [Infinite F]
    (f : MvPolynomial σ F) (a : σ → F) (ha : IsJustifyingAssignment f a)
    (heval : f.eval a = 0) : IsIndecomposablePoly f := by
  classical
  rintro ⟨g, h, hg, hh, hdisj, rfl⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hg (h0 ▸ isConstPoly_zero)
  have hh0 : h ≠ 0 := fun h0 ↦ hh (h0 ▸ isConstPoly_zero)
  obtain ⟨x, hxg⟩ := Finset.nonempty_iff_ne_empty.mpr hg
  obtain ⟨y, hyh⟩ := Finset.nonempty_iff_ne_empty.mpr hh
  have hvars : (g * h).vars = g.vars ∪ h.vars := vars_mul_of_field hg0 hh0
  have hne_I : MvPolynomial.specializeCompl (g.vars : Set σ) a (g * h) ≠ 0 :=
    specializeCompl_ne_zero_of_isJustifying ha ⟨x, hvars ▸ Finset.mem_union_left _ hxg, hxg⟩
  have hne_Ic : MvPolynomial.specializeCompl ((g.vars : Set σ)ᶜ) a (g * h) ≠ 0 :=
    specializeCompl_ne_zero_of_isJustifying ha
      ⟨y, hvars ▸ Finset.mem_union_right _ hyh, Finset.disjoint_right.mp hdisj hyh⟩
  have hg_mem : g ∈ MvPolynomial.supported F (g.vars : Set σ) :=
    MvPolynomial.mem_supported.mpr Subset.rfl
  have hh_mem : h ∈ MvPolynomial.supported F ((g.vars : Set σ)ᶜ) :=
    MvPolynomial.mem_supported.mpr (Set.subset_compl_iff_disjoint_left.mpr
      (Finset.disjoint_coe.mpr hdisj))
  have hh_disj : Disjoint (h.vars : Set σ) (g.vars : Set σ) :=
    Finset.disjoint_coe.mpr hdisj.symm
  have hprod_eq : MvPolynomial.specializeCompl ((g.vars : Set σ)ᶜ) a (g * h) *
      MvPolynomial.specializeCompl (g.vars : Set σ) a (g * h) =
      MvPolynomial.C ((g * h).eval a) * (g * h) := by
    rw [map_mul, map_mul, MvPolynomial.specializeCompl_eq_self_of_mem_supported a hg_mem,
      specializeCompl_eq_C_eval_of_disjoint ((g.vars : Set σ)ᶜ) a disjoint_compl_right,
      MvPolynomial.specializeCompl_eq_self_of_mem_supported a hh_mem,
      specializeCompl_eq_C_eval_of_disjoint (g.vars : Set σ) a hh_disj,
      MvPolynomial.eval_mul, map_mul]
    ring
  rw [heval, map_zero, zero_mul] at hprod_eq
  exact mul_ne_zero hne_Ic hne_I hprod_eq

private noncomputable def svSingleVarEquiv {σ F : Type*} [Field F] [DecidableEq σ] (i : σ) :
    MvPolynomial σ F ≃ₐ[F] Polynomial (MvPolynomial {j : σ // j ≠ i} F) :=
  (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe i).symm).trans
    (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i})

private lemma svOptionEquivLeft_rename_some {α F : Type*} [CommSemiring F]
    (q : MvPolynomial α F) :
    MvPolynomial.optionEquivLeft F α (MvPolynomial.rename some q) = Polynomial.C q := by
  have h : (MvPolynomial.optionEquivLeft F α).toAlgHom.comp (MvPolynomial.rename some) =
      Polynomial.CAlgHom :=
    MvPolynomial.algHom_ext fun x ↦ by simp
  exact DFunLike.congr_fun h q

private lemma svNatDegree_ne_zero_of_mem_vars {σ F : Type*} [Field F] [DecidableEq σ]
    {f : MvPolynomial σ F} {i : σ} (hi : i ∈ f.vars) :
    (svSingleVarEquiv (F := F) i f).natDegree ≠ 0 := by
  let p : Polynomial (MvPolynomial {j : σ // j ≠ i} F) := svSingleVarEquiv (F := F) i f
  intro h0
  have hpC : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
  have hren : MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f =
      MvPolynomial.rename some (p.coeff 0) :=
    (MvPolynomial.optionEquivLeft F {j : σ // j ≠ i}).injective
      (by simpa [p, svSingleVarEquiv, svOptionEquivLeft_rename_some] using hpC)
  have hf_eq : f = MvPolynomial.rename Subtype.val (p.coeff 0) := by
    calc
      f = MvPolynomial.rename (Equiv.optionSubtypeNe i)
          (MvPolynomial.rename (Equiv.optionSubtypeNe i).symm f) := by
        rw [MvPolynomial.rename_rename]; simp
      _ = MvPolynomial.rename (Equiv.optionSubtypeNe i)
          (MvPolynomial.rename some (p.coeff 0)) := by rw [hren]
      _ = MvPolynomial.rename Subtype.val (p.coeff 0) := by
        rw [MvPolynomial.rename_rename]; rfl
  rw [hf_eq] at hi
  obtain ⟨⟨j, hij⟩, _, hji⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hi)
  exact hij hji

/-- Over an infinite field, every multivariate polynomial admits a justifying assignment. -/
theorem exists_justifyingAssignment {σ F : Type*} [Field F] [Infinite F]
    (f : MvPolynomial σ F) : ∃ a : σ → F, IsJustifyingAssignment f a := by
  classical
  let e := fun i : σ ↦ svSingleVarEquiv (F := F) i
  let q : σ → MvPolynomial σ F := fun i ↦ MvPolynomial.rename Subtype.val (e i f).leadingCoeff
  have hq_ne : ∀ i ∈ f.vars, q i ≠ 0 := by
    intro i hi
    have hdeg : (e i f).natDegree ≠ 0 := svNatDegree_ne_zero_of_mem_vars hi
    have hp0 : e i f ≠ 0 := fun h0 ↦ hdeg (by rw [h0, Polynomial.natDegree_zero])
    have hlc : (e i f).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    intro hq0
    apply hlc
    apply MvPolynomial.rename_injective (Subtype.val : {j : σ // j ≠ i} → σ) Subtype.val_injective
    simpa [q] using hq0
  have hQ_ne : (∏ i ∈ f.vars, q i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hq_ne
  have hex : ∃ a : σ → F, MvPolynomial.eval a (∏ i ∈ f.vars, q i) ≠ 0 := by
    by_contra! hzero
    exact hQ_ne (MvPolynomial.funext fun x ↦ by simpa using hzero x)
  obtain ⟨a, haQ⟩ := hex
  refine ⟨a, (isJustifyingAssignment_iff_mem_vars f a).mpr fun i hi hconst ↦ ?_⟩
  let a₀ : {j : σ // j ≠ i} → F := fun j ↦ a j.1
  have ha_eval : MvPolynomial.eval a (q i) ≠ 0 := by
    rw [map_prod] at haQ
    exact Finset.prod_ne_zero_iff.mp haQ i hi
  have ha₀ : MvPolynomial.eval a₀ (e i f).leadingCoeff ≠ 0 := by
    simpa [q, a₀, MvPolynomial.eval_rename, Function.comp_def] using ha_eval
  have hdeg : (e i f).natDegree ≠ 0 := svNatDegree_ne_zero_of_mem_vars hi
  obtain ⟨c, hc⟩ := isConstPoly_iff_exists_C.mp hconst
  have hmap : ((e i) (MvPolynomial.specializeCompl {i} a f)).map
      (MvPolynomial.eval a₀ : MvPolynomial {j : σ // j ≠ i} F →+* F) =
      (e i f).map (MvPolynomial.eval a₀ : MvPolynomial {j : σ // j ≠ i} F →+* F) := by
    have h1 : (Polynomial.mapRingHom (MvPolynomial.eval a₀)).comp
        ((e i).toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom) =
        (Polynomial.mapRingHom (MvPolynomial.eval a₀)).comp (e i).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [e, svSingleVarEquiv]
      · intro j
        by_cases hj : j = i
        · subst hj; simp [e, svSingleVarEquiv]
        · have hsym : (Equiv.optionSubtypeNe i).symm j = some ⟨j, hj⟩ :=
            (Equiv.optionSubtypeNe i).symm_apply_eq.mpr rfl
          have hjmem : j ∉ ({i} : Set σ) := by simpa using hj
          have hL : (((e i).toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom)
              (MvPolynomial.X j)).map (MvPolynomial.eval a₀) = Polynomial.C (a j) := by
            simp [e, svSingleVarEquiv, MvPolynomial.specializeCompl_X_of_notMem a hjmem]
          have hR : ((e i).toRingHom (MvPolynomial.X j)).map (MvPolynomial.eval a₀) =
              Polynomial.C (a₀ ⟨j, hj⟩) := by
            have heX : e i (MvPolynomial.X j) = Polynomial.C (MvPolynomial.X ⟨j, hj⟩) := by
              change MvPolynomial.optionEquivLeft F _
                (MvPolynomial.renameEquiv F (Equiv.optionSubtypeNe i).symm
                  (MvPolynomial.X j)) = _
              rw [MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, hsym,
                MvPolynomial.optionEquivLeft_X_some]
            change (e i (MvPolynomial.X j)).map (MvPolynomial.eval a₀) = _
            rw [heX, Polynomial.map_C, MvPolynomial.eval_X]
          change (((e i).toRingHom.comp (MvPolynomial.specializeCompl {i} a).toRingHom)
              (MvPolynomial.X j)).map (MvPolynomial.eval a₀) =
            ((e i).toRingHom (MvPolynomial.X j)).map (MvPolynomial.eval a₀)
          rw [hL, hR]
    exact DFunLike.congr_fun h1 f
  have hcoeff := congrArg (fun p : Polynomial F ↦ p.coeff (e i f).natDegree) hmap
  have hec : e i (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [e, svSingleVarEquiv]
  rw [hc, hec, Polynomial.map_C, Polynomial.coeff_C_of_ne_zero hdeg,
    Polynomial.coeff_map, ← Polynomial.leadingCoeff] at hcoeff
  exact ha₀ hcoeff.symm

end ShpilkaVolkovich

end Papers.arxiv_2504_06433
