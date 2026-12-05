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

public import Papers.arxiv_2502_06610.Coproducts
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators

import Mathlib.Algebra.BigOperators.Fin

/-!
# Arithmetic Invariants of Coproducts in `AtoMon`

This module formalizes the arithmetic invariants of coproducts of atomic monoids in the final
part of `\label{sec: coproducts}` of Campanini, Cossu, and Tringali's *The Category of Atomic
Monoids: Universal Constructions and Arithmetic Properties* (`arXiv:2502.06610v1`):

1. **Length sets of elements in the coproduct**: for any
   non-unit element of the free product `Monoid.CoprodI H` with reduced representative
   `(a_1, i_1) * ... * (a_n, i_n)`, its length set equals the Minkowski sum of the length sets
   `Monoid.lengthSet a_j` over the finite index set `nonUnitIndices` (`J`) of positions `j` whose
   letter `a_j` is a non-unit in `H i_j` (equivalently over the ordered non-unit subword
   `nonUnitLetters`).
2. **System of non-zero length sets of the coproduct**:
   explicit description of `Monoid.posLengthSetSystem (Monoid.CoprodI H)` in terms of the index
   language `coprodIndexLanguage H` (`\Gamma_{\mathcal{H}}`), split according to the number of
   summands with non-trivial unit groups.
3. **Unions of length sets of the coproduct**: for
   every positive integer `k`, explicit description of
   `Monoid.unionOfLengthSets (Monoid.CoprodI H) k` as the union over words in
   `coprodIndexLanguage H` and positive compositions `k_1 + ... + k_n = k` of the Minkowski sums
   `Monoid.unionOfLengthSets (H i_1) k_1 + ... + Monoid.unionOfLengthSets (H i_n) k_n`.
4. **Bundled `AtoMon.coprodObj` specializations**: direct formulations of all three arithmetic
   formulas on the categorical coproduct object `AtoMon.coprodObj H`.

All declarations are proved under standard Lean axioms.

## Main declarations

- `nonUnitIndices`, `coe_nonUnitIndices`, `mem_nonUnitIndices_iff`, `nonUnitLetters`,
  `nonUnitLetters_nil`, `nonUnitLetters_cons_of_isUnit`, `nonUnitLetters_cons_of_not_isUnit`,
  `mem_nonUnitLetters_iff`.
- `lengthSet_word_prod`, `lengthSet_word_prod_eq_list_sum`, `lengthSet_coprodMk_of_reduced`,
  `lengthSet_coprodMk_of_reduced_eq_list_sum`, `lengthSet_coprodI`,
  `lengthSet_coprodI_eq_list_sum`, `AtoMon.lengthSet_coprodObj`,
  `AtoMon.lengthSet_coprodObj_eq_list_sum`.
- `coprodIndexLanguage`, `coprodIndexLanguage_def`, `mem_coprodIndexLanguage_iff`,
  `coprodIndexLanguage_of_two_nontrivial`, `coprodIndexLanguage_of_unique_nontrivial`,
  `coprodIndexLanguage_of_forall_subsingleton`.
- `posLengthSetSystem_coprodI`, `AtoMon.posLengthSetSystem_coprodObj`.
- `unionOfLengthSets_coprodI`, `unionOfLengthSets_coprodI_eq_sUnion`,
  `mem_unionOfLengthSets_coprodI_iff`, `AtoMon.unionOfLengthSets_coprodObj`,
  `AtoMon.unionOfLengthSets_coprodObj_eq_sUnion`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.06610v1`):
- `\label{prop: s.o.l. coproduct}` (`main.tex` lines 350–367): `nonUnitIndices`, `nonUnitLetters`,
  `lengthSet_word_prod`, `lengthSet_word_prod_eq_list_sum`, `lengthSet_coprodMk_of_reduced`,
  `lengthSet_coprodMk_of_reduced_eq_list_sum`, `lengthSet_coprodI`,
  `lengthSet_coprodI_eq_list_sum`, `AtoMon.lengthSet_coprodObj`,
  `AtoMon.lengthSet_coprodObj_eq_list_sum`.
- `\label{thm: s.s.o.l. coproduct}` (`main.tex` lines 372–396): `coprodIndexLanguage`,
  `posLengthSetSystem_coprodI`, `AtoMon.posLengthSetSystem_coprodObj`.
- `\label{thm: unions of s.o.l. coproduct}` (`main.tex` lines 397–414):
  `unionOfLengthSets_coprodI`, `unionOfLengthSets_coprodI_eq_sUnion`,
  `mem_unionOfLengthSets_coprodI_iff`, `AtoMon.unionOfLengthSets_coprodObj`,
  `AtoMon.unionOfLengthSets_coprodObj_eq_sUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_06610

universe u

open Monoid
open scoped Pointwise Papers.arxiv_2502_06610

/-! ### Non-Unit Index Positions and Non-Unit Subwords -/

section NonUnitSubwordAPI

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)]

/-- For a letter list `l : List (Σ i, H i)`, the finite set `J ⊆ Fin l.length` of positions `j`
whose letter `l[j].2` is a non-unit in `H l[j].1`. -/
noncomputable def nonUnitIndices (l : List (Σ i, H i)) : Finset (Fin l.length) := by
  classical exact Finset.univ.filter fun j ↦ ¬IsUnit l[j].2

/-- Coercion of `nonUnitIndices l` to `Set (Fin l.length)`. -/
theorem coe_nonUnitIndices (l : List (Σ i, H i)) :
    (nonUnitIndices l : Set (Fin l.length)) = {j : Fin l.length | ¬IsUnit l[j].2} := by
  classical
  ext j
  simp [nonUnitIndices]

/-- Position `j` belongs to `nonUnitIndices l` if and only if `l[j].2` is a non-unit. -/
@[simp, grind =]
theorem mem_nonUnitIndices_iff {l : List (Σ i, H i)} {j : Fin l.length} :
    j ∈ nonUnitIndices l ↔ ¬IsUnit l[j].2 := by
  classical simp [nonUnitIndices]

/-- Explicit `Finset.filter` formula for `nonUnitIndices l` under decidability. -/
theorem nonUnitIndices_eq_filter (l : List (Σ i, H i))
    [DecidablePred fun j : Fin l.length ↦ ¬IsUnit l[j].2] :
    nonUnitIndices l = Finset.univ.filter fun j ↦ ¬IsUnit l[j].2 := by
  ext j
  simp

/-- The ordered subword of `l : List (Σ i, H i)` obtained by removing all unit letters. -/
noncomputable def nonUnitLetters (l : List (Σ i, H i)) : List (Σ i, H i) := by
  classical exact l.filter fun p ↦ ¬IsUnit p.2

/-- Explicit `List.filter` formula for `nonUnitLetters l` under decidability. -/
theorem nonUnitLetters_eq_filter (l : List (Σ i, H i))
    [DecidablePred fun p : Σ i, H i ↦ ¬IsUnit p.2] :
    nonUnitLetters l = l.filter fun p ↦ ¬IsUnit p.2 := by
  unfold nonUnitLetters; congr 1; funext p
  exact congrArg (@decide (¬IsUnit p.2)) (Subsingleton.elim _ _)

/-- `nonUnitLetters` of the empty list is empty. -/
@[simp, grind =]
theorem nonUnitLetters_nil : nonUnitLetters ([] : List (Σ i, H i)) = [] := by
  classical simp [nonUnitLetters]

/-- `nonUnitLetters` drops a leading unit letter. -/
theorem nonUnitLetters_cons_of_isUnit {p : Σ i, H i} (hp : IsUnit p.2) (l : List (Σ i, H i)) :
    nonUnitLetters (p :: l) = nonUnitLetters l := by
  classical simp [nonUnitLetters, hp]

/-- `nonUnitLetters` retains a leading non-unit letter. -/
theorem nonUnitLetters_cons_of_not_isUnit {p : Σ i, H i} (hp : ¬IsUnit p.2)
    (l : List (Σ i, H i)) :
    nonUnitLetters (p :: l) = p :: nonUnitLetters l := by
  classical simp [nonUnitLetters, hp]

/-- Membership in `nonUnitLetters l`. -/
@[simp, grind =]
theorem mem_nonUnitLetters_iff {l : List (Σ i, H i)} {p : Σ i, H i} :
    p ∈ nonUnitLetters l ↔ p ∈ l ∧ ¬IsUnit p.2 := by
  classical simp [nonUnitLetters]

private lemma sum_nonUnitIndices_eq_list_sum {β : Type*} [AddCommMonoid β]
    (l : List (Σ i, H i)) (f : (Σ i, H i) → β) :
    (∑ j ∈ nonUnitIndices l, f l[j]) = ((nonUnitLetters l).map f).sum := by
  classical
  rw [nonUnitIndices_eq_filter, Finset.sum_filter]
  have hlist : ∀ m : List (Σ i, H i),
      (m.map fun p ↦ if ¬IsUnit p.2 then f p else 0).sum =
        ((nonUnitLetters m).map f).sum := by
    intro m
    induction m with
    | nil => simp
    | cons p tl ih =>
      by_cases hp : IsUnit p.2
      · rw [List.map_cons, List.sum_cons, nonUnitLetters_cons_of_isUnit hp, ← ih]
        simp [hp]
      · rw [List.map_cons, List.sum_cons, nonUnitLetters_cons_of_not_isUnit hp,
          List.map_cons, List.sum_cons, ← ih]
        simp [hp]
  rw [← hlist l]
  simpa only [Fin.getElem_fin] using
    Fin.sum_univ_fun_getElem l (fun p ↦ if ¬IsUnit p.2 then f p else 0)

private noncomputable def nonUnitLengthSets (x : Monoid.CoprodI H) : List (Set ℕ) :=
  (nonUnitLetters (coprodEquivWord x).toList).map fun p ↦ Monoid.lengthSet p.2

private lemma nonUnitLengthSets_one : nonUnitLengthSets (1 : Monoid.CoprodI H) = [] := by
  simp [nonUnitLengthSets]

end NonUnitSubwordAPI

/-! ### Length Sets of Non-Units in the Free Product -/

section LengthSetCoproduct

variable {I : Type*} {H : I → Type*} [∀ i, Monoid (H i)] [∀ i, IsAtomicMulMonoid (H i)]

private lemma lengthSet_subset_lengthSet_coprodI_of {i : I} (a : H i) :
    Monoid.lengthSet a ⊆ Monoid.lengthSet (Monoid.CoprodI.of (M := H) a) := by
  rintro k hk
  obtain ⟨z, hz, rfl⟩ := Monoid.mem_lengthSet_iff.mp hk
  rw [Monoid.mem_atomicFactorizationsOf_iff] at hz
  let f : {b : H i // Irreducible b} → {y : Monoid.CoprodI H // Irreducible y} :=
    fun b ↦ ⟨Monoid.CoprodI.of b.1, irreducible_coprodI_of_of_irreducible b.2⟩
  refine Monoid.mem_lengthSet_iff.mpr ⟨FreeMonoid.map f z, ?_, by simp⟩
  rw [Monoid.mem_atomicFactorizationsOf_iff, Monoid.atomicFactorizationMap_apply,
    FreeMonoid.toList_map, List.map_map]
  have hcomp : (Subtype.val ∘ f) = (Monoid.CoprodI.of (M := H) ∘ Subtype.val) := rfl
  rw [hcomp, ← List.map_map, ← map_list_prod, ← Monoid.atomicFactorizationMap_apply, hz]

private lemma list_sum_nonUnit_subset_lengthSet {l : List (Σ i, H i)}
    (hl : ∃ p ∈ l, ¬IsUnit p.2) :
    ((nonUnitLetters l).map fun p ↦ Monoid.lengthSet p.2).sum ⊆
      Monoid.lengthSet ((l.map fun p ↦ Monoid.CoprodI.of p.2).prod) := by
  induction l with
  | nil =>
    rcases hl with ⟨_, hp, _⟩
    cases hp
  | cons p ps ih =>
    have hps_mk : (ps.map fun q ↦ Monoid.CoprodI.of q.2).prod =
        coprodMk (FreeMonoid.ofList ps) := by
      rw [coprodMk_apply, FreeMonoid.toList_ofList]
    by_cases hp : IsUnit p.2
    · have hps_nu : ∃ q ∈ ps, ¬IsUnit q.2 := by
        rcases hl with ⟨q, hq, hnq⟩
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact absurd hp hnq
        · exact ⟨q, hmem, hnq⟩
      have hprod_nu : ¬IsUnit ((ps.map fun q ↦ Monoid.CoprodI.of q.2).prod) := by
        rw [hps_mk, isUnit_coprodMk_iff, FreeMonoid.toList_ofList]
        intro hall
        rcases hps_nu with ⟨q, hq, hnq⟩
        exact hnq (hall q hq)
      rw [nonUnitLetters_cons_of_isUnit hp, List.map_cons, List.prod_cons,
        Monoid.lengthSet_isUnit_mul (isUnit_coprodI_of_iff.mpr hp) hprod_nu]
      exact ih hps_nu
    · rw [nonUnitLetters_cons_of_not_isUnit hp, List.map_cons, List.sum_cons, List.map_cons,
        List.prod_cons]
      by_cases hps : ∃ q ∈ ps, ¬IsUnit q.2
      · rintro m hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Set.mem_add.mp hm
        exact Monoid.add_mem_lengthSet_mul (lengthSet_subset_lengthSet_coprodI_of p.2 hm₁)
          (ih hps hm₂)
      · push Not at hps
        have hfilt_nil : nonUnitLetters ps = [] :=
          List.eq_nil_iff_forall_not_mem.mpr fun q hq ↦ by
            obtain ⟨hq_mem, hnq⟩ := mem_nonUnitLetters_iff.mp hq
            exact hnq (hps q hq_mem)
        have hprod_u : IsUnit ((ps.map fun q ↦ Monoid.CoprodI.of q.2).prod) := by
          rw [hps_mk, isUnit_coprodMk_iff, FreeMonoid.toList_ofList]
          exact hps
        rw [hfilt_nil, List.map_nil, List.sum_nil, add_zero,
          Monoid.lengthSet_mul_isUnit (isUnit_coprodI_of_iff.not.mpr hp) hprod_u]
        exact lengthSet_subset_lengthSet_coprodI_of p.2

private lemma nonUnitLengthSets_of_mul_of_isUnit {j : I} {g : H j} (hg : IsUnit g)
    (x : Monoid.CoprodI H) :
    nonUnitLengthSets (Monoid.CoprodI.of g * x) = nonUnitLengthSets x := by
  by_cases hg1 : g = 1
  · subst hg1; simp
  · have hwx_prod : (coprodEquivWord x).prod = x := prod_coprodEquivWord x
    rcases hwx : (coprodEquivWord x).toList with _ | ⟨⟨k, b⟩, tl⟩
    · have hx1 : x = 1 := hwx_prod ▸ word_prod_eq_one_iff.mpr (Monoid.CoprodI.Word.ext hwx)
      subst hx1
      rw [mul_one, nonUnitLengthSets, toList_coprodEquivWord_of_of_ne_one hg1,
        nonUnitLetters_cons_of_isUnit hg, nonUnitLetters_nil, List.map_nil,
        nonUnitLengthSets_one]
    · have hne1 := hwx ▸ (coprodEquivWord x).ne_one
      have hch := hwx ▸ (coprodEquivWord x).chain_ne
      have hx_eq : x =
          Monoid.CoprodI.of b * (tl.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
        rw [← hwx_prod, ← coprodMk_wordToFreeMonoid, coprodMk_apply, toList_wordToFreeMonoid,
          hwx, List.map_cons, List.prod_cons]
      by_cases hjk : j = k
      · subst hjk
        have hmul_eq : Monoid.CoprodI.of g * x =
            Monoid.CoprodI.of (g * b) * (tl.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
          rw [hx_eq, ← mul_assoc, ← map_mul]
        by_cases hgb1 : g * b = 1
        · have hb_u : IsUnit b := (IsUnit.mul_iff.mp (hgb1 ▸ isUnit_one)).2
          have hgx_eq : Monoid.CoprodI.of g * x =
              (tl.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
            rw [hmul_eq, hgb1, map_one, one_mul]
          have htl_ne1 : ∀ p ∈ tl, p.2 ≠ 1 := fun p hp ↦ hne1 p (List.mem_cons_of_mem _ hp)
          rw [nonUnitLengthSets, nonUnitLengthSets, hgx_eq,
            toList_coprodEquivWord_list_prod htl_ne1 hch.tail, hwx,
            nonUnitLetters_cons_of_isUnit hb_u]
        · have hl_ne1 : ∀ p ∈ (⟨j, g * b⟩ : Σ i, H i) :: tl, p.2 ≠ 1 := fun p hp ↦
            (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hgb1)
              fun hm ↦ hne1 p (List.mem_cons_of_mem _ hm)
          have hl_ch : ((⟨j, g * b⟩ : Σ i, H i) :: tl).IsChain fun p q ↦ p.1 ≠ q.1 := by
            rw [List.isChain_cons] at hch ⊢; exact hch
          have hgx_prod : Monoid.CoprodI.of g * x =
              (((⟨j, g * b⟩ : Σ i, H i) :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
            simpa using hmul_eq
          rw [nonUnitLengthSets, nonUnitLengthSets, hgx_prod,
            toList_coprodEquivWord_list_prod hl_ne1 hl_ch, hwx]
          by_cases hb_u : IsUnit b
          · rw [nonUnitLetters_cons_of_isUnit (hg.mul hb_u),
              nonUnitLetters_cons_of_isUnit hb_u]
          · have hgb_nu : ¬IsUnit (g * b) := fun h ↦ hb_u (IsUnit.mul_iff.mp h).2
            rw [nonUnitLetters_cons_of_not_isUnit hgb_nu,
              nonUnitLetters_cons_of_not_isUnit hb_u, List.map_cons, List.map_cons,
              Monoid.lengthSet_isUnit_mul hg hb_u]
      · have hl_ne1 : ∀ p ∈ (⟨j, g⟩ : Σ i, H i) :: ⟨k, b⟩ :: tl, p.2 ≠ 1 := fun p hp ↦
          (List.mem_cons.mp hp).elim (fun h ↦ h ▸ hg1) (hne1 p)
        have hl_ch : ((⟨j, g⟩ : Σ i, H i) :: ⟨k, b⟩ :: tl).IsChain fun p q ↦ p.1 ≠ q.1 :=
          List.isChain_cons_cons.mpr ⟨hjk, hch⟩
        have hgx_prod : Monoid.CoprodI.of g * x =
            (((⟨j, g⟩ : Σ i, H i) :: ⟨k, b⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
          simp [hx_eq]
        rw [nonUnitLengthSets, nonUnitLengthSets, hgx_prod,
          toList_coprodEquivWord_list_prod hl_ne1 hl_ch, hwx,
          nonUnitLetters_cons_of_isUnit hg]

private lemma nonUnitLengthSets_isUnit_mul {u : Monoid.CoprodI H} (hu : IsUnit u)
    (x : Monoid.CoprodI H) :
    nonUnitLengthSets (u * x) = nonUnitLengthSets x := by
  obtain ⟨wu, rfl⟩ := coprodMk_surjective u
  have hall := isUnit_coprodMk_iff.mp hu
  rw [coprodMk_apply]
  generalize wu.toList = l at hall
  induction l with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc,
      nonUnitLengthSets_of_mul_of_isUnit (hall p List.mem_cons_self),
      ih fun q hq ↦ hall q (List.mem_cons_of_mem _ hq)]

private lemma add_one_mem_sum_nonUnitLengthSets_of_mul_of_irreducible {i : I} {a : H i}
    (ha : Irreducible a) {x : Monoid.CoprodI H} {m : ℕ}
    (hm : m ∈ (nonUnitLengthSets x).sum) :
    1 + m ∈ (nonUnitLengthSets (Monoid.CoprodI.of a * x)).sum := by
  have ha1 : a ≠ 1 := ha.ne_one
  have hna : ¬IsUnit a := ha.not_isUnit
  have h1_mem : 1 ∈ Monoid.lengthSet a := by simp [ha.lengthSet_eq_singleton_one]
  have hwx_prod : (coprodEquivWord x).prod = x := prod_coprodEquivWord x
  rcases hwx : (coprodEquivWord x).toList with _ | ⟨⟨k, b⟩, tl⟩
  · have hx1 : x = 1 := by
      rw [← hwx_prod]
      exact word_prod_eq_one_iff.mpr (Monoid.CoprodI.Word.ext hwx)
    subst hx1
    rw [nonUnitLengthSets_one, List.sum_nil, Set.mem_zero] at hm
    subst hm
    rw [mul_one, add_zero, nonUnitLengthSets, toList_coprodEquivWord_of_of_ne_one ha1,
      nonUnitLetters_cons_of_not_isUnit hna, nonUnitLetters_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    exact h1_mem
  · have hne1 := hwx ▸ (coprodEquivWord x).ne_one
    have hch := hwx ▸ (coprodEquivWord x).chain_ne
    have hx_eq : x =
        Monoid.CoprodI.of b * (tl.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
      rw [← hwx_prod, ← coprodMk_wordToFreeMonoid, coprodMk_apply, toList_wordToFreeMonoid,
        hwx, List.map_cons, List.prod_cons]
    by_cases hik : i = k
    · subst hik
      have hab1 : a * b ≠ 1 := ha.mul_ne_one
      have hnab : ¬IsUnit (a * b) := fun h ↦ hna (IsUnit.mul_iff.mp h).1
      have hl_ne1 : ∀ p ∈ (⟨i, a * b⟩ : Σ j, H j) :: tl, p.2 ≠ 1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact hab1
        · exact hne1 p (List.mem_cons_of_mem _ hmem)
      have hl_ch : ((⟨i, a * b⟩ : Σ j, H j) :: tl).IsChain fun p q ↦ p.1 ≠ q.1 := by
        rw [List.isChain_cons] at hch ⊢
        exact hch
      have hax_prod : Monoid.CoprodI.of a * x =
          (((⟨i, a * b⟩ : Σ j, H j) :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
        simp [hx_eq, ← mul_assoc, ← map_mul]
      have hax_list : nonUnitLengthSets (Monoid.CoprodI.of a * x) =
          Monoid.lengthSet (a * b) ::
            ((nonUnitLetters tl).map fun p ↦ Monoid.lengthSet p.2) := by
        rw [nonUnitLengthSets, hax_prod, toList_coprodEquivWord_list_prod hl_ne1 hl_ch,
          nonUnitLetters_cons_of_not_isUnit hnab, List.map_cons]
      rw [hax_list, List.sum_cons]
      by_cases hb_u : IsUnit b
      · obtain ⟨ub, rfl⟩ := hb_u
        have hirr_ab : Irreducible (a * ub) := (irreducible_mul_units ub).mpr ha
        have hx_list : nonUnitLengthSets x =
            ((nonUnitLetters tl).map fun p ↦ Monoid.lengthSet p.2) := by
          rw [nonUnitLengthSets, hwx, nonUnitLetters_cons_of_isUnit ub.isUnit]
        rw [hx_list] at hm
        exact Set.add_mem_add (by simp [hirr_ab.lengthSet_eq_singleton_one]) hm
      · have hx_list : nonUnitLengthSets x =
            Monoid.lengthSet b ::
              ((nonUnitLetters tl).map fun p ↦ Monoid.lengthSet p.2) := by
          rw [nonUnitLengthSets, hwx, nonUnitLetters_cons_of_not_isUnit hb_u, List.map_cons]
        rw [hx_list, List.sum_cons] at hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Set.mem_add.mp hm
        rw [← add_assoc]
        exact Set.add_mem_add (Monoid.add_mem_lengthSet_mul h1_mem hm₁) hm₂
    · have hl_ne1 : ∀ p ∈ (⟨i, a⟩ : Σ j, H j) :: ⟨k, b⟩ :: tl, p.2 ≠ 1 := by
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hmem
        · exact ha1
        · exact hne1 p hmem
      have hl_ch : ((⟨i, a⟩ : Σ j, H j) :: ⟨k, b⟩ :: tl).IsChain fun p q ↦ p.1 ≠ q.1 :=
        List.isChain_cons_cons.mpr ⟨hik, hch⟩
      have hax_prod : Monoid.CoprodI.of a * x =
          (((⟨i, a⟩ : Σ j, H j) :: ⟨k, b⟩ :: tl).map fun p ↦ Monoid.CoprodI.of p.2).prod := by
        simp [hx_eq]
      have hax_list : nonUnitLengthSets (Monoid.CoprodI.of a * x) =
          Monoid.lengthSet a :: nonUnitLengthSets x := by
        rw [nonUnitLengthSets, nonUnitLengthSets, hax_prod,
          toList_coprodEquivWord_list_prod hl_ne1 hl_ch, hwx,
          nonUnitLetters_cons_of_not_isUnit hna, List.map_cons]
      rw [hax_list, List.sum_cons]
      exact Set.add_mem_add h1_mem hm

private lemma length_mem_sum_nonUnitLengthSets_prod
    (z : List {c : Monoid.CoprodI H // Irreducible c}) :
    z.length ∈ (nonUnitLengthSets (z.map Subtype.val).prod).sum := by
  induction z with
  | nil =>
    simp [nonUnitLengthSets_one]
  | cons c zs ih =>
    obtain ⟨u, v, i, a, hu, hv, ha, hc_eq⟩ := irreducible_coprodI_iff.mp c.2
    set y := (zs.map Subtype.val).prod
    have hvy : zs.length ∈ (nonUnitLengthSets (v * y)).sum := by
      rwa [nonUnitLengthSets_isUnit_mul hv]
    have havy : 1 + zs.length ∈ (nonUnitLengthSets (Monoid.CoprodI.of a * (v * y))).sum :=
      add_one_mem_sum_nonUnitLengthSets_of_mul_of_irreducible ha hvy
    have huavy : 1 + zs.length ∈
        (nonUnitLengthSets (u * (Monoid.CoprodI.of a * (v * y)))).sum := by
      rwa [nonUnitLengthSets_isUnit_mul hu]
    have hprod_eq : (List.map Subtype.val (c :: zs)).prod =
        u * (Monoid.CoprodI.of a * (v * y)) := by
      simp [y, hc_eq, mul_assoc]
    rw [List.length_cons, Nat.add_comm, hprod_eq]
    exact huavy

/-- For a reduced word `w : Monoid.CoprodI.Word H` representing a non-unit in `Monoid.CoprodI H`,
its length set equals the Minkowski sum of the length sets `Monoid.lengthSet a_j` of its non-unit
letters `a_j`. -/
theorem lengthSet_word_prod_eq_list_sum {w : Monoid.CoprodI.Word H} (hw : ¬IsUnit w.prod) :
    Monoid.lengthSet w.prod =
      ((nonUnitLetters w.toList).map fun p ↦ Monoid.lengthSet p.2).sum := by
  apply Set.Subset.antisymm
  · rintro m hm
    obtain ⟨z, hz, rfl⟩ := Monoid.mem_lengthSet_iff.mp hm
    rw [Monoid.mem_atomicFactorizationsOf_iff, Monoid.atomicFactorizationMap_apply] at hz
    have hmem := length_mem_sum_nonUnitLengthSets_prod z.toList
    rwa [hz, nonUnitLengthSets, coprodEquivWord_prod] at hmem
  · have hex : ∃ p ∈ w.toList, ¬IsUnit p.2 := by
      by_contra hall
      push Not at hall
      exact hw (isUnit_word_prod_iff.mpr hall)
    have hprod : w.prod = (w.toList.map fun p ↦ Monoid.CoprodI.of p.2).prod := by
      rw [← coprodMk_wordToFreeMonoid, coprodMk_apply, toList_wordToFreeMonoid]
    rw [hprod]
    exact list_sum_nonUnit_subset_lengthSet hex

/-- Indexed `Finset.sum` formulation of the length set of a non-unit reduced word `w` in
`Monoid.CoprodI H`, summing `Monoid.lengthSet (w.toList[j]).2` over all positions
`j ∈ nonUnitIndices w.toList` whose letter `(w.toList[j]).2` is a non-unit. -/
theorem lengthSet_word_prod {w : Monoid.CoprodI.Word H} (hw : ¬IsUnit w.prod) :
    Monoid.lengthSet w.prod =
      ∑ j ∈ nonUnitIndices w.toList, Monoid.lengthSet (w.toList[j]).2 := by
  rw [lengthSet_word_prod_eq_list_sum hw,
    ← sum_nonUnitIndices_eq_list_sum w.toList fun p ↦ Monoid.lengthSet p.2]

/-- For a reduced formal word `a : FreeMonoid (Σ i, H i)` whose congruence class `coprodMk a` is a
non-unit in `Monoid.CoprodI H`, its length set equals the Minkowski sum of the length sets of the
non-unit letters of `a` (list-sum form). -/
theorem lengthSet_coprodMk_of_reduced_eq_list_sum {a : FreeMonoid (Σ i, H i)}
    (ha1 : ∀ p ∈ a.toList, p.2 ≠ 1) (hach : a.toList.IsChain fun p q ↦ p.1 ≠ q.1)
    (hna : ¬IsUnit (coprodMk a)) :
    Monoid.lengthSet (coprodMk a) =
      ((nonUnitLetters a.toList).map fun p ↦ Monoid.lengthSet p.2).sum := by
  let w : Monoid.CoprodI.Word H := ⟨a.toList, ha1, hach⟩
  have haw : coprodMk a = w.prod := by
    have hw_mk := coprodMk_wordToFreeMonoid w
    rw [wordToFreeMonoid_def] at hw_mk
    simpa [w, FreeMonoid.ofList_toList] using hw_mk
  rw [haw] at hna ⊢
  exact lengthSet_word_prod_eq_list_sum hna

/-- Indexed `Finset.sum` formulation of the length set of `coprodMk a` for a reduced formal word
`a : FreeMonoid (Σ i, H i)` representing a non-unit in `Monoid.CoprodI H`. -/
theorem lengthSet_coprodMk_of_reduced {a : FreeMonoid (Σ i, H i)}
    (ha1 : ∀ p ∈ a.toList, p.2 ≠ 1) (hach : a.toList.IsChain fun p q ↦ p.1 ≠ q.1)
    (hna : ¬IsUnit (coprodMk a)) :
    Monoid.lengthSet (coprodMk a) =
      ∑ j ∈ nonUnitIndices a.toList, Monoid.lengthSet (a.toList[j]).2 := by
  rw [lengthSet_coprodMk_of_reduced_eq_list_sum ha1 hach hna,
    ← sum_nonUnitIndices_eq_list_sum a.toList fun p ↦ Monoid.lengthSet p.2]

/-- For any non-unit `x : Monoid.CoprodI H`, `Monoid.lengthSet x` equals the Minkowski sum of the
length sets of the non-unit letters in its reduced representative `coprodEquivWord x` (list-sum
form). -/
theorem lengthSet_coprodI_eq_list_sum {x : Monoid.CoprodI H} (hx : ¬IsUnit x) :
    Monoid.lengthSet x =
      ((nonUnitLetters (coprodEquivWord x).toList).map fun p ↦ Monoid.lengthSet p.2).sum := by
  have hwx : ¬IsUnit (coprodEquivWord x).prod := by rwa [prod_coprodEquivWord]
  simpa only [prod_coprodEquivWord] using lengthSet_word_prod_eq_list_sum hwx

/-- For any non-unit `x : Monoid.CoprodI H`, `Monoid.lengthSet x` equals the indexed Minkowski
sum of `Monoid.lengthSet ((coprodEquivWord x).toList[j]).2` over `j ∈ nonUnitIndices` of the
reduced representative `coprodEquivWord x`. -/
theorem lengthSet_coprodI {x : Monoid.CoprodI H} (hx : ¬IsUnit x) :
    Monoid.lengthSet x =
      ∑ j ∈ nonUnitIndices (coprodEquivWord x).toList,
        Monoid.lengthSet ((coprodEquivWord x).toList[j]).2 := by
  have hwx : ¬IsUnit (coprodEquivWord x).prod := by rwa [prod_coprodEquivWord]
  simpa only [prod_coprodEquivWord] using lengthSet_word_prod hwx

end LengthSetCoproduct

/-! ### Index Language `\Gamma_{\mathcal{H}}` and System of Non-Zero Length Sets -/

section SystemOfLengthSets

variable {I : Type*}

private lemma nontrivial_units_iff_exists {M : Type*} [Monoid M] :
    Nontrivial Mˣ ↔ ∃ u : M, IsUnit u ∧ u ≠ 1 := by
  classical
  constructor
  · rintro ⟨u, v, huv⟩
    by_cases hu1 : (u : M) = 1
    · have hv1 : (v : M) ≠ 1 := fun hv1 ↦ huv (Units.ext (hu1.trans hv1.symm))
      exact ⟨v, v.isUnit, hv1⟩
    · exact ⟨u, u.isUnit, hu1⟩
  · rintro ⟨u, ⟨uu, rfl⟩, hne⟩
    exact ⟨uu, 1, fun h ↦ hne (congrArg Units.val h)⟩

/-- The index language `\Gamma_{\mathcal{H}} ⊆ FreeMonoid I` governing the system of non-zero
length sets of the coproduct of a family `H : I → Type*` of monoids:
1. if at least two distinct indices `i ≠ j` have non-trivial unit groups `(H i)ˣ` and `(H j)ˣ`,
   then `coprodIndexLanguage H` is the whole free monoid `Set.univ`;
2. if there is a unique index `i` with non-trivial `(H i)ˣ`, then `coprodIndexLanguage H` consists
   of all `I`-words without two consecutive letters both equal to `i`;
3. otherwise (when every `(H i)ˣ` is trivial), `coprodIndexLanguage H` consists of all non-empty
   `I`-words with pairwise distinct adjacent letters. -/
def coprodIndexLanguage (H : I → Type*) [∀ i, Monoid (H i)] : Set (FreeMonoid I) :=
  {w : FreeMonoid I |
    (∃ i j : I, i ≠ j ∧ Nontrivial (H i)ˣ ∧ Nontrivial (H j)ˣ) ∨
    ((∃! i : I, Nontrivial (H i)ˣ) ∧
      ∀ i : I, Nontrivial (H i)ˣ → w.toList.IsChain fun a b ↦ ¬(a = i ∧ b = i)) ∨
    ((∀ i : I, Subsingleton (H i)ˣ) ∧ w ≠ 1 ∧ w.toList.IsChain (· ≠ ·))}

/-- Definitional unfolding of `coprodIndexLanguage`. -/
theorem coprodIndexLanguage_def (H : I → Type*) [∀ i, Monoid (H i)] :
    coprodIndexLanguage H =
      {w : FreeMonoid I |
        (∃ i j : I, i ≠ j ∧ Nontrivial (H i)ˣ ∧ Nontrivial (H j)ˣ) ∨
        ((∃! i : I, Nontrivial (H i)ˣ) ∧
          ∀ i : I, Nontrivial (H i)ˣ → w.toList.IsChain fun a b ↦ ¬(a = i ∧ b = i)) ∨
        ((∀ i : I, Subsingleton (H i)ˣ) ∧ w ≠ 1 ∧ w.toList.IsChain (· ≠ ·))} := by rfl

/-- Membership characterization for `coprodIndexLanguage H`. -/
@[simp, grind =]
theorem mem_coprodIndexLanguage_iff {H : I → Type*} [∀ i, Monoid (H i)] {w : FreeMonoid I} :
    w ∈ coprodIndexLanguage H ↔
      (∃ i j : I, i ≠ j ∧ Nontrivial (H i)ˣ ∧ Nontrivial (H j)ˣ) ∨
      ((∃! i : I, Nontrivial (H i)ˣ) ∧
        ∀ i : I, Nontrivial (H i)ˣ → w.toList.IsChain fun a b ↦ ¬(a = i ∧ b = i)) ∨
      ((∀ i : I, Subsingleton (H i)ˣ) ∧ w ≠ 1 ∧ w.toList.IsChain (· ≠ ·)) := by
  rw [coprodIndexLanguage_def]
  rfl

/-- If at least two distinct indices have non-trivial unit groups, `coprodIndexLanguage H` is
`Set.univ`. -/
theorem coprodIndexLanguage_of_two_nontrivial {H : I → Type*} [∀ i, Monoid (H i)]
    {i j : I} (hij : i ≠ j) (hi : Nontrivial (H i)ˣ) (hj : Nontrivial (H j)ˣ) :
    coprodIndexLanguage H = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ mem_coprodIndexLanguage_iff.mpr (Or.inl ⟨i, j, hij, hi, hj⟩)

/-- If `i` is the unique index with a non-trivial unit group `(H i)ˣ`, `coprodIndexLanguage H` is
the set of all `I`-words without two consecutive letters both equal to `i`. -/
theorem coprodIndexLanguage_of_unique_nontrivial {H : I → Type*} [∀ i, Monoid (H i)]
    {i : I} (hi : Nontrivial (H i)ˣ) (huniq : ∀ j : I, Nontrivial (H j)ˣ → j = i) :
    coprodIndexLanguage H =
      {w : FreeMonoid I | w.toList.IsChain fun a b ↦ ¬(a = i ∧ b = i)} := by
  classical
  ext w
  rw [mem_coprodIndexLanguage_iff]
  have hnot2 : ¬∃ i₁ i₂ : I, i₁ ≠ i₂ ∧ Nontrivial (H i₁)ˣ ∧ Nontrivial (H i₂)ˣ := by
    rintro ⟨i₁, i₂, hne, h1, h2⟩
    exact hne ((huniq i₁ h1).trans (huniq i₂ h2).symm)
  have hexu : ∃! j : I, Nontrivial (H j)ˣ := ⟨i, hi, huniq⟩
  have hnot3 : ¬∀ j : I, Subsingleton (H j)ˣ := fun hall ↦
    not_subsingleton_iff_nontrivial.mpr hi (hall i)
  simp only [hnot2, hexu, hnot3, false_or, true_and, false_and, or_false, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h i hi, fun hw j hj ↦ huniq j hj ▸ hw⟩

/-- If every summand has a trivial unit group, `coprodIndexLanguage H` is the set of all non-empty
`I`-words whose consecutive letters are distinct. -/
theorem coprodIndexLanguage_of_forall_subsingleton {H : I → Type*} [∀ i, Monoid (H i)]
    (hall : ∀ i : I, Subsingleton (H i)ˣ) :
    coprodIndexLanguage H = {w : FreeMonoid I | w ≠ 1 ∧ w.toList.IsChain (· ≠ ·)} := by
  classical
  ext w
  rw [mem_coprodIndexLanguage_iff]
  have hnot_nt : ∀ i : I, ¬Nontrivial (H i)ˣ := fun i ↦
    not_nontrivial_iff_subsingleton.mpr (hall i)
  have hnot2 : ¬∃ i j : I, i ≠ j ∧ Nontrivial (H i)ˣ ∧ Nontrivial (H j)ˣ := by
    rintro ⟨i, _, _, hi, _⟩
    exact hnot_nt i hi
  have hnot1 : ¬∃! i : I, Nontrivial (H i)ˣ := by
    rintro ⟨i, hi, _⟩
    exact hnot_nt i hi
  simp [hnot2, hnot1, hall]

private lemma mem_coprodIndexLanguage_iff_isChain_of_ne_one {H : I → Type*} [∀ i, Monoid (H i)]
    {w : FreeMonoid I} (hw : w ≠ 1) :
    w ∈ coprodIndexLanguage H ↔
      w.toList.IsChain fun a b ↦ a ≠ b ∨ ∃ k : I, k ≠ a ∧ Nontrivial (H k)ˣ := by
  classical
  by_cases h2 : ∃ i j : I, i ≠ j ∧ Nontrivial (H i)ˣ ∧ Nontrivial (H j)ˣ
  · rcases h2 with ⟨i, j, hij, hi, hj⟩
    rw [coprodIndexLanguage_of_two_nontrivial hij hi hj]
    simp only [Set.mem_univ, true_iff]
    refine List.isChain_iff_getElem.mpr fun n hn ↦ Or.inr ?_
    by_cases ha : w.toList[n] = i
    · exact ⟨j, ha ▸ hij.symm, hj⟩
    · exact ⟨i, Ne.symm ha, hi⟩
  · by_cases h1 : ∃! i : I, Nontrivial (H i)ˣ
    · rcases h1 with ⟨i₀, hi₀, huniq⟩
      rw [coprodIndexLanguage_of_unique_nontrivial hi₀ huniq, Set.mem_ofPred_eq]
      refine ⟨fun hch ↦ hch.imp fun {a b} hab ↦ ?_, fun hch ↦ hch.imp fun {a b} hab ↦ ?_⟩
      · by_cases ne_ab : a ≠ b
        · exact Or.inl ne_ab
        · push Not at ne_ab
          have hai₀ : a ≠ i₀ := fun hai₀ ↦ hab ⟨hai₀, ne_ab.symm.trans hai₀⟩
          exact Or.inr ⟨i₀, hai₀.symm, hi₀⟩
      · rintro ⟨rfl, rfl⟩
        rcases hab with hne | ⟨k, hka, hk⟩
        · exact hne rfl
        · exact hka (huniq k hk)
    · have hall : ∀ i : I, Subsingleton (H i)ˣ := fun i ↦ by
        rw [← not_nontrivial_iff_subsingleton]
        intro hi
        exact h1 ⟨i, hi, fun j hj ↦ Classical.byContradiction fun hji ↦
          h2 ⟨j, i, hji, hj, hi⟩⟩
      rw [coprodIndexLanguage_of_forall_subsingleton hall, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hch⟩ ↦ hch.imp fun {a b} hab ↦ Or.inl hab,
        fun hch ↦ ⟨hw, hch.imp fun {a b} hab ↦ ?_⟩⟩
      rcases hab with hne | ⟨k, _, hk⟩
      · exact hne
      · exact absurd (hall k) (not_subsingleton_iff_nontrivial.mpr hk)

private lemma isChain_nonUnitLetters {H : I → Type*} [∀ i, Monoid (H i)]
    {l : List (Σ i, H i)} (hne1 : ∀ p ∈ l, p.2 ≠ 1)
    (hch : l.IsChain fun p q ↦ p.1 ≠ q.1) :
    (nonUnitLetters l).IsChain
      fun p q ↦ p.1 ≠ q.1 ∨ ∃ k : I, k ≠ p.1 ∧ Nontrivial (H k)ˣ := by
  classical
  induction l with
  | nil => simp
  | cons x tl ih =>
    have htl_ne1 : ∀ p ∈ tl, p.2 ≠ 1 := fun p hp ↦ hne1 p (List.mem_cons_of_mem _ hp)
    have htl_ch : tl.IsChain fun p q ↦ p.1 ≠ q.1 := hch.tail
    by_cases hx : IsUnit x.2
    · rw [nonUnitLetters_cons_of_isUnit hx]
      exact ih htl_ne1 htl_ch
    · rw [nonUnitLetters_cons_of_not_isUnit hx]
      refine List.isChain_cons.mpr ⟨fun q hq ↦ ?_, ih htl_ne1 htl_ch⟩
      rcases tl with _ | ⟨y, tl₂⟩
      · simp at hq
      · have hxy : x.1 ≠ y.1 := (List.isChain_cons_cons.mp hch).1
        by_cases hy : IsUnit y.2
        · have hy1 : y.2 ≠ 1 := hne1 y (List.mem_cons_of_mem _ List.mem_cons_self)
          exact Or.inr ⟨y.1, hxy.symm, nontrivial_units_iff_exists.mpr ⟨y.2, hy, hy1⟩⟩
        · rw [nonUnitLetters_cons_of_not_isUnit hy, List.head?_cons, Option.mem_def,
            Option.some.injEq] at hq
          exact Or.inl (hq ▸ hxy)

private lemma exists_reduced_list_of_isChain {H : I → Type*} [∀ i, Monoid (H i)]
    {l : List (Σ i, H i)} (hl_ne : l ≠ []) (hl_nu : ∀ p ∈ l, ¬IsUnit p.2)
    (hch : l.IsChain fun p q ↦ p.1 ≠ q.1 ∨ ∃ k : I, k ≠ p.1 ∧ Nontrivial (H k)ˣ) :
    ∃ b : List (Σ i, H i),
      b.head? = l.head? ∧
      (∀ p ∈ b, p.2 ≠ 1) ∧
      (b.IsChain fun p q ↦ p.1 ≠ q.1) ∧
      nonUnitLetters b = l := by
  classical
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons p rest ih =>
    have hp_nu : ¬IsUnit p.2 := hl_nu p List.mem_cons_self
    have hp1 : p.2 ≠ 1 := fun h1 ↦ hp_nu (h1 ▸ isUnit_one)
    rcases rest with _ | ⟨q, tl⟩
    · refine ⟨[p], rfl, ?_, List.isChain_singleton p,
        by rw [nonUnitLetters_cons_of_not_isUnit hp_nu, nonUnitLetters_nil]⟩
      intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hp1
    · obtain ⟨hpq, hch_rest⟩ := List.isChain_cons_cons.mp hch
      obtain ⟨b_tl, hhead, hb_ne1, hb_ch, hb_filt⟩ :=
        ih (List.cons_ne_nil q tl) (fun x hx ↦ hl_nu x (List.mem_cons_of_mem _ hx)) hch_rest
      by_cases hpq_idx : p.1 ≠ q.1
      · refine ⟨p :: b_tl, rfl, ?_, ?_,
          by rw [nonUnitLetters_cons_of_not_isUnit hp_nu, hb_filt]⟩
        · intro x hx
          exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hp1) (hb_ne1 x)
        · refine List.isChain_cons.mpr ⟨fun x hx ↦ ?_, hb_ch⟩
          rw [hhead, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          exact hx ▸ hpq_idx
      · push Not at hpq_idx
        rcases hpq with hne | ⟨k, hkp, hk⟩
        · exact absurd hpq_idx hne
        · obtain ⟨u, hu, hu1⟩ := nontrivial_units_iff_exists.mp hk
          refine ⟨p :: ⟨k, u⟩ :: b_tl, rfl, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact hp1
            · exact (List.mem_cons.mp hmem).elim (fun h ↦ h ▸ hu1) (hb_ne1 x)
          · refine List.isChain_cons_cons.mpr ⟨hkp.symm, List.isChain_cons.mpr ⟨fun x hx ↦ ?_,
              hb_ch⟩⟩
            rw [hhead, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            rw [← hx, ← hpq_idx]; exact hkp
          · rw [nonUnitLetters_cons_of_not_isUnit hp_nu, nonUnitLetters_cons_of_isUnit hu,
              hb_filt]

/-- System of non-zero length sets of the free product `Monoid.CoprodI H`: `L` belongs to
`Monoid.posLengthSetSystem (Monoid.CoprodI H)` if and only if `L` is the Minkowski sum
`L_1 + ... + L_n` of non-zero length sets `L_r ∈ Monoid.posLengthSetSystem (H i_r)` over a
non-empty index word `w = i_1 * ... * i_n ∈ coprodIndexLanguage H` (`w ≠ 1` guards the empty
0-ary sum `(0 : Set ℕ) = {0}` corresponding to positive word length `n ∈ ℕ⁺`). -/
theorem posLengthSetSystem_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] :
    Monoid.posLengthSetSystem (Monoid.CoprodI H) =
      ⋃ (w ∈ coprodIndexLanguage H) (_ : w ≠ 1),
        {L : Set ℕ | ∃ Ls : Fin w.toList.length → Set ℕ,
          (∀ r : Fin w.toList.length,
            Ls r ∈ Monoid.posLengthSetSystem (H (w.toList[r]))) ∧
          L = ∑ r : Fin w.toList.length, Ls r} := by
  let _ : IsAtomicMulMonoid (Monoid.CoprodI H) := isAtomicMulMonoid_coprodI H
  ext L
  rw [IsAtomicMulMonoid.mem_posLengthSetSystem_iff]
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨x, hx, rfl⟩
    let wx := coprodEquivWord x
    let l' := nonUnitLetters wx.toList
    have hl'_ne : l' ≠ [] := fun hnil ↦ by
      have hall : ∀ p ∈ wx.toList, IsUnit p.2 := fun p hp ↦ by
        by_contra hnu
        have : p ∈ l' := mem_nonUnitLetters_iff.mpr ⟨hp, hnu⟩
        rw [hnil] at this; cases this
      have hwx_u : IsUnit wx.prod := isUnit_word_prod_iff.mpr hall
      rw [prod_coprodEquivWord] at hwx_u; exact hx hwx_u
    let wi : FreeMonoid I := FreeMonoid.ofList (l'.map Sigma.fst)
    have hwi_toList : wi.toList = l'.map Sigma.fst := FreeMonoid.toList_ofList _
    have hwi_ne : wi ≠ 1 := fun h1 ↦ by
      have : l'.map Sigma.fst = [] := by rw [← hwi_toList, h1, FreeMonoid.toList_one]
      exact hl'_ne (List.map_eq_nil_iff.mp this)
    have hwi_mem : wi ∈ coprodIndexLanguage H := by
      rw [mem_coprodIndexLanguage_iff_isChain_of_ne_one hwi_ne, hwi_toList, List.isChain_map]
      exact isChain_nonUnitLetters wx.ne_one wx.chain_ne
    have hlen : wi.toList.length = l'.length := by simp [hwi_toList]
    let Ls : Fin wi.toList.length → Set ℕ :=
      fun r ↦ Monoid.lengthSet (l'[r.1]'(hlen ▸ r.2)).2
    refine ⟨wi, hwi_mem, hwi_ne, Ls, fun r ↦ ?_, ?_⟩
    · have hp_mem : l'[r.1]'(hlen ▸ r.2) ∈ l' := List.getElem_mem _
      have hp_nu : ¬IsUnit (l'[r.1]'(hlen ▸ r.2)).2 := (mem_nonUnitLetters_iff.mp hp_mem).2
      have hidx : wi.toList[r] = (l'[r.1]'(hlen ▸ r.2)).1 := by simp [hwi_toList]
      rw [hidx, IsAtomicMulMonoid.mem_posLengthSetSystem_iff]
      exact ⟨(l'[r.1]'(hlen ▸ r.2)).2, hp_nu, rfl⟩
    · rw [lengthSet_coprodI_eq_list_sum hx]
      change (l'.map fun p ↦ Monoid.lengthSet p.2).sum = ∑ r : Fin wi.toList.length, Ls r
      rw [← Fin.sum_univ_fun_getElem l' (fun p ↦ Monoid.lengthSet p.2),
        ← Fin.sum_congr' (fun r : Fin l'.length ↦ Monoid.lengthSet l'[r.1].2) hlen]
      rfl
  · rintro ⟨w, hw_mem, hw_ne, Ls, hLs, rfl⟩
    choose a ha_nu ha_eq using fun r : Fin w.toList.length ↦
      (IsAtomicMulMonoid.mem_posLengthSetSystem_iff.mp (hLs r))
    let l : List (Σ i, H i) := List.ofFn fun r : Fin w.toList.length ↦ ⟨w.toList[r], a r⟩
    have hl_ne : l ≠ [] := fun hnil ↦ by
      have hlen0 : w.toList.length = 0 := by simpa [l] using congrArg List.length hnil
      exact hw_ne (FreeMonoid.ext (List.eq_nil_of_length_eq_zero hlen0))
    have hl_nu : ∀ p ∈ l, ¬IsUnit p.2 := fun p hp ↦ by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hp; exact ha_nu r
    have hl_fst : l.map Sigma.fst = w.toList := by rw [List.map_ofFn]; exact List.ofFn_getElem
    have hl_ch : l.IsChain fun p q ↦ p.1 ≠ q.1 ∨ ∃ k : I, k ≠ p.1 ∧ Nontrivial (H k)ˣ := by
      have hw_ch := (mem_coprodIndexLanguage_iff_isChain_of_ne_one hw_ne).mp hw_mem
      rwa [← hl_fst, List.isChain_map] at hw_ch
    obtain ⟨b_list, _, hb_ne1, hb_ch, hb_filt⟩ :=
      exists_reduced_list_of_isChain hl_ne hl_nu hl_ch
    let bw : Monoid.CoprodI.Word H := ⟨b_list, hb_ne1, hb_ch⟩
    have hbw_nu : ¬IsUnit bw.prod := fun hu ↦ by
      obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil l hl_ne
      have hp_b : p ∈ b_list := (mem_nonUnitLetters_iff.mp (hb_filt ▸ hp)).1
      exact hl_nu p hp (isUnit_word_prod_iff.mp hu p hp_b)
    refine ⟨bw.prod, hbw_nu, ?_⟩
    rw [lengthSet_word_prod_eq_list_sum hbw_nu]
    have hbw_toList : bw.toList = b_list := rfl
    rw [hbw_toList, hb_filt]
    have hmap_eq : (l.map fun p ↦ Monoid.lengthSet p.2) = List.ofFn Ls := by
      simp only [l, List.map_ofFn]; congr 1; funext r; exact (ha_eq r).symm
    rw [hmap_eq, Fin.sum_ofFn]

end SystemOfLengthSets

/-! ### Unions of Length Sets of the Free Product -/

section UnionsOfLengthSets

variable {I : Type*}

private lemma mem_posLengthSetSystem_of_pos_mem {M : Type*} [Monoid M] {L : Set ℕ} {k : ℕ}
    (hL : L ∈ Monoid.lengthSetSystem M) (hk : 0 < k) (hkL : k ∈ L) :
    L ∈ Monoid.posLengthSetSystem M := by
  rw [Monoid.mem_posLengthSetSystem_iff]
  refine ⟨hL, fun h0 ↦ ?_⟩
  rw [h0, Set.mem_singleton_iff] at hkL
  omega

/-- Elementwise characterization of `Monoid.unionOfLengthSets (Monoid.CoprodI H) k` for `0 < k`:
`m ∈ Monoid.unionOfLengthSets (Monoid.CoprodI H) k` if and only if there exist an index word
`w ∈ coprodIndexLanguage H` and positive integers `ks : Fin w.toList.length → ℕ` summing to `k`
such that `m` belongs to the Minkowski sum of `Monoid.unionOfLengthSets (H (w.toList[r])) (ks r)`.
-/
theorem mem_unionOfLengthSets_coprodI_iff {H : I → Type*} [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] {k m : ℕ} (hk : 0 < k) :
    m ∈ Monoid.unionOfLengthSets (Monoid.CoprodI H) k ↔
      ∃ w ∈ coprodIndexLanguage H, ∃ ks : Fin w.toList.length → ℕ,
        (∀ r, 0 < ks r) ∧ ∑ r, ks r = k ∧
        m ∈ ∑ r : Fin w.toList.length,
          Monoid.unionOfLengthSets (H (w.toList[r])) (ks r) := by
  classical
  constructor
  · intro hm
    obtain ⟨L, hL_sys, hkL, hmL⟩ := Monoid.mem_unionOfLengthSets_iff.mp hm
    have hL_pos : L ∈ Monoid.posLengthSetSystem (Monoid.CoprodI H) :=
      mem_posLengthSetSystem_of_pos_mem hL_sys hk hkL
    rw [posLengthSetSystem_coprodI H] at hL_pos
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hL_pos
    obtain ⟨w, hw_mem, _, Ls, hLs, rfl⟩ := hL_pos
    obtain ⟨ks, hks_mem, hks_sum⟩ := (Set.mem_fintype_sum Ls k).mp hkL
    obtain ⟨ms, hms_mem, hms_sum⟩ := (Set.mem_fintype_sum Ls m).mp hmL
    refine ⟨w, hw_mem, ks, fun r ↦ ?_, hks_sum, ?_⟩
    · obtain ⟨x, hx_nu, hx_eq⟩ := IsAtomicMulMonoid.mem_posLengthSetSystem_iff.mp (hLs r)
      exact Monoid.pos_of_mem_lengthSet hx_nu (hx_eq ▸ hks_mem r)
    · refine (Set.mem_fintype_sum _ m).mpr ⟨ms, fun r ↦ ?_, hms_sum⟩
      exact Monoid.mem_unionOfLengthSets_iff.mpr
        ⟨Ls r, (Monoid.mem_posLengthSetSystem_iff.mp (hLs r)).1, hks_mem r, hms_mem r⟩
  · rintro ⟨w, hw_mem, ks, hks_pos, hks_sum, hm⟩
    have hw_ne : w ≠ 1 := by
      rintro rfl
      simp only [FreeMonoid.toList_one, List.length_nil, Fin.sum_univ_zero] at hks_sum
      omega
    obtain ⟨ms, hms_mem, hms_sum⟩ := (Set.mem_fintype_sum _ m).mp hm
    choose Ls hLs_sys hks_L hms_L using fun r : Fin w.toList.length ↦
      Monoid.mem_unionOfLengthSets_iff.mp (hms_mem r)
    have hLs_pos : ∀ r : Fin w.toList.length,
        Ls r ∈ Monoid.posLengthSetSystem (H (w.toList[r])) :=
      fun r ↦ mem_posLengthSetSystem_of_pos_mem (hLs_sys r) (hks_pos r) (hks_L r)
    have hsum_pos : (∑ r : Fin w.toList.length, Ls r) ∈
        Monoid.posLengthSetSystem (Monoid.CoprodI H) := by
      rw [posLengthSetSystem_coprodI H]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨w, hw_mem, hw_ne, Ls, hLs_pos, rfl⟩
    refine Monoid.mem_unionOfLengthSets_iff.mpr
      ⟨∑ r : Fin w.toList.length, Ls r,
        (Monoid.mem_posLengthSetSystem_iff.mp hsum_pos).1,
        (Set.mem_fintype_sum Ls k).mpr ⟨ks, hks_L, hks_sum⟩,
        (Set.mem_fintype_sum Ls m).mpr ⟨ms, hms_L, hms_sum⟩⟩

/-- For any positive integer `k`, the union of length sets containing `k` in `Monoid.CoprodI H`
equals the union over `w ∈ coprodIndexLanguage H` and positive compositions `ks` of `k` of the
Minkowski sums `∑ r, Monoid.unionOfLengthSets (H (w.toList[r])) (ks r)`. -/
theorem unionOfLengthSets_coprodI (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] {k : ℕ} (hk : 0 < k) :
    Monoid.unionOfLengthSets (Monoid.CoprodI H) k =
      ⋃ (w ∈ coprodIndexLanguage H)
        (ks : {ks : Fin w.toList.length → ℕ // (∀ r, 0 < ks r) ∧ ∑ r, ks r = k}),
        ∑ r : Fin w.toList.length,
          Monoid.unionOfLengthSets (H (w.toList[r])) (ks.1 r) := by
  ext m
  rw [mem_unionOfLengthSets_coprodI_iff hk]
  simp only [Set.mem_iUnion, Subtype.exists, exists_prop]
  constructor
  · rintro ⟨w, hw, ks, hpos, hsum, hm⟩
    exact ⟨w, hw, ks, ⟨hpos, hsum⟩, hm⟩
  · rintro ⟨w, hw, ks, ⟨hpos, hsum⟩, hm⟩
    exact ⟨w, hw, ks, hpos, hsum, hm⟩

/-- Equivalent `Set.sUnion` formulation of `unionOfLengthSets_coprodI` flattening the family of
Minkowski sums `{∑ r, Monoid.unionOfLengthSets (H (w.toList[r])) (ks r) | ks > 0, ∑ ks = k}`. -/
theorem unionOfLengthSets_coprodI_eq_sUnion (H : I → Type*) [∀ i, Monoid (H i)]
    [∀ i, IsAtomicMulMonoid (H i)] {k : ℕ} (hk : 0 < k) :
    Monoid.unionOfLengthSets (Monoid.CoprodI H) k =
      ⋃₀ (⋃ w ∈ coprodIndexLanguage H,
        {S : Set ℕ | ∃ ks : Fin w.toList.length → ℕ,
          (∀ r, 0 < ks r) ∧ (∑ r, ks r = k) ∧
          S = ∑ r : Fin w.toList.length,
            Monoid.unionOfLengthSets (H (w.toList[r])) (ks r)}) := by
  ext m
  rw [mem_unionOfLengthSets_coprodI_iff hk]
  simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨w, hw, ks, hpos, hsum, hm⟩
    exact ⟨_, ⟨w, hw, ks, hpos, hsum, rfl⟩, hm⟩
  · rintro ⟨_, ⟨w, hw, ks, hpos, hsum, rfl⟩, hm⟩
    exact ⟨w, hw, ks, hpos, hsum, hm⟩

end UnionsOfLengthSets

/-! ### Bundled `AtoMon.coprodObj` Arithmetic Invariants -/

namespace AtoMon

section CoprodObjLengthInvariants

variable {I : Type u} (H : I → AtoMon.{u})

/-- Length-set formula for non-unit elements of `AtoMon.coprodObj H` (indexed `Finset.sum`
form). -/
theorem lengthSet_coprodObj {x : coprodObj H} (hx : ¬IsUnit x) :
    Monoid.lengthSet x =
      ∑ j ∈ nonUnitIndices (coprodEquivWord (H := fun i ↦ H i) x).toList,
        Monoid.lengthSet ((coprodEquivWord (H := fun i ↦ H i) x).toList[j]).2 :=
  lengthSet_coprodI hx

/-- Length-set formula for non-unit elements of `AtoMon.coprodObj H` (list-sum form). -/
theorem lengthSet_coprodObj_eq_list_sum {x : coprodObj H} (hx : ¬IsUnit x) :
    Monoid.lengthSet x =
      ((nonUnitLetters (coprodEquivWord (H := fun i ↦ H i) x).toList).map
        fun p ↦ Monoid.lengthSet p.2).sum :=
  lengthSet_coprodI_eq_list_sum hx

/-- System of non-zero length sets of `AtoMon.coprodObj H`. -/
theorem posLengthSetSystem_coprodObj :
    Monoid.posLengthSetSystem (coprodObj H) =
      ⋃ (w ∈ coprodIndexLanguage fun i ↦ H i) (_ : w ≠ 1),
        {L : Set ℕ | ∃ Ls : Fin w.toList.length → Set ℕ,
          (∀ r : Fin w.toList.length,
            Ls r ∈ Monoid.posLengthSetSystem (H (w.toList[r]))) ∧
          L = ∑ r : Fin w.toList.length, Ls r} :=
  posLengthSetSystem_coprodI fun i ↦ H i

/-- Unions of length sets containing a positive integer `k` in `AtoMon.coprodObj H`. -/
theorem unionOfLengthSets_coprodObj {k : ℕ} (hk : 0 < k) :
    Monoid.unionOfLengthSets (coprodObj H) k =
      ⋃ (w ∈ coprodIndexLanguage fun i ↦ H i)
        (ks : {ks : Fin w.toList.length → ℕ // (∀ r, 0 < ks r) ∧ ∑ r, ks r = k}),
        ∑ r : Fin w.toList.length,
          Monoid.unionOfLengthSets (H (w.toList[r])) (ks.1 r) :=
  unionOfLengthSets_coprodI (fun i ↦ H i) hk

/-- Flattened `Set.sUnion` form of `AtoMon.unionOfLengthSets_coprodObj` for `0 < k`. -/
theorem unionOfLengthSets_coprodObj_eq_sUnion {k : ℕ} (hk : 0 < k) :
    Monoid.unionOfLengthSets (coprodObj H) k =
      ⋃₀ (⋃ w ∈ coprodIndexLanguage fun i ↦ H i,
        {S : Set ℕ | ∃ ks : Fin w.toList.length → ℕ,
          (∀ r, 0 < ks r) ∧ (∑ r, ks r = k) ∧
          S = ∑ r : Fin w.toList.length,
            Monoid.unionOfLengthSets (H (w.toList[r])) (ks r)}) :=
  unionOfLengthSets_coprodI_eq_sUnion (fun i ↦ H i) hk

end CoprodObjLengthInvariants

end AtoMon

end Papers.arxiv_2502_06610
