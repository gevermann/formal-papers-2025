module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishnu Paudel, James A. Sellers, Haiyang
   Wang, "Elementary Proofs of Recent Congruences for Overpartitions Wherein Non-Overlined Parts
   are Not Divisible by 6", arXiv:2508.03927, https://arxiv.org/abs/2508.03927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Overpartition.GeneratingSeries

import PaperLib.NumberTheory.QSeries.JacobiTripleProduct
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# Overpartitions Wherein Non-Overlined Parts Are Not Divisible by `\ell`

Enumerative foundations, small-weight examples, and generating series for the family
`\overline{R_\ell^*}(n)` counting overpartitions of `n` in which non-overlined parts are not
divisible by `\ell` (while overlined parts are unrestricted).

## Main declarations

- `Papers.arxiv_2508_03927.IsOverpartitionNonDiv`,
  `Papers.arxiv_2508_03927.overpartitionsNonDiv`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount`: predicate, finite set, and counting
  function `\overline{R_\ell^*}(n)`.
- `Papers.arxiv_2508_03927.overpartitionsNonDivEquiv`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_eq_sum_distincts_mul_restricted`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_eq_sum_antidiagonal`: canonical splitting
  bijection and Cauchy convolution formulas.
- `Papers.arxiv_2508_03927.card_partition_four`,
  `Papers.arxiv_2508_03927.overpartitionCount_four`,
  `Papers.arxiv_2508_03927.overpartitionNonDivCount_three_four`,
  `Papers.arxiv_2508_03927.mem_overpartitions_three_one_empty`,
  `Papers.arxiv_2508_03927.notMem_overpartitionsNonDiv_three_one_empty`,
  `Papers.arxiv_2508_03927.mem_overpartitions_three_one_singleton_one`,
  `Papers.arxiv_2508_03927.notMem_overpartitionsNonDiv_three_one_singleton_one`,
  `Papers.arxiv_2508_03927.mem_overpartitionsNonDiv_two_two_singleton_two`,
  `Papers.arxiv_2508_03927.exists_isOverpartitionNonDiv_and_not_three_four`: concrete examples
  at `n = 4` and `\ell = 3`.
- `Papers.arxiv_2508_03927.restrictedSeries`,
  `Papers.arxiv_2508_03927.overpartitionNonDivSeries`,
  `Papers.arxiv_2508_03927.overpartitionNonDivSeries_eq_distinctsSeries_mul_restrictedSeries`,
  `Papers.arxiv_2508_03927.restrictedSeries_nonDiv_mul_pentagonalSeries`,
  `Papers.arxiv_2508_03927.restrictedSeries_nonDiv_eq_partitionSeries_mul_expand`,
  `Papers.arxiv_2508_03927.overpartitionNonDivSeries_eq_overpartitionSeries_mul_expand`,
  `Papers.arxiv_2508_03927.overpartitionNonDivSeries_mul_pentagonalSeries_sq`: generating series
  and product identities.

## Source correspondence

Corresponds to Section 1 (Introduction, lines 124–149) of
`Overpartitions6-regular.tex`:

- Partition count `p(4) = 5`: `card_partition_four`.
- Overpartition count `\overline{p}(4) = 14`: `overpartitionCount_four`.
- Restricted overpartition count `\overline{R_\ell^*}(n)` and `\overline{R_3^*}(4) = 12`:
  `IsOverpartitionNonDiv`, `overpartitionsNonDiv`, `overpartitionNonDivCount`,
  `overpartitionNonDivCount_three_four`, and the explicit membership/non-membership witnesses
  for `(3, 1)`, `(3, \overline{1})`, and `(\overline{2}, 2)`.
- Generating function identity `\sum_{n=0}^\infty \overline{R_\ell^*}(n) q^n = f_2 f_\ell / f_1^2`:
  `overpartitionNonDivSeries_mul_pentagonalSeries_sq` (denominator-free over any commutative ring
  for `\ell ≠ 0`) and `overpartitionNonDivSeries_eq_tprod_inv` (quotient of infinite products
  over a Hausdorff field).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_03927

open Nat.Partition
open PowerSeries (X expand pentagonalSeries)
open scoped Finset PowerSeries PowerSeries.WithPiTopology

/-! ### Overpartitions with Non-Overlined Parts Not Divisible by `\ell` -/

/-- A pair `(p, S)` is an overpartition of `n` with non-overlined parts not divisible by `l` if
`S ⊆ p.parts.toFinset` marks the overlined parts and no part in `p.parts - S.val` is divisible by
`l`. -/
def IsOverpartitionNonDiv (l : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) : Prop :=
  IsOverpartition p S ∧ ∀ a ∈ p.parts - S.val, ¬ l ∣ a

/-- Definitional characterization of `IsOverpartitionNonDiv`. -/
theorem isOverpartitionNonDiv_def (l : ℕ) {n : ℕ} (p : Nat.Partition n) (S : Finset ℕ) :
    IsOverpartitionNonDiv l p S ↔ IsOverpartition p S ∧ ∀ a ∈ p.parts - S.val, ¬ l ∣ a :=
  Iff.rfl

@[simp, grind =]
theorem isOverpartitionNonDiv_iff {l n : ℕ} {p : Nat.Partition n} {S : Finset ℕ} :
    IsOverpartitionNonDiv l p S ↔ IsOverpartition p S ∧ ∀ a ∈ p.parts - S.val, ¬ l ∣ a :=
  Iff.rfl

/-- Decidability of `IsOverpartitionNonDiv`. -/
instance instDecidableIsOverpartitionNonDiv (l : ℕ) {n : ℕ} (p : Nat.Partition n)
    (S : Finset ℕ) : Decidable (IsOverpartitionNonDiv l p S) :=
  inferInstanceAs (Decidable (IsOverpartition p S ∧ ∀ a ∈ p.parts - S.val, ¬ l ∣ a))

/-- The finite set of overpartitions of `n` whose non-overlined parts are not divisible by `l`. -/
def overpartitionsNonDiv (l n : ℕ) : Finset (Nat.Partition n × Finset ℕ) :=
  (overpartitions n).filter fun x ↦ ∀ a ∈ x.1.parts - x.2.val, ¬ l ∣ a

/-- Definitional description of `overpartitionsNonDiv`. -/
theorem overpartitionsNonDiv_def (l n : ℕ) :
    overpartitionsNonDiv l n =
      (overpartitions n).filter fun x ↦ ∀ a ∈ x.1.parts - x.2.val, ¬ l ∣ a :=
  rfl

@[simp, grind =]
theorem mem_overpartitionsNonDiv {l n : ℕ} {x : Nat.Partition n × Finset ℕ} :
    x ∈ overpartitionsNonDiv l n ↔ IsOverpartitionNonDiv l x.1 x.2 := by
  rw [overpartitionsNonDiv_def, Finset.mem_filter, mem_overpartitions, isOverpartitionNonDiv_iff]

/-- The counting function `\overline{R_\ell^*}(n)` of overpartitions of `n` whose non-overlined
parts are not divisible by `l`. -/
def overpartitionNonDivCount (l n : ℕ) : ℕ := (overpartitionsNonDiv l n).card

/-- Definitional unfolding of `overpartitionNonDivCount`. -/
theorem overpartitionNonDivCount_def (l n : ℕ) :
    overpartitionNonDivCount l n = (overpartitionsNonDiv l n).card :=
  rfl

private theorem sigma_forget_injective {l n : ℕ} :
    Function.Injective
      (fun y : Σ k : Fin (n + 1),
          {p // p ∈ distincts k.1} × {q // q ∈ restricted (n - k.1) (fun a ↦ ¬ l ∣ a)} ↦
        (⟨y.1, y.2.1, y.2.2.1⟩ :
          Σ k : Fin (n + 1), {p // p ∈ distincts k.1} × Nat.Partition (n - k.1))) := by
  rintro ⟨k₁, p₁, ⟨q₁, hq₁⟩⟩ ⟨k₂, p₂, ⟨q₂, hq₂⟩⟩ h
  cases h
  rfl

/-- Canonical bijection splitting an overpartition in `overpartitionsNonDiv l n` into the distinct
partition formed by its overlined parts (summing to `k ≤ n`) and the remaining partition of `n - k`
whose parts are not divisible by `l`. -/
def overpartitionsNonDivEquiv (l n : ℕ) :
    {x // x ∈ overpartitionsNonDiv l n} ≃
      Σ k : Fin (n + 1),
        {p // p ∈ distincts k.1} × {q // q ∈ restricted (n - k.1) (fun a ↦ ¬ l ∣ a)} where
  toFun x :=
    have hx := mem_overpartitionsNonDiv.mp x.2
    have hOver : x.1 ∈ overpartitions n := mem_overpartitions.mpr hx.1
    let y := overpartitionsEquiv n ⟨x.1, hOver⟩
    ⟨y.1, y.2.1, ⟨y.2.2, by
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha
      rw [overpartitionsEquiv_apply_snd_snd_parts] at ha
      exact hx.2 a ha⟩⟩
  invFun y :=
    let y₀ : Σ k : Fin (n + 1), {p // p ∈ distincts k.1} × Nat.Partition (n - k.1) :=
      ⟨y.1, y.2.1, y.2.2.1⟩
    let x₀ := (overpartitionsEquiv n).symm y₀
    have hparts : x₀.1.1.parts - x₀.1.2.val = y.2.2.1.parts := by
      rw [← overpartitionsEquiv_apply_snd_snd_parts n x₀]
      exact congrArg (fun z ↦ z.2.2.parts) ((overpartitionsEquiv n).apply_symm_apply y₀)
    ⟨x₀.1, mem_overpartitionsNonDiv.mpr ⟨mem_overpartitions.mp x₀.2, by
      intro a ha
      rw [hparts] at ha
      have hq := y.2.2.2
      simp only [restricted, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact hq a ha⟩⟩
  left_inv x := by
    refine Subtype.ext ?_
    dsimp
    exact congrArg Subtype.val ((overpartitionsEquiv n).symm_apply_apply
      ⟨x.1, mem_overpartitions.mpr (mem_overpartitionsNonDiv.mp x.2).1⟩)
  right_inv y := by
    apply sigma_forget_injective
    dsimp
    exact (overpartitionsEquiv n).apply_symm_apply ⟨y.1, y.2.1, y.2.2.1⟩

@[simp]
theorem overpartitionsNonDivEquiv_apply_fst_val (l n : ℕ)
    (x : {x // x ∈ overpartitionsNonDiv l n}) :
    (overpartitionsNonDivEquiv l n x).1.1 = x.1.2.sum id := by
  dsimp [overpartitionsNonDivEquiv]
  exact overpartitionsEquiv_apply_fst_val n _

@[simp]
theorem overpartitionsNonDivEquiv_apply_snd_fst_parts (l n : ℕ)
    (x : {x // x ∈ overpartitionsNonDiv l n}) :
    (overpartitionsNonDivEquiv l n x).2.1.1.parts = x.1.2.val := by
  dsimp [overpartitionsNonDivEquiv]
  exact overpartitionsEquiv_apply_snd_fst_parts n _

@[simp]
theorem overpartitionsNonDivEquiv_apply_snd_snd_parts (l n : ℕ)
    (x : {x // x ∈ overpartitionsNonDiv l n}) :
    (overpartitionsNonDivEquiv l n x).2.2.1.parts = x.1.1.parts - x.1.2.val := by
  dsimp [overpartitionsNonDivEquiv]
  exact overpartitionsEquiv_apply_snd_snd_parts n _

@[simp]
theorem overpartitionsNonDivEquiv_symm_apply_fst_parts (l n : ℕ)
    (y : Σ k : Fin (n + 1),
      {p // p ∈ distincts k.1} × {q // q ∈ restricted (n - k.1) (fun a ↦ ¬ l ∣ a)}) :
    ((overpartitionsNonDivEquiv l n).symm y).1.1.parts = y.2.1.1.parts + y.2.2.1.parts := by
  dsimp [overpartitionsNonDivEquiv]
  exact overpartitionsEquiv_symm_apply_fst_parts n _

@[simp]
theorem overpartitionsNonDivEquiv_symm_apply_snd (l n : ℕ)
    (y : Σ k : Fin (n + 1),
      {p // p ∈ distincts k.1} × {q // q ∈ restricted (n - k.1) (fun a ↦ ¬ l ∣ a)}) :
    ((overpartitionsNonDivEquiv l n).symm y).1.2 = y.2.1.1.parts.toFinset := by
  dsimp [overpartitionsNonDivEquiv]
  exact overpartitionsEquiv_symm_apply_snd n _

/-- Cauchy convolution formula for `\overline{R_\ell^*}(n)` over `Finset.range (n + 1)`. -/
theorem overpartitionNonDivCount_eq_sum_distincts_mul_restricted (l n : ℕ) :
    overpartitionNonDivCount l n =
      ∑ k ∈ Finset.range (n + 1),
        (distincts k).card * (restricted (n - k) (fun a ↦ ¬ l ∣ a)).card := by
  rw [overpartitionNonDivCount_def, ← Fintype.card_coe,
    Fintype.card_congr (overpartitionsNonDivEquiv l n), Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe]
  exact Fin.sum_univ_eq_sum_range
    (fun k ↦ (distincts k).card * (restricted (n - k) (fun a ↦ ¬ l ∣ a)).card) (n + 1)

/-- Cauchy convolution formula for `\overline{R_\ell^*}(n)` in antidiagonal form. -/
theorem overpartitionNonDivCount_eq_sum_antidiagonal (l n : ℕ) :
    overpartitionNonDivCount l n =
      ∑ x ∈ Finset.antidiagonal n,
        (distincts x.1).card * (restricted x.2 (fun a ↦ ¬ l ∣ a)).card := by
  rw [overpartitionNonDivCount_eq_sum_distincts_mul_restricted,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (distincts a).card * (restricted b (fun a ↦ ¬ l ∣ a)).card)]

@[simp]
theorem overpartitionNonDivCount_zero (l : ℕ) : overpartitionNonDivCount l 0 = 1 := by
  rw [overpartitionNonDivCount_eq_sum_distincts_mul_restricted]
  have hd : distincts 0 = {default} := by
    ext p
    simp [distincts, Subsingleton.elim p default]
  have hr : restricted 0 (fun a ↦ ¬ l ∣ a) = {default} := by
    ext p
    simp [restricted, Subsingleton.elim p default]
  simp [hd, hr]

/-! ### Concrete Paper Examples at `n = 4` and `\ell = 3` -/

private theorem sort_coe_of_pairwise {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 ↦ by omega)
    (Multiset.pairwise_sort _ _) h (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) _))

private theorem ofList_parts_eq {n : ℕ} (l : List ℕ) (hl : ∀ a ∈ l, 0 < a) (hs : l.sum = n) :
    (ofSums n (l : Multiset ℕ) (by simpa using hs)).parts = l := by
  simp only [ofSums_parts]
  exact Multiset.filter_eq_self.mpr fun a ha ↦ (hl a (Multiset.mem_coe.mp ha)).ne'

private theorem image_sort_parts_four :
    (Finset.univ : Finset (Nat.Partition 4)).image (fun μ ↦ μ.parts.sort (· ≥ ·)) =
      {[4], [3, 1], [2, 2], [2, 1, 1], [1, 1, 1, 1]} := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  refine ⟨fun ⟨μ, hμ⟩ ↦ hμ ▸ sort_parts_four μ, ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl)
  · refine ⟨ofSums 4 ([4] : Multiset ℕ) (by decide), ?_⟩
    rw [ofList_parts_eq [4] (by decide) (by decide)]
    exact sort_coe_of_pairwise (by decide)
  · refine ⟨ofSums 4 ([3, 1] : Multiset ℕ) (by decide), ?_⟩
    rw [ofList_parts_eq [3, 1] (by decide) (by decide)]
    exact sort_coe_of_pairwise (by decide)
  · refine ⟨ofSums 4 ([2, 2] : Multiset ℕ) (by decide), ?_⟩
    rw [ofList_parts_eq [2, 2] (by decide) (by decide)]
    exact sort_coe_of_pairwise (by decide)
  · refine ⟨ofSums 4 ([2, 1, 1] : Multiset ℕ) (by decide), ?_⟩
    rw [ofList_parts_eq [2, 1, 1] (by decide) (by decide)]
    exact sort_coe_of_pairwise (by decide)
  · refine ⟨ofSums 4 ([1, 1, 1, 1] : Multiset ℕ) (by decide), ?_⟩
    rw [ofList_parts_eq [1, 1, 1, 1] (by decide) (by decide)]
    exact sort_coe_of_pairwise (by decide)

/-- Exact evaluation of the partition number `p(4) = 5`. -/
theorem card_partition_four : Fintype.card (Nat.Partition 4) = 5 := by
  rw [← Finset.card_univ,
    ← Finset.card_image_of_injective Finset.univ (sort_parts_injective (n := 4)),
    image_sort_parts_four]
  decide

/-- Exact evaluation `\overline{p}(4) = 14`. -/
theorem overpartitionCount_four : overpartitionCount 4 = 14 := by
  have hcongr : ∑ p : Nat.Partition 4, 2 ^ p.parts.toFinset.card =
      ∑ p ∈ (Finset.univ : Finset (Nat.Partition 4)),
        2 ^ (p.parts.sort (· ≥ ·)).toFinset.card := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hfin : p.parts.toFinset = (p.parts.sort (· ≥ ·)).toFinset := by
      ext a; simp [Multiset.mem_sort]
    rw [hfin]
  have himg := Finset.sum_image (f := fun w : List ℕ ↦ 2 ^ w.toFinset.card)
    (s := (Finset.univ : Finset (Nat.Partition 4))) (g := fun μ ↦ μ.parts.sort (· ≥ ·))
    (fun a _ b _ h ↦ sort_parts_injective h)
  rw [overpartitionCount_eq_sum_two_pow, hcongr, ← himg, image_sort_parts_four]
  decide

/-- Membership of the overpartition `(3, 1)` (with no overlined parts) in `overpartitions 4`. -/
theorem mem_overpartitions_three_one_empty :
    (Nat.Partition.ofSums 4 {3, 1} rfl, (∅ : Finset ℕ)) ∈ overpartitions 4 := by
  simp [mem_overpartitions, isOverpartition_iff]

/-- The overpartition `(3, 1)` (with no overlined parts) does not belong to
`overpartitionsNonDiv 3 4` because `3` is a non-overlined part divisible by `3`. -/
theorem notMem_overpartitionsNonDiv_three_one_empty :
    (Nat.Partition.ofSums 4 {3, 1} rfl, (∅ : Finset ℕ)) ∉ overpartitionsNonDiv 3 4 := by
  intro h
  have hdiv := (mem_overpartitionsNonDiv.mp h).2 3
  simp at hdiv

/-- Membership of the overpartition `(3, \overline{1})` in `overpartitions 4`. -/
theorem mem_overpartitions_three_one_singleton_one :
    (Nat.Partition.ofSums 4 {3, 1} rfl, ({1} : Finset ℕ)) ∈ overpartitions 4 := by
  simp [mem_overpartitions, isOverpartition_iff]

/-- The overpartition `(3, \overline{1})` does not belong to `overpartitionsNonDiv 3 4` because
the non-overlined part `3` is divisible by `3`. -/
theorem notMem_overpartitionsNonDiv_three_one_singleton_one :
    (Nat.Partition.ofSums 4 {3, 1} rfl, ({1} : Finset ℕ)) ∉ overpartitionsNonDiv 3 4 := by
  intro h
  have hdiv := (mem_overpartitionsNonDiv.mp h).2 3
  have hparts : (Nat.Partition.ofSums 4 {3, 1} rfl).parts = {3, 1} := by simp
  have hmem : (3 : ℕ) ∈ (Nat.Partition.ofSums 4 {3, 1} rfl).parts - ({1} : Finset ℕ).val := by
    rw [hparts]
    decide
  exact hdiv hmem dvd_rfl

/-- Membership of `(\overline{2}, 2)` in `overpartitionsNonDiv 3 4`. -/
theorem mem_overpartitionsNonDiv_two_two_singleton_two :
    (Nat.Partition.ofSums 4 {2, 2} rfl, ({2} : Finset ℕ)) ∈ overpartitionsNonDiv 3 4 := by
  have hparts : (Nat.Partition.ofSums 4 {2, 2} rfl).parts = {2, 2} := by simp
  rw [mem_overpartitionsNonDiv, isOverpartitionNonDiv_iff, isOverpartition_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · simp
  · rw [hparts] at ha
    have hsub : ({2, 2} : Multiset ℕ) - ({2} : Finset ℕ).val = {2} := by decide
    rw [hsub, Multiset.mem_singleton] at ha
    subst ha
    decide

/-- Non-vacuity and non-tautology witness for `IsOverpartitionNonDiv 3` at `n = 4`. -/
theorem exists_isOverpartitionNonDiv_and_not_three_four :
    (∃ p : Nat.Partition 4, ∃ S : Finset ℕ, IsOverpartitionNonDiv 3 p S) ∧
      (∃ p : Nat.Partition 4, ∃ S : Finset ℕ, ¬ IsOverpartitionNonDiv 3 p S) := by
  refine ⟨⟨ofSums 4 {2, 2} rfl, {2}, ?_⟩, ⟨ofSums 4 {3, 1} rfl, ∅, ?_⟩⟩
  · have h := mem_overpartitionsNonDiv_two_two_singleton_two
    rw [mem_overpartitionsNonDiv] at h
    exact h
  · intro h
    apply notMem_overpartitionsNonDiv_three_one_empty
    rw [mem_overpartitionsNonDiv]
    exact h

/-- Exact evaluation `\overline{R_3^*}(4) = 12`: only `(3, 1)` and `(3, \overline{1})` are
excluded from the `14` overpartitions of `4`. -/
theorem overpartitionNonDivCount_three_four : overpartitionNonDivCount 3 4 = 12 := by
  let p31 : Nat.Partition 4 := ofSums 4 {3, 1} rfl
  have hp31_parts : p31.parts = {3, 1} := by simp [p31]
  have hdisj : Disjoint (overpartitionsNonDiv 3 4)
      {(p31, (∅ : Finset ℕ)), (p31, ({1} : Finset ℕ))} := by
    rw [Finset.disjoint_right]
    rintro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact notMem_overpartitionsNonDiv_three_one_empty
    · exact notMem_overpartitionsNonDiv_three_one_singleton_one
  have hunion :
      overpartitionsNonDiv 3 4 ∪ {(p31, (∅ : Finset ℕ)), (p31, ({1} : Finset ℕ))} =
        overpartitions 4 := by
    ext ⟨p, S⟩
    simp only [Finset.mem_union, mem_overpartitionsNonDiv, isOverpartitionNonDiv_iff,
      Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, mem_overpartitions]
    constructor
    · rintro (⟨hp, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hp
      · exact mem_overpartitions.mp mem_overpartitions_three_one_empty
      · exact mem_overpartitions.mp mem_overpartitions_three_one_singleton_one
    · intro hp
      by_cases hdiv : ∀ a ∈ p.parts - S.val, ¬ 3 ∣ a
      · exact Or.inl ⟨hp, hdiv⟩
      · right
        push Not at hdiv
        obtain ⟨a, ha_mem, ha_dvd⟩ := hdiv
        have ha_parts : a ∈ p.parts := Multiset.mem_of_le (Multiset.sub_le_self _ _) ha_mem
        have ha_pos : 0 < a := p.parts_pos ha_parts
        have ha_le : a ≤ 4 := p.le_of_mem_parts ha_parts
        have ha_eq : a = 3 := by
          obtain ⟨k, hk⟩ := ha_dvd
          omega
        subst ha_eq
        have h3_sort : (3 : ℕ) ∈ p.parts.sort (· ≥ ·) := (Multiset.mem_sort _).mpr ha_parts
        have hp_sort : p.parts.sort (· ≥ ·) = [3, 1] := by
          rcases sort_parts_four p with h | h | h | h | h
          · rw [h] at h3_sort; simp at h3_sort
          · exact h
          · rw [h] at h3_sort; simp at h3_sort
          · rw [h] at h3_sort; simp at h3_sort
          · rw [h] at h3_sort; simp at h3_sort
        have hp_eq : p = p31 := sort_parts_injective (by
          dsimp
          rw [hp_sort, hp31_parts]
          exact (sort_coe_of_pairwise (by decide : ([3, 1] : List ℕ).Pairwise (· ≥ ·))).symm)
        subst hp_eq
        have h3_not_S : 3 ∉ S := by
          intro h3S
          have hcnt := Multiset.count_pos.mpr ha_mem
          rw [hp31_parts, Multiset.count_sub] at hcnt
          have hc1 : ({3, 1} : Multiset ℕ).count 3 = 1 := by decide
          have hc2 : S.val.count 3 = 1 := Multiset.count_eq_one_of_mem S.nodup h3S
          omega
        have hS_sub : S ⊆ ({3, 1} : Finset ℕ) := by
          have hsub := isOverpartition_iff.mp hp
          intro x hx
          have hx' := hsub hx
          rw [Multiset.mem_toFinset, hp31_parts] at hx'
          simpa using hx'
        have hS_sub1 : S ⊆ ({1} : Finset ℕ) := by
          intro x hx
          have hx' := hS_sub hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
          rcases hx' with rfl | rfl
          · exact absurd hx h3_not_S
          · simp
        rcases Finset.subset_singleton_iff.mp hS_sub1 with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← overpartitionNonDivCount_def,
    ← overpartitionCount_def, overpartitionCount_four] at hcard
  have hpair : ({(p31, (∅ : Finset ℕ)), (p31, ({1} : Finset ℕ))} :
      Finset (Nat.Partition 4 × Finset ℕ)).card = 2 := by
    rw [Finset.card_pair]
    intro h
    have h2 : (∅ : Finset ℕ) = {1} := (Prod.mk.inj h).2
    exact Finset.singleton_ne_empty 1 h2.symm
  omega

/-! ### Generating Series and Infinite Product Identities -/

section GeneratingSeries

/-- Ordinary generating series `∑_{n ≥ 0} #(restricted n p) X^n ∈ R⟦X⟧` of partitions whose
parts satisfy `p`. -/
noncomputable def restrictedSeries (p : ℕ → Prop) [DecidablePred p] (R : Type*) [Semiring R] :
    R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((restricted n p).card : R)

/-- Definitional unfolding of `restrictedSeries`. -/
theorem restrictedSeries_def (p : ℕ → Prop) [DecidablePred p] (R : Type*) [Semiring R] :
    restrictedSeries p R = PowerSeries.mk fun n ↦ ((restricted n p).card : R) :=
  rfl

@[simp, grind =]
theorem coeff_restrictedSeries (p : ℕ → Prop) [DecidablePred p] (R : Type*) [Semiring R]
    (n : ℕ) : (restrictedSeries p R).coeff n = ((restricted n p).card : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_restrictedSeries (p : ℕ → Prop) [DecidablePred p] (R : Type*)
    [Semiring R] : (restrictedSeries p R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_restrictedSeries]
  have hr : restricted 0 p = {default} := by
    ext q
    simp [restricted, Subsingleton.elim q default]
  simp [hr]

@[simp]
theorem map_restrictedSeries (p : ℕ → Prop) [DecidablePred p] {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) :
    PowerSeries.map f (restrictedSeries p R) = restrictedSeries p S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Ordinary generating series `∑_{n ≥ 0} \overline{R_\ell^*}(n) X^n ∈ R⟦X⟧` of overpartitions
whose non-overlined parts are not divisible by `l`. -/
noncomputable def overpartitionNonDivSeries (l : ℕ) (R : Type*) [Semiring R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (overpartitionNonDivCount l n : R)

/-- Definitional unfolding of `overpartitionNonDivSeries`. -/
theorem overpartitionNonDivSeries_def (l : ℕ) (R : Type*) [Semiring R] :
    overpartitionNonDivSeries l R = PowerSeries.mk fun n ↦ (overpartitionNonDivCount l n : R) :=
  rfl

@[simp, grind =]
theorem coeff_overpartitionNonDivSeries (l : ℕ) (R : Type*) [Semiring R] (n : ℕ) :
    (overpartitionNonDivSeries l R).coeff n = (overpartitionNonDivCount l n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_overpartitionNonDivSeries (l : ℕ) (R : Type*) [Semiring R] :
    (overpartitionNonDivSeries l R).constantCoeff = 1 := by
  simp [← PowerSeries.coeff_zero_eq_constantCoeff]

@[simp]
theorem map_overpartitionNonDivSeries (l : ℕ) {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) :
    PowerSeries.map f (overpartitionNonDivSeries l R) = overpartitionNonDivSeries l S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Cauchy-convolution factorization
`overpartitionNonDivSeries l R = distinctsSeries R * restrictedSeries (fun a ↦ ¬ l ∣ a) R`
over any semiring `R`. -/
theorem overpartitionNonDivSeries_eq_distinctsSeries_mul_restrictedSeries (l : ℕ) (R : Type*)
    [Semiring R] :
    overpartitionNonDivSeries l R = distinctsSeries R * restrictedSeries (fun a ↦ ¬ l ∣ a) R := by
  ext n
  rw [coeff_overpartitionNonDivSeries, PowerSeries.coeff_mul,
    overpartitionNonDivCount_eq_sum_antidiagonal, Nat.cast_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Nat.cast_mul, coeff_distinctsSeries, coeff_restrictedSeries]

end GeneratingSeries

section GeneratingIdentities

/-- Infinite product `∏_{m ≥ 0} (1 - X^{k(m + 1)}) = expand k hk (pentagonalSeries R)` in
`PowerSeries.WithPiTopology`. -/
theorem hasProd_expand_pentagonalSeries (k : ℕ) (hk : k ≠ 0) (R : Type*) [CommRing R]
    [TopologicalSpace R] :
    HasProd (fun m : ℕ ↦ (1 - X ^ (k * (m + 1)) : R⟦X⟧)) (expand k hk (pentagonalSeries R)) :=
  (PowerSeries.hasProd_expand_comp
    (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R) k hk).congr_fun fun m ↦ by
      simp [← pow_mul]

/-- Equality form `expand k hk (pentagonalSeries R) = ∏' m, (1 - X^{k(m + 1)})` over a
Hausdorff commutative ring `R`. -/
theorem expand_pentagonalSeries_eq_tprod (k : ℕ) (hk : k ≠ 0) (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    expand k hk (pentagonalSeries R) = ∏' m : ℕ, (1 - X ^ (k * (m + 1))) :=
  (hasProd_expand_pentagonalSeries k hk R).tprod_eq.symm

/-- Denominator-free Euler product relation for partitions with parts not divisible by `l ≠ 0`:
`restrictedSeries (fun a ↦ ¬ l ∣ a) R * pentagonalSeries R = expand l hl (pentagonalSeries R)`. -/
theorem restrictedSeries_nonDiv_mul_pentagonalSeries (l : ℕ) (hl : l ≠ 0) (R : Type*)
    [CommRing R] :
    restrictedSeries (fun a ↦ ¬ l ∣ a) R * pentagonalSeries R =
      expand l hl (pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hr : HasProd (fun i : ℕ ↦
      if ¬ l ∣ (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (restrictedSeries (fun a ↦ ¬ l ∣ a) R) := by
    simpa only [restrictedSeries_def] using
      hasProd_powerSeriesMk_card_restricted R (fun a ↦ ¬ l ∣ a)
  have hmul := hr.mul (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
  have hterm :
      (fun i : ℕ ↦
        (if ¬ l ∣ (i + 1) then ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * j) else 1) *
          (1 - X ^ (i + 1))) =
        fun i : ℕ ↦ if l ∣ (i + 1) then (1 - X ^ (i + 1) : R⟦X⟧) else 1 := by
    ext1 i
    by_cases hdiv : l ∣ (i + 1)
    · simp [hdiv]
    · simp only [hdiv, not_false_eq_true, ↓reduceIte]
      simp_rw [pow_mul]
      exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hterm] at hmul
  let e : ℕ → ℕ := fun m ↦ l * (m + 1) - 1
  have he : Function.Injective e := fun a b hab ↦ by
    dsimp [e] at hab
    have ha : 1 ≤ l * (a + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hl) (Nat.succ_pos a)
    have hb : 1 ≤ l * (b + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hl) (Nat.succ_pos b)
    have hmul_eq : l * (a + 1) = l * (b + 1) := by omega
    exact Nat.succ_injective (Nat.mul_left_cancel (Nat.pos_of_ne_zero hl) hmul_eq)
  have hexp : HasProd
      (fun i : ℕ ↦ if l ∣ (i + 1) then (1 - X ^ (i + 1) : R⟦X⟧) else 1)
      (expand l hl (pentagonalSeries R)) := by
    rw [← he.hasProd_iff]
    · refine (hasProd_expand_pentagonalSeries l hl R).congr_fun fun m ↦ ?_
      have hm1 : 1 ≤ l * (m + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hl) (Nat.succ_pos m)
      have hsucc : e m + 1 = l * (m + 1) := by dsimp [e]; omega
      dsimp [Function.comp_def]
      rw [hsucc, ite_eq_left (dvd_mul_right l (m + 1))]
    · intro i hi
      have hnd : ¬ l ∣ (i + 1) := by
        rintro ⟨k, hk⟩
        have hk0 : k ≠ 0 := by
          intro hk0
          rw [hk0, mul_zero] at hk
          omega
        refine hi ⟨k - 1, ?_⟩
        dsimp [e]
        have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        rw [hk1, ← hk]
        omega
      simp [hnd]
  exact hmul.unique hexp

/-- Expression for `restrictedSeries (fun a ↦ ¬ l ∣ a) R` as
`partitionSeries R * expand l hl (pentagonalSeries R)`. -/
theorem restrictedSeries_nonDiv_eq_partitionSeries_mul_expand (l : ℕ) (hl : l ≠ 0) (R : Type*)
    [CommRing R] :
    restrictedSeries (fun a ↦ ¬ l ∣ a) R =
      partitionSeries R * expand l hl (pentagonalSeries R) := by
  calc restrictedSeries (fun a ↦ ¬ l ∣ a) R
      = restrictedSeries (fun a ↦ ¬ l ∣ a) R * (pentagonalSeries R * partitionSeries R) := by
          rw [pentagonalSeries_mul_partitionSeries, mul_one]
    _ = (restrictedSeries (fun a ↦ ¬ l ∣ a) R * pentagonalSeries R) * partitionSeries R := by ring
    _ = partitionSeries R * expand l hl (pentagonalSeries R) := by
          rw [restrictedSeries_nonDiv_mul_pentagonalSeries l hl R, mul_comm]

/-- Expression for `overpartitionNonDivSeries l R` as
`overpartitionSeries R * expand l hl (pentagonalSeries R)` over any commutative ring `R`. -/
theorem overpartitionNonDivSeries_eq_overpartitionSeries_mul_expand (l : ℕ) (hl : l ≠ 0)
    (R : Type*) [CommRing R] :
    overpartitionNonDivSeries l R =
      overpartitionSeries R * expand l hl (pentagonalSeries R) := by
  rw [overpartitionNonDivSeries_eq_distinctsSeries_mul_restrictedSeries,
    restrictedSeries_nonDiv_eq_partitionSeries_mul_expand l hl R, ← mul_assoc,
    ← overpartitionSeries_eq_distinctsSeries_mul_partitionSeries]

/-- **Generating function identity for `\overline{R_\ell^*}(n)`** in denominator-free form over
any commutative ring `R` (for `l ≠ 0`):
`overpartitionNonDivSeries l R * pentagonalSeries R ^ 2 = expand 2 _ (pentagonalSeries R) * ...` -/
theorem overpartitionNonDivSeries_mul_pentagonalSeries_sq (l : ℕ) (hl : l ≠ 0) (R : Type*)
    [CommRing R] :
    overpartitionNonDivSeries l R * PowerSeries.pentagonalSeries R ^ 2 =
      PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand l hl (PowerSeries.pentagonalSeries R) := by
  calc overpartitionNonDivSeries l R * pentagonalSeries R ^ 2
      = (distinctsSeries R * pentagonalSeries R) *
          (restrictedSeries (fun a ↦ ¬ l ∣ a) R * pentagonalSeries R) := by
          rw [overpartitionNonDivSeries_eq_distinctsSeries_mul_restrictedSeries]; ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) * expand l hl (pentagonalSeries R) := by
          rw [distinctsSeries_mul_pentagonalSeries, restrictedSeries_nonDiv_mul_pentagonalSeries]

/-- Over a Hausdorff field `K`, the generating series `overpartitionNonDivSeries l K` equals the
infinite-product quotient `(f_2 f_\ell) / f_1^2`. -/
theorem overpartitionNonDivSeries_eq_tprod_inv (l : ℕ) (hl : l ≠ 0) (K : Type*) [Field K]
    [TopologicalSpace K] [T2Space K] :
    overpartitionNonDivSeries l K =
      ((∏' m : ℕ, (1 - X ^ (2 * (m + 1)))) * (∏' m : ℕ, (1 - X ^ (l * (m + 1))))) *
        ((∏' m : ℕ, (1 - X ^ (m + 1))) ^ 2)⁻¹ := by
  rw [← expand_pentagonalSeries_eq_tprod 2 (NeZero.ne 2) K,
    ← expand_pentagonalSeries_eq_tprod l hl K,
    PowerSeries.WithPiTopology.tprod_one_sub_X_pow,
    ← overpartitionNonDivSeries_mul_pentagonalSeries_sq l hl K, mul_assoc]
  have h1 : (pentagonalSeries K).constantCoeff ≠ 0 := fun hc ↦ by
    have hmul := congrArg PowerSeries.constantCoeff (pentagonalSeries_mul_partitionSeries K)
    simp [hc] at hmul
  have h0 : ((pentagonalSeries K : K⟦X⟧) ^ 2).constantCoeff ≠ 0 := by
    rw [map_pow]
    exact pow_ne_zero 2 h1
  rw [PowerSeries.mul_inv_cancel _ h0, mul_one]

end GeneratingIdentities

end Papers.arxiv_2508_03927
