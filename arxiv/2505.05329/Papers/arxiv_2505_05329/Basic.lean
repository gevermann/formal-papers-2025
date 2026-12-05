module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Explicit sumset sizes
   in additive number theory", arXiv:2505.05329, https://arxiv.org/abs/2505.05329, DOI:
   https://doi.org/10.4153/S0008439525101549. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basic Definitions and Sumset-Size API (`arXiv:2505.05329`)

Shared definitions and foundational lemmas for Melvyn B. Nathanson's *Explicit sumset sizes in
additive number theory* (`arXiv:2505.05329`), built on the canonical carriers
`Finset.pnatSumset`, `Finset.sumsetSizeSet` (`PaperLib.Combinatorics.Additive.SumsetSizes`),
and `Finset.IsAffineEquiv` (`PaperLib.Combinatorics.IntegerSumset.Affine`).

## Main declarations

* Dilations and affine maps: `dilate`, `affineImage`, `pnatSumset_affineImage`,
  `card_pnatSumset_affineImage`, `isAffineEquiv_affineImage`.
* Elementary properties of `Finset.sumsetSizeSet`: `sumsetSizeSet_int_eq_nat`,
  `sumsetSizeSet_int_one_right`, `sumsetSizeSet_int_two_right`, `sumsetSizeSet_int_one_left`,
  `isLeast_sumsetSizeSet_int`, `card_pnatSumset_eq_min_iff`, `isGreatest_sumsetSizeSet_int`.
* Minimal realizing bound $N(h, k)$: `IsRealizingBound`, `exists_isRealizingBound`,
  `minRealizingBound`, `isRealizingBound_minRealizingBound`, `minRealizingBound_le`.
* Discrete simplices and interval gaps: `simplex`, `simplex_perm_iff`, `dotProd`,
  `pnatSumset_eq_image_dotProd`, `simplex_succ_eq_biUnion`, `indexSumSet`, `HasGap`, `HasNoGap`,
  `Icc_union_Icc_of_hasNoGap`.

## Source correspondence

Corresponds to `Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329`):
* Section 1 (L207–254, L292–294, L307–314): sumset size set, affine invariance, realizing bound
  $N(h, k)$, and small-$h$/$k$
  identities.
* Section 2 (L405–446): discrete simplex $\mathcal{X}_{h,k}$, dot product $\mathbf{x} \cdot
  \mathbf{a}$, index sum set $\mathcal{I}_{h,k}$, and interval gap
  terminology.

## Formalization Notes

None for the definitions and identities formalized in this module.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2505_05329

/-! ### 1. Dilations and integer affine maps -/

/-- Dilation `r * A = {r * a : a ∈ A}` of a finite set of integers. -/
def dilate (r : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (r * ·)

theorem dilate_def (r : ℤ) (A : Finset ℤ) : dilate r A = A.image (r * ·) := by rfl

@[simp] theorem mem_dilate {r : ℤ} {A : Finset ℤ} {x : ℤ} :
    x ∈ dilate r A ↔ ∃ a ∈ A, r * a = x := by
  simp [dilate_def]

@[simp] theorem dilate_one (A : Finset ℤ) : dilate 1 A = A := by
  ext x; simp

theorem card_dilate {r : ℤ} (hr : r ≠ 0) (A : Finset ℤ) : (dilate r A).card = A.card := by
  rw [dilate_def]
  exact Finset.card_image_of_injective A fun _ _ h ↦ mul_left_cancel₀ hr h

theorem dilate_add (r : ℤ) (A B : Finset ℤ) : dilate r (A + B) = dilate r A + dilate r B := by
  ext x
  simp only [mem_dilate, Finset.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨r * a, ⟨a, ha, rfl⟩, r * b, ⟨b, hb, rfl⟩, (mul_add r a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, mul_add r a b⟩

theorem dilate_nsmul (r : ℤ) (h : ℕ) (A : Finset ℤ) :
    dilate r (h • A) = h • dilate r A := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero, eq_comm]
  | succ n ih => rw [succ_nsmul, succ_nsmul, dilate_add, ih]

theorem dilate_pnatSumset (r : ℤ) (h : ℕ+) (A : Finset ℤ) :
    dilate r (Finset.pnatSumset h A) = Finset.pnatSumset h (dilate r A) := by
  rw [Finset.pnatSumset_eq_nsmul, Finset.pnatSumset_eq_nsmul, dilate_nsmul]

/-- Affine image `{r * a + t : a ∈ A}` of a finite set of integers. -/
def affineImage (r t : ℤ) (A : Finset ℤ) : Finset ℤ := A.image (fun a ↦ r * a + t)

theorem affineImage_def (r t : ℤ) (A : Finset ℤ) :
    affineImage r t A = A.image (fun a ↦ r * a + t) := by rfl

@[simp] theorem mem_affineImage {r t : ℤ} {A : Finset ℤ} {x : ℤ} :
    x ∈ affineImage r t A ↔ ∃ a ∈ A, r * a + t = x := by
  simp [affineImage_def]

theorem affineImage_eq_dilate_add (r t : ℤ) (A : Finset ℤ) :
    affineImage r t A = dilate r A + {t} := by
  ext x
  simp only [mem_affineImage, Finset.mem_add, mem_dilate, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨r * a, ⟨a, ha, rfl⟩, t, rfl, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, rfl, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem card_affineImage {r : ℤ} (hr : r ≠ 0) (t : ℤ) (A : Finset ℤ) :
    (affineImage r t A).card = A.card := by
  rw [affineImage_def]
  exact Finset.card_image_of_injective A fun _ _ h ↦ mul_left_cancel₀ hr (add_right_cancel h)

theorem nsmul_affineImage (r t : ℤ) (h : ℕ) (A : Finset ℤ) :
    h • affineImage r t A = affineImage r ((h : ℤ) * t) (h • A) := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero, eq_comm]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext x
    simp only [Finset.mem_add, mem_affineImage]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨u + v, ⟨u, hu, v, hv, rfl⟩, ?_⟩
      push_cast; ring
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      refine ⟨r * u + (n : ℤ) * t, ⟨u, hu, rfl⟩, r * v + t, ⟨v, hv, rfl⟩, ?_⟩
      push_cast; ring

theorem pnatSumset_affineImage (r t : ℤ) (h : ℕ+) (A : Finset ℤ) :
    Finset.pnatSumset h (affineImage r t A) =
      affineImage r ((h : ℕ) * t) (Finset.pnatSumset h A) := by
  rw [Finset.pnatSumset_eq_nsmul, Finset.pnatSumset_eq_nsmul, nsmul_affineImage]

theorem card_pnatSumset_affineImage {r : ℤ} (hr : r ≠ 0) (t : ℤ) (h : ℕ+) (A : Finset ℤ) :
    (Finset.pnatSumset h (affineImage r t A)).card = (Finset.pnatSumset h A).card := by
  rw [pnatSumset_affineImage, card_affineImage hr]

/-- An integer affine map with nonzero dilation factor gives a `Finset.IsAffineEquiv` relation. -/
theorem isAffineEquiv_affineImage {r : ℤ} (hr : r ≠ 0) (t : ℤ) (A : Finset ℤ) :
    PaperLib.Finset.IsAffineEquiv A (affineImage r t A) := by
  rw [PaperLib.Finset.isAffineEquiv_iff]
  refine ⟨(r : ℚ), (t : ℚ), by exact_mod_cast hr, ?_⟩
  ext q
  simp only [Finset.mem_image, mem_affineImage]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, by push_cast; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨r * a + t, ⟨a, ha, rfl⟩, by push_cast; rfl⟩

/-! ### 2. Elementary properties of `Finset.sumsetSizeSet` -/

private lemma nsmul_map_natCast (h : ℕ) (B : Finset ℕ) :
    h • B.image (Nat.cast : ℕ → ℤ) = (h • B).image (Nat.cast : ℕ → ℤ) := by
  induction h with
  | zero => ext x; simp [Finset.mem_zero]
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ih]
    ext z
    simp only [Finset.mem_add, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, by push_cast; rfl⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨(u : ℤ), ⟨u, hu, rfl⟩, (v : ℤ), ⟨v, hv, rfl⟩, by push_cast; rfl⟩

/-- Because sumset size is translation-invariant, $\mathcal{R}_{\mathbb{Z}}(h, k) =
\mathcal{R}_{\mathbb{N}}(h, k)$. -/
theorem sumsetSizeSet_int_eq_nat (h : ℕ+) (k : ℕ) :
    Finset.sumsetSizeSet ℤ h k = Finset.sumsetSizeSet ℕ h k := by
  ext t
  simp only [Finset.mem_sumsetSizeSet_iff, Finset.pnatSumset_eq_nsmul]
  constructor
  · rintro ⟨A, hA, hcard⟩
    rcases A.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, by simpa using hA, ?_⟩
      rw [Finset.nsmul_empty h.ne_zero, Finset.card_empty] at hcard ⊢
      exact hcard
    · set m := A.min' hne
      set A' := affineImage 1 (-m) A
      have hA'_nonneg : ∀ x ∈ A', 0 ≤ x := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := mem_affineImage.mp hx
        have := Finset.min'_le A a ha
        omega
      set B : Finset ℕ := A'.image Int.toNat
      have hB_img : B.image (Nat.cast : ℕ → ℤ) = A' := by
        ext x
        simp only [Finset.mem_image, B]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          rwa [Int.toNat_of_nonneg (hA'_nonneg y hy)]
        · intro hx
          exact ⟨x.toNat, ⟨x, hx, rfl⟩, Int.toNat_of_nonneg (hA'_nonneg x hx)⟩
      have hB_card : B.card = k := by
        rw [← Finset.card_image_of_injective B (Nat.cast_injective (R := ℤ)), hB_img,
          card_affineImage one_ne_zero, hA]
      have hB_sum : ((h : ℕ) • B).card = t := by
        rw [← Finset.card_image_of_injective ((h : ℕ) • B) (Nat.cast_injective (R := ℤ)),
          ← nsmul_map_natCast, hB_img, ← Finset.pnatSumset_eq_nsmul,
          card_pnatSumset_affineImage one_ne_zero, Finset.pnatSumset_eq_nsmul, hcard]
      exact ⟨B, hB_card, hB_sum⟩
  · rintro ⟨B, hB, hcard⟩
    refine ⟨B.image (Nat.cast : ℕ → ℤ),
      by rw [Finset.card_image_of_injective B (Nat.cast_injective (R := ℤ)), hB], ?_⟩
    rw [nsmul_map_natCast, Finset.card_image_of_injective _ (Nat.cast_injective (R := ℤ)), hcard]

/-- For every `h : ℕ+`, $\mathcal{R}_{\mathbb{Z}}(h, 1) = \{1\}$. -/
theorem sumsetSizeSet_int_one_right (h : ℕ+) :
    Finset.sumsetSizeSet ℤ h 1 = {1} := by
  ext t
  simp only [Finset.mem_sumsetSizeSet_iff, Set.mem_singleton_iff, Finset.pnatSumset_eq_nsmul]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hA
    rw [Finset.nsmul_singleton, Finset.card_singleton]
  · rintro rfl
    exact ⟨{0}, Finset.card_singleton 0, by rw [Finset.nsmul_singleton, Finset.card_singleton]⟩

/-- For every `h : ℕ+`, $\mathcal{R}_{\mathbb{Z}}(h, 2) = \{h + 1\}$. -/
theorem sumsetSizeSet_int_two_right (h : ℕ+) :
    Finset.sumsetSizeSet ℤ h 2 = {(h : ℕ) + 1} := by
  ext t
  simp only [Finset.mem_sumsetSizeSet_iff, Set.mem_singleton_iff, Finset.pnatSumset_eq_nsmul]
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA
    have hA_eq : ({a, b} : Finset ℤ) = affineImage (b - a) a (Finset.Icc 0 ((1 : ℕ) : ℤ)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_affineImage, Finset.mem_Icc,
        Nat.cast_one]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by ring⟩
        · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by ring⟩
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> [left; right] <;> ring
    rw [hA_eq, ← Finset.pnatSumset_eq_nsmul,
      card_pnatSumset_affineImage (sub_ne_zero.mpr hab.symm),
      Finset.pnatSumset_eq_nsmul, PaperLib.Finset.nsmul_Icc_int_zero_right, Int.card_Icc]
    omega
  · rintro rfl
    refine ⟨Finset.Icc 0 ((1 : ℕ) : ℤ), by rw [Int.card_Icc]; norm_num, ?_⟩
    rw [PaperLib.Finset.nsmul_Icc_int_zero_right, Int.card_Icc]
    omega

/-- For every `k : ℕ`, $\mathcal{R}_{\mathbb{Z}}(1, k) = \{k\}$. -/
theorem sumsetSizeSet_int_one_left (k : ℕ) :
    Finset.sumsetSizeSet ℤ 1 k = {k} := by
  ext t
  simp only [Finset.mem_sumsetSizeSet_iff, Set.mem_singleton_iff, Finset.pnatSumset_one]
  constructor
  · rintro ⟨A, hA, rfl⟩; exact hA
  · intro ht
    subst ht
    exact ⟨Finset.Icc 0 ((t : ℤ) - 1), by rw [Int.card_Icc]; omega, by rw [Int.card_Icc]; omega⟩

/-- The minimum value $hk - h + 1$ belongs to $\mathcal{R}_{\mathbb{Z}}(h, k)$ for $k \ge 1$. -/
theorem min_mem_sumsetSizeSet_int (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    (h : ℕ) * k - (h : ℕ) + 1 ∈ Finset.sumsetSizeSet ℤ h k := by
  refine ⟨Finset.Icc 0 ((k - 1 : ℕ) : ℤ), ?_, ?_⟩
  · rw [Int.card_Icc]; omega
  · rw [Finset.pnatSumset_eq_nsmul, PaperLib.Finset.nsmul_Icc_int_zero_right, Int.card_Icc]
    have hmul : (h : ℕ) * (k - 1) = (h : ℕ) * k - (h : ℕ) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega

/-- The minimum element of $\mathcal{R}_{\mathbb{Z}}(h, k)$ is $hk - h + 1$ for $k \ge 1$. -/
theorem isLeast_sumsetSizeSet_int (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsLeast (Finset.sumsetSizeSet ℤ h k) ((h : ℕ) * k - (h : ℕ) + 1) := by
  refine ⟨min_mem_sumsetSizeSet_int h hk, fun t ht ↦ ?_⟩
  have hmem := Finset.sumsetSizeSet_int_subset_Icc h hk ht
  rw [Nat.mul_sub_left_distrib, mul_one] at hmem
  exact hmem.1

/-- For $h \ge 2$ and nonempty $A \subseteq \mathbb{Z}$, $|hA| = h|A| - h + 1$ if and only if
$A$ is an arithmetic progression of length $|A|$. -/
theorem card_pnatSumset_eq_min_iff {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {A : Finset ℤ} (hA : A.Nonempty) :
    (Finset.pnatSumset h A).card = (h : ℕ) * A.card - (h : ℕ) + 1 ↔
      ∃ a d : ℤ, d ≠ 0 ∧ A = (Finset.range A.card).image (fun i : ℕ ↦ a + (i : ℤ) * d) := by
  rw [Finset.pnatSumset_eq_nsmul]
  constructor
  · intro heq
    by_contra hnap
    have hge := Finset.card_nsmul_ge_mul_of_not_arithProg (h : ℕ) hnap
    have hmul : (h : ℕ) ≤ (h : ℕ) * A.card := Nat.le_mul_of_pos_right _ hA.card_pos
    omega
  · rintro ⟨a, d, hd, hEq⟩
    have hcard_pos : 1 ≤ A.card := hA.card_pos
    set k : ℕ := A.card
    have hA_eq : A = affineImage d a (Finset.Icc 0 ((k - 1 : ℕ) : ℤ)) := by
      rw [hEq]
      ext x
      simp only [Finset.mem_image, Finset.mem_range, mem_affineImage, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(i : ℤ), ⟨Nat.cast_nonneg i, by omega⟩, by ring⟩
      · rintro ⟨y, ⟨hy0, hy1⟩, rfl⟩
        refine ⟨y.toNat, by omega, ?_⟩
        rw [Int.toNat_of_nonneg hy0]; ring
    conv_lhs => rw [hA_eq]
    rw [← Finset.pnatSumset_eq_nsmul, card_pnatSumset_affineImage hd,
      Finset.pnatSumset_eq_nsmul, PaperLib.Finset.nsmul_Icc_int_zero_right, Int.card_Icc]
    have hmul : (h : ℕ) * (k - 1) = (h : ℕ) * k - (h : ℕ) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
    omega

private lemma sum_pow_base_inj {b k : ℕ} (hb : 2 ≤ b) {x y : Fin k → ℕ}
    (hx : ∀ j, x j < b) (hy : ∀ j, y j < b)
    (heq : ∑ j : Fin k, x j * b ^ (j : ℕ) = ∑ j : Fin k, y j * b ^ (j : ℕ)) :
    x = y := by
  induction k with
  | zero => exact Subsingleton.elim x y
  | succ n ih =>
    have hsplit : ∀ f : Fin (n + 1) → ℕ,
        ∑ j : Fin (n + 1), f j * b ^ (j : ℕ) =
          f 0 + b * ∑ j : Fin n, f j.succ * b ^ (j : ℕ) := by
      intro f
      rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.val_succ, pow_succ]
      ring
    rw [hsplit x, hsplit y] at heq
    have h0 : x 0 = y 0 := by
      have hmod := congrArg (· % b) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at hmod
      exact hmod
    have htail_sum : ∑ j : Fin n, x j.succ * b ^ (j : ℕ) =
        ∑ j : Fin n, y j.succ * b ^ (j : ℕ) := by
      have hb0 : 0 < b := by omega
      have : b * ∑ j : Fin n, x j.succ * b ^ (j : ℕ) =
          b * ∑ j : Fin n, y j.succ * b ^ (j : ℕ) := by omega
      exact Nat.eq_of_mul_eq_mul_left hb0 this
    have htail : (fun j : Fin n ↦ x j.succ) = (fun j : Fin n ↦ y j.succ) :=
      ih (fun j ↦ hx j.succ) (fun j ↦ hy j.succ) htail_sum
    funext j
    cases j using Fin.cases with
    | zero => exact h0
    | succ i => exact congrFun htail i

/-- Discrete simplex $\mathcal{X}_{h, k} = \{(x_1, \dots, x_k) \in \mathbb{N}_0^k :
\sum_{j=1}^k x_j = h\}$. -/
def simplex (h k : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (h + 1)).filter fun x ↦ ∑ j, x j = h

theorem simplex_def (h k : ℕ) :
    simplex h k =
      (Fintype.piFinset fun _ : Fin k ↦ Finset.range (h + 1)).filter fun x ↦ ∑ j, x j = h := by
  rfl

@[simp] theorem mem_simplex_iff {h k : ℕ} {x : Fin k → ℕ} :
    x ∈ simplex h k ↔ ∑ j, x j = h := by
  simp only [simplex_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : x j ≤ ∑ i, x i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- Permutation invariance of $\mathcal{X}_{h, k}$. -/
theorem simplex_perm_iff {h k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℕ) :
    (x ∘ σ) ∈ simplex h k ↔ x ∈ simplex h k := by
  simp only [mem_simplex_iff, Function.comp_apply]
  rw [Equiv.sum_comp σ x]

/-- Dot product $\mathbf{x} \cdot \mathbf{a} = \sum_{j=1}^k x_j a_j$. -/
def dotProd {k : ℕ} (x : Fin k → ℕ) (a : Fin k → ℤ) : ℤ :=
  ∑ j : Fin k, (x j : ℤ) * a j

theorem dotProd_def {k : ℕ} (x : Fin k → ℕ) (a : Fin k → ℤ) :
    dotProd x a = ∑ j : Fin k, (x j : ℤ) * a j := by rfl

theorem dotProd_perm {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → ℕ) (a : Fin k → ℤ) :
    dotProd (x ∘ σ) (a ∘ σ) = dotProd x a := by
  simp only [dotProd_def, Function.comp_apply]
  exact Equiv.sum_comp σ fun j ↦ (x j : ℤ) * a j

/-- Representation of the $h$-fold sumset via $\mathcal{X}_{h, k}$ and `dotProd`. -/
theorem nsmul_eq_image_dotProd {k : ℕ} (h : ℕ) (a : Fin k → ℤ) :
    h • (Finset.univ.image a) = (simplex h k).image (fun x ↦ dotProd x a) := by
  induction h with
  | zero =>
    ext z
    simp only [zero_nsmul, Finset.mem_zero, Finset.mem_image, mem_simplex_iff, dotProd_def]
    constructor
    · rintro rfl
      exact ⟨0, by simp, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      have hx0 : ∀ j, x j = 0 := fun j ↦ by
        have := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      simp [hx0]
  | succ n ih =>
    rw [succ_nsmul, ih]
    ext z
    simp only [Finset.mem_add, Finset.mem_image, Finset.mem_univ, true_and, mem_simplex_iff]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨j₀, rfl⟩, rfl⟩
      refine ⟨fun j ↦ x j + if j = j₀ then 1 else 0, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, hx, Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ 1)]
        simp
      · simp only [dotProd_def]
        have hterm : ∑ j : Fin k, (((x j + if j = j₀ then 1 else 0 : ℕ) : ℤ) * a j) =
            ∑ j : Fin k, ((x j : ℤ) * a j + (if j = j₀ then a j else 0)) := by
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> push_cast <;> ring
        rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ a]
        simp
    · rintro ⟨x, hx, rfl⟩
      have hex : ∃ j₀ : Fin k, 0 < x j₀ := by
        by_contra hnone
        push Not at hnone
        have hzero : ∑ j : Fin k, x j = 0 :=
          Finset.sum_eq_zero fun j _ ↦ Nat.eq_zero_of_le_zero (hnone j)
        omega
      obtain ⟨j₀, hj₀⟩ := hex
      set y : Fin k → ℕ := fun j ↦ if j = j₀ then x j - 1 else x j
      have hy_sum : ∑ j : Fin k, y j = n := by
        have hstep : ∑ j : Fin k, (y j + if j = j₀ then 1 else 0) = ∑ j : Fin k, x j := by
          apply Finset.sum_congr rfl
          intro j _
          dsimp [y]
          split_ifs with hjj
          · subst hjj; omega
          · omega
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ (fun _ ↦ 1), hx] at hstep
        simp only [Finset.mem_univ, ↓reduceIte] at hstep
        omega
      refine ⟨dotProd y a, ⟨y, hy_sum, rfl⟩, a j₀, ⟨j₀, rfl⟩, ?_⟩
      simp only [dotProd_def]
      have hterm : ∑ j : Fin k, (x j : ℤ) * a j =
          ∑ j : Fin k, ((y j : ℤ) * a j + if j = j₀ then a j else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp [y]
        split_ifs with hjj
        · subst hjj
          have : (x j : ℤ) = ((x j - 1 : ℕ) : ℤ) + 1 := by omega
          rw [this]; ring
        · ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j₀ a]
      simp

/-- Representation of `Finset.pnatSumset` via $\mathcal{X}_{h, k}$ and `dotProd`. -/
theorem pnatSumset_eq_image_dotProd {k : ℕ} (h : ℕ+) (a : Fin k → ℤ) :
    Finset.pnatSumset h (Finset.univ.image a) = (simplex h k).image (fun x ↦ dotProd x a) := by
  rw [Finset.pnatSumset_eq_nsmul, nsmul_eq_image_dotProd]

/-- Decomposition of the discrete simplex $\mathcal{X}_{h, k + 1}$ by its last coordinate. -/
theorem simplex_succ_eq_biUnion (h k : ℕ) :
    simplex h (k + 1) =
      (Finset.Icc 0 h).biUnion fun xk ↦ (simplex (h - xk) k).image (Fin.snoc · xk) := by
  ext x
  simp only [mem_simplex_iff, Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and,
    Finset.mem_image]
  constructor
  · intro hx
    rw [Fin.sum_univ_castSucc] at hx
    refine ⟨x (Fin.last k), by omega, Fin.init x, ?_, Fin.snoc_init_self x⟩
    simp only [Fin.init_def]
    omega
  · rintro ⟨xk, hxk, y, hy, rfl⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    omega

/-- Cardinality of the discrete simplex: $|\mathcal{X}_{h, k}| = \binom{h + k - 1}{h}$ for
$k \ge 1$. -/
theorem card_simplex (h : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (simplex h k).card = Nat.choose (h + k - 1) h := by
  induction k, hk using Nat.le_induction generalizing h with
  | base =>
    have hsing : simplex h 1 = {fun _ : Fin 1 ↦ h} := by
      ext x
      simp only [mem_simplex_iff, Finset.mem_singleton, Fin.sum_univ_one]
      constructor
      · intro hx; funext i; fin_cases i; exact hx
      · rintro rfl; rfl
    rw [hsing, Finset.card_singleton, Nat.add_sub_cancel, Nat.choose_self]
  | succ m hm ih =>
    rw [simplex_succ_eq_biUnion, Finset.card_biUnion]
    · have hterm : ∀ xk ∈ Finset.Icc 0 h,
          ((simplex (h - xk) m).image
            (fun y : Fin m → ℕ ↦ (Fin.snoc (α := fun _ ↦ ℕ) y xk : Fin (m + 1) → ℕ))).card =
            Nat.choose (h - xk + m - 1) (h - xk) := by
        intro xk _
        rw [Finset.card_image_of_injective _ (fun y₁ y₂ hEq ↦ by
          funext i
          have := congrFun hEq i.castSucc
          simpa using this), ih (h - xk)]
      rw [Finset.sum_congr rfl hterm]
      clear hterm ih
      induction h with
      | zero =>
        simp [Nat.choose_zero_right]
      | succ n ihn =>
        have hsum_eq : ∑ j ∈ Finset.Icc 0 n, Nat.choose (j + m - 1) j =
            Nat.choose (n + m) n := by
          have hbij : ∑ xk ∈ Finset.Icc 0 n, Nat.choose (n - xk + m - 1) (n - xk) =
              ∑ j ∈ Finset.Icc 0 n, Nat.choose (j + m - 1) j := by
            refine Finset.sum_bij (fun xk _ ↦ n - xk)
              (fun xk hxk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simp at hxk; omega⟩)
              (fun x₁ hx₁ x₂ hx₂ hEq ↦ by simp at hx₁ hx₂; omega)
              (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simp at hj; omega⟩, by
                simp at hj; omega⟩)
              (fun _ _ ↦ rfl)
          rw [← hbij, ihn]
          congr 1
        have h1 : ∑ xk ∈ Finset.Icc 0 (n + 1), Nat.choose (n + 1 - xk + m - 1) (n + 1 - xk) =
            ∑ j ∈ Finset.Icc 0 (n + 1), Nat.choose (j + m - 1) j := by
          refine Finset.sum_bij (fun xk _ ↦ n + 1 - xk)
            (fun xk hxk ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simp at hxk; omega⟩)
            (fun x₁ hx₁ x₂ hx₂ hEq ↦ by simp at hx₁ hx₂; omega)
            (fun j hj ↦ ⟨n + 1 - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by simp at hj; omega⟩, by
              simp at hj; omega⟩)
            (fun _ _ ↦ rfl)
        have hIcc : Finset.Icc 0 (n + 1) = insert (n + 1) (Finset.Icc 0 n) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [h1, hIcc, Finset.sum_insert (by simp), hsum_eq]
        have hc := Nat.choose_succ_succ (n + m) n
        have heq1 : n + 1 + m - 1 = n + m := by omega
        have heq2 : n + 1 + (m + 1) - 1 = n + m + 1 := by omega
        rw [heq1, heq2, hc, add_comm]
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      obtain ⟨y₁, _, rfl⟩ := Finset.mem_image.mp hz₁
      obtain ⟨y₂, _, hEq⟩ := Finset.mem_image.mp hz₂
      have := congrFun hEq (Fin.last m)
      simp only [Fin.snoc_last] at this
      exact hne this.symm

/-- The maximum value $\binom{h + k - 1}{h}$ belongs to $\mathcal{R}_{\mathbb{Z}}(h, k)$ for
$k \ge 1$, witnessed by the $B_h$-set $\{(h + 1)^j : 0 \le j < k\}$. -/
theorem max_mem_sumsetSizeSet_int (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    Nat.choose ((h : ℕ) + k - 1) h ∈ Finset.sumsetSizeSet ℤ h k := by
  set b : ℕ := (h : ℕ) + 1
  have hb : 2 ≤ b := by have := h.pos; omega
  let a : Fin k → ℤ := fun j ↦ (b : ℤ) ^ (j : ℕ)
  have ha_inj : Function.Injective a := fun i j hEq ↦ by
    dsimp [a] at hEq
    have hnat : b ^ (i : ℕ) = b ^ (j : ℕ) := by exact_mod_cast hEq
    exact Fin.ext (Nat.pow_right_injective hb hnat)
  refine ⟨Finset.univ.image a,
    by rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [pnatSumset_eq_image_dotProd, Finset.card_image_of_injOn, card_simplex h hk]
  intro x hx y hy hEq
  rw [Finset.mem_coe, mem_simplex_iff] at hx hy
  have hx_lt : ∀ j : Fin k, x j < b := fun j ↦ by
    have hle := Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hy_lt : ∀ j : Fin k, y j < b := fun j ↦ by
    have hle := Finset.single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hnat : ∑ j : Fin k, x j * b ^ (j : ℕ) = ∑ j : Fin k, y j * b ^ (j : ℕ) := by
    simp only [dotProd_def, a] at hEq
    exact_mod_cast hEq
  exact sum_pow_base_inj hb hx_lt hy_lt hnat

/-- The maximum element of $\mathcal{R}_{\mathbb{Z}}(h, k)$ is $\binom{h + k - 1}{h}$ for
$k \ge 1$. -/
theorem isGreatest_sumsetSizeSet_int (h : ℕ+) {k : ℕ} (hk : 1 ≤ k) :
    IsGreatest (Finset.sumsetSizeSet ℤ h k) (Nat.choose ((h : ℕ) + k - 1) h) :=
  ⟨max_mem_sumsetSizeSet_int h hk, fun _ ht ↦ (Finset.sumsetSizeSet_int_subset_Icc h hk ht).2⟩

/-! ### 3. Minimal realizing bound $N(h, k)$ -/

/-- `IsRealizingBound h k N` holds when every sumset size $t \in \mathcal{R}_{\mathbb{Z}}(h, k)$
is realized by a $k$-element subset $A \subseteq [0, N]$. -/
def IsRealizingBound (h : ℕ+) (k N : ℕ) : Prop :=
  ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
    ∃ A : Finset ℤ, A ⊆ Finset.Icc 0 (N : ℤ) ∧ A.card = k ∧ (Finset.pnatSumset h A).card = t

theorem isRealizingBound_def (h : ℕ+) (k N : ℕ) :
    IsRealizingBound h k N =
      (∀ t ∈ Finset.sumsetSizeSet ℤ h k,
        ∃ A : Finset ℤ,
          A ⊆ Finset.Icc 0 (N : ℤ) ∧ A.card = k ∧ (Finset.pnatSumset h A).card = t) := by
  rfl

@[simp] theorem isRealizingBound_iff {h : ℕ+} {k N : ℕ} :
    IsRealizingBound h k N ↔
      ∀ t ∈ Finset.sumsetSizeSet ℤ h k,
        ∃ A : Finset ℤ,
          A ⊆ Finset.Icc 0 (N : ℤ) ∧ A.card = k ∧ (Finset.pnatSumset h A).card = t := by
  rfl

/-- Because $\mathcal{R}_{\mathbb{Z}}(h, k)$ is finite, a finite realizing bound exists for all
`h : ℕ+` and `k : ℕ`. -/
theorem exists_isRealizingBound (h : ℕ+) (k : ℕ) : ∃ N : ℕ, IsRealizingBound h k N := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨0, fun t ht ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := ht
    obtain rfl : A = ∅ := Finset.card_eq_zero.mp hA
    exact ⟨∅, Finset.empty_subset _, Finset.card_empty, rfl⟩
  · classical
    have hfin : (Finset.sumsetSizeSet ℤ h k).Finite :=
      (Set.finite_Icc _ _).subset (Finset.sumsetSizeSet_int_subset_Icc h (by omega))
    have hwit : ∀ t : hfin.toFinset, ∃ N : ℕ, ∃ A : Finset ℤ,
        A ⊆ Finset.Icc 0 (N : ℤ) ∧ A.card = k ∧ (Finset.pnatSumset h A).card = t.1 := by
      intro t
      obtain ⟨A, hA, hcard⟩ := hfin.mem_toFinset.mp t.2
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      set m := A.min' hne
      set M := A.max' hne
      have hmM : m ≤ M := Finset.min'_le A M (Finset.max'_mem A hne)
      refine ⟨(M - m).toNat, affineImage 1 (-m) A, ?_,
        by rw [card_affineImage one_ne_zero, hA],
        by rw [card_pnatSumset_affineImage one_ne_zero, hcard]⟩
      intro x hx
      obtain ⟨a, ha, rfl⟩ := mem_affineImage.mp hx
      have h1 := Finset.min'_le A a ha
      have h2 := Finset.le_max' A a ha
      rw [Finset.mem_Icc]
      omega
    choose f hf using hwit
    refine ⟨Finset.univ.sup f, fun t ht ↦ ?_⟩
    let t' : hfin.toFinset := ⟨t, hfin.mem_toFinset.mpr ht⟩
    obtain ⟨A, hAsub, hAcard, hAsum⟩ := hf t'
    refine ⟨A, Finset.Subset.trans hAsub (Finset.Icc_subset_Icc_right ?_), hAcard, hAsum⟩
    exact_mod_cast Finset.le_sup (f := f) (Finset.mem_univ t')

/-- The minimal integer $N(h, k)$ such that every $t \in \mathcal{R}_{\mathbb{Z}}(h, k)$ is
realized by some $k$-element subset $A \subseteq [0, N(h, k)]$. -/
noncomputable def minRealizingBound (h : ℕ+) (k : ℕ) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_isRealizingBound h k)

theorem isRealizingBound_minRealizingBound (h : ℕ+) (k : ℕ) :
    IsRealizingBound h k (minRealizingBound h k) :=
  @Nat.find_spec _ (Classical.decPred _) (exists_isRealizingBound h k)

theorem minRealizingBound_le {h : ℕ+} {k N : ℕ} (hN : IsRealizingBound h k N) :
    minRealizingBound h k ≤ N :=
  @Nat.find_min' _ (Classical.decPred _) (exists_isRealizingBound h k) N hN

theorem le_minRealizingBound_of_not {h : ℕ+} {k N : ℕ}
    (hnot : ∀ M < N, ¬ IsRealizingBound h k M) : N ≤ minRealizingBound h k := by
  by_contra hlt
  exact hnot (minRealizingBound h k) (by omega) (isRealizingBound_minRealizingBound h k)

/-! ### 4. Index sum set $\mathcal{I}_{h, k}$ and interval gaps -/

/-- The index sum set $\mathcal{I}_{h, k} = \{\sum_{j=2}^k (j - 1) x_j : x \in
\mathcal{X}_{h, k}\}$. -/
def indexSumSet (h k : ℕ) : Finset ℕ :=
  (simplex h k).image fun x ↦ ∑ j : Fin k, (j : ℕ) * x j

theorem indexSumSet_def (h k : ℕ) :
    indexSumSet h k = (simplex h k).image fun x ↦ ∑ j : Fin k, (j : ℕ) * x j := by rfl

@[simp] theorem mem_indexSumSet_iff {h k m : ℕ} :
    m ∈ indexSumSet h k ↔ ∃ x ∈ simplex h k, ∑ j : Fin k, (j : ℕ) * x j = m := by
  simp [indexSumSet_def]

/-- There is a *gap* between integer intervals $[u_1, v_1]$ and $[u_2, v_2]$ if some integer lies
strictly between $v_1$ and $u_2$. -/
def HasGap (v₁ u₂ : ℤ) : Prop := ∃ n : ℤ, v₁ < n ∧ n < u₂

theorem hasGap_def (v₁ u₂ : ℤ) : HasGap v₁ u₂ = (∃ n : ℤ, v₁ < n ∧ n < u₂) := by rfl

@[simp] theorem hasGap_iff {v₁ u₂ : ℤ} : HasGap v₁ u₂ ↔ ∃ n : ℤ, v₁ < n ∧ n < u₂ := by rfl

/-- Integer intervals $[u_1, v_1]$ and $[u_2, v_2]$ have *no gap* if $u_2 \le v_1 + 1$. -/
def HasNoGap (v₁ u₂ : ℤ) : Prop := u₂ ≤ v₁ + 1

theorem hasNoGap_def (v₁ u₂ : ℤ) : HasNoGap v₁ u₂ = (u₂ ≤ v₁ + 1) := by rfl

@[simp] theorem hasNoGap_iff {v₁ u₂ : ℤ} : HasNoGap v₁ u₂ ↔ u₂ ≤ v₁ + 1 := by rfl

theorem hasNoGap_iff_not_hasGap {v₁ u₂ : ℤ} : HasNoGap v₁ u₂ ↔ ¬ HasGap v₁ u₂ := by
  simp only [hasNoGap_iff, hasGap_iff]
  constructor
  · rintro h ⟨n, h1, h2⟩; omega
  · intro h
    by_contra hlt
    exact h ⟨v₁ + 1, by omega, by omega⟩

/-- Two integer intervals with $u_1 \le u_2$ and no gap have an integer interval as their union. -/
theorem Icc_union_Icc_of_hasNoGap {u₁ v₁ u₂ v₂ : ℤ} (hu : u₁ ≤ u₂) (hng : HasNoGap v₁ u₂) :
    Finset.Icc u₁ v₁ ∪ Finset.Icc u₂ v₂ = Finset.Icc u₁ (max v₁ v₂) := by
  rw [hasNoGap_iff] at hng
  ext n
  simp only [Finset.mem_union, Finset.mem_Icc, le_max_iff]
  omega

/-- For nonempty integer intervals with $u_1 \le u_2$, having no gap is equivalent to their union
being an integer interval. -/
theorem hasNoGap_iff_union_is_Icc {u₁ v₁ u₂ v₂ : ℤ} (hu : u₁ ≤ u₂) (h1 : u₁ ≤ v₁) (h2 : u₂ ≤ v₂) :
    HasNoGap v₁ u₂ ↔ ∃ u v : ℤ, Finset.Icc u₁ v₁ ∪ Finset.Icc u₂ v₂ = Finset.Icc u v := by
  constructor
  · intro hng
    exact ⟨u₁, max v₁ v₂, Icc_union_Icc_of_hasNoGap hu hng⟩
  · rintro ⟨u, v, hEq⟩
    rw [hasNoGap_iff]
    by_contra hlt
    have hv1_mem : v₁ ∈ Finset.Icc u v := by
      rw [← hEq]; exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, le_rfl⟩)
    have hu2_mem : u₂ ∈ Finset.Icc u v := by
      rw [← hEq]; exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨le_rfl, h2⟩)
    have hmid : v₁ + 1 ∈ Finset.Icc u v := by
      rw [Finset.mem_Icc] at hv1_mem hu2_mem ⊢; omega
    rw [← hEq, Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hmid
    omega

end Papers.arxiv_2505_05329
