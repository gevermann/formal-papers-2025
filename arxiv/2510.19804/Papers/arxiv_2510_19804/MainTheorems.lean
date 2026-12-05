module

/- Source paper attribution (adapted work):
   Adapted from: Boris Alexeev and Dustin G. Mixon, "Forbidden Sidon subsets of perfect
   difference sets, featuring a human-assisted proof", arXiv:2510.19804 (v2, 2026-01-16),
   https://arxiv.org/abs/2510.19804. Copyright (c) 2025-2026 Boris Alexeev and Dustin G. Mixon,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2510_19804.Defs
public import Papers.arxiv_2510_19804.InfiniteExtensions
public import Papers.arxiv_2510_19804.ProjectivePlanes

/-!
# Main Forbidden Sidon Subset Theorems and Disproof of Erdős Problem 707 (`arXiv:2510.19804v2`)

This module formalizes the Hall–Baer counterexamples, the refutation of Erdős Problem 707 in its
integer, natural-number, and prime-modulus formulations, and the extremal forbidden-cardinality
bounds from Sections 1, 5, 6, and 8 of Boris Alexeev and Dustin G. Mixon, *Forbidden Sidon subsets
of perfect difference sets, featuring a human-assisted proof* (`arXiv:2510.19804v2`), strictly
inside `namespace Papers.«arxiv-2510.19804»`:

1. `{1, 2, 4, 8}` (the first four terms of the Mian–Chowla sequence) cannot extend to a perfect
   difference set modulo `p ^ 2 + p + 1` for any prime `p` (`\label{1248}`).
2. `{1, 2, 4, 8, 13}` (the first five terms of the Mian–Chowla sequence) cannot extend to a
   perfect difference set modulo any `v > 0` (`\label{theorem:main}`).
3. Marshall Hall Jr.'s 1947 Sidon set `{-8, -6, 0, 1, 4}` and its positive translate
   `{1, 3, 9, 10, 13}` likewise admit no extension to any finite perfect difference set
   (`\label{86014}`, `\label{139AD}`).
4. Erdős Problem 707 is false in its prime-modulus (`¬ ErdosProblem707Prime`), natural-number
   (`¬ NatErdosProblem707`), and integer (`¬ ErdosProblem707`) formulations
   (`\label{conjecture:707}`, `\label{section:lean}`).
5. Every finite subset of size at most `2` extends to a finite perfect difference set via Singer's
   theorem, so both `minForbiddenSidonCard` (over `ℤ`) and `natMinForbiddenSidonCard` (over `ℕ`)
   satisfy `3 ≤ s ≤ 5` (`\label{section:future}`).

## Main declarations

* `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_one_two_four_eight_prime`,
  `Papers.«arxiv-2510.19804».mianChowlaFour_forbidden_prime`: polarity proof for `{1, 2, 4, 8}`.
* `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen`,
  `Papers.«arxiv-2510.19804».mianChowlaFive_forbidden`: general impossibility for
  `{1, 2, 4, 8, 13}`.
* `Papers.«arxiv-2510.19804».isAddSidon_hallSet`,
  `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_hallSet`,
  `Papers.«arxiv-2510.19804».isAddSidon_shiftedHallSet`,
  `Papers.«arxiv-2510.19804».isAddSidon_shiftedHallSet_nat`,
  `Papers.«arxiv-2510.19804».not_isPerfectDifferenceSetMod_shiftedHallSet`: Hall's 1947
  counterexample and its positive translate.
* `Papers.«arxiv-2510.19804».not_natErdosProblem707_of_counterexample`,
  `Papers.«arxiv-2510.19804».not_natErdosProblem707`,
  `Papers.«arxiv-2510.19804».not_erdosProblem707`,
  `Papers.«arxiv-2510.19804».not_erdosProblem707Prime`: refutation of Erdős Problem 707.
* `Papers.«arxiv-2510.19804».exists_isPerfectDifferenceSetMod_of_ncard_le_two`,
  `Papers.«arxiv-2510.19804».minForbiddenSidonCard`,
  `Papers.«arxiv-2510.19804».three_le_minForbiddenSidonCard`,
  `Papers.«arxiv-2510.19804».minForbiddenSidonCard_le_five`,
  `Papers.«arxiv-2510.19804».natMinForbiddenSidonCard`,
  `Papers.«arxiv-2510.19804».three_le_natMinForbiddenSidonCard`,
  `Papers.«arxiv-2510.19804».natMinForbiddenSidonCard_le_five`,
  `Papers.«arxiv-2510.19804».natMinForbiddenSidonCard_eq_minForbiddenSidonCard`: extremal bounds
  `3 ≤ s ≤ 5` for the smallest forbidden Sidon set size.
-/

namespace Papers.arxiv_2510_19804

public section

open Configuration
open scoped Finset Pointwise

/-! ### Hall–Baer Counterexamples and Main Forbidden Subset Theorems -/

private lemma intCast_ne_of_lt {v : ℕ} {a b : ℤ}
    (hne : a ≠ b) (hlo : -(v : ℤ) < a - b) (hhi : a - b < v) :
    (a : ZMod v) ≠ (b : ZMod v) := by
  intro heq
  have hzero : ((a - b : ℤ) : ZMod v) = 0 := by rw [Int.cast_sub, heq, sub_self]
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) v).mp hzero with ⟨c, hc⟩
  have hc0 : c = 0 := by nlinarith
  rw [hc0, mul_zero] at hc
  exact hne (sub_eq_zero.mp hc)

private lemma not_two_sub_eq_of_isDifferenceSet_one {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {v k : ℕ} {D : Finset G} (hD : D.IsDifferenceSet v k 1)
    {a₁ b₁ a₂ b₂ : G} (ha₁ : a₁ ∈ D) (hb₁ : b₁ ∈ D) (ha₂ : a₂ ∈ D) (hb₂ : b₂ ∈ D)
    (hne₀ : a₁ ≠ b₁) (hne_fst : a₁ ≠ a₂) (hsub : a₁ - b₁ = a₂ - b₂) : False := by
  have hcard : #((D ×ˢ D).filter fun p ↦ p.1 - p.2 = a₁ - b₁) ≤ 1 :=
    (hD.card_filter_sub_eq (sub_ne_zero.mpr hne₀)).le
  have h₁ : (a₁, b₁) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = a₁ - b₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, hb₁⟩, rfl⟩
  have h₂ : (a₂, b₂) ∈ (D ×ˢ D).filter fun p ↦ p.1 - p.2 = a₁ - b₁ :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₂, hb₂⟩, hsub.symm⟩
  exact hne_fst (Prod.mk.inj (Finset.card_le_one.mp hcard (a₁, b₁) h₁ (a₂, b₂) h₂)).1

private lemma isAbsolutePoint_intCast_of_two_mul_mem {v : ℕ} [NeZero v] {B : Set ℤ} {a : ℤ}
    (h2a : 2 * a ∈ B) :
    IsAbsolutePoint (cyclicPolarity v (modFinset v B)) (a : ZMod v) := by
  rw [isAbsolutePoint_cyclicPolarity_iff, mem_modFinset_iff]
  exact ⟨2 * a, h2a, by push_cast; rfl⟩

private lemma intCast_mem_cyclicLine_of_sub_mem {v : ℕ} [NeZero v] {B : Set ℤ} {a s : ℤ}
    (h : a - s ∈ B) :
    (a : ZMod v) ∈ (⟨(s : ZMod v)⟩ : CyclicLine v (modFinset v B)) := by
  rw [CyclicLine.mem_iff, mem_modFinset_iff]
  exact ⟨a - s, h, Int.cast_sub a s⟩

private lemma exists_order_of_ncard_ge {k v : ℕ} {B : Set ℤ} (hv : 0 < v) (hk : 3 ≤ k)
    (hcard : k ≤ B.ncard) (hB : IsPerfectDifferenceSetMod B v) :
    ∃ q : ℕ, k - 1 ≤ q ∧ 2 ≤ q ∧ v = q ^ 2 + q + 1 ∧ B.ncard = q + 1 := by
  have hne : B.Nonempty := (Set.ncard_pos (hB.finite hv)).mp (by omega)
  obtain ⟨q, hvq, hBq⟩ := hB.exists_eq_sq_add_add_one hv hne
  exact ⟨q, by omega, by omega, hvq, hBq⟩

/-- **Forbidden four-term Mian–Chowla subset for prime orders** (polarity proof): the finite Sidon
set `{1, 2, 4, 8} : Set ℤ` does not extend to a perfect difference set modulo `p ^ 2 + p + 1` for
any prime `p`. -/
theorem not_isPerfectDifferenceSetMod_one_two_four_eight_prime {p : ℕ} (hp : p.Prime)
    {B : Set ℤ} (hsub : ({1, 2, 4, 8} : Set ℤ) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B (p ^ 2 + p + 1) := by
  intro hB
  set v : ℕ := p ^ 2 + p + 1 with hv_def
  have hv0 : 0 < v := by positivity
  have : NeZero v := ⟨hv0.ne'⟩
  let S : Finset ℤ := {1, 2, 4, 8}
  have hS_coe : (S : Set ℤ) = {1, 2, 4, 8} := by simp [S]
  have hS_card : ({1, 2, 4, 8} : Set ℤ).ncard = 4 := by
    rw [← hS_coe, Set.ncard_coe_finset]; decide
  have hB4 : 4 ≤ B.ncard := hS_card ▸ Set.ncard_le_ncard hsub (hB.finite hv0)
  obtain ⟨q, hq3, -, hvq, -⟩ := exists_order_of_ncard_ge hv0 (by decide) hB4 hB
  have hpq : p = q := by rw [hv_def] at hvq; nlinarith
  have hp3 : 3 ≤ p := hpq ▸ hq3
  have hv13 : 13 ≤ v := by rw [hv_def]; nlinarith
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  let D : Finset (ZMod v) := modFinset v B
  let _ : ProjectivePlane (ZMod v) (CyclicLine v D) :=
    hB.cyclicProjectivePlane hp.two_le hv_def
  have hord : ProjectivePlane.order (ZMod v) (CyclicLine v D) = p :=
    hB.order_cyclicProjectivePlane hp.two_le hv_def
  have hodd : Odd (ProjectivePlane.order (ZMod v) (CyclicLine v D)) :=
    hord ▸ hp_odd
  have habs_card : Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v D) x} =
      ProjectivePlane.order (ZMod v) (CyclicLine v D) + 1 := by
    rw [hord]
    exact hB.card_absolutePoints_cyclicPolarity hp.two_le hv_def
  have h1B : (1 : ℤ) ∈ B := hsub (by simp); have h2B : (2 : ℤ) ∈ B := hsub (by simp)
  have h4B : (4 : ℤ) ∈ B := hsub (by simp); have h8B : (8 : ℤ) ∈ B := hsub (by simp)
  exact not_three_collinear_absolutePoints (isPolarity_cyclicPolarity v D)
    hodd habs_card
    (isAbsolutePoint_intCast_of_two_mul_mem (a := 1) h2B)
    (isAbsolutePoint_intCast_of_two_mul_mem (a := 2) h4B)
    (isAbsolutePoint_intCast_of_two_mul_mem (a := 4) h8B)
    (intCast_mem_cyclicLine_of_sub_mem (a := 1) (s := 0) (by simpa using h1B))
    (intCast_mem_cyclicLine_of_sub_mem (a := 2) (s := 0) (by simpa using h2B))
    (intCast_mem_cyclicLine_of_sub_mem (a := 4) (s := 0) (by simpa using h4B))
    (intCast_ne_of_lt (by decide) (by omega) (by omega))
    (intCast_ne_of_lt (by decide) (by omega) (by omega))
    (intCast_ne_of_lt (by decide) (by omega) (by omega))

/-- Bundled statement for the four-element Mian–Chowla prefix `{1, 2, 4, 8}`: finiteness, Sidon
property, identification with the first four terms of `Nat.mianChowlaSeq`, and non-extendability
modulo `p ^ 2 + p + 1` for every prime `p`. -/
theorem mianChowlaFour_forbidden_prime :
    ({1, 2, 4, 8} : Set ℤ).Finite ∧ Set.IsAddSidon ({1, 2, 4, 8} : Set ℤ) ∧
      ((Finset.range 4).image Nat.mianChowlaSeq).map Nat.castEmbedding =
        ({1, 2, 4, 8} : Finset ℤ) ∧
      ∀ p : ℕ, p.Prime → ∀ B : Set ℤ, ({1, 2, 4, 8} : Set ℤ) ⊆ B →
        ¬ IsPerfectDifferenceSetMod B (p ^ 2 + p + 1) := by
  refine ⟨by simp, isAddSidon_one_two_four_eight, ?_,
    fun _ hp _ hsub ↦ not_isPerfectDifferenceSetMod_one_two_four_eight_prime hp hsub⟩
  rw [image_mianChowlaSeq_range_four]; decide

private lemma ncard_mianChowlaFive : ({1, 2, 4, 8, 13} : Set ℤ).ncard = 5 := by
  let S : Finset ℤ := {1, 2, 4, 8, 13}
  have hS_coe : (S : Set ℤ) = {1, 2, 4, 8, 13} := by simp [S]
  rw [← hS_coe, Set.ncard_coe_finset]; decide

/-- **Main forbidden Sidon subset theorem**: the five-element Sidon set `{1, 2, 4, 8, 13} : Set ℤ`
does not extend to a perfect difference set modulo any positive integer `v > 0`. -/
theorem not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen {v : ℕ} (hv : 0 < v)
    {B : Set ℤ} (hsub : ({1, 2, 4, 8, 13} : Set ℤ) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B v := by
  intro hB
  have : NeZero v := ⟨hv.ne'⟩
  have hB5 : 5 ≤ B.ncard := ncard_mianChowlaFive ▸ Set.ncard_le_ncard hsub (hB.finite hv)
  obtain ⟨q, hq4, hq2, hvq, -⟩ := exists_order_of_ncard_ge hv (by decide) hB5 hB
  have hv21 : 21 ≤ v := by nlinarith
  let D : Finset (ZMod v) := modFinset v B
  let _ : ProjectivePlane (ZMod v) (CyclicLine v D) :=
    hB.cyclicProjectivePlane hq2 hvq
  have hord : ProjectivePlane.order (ZMod v) (CyclicLine v D) = q :=
    hB.order_cyclicProjectivePlane hq2 hvq
  have habs_card : Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v D) x} =
      ProjectivePlane.order (ZMod v) (CyclicLine v D) + 1 := by
    rw [hord]; exact hB.card_absolutePoints_cyclicPolarity hq2 hvq
  have h1B : (1 : ℤ) ∈ B := hsub (by simp); have h2B : (2 : ℤ) ∈ B := hsub (by simp)
  have h4B : (4 : ℤ) ∈ B := hsub (by simp); have h8B : (8 : ℤ) ∈ B := hsub (by simp)
  have h13B : (13 : ℤ) ∈ B := hsub (by simp)
  have h1_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := 1) h2B
  have h2_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := 2) h4B
  have h4_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := 4) h8B
  have h1_l0 := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := 1) (s := 0) (by simpa using h1B)
  have h2_l0 := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := 2) (s := 0) (by simpa using h2B)
  have h4_l0 := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := 4) (s := 0) (by simpa using h4B)
  have h8_l0 := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := 8) (s := 0) (by simpa using h8B)
  have h12_ne : ((1 : ℤ) : ZMod v) ≠ ((2 : ℤ) : ZMod v) :=
    intCast_ne_of_lt (by decide) (by omega) (by omega)
  have hnot_odd : ¬ Odd (ProjectivePlane.order (ZMod v) (CyclicLine v D)) := fun hodd ↦
    not_three_collinear_absolutePoints (isPolarity_cyclicPolarity v D)
      hodd habs_card h1_abs h2_abs h4_abs h1_l0 h2_l0 h4_l0 h12_ne
      (intCast_ne_of_lt (by decide) (by omega) (by omega))
      (intCast_ne_of_lt (by decide) (by omega) (by omega))
  have heven : Even (ProjectivePlane.order (ZMod v) (CyclicLine v D)) :=
    Nat.not_odd_iff_even.mp hnot_odd
  have h8_abs : IsAbsolutePoint (cyclicPolarity v D) ((8 : ℤ) : ZMod v) :=
    ((isPolarity_cyclicPolarity v D).mem_iff_isAbsolutePoint_of_two_mem
      heven habs_card h12_ne h1_l0 h2_l0 h1_abs h2_abs ((8 : ℤ) : ZMod v)).mp h8_l0
  have h16D : ((16 : ℤ) : ZMod v) ∈ D := by
    convert Configuration.isAbsolutePoint_cyclicPolarity_iff.mp h8_abs using 1; push_cast; ring
  exact not_two_sub_eq_of_isDifferenceSet_one
    (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq2) hvq)
    h16D (mem_modFinset_iff.mpr ⟨13, h13B, rfl⟩) (mem_modFinset_iff.mpr ⟨4, h4B, rfl⟩)
    (mem_modFinset_iff.mpr ⟨1, h1B, rfl⟩)
    (intCast_ne_of_lt (by decide) (by omega) (by omega))
    (intCast_ne_of_lt (by decide) (by omega) (by omega)) (by push_cast; ring)

/-- Bundled statement for the five-element Mian–Chowla prefix `{1, 2, 4, 8, 13}`: finiteness,
Sidon property, identification with the first five terms of `Nat.mianChowlaSeq`, and
non-extendability modulo every `v > 0`. -/
theorem mianChowlaFive_forbidden :
    ({1, 2, 4, 8, 13} : Set ℤ).Finite ∧ Set.IsAddSidon ({1, 2, 4, 8, 13} : Set ℤ) ∧
      ((Finset.range 5).image Nat.mianChowlaSeq).map Nat.castEmbedding =
        ({1, 2, 4, 8, 13} : Finset ℤ) ∧
      ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, ({1, 2, 4, 8, 13} : Set ℤ) ⊆ B →
        ¬ IsPerfectDifferenceSetMod B v := by
  refine ⟨by simp, isAddSidon_one_two_four_eight_thirteen, ?_,
    fun _ hv _ hsub ↦ not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen hv hsub⟩
  rw [image_mianChowlaSeq_range_five]; decide

/-- Marshall Hall Jr.'s five-element set `{-8, -6, 0, 1, 4} : Set ℤ` is an additive Sidon set. -/
theorem isAddSidon_hallSet : Set.IsAddSidon ({-8, -6, 0, 1, 4} : Set ℤ) := by
  let S : Finset ℤ := {-8, -6, 0, 1, 4}
  have hS : (S : Set ℤ) = {-8, -6, 0, 1, 4} := by simp [S]
  rw [← hS, isAddSidon_iff_injOn_sub_offDiag, ← Finset.coe_offDiag, ← Finset.card_image_iff]
  decide

/-- **Hall's 1947 forbidden Sidon subset theorem**: `{-8, -6, 0, 1, 4} : Set ℤ` does not extend to
a perfect difference set modulo any positive integer `v > 0`. -/
theorem not_isPerfectDifferenceSetMod_hallSet {v : ℕ} (hv : 0 < v)
    {B : Set ℤ} (hsub : ({-8, -6, 0, 1, 4} : Set ℤ) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B v := by
  intro hB
  have : NeZero v := ⟨hv.ne'⟩
  let S : Finset ℤ := {-8, -6, 0, 1, 4}
  have hS_coe : (S : Set ℤ) = {-8, -6, 0, 1, 4} := by simp [S]
  have hS_card : ({-8, -6, 0, 1, 4} : Set ℤ).ncard = 5 := by
    rw [← hS_coe, Set.ncard_coe_finset]; decide
  have hB5 : 5 ≤ B.ncard := hS_card ▸ Set.ncard_le_ncard hsub (hB.finite hv)
  obtain ⟨q, hq4, hq2, hvq, -⟩ := exists_order_of_ncard_ge hv (by decide) hB5 hB
  have hv21 : 21 ≤ v := by nlinarith
  let D : Finset (ZMod v) := modFinset v B
  let _ : ProjectivePlane (ZMod v) (CyclicLine v D) :=
    hB.cyclicProjectivePlane hq2 hvq
  have hord : ProjectivePlane.order (ZMod v) (CyclicLine v D) = q :=
    hB.order_cyclicProjectivePlane hq2 hvq
  have habs_card : Nat.card {x : ZMod v // IsAbsolutePoint (cyclicPolarity v D) x} =
      ProjectivePlane.order (ZMod v) (CyclicLine v D) + 1 := by
    rw [hord]; exact hB.card_absolutePoints_cyclicPolarity hq2 hvq
  have hm8B : (-8 : ℤ) ∈ B := hsub (by simp); have hm6B : (-6 : ℤ) ∈ B := hsub (by simp)
  have h0B : (0 : ℤ) ∈ B := hsub (by simp); have h1B : (1 : ℤ) ∈ B := hsub (by simp)
  have h4B : (4 : ℤ) ∈ B := hsub (by simp)
  have hm4_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := -4) (by simpa using hm8B)
  have hm3_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := -3) (by simpa using hm6B)
  have h0_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := 0) (by simpa using h0B)
  have h2_abs := isAbsolutePoint_intCast_of_two_mul_mem (v := v) (a := 2) (by simpa using h4B)
  have hm4_l := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := -4) (s := -4) (by simpa using h0B)
  have hm3_l := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := -3) (s := -4) (by simpa using h1B)
  have h0_l := intCast_mem_cyclicLine_of_sub_mem (v := v) (a := 0) (s := -4) (by simpa using h4B)
  have h2_not_l : ((2 : ℤ) : ZMod v) ∉ (⟨((-4 : ℤ) : ZMod v)⟩ : CyclicLine v D) := by
    intro h2l; rw [CyclicLine.mem_iff] at h2l
    have h6D : ((6 : ℤ) : ZMod v) ∈ D := by convert h2l using 1; push_cast; ring
    exact not_two_sub_eq_of_isDifferenceSet_one
      (hB.isDifferenceSet_modFinset_of_eq_sq_add_add_one (Nat.one_le_of_lt hq2) hvq)
      h6D (mem_modFinset_iff.mpr ⟨0, h0B, rfl⟩) (mem_modFinset_iff.mpr ⟨0, h0B, rfl⟩)
      (mem_modFinset_iff.mpr ⟨-6, hm6B, rfl⟩)
      (intCast_ne_of_lt (by decide) (by omega) (by omega))
      (intCast_ne_of_lt (by decide) (by omega) (by omega)) (by push_cast; ring)
  have hm40_ne : ((-4 : ℤ) : ZMod v) ≠ ((0 : ℤ) : ZMod v) :=
    intCast_ne_of_lt (by decide) (by omega) (by omega)
  have hnot_odd : ¬ Odd (ProjectivePlane.order (ZMod v) (CyclicLine v D)) := fun hodd ↦
    not_three_collinear_absolutePoints (isPolarity_cyclicPolarity v D)
      hodd habs_card hm4_abs hm3_abs h0_abs hm4_l hm3_l h0_l
      (intCast_ne_of_lt (by decide) (by omega) (by omega)) hm40_ne
      (intCast_ne_of_lt (by decide) (by omega) (by omega))
  have heven : Even (ProjectivePlane.order (ZMod v) (CyclicLine v D)) :=
    Nat.not_odd_iff_even.mp hnot_odd
  exact h2_not_l
    (((isPolarity_cyclicPolarity v D).mem_iff_isAbsolutePoint_of_two_mem
      heven habs_card hm40_ne hm4_l h0_l hm4_abs h0_abs ((2 : ℤ) : ZMod v)).mpr h2_abs)

/-- The positive shifted Hall set `{1, 3, 9, 10, 13} : Set ℤ` (`9 + {-8, -6, 0, 1, 4}`) is an
additive Sidon set. -/
theorem isAddSidon_shiftedHallSet : Set.IsAddSidon ({1, 3, 9, 10, 13} : Set ℤ) := by
  have hshift : ((9 : ℤ) + ·) '' ({-8, -6, 0, 1, 4} : Set ℤ) = ({1, 3, 9, 10, 13} : Set ℤ) := by
    simp [Set.image_insert_eq]
  have hvadd : (9 : ℤ) +ᵥ ({-8, -6, 0, 1, 4} : Set ℤ) =
      ((9 : ℤ) + ·) '' ({-8, -6, 0, 1, 4} : Set ℤ) := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  rw [← hshift, ← hvadd]
  exact isAddSidon_hallSet.vadd_set 9

/-- **Shifted Hall forbidden Sidon subset corollary**: `{1, 3, 9, 10, 13} : Set ℤ` does not extend
to a perfect difference set modulo any positive integer `v > 0`. -/
theorem not_isPerfectDifferenceSetMod_shiftedHallSet {v : ℕ} (hv : 0 < v)
    {B : Set ℤ} (hsub : ({1, 3, 9, 10, 13} : Set ℤ) ⊆ B) :
    ¬ IsPerfectDifferenceSetMod B v := by
  intro hB
  have hsub' : ({-8, -6, 0, 1, 4} : Set ℤ) ⊆ ((-9 : ℤ) + ·) '' B := fun x hx ↦ by
    refine ⟨x + 9, hsub ?_, by ring⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢; omega
  exact not_isPerfectDifferenceSetMod_hallSet hv hsub'
    ((isPerfectDifferenceSetMod_image_add_left (-9)).mpr hB)

/-- The positive shifted Hall set `{1, 3, 9, 10, 13} : Set ℕ` is an additive Sidon set. -/
theorem isAddSidon_shiftedHallSet_nat : Set.IsAddSidon ({1, 3, 9, 10, 13} : Set ℕ) := by
  have himg :
      ((Nat.cast : ℕ → ℤ) '' ({1, 3, 9, 10, 13} : Set ℕ)) = ({1, 3, 9, 10, 13} : Set ℤ) := by
    simp [Set.image_insert_eq]
  rw [← isAddSidon_image_natCast, himg]; exact isAddSidon_shiftedHallSet

/-! ### Disproof of Erdős Problem 707 -/

/-- General counterexample principle refuting `NatErdosProblem707` from any finite Sidon subset
`A : Set ℕ` admitting no modular perfect difference set extension for `v ≠ 0`. -/
theorem not_natErdosProblem707_of_counterexample (A : Set ℕ) (hfin : A.Finite)
    (hsid : Set.IsAddSidon A)
    (hno : ∀ (B : Set ℤ) (v : ℕ), v ≠ 0 → (Nat.cast '' A) ⊆ B →
      ¬ IsPerfectDifferenceSetMod B v) :
    ¬ NatErdosProblem707 := by
  rw [natErdosProblem707_def]; intro h
  obtain ⟨B, v, hv, hsub, hB⟩ := h A hfin hsid; exact hno B v hv hsub hB

/-- **Disproof of Erdős Problem 707** (`ℕ` formulation): not every finite additive Sidon subset of
`ℕ` embeds into a perfect difference set modulo some `v ≠ 0`. -/
theorem not_natErdosProblem707 : ¬ NatErdosProblem707 := by
  refine not_natErdosProblem707_of_counterexample ({1, 2, 4, 8, 13} : Set ℕ) (by simp)
    isAddSidon_one_two_four_eight_thirteen_nat fun B v hv hsub ↦ ?_
  have himg :
      ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8, 13} : Set ℕ)) = ({1, 2, 4, 8, 13} : Set ℤ) := by
    simp [Set.image_insert_eq]
  rw [himg] at hsub
  exact not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen (Nat.pos_of_ne_zero hv) hsub

/-- **Disproof of Erdős Problem 707** (`ℤ` formulation): not every finite additive Sidon subset of
`ℤ` extends to a perfect difference set modulo some `0 < v`. -/
theorem not_erdosProblem707 : ¬ ErdosProblem707 :=
  mt natErdosProblem707_iff_int.mpr not_natErdosProblem707

/-- **Disproof of Erdős Problem 707** (prime-modulus `$1000` formulation): not every finite additive
Sidon subset of `ℕ` embeds into a perfect difference set modulo `p ^ 2 + p + 1` for some prime `p`,
witnessed by `{1, 2, 4, 8}`. -/
theorem not_erdosProblem707Prime : ¬ ErdosProblem707Prime := by
  rw [erdosProblem707Prime_def]; intro h
  obtain ⟨B, p, hp, hsub, hB⟩ :=
    h ({1, 2, 4, 8} : Set ℕ) (by simp) isAddSidon_one_two_four_eight_nat
  have himg :
      ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8} : Set ℕ)) = ({1, 2, 4, 8} : Set ℤ) := by
    simp [Set.image_insert_eq]
  rw [himg] at hsub
  exact not_isPerfectDifferenceSetMod_one_two_four_eight_prime hp hsub hB

/-! ### Smallest Forbidden Sidon Set Size (`3 ≤ s ≤ 5`) -/

private lemma isPerfectDifferenceSetMod_pair_succ (a : ℤ) :
    IsPerfectDifferenceSetMod ({a, a + 1} : Set ℤ) 3 := by
  let D : Finset (ZMod 3) := {0, 1}
  have hD : D.IsDifferenceSet 3 2 1 := by rw [Finset.isDifferenceSet_iff, ZMod.card 3]; decide
  have h01 : IsPerfectDifferenceSetMod ({0, 1} : Set ℤ) 3 := by
    have hlift := (isDifferenceSet_isPerfectDifferenceSetMod_image_val hD).1
    have himg : ((fun x : ZMod 3 ↦ (x.val : ℤ)) '' (D : Set (ZMod 3))) = ({0, 1} : Set ℤ) := by
      simp only [D, Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
        Set.image_singleton]; rfl
    rwa [himg] at hlift
  have hshift : ((a + ·) '' ({0, 1} : Set ℤ)) = ({a, a + 1} : Set ℤ) := by
    simp [Set.image_insert_eq]
  rw [← hshift]; exact (isPerfectDifferenceSetMod_image_add_left a).mpr h01

/-- Every finite integer subset `A : Set ℤ` of cardinality at most `2` extends to a perfect
difference set modulo some positive integer `v > 0`. -/
theorem exists_isPerfectDifferenceSetMod_of_ncard_le_two {A : Set ℤ} (hfin : A.Finite)
    (hcard : A.ncard ≤ 2) :
    ∃ (B : Set ℤ) (v : ℕ), 0 < v ∧ A ⊆ B ∧ IsPerfectDifferenceSetMod B v := by
  classical
  rcases (show A.ncard ≤ 1 ∨ A.ncard = 2 by omega) with hle1 | heq2
  · by_cases hne : A.Nonempty
    · obtain ⟨a, ha⟩ := hne
      have hA_eq : ({a} : Set ℤ) = A :=
        Set.eq_of_subset_of_ncard_le (Set.singleton_subset_iff.mpr ha) (by simpa using hle1) hfin
      refine ⟨{a, a + 1}, 3, by decide, ?_, isPerfectDifferenceSetMod_pair_succ a⟩
      rw [← hA_eq]; exact fun x hx ↦ Set.mem_insert_iff.mpr (Or.inl (Set.mem_singleton_iff.mp hx))
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨{0, 0 + 1}, 3, by decide, Set.empty_subset _, isPerfectDifferenceSetMod_pair_succ 0⟩
  · obtain ⟨a₁, a₂, hne, rfl⟩ := Set.ncard_eq_two.mp heq2
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes ((a₂ - a₁).natAbs + 1)
    set v : ℕ := p ^ 2 + p + 1 with hv_def
    have hv0 : 0 < v := by positivity
    have : NeZero v := ⟨hv0.ne'⟩
    have hv_gt : (a₂ - a₁).natAbs < v := by rw [hv_def]; nlinarith
    have hcast_ne : ((a₂ : ZMod v) : ZMod v) ≠ (a₁ : ZMod v) :=
      intCast_ne_of_lt hne.symm (by omega) (by omega)
    obtain ⟨D₀, hD₀⟩ := Finset.exists_isDifferenceSet_planar_of_isPrimePow hp.isPrimePow
    have hpos_filt : 0 < #((D₀ ×ˢ D₀).filter fun q ↦ q.1 - q.2 = (a₂ : ZMod v) - a₁) := by
      rw [hD₀.card_filter_sub_eq (sub_ne_zero.mpr hcast_ne)]; decide
    obtain ⟨⟨d₂, d₁⟩, hd_mem⟩ := Finset.card_pos.mp hpos_filt
    rw [Finset.mem_filter, Finset.mem_product] at hd_mem
    let D : Finset (ZMod v) := D₀.image (· + ((a₁ : ZMod v) - d₁))
    have hD : D.IsDifferenceSet v (p + 1) 1 := hD₀.image_add_right ((a₁ : ZMod v) - d₁)
    have ha₁D : (a₁ : ZMod v) ∈ D := Finset.mem_image.mpr ⟨d₁, hd_mem.1.2, by ring⟩
    have ha₂D : (a₂ : ZMod v) ∈ D :=
      Finset.mem_image.mpr ⟨d₂, hd_mem.1.1, by linear_combination hd_mem.2⟩
    let g : ZMod v → ℤ := fun x ↦
      if x = (a₁ : ZMod v) then a₁ else if x = (a₂ : ZMod v) then a₂ else (x.val : ℤ)
    have hg_left : ∀ x : ZMod v, (g x : ZMod v) = x := fun x ↦ by
      dsimp only [g]; split_ifs with h₁ h₂ <;> [exact h₁.symm; exact h₂.symm; simp]
    let B : Set ℤ := g '' (D : Set (ZMod v))
    have himg : (Int.cast : ℤ → ZMod v) '' B = (D : Set (ZMod v)) := by
      rw [← Set.image_comp, show ((Int.cast : ℤ → ZMod v) ∘ g) = id from funext hg_left,
        Set.image_id]
    have hinj : B.InjOn (Int.cast : ℤ → ZMod v) := by
      rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ hxy; rw [hg_left, hg_left] at hxy; rw [hxy]
    have hpds : IsAddPerfectDifferenceSet (D : Set (ZMod v)) := by
      rw [finset_isAddPerfectDifferenceSet_coe_iff, ZMod.card v, hD.card]; exact hD
    have ha₁B : a₁ ∈ B := ⟨(a₁ : ZMod v), ha₁D, by simp [g]⟩
    have ha₂B : a₂ ∈ B := ⟨(a₂ : ZMod v), ha₂D, by simp [g, hcast_ne]⟩
    have hsub : ({a₁, a₂} : Set ℤ) ⊆ B := fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | h <;>
        [exact ha₁B; exact (Set.mem_singleton_iff.mp h) ▸ ha₂B]
    exact ⟨B, v, hv0, hsub, isPerfectDifferenceSetMod_iff_injOn_and_image.mpr ⟨hinj, himg ▸ hpds⟩⟩

/-- Smallest cardinality `s` of a finite integer Sidon set `A : Set ℤ` that cannot be extended to
any finite perfect difference set modulo `v > 0`. -/
@[expose] noncomputable def minForbiddenSidonCard : ℕ :=
  sInf {k : ℕ | ∃ A : Set ℤ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
    ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, A ⊆ B → ¬ IsPerfectDifferenceSetMod B v}

/-- Definitional equality unfolding `minForbiddenSidonCard`. -/
theorem minForbiddenSidonCard_def :
    minForbiddenSidonCard = sInf {k : ℕ | ∃ A : Set ℤ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
      ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, A ⊆ B → ¬ IsPerfectDifferenceSetMod B v} := rfl

/-- Nonemptiness witness for the set of forbidden integer Sidon cardinalities via
`{1, 2, 4, 8, 13}`. -/
theorem exists_forbidden_sidon_card :
    ({k : ℕ | ∃ A : Set ℤ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
      ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, A ⊆ B → ¬ IsPerfectDifferenceSetMod B v}).Nonempty :=
  ⟨5, ({1, 2, 4, 8, 13} : Set ℤ), by simp, isAddSidon_one_two_four_eight_thirteen,
    ncard_mianChowlaFive,
    fun _ hv _ hsub ↦ not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen hv hsub⟩

/-- Lower bound `3 ≤ s` on the smallest size of a forbidden integer Sidon set. -/
theorem three_le_minForbiddenSidonCard : 3 ≤ minForbiddenSidonCard := by
  rw [minForbiddenSidonCard_def]
  refine le_csInf exists_forbidden_sidon_card fun k ⟨A, hfin, _, hcard, hforb⟩ ↦ ?_
  by_contra! hlt
  obtain ⟨B, v, hv, hsub, hB⟩ := exists_isPerfectDifferenceSetMod_of_ncard_le_two hfin (by omega)
  exact hforb v hv B hsub hB

/-- Upper bound `s ≤ 5` on the smallest size of a forbidden integer Sidon set. -/
theorem minForbiddenSidonCard_le_five : minForbiddenSidonCard ≤ 5 := by
  rw [minForbiddenSidonCard_def]
  exact csInf_le (OrderBot.bddBelow _)
    ⟨({1, 2, 4, 8, 13} : Set ℤ), by simp, isAddSidon_one_two_four_eight_thirteen,
      ncard_mianChowlaFive,
      fun _ hv _ hsub ↦ not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen hv hsub⟩

/-- Smallest cardinality `s` of a finite natural-number Sidon set `A : Set ℕ` that cannot embed
via `Nat.cast` into any finite perfect difference set modulo `v > 0`. -/
@[expose] noncomputable def natMinForbiddenSidonCard : ℕ :=
  sInf {k : ℕ | ∃ A : Set ℕ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
    ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, (Nat.cast '' A) ⊆ B → ¬ IsPerfectDifferenceSetMod B v}

/-- Definitional equality unfolding `natMinForbiddenSidonCard`. -/
theorem natMinForbiddenSidonCard_def :
    natMinForbiddenSidonCard =
      sInf {k : ℕ | ∃ A : Set ℕ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
        ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, (Nat.cast '' A) ⊆ B → ¬ IsPerfectDifferenceSetMod B v} :=
  rfl

/-- Translation invariance identifies the natural-number and integer forbidden Sidon cardinality
quantities: `natMinForbiddenSidonCard = minForbiddenSidonCard`. -/
theorem natMinForbiddenSidonCard_eq_minForbiddenSidonCard :
    natMinForbiddenSidonCard = minForbiddenSidonCard := by
  classical
  rw [natMinForbiddenSidonCard_def, minForbiddenSidonCard_def]
  congr 1; ext k
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hfin, hsid, hcard, hforb⟩
    exact ⟨(Nat.cast : ℕ → ℤ) '' A, hfin.image _, isAddSidon_image_natCast.mpr hsid,
      (Set.ncard_image_of_injective A Nat.cast_injective).trans hcard, hforb⟩
  · rintro ⟨A, hfin, hsid, hcard, hforb⟩
    let M : ℤ := ↑((hfin.toFinset.image Int.natAbs).sup id)
    let A' : Set ℤ := (M + ·) '' A
    have hA'_nonneg : ∀ z ∈ A', 0 ≤ z := by
      rintro _ ⟨a, ha, rfl⟩
      have : (a.natAbs : ℤ) ≤ M := Int.ofNat_le.mpr <| Finset.le_sup (f := id)
        (Finset.mem_image_of_mem Int.natAbs ((Set.Finite.mem_toFinset hfin).mpr ha))
      dsimp only; omega
    let ANat : Set ℕ := (Nat.cast : ℕ → ℤ) ⁻¹' A'
    have hcast : (Nat.cast : ℕ → ℤ) '' ANat = A' := by
      ext z; simp only [Set.mem_image, Set.mem_preimage, ANat]
      exact ⟨by rintro ⟨n, hn, rfl⟩; exact hn, fun hz ↦ ⟨z.toNat,
        by rwa [Int.toNat_of_nonneg (hA'_nonneg z hz)], Int.toNat_of_nonneg (hA'_nonneg z hz)⟩⟩
    have hfinNat : ANat.Finite :=
      Set.Finite.of_injOn (Set.mapsTo_image _ _) Nat.cast_injective.injOn
        (show ((Nat.cast : ℕ → ℤ) '' ANat).Finite from hcast ▸ hfin.image _)
    have hsidNat : Set.IsAddSidon ANat :=
      isAddSidon_image_natCast.mp (hcast.symm ▸ hsid.vadd_set M)
    have hcardNat : ANat.ncard = k := by
      rw [← Set.ncard_image_of_injective ANat (Nat.cast_injective (R := ℤ)), hcast,
        Set.ncard_image_of_injective A (add_right_injective M), hcard]
    refine ⟨ANat, hfinNat, hsidNat, hcardNat, fun v hv B hsub hB ↦ ?_⟩
    rw [hcast] at hsub
    refine hforb v hv ((-M + ·) '' B) ?_ ((isPerfectDifferenceSetMod_image_add_left (-M)).mpr hB)
    intro a ha
    exact ⟨M + a, hsub ⟨a, ha, rfl⟩, neg_add_cancel_left M a⟩

/-- Nonemptiness witness for the set of forbidden `ℕ` Sidon cardinalities via `{1, 2, 4, 8, 13}`. -/
theorem exists_nat_forbidden_sidon_card :
    ({k : ℕ | ∃ A : Set ℕ, A.Finite ∧ Set.IsAddSidon A ∧ A.ncard = k ∧
      ∀ v : ℕ, 0 < v → ∀ B : Set ℤ, (Nat.cast '' A) ⊆ B →
        ¬ IsPerfectDifferenceSetMod B v}).Nonempty := by
  refine ⟨5, ({1, 2, 4, 8, 13} : Set ℕ), by simp, isAddSidon_one_two_four_eight_thirteen_nat, ?_,
    fun v hv B hsub ↦ ?_⟩
  · let S : Finset ℕ := {1, 2, 4, 8, 13}
    have hS : (S : Set ℕ) = {1, 2, 4, 8, 13} := by simp [S]
    rw [← hS, Set.ncard_coe_finset]; decide
  · have himg :
        ((Nat.cast : ℕ → ℤ) '' ({1, 2, 4, 8, 13} : Set ℕ)) = ({1, 2, 4, 8, 13} : Set ℤ) := by
      simp [Set.image_insert_eq]
    rw [himg] at hsub
    exact not_isPerfectDifferenceSetMod_one_two_four_eight_thirteen hv hsub

/-- Lower bound `3 ≤ natMinForbiddenSidonCard`. -/
theorem three_le_natMinForbiddenSidonCard : 3 ≤ natMinForbiddenSidonCard := by
  rw [natMinForbiddenSidonCard_eq_minForbiddenSidonCard]
  exact three_le_minForbiddenSidonCard

/-- Upper bound `natMinForbiddenSidonCard ≤ 5`. -/
theorem natMinForbiddenSidonCard_le_five : natMinForbiddenSidonCard ≤ 5 := by
  rw [natMinForbiddenSidonCard_eq_minForbiddenSidonCard]
  exact minForbiddenSidonCard_le_five

end

end Papers.arxiv_2510_19804
