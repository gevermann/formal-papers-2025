module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yorick Herrmann, Connor Hill, Merlin
   Phillips, Daniel Flores, Steven J. Miller, Steven Senger, "Constructions of Sequences of
   Alternating Sum and Difference Dominated Sets", arXiv:2509.00792,
   https://arxiv.org/abs/2509.00792. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00792.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Filling in Method 1 for Alternating Sum and Difference Dominated Sequences

This module formalizes Section 2.1 (*Filling in Method 1*) of Herrmann, Hill, Phillips, Flores,
Miller, and Senger, *"Constructions of Sequences of Alternating Sum and Difference Dominated Sets"*
(`arXiv:2509.00792`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_00792.nathanson_punctured_interval_sum_sub`: Nathanson's punctured-interval
  sumset and difference-set identities for `[0, m - 1] \ {r}` when `4 ≤ m` and `2 ≤ r ≤ m - 3`.
* `Papers.arxiv_2509_00792.mdimAP`, `Papers.arxiv_2509_00792.IsMdimAP`: `d`-dimensional
  arithmetic progressions in `ℤ`, membership, zero-dimensional specialization, nonemptiness,
  reflection symmetry about `min + max`, and extension under reflection-plus-interval sumsets.
* `Papers.arxiv_2509_00792.thm_2_3_literal_false`,
  `Papers.arxiv_2509_00792.thm_2_3_literal_counterexample`,
  `Papers.arxiv_2509_00792.nathanson_mstd_extension`,
  `Papers.arxiv_2509_00792.nathanson_mstd_extension_min_witness`,
  `Papers.arxiv_2509_00792.conway_method1_A3_isMSTD`: formal refutation of the literal
  typo `[-m + 1, m + 1]` in the source theorem, proof of the repaired MSTD extension theorem
  with `[-(m - 1), m - 1]`, and concrete witnesses for `m = 5` and Conway's `A₃` (`m = 19`).
* `Papers.arxiv_2509_00792.mdts_interval_add_sub_eq`,
  `Papers.arxiv_2509_00792.mdts_interval_card_diff`,
  `Papers.arxiv_2509_00792.mdts_interval_union_singleton`: exact sumset, difference-set, and
  MDTS cardinality-imbalance formulas for `[0, m] ∪ {p}` when `p > m + 1`.
* `Papers.arxiv_2509_00792.method1StepPair`, `Papers.arxiv_2509_00792.method1Seq`,
  `Papers.arxiv_2509_00792.method1Seq_spec`, `Papers.arxiv_2509_00792.method1GeneralSeq`,
  `Papers.arxiv_2509_00792.conwayMethod1Seq`: infinite alternating MSTD/MDTS sequence
  construction, shift generalization, and concrete verification of the Conway sequence `A₁`–`A₇`.

## Source correspondence

Corresponds to Section 2.1 (`Filling in Method 1`) of `ConstructionsOfAlternatingSequences.tex`
(`arXiv:2509.00792`).

## Formalization Notes

In the statement of Nathanson's MSTD extension theorem in Section 2.1 of
`ConstructionsOfAlternatingSequences.tex`, the difference-set condition is printed as
`B - B = [-m + 1, m + 1]` rather than `[-(m - 1), m - 1] = [-m + 1, m - 1]`. Since
`B ⊆ [0, m - 1]` forces `B - B ⊆ [-(m - 1), m - 1]`, no subset `B ⊆ [0, m - 1]` can satisfy
`B - B = [-m + 1, m + 1]`. Both the refutation (`thm_2_3_literal_false`,
`thm_2_3_literal_counterexample`) and the repaired theorem (`nathanson_mstd_extension`) are
formalized below.
-/

@[expose] public section

open Finset PaperLib
open scoped Pointwise

namespace Papers.arxiv_2509_00792

/-! ### Punctured Interval Sumsets and Difference Sets -/

/-- Every MSTD set is nonempty. -/
theorem isMSTD_nonempty {A : Finset ℤ} (hA : IsMSTD A) : A.Nonempty := by
  by_contra h; rw [not_nonempty_iff_eq_empty.mp h, isMSTD_iff] at hA; simp at hA

private lemma mem_union3 {s t u : Finset ℤ} {x : ℤ} :
    x ∈ s ∪ t ∪ u ↔ x ∈ s ∨ x ∈ t ∨ x ∈ u := by
  simp only [mem_union, or_assoc]

private lemma odd_ne_two_mul {n r : ℕ} (hn : n % 2 = 1) : (n : ℤ) ≠ 2 * (r : ℤ) := by omega

private lemma method1_card_tripling_arith (k n₀ p : ℕ) (hk : 2 ≤ k) (hn₀ : 5 ≤ n₀)
    (hp : (k + 1) * n₀ + 8 ≤ p) : 3 * (2 * n₀ + k - 1) < 2 * (p + 2) + k - 1 := by
  zify [show 1 ≤ 2 * n₀ + k by omega, show 1 ≤ 2 * (p + 2) + k by omega]; nlinarith

private lemma method1_diam_tripling_arith (k n m : ℕ) (hk : 2 ≤ k) (hn : m + 4 ≤ n)
    {d : ℤ} (hd : d ≤ (m : ℤ)) : 3 * d < ((k : ℤ) + 1) * n + 6 := by nlinarith

private lemma mem_punctured_Icc_iff {m r : ℕ} {x : ℤ} :
    x ∈ (Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ) ↔
      0 ≤ x ∧ x ≤ (m : ℤ) - 1 ∧ x ≠ (r : ℤ) := by
  rw [mem_erase, mem_Icc]; tauto

private lemma punctured_Icc_nonneg_diff {m r : ℕ} (hm : 4 ≤ m) (hr1 : 2 ≤ r) (hr2 : r ≤ m - 3)
    {d : ℤ} (hd0 : 0 ≤ d) (hdm : d ≤ (m : ℤ) - 1) :
    d ∈ (Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ) -
      (Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ) := by
  have hr_ub : (r : ℤ) ≤ (m : ℤ) - 3 := by omega
  rw [mem_sub]; by_cases hdr : d = (r : ℤ)
  · exact ⟨(r : ℤ) + 1, mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩,
      1, mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩, by omega⟩
  · exact ⟨d, mem_punctured_Icc_iff.mpr ⟨hd0, hdm, hdr⟩,
      0, mem_punctured_Icc_iff.mpr ⟨le_rfl, by omega, by omega⟩, by omega⟩

/-- For `m ≥ 4` and `2 ≤ r ≤ m - 3`, the punctured discrete interval `B = [0, m - 1] \ {r}`
satisfies `B + B = [0, 2m - 2]` and `B - B = [-(m - 1), m - 1]`. -/
theorem nathanson_punctured_interval_sum_sub {m r : ℕ}
    (hm : 4 ≤ m) (hr1 : 2 ≤ r) (hr2 : r ≤ m - 3) :
    ((Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)) +
        ((Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)) = Icc 0 (2 * (m : ℤ) - 2) ∧
    ((Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)) -
        ((Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)) =
      Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1) := by
  have hr_ub : (r : ℤ) ≤ (m : ℤ) - 3 := by omega
  let B : Finset ℤ := (Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)
  have hB0 : (0 : ℤ) ∈ B := mem_punctured_Icc_iff.mpr ⟨le_rfl, by omega, by omega⟩
  have hB1 : (1 : ℤ) ∈ B := mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩
  have hBm2 : (m : ℤ) - 2 ∈ B := mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩
  have hBm1 : (m : ℤ) - 1 ∈ B := mem_punctured_Icc_iff.mpr ⟨by omega, le_rfl, by omega⟩
  constructor
  · ext z; rw [mem_add, mem_Icc]; constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; rw [mem_punctured_Icc_iff] at hx hy; omega
    · rintro ⟨hz0, hz2m⟩; by_cases hzm : z ≤ (m : ℤ) - 1
      · by_cases hzr : z = (r : ℤ)
        · exact ⟨z - 1, mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩, 1, hB1, by omega⟩
        · exact ⟨z, mem_punctured_Icc_iff.mpr ⟨hz0, hzm, hzr⟩, 0, hB0, by omega⟩
      · let x : ℤ := z - ((m : ℤ) - 1); by_cases hxr : x = (r : ℤ)
        · exact ⟨x + 1, mem_punctured_Icc_iff.mpr ⟨by omega, by omega, by omega⟩,
            (m : ℤ) - 2, hBm2, by omega⟩
        · exact ⟨x, mem_punctured_Icc_iff.mpr ⟨by omega, by omega, hxr⟩,
            (m : ℤ) - 1, hBm1, by omega⟩
  · ext d; rw [mem_Icc]; constructor
    · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      rw [mem_punctured_Icc_iff] at hx hy; omega
    · rintro ⟨hdlo, hdhi⟩; by_cases hd0 : 0 ≤ d
      · exact punctured_Icc_nonneg_diff hm hr1 hr2 hd0 hdhi
      · obtain ⟨x, hx, y, hy, hxy⟩ :=
          mem_sub.mp (punctured_Icc_nonneg_diff hm hr1 hr2 (d := -d) (by omega) (by omega))
        exact mem_sub.mpr ⟨y, hy, x, hx, by omega⟩

/-! ### Multidimensional Arithmetic Progressions -/

/-- A `d`-dimensional arithmetic progression in `ℤ` with base point `a`, step vector `step`,
starting indices `start`, and dimension lengths `len`. When `d = 0`, this evaluates to `{a}`. -/
def mdimAP (d : ℕ) (a : ℤ) (step start : Fin d → ℤ) (len : Fin d → ℕ) : Finset ℤ :=
  (Fintype.piFinset fun i : Fin d ↦ Icc (start i) (start i + (len i : ℤ) - 1)).image
    (fun x ↦ a + ∑ i, x i * step i)

/-- Definitional equality unfolding `mdimAP`. -/
theorem mdimAP_def (d : ℕ) (a : ℤ) (step start : Fin d → ℤ) (len : Fin d → ℕ) :
    mdimAP d a step start len =
      (Fintype.piFinset fun i : Fin d ↦ Icc (start i) (start i + (len i : ℤ) - 1)).image
        (fun x ↦ a + ∑ i, x i * step i) := rfl

/-- Membership characterization for `mdimAP`. -/
@[simp, grind =]
theorem mem_mdimAP {d : ℕ} {a z : ℤ} {step start : Fin d → ℤ} {len : Fin d → ℕ} :
    z ∈ mdimAP d a step start len ↔
      ∃ x : Fin d → ℤ,
        (∀ i, start i ≤ x i ∧ x i ≤ start i + (len i : ℤ) - 1) ∧
        a + ∑ i, x i * step i = z := by
  simp only [mdimAP_def, mem_image, Fintype.mem_piFinset, mem_Icc]

/-- A `0`-dimensional arithmetic progression is the singleton `{a}`. -/
theorem mdimAP_zero (a : ℤ) (step start : Fin 0 → ℤ) (len : Fin 0 → ℕ) :
    mdimAP 0 a step start len = {a} := by
  ext z; rw [mem_mdimAP, mem_singleton]; constructor
  · rintro ⟨x, _, rfl⟩; simp
  · rintro rfl; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩

/-- Predicate asserting that `L : Finset ℤ` is a nonempty `d`-dimensional arithmetic progression
(all dimension lengths positive, and `{a}` when `d = 0`). -/
def IsMdimAP (d : ℕ) (L : Finset ℤ) : Prop :=
  ∃ (a : ℤ) (step start : Fin d → ℤ) (len : Fin d → ℕ),
    (∀ i, 1 ≤ len i) ∧ L = mdimAP d a step start len

/-- Definitional equality unfolding `IsMdimAP`. -/
theorem isMdimAP_def (d : ℕ) (L : Finset ℤ) :
    IsMdimAP d L =
      (∃ (a : ℤ) (step start : Fin d → ℤ) (len : Fin d → ℕ),
        (∀ i, 1 ≤ len i) ∧ L = mdimAP d a step start len) := rfl

/-- A finite integer set is a `0`-dimensional arithmetic progression if and only if it is a
singleton `{a}`. -/
theorem isMdimAP_zero_iff {L : Finset ℤ} : IsMdimAP 0 L ↔ ∃ a : ℤ, L = {a} := by
  constructor
  · rintro ⟨a, step, start, _, _, rfl⟩; exact ⟨a, mdimAP_zero a step start _⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i,
      (mdimAP_zero a Fin.elim0 Fin.elim0 Fin.elim0).symm⟩

/-- Every `d`-dimensional arithmetic progression is nonempty. -/
theorem IsMdimAP.nonempty {d : ℕ} {L : Finset ℤ} (hL : IsMdimAP d L) : L.Nonempty := by
  obtain ⟨a, step, start, len, hlen, rfl⟩ := hL
  exact ⟨a + ∑ i, start i * step i,
    mem_mdimAP.mpr ⟨start, fun i ↦ ⟨le_rfl, by have := hlen i; omega⟩, rfl⟩⟩

private lemma reflectAt_eq_min'_add_max' {c : ℤ} {L : Finset ℤ} (hL : L.Nonempty)
    (hrefl : Finset.reflectAt c L = L) : c = L.min' hL + L.max' hL := by
  let mn := L.min' hL; let mx := L.max' hL
  have h1 : c - mn ∈ L := by rw [← hrefl, Finset.mem_reflectAt]; simpa [mn] using min'_mem L hL
  have h2 : c - mx ∈ L := by rw [← hrefl, Finset.mem_reflectAt]; simpa [mx] using max'_mem L hL
  have := le_max' L _ h1; have := min'_le L _ h2; omega

private lemma mdimAP_reflect_coord {d : ℕ} (a : ℤ) (step start : Fin d → ℤ) (len : Fin d → ℕ)
    {w : ℤ} (hw : w ∈ mdimAP d a step start len) :
    (2 * a + ∑ i, (2 * start i + (len i : ℤ) - 1) * step i) - w ∈
      mdimAP d a step start len := by
  rw [mem_mdimAP] at hw ⊢; obtain ⟨x, hx, rfl⟩ := hw
  refine ⟨fun i ↦ 2 * start i + (len i : ℤ) - 1 - x i,
    fun i ↦ by have := hx i; dsimp only; omega, ?_⟩
  have hsum : (∑ i : Fin d, (2 * start i + (len i : ℤ) - 1 - x i) * step i) =
      (∑ i : Fin d, (2 * start i + (len i : ℤ) - 1) * step i) - ∑ i : Fin d, x i * step i := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  dsimp only; rw [hsum]; ring

/-- Every `d`-dimensional arithmetic progression is symmetric about `min(L) + max(L)`. -/
theorem IsMdimAP.reflectAt_min'_add_max' {d : ℕ} {L : Finset ℤ} (hL : IsMdimAP d L) :
    Finset.reflectAt (L.min' hL.nonempty + L.max' hL.nonempty) L = L := by
  have hne : L.Nonempty := hL.nonempty; obtain ⟨a, step, start, len, _, rfl⟩ := hL
  let c : ℤ := 2 * a + ∑ i, (2 * start i + (len i : ℤ) - 1) * step i
  have hrefl : Finset.reflectAt c (mdimAP d a step start len) = mdimAP d a step start len := by
    ext z; rw [Finset.mem_reflectAt]; constructor
    · intro hz; have h := mdimAP_reflect_coord a step start len hz
      rwa [(by ring : c - (c - z) = z)] at h
    · exact mdimAP_reflect_coord a step start len
  rwa [← reflectAt_eq_min'_add_max' hne hrefl]

private lemma sum_snoc_neg {d : ℕ} (x step : Fin d → ℤ) (y m : ℤ) :
    (∑ i : Fin (d + 1), (Fin.snoc x y : Fin (d + 1) → ℤ) i *
        (Fin.snoc (fun j ↦ -step j) m : Fin (d + 1) → ℤ) i) =
      (-∑ j : Fin d, x j * step j) + m * y := by
  rw [Fin.sum_univ_castSucc]
  have hcast : (∑ j : Fin d, (Fin.snoc x y : Fin (d + 1) → ℤ) j.castSucc *
      (Fin.snoc (fun i ↦ -step i) m : Fin (d + 1) → ℤ) j.castSucc) =
      -∑ j : Fin d, x j * step j := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by simp
  have hlast : (Fin.snoc x y : Fin (d + 1) → ℤ) (Fin.last d) *
      (Fin.snoc (fun i ↦ -step i) m : Fin (d + 1) → ℤ) (Fin.last d) = m * y := by
    simp [mul_comm]
  rw [hcast, hlast]

/-- If `L*` is a `d`-dimensional arithmetic progression and `k ≥ 1`, then
`(m - L*) + m * [1, k]` is a `(d + 1)`-dimensional arithmetic progression. -/
theorem isMdimAP_reflectAt_add_mul_Icc {d : ℕ} {Lstar : Finset ℤ}
    (hL : IsMdimAP d Lstar) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    IsMdimAP (d + 1) (Finset.reflectAt m Lstar + (Icc (1 : ℤ) k).image (m * ·)) := by
  obtain ⟨a, step, start, len, hlen, rfl⟩ := hL
  let step' : Fin (d + 1) → ℤ := Fin.snoc (fun i ↦ -step i) m
  let start' : Fin (d + 1) → ℤ := Fin.snoc start 1
  let len' : Fin (d + 1) → ℕ := Fin.snoc len k
  refine ⟨m - a, step', start', len', fun j ↦ ?_, ?_⟩
  · induction j using Fin.lastCases with
    | last => simpa [len'] using hk
    | cast i => simpa [len'] using hlen i
  · ext z; rw [mem_add, mem_mdimAP]; constructor
    · rintro ⟨u, hu, v, hv, rfl⟩
      rw [Finset.mem_reflectAt, mem_mdimAP] at hu; rw [mem_image] at hv
      obtain ⟨x, hx, hux⟩ := hu; obtain ⟨y, hy, rfl⟩ := hv; rw [mem_Icc] at hy
      refine ⟨Fin.snoc x y, fun j ↦ ?_, by rw [sum_snoc_neg]; omega⟩
      induction j using Fin.lastCases with
      | last => simpa [start', len'] using hy
      | cast i => simpa [start', len'] using hx i
    · rintro ⟨x', hx', rfl⟩
      let x : Fin d → ℤ := fun i ↦ x' i.castSucc; let y : ℤ := x' (Fin.last d)
      have hx'_eq : x' = Fin.snoc x y := by
        ext i; induction i using Fin.lastCases with | last => simp [y] | cast j => simp [x]
      refine ⟨m - (a + ∑ i, x i * step i), ?_, m * y, ?_, ?_⟩
      · rw [Finset.mem_reflectAt, mem_mdimAP]
        exact ⟨x, fun i ↦ by simpa [x, start', len'] using hx' i.castSucc, by omega⟩
      · exact mem_image.mpr
          ⟨y, mem_Icc.mpr (by simpa [y, start', len'] using hx' (Fin.last d)), rfl⟩
      · rw [hx'_eq, sum_snoc_neg]; ring

/-! ### Nathanson's MSTD Extension Theorem and Source Erratum -/

/-- No subset `B ⊆ [0, m - 1]` with `m ≥ 4` can satisfy `B - B = [-m + 1, m + 1]`, since
every difference in `B - B` is at most `m - 1`. -/
theorem thm_2_3_literal_false :
    ∀ {m : ℕ}, 4 ≤ m → ∀ {B : Finset ℤ}, B ⊆ Icc (0 : ℤ) ((m : ℤ) - 1) →
      B - B ≠ Icc (-(m : ℤ) + 1) ((m : ℤ) + 1) := by
  intro m hm B hB heq
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp (by rw [heq, mem_Icc]; omega : (m : ℤ) + 1 ∈ B - B)
  have := mem_Icc.mp (hB hx); have := mem_Icc.mp (hB hy); omega

/-- Concrete counterexample `m = 5`, `B = {0, 1, 3, 4}` witnessing the failure of the literal
difference-set condition `B - B = [-m + 1, m + 1]`. -/
theorem thm_2_3_literal_counterexample :
    let B : Finset ℤ := {0, 1, 3, 4}
    B ⊆ Icc (0 : ℤ) ((5 : ℕ) - 1) ∧ B + B = Icc 0 (2 * ((5 : ℕ) : ℤ) - 2) ∧
      B - B ≠ Icc (-((5 : ℕ) : ℤ) + 1) (((5 : ℕ) : ℤ) + 1) :=
  ⟨by decide, by decide, thm_2_3_literal_false (by decide : 4 ≤ 5) (by decide)⟩

private lemma nathanson_B_endpoints {m : ℕ} (hm : 4 ≤ m) {B : Finset ℤ}
    (hB_sub : B ⊆ Icc (0 : ℤ) ((m : ℤ) - 1)) (hB_add : B + B = Icc 0 (2 * (m : ℤ) - 2)) :
    (0 : ℤ) ∈ B ∧ (m : ℤ) - 1 ∈ B := by
  obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ :=
    mem_add.mp (by rw [hB_add, mem_Icc]; omega : (0 : ℤ) ∈ B + B)
  obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂⟩ :=
    mem_add.mp (by rw [hB_add, mem_Icc]; omega : 2 * (m : ℤ) - 2 ∈ B + B)
  have := mem_Icc.mp (hB_sub hx₁); have := mem_Icc.mp (hB_sub hy₁)
  have := mem_Icc.mp (hB_sub hx₂); have := mem_Icc.mp (hB_sub hy₂)
  exact ⟨(by omega : x₁ = 0) ▸ hx₁, (by omega : x₂ = (m : ℤ) - 1) ▸ hx₂⟩

private lemma mem_L_repr {m : ℤ} {k : ℕ} {Lstar : Finset ℤ} {z : ℤ} :
    z ∈ Finset.reflectAt m Lstar + (Icc (1 : ℤ) k).image (m * ·) ↔
      ∃ y ∈ Lstar, ∃ j : ℤ, 1 ≤ j ∧ j ≤ k ∧ z = (m - y) + m * j := by
  rw [mem_add]; constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [Finset.mem_reflectAt] at hu; rw [mem_image] at hv
    obtain ⟨j, hj, rfl⟩ := hv; rw [mem_Icc] at hj; exact ⟨m - u, hu, j, hj.1, hj.2, by omega⟩
  · rintro ⟨y, hy, j, hj1, hjk, rfl⟩
    exact ⟨m - y, Finset.mem_reflectAt.mpr (by simpa using hy),
      m * j, mem_image.mpr ⟨j, mem_Icc.mpr ⟨hj1, hjk⟩, rfl⟩, rfl⟩

/-- Repaired Nathanson MSTD extension theorem: replacing `[-m + 1, m + 1]` by
`[-(m - 1), m - 1]`, `L` is a `d`-dimensional arithmetic progression symmetric about `a*`,
and `A = B ∪ L ∪ (a* - B) ∪ {m}` is MSTD. -/
theorem nathanson_mstd_extension
    {m : ℕ} (hm : 4 ≤ m)
    {B : Finset ℤ} (hB_sub : B ⊆ Icc (0 : ℤ) ((m : ℤ) - 1))
    (hB_add : B + B = Icc 0 (2 * (m : ℤ) - 2))
    (hB_sub_eq : B - B = Icc (-((m : ℤ) - 1)) ((m : ℤ) - 1))
    {d : ℕ} (hd : 1 ≤ d) {Lstar : Finset ℤ} (hLstar_ap : IsMdimAP (d - 1) Lstar)
    (hLstar_sub : Lstar ⊆ (Icc (0 : ℤ) ((m : ℤ) - 1)) \ B)
    (hLstar_min : Lstar.min' hLstar_ap.nonempty - 1 ∈ B)
    (hm_not : (m : ℤ) ∉ Lstar + Lstar)
    {k : ℕ} (hk : 2 ≤ k) :
    let L := Finset.reflectAt (m : ℤ) Lstar + (Icc (1 : ℤ) k).image ((m : ℤ) * ·)
    let aStar :=
      (k + 3 : ℤ) * m - Lstar.min' hLstar_ap.nonempty - Lstar.max' hLstar_ap.nonempty
    let AStar := B ∪ L ∪ Finset.reflectAt aStar B
    let A := insert (m : ℤ) AStar
    IsMdimAP d L ∧ (∀ hL : L.Nonempty, L.min' hL + L.max' hL = aStar) ∧ IsMSTD A := by
  intro L aStar AStar A
  have hLstar_not_m : ∀ w₁ ∈ Lstar, ∀ w₂ ∈ Lstar, w₁ + w₂ ≠ (m : ℤ) :=
    fun w₁ hw₁ w₂ hw₂ h ↦ hm_not (mem_add.mpr ⟨w₁, hw₁, w₂, hw₂, h⟩)
  have hL_ap : IsMdimAP d L :=
    (Nat.sub_add_cancel hd) ▸ isMdimAP_reflectAt_add_mul_Icc hLstar_ap m (by omega)
  have hLstar_ne : Lstar.Nonempty := hLstar_ap.nonempty
  let u : ℤ := Lstar.min' hLstar_ne; let v : ℤ := Lstar.max' hLstar_ne
  have hu_mem : u ∈ Lstar := min'_mem Lstar hLstar_ne
  have hv_mem : v ∈ Lstar := max'_mem Lstar hLstar_ne
  have hL_min_max : ∀ hL : L.Nonempty, L.min' hL + L.max' hL = aStar := fun hL ↦ by
    have hmin_mem : 2 * (m : ℤ) - v ∈ L := mem_L_repr.mpr ⟨v, hv_mem, 1, le_rfl, by omega, by ring⟩
    have hmax_mem : ((k : ℤ) + 1) * m - u ∈ L :=
      mem_L_repr.mpr ⟨u, hu_mem, k, by omega, le_rfl, by ring⟩
    have hlo : ∀ z ∈ L, 2 * (m : ℤ) - v ≤ z := by
      intro z hz; obtain ⟨y, hy, j, hj1, _, rfl⟩ := mem_L_repr.mp hz
      have := le_max' Lstar y hy; have hmj : (m : ℤ) * 1 ≤ (m : ℤ) * j := by nlinarith
      omega
    have hhi : ∀ z ∈ L, z ≤ ((k : ℤ) + 1) * m - u := by
      intro z hz; obtain ⟨y, hy, j, _, hjk, rfl⟩ := mem_L_repr.mp hz
      have := min'_le Lstar y hy; have hmj : (m : ℤ) * j ≤ (k : ℤ) * m := by nlinarith
      have hkm : ((k : ℤ) + 1) * m = (k : ℤ) * m + m := by ring
      omega
    rw [le_antisymm (min'_le L _ hmin_mem) (le_min' L hL _ hlo),
      le_antisymm (max'_le L hL _ hhi) (le_max' L _ hmax_mem)]
    change (2 * (m : ℤ) - v) + (((k : ℤ) + 1) * m - u) = (k + 3 : ℤ) * m - u - v; ring
  refine ⟨hL_ap, hL_min_max, ?_⟩
  obtain ⟨hB0, hBm1⟩ := nathanson_B_endpoints hm hB_sub hB_add
  have hu_sdiff := mem_sdiff.mp (hLstar_sub hu_mem)
  have hv_sdiff := mem_sdiff.mp (hLstar_sub hv_mem)
  have hu_icc := mem_Icc.mp hu_sdiff.1; have hv_icc := mem_Icc.mp hv_sdiff.1
  have hu1 : 1 ≤ u := by have : u ≠ 0 := fun h ↦ hu_sdiff.2 (h ▸ hB0); omega
  have hvm2 : v ≤ (m : ℤ) - 2 := by
    have : v ≠ (m : ℤ) - 1 := fun h ↦ hv_sdiff.2 (h ▸ hBm1); omega
  have hrefl_L : Finset.reflectAt aStar L = L := by
    have h := hL_ap.reflectAt_min'_add_max'; rwa [hL_min_max hL_ap.nonempty] at h
  have hrefl_AStar : Finset.reflectAt aStar AStar = AStar := by
    ext z; simp only [AStar, Finset.mem_reflectAt, mem_union]
    have hLz : aStar - z ∈ L ↔ z ∈ L := by
      have h := Finset.ext_iff.mp hrefl_L z; rwa [Finset.mem_reflectAt] at h
    rw [hLz, sub_sub_cancel]; tauto
  have hAStar_symm : #(AStar + AStar) = #(AStar - AStar) :=
    card_add_eq_card_sub_of_reflectAt hrefl_AStar
  have hB_sub_lift : ∀ {d : ℤ}, d ∈ B - B → d ∈ AStar - AStar := fun hd ↦ by
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sub.mp hd
    exact mem_sub.mpr ⟨p, mem_union_left _ (mem_union_left _ hp),
      q, mem_union_left _ (mem_union_left _ hq), rfl⟩
  have h_sub_m : ∀ x ∈ AStar, x - (m : ℤ) ∈ AStar - AStar := fun x hx ↦ by
    rcases mem_union3.mp hx with hxB | hxL | hxR
    · have := mem_Icc.mp (hB_sub hxB); by_cases hx0 : x = 0
      · subst hx0
        exact mem_sub.mpr ⟨2 * (m : ℤ) - u, mem_union_left _ (mem_union_right _
            (mem_L_repr.mpr ⟨u, hu_mem, 1, le_rfl, by omega, by ring⟩)),
          3 * (m : ℤ) - u, mem_union_left _ (mem_union_right _
            (mem_L_repr.mpr ⟨u, hu_mem, 2, by omega, by omega, by ring⟩)), by ring⟩
      · exact hB_sub_lift (by rw [hB_sub_eq, mem_Icc]; omega)
    · obtain ⟨y, hy, j, hj1, hjk, rfl⟩ := mem_L_repr.mp hxL
      have := mem_Icc.mp (mem_sdiff.mp (hLstar_sub hy)).1
      have := min'_le Lstar y hy; by_cases hj : j = 1
      · subst hj; have h1 : ((m : ℤ) - y) + (m : ℤ) * 1 - (m : ℤ) = (m : ℤ) - y := by ring
        have hy_ne : (m : ℤ) - y ≠ y := fun h ↦ hLstar_not_m y hy y hy (by omega)
        exact hB_sub_lift (by
          rw [h1, hB_sub_eq]
          exact erase_subset _ _ (mem_erase.mpr ⟨hy_ne, mem_Icc.mpr ⟨by omega, by omega⟩⟩))
      · exact mem_sub.mpr ⟨((m : ℤ) - y) + (m : ℤ) * (j - 1),
          mem_union_left _ (mem_union_right _
            (mem_L_repr.mpr ⟨y, hy, j - 1, by omega, by omega, rfl⟩)),
          0, mem_union_left _ (mem_union_left _ hB0), by ring⟩
    · rw [Finset.mem_reflectAt] at hxR; have := mem_Icc.mp (hB_sub hxR)
      by_cases hxm1 : aStar - x = (m : ℤ) - 1
      · exact mem_sub.mpr ⟨aStar - (u - 1),
          mem_union_right _ (Finset.mem_reflectAt.mpr (by simpa using hLstar_min)),
          2 * (m : ℤ) - u, mem_union_left _ (mem_union_right _
            (mem_L_repr.mpr ⟨u, hu_mem, 1, le_rfl, by omega, by ring⟩)), by omega⟩
      · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
          mem_add.mp (by rw [hB_add, mem_Icc]; omega : (aStar - x) + (m : ℤ) ∈ B + B)
        exact mem_sub.mpr ⟨aStar - b₁,
          mem_union_right _ (Finset.mem_reflectAt.mpr (by simpa using hb₁)),
          b₂, mem_union_left _ (mem_union_left _ hb₂), by omega⟩
  have hA_sub : A - A = AStar - AStar := by
    ext d; constructor
    · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      rcases mem_insert.mp hx with rfl | hxA <;> rcases mem_insert.mp hy with rfl | hyA
      · exact hB_sub_lift (by rw [hB_sub_eq, mem_Icc]; omega)
      · obtain ⟨p, hp, q, hq, hpq⟩ := mem_sub.mp (h_sub_m y hyA)
        exact mem_sub.mpr ⟨q, hq, p, hp, by omega⟩
      · exact h_sub_m x hxA
      · exact mem_sub.mpr ⟨x, hxA, y, hyA, rfl⟩
    · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      exact mem_sub.mpr ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, rfl⟩
  have hAStar_el_bounds :
      (∀ z ∈ B, 0 ≤ z ∧ z ≤ (m : ℤ) - 1) ∧ (∀ z ∈ L, (m : ℤ) + 2 ≤ z) ∧
      (∀ z ∈ Finset.reflectAt aStar B, 2 * (m : ℤ) + 5 ≤ z) := by
    refine ⟨fun z hz ↦ mem_Icc.mp (hB_sub hz), ?_, ?_⟩
    · intro z hz; obtain ⟨y, hy, j, hj1, _, rfl⟩ := mem_L_repr.mp hz
      have := le_max' Lstar y hy; have hmj : (m : ℤ) * 1 ≤ (m : ℤ) * j := by nlinarith
      omega
    · intro z hz; rw [Finset.mem_reflectAt] at hz; have := mem_Icc.mp (hB_sub hz)
      have := min'_le Lstar v hv_mem; have hk_mul : (2 : ℤ) * m ≤ (k : ℤ) * m := by nlinarith
      have hz_ge : aStar - ((m : ℤ) - 1) ≤ z := by omega
      have ha_eq : aStar = (k : ℤ) * m + 3 * m - u - v := by
        change (k + 3 : ℤ) * m - u - v = _; ring
      change 2 * (m : ℤ) + 5 ≤ z; rw [ha_eq] at hz_ge; omega
  have h2m_not : 2 * (m : ℤ) ∉ AStar + AStar := fun hmem ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hmem
    have hBL_not : ∀ b ∈ B, ∀ l ∈ L, b + l ≠ 2 * (m : ℤ) := fun b hb l hl hbl ↦ by
      have := mem_Icc.mp (hB_sub hb); obtain ⟨w, hw, j, hj1, _, rfl⟩ := mem_L_repr.mp hl
      have hw_sdiff := mem_sdiff.mp (hLstar_sub hw); have := mem_Icc.mp hw_sdiff.1
      by_cases hj : j = 1
      · subst hj; exact hw_sdiff.2 ((by omega : b = w) ▸ hb)
      · have hj2 : 2 ≤ j := by omega
        have hmj : (2 : ℤ) * m ≤ (m : ℤ) * j := by nlinarith
        omega
    have hAStar_nn : ∀ z ∈ AStar, 0 ≤ z := fun z hz ↦ by
      rcases mem_union3.mp hz with hzB | hzL | hzR
      · exact (hAStar_el_bounds.1 z hzB).1
      · have := hAStar_el_bounds.2.1 z hzL; omega
      · have := hAStar_el_bounds.2.2 z hzR; omega
    rcases mem_union3.mp hx with hxB | hxL | hxR <;>
      rcases mem_union3.mp hy with hyB | hyL | hyR
    · have := hAStar_el_bounds.1 x hxB; have := hAStar_el_bounds.1 y hyB; omega
    · exact hBL_not x hxB y hyL hxy
    · have := hAStar_nn x hx; have := hAStar_el_bounds.2.2 y hyR; omega
    · exact hBL_not y hyB x hxL (by omega)
    · have := hAStar_el_bounds.2.1 x hxL; have := hAStar_el_bounds.2.1 y hyL; omega
    · have := hAStar_nn x hx; have := hAStar_el_bounds.2.2 y hyR; omega
    · have := hAStar_el_bounds.2.2 x hxR; have := hAStar_nn y hy; omega
    · have := hAStar_el_bounds.2.2 x hxR; have := hAStar_nn y hy; omega
    · have := hAStar_el_bounds.2.2 x hxR; have := hAStar_el_bounds.2.2 y hyR; omega
  have hadd_ssub : AStar + AStar ⊂ A + A := by
    rw [ssubset_iff_of_subset (fun z hz ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      exact add_mem_add (mem_insert_of_mem hx) (mem_insert_of_mem hy))]
    refine ⟨2 * (m : ℤ), ?_, h2m_not⟩
    simpa [two_mul] using add_mem_add (mem_insert_self (m : ℤ) AStar) (mem_insert_self _ _)
  rw [isMSTD_iff, hA_sub, ← hAStar_symm]; exact card_lt_card hadd_ssub

private lemma nathanson_singleton_mstd {m r k : ℕ}
    (hm : 4 ≤ m) (hr1 : 2 ≤ r) (hr2 : r ≤ m - 3) (hk : 2 ≤ k) (hm2r : (m : ℤ) ≠ 2 * (r : ℤ)) :
    let B : Finset ℤ := (Icc (0 : ℤ) ((m : ℤ) - 1)).erase (r : ℤ)
    let Lstar : Finset ℤ := {(r : ℤ)}
    let L := Finset.reflectAt (m : ℤ) Lstar + (Icc (1 : ℤ) k).image ((m : ℤ) * ·)
    let aStar : ℤ := ((k : ℤ) + 3) * m - 2 * (r : ℤ)
    let A := insert (m : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)
    IsMdimAP 1 L ∧ (∀ hL : L.Nonempty, L.min' hL + L.max' hL = aStar) ∧ IsMSTD A := by
  intro B Lstar L aStar A
  have hr_ub : (r : ℤ) ≤ (m : ℤ) - 3 := by omega
  have hB := nathanson_punctured_interval_sum_sub hm hr1 hr2
  have hLstar : IsMdimAP (1 - 1) Lstar := isMdimAP_zero_iff.mpr ⟨(r : ℤ), rfl⟩
  have hLstar_sub : Lstar ⊆ (Icc (0 : ℤ) ((m : ℤ) - 1)) \ B := fun x hx ↦ by
    rw [mem_singleton.mp hx, mem_sdiff, mem_Icc, mem_punctured_Icc_iff]; omega
  have hmin_eq : Lstar.min' hLstar.nonempty = (r : ℤ) := min'_singleton (r : ℤ)
  have hmax_eq : Lstar.max' hLstar.nonempty = (r : ℤ) := max'_singleton (r : ℤ)
  have hmin_mem : Lstar.min' hLstar.nonempty - 1 ∈ B := by
    rw [hmin_eq, mem_punctured_Icc_iff]; omega
  have hm_not : (m : ℤ) ∉ Lstar + Lstar := fun hmem ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_add.mp hmem
    rw [mem_singleton.mp hx, mem_singleton.mp hy] at hxy; omega
  have hmain := nathanson_mstd_extension hm
    (fun x hx ↦ mem_Icc.mpr ⟨(mem_punctured_Icc_iff.mp hx).1, (mem_punctured_Icc_iff.mp hx).2.1⟩)
    hB.1 hB.2 (d := 1) le_rfl hLstar hLstar_sub hmin_mem hm_not hk
  have ha_eq :
      (k + 3 : ℤ) * m - Lstar.min' hLstar.nonempty - Lstar.max' hLstar.nonempty = aStar := by
    rw [hmin_eq, hmax_eq]
    change (k + 3 : ℤ) * m - (r : ℤ) - (r : ℤ) = ((k : ℤ) + 3) * m - 2 * (r : ℤ); ring
  simpa only [ha_eq] using hmain

/-- Minimal witness `m = 5` for Nathanson's MSTD extension theorem (`B = {0, 1, 3, 4}`,
`L* = {2}`, `k = 2`, `a* = 21`). -/
theorem nathanson_mstd_extension_min_witness :
    let B : Finset ℤ := (Icc (0 : ℤ) ((5 : ℕ) - 1)).erase (2 : ℕ)
    let Lstar : Finset ℤ := {(2 : ℤ)}
    let L := Finset.reflectAt (5 : ℤ) Lstar + (Icc (1 : ℤ) (2 : ℕ)).image ((5 : ℤ) * ·)
    let aStar : ℤ := 21
    let A := insert (5 : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)
    IsMdimAP 1 L ∧ (∀ hL : L.Nonempty, L.min' hL + L.max' hL = aStar) ∧ IsMSTD A := by
  simpa using nathanson_singleton_mstd (m := 5) (r := 2) (k := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Conway's Method 1 set `A₃` (`m = 19`, `k = 2`, `r = 16`, `a* = 63`) is MSTD. -/
theorem conway_method1_A3_isMSTD :
    let B : Finset ℤ := (Icc (0 : ℤ) ((19 : ℕ) - 1)).erase (16 : ℕ)
    let Lstar : Finset ℤ := {(16 : ℤ)}
    let L := Finset.reflectAt (19 : ℤ) Lstar + (Icc (1 : ℤ) (2 : ℕ)).image ((19 : ℤ) * ·)
    let aStar : ℤ := 63
    let A := insert (19 : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)
    IsMdimAP 1 L ∧ (∀ hL : L.Nonempty, L.min' hL + L.max' hL = aStar) ∧ IsMSTD A := by
  simpa using nathanson_singleton_mstd (m := 19) (r := 16) (k := 2)
    (by omega) (by omega) (by omega) (by omega) (by omega)

/-! ### Interval-Plus-Singleton MDTS Construction -/

/-- Exact sumset and difference-set formulas for `A = [0, m] ∪ {p}` when `(m : ℤ) + 1 < p`. -/
theorem mdts_interval_add_sub_eq {m p : ℕ} (hmp : (m : ℤ) + 1 < p) :
    let A : Finset ℤ := insert (p : ℤ) (Icc (0 : ℤ) m)
    A + A = Icc 0 (2 * (m : ℤ)) ∪ Icc (p : ℤ) ((m : ℤ) + p) ∪ {2 * (p : ℤ)} ∧
    A - A = Icc (-(m : ℤ)) (m : ℤ) ∪ Icc (-(p : ℤ)) ((m : ℤ) - p) ∪ Icc ((p : ℤ) - m) (p : ℤ) := by
  intro A; constructor
  · ext z; simp only [A, mem_add, mem_insert, mem_Icc, mem_union, mem_singleton]; constructor
    · rintro ⟨x, rfl | hx, y, rfl | hy, rfl⟩ <;> omega
    · rintro ((⟨hz0, hz2m⟩ | ⟨hzp, hzmp⟩) | rfl)
      · by_cases hzm : z ≤ (m : ℤ)
        · exact ⟨z, Or.inr ⟨hz0, hzm⟩, 0, Or.inr ⟨le_rfl, by omega⟩, by omega⟩
        · exact ⟨m, Or.inr ⟨by omega, le_rfl⟩, z - m, Or.inr ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨p, Or.inl rfl, z - p, Or.inr ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨p, Or.inl rfl, p, Or.inl rfl, by ring⟩
  · ext d; simp only [A, mem_sub, mem_insert, mem_Icc, mem_union]; constructor
    · rintro ⟨x, rfl | hx, y, rfl | hy, rfl⟩ <;> omega
    · rintro ((⟨hdm, hdm'⟩ | ⟨hdp, hdmp⟩) | ⟨hdpm, hdp⟩)
      · by_cases hd0 : 0 ≤ d
        · exact ⟨d, Or.inr ⟨hd0, hdm'⟩, 0, Or.inr ⟨le_rfl, by omega⟩, by omega⟩
        · exact ⟨0, Or.inr ⟨le_rfl, by omega⟩, -d, Or.inr ⟨by omega, by omega⟩, by omega⟩
      · exact ⟨d + p, Or.inr ⟨by omega, by omega⟩, p, Or.inl rfl, by omega⟩
      · exact ⟨p, Or.inl rfl, p - d, Or.inr ⟨by omega, by omega⟩, by omega⟩

private lemma card_union_disjoint_three {S₁ S₂ S₃ : Finset ℤ}
    (h12 : Disjoint S₁ S₂) (h13 : Disjoint S₁ S₃) (h23 : Disjoint S₂ S₃) :
    #(S₁ ∪ S₂ ∪ S₃) = #S₁ + #S₂ + #S₃ := by
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨h13, h23⟩), card_union_of_disjoint h12]

private lemma mdts_interval_cards_le {m p : ℕ} (hmp : (m : ℤ) + 1 < p) (hp2m : (p : ℤ) ≤ 2 * m) :
    let A : Finset ℤ := insert (p : ℤ) (Icc (0 : ℤ) m)
    #(A + A) = m + p + 2 ∧ #(A - A) = 2 * p + 1 := by
  intro A; obtain ⟨hadd, hsub⟩ := mdts_interval_add_sub_eq hmp
  have h1 : Icc 0 (2 * (m : ℤ)) ∪ Icc (p : ℤ) ((m : ℤ) + p) = Icc 0 ((m : ℤ) + p) := by
    ext z; simp only [mem_union, mem_Icc]; omega
  have h2 : Icc (-(m : ℤ)) (m : ℤ) ∪ Icc (-(p : ℤ)) ((m : ℤ) - p) ∪ Icc ((p : ℤ) - m) (p : ℤ) =
      Icc (-(p : ℤ)) (p : ℤ) := by ext z; simp only [mem_union, mem_Icc]; omega
  have hdisj : Disjoint (Icc 0 ((m : ℤ) + p)) ({2 * (p : ℤ)} : Finset ℤ) :=
    disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1; rw [mem_singleton] at h2; omega
  have hc1 : (#(A + A) : ℤ) = (m : ℤ) + p + 2 := by
    rw [hadd, h1, card_union_of_disjoint hdisj]; push_cast
    rw [Int.card_Icc_of_le _ _ (by omega), card_singleton]; ring
  have hc2 : (#(A - A) : ℤ) = 2 * (p : ℤ) + 1 := by
    rw [hsub, h2, Int.card_Icc_of_le _ _ (by omega)]; ring
  omega

/-- Exact cardinality imbalance `#(A - A) - #(A + A)` for `A = [0, m] ∪ {p}` when
`(m : ℤ) + 1 < p`. -/
theorem mdts_interval_card_diff {m p : ℕ} (hmp : (m : ℤ) + 1 < p) :
    let A : Finset ℤ := insert (p : ℤ) (Icc (0 : ℤ) m)
    (#(A - A) : ℤ) - (#(A + A) : ℤ) =
      if 2 * (m : ℤ) < p then (m : ℤ) else (p : ℤ) - (m : ℤ) - 1 := by
  intro A; split_ifs with h2m
  · obtain ⟨hadd, hsub⟩ := mdts_interval_add_sub_eq hmp; rw [hadd, hsub]
    have ha : (#(Icc 0 (2 * (m : ℤ)) ∪ Icc (p : ℤ) ((m : ℤ) + p) ∪ {2 * (p : ℤ)}) : ℤ) =
        3 * (m : ℤ) + 3 := by
      rw [card_union_disjoint_three
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1; rw [mem_singleton] at h2; omega)
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1; rw [mem_singleton] at h2; omega)]
      push_cast; rw [Int.card_Icc_of_le _ _ (by omega), Int.card_Icc_of_le _ _ (by omega),
        card_singleton]; ring
    have hs : (#(Icc (-(m : ℤ)) (m : ℤ) ∪ Icc (-(p : ℤ)) ((m : ℤ) - p) ∪
        Icc ((p : ℤ) - m) (p : ℤ)) : ℤ) = 4 * (m : ℤ) + 3 := by
      rw [card_union_disjoint_three
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)
        (disjoint_left.mpr fun z h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)]
      push_cast; rw [Int.card_Icc_of_le _ _ (by omega), Int.card_Icc_of_le _ _ (by omega),
        Int.card_Icc_of_le _ _ (by omega)]; ring
    omega
  · obtain ⟨hc1, hc2⟩ := mdts_interval_cards_le hmp (by omega)
    change (#(A + A)) = m + p + 2 at hc1; change (#(A - A)) = 2 * p + 1 at hc2; omega

/-- For `m ≥ 1` and `p > m + 1`, the set `A = [0, m] ∪ {p}` is MDTS with cardinality
imbalance `if 2m < p then m else p - m - 1`. -/
theorem mdts_interval_union_singleton {m p : ℕ} (hm : 1 ≤ m) (hmp : m + 1 < p) :
    let A : Finset ℤ := insert (p : ℤ) (Icc (0 : ℤ) m)
    IsMDTS A ∧
      (#(A - A) : ℤ) - (#(A + A) : ℤ) =
        if 2 * (m : ℤ) < p then (m : ℤ) else (p : ℤ) - (m : ℤ) - 1 := by
  intro A; have hdiff := mdts_interval_card_diff (by omega : (m : ℤ) + 1 < p)
  refine ⟨?_, hdiff⟩
  change (#(A - A) : ℤ) - (#(A + A) : ℤ) =
    if 2 * (m : ℤ) < p then (m : ℤ) else (p : ℤ) - (m : ℤ) - 1 at hdiff
  rw [isMDTS_iff]; split_ifs at hdiff with h2m <;> omega

/-! ### Method 1 Alternating MSTD/MDTS Sequence and Conway Table -/

/-- One step pair `(A₂, A₃)` of Method 1 from an MSTD set `A` of nonnegative integers, producing
an MDTS superset `A₂ = [0, max(A)] ∪ {p}` and an MSTD superset `A₃` via Nathanson's extension
with parameter `k`. -/
@[irreducible]
def method1StepPair (A : Finset ℤ) (k : ℕ) : Finset ℤ × Finset ℤ :=
  let m : ℕ := if hA : A.Nonempty then (A.max' hA).toNat else 0
  let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
  let n : ℕ := p + 2; let r : ℕ := n - 3
  let L : Finset ℤ :=
    Finset.reflectAt (n : ℤ) {(r : ℤ)} + (Icc (1 : ℤ) k).image ((n : ℤ) * ·)
  let aStar : ℤ := ((k : ℤ) + 3) * n - 2 * (r : ℤ)
  let B : Finset ℤ := (Icc (0 : ℤ) ((n : ℤ) - 1)).erase (r : ℤ)
  (insert (p : ℤ) (Icc (0 : ℤ) m), insert (n : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B))

/-- Definitional equality unfolding `method1StepPair`. -/
theorem method1StepPair_def (A : Finset ℤ) (k : ℕ) :
    method1StepPair A k =
      let m : ℕ := if hA : A.Nonempty then (A.max' hA).toNat else 0
      let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
      let n : ℕ := p + 2; let r : ℕ := n - 3
      let L : Finset ℤ :=
        Finset.reflectAt (n : ℤ) {(r : ℤ)} + (Icc (1 : ℤ) k).image ((n : ℤ) * ·)
      let aStar : ℤ := ((k : ℤ) + 3) * n - 2 * (r : ℤ)
      let B : Finset ℤ := (Icc (0 : ℤ) ((n : ℤ) - 1)).erase (r : ℤ)
      (insert (p : ℤ) (Icc (0 : ℤ) m), insert (n : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)) := by
  unfold method1StepPair; rfl

private lemma mstd_nonneg_max_pos {A : Finset ℤ} (hA_mstd : IsMSTD A) (hA_nn : ∀ x ∈ A, 0 ≤ x) :
    ∃ hA : A.Nonempty, 1 ≤ (A.max' hA).toNat := by
  have hA_ne : A.Nonempty := isMSTD_nonempty hA_mstd
  refine ⟨hA_ne, ?_⟩; by_contra hm0; have hmax_le : A.max' hA_ne ≤ 0 := by omega
  have hA_eq : A = {0} := by
    ext x; rw [mem_singleton]
    exact ⟨fun hx ↦ by have := hA_nn x hx; have := le_max' A x hx; omega,
      fun h ↦ h ▸ (by have := hA_nn _ (max'_mem A hA_ne); omega : A.max' hA_ne = 0) ▸
        max'_mem A hA_ne⟩
  rw [hA_eq, isMSTD_iff] at hA_mstd; simp at hA_mstd

private lemma method1StepPair_core {n r k : ℕ} (hn : 5 ≤ n) (hr : r = n - 3) (hk : 2 ≤ k)
    (hn2r : (n : ℤ) ≠ 2 * (r : ℤ)) :
    let L : Finset ℤ :=
      Finset.reflectAt (n : ℤ) {(r : ℤ)} + (Icc (1 : ℤ) k).image ((n : ℤ) * ·)
    let aStar : ℤ := ((k : ℤ) + 3) * n - 2 * (r : ℤ)
    let B : Finset ℤ := (Icc (0 : ℤ) ((n : ℤ) - 1)).erase (r : ℤ)
    let A₃ : Finset ℤ := insert (n : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)
    IsMSTD A₃ ∧ A₃.Nonempty ∧ (∀ x ∈ A₃, 0 ≤ x) ∧
      intDiam A₃ = ((k : ℤ) + 1) * n + 6 ∧ #A₃ = 2 * n + k - 1 ∧
      (∀ h3 : A₃.Nonempty, (A₃.max' h3).toNat = (k + 1) * n + 6) := by
  intro L aStar B A₃
  have hr_b : 2 ≤ r ∧ r ≤ n - 3 := by omega
  have hr_z : (r : ℤ) = (n : ℤ) - 3 := by omega
  have haStar_eq : aStar = ((k : ℤ) + 1) * n + 6 := by
    change ((k : ℤ) + 3) * n - 2 * (r : ℤ) = _; rw [hr_z]; ring
  have ha_kn : aStar = (k : ℤ) * n + n + 6 := by rw [haStar_eq]; ring
  have hL_eq : L = (Icc (1 : ℤ) k).image (fun j ↦ 3 + (n : ℤ) * j) := by
    ext z; rw [mem_L_repr, mem_image]; simp only [mem_singleton, mem_Icc]; constructor
    · rintro ⟨y, rfl, j, hj1, hjk, rfl⟩; exact ⟨j, ⟨hj1, hjk⟩, by omega⟩
    · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩; exact ⟨(r : ℤ), rfl, j, hj1, hjk, by omega⟩
  have hB_b : ∀ x ∈ B, 0 ≤ x ∧ x ≤ (n : ℤ) - 1 := fun x hx ↦
    ⟨(mem_punctured_Icc_iff.mp hx).1, (mem_punctured_Icc_iff.mp hx).2.1⟩
  have hL_b : ∀ x ∈ L, (n : ℤ) + 3 ≤ x ∧ x ≤ (k : ℤ) * n + 3 := fun x hx ↦ by
    rw [hL_eq, mem_image] at hx; obtain ⟨j, hj, rfl⟩ := hx; rw [mem_Icc] at hj
    have h1 : (n : ℤ) ≤ (n : ℤ) * j := by nlinarith
    have h2 : (n : ℤ) * j ≤ (k : ℤ) * n := by nlinarith
    omega
  have hR_b : ∀ x ∈ Finset.reflectAt aStar B,
      (k : ℤ) * n + 7 ≤ x ∧ x ≤ (k : ℤ) * n + n + 6 := fun x hx ↦ by
    rw [Finset.mem_reflectAt] at hx; have := hB_b _ hx; rw [ha_kn] at this; omega
  have hA₃_b : ∀ x ∈ A₃, 0 ≤ x ∧ x ≤ (k : ℤ) * n + n + 6 := fun x hx ↦ by
    have hkn : (2 : ℤ) * n ≤ (k : ℤ) * n := by nlinarith
    rcases mem_insert.mp hx with rfl | hx
    · omega
    · rcases mem_union3.mp hx with hx | hx | hx
      · have := hB_b x hx; omega
      · have := hL_b x hx; omega
      · have := hR_b x hx; omega
  have h0_B : (0 : ℤ) ∈ B := mem_punctured_Icc_iff.mpr ⟨le_rfl, by omega, by rw [hr_z]; omega⟩
  have h0_A₃ : (0 : ℤ) ∈ A₃ := mem_insert_of_mem (mem_union_left _ (mem_union_left _ h0_B))
  have ha_A₃ : aStar ∈ A₃ := mem_insert_of_mem (mem_union_right _
    (Finset.mem_reflectAt.mpr (by simpa using h0_B)))
  have hdiam : intDiam A₃ = ((k : ℤ) + 1) * n + 6 := by
    rw [intDiam_eq_of_bounds h0_A₃ ha_A₃ (fun x hx ↦ (hA₃_b x hx).1)
      (fun x hx ↦ ha_kn ▸ (hA₃_b x hx).2), haStar_eq, sub_zero]
  have hmax : ∀ h3 : A₃.Nonempty, (A₃.max' h3).toNat = (k + 1) * n + 6 := fun h3 ↦ by
    have hmax_eq : A₃.max' h3 = aStar :=
      le_antisymm (max'_le A₃ h3 aStar fun x hx ↦ ha_kn ▸ (hA₃_b x hx).2)
        (le_max' A₃ aStar ha_A₃)
    have hkn1 : (((k + 1) * n + 6 : ℕ) : ℤ) = aStar := by rw [haStar_eq]; push_cast; ring
    rw [hmax_eq, ← hkn1, Int.toNat_natCast]
  have hcard : #A₃ = 2 * n + k - 1 := by
    have hn_not : (n : ℤ) ∉ B ∪ L ∪ Finset.reflectAt aStar B := fun hn' ↦ by
      have hkn : (2 : ℤ) * n ≤ (k : ℤ) * n := by nlinarith
      rcases mem_union3.mp hn' with h | h | h
      · have := hB_b _ h; omega
      · have := hL_b _ h; omega
      · have := hR_b _ h; omega
    have hBL : Disjoint B L := disjoint_left.mpr fun x h1 h2 ↦
      by have := hB_b x h1; have := hL_b x h2; omega
    have hBR : Disjoint B (Finset.reflectAt aStar B) := disjoint_left.mpr fun x h1 h2 ↦ by
      have := hB_b x h1; have := hR_b x h2; have hkn : (n : ℤ) ≤ (k : ℤ) * n := by nlinarith
      omega
    have hLR : Disjoint L (Finset.reflectAt aStar B) := disjoint_left.mpr fun x h1 h2 ↦
      by have := hL_b x h1; have := hR_b x h2; omega
    have hcardB : #B = n - 1 := by
      rw [card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hc : (#(Icc (0 : ℤ) ((n : ℤ) - 1)) : ℤ) = n := by
        rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      omega
    have hcardL : #L = k := by
      rw [hL_eq, card_image_of_injective _ (fun a b hab ↦
        mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0) (by omega))]
      have hc : (#(Icc (1 : ℤ) k) : ℤ) = k := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
      omega
    rw [card_insert_of_notMem hn_not, card_union_disjoint_three hBL hBR hLR,
      Finset.card_reflectAt, hcardB, hcardL]; omega
  exact ⟨(nathanson_singleton_mstd (by omega) hr_b.1 hr_b.2 hk hn2r).2.2,
    ⟨n, mem_insert_self _ _⟩, fun x hx ↦ (hA₃_b x hx).1, hdiam, hcard, hmax⟩

private lemma method1StepPair_lift {A : Finset ℤ} (hA_mstd : IsMSTD A) (hA_nn : ∀ x ∈ A, 0 ≤ x)
    {k : ℕ} (hk : 2 ≤ k) {A₂ A₃ : Finset ℤ} (hstep : method1StepPair A k = (A₂, A₃)) :
    let m : ℕ := (A.max' (isMSTD_nonempty hA_mstd)).toNat
    let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
    let n : ℕ := p + 2
    A ⊂ A₂ ∧ A₂ ⊂ A₃ ∧ IsMDTS A₂ ∧ IsMSTD A₃ ∧ (∀ x ∈ A₃, 0 ≤ x) ∧
      3 * intDiam A < intDiam A₃ ∧ #A₃ = 2 * n + k - 1 ∧
      (∀ h3 : A₃.Nonempty, (A₃.max' h3).toNat = (k + 1) * n + 6) := by
  have hA_ne : A.Nonempty := isMSTD_nonempty hA_mstd
  obtain ⟨_, hm_pos⟩ := mstd_nonneg_max_pos hA_mstd hA_nn
  let m : ℕ := (A.max' hA_ne).toNat; let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
  let n : ℕ := p + 2
  have hm_eq : (if hA : A.Nonempty then (A.max' hA).toNat else 0) = m := dite_eq_left hA_ne
  have hp_b : m + 2 ≤ p ∧ p ≤ m + 3 ∧ p % 2 = 1 := by
    by_cases hm2 : m % 2 = 0 <;> simp only [p, hm2, ↓reduceIte] <;> omega
  let A₃' : Finset ℤ :=
    insert (n : ℤ) (((Icc (0 : ℤ) ((n : ℤ) - 1)).erase ((n - 3 : ℕ) : ℤ)) ∪
      (Finset.reflectAt (n : ℤ) {((n - 3 : ℕ) : ℤ)} + (Icc (1 : ℤ) k).image ((n : ℤ) * ·)) ∪
      Finset.reflectAt (((k : ℤ) + 3) * n - 2 * ((n - 3 : ℕ) : ℤ))
        ((Icc (0 : ℤ) ((n : ℤ) - 1)).erase ((n - 3 : ℕ) : ℤ)))
  have hA₂_eq : insert (p : ℤ) (Icc (0 : ℤ) m) = A₂ := by
    have h := congrArg Prod.fst hstep; rw [method1StepPair_def] at h; dsimp only at h
    rw [hm_eq] at h; exact h
  have hA₃_eq : A₃' = A₃ := by
    have h := congrArg Prod.snd hstep; rw [method1StepPair_def] at h; dsimp only at h
    rw [hm_eq] at h; exact h
  obtain ⟨hmstd, _, hnn, hdiam3, hcard3, hmax3⟩ :=
    method1StepPair_core (n := n) (r := n - 3) (k := k)
      (by omega) rfl hk (odd_ne_two_mul (by omega))
  have h12 : A ⊂ insert (p : ℤ) (Icc (0 : ℤ) m) := by
    rw [ssubset_iff_of_subset (fun x hx ↦
      mem_insert_of_mem (mem_Icc.mpr ⟨hA_nn x hx, by have := le_max' A x hx; omega⟩))]
    exact ⟨(p : ℤ), mem_insert_self _ _, fun hpA ↦ by have := le_max' A (p : ℤ) hpA; omega⟩
  have h23 : insert (p : ℤ) (Icc (0 : ℤ) m) ⊂ A₃' := by
    rw [ssubset_iff_of_subset (fun x hx ↦ mem_insert_of_mem (mem_union_left _ (mem_union_left _
      (mem_punctured_Icc_iff.mpr (by rcases mem_insert.mp hx with rfl | hx <;>
        [omega; (rw [mem_Icc] at hx; omega)])))))]
    exact ⟨(n : ℤ), mem_insert_self _ _, fun hn_mem ↦ by
      rcases mem_insert.mp hn_mem with h | h <;> [omega; (rw [mem_Icc] at h; omega)]⟩
  have hdiam_lt : 3 * intDiam A < ((k : ℤ) + 1) * n + 6 := by
    have hdiamA : intDiam A ≤ m := by
      rw [intDiam_of_nonempty hA_ne]; have := hA_nn _ (min'_mem A hA_ne); omega
    exact method1_diam_tripling_arith k n m hk (by omega) hdiamA
  obtain rfl := hA₂_eq; obtain rfl := hA₃_eq
  exact ⟨h12, h23, (mdts_interval_union_singleton hm_pos (by omega)).1,
    hmstd, hnn, hdiam3 ▸ hdiam_lt, hcard3, hmax3⟩

/-- Auxiliary pair iteration generating `(A_{2j}, A_{2j+1})` for Method 1. -/
def method1SeqPair (A₁ : Finset ℤ) (k : ℕ) : ℕ → Finset ℤ × Finset ℤ
  | 0 => (A₁, A₁)
  | j + 1 => method1StepPair (method1SeqPair A₁ k j).2 k

/-- The infinite alternating MSTD/MDTS sequence `A₁, A₂, A₃, …` generated by Filling in
Method 1 from a nonnegative MSTD set `A₁` with step parameter `k` (`method1Seq A₁ k 1 = A₁`). -/
def method1Seq (A₁ : Finset ℤ) (k : ℕ) : ℕ → Finset ℤ
  | 0 => A₁
  | i + 1 =>
    if i % 2 = 0 then (method1SeqPair A₁ k (i / 2)).2
    else (method1SeqPair A₁ k (i / 2 + 1)).1

/-- Base case `method1Seq A₁ k 1 = A₁`. -/
@[simp]
theorem method1Seq_one (A₁ : Finset ℤ) (k : ℕ) : method1Seq A₁ k 1 = A₁ := rfl

private lemma method1Seq_odd (A₁ : Finset ℤ) (k j : ℕ) :
    method1Seq A₁ k (2 * j + 1) = (method1SeqPair A₁ k j).2 := by
  have h1 : (2 * j) % 2 = 0 := by omega
  have h2 : (2 * j) / 2 = j := by omega
  rw [method1Seq]; simp [h1, h2]

private lemma method1Seq_even (A₁ : Finset ℤ) (k j : ℕ) :
    method1Seq A₁ k (2 * j + 2) = (method1SeqPair A₁ k (j + 1)).1 := by
  have h1 : ¬((2 * j + 1) % 2 = 0) := by omega
  have h2 : (2 * j + 1) / 2 + 1 = j + 1 := by omega
  simp only [method1Seq, h1, ↓reduceIte, h2]

private lemma method1SeqPair_step (A₁ : Finset ℤ) (k j : ℕ) :
    method1StepPair (method1SeqPair A₁ k j).2 k =
      ((method1SeqPair A₁ k (j + 1)).1, (method1SeqPair A₁ k (j + 1)).2) := Prod.ext rfl rfl

private lemma method1SeqPair_invariant {A₁ : Finset ℤ} (hA₁MSTD : IsMSTD A₁)
    (hA₁Nonneg : ∀ x ∈ A₁, 0 ≤ x) {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    IsMSTD (method1SeqPair A₁ k j).2 ∧ (∀ x ∈ (method1SeqPair A₁ k j).2, 0 ≤ x) ∧
      (1 ≤ j → ∃ n ≥ 5, #(method1SeqPair A₁ k j).2 = 2 * n + k - 1 ∧
        ∀ h : (method1SeqPair A₁ k j).2.Nonempty,
          ((method1SeqPair A₁ k j).2.max' h).toNat = (k + 1) * n + 6) := by
  induction j with
  | zero => exact ⟨hA₁MSTD, hA₁Nonneg, fun h ↦ by omega⟩
  | succ j ih =>
    obtain ⟨hmstd, hnn, _⟩ := ih
    have hl := method1StepPair_lift hmstd hnn hk (method1SeqPair_step A₁ k j)
    refine ⟨hl.2.2.2.1, hl.2.2.2.2.1, fun _ ↦ ?_⟩
    let m : ℕ := ((method1SeqPair A₁ k j).2.max' (isMSTD_nonempty hmstd)).toNat
    let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
    have hp : 5 ≤ p + 2 := by
      by_cases hm2 : m % 2 = 0 <;> simp only [p, hm2, ↓reduceIte] <;> omega
    exact ⟨p + 2, hp, hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩

/-- Specification of `method1Seq`: strict inclusion `A_i ⊂ A_{i+1}`, alternating MSTD and MDTS
terms, diameter tripling between consecutive MSTD terms for all `i ≥ 1`, and cardinality tripling
for all `i ≥ 2`. -/
theorem method1Seq_spec {A₁ : Finset ℤ} (hA₁MSTD : IsMSTD A₁)
    (hA₁Nonneg : ∀ x ∈ A₁, 0 ≤ x) {k : ℕ} (hk : 2 ≤ k) :
    (∀ i, 1 ≤ i → method1Seq A₁ k i ⊂ method1Seq A₁ k (i + 1)) ∧
    (∀ i, 1 ≤ i → IsMSTD (method1Seq A₁ k (2 * i - 1))) ∧
    (∀ i, 1 ≤ i → IsMDTS (method1Seq A₁ k (2 * i))) ∧
    (∀ i, 1 ≤ i →
      3 * intDiam (method1Seq A₁ k (2 * i - 1)) < intDiam (method1Seq A₁ k (2 * i + 1))) ∧
    (∀ i, 2 ≤ i →
      3 * #(method1Seq A₁ k (2 * i - 1)) < #(method1Seq A₁ k (2 * i + 1))) := by
  have hinv := method1SeqPair_invariant hA₁MSTD hA₁Nonneg hk
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have hev : 2 * (j' + 1) = 2 * j' + 2 := by ring
      have hod : 2 * (j' + 1) + 1 = 2 * (j' + 1) + 1 := rfl
      rw [hod, method1Seq_odd, hev, method1Seq_even]
      exact (method1StepPair_lift (hinv j').1 (hinv j').2.1 hk (method1SeqPair_step A₁ k j')).2.1
    · have hod1 : 2 * j + 1 + 1 = 2 * j + 2 := by ring
      rw [method1Seq_odd, hod1, method1Seq_even]
      exact (method1StepPair_lift (hinv j).1 (hinv j).2.1 hk (method1SeqPair_step A₁ k j)).1
  · intro i hi
    rw [(by omega : 2 * i - 1 = 2 * (i - 1) + 1), method1Seq_odd]; exact (hinv (i - 1)).1
  · intro i hi
    rw [(by omega : 2 * i = 2 * (i - 1) + 2), method1Seq_even]
    have h := (method1StepPair_lift (hinv (i - 1)).1 (hinv (i - 1)).2.1 hk
      (method1SeqPair_step A₁ k (i - 1))).2.2.1
    rw [(by omega : i = i - 1 + 1)]; exact h
  · intro i hi
    rw [(by omega : 2 * i - 1 = 2 * (i - 1) + 1), (by omega : 2 * i + 1 = 2 * i + 1),
      method1Seq_odd, method1Seq_odd]
    have h := (method1StepPair_lift (hinv (i - 1)).1 (hinv (i - 1)).2.1 hk
      (method1SeqPair_step A₁ k (i - 1))).2.2.2.2.2.1
    rw [(by omega : i = i - 1 + 1)]; exact h
  · intro i hi
    rw [(by omega : 2 * i - 1 = 2 * (i - 1) + 1), (by omega : 2 * i + 1 = 2 * i + 1),
      method1Seq_odd, method1Seq_odd]
    obtain ⟨hmstd, hnn, hex⟩ := hinv (i - 1); obtain ⟨n₀, hn₀, hcard0, hmax0⟩ := hex (by omega)
    have hl := method1StepPair_lift hmstd hnn hk (method1SeqPair_step A₁ k (i - 1))
    have hcard1 := hl.2.2.2.2.2.2.1; rw [(by omega : i - 1 + 1 = i)] at hcard1
    have hm_eq :
        ((method1SeqPair A₁ k (i - 1)).2.max' (isMSTD_nonempty hmstd)).toNat = (k + 1) * n₀ + 6 :=
      hmax0 (isMSTD_nonempty hmstd)
    rw [hcard0, hcard1]; refine method1_card_tripling_arith k n₀ _ hk hn₀ ?_
    rw [hm_eq]; by_cases hm2 : ((k + 1) * n₀ + 6) % 2 = 0 <;> simp only [hm2, ↓reduceIte] <;> omega

/-- When `3 * #A₁ < 2 * (max(A₁) + 4) + k - 1`, cardinality strictly triples between consecutive
MSTD terms `A_{2i-1}` and `A_{2i+1}` for all `i ≥ 1`. -/
theorem method1Seq_card_tripling {A₁ : Finset ℤ} (hA₁MSTD : IsMSTD A₁)
    (hA₁Nonneg : ∀ x ∈ A₁, 0 ≤ x) {k : ℕ} (hk : 2 ≤ k)
    (hcard : 3 * (#A₁ : ℤ) < 2 * (A₁.max' (isMSTD_nonempty hA₁MSTD) + 4) + (k : ℤ) - 1) :
    ∀ i, 1 ≤ i → 3 * #(method1Seq A₁ k (2 * i - 1)) < #(method1Seq A₁ k (2 * i + 1)) := by
  intro i hi; by_cases hi1 : i = 1
  · subst hi1; change 3 * #(method1Seq A₁ k 1) < #(method1Seq A₁ k (2 * 0 + 3))
    rw [method1Seq_one, (by rfl : 2 * 0 + 3 = 2 * 1 + 1), method1Seq_odd]
    have hl := method1StepPair_lift hA₁MSTD hA₁Nonneg hk (method1SeqPair_step A₁ k 0)
    have hmax_nn : 0 ≤ A₁.max' (isMSTD_nonempty hA₁MSTD) :=
      hA₁Nonneg _ (max'_mem A₁ (isMSTD_nonempty hA₁MSTD))
    rw [hl.2.2.2.2.2.2.1]
    by_cases hm2 : (A₁.max' (isMSTD_nonempty hA₁MSTD)).toNat % 2 = 0 <;>
      simp only [hm2, ↓reduceIte] <;> omega
  · exact (method1Seq_spec hA₁MSTD hA₁Nonneg hk).2.2.2.2 i (by omega)

/-- Shift-generalized Method 1 sequence for an arbitrary MSTD set `A₁ : Finset ℤ` (not
necessarily nonnegative), obtained by translating `A₁` by `-min(A₁)`, applying `method1Seq`, and
translating back by `+min(A₁)`. -/
def method1GeneralSeq (A₁ : Finset ℤ) (k i : ℕ) : Finset ℤ :=
  if hA₁ : A₁.Nonempty then
    let a₀ := A₁.min' hA₁
    (method1Seq (A₁.image (· - a₀)) k i).image (· + a₀)
  else ∅

/-- Definitional equality unfolding `method1GeneralSeq`. -/
theorem method1GeneralSeq_def (A₁ : Finset ℤ) (k i : ℕ) :
    method1GeneralSeq A₁ k i =
      if hA₁ : A₁.Nonempty then
        let a₀ := A₁.min' hA₁
        (method1Seq (A₁.image (· - a₀)) k i).image (· + a₀)
      else ∅ := rfl

/-- Base case `method1GeneralSeq A₁ k 1 = A₁` for any nonempty `A₁`. -/
@[simp]
theorem method1GeneralSeq_one {A₁ : Finset ℤ} (hA₁ : A₁.Nonempty) (k : ℕ) :
    method1GeneralSeq A₁ k 1 = A₁ := by
  rw [method1GeneralSeq, dite_eq_left hA₁]; dsimp only; rw [method1Seq_one]
  ext z; simp only [mem_image]; constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
  · intro hz; exact ⟨z - A₁.min' hA₁, ⟨z, hz, rfl⟩, by omega⟩

/-- Specification of `method1GeneralSeq`: strict inclusion, alternating MSTD/MDTS, diameter
tripling for all `i ≥ 1`, and cardinality tripling for all `i ≥ 2`. -/
theorem method1GeneralSeq_spec {A₁ : Finset ℤ} (hA₁ : IsMSTD A₁) {k : ℕ} (hk : 2 ≤ k) :
    (∀ i, 1 ≤ i → method1GeneralSeq A₁ k i ⊂ method1GeneralSeq A₁ k (i + 1)) ∧
    (∀ i, 1 ≤ i → IsMSTD (method1GeneralSeq A₁ k (2 * i - 1))) ∧
    (∀ i, 1 ≤ i → IsMDTS (method1GeneralSeq A₁ k (2 * i))) ∧
    (∀ i, 1 ≤ i →
      3 * intDiam (method1GeneralSeq A₁ k (2 * i - 1)) <
        intDiam (method1GeneralSeq A₁ k (2 * i + 1))) ∧
    (∀ i, 2 ≤ i →
      3 * #(method1GeneralSeq A₁ k (2 * i - 1)) < #(method1GeneralSeq A₁ k (2 * i + 1))) := by
  have hne : A₁.Nonempty := isMSTD_nonempty hA₁
  let a₀ : ℤ := A₁.min' hne; let A₁' : Finset ℤ := A₁.image (· - a₀)
  have hshift_eq : ∀ S : Finset ℤ, ∀ c : ℤ,
      S.image (· + c) = S.image ((1 : ℤ) * ·) + ({c} : Finset ℤ) := fun S c ↦ by
    ext z; rw [mem_image, mem_intDilation_add]; simp only [one_mul]
  have hA₁'_mstd : IsMSTD A₁' := by
    have heq : A₁' = A₁.image ((1 : ℤ) * ·) + ({-a₀} : Finset ℤ) := by
      simpa [A₁', sub_eq_add_neg] using hshift_eq A₁ (-a₀)
    rw [heq]; exact (isMSTD_intDilation_add one_ne_zero).mpr hA₁
  have hA₁'_nn : ∀ y ∈ A₁', 0 ≤ y := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := min'_le A₁ x hx; omega
  obtain ⟨hinc, hmstd, hmdts, hdiam, hcard⟩ := method1Seq_spec hA₁'_mstd hA₁'_nn hk
  have hinj : Function.Injective (· + a₀) := fun _ _ h ↦ add_right_cancel h
  have hgen : ∀ i, method1GeneralSeq A₁ k i = (method1Seq A₁' k i).image (· + a₀) := fun i ↦ by
    rw [method1GeneralSeq, dite_eq_left hne]
  have hdiam_shift : ∀ S : Finset ℤ, intDiam (S.image (· + a₀)) = intDiam S := fun S ↦ by
    by_cases hS : S.Nonempty
    · have hS' : (S.image (· + a₀)).Nonempty := hS.image _
      refine intDiam_eq_of_bounds (mem_image_of_mem _ (min'_mem S hS))
        (mem_image_of_mem _ (max'_mem S hS)) ?_ ?_ |>.trans ?_
      · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := min'_le S x hx; omega
      · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy; have := le_max' S x hx; omega
      · rw [intDiam_of_nonempty hS]; ring
    · rw [not_nonempty_iff_eq_empty.mp hS, image_empty]
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hgen i, hgen (i + 1)]; exact (image_ssubset_image hinj).mpr (hinc i hi)
  · rw [hgen (2 * i - 1), hshift_eq _ a₀, isMSTD_intDilation_add one_ne_zero]; exact hmstd i hi
  · rw [hgen (2 * i), hshift_eq _ a₀, isMDTS_intDilation_add one_ne_zero]; exact hmdts i hi
  · rw [hgen (2 * i - 1), hgen (2 * i + 1), hdiam_shift, hdiam_shift]; exact hdiam i hi
  · rw [hgen (2 * i - 1), hgen (2 * i + 1), card_image_of_injective _ hinj,
      card_image_of_injective _ hinj]; exact hcard i hi

/-- The concrete Method 1 sequence generated by Conway's set `A₁ = {0, 2, 3, 4, 7, 11, 12, 14}`
with parameter `k = 2`. -/
def conwayMethod1Seq (i : ℕ) : Finset ℤ := method1Seq conwaySet 2 i

/-- Definitional equality unfolding `conwayMethod1Seq`. -/
theorem conwayMethod1Seq_def (i : ℕ) : conwayMethod1Seq i = method1Seq conwaySet 2 i := rfl

private lemma conwaySet_nonneg : ∀ x ∈ conwaySet, 0 ≤ x := by rw [conwaySet_def]; decide

/-- Conway's Method 1 sequence satisfies strict inclusion, alternating MSTD/MDTS, diameter
tripling, and cardinality tripling for all `i ≥ 1`. -/
theorem conwayMethod1Seq_spec :
    (∀ i, 1 ≤ i → conwayMethod1Seq i ⊂ conwayMethod1Seq (i + 1)) ∧
    (∀ i, 1 ≤ i → IsMSTD (conwayMethod1Seq (2 * i - 1))) ∧
    (∀ i, 1 ≤ i → IsMDTS (conwayMethod1Seq (2 * i))) ∧
    (∀ i, 1 ≤ i →
      3 * intDiam (conwayMethod1Seq (2 * i - 1)) < intDiam (conwayMethod1Seq (2 * i + 1))) ∧
    (∀ i, 1 ≤ i →
      3 * #(conwayMethod1Seq (2 * i - 1)) < #(conwayMethod1Seq (2 * i + 1))) := by
  obtain ⟨h1, h2, h3, h4, _⟩ := method1Seq_spec isMSTD_conwaySet conwaySet_nonneg le_rfl
  refine ⟨h1, h2, h3, h4, method1Seq_card_tripling isMSTD_conwaySet conwaySet_nonneg le_rfl ?_⟩
  have hne : conwaySet.Nonempty := isMSTD_nonempty isMSTD_conwaySet
  have hmax : conwaySet.max' hne = 14 := by
    have hdiam := intDiam_conwaySet; have h0 : (0 : ℤ) ∈ conwaySet := by rw [conwaySet_def]; decide
    have hmin : conwaySet.min' hne = 0 :=
      le_antisymm (min'_le _ 0 h0) (conwaySet_nonneg _ (min'_mem _ hne))
    rw [intDiam_of_nonempty hne, hmin, sub_zero] at hdiam; omega
  rw [card_conwaySet, hmax]; norm_num

private lemma method1_k2_A3_cards {n r : ℕ} (hn : 7 ≤ n) (hr : r = n - 3) :
    let L : Finset ℤ :=
      Finset.reflectAt (n : ℤ) {(r : ℤ)} + (Icc (1 : ℤ) (2 : ℕ)).image ((n : ℤ) * ·)
    let aStar : ℤ := ((2 : ℕ) + 3 : ℤ) * n - 2 * (r : ℤ)
    let B : Finset ℤ := (Icc (0 : ℤ) ((n : ℤ) - 1)).erase (r : ℤ)
    let A₃ : Finset ℤ := insert (n : ℤ) (B ∪ L ∪ Finset.reflectAt aStar B)
    #(A₃ + A₃) = 6 * n + 12 ∧ #(A₃ - A₃) = 6 * n + 11 := by
  intro L aStar B A₃
  have hB := nathanson_punctured_interval_sum_sub (m := n) (r := r) (by omega) (by omega) (by omega)
  have hB_mem : ∀ x : ℤ, 0 ≤ x → x ≤ (n : ℤ) - 1 → x ≠ (r : ℤ) → x ∈ B :=
    fun x h0 h1 h2 ↦ mem_punctured_Icc_iff.mpr ⟨h0, h1, h2⟩
  have hn_A₃ : (n : ℤ) ∈ A₃ := mem_insert_self _ _
  have hB_A₃ : ∀ {x}, x ∈ B → x ∈ A₃ := fun hx ↦
    mem_insert_of_mem (mem_union_left _ (mem_union_left _ hx))
  have hL_eq : L = {(n : ℤ) + 3, 2 * (n : ℤ) + 3} := by
    ext z; rw [mem_L_repr]; simp only [mem_insert, mem_singleton]; constructor
    · rintro ⟨y, rfl, j, hj1, hj2, rfl⟩; rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl <;> omega
    · rintro (rfl | rfl) <;> [exact ⟨(r : ℤ), rfl, 1, le_rfl, by omega, by omega⟩;
        exact ⟨(r : ℤ), rfl, 2, by omega, le_rfl, by omega⟩]
  have hL1 : (n : ℤ) + 3 ∈ A₃ :=
    mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by rw [hL_eq]; simp)))
  have hL2 : 2 * (n : ℤ) + 3 ∈ A₃ :=
    mem_insert_of_mem (mem_union_left _ (mem_union_right _ (by rw [hL_eq]; simp)))
  have hr_z : (r : ℤ) = (n : ℤ) - 3 := by omega
  have ha_eq : aStar = 3 * (n : ℤ) + 6 := by
    change ((2 : ℕ) + 3 : ℤ) * n - 2 * (r : ℤ) = _; rw [hr_z]; ring
  have hR_iff : ∀ x, x ∈ Finset.reflectAt aStar B ↔
      2 * (n : ℤ) + 7 ≤ x ∧ x ≤ 3 * (n : ℤ) + 6 ∧ x ≠ 2 * (n : ℤ) + 9 := fun x ↦ by
    rw [Finset.mem_reflectAt, mem_punctured_Icc_iff]; omega
  have hR_A₃ : ∀ {x}, x ∈ Finset.reflectAt aStar B → x ∈ A₃ := fun hx ↦
    mem_insert_of_mem (mem_union_right _ hx)
  have hR_mem_B : ∀ b ∈ B, aStar - b ∈ Finset.reflectAt aStar B := fun b hb ↦
    Finset.mem_reflectAt.mpr (by simpa using hb)
  have hA₃_el : ∀ x ∈ A₃, 0 ≤ x ∧ (x ≤ (n : ℤ) ∨ x = (n : ℤ) + 3 ∨ x = 2 * (n : ℤ) + 3 ∨
      (2 * (n : ℤ) + 7 ≤ x ∧ x ≤ 3 * (n : ℤ) + 6 ∧ x ≠ 2 * (n : ℤ) + 9)) := fun x hx ↦ by
    rcases mem_insert.mp hx with rfl | hx
    · exact ⟨by omega, Or.inl le_rfl⟩
    · rcases mem_union3.mp hx with hx | hx | hx
      · have := mem_punctured_Icc_iff.mp hx; exact ⟨this.1, Or.inl (by omega)⟩
      · rw [hL_eq, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> [exact ⟨by omega, Or.inr (Or.inl rfl)⟩;
          exact ⟨by omega, Or.inr (Or.inr (Or.inl rfl))⟩]
      · have := (hR_iff x).mp hx; exact ⟨by omega, Or.inr (Or.inr (Or.inr this))⟩
  have add_mem : ∀ {x y s : ℤ}, x ∈ A₃ → y ∈ A₃ → x + y = s → s ∈ A₃ + A₃ :=
    fun hx hy h ↦ h ▸ add_mem_add hx hy
  have sub_mem : ∀ {x y d : ℤ}, x ∈ A₃ → y ∈ A₃ → x - y = d → d ∈ A₃ - A₃ :=
    fun hx hy h ↦ h ▸ sub_mem_sub hx hy
  have hadd_eq : A₃ + A₃ = (Icc 0 (6 * (n : ℤ) + 12)).erase (4 * (n : ℤ) + 12) := by
    ext s; rw [mem_erase, mem_Icc]; constructor
    · intro hs; obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hs
      obtain ⟨_, hx_c⟩ := hA₃_el x hx; obtain ⟨_, hy_c⟩ := hA₃_el y hy
      refine ⟨fun hxy ↦ ?_, by omega, by omega⟩
      rcases hx_c with h1 | rfl | rfl | h4 <;> rcases hy_c with k1 | rfl | rfl | k4 <;> omega
    · rintro ⟨hs_ne, hs0, hs_hi⟩; by_cases h1 : s ≤ 2 * (n : ℤ) - 2
      · obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (hB.1 ▸ mem_Icc.mpr ⟨hs0, h1⟩)
        exact add_mem_add (hB_A₃ ha) (hB_A₃ hb)
      · by_cases h2 : s ≤ 2 * (n : ℤ) + 6
        · by_cases h2a : s = 2 * (n : ℤ) - 1
          · exact add_mem hn_A₃ (hB_A₃ (hB_mem ((n : ℤ) - 1) (by omega) le_rfl (by omega)))
              (by omega)
          · by_cases h2b : s = 2 * (n : ℤ)
            · exact add_mem hn_A₃ hn_A₃ (by omega)
            · by_cases h2c : s ≤ 2 * (n : ℤ) + 2
              · exact add_mem hL1
                  (hB_A₃ (hB_mem (s - ((n : ℤ) + 3)) (by omega) (by omega) (by omega))) (by omega)
              · exact add_mem hL2
                  (hB_A₃ (hB_mem (s - (2 * (n : ℤ) + 3)) (by omega) (by omega) (by omega)))
                  (by omega)
        · by_cases h3 : s ≤ 4 * (n : ℤ) + 5
          · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
              mem_sub.mp (by rw [hB.2, mem_Icc]; omega : s - (3 * (n : ℤ) + 6) ∈ B - B)
            exact add_mem (hB_A₃ hb₁) (hR_A₃ (hR_mem_B b₂ hb₂)) (by omega)
          · by_cases h4 : s = 4 * (n : ℤ) + 6
            · exact add_mem hL2 hL2 (by omega)
            · by_cases h5 : s ≤ 4 * (n : ℤ) + 13
              · by_cases h5a : s ≤ 4 * (n : ℤ) + 9
                · exact add_mem hL1
                    (hR_A₃ ((hR_iff (s - ((n : ℤ) + 3))).mpr ⟨by omega, by omega, by omega⟩))
                    (by omega)
                · exact add_mem hL2
                    (hR_A₃ ((hR_iff (s - (2 * (n : ℤ) + 3))).mpr ⟨by omega, by omega, by omega⟩))
                    (by omega)
              · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
                  mem_add.mp (by rw [hB.1, mem_Icc]; omega : 6 * (n : ℤ) + 12 - s ∈ B + B)
                exact add_mem (hR_A₃ (hR_mem_B b₁ hb₁)) (hR_A₃ (hR_mem_B b₂ hb₂)) (by omega)
  have hsub_nn : ∀ d : ℤ, 0 ≤ d → d ≤ 3 * (n : ℤ) + 6 → d ≠ (n : ℤ) + 6 → d ∈ A₃ - A₃ :=
    fun d hd0 hd_hi hd_ne ↦ by
    by_cases h1 : d ≤ (n : ℤ) - 1
    · obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp (hB.2 ▸ mem_Icc.mpr ⟨by omega, h1⟩)
      exact sub_mem_sub (hB_A₃ ha) (hB_A₃ hb)
    · by_cases h2 : d = n
      · exact sub_mem hn_A₃ (hB_A₃ (hB_mem 0 le_rfl (by omega) (by omega))) (by omega)
      · by_cases h3 : d ≤ (n : ℤ) + 3
        · exact sub_mem hL1 (hB_A₃ (hB_mem ((n : ℤ) + 3 - d) (by omega) (by omega) (by omega)))
            (by omega)
        · by_cases h4 : d ≤ (n : ℤ) + 7
          · exact sub_mem hL2
              (hB_A₃ (hB_mem (2 * (n : ℤ) + 3 - d) (by omega) (by omega) (by omega))) (by omega)
          · obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ :=
              mem_add.mp (by rw [hB.1, mem_Icc]; omega : 3 * (n : ℤ) + 6 - d ∈ B + B)
            exact sub_mem (hR_A₃ (hR_mem_B b₁ hb₁)) (hB_A₃ hb₂) (by omega)
  have hn6_not : (n : ℤ) + 6 ∉ A₃ - A₃ := fun hmem ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp hmem
    obtain ⟨_, hx_c⟩ := hA₃_el x hx; obtain ⟨_, hy_c⟩ := hA₃_el y hy
    rcases hx_c with hx1 | rfl | rfl | hx4 <;> try omega
    · have hy_eq : y = (r : ℤ) := by omega
      rcases mem_insert.mp hy with h | h
      · omega
      · rcases mem_union3.mp h with h | h | h
        · exact (mem_punctured_Icc_iff.mp h).2.2 hy_eq
        · rw [hL_eq, mem_insert, mem_singleton] at h; omega
        · have := ((hR_iff y).mp h).1; omega
  have hsub_eq :
      A₃ - A₃ = ((Icc (-(3 * (n : ℤ) + 6)) (3 * (n : ℤ) + 6)).erase ((n : ℤ) + 6)).erase
        (-((n : ℤ) + 6)) := by
    ext d; rw [mem_erase, mem_erase, mem_Icc]; constructor
    · intro hd; obtain ⟨x, hx, y, hy, rfl⟩ := mem_sub.mp hd
      obtain ⟨_, hx_c⟩ := hA₃_el x hx; obtain ⟨_, hy_c⟩ := hA₃_el y hy
      refine ⟨fun h ↦ hn6_not (sub_mem hy hx (by omega)),
        fun h ↦ hn6_not (h ▸ sub_mem_sub hx hy), ?_, ?_⟩ <;>
        · rcases hx_c with h1 | rfl | rfl | h4 <;> rcases hy_c with k1 | rfl | rfl | k4 <;> omega
    · rintro ⟨hd_neg, hd_pos, hd_lo, hd_hi⟩; by_cases hd0 : 0 ≤ d
      · exact hsub_nn d hd0 hd_hi hd_pos
      · obtain ⟨x, hx, y, hy, hxy⟩ := mem_sub.mp (hsub_nn (-d) (by omega) (by omega) (by omega))
        exact sub_mem hy hx (by omega)
  have hadd_c : #(A₃ + A₃) = 6 * n + 12 := by
    rw [hadd_eq, card_erase_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)]
    have hc : (#(Icc (0 : ℤ) (6 * (n : ℤ) + 12)) : ℤ) = 6 * n + 13 := by
      rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    omega
  have hsub_c : #(A₃ - A₃) = 6 * n + 11 := by
    have h1 : (n : ℤ) + 6 ∈ Icc (-(3 * (n : ℤ) + 6)) (3 * (n : ℤ) + 6) :=
      mem_Icc.mpr ⟨by omega, by omega⟩
    have h2 : -((n : ℤ) + 6) ∈
        (Icc (-(3 * (n : ℤ) + 6)) (3 * (n : ℤ) + 6)).erase ((n : ℤ) + 6) :=
      mem_erase.mpr ⟨by omega, mem_Icc.mpr ⟨by omega, by omega⟩⟩
    rw [hsub_eq, card_erase_of_mem h2, card_erase_of_mem h1]
    have hc : (#(Icc (-(3 * (n : ℤ) + 6)) (3 * (n : ℤ) + 6)) : ℤ) = 6 * n + 13 := by
      rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    omega
  exact ⟨hadd_c, hsub_c⟩

private lemma method1_k2_table_step {A : Finset ℤ} (hA_ne : A.Nonempty)
    (hm3 : 3 ≤ (A.max' hA_ne).toNat) {A₂ A₃ : Finset ℤ}
    (hstep : method1StepPair A 2 = (A₂, A₃)) :
    let m : ℕ := (A.max' hA_ne).toNat
    let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
    let n : ℕ := p + 2
    #A₂ = m + 2 ∧ intDiam A₂ = p ∧ #(A₂ + A₂) = m + p + 2 ∧ #(A₂ - A₂) = 2 * p + 1 ∧
      #A₃ = 2 * n + 1 ∧ intDiam A₃ = 3 * n + 6 ∧ #(A₃ + A₃) = 6 * n + 12 ∧
      #(A₃ - A₃) = 6 * n + 11 ∧ A₃.Nonempty ∧ (∀ x ∈ A₃, 0 ≤ x) ∧
      (∀ h3 : A₃.Nonempty, (A₃.max' h3).toNat = 3 * n + 6) := by
  let m : ℕ := (A.max' hA_ne).toNat; let p : ℕ := if m % 2 = 0 then m + 3 else m + 2
  let n : ℕ := p + 2
  have hm_eq : (if hA : A.Nonempty then (A.max' hA).toNat else 0) = m := dite_eq_left hA_ne
  have hp_b : m + 2 ≤ p ∧ p ≤ m + 3 := by
    by_cases hm2 : m % 2 = 0 <;> simp only [p, hm2, ↓reduceIte] <;> omega
  have hn_odd : n % 2 = 1 := by
    by_cases hm2 : m % 2 = 0 <;> simp only [n, p, hm2, ↓reduceIte] <;> omega
  let A₃' : Finset ℤ :=
    insert (n : ℤ) (((Icc (0 : ℤ) ((n : ℤ) - 1)).erase ((n - 3 : ℕ) : ℤ)) ∪
      (Finset.reflectAt (n : ℤ) {((n - 3 : ℕ) : ℤ)} + (Icc (1 : ℤ) (2 : ℕ)).image ((n : ℤ) * ·)) ∪
      Finset.reflectAt (((2 : ℕ) + 3 : ℤ) * n - 2 * ((n - 3 : ℕ) : ℤ))
        ((Icc (0 : ℤ) ((n : ℤ) - 1)).erase ((n - 3 : ℕ) : ℤ)))
  have hA₂_eq : insert (p : ℤ) (Icc (0 : ℤ) m) = A₂ := by
    have h := congrArg Prod.fst hstep; rw [method1StepPair_def] at h; dsimp only at h
    rw [hm_eq] at h; exact h
  have hA₃_eq : A₃' = A₃ := by
    have h := congrArg Prod.snd hstep; rw [method1StepPair_def] at h; dsimp only at h
    rw [hm_eq] at h; exact h
  obtain ⟨_, h3ne, h3nn, hdiam3, hcard3, hmax3⟩ :=
    method1StepPair_core (n := n) (r := n - 3) (k := 2)
      (by omega) rfl le_rfl (odd_ne_two_mul hn_odd)
  obtain ⟨hadd3, hsub3⟩ := method1_k2_A3_cards (n := n) (r := n - 3) (by omega) rfl
  obtain ⟨hadd2, hsub2⟩ := mdts_interval_cards_le (m := m) (p := p) (by omega) (by omega)
  have hcard2 : #(insert (p : ℤ) (Icc (0 : ℤ) m)) = m + 2 := by
    rw [card_insert_of_notMem (fun h ↦ by rw [mem_Icc] at h; omega)]
    have hc : (#(Icc (0 : ℤ) m) : ℤ) = m + 1 := by rw [Int.card_Icc_of_le _ _ (by omega)]; ring
    omega
  have hdiam2 : intDiam (insert (p : ℤ) (Icc (0 : ℤ) m)) = p :=
    intDiam_eq_of_bounds (mem_insert_of_mem (mem_Icc.mpr ⟨le_rfl, by omega⟩))
      (mem_insert_self _ _)
      (fun x hx ↦ by rcases mem_insert.mp hx with rfl | hx <;> [omega; (rw [mem_Icc] at hx; omega)])
      (fun x hx ↦ by rcases mem_insert.mp hx with rfl | hx <;> [omega; (rw [mem_Icc] at hx; omega)])
  have hcard3' : #A₃' = 2 * n + 1 := by rw [hcard3]; omega
  have hdiam3' : intDiam A₃' = 3 * (n : ℤ) + 6 := by rw [hdiam3]; push_cast; ring
  have hmax3' : ∀ h3 : A₃'.Nonempty, (A₃'.max' h3).toNat = 3 * n + 6 := fun h3 ↦ by rw [hmax3 h3]
  obtain rfl := hA₂_eq; obtain rfl := hA₃_eq
  exact ⟨hcard2, hdiam2, hadd2, hsub2, hcard3', hdiam3', hadd3, hsub3, h3ne, h3nn, hmax3'⟩

/-- Exact verification of the Conway Method 1 sequence table for `A₁` through `A₇`:
cardinalities, diameters, sumset cardinalities, and difference-set cardinalities. -/
theorem conwayMethod1Seq_table :
    (#(conwayMethod1Seq 1) = 8 ∧ intDiam (conwayMethod1Seq 1) = 14 ∧
      #(conwayMethod1Seq 1 + conwayMethod1Seq 1) = 26 ∧
      #(conwayMethod1Seq 1 - conwayMethod1Seq 1) = 25) ∧
    (#(conwayMethod1Seq 2) = 16 ∧ intDiam (conwayMethod1Seq 2) = 17 ∧
      #(conwayMethod1Seq 2 + conwayMethod1Seq 2) = 33 ∧
      #(conwayMethod1Seq 2 - conwayMethod1Seq 2) = 35) ∧
    (#(conwayMethod1Seq 3) = 39 ∧ intDiam (conwayMethod1Seq 3) = 63 ∧
      #(conwayMethod1Seq 3 + conwayMethod1Seq 3) = 126 ∧
      #(conwayMethod1Seq 3 - conwayMethod1Seq 3) = 125) ∧
    (#(conwayMethod1Seq 4) = 65 ∧ intDiam (conwayMethod1Seq 4) = 65 ∧
      #(conwayMethod1Seq 4 + conwayMethod1Seq 4) = 130 ∧
      #(conwayMethod1Seq 4 - conwayMethod1Seq 4) = 131) ∧
    (#(conwayMethod1Seq 5) = 135 ∧ intDiam (conwayMethod1Seq 5) = 207 ∧
      #(conwayMethod1Seq 5 + conwayMethod1Seq 5) = 414 ∧
      #(conwayMethod1Seq 5 - conwayMethod1Seq 5) = 413) ∧
    (#(conwayMethod1Seq 6) = 209 ∧ intDiam (conwayMethod1Seq 6) = 209 ∧
      #(conwayMethod1Seq 6 + conwayMethod1Seq 6) = 418 ∧
      #(conwayMethod1Seq 6 - conwayMethod1Seq 6) = 419) ∧
    (#(conwayMethod1Seq 7) = 423 ∧ intDiam (conwayMethod1Seq 7) = 639 ∧
      #(conwayMethod1Seq 7 + conwayMethod1Seq 7) = 1278 ∧
      #(conwayMethod1Seq 7 - conwayMethod1Seq 7) = 1277) := by
  have h1ne : conwaySet.Nonempty := isMSTD_nonempty isMSTD_conwaySet
  have h1_max : (conwaySet.max' h1ne).toNat = 14 := by
    have hdiam := intDiam_conwaySet; have h0 : (0 : ℤ) ∈ conwaySet := by rw [conwaySet_def]; decide
    have hmin : conwaySet.min' h1ne = 0 :=
      le_antisymm (min'_le _ 0 h0) (conwaySet_nonneg _ (min'_mem _ h1ne))
    rw [intDiam_of_nonempty h1ne, hmin, sub_zero] at hdiam; omega
  obtain ⟨hc2, hd2, ha2, hs2, hc3, hd3, ha3, hs3, h3ne, _, h3max⟩ :=
    method1_k2_table_step h1ne (by omega)
      (Prod.ext rfl rfl : method1StepPair conwaySet 2 = (conwayMethod1Seq 2, conwayMethod1Seq 3))
  have h3_max : ((conwayMethod1Seq 3).max' h3ne).toNat = 63 := by rw [h3max h3ne, h1_max]; decide
  obtain ⟨hc4, hd4, ha4, hs4, hc5, hd5, ha5, hs5, h5ne, _, h5max⟩ :=
    method1_k2_table_step h3ne (by omega)
      (Prod.ext rfl rfl :
        method1StepPair (conwayMethod1Seq 3) 2 = (conwayMethod1Seq 4, conwayMethod1Seq 5))
  have h5_max : ((conwayMethod1Seq 5).max' h5ne).toNat = 207 := by rw [h5max h5ne, h3_max]; decide
  obtain ⟨hc6, hd6, ha6, hs6, hc7, hd7, ha7, hs7, _, _, _⟩ :=
    method1_k2_table_step h5ne (by omega)
      (Prod.ext rfl rfl :
        method1StepPair (conwayMethod1Seq 5) 2 = (conwayMethod1Seq 6, conwayMethod1Seq 7))
  have e1 : conwayMethod1Seq 1 = conwaySet := rfl
  simp only [e1, card_conwaySet, intDiam_conwaySet, card_conwaySet_add, card_conwaySet_sub,
    hc2, hd2, ha2, hs2, hc3, hd3, ha3, hs3, hc4, hd4, ha4, hs4,
    hc5, hd5, ha5, hs5, hc6, hd6, ha6, hs6, hc7, hd7, ha7, hs7, h1_max, h3_max, h5_max]
  decide

end Papers.arxiv_2509_00792
