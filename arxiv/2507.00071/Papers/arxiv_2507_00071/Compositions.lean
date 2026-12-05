module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gómez Aíza, "The Ising model and
   random fields of scales", arXiv:2507.00071 (v1), https://arxiv.org/abs/2507.00071v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.List.Rotate
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Probability.Distributions.Binomial
import Mathlib.Data.Nat.Choose.Sum

/-!
# Integer Compositions, Recursive Scale Generation, and Cyclic Mode Orbits

Combinatorial and probabilistic foundations of musical scales as integer compositions and modes
as cyclic-shift orbits, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_00071.compStarOne`, `Papers.arxiv_2507_00071.compDiamondOne`,
  `Papers.arxiv_2507_00071.IsFilledComp`, `Papers.arxiv_2507_00071.compParent`:
  `⋆ 1` / `⋄ 1` recursion, filled vertices, and composition-tree parents.
* `Papers.arxiv_2507_00071.compositionsOfLength`, `Papers.arxiv_2507_00071.sliceByLength`,
  `Papers.arxiv_2507_00071.card_compositionsOfLength`,
  `Papers.arxiv_2507_00071.binomialHalfPMF`,
  `Papers.arxiv_2507_00071.map_length_sub_one_uniform_eq_binomialHalfPMF`,
  `Papers.arxiv_2507_00071.recursiveOrderList`:
  length slices, binomial counts, uniform length distribution, and canonical recursive order.
* `Papers.arxiv_2507_00071.cyclicShift`, `Papers.arxiv_2507_00071.cyclicShiftPerm`,
  `Papers.arxiv_2507_00071.modeOrbit`, `Papers.arxiv_2507_00071.card_modeOrbit_dvd_length`,
  `Papers.arxiv_2507_00071.IsModeTransversal`, `Papers.arxiv_2507_00071.transversalDim`:
  cyclic shift action, mode orbits, orbit-divides-length theorem, and mode transversals.

## Source correspondence & formalization notes

* `arXiv:2507.00071v1` (`RFS.tex`, Section 3.2, lines 668–784; Section 3.3.1, lines 795–822).
* Source discrepancy (`RFS.tex`, Section 3.2.1, lines 705–708): the uniform length law on `𝒞_n` is
  printed as `Binomial(2^(n - 1), 1/2)`. Since `#𝒞_n^{(k)} = (n - 1).choose (k - 1)`,
  `s.length - 1` has exact law `Binomial(n - 1, 1/2)`
  (`map_length_sub_one_uniform_eq_binomialHalfPMF`), whereas neither `s.length` nor
  `s.length - 1` (`n ≥ 2`) equals `Binomial(2^(n - 1), 1/2)`.
-/

public section
namespace Papers.arxiv_2507_00071
open scoped ENNReal

/-! ### Recursive generation of integer compositions, filled vertices, and parents -/

private lemma blocks_ne_nil_of_one_le {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    s.blocks ≠ [] := by rw [ne_eq, s.blocks_eq_nil]; omega
private lemma dropLast_sum_add_getLast {n : ℕ} (s : Composition n) (hne : s.blocks ≠ []) :
    s.blocks.dropLast.sum + s.blocks.getLast hne = n := by
  simpa [s.blocks_sum] using congrArg List.sum (List.dropLast_append_getLast hne)

/-- Increment the final block of `s : Composition n` (`1 ≤ n`) by `1`, yielding `s ⋆ 1`. -/
def compStarOne {n : ℕ} (hn : 1 ≤ n) (s : Composition n) : Composition (n + 1) where
  blocks := s.blocks.dropLast ++ [s.blocks.getLast (blocks_ne_nil_of_one_le hn s) + 1]
  blocks_pos := fun hi ↦ (List.mem_append.mp hi).elim
    (fun h ↦ s.blocks_pos (List.mem_of_mem_dropLast h))
    fun h ↦ List.mem_singleton.mp h ▸ Nat.succ_pos _
  blocks_sum := by
    have hsum := dropLast_sum_add_getLast s (blocks_ne_nil_of_one_le hn s)
    simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]; omega
/-- Block list of `compStarOne hn s`. -/
@[simp] theorem compStarOne_blocks {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (compStarOne hn s).blocks =
      s.blocks.dropLast ++ [s.blocks.getLast (by simp; omega) + 1] := by rfl
/-- `compStarOne` preserves composition length. -/
@[simp] theorem compStarOne_length {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (compStarOne hn s).length = s.length := by
  have hpos : 0 < s.blocks.length := s.length_pos_iff.mpr (by omega)
  change (compStarOne hn s).blocks.length = s.blocks.length
  rw [compStarOne_blocks, List.length_append, List.length_dropLast, List.length_singleton]
  omega
/-- `compStarOne` is injective for every `n ≥ 1`. -/
theorem compStarOne_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (compStarOne hn) := by
  intro s t h; apply Composition.ext
  have hblk : s.blocks.dropLast = t.blocks.dropLast ∧
      s.blocks.getLast (blocks_ne_nil_of_one_le hn s) =
      t.blocks.getLast (blocks_ne_nil_of_one_le hn t) := by
    simpa using congrArg Composition.blocks h
  rw [← List.dropLast_append_getLast (blocks_ne_nil_of_one_le hn s),
    ← List.dropLast_append_getLast (blocks_ne_nil_of_one_le hn t), hblk.1, hblk.2]
/-- Equality of `compStarOne` images reduces to equality of compositions. -/
@[simp] theorem compStarOne_inj {n : ℕ} (hn : 1 ≤ n) {s t : Composition n} :
    compStarOne hn s = compStarOne hn t ↔ s = t := (compStarOne_injective hn).eq_iff

/-- Append a unit block `1` at the end of `s : Composition n`, yielding `s ⋄ 1`. -/
def compDiamondOne {n : ℕ} (s : Composition n) : Composition (n + 1) where
  blocks := s.blocks ++ [1]
  blocks_pos := fun hi ↦ (List.mem_append.mp hi).elim (fun h ↦ s.blocks_pos h)
    fun h ↦ List.mem_singleton.mp h ▸ Nat.one_pos
  blocks_sum := by simp [s.blocks_sum]
/-- Block list of `compDiamondOne s`. -/
@[simp] theorem compDiamondOne_blocks {n : ℕ} (s : Composition n) :
    (compDiamondOne s).blocks = s.blocks ++ [1] := by rfl
/-- `compDiamondOne` increments composition length by `1`. -/
@[simp] theorem compDiamondOne_length {n : ℕ} (s : Composition n) :
    (compDiamondOne s).length = s.length + 1 := by
  change (compDiamondOne s).blocks.length = s.blocks.length + 1; simp
/-- `compDiamondOne` is injective for every `n`. -/
theorem compDiamondOne_injective {n : ℕ} : Function.Injective (@compDiamondOne n) := by
  intro s t h; apply Composition.ext; simpa using congrArg Composition.blocks h
/-- Equality of `compDiamondOne` images reduces to equality of compositions. -/
@[simp] theorem compDiamondOne_inj {n : ℕ} {s t : Composition n} :
    compDiamondOne s = compDiamondOne t ↔ s = t := compDiamondOne_injective.eq_iff

/-- A composition `s : Composition n` is a filled vertex when its last block exceeds `1`. -/
def IsFilledComp {n : ℕ} (s : Composition n) : Prop :=
  ∃ hne : s.blocks ≠ [], 1 < s.blocks.getLast hne
/-- Characterization of `IsFilledComp` via the final block. -/
theorem isFilledComp_iff {n : ℕ} {s : Composition n} :
    IsFilledComp s ↔ ∃ hne : s.blocks ≠ [], 1 < s.blocks.getLast hne := by rfl
/-- Decidability of `IsFilledComp`. -/
instance instDecidableIsFilledComp {n : ℕ} (s : Composition n) : Decidable (IsFilledComp s) :=
  decidable_of_iff (∃ hne : s.blocks ≠ [], 1 < s.blocks.getLast hne) isFilledComp_iff.symm
/-- Every composition of the form `compStarOne hn s` is filled. -/
@[simp] theorem isFilledComp_compStarOne {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    IsFilledComp (compStarOne hn s) := by
  rw [isFilledComp_iff]; refine ⟨blocks_ne_nil_of_one_le (by omega) _, ?_⟩
  have hpos := s.blocks_pos (List.getLast_mem (blocks_ne_nil_of_one_le hn s))
  simp only [compStarOne_blocks, List.getLast_append_singleton]; omega
/-- No composition of the form `compDiamondOne s` is filled. -/
@[simp] theorem not_isFilledComp_compDiamondOne {n : ℕ} (s : Composition n) :
    ¬ IsFilledComp (compDiamondOne s) := by
  rw [isFilledComp_iff]; rintro ⟨hne, hlt⟩
  have hlast : (compDiamondOne s).blocks.getLast hne = 1 := by simp [compDiamondOne_blocks]
  omega
/-- For `1 ≤ n`, `s : Composition n` is non-filled iff its final block equals `1`. -/
theorem not_isFilledComp_iff {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    ¬ IsFilledComp s ↔ ∃ hne : s.blocks ≠ [], s.blocks.getLast hne = 1 := by
  have hne := blocks_ne_nil_of_one_le hn s; have hge := s.one_le_blocks (List.getLast_mem hne)
  rw [isFilledComp_iff]
  exact ⟨fun hnot ↦ ⟨hne, by have : ¬ 1 < s.blocks.getLast hne := fun h ↦ hnot ⟨hne, h⟩; omega⟩,
    fun ⟨_, heq⟩ ⟨_, hlt⟩ ↦ by omega⟩

/-- Parent of `s : Composition n` (`2 ≤ n`) in the composition tree: decrement the final block
by `1` if `s` is filled, or drop its trailing `1` otherwise. -/
def compParent {n : ℕ} (hn : 2 ≤ n) (s : Composition n) : Composition (n - 1) :=
  if hs : IsFilledComp s then
    { blocks :=
        s.blocks.dropLast ++ [s.blocks.getLast (blocks_ne_nil_of_one_le (by omega) s) - 1]
      blocks_pos := fun hi ↦ (List.mem_append.mp hi).elim
        (fun h ↦ s.blocks_pos (List.mem_of_mem_dropLast h))
        fun h ↦ by rcases hs with ⟨_, hlt⟩; rw [List.mem_singleton.mp h]; omega
      blocks_sum := by
        have hsum := dropLast_sum_add_getLast s (blocks_ne_nil_of_one_le (by omega) s)
        rcases hs with ⟨_, hlt⟩
        simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero]; omega }
  else
    { blocks := s.blocks.dropLast
      blocks_pos := fun hi ↦ s.blocks_pos (List.mem_of_mem_dropLast hi)
      blocks_sum := by
        obtain ⟨hne, hlast⟩ := (not_isFilledComp_iff (by omega) s).mp hs
        have hsum := dropLast_sum_add_getLast s hne; omega }
/-- Block list of `compParent hn s` when `s` is filled. -/
theorem compParent_blocks_of_isFilledComp {n : ℕ} (hn : 2 ≤ n) {s : Composition n}
    (hs : IsFilledComp s) : (compParent hn s).blocks =
      s.blocks.dropLast ++ [s.blocks.getLast (by simp; omega) - 1] := by
  dsimp only [compParent]; split_ifs; rfl
/-- Block list of `compParent hn s` when `s` is non-filled. -/
theorem compParent_blocks_of_not_isFilledComp {n : ℕ} (hn : 2 ≤ n) {s : Composition n}
    (hs : ¬ IsFilledComp s) : (compParent hn s).blocks = s.blocks.dropLast := by
  dsimp only [compParent]; split_ifs; rfl
/-- Taking the parent of `compStarOne hn s` recovers `s`. -/
@[simp] theorem compParent_compStarOne {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    compParent (by omega) (compStarOne hn s) = s := by
  apply Composition.ext; have hne := blocks_ne_nil_of_one_le hn s
  rw [compParent_blocks_of_isFilledComp (by omega) (isFilledComp_compStarOne hn s)]
  simp only [compStarOne_blocks, List.dropLast_concat, List.getLast_append_singleton,
    Nat.add_sub_cancel, List.dropLast_append_getLast hne]
/-- Taking the parent of `compDiamondOne s` (`1 ≤ n`) recovers `s`. -/
@[simp] theorem compParent_compDiamondOne {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    compParent (by omega) (compDiamondOne s) = s := by
  apply Composition.ext
  rw [compParent_blocks_of_not_isFilledComp (by omega) (not_isFilledComp_compDiamondOne s)]
  simp [compDiamondOne_blocks]
/-- Every filled `s : Composition (n + 1)` (`1 ≤ n`) equals `compStarOne` of its parent. -/
theorem eq_compStarOne_compParent {n : ℕ} (hn : 1 ≤ n) {s : Composition (n + 1)}
    (hs : IsFilledComp s) : s = compStarOne hn (compParent (by omega) s) := by
  apply Composition.ext; have hpar := compParent_blocks_of_isFilledComp (by omega) hs
  obtain ⟨hne, hlt⟩ := isFilledComp_iff.mp hs
  have h1 : (compParent (by omega) s).blocks.getLast (by simp; omega) =
      s.blocks.getLast hne - 1 := by simp [hpar]
  rw [compStarOne_blocks, show (compParent (by omega) s).blocks.dropLast = s.blocks.dropLast by
    simp [hpar], h1, Nat.sub_add_cancel (by omega), List.dropLast_append_getLast hne]
/-- Every non-filled `s : Composition (n + 1)` (`1 ≤ n`) equals `compDiamondOne` of its
parent. -/
theorem eq_compDiamondOne_compParent {n : ℕ} (hn : 1 ≤ n) {s : Composition (n + 1)}
    (hs : ¬ IsFilledComp s) : s = compDiamondOne (compParent (by omega) s) := by
  apply Composition.ext; obtain ⟨hne, hlast⟩ := (not_isFilledComp_iff (by omega) s).mp hs
  have hcat := List.dropLast_append_getLast hne; rw [hlast] at hcat
  rw [compDiamondOne_blocks, compParent_blocks_of_not_isFilledComp (by omega) hs, hcat]
/-- Dichotomy reconstructing any `s : Composition (n + 1)` (`1 ≤ n`) from its parent. -/
theorem isFilledComp_and_eq_compStarOne_or_eq_compDiamondOne {n : ℕ} (hn : 1 ≤ n)
    (s : Composition (n + 1)) :
    (IsFilledComp s ∧ s = compStarOne hn (compParent (by omega) s)) ∨
      (¬ IsFilledComp s ∧ s = compDiamondOne (compParent (by omega) s)) := by
  by_cases hs : IsFilledComp s
  · exact Or.inl ⟨hs, eq_compStarOne_compParent hn hs⟩
  · exact Or.inr ⟨hs, eq_compDiamondOne_compParent hn hs⟩

/-- Images under `compStarOne` and `compDiamondOne` are disjoint. -/
theorem disjoint_image_compStarOne_compDiamondOne {n : ℕ} (hn : 1 ≤ n)
    (A B : Finset (Composition n)) :
    Disjoint (A.image (compStarOne hn)) (B.image compDiamondOne) := by
  rw [Finset.disjoint_left]; intro x hxA hxB
  rcases Finset.mem_image.mp hxA with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨b, _, hb⟩
  exact not_isFilledComp_compDiamondOne b (hb ▸ isFilledComp_compStarOne hn a)
/-- Recursive partition of `Composition (n + 1)` (`1 ≤ n`) into `⋆ 1` and `⋄ 1` images. -/
theorem univ_composition_succ_eq {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ : Finset (Composition (n + 1))) =
      Finset.univ.image (compStarOne hn) ∪ Finset.univ.image compDiamondOne := by
  ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
  exact (isFilledComp_and_eq_compStarOne_or_eq_compDiamondOne hn s).imp
    (fun h ↦ ⟨compParent (by omega) s, h.2.symm⟩) fun h ↦ ⟨compParent (by omega) s, h.2.symm⟩

/-! ### Length slices, cardinalities, and uniform bell-of-scales distribution -/

/-- The finite set `𝒞_n^{(k)}` of compositions of `n` having length `k`. -/
def compositionsOfLength (n k : ℕ) : Finset (Composition n) :=
  Finset.univ.filter (fun s ↦ s.length = k)
/-- Unapplied definition of `compositionsOfLength`. -/
theorem compositionsOfLength_def (n k : ℕ) :
    compositionsOfLength n k = Finset.univ.filter (fun s ↦ s.length = k) := by rfl
/-- Membership in `compositionsOfLength n k`. -/
@[simp] theorem mem_compositionsOfLength {n k : ℕ} {s : Composition n} :
    s ∈ compositionsOfLength n k ↔ s.length = k := by simp [compositionsOfLength_def]
/-- Length-`k` slice `A^{(k)}` of a set `A` of compositions of `n`. -/
def sliceByLength {n : ℕ} (A : Finset (Composition n)) (k : ℕ) : Finset (Composition n) :=
  A.filter (fun s ↦ s.length = k)
/-- Unapplied definition of `sliceByLength`. -/
theorem sliceByLength_def {n : ℕ} (A : Finset (Composition n)) (k : ℕ) :
    sliceByLength A k = A.filter (fun s ↦ s.length = k) := by rfl
/-- Membership in `sliceByLength A k`. -/
@[simp] theorem mem_sliceByLength {n k : ℕ} {A : Finset (Composition n)} {s : Composition n} :
    s ∈ sliceByLength A k ↔ s ∈ A ∧ s.length = k := by simp [sliceByLength_def]
/-- `sliceByLength A k` equals `A ∩ compositionsOfLength n k`. -/
theorem sliceByLength_eq_inter {n : ℕ} (A : Finset (Composition n)) (k : ℕ) :
    sliceByLength A k = A ∩ compositionsOfLength n k := by ext s; simp
/-- Total cardinality `#𝒞_n = 2 ^ (n - 1)` of compositions of `n`. -/
theorem card_compositions (n : ℕ) : Fintype.card (Composition n) = 2 ^ (n - 1) :=
  composition_card n

private lemma card_compositionsOfLength_succ (m r : ℕ) :
    (compositionsOfLength (m + 1) (r + 1)).card = m.choose r := by
  induction m generalizing r with
  | zero =>
    rcases r with _ | r
    · rw [show compositionsOfLength 1 1 = Finset.univ by
        ext s; have := s.length_pos_iff.mpr Nat.one_pos; have := s.length_le; simp; omega]
      simp [composition_card]
    · rw [show compositionsOfLength 1 (r + 2) = ∅ by
        ext s; have := s.length_le; simp; omega]; simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hdisj := (disjoint_image_compStarOne_compDiamondOne hm1 Finset.univ Finset.univ).mono
      (Finset.filter_subset (fun s ↦ s.length = r + 1) _)
      (Finset.filter_subset (fun s ↦ s.length = r + 1) _)
    rw [compositionsOfLength_def, univ_composition_succ_eq hm1, Finset.filter_union,
      Finset.card_union_of_disjoint hdisj, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ (compStarOne_injective hm1),
      Finset.card_image_of_injective _ compDiamondOne_injective]
    simp only [compStarOne_length, compDiamondOne_length, ← compositionsOfLength_def, ih]
    rcases r with _ | r
    · rw [show (Finset.univ.filter fun a : Composition (m + 1) ↦ a.length + 1 = 1) = ∅ by
        ext a; have := a.length_pos_iff.mpr hm1; simp]; simp
    · simp only [Nat.add_right_cancel_iff, ← compositionsOfLength_def, ih, Nat.choose_succ_succ]
      exact Nat.add_comm _ _

/-- Number `#𝒞_n^{(k)} = (n - 1).choose (k - 1)` of compositions of `n` of length `k`
for `1 ≤ k ≤ n`. -/
theorem card_compositionsOfLength {n k : ℕ} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (compositionsOfLength n k).card = (n - 1).choose (k - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  rcases Nat.exists_eq_add_of_le' hk1 with ⟨r, rfl⟩
  have hpos := Nat.choose_pos (Nat.le_of_succ_le_succ hkn)
  have h := card_compositionsOfLength_succ m r; simp only [Nat.add_sub_cancel] at *; omega

/-- Symmetric `Binomial(m, 1/2)` probability mass function on `ℕ`, assigning mass
`m.choose r / 2 ^ m` to each `r : ℕ`. -/
noncomputable def binomialHalfPMF (m : ℕ) : PMF ℕ :=
  PMF.ofFinset (fun r ↦ (m.choose r : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m) (Finset.range (m + 1))
    (by
      have hne0 : (2 : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      have hnetop : (2 : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      calc ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m
          = ((∑ r ∈ Finset.range (m + 1), m.choose r : ℕ) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul, Nat.cast_sum]
        _ = (2 : ℝ≥0∞) ^ m / (2 : ℝ≥0∞) ^ m := by
            rw [Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
        _ = 1 := ENNReal.div_self hne0 hnetop)
    fun r hr ↦ by
      simp [Nat.choose_eq_zero_of_lt (show m < r by simpa [Finset.mem_range] using hr)]
/-- Pointwise mass of `binomialHalfPMF m` at `r`. -/
@[simp] theorem binomialHalfPMF_apply (m r : ℕ) :
    binomialHalfPMF m r = (m.choose r : ℝ≥0∞) / (2 : ℝ≥0∞) ^ m := by rfl

/-- Under the uniform distribution on `Composition n` (`1 ≤ n`), `s.length - 1` has exact
distribution `binomialHalfPMF (n - 1)` (`Binomial(n - 1, 1/2)`). -/
theorem map_length_sub_one_uniform_eq_binomialHalfPMF {n : ℕ} (hn : 1 ≤ n) :
    (PMF.uniformFintype (Composition n)).map (fun s ↦ s.length - 1) =
      binomialHalfPMF (n - 1) := by
  rcases Nat.exists_eq_add_of_le' hn with ⟨m, rfl⟩
  ext r; rw [PMF.map_apply, binomialHalfPMF_apply, tsum_fintype]
  trans ∑ s ∈ compositionsOfLength (m + 1) (r + 1), PMF.uniformFintype (Composition (m + 1)) s
  · rw [compositionsOfLength_def, Finset.sum_filter]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    have := s.length_pos_iff.mpr (Nat.succ_pos m); split_ifs <;> first | rfl | omega
  · simp only [PMF.uniformFintype_apply, composition_card, Nat.add_sub_cancel, Nat.cast_pow,
      Nat.cast_ofNat, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
      card_compositionsOfLength_succ]
/-- The measure induced by `binomialHalfPMF m` equals Mathlib's
`ProbabilityTheory.binomial m (1/2)`. -/
theorem toMeasure_binomialHalfPMF (m : ℕ) :
    (binomialHalfPMF m).toMeasure = ProbabilityTheory.binomial m ⟨1 / 2, by norm_num⟩ := by
  refine MeasureTheory.Measure.ext_iff_singleton.mpr fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (MeasurableSet.singleton k), binomialHalfPMF_apply,
    ProbabilityTheory.binomial_singleton]
  by_cases hk : k ≤ m
  · have hhalf : (((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) ^ k) *
        (1 - ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ)) ^ (m - k) = ((2 : ℝ) ^ m)⁻¹ := by
      have hp : ((⟨1 / 2, by norm_num⟩ : unitInterval) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
      have hq : (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num
      rw [hp, hq, ← pow_add, Nat.add_sub_cancel' hk, inv_pow]
    rw [mul_assoc, hhalf, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (by positivity)]
    simp
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk)]
    simp
/-- Under the uniform distribution on `Composition n` (`1 ≤ n`), the measure law of
`s.length - 1` equals Mathlib's `ProbabilityTheory.binomial (n - 1) (1 / 2)`. -/
theorem toMeasure_map_length_sub_one_uniform_eq_binomial {n : ℕ} (hn : 1 ≤ n) :
    ((PMF.uniformFintype (Composition n)).map (fun s ↦ s.length - 1)).toMeasure =
      ProbabilityTheory.binomial (n - 1) ⟨1 / 2, by norm_num⟩ := by
  rw [map_length_sub_one_uniform_eq_binomialHalfPMF hn, toMeasure_binomialHalfPMF]
/-- Under the uniform distribution on `Composition n` (`1 ≤ n`), unshifted `Composition.length`
never equals `binomialHalfPMF (2 ^ (n - 1))`. -/
theorem map_length_uniform_ne_binomialHalfPMF_two_pow {n : ℕ} (hn : 1 ≤ n) :
    (PMF.uniformFintype (Composition n)).map Composition.length ≠
      binomialHalfPMF (2 ^ (n - 1)) := by
  intro h; have h0 := congrArg (fun p : PMF ℕ ↦ p 0) h
  have hlhs : ((PMF.uniformFintype (Composition n)).map Composition.length) 0 = 0 := by
    rw [PMF.map_apply, tsum_fintype]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hpos := s.length_pos_iff.mpr (by omega); simp [show 0 ≠ s.length by omega]
  have hrhs : binomialHalfPMF (2 ^ (n - 1)) 0 ≠ 0 := by
    rw [binomialHalfPMF_apply, Nat.choose_zero_right, Nat.cast_one, div_eq_mul_inv, one_mul]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  exact hrhs (hlhs ▸ h0.symm)
/-- For `2 ≤ n`, `(PMF.uniformFintype (Composition n)).map (fun s ↦ s.length - 1)` never equals
`binomialHalfPMF (2 ^ (n - 1))`. -/
theorem map_length_sub_one_uniform_ne_binomialHalfPMF_two_pow {n : ℕ} (hn : 2 ≤ n) :
    (PMF.uniformFintype (Composition n)).map (fun s ↦ s.length - 1) ≠
      binomialHalfPMF (2 ^ (n - 1)) := by
  rw [map_length_sub_one_uniform_eq_binomialHalfPMF (Nat.one_le_of_lt hn)]
  intro h; have hr := congrArg (fun p : PMF ℕ ↦ p (2 ^ (n - 1))) h
  have hlhs : binomialHalfPMF (n - 1) (2 ^ (n - 1)) = 0 := by
    rw [binomialHalfPMF_apply, Nat.choose_eq_zero_of_lt Nat.lt_two_pow_self,
      Nat.cast_zero, ENNReal.zero_div]
  have hrhs : binomialHalfPMF (2 ^ (n - 1)) (2 ^ (n - 1)) ≠ 0 := by
    rw [binomialHalfPMF_apply, Nat.choose_self, Nat.cast_one, div_eq_mul_inv, one_mul]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  exact hrhs (hlhs ▸ hr.symm)

/-! ### Canonical recursive order on compositions -/

/-- Canonical recursive ordering of `Composition n` generated from `⋆ 1` and `⋄ 1`. -/
def recursiveOrderList : (n : ℕ) → List (Composition n)
  | 0 => [Composition.ones 0]
  | 1 => [Composition.single 1 zero_lt_one]
  | n + 2 => (recursiveOrderList (n + 1)).flatMap fun s ↦
      [compStarOne (Nat.succ_pos n) s, compDiamondOne s]
/-- Base value of `recursiveOrderList` at `0`. -/
@[simp] theorem recursiveOrderList_zero : recursiveOrderList 0 = [Composition.ones 0] := by rfl
/-- Base value of `recursiveOrderList` at `1`. -/
@[simp] theorem recursiveOrderList_one :
    recursiveOrderList 1 = [Composition.single 1 zero_lt_one] := by rfl
/-- Recursive step of `recursiveOrderList` at `n + 2`. -/
@[simp] theorem recursiveOrderList_succ_succ (n : ℕ) : recursiveOrderList (n + 2) =
    (recursiveOrderList (n + 1)).flatMap fun s ↦
      [compStarOne (Nat.succ_pos n) s, compDiamondOne s] := by rfl
/-- `recursiveOrderList n` has no duplicate entries. -/
theorem nodup_recursiveOrderList : ∀ n : ℕ, (recursiveOrderList n).Nodup
  | 0 => List.nodup_singleton _
  | 1 => List.nodup_singleton _
  | n + 2 => by
      have ih := nodup_recursiveOrderList (n + 1)
      rw [recursiveOrderList_succ_succ, List.nodup_flatMap]
      refine ⟨fun s _ ↦ (List.nodup_singleton _).cons ?_, ih.imp fun {a b} hab x hx hy ↦ ?_⟩
      · simp only [List.mem_singleton]
        exact fun h ↦ not_isFilledComp_compDiamondOne s
          (h ▸ isFilledComp_compStarOne (Nat.succ_pos n) s)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with h | h
        · exact hab ((compStarOne_inj (Nat.succ_pos n)).mp h)
        · exact not_isFilledComp_compDiamondOne b
            (h ▸ isFilledComp_compStarOne (Nat.succ_pos n) a)
        · exact not_isFilledComp_compDiamondOne a
            (h.symm ▸ isFilledComp_compStarOne (Nat.succ_pos n) b)
        · exact hab (compDiamondOne_inj.mp h)
/-- Length of `recursiveOrderList n` equals `2 ^ (n - 1)`. -/
@[simp] theorem length_recursiveOrderList : ∀ n : ℕ, (recursiveOrderList n).length = 2 ^ (n - 1)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have hlen : ∀ l : List (Composition (n + 1)),
          (l.flatMap fun s ↦ [compStarOne (Nat.succ_pos n) s, compDiamondOne s]).length =
            2 * l.length := by
        intro l; induction l with
        | nil => rfl
        | cons _ _ ih' =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append,
              List.length_cons, ih']
            omega
      rw [recursiveOrderList_succ_succ, hlen, length_recursiveOrderList]
      change 2 * 2 ^ n = 2 ^ (n + 1)
      exact (pow_succ' 2 n).symm
/-- `recursiveOrderList n` is always nonempty. -/
theorem recursiveOrderList_ne_nil (n : ℕ) : recursiveOrderList n ≠ [] := by
  intro h; have hlen := length_recursiveOrderList n; rw [h, List.length_nil] at hlen
  exact absurd hlen.symm (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos (n - 1)))
/-- Every composition `s : Composition n` appears in `recursiveOrderList n`. -/
@[simp] theorem mem_recursiveOrderList : ∀ {n : ℕ} (s : Composition n), s ∈ recursiveOrderList n
  | 0, s => by
      simp [show s = Composition.ones 0 from Composition.ext (by
        rw [s.blocks_eq_nil.mpr rfl, Composition.ones_blocks, List.replicate_zero])]
  | 1, s => by
      have h1 := Fintype.card_le_one_iff.mp (composition_card 1).le s
        (Composition.single 1 zero_lt_one)
      simp [h1]
  | n + 2, s => by
      rw [recursiveOrderList_succ_succ, List.mem_flatMap]
      refine ⟨compParent (by omega) s, mem_recursiveOrderList _, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact (isFilledComp_and_eq_compStarOne_or_eq_compDiamondOne (Nat.succ_pos n) s).imp
        (fun h ↦ h.2) fun h ↦ h.2
/-- For `1 ≤ n`, the head of `recursiveOrderList n` is the monotonic scale
`Composition.single n`. -/
theorem head_recursiveOrderList : ∀ {n : ℕ} (hn : 1 ≤ n),
    (recursiveOrderList n).head (recursiveOrderList_ne_nil n) = Composition.single n (by omega)
  | 1, _ => rfl
  | n + 2, _ => by
      have ih := head_recursiveOrderList (n := n + 1) (Nat.succ_pos n)
      have hne := recursiveOrderList_ne_nil (n + 1)
      cases h : recursiveOrderList (n + 1) with
      | nil => exact absurd h hne
      | cons a tl =>
          simp only [h, List.head_cons] at ih
          simp only [recursiveOrderList_succ_succ, h, List.flatMap_cons, List.cons_append,
            List.head_cons, ih]
          apply Composition.ext; simp [compStarOne_blocks, Composition.single_blocks]
/-- The last element of `recursiveOrderList n` is the chromatic scale `Composition.ones n`. -/
theorem getLast_recursiveOrderList :
    ∀ n : ℕ, (recursiveOrderList n).getLast (recursiveOrderList_ne_nil n) = Composition.ones n
  | 0 => rfl
  | 1 => by
      simp only [recursiveOrderList_one, List.getLast_singleton]; apply Composition.ext
      simp [Composition.single_blocks, Composition.ones_blocks]
  | n + 2 => by
      have ih := getLast_recursiveOrderList (n + 1)
      have hne := recursiveOrderList_ne_nil (n + 1)
      have hpar := List.dropLast_append_getLast hne
      rw [ih] at hpar
      have hflat : recursiveOrderList (n + 2) =
          ((recursiveOrderList (n + 1)).dropLast.flatMap fun s ↦
            [compStarOne (Nat.succ_pos n) s, compDiamondOne s]) ++
          [compStarOne (Nat.succ_pos n) (Composition.ones (n + 1)),
            compDiamondOne (Composition.ones (n + 1))] := by
        conv_lhs =>
          rw [recursiveOrderList_succ_succ, ← hpar, List.flatMap_append, List.flatMap_singleton]
      have hne2 : [compStarOne (Nat.succ_pos n) (Composition.ones (n + 1)),
          compDiamondOne (Composition.ones (n + 1))] ≠ [] := List.cons_ne_nil _ _
      have hlast : [compStarOne (Nat.succ_pos n) (Composition.ones (n + 1)),
          compDiamondOne (Composition.ones (n + 1))].getLast hne2 =
            compDiamondOne (Composition.ones (n + 1)) := rfl
      simp only [hflat, List.getLast_append_of_ne_nil _ hne2, hlast]
      apply Composition.ext
      simp [compDiamondOne_blocks, Composition.ones_blocks, List.replicate_succ']
/-- For `n = 3`, `recursiveOrderList 3` lists `[3]`, `[2, 1]`, `[1, 2]`, `[1, 1, 1]`. -/
theorem recursiveOrderList_three_blocks :
    (recursiveOrderList 3).map Composition.blocks = [[3], [2, 1], [1, 2], [1, 1, 1]] := by decide

/-! ### Modes, cyclic shift action, orbit divisibility, and mode transversals -/

/-- Cyclic shift `α(n₁, ..., nₖ) = (n₂, ..., nₖ, n₁)` rotating blocks left by one step. -/
def cyclicShift {n : ℕ} (s : Composition n) : Composition n where
  blocks := s.blocks.rotate 1
  blocks_pos := fun hi ↦ s.blocks_pos (List.mem_rotate.mp hi)
  blocks_sum := by rw [(List.rotate_perm s.blocks 1).sum_eq, s.blocks_sum]
/-- Block list of `cyclicShift s`. -/
@[simp] theorem cyclicShift_blocks {n : ℕ} (s : Composition n) :
    (cyclicShift s).blocks = s.blocks.rotate 1 := by rfl
/-- `cyclicShift` preserves composition length. -/
@[simp] theorem cyclicShift_length {n : ℕ} (s : Composition n) :
    (cyclicShift s).length = s.length := by
  change (cyclicShift s).blocks.length = s.blocks.length; simp
/-- Iterating `cyclicShift` `m` times rotates `s.blocks` by `m`. -/
@[simp] theorem iterate_cyclicShift_blocks {n : ℕ} (m : ℕ) (s : Composition n) :
    ((cyclicShift^[m]) s).blocks = s.blocks.rotate m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Function.iterate_succ_apply', cyclicShift_blocks, ih, List.rotate_rotate]
/-- Iterating `cyclicShift` preserves composition length. -/
@[simp] theorem iterate_cyclicShift_length {n : ℕ} (m : ℕ) (s : Composition n) :
    ((cyclicShift^[m]) s).length = s.length := by
  change ((cyclicShift^[m]) s).blocks.length = s.blocks.length; simp
/-- Rotating `s` by `s.length` steps under `cyclicShift` returns `s`. -/
theorem iterate_length_cyclicShift {n : ℕ} (s : Composition n) :
    (cyclicShift^[s.length]) s = s := by
  apply Composition.ext; rw [iterate_cyclicShift_blocks, List.rotate_length]
private lemma iterate_max_length_one_cyclicShift {n : ℕ} (s : Composition n) :
    (cyclicShift^[max s.length 1]) s = s := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hpos
  · apply Composition.ext; simp [List.length_eq_zero_iff.mp h0]
  · rw [max_eq_left hpos, iterate_length_cyclicShift]

/-- Cyclic shift bundled as a permutation `Equiv.Perm (Composition n)`. -/
def cyclicShiftPerm (n : ℕ) : Equiv.Perm (Composition n) where
  toFun := cyclicShift
  invFun s := (cyclicShift^[s.length - 1]) s
  left_inv s := by
    dsimp only; rcases Nat.eq_zero_or_pos s.length with h0 | hpos
    · apply Composition.ext; simp [List.length_eq_zero_iff.mp h0]
    · have hlen : (s.length - 1).succ = s.length := by omega
      rw [cyclicShift_length, ← Function.iterate_succ_apply cyclicShift (s.length - 1) s,
        hlen, iterate_length_cyclicShift]
  right_inv s := by
    dsimp only; rcases Nat.eq_zero_or_pos s.length with h0 | hpos
    · apply Composition.ext; simp [List.length_eq_zero_iff.mp h0]
    · have hlen : (s.length - 1).succ = s.length := by omega
      rw [← Function.iterate_succ_apply' cyclicShift (s.length - 1) s,
        hlen, iterate_length_cyclicShift]
/-- Evaluation of `cyclicShiftPerm n` on `s`. -/
@[simp] theorem cyclicShiftPerm_apply {n : ℕ} (s : Composition n) :
    cyclicShiftPerm n s = cyclicShift s := by rfl
/-- Natural-number powers of `cyclicShiftPerm n` agree with iterates of `cyclicShift`. -/
@[simp] theorem cyclicShiftPerm_pow_apply {n : ℕ} (m : ℕ) (s : Composition n) :
    (cyclicShiftPerm n ^ m) s = (cyclicShift^[m]) s :=
  Equiv.Perm.coe_pow (cyclicShiftPerm n) m ▸ rfl

/-- Mode orbit `𝒪_α(s)` of `s : Composition n` under the cyclic shift action. -/
def modeOrbit {n : ℕ} (s : Composition n) : Finset (Composition n) :=
  (Finset.range (max s.length 1)).image (fun m ↦ (cyclicShift^[m]) s)
/-- Unapplied definition of `modeOrbit`. -/
theorem modeOrbit_def {n : ℕ} (s : Composition n) :
    modeOrbit s = (Finset.range (max s.length 1)).image (fun m ↦ (cyclicShift^[m]) s) := by rfl
/-- Membership in `modeOrbit s` iff reachable by a `ℕ`-iterate of `cyclicShift`. -/
theorem mem_modeOrbit_iff_exists_nat {n : ℕ} {s t : Composition n} :
    t ∈ modeOrbit s ↔ ∃ m : ℕ, (cyclicShift^[m]) s = t := by
  rw [modeOrbit_def, Finset.mem_image]
  refine ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ?_⟩; subst hm
  have hL : 0 < max s.length 1 := lt_max_of_lt_right Nat.one_pos
  have hper : Function.IsPeriodicPt cyclicShift (max s.length 1) s :=
    iterate_max_length_one_cyclicShift s
  exact ⟨m % max s.length 1, Finset.mem_range.mpr (Nat.mod_lt m hL), hper.iterate_mod_apply m⟩
private lemma exists_nat_iterate_symm {n : ℕ} {s t : Composition n}
    (h : ∃ m : ℕ, (cyclicShift^[m]) s = t) : ∃ m : ℕ, (cyclicShift^[m]) t = s := by
  rcases h with ⟨m, rfl⟩; let L := max s.length 1
  have hL : 0 < L := lt_max_of_lt_right Nat.one_pos
  have hper : Function.IsPeriodicPt cyclicShift L s := iterate_max_length_one_cyclicShift s
  refine ⟨L - m % L, ?_⟩
  rw [← hper.iterate_mod_apply m, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt m hL))]; exact hper
/-- Membership in `modeOrbit s` iff reachable by a `ℤ`-power of `cyclicShiftPerm n`. -/
theorem mem_modeOrbit_iff_exists_zpow {n : ℕ} {s t : Composition n} :
    t ∈ modeOrbit s ↔ ∃ m : ℤ, (cyclicShiftPerm n ^ m) s = t := by
  rw [mem_modeOrbit_iff_exists_nat]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨(m : ℤ), by simpa [zpow_natCast] using hm⟩, ?_⟩
  rintro ⟨k | k, hm⟩
  · exact ⟨k, by simpa [Int.ofNat_eq_natCast, zpow_natCast] using hm⟩
  · rw [Int.negSucc_eq, zpow_neg, Equiv.Perm.inv_def] at hm
    have hinv := ((Equiv.symm_apply_eq (cyclicShiftPerm n ^ (k + 1))).mp hm).symm
    exact exists_nat_iterate_symm ⟨k + 1, by simpa using hinv⟩
/-- Every composition belongs to its own mode orbit. -/
@[simp] theorem self_mem_modeOrbit {n : ℕ} (s : Composition n) : s ∈ modeOrbit s :=
  mem_modeOrbit_iff_exists_nat.mpr ⟨0, rfl⟩
/-- Symmetry of the mode-orbit relation. -/
theorem mem_modeOrbit_comm {n : ℕ} {s t : Composition n} :
    t ∈ modeOrbit s ↔ s ∈ modeOrbit t := by
  simp only [mem_modeOrbit_iff_exists_nat]
  exact ⟨exists_nat_iterate_symm, exists_nat_iterate_symm⟩
/-- If `t ∈ modeOrbit s`, then `modeOrbit t = modeOrbit s`. -/
theorem modeOrbit_eq_of_mem {n : ℕ} {s t : Composition n} (h : t ∈ modeOrbit s) :
    modeOrbit t = modeOrbit s := by
  have htrans : ∀ {x y z : Composition n}, x ∈ modeOrbit y → y ∈ modeOrbit z →
      x ∈ modeOrbit z := fun hxy hyz ↦ by
    rcases mem_modeOrbit_iff_exists_nat.mp hxy with ⟨a, rfl⟩
    rcases mem_modeOrbit_iff_exists_nat.mp hyz with ⟨b, rfl⟩
    exact mem_modeOrbit_iff_exists_nat.mpr ⟨a + b, Function.iterate_add_apply _ a b _⟩
  ext u; exact ⟨fun hu ↦ htrans hu h, fun hu ↦ htrans hu (mem_modeOrbit_comm.mp h)⟩
/-- All modes in `modeOrbit s` have the same length as `s`. -/
theorem length_eq_of_mem_modeOrbit {n : ℕ} {s t : Composition n} (h : t ∈ modeOrbit s) :
    t.length = s.length := by
  rcases mem_modeOrbit_iff_exists_nat.mp h with ⟨m, rfl⟩; exact iterate_cyclicShift_length m s
/-- For `1 ≤ n`, `#𝒪_α(s)` equals the minimal period of `s` under `cyclicShift`. -/
theorem card_modeOrbit_eq_minimalPeriod {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (modeOrbit s).card = Function.minimalPeriod cyclicShift s := by
  have hs_pos : 0 < s.length := s.length_pos_iff.mpr (by omega)
  have hs_per : Function.IsPeriodicPt cyclicShift s.length s := iterate_length_cyclicShift s
  let p := Function.minimalPeriod cyclicShift s
  have hp_pos : 0 < p := hs_per.minimalPeriod_pos hs_pos
  have horb : modeOrbit s = (Finset.range p).image (fun m ↦ (cyclicShift^[m]) s) := by
    ext t; rw [mem_modeOrbit_iff_exists_nat, Finset.mem_image]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m % p, Finset.mem_range.mpr (Nat.mod_lt m hp_pos),
        hm ▸ Function.iterate_mod_minimalPeriod_eq⟩, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩
  rw [horb, Finset.card_image_of_injOn, Finset.card_range]
  exact fun a ha b hb hab ↦ (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)).mp hab
/-- For `1 ≤ n`, the size `#𝒪_α(s)` of the mode orbit of `s` divides `s.length`. -/
theorem card_modeOrbit_dvd_length {n : ℕ} (hn : 1 ≤ n) (s : Composition n) :
    (modeOrbit s).card ∣ s.length := by
  have hs_per : Function.IsPeriodicPt cyclicShift s.length s := iterate_length_cyclicShift s
  rw [card_modeOrbit_eq_minimalPeriod hn s]; exact hs_per.minimalPeriod_dvd

/-- `T` is a mode transversal of `A ⊆ 𝒞_n` when every element of `T` belongs to the mode orbit
of some element of `A` and every `s ∈ A` meets `T` in a unique mode representative. -/
def IsModeTransversal {n : ℕ} (A T : Finset (Composition n)) : Prop :=
  (∀ t ∈ T, ∃ s ∈ A, t ∈ modeOrbit s) ∧ (∀ s ∈ A, ∃! t, t ∈ T ∧ t ∈ modeOrbit s)
/-- Unfolding characterization of `IsModeTransversal`. -/
theorem isModeTransversal_iff {n : ℕ} {A T : Finset (Composition n)} :
    IsModeTransversal A T ↔
      (∀ t ∈ T, ∃ s ∈ A, t ∈ modeOrbit s) ∧ (∀ s ∈ A, ∃! t, t ∈ T ∧ t ∈ modeOrbit s) := by rfl
/-- Transversal dimension `t(A)`, the number of distinct mode orbits meeting `A`. -/
def transversalDim {n : ℕ} (A : Finset (Composition n)) : ℕ := (A.image modeOrbit).card
/-- Unapplied definition of `transversalDim`. -/
theorem transversalDim_def {n : ℕ} (A : Finset (Composition n)) :
    transversalDim A = (A.image modeOrbit).card := by rfl
/-- Every finite subset `A` of compositions admits a mode transversal `T ⊆ A`. -/
theorem exists_modeTransversal_subset {n : ℕ} (A : Finset (Composition n)) :
    ∃ T ⊆ A, IsModeTransversal A T := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.refl ∅, by simp [isModeTransversal_iff]⟩
  | insert a B haB ih =>
      rcases ih with ⟨T, hTB, hT⟩
      by_cases hex : ∃ b ∈ B, a ∈ modeOrbit b
      · refine ⟨T, hTB.trans (Finset.subset_insert a B),
          fun t ht ↦ let ⟨s, hsB, hts⟩ := hT.1 t ht; ⟨s, Finset.mem_insert_of_mem hsB, hts⟩, ?_⟩
        intro s hs; rcases Finset.mem_insert.mp hs with hs_eq | hsB
        · rcases hex with ⟨b, hbB, hab⟩; rw [hs_eq, modeOrbit_eq_of_mem hab]; exact hT.2 b hbB
        · exact hT.2 s hsB
      · refine ⟨insert a T, Finset.insert_subset_insert a hTB, ?_, ?_⟩
        · intro t ht; rcases Finset.mem_insert.mp ht with ht_eq | htT
          · exact ⟨a, Finset.mem_insert_self a B, ht_eq ▸ self_mem_modeOrbit a⟩
          · rcases hT.1 t htT with ⟨s, hsB, hts⟩; exact ⟨s, Finset.mem_insert_of_mem hsB, hts⟩
        · intro s hs; rcases Finset.mem_insert.mp hs with hs_eq | hsB
          · rw [hs_eq]; refine ⟨a, ⟨Finset.mem_insert_self a T, self_mem_modeOrbit a⟩, ?_⟩
            rintro t ⟨ht, hta⟩; rcases Finset.mem_insert.mp ht with ht_eq | htT
            · exact ht_eq
            · rcases hT.1 t htT with ⟨b, hbB, htb⟩
              have hab : a ∈ modeOrbit b := by
                rw [← modeOrbit_eq_of_mem htb, modeOrbit_eq_of_mem hta]
                exact self_mem_modeOrbit a
              exact absurd ⟨b, hbB, hab⟩ hex
          · rcases hT.2 s hsB with ⟨t₀, ⟨ht₀T, ht₀s⟩, huniq⟩
            refine ⟨t₀, ⟨Finset.mem_insert_of_mem ht₀T, ht₀s⟩, ?_⟩
            rintro t ⟨ht, hts⟩; rcases Finset.mem_insert.mp ht with ht_eq | htT
            · exact absurd ⟨s, hsB, ht_eq ▸ hts⟩ hex
            · exact huniq t ⟨htT, hts⟩
/-- Every mode transversal `T` of `A` has cardinality equal to `transversalDim A`. -/
theorem IsModeTransversal.card_eq_transversalDim {n : ℕ} {A T : Finset (Composition n)}
    (hT : IsModeTransversal A T) : T.card = transversalDim A := by
  rw [transversalDim_def]; refine Finset.card_bij (fun t _ ↦ modeOrbit t) ?_ ?_ ?_
  · intro t ht; rcases hT.1 t ht with ⟨s, hsA, hts⟩
    rw [modeOrbit_eq_of_mem hts]; exact Finset.mem_image_of_mem modeOrbit hsA
  · intro t₁ ht₁ t₂ ht₂ horb; rcases hT.1 t₁ ht₁ with ⟨s, hsA, ht₁s⟩
    have ht₂s : t₂ ∈ modeOrbit s := by
      rw [← modeOrbit_eq_of_mem ht₁s, horb]; exact self_mem_modeOrbit t₂
    rcases hT.2 s hsA with ⟨t₀, _, huniq⟩
    exact (huniq t₁ ⟨ht₁, ht₁s⟩).trans (huniq t₂ ⟨ht₂, ht₂s⟩).symm
  · intro O hO; rcases Finset.mem_image.mp hO with ⟨s, hsA, rfl⟩
    rcases hT.2 s hsA with ⟨t, ⟨htT, hts⟩, _⟩; exact ⟨t, htT, modeOrbit_eq_of_mem hts⟩
/-- The transversal dimension `transversalDim A` is positive if and only if `A` is nonempty. -/
theorem transversalDim_pos_iff {n : ℕ} {A : Finset (Composition n)} :
    0 < transversalDim A ↔ A.Nonempty := by
  rw [transversalDim_def, Finset.card_pos, Finset.image_nonempty]

end Papers.arxiv_2507_00071
