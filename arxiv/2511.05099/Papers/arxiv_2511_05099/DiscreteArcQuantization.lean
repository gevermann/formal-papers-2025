module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Roychowdhury, "Optimal
   Quantization on Spherical Surfaces: Continuous and Discrete Models -- A Beginner-Friendly
   Expository Study", arXiv:2511.05099, https://arxiv.org/abs/2511.05099. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05099.MeasureScalingAndDirac

/-!
# Discrete Uniform Quantization on Geodesic Arcs (Section 6.2)

Formalization of Section 6.2 (`subsec:discrete`: Definition 6.2.1, Lemma 6.2.2
`\label{lem:block-mid}`, Theorem 6.2.3 `\label{thm:discrete-arc}`, and Remark 6.2.4) of Mrinal
Kanti Roychowdhury, *Optimal Quantization on Spherical Surfaces: Continuous and Discrete Models --
A Beginner-Friendly Expository Study* (`arXiv:2511.05099`, staged TeX dated 2025-12-24), verified
with standard Lean axioms.

## Main declarations

* **Contiguous partitions (Definition 6.2.1)**: `IsContiguousPartition`, `contiguousBlock`,
  `card_contiguousBlock`, `sum_card_contiguousBlock`, `pairwiseDisjoint_contiguousBlock`,
  `biUnion_contiguousBlock`.
* **One-block squared-distance midpoint lemma (Lemma 6.2.2)**: `blockSqObj`,
  `blockSqObj_eq_add_sq`, `blockSqObj_midpoint_le`, `blockSqObj_eq_midpoint_iff`,
  `blockSqObj_midpoint_odd`, `blockSqObj_midpoint_even`, `blockSqObj_midpoint_eq_cubic`,
  `erratum_lem_block_mid_even`.
* **Discrete-spacing bound, discrete convexity, and optimal balanced partitions**:
  `finset_sum_sq_sub_ge`, `discreteCubicCost`, `discreteCubicCost_convex`,
  `sum_discreteCubicCost_ge`, `canonicalBalancedPartition`,
  `isContiguousPartition_canonicalBalancedPartition`, `canonicalBalancedPartition_block_size`.
* **Discrete-uniform arc optimality and error (Theorem 6.2.3 & Remark 6.2.4)**:
  `balancedArcCodebook`, `thm_discrete_arc_grid`, `thm_discrete_arc`, `thm_discrete_arc_closed`,
  `thm_discrete_arc_multiple`, `thm_discrete_arc_closed_multiple`, `thm_discrete_arc_tendsto`,
  `thm_discrete_arc_closed_tendsto`, `thm_discrete_arc_of_le_card`,
  `thm_discrete_arc_closed_of_le_card`.

## Source correspondence

* **Definition 6.2.1**: `IsContiguousPartition`, `contiguousBlock`, `sum_card_contiguousBlock`,
  `pairwiseDisjoint_contiguousBlock`, `biUnion_contiguousBlock`.
* **Lemma 6.2.2**: `blockSqObj`, `blockSqObj_eq_add_sq`,
  `blockSqObj_midpoint_le`, `blockSqObj_eq_midpoint_iff`, `blockSqObj_midpoint_odd`,
  `blockSqObj_midpoint_even`, `erratum_lem_block_mid_even`.
* **Theorem 6.2.3(i)–(ii)**: `thm_discrete_arc`,
  `thm_discrete_arc_closed`, `thm_discrete_arc_multiple`, `thm_discrete_arc_closed_multiple`,
  `thm_discrete_arc_tendsto`, `thm_discrete_arc_closed_tendsto`.
* **Remark 6.2.4**: `thm_discrete_arc_of_le_card`, `thm_discrete_arc_closed_of_le_card`.

## Formalization Notes

* **Lemma 6.2.2 (`\label{lem:block-mid}`, line 1156)**: For a contiguous block of even cardinality
  `j - i = 2 * (k + 1)`, the squared-distance objective `a ↦ ∑ ℓ ∈ Ico i j, (x₀ + ℓ * Δ - a) ^ 2`
  is strictly convex in `a` (`Δ > 0`), so its unique minimizer is the midpoint
  `a* = x₀ + (i + k + 1 / 2) * Δ` rather than every point in the middle segment
  `[x₀ + (i + k) * Δ, x₀ + (i + k + 1) * Δ]` (`erratum_lem_block_mid_even`).
* **Theorem 6.2.3(ii) (line 1169)**: See also `erratum_thm_discrete_arc_nine_three` in
  `WorkedExamples.lean`; `thm_discrete_arc_multiple` establishes the exact endpoint-inclusive
  error `((q ^ 2 - 1) * L ^ 2) / (12 * (n * q - 1) ^ 2)` alongside the step-`L / m` formula
  `((q ^ 2 - 1) * L ^ 2) / (12 * n ^ 2 * q ^ 2)` in `thm_discrete_arc_closed_multiple`.
-/

public section
noncomputable section

namespace Papers.arxiv_2511_05099

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

/-! ### 1. Definition 6.2.1: Contiguous Partitions -/

/-- **Definition 6.2.1 (Contiguous `n`-partition)**: boundary indices `b : ℕ → ℕ` partition
`{0, ..., m - 1}` into `n` contiguous blocks `Finset.Ico (b k) (b (k + 1))` (`k : Fin n`) when
`b 0 = 0`, `b n = m`, and `Monotone b`. -/
def IsContiguousPartition (m n : ℕ) (b : ℕ → ℕ) : Prop :=
  b 0 = 0 ∧ b n = m ∧ Monotone b

theorem isContiguousPartition_def (m n : ℕ) (b : ℕ → ℕ) :
    IsContiguousPartition m n b = (b 0 = 0 ∧ b n = m ∧ Monotone b) := (rfl)

@[simp, grind =]
theorem isContiguousPartition_iff {m n : ℕ} {b : ℕ → ℕ} :
    IsContiguousPartition m n b ↔ b 0 = 0 ∧ b n = m ∧ Monotone b := Iff.rfl

/-- The `k`-th contiguous index block `Finset.Ico (b k) (b (k + 1))` determined by `b : ℕ → ℕ`. -/
def contiguousBlock (b : ℕ → ℕ) (k : ℕ) : Finset ℕ :=
  Finset.Ico (b k) (b (k + 1))

theorem contiguousBlock_def (b : ℕ → ℕ) (k : ℕ) :
    contiguousBlock b k = Finset.Ico (b k) (b (k + 1)) := (rfl)

@[simp, grind =]
theorem mem_contiguousBlock_iff {b : ℕ → ℕ} {k x : ℕ} :
    x ∈ contiguousBlock b k ↔ b k ≤ x ∧ x < b (k + 1) := by
  rw [contiguousBlock_def, Finset.mem_Ico]

@[simp, grind =]
theorem card_contiguousBlock (b : ℕ → ℕ) (k : ℕ) :
    (contiguousBlock b k).card = b (k + 1) - b k := by
  rw [contiguousBlock_def, Nat.card_Ico]

/-- Every boundary index `b k` (`k ≤ n`) of a contiguous `n`-partition of `m` is at most `m`. -/
theorem IsContiguousPartition.le_total {m n : ℕ} {b : ℕ → ℕ} (hb : IsContiguousPartition m n b)
    {k : ℕ} (hk : k ≤ n) : b k ≤ m :=
  hb.2.1 ▸ hb.2.2 hk

/-- The block sizes `b (k + 1) - b k` of a contiguous `n`-partition of `m` sum to `m`. -/
theorem IsContiguousPartition.sum_block_sizes {m n : ℕ} {b : ℕ → ℕ}
    (hb : IsContiguousPartition m n b) :
    ∑ k : Fin n, (b ((k : ℕ) + 1) - b k) = m := by
  have hsum : ∀ r : ℕ, r ≤ n → ∑ k ∈ Finset.range r, (b (k + 1) - b k) = b r - b 0 := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih (Nat.le_of_succ_le hr)]
      have h0r : b 0 ≤ b r := hb.2.2 (Nat.zero_le r)
      have hrr : b r ≤ b (r + 1) := hb.2.2 (Nat.le_succ r)
      omega
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ b (k + 1) - b k), hsum n le_rfl, hb.1, hb.2.1,
    Nat.sub_zero]

/-- The cardinalities of the blocks `contiguousBlock b k` (`k : Fin n`) sum to `m`. -/
theorem IsContiguousPartition.sum_card_contiguousBlock {m n : ℕ} {b : ℕ → ℕ}
    (hb : IsContiguousPartition m n b) :
    ∑ k : Fin n, (contiguousBlock b k).card = m := by
  simp_rw [card_contiguousBlock]
  exact hb.sum_block_sizes

/-- Distinct blocks of a contiguous partition are pairwise disjoint. -/
theorem IsContiguousPartition.pairwiseDisjoint_contiguousBlock {m n : ℕ} {b : ℕ → ℕ}
    (hb : IsContiguousPartition m n b) :
    (Set.univ : Set (Fin n)).PairwiseDisjoint fun k : Fin n ↦ contiguousBlock b k := by
  intro k₁ _ k₂ _ hne
  change Disjoint (contiguousBlock b k₁) (contiguousBlock b k₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_contiguousBlock_iff] at hx₁ hx₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hle : b ((k₁ : ℕ) + 1) ≤ b k₂ := hb.2.2 (Nat.succ_le_of_lt hlt)
    omega
  · have hle : b ((k₂ : ℕ) + 1) ≤ b k₁ := hb.2.2 (Nat.succ_le_of_lt hgt)
    omega

/-- The union of the `n` blocks of a contiguous `n`-partition of `m` equals `Finset.range m`. -/
theorem IsContiguousPartition.biUnion_contiguousBlock {m n : ℕ} {b : ℕ → ℕ}
    (hb : IsContiguousPartition m n b) :
    Finset.univ.biUnion (fun k : Fin n ↦ contiguousBlock b k) = Finset.range m := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_contiguousBlock_iff,
    Finset.mem_range]
  constructor
  · rintro ⟨k, _, hxk⟩
    exact lt_of_lt_of_le hxk (hb.le_total (Nat.succ_le_of_lt k.isLt))
  · intro hxm
    have hb0 : b 0 ≤ x := by rw [hb.1]; exact Nat.zero_le x
    have hbn : x < b n := by rw [hb.2.1]; exact hxm
    have hex : ∀ r : ℕ, b 0 ≤ x → x < b r → ∃ k < r, b k ≤ x ∧ x < b (k + 1) := by
      intro r h0 hr
      induction r with
      | zero => omega
      | succ r ih =>
        by_cases hxr : x < b r
        · obtain ⟨k, hkr, hk⟩ := ih hxr
          exact ⟨k, Nat.lt_succ_of_lt hkr, hk⟩
        · exact ⟨r, Nat.lt_succ_self r, Nat.not_lt.1 hxr, hr⟩
    obtain ⟨k, hkn, hk⟩ := hex n hb0 hbn
    exact ⟨⟨k, hkn⟩, hk⟩

/-! ### 2. Lemma 6.2.2 (`lem:block-mid`): One-Block Squared-Distance Midpoint -/

/-- Squared-distance objective `∑ ℓ ∈ Finset.Ico i j, (x₀ + ℓ * Δ - a) ^ 2` for a contiguous
block `Finset.Ico i j` of equally spaced points `x_ℓ = x₀ + ℓ * Δ`. -/
def blockSqObj (x₀ Δ : ℝ) (i j : ℕ) (a : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.Ico i j, (x₀ + (ℓ : ℝ) * Δ - a) ^ 2

theorem blockSqObj_def (x₀ Δ : ℝ) (i j : ℕ) (a : ℝ) :
    blockSqObj x₀ Δ i j a = ∑ ℓ ∈ Finset.Ico i j, (x₀ + (ℓ : ℝ) * Δ - a) ^ 2 := (rfl)

private lemma two_mul_sum_Ico_natCast {i j : ℕ} (hij : i ≤ j) :
    2 * ∑ ℓ ∈ Finset.Ico i j, (ℓ : ℝ) = ((j - i : ℕ) : ℝ) * ((i : ℝ) + (j : ℝ) - 1) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction s with
  | zero => simp
  | succ s ih =>
    have hnotmem : i + s ∉ Finset.Ico i (i + s) := by simp
    rw [show i + (s + 1) = (i + s) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
      mul_add, ih (by omega)]
    have hsub1 : (i + s - i : ℕ) = s := by omega
    have hsub2 : (i + s + 1 - i : ℕ) = s + 1 := by omega
    rw [hsub1, hsub2]
    push_cast
    ring

private lemma sum_Ico_sub_midpoint_eq_zero (x₀ Δ : ℝ) {i j : ℕ} (hij : i ≤ j) :
    ∑ ℓ ∈ Finset.Ico i j,
      (x₀ + (ℓ : ℝ) * Δ - (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ)) = 0 := by
  have hrew : ∀ ℓ : ℕ,
      x₀ + (ℓ : ℝ) * Δ - (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ) =
        ((ℓ : ℝ) - ((i : ℝ) + (j : ℝ) - 1) / 2) * Δ := fun ℓ ↦ by ring
  simp_rw [hrew, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul]
  have hsum := two_mul_sum_Ico_natCast hij
  have hzero : (∑ ℓ ∈ Finset.Ico i j, (ℓ : ℝ)) -
      ((j - i : ℕ) : ℝ) * (((i : ℝ) + (j : ℝ) - 1) / 2) = 0 := by linarith
  rw [hzero, zero_mul]

/-- **Lemma 6.2.2 (Steiner / bias-variance identity for a discrete block)**: for `i ≤ j`,
`blockSqObj x₀ Δ i j a` decomposes orthogonally around `a* = x₀ + ((i + j - 1) / 2) * Δ`. -/
theorem blockSqObj_eq_add_sq (x₀ Δ : ℝ) {i j : ℕ} (hij : i ≤ j) (a : ℝ) :
    blockSqObj x₀ Δ i j a =
      blockSqObj x₀ Δ i j (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ) +
        ((j - i : ℕ) : ℝ) * (a - (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ)) ^ 2 := by
  set a₀ : ℝ := x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ
  have hexp : ∀ ℓ : ℕ,
      (x₀ + (ℓ : ℝ) * Δ - a) ^ 2 =
        (x₀ + (ℓ : ℝ) * Δ - a₀) ^ 2 +
          2 * (x₀ + (ℓ : ℝ) * Δ - a₀) * (a₀ - a) + (a - a₀) ^ 2 := fun ℓ ↦ by ring
  rw [blockSqObj_def, blockSqObj_def]
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  rw [sum_Ico_sub_midpoint_eq_zero x₀ Δ hij]
  ring

/-- **Lemma 6.2.2 (Global optimality of the block midpoint)**: for `i ≤ j`, `a*` minimizes
`blockSqObj x₀ Δ i j` over all `a : ℝ`. -/
theorem blockSqObj_midpoint_le (x₀ Δ : ℝ) {i j : ℕ} (hij : i ≤ j) (a : ℝ) :
    blockSqObj x₀ Δ i j (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ) ≤ blockSqObj x₀ Δ i j a := by
  rw [blockSqObj_eq_add_sq x₀ Δ hij a]
  have hnonneg :
      0 ≤ ((j - i : ℕ) : ℝ) * (a - (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ)) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith

/-- **Lemma 6.2.2 (Uniqueness of the block midpoint minimizer)**: for a nonempty block `i < j`,
`a` minimizes `blockSqObj x₀ Δ i j` if and only if `a = x₀ + ((i + j - 1) / 2) * Δ`. -/
theorem blockSqObj_eq_midpoint_iff (x₀ Δ : ℝ) {i j : ℕ} (hij : i < j) (a : ℝ) :
    blockSqObj x₀ Δ i j a = blockSqObj x₀ Δ i j (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ) ↔
      a = x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ := by
  rw [blockSqObj_eq_add_sq x₀ Δ hij.le a]
  have hpos : (0 : ℝ) < ((j - i : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.sub_pos_of_lt hij)
  constructor
  · intro heq
    have hmul :
        ((j - i : ℕ) : ℝ) * (a - (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ)) ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.1 hmul with h0 | hsq
    · exact absurd h0 hpos.ne'
    · exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · intro ha
    rw [ha, sub_self, sq, mul_zero, mul_zero, add_zero]

/-- **Lemma 6.2.2 (Odd-cardinality parity case)**: if `j - i = 2 * k + 1`, the unique minimizer
`x₀ + ((i + j - 1) / 2) * Δ` equals the central data point `x₀ + (i + k) * Δ` with
`i + k ∈ Finset.Ico i j`. -/
theorem blockSqObj_midpoint_odd (x₀ Δ : ℝ) {i j k : ℕ} (hodd : j - i = 2 * k + 1) :
    x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ = x₀ + ((i + k : ℕ) : ℝ) * Δ ∧
      i + k ∈ Finset.Ico i j := by
  have hj : j = i + (2 * k + 1) := by omega
  refine ⟨?_, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
  rw [hj]
  push_cast
  ring

/-- **Lemma 6.2.2 (Even-cardinality parity case)**: if `j - i = 2 * (k + 1)`, the unique minimizer
`x₀ + ((i + j - 1) / 2) * Δ` equals the midpoint `x₀ + (i + k + 1 / 2) * Δ` of the middle
segment between indices `i + k` and `i + k + 1`, and any other point `a ≠ a*` in that middle
segment gives strictly larger objective `blockSqObj x₀ Δ i j a* < blockSqObj x₀ Δ i j a`. -/
theorem blockSqObj_midpoint_even (x₀ Δ : ℝ) {i j k : ℕ} (heven : j - i = 2 * (k + 1)) :
    let aStar := x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ
    aStar = x₀ + ((i + k : ℝ) + 1 / 2) * Δ ∧
      aStar =
        (1 / 2 : ℝ) *
          ((x₀ + ((i + k : ℕ) : ℝ) * Δ) + (x₀ + ((i + k + 1 : ℕ) : ℝ) * Δ)) ∧
      (0 ≤ Δ → aStar ∈ Set.Icc (x₀ + ((i + k : ℕ) : ℝ) * Δ)
        (x₀ + ((i + k + 1 : ℕ) : ℝ) * Δ)) ∧
      ∀ a ∈ Set.Icc (x₀ + ((i + k : ℕ) : ℝ) * Δ) (x₀ + ((i + k + 1 : ℕ) : ℝ) * Δ),
        a ≠ aStar → blockSqObj x₀ Δ i j aStar < blockSqObj x₀ Δ i j a := by
  intro aStar
  have hj : j = i + 2 * (k + 1) := by omega
  have ha1 : aStar = x₀ + ((i + k : ℝ) + 1 / 2) * Δ := by
    dsimp only [aStar]; rw [hj]; push_cast; ring
  have ha2 : aStar =
      (1 / 2 : ℝ) * ((x₀ + ((i + k : ℕ) : ℝ) * Δ) + (x₀ + ((i + k + 1 : ℕ) : ℝ) * Δ)) := by
    rw [ha1]; push_cast; ring
  refine ⟨ha1, ha2, fun hΔ ↦ ⟨?_, ?_⟩, fun a _ hne ↦ ?_⟩
  · rw [ha1]; push_cast; nlinarith
  · rw [ha1]; push_cast; nlinarith
  · have hij : i < j := by omega
    have hle := blockSqObj_midpoint_le x₀ Δ hij.le a
    have hneq : blockSqObj x₀ Δ i j a ≠ blockSqObj x₀ Δ i j aStar :=
      fun heq ↦ hne ((blockSqObj_eq_midpoint_iff x₀ Δ hij a).1 heq)
    exact lt_of_le_of_ne hle hneq.symm

/-- **Erratum witness for Lemma 6.2.2 (`\label{lem:block-mid}`, line 1156)**: for `i = 0, j = 2`
(even cardinality `2`) and `0 < Δ`, the midpoint `a* = x₀ + (1 / 2) * Δ` achieves
`blockSqObj x₀ Δ 0 2 a* = Δ ^ 2 / 2`, whereas the middle-segment endpoint
`x₀ ∈ Set.Icc x₀ (x₀ + Δ)` has strictly larger objective `blockSqObj x₀ Δ 0 2 x₀ = Δ ^ 2`. -/
theorem erratum_lem_block_mid_even (x₀ : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    x₀ ∈ Set.Icc (x₀ + ((0 : ℕ) : ℝ) * Δ) (x₀ + ((1 : ℕ) : ℝ) * Δ) ∧
      blockSqObj x₀ Δ 0 2 (x₀ + (1 / 2) * Δ) = Δ ^ 2 / 2 ∧
      blockSqObj x₀ Δ 0 2 x₀ = Δ ^ 2 ∧
      blockSqObj x₀ Δ 0 2 (x₀ + (1 / 2) * Δ) < blockSqObj x₀ Δ 0 2 x₀ := by
  have hIco : Finset.Ico 0 2 = ({0, 1} : Finset ℕ) := by decide
  have hmid : blockSqObj x₀ Δ 0 2 (x₀ + (1 / 2) * Δ) = Δ ^ 2 / 2 := by
    rw [blockSqObj_def, hIco, Finset.sum_pair (by decide)]
    norm_num
    ring
  have hend : blockSqObj x₀ Δ 0 2 x₀ = Δ ^ 2 := by
    rw [blockSqObj_def, hIco, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨⟨by simp, by simp [hΔ.le]⟩, hmid, hend, ?_⟩
  rw [hmid, hend]
  nlinarith [sq_pos_of_pos hΔ]

/-- Exact closed form of `blockSqObj` at the block midpoint: for `i ≤ j` and `s = j - i`,
`blockSqObj x₀ Δ i j a* = Δ ^ 2 * (s * (s ^ 2 - 1) / 12)`. -/
theorem blockSqObj_midpoint_eq_cubic (x₀ Δ : ℝ) {i j : ℕ} (hij : i ≤ j) :
    blockSqObj x₀ Δ i j (x₀ + (((i : ℝ) + (j : ℝ) - 1) / 2) * Δ) =
      Δ ^ 2 * ((((j - i : ℕ) : ℝ) * (((j - i : ℕ) : ℝ) ^ 2 - 1)) / 12) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction s with
  | zero =>
    rw [add_zero, Nat.sub_self, blockSqObj_def, Finset.Ico_self, Finset.sum_empty]
    simp
  | succ s ih =>
    rw [show i + (s + 1) = (i + s) + 1 by omega]
    have hstep := blockSqObj_eq_add_sq x₀ Δ (by omega : i ≤ i + s)
      (x₀ + (((i : ℝ) + (((i + s) + 1 : ℕ) : ℝ) - 1) / 2) * Δ)
    rw [blockSqObj_def, Finset.sum_Ico_succ_top (by omega), ← blockSqObj_def, hstep, ih (by omega)]
    have hsub1 : (i + s - i : ℕ) = s := by omega
    have hsub2 : ((i + s) + 1 - i : ℕ) = s + 1 := by omega
    rw [hsub1, hsub2]
    push_cast
    ring

/-! ### 3. Discrete-Spacing Lower Bound and Discrete Cubic Convexity -/

private lemma sum_sq_sub_le_two_card_mul_sum_sq {ι : Type*} (S : Finset ι) (g : ι → ℝ) (c : ℝ) :
    ∑ i ∈ S, ∑ j ∈ S, (g i - g j) ^ 2 ≤ 2 * (S.card : ℝ) * ∑ i ∈ S, (g i - c) ^ 2 := by
  have hexp : ∀ i j : ι,
      (g i - g j) ^ 2 = (g i - c) ^ 2 - 2 * (g i - c) * (g j - c) + (g j - c) ^ 2 :=
    fun i j ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum]
  have hcross : ∑ i ∈ S, 2 * (g i - c) * ∑ j ∈ S, (g j - c) =
      2 * (∑ i ∈ S, (g i - c)) ^ 2 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [hcross]
  nlinarith [sq_nonneg (∑ i ∈ S, (g i - c))]

private lemma fin_sum_sq_sub_eq (s : ℕ) :
    ∑ a : Fin s, ∑ b : Fin s, ((a : ℝ) - (b : ℝ)) ^ 2 =
      (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 := by
  induction s with
  | zero => simp
  | succ s ih =>
    simp_rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, sub_self, sq, mul_zero, add_zero,
      Finset.sum_add_distrib]
    have hsymm :
        (∑ a : Fin s, ((a : ℝ) - (s : ℝ)) * ((a : ℝ) - (s : ℝ))) +
          ∑ b : Fin s, ((s : ℝ) - (b : ℝ)) * ((s : ℝ) - (b : ℝ)) =
        2 * blockSqObj 0 1 0 s (s : ℝ) := by
      rw [blockSqObj_def, Nat.Ico_zero_eq_range,
        ← Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ (0 + (a : ℝ) * 1 - (s : ℝ)) ^ 2)]
      have hcomm :
          ∑ b : Fin s, ((s : ℝ) - (b : ℝ)) * ((s : ℝ) - (b : ℝ)) =
            ∑ a : Fin s, ((a : ℝ) - (s : ℝ)) * ((a : ℝ) - (s : ℝ)) :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      rw [hcomm, ← two_mul]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hblock :
        blockSqObj 0 1 0 s (s : ℝ) =
          (s : ℝ) * ((s : ℝ) ^ 2 - 1) / 12 + (s : ℝ) * (((s : ℝ) + 1) / 2) ^ 2 := by
      have h1 := blockSqObj_eq_add_sq 0 1 (Nat.zero_le s) (s : ℝ)
      have h2 := blockSqObj_midpoint_eq_cubic 0 1 (Nat.zero_le s)
      simp only [Nat.sub_zero, Nat.cast_zero, zero_add, one_pow, one_mul] at h1 h2
      rw [h1, h2]
      ring
    have hinner :
        (∑ x : Fin s, ∑ x_1 : Fin s, ((x : ℝ) - (x_1 : ℝ)) * ((x : ℝ) - (x_1 : ℝ))) =
          (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 := by
      simpa only [sq] using ih
    linarith [show ((s + 1 : ℕ) : ℝ) ^ 2 * (((s + 1 : ℕ) : ℝ) ^ 2 - 1) / 6 =
        (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 +
          2 * ((s : ℝ) * ((s : ℝ) ^ 2 - 1) / 12 + (s : ℝ) * (((s : ℝ) + 1) / 2) ^ 2) by
      push_cast; ring]

private lemma fin_subset_sum_sq_ge {m : ℕ} (S : Finset (Fin m)) (c : ℝ) :
    (S.card : ℝ) * ((S.card : ℝ) ^ 2 - 1) / 12 ≤ ∑ ℓ ∈ S, ((ℓ : ℝ) - c) ^ 2 := by
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · obtain rfl := Finset.card_eq_zero.1 h0
    simp
  · set s : ℕ := S.card
    let e : Fin s ≃o S := S.orderIsoOfFin rfl
    have he_diff : ∀ a b : Fin s,
        ((a : ℝ) - (b : ℝ)) ^ 2 ≤ (((e a : Fin m) : ℝ) - ((e b : Fin m) : ℝ)) ^ 2 := by
      have hmono : ∀ a b : Fin s,
          a ≤ b → (b : ℕ) - (a : ℕ) ≤ ((e b : Fin m) : ℕ) - ((e a : Fin m) : ℕ) := by
        intro a b hab
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.1 hab)
        induction k generalizing b with
        | zero =>
          simp only [add_zero] at hk
          have : a = b := Fin.ext hk.symm
          subst this
          simp
        | succ k ih =>
          have hb_pos : 0 < (b : ℕ) := by omega
          let b' : Fin s := ⟨(b : ℕ) - 1, by omega⟩
          have hab' : a ≤ b' := Fin.le_iff_val_le_val.2 (by dsimp [b']; omega)
          have hb'b : b' < b := Fin.lt_def.2 (by dsimp [b']; omega)
          have heb'b : ((e b' : Fin m) : ℕ) < ((e b : Fin m) : ℕ) :=
            Fin.lt_def.1 (e.strictMono hb'b)
          have heab' : ((e a : Fin m) : ℕ) ≤ ((e b' : Fin m) : ℕ) :=
            Fin.le_iff_val_le_val.1 (e.monotone hab')
          have hb'_succ : (b' : ℕ) + 1 = (b : ℕ) := by dsimp [b']; omega
          have hih := ih b' hab' (by omega)
          omega
      intro a b
      rcases le_total a b with hab | hba
      · have hle := hmono a b hab
        have ha_le : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hab)
        have hea_le : ((e a : Fin m) : ℝ) ≤ ((e b : Fin m) : ℝ) :=
          Nat.cast_le.2 (Fin.le_iff_val_le_val.1 (e.monotone hab))
        have hsub : (b : ℝ) - (a : ℝ) ≤ ((e b : Fin m) : ℝ) - ((e a : Fin m) : ℝ) := by
          have hcast : (((b : ℕ) - (a : ℕ) : ℕ) : ℝ) ≤
              ((((e b : Fin m) : ℕ) - ((e a : Fin m) : ℕ) : ℕ) : ℝ) := Nat.cast_le.2 hle
          rwa [Nat.cast_sub (Fin.le_iff_val_le_val.1 hab),
            Nat.cast_sub (Fin.le_iff_val_le_val.1 (e.monotone hab))] at hcast
        nlinarith
      · have hle := hmono b a hba
        have hb_le : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.2 (Fin.le_iff_val_le_val.1 hba)
        have heb_le : ((e b : Fin m) : ℝ) ≤ ((e a : Fin m) : ℝ) :=
          Nat.cast_le.2 (Fin.le_iff_val_le_val.1 (e.monotone hba))
        have hsub : (a : ℝ) - (b : ℝ) ≤ ((e a : Fin m) : ℝ) - ((e b : Fin m) : ℝ) := by
          have hcast : (((a : ℕ) - (b : ℕ) : ℕ) : ℝ) ≤
              ((((e a : Fin m) : ℕ) - ((e b : Fin m) : ℕ) : ℕ) : ℝ) := Nat.cast_le.2 hle
          rwa [Nat.cast_sub (Fin.le_iff_val_le_val.1 hba),
            Nat.cast_sub (Fin.le_iff_val_le_val.1 (e.monotone hba))] at hcast
        nlinarith
    have hpair_ge : (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 - 1) / 6 ≤
        ∑ i ∈ S, ∑ j ∈ S, ((i : ℝ) - (j : ℝ)) ^ 2 := by
      have hreindex : ∑ i ∈ S, ∑ j ∈ S, ((i : ℝ) - (j : ℝ)) ^ 2 =
          ∑ a : Fin s, ∑ b : Fin s, (((e a : Fin m) : ℝ) - ((e b : Fin m) : ℝ)) ^ 2 := by
        rw [← Finset.sum_coe_sort S, ← Fintype.sum_equiv e.toEquiv]
        intro a
        rw [← Finset.sum_coe_sort S, ← Fintype.sum_equiv e.toEquiv]
        intro b
        rfl
      rw [hreindex, ← fin_sum_sq_sub_eq s]
      exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ he_diff a b
    have hdouble := sum_sq_sub_le_two_card_mul_sum_sq S (fun i : Fin m ↦ (i : ℝ)) c
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.2 hpos
    rw [div_le_iff₀ (by norm_num)]
    nlinarith

/-- **Discrete-spacing squared-distance lower bound**: for any subset `S : Finset (Fin m)` and
any center `c : ℝ`, `∑ ℓ ∈ S, (x₀ + ℓ * Δ - c) ^ 2 ≥ Δ ^ 2 * (|S| * (|S| ^ 2 - 1) / 12)`. -/
theorem finset_sum_sq_sub_ge (x₀ Δ : ℝ) {m : ℕ} (S : Finset (Fin m)) (c : ℝ) :
    Δ ^ 2 * ((S.card : ℝ) * ((S.card : ℝ) ^ 2 - 1) / 12) ≤
      ∑ ℓ ∈ S, (x₀ + (ℓ : ℝ) * Δ - c) ^ 2 := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · have hrew : ∀ ℓ : Fin m,
        (x₀ + (ℓ : ℝ) * Δ - c) ^ 2 = Δ ^ 2 * ((ℓ : ℝ) - (c - x₀) / Δ) ^ 2 := fun ℓ ↦ by
      field_simp
      ring
    simp_rw [hrew, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fin_subset_sum_sq_ge S ((c - x₀) / Δ)) (sq_nonneg Δ)

/-- The discrete cubic block-cost function `φ(s) = s * (s ^ 2 - 1)`. -/
def discreteCubicCost (s : ℕ) : ℝ :=
  (s : ℝ) * ((s : ℝ) ^ 2 - 1)

theorem discreteCubicCost_def (s : ℕ) :
    discreteCubicCost s = (s : ℝ) * ((s : ℝ) ^ 2 - 1) := (rfl)

@[simp]
theorem discreteCubicCost_zero : discreteCubicCost 0 = 0 := by simp [discreteCubicCost_def]

@[simp]
theorem discreteCubicCost_one : discreteCubicCost 1 = 0 := by simp [discreteCubicCost_def]

/-- **Discrete convexity of `φ(s) = s * (s ^ 2 - 1)`**: `φ(s + 2) + φ(s) ≥ 2 * φ(s + 1)`. -/
theorem discreteCubicCost_convex (s : ℕ) :
    2 * discreteCubicCost (s + 1) ≤ discreteCubicCost (s + 2) + discreteCubicCost s := by
  simp only [discreteCubicCost_def]
  push_cast
  have hpos : (0 : ℝ) ≤ 6 * ((s : ℝ) + 1) := by positivity
  linarith [show ((s : ℝ) + 2) * (((s : ℝ) + 2) ^ 2 - 1) + (s : ℝ) * ((s : ℝ) ^ 2 - 1) -
      2 * (((s : ℝ) + 1) * (((s : ℝ) + 1) ^ 2 - 1)) = 6 * ((s : ℝ) + 1) by ring]

private lemma discreteCubicCost_ge_tangent (t q : ℕ) :
    discreteCubicCost q + 3 * (q : ℝ) * ((q : ℝ) + 1) * ((t : ℝ) - (q : ℝ)) ≤
      discreteCubicCost t ∧
      (discreteCubicCost t =
        discreteCubicCost q + 3 * (q : ℝ) * ((q : ℝ) + 1) * ((t : ℝ) - (q : ℝ)) ↔
        t = q ∨ t = q + 1) := by
  have hid : discreteCubicCost t -
      (discreteCubicCost q + 3 * (q : ℝ) * ((q : ℝ) + 1) * ((t : ℝ) - (q : ℝ))) =
      ((t : ℝ) - (q : ℝ)) * ((t : ℝ) - ((q : ℝ) + 1)) * ((t : ℝ) + 2 * (q : ℝ) + 1) := by
    simp only [discreteCubicCost_def]; ring
  have hpos3 : (0 : ℝ) < (t : ℝ) + 2 * (q : ℝ) + 1 := by positivity
  have hprod : 0 ≤ ((t : ℝ) - (q : ℝ)) * ((t : ℝ) - ((q : ℝ) + 1)) := by
    rcases le_or_gt t q with hle | hgt
    · have htq : (t : ℝ) ≤ (q : ℝ) := Nat.cast_le.2 hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hq1t : (q : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast hgt
      exact mul_nonneg (by linarith) (by linarith)
  refine ⟨by linarith [mul_nonneg hprod hpos3.le], ?_⟩
  rw [← sub_eq_zero, hid]
  constructor
  · intro hz
    rcases mul_eq_zero.1 hz with h12 | h3
    · rcases mul_eq_zero.1 h12 with h1 | h2
      · left; exact Nat.cast_injective (sub_eq_zero.1 h1)
      · right; apply Nat.cast_injective (R := ℝ); push_cast; linarith
    · exact absurd h3 hpos3.ne'
  · rintro (rfl | rfl) <;> simp

/-- **Global optimality of balanced block sizes**: for any `n`-tuple `s : Fin n → ℕ` summing to
`m`, `∑ k : Fin n, φ(s k)` is bounded below by `(n - m % n) * φ(m / n) + (m % n) * φ(m / n + 1)`,
with equality if and only if every `s k ∈ {m / n, m / n + 1}`. -/
theorem sum_discreteCubicCost_ge {m n : ℕ} (s : Fin n → ℕ) (hsum : ∑ k : Fin n, s k = m) :
    ((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
        ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1) ≤
      ∑ k : Fin n, discreteCubicCost (s k) ∧
      (∑ k : Fin n, discreteCubicCost (s k) =
        ((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
          ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1) ↔
        ∀ k : Fin n, s k = m / n ∨ s k = m / n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hm : m = 0 := by simpa using hsum.symm
    subst hm
    simp
  · set q : ℕ := m / n
    set r : ℕ := m % n
    have hqr : n * q + r = m := Nat.div_add_mod m n
    have hrn : r ≤ n := (Nat.mod_lt m hn).le
    have hsumR : ∑ k : Fin n, (s k : ℝ) = (n : ℝ) * (q : ℝ) + (r : ℝ) := by
      have h1 : (∑ k : Fin n, (s k : ℝ)) = (m : ℝ) := by exact_mod_cast hsum
      have h2 : (n : ℝ) * (q : ℝ) + (r : ℝ) = (m : ℝ) := by exact_mod_cast hqr
      linarith
    have hbase : ((n - r : ℕ) : ℝ) * discreteCubicCost q + (r : ℝ) * discreteCubicCost (q + 1) =
        ∑ k : Fin n,
          (discreteCubicCost q + 3 * (q : ℝ) * ((q : ℝ) + 1) * ((s k : ℝ) - (q : ℝ))) := by
      have hdiff : discreteCubicCost (q + 1) - discreteCubicCost q =
          3 * (q : ℝ) * ((q : ℝ) + 1) := by
        simp only [discreteCubicCost_def]; push_cast; ring
      rw [Nat.cast_sub hrn, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumR]
      linarith [show ((n : ℝ) - (r : ℝ)) * discreteCubicCost q +
          (r : ℝ) * discreteCubicCost (q + 1) -
          ((n : ℝ) * discreteCubicCost q +
            3 * (q : ℝ) * ((q : ℝ) + 1) * ((n : ℝ) * (q : ℝ) + (r : ℝ) - (n : ℝ) * (q : ℝ))) =
          0 by rw [← hdiff]; ring]
    rw [hbase]
    refine ⟨Finset.sum_le_sum fun k _ ↦ (discreteCubicCost_ge_tangent (s k) q).1, ?_⟩
    rw [eq_comm, Finset.sum_eq_sum_iff_of_le fun k _ ↦ (discreteCubicCost_ge_tangent (s k) q).1]
    exact ⟨fun h k ↦ ((discreteCubicCost_ge_tangent (s k) q).2).1 (h k (Finset.mem_univ k)).symm,
      fun h k _ ↦ (((discreteCubicCost_ge_tangent (s k) q).2).2 (h k)).symm⟩

/-- Canonical balanced contiguous `n`-partition `b(k) = k * (m / n) + min k (m % n)` of `m`. -/
def canonicalBalancedPartition (m n : ℕ) (k : ℕ) : ℕ :=
  k * (m / n) + min k (m % n)

theorem canonicalBalancedPartition_def (m n k : ℕ) :
    canonicalBalancedPartition m n k = k * (m / n) + min k (m % n) := (rfl)

/-- For `1 ≤ n`, `canonicalBalancedPartition m n` is a valid contiguous `n`-partition of `m`. -/
theorem isContiguousPartition_canonicalBalancedPartition (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    IsContiguousPartition m n (canonicalBalancedPartition m n) := by
  refine ⟨by simp [canonicalBalancedPartition_def], ?_, fun a b hab ↦ ?_⟩
  · have hmod : m % n < n := Nat.mod_lt m hn
    rw [canonicalBalancedPartition_def, min_eq_right hmod.le, Nat.div_add_mod]
  · exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (min_le_min_right _ hab)

/-- Every block of `canonicalBalancedPartition m n` (`k < n`) has size `m / n` or `m / n + 1`. -/
theorem canonicalBalancedPartition_block_size (m : ℕ) {n k : ℕ} (hk : k < n) :
    canonicalBalancedPartition m n (k + 1) - canonicalBalancedPartition m n k =
      m / n ∨
      canonicalBalancedPartition m n (k + 1) - canonicalBalancedPartition m n k = m / n + 1 := by
  have hmod : m % n < n := Nat.mod_lt m (lt_of_le_of_lt (Nat.zero_le k) hk)
  by_cases hkr : k < m % n
  · right
    have h1 : min (k + 1) (m % n) = k + 1 := min_eq_left (Nat.succ_le_of_lt hkr)
    have h2 : min k (m % n) = k := min_eq_left hkr.le
    dsimp only [canonicalBalancedPartition]
    rw [h1, h2, Nat.add_mul, one_mul]
    generalize k * (m / n) = x
    generalize m / n = q
    omega
  · left
    have h1 : min (k + 1) (m % n) = m % n := min_eq_right (by omega)
    have h2 : min k (m % n) = m % n := min_eq_right (by omega)
    dsimp only [canonicalBalancedPartition]
    rw [h1, h2, Nat.add_mul, one_mul]
    generalize k * (m / n) = x
    generalize m / n = q
    omega

/-! ### 4. Theorem 6.2.3 and Remark 6.2.4: Optimal Codebooks and Error on Discrete Arcs -/

/-- The codebook of block midpoints associated with `canonicalBalancedPartition m n` at step `Δ`. -/
def balancedArcCodebook (m n : ℕ) (Δ : ℝ) : Finset ℝ :=
  Finset.univ.image fun k : Fin n ↦
    (((canonicalBalancedPartition m n k : ℝ) +
      (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) - 1) / 2) * Δ

theorem balancedArcCodebook_def (m n : ℕ) (Δ : ℝ) :
    balancedArcCodebook m n Δ =
      Finset.univ.image fun k : Fin n ↦
        (((canonicalBalancedPartition m n k : ℝ) +
          (canonicalBalancedPartition m n ((k : ℕ) + 1) : ℝ) - 1) / 2) * Δ := (rfl)

/-- **General discrete uniform grid optimality (Theorem 6.2.3)**: for `1 ≤ n ≤ m` and step `Δ`,
the balanced contiguous `n`-partition midpoints `balancedArcCodebook m n Δ` form an optimal
`n`-codebook for the uniform discrete measure on `{i * Δ : i < m}`, with exact quantization error
`(Δ ^ 2 / (12 * m)) * ((n - m % n) * φ(m / n) + (m % n) * φ(m / n + 1))`. -/
theorem thm_discrete_arc_grid {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) (Δ : ℝ) :
    let P : Measure ℝ :=
      (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * Δ)
    let α : Finset ℝ := balancedArcCodebook m n Δ
    let optVal : ℝ :=
      Δ ^ 2 *
        (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
          ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) /
        (12 * (m : ℝ))
    ProbabilityTheory.IsOptimalNMeans n P α ∧ ProbabilityTheory.quantizationError n P = optVal := by
  classical
  intro P α optVal
  have hm_pos : 0 < m := lt_of_lt_of_le hn hnm
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
  have hP_rew : P = ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac ((i : ℝ) * Δ) := by
    dsimp only [P]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_inv_of_pos hmR_pos, one_div]
  have hdist_formula : ∀ (γ : Finset ℝ) (hγ : γ.Nonempty),
      ProbabilityTheory.distortionError P γ =
        (1 / (m : ℝ)) * ∑ i : Fin m, pointSetDist γ hγ ((i : ℝ) * Δ) ^ 2 := by
    intro γ hγ
    rw [hP_rew, distortionError_finset_dirac _ _ (fun _ _ ↦ by positivity) _ γ hγ,
      ← Finset.mul_sum]
  have hα_ne : α.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact Finset.univ_nonempty.image _
  have hα_card : α.card ≤ n :=
    Finset.card_image_le.trans (by simp)
  let b : ℕ → ℕ := canonicalBalancedPartition m n
  have hb : IsContiguousPartition m n b := isContiguousPartition_canonicalBalancedPartition m hn
  let c : Fin n → ℝ := fun k ↦
    (((b k : ℝ) + (b ((k : ℕ) + 1) : ℝ) - 1) / 2) * Δ
  have hc_mem : ∀ k : Fin n, c k ∈ α := fun k ↦
    Finset.mem_image.2 ⟨k, Finset.mem_univ k, rfl⟩
  have hopt_sum :
      ∑ k : Fin n, discreteCubicCost (b ((k : ℕ) + 1) - b k) =
        ((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
          ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1) :=
    ((sum_discreteCubicCost_ge (fun k : Fin n ↦ b ((k : ℕ) + 1) - b k) hb.sum_block_sizes).2).2
      fun k ↦ canonicalBalancedPartition_block_size m k.isLt
  have hα_le : ProbabilityTheory.distortionError P α ≤ optVal := by
    rw [hdist_formula α hα_ne]
    let B : Fin n → Finset (Fin m) := fun k ↦
      Finset.univ.filter fun i : Fin m ↦ (i : ℕ) ∈ contiguousBlock b k
    have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint B := by
      intro k₁ _ k₂ _ hne
      change Disjoint (B k₁) (B k₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact Finset.disjoint_left.1
        (hb.pairwiseDisjoint_contiguousBlock (Set.mem_univ k₁) (Set.mem_univ k₂) hne) hi₁ hi₂
    have hunion : Finset.univ.biUnion B = (Finset.univ : Finset (Fin m)) := by
      ext i
      simp only [B, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
      have hi_mem : (i : ℕ) ∈ Finset.univ.biUnion (fun k : Fin n ↦ contiguousBlock b k) := by
        rw [hb.biUnion_contiguousBlock, Finset.mem_range]
        exact i.isLt
      simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using hi_mem
    have hsum_part : ∑ i : Fin m, pointSetDist α hα_ne ((i : ℝ) * Δ) ^ 2 =
        ∑ k : Fin n, ∑ i ∈ B k, pointSetDist α hα_ne ((i : ℝ) * Δ) ^ 2 := by
      rw [← hunion, Finset.sum_biUnion fun k₁ _ k₂ _ hne ↦ hdisj (Set.mem_univ k₁)
        (Set.mem_univ k₂) hne]
    have hblock_le : ∀ k : Fin n,
        ∑ i ∈ B k, pointSetDist α hα_ne ((i : ℝ) * Δ) ^ 2 ≤
          Δ ^ 2 * (discreteCubicCost (b ((k : ℕ) + 1) - b k) / 12) := by
      intro k
      have hpt : ∀ i ∈ B k,
          pointSetDist α hα_ne ((i : ℝ) * Δ) ^ 2 ≤ (0 + (i : ℝ) * Δ - c k) ^ 2 := by
        intro i _
        have hle := pointSetDist_le hα_ne (hc_mem k) ((i : ℝ) * Δ)
        have hsq : pointSetDist α hα_ne ((i : ℝ) * Δ) ^ 2 ≤ dist ((i : ℝ) * Δ) (c k) ^ 2 :=
          pow_le_pow_left₀ (pointSetDist_nonneg hα_ne _) hle 2
        rw [Real.dist_eq, sq_abs] at hsq
        exact hsq.trans_eq (by ring)
      have hmap : ∑ i ∈ B k, (0 + (i : ℝ) * Δ - c k) ^ 2 =
          blockSqObj 0 Δ (b k) (b ((k : ℕ) + 1)) (c k) := by
        rw [blockSqObj_def, ← contiguousBlock_def]
        refine Finset.sum_bij (fun (i : Fin m) _ ↦ (i : ℕ))
          (fun i hi ↦ (Finset.mem_filter.1 hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun x hx ↦ ?_)
          (fun _ _ ↦ rfl)
        have hxm : x < m := lt_of_lt_of_le (mem_contiguousBlock_iff.1 hx).2
          (hb.le_total (Nat.succ_le_of_lt k.isLt))
        exact ⟨⟨x, hxm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
      have hmid := blockSqObj_midpoint_eq_cubic 0 Δ (hb.2.2 (Nat.le_succ (k : ℕ)))
      rw [zero_add] at hmid
      refine (Finset.sum_le_sum hpt).trans (hmap.trans_le (le_of_eq ?_))
      rw [hmid, discreteCubicCost_def]
    rw [hsum_part]
    have htot := (Finset.sum_le_sum fun k _ ↦ hblock_le k).trans_eq <| by
      rw [← Finset.mul_sum, ← Finset.sum_div, hopt_sum]
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    refine hmul.trans_eq ?_
    dsimp only [optVal]
    ring
  have hlower : ∀ (γ : Finset ℝ) (hγ : γ.Nonempty),
      γ.card ≤ n → optVal ≤ ProbabilityTheory.distortionError P γ := by
    intro γ hγ hcard
    rw [hdist_formula γ hγ]
    choose f hf_mem hf_eq using fun i : Fin m ↦ exists_mem_pointSetDist_eq hγ ((i : ℝ) * Δ)
    let S : ℝ → Finset (Fin m) := fun d ↦ Finset.univ.filter fun i : Fin m ↦ f i = d
    have hpart : ∑ i : Fin m, pointSetDist γ hγ ((i : ℝ) * Δ) ^ 2 =
        ∑ d ∈ γ, ∑ i ∈ S d, dist ((i : ℝ) * Δ) d ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := γ) (fun i _ ↦ hf_mem i)]
      simp_rw [hf_eq]
      refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.1 hi).2]
    have hcard_sum : ∑ d ∈ γ, (S d).card = m := by
      have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := γ)
        (fun i _ ↦ hf_mem i)
      simpa [S] using h.symm
    let eγ : γ ↪ Fin n :=
      (Fintype.equivFin γ).toEmbedding.trans
        (Fin.castLEEmb (by simpa only [Fintype.card_coe] using hcard))
    let T : Fin n → Finset (Fin m) := fun k ↦
      if hk : ∃ x : γ, eγ x = k then S (Classical.choose hk).1 else ∅
    have hT_sum : ∑ k : Fin n, (T k).card = m := by
      have hbij : ∑ x : γ, (T (eγ x)).card = ∑ k : Fin n, (T k).card := by
        refine Finset.sum_of_injOn eγ eγ.injective.injOn (fun _ _ ↦ Finset.mem_univ _)
          (fun k _ hnot ↦ ?_) (fun _ _ ↦ rfl)
        have hno : ¬ ∃ x : γ, eγ x = k := by
          rintro ⟨x, rfl⟩
          exact hnot ⟨x, Finset.mem_univ x, rfl⟩
        dsimp only [T]
        split_ifs
        simp
      rw [← hbij]
      have heq_S : ∑ x : γ, (T (eγ x)).card = ∑ d ∈ γ, (S d).card := by
        rw [← Finset.sum_coe_sort γ]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hex : ∃ y : γ, eγ y = eγ x := ⟨x, rfl⟩
        dsimp only [T]
        split_ifs
        rw [eγ.injective (Classical.choose_spec hex)]
      rw [heq_S, hcard_sum]
    have hT_cost : ∑ k : Fin n, discreteCubicCost (T k).card =
        ∑ d ∈ γ, discreteCubicCost (S d).card := by
      have hbij : ∑ x : γ, discreteCubicCost (T (eγ x)).card =
          ∑ k : Fin n, discreteCubicCost (T k).card := by
        refine Finset.sum_of_injOn eγ eγ.injective.injOn (fun _ _ ↦ Finset.mem_univ _)
          (fun k _ hnot ↦ ?_) (fun _ _ ↦ rfl)
        have hno : ¬ ∃ x : γ, eγ x = k := by
          rintro ⟨x, rfl⟩
          exact hnot ⟨x, Finset.mem_univ x, rfl⟩
        dsimp only [T]
        split_ifs
        simp
      rw [← hbij, ← Finset.sum_coe_sort γ]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hex : ∃ y : γ, eγ y = eγ x := ⟨x, rfl⟩
      dsimp only [T]
      split_ifs
      rw [eγ.injective (Classical.choose_spec hex)]
    have hcost_ge := (sum_discreteCubicCost_ge (fun k : Fin n ↦ (T k).card) hT_sum).1
    rw [hT_cost] at hcost_ge
    have hfiber : ∀ d ∈ γ,
        Δ ^ 2 * (discreteCubicCost (S d).card / 12) ≤ ∑ i ∈ S d, dist ((i : ℝ) * Δ) d ^ 2 := by
      intro d _
      have hrew : ∀ i : Fin m, dist ((i : ℝ) * Δ) d ^ 2 = (0 + (i : ℝ) * Δ - d) ^ 2 := fun i ↦ by
        rw [Real.dist_eq, sq_abs, zero_add]
      simp_rw [hrew]
      exact finset_sum_sq_sub_ge 0 Δ (S d) d
    have hsum_ge :
        Δ ^ 2 *
          (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
            ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) / 12 ≤
        ∑ i : Fin m, pointSetDist γ hγ ((i : ℝ) * Δ) ^ 2 := by
      rw [hpart]
      refine le_trans ?_ (Finset.sum_le_sum hfiber)
      rw [← Finset.mul_sum, ← Finset.sum_div]
      have hdiv : (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
            ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) / 12 ≤
          (∑ d ∈ γ, discreteCubicCost (S d).card) / 12 :=
        div_le_div_of_nonneg_right hcost_ge (by norm_num)
      exact (mul_le_mul_of_nonneg_left hdiv (sq_nonneg Δ)).trans_eq' (by ring)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    refine le_trans ?_ hmul
    dsimp only [optVal]
    exact le_of_eq (by ring)
  have hq : ProbabilityTheory.quantizationError n P = optVal := by
    rw [← quantErrorOrder_two_eq_quantizationError]
    refine le_antisymm ?_ ((le_quantErrorOrder_iff hn).2 fun γ hγ hcard ↦ ?_)
    · rw [quantErrorOrder_two_eq_quantizationError]
      exact (ProbabilityTheory.quantizationError_le_distortionError hα_ne hα_card).trans_eq
        (le_antisymm hα_le (hlower α hα_ne hα_card))
    · rw [distortionOrder_two_eq_distortionError]
      exact hlower γ hγ hcard
  exact ⟨ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
    ⟨hα_ne, hα_card, (le_antisymm hα_le (hlower α hα_ne hα_card)).trans hq.symm⟩, hq⟩

/-- **Theorem 6.2.3(i) (Endpoint-inclusive discrete-uniform arc)**: for `2 ≤ m`, `1 ≤ n ≤ m`, and
`0 < L` with spacing `Δ = L / (m - 1)`, `0 < Δ` and the midpoints
`balancedArcCodebook m n (L / (m - 1))` of the canonical balanced contiguous `n`-partition form an
optimal `n`-codebook for `discreteUniformArc m L`. -/
theorem thm_discrete_arc {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hnm : n ≤ m) {L : ℝ} (hL : 0 < L) :
    let Δ : ℝ := L / ((m : ℝ) - 1)
    0 < Δ ∧
      ProbabilityTheory.IsOptimalNMeans n (discreteUniformArc m L)
        (balancedArcCodebook m n Δ) ∧
      ProbabilityTheory.quantizationError n (discreteUniformArc m L) =
        Δ ^ 2 *
          (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
            ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) /
          (12 * (m : ℝ)) := by
  intro Δ
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have heq : discreteUniformArc m L =
      (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * Δ) := by
    rw [discreteUniformArc_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Δ]
    rw [mul_div_assoc']
  refine ⟨div_pos hL hm1_pos, ?_⟩
  simpa only [heq] using thm_discrete_arc_grid hn hnm Δ

/-- **Theorem 6.2.3(i) (Closed-circle-step discrete-uniform arc)**: for `1 ≤ n ≤ m` and `0 < L`
with spacing `Δ = L / m`, `0 < Δ` and the midpoints `balancedArcCodebook m n (L / m)` of the
canonical balanced contiguous `n`-partition form an optimal `n`-codebook for
`discreteUniformArcClosed m L`. -/
theorem thm_discrete_arc_closed {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {L : ℝ} (hL : 0 < L) :
    let Δ : ℝ := L / (m : ℝ)
    0 < Δ ∧
      ProbabilityTheory.IsOptimalNMeans n (discreteUniformArcClosed m L)
        (balancedArcCodebook m n Δ) ∧
      ProbabilityTheory.quantizationError n (discreteUniformArcClosed m L) =
        Δ ^ 2 *
          (((n - m % n : ℕ) : ℝ) * discreteCubicCost (m / n) +
            ((m % n : ℕ) : ℝ) * discreteCubicCost (m / n + 1)) /
          (12 * (m : ℝ)) := by
  intro Δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le hn hnm)
  have heq : discreteUniformArcClosed m L =
      (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * Δ) := by
    rw [discreteUniformArcClosed_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [Δ]
    rw [mul_div_assoc']
  refine ⟨div_pos hL hm_pos, ?_⟩
  simpa only [heq] using thm_discrete_arc_grid hn hnm Δ

/-- **Theorem 6.2.3(ii) (Exact error when `m = n * q`, closed-circle step `L / m`)**: for
`1 ≤ n`, `1 ≤ q`, and `0 < L`,
`ProbabilityTheory.quantizationError n (discreteUniformArcClosed (n * q) L)` equals both the
paper's centered quadratic sum `(1 / m) * n * ∑_{k=0}^{q-1} ((k - (q - 1) / 2) * L / m) ^ 2` and
`((q ^ 2 - 1) * L ^ 2) / (12 * n ^ 2 * q ^ 2)`. -/
theorem thm_discrete_arc_closed_multiple {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) {L : ℝ} (hL : 0 < L) :
    let m : ℕ := n * q
    ProbabilityTheory.quantizationError n (discreteUniformArcClosed m L) =
        (1 / (m : ℝ)) * (n : ℝ) *
          ∑ k ∈ Finset.range q, (((k : ℝ) - ((q : ℝ) - 1) / 2) * L / (m : ℝ)) ^ 2 ∧
      ProbabilityTheory.quantizationError n (discreteUniformArcClosed m L) =
        ((q : ℝ) ^ 2 - 1) * L ^ 2 / (12 * (n : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
  intro m
  have hnm : n ≤ m := Nat.le_mul_of_pos_right n hq
  have hm_pos : 0 < m := lt_of_lt_of_le hn hnm
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm_cast : (m : ℝ) = (n : ℝ) * (q : ℝ) := by dsimp only [m]; push_cast; ring
  have hclosed := (thm_discrete_arc_closed hn hnm hL).2.2
  have hdiv : m / n = q := Nat.mul_div_right q hn
  have hmod : m % n = 0 := Nat.mul_mod_right n q
  rw [hdiv, hmod, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, discreteCubicCost_def] at hclosed
  have hval : ProbabilityTheory.quantizationError n (discreteUniformArcClosed m L) =
      ((q : ℝ) ^ 2 - 1) * L ^ 2 / (12 * (n : ℝ) ^ 2 * (q : ℝ) ^ 2) := by
    rw [hclosed, hm_cast]
    field_simp
  have hsum_eq :
      ∑ k ∈ Finset.range q, (((k : ℝ) - ((q : ℝ) - 1) / 2) * L / (m : ℝ)) ^ 2 =
        blockSqObj 0 (L / (m : ℝ)) 0 q ((((q : ℝ) - 1) / 2) * (L / (m : ℝ))) := by
    rw [blockSqObj_def, Nat.Ico_zero_eq_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hmid := blockSqObj_midpoint_eq_cubic 0 (L / (m : ℝ)) (Nat.zero_le q)
  simp only [Nat.sub_zero, Nat.cast_zero, zero_add] at hmid
  refine ⟨?_, hval⟩
  rw [hval, hsum_eq, hmid, hm_cast]
  field_simp

/-- **Theorem 6.2.3(ii) (Exact error when `m = n * q`, endpoint-inclusive step `L / (m - 1)`)**:
for `1 ≤ n`, `1 ≤ q`, `2 ≤ n * q`, and `0 < L`,
`ProbabilityTheory.quantizationError n (discreteUniformArc (n * q) L) =`
`((q ^ 2 - 1) * L ^ 2) / (12 * (n * q - 1) ^ 2)`. -/
theorem thm_discrete_arc_multiple {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hm : 2 ≤ n * q) {L : ℝ}
    (hL : 0 < L) :
    ProbabilityTheory.quantizationError n (discreteUniformArc (n * q) L) =
      ((q : ℝ) ^ 2 - 1) * L ^ 2 / (12 * ((n : ℝ) * (q : ℝ) - 1) ^ 2) := by
  set m : ℕ := n * q
  have hnm : n ≤ m := Nat.le_mul_of_pos_right n hq
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm_cast : (m : ℝ) = (n : ℝ) * (q : ℝ) := by dsimp only [m]; push_cast; ring
  have hm1_ne : (n : ℝ) * (q : ℝ) - 1 ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ (n : ℝ) * (q : ℝ) := by exact_mod_cast hm
    linarith
  have harc := (thm_discrete_arc hm hn hnm hL).2.2
  have hdiv : m / n = q := Nat.mul_div_right q hn
  have hmod : m % n = 0 := Nat.mul_mod_right n q
  rw [hdiv, hmod, Nat.sub_zero, Nat.cast_zero, zero_mul, add_zero, discreteCubicCost_def] at harc
  rw [harc, hm_cast]
  field_simp

/-- **Theorem 6.2.3(ii) (Continuous limit as `q → ∞`, step `L / (n * q)`)**: for fixed `1 ≤ n`
and `0 < L`, `ProbabilityTheory.quantizationError n (discreteUniformArcClosed (n * q) L)`
converges to `L ^ 2 / (12 * n ^ 2)` as `q → ∞`. -/
theorem thm_discrete_arc_closed_tendsto {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun q : ℕ ↦ ProbabilityTheory.quantizationError n (discreteUniformArcClosed (n * q) L))
      atTop (𝓝 (L ^ 2 / (12 * (n : ℝ) ^ 2))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hden_ne : 12 * (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hinv : Tendsto (fun q : ℕ ↦ ((q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun q : ℕ ↦ (1 - (((q : ℝ))⁻¹) ^ 2) * L ^ 2 / (12 * (n : ℝ) ^ 2))
      atTop (𝓝 (L ^ 2 / (12 * (n : ℝ) ^ 2))) := by
    have hnum : Tendsto (fun q : ℕ ↦ (1 - (((q : ℝ))⁻¹) ^ 2) * L ^ 2) atTop (𝓝 (L ^ 2)) := by
      have h1 : Tendsto (fun q : ℕ ↦ 1 - (((q : ℝ))⁻¹) ^ 2) atTop (𝓝 (1 - (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (hinv.pow 2)
      have h2 := h1.mul_const (L ^ 2)
      rw [zero_pow two_ne_zero, sub_zero, one_mul] at h2
      exact h2
    exact hnum.div_const (12 * (n : ℝ) ^ 2)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  rw [(thm_discrete_arc_closed_multiple hn hq hL).2]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **Theorem 6.2.3(ii) (Continuous limit as `q → ∞`, step `L / (n * q - 1)`)**: for fixed `1 ≤ n`
and `0 < L`, `ProbabilityTheory.quantizationError n (discreteUniformArc (n * q) L)` converges to
`L ^ 2 / (12 * n ^ 2)` as `q → ∞`. -/
theorem thm_discrete_arc_tendsto {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun q : ℕ ↦ ProbabilityTheory.quantizationError n (discreteUniformArc (n * q) L))
      atTop (𝓝 (L ^ 2 / (12 * (n : ℝ) ^ 2))) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hden_ne : 12 * (n : ℝ) ^ 2 ≠ 0 := by positivity
  have hinv : Tendsto (fun q : ℕ ↦ ((q : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlim :
      Tendsto (fun q : ℕ ↦ (1 - (((q : ℝ))⁻¹) ^ 2) * L ^ 2 / (12 * ((n : ℝ) - ((q : ℝ))⁻¹) ^ 2))
        atTop (𝓝 (L ^ 2 / (12 * (n : ℝ) ^ 2))) := by
    have hnum : Tendsto (fun q : ℕ ↦ (1 - (((q : ℝ))⁻¹) ^ 2) * L ^ 2) atTop (𝓝 (L ^ 2)) := by
      have h1 : Tendsto (fun q : ℕ ↦ 1 - (((q : ℝ))⁻¹) ^ 2) atTop (𝓝 (1 - (0 : ℝ) ^ 2)) :=
        tendsto_const_nhds.sub (hinv.pow 2)
      have h2 := h1.mul_const (L ^ 2)
      rw [zero_pow two_ne_zero, sub_zero, one_mul] at h2
      exact h2
    have hden : Tendsto (fun q : ℕ ↦ 12 * ((n : ℝ) - ((q : ℝ))⁻¹) ^ 2) atTop
        (𝓝 (12 * (n : ℝ) ^ 2)) := by
      have h1 : Tendsto (fun q : ℕ ↦ (n : ℝ) - ((q : ℝ))⁻¹) atTop (𝓝 ((n : ℝ) - 0)) :=
        tendsto_const_nhds.sub hinv
      have h2 := (h1.pow 2).const_mul 12
      rwa [sub_zero] at h2
    exact hnum.div hden hden_ne
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with q hq
  have hm : 2 ≤ n * q := le_trans hq (Nat.le_mul_of_pos_left q hn)
  rw [thm_discrete_arc_multiple hn (by omega) hm hL]
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm1_ne : (n : ℝ) * (q : ℝ) - 1 ≠ 0 := by
    have hm2 : (2 : ℝ) ≤ (n : ℝ) * (q : ℝ) := by exact_mod_cast hm
    linarith
  have hnq_ne : (n : ℝ) - ((q : ℝ))⁻¹ ≠ 0 := by
    intro hzero
    have hsub0 : (n : ℝ) * (q : ℝ) - 1 = 0 := by
      have := congrArg (· * (q : ℝ)) hzero
      simpa [sub_mul, inv_mul_cancel₀ hq_ne] using this
    linarith [show (2 : ℝ) ≤ (n : ℝ) * (q : ℝ) by exact_mod_cast hm]
  field_simp

private theorem quantError_discreteUniformGrid_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (Δ : ℝ) :
    let P : Measure ℝ :=
      (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * Δ)
    let α : Finset ℝ := Finset.univ.image fun i : Fin m ↦ (i : ℝ) * Δ
    ProbabilityTheory.IsOptimalNMeans n P α ∧ ProbabilityTheory.quantizationError n P = 0 := by
  classical
  intro P α
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hα_ne : α.Nonempty := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.univ_nonempty.image _
  have hα_card : α.card ≤ n := (Finset.card_image_le.trans (by simp)).trans hmn
  have hP_rew : P = ∑ i : Fin m, ENNReal.ofReal (1 / (m : ℝ)) • Measure.dirac ((i : ℝ) * Δ) := by
    dsimp only [P]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ENNReal.ofReal_inv_of_pos hmR_pos, one_div]
  have hdist0 : ProbabilityTheory.distortionError P α = 0 := by
    rw [hP_rew, distortionError_finset_dirac _ _ (fun _ _ ↦ by positivity) _ α hα_ne]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hmem : (i : ℝ) * Δ ∈ α := Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩
    have hpt0 : pointSetDist α hα_ne ((i : ℝ) * Δ) = 0 :=
      le_antisymm ((pointSetDist_le hα_ne hmem _).trans_eq (dist_self _))
        (pointSetDist_nonneg hα_ne _)
    rw [hpt0, sq, mul_zero, mul_zero]
  have hq0 : ProbabilityTheory.quantizationError n P = 0 := by
    refine le_antisymm ?_ (ProbabilityTheory.quantizationError_nonneg n P)
    rw [← hdist0]
    exact ProbabilityTheory.quantizationError_le_distortionError hα_ne hα_card
  exact ⟨ProbabilityTheory.isOptimalNMeans_iff_distortionError_eq_quantizationError.2
    ⟨hα_ne, hα_card, hdist0.trans hq0.symm⟩, hq0⟩

/-- **Remark 6.2.4 (`1 ≤ m ≤ n`, closed-circle step `L / m`)**: when there are at most as many
support points as codepoints, placing a codepoint at every support point yields
`ProbabilityTheory.quantizationError = 0`. -/
theorem thm_discrete_arc_closed_of_le_card {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (L : ℝ) :
    let α : Finset ℝ := Finset.univ.image fun i : Fin m ↦ (i : ℝ) * L / (m : ℝ)
    ProbabilityTheory.IsOptimalNMeans n (discreteUniformArcClosed m L) α ∧
      ProbabilityTheory.quantizationError n (discreteUniformArcClosed m L) = 0 := by
  intro α
  have hP : discreteUniformArcClosed m L =
      (ENNReal.ofReal (m : ℝ))⁻¹ • ∑ i : Fin m, Measure.dirac ((i : ℝ) * (L / (m : ℝ))) := by
    rw [discreteUniformArcClosed_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc']
  have hα : α = Finset.univ.image fun i : Fin m ↦ (i : ℝ) * (L / (m : ℝ)) := by
    ext x
    simp only [α, Finset.mem_image, Finset.mem_univ, true_and, mul_div_assoc']
  simpa only [hP, hα] using quantError_discreteUniformGrid_of_le hm hmn (L / (m : ℝ))

/-- **Remark 6.2.4 (`2 ≤ m ≤ n`, endpoint-inclusive step `L / (m - 1)`)**: when `2 ≤ m ≤ n`,
placing a codepoint at every support point yields `ProbabilityTheory.quantizationError = 0`. -/
theorem thm_discrete_arc_of_le_card {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) (L : ℝ) :
    let α : Finset ℝ := Finset.univ.image fun i : Fin m ↦ (i : ℝ) * L / ((m : ℝ) - 1)
    ProbabilityTheory.IsOptimalNMeans n (discreteUniformArc m L) α ∧
      ProbabilityTheory.quantizationError n (discreteUniformArc m L) = 0 := by
  intro α
  have hP : discreteUniformArc m L =
      (ENNReal.ofReal (m : ℝ))⁻¹ •
        ∑ i : Fin m, Measure.dirac ((i : ℝ) * (L / ((m : ℝ) - 1))) := by
    rw [discreteUniformArc_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_div_assoc']
  have hα : α = Finset.univ.image fun i : Fin m ↦ (i : ℝ) * (L / ((m : ℝ) - 1)) := by
    ext x
    simp only [α, Finset.mem_image, Finset.mem_univ, true_and, mul_div_assoc']
  simpa only [hP, hα] using
    quantError_discreteUniformGrid_of_le (le_trans (by decide) hm) hmn (L / ((m : ℝ) - 1))

end Papers.arxiv_2511_05099
end
