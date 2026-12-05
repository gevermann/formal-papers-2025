module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Csaba, "On the Ramsey–Turán Problem
   for 4-Cliques", arXiv:2503.00644, https://arxiv.org/abs/2503.00644, DOI:
   https://doi.org/10.1137/23m1619794. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.RamseyTuran
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Asymmetric Lower-Regular Pair Extraction

This module formalizes Section 2.2 of Béla Csaba, *"On the Ramsey–Turán problem for 4-cliques"*
(`arXiv:2503.00644`), proving the iterative peeling degree bound and the
single-exponential asymmetric `ε⁺`-regular pair extraction lemma without
Szemerédi's regularity lemma:

1. **Iterative peeling degree bound** (`sum_card_peeling_eq_card_sub`,
   `degreeIn_sdiff_le_two_mul_sum_of_peeling`): bounds the number of neighbors lost in `Y₀ \ Yᵢ`
   along a sequence of peeled low-degree slices `Y'₁, ..., Y'ᵢ`.
2. **Asymmetric `ε⁺`-regular pair extraction** (`exists_isLowerRegularPair_of_degreeIn_ge`,
   `exists_disjoint_isLowerRegularPair_of_degreeIn_ge`): extracts an `ε⁺`-regular subpair `(X, Y)`
   inside `(A, B)` with `#X ≥ exp(-2 log(2 / ε) log(2 / δ) / ε) #A`, `#Y ≥ (δ - 2ε) #B`, and
   `deg(v, Y) ≥ (δ - 2ε) #B` for all `v ∈ X`.
3. **Intended-domain non-vacuity witness** (`exists_isLowerRegularPair_cycleGraph_six_witness`):
   verifies on `cycleGraph 6` that the disjoint color classes are not `(1 / 9)⁺`-regular yet satisfy
   all extraction hypotheses with `δ = 2 / 3` and `ε = 1 / 9`.

## Main declarations

* `Papers.arxiv_2503_00644.sum_card_peeling_eq_card_sub`,
  `Papers.arxiv_2503_00644.degreeIn_sdiff_le_two_mul_sum_of_peeling`.
* `Papers.arxiv_2503_00644.exists_isLowerRegularPair_of_degreeIn_ge`,
  `Papers.arxiv_2503_00644.exists_disjoint_isLowerRegularPair_of_degreeIn_ge`,
  `Papers.arxiv_2503_00644.exists_isLowerRegularPair_cycleGraph_six_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 2.2 (`arXiv:2503.00644`):
* `\label{fok}`: `sum_card_peeling_eq_card_sub`, `degreeIn_sdiff_le_two_mul_sum_of_peeling`.
* `\label{egylepes}`: `exists_isLowerRegularPair_of_degreeIn_ge`,
  `exists_disjoint_isLowerRegularPair_of_degreeIn_ge`,
  `exists_isLowerRegularPair_cycleGraph_six_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_00644

open Finset SimpleGraph

section LowerRegularExtraction

variable {V : Type*}

private lemma peeling_subset_zero [DecidableEq V] {Y Y' : ℕ → Finset V} {i : ℕ}
    (hY : ∀ s, s < i → Y (s + 1) = Y s \ Y' (s + 1)) :
    Y i ⊆ Y 0 := by
  induction i with
  | zero => exact Subset.rfl
  | succ i ih =>
    have hsub : Y i ⊆ Y 0 := ih fun s hs ↦ hY s (Nat.lt_succ_of_lt hs)
    rw [hY i (Nat.lt_succ_self i)]
    exact sdiff_subset.trans hsub

private lemma sdiff_succ_eq_union_of_peeling [DecidableEq V] {Y Y' : ℕ → Finset V} {i : ℕ}
    (hY' : ∀ s, s < i + 1 → Y' (s + 1) ⊆ Y s)
    (hY : ∀ s, s < i + 1 → Y (s + 1) = Y s \ Y' (s + 1)) :
    Y 0 \ Y (i + 1) = (Y 0 \ Y i) ∪ Y' (i + 1) ∧ Disjoint (Y 0 \ Y i) (Y' (i + 1)) := by
  have hYi0 : Y i ⊆ Y 0 := peeling_subset_zero fun s hs ↦ hY s (Nat.lt_succ_of_lt hs)
  have hY'i : Y' (i + 1) ⊆ Y i := hY' i (Nat.lt_succ_self i)
  have hYi1 : Y (i + 1) = Y i \ Y' (i + 1) := hY i (Nat.lt_succ_self i)
  refine ⟨?_, Finset.disjoint_left.mpr fun w hw1 hw2 ↦ (Finset.mem_sdiff.mp hw1).2 (hY'i hw2)⟩
  ext w
  rw [hYi1, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hw0, hnot⟩
    by_cases hwi : w ∈ Y i
    · exact Or.inr (by_contra fun hn ↦ hnot ⟨hwi, hn⟩)
    · exact Or.inl ⟨hw0, hwi⟩
  · rintro (⟨hw0, hwi⟩ | hw')
    · exact ⟨hw0, fun h ↦ hwi h.1⟩
    · exact ⟨hYi0 (hY'i hw'), fun h ↦ h.2 hw'⟩

/-- In an iterative peeling `Y (s + 1) = Y s \ Y' (s + 1)` with `Y' (s + 1) ⊆ Y s`, the sizes of
the peeled pieces sum to `#(Y 0) - #(Y i)`. -/
theorem sum_card_peeling_eq_card_sub [DecidableEq V] {Y Y' : ℕ → Finset V} {i : ℕ}
    (hY' : ∀ s, s < i → Y' (s + 1) ⊆ Y s)
    (hY : ∀ s, s < i → Y (s + 1) = Y s \ Y' (s + 1)) :
    ∑ s ∈ Finset.range i, #(Y' (s + 1)) = #(Y 0) - #(Y i) := by
  have hYi0 : Y i ⊆ Y 0 := peeling_subset_zero hY
  rw [← Finset.card_sdiff_of_subset hYi0]
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hun, hdisj⟩ := sdiff_succ_eq_union_of_peeling hY' hY
    rw [Finset.sum_range_succ,
      ih (fun s hs ↦ hY' s (Nat.lt_succ_of_lt hs)) (fun s hs ↦ hY s (Nat.lt_succ_of_lt hs))
        (peeling_subset_zero fun s hs ↦ hY s (Nat.lt_succ_of_lt hs)),
      hun, Finset.card_union_of_disjoint hdisj]

/-- **Iterative peeling degree bound.** Along nested subsets `X (s + 1) ⊆ X s` and disjoint peeled
slices `Y (s + 1) = Y s \ Y' (s + 1)` with `Y' (s + 1) ⊆ Y s`, if every vertex of `X (s + 1)` has
at most `2 * ε * #(Y' (s + 1))` neighbors in `Y' (s + 1)`, then every vertex `u ∈ X i` has at most
`2 * ε * ∑ s ∈ Finset.range i, #(Y' (s + 1))` neighbors in `Y 0 \ Y i`. -/
theorem degreeIn_sdiff_le_two_mul_sum_of_peeling [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} {X Y Y' : ℕ → Finset V} {i : ℕ}
    (hX : ∀ s, s < i → X (s + 1) ⊆ X s)
    (hY' : ∀ s, s < i → Y' (s + 1) ⊆ Y s)
    (hY : ∀ s, s < i → Y (s + 1) = Y s \ Y' (s + 1))
    (hdeg : ∀ s, s < i → ∀ x ∈ X (s + 1),
      (G.degreeIn (Y' (s + 1)) x : ℝ) ≤ 2 * ε * #(Y' (s + 1)))
    {u : V} (hu : u ∈ X i) :
    (G.degreeIn (Y 0 \ Y i) u : ℝ) ≤ 2 * ε * ∑ s ∈ Finset.range i, (#(Y' (s + 1)) : ℝ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨hun, hdisj⟩ := sdiff_succ_eq_union_of_peeling hY' hY
    have hu_prev : u ∈ X i := hX i (Nat.lt_succ_self i) hu
    have hprev := ih
      (fun s hs ↦ hX s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hY' s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hY s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hdeg s (Nat.lt_succ_of_lt hs))
      hu_prev
    have hlast := hdeg i (Nat.lt_succ_self i) u hu
    rw [hun, G.degreeIn_union hdisj, Nat.cast_add, Finset.sum_range_succ, mul_add]
    linarith

private lemma exists_peeling_step (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε)
    {X₀ Y₀ : Finset V} (hX₀ : X₀.Nonempty) (hY₀ : Y₀.Nonempty)
    (hnot : ¬ G.IsLowerRegularPair ε X₀ Y₀) :
    ∃ X₁ ⊆ X₀, ∃ Y' ⊆ Y₀,
      X₁.Nonempty ∧
      (ε / 2) * (#X₀ : ℝ) ≤ (#X₁ : ℝ) ∧
      1 ≤ #Y' ∧
      ε * (#Y₀ : ℝ) ≤ (#Y' : ℝ) ∧
      ∀ x ∈ X₁, (G.degreeIn Y' x : ℝ) ≤ 2 * ε * (#Y' : ℝ) := by
  rw [isLowerRegularPair_iff] at hnot
  push Not at hnot
  obtain ⟨S, hSX, T, hTY, hSc, hTc, hdens_lt⟩ := hnot
  let k : ℕ := ⌈ε * (#X₀ : ℝ)⌉₊
  let m : ℕ := ⌈ε * (#Y₀ : ℝ)⌉₊
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (mul_pos hε (Nat.cast_pos.mpr hX₀.card_pos))
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (mul_pos hε (Nat.cast_pos.mpr hY₀.card_pos))
  have hkS : k ≤ #S := Nat.ceil_le.mpr hSc
  have hmT : m ≤ #T := Nat.ceil_le.mpr hTc
  obtain ⟨X', hX'S, Y', hY'T, hX'k, hY'm, hdens_le⟩ :=
    G.exists_powersetCard_edgeDensity_le hk_pos hkS hm_pos hmT
  have hdens_X'Y' : (G.edgeDensity X' Y' : ℝ) < ε :=
    lt_of_le_of_lt (by exact_mod_cast hdens_le) hdens_lt
  have hX'_pos : (0 : ℝ) < #X' := by rw [hX'k]; exact Nat.cast_pos.mpr hk_pos
  have hY'_pos : (0 : ℝ) < #Y' := by rw [hY'm]; exact Nat.cast_pos.mpr hm_pos
  have hinter_lt : (#(G.interedges X' Y') : ℝ) < ε * (#X' : ℝ) * (#Y' : ℝ) := by
    have hmul := G.card_mul_card_mul_edgeDensity_real X' Y'
    have hlt := mul_lt_mul_of_pos_left hdens_X'Y' (mul_pos hX'_pos hY'_pos)
    linarith
  let X₁ : Finset V := X'.filter fun x ↦ (G.degreeIn Y' x : ℝ) ≤ 2 * ε * (#Y' : ℝ)
  let X₂ : Finset V := X'.filter fun x ↦ ¬ ((G.degreeIn Y' x : ℝ) ≤ 2 * ε * (#Y' : ℝ))
  have hpart : #X₁ + #X₂ = #X' := Finset.card_filter_add_card_filter_not _
  have hX₂_bound : (#X₂ : ℝ) * (2 * ε * (#Y' : ℝ)) ≤ (#(G.interedges X' Y') : ℝ) := by
    have hinter_sum : #(G.interedges X' Y') = ∑ x ∈ X', G.degreeIn Y' x := by
      rw [← G.cutEdgeCount_def, G.cutEdgeCount_eq_sum_degreeIn_left]
    rw [hinter_sum, Nat.cast_sum]
    calc (#X₂ : ℝ) * (2 * ε * (#Y' : ℝ))
        = ∑ _ ∈ X₂, (2 * ε * (#Y' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ X₂, (G.degreeIn Y' x : ℝ) := by
          refine Finset.sum_le_sum fun x hx ↦ ?_
          have hgt := not_le.mp (Finset.mem_filter.mp hx).2
          exact hgt.le
      _ ≤ ∑ x ∈ X', (G.degreeIn Y' x : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Nat.cast_nonneg _
  have hX₂_lt : 2 * (#X₂ : ℝ) < (#X' : ℝ) := by
    have hprod_lt : (#X₂ : ℝ) * (2 * ε * (#Y' : ℝ)) < ε * (#X' : ℝ) * (#Y' : ℝ) :=
      hX₂_bound.trans_lt hinter_lt
    have hpos : 0 < ε * (#Y' : ℝ) := mul_pos hε hY'_pos
    nlinarith
  have hX₁_gt : (#X' : ℝ) < 2 * (#X₁ : ℝ) := by
    have hpart_r : (#X₁ : ℝ) + (#X₂ : ℝ) = (#X' : ℝ) := by exact_mod_cast hpart
    linarith
  have hk_ge : ε * (#X₀ : ℝ) ≤ (#X' : ℝ) := by
    rw [hX'k]; exact Nat.le_ceil _
  have hm_ge : ε * (#Y₀ : ℝ) ≤ (#Y' : ℝ) := by
    rw [hY'm]; exact Nat.le_ceil _
  have hX₁_pos : 0 < #X₁ := by
    have hr : (0 : ℝ) < #X₁ := by linarith
    exact Nat.cast_pos.mp hr
  refine ⟨X₁, (Finset.filter_subset _ _).trans (hX'S.trans hSX), Y', hY'T.trans hTY,
    Finset.card_pos.mp hX₁_pos, by linarith, by omega, hm_ge, ?_⟩
  intro x hx
  exact (Finset.mem_filter.mp hx).2

/-- **Asymmetric `ε⁺`-regular pair extraction.** Let `A` and `B` be nonempty finite vertex subsets
of `G` such that every vertex `v ∈ A` has at least `δ * #B` neighbors in `B` (`δ > 0`), and let
`0 < ε ≤ δ / 6`. Then there exist subsets `X ⊆ A` and `Y ⊆ B` forming an `ε⁺`-regular pair with
`exp(-2 * log(2 / ε) * log(2 / δ) / ε) * #A ≤ #X`, `(δ - 2 * ε) * #B ≤ #Y`, and
`(δ - 2 * ε) * #B ≤ G.degreeIn Y v` for all `v ∈ X`. -/
theorem exists_isLowerRegularPair_of_degreeIn_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {δ ε : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hδ : 0 < δ)
    (hdeg : ∀ v ∈ A, δ * #B ≤ G.degreeIn B v) (hε : 0 < ε) (hεδ : ε ≤ δ / 6) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      G.IsLowerRegularPair ε X Y ∧
      Real.exp (-2 * Real.log (2 / ε) * Real.log (2 / δ) / ε) * #A ≤ #X ∧
      (δ - 2 * ε) * #B ≤ #Y ∧
      ∀ v ∈ X, (δ - 2 * ε) * #B ≤ G.degreeIn Y v := by
  let _ : DecidableEq V := Classical.decEq V
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hδ_le_one : δ ≤ 1 := by
    obtain ⟨v₀, hv₀⟩ := hA
    have hv₀_le : (G.degreeIn B v₀ : ℝ) ≤ #B := Nat.cast_le.mpr (G.degreeIn_le_card B v₀)
    have hmul : δ * #B ≤ 1 * #B := by linarith [hdeg v₀ hv₀]
    exact le_of_mul_le_mul_right hmul hB_pos
  have hε_lt_one : ε < 1 := by linarith
  let step : Finset V × Finset V → Finset V × Finset V × Finset V := fun ⟨X₀, Y₀⟩ ↦
    @dite _ (X₀.Nonempty ∧ Y₀.Nonempty ∧ ¬ G.IsLowerRegularPair ε X₀ Y₀)
      (Classical.propDecidable _)
      (fun h ↦
        let hex := exists_peeling_step G hε h.1 h.2.1 h.2.2
        let X₁ := Classical.choose hex
        let hX₁ := Classical.choose_spec hex
        let Y' := Classical.choose hX₁.2
        (X₁, Y₀ \ Y', Y'))
      (fun _ ↦ (X₀, Y₀, ∅))
  let seq : ℕ → Finset V × Finset V × Finset V :=
    fun n ↦ Nat.rec (A, B, ∅) (fun _ prev ↦ step (prev.1, prev.2.1)) n
  let X : ℕ → Finset V := fun s ↦ (seq s).1
  let Y : ℕ → Finset V := fun s ↦ (seq s).2.1
  let Y' : ℕ → Finset V := fun s ↦ (seq s).2.2
  have hX_sub : ∀ s, X (s + 1) ⊆ X s := by
    intro s
    change (step (X s, Y s)).1 ⊆ X s
    dsimp only [step]
    split_ifs with h
    · exact (Classical.choose_spec (exists_peeling_step G hε h.1 h.2.1 h.2.2)).1
    · exact Subset.rfl
  have hY'_sub : ∀ s, Y' (s + 1) ⊆ Y s := by
    intro s
    change (step (X s, Y s)).2.2 ⊆ Y s
    dsimp only [step]
    split_ifs with h
    · exact (Classical.choose_spec
        (Classical.choose_spec (exists_peeling_step G hε h.1 h.2.1 h.2.2)).2).1
    · exact Finset.empty_subset _
  have hY_rec : ∀ s, Y (s + 1) = Y s \ Y' (s + 1) := by
    intro s
    change (step (X s, Y s)).2.1 = Y s \ (step (X s, Y s)).2.2
    dsimp only [step]
    split_ifs with h
    · rfl
    · simp
  have hdeg_step : ∀ s, ∀ x ∈ X (s + 1),
      (G.degreeIn (Y' (s + 1)) x : ℝ) ≤ 2 * ε * #(Y' (s + 1)) := by
    intro s
    change ∀ x ∈ (step (X s, Y s)).1,
      (G.degreeIn (step (X s, Y s)).2.2 x : ℝ) ≤ 2 * ε * #(step (X s, Y s)).2.2
    dsimp only [step]
    split_ifs with h
    · exact (Classical.choose_spec
        (Classical.choose_spec (exists_peeling_step G hε h.1 h.2.1 h.2.2)).2).2.2.2.2.2
    · intro x _; simp
  have hX_ne : ∀ s, (X s).Nonempty := by
    intro s
    induction s with
    | zero => exact hA
    | succ s ih =>
      change (step (X s, Y s)).1.Nonempty
      dsimp only [step]
      split_ifs with h
      · exact (Classical.choose_spec
          (Classical.choose_spec (exists_peeling_step G hε h.1 h.2.1 h.2.2)).2).2.1
      · exact ih
  have hXA : ∀ s, X s ⊆ A := by
    intro s
    induction s with
    | zero => exact Subset.rfl
    | succ s ih => exact (hX_sub s).trans ih
  have hYB : ∀ s, Y s ⊆ B := fun s ↦ peeling_subset_zero fun t _ ↦ hY_rec t
  have hdeg_Y : ∀ s, ∀ v ∈ X s, (δ - 2 * ε) * #B ≤ G.degreeIn (Y s) v := by
    intro s v hv
    have hpeel := degreeIn_sdiff_le_two_mul_sum_of_peeling G
      (fun t _ ↦ hX_sub t) (fun t _ ↦ hY'_sub t) (fun t _ ↦ hY_rec t)
      (fun t _ ↦ hdeg_step t) hv
    have hsum_card : ∑ t ∈ Finset.range s, (#(Y' (t + 1)) : ℝ) = ((#B - #(Y s) : ℕ) : ℝ) := by
      exact_mod_cast sum_card_peeling_eq_card_sub (i := s) (fun t _ ↦ hY'_sub t)
        (fun t _ ↦ hY_rec t)
    have hsub_le : ((#B - #(Y s) : ℕ) : ℝ) ≤ #B := by exact_mod_cast Nat.sub_le #B #(Y s)
    have hB_split : G.degreeIn B v = G.degreeIn (Y s) v + G.degreeIn (B \ Y s) v := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset (hYB s)]
      exact G.degreeIn_union disjoint_sdiff_self_right v
    have hB_split_r : (G.degreeIn B v : ℝ) =
        (G.degreeIn (Y s) v : ℝ) + (G.degreeIn (B \ Y s) v : ℝ) := by exact_mod_cast hB_split
    have hvA : δ * #B ≤ G.degreeIn B v := hdeg v (hXA s hv)
    change (G.degreeIn (B \ Y s) v : ℝ) ≤ _ at hpeel
    rw [hsum_card] at hpeel
    nlinarith
  have hY_card_ge : ∀ s, (δ - 2 * ε) * #B ≤ #(Y s) := by
    intro s
    obtain ⟨u₀, hu₀⟩ := hX_ne s
    have hle : (G.degreeIn (Y s) u₀ : ℝ) ≤ #(Y s) :=
      Nat.cast_le.mpr (G.degreeIn_le_card (Y s) u₀)
    exact (hdeg_Y s u₀ hu₀).trans hle
  have hY_ne : ∀ s, (Y s).Nonempty := by
    intro s
    have hpos : (0 : ℝ) < #(Y s) := by
      have hge := hY_card_ge s
      have hδ2 : 0 < δ - 2 * ε := by linarith
      nlinarith
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  have hstep_active : ∀ s, ¬ G.IsLowerRegularPair ε (X s) (Y s) →
      (ε / 2) * #(X s) ≤ #(X (s + 1)) ∧
      #(Y (s + 1)) < #(Y s) ∧
      (#(Y (s + 1)) : ℝ) ≤ (1 - ε) * #(Y s) := by
    intro s hnot
    have hcond : (X s).Nonempty ∧ (Y s).Nonempty ∧ ¬ G.IsLowerRegularPair ε (X s) (Y s) :=
      ⟨hX_ne s, hY_ne s, hnot⟩
    have hX1 : X (s + 1) =
        Classical.choose (exists_peeling_step G hε hcond.1 hcond.2.1 hcond.2.2) := by
      change (step (X s, Y s)).1 = _
      dsimp only [step]
      rw [dite_eq_left hcond]
    have hY'1 : Y' (s + 1) = Classical.choose
        (Classical.choose_spec (exists_peeling_step G hε hcond.1 hcond.2.1 hcond.2.2)).2 := by
      change (step (X s, Y s)).2.2 = _
      dsimp only [step]
      rw [dite_eq_left hcond]
    have hspec := Classical.choose_spec
      (Classical.choose_spec (exists_peeling_step G hε hcond.1 hcond.2.1 hcond.2.2)).2
    have hY'_sub_s : Y' (s + 1) ⊆ Y s := hY'_sub s
    have hcard_sdiff : #(Y (s + 1)) + #(Y' (s + 1)) = #(Y s) := by
      rw [hY_rec s]
      exact Finset.card_sdiff_add_card_eq_card hY'_sub_s
    have hcard_sdiff_r : (#(Y (s + 1)) : ℝ) + (#(Y' (s + 1)) : ℝ) = #(Y s) := by
      exact_mod_cast hcard_sdiff
    have hX_ratio : (ε / 2) * #(X s) ≤ #(X (s + 1)) := by
      rw [hX1]; exact hspec.2.2.1
    have hY'_pos : 1 ≤ #(Y' (s + 1)) := by
      rw [hY'1]; exact hspec.2.2.2.1
    have hY'_ge : ε * #(Y s) ≤ #(Y' (s + 1)) := by
      rw [hY'1]; exact hspec.2.2.2.2.1
    exact ⟨hX_ratio, by omega, by linarith⟩
  have hex_reg : ∃ l, G.IsLowerRegularPair ε (X l) (Y l) := by
    by_contra! hall
    have hdec : ∀ s, #(Y s) + s ≤ #B := by
      intro s
      induction s with
      | zero => simp [Y, seq]
      | succ s ih =>
        have hlt := (hstep_active s (hall s)).2.1
        omega
    have hcontra := hdec (#B + 1)
    omega
  classical
  let l : ℕ := Nat.find hex_reg
  have hl_reg : G.IsLowerRegularPair ε (X l) (Y l) := Nat.find_spec hex_reg
  have hl_min : ∀ s < l, ¬ G.IsLowerRegularPair ε (X s) (Y s) :=
    fun s hs ↦ Nat.find_min hex_reg hs
  have hX_pow : (ε / 2) ^ l * (#A : ℝ) ≤ #(X l) := by
    have haux : ∀ k ≤ l, (ε / 2) ^ k * (#A : ℝ) ≤ #(X k) := by
      intro k hk
      induction k with
      | zero => simp [X, seq]
      | succ k ih =>
        have hk_lt : k < l := Nat.lt_of_succ_le hk
        have ihk := ih (Nat.le_of_lt hk_lt)
        have hrat := (hstep_active k (hl_min k hk_lt)).1
        calc (ε / 2) ^ (k + 1) * (#A : ℝ)
            = (ε / 2) * ((ε / 2) ^ k * (#A : ℝ)) := by ring
          _ ≤ (ε / 2) * #(X k) := mul_le_mul_of_nonneg_left ihk (by positivity)
          _ ≤ #(X (k + 1)) := hrat
    exact haux l le_rfl
  have hY_pow : (#(Y l) : ℝ) ≤ (1 - ε) ^ l * (#B : ℝ) := by
    have haux : ∀ k ≤ l, (#(Y k) : ℝ) ≤ (1 - ε) ^ k * (#B : ℝ) := by
      intro k hk
      induction k with
      | zero => simp [Y, seq]
      | succ k ih =>
        have hk_lt : k < l := Nat.lt_of_succ_le hk
        have ihk := ih (Nat.le_of_lt hk_lt)
        have hrat := (hstep_active k (hl_min k hk_lt)).2.2
        calc (#(Y (k + 1)) : ℝ)
            ≤ (1 - ε) * #(Y k) := hrat
          _ ≤ (1 - ε) * ((1 - ε) ^ k * (#B : ℝ)) :=
              mul_le_mul_of_nonneg_left ihk (by linarith)
          _ = (1 - ε) ^ (k + 1) * (#B : ℝ) := by ring
    exact haux l le_rfl
  have hl_bound : (l : ℝ) ≤ 2 * Real.log (2 / δ) / ε := by
    have h1_sub_le_exp : 1 - ε ≤ Real.exp (-ε) := by
      linarith [Real.add_one_le_exp (-ε)]
    have hpow_exp : (1 - ε) ^ l ≤ Real.exp (-(l : ℝ) * ε) := by
      calc (1 - ε) ^ l
          ≤ (Real.exp (-ε)) ^ l := pow_le_pow_left₀ (by linarith) h1_sub_le_exp l
        _ = Real.exp (l * (-ε)) := (Real.exp_nat_mul (-ε) l).symm
        _ = Real.exp (-(l : ℝ) * ε) := by ring_nf
    have hhalf_lt : (δ / 2) * (#B : ℝ) < (#(Y l) : ℝ) := by
      have hge := hY_card_ge l
      have hlt_coeff : δ / 2 < δ - 2 * ε := by linarith
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt_coeff hB_pos) hge
    have hhalf_lt_pow : δ / 2 < (1 - ε) ^ l := by
      have hmul_lt : (δ / 2) * (#B : ℝ) < (1 - ε) ^ l * (#B : ℝ) := hhalf_lt.trans_le hY_pow
      exact lt_of_mul_lt_mul_right hmul_lt hB_pos.le
    have hhalf_lt_exp : δ / 2 < Real.exp (-(l : ℝ) * ε) := hhalf_lt_pow.trans_le hpow_exp
    have hlog_lt : Real.log (δ / 2) < -(l : ℝ) * ε := by
      have hlog := Real.log_lt_log (by positivity) hhalf_lt_exp
      rwa [Real.log_exp] at hlog
    have hlog_inv : Real.log (δ / 2) = -Real.log (2 / δ) := by
      rw [show (δ / 2 : ℝ) = (2 / δ)⁻¹ by field_simp, Real.log_inv]
    rw [hlog_inv] at hlog_lt
    have hlε : (l : ℝ) * ε < Real.log (2 / δ) := by linarith
    have hlog_nonneg : 0 ≤ Real.log (2 / δ) :=
      Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    rw [le_div_iff₀ hε]
    linarith
  have hX_exp :
      Real.exp (-2 * Real.log (2 / ε) * Real.log (2 / δ) / ε) * (#A : ℝ) ≤ #(X l) := by
    have hlog2ε_nonneg : 0 ≤ Real.log (2 / ε) :=
      Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have hexp_pow : (ε / 2) ^ l = Real.exp (-(l : ℝ) * Real.log (2 / ε)) := by
      have hε2 : ε / 2 = Real.exp (-Real.log (2 / ε)) := by
        rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
      rw [hε2, ← Real.exp_nat_mul]
      ring_nf
    have hexp_le :
        Real.exp (-2 * Real.log (2 / ε) * Real.log (2 / δ) / ε) ≤ (ε / 2) ^ l := by
      rw [hexp_pow]
      apply Real.exp_le_exp.mpr
      have hmul := mul_le_mul_of_nonneg_right hl_bound hlog2ε_nonneg
      have heq_rhs : (2 * Real.log (2 / δ) / ε) * Real.log (2 / ε) =
          2 * Real.log (2 / ε) * Real.log (2 / δ) / ε := by ring
      have hneg_lhs : -2 * Real.log (2 / ε) * Real.log (2 / δ) / ε =
          -(2 * Real.log (2 / ε) * Real.log (2 / δ) / ε) := by ring
      rw [heq_rhs] at hmul
      rw [hneg_lhs]
      linarith
    exact (mul_le_mul_of_nonneg_right hexp_le (Nat.cast_nonneg #A)).trans hX_pow
  exact ⟨X l, hXA l, Y l, hYB l, hl_reg, hX_exp, hY_card_ge l, hdeg_Y l⟩

/-- Disjoint-parts specialization of `exists_isLowerRegularPair_of_degreeIn_ge`: when `A` and `B`
are disjoint nonempty finite vertex subsets, the extracted `ε⁺`-regular pair `(X, Y)` is also
disjoint. -/
theorem exists_disjoint_isLowerRegularPair_of_degreeIn_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {δ ε : ℝ} (hAB : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hδ : 0 < δ) (hdeg : ∀ v ∈ A, δ * #B ≤ G.degreeIn B v) (hε : 0 < ε) (hεδ : ε ≤ δ / 6) :
    ∃ X ⊆ A, ∃ Y ⊆ B,
      Disjoint X Y ∧
      G.IsLowerRegularPair ε X Y ∧
      Real.exp (-2 * Real.log (2 / ε) * Real.log (2 / δ) / ε) * #A ≤ #X ∧
      (δ - 2 * ε) * #B ≤ #Y ∧
      ∀ v ∈ X, (δ - 2 * ε) * #B ≤ G.degreeIn Y v := by
  obtain ⟨X, hXA, Y, hYB, hreg, hX, hY, hdY⟩ :=
    exists_isLowerRegularPair_of_degreeIn_ge G hA hB hδ hdeg hε hεδ
  exact ⟨X, hXA, Y, hYB, hAB.mono hXA hYB, hreg, hX, hY, hdY⟩

/-- Intended-domain non-vacuity witness for `exists_isLowerRegularPair_of_degreeIn_ge` on
`cycleGraph 6`: the disjoint color classes `A = {0, 2, 4}` and `B = {1, 3, 5}` satisfy all
hypotheses at `δ = 2 / 3 < 1` and `ε = 1 / 9` (while `(A, B)` itself is not `(1 / 9)⁺`-regular, so
extraction genuinely peels). -/
theorem exists_isLowerRegularPair_cycleGraph_six_witness :
    let A : Finset (Fin 6) := {0, 2, 4}
    let B : Finset (Fin 6) := {1, 3, 5}
    ¬ (cycleGraph 6).IsLowerRegularPair (1 / 9 : ℝ) A B ∧
    ∃ X ⊆ A, ∃ Y ⊆ B,
      Disjoint X Y ∧
      (cycleGraph 6).IsLowerRegularPair (1 / 9 : ℝ) X Y ∧
      Real.exp (-2 * Real.log (2 / (1 / 9 : ℝ)) * Real.log (2 / (2 / 3 : ℝ)) / (1 / 9 : ℝ)) *
        (#A : ℝ) ≤ (#X : ℝ) ∧
      ((2 / 3 : ℝ) - 2 * (1 / 9 : ℝ)) * (#B : ℝ) ≤ (#Y : ℝ) ∧
      ∀ v ∈ X, ((2 / 3 : ℝ) - 2 * (1 / 9 : ℝ)) * (#B : ℝ) ≤
        ((cycleGraph 6).degreeIn Y v : ℝ) := by
  dsimp only
  set A : Finset (Fin 6) := {0, 2, 4}
  set B : Finset (Fin 6) := {1, 3, 5}
  have hAB : Disjoint A B := by decide
  refine ⟨?_, ?_⟩
  · intro hreg
    have h0sub : ({0} : Finset (Fin 6)) ⊆ A := by decide
    have h3sub : ({3} : Finset (Fin 6)) ⊆ B := by decide
    have hA_card : #A = 3 := by decide
    have hB_card : #B = 3 := by decide
    have h0c : (1 / 9 : ℝ) * #A ≤ #({0} : Finset (Fin 6)) := by norm_num [hA_card]
    have h3c : (1 / 9 : ℝ) * #B ≤ #({3} : Finset (Fin 6)) := by norm_num [hB_card]
    have hinter0 : (cycleGraph 6).interedges ({0} : Finset (Fin 6)) {3} = ∅ := by decide
    have hdens0 : ((cycleGraph 6).edgeDensity ({0} : Finset (Fin 6)) {3} : ℝ) = 0 := by
      simp [edgeDensity_def, hinter0]
    have hge := hreg h0sub h3sub h0c h3c
    linarith
  · have hA_ne : A.Nonempty := by decide
    have hB_ne : B.Nonempty := by decide
    have hdeg : ∀ v ∈ A, (2 / 3 : ℝ) * #B ≤ (cycleGraph 6).degreeIn B v := by
      have hB_card : #B = 3 := by decide
      have hdeg_nat : ∀ v ∈ A, 2 ≤ (cycleGraph 6).degreeIn B v := by decide
      intro v hv
      have hv2 : (2 : ℝ) ≤ (cycleGraph 6).degreeIn B v := Nat.ofNat_le_cast.mpr (hdeg_nat v hv)
      rw [hB_card]
      linarith
    exact exists_disjoint_isLowerRegularPair_of_degreeIn_ge (cycleGraph 6)
      (δ := (2 / 3 : ℝ)) (ε := (1 / 9 : ℝ))
      hAB hA_ne hB_ne (by norm_num) hdeg (by norm_num) (by norm_num)

end LowerRegularExtraction

end Papers.arxiv_2503_00644
