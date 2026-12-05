module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Guru Sharan, "Rook decomposition of the
   Partition function", arXiv:2507.20260 (v1), https://arxiv.org/abs/2507.20260v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20260.GeneratingFiveFamilies

/-!
# Self-Conjugate Overlap Generating Series for Durfee Triangle `5`

This module formalizes the three self-conjugate overlap generating series from the proof of
Theorem `\ref{F5T}` in N. Guru Sharan, "Rook decomposition of the Partition function"
(`arXiv:2507.20260v1`):

1. **Overlap `A5 ∩ A5^c` (`\eqref{F5TAa}`)**: `ydSeries_isTypeA5_and_transpose`, showing that the
   42 partitions of both Type A and A$^c$ (`m = 0` in Type A) form a finite polynomial generating
   series of degrees `15` through `25`.
2. **Overlap `B5 ∩ B5^c` (`\eqref{F5TBb}`)**: `ydSeries_isTypeB5_and_transpose_mul_denom`,
   identifying the cleared-denominator rational identity for partitions of both Type B and B$^c$
   (`ℓ = 0` in Type B).
3. **Overlap `C5 ∩ C5^c` (`\eqref{F5TCc}`)**: `ydSeries_isTypeC5_and_transpose_mul_denom`,
   identifying the cleared-denominator rational identity for partitions of both Type C and C$^c$
   (`r = 0` in Type C).

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, Theorem `\ref{F5T}`, L978–984):
  `ydSeries_isTypeA5_and_transpose` (`\eqref{F5TAa}`), `ydSeries_isTypeB5_and_transpose_mul_denom`
  (`\eqref{F5TBb}`), and `ydSeries_isTypeC5_and_transpose_mul_denom` (`\eqref{F5TCc}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2507_20260

open scoped Finset

/-! ### Private partition-counting and `Finset`-sum helpers -/

private lemma lt_colLen_iff_lt_rowLen (μ : YoungDiagram) (i j : ℕ) :
    i < μ.colLen j ↔ j < μ.rowLen i :=
  YoungDiagram.mem_iff_lt_colLen.symm.trans YoungDiagram.mem_iff_lt_rowLen

private lemma sortedGE_replicate (k a : ℕ) : (List.replicate k a).SortedGE := by
  induction k with
  | zero => exact List.sortedGE_nil
  | succ k ih =>
    rw [List.replicate_succ, List.sortedGE_cons]
    exact ⟨fun b hb ↦ by rw [(List.mem_replicate.mp hb).2], ih⟩

private lemma card_partition_filter_eq_card_finset {n : ℕ} {α : Type*}
    (P : YoungDiagram → Prop) [DecidablePred P] (S : Finset α) (w : α → List ℕ)
    (hw : ∀ t ∈ S, (w t).SortedGE) (hpos : ∀ t ∈ S, ∀ x ∈ w t, 0 < x)
    (hsum : ∀ t ∈ S, (w t).sum = n)
    (hP : ∀ t (ht : t ∈ S), P (YoungDiagram.ofRowLens (w t) (hw t ht)))
    (hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, w t₁ = w t₂ → t₁ = t₂)
    (hsurj : ∀ p : Nat.Partition n, P (YoungDiagram.ofPartition p) →
      ∃ t ∈ S, (YoungDiagram.ofPartition p).rowLens = w t) :
    #((Finset.univ : Finset (Nat.Partition n)).filter
        fun p ↦ P (YoungDiagram.ofPartition p)) = #S := by
  refine (Finset.card_bij
    (fun t ht ↦ mkPartitionOfRowLens (w t) (hw t ht) (hpos t ht) (hsum t ht))
    (fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ofPartition_mkPartitionOfRowLens]
      exact hP t ht)
    (fun t₁ ht₁ t₂ ht₂ heq ↦ by
      have hrl := congrArg (fun p ↦ (YoungDiagram.ofPartition p).rowLens) heq
      rw [rowLens_mkPartitionOfRowLens, rowLens_mkPartitionOfRowLens] at hrl
      exact hinj t₁ ht₁ t₂ ht₂ hrl)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      obtain ⟨t, ht, hrl⟩ := hsurj p hp
      exact ⟨t, ht, ((eq_mkPartitionOfRowLens_iff p (w t) _ _ _).mpr hrl).symm⟩)).symm

private lemma sum_range_eq_ite {N a b : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (∑ x ∈ Finset.range (N + 1), if a + x = b ∧ P x then (1 : ℤ) else 0) =
      if a ≤ b ∧ b - a ≤ N ∧ P (b - a) then 1 else 0 := by
  by_cases h : a ≤ b ∧ b - a ≤ N ∧ P (b - a)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), Finset.sum_eq_single (b - a)]
    · exact ite_eq_left_iff.mpr fun hn ↦ absurd ⟨by omega, h.2.2⟩ hn
    · intro x _ hne; exact ite_eq_right_iff.mpr fun hx ↦ absurd (by omega) hne
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right_iff.mpr (fun hn ↦ absurd hn h)]
    refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right_iff.mpr fun hx' ↦ ?_
    rw [Finset.mem_range] at hx
    exact absurd ⟨by omega, by omega, by simpa [show b - a = x by omega] using hx'.2⟩ h

private lemma sum_range_eq_ite_true {N a b : ℕ} :
    (∑ x ∈ Finset.range (N + 1), if a + x = b then (1 : ℤ) else 0) =
      if a ≤ b ∧ b - a ≤ N then 1 else 0 := by
  simpa using sum_range_eq_ite (N := N) (a := a) (b := b) (fun _ ↦ True)

private lemma sum_range_restrict {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range a, f x = ∑ x ∈ Finset.range b, if x < a then f x else 0 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hab)]
  · exact Finset.sum_congr rfl fun x hx ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h).symm
  · exact fun x _ hnot ↦ ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hnot)

private lemma coeff_sum_range_X_pow (U d : ℕ) :
    (∑ r ∈ Finset.range U, (PowerSeries.X ^ r : PowerSeries ℤ)).coeff d =
      if d < U then 1 else 0 := by
  rw [map_sum]; simp_rw [PowerSeries.coeff_X_pow]
  by_cases hd : d < U
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hd h), Finset.sum_eq_single d]
    · simp
    · intro r _ hne; exact ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm
    · intro hnot; exact absurd (Finset.mem_range.mpr hd) hnot
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    refine Finset.sum_eq_zero fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    rw [Finset.mem_range] at hr; omega

private noncomputable def box4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)

private lemma mem_box4 {n a b c d : ℕ} :
    (a, b, c, d) ∈ box4 n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n := by
  simp only [box4, Finset.mem_product, Finset.mem_range]; omega

private lemma card_filter_box4 (n : ℕ) (P : ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    (#((box4 n).filter P) : ℤ) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          if P (a, b, c, d) then (1 : ℤ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [box4, Finset.sum_product, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ### Overlap `A5 ∩ A5^c` generating function (`\eqref{F5TAa}`) -/

private lemma isTypeA5_and_transpose_rowLen_iff {μ : YoungDiagram} :
    isTypeA5 μ ∧ isTypeA5 μ.transpose ↔
      μ.rowLen 0 = 5 ∧ 4 ≤ μ.rowLen 1 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        1 ≤ μ.rowLen 4 ∧ μ.rowLen 5 = 0 := by
  constructor
  · intro h
    obtain ⟨_, h1, h2, h3, h4, h5⟩ := isTypeA5_rowLen_iff.mp h.1
    obtain ⟨_, h0⟩ := isTypeA5_transpose_iff.mp h.2
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hA : isTypeA5 μ := isTypeA5_rowLen_iff.mpr ⟨by omega, h1, h2, h3, h4, h5⟩
    have hd : durfeeTriangle μ = 5 := (isTypeA5_iff.mp hA).1
    exact ⟨hA, isTypeA5_transpose_iff.mpr ⟨hd, h0⟩⟩

private def wAA5 (l r s p : ℕ) : List ℕ :=
  [5, 4 + l, 3 + r, 2 + s, 1 + p]

private lemma wAA5_sortedGE {l r s p : ℕ} (hl : l ≤ 1) (hrl : r ≤ l + 1) (hsr : s ≤ r + 1)
    (hps : p ≤ s + 1) : (wAA5 l r s p).SortedGE := by
  dsimp only [wAA5]
  rw [List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons,
    List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_,
    fun _ hb ↦ absurd hb List.not_mem_nil, List.sortedGE_nil⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl <;> omega
  · rcases hb with rfl; omega

private lemma wAA5_pos (l r s p : ℕ) : ∀ x ∈ wAA5 l r s p, 0 < x := by
  intro x hx; simp only [wAA5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma wAA5_sum (l r s p : ℕ) : (wAA5 l r s p).sum = 15 + l + r + s + p := by
  simp only [wAA5, List.sum_cons, List.sum_nil]; omega

private lemma wAA5_rowLen {l r s p : ℕ} (hw : (wAA5 l r s p).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wAA5 l r s p) hw).rowLen i = (wAA5 l r s p).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wAA5_pos l r s p)]

private noncomputable def seriesAA5 : PowerSeries ℤ :=
  PowerSeries.X ^ 15 *
    ∑ l ∈ Finset.range 2, ∑ r ∈ Finset.range (l + 2),
      ∑ s ∈ Finset.range (r + 2), ∑ p ∈ Finset.range (s + 2),
        PowerSeries.X ^ (l + r + s + p)

private lemma ydSeries_isTypeA5_and_transpose_eq :
    ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) = seriesAA5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (Finset.range 2 ×ˢ Finset.range 3 ×ˢ Finset.range 4 ×ˢ Finset.range 5).filter
    fun t : ℕ × ℕ × ℕ × ℕ ↦
      t.2.1 ≤ t.1 + 1 ∧ t.2.2.1 ≤ t.2.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1 + 1 ∧
        15 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeA5 (YoungDiagram.ofPartition p) ∧
            isTypeA5 (YoungDiagram.ofPartition p).transpose) = #S := by
    refine card_partition_filter_eq_card_finset
      (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) S
      (fun t ↦ wAA5 t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
        exact wAA5_sortedGE (by omega) ht.2.1 ht.2.2.1 ht.2.2.2.1)
      (fun t _ ↦ wAA5_pos _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wAA5_sum]; exact ht.2.2.2.2)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht'
        have hr := wAA5_rowLen (wAA5_sortedGE (l := t.1) (by omega) ht'.2.1 ht'.2.2.1
          ht'.2.2.2.1)
        rw [isTypeA5_and_transpose_rowLen_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals rw [hr]; simp [wAA5])
      (fun t₁ _ t₂ _ heq ↦ by
        simp only [wAA5, List.cons.injEq, true_and, and_true] at heq; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeA5_and_transpose_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨hr0, h1, h2, h3, h4, h5⟩ := hp
        let l := μ.rowLen 1 - 4; let r := μ.rowLen 2 - 3
        let s := μ.rowLen 3 - 2; let q := μ.rowLen 4 - 1
        have hl : l ≤ 1 := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl : r ≤ l + 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        have hsr : s ≤ r + 1 := by have := μ.rowLen_anti 2 3 (by omega); omega
        have hqs : q ≤ s + 1 := by have := μ.rowLen_anti 3 4 (by omega); omega
        have hrlens : μ.rowLens = wAA5 l r s q :=
          rowLens_eq_of_forall_rowLen_getD (wAA5_pos l r s q) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
              rfl | rfl | rfl | rfl | rfl | hi5
            · simp [wAA5, hr0]
            · simp [wAA5, l]; omega
            · simp [wAA5, r]; omega
            · simp [wAA5, s]; omega
            · simp [wAA5, q]; omega
            · have := (μ.rowLen_anti 5 i hi5).trans h5.le
              have hget := List.getD_eq_default (wAA5 l r s q) 0 (by simp [wAA5]; omega)
              omega
        have hsum : (wAA5 l r s q).sum = n := by
          rw [← hrlens, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wAA5_sum] at hsum
        refine ⟨(l, r, s, q), ?_, hrlens⟩
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega)
  rw [hbij, Finset.card_filter, Nat.cast_sum]
  simp only [Finset.sum_product, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  dsimp only [seriesAA5]
  simp_rw [Finset.mul_sum, ← pow_add, map_sum, PowerSeries.coeff_X_pow]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl' : l < 2 := Finset.mem_range.mp hl
  conv_rhs => rw [sum_range_restrict (by omega : l + 2 ≤ 3)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hrl : r < l + 2
  · conv_rhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrl h),
      sum_range_restrict (by omega : r + 2 ≤ 4)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hsr : s < r + 2
    · conv_rhs => rw [ite_eq_left_iff.mpr (fun h ↦ absurd hsr h),
        sum_range_restrict (by omega : s + 2 ≤ 5)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> first | rfl | omega
    · conv_rhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hsr)]
      exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · conv_rhs => rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrl)]
    exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun p _ ↦
      ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for partitions of both Type `A` and `A^c` with Durfee triangle `5`. -/
theorem ydSeries_isTypeA5_and_transpose :
    ydSeries (fun μ ↦ isTypeA5 μ ∧ isTypeA5 μ.transpose) =
      PowerSeries.X ^ 15 *
        (1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 + 7 * PowerSeries.X ^ 3 +
          7 * PowerSeries.X ^ 4 + 5 * PowerSeries.X ^ 5 + 5 * PowerSeries.X ^ 6 +
          3 * PowerSeries.X ^ 7 + 2 * PowerSeries.X ^ 8 + PowerSeries.X ^ 9 +
          PowerSeries.X ^ 10) := by
  rw [ydSeries_isTypeA5_and_transpose_eq]
  dsimp only [seriesAA5]
  congr 1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_add, pow_zero, pow_one]
  ring

/-! ### Overlap `B5 ∩ B5^c` generating function (`\eqref{F5TBb}`) -/

private lemma isTypeB5_and_transpose_rowLen_iff {μ : YoungDiagram} :
    isTypeB5 μ ∧ isTypeB5 μ.transpose ↔
      6 ≤ μ.rowLen 0 ∧ μ.rowLen 1 = 4 ∧ 3 ≤ μ.rowLen 2 ∧ 2 ≤ μ.rowLen 3 ∧
        μ.rowLen 4 = 1 ∧ 1 ≤ μ.rowLen 5 := by
  constructor
  · intro h
    obtain ⟨h0, _, h2, h3, h4, h5⟩ := isTypeB5_rowLen_iff.mp h.1
    obtain ⟨_, _, _, h1⟩ := isTypeB5_transpose_iff.mp h.2
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hB : isTypeB5 μ := isTypeB5_rowLen_iff.mpr ⟨h0, by omega, h2, h3, h4, h5⟩
    have hd : durfeeTriangle μ = 5 := (isTypeB5_iff.mp hB).1
    exact ⟨hB, isTypeB5_transpose_iff.mpr ⟨hd, h0, h5, h1⟩⟩

private def wBB5 (m p r s : ℕ) : List ℕ :=
  [6 + m, 4, 3 + r, 2 + s] ++ List.replicate (p + 2) 1

private lemma wBB5_sortedGE {m p r s : ℕ} (hr : r ≤ 1) (hs : s ≤ r + 1) :
    (wBB5 m p r s).SortedGE := by
  dsimp only [wBB5]
  rw [List.cons_append, List.sortedGE_cons, List.cons_append, List.sortedGE_cons,
    List.cons_append, List.sortedGE_cons, List.cons_append, List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, sortedGE_replicate _ _⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | rfl | rfl | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | rfl | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | ⟨_, rfl⟩ <;> omega
  · simp only [List.nil_append, List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩; omega

private lemma wBB5_pos (m p r s : ℕ) : ∀ x ∈ wBB5 m p r s, 0 < x := by
  intro x hx
  simp only [wBB5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega

private lemma wBB5_sum (m p r s : ℕ) : (wBB5 m p r s).sum = 17 + m + p + r + s := by
  simp only [wBB5, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul, mul_one]; omega

private lemma wBB5_rowLen {m p r s : ℕ} (hw : (wBB5 m p r s).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wBB5 m p r s) hw).rowLen i = (wBB5 m p r s).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wBB5_pos m p r s)]

private noncomputable def halfSeriesB5 : PowerSeries ℤ :=
  stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))

private noncomputable def polyBB5 : PowerSeries ℤ :=
  1 + 2 * PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3

private noncomputable def seriesBB5 : PowerSeries ℤ :=
  PowerSeries.X ^ 17 * (halfSeriesB5 * halfSeriesB5 * polyBB5)

private lemma coeff_halfSeriesB5_sq (a n : ℕ) (han : a ≤ n) :
    (halfSeriesB5 * halfSeriesB5).coeff a =
      ∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1),
        if m + p = a then (1 : ℤ) else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hL :
      ∑ m ∈ Finset.range (a + 1), halfSeriesB5.coeff m * halfSeriesB5.coeff (a - m) =
        ∑ m ∈ Finset.range (a + 1), (1 : ℤ) :=
    Finset.sum_congr rfl fun m _ ↦ by
      dsimp only [halfSeriesB5]
      rw [coeff_stepSum_one_const_one, coeff_stepSum_one_const_one, mul_one]
  rw [hL, sum_range_restrict (by omega : a + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_range_eq_ite_true]
  split_ifs <;> first | rfl | omega

private lemma coeff_polyBB5 (b n : ℕ) (hn : 3 ≤ n) :
    polyBB5.coeff b =
      ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        if r + s = b ∧ r ≤ 1 ∧ s ≤ r + 1 then (1 : ℤ) else 0 := by
  have hR :
      (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        if r + s = b ∧ r ≤ 1 ∧ s ≤ r + 1 then (1 : ℤ) else 0) =
      ∑ r ∈ Finset.range 2, ∑ s ∈ Finset.range 3,
        if r + s = b ∧ r ≤ 1 ∧ s ≤ r + 1 then (1 : ℤ) else 0 := by
    rw [sum_range_restrict (by omega : 2 ≤ n + 1)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r < 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr h),
        sum_range_restrict (by omega : 3 ≤ n + 1)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr)]
      exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hR]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  dsimp only [polyBB5]
  rw [two_mul]
  simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  rcases b with _ | _ | _ | _ | b <;> simp

private lemma ydSeries_isTypeB5_and_transpose_eq :
    ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) = seriesBB5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box4 n).filter fun t : ℕ × ℕ × ℕ × ℕ ↦
    17 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧ t.2.2.1 ≤ 1 ∧ t.2.2.2 ≤ t.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeB5 (YoungDiagram.ofPartition p) ∧
            isTypeB5 (YoungDiagram.ofPartition p).transpose) = #S := by
    refine card_partition_filter_eq_card_finset
      (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) S
      (fun t ↦ wBB5 t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wBB5_sortedGE ht.2.2.1 ht.2.2.2)
      (fun t _ ↦ wBB5_pos _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wBB5_sum]; exact ht.2.1)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter] at ht'
        rw [isTypeB5_and_transpose_rowLen_iff]
        have hr := wBB5_rowLen (wBB5_sortedGE (m := t.1) (p := t.2.1) ht'.2.2.1 ht'.2.2.2)
        have h4 : (wBB5 t.1 t.2.1 t.2.2.1 t.2.2.2).getD 4 0 = 1 := by
          rw [wBB5, List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp), List.getElem_replicate]
        have h5 : (wBB5 t.1 t.2.1 t.2.2.1 t.2.2.2).getD 5 0 = 1 := by
          rw [wBB5, List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp), List.getElem_replicate]
        refine ⟨by rw [hr]; simp [wBB5], by rw [hr]; simp [wBB5],
          by rw [hr]; simp [wBB5], by rw [hr]; simp [wBB5],
          by rw [hr, h4], by rw [hr, h5]⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) heq
        have h3 := congrArg (fun l : List ℕ ↦ l.getD 3 0) heq
        have hl := congrArg List.length heq
        simp [wBB5] at h0 h2 h3 hl; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeB5_and_transpose_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
        have hcol : 6 ≤ μ.colLen 0 := by
          have := (lt_colLen_iff_lt_rowLen μ 5 0).mpr (by omega); omega
        let m := μ.rowLen 0 - 6; let q := μ.colLen 0 - 6
        let r := μ.rowLen 2 - 3; let s := μ.rowLen 3 - 2
        have hrl : μ.rowLens = wBB5 m q r s :=
          rowLens_eq_of_forall_rowLen_getD (wBB5_pos m q r s) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
                (4 ≤ i ∧ i < 6 + q) ∨ 6 + q ≤ i) with
              rfl | rfl | rfl | rfl | ⟨hi4, hiq⟩ | hiq
            · simp [wBB5, m]; omega
            · simp [wBB5, h1]
            · simp [wBB5, r]; omega
            · simp [wBB5, s]; omega
            · have hle1 := (μ.rowLen_anti 4 i hi4).trans h4.le
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              have hget : (wBB5 m q r s).getD i 0 = 1 := by
                rw [wBB5, List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_replicate]
              omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              have hget : (wBB5 m q r s).getD i 0 = 0 :=
                List.getD_eq_default _ 0 (by simp [wBB5]; omega)
              omega
        have hsum : (wBB5 m q r s).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wBB5_sum] at hsum
        have hr1 : r ≤ 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        have hsr : s ≤ r + 1 := by have := μ.rowLen_anti 2 3 (by omega); omega
        exact ⟨(m, q, r, s), by simp only [S, Finset.mem_filter, mem_box4]; omega, hrl⟩)
  rw [hbij, card_filter_box4]
  dsimp only [seriesBB5]
  rw [coeff_X_pow_mul]
  by_cases hn : 17 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul :
        (∑ a ∈ Finset.range (n - 17 + 1),
          (halfSeriesB5 * halfSeriesB5).coeff a * polyBB5.coeff (n - 17 - a)) =
        ∑ a ∈ Finset.range (n - 17 + 1),
          (∑ m ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (n + 1),
            if m + p = a then (1 : ℤ) else 0) *
          (∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            if r + s = n - 17 - a ∧ r ≤ 1 ∧ s ≤ r + 1 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have := Finset.mem_range.mp ha
        rw [coeff_halfSeriesB5_sq a n (by omega), coeff_polyBB5 (n - 17 - a) n (by omega)]
    rw [hmul]; symm
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hcond : 17 + m + p + r + s = n ∧ r ≤ 1 ∧ s ≤ r + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Finset.sum_eq_single (m + p)]
      · simp [hcond.2.1, hcond.2.2, show r + s = n - 17 - (m + p) by omega]
      · intro a _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_range.mp ha
        split_ifs with h1 h2 <;> simp only [mul_zero, mul_one]
        exact absurd ⟨by omega, h2.2.1, h2.2.2⟩ hcond
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun p _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for partitions of both Type `B` and `B^c` with Durfee triangle `5`. -/
theorem ydSeries_isTypeB5_and_transpose_mul_denom :
    ydSeries (fun μ ↦ isTypeB5 μ ∧ isTypeB5 μ.transpose) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X)) =
      PowerSeries.X ^ 17 *
        (1 + PowerSeries.X - 2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3 +
          PowerSeries.X ^ 6) := by
  rw [ydSeries_isTypeB5_and_transpose_eq]
  dsimp only [seriesBB5]
  have hs : (1 - PowerSeries.X) * halfSeriesB5 = 1 := by
    simpa [halfSeriesB5] using
      one_sub_X_pow_mul_stepSum_const (k := 1) le_rfl (1 : PowerSeries ℤ)
  calc
    PowerSeries.X ^ 17 * (halfSeriesB5 * halfSeriesB5 * polyBB5) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X))
      = PowerSeries.X ^ 17 *
          (((1 - PowerSeries.X) * halfSeriesB5) * ((1 - PowerSeries.X) * halfSeriesB5)) *
          ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * polyBB5) := by ring
    _ = PowerSeries.X ^ 17 * ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X) * polyBB5) := by
          rw [hs, mul_one, mul_one]
    _ = _ := by dsimp only [polyBB5]; ring

/-! ### Overlap `C5 ∩ C5^c` generating function (`\eqref{F5TCc}`) -/

private lemma isTypeC5_and_transpose_rowLen_iff {μ : YoungDiagram} :
    isTypeC5 μ ∧ isTypeC5 μ.transpose ↔
      6 ≤ μ.rowLen 0 ∧ 5 ≤ μ.rowLen 1 ∧ μ.rowLen 2 = 3 ∧ μ.rowLen 3 = 2 ∧
        μ.rowLen 4 = 2 ∧ 1 ≤ μ.rowLen 5 := by
  constructor
  · intro h
    obtain ⟨h0, h1, _, h3, h4, h5⟩ := isTypeC5_rowLen_iff.mp h.1
    obtain ⟨_, _, _, _, _, h2⟩ := isTypeC5_transpose_iff.mp h.2
    exact ⟨h0, h1, h2, h3, h4, h5⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    have hC : isTypeC5 μ := isTypeC5_rowLen_iff.mpr ⟨h0, h1, by omega, h3, h4, h5⟩
    have hd : durfeeTriangle μ = 5 := (isTypeC5_iff.mp hC).1
    exact ⟨hC, isTypeC5_transpose_iff.mpr ⟨hd, h0, h1, by omega, h5, h2⟩⟩

private def wCC5 (m l p s : ℕ) : List ℕ :=
  [6 + m, 5 + l, 3, 2] ++ List.replicate (1 + s) 2 ++ List.replicate (p + 1 - s) 1

private lemma wCC5_sortedGE {m l p s : ℕ} (hlm : l ≤ m + 1) : (wCC5 m l p s).SortedGE := by
  dsimp only [wCC5]
  rw [List.append_assoc, List.cons_append, List.sortedGE_cons, List.cons_append,
    List.sortedGE_cons, List.cons_append, List.sortedGE_cons, List.cons_append,
    List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, false_or,
      List.mem_replicate] at hb
    rcases hb with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.nil_append, List.mem_append, List.mem_replicate] at hb
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · rw [List.nil_append, List.sortedGE_append]
    exact ⟨sortedGE_replicate _ _, sortedGE_replicate _ _, fun a ha b hb ↦ by
      rw [(List.mem_replicate.mp ha).2, (List.mem_replicate.mp hb).2]; omega⟩

private lemma wCC5_pos (m l p s : ℕ) : ∀ x ∈ wCC5 m l p s, 0 < x := by
  intro x hx
  simp only [wCC5, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma wCC5_sum {m l p s : ℕ} (hsp : s ≤ p + 1) :
    (wCC5 m l p s).sum = 19 + m + l + p + s := by
  simp only [wCC5, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul]; omega

private lemma wCC5_rowLen {m l p s : ℕ} (hw : (wCC5 m l p s).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wCC5 m l p s) hw).rowLen i = (wCC5 m l p s).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wCC5_pos m l p s)]

private lemma wCC5_getD_mid {m l p s i : ℕ} (hi4 : 4 ≤ i) (his : i < 5 + s) :
    (wCC5 m l p s).getD i 0 = 2 := by
  rw [wCC5, List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_replicate]

private lemma wCC5_getD_tail {m l p s i : ℕ} (hsp : s ≤ p + 1) (his : 5 + s ≤ i)
    (hip : i < 6 + p) : (wCC5 m l p s).getD i 0 = 1 := by
  rw [wCC5, List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_replicate]

private noncomputable def halfSeriesC5 : PowerSeries ℤ :=
  stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l)

private noncomputable def seriesCC5 : PowerSeries ℤ :=
  PowerSeries.X ^ 19 * (halfSeriesC5 * halfSeriesC5)

private lemma coeff_halfSeriesC5 (a n : ℕ) (han : a ≤ n) :
    halfSeriesC5.coeff a =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        if m + l = a ∧ l ≤ m + 1 then (1 : ℤ) else 0 := by
  dsimp only [halfSeriesC5]
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [coeff_sum_range_X_pow]
  rw [sum_range_restrict (by omega : a + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sum_range_eq_ite (N := n) (a := m) (b := a) (fun l ↦ l ≤ m + 1)]
  split_ifs <;> first | rfl | omega

private lemma ydSeries_isTypeC5_and_transpose_eq :
    ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) = seriesCC5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box4 n).filter fun t : ℕ × ℕ × ℕ × ℕ ↦
    19 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n ∧ t.2.1 ≤ t.1 + 1 ∧ t.2.2.2 ≤ t.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeC5 (YoungDiagram.ofPartition p) ∧
            isTypeC5 (YoungDiagram.ofPartition p).transpose) = #S := by
    refine card_partition_filter_eq_card_finset
      (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) S
      (fun t ↦ wCC5 t.1 t.2.1 t.2.2.1 t.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wCC5_sortedGE ht.2.2.1)
      (fun t _ ↦ wCC5_pos _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wCC5_sum ht.2.2.2]; exact ht.2.1)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter] at ht'
        rw [isTypeC5_and_transpose_rowLen_iff]
        have hr := wCC5_rowLen (wCC5_sortedGE (p := t.2.2.1) (s := t.2.2.2) ht'.2.2.1)
        have h4 : (wCC5 t.1 t.2.1 t.2.2.1 t.2.2.2).getD 4 0 = 2 :=
          wCC5_getD_mid le_rfl (by omega)
        have h5 : 1 ≤ (wCC5 t.1 t.2.1 t.2.2.1 t.2.2.2).getD 5 0 := by
          by_cases hs0 : 0 < t.2.2.2
          · rw [wCC5_getD_mid (by decide) (by omega)]; decide
          · rw [wCC5_getD_tail ht'.2.2.2 (by omega) (by omega)]
        refine ⟨by rw [hr]; simp [wCC5], by rw [hr]; simp [wCC5],
          by rw [hr]; simp [wCC5], by rw [hr]; simp [wCC5],
          by rw [hr, h4], by rw [hr]; exact h5⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [S, Finset.mem_filter] at ht₁ ht₂
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) heq
        have hl := congrArg List.length heq
        have hcp := congrArg (fun l : List ℕ ↦ l.countP fun x ↦ decide (1 < x)) heq
        simp only [wCC5, List.append_assoc, List.cons_append, List.getD_cons_zero,
          List.getD_cons_succ] at h0 h1
        simp only [wCC5, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, List.countP_append, List.countP_cons, List.countP_nil,
          List.countP_replicate] at hl hcp
        have hd1 : decide (1 < 6 + t₁.1) = true := decide_eq_true (by omega)
        have hd2 : decide (1 < 5 + t₁.2.1) = true := decide_eq_true (by omega)
        have hd3 : decide (1 < 6 + t₂.1) = true := decide_eq_true (by omega)
        have hd4 : decide (1 < 5 + t₂.2.1) = true := decide_eq_true (by omega)
        simp [hd1, hd2, hd3, hd4] at hcp
        ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeC5_and_transpose_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
        have hcol0 : 6 ≤ μ.colLen 0 := by
          have := (lt_colLen_iff_lt_rowLen μ 5 0).mpr (by omega); omega
        have hcol1 : 5 ≤ μ.colLen 1 := by
          have := (lt_colLen_iff_lt_rowLen μ 4 1).mpr (by omega); omega
        let m := μ.rowLen 0 - 6; let l := μ.rowLen 1 - 5
        let q := μ.colLen 0 - 6; let s := μ.colLen 1 - 5
        have hsq : s ≤ q + 1 := by have := μ.colLen_anti 0 1 (by omega); omega
        have hrl : μ.rowLens = wCC5 m l q s :=
          rowLens_eq_of_forall_rowLen_getD (wCC5_pos m l q s) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < 5 + s) ∨
                (5 + s ≤ i ∧ i < 6 + q) ∨ 6 + q ≤ i) with
              rfl | rfl | rfl | rfl | ⟨hi4, his⟩ | ⟨his, hiq⟩ | hiq
            · simp [wCC5, m]; omega
            · simp [wCC5, l]; omega
            · simp [wCC5, h2]
            · simp [wCC5, h3]
            · have hle2 := (μ.rowLen_anti 4 i hi4).trans h4.le
              have hge2 : 2 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 1).mp (by omega); omega
              rw [wCC5_getD_mid hi4 his]; omega
            · have hle1 : μ.rowLen i ≤ 1 := by
                by_contra! hgt; have := (lt_colLen_iff_lt_rowLen μ i 1).mpr (by omega); omega
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              rw [wCC5_getD_tail hsq his hiq]; omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              rw [List.getD_eq_default _ 0 (by simp [wCC5]; omega), h0i]
        have hsum : (wCC5 m l q s).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wCC5_sum hsq] at hsum
        have hlm : l ≤ m + 1 := by have := μ.rowLen_anti 0 1 (by omega); omega
        exact ⟨(m, l, q, s), by simp only [S, Finset.mem_filter, mem_box4]; omega, hrl⟩)
  rw [hbij, card_filter_box4]
  dsimp only [seriesCC5]
  rw [coeff_X_pow_mul]
  by_cases hn : 19 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul :
        (∑ a ∈ Finset.range (n - 19 + 1),
          halfSeriesC5.coeff a * halfSeriesC5.coeff (n - 19 - a)) =
        ∑ a ∈ Finset.range (n - 19 + 1),
          (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
            if m + l = a ∧ l ≤ m + 1 then (1 : ℤ) else 0) *
          (∑ p ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            if p + s = n - 19 - a ∧ s ≤ p + 1 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have := Finset.mem_range.mp ha
        rw [coeff_halfSeriesC5 a n (by omega), coeff_halfSeriesC5 (n - 19 - a) n (by omega)]
    rw [hmul]; symm
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hcond : 19 + m + l + p + s = n ∧ l ≤ m + 1 ∧ s ≤ p + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Finset.sum_eq_single (m + l)]
      · simp [hcond.2.1, hcond.2.2, show p + s = n - 19 - (m + l) by omega]
      · intro a _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_range.mp ha
        split_ifs with h1 h2 <;> simp only [mul_zero, mul_one]
        exact absurd ⟨by omega, h1.2, h2.2⟩ hcond
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for partitions of both Type `C` and `C^c` with Durfee triangle `5`. -/
theorem ydSeries_isTypeC5_and_transpose_mul_denom :
    ydSeries (fun μ ↦ isTypeC5 μ ∧ isTypeC5 μ.transpose) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2) =
      PowerSeries.X ^ 19 * (1 + PowerSeries.X - PowerSeries.X ^ 2) ^ 2 := by
  rw [ydSeries_isTypeC5_and_transpose_eq]
  dsimp only [seriesCC5]
  have h1 : (1 - PowerSeries.X) * halfSeriesC5 =
      1 + PowerSeries.X + PowerSeries.X ^ 3 * stepSum 2 (fun _ ↦ 1) := by
    have ht := one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 2
      (fun _ ↦ (1 : PowerSeries ℤ))
    simpa [halfSeriesC5, Finset.sum_range_succ, add_assoc] using ht
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 2) (by decide) 1
  have hhalf :
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5 =
        1 + PowerSeries.X - PowerSeries.X ^ 2 := by
    calc
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5
        = (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * halfSeriesC5) := by ring
      _ = (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X) +
            PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1)) := by
          rw [h1]; ring
      _ = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by rw [h2]; ring
  calc
    PowerSeries.X ^ 19 * (halfSeriesC5 * halfSeriesC5) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2)
      = PowerSeries.X ^ 19 *
          ((((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5) *
            (((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5)) := by ring
    _ = PowerSeries.X ^ 19 * (1 + PowerSeries.X - PowerSeries.X ^ 2) ^ 2 := by
          rw [hhalf]; ring

end Papers.arxiv_2507_20260
