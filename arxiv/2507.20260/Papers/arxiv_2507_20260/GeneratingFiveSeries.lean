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
# Individual Durfee-Triangle-5 Family Generating Series (`\eqref{F5TA}`–`\eqref{F5TC}`)

This module formalizes the cleared-denominator rational generating series in $\mathbb{Z}\llbracket
X \rrbracket$ for each of the three Durfee-triangle-5 partition families (`isTypeA5`, `isTypeB5`,
`isTypeC5`) from the proof of Theorem `\ref{F5T}` in N. Guru Sharan, "Rook decomposition of the
Partition function" (`arXiv:2507.20260v1`):

1. **Type `A5` generating series (`\eqref{F5TA}`)**: `ydSeries_isTypeA5_mul_denom`.
2. **Type `B5` generating series (`\eqref{F5TB}`)**: `ydSeries_isTypeB5_mul_denom`.
3. **Type `C5` generating series (`\eqref{F5TC}`)**: `ydSeries_isTypeC5_mul_denom`.

All declarations are proved from standard Lean axioms.

## Source correspondence

Source: `rook_paper_int_seq.tex` (`arXiv:2507.20260v1`):

- Section 3 (`Generating functions`, Theorem `\ref{F5T}`, `\eqref{F5TA}`, `\eqref{F5TB}`,
  `\eqref{F5TC}`, L721, L965–977): `ydSeries_isTypeA5_mul_denom`, `ydSeries_isTypeB5_mul_denom`,
  and `ydSeries_isTypeC5_mul_denom`.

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

private lemma sum_range_restrict {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℤ) :
    ∑ x ∈ Finset.range a, f x = ∑ x ∈ Finset.range b, if x < a then f x else 0 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hab)]
  · exact Finset.sum_congr rfl fun x hx ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hx) h).symm
  · exact fun x _ hnot ↦ ite_eq_right_iff.mpr (fun h ↦ absurd (Finset.mem_range.mpr h) hnot)

private lemma sum_range_change_bound {U N : ℕ} (f : ℕ → ℤ)
    (hf : ∀ x, N < x → f x = 0) :
    ∑ x ∈ Finset.range U, f x =
      ∑ x ∈ Finset.range (N + 1), if x < U then f x else 0 := by
  by_cases hU : U ≤ N + 1
  · exact sum_range_restrict hU f
  · have hsub :
        ∑ x ∈ Finset.range (N + 1), f x =
          ∑ x ∈ Finset.range (N + 1), if x < U then f x else 0 :=
      Finset.sum_congr rfl fun x hx ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (by rw [Finset.mem_range] at hx; omega) h).symm
    rw [← hsub]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun x _ hnot ↦ ?_
    rw [Finset.mem_range] at hnot
    exact hf x (by omega)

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

private lemma coeff_stepSum_one_mul (f : PowerSeries ℤ) (n : ℕ) :
    (stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ)) * f).coeff n =
      ∑ s ∈ Finset.range (n + 1), f.coeff (n - s) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [coeff_stepSum_one_const_one, one_mul]

private noncomputable def box5 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1) ×ˢ Finset.range (n + 1)

private lemma mem_box5 {n a b c d e : ℕ} :
    (a, b, c, d, e) ∈ box5 n ↔ a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n := by
  simp only [box5, Finset.mem_product, Finset.mem_range]; omega

private lemma card_filter_box5 (n : ℕ) (P : ℕ × ℕ × ℕ × ℕ × ℕ → Prop) [DecidablePred P] :
    (#((box5 n).filter P) : ℤ) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        ∑ c ∈ Finset.range (n + 1), ∑ d ∈ Finset.range (n + 1),
          ∑ e ∈ Finset.range (n + 1), if P (a, b, c, d, e) then (1 : ℤ) else 0 := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [box5, Finset.sum_product, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-! ### Type `A5` generating series (`\eqref{F5TA}`) -/

private def wA5 (m l r s p : ℕ) : List ℕ :=
  [5 + m, 4 + l, 3 + r, 2 + s, 1 + p]

private lemma wA5_sortedGE {m l r s p : ℕ} (hlm : l ≤ m + 1) (hrl : r ≤ l + 1)
    (hsr : s ≤ r + 1) (hps : p ≤ s + 1) : (wA5 m l r s p).SortedGE := by
  dsimp only [wA5]
  rw [List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons, List.sortedGE_cons,
    List.sortedGE_cons]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_,
    fun _ hb ↦ absurd hb List.not_mem_nil, List.sortedGE_nil⟩
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  · rcases hb with rfl | rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl | rfl <;> omega
  · rcases hb with rfl | rfl <;> omega
  · rcases hb with rfl; omega

private lemma wA5_pos (m l r s p : ℕ) : ∀ x ∈ wA5 m l r s p, 0 < x := by
  intro x hx; simp only [wA5, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma wA5_sum (m l r s p : ℕ) : (wA5 m l r s p).sum = 15 + m + l + r + s + p := by
  simp only [wA5, List.sum_cons, List.sum_nil]; omega

private lemma wA5_rowLen {m l r s p : ℕ} (hw : (wA5 m l r s p).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wA5 m l r s p) hw).rowLen i = (wA5 m l r s p).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wA5_pos m l r s p)]

private noncomputable def polyA5_0 (s : ℕ) : PowerSeries ℤ :=
  ∑ p ∈ Finset.range (s + 2), PowerSeries.X ^ p

private noncomputable def polyA5_1 (r : ℕ) : PowerSeries ℤ :=
  ∑ s ∈ Finset.range (r + 2), PowerSeries.X ^ s * polyA5_0 s

private noncomputable def polyA5_2 (l : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (l + 2), PowerSeries.X ^ r * polyA5_1 r

private noncomputable def seriesA5 : PowerSeries ℤ :=
  PowerSeries.X ^ 15 *
    stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * polyA5_2 l)

private lemma ydSeries_isTypeA5_eq : ydSeries isTypeA5 = seriesA5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box5 n).filter fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
    15 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = n ∧
      t.2.1 ≤ t.1 + 1 ∧ t.2.2.1 ≤ t.2.1 + 1 ∧ t.2.2.2.1 ≤ t.2.2.1 + 1 ∧
      t.2.2.2.2 ≤ t.2.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeA5 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeA5 S
      (fun t ↦ wA5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wA5_sortedGE ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2)
      (fun t _ ↦ wA5_pos _ _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wA5_sum]; exact ht.2.1)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter] at ht'
        have hr := wA5_rowLen (wA5_sortedGE (m := t.1) ht'.2.2.1 ht'.2.2.2.1
          ht'.2.2.2.2.1 ht'.2.2.2.2.2)
        rw [isTypeA5_rowLen_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals rw [hr]; simp [wA5])
      (fun t₁ _ t₂ _ heq ↦ by
        simp only [wA5, List.cons.injEq, and_true] at heq; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeA5_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
        let m := μ.rowLen 0 - 5; let l := μ.rowLen 1 - 4; let r := μ.rowLen 2 - 3
        let s := μ.rowLen 3 - 2; let q := μ.rowLen 4 - 1
        have hlm : l ≤ m + 1 := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl : r ≤ l + 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        have hsr : s ≤ r + 1 := by have := μ.rowLen_anti 2 3 (by omega); omega
        have hqs : q ≤ s + 1 := by have := μ.rowLen_anti 3 4 (by omega); omega
        have hrlens : μ.rowLens = wA5 m l r s q :=
          rowLens_eq_of_forall_rowLen_getD (wA5_pos m l r s q) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i) with
              rfl | rfl | rfl | rfl | rfl | hi5
            · simp [wA5, m]; omega
            · simp [wA5, l]; omega
            · simp [wA5, r]; omega
            · simp [wA5, s]; omega
            · simp [wA5, q]; omega
            · have := (μ.rowLen_anti 5 i hi5).trans h5.le
              have hget := List.getD_eq_default (wA5 m l r s q) 0 (by simp [wA5]; omega)
              omega
        have hsum : (wA5 m l r s q).sum = n := by
          rw [← hrlens, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wA5_sum] at hsum
        exact ⟨(m, l, r, s, q), by simp only [S, Finset.mem_filter, mem_box5]; omega, hrlens⟩)
  rw [hbij, card_filter_box5]
  have hsum_p :
      (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          ∑ p ∈ Finset.range (n + 1),
            if 15 + m + l + r + s + p = n ∧ l ≤ m + 1 ∧ r ≤ l + 1 ∧ s ≤ r + 1 ∧
                p ≤ s + 1 then (1 : ℤ) else 0) =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
          if 15 + m + l + r + s ≤ n ∧ n - (15 + m + l + r + s) ≤ n ∧ l ≤ m + 1 ∧
              r ≤ l + 1 ∧ s ≤ r + 1 ∧ n - (15 + m + l + r + s) ≤ s + 1 then (1 : ℤ)
            else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    exact sum_range_eq_ite (N := n) (a := 15 + m + l + r + s) (b := n)
      fun p ↦ l ≤ m + 1 ∧ r ≤ l + 1 ∧ s ≤ r + 1 ∧ p ≤ s + 1
  rw [hsum_p]
  dsimp only [seriesA5]
  rw [coeff_X_pow_mul]
  by_cases hn : 15 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), coeff_stepSum_of_one_le le_rfl, Nat.div_one]
    simp_rw [Nat.one_mul, coeff_sum_range_X_pow_mul, polyA5_2, coeff_sum_range_X_pow_mul,
      polyA5_1, coeff_sum_range_X_pow_mul, polyA5_0, coeff_sum_range_X_pow]
    rw [sum_range_restrict (by omega : n - 15 + 1 ≤ n + 1)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases hm' : m < n - 15 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
        sum_range_restrict (by omega : m + 2 ≤ n + 1)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      by_cases hl' : l < m + 2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl' h)]
        by_cases hl_le : l ≤ n - 15 - m
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl_le h),
            sum_range_restrict (by omega : l + 2 ≤ n + 1)]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr' : r < l + 2
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr' h)]
            by_cases hr_le : r ≤ n - 15 - m - l
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hr_le h),
                sum_range_restrict (by omega : r + 2 ≤ n + 1)]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              split_ifs <;> first | rfl | omega
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr_le)]
              exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr')]
            exact Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_le)]
          exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
            ite_eq_right_iff.mpr fun h ↦ by omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl')]
        exact Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
          ite_eq_right_iff.mpr fun h ↦ by omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
      exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `A` partitions with Durfee triangle size `5`. -/
theorem ydSeries_isTypeA5_mul_denom :
    ydSeries isTypeA5 *
        ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 5)) =
      PowerSeries.X ^ 15 *
        (1 + 4 * PowerSeries.X + 5 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 -
          PowerSeries.X ^ 4 - 8 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 6 -
          8 * PowerSeries.X ^ 7 - 2 * PowerSeries.X ^ 8 + 5 * PowerSeries.X ^ 9 +
          9 * PowerSeries.X ^ 10 + 7 * PowerSeries.X ^ 11 + 3 * PowerSeries.X ^ 12 -
          PowerSeries.X ^ 13 - 4 * PowerSeries.X ^ 14 - 2 * PowerSeries.X ^ 15 -
          2 * PowerSeries.X ^ 16 + PowerSeries.X ^ 20) := by
  rw [ydSeries_isTypeA5_eq]; dsimp only [seriesA5]
  set S_A := stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * polyA5_2 l)
  have h1 : (1 - PowerSeries.X) * S_A =
      (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
        PowerSeries.X ^ 3 * stepSum 2 (fun m ↦ polyA5_2 (m + 2)) := by
    simpa [S_A, Finset.sum_range_succ] using
      one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 2 polyA5_2
  have hdiff2 :
      (fun m ↦ polyA5_2 (m + 3) - polyA5_2 (m + 2)) =
        fun m ↦ PowerSeries.X ^ (m + 4) * polyA5_1 (m + 4) := by
    funext m; dsimp only [polyA5_2]
    rw [show m + 3 + 2 = (m + 2 + 2) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyA5_2 (m + 2)) =
      polyA5_2 2 + PowerSeries.X ^ 6 * stepSum 3 (fun m ↦ polyA5_1 (m + 4)) := by
    rw [one_sub_X_pow_mul_stepSum (k := 2) (by decide), hdiff2, stepSum_shift_X_pow 2 4]; ring
  have hdiff1 :
      (fun m ↦ polyA5_1 (m + 5) - polyA5_1 (m + 4)) =
        fun m ↦ PowerSeries.X ^ (m + 6) * polyA5_0 (m + 6) := by
    funext m; dsimp only [polyA5_1]
    rw [show m + 5 + 2 = (m + 4 + 2) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
  have h3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyA5_1 (m + 4)) =
      polyA5_1 4 + PowerSeries.X ^ 9 * stepSum 4 (fun m ↦ polyA5_0 (m + 6)) := by
    rw [one_sub_X_pow_mul_stepSum (k := 3) (by decide), hdiff1, stepSum_shift_X_pow 3 6]; ring
  have hdiff0 :
      (fun m ↦ polyA5_0 (m + 7) - polyA5_0 (m + 6)) = fun m ↦ PowerSeries.X ^ (m + 8) * 1 := by
    funext m; dsimp only [polyA5_0]
    rw [show m + 7 + 2 = (m + 6 + 2) + 1 by omega, Finset.sum_range_succ,
      add_sub_cancel_left, mul_one]
  have h4 : (1 - PowerSeries.X ^ 4) * stepSum 4 (fun m ↦ polyA5_0 (m + 6)) =
      polyA5_0 6 + PowerSeries.X ^ 12 * stepSum 5 (fun _ ↦ 1) := by
    rw [one_sub_X_pow_mul_stepSum (k := 4) (by decide), hdiff0, stepSum_shift_X_pow 4 8]; ring
  have h5 : (1 - PowerSeries.X ^ 5) * stepSum 5 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 5) (by decide) 1
  have stepA :
      (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_A) =
        (1 - PowerSeries.X ^ 2) * (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
          PowerSeries.X ^ 3 *
            (polyA5_2 2 + PowerSeries.X ^ 6 * stepSum 3 (fun m ↦ polyA5_1 (m + 4))) := by
    rw [h1, mul_add, ← mul_assoc _ (PowerSeries.X ^ 3),
      mul_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ 3), mul_assoc (PowerSeries.X ^ 3), h2]
  have stepB :
      (1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_A)) =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
          PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyA5_2 2 +
          PowerSeries.X ^ 9 *
            (polyA5_1 4 + PowerSeries.X ^ 9 * stepSum 4 (fun m ↦ polyA5_0 (m + 6))) := by
    rw [stepA]
    calc
      (1 - PowerSeries.X ^ 3) *
          ((1 - PowerSeries.X ^ 2) * (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
            PowerSeries.X ^ 3 *
              (polyA5_2 2 + PowerSeries.X ^ 6 * stepSum 3 (fun m ↦ polyA5_1 (m + 4))))
        = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyA5_2 2 +
            PowerSeries.X ^ 9 *
              ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyA5_1 (m + 4))) := by ring
      _ = _ := by rw [h3]
  have stepC :
      (1 - PowerSeries.X ^ 4) *
          ((1 - PowerSeries.X ^ 3) * ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_A))) =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
            (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
          PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyA5_2 2 +
          PowerSeries.X ^ 9 * (1 - PowerSeries.X ^ 4) * polyA5_1 4 +
          PowerSeries.X ^ 18 * (polyA5_0 6 + PowerSeries.X ^ 12 * stepSum 5 (fun _ ↦ 1)) := by
    rw [stepB]
    calc
      (1 - PowerSeries.X ^ 4) *
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyA5_2 2 +
            PowerSeries.X ^ 9 *
              (polyA5_1 4 + PowerSeries.X ^ 9 * stepSum 4 (fun m ↦ polyA5_0 (m + 6))))
        = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
              (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyA5_2 2 +
            PowerSeries.X ^ 9 * (1 - PowerSeries.X ^ 4) * polyA5_1 4 +
            PowerSeries.X ^ 18 *
              ((1 - PowerSeries.X ^ 4) * stepSum 4 (fun m ↦ polyA5_0 (m + 6))) := by ring
      _ = _ := by rw [h4]
  have hfac :
      ((1 - PowerSeries.X) ^ 3 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 5) : PowerSeries ℤ) =
        (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5) := by ring
  rw [hfac]
  calc
    PowerSeries.X ^ 15 * S_A *
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5))
      = PowerSeries.X ^ 15 *
          ((1 - PowerSeries.X ^ 5) * ((1 - PowerSeries.X ^ 4) * ((1 - PowerSeries.X ^ 3) *
            ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * S_A))))) := by ring
    _ = PowerSeries.X ^ 15 *
          ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
              (1 - PowerSeries.X ^ 5) * (polyA5_2 0 + PowerSeries.X * polyA5_2 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
              (1 - PowerSeries.X ^ 5) * polyA5_2 2 +
            PowerSeries.X ^ 9 * (1 - PowerSeries.X ^ 4) * (1 - PowerSeries.X ^ 5) * polyA5_1 4 +
            PowerSeries.X ^ 18 * (1 - PowerSeries.X ^ 5) * polyA5_0 6 +
            PowerSeries.X ^ 30 * ((1 - PowerSeries.X ^ 5) * stepSum 5 (fun _ ↦ 1))) := by
          rw [stepC]; ring
    _ = _ := by
          rw [h5, mul_one]
          simp only [polyA5_2, polyA5_1, polyA5_0, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add]
          ring

/-! ### Type `B5` generating series (`\eqref{F5TB}`) -/

private def wB5 (p m l r s : ℕ) : List ℕ :=
  [6 + m, 4 + l, 3 + r, 2 + s] ++ List.replicate (p + 2) 1

private lemma wB5_sortedGE {p m l r s : ℕ} (hlm : l ≤ m + 2) (hrl : r ≤ l + 1)
    (hsr : s ≤ r + 1) : (wB5 p m l r s).SortedGE := by
  dsimp only [wB5]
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

private lemma wB5_pos (p m l r s : ℕ) : ∀ x ∈ wB5 p m l r s, 0 < x := by
  intro x hx
  simp only [wB5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ <;> omega

private lemma wB5_sum (p m l r s : ℕ) : (wB5 p m l r s).sum = 17 + p + m + l + r + s := by
  simp only [wB5, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul, mul_one]; omega

private lemma wB5_rowLen {p m l r s : ℕ} (hw : (wB5 p m l r s).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wB5 p m l r s) hw).rowLen i = (wB5 p m l r s).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wB5_pos p m l r s)]

private noncomputable def halfSeriesB5 : PowerSeries ℤ :=
  stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ))

private noncomputable def polyB5_1 (l : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (l + 2), PowerSeries.X ^ r * polyA5_0 r

private noncomputable def seriesB5Left : PowerSeries ℤ :=
  stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 3), PowerSeries.X ^ l * polyB5_1 l)

private noncomputable def seriesB5 : PowerSeries ℤ :=
  PowerSeries.X ^ 17 * (halfSeriesB5 * seriesB5Left)

private lemma coeff_seriesB5Left (b n : ℕ) (hbn : b ≤ n) :
    seriesB5Left.coeff b =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1),
          if m + l + r ≤ b ∧ b - (m + l + r) ≤ n ∧ l ≤ m + 2 ∧ r ≤ l + 1 ∧
              b - (m + l + r) ≤ r + 1 then (1 : ℤ) else 0 := by
  dsimp only [seriesB5Left]
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [Nat.one_mul, coeff_sum_range_X_pow_mul, polyB5_1, coeff_sum_range_X_pow_mul,
    polyA5_0, coeff_sum_range_X_pow]
  rw [sum_range_restrict (by omega : b + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm' : m < b + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
      sum_range_change_bound (N := n) _ fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl' : l < m + 3
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl' h)]
      by_cases hl_le : l ≤ b - m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl_le h),
          sum_range_change_bound (N := n) _ fun r hr ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> first | rfl | omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_le)]
        exact (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl')]
      exact (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
    exact (Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun h ↦ by omega).symm

private lemma ydSeries_isTypeB5_eq : ydSeries isTypeB5 = seriesB5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box5 n).filter fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
    17 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = n ∧
      t.2.2.1 ≤ t.2.1 + 2 ∧ t.2.2.2.1 ≤ t.2.2.1 + 1 ∧ t.2.2.2.2 ≤ t.2.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeB5 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeB5 S
      (fun t ↦ wB5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wB5_sortedGE ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2)
      (fun t _ ↦ wB5_pos _ _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wB5_sum]; exact ht.2.1)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter] at ht'
        have hr := wB5_rowLen (wB5_sortedGE (p := t.1) ht'.2.2.1 ht'.2.2.2.1 ht'.2.2.2.2)
        have h4 : (wB5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).getD 4 0 = 1 := by
          rw [wB5, List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp), List.getElem_replicate]
        have h5 : (wB5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).getD 5 0 = 1 := by
          rw [wB5, List.getD_eq_getElem _ _ (by simp),
            List.getElem_append_right (by simp), List.getElem_replicate]
        rw [isTypeB5_rowLen_iff]
        refine ⟨by rw [hr]; simp [wB5], by rw [hr]; simp [wB5], by rw [hr]; simp [wB5],
          by rw [hr]; simp [wB5], by rw [hr, h4], by rw [hr, h5]⟩)
      (fun t₁ _ t₂ _ heq ↦ by
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) heq
        have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) heq
        have h3 := congrArg (fun l : List ℕ ↦ l.getD 3 0) heq
        have hl := congrArg List.length heq
        simp [wB5] at h0 h1 h2 h3 hl; ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeB5_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
        have hcol : 6 ≤ μ.colLen 0 := by
          have := (lt_colLen_iff_lt_rowLen μ 5 0).mpr (by omega); omega
        let q := μ.colLen 0 - 6; let m := μ.rowLen 0 - 6
        let l := μ.rowLen 1 - 4; let r := μ.rowLen 2 - 3; let s := μ.rowLen 3 - 2
        have hrl : μ.rowLens = wB5 q m l r s :=
          rowLens_eq_of_forall_rowLen_getD (wB5_pos q m l r s) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨
                (4 ≤ i ∧ i < 6 + q) ∨ 6 + q ≤ i) with
              rfl | rfl | rfl | rfl | ⟨hi4, hiq⟩ | hiq
            · simp [wB5, m]; omega
            · simp [wB5, l]; omega
            · simp [wB5, r]; omega
            · simp [wB5, s]; omega
            · have hle1 := (μ.rowLen_anti 4 i hi4).trans h4.le
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              have hget : (wB5 q m l r s).getD i 0 = 1 := by
                rw [wB5, List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_append_right (by simp; omega), List.getElem_replicate]
              omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              have hget : (wB5 q m l r s).getD i 0 = 0 :=
                List.getD_eq_default _ 0 (by simp [wB5]; omega)
              omega
        have hsum : (wB5 q m l r s).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wB5_sum] at hsum
        have hlm : l ≤ m + 2 := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl' : r ≤ l + 1 := by have := μ.rowLen_anti 1 2 (by omega); omega
        have hsr : s ≤ r + 1 := by have := μ.rowLen_anti 2 3 (by omega); omega
        exact ⟨(q, m, l, r, s), by simp only [S, Finset.mem_filter, mem_box5]; omega, hrl⟩)
  rw [hbij, card_filter_box5]
  have hsum_s :
      (∑ p ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          ∑ s ∈ Finset.range (n + 1),
            if 17 + p + m + l + r + s = n ∧ l ≤ m + 2 ∧ r ≤ l + 1 ∧ s ≤ r + 1 then (1 : ℤ)
              else 0) =
      ∑ p ∈ Finset.range (n + 1), ∑ m ∈ Finset.range (n + 1),
        ∑ l ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if 17 + p + m + l + r ≤ n ∧ n - (17 + p + m + l + r) ≤ n ∧ l ≤ m + 2 ∧
              r ≤ l + 1 ∧ n - (17 + p + m + l + r) ≤ r + 1 then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    exact sum_range_eq_ite (N := n) (a := 17 + p + m + l + r) (b := n)
      fun s ↦ l ≤ m + 2 ∧ r ≤ l + 1 ∧ s ≤ r + 1
  rw [hsum_s]
  dsimp only [seriesB5]
  rw [coeff_X_pow_mul]
  by_cases hn : 17 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h)]
    change _ = (stepSum 1 (fun _ ↦ (1 : PowerSeries ℤ)) * seriesB5Left).coeff (n - 17)
    rw [coeff_stepSum_one_mul, sum_range_restrict (by omega : n - 17 + 1 ≤ n + 1)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p < n - 17 + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h), coeff_seriesB5Left (n - 17 - p) n (by omega)]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      exact (Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega)
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun m _ ↦
      Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦
        ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `B` partitions with Durfee triangle size `5`. -/
theorem ydSeries_isTypeB5_mul_denom :
    ydSeries isTypeB5 *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) =
      PowerSeries.X ^ 16 *
        (PowerSeries.X + 3 * PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 +
          PowerSeries.X ^ 4 - 3 * PowerSeries.X ^ 5 - 5 * PowerSeries.X ^ 6 -
          4 * PowerSeries.X ^ 7 - PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9 +
          3 * PowerSeries.X ^ 10 + PowerSeries.X ^ 11 + PowerSeries.X ^ 12 -
          PowerSeries.X ^ 16) := by
  rw [ydSeries_isTypeB5_eq]; dsimp only [seriesB5]
  have hs : (1 - PowerSeries.X) * halfSeriesB5 = 1 := by
    simpa [halfSeriesB5] using
      one_sub_X_pow_mul_stepSum_const (k := 1) le_rfl (1 : PowerSeries ℤ)
  have h1 : (1 - PowerSeries.X) * seriesB5Left =
      (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
        PowerSeries.X ^ 4 * stepSum 2 (fun m ↦ polyB5_1 (m + 3)) := by
    simpa [seriesB5Left, Finset.sum_range_succ, add_assoc] using
      one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 3 polyB5_1
  have hdiff1 :
      (fun m ↦ polyB5_1 (m + 4) - polyB5_1 (m + 3)) =
        fun m ↦ PowerSeries.X ^ (m + 5) * polyA5_0 (m + 5) := by
    funext m; dsimp only [polyB5_1]
    rw [show m + 4 + 2 = (m + 3 + 2) + 1 by omega, Finset.sum_range_succ, add_sub_cancel_left]
  have h2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyB5_1 (m + 3)) =
      polyB5_1 3 + PowerSeries.X ^ 7 * stepSum 3 (fun m ↦ polyA5_0 (m + 5)) := by
    rw [one_sub_X_pow_mul_stepSum (k := 2) (by decide), hdiff1, stepSum_shift_X_pow 2 5]; ring
  have hdiff0 :
      (fun m ↦ polyA5_0 (m + 6) - polyA5_0 (m + 5)) = fun m ↦ PowerSeries.X ^ (m + 7) * 1 := by
    funext m; dsimp only [polyA5_0]
    rw [show m + 6 + 2 = (m + 5 + 2) + 1 by omega, Finset.sum_range_succ,
      add_sub_cancel_left, mul_one]
  have h3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyA5_0 (m + 5)) =
      polyA5_0 5 + PowerSeries.X ^ 10 * stepSum 4 (fun _ ↦ 1) := by
    rw [one_sub_X_pow_mul_stepSum (k := 3) (by decide), hdiff0, stepSum_shift_X_pow 3 7]; ring
  have h4 : (1 - PowerSeries.X ^ 4) * stepSum 4 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 4) (by decide) 1
  have stepA :
      (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesB5Left) =
        (1 - PowerSeries.X ^ 2) *
            (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
          PowerSeries.X ^ 4 *
            (polyB5_1 3 + PowerSeries.X ^ 7 * stepSum 3 (fun m ↦ polyA5_0 (m + 5))) := by
    rw [h1, mul_add, ← mul_assoc _ (PowerSeries.X ^ 4),
      mul_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ 4), mul_assoc (PowerSeries.X ^ 4), h2]
  have stepB :
      (1 - PowerSeries.X ^ 3) *
          ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesB5Left)) =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
          PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 3) * polyB5_1 3 +
          PowerSeries.X ^ 11 * (polyA5_0 5 + PowerSeries.X ^ 10 * stepSum 4 (fun _ ↦ 1)) := by
    rw [stepA]
    calc
      (1 - PowerSeries.X ^ 3) *
          ((1 - PowerSeries.X ^ 2) *
              (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
            PowerSeries.X ^ 4 *
              (polyB5_1 3 + PowerSeries.X ^ 7 * stepSum 3 (fun m ↦ polyA5_0 (m + 5))))
        = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
            PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 3) * polyB5_1 3 +
            PowerSeries.X ^ 11 *
              ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun m ↦ polyA5_0 (m + 5))) := by ring
      _ = _ := by rw [h3]
  have hS :
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4)) * seriesB5Left =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
            (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
          PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyB5_1 3 +
          PowerSeries.X ^ 11 * (1 - PowerSeries.X ^ 4) * polyA5_0 5 + PowerSeries.X ^ 21 := by
    calc
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
          (1 - PowerSeries.X ^ 4)) * seriesB5Left
        = (1 - PowerSeries.X ^ 4) *
            ((1 - PowerSeries.X ^ 3) *
              ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesB5Left))) := by ring
      _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
              (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
            PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyB5_1 3 +
            PowerSeries.X ^ 11 * (1 - PowerSeries.X ^ 4) * polyA5_0 5 +
            PowerSeries.X ^ 21 * ((1 - PowerSeries.X ^ 4) * stepSum 4 (fun _ ↦ 1)) := by
          rw [stepB]; ring
      _ = _ := by rw [h4, mul_one]
  have hfac :
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 + PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) : PowerSeries ℤ) =
        (1 - PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (1 - PowerSeries.X ^ 4)) := by ring
  rw [hfac]
  calc
    PowerSeries.X ^ 17 * (halfSeriesB5 * seriesB5Left) *
        ((1 - PowerSeries.X) *
          ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (1 - PowerSeries.X ^ 4)))
      = PowerSeries.X ^ 16 *
          (PowerSeries.X * ((1 - PowerSeries.X) * halfSeriesB5) *
            (((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (1 - PowerSeries.X ^ 4)) * seriesB5Left)) := by ring
    _ = PowerSeries.X ^ 16 *
          (PowerSeries.X *
            ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) *
                (polyB5_1 0 + PowerSeries.X * polyB5_1 1 + PowerSeries.X ^ 2 * polyB5_1 2) +
              PowerSeries.X ^ 4 * (1 - PowerSeries.X ^ 3) * (1 - PowerSeries.X ^ 4) * polyB5_1 3 +
              PowerSeries.X ^ 11 * (1 - PowerSeries.X ^ 4) * polyA5_0 5 +
              PowerSeries.X ^ 21)) := by rw [hs, mul_one, hS]
    _ = _ := by
          simp only [polyB5_1, polyA5_0, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add]
          ring

/-! ### Type `C5` generating series (`\eqref{F5TC}`) -/

private def wC5 (m l r p s : ℕ) : List ℕ :=
  [6 + m, 5 + l, 3 + r, 2] ++ List.replicate (1 + s) 2 ++ List.replicate (p + 1 - s) 1

private lemma wC5_sortedGE {m l r p s : ℕ} (hlm : l ≤ m + 1) (hrl : r ≤ l + 2) :
    (wC5 m l r p s).SortedGE := by
  dsimp only [wC5]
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

private lemma wC5_pos (m l r p s : ℕ) : ∀ x ∈ wC5 m l r p s, 0 < x := by
  intro x hx
  simp only [wC5, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, List.mem_replicate] at hx
  rcases hx with (rfl | rfl | rfl | rfl) | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega

private lemma wC5_sum {m l r p s : ℕ} (hsp : s ≤ p + 1) :
    (wC5 m l r p s).sum = 19 + m + l + r + p + s := by
  simp only [wC5, List.sum_append, List.sum_cons, List.sum_nil, List.sum_replicate,
    smul_eq_mul]; omega

private lemma wC5_rowLen {m l r p s : ℕ} (hw : (wC5 m l r p s).SortedGE) (i : ℕ) :
    (YoungDiagram.ofRowLens (wC5 m l r p s) hw).rowLen i = (wC5 m l r p s).getD i 0 := by
  rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self (wC5_pos m l r p s)]

private lemma wC5_getD_mid {m l r p s i : ℕ} (hi4 : 4 ≤ i) (his : i < 5 + s) :
    (wC5 m l r p s).getD i 0 = 2 := by
  rw [wC5, List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp; omega), List.getElem_append_left (by simp; omega),
    List.getElem_replicate]

private lemma wC5_getD_tail {m l r p s i : ℕ} (hsp : s ≤ p + 1) (his : 5 + s ≤ i)
    (hip : i < 6 + p) : (wC5 m l r p s).getD i 0 = 1 := by
  rw [wC5, List.append_assoc, List.getD_eq_getElem _ _ (by simp; omega),
    List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega),
    List.getElem_replicate]

private noncomputable def halfSeriesC5 : PowerSeries ℤ :=
  stepSum 1 (fun p ↦ ∑ s ∈ Finset.range (p + 2), PowerSeries.X ^ s)

private noncomputable def polyC5_0 (l : ℕ) : PowerSeries ℤ :=
  ∑ r ∈ Finset.range (l + 3), PowerSeries.X ^ r

private noncomputable def seriesC5Left : PowerSeries ℤ :=
  stepSum 1 (fun m ↦ ∑ l ∈ Finset.range (m + 2), PowerSeries.X ^ l * polyC5_0 l)

private noncomputable def seriesC5 : PowerSeries ℤ :=
  PowerSeries.X ^ 19 * (seriesC5Left * halfSeriesC5)

private lemma coeff_halfSeriesC5 (b n : ℕ) (hbn : b ≤ n) :
    halfSeriesC5.coeff b =
      ∑ p ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
        if p + s = b ∧ s ≤ p + 1 then (1 : ℤ) else 0 := by
  dsimp only [halfSeriesC5]
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [coeff_sum_range_X_pow]
  rw [sum_range_restrict (by omega : b + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sum_range_eq_ite (N := n) (a := p) (b := b) (fun s ↦ s ≤ p + 1)]
  split_ifs <;> first | rfl | omega

private lemma coeff_seriesC5Left (a n : ℕ) (han : a ≤ n) :
    seriesC5Left.coeff a =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        ∑ r ∈ Finset.range (n + 1),
          if m + l + r = a ∧ l ≤ m + 1 ∧ r ≤ l + 2 then (1 : ℤ) else 0 := by
  dsimp only [seriesC5Left]
  rw [coeff_stepSum_of_one_le le_rfl, Nat.div_one]
  simp_rw [Nat.one_mul, coeff_sum_range_X_pow_mul, polyC5_0, coeff_sum_range_X_pow]
  rw [sum_range_restrict (by omega : a + 1 ≤ n + 1)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases hm' : m < a + 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
      sum_range_change_bound (N := n) _ fun l hl ↦ ite_eq_right_iff.mpr fun h ↦ by omega]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl' : l < m + 2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl' h)]
      by_cases hl_le : l ≤ a - m
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl_le h)]
        have h_eq :
            (if a - m - l < l + 3 then (1 : ℤ) else 0) =
              if m + l ≤ a ∧ a - (m + l) ≤ n ∧ l ≤ m + 1 ∧ a - (m + l) ≤ l + 2 then 1
                else 0 := by
          split_ifs <;> first | rfl | omega
        rw [h_eq, ← sum_range_eq_ite (N := n) (a := m + l) (b := a)
          (fun r ↦ l ≤ m + 1 ∧ r ≤ l + 2)]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl_le)]
        exact (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hl')]
      exact (Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega).symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
    exact (Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun r _ ↦
      ite_eq_right_iff.mpr fun h ↦ by omega).symm

private lemma ydSeries_isTypeC5_eq : ydSeries isTypeC5 = seriesC5 := by
  ext n
  rw [coeff_ydSeries]
  let S := (box5 n).filter fun t : ℕ × ℕ × ℕ × ℕ × ℕ ↦
    19 + t.1 + t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2 = n ∧
      t.2.1 ≤ t.1 + 1 ∧ t.2.2.1 ≤ t.2.1 + 2 ∧ t.2.2.2.2 ≤ t.2.2.2.1 + 1
  have hbij :
      #((Finset.univ : Finset (Nat.Partition n)).filter
          fun p ↦ isTypeC5 (YoungDiagram.ofPartition p)) = #S := by
    refine card_partition_filter_eq_card_finset isTypeC5 S
      (fun t ↦ wC5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        exact wC5_sortedGE ht.2.2.1 ht.2.2.2.1)
      (fun t _ ↦ wC5_pos _ _ _ _ _)
      (fun t ht ↦ by
        simp only [S, Finset.mem_filter] at ht
        rw [wC5_sum ht.2.2.2.2]; exact ht.2.1)
      (fun t ht ↦ by
        have ht' := ht
        simp only [S, Finset.mem_filter] at ht'
        have hr := wC5_rowLen (wC5_sortedGE (p := t.2.2.2.1) (s := t.2.2.2.2)
          ht'.2.2.1 ht'.2.2.2.1)
        have h4 : (wC5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).getD 4 0 = 2 :=
          wC5_getD_mid le_rfl (by omega)
        have h5 : 1 ≤ (wC5 t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2).getD 5 0 := by
          by_cases hs0 : 0 < t.2.2.2.2
          · rw [wC5_getD_mid (by decide) (by omega)]; decide
          · rw [wC5_getD_tail ht'.2.2.2.2 (by omega) (by omega)]
        rw [isTypeC5_rowLen_iff]
        refine ⟨by rw [hr]; simp [wC5], by rw [hr]; simp [wC5], by rw [hr]; simp [wC5],
          by rw [hr]; simp [wC5], by rw [hr, h4], by rw [hr]; exact h5⟩)
      (fun t₁ ht₁ t₂ ht₂ heq ↦ by
        simp only [S, Finset.mem_filter] at ht₁ ht₂
        have h0 := congrArg (fun l : List ℕ ↦ l.getD 0 0) heq
        have h1 := congrArg (fun l : List ℕ ↦ l.getD 1 0) heq
        have h2 := congrArg (fun l : List ℕ ↦ l.getD 2 0) heq
        have hl := congrArg List.length heq
        have hcp := congrArg (fun l : List ℕ ↦ l.countP fun x ↦ decide (1 < x)) heq
        simp only [wC5, List.append_assoc, List.cons_append, List.getD_cons_zero,
          List.getD_cons_succ] at h0 h1 h2
        simp only [wC5, List.append_assoc, List.length_append, List.length_cons, List.length_nil,
          List.length_replicate, List.countP_append, List.countP_cons, List.countP_nil,
          List.countP_replicate] at hl hcp
        have hd1 : decide (1 < 6 + t₁.1) = true := decide_eq_true (by omega)
        have hd2 : decide (1 < 5 + t₁.2.1) = true := decide_eq_true (by omega)
        have hd3 : decide (1 < 3 + t₁.2.2.1) = true := decide_eq_true (by omega)
        have hd4 : decide (1 < 6 + t₂.1) = true := decide_eq_true (by omega)
        have hd5 : decide (1 < 5 + t₂.2.1) = true := decide_eq_true (by omega)
        have hd6 : decide (1 < 3 + t₂.2.2.1) = true := decide_eq_true (by omega)
        simp [hd1, hd2, hd3, hd4, hd5, hd6] at hcp
        ext <;> omega)
      (fun p hp ↦ by
        rw [isTypeC5_rowLen_iff] at hp
        set μ := YoungDiagram.ofPartition p
        obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hp
        have hcol0 : 6 ≤ μ.colLen 0 := by
          have := (lt_colLen_iff_lt_rowLen μ 5 0).mpr (by omega); omega
        have hcol1 : 5 ≤ μ.colLen 1 := by
          have := (lt_colLen_iff_lt_rowLen μ 4 1).mpr (by omega); omega
        let m := μ.rowLen 0 - 6; let l := μ.rowLen 1 - 5; let r := μ.rowLen 2 - 3
        let q := μ.colLen 0 - 6; let s := μ.colLen 1 - 5
        have hsq : s ≤ q + 1 := by have := μ.colLen_anti 0 1 (by omega); omega
        have hrl : μ.rowLens = wC5 m l r q s :=
          rowLens_eq_of_forall_rowLen_getD (wC5_pos m l r q s) fun i ↦ by
            rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i < 5 + s) ∨
                (5 + s ≤ i ∧ i < 6 + q) ∨ 6 + q ≤ i) with
              rfl | rfl | rfl | rfl | ⟨hi4, his⟩ | ⟨his, hiq⟩ | hiq
            · simp [wC5, m]; omega
            · simp [wC5, l]; omega
            · simp [wC5, r]; omega
            · simp [wC5, h3]
            · have hle2 := (μ.rowLen_anti 4 i hi4).trans h4.le
              have hge2 : 2 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 1).mp (by omega); omega
              rw [wC5_getD_mid hi4 his]; omega
            · have hle1 : μ.rowLen i ≤ 1 := by
                by_contra! hgt; have := (lt_colLen_iff_lt_rowLen μ i 1).mpr (by omega); omega
              have hge1 : 1 ≤ μ.rowLen i := by
                have := (lt_colLen_iff_lt_rowLen μ i 0).mp (by omega); omega
              rw [wC5_getD_tail hsq his hiq]; omega
            · have h0i := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)
              rw [List.getD_eq_default _ 0 (by simp [wC5]; omega), h0i]
        have hsum : (wC5 m l r q s).sum = n := by
          rw [← hrl, YoungDiagram.sum_rowLens_eq_card, YoungDiagram.card_ofPartition]
        rw [wC5_sum hsq] at hsum
        have hlm : l ≤ m + 1 := by have := μ.rowLen_anti 0 1 (by omega); omega
        have hrl' : r ≤ l + 2 := by have := μ.rowLen_anti 1 2 (by omega); omega
        exact ⟨(m, l, r, q, s), by simp only [S, Finset.mem_filter, mem_box5]; omega, hrl⟩)
  rw [hbij, card_filter_box5]
  dsimp only [seriesC5]
  rw [coeff_X_pow_mul]
  by_cases hn : 19 ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hmul :
        (∑ a ∈ Finset.range (n - 19 + 1),
          seriesC5Left.coeff a * halfSeriesC5.coeff (n - 19 - a)) =
        ∑ a ∈ Finset.range (n - 19 + 1),
          (∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
            ∑ r ∈ Finset.range (n + 1),
              if m + l + r = a ∧ l ≤ m + 1 ∧ r ≤ l + 2 then (1 : ℤ) else 0) *
          (∑ p ∈ Finset.range (n + 1), ∑ s ∈ Finset.range (n + 1),
            if p + s = n - 19 - a ∧ s ≤ p + 1 then (1 : ℤ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        have := Finset.mem_range.mp ha
        rw [coeff_seriesC5Left a n (by omega), coeff_halfSeriesC5 (n - 19 - a) n (by omega)]
    rw [hmul]; symm
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hcond : 19 + m + l + r + p + s = n ∧ l ≤ m + 1 ∧ r ≤ l + 2 ∧ s ≤ p + 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h), Finset.sum_eq_single (m + l + r)]
      · simp [hcond.2.1, hcond.2.2.1, hcond.2.2.2, show p + s = n - 19 - (m + l + r) by omega]
      · intro a _ hne; simp [hne.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
      exact Finset.sum_eq_zero fun a ha ↦ by
        have := Finset.mem_range.mp ha
        split_ifs with h1 h2 <;> simp only [mul_zero, mul_one]
        exact absurd ⟨by omega, h1.2.1, h1.2.2, h2.2⟩ hcond
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn)]
    exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun l _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun p _ ↦
        Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega

/-- Generating series for Type `C` partitions with Durfee triangle size `5`. -/
theorem ydSeries_isTypeC5_mul_denom :
    ydSeries isTypeC5 *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 * (1 - PowerSeries.X ^ 3)) =
      PowerSeries.X ^ 17 *
        (PowerSeries.X ^ 2 + 3 * PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 -
          2 * PowerSeries.X ^ 5 - 4 * PowerSeries.X ^ 6 - 2 * PowerSeries.X ^ 7 +
          PowerSeries.X ^ 8 + 2 * PowerSeries.X ^ 9 + PowerSeries.X ^ 10 -
          PowerSeries.X ^ 11) := by
  rw [ydSeries_isTypeC5_eq]; dsimp only [seriesC5]
  have hhalf1 : (1 - PowerSeries.X) * halfSeriesC5 =
      1 + PowerSeries.X + PowerSeries.X ^ 3 * stepSum 2 (fun _ ↦ 1) := by
    have ht := one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 2
      (fun _ ↦ (1 : PowerSeries ℤ))
    simpa [halfSeriesC5, Finset.sum_range_succ, add_assoc] using ht
  have hhalf2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 2) (by decide) 1
  have hhalf :
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5 =
        1 + PowerSeries.X - PowerSeries.X ^ 2 := by
    calc
      ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5
        = (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * halfSeriesC5) := by ring
      _ = (1 - PowerSeries.X ^ 2) * (1 + PowerSeries.X) +
            PowerSeries.X ^ 3 * ((1 - PowerSeries.X ^ 2) * stepSum 2 (fun _ ↦ 1)) := by
          rw [hhalf1]; ring
      _ = 1 + PowerSeries.X - PowerSeries.X ^ 2 := by rw [hhalf2]; ring
  have hL1 : (1 - PowerSeries.X) * seriesC5Left =
      (polyC5_0 0 + PowerSeries.X * polyC5_0 1) +
        PowerSeries.X ^ 3 * stepSum 2 (fun m ↦ polyC5_0 (m + 2)) := by
    simpa [seriesC5Left, Finset.sum_range_succ] using
      one_sub_X_pow_mul_stepSum_sum_range (k := 1) le_rfl 2 polyC5_0
  have hdiff0 :
      (fun m ↦ polyC5_0 (m + 3) - polyC5_0 (m + 2)) = fun m ↦ PowerSeries.X ^ (m + 5) * 1 := by
    funext m; dsimp only [polyC5_0]
    rw [show m + 3 + 3 = (m + 2 + 3) + 1 by omega, Finset.sum_range_succ,
      add_sub_cancel_left, mul_one]
  have hL2 : (1 - PowerSeries.X ^ 2) * stepSum 2 (fun m ↦ polyC5_0 (m + 2)) =
      polyC5_0 2 + PowerSeries.X ^ 7 * stepSum 3 (fun _ ↦ 1) := by
    rw [one_sub_X_pow_mul_stepSum (k := 2) (by decide), hdiff0, stepSum_shift_X_pow 2 5]; ring
  have hL3 : (1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ 1) = 1 :=
    one_sub_X_pow_mul_stepSum_const (k := 3) (by decide) 1
  have stepL :
      (1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesC5Left) =
        (1 - PowerSeries.X ^ 2) * (polyC5_0 0 + PowerSeries.X * polyC5_0 1) +
          PowerSeries.X ^ 3 * (polyC5_0 2 + PowerSeries.X ^ 7 * stepSum 3 (fun _ ↦ 1)) := by
    rw [hL1, mul_add, ← mul_assoc _ (PowerSeries.X ^ 3),
      mul_comm (1 - PowerSeries.X ^ 2) (PowerSeries.X ^ 3), mul_assoc (PowerSeries.X ^ 3), hL2]
  have hL :
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) * seriesC5Left =
        (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
            (polyC5_0 0 + PowerSeries.X * polyC5_0 1) +
          PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyC5_0 2 + PowerSeries.X ^ 10 := by
    calc
      ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) * seriesC5Left
        = (1 - PowerSeries.X ^ 3) *
            ((1 - PowerSeries.X ^ 2) * ((1 - PowerSeries.X) * seriesC5Left)) := by ring
      _ = (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
              (polyC5_0 0 + PowerSeries.X * polyC5_0 1) +
            PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyC5_0 2 +
            PowerSeries.X ^ 10 * ((1 - PowerSeries.X ^ 3) * stepSum 3 (fun _ ↦ 1)) := by
          rw [stepL]; ring
      _ = _ := by rw [hL3, mul_one]
  have hfac :
      ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 2 *
          (1 - PowerSeries.X ^ 3) : PowerSeries ℤ) =
        ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) *
          ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) := by ring
  rw [hfac]
  calc
    PowerSeries.X ^ 19 * (seriesC5Left * halfSeriesC5) *
        (((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) *
          ((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)))
      = PowerSeries.X ^ 17 *
          (PowerSeries.X ^ 2 *
            (((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3)) *
              seriesC5Left) *
            (((1 - PowerSeries.X) ^ 2 * (1 + PowerSeries.X)) * halfSeriesC5)) := by ring
    _ = PowerSeries.X ^ 17 *
          (PowerSeries.X ^ 2 *
            ((1 - PowerSeries.X ^ 2) * (1 - PowerSeries.X ^ 3) *
                (polyC5_0 0 + PowerSeries.X * polyC5_0 1) +
              PowerSeries.X ^ 3 * (1 - PowerSeries.X ^ 3) * polyC5_0 2 + PowerSeries.X ^ 10) *
            (1 + PowerSeries.X - PowerSeries.X ^ 2)) := by rw [hL, hhalf]
    _ = _ := by
          simp only [polyC5_0, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
            zero_add]
          ring

end Papers.arxiv_2507_20260
