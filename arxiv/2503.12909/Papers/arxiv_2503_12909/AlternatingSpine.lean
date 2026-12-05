module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasem Hamoud, Duaa Abdullah, "Topological
   Indices With Degree Sequence $\mathscr{D}$ of Tree", arXiv:2503.12909,
   https://arxiv.org/abs/2503.12909. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12909.CaterpillarAlbertsonFormula

/-!
# Alternating Spine Order Maximizes Caterpillar Albertson Irregularity

This module formalizes under standard Lean axioms the explicit alternating spine permutation on
`Fin r` (`3 ≤ r`) and proves that it maximizes the Albertson irregularity across all spine
permutations of any antitone or monotone spine-degree tuple in Hamoud and Abdullah
(`arXiv:2503.12909`).

## Main declarations

- **Alternating spine permutation**: `alternatingSpinePerm`, `alternatingSpinePerm_val`,
  `alternatingSpinePerm_last`, `alternatingSpinePerm_zero`, `alternatingSpinePerm_sub_two`,
  `alternatingSpinePerm_one_of_four_le`, `alternatingSpinePerm_interior_bounds`.
- **Universal alternating maximization**:
  `albertsonIrregularity_caterpillarOfSpineDeg_comp_perm_le`,
  `albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm`,
  `albertsonIrregularity_comp_perm_le_alternating`,
  `albertsonIrregularity_comp_perm_le_alternating_of_monotone`.

## Source correspondence

Corresponds to Theorem 2.2 (`\label{hy.1}`, `main.tex` L120–122) of
`main.tex`:
- `alternatingSpinePerm` – `albertsonIrregularity_comp_perm_le_alternating_of_monotone`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2503_12909

/-! ### Alternating Spine Order Maximizes Albertson Index -/

section AlternatingMaximization

private lemma sum_sign_diff_mul_eq {r : ℕ} (hr : 2 ≤ r) (x : Fin r → ℝ) (s : Fin (r + 1) → ℤ)
    (hs0 : s ⟨0, by omega⟩ = -1) (hsr : s ⟨r, by omega⟩ = 1)
    (habs : ∀ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| =
      (s ⟨i.val + 1, by omega⟩ : ℝ) * (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩)) :
    x ⟨0, by omega⟩ + x ⟨r - 1, by omega⟩ +
        ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| =
      ∑ j : Fin r, ((s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j := by
  let f : ℕ → ℝ := fun k ↦ if hk : k < r then x ⟨k, hk⟩ else 0
  let g : ℕ → ℝ := fun k ↦ if hk : k ≤ r then (s ⟨k, by omega⟩ : ℝ) else 0
  have hsum_abs : ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| =
      (∑ k ∈ Finset.range (r - 1), g (k + 1) * f k) -
        ∑ k ∈ Finset.range (r - 1), g (k + 1) * f (k + 1) := by
    rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [habs i]
    simp [f, g, show i.val < r by omega, show i.val + 1 < r by omega,
      show i.val + 1 ≤ r by omega]; ring
  have h1 : x ⟨r - 1, by omega⟩ + ∑ k ∈ Finset.range (r - 1), g (k + 1) * f k =
      ∑ j : Fin r, (s ⟨j.val + 1, by omega⟩ : ℝ) * x j := by
    have hgr : g r * f (r - 1) = x ⟨r - 1, by omega⟩ := by
      have hsr' : (s ⟨r, by omega⟩ : ℝ) = 1 := by exact_mod_cast hsr
      simp [g, f, show r - 1 < r by omega, hsr']
    have hsucc : (∑ k ∈ Finset.range (r - 1), g (k + 1) * f k) + g r * f (r - 1) =
        ∑ k ∈ Finset.range r, g (k + 1) * f k := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ r)]
    rw [add_comm, ← hgr, hsucc, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f, g, j.isLt, show j.val + 1 ≤ r by omega]
  have h2 : (∑ k ∈ Finset.range (r - 1), g (k + 1) * f (k + 1)) - x ⟨0, by omega⟩ =
      ∑ j : Fin r, (s ⟨j.val, by omega⟩ : ℝ) * x j := by
    have hg0 : g 0 * f 0 = - x ⟨0, by omega⟩ := by
      have hs0' : (s ⟨0, by omega⟩ : ℝ) = -1 := by exact_mod_cast hs0
      simp only [g, f, show (0 : ℕ) ≤ r by omega, dite_true, show (0 : ℕ) < r by omega]
      rw [hs0']; ring
    have hsucc' : g 0 * f 0 + ∑ k ∈ Finset.range (r - 1), g (k + 1) * f (k + 1) =
        ∑ k ∈ Finset.range r, g k * f k := by
      conv_rhs => rw [show r = (r - 1) + 1 by omega, Finset.sum_range_succ']
      simp_rw [Nat.add_comm _ 1]; ring
    rw [show (∑ k ∈ Finset.range (r - 1), g (k + 1) * f (k + 1)) - x ⟨0, by omega⟩ =
        g 0 * f 0 + ∑ k ∈ Finset.range (r - 1), g (k + 1) * f (k + 1) by linarith,
      hsucc', ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [f, g, j.isLt, show j.val ≤ r by omega]
  have hrhs : ∑ j : Fin r, ((s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j =
      (∑ j : Fin r, (s ⟨j.val + 1, by omega⟩ : ℝ) * x j) -
        ∑ j : Fin r, (s ⟨j.val, by omega⟩ : ℝ) * x j := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
  rw [hsum_abs, hrhs, ← h1, ← h2]; ring

private lemma sum_sign_diff_eq_two {r : ℕ} (s : Fin (r + 1) → ℤ)
    (hs0 : s ⟨0, by omega⟩ = -1) (hsr : s ⟨r, by omega⟩ = 1) :
    ∑ j : Fin r, (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) = 2 := by
  let g : ℕ → ℤ := fun k ↦ if hk : k ≤ r then s ⟨k, by omega⟩ else 0
  have h1 : ∑ j : Fin r, (s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩) =
      ∑ k ∈ Finset.range r, (g (k + 1) - g k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp [g, show j.val ≤ r by omega, show j.val + 1 ≤ r by omega]
  rw [h1, Finset.sum_range_sub g r, show g r = 1 by simp [g, hsr],
    show g 0 = -1 by simpa [g] using hs0]; norm_num

private lemma card_filter_lt_eq {r s : ℕ} (hs : s ≤ r) :
    #(Finset.univ.filter (fun k : Fin r ↦ k.val < s)) = s := by
  let f : Fin s ↪ Fin r := ⟨fun j ↦ ⟨j.val, by omega⟩,
    fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h)⟩
  rw [show Finset.univ.filter (fun k : Fin r ↦ k.val < s) = Finset.univ.map f by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hk ↦ ⟨⟨k.val, hk⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_sub_le_eq {r s : ℕ} (hs : s ≤ r) :
    #(Finset.univ.filter (fun k : Fin r ↦ r - s ≤ k.val)) = s := by
  let f : Fin s ↪ Fin r := ⟨fun j ↦ ⟨r - s + j.val, by omega⟩, fun a b h ↦ by
    have hv := congrArg (Fin.val : Fin r → ℕ) h; change r - s + a.val = r - s + b.val at hv
    exact Fin.ext (by omega)⟩
  rw [show Finset.univ.filter (fun k : Fin r ↦ r - s ≤ k.val) = Finset.univ.map f by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun hk ↦ ⟨⟨k.val - (r - s), by omega⟩, Fin.ext ?_⟩, fun ⟨j, hj⟩ ↦ ?_⟩
      · change r - s + (k.val - (r - s)) = k.val; omega
      · rw [← hj]; change r - s ≤ r - s + j.val; omega,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma sum_antitone_le_prefix {r : ℕ} {d : Fin r → ℕ} (hanti : Antitone d)
    (S : Finset (Fin r)) :
    ∑ k ∈ S, (d k : ℝ) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < #S), (d k : ℝ) := by
  let T : Finset (Fin r) := Finset.univ.filter (fun k : Fin r ↦ k.val < #S)
  have hS_le : #S ≤ r := by simpa [Fintype.card_fin] using Finset.card_le_univ S
  have hT_card : #T = #S := card_filter_lt_eq hS_le
  have hcard_diff : #(S \ T) = #(T \ S) := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2; omega
  by_cases hc : #(S \ T) = 0
  · have heq : S = T := Finset.Subset.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc))
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (hcard_diff.symm.trans hc)))
    change ∑ k ∈ S, (d k : ℝ) ≤ ∑ k ∈ T, (d k : ℝ); rw [heq]
  · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hcard_diff ▸ hc))
    have ha₀_lt : a₀.val < #S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha₀).1).2
    let k₀ : Fin r := ⟨#S - 1, by omega⟩
    have hleft : ∑ k ∈ S \ T, (d k : ℝ) ≤ (#(S \ T) : ℝ) * (d k₀ : ℝ) := by
      calc ∑ k ∈ S \ T, (d k : ℝ) ≤ ∑ _k ∈ S \ T, (d k₀ : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            have hk_ge : #S ≤ k.val := by
              by_contra! hlt
              exact (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
            exact Nat.cast_le.mpr (hanti (show k₀ ≤ k from by simp [Fin.le_def, k₀]; omega))
        _ = (#(S \ T) : ℝ) * (d k₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hright : (#(T \ S) : ℝ) * (d k₀ : ℝ) ≤ ∑ k ∈ T \ S, (d k : ℝ) := by
      calc (#(T \ S) : ℝ) * (d k₀ : ℝ) = ∑ _k ∈ T \ S, (d k₀ : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ T \ S, (d k : ℝ) := Finset.sum_le_sum fun k hk ↦ by
            have hk_T : k.val < #S := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hk).1).2
            exact Nat.cast_le.mpr (hanti (show k ≤ k₀ from by simp [Fin.le_def, k₀]; omega))
    have hsplitS :=
      Finset.sum_sdiff (Finset.inter_subset_left : S ∩ T ⊆ S) (f := fun k ↦ (d k : ℝ))
    have hsplitT :=
      Finset.sum_sdiff (Finset.inter_subset_left : T ∩ S ⊆ T) (f := fun k ↦ (d k : ℝ))
    rw [show S \ (S ∩ T) = S \ T by ext x; simp] at hsplitS
    rw [show T \ (T ∩ S) = T \ S by ext x; simp, Finset.inter_comm T S] at hsplitT
    rw [hcard_diff] at hleft; change ∑ k ∈ S, (d k : ℝ) ≤ ∑ k ∈ T, (d k : ℝ); linarith

private lemma sum_suffix_le_antitone {r : ℕ} {d : Fin r → ℕ} (hanti : Antitone d)
    (S : Finset (Fin r)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - #S ≤ k.val), (d k : ℝ) ≤
      ∑ k ∈ S, (d k : ℝ) := by
  let Sc := Finset.univ \ S
  have hSc_card : #Sc = r - #S := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at h; dsimp [Sc]; omega
  have hpre := sum_antitone_le_prefix hanti Sc; rw [hSc_card] at hpre
  have htot1 : (∑ k ∈ S, (d k : ℝ)) + ∑ k ∈ Sc, (d k : ℝ) = ∑ k : Fin r, (d k : ℝ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  let P := Finset.univ.filter (fun k : Fin r ↦ k.val < r - #S)
  let Q := Finset.univ.filter (fun k : Fin r ↦ r - #S ≤ k.val)
  have hdisj2 : Disjoint P Q := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have htot2 : (∑ k ∈ P, (d k : ℝ)) + ∑ k ∈ Q, (d k : ℝ) = ∑ k : Fin r, (d k : ℝ) := by
    rw [← Finset.sum_union hdisj2, show P ∪ Q = Finset.univ by
      ext k; simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (lt_or_ge k.val (r - #S))]
  change ∑ k ∈ Q, (d k : ℝ) ≤ ∑ k ∈ S, (d k : ℝ)
  change ∑ k ∈ Sc, (d k : ℝ) ≤ ∑ k ∈ P, (d k : ℝ) at hpre; linarith

private lemma prefix_sub_suffix_le_half {r : ℕ} (hr : 3 ≤ r) {d : Fin r → ℕ} (hanti : Antitone d)
    {q : ℕ} (hq : q ≤ (r - 1) / 2) :
    (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < q + 1), (d k : ℝ)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - q ≤ k.val), (d k : ℝ)) ≤
      (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2), (d k : ℝ)) -
        (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val), (d k : ℝ)) := by
  let m := (r - 1) / 2
  let A₁ := Finset.univ.filter (fun k : Fin r ↦ k.val < q + 1)
  let A₂ := Finset.univ.filter (fun k : Fin r ↦ q + 1 ≤ k.val ∧ k.val ≤ m)
  let A := Finset.univ.filter (fun k : Fin r ↦ k.val ≤ m)
  let B₁ := Finset.univ.filter (fun k : Fin r ↦ r - q ≤ k.val)
  let B₂ := Finset.univ.filter (fun k : Fin r ↦ r - m ≤ k.val ∧ k.val < r - q)
  let B := Finset.univ.filter (fun k : Fin r ↦ r - m ≤ k.val)
  have hA_disj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hA_eq : A = A₁ ∪ A₂ := by
    ext k; simp only [A, A₁, A₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hB_disj : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun k h1 h2 ↦ by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hB_eq : B = B₁ ∪ B₂ := by
    ext k; simp only [B, B₁, B₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hA_card : #A₁ + #A₂ = m + 1 := by
    rw [← Finset.card_union_of_disjoint hA_disj, ← hA_eq]
    simpa [A, Nat.lt_succ_iff] using card_filter_lt_eq (r := r) (s := m + 1) (by omega)
  have hB_card : #B₁ + #B₂ = m := by
    rw [← Finset.card_union_of_disjoint hB_disj, ← hB_eq]
    exact card_filter_sub_le_eq (r := r) (s := m) (by omega)
  have hA₁_card : #A₁ = q + 1 := card_filter_lt_eq (by omega)
  have hB₁_card : #B₁ = q := card_filter_sub_le_eq (by omega)
  have hcard_eq : #A₂ = #B₂ := by omega
  let k₀ : Fin r := ⟨m, by dsimp [m]; omega⟩
  have hA₂_ge : (#A₂ : ℝ) * (d k₀ : ℝ) ≤ ∑ k ∈ A₂, (d k : ℝ) := by
    calc (#A₂ : ℝ) * (d k₀ : ℝ) = ∑ _k ∈ A₂, (d k₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ A₂, (d k : ℝ) := Finset.sum_le_sum fun k hk ↦
          Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hk).2.2))
  have hB₂_le : ∑ k ∈ B₂, (d k : ℝ) ≤ (#B₂ : ℝ) * (d k₀ : ℝ) := by
    calc ∑ k ∈ B₂, (d k : ℝ) ≤ ∑ _k ∈ B₂, (d k₀ : ℝ) := Finset.sum_le_sum fun k hk ↦
          Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr (by
            have := (Finset.mem_filter.mp hk).2.1; dsimp [k₀, m] at *; omega)))
      _ = (#B₂ : ℝ) * (d k₀ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hcard_eq] at hA₂_ge
  have hsumA : ∑ k ∈ A, (d k : ℝ) = (∑ k ∈ A₁, (d k : ℝ)) + ∑ k ∈ A₂, (d k : ℝ) := by
    rw [hA_eq, Finset.sum_union hA_disj]
  have hsumB : ∑ k ∈ B, (d k : ℝ) = (∑ k ∈ B₁, (d k : ℝ)) + ∑ k ∈ B₂, (d k : ℝ) := by
    rw [hB_eq, Finset.sum_union hB_disj]
  change (∑ k ∈ A₁, (d k : ℝ)) - ∑ k ∈ B₁, (d k : ℝ) ≤
    (∑ k ∈ A, (d k : ℝ)) - ∑ k ∈ B, (d k : ℝ)
  linarith

private def altOddFun (r i : ℕ) : ℕ :=
  if i = r - 1 then 0 else if i = 0 then 1 else if i = r - 2 then r - 1
  else if i % 2 = 0 then i / 2 + 1 else r - 1 - (i + 1) / 2

private def altEvenFun (r i : ℕ) : ℕ :=
  let m := (r - 1) / 2
  if i = r - 1 then 0 else if i = 0 then 1 else if i = r - 2 then r - 1
  else if i = 1 then r - 2 else if i = 2 then m + 1
  else if i % 2 = 1 then m + 1 - i / 2 else r - 1 - i / 2

private def altFun (r i : ℕ) : ℕ := if r % 2 = 1 then altOddFun r i else altEvenFun r i

private lemma altOddFun_last {r i : ℕ} (h : i = r - 1) : altOddFun r i = 0 := by
  simp [altOddFun, h]
private lemma altOddFun_zero {r : ℕ} (hr : 3 ≤ r) : altOddFun r 0 = 1 := by
  dsimp [altOddFun]; split_ifs <;> omega
private lemma altOddFun_sub_two {r : ℕ} (hr : 3 ≤ r) : altOddFun r (r - 2) = r - 1 := by
  dsimp [altOddFun]; split_ifs <;> omega
private lemma altOddFun_even {r i : ℕ} (h0 : 0 < i) (h2 : i < r - 2) (hm : i % 2 = 0) :
    altOddFun r i = i / 2 + 1 := by dsimp [altOddFun]; split_ifs <;> omega
private lemma altOddFun_odd {r i : ℕ} (h0 : 0 < i) (h2 : i < r - 2) (hm : i % 2 = 1) :
    altOddFun r i = r - 1 - (i + 1) / 2 := by dsimp [altOddFun]; split_ifs <;> omega

private lemma altEvenFun_last {r i : ℕ} (h : i = r - 1) : altEvenFun r i = 0 := by
  simp [altEvenFun, h]
private lemma altEvenFun_zero {r : ℕ} (hr : 4 ≤ r) : altEvenFun r 0 = 1 := by
  dsimp [altEvenFun]; split_ifs <;> omega
private lemma altEvenFun_sub_two {r : ℕ} (hr : 4 ≤ r) : altEvenFun r (r - 2) = r - 1 := by
  dsimp [altEvenFun]; split_ifs <;> omega
private lemma altEvenFun_one {r : ℕ} (hr : 4 ≤ r) : altEvenFun r 1 = r - 2 := by
  dsimp [altEvenFun]; split_ifs <;> omega
private lemma altEvenFun_two {r : ℕ} (hr : 6 ≤ r) : altEvenFun r 2 = (r - 1) / 2 + 1 := by
  dsimp [altEvenFun]; split_ifs <;> omega
private lemma altEvenFun_odd {r i : ℕ} (h3 : 3 ≤ i) (h2 : i < r - 2) (hm : i % 2 = 1) :
    altEvenFun r i = (r - 1) / 2 + 1 - i / 2 := by dsimp [altEvenFun]; split_ifs <;> omega
private lemma altEvenFun_even {r i : ℕ} (h3 : 3 ≤ i) (h2 : i < r - 2) (hm : i % 2 = 0) :
    altEvenFun r i = r - 1 - i / 2 := by dsimp [altEvenFun]; split_ifs <;> omega

private lemma altOddFun_inj {r : ℕ} (hr : 3 ≤ r) (hpar : r % 2 = 1) {i₁ i₂ : ℕ}
    (h1 : i₁ < r) (h2 : i₂ < r) (heq : altOddFun r i₁ = altOddFun r i₂) : i₁ = i₂ := by
  rcases eq_or_ne i₁ (r - 1) with rfl | h1r
  · rw [altOddFun_last rfl] at heq; dsimp [altOddFun] at heq; split_ifs at heq <;> omega
  · rcases eq_or_ne i₁ 0 with rfl | h10
    · rw [altOddFun_zero hr] at heq; dsimp [altOddFun] at heq; split_ifs at heq <;> omega
    · rcases eq_or_ne i₁ (r - 2) with rfl | h12
      · rw [altOddFun_sub_two hr] at heq; dsimp [altOddFun] at heq; split_ifs at heq <;> omega
      · rcases Nat.mod_two_eq_zero_or_one i₁ with hm | hm
        · rw [altOddFun_even (by omega) (by omega) hm] at heq
          dsimp [altOddFun] at heq; split_ifs at heq <;> omega
        · rw [altOddFun_odd (by omega) (by omega) hm] at heq
          dsimp [altOddFun] at heq; split_ifs at heq <;> omega

private lemma altEvenFun_inj {r : ℕ} (hr : 4 ≤ r) (hpar : r % 2 = 0) {i₁ i₂ : ℕ}
    (h1 : i₁ < r) (h2 : i₂ < r) (heq : altEvenFun r i₁ = altEvenFun r i₂) : i₁ = i₂ := by
  rcases eq_or_ne i₁ (r - 1) with rfl | h1r
  · rw [altEvenFun_last rfl] at heq; dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
  · rcases eq_or_ne i₁ 0 with rfl | h10
    · rw [altEvenFun_zero hr] at heq; dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
    · rcases eq_or_ne i₁ (r - 2) with rfl | h12
      · rw [altEvenFun_sub_two hr] at heq; dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
      · rcases eq_or_ne i₁ 1 with rfl | h11
        · rw [altEvenFun_one hr] at heq; dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
        · have hr6 : 6 ≤ r := by omega
          rcases eq_or_ne i₁ 2 with rfl | h1_two
          · rw [altEvenFun_two hr6] at heq; dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
          · rcases Nat.mod_two_eq_zero_or_one i₁ with hm | hm
            · rw [altEvenFun_even (by omega) (by omega) hm] at heq
              dsimp [altEvenFun] at heq; split_ifs at heq <;> omega
            · rw [altEvenFun_odd (by omega) (by omega) hm] at heq
              dsimp [altEvenFun] at heq; split_ifs at heq <;> omega

private lemma altFun_lt {r : ℕ} (hr : 3 ≤ r) {i : ℕ} (hi : i < r) : altFun r i < r := by
  dsimp only [altFun]; split_ifs
  · dsimp [altOddFun]; split_ifs <;> omega
  · dsimp [altEvenFun]; split_ifs <;> omega

private lemma altFun_bijective {r : ℕ} (hr : 3 ≤ r) :
    Function.Bijective (fun i : Fin r ↦ (⟨altFun r i.val, altFun_lt hr i.isLt⟩ : Fin r)) :=
  Finite.injective_iff_bijective.mp fun a b h ↦ Fin.ext (by
    have hv := congrArg Fin.val h; dsimp at hv
    by_cases hpar : r % 2 = 1
    · simp only [altFun, hpar, ite_true] at hv; exact altOddFun_inj hr hpar a.isLt b.isLt hv
    · simp only [altFun, hpar, ite_false] at hv
      exact altEvenFun_inj (by omega) (by omega) a.isLt b.isLt hv)

/-- Explicit alternating spine permutation on `Fin r` (`3 ≤ r`) realizing the maximal Albertson
ordering: spine positions place `d 0` at `r - 1`, `d 1` at `0`, `d (r - 1)` at `r - 2`,
and alternate peaks and valleys across the interior. -/
noncomputable def alternatingSpinePerm (r : ℕ) (hr : 3 ≤ r) : Equiv.Perm (Fin r) :=
  Equiv.ofBijective _ (altFun_bijective hr)

/-- Explicit value expansion of `alternatingSpinePerm r hr i`. -/
theorem alternatingSpinePerm_val (r : ℕ) (hr : 3 ≤ r) (i : Fin r) :
    (alternatingSpinePerm r hr i).val =
      if r % 2 = 1 then
        if i.val = r - 1 then 0 else if i.val = 0 then 1 else if i.val = r - 2 then r - 1
        else if i.val % 2 = 0 then i.val / 2 + 1 else r - 1 - (i.val + 1) / 2
      else
        if i.val = r - 1 then 0 else if i.val = 0 then 1 else if i.val = r - 2 then r - 1
        else if i.val = 1 then r - 2 else if i.val = 2 then (r - 1) / 2 + 1
        else if i.val % 2 = 1 then (r - 1) / 2 + 1 - i.val / 2 else r - 1 - i.val / 2 := by
  rfl

/-- At the right spine endpoint `r - 1`, `alternatingSpinePerm` selects index `0`. -/
@[simp] theorem alternatingSpinePerm_last (r : ℕ) (hr : 3 ≤ r) :
    alternatingSpinePerm r hr ⟨r - 1, by omega⟩ = ⟨0, by omega⟩ := by
  ext; change altFun r (r - 1) = 0
  by_cases hpar : r % 2 = 1
  · simp [altFun, hpar, altOddFun_last rfl]
  · simp [altFun, hpar, altEvenFun_last rfl]

/-- At the left spine endpoint `0`, `alternatingSpinePerm` selects index `1`. -/
@[simp] theorem alternatingSpinePerm_zero (r : ℕ) (hr : 3 ≤ r) :
    alternatingSpinePerm r hr ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  ext; change altFun r 0 = 1
  by_cases hpar : r % 2 = 1
  · simp [altFun, hpar, altOddFun_zero hr]
  · have hr4 : 4 ≤ r := by omega
    simp [altFun, hpar, altEvenFun_zero hr4]

/-- At spine position `r - 2`, `alternatingSpinePerm` selects the last index `r - 1`. -/
@[simp] theorem alternatingSpinePerm_sub_two (r : ℕ) (hr : 3 ≤ r) :
    alternatingSpinePerm r hr ⟨r - 2, by omega⟩ = ⟨r - 1, by omega⟩ := by
  ext; change altFun r (r - 2) = r - 1
  by_cases hpar : r % 2 = 1
  · simp [altFun, hpar, altOddFun_sub_two hr]
  · have hr4 : 4 ≤ r := by omega
    simp [altFun, hpar, altEvenFun_sub_two hr4]

/-- For `4 ≤ r`, `alternatingSpinePerm` at spine position `1` selects index `r - 2`. -/
theorem alternatingSpinePerm_one_of_four_le {r : ℕ} (hr : 4 ≤ r) :
    alternatingSpinePerm r (by omega) ⟨1, by omega⟩ = ⟨r - 2, by omega⟩ := by
  ext; change altFun r 1 = r - 2
  by_cases hpar : r % 2 = 1
  · have hr5 : 5 ≤ r := by omega
    simp only [altFun, hpar, ite_true]
    rw [altOddFun_odd (by omega) (by omega) (by decide)]; omega
  · simp [altFun, hpar, altEvenFun_one hr]

/-- Every remaining spine position `i ∉ {0, 1, r - 2, r - 1}` maps strictly into `(1, r - 2)`. -/
theorem alternatingSpinePerm_interior_bounds {r : ℕ} (hr : 4 ≤ r) {i : Fin r}
    (hi0 : i.val ≠ 0) (hi1 : i.val ≠ 1) (hi2 : i.val ≠ r - 2) (hir : i.val ≠ r - 1) :
    1 < (alternatingSpinePerm r (by omega) i).val ∧
      (alternatingSpinePerm r (by omega) i).val < r - 2 := by
  change 1 < altFun r i.val ∧ altFun r i.val < r - 2
  have hi_lt := i.isLt
  by_cases hpar : r % 2 = 1
  · simp only [altFun, hpar, ite_true]
    rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
    · rw [altOddFun_even (by omega) (by omega) hm]; omega
    · rw [altOddFun_odd (by omega) (by omega) hm]; omega
  · simp only [altFun, hpar, ite_false]
    have hr6 : 6 ≤ r := by omega
    rcases eq_or_ne i.val 2 with h2 | h2
    · rw [h2, altEvenFun_two hr6]; omega
    · rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
      · rw [altEvenFun_even (by omega) (by omega) hm]; omega
      · rw [altEvenFun_odd (by omega) (by omega) hm]; omega

private def altEvenSign (r j : ℕ) : ℤ :=
  if j = 0 then -1 else if j = 1 then 1 else if j = r then 1
  else if j = 2 then (if r = 4 then 1 else -1) else if j % 2 = 0 then 1 else -1

private def altSign (r j : ℕ) : ℤ :=
  if r % 2 = 1 then (if j % 2 = 1 then 1 else -1) else altEvenSign r j

private lemma altSign_zero {r : ℕ} : altSign r 0 = -1 := by
  dsimp [altSign, altEvenSign]; split_ifs <;> rfl

private lemma altSign_self {r : ℕ} (hr : 3 ≤ r) : altSign r r = 1 := by
  dsimp [altSign, altEvenSign]; split_ifs <;> omega

private lemma altOdd_adj_ineq {r i : ℕ} (hr : 3 ≤ r) (hpar : r % 2 = 1) (hi : i < r - 1) :
    (i % 2 = 0 → altOddFun r i ≤ (r - 1) / 2 ∧ (r - 1) / 2 < altOddFun r (i + 1)) ∧
      (i % 2 = 1 → altOddFun r (i + 1) ≤ (r - 1) / 2 ∧ (r - 1) / 2 < altOddFun r i) := by
  refine ⟨fun hm ↦ ⟨?_, ?_⟩, fun hm ↦ ⟨?_, ?_⟩⟩
  · rcases eq_or_ne i 0 with rfl | h0
    · rw [altOddFun_zero hr]; omega
    · rw [altOddFun_even (by omega) (by omega) hm]; omega
  · rcases eq_or_ne (i + 1) (r - 2) with h12 | h12
    · rw [h12, altOddFun_sub_two hr]; omega
    · rw [altOddFun_odd (by omega) (by omega) (by omega)]; omega
  · rcases eq_or_ne (i + 1) (r - 1) with h1r | h1r
    · rw [altOddFun_last h1r]; omega
    · rw [altOddFun_even (by omega) (by omega) (by omega)]; omega
  · rcases eq_or_ne i (r - 2) with h2 | h2
    · rw [h2, altOddFun_sub_two hr]; omega
    · rw [altOddFun_odd (by omega) (by omega) hm]; omega

private lemma altEven_adj_ineq {r i : ℕ} (hr : 4 ≤ r) (hpar : r % 2 = 0) (hi : i < r - 1) :
    (altEvenSign r (i + 1) = 1 → altEvenFun r i ≤ altEvenFun r (i + 1)) ∧
      (altEvenSign r (i + 1) = -1 → altEvenFun r (i + 1) ≤ altEvenFun r i) := by
  by_cases hr4 : r = 4
  · subst hr4; interval_cases i <;> decide
  · have hr6 : 6 ≤ r := by omega
    rcases eq_or_ne i 0 with rfl | hi0
    · have hs : altEvenSign r 1 = 1 := by simp [altEvenSign]
      rw [hs, altEvenFun_zero hr, altEvenFun_one hr]; exact ⟨fun _ ↦ by omega, fun h ↦ by omega⟩
    · rcases eq_or_ne i 1 with rfl | hi1
      · have hs : altEvenSign r 2 = -1 := by dsimp [altEvenSign]; split_ifs <;> omega
        rw [hs, altEvenFun_one hr, altEvenFun_two hr6]; exact ⟨fun h ↦ by omega, fun _ ↦ by omega⟩
      · rcases eq_or_ne i 2 with rfl | hi2
        · have hs : altEvenSign r 3 = -1 := by dsimp [altEvenSign]; split_ifs <;> omega
          rw [hs, altEvenFun_two hr6, altEvenFun_odd (by decide) (by omega) (by decide)]
          exact ⟨fun h ↦ by omega, fun _ ↦ by omega⟩
        · rcases eq_or_ne i (r - 2) with rfl | hir2
          · have hs : altEvenSign r (r - 2 + 1) = -1 := by dsimp [altEvenSign]; split_ifs <;> omega
            rw [hs, altEvenFun_sub_two hr, altEvenFun_last (by omega)]
            exact ⟨fun h ↦ by omega, fun _ ↦ by omega⟩
          · rcases Nat.mod_two_eq_zero_or_one i with hm | hm
            · have hs : altEvenSign r (i + 1) = -1 := by dsimp [altEvenSign]; split_ifs <;> omega
              rw [hs, altEvenFun_even (by omega) (by omega) hm,
                altEvenFun_odd (by omega) (by omega) (by omega)]
              exact ⟨fun h ↦ by omega, fun _ ↦ by omega⟩
            · have hs : altEvenSign r (i + 1) = 1 := by dsimp [altEvenSign]; split_ifs <;> omega
              have hle : altEvenFun r i ≤ altEvenFun r (i + 1) := by
                rw [altEvenFun_odd (by omega) (by omega) hm]
                rcases eq_or_ne (i + 1) (r - 2) with h12 | h12
                · rw [h12, altEvenFun_sub_two hr]; omega
                · rw [altEvenFun_even (by omega) (by omega) (by omega)]; omega
              rw [hs]; exact ⟨fun _ ↦ hle, fun h ↦ by omega⟩

private lemma altSign_abs_eq {r : ℕ} (hr : 3 ≤ r) {d : Fin r → ℕ} (hanti : Antitone d)
    (i : Fin (r - 1)) :
    |(d (alternatingSpinePerm r hr ⟨i.val, by omega⟩) : ℝ) -
        (d (alternatingSpinePerm r hr ⟨i.val + 1, by omega⟩) : ℝ)| =
      (altSign r (i.val + 1) : ℝ) *
        ((d (alternatingSpinePerm r hr ⟨i.val, by omega⟩) : ℝ) -
          (d (alternatingSpinePerm r hr ⟨i.val + 1, by omega⟩) : ℝ)) := by
  have hi_lt := i.isLt
  have hlt0 := altFun_lt hr (i := i.val) (by omega)
  have hlt1 := altFun_lt hr (i := i.val + 1) (by omega)
  change |(d ⟨altFun r i.val, hlt0⟩ : ℝ) - (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ)| =
    (altSign r (i.val + 1) : ℝ) *
      ((d ⟨altFun r i.val, hlt0⟩ : ℝ) - (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ))
  by_cases hpar : r % 2 = 1
  · have hineq := altOdd_adj_ineq hr hpar hi_lt
    rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
    · have hs : altSign r (i.val + 1) = 1 := by
        simp [altSign, hpar, show (i.val + 1) % 2 = 1 by omega]
      have hle : altFun r i.val ≤ altFun r (i.val + 1) := by
        simp only [altFun, hpar, ite_true]; have := hineq.1 hm; omega
      have hd_le : (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ) ≤ (d ⟨altFun r i.val, hlt0⟩ : ℝ) :=
        Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr hle))
      rw [hs, Int.cast_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hd_le)]
    · have hs : altSign r (i.val + 1) = -1 := by
        simp [altSign, hpar, show ¬ (i.val + 1) % 2 = 1 by omega]
      have hle : altFun r (i.val + 1) ≤ altFun r i.val := by
        simp only [altFun, hpar, ite_true]; have := hineq.2 hm; omega
      have hd_le : (d ⟨altFun r i.val, hlt0⟩ : ℝ) ≤ (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ) :=
        Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr hle))
      rw [hs]; push_cast; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd_le)]; ring
  · have hineq := altEven_adj_ineq (by omega) (by omega) hi_lt
    have hs_or : altEvenSign r (i.val + 1) = 1 ∨ altEvenSign r (i.val + 1) = -1 := by
      dsimp [altEvenSign]; split_ifs <;> omega
    rcases hs_or with hs1 | hsneg
    · have hs : altSign r (i.val + 1) = 1 := by simp [altSign, hpar, hs1]
      have hle : altFun r i.val ≤ altFun r (i.val + 1) := by
        simp only [altFun, hpar, ite_false]; exact hineq.1 hs1
      have hd_le : (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ) ≤ (d ⟨altFun r i.val, hlt0⟩ : ℝ) :=
        Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr hle))
      rw [hs, Int.cast_one, one_mul, abs_of_nonneg (sub_nonneg.mpr hd_le)]
    · have hs : altSign r (i.val + 1) = -1 := by simp [altSign, hpar, hsneg]
      have hle : altFun r (i.val + 1) ≤ altFun r i.val := by
        simp only [altFun, hpar, ite_false]; exact hineq.2 hsneg
      have hd_le : (d ⟨altFun r i.val, hlt0⟩ : ℝ) ≤ (d ⟨altFun r (i.val + 1), hlt1⟩ : ℝ) :=
        Nat.cast_le.mpr (hanti (Fin.mk_le_mk.mpr hle))
      rw [hs]; push_cast; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hd_le)]; ring

private lemma altSign_diff_eq {r : ℕ} (hr : 3 ≤ r) (j : Fin r) :
    altSign r (j.val + 1) - altSign r j.val =
      if (alternatingSpinePerm r hr j).val ≤ (r - 1) / 2 then 2
      else if r - (r - 1) / 2 ≤ (alternatingSpinePerm r hr j).val then -2 else 0 := by
  change altSign r (j.val + 1) - altSign r j.val =
    if altFun r j.val ≤ (r - 1) / 2 then 2
    else if r - (r - 1) / 2 ≤ altFun r j.val then -2 else 0
  have hj := j.isLt
  by_cases hpar : r % 2 = 1
  · simp only [altSign, altFun, hpar, ite_true]
    rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
    · have hs : (if (j.val + 1) % 2 = 1 then (1 : ℤ) else -1) -
          (if j.val % 2 = 1 then (1 : ℤ) else -1) = 2 := by
        simp [show (j.val + 1) % 2 = 1 by omega, hm]
      have hle : altOddFun r j.val ≤ (r - 1) / 2 := by
        rcases eq_or_ne j.val 0 with hj0 | hj0
        · rw [hj0, altOddFun_zero hr]; omega
        · rcases eq_or_ne j.val (r - 1) with hjr | hjr
          · rw [altOddFun_last hjr]; omega
          · rw [altOddFun_even (by omega) (by omega) hm]; omega
      simp [hs, hle]
    · have hs : (if (j.val + 1) % 2 = 1 then (1 : ℤ) else -1) -
          (if j.val % 2 = 1 then (1 : ℤ) else -1) = -2 := by
        simp [show ¬ (j.val + 1) % 2 = 1 by omega, hm]
      have hge : r - (r - 1) / 2 ≤ altOddFun r j.val := by
        rcases eq_or_ne j.val (r - 2) with hj2 | hj2
        · rw [hj2, altOddFun_sub_two hr]; omega
        · rw [altOddFun_odd (by omega) (by omega) hm]; omega
      simp [hs, show ¬ altOddFun r j.val ≤ (r - 1) / 2 by omega, hge]
  · simp only [altSign, altFun, hpar, ite_false]
    by_cases hr4 : r = 4
    · subst hr4; fin_cases j <;> decide
    · have hr6 : 6 ≤ r := by omega
      rcases eq_or_ne j.val 0 with hj0 | hj0
      · rw [hj0, altEvenFun_zero (by omega)]
        have hs : altEvenSign r 1 - altEvenSign r 0 = 2 := by norm_num [altEvenSign]
        simp [hs, show 1 ≤ (r - 1) / 2 by omega]
      · rcases eq_or_ne j.val 1 with hj1 | hj1
        · rw [hj1, altEvenFun_one (by omega)]
          have hs : altEvenSign r 2 - altEvenSign r 1 = -2 := by
            dsimp [altEvenSign]; split_ifs <;> omega
          simp [hs, show ¬ r - 2 ≤ (r - 1) / 2 by omega, show r - (r - 1) / 2 ≤ r - 2 by omega]
        · rcases eq_or_ne j.val 2 with hj2 | hj2
          · rw [hj2, altEvenFun_two hr6]
            have hs : altEvenSign r 3 - altEvenSign r 2 = 0 := by
              dsimp [altEvenSign]; split_ifs <;> omega
            simp [hs, show ¬ (r - 1) / 2 + 1 ≤ (r - 1) / 2 by omega,
              show ¬ r - (r - 1) / 2 ≤ (r - 1) / 2 + 1 by omega]
          · rcases eq_or_ne j.val (r - 1) with hjr | hjr
            · rw [altEvenFun_last hjr]
              have hs : altEvenSign r (j.val + 1) - altEvenSign r j.val = 2 := by
                dsimp [altEvenSign]; split_ifs <;> omega
              simp [hs]
            · rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
              · have hs : altEvenSign r (j.val + 1) - altEvenSign r j.val = -2 := by
                  dsimp [altEvenSign]; split_ifs <;> omega
                have hge : r - (r - 1) / 2 ≤ altEvenFun r j.val := by
                  rcases eq_or_ne j.val (r - 2) with hjr2 | hjr2
                  · rw [hjr2, altEvenFun_sub_two (by omega)]; omega
                  · rw [altEvenFun_even (by omega) (by omega) hm]; omega
                simp [hs, show ¬ altEvenFun r j.val ≤ (r - 1) / 2 by omega, hge]
              · have hs : altEvenSign r (j.val + 1) - altEvenSign r j.val = 2 := by
                  dsimp [altEvenSign]; split_ifs <;> omega
                have hle : altEvenFun r j.val ≤ (r - 1) / 2 := by
                  rw [altEvenFun_odd (by omega) (by omega) hm]; omega
                simp [hs, hle]

/-- Universal Albertson upper bound over all spine permutations `π : Equiv.Perm (Fin r)` for
an antitone degree sequence `d : Fin r → ℕ` (`3 ≤ r`, `∀ i, 2 ≤ d i`). -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_comp_perm_le {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) (hanti : Antitone d) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2), (d k : ℝ)) -
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val), (d k : ℝ)) := by
  have hr2 : 2 ≤ r := by omega
  have hvπ := isValidSpineDeg_comp_perm hr2 hd π
  rw [albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hvπ]
  dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp π (fun k ↦ ((d k : ℝ) - 1) * ((d k : ℝ) - 2))]
  let x : Fin r → ℝ := fun i ↦ (d (π i) : ℝ)
  let δ : Fin (r + 1) → ℤ := fun j ↦
    if h0 : j.val = 0 then -1 else if hr' : j.val = r then 1
    else if x ⟨j.val, by omega⟩ ≤ x ⟨j.val - 1, by omega⟩ then 1 else -1
  have hδ0 : δ ⟨0, by omega⟩ = -1 := by simp [δ]
  have hδr : δ ⟨r, by omega⟩ = 1 := by simp [δ, show r ≠ 0 by omega]
  have hδ_val : ∀ j : Fin (r + 1), δ j = 1 ∨ δ j = -1 := fun j ↦ by
    dsimp only [δ]; split_ifs <;> simp
  have habs : ∀ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩| =
      (δ ⟨i.val + 1, by omega⟩ : ℝ) *
        (x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩) := fun i ↦ by
    have hi := i.isLt
    have hδi : δ ⟨i.val + 1, by omega⟩ =
        if x ⟨i.val + 1, by omega⟩ ≤ x ⟨i.val, by omega⟩ then 1 else -1 := by
      dsimp only [δ]
      by_cases h0 : i.val + 1 = 0
      · omega
      · by_cases hr' : i.val + 1 = r
        · omega
        · simp [hr']
    rw [hδi]
    by_cases hle : x ⟨i.val + 1, by omega⟩ ≤ x ⟨i.val, by omega⟩
    · simp only [hle, ite_true, Int.cast_one, one_mul]
      exact abs_of_nonneg (sub_nonneg.mpr hle)
    · simp only [hle, ite_false, Int.cast_neg, Int.cast_one]
      have hlt : x ⟨i.val, by omega⟩ ≤ x ⟨i.val + 1, by omega⟩ := le_of_not_ge hle
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt)]; ring
  have htel := sum_sign_diff_mul_eq hr2 x δ hδ0 hδr habs
  let P := Finset.univ.filter fun j : Fin r ↦
    δ ⟨j.val, by omega⟩ = -1 ∧ δ ⟨j.val + 1, by omega⟩ = 1
  let M := Finset.univ.filter fun j : Fin r ↦
    δ ⟨j.val, by omega⟩ = 1 ∧ δ ⟨j.val + 1, by omega⟩ = -1
  have hdisj : Disjoint P M := Finset.disjoint_left.mpr fun j hjP hjM ↦ by
    have h1 := (Finset.mem_filter.mp hjP).2.1; have h2 := (Finset.mem_filter.mp hjM).2.1; omega
  have hcoeff : ∀ j : Fin r, δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ =
      (if j ∈ P then 2 else 0) - (if j ∈ M then 2 else 0) := fun j ↦ by
    rcases hδ_val ⟨j.val, by omega⟩ with h0 | h0 <;>
      rcases hδ_val ⟨j.val + 1, by omega⟩ with h1 | h1 <;> simp [P, M, h0, h1]
  have hsum_int : ∑ j : Fin r, (δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩) =
      2 * (#P : ℤ) - 2 * (#M : ℤ) := by
    simp_rw [hcoeff, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]; ring
  have htwo := sum_sign_diff_eq_two δ hδ0 hδr
  have hcard_PM : #P = #M + 1 := by omega
  have hsum_le_r : #P + #M ≤ r := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa [Fintype.card_fin] using Finset.card_le_univ (P ∪ M)
  have hM_le : #M ≤ (r - 1) / 2 := by omega
  have hsum_x : ∑ j : Fin r, ((δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j =
      2 * (∑ j ∈ P, x j) - 2 * (∑ j ∈ M, x j) := by
    have hterm : ∀ j : Fin r,
        ((δ ⟨j.val + 1, by omega⟩ - δ ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j =
          (if j ∈ P then 2 * x j else 0) - (if j ∈ M then 2 * x j else 0) := fun j ↦ by
      rw [hcoeff j]; by_cases hjP : j ∈ P <;> by_cases hjM : j ∈ M
      · exact absurd hjM (Finset.disjoint_left.mp hdisj hjP)
      · simp [hjP, hjM]
      · simp [hjP, hjM]
      · simp [hjP, hjM]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, ← Finset.mul_sum]
  have hP_le : ∑ j ∈ P, x j ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val < #M + 1), (d k : ℝ) := by
    have himg : ∑ j ∈ P, (d (π j) : ℝ) = ∑ k ∈ P.image π, (d k : ℝ) :=
      (Finset.sum_image (f := fun k ↦ (d k : ℝ)) (fun _ _ _ _ h ↦ π.injective h)).symm
    have hcard : #(P.image π) = #M + 1 := by
      rw [Finset.card_image_of_injective P π.injective, hcard_PM]
    dsimp only [x]; rw [himg, ← hcard]; exact sum_antitone_le_prefix hanti (P.image π)
  have hM_ge : ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - #M ≤ k.val), (d k : ℝ) ≤
      ∑ j ∈ M, x j := by
    have himg : ∑ j ∈ M, (d (π j) : ℝ) = ∑ k ∈ M.image π, (d k : ℝ) :=
      (Finset.sum_image (f := fun k ↦ (d k : ℝ)) (fun _ _ _ _ h ↦ π.injective h)).symm
    have hcard : #(M.image π) = #M := Finset.card_image_of_injective M π.injective
    dsimp only [x]; rw [himg, ← hcard]; exact sum_suffix_le_antitone hanti (M.image π)
  have hhalf := prefix_sub_suffix_le_half hr hanti hM_le
  change (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
      (x ⟨0, by omega⟩ + x ⟨r - 1, by omega⟩ +
        ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩|) ≤ _
  rw [htel, hsum_x]; linarith

/-- Exact Albertson irregularity attained by `alternatingSpinePerm r hr` when `d` is antitone. -/
theorem albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → ℕ} (hanti : Antitone d) (hd2 : ∀ i, 2 ≤ d i) :
    (caterpillarOfSpineDeg (d ∘ alternatingSpinePerm r hr)).albertsonIrregularity =
      (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2), (d k : ℝ)) -
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val), (d k : ℝ)) := by
  have hr2 : 2 ≤ r := by omega
  have hv := isValidSpineDeg_comp_perm hr2 hd2 (alternatingSpinePerm r hr)
  rw [albertsonIrregularity_caterpillarOfSpineDeg_eq_sum_sub hv]
  dsimp only [Function.comp_apply]
  rw [Equiv.sum_comp (alternatingSpinePerm r hr) (fun k ↦ ((d k : ℝ) - 1) * ((d k : ℝ) - 2))]
  let f := alternatingSpinePerm r hr
  let x : Fin r → ℝ := fun i ↦ (d (f i) : ℝ)
  let s : Fin (r + 1) → ℤ := fun j ↦ altSign r j.val
  have hs0 : s ⟨0, by omega⟩ = -1 := altSign_zero
  have htel := sum_sign_diff_mul_eq hr2 x s hs0 (altSign_self hr)
    (fun i ↦ altSign_abs_eq hr hanti i)
  have hsum : ∑ j : Fin r, ((s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j =
      2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2), (d k : ℝ)) -
        2 * (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val), (d k : ℝ)) := by
    have hrewrite : ∑ j : Fin r,
          ((s ⟨j.val + 1, by omega⟩ - s ⟨j.val, by omega⟩ : ℤ) : ℝ) * x j =
        ∑ j : Fin r,
          ((if (f j).val ≤ (r - 1) / 2 then (2 : ℝ) else 0) -
            (if r - (r - 1) / 2 ≤ (f j).val then (2 : ℝ) else 0)) * (d (f j) : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((altSign r (j.val + 1) - altSign r j.val : ℤ) : ℝ) * x j = _
      rw [altSign_diff_eq hr j]; have hfj := (f j).isLt; dsimp only [x, f]
      by_cases h1 : (alternatingSpinePerm r hr j).val ≤ (r - 1) / 2
      · simp [h1, show ¬ r - (r - 1) / 2 ≤ (alternatingSpinePerm r hr j).val by omega]
      · by_cases h2 : r - (r - 1) / 2 ≤ (alternatingSpinePerm r hr j).val <;> simp [h1, h2]
    rw [hrewrite]; simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hcomp1 : ∑ j : Fin r,
          (if (f j).val ≤ (r - 1) / 2 then (2 : ℝ) else 0) * (d (f j) : ℝ) =
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.val ≤ (r - 1) / 2), (d k : ℝ) := by
      rw [Equiv.sum_comp f (fun k : Fin r ↦
        (if k.val ≤ (r - 1) / 2 then (2 : ℝ) else 0) * (d k : ℝ)),
        Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    have hcomp2 : ∑ j : Fin r,
          (if r - (r - 1) / 2 ≤ (f j).val then (2 : ℝ) else 0) * (d (f j) : ℝ) =
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ r - (r - 1) / 2 ≤ k.val), (d k : ℝ) := by
      rw [Equiv.sum_comp f (fun k : Fin r ↦
        (if r - (r - 1) / 2 ≤ k.val then (2 : ℝ) else 0) * (d k : ℝ)),
        Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    rw [hcomp1, hcomp2]
  change (∑ i : Fin r, ((d i : ℝ) - 1) * ((d i : ℝ) - 2)) - 2 +
      (x ⟨0, by omega⟩ + x ⟨r - 1, by omega⟩ +
        ∑ i : Fin (r - 1), |x ⟨i.val, by omega⟩ - x ⟨i.val + 1, by omega⟩|) = _
  rw [htel, hsum]; ring

/-- Alternating spine maximization theorem for antitone sequences (`3 ≤ r`, `∀ i, 2 ≤ d i`). -/
theorem albertsonIrregularity_comp_perm_le_alternating {r : ℕ} (hr : 3 ≤ r) {d : Fin r → ℕ}
    (hd : ∀ i, 2 ≤ d i) (hanti : Antitone d) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
      (caterpillarOfSpineDeg (d ∘ alternatingSpinePerm r hr)).albertsonIrregularity := by
  rw [albertsonIrregularity_caterpillarOfSpineDeg_alternatingSpinePerm hr hanti hd]
  exact albertsonIrregularity_caterpillarOfSpineDeg_comp_perm_le hr hd hanti π

/-- Monotone counterpart of the alternating spine maximization theorem (`3 ≤ r`, `∀ i, 2 ≤ d i`). -/
theorem albertsonIrregularity_comp_perm_le_alternating_of_monotone {r : ℕ} (hr : 3 ≤ r)
    {d : Fin r → ℕ} (hd : ∀ i, 2 ≤ d i) (hmono : Monotone d) (π : Equiv.Perm (Fin r)) :
    (caterpillarOfSpineDeg (d ∘ π)).albertsonIrregularity ≤
      (caterpillarOfSpineDeg
        (d ∘ ((alternatingSpinePerm r hr).trans Fin.revPerm))).albertsonIrregularity := by
  let d' : Fin r → ℕ := d ∘ Fin.revPerm
  have hanti : Antitone d' := fun a b hab ↦ hmono (Fin.rev_le_rev.mpr hab)
  have hd' : ∀ i, 2 ≤ d' i := fun i ↦ hd (Fin.revPerm i)
  let π' : Equiv.Perm (Fin r) := π.trans Fin.revPerm.symm
  have hcomp1 : d ∘ π = d' ∘ π' := by ext i; simp [d', π']
  have hcomp2 : d ∘ ((alternatingSpinePerm r hr).trans Fin.revPerm) =
      d' ∘ alternatingSpinePerm r hr := by ext i; simp [d']
  rw [hcomp1, hcomp2]
  exact albertsonIrregularity_comp_perm_le_alternating hr hd' hanti π'

end AlternatingMaximization

end Papers.arxiv_2503_12909
