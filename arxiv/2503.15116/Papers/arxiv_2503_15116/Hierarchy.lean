module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Wang, Tuvi Etzion, Denis S. Krotov,
   Minjia Shi, "Maximum Size $t$-Intersecting Families and Anticodes", arXiv:2503.15116,
   https://arxiv.org/abs/2503.15116, DOI: https://doi.org/10.37236/14074. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_15116.Families

/-!
# Hierarchy of Constant-Weight Anticodes

This module formalizes the hierarchy of constant-weight anticodes in Xuan Wang, Tuvi Etzion,
Denis S. Krotov, and Minjia Shi, *Maximum Size $t$-Intersecting Families and Anticodes*
(`arXiv:2503.15116`, `main.tex`, lines 738–833), under standard
Lean axioms:

1. **Exact Hamming diameter and cardinality of $\mathcal{A}_q(t, \epsilon, k, n)$**:
   `hierarchyAnticode_hasHammingDiameter` proves both `IsCWAnticode` and exact `HasHammingDiameter`
   attainment of diameter `2 * k - 2 * t - ε` via the explicit witness pair
   `(1^t, 1^ε, 1^{k - t - ε}, 0^{n - k})` and `(1^t, 2^ε, 0^{n - k}, 1^{k - t - ε})` for
   `t + ε ≤ k`, `2 * k - t - ε ≤ n`, `2 ≤ q`, and `ε = 0 ∨ 2 < q`, paired with binary sharpness
   at `q = 2, 1 ≤ ε` (`not_hierarchyAnticode_hasHammingDiameter_of_q_eq_two`,
   `not_hierarchyAnticode_hasHammingDiameter_binary_witness`). `hierarchyAnticode_card` establishes
   the exact cardinality `(n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t)`.
2. **One-step size comparison, even/odd hierarchy sequences, and pairwise incomparability**:
   `hierarchyAnticode_step_gt_iff` characterizes when $\mathcal{A}_q(t - 1, \epsilon + 2, k, n)$ is
   strictly larger than $\mathcal{A}_q(t, \epsilon, k, n)$ in both the real threshold form and the
   integer threshold form. `hierarchyAnticode_sequence_props`, `card_hierarchyAnticode_sequence`,
   and `hierarchyAnticode_incomparable` establish constant-weight anticode diameter invariance,
   exact distinctness of all `min (t₀ + 1) (k - t₀ - ε₀ + 1)` members, and asymptotic pairwise
   incomparability in `n` versus `q`, specialized to both the even-diameter sequence starting at
   $\mathcal{A}'_q(t, k, n) = \mathcal{A}_q(t, 0, k, n)$
   (`even_hierarchyAnticode_sequence_incomparable`) and the odd-diameter sequence starting at
   $\mathcal{A}_q(t, k, n) = \mathcal{A}_q(t, 1, k, n)$
   (`odd_hierarchyAnticode_sequence_incomparable`).
3. **Concrete `[Nontrivial]` witness on `Fin 8 → ZMod 3` and `Fin 8 → ZMod 10`**:
   `hierarchy_witness_fin_eight` certifies both directions of the threshold comparison for both
   even-diameter (`D = 6`) and odd-diameter (`D = 5`) hierarchy pairs together with exact sequence
   counts.

## Main declarations

- `Papers.arxiv_2503_15116.hierarchyAnticode_hasHammingDiameter`
- `Papers.arxiv_2503_15116.not_hierarchyAnticode_hasHammingDiameter_of_q_eq_two`
- `Papers.arxiv_2503_15116.not_hierarchyAnticode_hasHammingDiameter_binary_witness`
- `Papers.arxiv_2503_15116.hierarchyAnticode_card`
- `Papers.arxiv_2503_15116.hierarchyAnticode_step_gt_iff`
- `Papers.arxiv_2503_15116.hierarchyAnticode_sequence_props`
- `Papers.arxiv_2503_15116.card_hierarchyAnticode_sequence`
- `Papers.arxiv_2503_15116.hierarchyAnticode_incomparable`
- `Papers.arxiv_2503_15116.even_hierarchyAnticode_sequence_incomparable`
- `Papers.arxiv_2503_15116.odd_hierarchyAnticode_sequence_incomparable`
- `Papers.arxiv_2503_15116.hierarchy_witness_fin_eight`

## Source correspondence

- `main.tex`, Section `\label{sec:hierarchy}` (lines 738–833):
  - `\label{lem:diamHier}` (lines 762–781): `hierarchyAnticode_hasHammingDiameter`,
    `not_hierarchyAnticode_hasHammingDiameter_of_q_eq_two`,
    `not_hierarchyAnticode_hasHammingDiameter_binary_witness`.
  - `\label{lem:anti_size}` (lines 783–790): `hierarchyAnticode_card`.
  - `\label{lem:larger_smaller}` (lines 798–819): `hierarchyAnticode_step_gt_iff`.
  - Even- and odd-diameter hierarchy sequences and pairwise incomparability (lines 821–831):
    `hierarchyAnticode_sequence_props`, `card_hierarchyAnticode_sequence`,
    `hierarchyAnticode_incomparable`, `even_hierarchyAnticode_sequence_incomparable`,
    `odd_hierarchyAnticode_sequence_incomparable`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Private `ZMod` and coordinate-interval counting helpers -/

section Helpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one, ZMod.val_zero] at hv

private lemma zmod_two_ne_zero {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod q).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [h2, ZMod.val_zero] at hv
  omega

private lemma zmod_one_ne_two {q : ℕ} (hq : 2 < q) : (1 : ZMod q) ≠ (2 : ZMod q) := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  have h2 : (2 : ZMod q).val = 2 := by
    rw [← Nat.cast_ofNat, ZMod.val_natCast, Nat.mod_eq_of_lt hq]
  rw [ZMod.val_one, h2] at hv
  omega

private lemma card_filter_lt {a n : ℕ} (han : a ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < a) = a := by
  have hbij : #(Finset.univ.filter fun i : Fin n ↦ i.val < a) = #(Finset.range a) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact mem_range.mpr (mem_filter.mp hi).2
    · have hma : m < a := mem_range.mp hm
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hma⟩, rfl⟩
  rw [hbij, card_range]

private lemma card_filter_Ico {a b n : ℕ} (hbn : b ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = b - a := by
  have hbij :
      #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = #(Finset.Ico a b) := by
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ?_)
    · exact mem_Ico.mpr (mem_filter.mp hi).2
    · have hm' := mem_Ico.mp hm
      exact ⟨⟨m, by omega⟩, mem_filter.mpr ⟨mem_univ _, hm'⟩, rfl⟩
  rw [hbij, Nat.card_Ico]

private lemma card_filter_ge {a n : ℕ} :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) = n - a := by
  have hcongr : (Finset.univ.filter fun i : Fin n ↦ a ≤ i.val) =
      Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < n := by
    ext i
    simp
  rw [hcongr, card_filter_Ico le_rfl]

private lemma hammingNorm_eq_card_support {n q : ℕ} (x : Fin n → ZMod q) :
    hammingNorm x = #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) :=
  rfl

private lemma hammingDist_eq_card_diff {n q : ℕ} (x y : Fin n → ZMod q) :
    hammingDist x y = #(Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) :=
  rfl

end Helpers

/-! ### 2. Exact diameter and cardinality of $\mathcal{A}_q(t, \epsilon, k, n)$ -/

section DiameterAndCardinality

/-- For `t + ε ≤ k`, `2 * k - t - ε ≤ n`, `2 ≤ q`, and `ε = 0 ∨ 2 < q`,
`hierarchyAnticode q t ε k n` is a constant-weight `(n, 2 * k - 2 * t - ε, k)_q` anticode with
exact Hamming diameter `2 * k - 2 * t - ε`, attained by the explicit witness pair
`(1^t, 1^ε, 1^{k - t - ε}, 0^{n - k})` and `(1^t, 2^ε, 0^{n - k}, 1^{k - t - ε})` (reducing to
`(1^t, 0^{n - k}, 1^{k - t})` when `ε = 0`). -/
theorem hierarchyAnticode_hasHammingDiameter {q t ε k n : ℕ} [NeZero q]
    (hk : t + ε ≤ k) (hn : 2 * k - t - ε ≤ n) (hq : 2 ≤ q) (hqε : ε = 0 ∨ 2 < q) :
    IsCWAnticode (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) k ∧
      HasHammingDiameter (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) := by
  have hkn : k ≤ n := by omega
  have htn : t + ε ≤ n := by omega
  have hcw : IsCWAnticode (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) k :=
    isCWAnticode_hierarchyAnticode hq htn
  refine ⟨hcw, hasHammingDiameter_iff.mpr ⟨hcw.isAnticode, ?_⟩⟩
  let c : Fin n → ZMod q := fun i ↦ if i.val < k then 1 else 0
  let m : ℕ := n - (k - t - ε)
  let c' : Fin n → ZMod q := fun i ↦
    if i.val < t then 1
    else if i.val < t + ε then 2
    else if m ≤ i.val then 1
    else 0
  have h1 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero hq
  have hc_norm : hammingNorm c = k := by
    rw [hammingNorm_eq_card_support]
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ c i ≠ 0) =
        Finset.univ.filter fun i : Fin n ↦ i.val < k := by
      ext i
      simp only [c, mem_filter, mem_univ, true_and]
      split_ifs with hik <;> simp [hik, h1]
    rw [hsupp, card_filter_lt hkn]
  have hc_mem : c ∈ hierarchyAnticode q t ε k n := by
    rw [mem_hierarchyAnticode]
    refine ⟨hc_norm, fun i hi ↦ ?_, fun i _ hi2 ↦ ?_⟩
    · simp [c, show i.val < k by omega]
    · simp [c, show i.val < k by omega, h1]
  have hc'_norm : hammingNorm c' = k := by
    rw [hammingNorm_eq_card_support]
    have hsupp : (Finset.univ.filter fun i : Fin n ↦ c' i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < t + ε) ∪
          (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) := by
      ext i
      simp only [c', mem_filter, mem_univ, true_and, mem_union]
      by_cases hit : i.val < t
      · simp [hit, show i.val < t + ε by omega, h1]
      · by_cases hite : i.val < t + ε
        · have hεpos : 2 < q := hqε.resolve_left (by omega)
          simp [hit, hite, zmod_two_ne_zero hεpos]
        · by_cases him : m ≤ i.val <;> simp [hit, hite, him, h1]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < t + ε)
        (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) :=
      Finset.disjoint_left.mpr fun i hA hB ↦ by
        have := (mem_filter.mp hA).2
        have := (mem_filter.mp hB).2
        omega
    rw [hsupp, card_union_of_disjoint hdisj, card_filter_lt htn, card_filter_ge]
    omega
  have hc'_mem : c' ∈ hierarchyAnticode q t ε k n := by
    rw [mem_hierarchyAnticode]
    refine ⟨hc'_norm, fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
    · simp [c', hi]
    · have hεpos : 2 < q := hqε.resolve_left (by omega)
      simp [c', show ¬ i.val < t by omega, hi2, zmod_two_ne_zero hεpos]
  have hdist : hammingDist c c' = 2 * k - 2 * t - ε := by
    rw [hammingDist_eq_card_diff]
    have hdiff : (Finset.univ.filter fun i : Fin n ↦ c i ≠ c' i) =
        (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < k) ∪
          (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) := by
      ext i
      simp only [c, c', mem_filter, mem_univ, true_and, mem_union]
      by_cases hit : i.val < t
      · simp [hit, show i.val < k by omega, show ¬ t ≤ i.val by omega, show ¬ m ≤ i.val by omega]
      · by_cases hite : i.val < t + ε
        · have hεpos : 2 < q := hqε.resolve_left (by omega)
          simp [hit, hite, show i.val < k by omega, show t ≤ i.val by omega,
            zmod_one_ne_two hεpos]
        · by_cases hik : i.val < k
          · simp [hit, hite, hik, show t ≤ i.val by omega, show ¬ m ≤ i.val by omega, h1]
          · by_cases him : m ≤ i.val
            · simp [hit, hite, hik, him, h1.symm]
            · simp [hit, hite, hik, him]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < k)
        (Finset.univ.filter fun i : Fin n ↦ m ≤ i.val) :=
      Finset.disjoint_left.mpr fun i hA hB ↦ by
        have := (mem_filter.mp hA).2
        have := (mem_filter.mp hB).2
        omega
    rw [hdiff, card_union_of_disjoint hdisj, card_filter_Ico hkn, card_filter_ge]
    omega
  exact ⟨c, hc_mem, c', hc'_mem, hdist⟩

/-- Sharpness of the non-binary condition `2 < q` when `1 ≤ ε`: over `ZMod 2`, whenever `1 ≤ ε`,
`t + ε ≤ k`, and `2 * k - t - ε ≤ n`, `hierarchyAnticode 2 t ε k n` fails to have Hamming diameter
`2 * k - 2 * t - ε` (every nonzero symbol in `ZMod 2` equals `1`, forcing diameter at most
`2 * k - 2 * (t + ε)`). -/
theorem not_hierarchyAnticode_hasHammingDiameter_of_q_eq_two {t ε k n : ℕ}
    (hk : t + ε ≤ k) (hn : 2 * k - t - ε ≤ n) (hε : 1 ≤ ε) :
    ¬ HasHammingDiameter (hierarchyAnticode 2 t ε k n) (2 * k - 2 * t - ε) := by
  intro hdiam
  have hsub : hierarchyAnticode 2 t ε k n ⊆ hierarchyAnticode 2 (t + ε) 0 k n := by
    intro x hx
    rw [mem_hierarchyAnticode] at hx ⊢
    refine ⟨hx.1, fun i hi ↦ ?_, fun _ h1 h2 ↦ absurd h1 (by omega)⟩
    by_cases hit : i.val < t
    · exact hx.2.1 i hit
    · exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (x i) (hx.2.2 i (by omega) (by omega))
  have htn : t + ε + 0 ≤ n := by omega
  have hanti_small :
      IsAnticode (hierarchyAnticode 2 t ε k n) (2 * k - 2 * (t + ε) - 0) :=
    (isAnticode_hierarchyAnticode (q := 2) le_rfl htn).subset hsub
  obtain ⟨_, x, hx, y, hy, hdist⟩ := hasHammingDiameter_iff.mp hdiam
  have hle := isAnticode_iff.mp hanti_small x hx y hy
  omega

/-- Concrete binary sharpness witness at `q = 2, t = 0, ε = 1, k = 2, n = 3`: `0 + 1 ≤ 2` and
`2 * 2 - 0 - 1 ≤ 3` hold, while `hierarchyAnticode 2 0 1 2 3` has exact Hamming diameter `2`
rather than `3`. -/
theorem not_hierarchyAnticode_hasHammingDiameter_binary_witness :
    0 + 1 ≤ 2 ∧ 2 * 2 - 0 - 1 ≤ 3 ∧
      ¬ HasHammingDiameter (hierarchyAnticode 2 0 1 2 3) (2 * 2 - 2 * 0 - 1) ∧
      HasHammingDiameter (hierarchyAnticode 2 0 1 2 3) 2 := by
  refine ⟨by decide, by decide,
    not_hierarchyAnticode_hasHammingDiameter_of_q_eq_two (t := 0) (ε := 1) (k := 2) (n := 3)
      (by decide) (by decide) le_rfl, ?_⟩
  have heq : hierarchyAnticode 2 0 1 2 3 = hierarchyAnticode 2 1 0 2 3 := by
    ext x
    simp only [mem_hierarchyAnticode, zero_add, add_zero]
    constructor
    · rintro ⟨hk, _, hne⟩
      refine ⟨hk, fun i hi ↦ ?_, fun _ h1 h2 ↦ absurd h1 (by omega)⟩
      exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) (x i) (hne i (Nat.zero_le _) hi)
    · rintro ⟨hk, h1, _⟩
      exact ⟨hk, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
        fun i _ hi ↦ (h1 i hi).symm ▸ (by decide : (1 : ZMod 2) ≠ 0)⟩
  rw [heq]
  exact (hierarchyAnticode_hasHammingDiameter (q := 2) (t := 1) (ε := 0) (k := 2) (n := 3)
    (by decide) (by decide) le_rfl (Or.inl rfl)).2

/-- Exact cardinality of `hierarchyAnticode q t ε k n`: for `2 ≤ q`, `t + ε ≤ k`, and `t + ε ≤ n`,
`#(hierarchyAnticode q t ε k n) = (n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t)` (combining
the `(q - 1) ^ ε` middle choices and `(n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t - ε)`
suffix choices). -/
theorem hierarchyAnticode_card {q t ε k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hk : t + ε ≤ k) (hn : t + ε ≤ n) :
    #(hierarchyAnticode q t ε k n) = (n - t - ε).choose (k - t - ε) * (q - 1) ^ (k - t) :=
  card_hierarchyAnticode hq hk hn

end DiameterAndCardinality

/-! ### 3. Step comparison, even/odd hierarchy sequences, and pairwise incomparability -/

section HierarchyComparisons

private lemma hierarchyAnticode_step_mul_eq {q t ε k n : ℕ} [NeZero q]
    (ht : 1 ≤ t) (hε : ε + 1 ≤ k - t) (hn : 2 * k - t - ε ≤ n) (hq : 2 < q) :
    let K := k - t - ε
    let N := n - t - ε
    let C := (N - 1).choose (K - 1) * (q - 1) ^ (k - t)
    0 < K ∧ 0 < C ∧
      K * #(hierarchyAnticode q t ε k n) = N * C ∧
      K * #(hierarchyAnticode q (t - 1) (ε + 2) k n) = K * (q - 1) * C := by
  have htn : t + ε ≤ n := by omega
  have htp_k : (t - 1) + (ε + 2) ≤ k := by omega
  have htp_n : (t - 1) + (ε + 2) ≤ n := by omega
  have hcard1 := card_hierarchyAnticode (q := q) (t := t) (ε := ε) (k := k) (n := n)
    (by omega) (by omega) htn
  have hcard2 := card_hierarchyAnticode (q := q) (t := t - 1) (ε := ε + 2) (k := k) (n := n)
    (by omega) htp_k htp_n
  have hK_pos : 0 < k - t - ε := by omega
  have hchoose_pos : 0 < (n - t - ε - 1).choose (k - t - ε - 1) :=
    Nat.choose_pos (by omega)
  have hpow_pos : 0 < (q - 1) ^ (k - t) := Nat.pow_pos (by omega)
  have hC_pos : 0 < (n - t - ε - 1).choose (k - t - ε - 1) * (q - 1) ^ (k - t) :=
    Nat.mul_pos hchoose_pos hpow_pos
  have habsorb : (k - t - ε) * (n - t - ε).choose (k - t - ε) =
      (n - t - ε) * (n - t - ε - 1).choose (k - t - ε - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - t - ε - 1) (k - t - ε - 1)
    have hN1 : (n - t - ε - 1) + 1 = n - t - ε := by omega
    have hK1 : (k - t - ε - 1) + 1 = k - t - ε := by omega
    rw [hN1, hK1] at h
    linarith
  have hm1 : (k - t - ε) * #(hierarchyAnticode q t ε k n) =
      (n - t - ε) * ((n - t - ε - 1).choose (k - t - ε - 1) * (q - 1) ^ (k - t)) := by
    rw [hcard1, ← mul_assoc, habsorb, mul_assoc]
  have hm2 : (k - t - ε) * #(hierarchyAnticode q (t - 1) (ε + 2) k n) =
      (k - t - ε) * (q - 1) *
        ((n - t - ε - 1).choose (k - t - ε - 1) * (q - 1) ^ (k - t)) := by
    rw [hcard2]
    have hsubN : n - (t - 1) - (ε + 2) = n - t - ε - 1 := by omega
    have hsubK : k - (t - 1) - (ε + 2) = k - t - ε - 1 := by omega
    have hpow : k - (t - 1) = (k - t) + 1 := by omega
    rw [hsubN, hsubK, hpow, pow_succ]
    ring
  exact ⟨hK_pos, hC_pos, hm1, hm2⟩

private lemma hierarchyAnticode_step_lt_iff {q t ε k n : ℕ} [NeZero q]
    (ht : 1 ≤ t) (hε : ε + 1 ≤ k - t) (hn : 2 * k - t - ε ≤ n) (hq : 2 < q) :
    #(hierarchyAnticode q (t - 1) (ε + 2) k n) < #(hierarchyAnticode q t ε k n) ↔
      (q - 2) * (k - t - ε) + k < n := by
  obtain ⟨hK_pos, hC_pos, hm1, hm2⟩ := hierarchyAnticode_step_mul_eq ht hε hn hq
  have h1 : #(hierarchyAnticode q (t - 1) (ε + 2) k n) < #(hierarchyAnticode q t ε k n) ↔
      (k - t - ε) * #(hierarchyAnticode q (t - 1) (ε + 2) k n) <
        (k - t - ε) * #(hierarchyAnticode q t ε k n) :=
    (Nat.mul_lt_mul_left hK_pos).symm
  rw [h1, hm1, hm2, Nat.mul_lt_mul_right hC_pos]
  have hthr : (k - t - ε) * (q - 1) + t + ε = (q - 2) * (k - t - ε) + k := by
    have hq1 : q - 1 = (q - 2) + 1 := by omega
    rw [hq1, mul_add, mul_one, mul_comm (k - t - ε) (q - 2)]
    omega
  omega

/-- One-step size comparison between adjacent hierarchy anticodes: for `1 ≤ t`, `ε + 1 ≤ k - t`,
`2 * k - t - ε ≤ n`, and `2 < q`:
1. both `hierarchyAnticode q t ε k n` and `hierarchyAnticode q (t - 1) (ε + 2) k n` have exact
   Hamming diameter `2 * k - 2 * t - ε`;
2. `#(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n)` holds if and
   only if `((n : ℝ) + (k : ℝ) - 2 * (t : ℝ) - 2 * (ε : ℝ)) / ((k - t - ε : ℕ) : ℝ) < (q : ℝ)`;
3. equivalently, if and only if `n < (q - 2) * (k - t - ε) + k`. -/
theorem hierarchyAnticode_step_gt_iff {q t ε k n : ℕ} [NeZero q]
    (ht : 1 ≤ t) (hε : ε + 1 ≤ k - t) (hn : 2 * k - t - ε ≤ n) (hq : 2 < q) :
    HasHammingDiameter (hierarchyAnticode q t ε k n) (2 * k - 2 * t - ε) ∧
      HasHammingDiameter (hierarchyAnticode q (t - 1) (ε + 2) k n) (2 * k - 2 * t - ε) ∧
      (#(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n) ↔
        ((n : ℝ) + (k : ℝ) - 2 * (t : ℝ) - 2 * (ε : ℝ)) / ((k - t - ε : ℕ) : ℝ) < (q : ℝ)) ∧
      (#(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n) ↔
        n < (q - 2) * (k - t - ε) + k) := by
  have hk_le : t + ε ≤ k := by omega
  have hdiam1 := (hierarchyAnticode_hasHammingDiameter hk_le hn (by omega) (Or.inr hq)).2
  have htp_k : (t - 1) + (ε + 2) ≤ k := by omega
  have htp_n : 2 * k - (t - 1) - (ε + 2) ≤ n := by omega
  have hdiam2_raw := (hierarchyAnticode_hasHammingDiameter (q := q) htp_k htp_n (by omega)
    (Or.inr hq)).2
  have hdiam2 :
      HasHammingDiameter (hierarchyAnticode q (t - 1) (ε + 2) k n) (2 * k - 2 * t - ε) := by
    rwa [show 2 * k - 2 * (t - 1) - (ε + 2) = 2 * k - 2 * t - ε by omega] at hdiam2_raw
  obtain ⟨hK_pos, hC_pos, hm1, hm2⟩ := hierarchyAnticode_step_mul_eq ht hε hn hq
  have hnat_iff :
      #(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n) ↔
        n < (q - 2) * (k - t - ε) + k := by
    have h1 : #(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n) ↔
        (k - t - ε) * #(hierarchyAnticode q t ε k n) <
          (k - t - ε) * #(hierarchyAnticode q (t - 1) (ε + 2) k n) :=
      (Nat.mul_lt_mul_left hK_pos).symm
    rw [h1, hm1, hm2, Nat.mul_lt_mul_right hC_pos]
    have hthr : (k - t - ε) * (q - 1) + t + ε = (q - 2) * (k - t - ε) + k := by
      have hq1 : q - 1 = (q - 2) + 1 := by omega
      rw [hq1, mul_add, mul_one, mul_comm (k - t - ε) (q - 2)]
      omega
    omega
  have hreal_iff :
      #(hierarchyAnticode q t ε k n) < #(hierarchyAnticode q (t - 1) (ε + 2) k n) ↔
        ((n : ℝ) + (k : ℝ) - 2 * (t : ℝ) - 2 * (ε : ℝ)) / ((k - t - ε : ℕ) : ℝ) < (q : ℝ) := by
    rw [hnat_iff]
    have hK_real_pos : (0 : ℝ) < ((k - t - ε : ℕ) : ℝ) := Nat.cast_pos.mpr hK_pos
    have hK_cast : ((k - t - ε : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) - (ε : ℝ) := by
      rw [Nat.cast_sub (by omega : ε ≤ k - t), Nat.cast_sub (by omega : t ≤ k)]
    have hq_cast : ((q - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]
      norm_num
    rw [div_lt_iff₀ hK_real_pos]
    constructor
    · intro hlt
      have hlt_r : (n : ℝ) < ((q - 2 : ℕ) : ℝ) * ((k - t - ε : ℕ) : ℝ) + (k : ℝ) := by
        exact_mod_cast hlt
      rw [hq_cast] at hlt_r
      nlinarith [hK_cast]
    · intro hlt_r
      have hlt' : (n : ℝ) < ((q - 2 : ℕ) : ℝ) * ((k - t - ε : ℕ) : ℝ) + (k : ℝ) := by
        rw [hq_cast]
        nlinarith [hK_cast]
      exact_mod_cast hlt'
  exact ⟨hdiam1, hdiam2, hreal_iff, hnat_iff⟩

/-- Given base parameters `(t₀, ε₀)` with `t₀ + ε₀ ≤ k`, `2 * k - t₀ - ε₀ ≤ n`, and `2 < q`, for
every `j ≤ min t₀ (k - t₀ - ε₀)`, setting `t_j := t₀ - j` and `ε_j := ε₀ + 2 * j`, the `j`-th code
`hierarchyAnticode q t_j ε_j k n` is a constant-weight `k` anticode of exact Hamming diameter
`2 * k - 2 * t₀ - ε₀`. -/
theorem hierarchyAnticode_sequence_props {q t₀ ε₀ k n j : ℕ} [NeZero q]
    (hk : t₀ + ε₀ ≤ k) (hn : 2 * k - t₀ - ε₀ ≤ n) (hq : 2 < q)
    (hj : j ≤ min t₀ (k - t₀ - ε₀)) :
    IsCWAnticode (hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n) (2 * k - 2 * t₀ - ε₀) k ∧
      HasHammingDiameter (hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n)
        (2 * k - 2 * t₀ - ε₀) := by
  have hj_t : j ≤ t₀ := le_trans hj (min_le_left _ _)
  have hj_k : j ≤ k - t₀ - ε₀ := le_trans hj (min_le_right _ _)
  have hkj : (t₀ - j) + (ε₀ + 2 * j) ≤ k := by omega
  have hnj : 2 * k - (t₀ - j) - (ε₀ + 2 * j) ≤ n := by omega
  have hdiam_eq : 2 * k - 2 * (t₀ - j) - (ε₀ + 2 * j) = 2 * k - 2 * t₀ - ε₀ := by omega
  simpa [hdiam_eq] using hierarchyAnticode_hasHammingDiameter hkj hnj (by omega) (Or.inr hq)

/-- For `t₀ + ε₀ ≤ k`, `2 * k - t₀ - ε₀ ≤ n`, and `2 < q`, the image of
`Finset.range (min t₀ (k - t₀ - ε₀) + 1)` under `j ↦ hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n`
consists of exactly `min (t₀ + 1) (k - t₀ - ε₀ + 1)` pairwise distinct anticodes. -/
theorem card_hierarchyAnticode_sequence {q t₀ ε₀ k n : ℕ} [NeZero q]
    (hk : t₀ + ε₀ ≤ k) (hn : 2 * k - t₀ - ε₀ ≤ n) (hq : 2 < q) :
    #((Finset.range (min t₀ (k - t₀ - ε₀) + 1)).image fun j ↦
        hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n) =
      min (t₀ + 1) (k - t₀ - ε₀ + 1) := by
  have hinj : Set.InjOn (fun j ↦ hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n)
      (Finset.range (min t₀ (k - t₀ - ε₀) + 1) : Set ℕ) := by
    suffices hlt : ∀ {i j : ℕ}, i < j → j ≤ min t₀ (k - t₀ - ε₀) →
        hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n ≠
          hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n by
      intro i hi j hj heq
      rw [mem_coe, mem_range] at hi hj
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact absurd heq (hlt h (Nat.lt_succ_iff.mp hj))
      · rfl
      · exact absurd heq.symm (hlt h (Nat.lt_succ_iff.mp hi))
    intro i j hij hj
    have hj_t : j ≤ t₀ := le_trans hj (min_le_left _ _)
    have hj_k : j ≤ k - t₀ - ε₀ := le_trans hj (min_le_right _ _)
    have hkn : k ≤ n := by omega
    have hidx_lt : t₀ - j < t₀ - i := by omega
    let idx : Fin n := ⟨t₀ - j, by omega⟩
    let w : Fin n → ZMod q := fun r ↦
      if r.val < t₀ - j then 1
      else if r.val < t₀ - j + (ε₀ + 2 * j) then 2
      else if r.val < k then 1
      else 0
    have h1z : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero (by omega)
    have h2z : (2 : ZMod q) ≠ 0 := zmod_two_ne_zero hq
    have hw_norm : hammingNorm w = k := by
      rw [hammingNorm_eq_card_support]
      have hsupp : (Finset.univ.filter fun r : Fin n ↦ w r ≠ 0) =
          Finset.univ.filter fun r : Fin n ↦ r.val < k := by
        ext r
        simp only [w, mem_filter, mem_univ, true_and]
        by_cases h1 : r.val < t₀ - j
        · have hrk : r.val < k := by omega
          simp [h1, hrk, h1z]
        · by_cases h2 : r.val < t₀ - j + (ε₀ + 2 * j)
          · have hrk : r.val < k := by omega
            simp [h1, h2, hrk, h2z]
          · by_cases h3 : r.val < k
            · simp [h1, h2, h3, h1z]
            · simp [h1, h2, h3]
      rw [hsupp, card_filter_lt hkn]
    have hw_mem_j : w ∈ hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n := by
      rw [mem_hierarchyAnticode]
      refine ⟨hw_norm, fun r hr ↦ ?_, fun r hr1 hr2 ↦ ?_⟩
      · simp [w, hr]
      · simp [w, show ¬ r.val < t₀ - j by omega, hr2, zmod_two_ne_zero hq]
    have hw_notMem_i : w ∉ hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n := by
      intro hmem
      rw [mem_hierarchyAnticode] at hmem
      have h1 := hmem.2.1 idx hidx_lt
      have h2 : w idx = 2 := by
        simp [w, idx, show t₀ - j < t₀ - j + (ε₀ + 2 * j) by omega]
      exact zmod_one_ne_two hq (h1.symm.trans h2)
    intro heq
    rw [← heq] at hw_mem_j
    exact hw_notMem_i hw_mem_j
  rw [card_image_of_injOn hinj, card_range]
  omega

/-- Pairwise asymptotic incomparability along a hierarchy sequence: for `t₀ + ε₀ ≤ k` and any
`i < j ≤ min t₀ (k - t₀ - ε₀)`:
(a) for every fixed `q > 2`, there exists `N` such that for all `n ≥ N`, the earlier member
`hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n` is strictly larger than
`hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n`;
(b) for every fixed `n ≥ 2 * k - t₀ - ε₀`, there exists `Q` such that for all `q ≥ Q`
(`[NeZero q]`), the later member `hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n` is strictly
larger than `hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n`. -/
theorem hierarchyAnticode_incomparable {t₀ ε₀ k i j : ℕ}
    (hk : t₀ + ε₀ ≤ k) (hij : i < j) (hj : j ≤ min t₀ (k - t₀ - ε₀)) :
    (∀ (q : ℕ) [NeZero q], 2 < q → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      #(hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n) <
        #(hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n)) ∧
    (∀ n : ℕ, 2 * k - t₀ - ε₀ ≤ n → ∃ Q : ℕ, ∀ (q : ℕ) [NeZero q], Q ≤ q →
      #(hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n) <
        #(hierarchyAnticode q (t₀ - j) (ε₀ + 2 * j) k n)) := by
  have hj_t : j ≤ t₀ := le_trans hj (min_le_left _ _)
  have hj_k : j ≤ k - t₀ - ε₀ := le_trans hj (min_le_right _ _)
  constructor
  · intro q _ hq
    refine ⟨max (2 * k - t₀ - ε₀) ((q - 2) * k + k + 1), fun n hn ↦ ?_⟩
    have hn_base : 2 * k - t₀ - ε₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn_thr : (q - 2) * k + k < n := by
      have := le_trans (le_max_right _ _) hn
      omega
    have hchain : ∀ m : ℕ, i < m → m ≤ j →
        #(hierarchyAnticode q (t₀ - m) (ε₀ + 2 * m) k n) <
          #(hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n) := by
      intro m him hmj
      induction m with
      | zero => omega
      | succ m ih =>
        have htm : 1 ≤ t₀ - m := by omega
        have hεm : (ε₀ + 2 * m) + 1 ≤ k - (t₀ - m) := by omega
        have hnm : 2 * k - (t₀ - m) - (ε₀ + 2 * m) ≤ n := by omega
        have hstep := (hierarchyAnticode_step_lt_iff (q := q) (t := t₀ - m)
          (ε := ε₀ + 2 * m) (k := k) (n := n) htm hεm hnm hq).mpr ?_
        · have hm_sub : t₀ - (m + 1) = (t₀ - m) - 1 := by omega
          have hε_add : ε₀ + 2 * (m + 1) = (ε₀ + 2 * m) + 2 := by omega
          rw [hm_sub, hε_add]
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with rfl | him'
          · exact hstep
          · exact hstep.trans (ih him' (by omega))
        · have hkm_le : k - (t₀ - m) - (ε₀ + 2 * m) ≤ k := by omega
          calc (q - 2) * (k - (t₀ - m) - (ε₀ + 2 * m)) + k
              ≤ (q - 2) * k + k := Nat.add_le_add_right (Nat.mul_le_mul_left _ hkm_le) k
            _ < n := hn_thr
    exact hchain j hij le_rfl
  · intro n hn
    refine ⟨n + 3, fun q _ hq ↦ ?_⟩
    have hq2 : 2 < q := by omega
    have hchain : ∀ m : ℕ, i < m → m ≤ j →
        #(hierarchyAnticode q (t₀ - i) (ε₀ + 2 * i) k n) <
          #(hierarchyAnticode q (t₀ - m) (ε₀ + 2 * m) k n) := by
      intro m him hmj
      induction m with
      | zero => omega
      | succ m ih =>
        have htm : 1 ≤ t₀ - m := by omega
        have hεm : (ε₀ + 2 * m) + 1 ≤ k - (t₀ - m) := by omega
        have hnm : 2 * k - (t₀ - m) - (ε₀ + 2 * m) ≤ n := by omega
        have hstep := (hierarchyAnticode_step_gt_iff (q := q) (t := t₀ - m)
          (ε := ε₀ + 2 * m) (k := k) (n := n) htm hεm hnm hq2).2.2.2.mpr ?_
        · have hm_sub : t₀ - (m + 1) = (t₀ - m) - 1 := by omega
          have hε_add : ε₀ + 2 * (m + 1) = (ε₀ + 2 * m) + 2 := by omega
          rw [hm_sub, hε_add]
          rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp him) with rfl | him'
          · exact hstep
          · exact (ih him' (by omega)).trans hstep
        · have hK_pos : 1 ≤ k - (t₀ - m) - (ε₀ + 2 * m) := by omega
          have hq_sub : n + 1 ≤ q - 2 := by omega
          have hmul : n + 1 ≤ (q - 2) * (k - (t₀ - m) - (ε₀ + 2 * m)) := by
            calc n + 1 = (n + 1) * 1 := (Nat.mul_one _).symm
              _ ≤ (q - 2) * (k - (t₀ - m) - (ε₀ + 2 * m)) := Nat.mul_le_mul hq_sub hK_pos
          omega
    exact hchain j hij le_rfl

/-- Even-diameter hierarchy sequence starting at `anticodeA' q t k n = hierarchyAnticode q t 0 k n`:
for `t ≤ k`, every `j ≤ min t (k - t)` yields an `(n, 2 * (k - t), k)_q` anticode
`hierarchyAnticode q (t - j) (2 * j) k n` of exact even Hamming diameter `2 * (k - t)` when
`2 * k - t ≤ n` and `2 < q`, the sequence contains `min (t + 1) (k - t + 1)` distinct anticodes,
and any two distinct indices `i < j ≤ min t (k - t)` are asymptotically incomparable in `n` vs
`q`. -/
theorem even_hierarchyAnticode_sequence_incomparable {t k : ℕ} (htk : t ≤ k) :
    (∀ (q n : ℕ) [NeZero q], hierarchyAnticode q t 0 k n = anticodeA' q t k n) ∧
    (∀ (q n j : ℕ) [NeZero q], 2 * k - t ≤ n → 2 < q → j ≤ min t (k - t) →
      IsCWAnticode (hierarchyAnticode q (t - j) (2 * j) k n) (2 * (k - t)) k ∧
        HasHammingDiameter (hierarchyAnticode q (t - j) (2 * j) k n) (2 * (k - t))) ∧
    (∀ (q n : ℕ) [NeZero q], 2 * k - t ≤ n → 2 < q →
      #((Finset.range (min t (k - t) + 1)).image fun j ↦
          hierarchyAnticode q (t - j) (2 * j) k n) = min (t + 1) (k - t + 1)) ∧
    (∀ {i j : ℕ}, i < j → j ≤ min t (k - t) →
      (∀ (q : ℕ) [NeZero q], 2 < q → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        #(hierarchyAnticode q (t - j) (2 * j) k n) <
          #(hierarchyAnticode q (t - i) (2 * i) k n)) ∧
      (∀ n : ℕ, 2 * k - t ≤ n → ∃ Q : ℕ, ∀ (q : ℕ) [NeZero q], Q ≤ q →
        #(hierarchyAnticode q (t - i) (2 * i) k n) <
          #(hierarchyAnticode q (t - j) (2 * j) k n))) := by
  have hk0 : t + 0 ≤ k := by omega
  have hdiam_eq : 2 * k - 2 * t - 0 = 2 * (k - t) := by omega
  refine ⟨fun q n _ ↦
      (hierarchyAnticode_zero q t k n).trans (anticodeA'_eq_wordTStar q t k n).symm,
    fun q n j _ hn hq hj ↦ ?_,
    fun q n _ hn hq ↦ ?_,
    fun hij hj ↦ ?_⟩
  · simpa [hdiam_eq] using
      hierarchyAnticode_sequence_props (q := q) (t₀ := t) (ε₀ := 0) (k := k) (n := n) (j := j)
        hk0 (by omega) hq (by simpa using hj)
  · simpa using
      card_hierarchyAnticode_sequence (q := q) (t₀ := t) (ε₀ := 0) (k := k) (n := n)
        hk0 (by omega) hq
  · simpa using
      hierarchyAnticode_incomparable (t₀ := t) (ε₀ := 0) (k := k) hk0 hij (by simpa using hj)

/-- Odd-diameter hierarchy sequence starting at `anticodeA q t k n = hierarchyAnticode q t 1 k n`:
for `t + 1 ≤ k`, every `j ≤ min t (k - t - 1)` yields an `(n, 2 * (k - t) - 1, k)_q` anticode
`hierarchyAnticode q (t - j) (1 + 2 * j) k n` of exact odd Hamming diameter `2 * (k - t) - 1` when
`2 * k - t - 1 ≤ n` and `2 < q`, the sequence contains `min (t + 1) (k - t)` distinct anticodes,
and any two distinct indices `i < j ≤ min t (k - t - 1)` are asymptotically incomparable in `n` vs
`q`. -/
theorem odd_hierarchyAnticode_sequence_incomparable {t k : ℕ} (htk : t + 1 ≤ k) :
    (∀ (q n : ℕ) [NeZero q], hierarchyAnticode q t 1 k n = anticodeA q t k n) ∧
    (∀ (q n j : ℕ) [NeZero q], 2 * k - t - 1 ≤ n → 2 < q → j ≤ min t (k - t - 1) →
      IsCWAnticode (hierarchyAnticode q (t - j) (1 + 2 * j) k n) (2 * (k - t) - 1) k ∧
        HasHammingDiameter (hierarchyAnticode q (t - j) (1 + 2 * j) k n) (2 * (k - t) - 1)) ∧
    (∀ (q n : ℕ) [NeZero q], 2 * k - t - 1 ≤ n → 2 < q →
      #((Finset.range (min t (k - t - 1) + 1)).image fun j ↦
          hierarchyAnticode q (t - j) (1 + 2 * j) k n) = min (t + 1) (k - t)) ∧
    (∀ {i j : ℕ}, i < j → j ≤ min t (k - t - 1) →
      (∀ (q : ℕ) [NeZero q], 2 < q → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        #(hierarchyAnticode q (t - j) (1 + 2 * j) k n) <
          #(hierarchyAnticode q (t - i) (1 + 2 * i) k n)) ∧
      (∀ n : ℕ, 2 * k - t - 1 ≤ n → ∃ Q : ℕ, ∀ (q : ℕ) [NeZero q], Q ≤ q →
        #(hierarchyAnticode q (t - i) (1 + 2 * i) k n) <
          #(hierarchyAnticode q (t - j) (1 + 2 * j) k n))) := by
  have hdiam_eq : 2 * k - 2 * t - 1 = 2 * (k - t) - 1 := by omega
  have hlen_eq : k - t - 1 + 1 = k - t := by omega
  refine ⟨fun q n _ ↦ hierarchyAnticode_one q t k n,
    fun q n j _ hn hq hj ↦ ?_,
    fun q n _ hn hq ↦ ?_,
    fun hij hj ↦ hierarchyAnticode_incomparable (t₀ := t) (ε₀ := 1) (k := k) htk hij hj⟩
  · simpa [hdiam_eq] using
      hierarchyAnticode_sequence_props (q := q) (t₀ := t) (ε₀ := 1) (k := k) (n := n) (j := j)
        htk hn hq hj
  · rw [card_hierarchyAnticode_sequence (q := q) (t₀ := t) (ε₀ := 1) (k := k) (n := n) htk hn hq,
      hlen_eq]

end HierarchyComparisons

/-! ### 4. Concrete `[Nontrivial]` witnesses on `Fin 8 → ZMod 3` and `Fin 8 → ZMod 10` -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `Fin 8 → ZMod 3` and `Fin 8 → ZMod 10` (`n = 8, k = 4`):
exercises both directions of `hierarchyAnticode_step_gt_iff` and exact sequence counts for both the
even-diameter hierarchy (`(t, ε) = (1, 0)` vs `(0, 2)`, exact Hamming diameter `6`) and the
odd-diameter hierarchy (`(t, ε) = (1, 1)` vs `(0, 3)`, exact Hamming diameter `5`). -/
theorem hierarchy_witness_fin_eight :
    let A3 := hierarchyAnticode 3 1 0 4 8
    let A3' := hierarchyAnticode 3 0 2 4 8
    let A10 := hierarchyAnticode 10 1 0 4 8
    let A10' := hierarchyAnticode 10 0 2 4 8
    let B3 := hierarchyAnticode 3 1 1 4 8
    let B3' := hierarchyAnticode 3 0 3 4 8
    let B10 := hierarchyAnticode 10 1 1 4 8
    let B10' := hierarchyAnticode 10 0 3 4 8
    Nontrivial (Fin 8 → ZMod 3) ∧ Nontrivial (Fin 8 → ZMod 10) ∧
      HasHammingDiameter A3 6 ∧ HasHammingDiameter A3' 6 ∧
      HasHammingDiameter A10 6 ∧ HasHammingDiameter A10' 6 ∧
      #A3 = 280 ∧ #A3' = 240 ∧ #A3' < #A3 ∧
      ¬ (((8 : ℝ) + 4 - 2 * 1 - 2 * 0) / ((4 - 1 - 0 : ℕ) : ℝ) < (3 : ℝ)) ∧
      ¬ (8 < (3 - 2) * (4 - 1 - 0) + 4) ∧
      #A10 = 25515 ∧ #A10' = 98415 ∧ #A10 < #A10' ∧
      ((8 : ℝ) + 4 - 2 * 1 - 2 * 0) / ((4 - 1 - 0 : ℕ) : ℝ) < (10 : ℝ) ∧
      8 < (10 - 2) * (4 - 1 - 0) + 4 ∧
      HasHammingDiameter B3 5 ∧ HasHammingDiameter B3' 5 ∧
      HasHammingDiameter B10 5 ∧ HasHammingDiameter B10' 5 ∧
      #B3 = 120 ∧ #B3' = 80 ∧ #B3' < #B3 ∧
      #B10 = 10935 ∧ #B10' = 32805 ∧ #B10 < #B10' ∧
      #((Finset.range (min 1 (4 - 1) + 1)).image fun j ↦
        hierarchyAnticode 3 (1 - j) (2 * j) 4 8) = 2 ∧
      #((Finset.range (min 1 (4 - 1 - 1) + 1)).image fun j ↦
        hierarchyAnticode 3 (1 - j) (1 + 2 * j) 4 8) = 2 := by
  dsimp only
  have h3 := hierarchyAnticode_step_gt_iff (q := 3) (t := 1) (ε := 0) (k := 4) (n := 8)
    le_rfl (by decide) (by decide) (by decide)
  have h10 := hierarchyAnticode_step_gt_iff (q := 10) (t := 1) (ε := 0) (k := 4) (n := 8)
    le_rfl (by decide) (by decide) (by decide)
  have hb3 := hierarchyAnticode_step_gt_iff (q := 3) (t := 1) (ε := 1) (k := 4) (n := 8)
    le_rfl (by decide) (by decide) (by decide)
  have hb10 := hierarchyAnticode_step_gt_iff (q := 10) (t := 1) (ε := 1) (k := 4) (n := 8)
    le_rfl (by decide) (by decide) (by decide)
  have hA3 : #(hierarchyAnticode 3 1 0 4 8) = 280 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hA3' : #(hierarchyAnticode 3 0 2 4 8) = 240 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hA10 : #(hierarchyAnticode 10 1 0 4 8) = 25515 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hA10' : #(hierarchyAnticode 10 0 2 4 8) = 98415 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hB3 : #(hierarchyAnticode 3 1 1 4 8) = 120 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hB3' : #(hierarchyAnticode 3 0 3 4 8) = 80 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hB10 : #(hierarchyAnticode 10 1 1 4 8) = 10935 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have hB10' : #(hierarchyAnticode 10 0 3 4 8) = 32805 := by
    rw [hierarchyAnticode_card (by decide) (by decide) (by decide)]; decide
  have heven_seq := (even_hierarchyAnticode_sequence_incomparable (t := 1) (k := 4)
    (by decide)).2.2.1 3 8 (by decide) (by decide)
  have hodd_seq := (odd_hierarchyAnticode_sequence_incomparable (t := 1) (k := 4)
    (by decide)).2.2.1 3 8 (by decide) (by decide)
  have hnt10 : Nontrivial (Fin 8 → ZMod 10) :=
    ⟨⟨0, fun _ ↦ 1, fun h ↦ zmod_one_ne_zero (by decide : 2 ≤ 10) (congrFun h 0).symm⟩⟩
  refine ⟨inferInstance, hnt10, h3.1, h3.2.1, h10.1, h10.2.1, hA3, hA3', by omega, ?_, ?_,
    hA10, hA10', by omega, ?_, ?_, hb3.1, hb3.2.1, hb10.1, hb10.2.1,
    hB3, hB3', by omega, hB10, hB10', by omega,
    by simpa using heven_seq, by simpa using hodd_seq⟩
  · intro hlt
    have := h3.2.2.1.mpr (by simpa using hlt)
    omega
  · intro hlt
    have := h3.2.2.2.mpr hlt
    omega
  · simpa using h10.2.2.1.mp (by omega)
  · exact h10.2.2.2.mp (by omega)

end Witnesses

end Papers.arxiv_2503_15116
