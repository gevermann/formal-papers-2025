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

public import Papers.arxiv_2503_15116.Families

import PaperLib.Combinatorics.SetFamily.Wilson

/-!
# Asymptotic Maximum-Size Constant-Weight Anticodes of Odd and Even Diameter

This module formalizes the odd- and even-diameter constant-weight anticode optimality results in
Section 2 of Xuan Wang, Tuvi Etzion, Denis S. Krotov, and Minjia Shi, *Maximum Size
$t$-Intersecting Families and Anticodes* (`arXiv:2503.15116`,
`main.tex`, lines 481–651), under standard Lean axioms:

1. **Exact parameters and small-`n` diameter collapse for $\mathcal{A}_q(t, k, n)$**:
   `anticodeA_props` proves constant-weight anticode membership, exact Hamming diameter
   `2 * (k - t) - 1`, and cardinality `(n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t)` for
   `2 < q`, `t < k`, and `2 * k - t - 1 ≤ n`; `anticodeA_small_n_props` proves diameter at most
   `2 * (k - t) - 2` when `k ≤ n < 2 * k - t - 1`.
2. **Asymptotic optimality of $\mathcal{A}_q(t, k, n)$**:
   `support_family_of_cwAnticode_odd_isTIntersecting`,
   `card_disagree_inter_le_one_of_cwAnticode_odd`,
   `card_lt_anticodeA_of_exists_inter_ge_add_two`, `card_lt_anticodeA_of_exists_fiber_gt`,
   `anticodeA_maximum_size_of_gt` (`n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) +
   2 * k - t - 2`), `anticodeA_eventually_maximum_size`, and
   `anticodeA_subset_wordTStar_and_card_lt`.
3. **Exact parameters and asymptotic optimality of $\mathcal{A}'_q(t, k, n)$**:
   `anticodeA'_props`, `support_family_of_cwAnticode_even_isTIntersecting`,
   `eq_on_inter_of_cwAnticode_even`, `card_fiber_le_of_exists_inter_eq`,
   `card_lt_anticodeA'_of_exists_inter_ge_succ`, `anticodeA'_maximum_size_of_gt`
   (`n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`), and
   `anticodeA'_eventually_maximum_size`.
4. **Joint `[Nontrivial]` non-vacuity witness**: `asymptotic_anticodes_nonvacuity_witness`.

## Main declarations

- `Papers.arxiv_2503_15116.anticodeA_props`, `Papers.arxiv_2503_15116.anticodeA_small_n_props`,
  `Papers.arxiv_2503_15116.anticodeA_maximum_size_of_gt`,
  `Papers.arxiv_2503_15116.anticodeA_eventually_maximum_size`: odd-diameter anticode parameters
  and asymptotic maximality.
- `Papers.arxiv_2503_15116.card_disagree_inter_le_one_of_cwAnticode_odd`,
  `Papers.arxiv_2503_15116.card_lt_anticodeA_of_exists_inter_ge_add_two`,
  `Papers.arxiv_2503_15116.card_lt_anticodeA_of_exists_fiber_gt`,
  `Papers.arxiv_2503_15116.not_forall_fiber_le_of_cwAnticode_odd`: odd-diameter intersection,
  strict suboptimality bounds, and single-fiber counterexample.
- `Papers.arxiv_2503_15116.anticodeA'_props`,
  `Papers.arxiv_2503_15116.eq_on_inter_of_cwAnticode_even`,
  `Papers.arxiv_2503_15116.card_fiber_le_of_exists_inter_eq`,
  `Papers.arxiv_2503_15116.card_lt_anticodeA'_of_exists_inter_ge_succ`,
  `Papers.arxiv_2503_15116.anticodeA'_maximum_size_of_gt`,
  `Papers.arxiv_2503_15116.anticodeA'_eventually_maximum_size`: even-diameter anticode parameters,
  support-intersection agreement, and asymptotic maximality.
- `Papers.arxiv_2503_15116.asymptotic_anticodes_nonvacuity_witness`: concrete witness.

## Source correspondence

- `main.tex`:
  - `\label{lem:propA}` and remark (lines 489–502): `anticodeA_props`, `anticodeA_small_n_props`.
  - `\label{thm:asymA}`, and explicit bound (lines 504–580):
    `support_family_of_cwAnticode_odd_isTIntersecting`,
    `card_lt_anticodeA_of_exists_inter_ge_add_two`, `card_lt_anticodeA_of_exists_fiber_gt`,
    `anticodeA_maximum_size_of_gt`, `anticodeA_eventually_maximum_size`,
    `anticodeA_subset_wordTStar_and_card_lt`.
  - `\label{lem:propAT}` (lines 582–593): `anticodeA'_props`.
  - `\label{thm:asymAT}`, and explicit bound (lines 598–651):
    `support_family_of_cwAnticode_even_isTIntersecting`, `eq_on_inter_of_cwAnticode_even`,
    `card_fiber_le_of_exists_inter_eq`, `card_lt_anticodeA'_of_exists_inter_ge_succ`,
    `anticodeA'_maximum_size_of_gt`, `anticodeA'_eventually_maximum_size`.

## Formalization Notes

1. Formalization note on the Case 1 proof of `\label{thm:asymA}` (`arXiv:2503.15116`,
   `main.tex`, lines 527–542): when `t ≥ 1` and a neighbor support `v ∈ C` with
   `#(u ∩ v) = t + 1` carries only a single projected pattern on `u ∩ v`, the individual fiber
   `B_u` can exceed `(q - 1) ^ (k - t)` (`not_forall_fiber_le_of_cwAnticode_odd`). In that case
   every `w ∈ C` with `#(u ∩ w) = t + 1` satisfies `#B_w ≤ (q - 1) ^ (k - t - 1)`, yielding
   `#B < #(anticodeA q t k n)` at the same explicit threshold on line 579
   (`card_lt_anticodeA_of_exists_fiber_gt`), so `\label{thm:asymA}` and line 579 hold unchanged.
-/

public section

namespace Papers.arxiv_2503_15116

open Finset Function TauCeti InformationTheory

/-! ### 1. Private arithmetic, binomial, and coordinate-projection helpers -/

section Helpers

private lemma zmod_one_ne_zero {q : ℕ} (hq : 2 ≤ q) : (1 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  simp [ZMod.val_one, ZMod.val_zero] at hv

private lemma zmod_two_ne_zero {q : ℕ} (hq : 2 < q) : (2 : ZMod q) ≠ 0 := by
  have : Fact (1 < q) := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, ZMod.val_natCast_of_lt hq,
    ZMod.val_zero] at hv
  omega

private lemma zmod_one_ne_two {q : ℕ} (hq : 2 < q) : (1 : ZMod q) ≠ 2 := by
  intro h
  exact zmod_one_ne_zero (by omega) ((by ring : (2 : ZMod q) - 1 = 1).symm.trans
    (by rw [← h, sub_self]))

private lemma card_filter_val_Ico {n a b : ℕ} (hb : b ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ a ≤ i.val ∧ i.val < b) = b - a := by
  rw [Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ ⟨⟨m, by have := Finset.mem_Ico.mp hm; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hm⟩, rfl⟩), Nat.card_Ico]

private lemma card_filter_val_lt {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.val < m) = m := by
  have h := card_filter_val_Ico (n := n) (a := 0) (b := m) hm
  simpa using h

private lemma choose_le_choose_add_both (m r d : ℕ) :
    m.choose r ≤ (m + d).choose (r + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (Nat.choose_succ_succ (m + d) (r + d) ▸ Nat.le_add_right _ _)

private lemma choose_le_of_add_sub_le {m r M R : ℕ} (hr : r ≤ R) (hm : m + (R - r) ≤ M) :
    m.choose r ≤ M.choose R := by
  have h1 := choose_le_choose_add_both m r (R - r)
  rw [Nat.add_sub_of_le hr] at h1
  exact h1.trans (Nat.choose_le_choose R hm)

private lemma self_le_choose {k r : ℕ} (hr1 : 1 ≤ r) (hr2 : r + 1 ≤ k) :
    k ≤ k.choose r := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    by_cases h1 : r = 1
    · subst h1; simp
    · by_cases hk : r = k
      · subst hk; rw [← Nat.choose_symm (Nat.le_succ r), show r.succ - r = 1 by omega]; simp
      · rw [show r = (r - 1) + 1 by omega, Nat.choose_succ_succ k (r - 1),
          show (r - 1).succ = r by omega]
        have := ih (r := r - 1) (by omega) (by omega)
        have := ih (r := r) (by omega) (by omega)
        omega

private lemma self_le_choose_middle {k : ℕ} (hk : 2 ≤ k) : k ≤ k.choose (k / 2) :=
  self_le_choose (by omega) (by omega)

private lemma six_le_choose_middle {k : ℕ} (hk : 4 ≤ k) : 6 ≤ k.choose (k / 2) :=
  (by decide : (4 : ℕ).choose 2 = 6) ▸ choose_le_of_add_sub_le (by omega) (by omega)

private lemma add_one_le_pow {b t : ℕ} (hb : 2 ≤ b) : t + 1 ≤ b ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    exact (by omega : t + 1 + 1 ≤ 2 * (t + 1)).trans
      ((Nat.mul_le_mul hb ih).trans_eq (pow_succ' b t).symm)

private lemma sum_Icc_choose_mul_choose_le {r k n : ℕ} (hrk : r + 1 ≤ k) (hkn : k ≤ n) :
    ∑ i ∈ Finset.Icc (r + 1) k, k.choose i * (n - k).choose (k - i) ≤
      (k - r) * k.choose (k / 2) * (n - r - 1).choose (k - r - 1) := by
  calc ∑ i ∈ Finset.Icc (r + 1) k, k.choose i * (n - k).choose (k - i)
      ≤ ∑ _i ∈ Finset.Icc (r + 1) k, k.choose (k / 2) * (n - r - 1).choose (k - r - 1) :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          exact Nat.mul_le_mul (Nat.choose_le_middle i k)
            (choose_le_of_add_sub_le (by omega) (by omega))
    _ = (k - r) * k.choose (k / 2) * (n - r - 1).choose (k - r - 1) := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show k + 1 - (r + 1) = k - r by omega,
          mul_assoc]

private lemma odd_threshold_wilson_lt {q t k n : ℕ} (hq : 2 < q) (htk : t + 2 ≤ k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n) :
    (t + 2) * (k - t) < n ∧ 2 * k - t - 1 ≤ n := by
  refine ⟨?_, by omega⟩
  set s := k - t - 1
  have hs : 1 ≤ s := by omega
  have hk2 : 2 ≤ k := by omega
  have hprod : (t + 1) * s * k ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
    calc (t + 1) * s * k ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (add_one_le_pow (by omega))
            (Nat.le_mul_of_pos_left s hs)) (self_le_choose_middle hk2)
      _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
  have hts : t * s + 2 ≤ (t + 1) * s * k :=
    (show t * s + 2 ≤ (t + 1) * s * 2 by nlinarith).trans (Nat.mul_le_mul_left _ hk2)
  have hlin : (t + 2) * (k - t) = t * s + 2 + (2 * k - t - 2) := by
    rw [show k - t = s + 1 by omega, show 2 * k - t - 2 = t + 2 * s by omega]; ring
  have hassoc : (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + 2 * k - t - 2 =
      (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + (2 * k - t - 2) := by omega
  omega

private lemma even_threshold_wilson_lt {q t k n : ℕ} (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n) :
    (t + 1) * (k - t + 1) < n ∧ 2 * k - t ≤ n := by
  set s := k - t
  have hs : 1 ≤ s := by omega
  have hs_le : s ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
    calc s = 1 * s * 1 := by ring
      _ ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.one_le_pow t (q - 1) (by omega)) (Nat.le_mul_of_pos_left s hs))
          (Nat.choose_pos (Nat.div_le_self k 2))
      _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
  have hassoc : (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + 2 * k - t - 1 =
      (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + (2 * k - t - 1) := by omega
  refine ⟨?_, by omega⟩
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · simp only [zero_add, pow_zero, one_mul, Nat.sub_zero] at hn hs_le hassoc ⊢; omega
  · have hk2 : 2 ≤ k := by omega
    have hprod : (t + 1) * s * 2 ≤ (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by
      calc (t + 1) * s * 2 ≤ (q - 1) ^ t * (s * s) * k.choose (k / 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul (add_one_le_pow (by omega))
              (Nat.le_mul_of_pos_left s hs)) (hk2.trans (self_le_choose_middle hk2))
        _ = (q - 1) ^ t * s ^ 2 * k.choose (k / 2) := by rw [sq]
    have hlin : (t + 1) * (s + 1) ≤ (t + 1) * s * 2 + (2 * k - t - 1) := by
      rw [show 2 * k - t - 1 = t + 2 * s - 1 by omega]; nlinarith
    change (t + 1) * (s + 1) < n; omega

private def suppOf {n q : ℕ} (x : Fin n → ZMod q) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ x i ≠ 0

private lemma mem_suppOf {n q : ℕ} {x : Fin n → ZMod q} {i : Fin n} :
    i ∈ suppOf x ↔ x i ≠ 0 := by simp [suppOf]

private lemma inter_suppOf_eq {n q : ℕ} (x y : Fin n → ZMod q) :
    suppOf x ∩ suppOf y = Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 := by
  ext i; simp [suppOf]

private def restrictTo {ι α : Type*} (S : Finset ι) (x : ι → α) : S → α := fun i ↦ x i.1

private lemma eq_of_hammingDist_le_one_of_ne {ι α : Type*} [Fintype ι] [DecidableEq α]
    {a b : ι → α} (hd : hammingDist a b ≤ 1) {i₀ : ι} (hne : a i₀ ≠ b i₀) {j : ι} (hj : j ≠ i₀) :
    a j = b j := by
  classical
  by_contra hne_j
  have hsub : ({j, i₀} : Finset ι) ⊆ Finset.univ.filter fun k : ι ↦ a k ≠ b k := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_j⟩
    · exact Finset.mem_singleton.mp hk' ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
  have h2 : 2 ≤ hammingDist a b := (Finset.card_pair hj).symm ▸ Finset.card_le_card hsub
  omega

private lemma card_le_q_sub_one_of_eq_off {ι : Type*} {q : ℕ} [NeZero q]
    {P : Finset (ι → ZMod q)} (j₀ : ι) (c : ι → ZMod q) (h0 : ∀ a ∈ P, a j₀ ≠ 0)
    (heq : ∀ a ∈ P, ∀ j ≠ j₀, a j = c j) : #P ≤ q - 1 := by
  classical
  have hinj : Set.InjOn (fun a : ι → ZMod q ↦ a j₀) (P : Set (ι → ZMod q)) :=
    fun x hx y hy hxy ↦ funext fun j ↦
      if hj : j = j₀ then hj ▸ hxy
      else (heq x (Finset.mem_coe.mp hx) j hj).trans (heq y (Finset.mem_coe.mp hy) j hj).symm
  have hsub : P.image (fun a : ι → ZMod q ↦ a j₀) ⊆ Finset.univ.erase 0 := fun v hv ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_erase.mpr ⟨h0 a ha, Finset.mem_univ _⟩
  calc #P = #(P.image fun a : ι → ZMod q ↦ a j₀) := (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(Finset.univ.erase (0 : ZMod q)) := Finset.card_le_card hsub
    _ = q - 1 := by simp [ZMod.card]

private lemma card_anticode_one_nowhereZero_le {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) {P : Finset (ι → ZMod q)} (hP0 : ∀ a ∈ P, ∀ i, a i ≠ 0) (hP1 : IsAnticode P 1) :
    #P ≤ q - 1 := by
  by_cases hle : #P ≤ 1
  · omega
  · obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.mp (show 1 < #P by omega)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    refine card_le_q_sub_one_of_eq_off j₀ a₁ (fun a ha ↦ hP0 a ha j₀) fun a ha j hj ↦ ?_
    by_contra hne_j
    have haj₀ := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a ha a₁ ha₁) hne_j hj.symm
    have haj_2 := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a ha a₂ ha₂) (haj₀ ▸ hj₀) hj
    have ha12 := eq_of_hammingDist_le_one_of_ne (isAnticode_iff.mp hP1 a₁ ha₁ a₂ ha₂) hj₀ hj
    exact hne_j (haj_2.trans ha12.symm)

private lemma card_proj_le_of_card_other_ge_two {ι : Type*} [Fintype ι] {q : ℕ} [NeZero q]
    (hq : 2 < q) {P Q : Finset (ι → ZMod q)} (hP0 : ∀ a ∈ P, ∀ i, a i ≠ 0)
    (hcross : ∀ a ∈ P, ∀ b ∈ Q, hammingDist a b ≤ 1) (hQ2 : 2 ≤ #Q) : #P ≤ q - 1 := by
  classical
  obtain ⟨b₁, hb₁, b₂, hb₂, hne⟩ := Finset.one_lt_card.mp (show 1 < #Q by omega)
  by_cases hd12 : hammingDist b₁ b₂ ≤ 1
  · obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
    refine card_le_q_sub_one_of_eq_off j₀ b₁ (fun a ha ↦ hP0 a ha j₀) fun a ha j hj ↦ ?_
    by_contra hne_j
    have haj₀ := eq_of_hammingDist_le_one_of_ne (hcross a ha b₁ hb₁) hne_j hj.symm
    have haj_2 := eq_of_hammingDist_le_one_of_ne (hcross a ha b₂ hb₂) (haj₀ ▸ hj₀) hj
    exact hne_j (haj_2.trans (eq_of_hammingDist_le_one_of_ne hd12 hj₀ hj).symm)
  · obtain ⟨j₁, hj₁_mem, j₂, hj₂_mem, hj12⟩ :=
      Finset.one_lt_card.mp (show 1 < #(Finset.univ.filter fun j : ι ↦ b₁ j ≠ b₂ j) by
        change 1 < hammingDist b₁ b₂; omega)
    have hne1 : b₁ j₁ ≠ b₂ j₁ := (Finset.mem_filter.mp hj₁_mem).2
    have hne2 : b₁ j₂ ≠ b₂ j₂ := (Finset.mem_filter.mp hj₂_mem).2
    have hsub : P ⊆ {Function.update b₂ j₁ (b₁ j₁), Function.update b₁ j₁ (b₂ j₁)} := fun a ha ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases ha1 : a j₁ = b₁ j₁
      · left; ext j
        by_cases hj : j = j₁
        · subst hj; simpa using ha1
        · simp only [Function.update_of_ne hj]
          exact eq_of_hammingDist_le_one_of_ne (hcross a ha b₂ hb₂) (ha1 ▸ hne1) hj
      · right; ext j
        have hall1 : ∀ l ≠ j₁, a l = b₁ l :=
          fun l hl ↦ eq_of_hammingDist_le_one_of_ne (hcross a ha b₁ hb₁) ha1 hl
        by_cases hj : j = j₁
        · subst hj; simp only [Function.update_self]
          exact eq_of_hammingDist_le_one_of_ne (hcross a ha b₂ hb₂)
            ((hall1 j₂ hj12.symm) ▸ hne2) hj12
        · simp only [Function.update_of_ne hj]; exact hall1 j hj
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two.trans (by omega))

private lemma card_fiber_le_proj_mul {n q k : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} {u S : Finset (Fin n)} (hSu : S ⊆ u) (huk : #u = k) :
    #(B.filter fun x ↦ suppOf x = u) ≤
      #((B.filter fun x ↦ suppOf x = u).image (restrictTo S)) * (q - 1) ^ (k - #S) := by
  let Bu := B.filter fun x ↦ suppOf x = u
  let P := Bu.image (restrictTo S)
  let T : Finset (↥(u \ S) → ZMod q) := Fintype.piFinset fun _ : ↥(u \ S) ↦ Finset.univ.erase 0
  have hinj : Set.InjOn (fun x : Fin n → ZMod q ↦ (restrictTo S x, restrictTo (u \ S) x))
      (Bu : Set (Fin n → ZMod q)) := fun x hx y hy hxy ↦ by
    have hxu : suppOf x = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    have hyu : suppOf y = u := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    ext i
    by_cases hiS : i ∈ S
    · exact congrFun ((Prod.mk.injEq ..).mp hxy).1 ⟨i, hiS⟩
    · by_cases hiu : i ∈ u
      · exact congrFun ((Prod.mk.injEq ..).mp hxy).2 ⟨i, Finset.mem_sdiff.mpr ⟨hiu, hiS⟩⟩
      · exact (Decidable.byContradiction fun h0 ↦ hiu (hxu ▸ mem_suppOf.mpr h0)).trans
          (Decidable.byContradiction fun h0 ↦ hiu (hyu ▸ mem_suppOf.mpr h0)).symm
  have hsub : Bu.image (fun x ↦ (restrictTo S x, restrictTo (u \ S) x)) ⊆ P ×ˢ T := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    have hxu : suppOf x = u := (Finset.mem_filter.mp hx).2
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem (restrictTo S) hx,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_erase.mpr
        ⟨mem_suppOf.mp (hxu.symm ▸ (Finset.mem_sdiff.mp j.2).1), Finset.mem_univ _⟩⟩
  have hTcard : #T = (q - 1) ^ (k - #S) := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.card_sdiff_of_subset hSu, huk]
    simp [ZMod.card]
  calc #Bu = #(Bu.image fun x ↦ (restrictTo S x, restrictTo (u \ S) x)) :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ #(P ×ˢ T) := Finset.card_le_card hsub
    _ = #P * (q - 1) ^ (k - #S) := by rw [Finset.card_product, hTcard]

private lemma card_fiber_le_pow {n q k : ℕ} [NeZero q]
    (B : Finset (Fin n → ZMod q)) {u : Finset (Fin n)} (huk : #u = k) :
    #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ k := by
  have hle := card_fiber_le_proj_mul (B := B) (Finset.empty_subset u) huk
  have hP1 : #((B.filter fun x ↦ suppOf x = u).image (restrictTo (∅ : Finset (Fin n)))) ≤ 1 :=
    (Finset.card_le_univ _).trans (by simp)
  simpa using hle.trans (Nat.mul_le_mul_right ((q - 1) ^ (k - #∅)) hP1)

private lemma hammingDist_restrictTo_inter_eq {n q : ℕ} (x y : Fin n → ZMod q) :
    hammingDist (restrictTo (suppOf x ∩ suppOf y) x) (restrictTo (suppOf x ∩ suppOf y) y) =
      (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i).card := by
  rw [hammingDist]
  refine Finset.card_bij (fun j _ ↦ j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mem_suppOf.mp (Finset.mem_inter.mp j.2).1, mem_suppOf.mp (Finset.mem_inter.mp j.2).2,
      (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun i hi ↦ ?_)
  obtain ⟨_, hx0, hy0, hxy⟩ := Finset.mem_filter.mp hi
  exact ⟨⟨i, Finset.mem_inter.mpr ⟨mem_suppOf.mpr hx0, mem_suppOf.mpr hy0⟩⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩, rfl⟩

private lemma card_family_inter_ge_le {n k m : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) {u₀ : Finset (Fin n)} (hu₀ : #u₀ = k)
    (hm : ∀ v ∈ ℱ, m ≤ #(u₀ ∩ v)) :
    #ℱ ≤ ∑ i ∈ Finset.Icc m k, k.choose i * (n - k).choose (k - i) := by
  have hpart : #ℱ = ∑ i ∈ Finset.Icc m k, #(ℱ.filter fun v ↦ #(u₀ ∩ v) = i) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter]
      exact ⟨fun hv ↦ ⟨#(u₀ ∩ v), ⟨hm v hv,
        (Finset.card_le_card Finset.inter_subset_left).trans_eq hu₀⟩, hv, rfl⟩,
        fun ⟨_, _, hv, _⟩ ↦ hv⟩
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun v h1 h2 ↦
        hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinj : Set.InjOn (fun v : Finset (Fin n) ↦ (u₀ ∩ v, v \ u₀))
      ((ℱ.filter fun v ↦ #(u₀ ∩ v) = i) : Set (Finset (Fin n))) := fun v₁ _ v₂ _ h12 ↦ by
    have hsplit (v : Finset (Fin n)) : v = u₀ ∩ v ∪ v \ u₀ := by
      ext x; by_cases hx : x ∈ u₀ <;> simp [hx]
    rw [hsplit v₁, hsplit v₂, ((Prod.mk.injEq ..).mp h12).1, ((Prod.mk.injEq ..).mp h12).2]
  have hsub : (ℱ.filter fun v ↦ #(u₀ ∩ v) = i).image (fun v ↦ (u₀ ∩ v, v \ u₀)) ⊆
      u₀.powersetCard i ×ˢ (Finset.univ \ u₀).powersetCard (k - i) := fun p hp ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hvℱ, hvi⟩ := Finset.mem_filter.mp hv
    have hadd := Finset.card_sdiff_add_card_inter v u₀
    rw [Finset.inter_comm, hsz hvℱ, hvi] at hadd
    have hsd : #(v \ u₀) = k - i := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left, hvi⟩,
      Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ v) Subset.rfl, hsd⟩⟩
  calc #(ℱ.filter fun v ↦ #(u₀ ∩ v) = i)
      ≤ #(u₀.powersetCard i ×ˢ (Finset.univ \ u₀).powersetCard (k - i)) :=
        (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub
    _ = k.choose i * (n - k).choose (k - i) := by
        rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hu₀,
          Finset.card_sdiff_of_subset (Finset.subset_univ u₀), Finset.card_univ, Fintype.card_fin,
          hu₀]

private lemma card_eq_sum_fibers {n q : ℕ} (B : Finset (Fin n → ZMod q)) :
    #B = ∑ u ∈ B.image suppOf, #(B.filter fun x ↦ suppOf x = u) := by
  rw [← Finset.card_biUnion]
  · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    exact ⟨fun hx ↦ ⟨suppOf x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
  · intro u _ v _ huv
    exact Finset.disjoint_left.mpr fun x h1 h2 ↦
      huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

private lemma case_two_card_lt {q t r k n : ℕ} [NeZero q] (hq : 2 ≤ q) (htk : t ≤ k)
    (hrk : r + 1 ≤ k) (hkn : k ≤ n) (hn : (q - 1) ^ t * (k - r) ^ 2 * k.choose (k / 2) < n - r)
    {B : Finset (Fin n → ZMod q)} (hsz : (B.image suppOf : Set (Finset (Fin n))).Sized k)
    {u₀ : Finset (Fin n)} (hu₀ : u₀ ∈ B.image suppOf)
    (hge : ∀ v ∈ B.image suppOf, r + 1 ≤ #(u₀ ∩ v)) :
    #B < (n - r).choose (k - r) * (q - 1) ^ (k - t) := by
  set s := k - r
  have hs : 1 ≤ s := by omega
  have hC_le : #(B.image suppOf) ≤ s * k.choose (k / 2) * (n - r - 1).choose (s - 1) :=
    (card_family_inter_ge_le hsz (hsz hu₀) hge).trans (sum_Icc_choose_mul_choose_le hrk hkn)
  have hB_le : #B ≤ #(B.image suppOf) * (q - 1) ^ k := by
    rw [card_eq_sum_fibers B]
    exact (Finset.sum_le_sum fun u hu ↦ card_fiber_le_pow B (hsz hu)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  have hpow_split : (q - 1) ^ k = (q - 1) ^ t * (q - 1) ^ (k - t) := by
    rw [← pow_add, show t + (k - t) = k by omega]
  have habsorb : s * (n - r).choose s = (n - r) * (n - r - 1).choose (s - 1) := by
    have h := Nat.add_one_mul_choose_eq (n - r - 1) (s - 1)
    rw [show s - 1 + 1 = s by omega, show n - r - 1 + 1 = n - r by omega] at h
    linarith
  suffices hmul : s * #B < s * ((n - r).choose s * (q - 1) ^ (k - t)) from
    Nat.lt_of_mul_lt_mul_left hmul
  calc s * #B ≤ s * ((s * k.choose (k / 2) * (n - r - 1).choose (s - 1)) * (q - 1) ^ k) :=
        Nat.mul_le_mul_left s (hB_le.trans (Nat.mul_le_mul_right _ hC_le))
    _ = ((q - 1) ^ t * s ^ 2 * k.choose (k / 2)) *
          ((n - r - 1).choose (s - 1) * (q - 1) ^ (k - t)) := by rw [hpow_split]; ring
    _ < (n - r) * ((n - r - 1).choose (s - 1) * (q - 1) ^ (k - t)) :=
        Nat.mul_lt_mul_of_pos_right hn (Nat.mul_pos (Nat.choose_pos (by omega))
          (pow_pos (by omega) _))
    _ = s * ((n - r).choose s * (q - 1) ^ (k - t)) := by rw [← mul_assoc, ← habsorb, mul_assoc]

end Helpers

/-! ### 2. Exact diameter and cardinality of $\mathcal{A}_q(t, k, n)$ -/

section OddAnticodeProps

/-- For `2 < q`, `t < k`, and `2 * k - t - 1 ≤ n`, `anticodeA q t k n` has exact Hamming diameter
`2 * (k - t) - 1`. -/
theorem anticodeA_hasHammingDiameter {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) (hn : 2 * k - t - 1 ≤ n) :
    HasHammingDiameter (anticodeA q t k n) (2 * (k - t) - 1) := by
  have h10 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero (by omega)
  have h20 : (2 : ZMod q) ≠ 0 := zmod_two_ne_zero hq
  have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two hq
  let x : Fin n → ZMod q := fun i ↦ if i.val < k then 1 else 0
  let y : Fin n → ZMod q := fun i ↦
    if i.val < t then 1 else if i.val = t then 2
    else if k ≤ i.val ∧ i.val < 2 * k - t - 1 then 1 else 0
  have hx_wt : hammingNorm x = k := by
    rw [hammingNorm, show (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ i.val < k by ext i; simp [x, h10]]
    exact card_filter_val_lt (by omega)
  have hy_wt : hammingNorm y = k := by
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < t + 1) ∪
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t - 1) := by
      ext i; simp only [y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : i.val < t
      · simp [h1, show i.val < t + 1 by omega, h10]
      · by_cases h2 : i.val = t
        · simp [h2, show ¬ k ≤ t by omega, h20]
        · by_cases h3 : k ≤ i.val ∧ i.val < 2 * k - t - 1 <;>
            simp [h1, h2, h3, show ¬ i.val < t + 1 by omega, h10]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < t + 1)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t - 1) :=
      Finset.disjoint_left.mpr fun i ha hb ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj, card_filter_val_lt (by omega),
      card_filter_val_Ico hn]
    omega
  have hxA : x ∈ anticodeA q t k n := mem_anticodeA.mpr
    ⟨hx_wt, fun i hi ↦ by simp [x, show i.val < k by omega], fun i hi ↦ by simp [x, hi, htk, h10]⟩
  have hyA : y ∈ anticodeA q t k n := mem_anticodeA.mpr
    ⟨hy_wt, fun i hi ↦ by simp [y, hi], fun i hi ↦ by simp [y, hi, h20]⟩
  have hdist : hammingDist x y = 2 * (k - t) - 1 := by
    rw [hammingDist, show (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < 2 * k - t - 1 by
      ext i; simp only [x, y, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.val < t
      · simp [h1, show i.val < k by omega, show ¬ t ≤ i.val by omega]
      · by_cases h2 : i.val = t
        · simp [h2, htk, show t < 2 * k - t - 1 by omega, h12]
        · by_cases hxk : i.val < k
          · simp [h1, h2, hxk, show ¬ k ≤ i.val by omega, show t ≤ i.val by omega,
              show i.val < 2 * k - t - 1 by omega, h10]
          · by_cases h3 : k ≤ i.val ∧ i.val < 2 * k - t - 1
            · simp [h1, h2, hxk, h3, show t ≤ i.val ∧ i.val < 2 * k - t - 1 by omega, h10.symm]
            · simp [h1, h2, hxk, h3, show ¬ (t ≤ i.val ∧ i.val < 2 * k - t - 1) by omega],
      card_filter_val_Ico hn]
    omega
  exact hasHammingDiameter_iff.mpr ⟨isAnticode_anticodeA (by omega) (by omega),
    x, hxA, y, hyA, hdist⟩

/-- Basic properties of the odd-diameter anticode `anticodeA q t k n`: for `2 < q`, `t < k`, and
`2 * k - t - 1 ≤ n`, `anticodeA q t k n` is an `(n, 2 * (k - t) - 1, k)_q` constant-weight
anticode with exact Hamming diameter `2 * (k - t) - 1` and cardinality
`(n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t)`. -/
theorem anticodeA_props {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) (hn : 2 * k - t - 1 ≤ n) :
    IsCWAnticode (anticodeA q t k n) (2 * (k - t) - 1) k ∧
      HasHammingDiameter (anticodeA q t k n) (2 * (k - t) - 1) ∧
      #(anticodeA q t k n) = (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t) :=
  ⟨isCWAnticode_anticodeA (by omega) (by omega), anticodeA_hasHammingDiameter hq htk hn,
    card_anticodeA (by omega) htk (by omega)⟩

/-- Small-length diameter collapse for `anticodeA q t k n`: when `2 < q`, `t < k`, `k ≤ n`, and
`n < 2 * k - t - 1`, `anticodeA q t k n` has cardinality
`(n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t)` and diameter at most `2 * (k - t) - 2`. -/
theorem anticodeA_small_n_props {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) (hkn : k ≤ n) (hn : n < 2 * k - t - 1) :
    #(anticodeA q t k n) = (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t) ∧
      IsAnticode (anticodeA q t k n) (2 * (k - t) - 2) := by
  refine ⟨card_anticodeA (by omega) htk (by omega), isAnticode_iff.mpr fun x hx y hy ↦ ?_⟩
  rw [mem_anticodeA] at hx hy
  have h10 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero (by omega)
  have hdec := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  rw [hx.1, hy.1, ← inter_suppOf_eq] at hdec
  have hunion : #(suppOf x ∪ suppOf y) ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hsum := Finset.card_union_add_card_inter (suppOf x) (suppOf y)
  rw [show #(suppOf x) = k from hx.1, show #(suppOf y) = k from hy.1] at hsum
  have hnu : t ≤ nonzeroAgreeCount x y := by
    rw [nonzeroAgreeCount_def, ← card_filter_val_lt (n := n) (m := t) (by omega)]
    exact Finset.card_le_card fun i hi ↦ by
      have hit := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (hx.2.1 i hit).trans (hy.2.1 i hit).symm, (hx.2.1 i hit).symm ▸ h10⟩
  omega

end OddAnticodeProps

/-! ### 3. Asymptotic optimality of $\mathcal{A}_q(t, k, n)$ -/

section OddAsymptoticOptimality

/-- The family of codeword supports of any `(n, 2 * (k - t) - 1, k)_q` constant-weight anticode
(`t < k`) is `k`-sized and `(t + 1)`-intersecting. -/
theorem support_family_of_cwAnticode_odd_isTIntersecting {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k) (htk : t < k) :
    (((B.image fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Sized k ∧
      (((B.image fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).IsTIntersecting (t + 1) := by
  refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact (mem_weightShell _ _).mp (hB.subset_weightShell hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hlb := PaperLib.InformationTheory.card_commonSupport_ge_of_isAnticode_weightShell
      hB.subset_weightShell hB.isAnticode hx hy
    rw [← inter_suppOf_eq] at hlb
    change t + 1 ≤ #(suppOf x ∩ suppOf y); omega

/-- In any `(n, 2 * (k - t) - 1, k)_q` constant-weight anticode `B` (`t < k`), two codewords whose
supports intersect in exactly `t + 1` coordinates disagree on at most one coordinate of their
common support. -/
theorem card_disagree_inter_le_one_of_cwAnticode_odd {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k) (htk : t < k)
    {x y : Fin n → ZMod q} (hx : x ∈ B) (hy : y ∈ B)
    (hinter : #((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ∩
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0)) = t + 1) :
    #(Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i) ≤ 1 := by
  have hwx := (mem_weightShell _ _).mp (hB.subset_weightShell hx)
  have hwy := (mem_weightShell _ _).mp (hB.subset_weightShell hy)
  have hd1 := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  have hd2 := hammingDist_add_two_mul_nonzeroAgreeCount_add x y
  have hle_d := isAnticode_iff.mp hB.isAnticode x hx y hy
  rw [← inter_suppOf_eq, show #(suppOf x ∩ suppOf y) = t + 1 from hinter, hwx, hwy] at hd1
  rw [hwx, hwy] at hd2
  omega

/-- Case 2 strict inequality for odd diameter: if an `(n, 2 * (k - t) - 1, k)_q` anticode `B` has
some support `u₀` meeting every support of `B` in at least `t + 2` coordinates, and
`n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, then
`#B < #(anticodeA q t k n)`. -/
theorem card_lt_anticodeA_of_exists_inter_ge_add_two {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k)
    (hC₂ : ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      ∀ v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0), t + 2 ≤ #(u₀ ∩ v)) :
    #B < #(anticodeA q t k n) := by
  change ∃ u₀ ∈ B.image suppOf, ∀ v ∈ B.image suppOf, t + 2 ≤ #(u₀ ∩ v) at hC₂
  obtain ⟨u₀, hu₀, hge⟩ := hC₂
  have ⟨hsz, _⟩ := support_family_of_cwAnticode_odd_isTIntersecting hB htk
  change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
  have htk2 : t + 2 ≤ k := by
    have hself := hge u₀ hu₀; rw [Finset.inter_self, hsz hu₀] at hself; exact hself
  have ⟨_, h2kn⟩ := odd_threshold_wilson_lt hq htk2 hn
  have hassoc : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 =
      (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + (2 * k - t - 2) := by omega
  rw [card_anticodeA (by omega) htk (by omega)]
  simpa [show n - (t + 1) = n - t - 1 by omega, show k - (t + 1) = k - t - 1 by omega] using
    case_two_card_lt (r := t + 1) (by omega) htk.le (by omega) (by omega)
      (by rw [show k - (t + 1) = k - t - 1 by omega]; omega) hsz hu₀ hge

private lemma heavy_tail_poly_lt {q t k n : ℕ} (hq : 2 < q) (ht : 1 ≤ t) (htk2 : t + 2 ≤ k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n) :
    (q - 1) ^ (t + 1) * (∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i)) <
      (q - 2) * (n - t - 1).choose (k - t - 1) := by
  set s := k - t - 1
  have hs : 1 ≤ s := by omega
  have hassoc : (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + 2 * k - t - 2 =
      (q - 1) ^ t * s ^ 2 * k.choose (k / 2) + (2 * k - t - 2) := by omega
  have hkn : k ≤ n := by omega
  obtain ⟨dq, rfl⟩ : ∃ dq, q = dq + 3 := ⟨q - 3, by omega⟩
  have hq1 : dq + 3 - 1 = dq + 2 := by omega
  have hq2 : dq + 3 - 2 = dq + 1 := by omega
  rcases eq_or_lt_of_le hs with h1 | hs2
  · have hkt2 : k = t + 2 := by omega
    subst hkt2
    have hs_val : s = 1 := by omega
    simp only [hs_val, one_pow, mul_one, Finset.Icc_self, Finset.sum_singleton, Nat.choose_self,
      Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right, hq1, hq2] at hn hassoc ⊢
    have hmid3 : 3 ≤ (t + 2).choose ((t + 2) / 2) :=
      (by omega : 3 ≤ t + 2).trans (self_le_choose_middle (by omega))
    have hpow1 : 1 ≤ (dq + 2) ^ t := Nat.one_le_pow t (dq + 2) (by omega)
    have hn_lb : 3 * (dq + 2) ^ t + 2 ≤ n - t - 1 := by
      have hp := Nat.mul_le_mul_left ((dq + 2) ^ t) hmid3
      omega
    calc (dq + 2) ^ (t + 1) = (dq + 2) * (dq + 2) ^ t := pow_succ' (dq + 2) t
      _ < (dq + 1) * (3 * (dq + 2) ^ t + 2) := by nlinarith
      _ ≤ (dq + 1) * (n - t - 1) := Nat.mul_le_mul_left (dq + 1) hn_lb
  · simp only [hq1, hq2] at hn hassoc ⊢
    have habsorb1 : s * (n - t - 1).choose s = (n - t - 1) * (n - t - 2).choose (s - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - t - 2) (s - 1)
      rw [show s - 1 + 1 = s by omega, show n - t - 2 + 1 = n - t - 1 by omega] at h; linarith
    have hch_pos : 0 < (n - t - 2).choose (s - 1) := Nat.choose_pos (by omega)
    rcases eq_or_lt_of_le (show 2 ≤ s by omega) with hs_eq2 | hs3
    · have hkt3 : k = t + 3 := by omega
      have hs_val : s = 2 := hs_eq2.symm
      have hsum2 : ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) ≤
          k * (n - t - 2).choose (s - 1) := by
        rw [hkt3, show Finset.Icc (t + 2) (t + 3) = {t + 2, t + 3} by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega,
          Finset.sum_pair (by omega), show t + 3 - (t + 2) = 1 by omega, Nat.choose_one_right,
          Nat.sub_self, Nat.choose_zero_right, Nat.choose_self, mul_one,
          ← Nat.choose_symm (by omega : t + 2 ≤ t + 3), show t + 3 - (t + 2) = 1 by omega,
          Nat.choose_one_right, hs_val, show 2 - 1 = 1 from rfl, Nat.choose_one_right]
        have : n - (t + 3) + 1 ≤ n - t - 2 := by omega
        nlinarith
      have hcoef : s * (dq + 2) ^ (t + 1) * k < (dq + 1) * (n - t - 1) := by
        have h1 : s * (dq + 2) * k ≤ (dq + 1) * s ^ 2 * k.choose (k / 2) := by
          rw [hs_val]
          exact (show 2 * (dq + 2) * k = (2 * (dq + 2)) * k by ring) ▸
            (Nat.mul_le_mul (by omega : 2 * (dq + 2) ≤ (dq + 1) * 2 ^ 2)
              (self_le_choose_middle (by omega)))
        have h2 : s * (dq + 2) ^ (t + 1) * k ≤
            (dq + 1) * ((dq + 2) ^ t * s ^ 2 * k.choose (k / 2)) := by
          rw [pow_succ' (dq + 2) t]
          calc s * ((dq + 2) * (dq + 2) ^ t) * k = (dq + 2) ^ t * (s * (dq + 2) * k) := by ring
            _ ≤ (dq + 2) ^ t * ((dq + 1) * s ^ 2 * k.choose (k / 2)) := Nat.mul_le_mul_left _ h1
            _ = (dq + 1) * ((dq + 2) ^ t * s ^ 2 * k.choose (k / 2)) := by ring
        exact lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      refine Nat.lt_of_mul_lt_mul_left (a := s) ?_
      calc s * ((dq + 2) ^ (t + 1) *
              ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i))
          ≤ s * ((dq + 2) ^ (t + 1) * (k * (n - t - 2).choose (s - 1))) :=
            Nat.mul_le_mul_left s (Nat.mul_le_mul_left _ hsum2)
        _ = (s * (dq + 2) ^ (t + 1) * k) * (n - t - 2).choose (s - 1) := by ring
        _ < ((dq + 1) * (n - t - 1)) * (n - t - 2).choose (s - 1) :=
            Nat.mul_lt_mul_of_pos_right hcoef hch_pos
        _ = s * ((dq + 1) * (n - t - 1).choose s) := by rw [mul_assoc, ← habsorb1]; ring
    · have h6 : 6 ≤ k.choose (k / 2) := six_le_choose_middle (by omega)
      have hpow2 : 2 ≤ (dq + 2) ^ t := (by omega : 2 ≤ t + 1).trans (add_one_le_pow (by omega))
      have hn_lb12 : 12 * s ^ 2 ≤ n - t - 2 := by
        have hp : 2 * s ^ 2 * 6 ≤ (dq + 2) ^ t * s ^ 2 * k.choose (k / 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right (s ^ 2) hpow2) h6
        omega
      have hsplit_sum : ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) =
          k.choose (t + 2) * (n - k).choose (s - 1) +
            ∑ i ∈ Finset.Icc (t + 3) k, k.choose i * (n - k).choose (k - i) := by
        rw [show Finset.Icc (t + 2) k = insert (t + 2) (Finset.Icc (t + 3) k) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), show k - (t + 2) = s - 1 by omega]
      have hfirst : k.choose (t + 2) * (n - k).choose (s - 1) ≤
          k.choose (k / 2) * (n - t - 2).choose (s - 1) :=
        Nat.mul_le_mul (Nat.choose_le_middle (t + 2) k) (Nat.choose_le_choose (s - 1) (by omega))
      have htail_raw : ∑ i ∈ Finset.Icc (t + 3) k, k.choose i * (n - k).choose (k - i) ≤
          (s - 1) * k.choose (k / 2) * (n - t - 3).choose (s - 2) := by
        simpa [show t + 2 + 1 = t + 3 by omega, show k - (t + 2) = s - 1 by omega,
          show n - (t + 2) - 1 = n - t - 3 by omega, show s - 1 - 1 = s - 2 by omega] using
          sum_Icc_choose_mul_choose_le (r := t + 2) (k := k) (n := n) (by omega) hkn
      have habsorb2 : (s - 1) * (n - t - 2).choose (s - 1) =
          (n - t - 2) * (n - t - 3).choose (s - 2) := by
        have h := Nat.add_one_mul_choose_eq (n - t - 3) (s - 2)
        rw [show s - 2 + 1 = s - 1 by omega, show n - t - 3 + 1 = n - t - 2 by omega] at h; linarith
      have htail12 : 12 * ∑ i ∈ Finset.Icc (t + 3) k, k.choose i * (n - k).choose (k - i) ≤
          k.choose (k / 2) * (n - t - 2).choose (s - 1) := by
        refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n - t - 2)
        calc (n - t - 2) * (12 * ∑ i ∈ Finset.Icc (t + 3) k, k.choose i * (n - k).choose (k - i))
            ≤ (n - t - 2) * (12 * ((s - 1) * k.choose (k / 2) * (n - t - 3).choose (s - 2))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 12 htail_raw)
          _ = 12 * (s - 1) * k.choose (k / 2) * ((n - t - 2) * (n - t - 3).choose (s - 2)) := by
              ring
          _ = 12 * (s - 1) ^ 2 * (k.choose (k / 2) * (n - t - 2).choose (s - 1)) := by
              rw [← habsorb2]; ring
          _ ≤ (n - t - 2) * (k.choose (k / 2) * (n - t - 2).choose (s - 1)) :=
              Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 12
                (Nat.pow_le_pow_left (by omega) 2)).trans hn_lb12)
      have hsum12 : 12 * ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) ≤
          13 * k.choose (k / 2) * (n - t - 2).choose (s - 1) := by
        rw [hsplit_sum, mul_add]; have := Nat.mul_le_mul_left 12 hfirst; linarith
      have h13_le : 13 * s * (dq + 2) ≤ 12 * (dq + 1) * s ^ 2 := by
        have hlin : 13 * (dq + 2) ≤ 12 * (dq + 1) * s :=
          (by omega : 13 * (dq + 2) ≤ 12 * (dq + 1) * 3).trans
            (Nat.mul_le_mul_left (12 * (dq + 1)) hs3)
        calc 13 * s * (dq + 2) = s * (13 * (dq + 2)) := by ring
          _ ≤ s * (12 * (dq + 1) * s) := Nat.mul_le_mul_left s hlin
          _ = 12 * (dq + 1) * s ^ 2 := by ring
      have hcoef : 13 * s * (dq + 2) ^ (t + 1) * k.choose (k / 2) <
          12 * (dq + 1) * (n - t - 1) := by
        have hstep : 13 * s * (dq + 2) ^ (t + 1) * k.choose (k / 2) ≤
            12 * (dq + 1) * ((dq + 2) ^ t * s ^ 2 * k.choose (k / 2)) := by
          rw [pow_succ' (dq + 2) t]
          calc 13 * s * ((dq + 2) * (dq + 2) ^ t) * k.choose (k / 2)
              = (13 * s * (dq + 2)) * ((dq + 2) ^ t * k.choose (k / 2)) := by ring
            _ ≤ (12 * (dq + 1) * s ^ 2) * ((dq + 2) ^ t * k.choose (k / 2)) :=
                Nat.mul_le_mul_right _ h13_le
            _ = 12 * (dq + 1) * ((dq + 2) ^ t * s ^ 2 * k.choose (k / 2)) := by ring
        exact lt_of_le_of_lt hstep (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
      refine Nat.lt_of_mul_lt_mul_left (a := 12 * s) ?_
      calc (12 * s) * ((dq + 2) ^ (t + 1) *
              ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i))
          = s * (dq + 2) ^ (t + 1) *
              (12 * ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i)) := by ring
        _ ≤ s * (dq + 2) ^ (t + 1) * (13 * k.choose (k / 2) * (n - t - 2).choose (s - 1)) :=
            Nat.mul_le_mul_left _ hsum12
        _ = (13 * s * (dq + 2) ^ (t + 1) * k.choose (k / 2)) * (n - t - 2).choose (s - 1) := by
            ring
        _ < (12 * (dq + 1) * (n - t - 1)) * (n - t - 2).choose (s - 1) :=
            Nat.mul_lt_mul_of_pos_right hcoef hch_pos
        _ = (12 * s) * ((dq + 1) * (n - t - 1).choose s) := by
            rw [mul_assoc (12 * (dq + 1)), ← habsorb1]; ring

/-- Strict suboptimality when an odd-diameter constant-weight anticode `B` has a heavy support
fiber (`#(B.filter (supp = u₀)) > (q - 1) ^ (k - t)`): above the explicit threshold
`n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, every neighbor support `w`
with `#(u₀ ∩ w) = t + 1` has fiber size at most `(q - 1) ^ (k - t - 1)`, forcing
`#B < #(anticodeA q t k n)`. -/
theorem card_lt_anticodeA_of_exists_fiber_gt {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t) - 1) k)
    (hgt : ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      (q - 1) ^ (k - t) <
        #(B.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = u₀)) :
    #B < #(anticodeA q t k n) := by
  change ∃ u₀ ∈ B.image suppOf, (q - 1) ^ (k - t) < #(B.filter fun x ↦ suppOf x = u₀) at hgt
  obtain ⟨u₀, hu₀, hu₀_gt⟩ := hgt
  have ⟨hsz, hint⟩ := support_family_of_cwAnticode_odd_isTIntersecting hB htk
  change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
  change (B.image suppOf : Set (Finset (Fin n))).IsTIntersecting (t + 1) at hint
  have hu₀k : #u₀ = k := hsz hu₀
  have ht1 : 1 ≤ t := by
    by_contra ht0; obtain rfl : t = 0 := by omega
    exact absurd (card_fiber_le_pow B hu₀k) (not_le_of_gt (by simpa using hu₀_gt))
  have htk2 : t + 2 ≤ k := by
    by_contra hlt2; have hkt1 : k = t + 1 := by omega
    let P := (B.filter fun x ↦ suppOf x = u₀).image (restrictTo u₀)
    have hP0 : ∀ a ∈ P, ∀ i : u₀, a i ≠ 0 := fun a ha i ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact mem_suppOf.mp ((Finset.mem_filter.mp hx).2.symm ▸ i.2)
    have hP1 : IsAnticode P 1 := isAnticode_iff.mpr fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hd1 := isAnticode_iff.mp hB.isAnticode x (Finset.mem_filter.mp hx).1
        y (Finset.mem_filter.mp hy).1
      have hsub : (Finset.univ.filter fun j : u₀ ↦ x j.1 ≠ y j.1).map
          ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ.filter fun i : Fin n ↦ x i ≠ y i :=
        fun i hi ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      calc hammingDist (restrictTo u₀ x) (restrictTo u₀ y)
          = #((Finset.univ.filter fun j : u₀ ↦ x j.1 ≠ y j.1).map
              ⟨Subtype.val, Subtype.val_injective⟩) := (Finset.card_map _).symm
        _ ≤ hammingDist x y := Finset.card_le_card hsub
        _ ≤ 1 := by omega
    have hcard_le : #(B.filter fun x ↦ suppOf x = u₀) ≤ #P * (q - 1) ^ (k - #u₀) :=
      card_fiber_le_proj_mul (B := B) Subset.rfl hu₀k
    have hPle := card_anticode_one_nowhereZero_le (by omega) hP0 hP1
    rw [hu₀k, Nat.sub_self, pow_zero, mul_one] at hcard_le
    rw [hkt1, show t + 1 - t = 1 by omega, pow_one] at hu₀_gt; omega
  have ⟨hwil, _⟩ := odd_threshold_wilson_lt hq htk2 hn
  let C := B.image suppOf
  let N := C.filter fun w ↦ #(u₀ ∩ w) = t + 1
  let M := C.filter fun w ↦ t + 2 ≤ #(u₀ ∩ w)
  have hCM : C = N ∪ M := by
    ext w; simp only [N, M, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hw ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have := hint hu₀ hw
    exact if heq : #(u₀ ∩ w) = t + 1 then Or.inl ⟨hw, heq⟩ else Or.inr ⟨hw, by omega⟩
  have hdisjNM : Disjoint N M := Finset.disjoint_left.mpr fun w hN hM ↦ by
    have := (Finset.mem_filter.mp hN).2; have := (Finset.mem_filter.mp hM).2; omega
  have hN_fib : ∀ w ∈ N, #(B.filter fun x ↦ suppOf x = w) ≤ (q - 1) ^ (k - t - 1) := fun w hw ↦ by
    obtain ⟨hwC, huw⟩ := Finset.mem_filter.mp hw
    let S := u₀ ∩ w
    let Pu := (B.filter fun x ↦ suppOf x = u₀).image (restrictTo S)
    let Pw := (B.filter fun x ↦ suppOf x = w).image (restrictTo S)
    have hPu0 : ∀ a ∈ Pu, ∀ i : S, a i ≠ 0 := fun a ha i ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      exact mem_suppOf.mp ((Finset.mem_filter.mp hx).2.symm ▸ (Finset.mem_inter.mp i.2).1)
    have hcross : ∀ a ∈ Pu, ∀ b ∈ Pw, hammingDist a b ≤ 1 := fun a ha b hb ↦ by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨hxB, hxu⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyB, hyw⟩ := Finset.mem_filter.mp hy
      have hdr : hammingDist (restrictTo S x) (restrictTo S y) =
          (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0 ∧ y i ≠ 0 ∧ x i ≠ y i).card := by
        change hammingDist (restrictTo (u₀ ∩ w) x) (restrictTo (u₀ ∩ w) y) = _
        rw [← hxu, ← hyw]; exact hammingDist_restrictTo_inter_eq x y
      rw [hdr]
      exact card_disagree_inter_le_one_of_cwAnticode_odd hB htk hxB hyB
        (by change #(suppOf x ∩ suppOf y) = t + 1; rw [hxu, hyw, huw])
    have hPu_gt : q - 1 < #Pu := by
      have hfb := card_fiber_le_proj_mul (B := B) (Finset.inter_subset_left : S ⊆ u₀) hu₀k
      rw [show #S = t + 1 from huw, show k - (t + 1) = k - t - 1 by omega] at hfb
      rw [show (q - 1) ^ (k - t) = (q - 1) * (q - 1) ^ (k - t - 1) by
        rw [← pow_succ', show k - t - 1 + 1 = k - t by omega]] at hu₀_gt
      by_contra hle
      have := hfb.trans (Nat.mul_le_mul_right _ (Nat.le_of_not_lt hle)); omega
    have hPw_le1 : #Pw ≤ 1 := by
      by_contra hgt1
      have := card_proj_le_of_card_other_ge_two hq hPu0 hcross (by omega); omega
    have hfbw := card_fiber_le_proj_mul (B := B) (Finset.inter_subset_right : S ⊆ w) (hsz hwC)
    rw [show #S = t + 1 from huw, show k - (t + 1) = k - t - 1 by omega] at hfbw
    exact hfbw.trans (by simpa using Nat.mul_le_mul_right ((q - 1) ^ (k - t - 1)) hPw_le1)
  have hN_card : #N ≤ (n - t - 1).choose (k - t - 1) := by
    refine (Finset.card_le_card (Finset.filter_subset _ C)).trans ?_
    simpa [Fintype.card_fin, show n - (t + 1) = n - t - 1 by omega,
      show k - (t + 1) = k - t - 1 by omega] using
      Finset.card_le_choose_sub_of_sized_isTIntersecting (t := t + 1) (k := k) (by omega)
        (by simpa [Fintype.card_fin, show t + 1 + 1 = t + 2 by omega,
          show k - (t + 1) + 1 = k - t by omega] using hwil.le) hsz hint
  have hM_card : #M ≤ ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) :=
    card_family_inter_ge_le (fun v hv ↦ hsz (Finset.filter_subset _ C hv)) hu₀k
      (fun v hv ↦ (Finset.mem_filter.mp hv).2)
  have hsumN : ∑ w ∈ N, #(B.filter fun x ↦ suppOf x = w) ≤
      (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t - 1) :=
    (Finset.sum_le_sum hN_fib).trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hN_card)
  have hsumM : ∑ w ∈ M, #(B.filter fun x ↦ suppOf x = w) ≤
      (q - 1) ^ k * ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) := by
    calc ∑ w ∈ M, #(B.filter fun x ↦ suppOf x = w) ≤ #M * (q - 1) ^ k :=
          (Finset.sum_le_sum fun w hw ↦ card_fiber_le_pow B (hsz (Finset.filter_subset _ C hw)))
            |>.trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      _ ≤ (q - 1) ^ k * ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i) := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hM_card
  have hpow_k : (q - 1) ^ k = (q - 1) ^ (t + 1) * (q - 1) ^ (k - t - 1) := by
    rw [← pow_add, show t + 1 + (k - t - 1) = k by omega]
  have hpow_kt : (q - 1) ^ (k - t) = (1 + (q - 2)) * (q - 1) ^ (k - t - 1) := by
    rw [show 1 + (q - 2) = q - 1 by omega, ← pow_succ', show k - t - 1 + 1 = k - t by omega]
  rw [card_eq_sum_fibers B, show B.image suppOf = C from rfl, hCM, Finset.sum_union hdisjNM,
    card_anticodeA (by omega) htk (by omega), hpow_kt]
  calc (∑ w ∈ N, #(B.filter fun x ↦ suppOf x = w)) + ∑ w ∈ M, #(B.filter fun x ↦ suppOf x = w)
      ≤ (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t - 1) +
          ((q - 1) ^ (t + 1) * ∑ i ∈ Finset.Icc (t + 2) k, k.choose i * (n - k).choose (k - i)) *
            (q - 1) ^ (k - t - 1) :=
        (Nat.add_le_add hsumN hsumM).trans_eq (by rw [hpow_k]; ring)
    _ < (n - t - 1).choose (k - t - 1) * (q - 1) ^ (k - t - 1) +
          ((q - 2) * (n - t - 1).choose (k - t - 1)) * (q - 1) ^ (k - t - 1) :=
        Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (heavy_tail_poly_lt hq ht1 htk2 hn)
          (pow_pos (by omega) _)) _
    _ = (n - t - 1).choose (k - t - 1) * ((1 + (q - 2)) * (q - 1) ^ (k - t - 1)) := by ring

private def oddCounterWord : Fin 7 → Fin 5 → ZMod 3
  | 0 => ![1, 2, 1, 0, 0]
  | 1 => ![1, 2, 2, 0, 0]
  | 2 => ![2, 2, 1, 0, 0]
  | 3 => ![2, 2, 2, 0, 0]
  | 4 => ![1, 1, 1, 0, 0]
  | 5 => ![1, 1, 2, 0, 0]
  | 6 => ![1, 2, 0, 1, 0]

/-- Concrete counterexample on `Fin 5 → ZMod 3` (`q = 3, t = 1, k = 3, n = 5`) showing that in an
`(n, 2 * (k - t) - 1, k)_q` constant-weight anticode with `C₂ = ∅`, an individual support fiber can
have size `6 > 4 = (q - 1) ^ (k - t)`. -/
theorem not_forall_fiber_le_of_cwAnticode_odd :
    ∃ B : Finset (Fin 5 → ZMod 3),
      IsCWAnticode B (2 * (3 - 1) - 1) 3 ∧
      (∀ u ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0),
        ∃ v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0),
          #(u ∩ v) = 1 + 1) ∧
      ∃ u ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0),
        (3 - 1) ^ (3 - 1) <
          #(B.filter fun x ↦ (Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0) = u) := by
  let B : Finset (Fin 5 → ZMod 3) := Finset.univ.image oddCounterWord
  have hinj : Function.Injective oddCounterWord := by decide
  have hwt : ∀ a : Fin 7, hammingNorm (oddCounterWord a) = 3 := fun a ↦ by
    rw [hammingNorm]; revert a; decide
  have hd : ∀ a b : Fin 7, hammingDist (oddCounterWord a) (oddCounterWord b) ≤ 3 := fun a b ↦ by
    rw [hammingDist]; revert a b; decide
  have hsup_eq : B.image (fun x ↦ Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0) =
      {({0, 1, 2} : Finset (Fin 5)), ({0, 1, 3} : Finset (Fin 5))} := by
    rw [Finset.image_image]; decide
  have hfib_eq : B.filter (fun x ↦ (Finset.univ.filter fun i : Fin 5 ↦ x i ≠ 0) = {0, 1, 2}) =
      (Finset.univ.erase (6 : Fin 7)).image oddCounterWord := by
    ext x; simp only [B, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_erase]
    constructor
    · rintro ⟨⟨a, rfl⟩, hsup⟩
      exact ⟨a, ⟨fun ha6 ↦ by subst ha6; revert hsup; decide, trivial⟩, rfl⟩
    · rintro ⟨a, ⟨ha6, -⟩, rfl⟩
      exact ⟨⟨a, rfl⟩, by revert a ha6; decide⟩
  refine ⟨B, isCWAnticode_iff.mpr ⟨fun x hx ↦ ?_, isAnticode_iff.mpr fun x hx y hy ↦ ?_⟩,
    by rw [hsup_eq]; decide, ⟨({0, 1, 2} : Finset (Fin 5)), by rw [hsup_eq]; decide, ?_⟩⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx; exact (mem_weightShell _ _).mpr (hwt a)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy; exact hd a b
  · rw [hfib_eq, Finset.card_image_of_injective _ hinj]; decide

/-- Explicit-threshold optimality of `anticodeA q t k n`: for `2 < q`, `t < k`, and
`n > (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2`, `anticodeA q t k n` has
maximum size among all `(n, 2 * (k - t) - 1, k)_q` constant-weight anticodes. -/
theorem anticodeA_maximum_size_of_gt {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 < n) :
    IsMaxSizeCWAnticode (anticodeA q t k n) (2 * (k - t) - 1) k := by
  have ht1n : t + 1 ≤ n := by omega
  refine isMaxSizeCWAnticode_iff.mpr ⟨isCWAnticode_anticodeA (by omega) ht1n, fun B hB ↦ ?_⟩
  by_cases hgt : ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      (q - 1) ^ (k - t) <
        #(B.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = u₀)
  · exact (card_lt_anticodeA_of_exists_fiber_gt hq htk hn hB hgt).le
  · push Not at hgt
    change ∀ u ∈ B.image suppOf, #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ (k - t) at hgt
    have ⟨hsz, hint⟩ := support_family_of_cwAnticode_odd_isTIntersecting hB htk
    change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
    change (B.image suppOf : Set (Finset (Fin n))).IsTIntersecting (t + 1) at hint
    have hC_card : #(B.image suppOf) ≤ (n - t - 1).choose (k - t - 1) := by
      rcases eq_or_lt_of_le (show t + 1 ≤ k from htk) with hkt1 | htk2
      · rw [← hkt1, show t + 1 - t - 1 = 0 by omega, Nat.choose_zero_right]
        refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
        have huv := hint hu hv
        exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          ((hkt1 ▸ hsz hu) ▸ huv)).symm.trans
          (Finset.eq_of_subset_of_card_le Finset.inter_subset_right ((hkt1 ▸ hsz hv) ▸ huv))
      · have ⟨hwil, _⟩ := odd_threshold_wilson_lt hq htk2 hn
        simpa [Fintype.card_fin, show n - (t + 1) = n - t - 1 by omega,
          show k - (t + 1) = k - t - 1 by omega] using
          Finset.card_le_choose_sub_of_sized_isTIntersecting (t := t + 1) (k := k) (by omega)
            (by simpa [Fintype.card_fin, show t + 1 + 1 = t + 2 by omega,
              show k - (t + 1) + 1 = k - t by omega] using hwil.le) hsz hint
    rw [card_eq_sum_fibers B, card_anticodeA (by omega) htk ht1n]
    exact (Finset.sum_le_sum hgt).trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hC_card)

/-- Asymptotic optimality of `anticodeA q t k n`: for every `2 < q` and `t < k`, there exists `N`
such that for all `n ≥ N`, `anticodeA q t k n` has maximum size among all
`(n, 2 * (k - t) - 1, k)_q` constant-weight anticodes. -/
theorem anticodeA_eventually_maximum_size {q t k : ℕ} [NeZero q] (hq : 2 < q) (htk : t < k) :
    ∃ N : ℕ, ∀ n ≥ N, IsMaxSizeCWAnticode (anticodeA q t k n) (2 * (k - t) - 1) k :=
  ⟨(q - 1) ^ t * (k - t - 1) ^ 2 * k.choose (k / 2) + 2 * k - t - 2 + 1,
    fun _ hn ↦ anticodeA_maximum_size_of_gt hq htk (by omega)⟩

/-- Although `anticodeA q t k n` is `(t, k)_q`-intersecting (a subset of `wordTStar q t k n`), for
`2 ≤ q`, `t < k`, and `k < n` it is strictly smaller than `wordTStar q t k n`. -/
theorem anticodeA_subset_wordTStar_and_card_lt {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htk : t < k) (hkn : k < n) :
    anticodeA q t k n ⊆ wordTStar q t k n ∧ #(anticodeA q t k n) < #(wordTStar q t k n) := by
  refine ⟨fun x hx ↦ mem_wordTStar.mpr ⟨(mem_anticodeA.mp hx).1, (mem_anticodeA.mp hx).2.1⟩, ?_⟩
  rw [card_anticodeA hq htk (by omega), card_wordTStar hq htk.le (by omega)]
  refine Nat.mul_lt_mul_of_pos_right ?_ (pow_pos (by omega) _)
  have hstep := Nat.choose_succ_succ (n - t - 1) (k - t - 1)
  rw [show (n - t - 1).succ = n - t by omega, show (k - t - 1).succ = k - t by omega] at hstep
  have hpos : 0 < (n - t - 1).choose (k - t) := Nat.choose_pos (by omega)
  omega

end OddAsymptoticOptimality

/-! ### 4. Exact diameter and asymptotic optimality of $\mathcal{A}'_q(t, k, n)$ -/

section EvenAsymptoticOptimality

/-- For `2 ≤ q`, `t ≤ k`, and `2 * k - t ≤ n`, `anticodeA' q t k n` has exact Hamming diameter
`2 * (k - t)`. -/
theorem anticodeA'_hasHammingDiameter {q t k n : ℕ} [NeZero q]
    (hq : 2 ≤ q) (htk : t ≤ k) (hn : 2 * k - t ≤ n) :
    HasHammingDiameter (anticodeA' q t k n) (2 * (k - t)) := by
  have h10 : (1 : ZMod q) ≠ 0 := zmod_one_ne_zero hq
  let x : Fin n → ZMod q := fun i ↦ if i.val < k then 1 else 0
  let y : Fin n → ZMod q := fun i ↦
    if i.val < t then 1 else if k ≤ i.val ∧ i.val < 2 * k - t then 1 else 0
  have hx_wt : hammingNorm x = k := by
    rw [hammingNorm, show (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) =
      Finset.univ.filter fun i : Fin n ↦ i.val < k by ext i; simp [x, h10]]
    exact card_filter_val_lt (by omega)
  have hy_wt : hammingNorm y = k := by
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) =
        (Finset.univ.filter fun i : Fin n ↦ i.val < t) ∪
          (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t) := by
      ext i; simp only [y, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h1 : i.val < t
      · simp [h1, h10]
      · by_cases h2 : k ≤ i.val ∧ i.val < 2 * k - t <;> simp [h1, h2, h10]
    have hdisj : Disjoint (Finset.univ.filter fun i : Fin n ↦ i.val < t)
        (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val ∧ i.val < 2 * k - t) :=
      Finset.disjoint_left.mpr fun i ha hb ↦ by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega
    rw [hfilt, Finset.card_union_of_disjoint hdisj, card_filter_val_lt (by omega),
      card_filter_val_Ico hn]; omega
  have hxA : x ∈ anticodeA' q t k n :=
    mem_anticodeA'.mpr ⟨hx_wt, fun i hi ↦ by simp [x, show i.val < k by omega]⟩
  have hyA : y ∈ anticodeA' q t k n :=
    mem_anticodeA'.mpr ⟨hy_wt, fun i hi ↦ by simp [y, hi]⟩
  have hdist : hammingDist x y = 2 * (k - t) := by
    rw [hammingDist, show (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ t ≤ i.val ∧ i.val < 2 * k - t by
      ext i; simp only [x, y, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.val < t
      · simp [h1, show i.val < k by omega, show ¬ t ≤ i.val by omega]
      · by_cases hxk : i.val < k
        · simp [h1, hxk, show ¬ k ≤ i.val by omega, show t ≤ i.val by omega,
            show i.val < 2 * k - t by omega, h10]
        · by_cases h3 : k ≤ i.val ∧ i.val < 2 * k - t
          · simp [h1, hxk, h3, show t ≤ i.val ∧ i.val < 2 * k - t by omega, h10.symm]
          · simp [h1, hxk, h3, show ¬ (t ≤ i.val ∧ i.val < 2 * k - t) by omega],
      card_filter_val_Ico hn]
    omega
  exact hasHammingDiameter_iff.mpr ⟨isAnticode_anticodeA' hq (by omega), x, hxA, y, hyA, hdist⟩

/-- Basic properties of the even-diameter anticode `anticodeA' q t k n`: for `2 < q`, `t < k`, and
`2 * k - t ≤ n`, `anticodeA' q t k n` is an `(n, 2 * (k - t), k)_q` constant-weight anticode with
exact Hamming diameter `2 * (k - t)` and cardinality `(n - t).choose (k - t) * (q - 1) ^ (k - t)`.
-/
theorem anticodeA'_props {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k) (hn : 2 * k - t ≤ n) :
    IsCWAnticode (anticodeA' q t k n) (2 * (k - t)) k ∧
      HasHammingDiameter (anticodeA' q t k n) (2 * (k - t)) ∧
      #(anticodeA' q t k n) = (n - t).choose (k - t) * (q - 1) ^ (k - t) :=
  ⟨isCWAnticode_anticodeA' (by omega) (by omega),
    anticodeA'_hasHammingDiameter (by omega) htk.le hn,
    card_anticodeA' (by omega) htk.le (by omega)⟩

/-- The family of codeword supports of any `(n, 2 * (k - t), k)_q` constant-weight anticode
(`t ≤ k`) is `k`-sized and `t`-intersecting. -/
theorem support_family_of_cwAnticode_even_isTIntersecting {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t)) k) (htk : t ≤ k) :
    (((B.image fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Sized k ∧
      (((B.image fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).IsTIntersecting t := by
  refine ⟨fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact (mem_weightShell _ _).mp (hB.subset_weightShell hx)
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hlb := PaperLib.InformationTheory.card_commonSupport_ge_of_isAnticode_weightShell
      hB.subset_weightShell hB.isAnticode hx hy
    rw [← inter_suppOf_eq] at hlb
    change t ≤ #(suppOf x ∩ suppOf y); omega

/-- In any `(n, 2 * (k - t), k)_q` constant-weight anticode `B` (`t ≤ k`), two codewords whose
supports intersect in exactly `t` coordinates agree identically on their common support. -/
theorem eq_on_inter_of_cwAnticode_even {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t)) k) (htk : t ≤ k)
    {x y : Fin n → ZMod q} (hx : x ∈ B) (hy : y ∈ B)
    (hinter : #((Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ∩
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0)) = t) :
    ∀ i ∈ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) ∩
      (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0), x i = y i := by
  have hwx := (mem_weightShell _ _).mp (hB.subset_weightShell hx)
  have hwy := (mem_weightShell _ _).mp (hB.subset_weightShell hy)
  have hd := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  have hle_d := isAnticode_iff.mp hB.isAnticode x hx y hy
  rw [← inter_suppOf_eq, show #(suppOf x ∩ suppOf y) = t from hinter, hwx, hwy] at hd
  have hnu_ge : t ≤ nonzeroAgreeCount x y := by omega
  have hsub : (Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0) ⊆ suppOf x ∩ suppOf y :=
    fun i hi ↦ by
      obtain ⟨_, hxy, hx0⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_inter.mpr ⟨mem_suppOf.mpr hx0, mem_suppOf.mpr (hxy ▸ hx0)⟩
  have heq : (Finset.univ.filter fun i : Fin n ↦ x i = y i ∧ x i ≠ 0) = suppOf x ∩ suppOf y :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [show #(suppOf x ∩ suppOf y) = t from hinter, ← nonzeroAgreeCount_def]; exact hnu_ge)
  intro i hi
  exact (Finset.mem_filter.mp (heq.symm ▸ hi)).2.1

/-- In any `(n, 2 * (k - t), k)_q` constant-weight anticode `B` (`t ≤ k`), if `u, v` are codeword
supports of `B` with `#(u ∩ v) = t`, then the fiber of `B` over `u` has size at most
`(q - 1) ^ (k - t)`. -/
theorem card_fiber_le_of_exists_inter_eq {q t k n : ℕ} [NeZero q]
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t)) k) (htk : t ≤ k)
    {u v : Finset (Fin n)}
    (hu : u ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0))
    (hv : v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0))
    (huv : #(u ∩ v) = t) :
    #(B.filter fun x ↦ (Finset.univ.filter fun i : Fin n ↦ x i ≠ 0) = u) ≤
      (q - 1) ^ (k - t) := by
  change u ∈ B.image suppOf at hu
  change v ∈ B.image suppOf at hv
  change #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ (k - t)
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hv
  let S := suppOf x₀ ∩ suppOf y₀
  have hP1 : #((B.filter fun x ↦ suppOf x = suppOf x₀).image (restrictTo S)) ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hx₁B, hx₁u⟩ := Finset.mem_filter.mp hx₁
    obtain ⟨hx₂B, hx₂u⟩ := Finset.mem_filter.mp hx₂
    ext j
    have hj1 : j.1 ∈ suppOf x₁ ∩ suppOf y₀ := hx₁u.symm ▸ j.2
    have hj2 : j.1 ∈ suppOf x₂ ∩ suppOf y₀ := hx₂u.symm ▸ j.2
    have hi1 : #((Finset.univ.filter fun i ↦ x₁ i ≠ 0) ∩
        (Finset.univ.filter fun i ↦ y₀ i ≠ 0)) = t := by
      change #(suppOf x₁ ∩ suppOf y₀) = t; rw [hx₁u, huv]
    have hi2 : #((Finset.univ.filter fun i ↦ x₂ i ≠ 0) ∩
        (Finset.univ.filter fun i ↦ y₀ i ≠ 0)) = t := by
      change #(suppOf x₂ ∩ suppOf y₀) = t; rw [hx₂u, huv]
    exact (eq_on_inter_of_cwAnticode_even hB htk hx₁B hy₀ hi1 j.1 hj1).trans
      (eq_on_inter_of_cwAnticode_even hB htk hx₂B hy₀ hi2 j.1 hj2).symm
  have hfb := card_fiber_le_proj_mul (B := B) (Finset.inter_subset_left : S ⊆ suppOf x₀)
    ((mem_weightShell _ _).mp (hB.subset_weightShell hx₀))
  rw [show #S = t from huv] at hfb
  exact hfb.trans (by simpa using Nat.mul_le_mul_right ((q - 1) ^ (k - t)) hP1)

/-- Case 2 strict inequality for even diameter: if an `(n, 2 * (k - t), k)_q` anticode `B` has
some support `u₀` meeting every support of `B` in at least `t + 1` coordinates, and
`n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`, then
`#B < #(anticodeA' q t k n)`. -/
theorem card_lt_anticodeA'_of_exists_inter_ge_succ {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n)
    {B : Finset (Fin n → ZMod q)} (hB : IsCWAnticode B (2 * (k - t)) k)
    (hC₂ : ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      ∀ v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0), t + 1 ≤ #(u₀ ∩ v)) :
    #B < #(anticodeA' q t k n) := by
  change ∃ u₀ ∈ B.image suppOf, ∀ v ∈ B.image suppOf, t + 1 ≤ #(u₀ ∩ v) at hC₂
  obtain ⟨u₀, hu₀, hge⟩ := hC₂
  have ⟨hsz, _⟩ := support_family_of_cwAnticode_even_isTIntersecting hB htk.le
  change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
  have ⟨_, h2kn⟩ := even_threshold_wilson_lt hq htk hn
  have hassoc : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 =
      (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + (2 * k - t - 1) := by omega
  rw [card_anticodeA' (by omega) htk.le (by omega)]
  exact case_two_card_lt (r := t) (by omega) htk.le htk (by omega) (by omega) hsz hu₀ hge

/-- Explicit-threshold optimality of `anticodeA' q t k n`: for `2 < q`, `t < k`, and
`n > (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1`, `anticodeA' q t k n` has
maximum size among all `(n, 2 * (k - t), k)_q` constant-weight anticodes. -/
theorem anticodeA'_maximum_size_of_gt {q t k n : ℕ} [NeZero q]
    (hq : 2 < q) (htk : t < k)
    (hn : (q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 < n) :
    IsMaxSizeCWAnticode (anticodeA' q t k n) (2 * (k - t)) k := by
  have ⟨hwil, h2kn⟩ := even_threshold_wilson_lt hq htk hn
  refine isMaxSizeCWAnticode_iff.mpr ⟨isCWAnticode_anticodeA' (by omega) (by omega), fun B hB ↦ ?_⟩
  by_cases hC₂ : ∃ u₀ ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0),
      ∀ v ∈ B.image (fun x ↦ Finset.univ.filter fun i : Fin n ↦ x i ≠ 0), t + 1 ≤ #(u₀ ∩ v)
  · exact (card_lt_anticodeA'_of_exists_inter_ge_succ hq htk hn hB hC₂).le
  · push Not at hC₂
    have ⟨hsz, hint⟩ := support_family_of_cwAnticode_even_isTIntersecting hB htk.le
    change (B.image suppOf : Set (Finset (Fin n))).Sized k at hsz
    change (B.image suppOf : Set (Finset (Fin n))).IsTIntersecting t at hint
    have hfib : ∀ u ∈ B.image suppOf, #(B.filter fun x ↦ suppOf x = u) ≤ (q - 1) ^ (k - t) :=
      fun u hu ↦ by
        obtain ⟨v, hv, hlt⟩ := hC₂ u hu
        have hge : t ≤ #(u ∩ v) := hint hu hv
        exact card_fiber_le_of_exists_inter_eq hB htk.le hu hv (by omega)
    have hC_card : #(B.image suppOf) ≤ (n - t).choose (k - t) := by
      simpa [Fintype.card_fin] using
        Finset.card_le_choose_sub_of_sized_isTIntersecting htk.le
          (by simpa [Fintype.card_fin] using hwil.le) hsz hint
    rw [card_eq_sum_fibers B, card_anticodeA' (by omega) htk.le (by omega)]
    exact (Finset.sum_le_sum hfib).trans
      (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hC_card)

/-- Asymptotic optimality of `anticodeA' q t k n`: for every `2 < q` and `t < k`, there exists `N`
such that for all `n ≥ N`, `anticodeA' q t k n` has maximum size among all
`(n, 2 * (k - t), k)_q` constant-weight anticodes. -/
theorem anticodeA'_eventually_maximum_size {q t k : ℕ} [NeZero q] (hq : 2 < q) (htk : t < k) :
    ∃ N : ℕ, ∀ n ≥ N, IsMaxSizeCWAnticode (anticodeA' q t k n) (2 * (k - t)) k :=
  ⟨(q - 1) ^ t * (k - t) ^ 2 * k.choose (k / 2) + 2 * k - t - 1 + 1,
    fun _ hn ↦ anticodeA'_maximum_size_of_gt hq htk (by omega)⟩

end EvenAsymptoticOptimality

/-! ### 5. Joint `[Nontrivial]` non-vacuity witness -/

section Witnesses

/-- Concrete `[Nontrivial]` witness certifying `anticodeA_props`, `anticodeA_maximum_size_of_gt`,
`anticodeA_small_n_props`, `anticodeA'_props`, and `anticodeA'_maximum_size_of_gt` over `ZMod 3`.
-/
theorem asymptotic_anticodes_nonvacuity_witness :
    Nontrivial (Fin 5 → ZMod 3) ∧
      HasHammingDiameter (anticodeA 3 0 2 5) 3 ∧
      IsMaxSizeCWAnticode (anticodeA 3 0 2 5) 3 2 ∧
      #(anticodeA 3 0 2 5) = 16 ∧
      IsAnticode (anticodeA 3 0 3 4) 4 ∧
      HasHammingDiameter (anticodeA' 3 1 2 7) 2 ∧
      IsMaxSizeCWAnticode (anticodeA' 3 1 2 7) 2 2 ∧
      #(anticodeA' 3 1 2 7) = 12 := by
  have hA := anticodeA_props (q := 3) (t := 0) (k := 2) (n := 5) (by decide) (by decide) (by decide)
  have hA_max := anticodeA_maximum_size_of_gt (q := 3) (t := 0) (k := 2) (n := 5)
    (by decide) (by decide) (by decide)
  have hA_small := anticodeA_small_n_props (q := 3) (t := 0) (k := 3) (n := 4)
    (by decide) (by decide) (by decide) (by decide)
  have hA' := anticodeA'_props (q := 3) (t := 1) (k := 2) (n := 7)
    (by decide) (by decide) (by decide)
  have hA'_max := anticodeA'_maximum_size_of_gt (q := 3) (t := 1) (k := 2) (n := 7)
    (by decide) (by decide) (by decide)
  exact ⟨inferInstance, hA.2.1, hA_max, by rw [hA.2.2]; decide, hA_small.2,
    hA'.2.1, hA'_max, by rw [hA'.2.2]; decide⟩

end Witnesses

end Papers.arxiv_2503_15116
