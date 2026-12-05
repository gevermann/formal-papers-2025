module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Soltanifar, "Descriptions of Cantor
   Sets: A Set-Theoretic Survey and Open Problems", arXiv:2506.13103,
   https://arxiv.org/abs/2506.13103, DOI: https://doi.org/10.69882/adba.chf.2026071. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_13103.QAryExpansion
public import Papers.arxiv_2506_13103.Representations

import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Hierarchy Between Base-$q$ and Iterated Function System Cantor Sets

This module formalizes the $q$-ary vs. IFS portion of Section 2.6 (`\label{2.6.HRPD}`, Equation
`\label{eq:hierarchy}`) of Mohsen Soltanifar, *Descriptions of Cantor Sets: A Set-Theoretic Survey
and Open Problems* (`arXiv:2506.13103`), under standard Lean axioms:

$$\text{IFS} \;\supsetneq\; q\text{--ary}.$$

## Main declarations

- `IsQAryCantorSet.toIFS`: every $q$-ary Cantor set is an affine IFS attractor.
- `unequalRatioIFS`: the two-map affine IFS $T_0(x) = \frac{1}{3} x$ and
  $T_1(x) = \frac{1}{5} x + \frac{4}{5}$ on `[0, 1]`.
- `exists_isIFSCantorSet_not_isQAryCantorSet`: strictness $\text{IFS} \supsetneq q\text{--ary}$
  witnessed by the attractor of `unequalRatioIFS`.

## Source correspondence

- `preprintarticle.tex`:
  - Section 2.6: `IsQAryCantorSet.toIFS`,
    `unequalRatioIFS`, `exists_isIFSCantorSet_not_isQAryCantorSet`.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric

/-! ### 1. Inclusion: `q`-ary → IFS -/

section QAryToIFS

/-- Every $q$-ary Cantor set is an affine IFS attractor (`Section 2.6`). -/
theorem IsQAryCantorSet.toIFS {Γ : Set ℝ} (hΓ : IsQAryCantorSet Γ) : IsIFSCantorSet Γ := by
  rw [isQAryCantorSet_def] at hΓ
  rcases hΓ with ⟨q, A, hq, hA_sub, hA_card, rfl⟩
  rw [isIFSCantorSet_def]
  exact ⟨qAryIFS q hq A hA_sub hA_card, (qAryIFS_attractor_eq_qArySet q hq A hA_sub hA_card).symm⟩

end QAryToIFS

/-! ### 2. Strictness: IFS ⊋ `q`-ary -/

section IFSStrictQAry

/-- Two-map affine IFS with unequal contraction ratios $T_0(x) = \frac{1}{3} x$ and
$T_1(x) = \frac{1}{5} x + \frac{4}{5}$ witnessing $\text{IFS} \supsetneq q\text{--ary}$. -/
noncomputable def unequalRatioIFS : AffineIFS where
  numMaps := 2
  two_le_numMaps := le_rfl
  maps i :=
    if i = 0 then
      { ratio := 1 / 3
        shift := 0
        ratio_nonneg := by norm_num
        ratio_lt_one := by norm_num
        shift_nonneg := le_rfl
        ratio_add_shift_le_one := by norm_num }
    else
      { ratio := 1 / 5
        shift := 4 / 5
        ratio_nonneg := by norm_num
        ratio_lt_one := by norm_num
        shift_nonneg := by norm_num
        ratio_add_shift_le_one := by norm_num }
  separated i j hij := by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num

private lemma unequalRatioIFS_numMaps : unequalRatioIFS.numMaps = 2 := rfl

private noncomputable def idx0 : Fin unequalRatioIFS.numMaps :=
  ⟨0, by rw [unequalRatioIFS_numMaps]; decide⟩

private noncomputable def idx1 : Fin unequalRatioIFS.numMaps :=
  ⟨1, by rw [unequalRatioIFS_numMaps]; decide⟩

private lemma unequalRatioIFS_apply_zero (x : ℝ) :
    (unequalRatioIFS.maps idx0).apply x = (1 / 3 : ℝ) * x := by
  simp [unequalRatioIFS, idx0, AffineContraction.apply_eq]

private lemma unequalRatioIFS_apply_one (x : ℝ) :
    (unequalRatioIFS.maps idx1).apply x = (1 / 5 : ℝ) * x + 4 / 5 := by
  simp [unequalRatioIFS, idx1, AffineContraction.apply_eq]

private lemma fin_unequalRatio_cases (i : Fin unequalRatioIFS.numMaps) :
    i = idx0 ∨ i = idx1 := by
  have hi : i.1 < 2 := unequalRatioIFS_numMaps ▸ i.2
  rcases Nat.eq_zero_or_pos i.1 with h0 | h1
  · left
    exact Fin.ext h0
  · right
    exact Fin.ext (by change i.1 = 1; omega)

private lemma unequalRatioIFS_mem_attractor_iff {x : ℝ} :
    x ∈ unequalRatioIFS.attractor ↔
      (∃ y ∈ unequalRatioIFS.attractor, (1 / 3 : ℝ) * y = x) ∨
      (∃ y ∈ unequalRatioIFS.attractor, (1 / 5 : ℝ) * y + 4 / 5 = x) := by
  conv_lhs => rw [← unequalRatioIFS.attractor_invariant, AffineIFS.hutchinson_def]
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨i, y, hy, rfl⟩
    rcases fin_unequalRatio_cases i with rfl | rfl
    · left
      exact ⟨y, hy, (unequalRatioIFS_apply_zero y).symm⟩
    · right
      exact ⟨y, hy, (unequalRatioIFS_apply_one y).symm⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨idx0, y, hy, unequalRatioIFS_apply_zero y⟩
    · exact ⟨idx1, y, hy, unequalRatioIFS_apply_one y⟩

private lemma unequalRatioIFS_attractor_subset_Icc :
    unequalRatioIFS.attractor ⊆ Icc (0 : ℝ) 1 := by
  rw [AffineIFS.attractor_def]
  exact iInter_subset _ 0

private lemma unequalRatioIFS_zero_mem : (0 : ℝ) ∈ unequalRatioIFS.attractor := by
  rw [AffineIFS.attractor_def, mem_iInter]
  intro n
  induction n with
  | zero => exact left_mem_Icc.mpr zero_le_one
  | succ n ih =>
    rw [AffineIFS.stageSet_succ, AffineIFS.hutchinson_def, mem_iUnion]
    refine ⟨idx0, 0, ih, ?_⟩
    rw [unequalRatioIFS_apply_zero]
    norm_num

private lemma unequalRatioIFS_one_mem : (1 : ℝ) ∈ unequalRatioIFS.attractor := by
  rw [AffineIFS.attractor_def, mem_iInter]
  intro n
  induction n with
  | zero => exact right_mem_Icc.mpr zero_le_one
  | succ n ih =>
    rw [AffineIFS.stageSet_succ, AffineIFS.hutchinson_def, mem_iUnion]
    refine ⟨idx1, 1, ih, ?_⟩
    rw [unequalRatioIFS_apply_one]
    norm_num

private lemma unequalRatioIFS_near_zero_aux :
    ∀ (m : ℕ) {x : ℝ}, x ∈ unequalRatioIFS.attractor → 0 < x →
      (∀ j < m, ¬ ((4 / 5 : ℝ) * (1 / 3 : ℝ) ^ j ≤ x ∧ x ≤ (1 / 3 : ℝ) ^ j)) →
      x ≤ (1 / 3 : ℝ) ^ m
  | 0, x, hx, _, _ => by
    simpa using (unequalRatioIFS_attractor_subset_Icc hx).2
  | m + 1, x, hx, hx0, hno => by
    have hprev : x ≤ (1 / 3 : ℝ) ^ m :=
      unequalRatioIFS_near_zero_aux m hx hx0 fun j hj ↦ hno j (Nat.lt_succ_of_lt hj)
    have hlt_m : x < (4 / 5 : ℝ) * (1 / 3 : ℝ) ^ m := by
      by_contra! hge
      exact hno m (Nat.lt_succ_self m) ⟨hge, hprev⟩
    have hpow_le : (1 / 3 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases unequalRatioIFS_mem_attractor_iff.mp hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hy0 : 0 < y := by linarith
      have hnoy : ∀ j < m, ¬ ((4 / 5 : ℝ) * (1 / 3 : ℝ) ^ j ≤ y ∧ y ≤ (1 / 3 : ℝ) ^ j) := by
        intro j hj ⟨h1, h2⟩
        refine hno (j + 1) (Nat.succ_lt_succ hj) ⟨?_, ?_⟩
        · rw [pow_succ']
          linarith
        · rw [pow_succ']
          linarith
      have hyle := unequalRatioIFS_near_zero_aux m hy hy0 hnoy
      rw [pow_succ']
      linarith
    · have hy0 : 0 ≤ y := (unequalRatioIFS_attractor_subset_Icc hy).1
      linarith

private lemma unequalRatioIFS_near_zero {x : ℝ} (hx : x ∈ unequalRatioIFS.attractor) (hx0 : 0 < x) :
    ∃ m : ℕ, (4 / 5 : ℝ) * (1 / 3 : ℝ) ^ m ≤ x ∧ x ≤ (1 / 3 : ℝ) ^ m := by
  by_contra! hno
  have hall : ∀ m : ℕ, x ≤ (1 / 3 : ℝ) ^ m :=
    fun m ↦ unequalRatioIFS_near_zero_aux m hx hx0 fun j _ ⟨h1, h2⟩ ↦ not_le_of_gt (hno j h1) h2
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (1 / 3 : ℝ) < 1)
  linarith [hall m]

private lemma unequalRatioIFS_near_one_aux :
    ∀ (r : ℕ) {x : ℝ}, x ∈ unequalRatioIFS.attractor → x < 1 →
      (∀ j < r, ¬ ((2 / 3 : ℝ) * (1 / 5 : ℝ) ^ j ≤ 1 - x ∧ 1 - x ≤ (1 / 5 : ℝ) ^ j)) →
      1 - x ≤ (1 / 5 : ℝ) ^ r
  | 0, x, hx, _, _ => by
    have hx0 : 0 ≤ x := (unequalRatioIFS_attractor_subset_Icc hx).1
    simp only [pow_zero]
    linarith
  | r + 1, x, hx, hx1, hno => by
    have hprev : 1 - x ≤ (1 / 5 : ℝ) ^ r :=
      unequalRatioIFS_near_one_aux r hx hx1 fun j hj ↦ hno j (Nat.lt_succ_of_lt hj)
    have hlt_r : 1 - x < (2 / 3 : ℝ) * (1 / 5 : ℝ) ^ r := by
      by_contra! hge
      exact hno r (Nat.lt_succ_self r) ⟨hge, hprev⟩
    have hpow_le : (1 / 5 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rcases unequalRatioIFS_mem_attractor_iff.mp hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hy1 : y ≤ 1 := (unequalRatioIFS_attractor_subset_Icc hy).2
      linarith
    · have hy1 : y < 1 := by linarith
      have hnoy : ∀ j < r,
          ¬ ((2 / 3 : ℝ) * (1 / 5 : ℝ) ^ j ≤ 1 - y ∧ 1 - y ≤ (1 / 5 : ℝ) ^ j) := by
        intro j hj ⟨h1, h2⟩
        refine hno (j + 1) (Nat.succ_lt_succ hj) ⟨?_, ?_⟩
        · rw [pow_succ']
          linarith
        · rw [pow_succ']
          linarith
      have hyle := unequalRatioIFS_near_one_aux r hy hy1 hnoy
      rw [pow_succ']
      linarith

private lemma unequalRatioIFS_near_one {x : ℝ} (hx : x ∈ unequalRatioIFS.attractor) (hx1 : x < 1) :
    ∃ r : ℕ, (2 / 3 : ℝ) * (1 / 5 : ℝ) ^ r ≤ 1 - x ∧ 1 - x ≤ (1 / 5 : ℝ) ^ r := by
  by_contra! hno
  have hall : ∀ r : ℕ, 1 - x ≤ (1 / 5 : ℝ) ^ r :=
    fun r ↦ unequalRatioIFS_near_one_aux r hx hx1 fun j _ ⟨h1, h2⟩ ↦ not_le_of_gt (hno j h1) h2
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx1) (by norm_num : (1 / 5 : ℝ) < 1)
  linarith [hall r]

private lemma finite_qAry_tail_sum {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    ∑ n ∈ Finset.range k, ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1) = 1 - (1 / (q : ℝ)) ^ k := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one,
      pow_succ', one_div_pow, one_div_pow]
    field_simp [hqpos.ne']
    ring

private lemma bernoulli_real_pow {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.cast_succ]
    have hxpow : 0 ≤ (n : ℝ) * x ^ 2 := by positivity
    nlinarith

private lemma dyadic_exponent_lock {a b c d : ℕ} (ha : 2 ≤ a)
    (hc_pos : 0 < c) (hd_cb : d < c * b) (hd_ca : d < c * a)
    (hd2 : d ^ 2 < c ^ 2 * a) (hd_2c : d < 2 * c)
    (heq : ∀ t : ℕ, ∃ m : ℕ, a ^ m ≤ b ^ (2 ^ t) ∧ c * b ^ (2 ^ t) ≤ d * a ^ m) :
    ∃ m₁ : ℕ, 1 ≤ m₁ ∧ b = a ^ m₁ := by
  obtain ⟨m₁, hm₁_le, hm₁_ge⟩ := heq 0
  simp only [pow_zero, pow_one] at hm₁_le hm₁_ge
  have hm₁_pos : 1 ≤ m₁ := by
    by_contra! hm0
    interval_cases m₁
    simp only [pow_zero, mul_one] at hm₁_ge
    omega
  have hpow2 : ∀ t : ℕ, a ^ (2 ^ t * m₁) ≤ b ^ (2 ^ t) ∧
      c * b ^ (2 ^ t) ≤ d * a ^ (2 ^ t * m₁) := by
    intro t
    induction t with
    | zero => simpa using ⟨hm₁_le, hm₁_ge⟩
    | succ t ih =>
      obtain ⟨m, hm_le, hm_ge⟩ := heq (t + 1)
      have hsq_le : a ^ (2 ^ (t + 1) * m₁) ≤ b ^ (2 ^ (t + 1)) := by
        calc
          a ^ (2 ^ (t + 1) * m₁)
            = a ^ ((2 ^ t * m₁) * 2) := by
              congr 1
              rw [Nat.pow_succ]
              ring
          _ = (a ^ (2 ^ t * m₁)) ^ 2 := pow_mul a (2 ^ t * m₁) 2
          _ ≤ (b ^ (2 ^ t)) ^ 2 := Nat.pow_le_pow_left ih.1 2
          _ = b ^ (2 ^ t * 2) := (pow_mul b (2 ^ t) 2).symm
          _ = b ^ (2 ^ (t + 1)) := by rw [Nat.pow_succ]
      have hsq_ge : c ^ 2 * b ^ (2 ^ (t + 1)) ≤ d ^ 2 * a ^ (2 ^ (t + 1) * m₁) := by
        calc
          c ^ 2 * b ^ (2 ^ (t + 1))
            = c ^ 2 * b ^ (2 ^ t * 2) := rfl
          _ = (c * b ^ (2 ^ t)) ^ 2 := by rw [mul_pow, pow_mul]
          _ ≤ (d * a ^ (2 ^ t * m₁)) ^ 2 := Nat.pow_le_pow_left ih.2 2
          _ = d ^ 2 * a ^ ((2 ^ t * m₁) * 2) := by rw [mul_pow, ← pow_mul]
          _ = d ^ 2 * a ^ (2 ^ (t + 1) * m₁) := by
              congr 2
              rw [Nat.pow_succ]
              ring
      have hmeq : m = 2 ^ (t + 1) * m₁ := by
        by_contra! hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hstep : a * a ^ m ≤ a ^ (2 ^ (t + 1) * m₁) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) hlt
          have hapos : 0 < a ^ m := Nat.pow_pos (by omega)
          have hchain : (c * a) * a ^ m ≤ d * a ^ m := by
            calc
              (c * a) * a ^ m = c * (a * a ^ m) := by ring
              _ ≤ c * a ^ (2 ^ (t + 1) * m₁) := Nat.mul_le_mul_left c hstep
              _ ≤ c * b ^ (2 ^ (t + 1)) := Nat.mul_le_mul_left c hsq_le
              _ ≤ d * a ^ m := hm_ge
          have hlt_chain : d * a ^ m < (c * a) * a ^ m :=
            Nat.mul_lt_mul_of_pos_right hd_ca hapos
          omega
        · have hstep : a * a ^ (2 ^ (t + 1) * m₁) ≤ a ^ m := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) hgt
          have hapos : 0 < a ^ (2 ^ (t + 1) * m₁) := Nat.pow_pos (by omega)
          have hchain : (c ^ 2 * a) * a ^ (2 ^ (t + 1) * m₁) ≤ d ^ 2 * a ^ (2 ^ (t + 1) * m₁) := by
            calc
              (c ^ 2 * a) * a ^ (2 ^ (t + 1) * m₁)
                = c ^ 2 * (a * a ^ (2 ^ (t + 1) * m₁)) := by ring
              _ ≤ c ^ 2 * a ^ m := Nat.mul_le_mul_left (c ^ 2) hstep
              _ ≤ c ^ 2 * b ^ (2 ^ (t + 1)) := Nat.mul_le_mul_left (c ^ 2) hm_le
              _ ≤ d ^ 2 * a ^ (2 ^ (t + 1) * m₁) := hsq_ge
          have hlt_chain : d ^ 2 * a ^ (2 ^ (t + 1) * m₁) <
              (c ^ 2 * a) * a ^ (2 ^ (t + 1) * m₁) :=
            Nat.mul_lt_mul_of_pos_right hd2 hapos
          omega
      rw [← hmeq]
      exact ⟨hm_le, hm_ge⟩
  refine ⟨m₁, hm₁_pos, ?_⟩
  by_contra! hne
  have ha_real_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hlt : a ^ m₁ < b := lt_of_le_of_ne hm₁_le (Ne.symm hne)
  have hge1 : (a ^ m₁ : ℝ) + 1 ≤ (b : ℝ) := by
    have : a ^ m₁ + 1 ≤ b := Nat.succ_le_of_lt hlt
    exact_mod_cast this
  have hapos : (0 : ℝ) < (a ^ m₁ : ℝ) := by positivity
  let t := a ^ m₁
  have hbern : (1 + 1 / (a ^ m₁ : ℝ)) ^ (2 ^ t) * (a ^ (2 ^ t * m₁) : ℝ) ≤
      (b ^ (2 ^ t) : ℝ) := by
    have hdiv : (1 + 1 / (a ^ m₁ : ℝ)) * (a ^ m₁ : ℝ) ≤ (b : ℝ) := by
      field_simp [hapos.ne']
      linarith
    have hpow := pow_le_pow_left₀ (by positivity) hdiv (2 ^ t)
    rw [mul_pow, ← pow_mul, mul_comm m₁ (2 ^ t)] at hpow
    exact_mod_cast hpow
  have hlin : 1 + ((2 ^ t : ℕ) : ℝ) * (1 / (a ^ m₁ : ℝ)) ≤ (1 + 1 / (a ^ m₁ : ℝ)) ^ (2 ^ t) :=
    bernoulli_real_pow (by positivity) (2 ^ t)
  have ht_gt : (a ^ m₁ : ℝ) < ((2 ^ t : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self : t < 2 ^ t)
  have htwo : (2 : ℝ) < 1 + ((2 ^ t : ℕ) : ℝ) * (1 / (a ^ m₁ : ℝ)) := by
    rw [mul_one_div]
    have h1 : 1 < ((2 ^ t : ℕ) : ℝ) / (a ^ m₁ : ℝ) := (one_lt_div hapos).mpr ht_gt
    linarith
  have hapow_pos : (0 : ℝ) < (a ^ (2 ^ t * m₁) : ℝ) := by positivity
  have hbig : 2 * (a ^ (2 ^ t * m₁) : ℝ) < (b ^ (2 ^ t) : ℝ) := by
    nlinarith
  have hub : (c : ℝ) * (b ^ (2 ^ t) : ℝ) ≤ (d : ℝ) * (a ^ (2 ^ t * m₁) : ℝ) := by
    exact_mod_cast (hpow2 t).2
  have hc_real_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hd_lt : (d : ℝ) < 2 * (c : ℝ) := by exact_mod_cast hd_2c
  nlinarith

/-- Strictness $\text{IFS} \supsetneq q\text{--ary}$ (`Section 2.6`):
the attractor of `unequalRatioIFS` is an IFS Cantor set that admits no $q$-ary expansion. -/
theorem exists_isIFSCantorSet_not_isQAryCantorSet :
    ∃ Γ : Set ℝ, IsIFSCantorSet Γ ∧ ¬ IsQAryCantorSet Γ := by
  refine ⟨unequalRatioIFS.attractor, ⟨unequalRatioIFS, rfl⟩, ?_⟩
  rw [isQAryCantorSet_def]
  rintro ⟨q, A, hq, hA_sub, _, hΓ⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have h0A : 0 ∈ A := by
    have h0 := unequalRatioIFS_zero_mem
    rw [hΓ, qArySet_def] at h0
    rcases h0 with ⟨_, a, haA, hsum⟩
    have hq1_pos : (0 : ℝ) < (q : ℝ) ^ (0 + 1) := by positivity
    have hterm0 : (a 0 : ℝ) / (q : ℝ) ^ (0 + 1) ≤ 0 := by
      simpa [hsum.tsum_eq] using
        Summable.le_tsum hsum.summable 0 (fun n _ ↦ by positivity)
    have ha0_real : (a 0 : ℝ) ≤ 0 := by
      by_contra! hpos
      have : 0 < (a 0 : ℝ) / (q : ℝ) ^ (0 + 1) := div_pos hpos hq1_pos
      linarith
    have ha0 : a 0 = 0 := by
      have : (a 0 : ℕ) = 0 := by exact_mod_cast le_antisymm ha0_real (Nat.cast_nonneg _)
      exact this
    simpa [ha0] using haA 0
  have hqm1A : q - 1 ∈ A := by
    have h1 := unequalRatioIFS_one_mem
    rw [hΓ, qArySet_def] at h1
    rcases h1 with ⟨_, a, haA, hsum⟩
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder hq (fun n ↦ hA_sub (a n) (haA n))
    rw [hsum.tsum_eq] at hcyl
    have h1cyl := hcyl 1
    simp only [qAryCylinder_def, Finset.range_one, Finset.sum_singleton, zero_add, pow_one,
      mem_Icc] at h1cyl
    have hle : (q : ℝ) ≤ (a 0 : ℝ) + 1 := by
      rw [← add_div, one_le_div hqpos] at h1cyl
      exact h1cyl.2
    have ha0_lt : a 0 < q := hA_sub (a 0) (haA 0)
    have ha0_eq : a 0 = q - 1 := by
      have : q ≤ a 0 + 1 := by exact_mod_cast hle
      omega
    simpa [ha0_eq] using haA 0
  have hpow_mem : ∀ k : ℕ, 1 ≤ k →
      (1 / (q : ℝ)) ^ k ∈ unequalRatioIFS.attractor ∧
      1 - (1 / (q : ℝ)) ^ k ∈ unequalRatioIFS.attractor := by
    intro k _
    let c : ℕ → ℕ := fun n ↦ if n < k then q - 1 else 0
    let b : ℕ → ℕ := fun n ↦ if n < k then 0 else q - 1
    have hcA : ∀ n, c n ∈ A := fun n ↦ by
      dsimp only [c]
      split_ifs <;> assumption
    have hbA : ∀ n, b n ∈ A := fun n ↦ by
      dsimp only [b]
      split_ifs <;> assumption
    obtain ⟨hsum_c, hmem_c, _⟩ := qAry_hasSum_mem_cylinder hq (fun n ↦ hA_sub (c n) (hcA n))
    obtain ⟨hsum_b, hmem_b, _⟩ := qAry_hasSum_mem_cylinder hq (fun n ↦ hA_sub (b n) (hbA n))
    have hc_val : (∑' n, (c n : ℝ) / (q : ℝ) ^ (n + 1)) = 1 - (1 / (q : ℝ)) ^ k := by
      rw [← hsum_c.sum_add_tsum_nat_add k]
      have htail0 : (∑' i : ℕ, (c (i + k) : ℝ) / (q : ℝ) ^ (i + k + 1)) = 0 := by
        convert tsum_zero with i
        simp [c]
      rw [htail0, add_zero, ← finite_qAry_tail_sum hq k]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [c, Finset.mem_range.mp hn]
    have hbc_sum : (∑' n, (b n : ℝ) / (q : ℝ) ^ (n + 1)) +
        (∑' n, (c n : ℝ) / (q : ℝ) ^ (n + 1)) = 1 := by
      rw [← hsum_b.tsum_add hsum_c]
      have hterm : ∀ n : ℕ, (b n : ℝ) / (q : ℝ) ^ (n + 1) + (c n : ℝ) / (q : ℝ) ^ (n + 1) =
          ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (n + 1) := by
        intro n
        dsimp only [b, c]
        split_ifs <;> ring
      simp_rw [hterm]
      obtain ⟨hsum1, _, _⟩ := qAry_hasSum_mem_cylinder hq (fun (_ : ℕ) ↦ hA_sub (q - 1) hqm1A)
      have h_tendsto1 : Tendsto
          (fun n ↦ ∑ i ∈ Finset.range n, ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (i + 1))
          atTop (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        have hinv1 : (1 / (q : ℝ)) < 1 := (div_lt_one hqpos).mpr hq1
        obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hinv1
        rw [Filter.eventually_atTop]
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [finite_qAry_tail_sum hq n, Real.dist_eq]
        have hpow_nonneg : 0 ≤ (1 / (q : ℝ)) ^ n := by positivity
        have hpow_le : (1 / (q : ℝ)) ^ n ≤ (1 / (q : ℝ)) ^ N :=
          pow_le_pow_of_le_one (by positivity) hinv1.le hn
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hpow_nonneg]
        exact lt_of_le_of_lt hpow_le hN
      exact tendsto_nhds_unique hsum1.hasSum.tendsto_sum_nat h_tendsto1
    have hb_val : (∑' n, (b n : ℝ) / (q : ℝ) ^ (n + 1)) = (1 / (q : ℝ)) ^ k := by linarith
    refine ⟨?_, ?_⟩
    · rw [hΓ, qArySet_def]
      refine ⟨hb_val ▸ hmem_b, b, hbA, ?_⟩
      rw [← hb_val]
      exact hsum_b.hasSum
    · rw [hΓ, qArySet_def]
      refine ⟨hc_val ▸ hmem_c, c, hcA, ?_⟩
      rw [← hc_val]
      exact hsum_c.hasSum
  have hlock3 : ∀ t : ℕ, ∃ m : ℕ, 3 ^ m ≤ q ^ (2 ^ t) ∧ 4 * q ^ (2 ^ t) ≤ 5 * 3 ^ m := by
    intro t
    have hk_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    obtain ⟨m, hm1, hm2⟩ := unequalRatioIFS_near_zero (hpow_mem (2 ^ t) hk_pos).1 (by positivity)
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have hqpos : (0 : ℝ) < (q : ℝ) ^ (2 ^ t) := by positivity
    refine ⟨m, ?_, ?_⟩
    · rw [one_div_pow, one_div_pow, div_le_div_iff₀ hqpos h3pos, one_mul, one_mul] at hm2
      exact_mod_cast hm2
    · have hm1' : (4 : ℝ) / (5 * (3 : ℝ) ^ m) ≤ 1 / (q : ℝ) ^ (2 ^ t) := by
        rw [one_div_pow, one_div_pow] at hm1
        linarith [show (4 / 5 : ℝ) * (1 / (3 : ℝ) ^ m) = 4 / (5 * (3 : ℝ) ^ m) by ring]
      rw [div_le_div_iff₀ (by positivity) hqpos, one_mul] at hm1'
      exact_mod_cast hm1'
  obtain ⟨m₁, hm₁_pos, hq_eq⟩ :=
    dyadic_exponent_lock (by decide) (by decide) (by omega) (by decide)
      (by decide) (by decide) hlock3
  have hlock5 : ∀ t : ℕ, ∃ r : ℕ,
      5 ^ r ≤ (3 ^ m₁) ^ (2 ^ t) ∧ 2 * (3 ^ m₁) ^ (2 ^ t) ≤ 3 * 5 ^ r := by
    intro t
    have hk_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have hlt1 : 1 - (1 / (q : ℝ)) ^ (2 ^ t) < 1 := by
      have : (0 : ℝ) < (1 / (q : ℝ)) ^ (2 ^ t) := by positivity
      linarith
    obtain ⟨r, hr1, hr2⟩ := unequalRatioIFS_near_one (hpow_mem (2 ^ t) hk_pos).2 hlt1
    have hsub : 1 - (1 - (1 / (q : ℝ)) ^ (2 ^ t)) = (1 / ((3 ^ m₁ : ℕ) : ℝ)) ^ (2 ^ t) := by
      rw [sub_sub_cancel, hq_eq]
    rw [hsub] at hr1 hr2
    have h5pos : (0 : ℝ) < (5 : ℝ) ^ r := by positivity
    have h3pos : (0 : ℝ) < ((3 ^ m₁ : ℕ) : ℝ) ^ (2 ^ t) := by positivity
    refine ⟨r, ?_, ?_⟩
    · rw [one_div_pow, one_div_pow, div_le_div_iff₀ h3pos h5pos, one_mul, one_mul] at hr2
      exact_mod_cast hr2
    · have hr1' : (2 : ℝ) / (3 * (5 : ℝ) ^ r) ≤ 1 / ((3 ^ m₁ : ℕ) : ℝ) ^ (2 ^ t) := by
        rw [one_div_pow, one_div_pow] at hr1
        linarith [show (2 / 3 : ℝ) * (1 / (5 : ℝ) ^ r) = 2 / (3 * (5 : ℝ) ^ r) by ring]
      rw [div_le_div_iff₀ (by positivity) h3pos, one_mul] at hr1'
      exact_mod_cast hr1'
  have h3m₁_ge : 2 ≤ 3 ^ m₁ := by
    have h31 : 3 ^ 1 ≤ 3 ^ m₁ := Nat.pow_le_pow_right (by decide) hm₁_pos
    exact le_trans (by decide : 2 ≤ 3 ^ 1) h31
  obtain ⟨r₁, _, h3_eq⟩ :=
    dyadic_exponent_lock (by decide) (by decide) (by omega) (by decide)
      (by decide) (by decide) hlock5
  have hdvd3 : 3 ∣ 3 ^ m₁ := dvd_pow_self 3 (by omega)
  rw [h3_eq] at hdvd3
  have hprime3 : Nat.Prime 3 := by decide
  have hdvd5 : 3 ∣ 5 := hprime3.dvd_of_dvd_pow hdvd3
  omega

end IFSStrictQAry

end Papers.arxiv_2506_13103
