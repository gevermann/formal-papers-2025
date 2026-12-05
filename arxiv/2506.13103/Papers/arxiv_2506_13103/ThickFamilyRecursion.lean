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
public import Papers.arxiv_2506_13103.ThickFamily

import Mathlib.Basic.Real.Basic

/-!
# Theorem 3, Middle-Third Corollary, and Appendix B

This module formalizes Theorem 3, Corollary, Appendix A
item 2, and Appendix B of Mohsen Soltanifar,
*Descriptions of Cantor Sets: A Set-Theoretic Survey and Open Problems* (`arXiv:2506.13103`):

1. **Theorem 3 and $2q$-ary counterexamples**:
   Rational specialization $\alpha = p/q$ ($0 < p/q \le 1/3$, $\gcd(p, q) = 1$), exact equality
   $\Gamma_3(1/3, 2) = C$, and counterexamples showing that $\Gamma_3(p/q, 2)$ differs from the
   $2q$-ary digit set of Theorem 3 / Appendix A item 2 (both at $p = 1, q = 3$ via $x = 1/6$ and
   at $p = 1, q = 4$ via $x = 11/128$).
2. **Corollary and Appendix B**:
   Three equivalent set-theoretic descriptions of the middle-third Cantor set $C$ and exact
   endpoint verification for $(n = 2, p = 1, q = 3)$ and $(n = 2, p = 1, q = 4)$.

## Main declarations

- `augmentedThick2qDigits`, `thickCantorSet_rat_recursion`,
  `thickCantorSet_one_third_eq_middleThird`, `thickCantorSet_one_third_sixAry_counterexample`,
  `thickCantorSet_two_q_ary_counterexample`: Theorem 3 and $2q$-ary erratum counterexamples.
- `middleThirdGapComplement`, `middleThirdCantor_eq_gapComplement`,
  `middleThirdCantor_three_descriptions`, `cantorSet_three_descriptions`:
  Corollary `\label{cormain}`.
- `appendixB_example_thin`, `appendixB_example_thick`: Appendix B endpoint tables.

## Source correspondence

- `preprintarticle.tex`:
  - Section 3.2, Theorem 3: `augmentedThick2qDigits`,
    `thickCantorSet_rat_recursion`, `thickCantorSet_two_q_ary_counterexample`.
  - Corollary: `thickCantorSet_one_third_eq_middleThird`,
    `middleThirdGapComplement`, `middleThirdCantor_eq_gapComplement`,
    `middleThirdCantor_three_descriptions`.
  - Appendix A: `thickCantorSet_one_third_sixAry_counterexample` (item 2).
  - Appendix B: `appendixB_example_thin`, `appendixB_example_thick`.
-/

public section

namespace Papers.arxiv_2506_13103

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 3.2: Theorem 3, Boundary Equivalence at `1/3`, and `2q`-Ary Counterexamples -/

section TheoremThree

/-- The $2q$-ary digit set $\{0, \dots, q - p - 1, q + p, \dots, 2q - 1\}$ appearing in Theorem 3
(`preprintarticle.tex:371`) and Appendix A item 2 (`preprintarticle.tex:589`). -/
def augmentedThick2qDigits (p q : ℕ) : Finset ℕ :=
  (Finset.range (q - p)) ∪ (Finset.Icc (q + p) (2 * q - 1))

lemma augmentedThick2qDigits_def (p q : ℕ) :
    augmentedThick2qDigits p q = (Finset.range (q - p)) ∪ (Finset.Icc (q + p) (2 * q - 1)) := by
  rfl

/-- **Theorem 3, recursive endpoint formula**: for $p, q \in \mathbb{N}$ with
$\gcd(p, q) = 1$ and $0 < p/q \le 1/3$, $\Gamma_3(p/q, 2)$ is given by the recursive intervals
$[a_{n,k}(p/q), b_{n,k}(p/q)]$ with rational step increment $\Delta_n(p/q)$. -/
theorem thickCantorSet_rat_recursion {p q : ℕ} (hp : 0 < p) (hpq : 3 * p ≤ q)
    (_hcop : Nat.Coprime p q) :
    0 < (p : ℝ) / (q : ℝ) ∧
    (p : ℝ) / (q : ℝ) ≤ 1 / 3 ∧
    (∀ n : ℕ,
      thickDelta ((p : ℝ) / (q : ℝ)) (n + 1) =
        ((1 - 3 * ((p : ℝ) / (q : ℝ))) +
            (1 - (p : ℝ) / (q : ℝ)) * (2 * ((p : ℝ) / (q : ℝ))) ^ (n + 1)) /
          ((1 - 2 * ((p : ℝ) / (q : ℝ))) * (2 : ℝ) ^ (n + 1))) ∧
    thickCantorSet ((p : ℝ) / (q : ℝ)) =
      ⋂ n : ℕ, ⋃ k ∈ Finset.Icc 1 (2 ^ n),
        Icc (thickLeft ((p : ℝ) / (q : ℝ)) n k) (thickRight ((p : ℝ) / (q : ℝ)) n k) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h3pq : 3 * (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  refine ⟨div_pos hppos hqpos, ?_, fun n ↦ thickDelta_def _ (n + 1), ?_⟩
  · rw [div_le_div_iff₀ hqpos (by norm_num : (0 : ℝ) < 3)]
    linarith
  · simp_rw [thickCantorSet_def, thickStageSet_def]

private lemma thickDelta_one_third (n : ℕ) :
    thickDelta (1 / 3 : ℝ) (n + 1) = 2 / (3 : ℝ) ^ (n + 1) := by
  rw [thickDelta_def]
  have h3n : (3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  have hdiv : (2 * (1 / 3 : ℝ)) ^ (n + 1) = (2 : ℝ) ^ (n + 1) / (3 : ℝ) ^ (n + 1) := by
    norm_num [div_pow]
  rw [hdiv]
  field_simp [h3n, h2n]
  ring

private def ternWordToIndex : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, w => 2 * ternWordToIndex n (Fin.init w) + (if w (Fin.last n) = 2 then 1 else 0)

private def indexToTernWord (n j : ℕ) : Fin n → ℕ :=
  match n with
  | 0 => Fin.elim0
  | n + 1 => Fin.snoc (indexToTernWord n (j / 2)) (if j % 2 = 1 then 2 else 0)

private lemma ternWordToIndex_lt (n : ℕ) (w : Fin n → ℕ) : ternWordToIndex n w < 2 ^ n := by
  induction n with
  | zero => simp [ternWordToIndex]
  | succ n ih =>
    simp only [ternWordToIndex, pow_succ']
    have := ih (Fin.init w)
    split_ifs <;> omega

private lemma indexToTernWord_mem (n j : ℕ) (i : Fin n) :
    indexToTernWord n j i ∈ middleThirdDigits := by
  induction n generalizing j with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [indexToTernWord]
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [Fin.snoc_last, middleThirdDigits_def, Finset.mem_insert, Finset.mem_singleton]
      split_ifs <;> simp
    · simp only [Fin.snoc_castSucc]
      exact ih (j / 2) k

private lemma ternWordToIndex_indexToTernWord (n j : ℕ) (hj : j < 2 ^ n) :
    ternWordToIndex n (indexToTernWord n j) = j := by
  induction n generalizing j with
  | zero => simp at hj; simp [ternWordToIndex, hj]
  | succ n ih =>
    have hj' : j < 2 * 2 ^ n := by simpa [pow_succ'] using hj
    have hjdiv : j / 2 < 2 ^ n := by omega
    simp only [ternWordToIndex, indexToTernWord, Fin.init_snoc, Fin.snoc_last]
    rw [ih (j / 2) hjdiv]
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod <;> simp [hmod] <;> omega

private lemma thickLeft_one_third_word (n : ℕ) (w : Fin n → ℕ)
    (hw : ∀ i, w i ∈ middleThirdDigits) :
    thickLeft (1 / 3 : ℝ) n (ternWordToIndex n w + 1) =
      ∑ i ∈ Finset.range n,
        ((if hi : i < n then w ⟨i, hi⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (i + 1) := by
  induction n with
  | zero => simp [thickLeft_zero]
  | succ n ih =>
    have hw_init : ∀ i, Fin.init w i ∈ middleThirdDigits := fun i ↦ hw i.castSucc
    have hw_last := hw (Fin.last n)
    simp only [middleThirdDigits_def, Finset.mem_insert, Finset.mem_singleton] at hw_last
    have hsum :
        (∑ i ∈ Finset.range (n + 1),
          ((if hi : i < n + 1 then w ⟨i, hi⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (i + 1)) =
        (∑ i ∈ Finset.range n,
          ((if hi : i < n then Fin.init w ⟨i, hi⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (i + 1)) +
          (w (Fin.last n) : ℝ) / ((3 : ℕ) : ℝ) ^ (n + 1) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.lt_succ_self, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hin : i < n := Finset.mem_range.mp hi
      simp [hin, Nat.lt_succ_of_lt hin, Fin.init]
    rw [hsum, ← ih (Fin.init w) hw_init]
    set q := ternWordToIndex n (Fin.init w)
    rcases hw_last with h0 | h2
    · have hidx : ternWordToIndex (n + 1) w + 1 = 2 * q + 1 := by simp [ternWordToIndex, q, h0]
      rw [hidx, thickLeft_succ_odd _ _ _ ⟨q, rfl⟩, show (2 * q + 1 + 1) / 2 = q + 1 by omega, h0]
      simp
    · have hidx : ternWordToIndex (n + 1) w + 1 = 2 * (q + 1) := by
        simp only [ternWordToIndex, h2, ↓reduceIte, q]; omega
      rw [hidx, thickLeft_succ_even _ _ _ ⟨q + 1, by omega⟩,
        show (2 * (q + 1)) / 2 = q + 1 by omega, thickDelta_one_third, h2]
      norm_num

private lemma thickRight_one_third_eq (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 ^ n) :
    thickRight (1 / 3 : ℝ) n k = thickLeft (1 / 3 : ℝ) n k + 1 / ((3 : ℕ) : ℝ) ^ n := by
  have hlen := thick_interval_length (by norm_num : (0 : ℝ) < 1 / 3) le_rfl n k hk1 hk2
  have hsimp :
      ((2 * (1 / 3 : ℝ)) ^ (n + 1) + 2 * (1 - 3 * (1 / 3 : ℝ))) /
        ((2 : ℝ) ^ (n + 1) * (1 - 2 * (1 / 3 : ℝ))) = 1 / ((3 : ℕ) : ℝ) ^ n := by
    have h3n : ((3 : ℕ) : ℝ) ^ n ≠ 0 := by positivity
    have h2n : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have hdiv : (2 * (1 / 3 : ℝ)) ^ (n + 1) = (2 : ℝ) ^ (n + 1) / ((3 : ℕ) : ℝ) ^ (n + 1) := by
      norm_num [div_pow]
    rw [hdiv, pow_succ ((3 : ℕ) : ℝ) n]
    field_simp [h3n, h2n]
    ring
  linarith

/-- **Boundary equivalence at $\alpha = 1/3$**: the augmented thick family
at $\alpha = 1/3$ coincides with the classical middle-third Cantor set $C$. -/
theorem thickCantorSet_one_third_eq_middleThird :
    thickCantorSet (1 / 3 : ℝ) = middleThirdCantor := by
  rw [middleThirdCantor_eq_qAryIFS_attractor, AffineIFS.attractor_def, thickCantorSet_def]
  congr 1
  ext n x
  rw [qAryIFS_stageSet_eq]
  simp only [thickStageSet_def, Finset.mem_Icc, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨k, ⟨hk1, hk2⟩, hxk⟩
    have hj : k - 1 < 2 ^ n := by omega
    let w := indexToTernWord n (k - 1)
    have hw : ∀ i, w i ∈ middleThirdDigits := fun i ↦ indexToTernWord_mem n (k - 1) i
    refine ⟨w, hw, ?_⟩
    have hl := thickLeft_one_third_word n w hw
    rw [ternWordToIndex_indexToTernWord n (k - 1) hj, show k - 1 + 1 = k by omega] at hl
    rw [qAryCylinder_def, ← hl, ← thickRight_one_third_eq n k hk1 hk2]
    exact hxk
  · rintro ⟨w, hw, hxw⟩
    let j := ternWordToIndex n w
    have hj : j < 2 ^ n := ternWordToIndex_lt n w
    refine ⟨j + 1, ⟨by omega, by omega⟩, ?_⟩
    have hl := thickLeft_one_third_word n w hw
    rw [qAryCylinder_def, ← hl, ← thickRight_one_third_eq n (j + 1) (by omega) (by omega)] at hxw
    exact hxw

/-- **Erratum counterexample for the secondary $6$-ary expansion (`Appendix A item 2`,
`preprintarticle.tex:590`)**: $x = 1/6 \in \mathrm{qArySet}\,6\,\{0, 1, 4, 5\}$ whereas
$1/6 \in (1/9, 2/9)$ lies outside $\Gamma_3(1/3, 2) = C$. -/
theorem thickCantorSet_one_third_sixAry_counterexample :
    (1 / 6 : ℝ) ∈ qArySet 6 (augmentedThick2qDigits 1 3 : Set ℕ) ∧
    (1 / 6 : ℝ) ∉ thickCantorSet (1 / 3 : ℝ) := by
  constructor
  · rw [qArySet_def]
    refine ⟨⟨by norm_num, by norm_num⟩, fun n ↦ if n = 0 then 1 else 0, fun n ↦ ?_, ?_⟩
    · simp only [Finset.mem_coe, augmentedThick2qDigits_def]
      split_ifs <;> decide
    · have hsingle :
          HasSum (fun n : ℕ ↦ ((if n = 0 then 1 else 0 : ℕ) : ℝ) / (6 : ℝ) ^ (n + 1))
            (((if (0 : ℕ) = 0 then 1 else 0 : ℕ) : ℝ) / (6 : ℝ) ^ (0 + 1)) :=
        hasSum_single 0 fun n hn ↦ by simp [hn]
      simpa using hsingle
  · rw [thickCantorSet_one_third_eq_middleThird, middleThirdCantor_def, qArySet_def]
    rintro ⟨_, a, ha, hsum⟩
    have ha_lt : ∀ n, a n < 3 := by
      intro n; have hmem := ha n; simp only [mem_insert_iff, mem_singleton_iff] at hmem; omega
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder (by decide : 2 ≤ 3) ha_lt
    have h2 := hcyl 2
    rw [hsum.tsum_eq, qAryCylinder_def, Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp only [mem_Icc] at h2
    have ha0 := ha 0; have ha1 := ha 1
    simp only [mem_insert_iff, mem_singleton_iff] at ha0 ha1
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1 | h1 <;>
      simp only [h0, h1, Nat.cast_zero, Nat.cast_ofNat] at h2 <;> norm_num at h2

/-- **Erratum counterexample for the $2q$-ary equivalence in Theorem 3 (`preprintarticle.tex:371`)
and Appendix A item 2 (`preprintarticle.tex:589`)**: for $p = 1, q = 4$,
$x = 11/128 = a_{3, 2}(1/4) \in \Gamma_3(1/4, 2)$ whereas
$11/128 \notin \mathrm{qArySet}\,8\,\{0, 1, 2, 5, 6, 7\}$. -/
theorem thickCantorSet_two_q_ary_counterexample :
    (11 / 128 : ℝ) ∈ thickCantorSet (1 / 4 : ℝ) ∧
    (11 / 128 : ℝ) ∉ qArySet 8 (augmentedThick2qDigits 1 4 : Set ℕ) := by
  have hval : thickLeft (1 / 4 : ℝ) 3 2 = 11 / 128 := by
    have h3 : thickLeft (1 / 4 : ℝ) 3 2 = thickLeft (1 / 4 : ℝ) 2 1 + thickDelta (1 / 4 : ℝ) 3 :=
      thickLeft_succ_even (1 / 4) 2 2 ⟨1, rfl⟩
    have h2 : thickLeft (1 / 4 : ℝ) 2 1 = thickLeft (1 / 4 : ℝ) 1 1 :=
      thickLeft_succ_odd (1 / 4) 1 1 ⟨0, rfl⟩
    have h1 : thickLeft (1 / 4 : ℝ) 1 1 = thickLeft (1 / 4 : ℝ) 0 1 :=
      thickLeft_succ_odd (1 / 4) 0 1 ⟨0, rfl⟩
    rw [h3, h2, h1, thickLeft_zero, thickDelta_def]
    norm_num
  constructor
  · rw [← hval]
    exact thickLeft_mem_thickCantorSet (by norm_num) (by norm_num) 3 2 (by decide) (by decide)
  · rw [qArySet_def]
    rintro ⟨_, a, ha, hsum⟩
    have hdig : ∀ n, a n = 0 ∨ a n = 1 ∨ a n = 2 ∨ a n = 5 ∨ a n = 6 ∨ a n = 7 := by
      intro n
      have hmem := ha n
      simp only [Finset.mem_coe, augmentedThick2qDigits_def] at hmem
      have : a n ∈ Finset.range 3 ∪ Finset.Icc 5 7 := by simpa using hmem
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc] at this
      omega
    have ha_lt : ∀ n, a n < 8 := by
      intro n
      rcases hdig n with h | h | h | h | h | h <;> omega
    obtain ⟨_, _, hcyl⟩ := qAry_hasSum_mem_cylinder (by decide : 2 ≤ 8) ha_lt
    have h3 := hcyl 3
    rw [hsum.tsum_eq, qAryCylinder_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h3
    simp only [mem_Icc] at h3
    have hlo_nat : 64 * a 0 + 8 * a 1 + a 2 ≤ 44 := by
      exact_mod_cast (by linarith [h3.1] : 64 * (a 0 : ℝ) + 8 * (a 1 : ℝ) + (a 2 : ℝ) ≤ 44)
    have hhi_nat : 44 ≤ 64 * a 0 + 8 * a 1 + a 2 + 1 := by
      exact_mod_cast (by linarith [h3.2] : 44 ≤ 64 * (a 0 : ℝ) + 8 * (a 1 : ℝ) + (a 2 : ℝ) + 1)
    have hd0 := hdig 0; have hd1 := hdig 1; have hd2 := hdig 2
    omega

end TheoremThree

/-! ### Corollary and Appendix B -/

section CorollaryAndAppendixB

/-- The excised-middle-third gap complement representation of $C$ (`\label{cormain}`, line 389). -/
noncomputable def middleThirdGapComplement : Set ℝ :=
  Icc (0 : ℝ) 1 \
    ⋃ n : ℕ, ⋃ k ∈ Finset.range (3 ^ n),
      Ioo ((3 * (k : ℝ) + 1) / (3 : ℝ) ^ (n + 1))
          ((3 * (k : ℝ) + 2) / (3 : ℝ) ^ (n + 1))

lemma middleThirdGapComplement_def :
    middleThirdGapComplement =
      Icc (0 : ℝ) 1 \
        ⋃ n : ℕ, ⋃ k ∈ Finset.range (3 ^ n),
          Ioo ((3 * (k : ℝ) + 1) / (3 : ℝ) ^ (n + 1))
              ((3 * (k : ℝ) + 2) / (3 : ℝ) ^ (n + 1)) := by
  rfl

private def ternCode : ∀ n : ℕ, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, w => 3 * ternCode n (Fin.init w) + w (Fin.last n)

private def IsCantorTernaryCode : ℕ → ℕ → Prop
  | 0, m => m = 0
  | n + 1, m => IsCantorTernaryCode n (m / 3) ∧ (m % 3 = 0 ∨ m % 3 = 2)

private lemma isCantorTernaryCode_lt (n m : ℕ) (hm : IsCantorTernaryCode n m) : m < 3 ^ n := by
  induction n generalizing m with
  | zero => simp [IsCantorTernaryCode] at hm; omega
  | succ n ih =>
    simp only [IsCantorTernaryCode] at hm
    have := ih (m / 3) hm.1
    rw [pow_succ']
    omega

private lemma isCantorTernaryCode_iff_exists (n m : ℕ) :
    IsCantorTernaryCode n m ↔
      ∃ w : Fin n → ℕ, (∀ i, w i ∈ middleThirdDigits) ∧ ternCode n w = m := by
  induction n generalizing m with
  | zero =>
    simp only [IsCantorTernaryCode, middleThirdDigits_def]
    exact ⟨by rintro rfl; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, rfl⟩,
      by rintro ⟨_, _, rfl⟩; rfl⟩
  | succ n ih =>
    simp only [IsCantorTernaryCode]
    constructor
    · rintro ⟨hdiv, hmod⟩
      obtain ⟨w₀, hw₀, hcode₀⟩ := (ih (m / 3)).mp hdiv
      refine ⟨@Fin.snoc n (fun _ ↦ ℕ) w₀ (m % 3), fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun k ↦ ?_) i
        · simp only [Fin.snoc_last, middleThirdDigits_def, Finset.mem_insert,
            Finset.mem_singleton]
          exact hmod
        · simp only [Fin.snoc_castSucc]; exact hw₀ k
      · simp only [ternCode, Fin.init_snoc, Fin.snoc_last, hcode₀]; omega
    · rintro ⟨w, hw, rfl⟩
      have hw_last := hw (Fin.last n)
      simp only [middleThirdDigits_def, Finset.mem_insert, Finset.mem_singleton] at hw_last
      simp only [ternCode]
      refine ⟨(ih _).mpr ⟨Fin.init w, fun k ↦ hw k.castSucc, ?_⟩, ?_⟩ <;> omega

private lemma ternWord_sum_eq_ternCode (n : ℕ) (w : Fin n → ℕ) :
    (∑ k ∈ Finset.range n,
      ((if hk : k < n then w ⟨k, hk⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1)) =
      (ternCode n w : ℝ) / ((3 : ℕ) : ℝ) ^ n := by
  induction n with
  | zero => simp [ternCode]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    have hcongr :
        (∑ k ∈ Finset.range n,
          ((if hk : k < n + 1 then w ⟨k, hk⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1)) =
        ∑ k ∈ Finset.range n,
          ((if hk : k < n then Fin.init w ⟨k, hk⟩ else 0 : ℕ) : ℝ) / ((3 : ℕ) : ℝ) ^ (k + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      simp [hkn, Nat.lt_succ_of_lt hkn, Fin.init]
    rw [hcongr, ih (Fin.init w)]
    have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
    simp only [ternCode, hlast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h3n : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [pow_succ (3 : ℝ) n]
    field_simp [h3n]

private lemma middleThird_stageSet_eq_codes (n : ℕ) :
    (qAryIFS 3 (by decide) middleThirdDigits middleThirdDigits_sub
      middleThirdDigits_card).stageSet n =
      ⋃ (m ∈ Finset.range (3 ^ n)) (_ : IsCantorTernaryCode n m),
        Icc ((m : ℝ) / ((3 : ℕ) : ℝ) ^ n) (((m : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ n) := by
  rw [qAryIFS_stageSet_eq]
  ext x
  simp only [mem_iUnion, exists_prop, qAryCylinder_def, ternWord_sum_eq_ternCode]
  constructor
  · rintro ⟨w, hw, hxw⟩
    have hm := (isCantorTernaryCode_iff_exists n _).mpr ⟨w, hw, rfl⟩
    refine ⟨ternCode n w, Finset.mem_range.mpr (isCantorTernaryCode_lt n _ hm), hm, ?_⟩
    have hadd : (ternCode n w : ℝ) / ((3 : ℕ) : ℝ) ^ n + 1 / ((3 : ℕ) : ℝ) ^ n =
        ((ternCode n w : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ n := by ring
    rwa [hadd] at hxw
  · rintro ⟨m, _, hm, hxm⟩
    obtain ⟨w, hw, rfl⟩ := (isCantorTernaryCode_iff_exists n m).mp hm
    refine ⟨w, hw, ?_⟩
    have hadd : (ternCode n w : ℝ) / ((3 : ℕ) : ℝ) ^ n + 1 / ((3 : ℕ) : ℝ) ^ n =
        ((ternCode n w : ℝ) + 1) / ((3 : ℕ) : ℝ) ^ n := by ring
    rwa [hadd]

/-- **Corollary (`\label{cormain}`, line 389)**: the middle-third Cantor set equals the gap
complement $[0, 1] \setminus \bigcup_{n=0}^\infty \bigcup_{k=0}^{3^n - 1}
(\frac{3k + 1}{3^{n+1}}, \frac{3k + 2}{3^{n+1}})$. -/
theorem middleThirdCantor_eq_gapComplement :
    middleThirdCantor = middleThirdGapComplement := by
  let F3 := qAryIFS 3 (by decide) middleThirdDigits middleThirdDigits_sub middleThirdDigits_card
  let G : ℕ → Set ℝ := fun n ↦
    ⋃ k ∈ Finset.range (3 ^ n),
      Ioo ((3 * (k : ℝ) + 1) / (3 : ℝ) ^ (n + 1))
          ((3 * (k : ℝ) + 2) / (3 : ℝ) ^ (n + 1))
  have hstep : ∀ n : ℕ, F3.stageSet (n + 1) = F3.stageSet n \ G n := by
    intro n
    rw [middleThird_stageSet_eq_codes (n + 1), middleThird_stageSet_eq_codes n]
    have h3n : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have h3n1 : (0 : ℝ) < (3 : ℝ) ^ (n + 1) := by positivity
    ext x
    simp only [G, Set.mem_sdiff, mem_iUnion, Finset.mem_range, exists_prop,
      mem_Icc, mem_Ioo, not_exists, not_and, Nat.cast_ofNat]
    constructor
    · rintro ⟨m, _, hm, hxm⟩
      simp only [IsCantorTernaryCode] at hm
      have hq_lt : m / 3 < 3 ^ n := isCantorTernaryCode_lt n (m / 3) hm.1
      have hm_cases : m = 3 * (m / 3) ∨ m = 3 * (m / 3) + 2 := by omega
      rw [div_le_iff₀ h3n1, le_div_iff₀ h3n1, pow_succ (3 : ℝ) n] at hxm
      refine ⟨⟨m / 3, hq_lt, hm.1, ?_⟩, fun k hk hxk hxk2 ↦ ?_⟩
      · rw [div_le_iff₀ h3n, le_div_iff₀ h3n]
        rcases hm_cases with h_eq | h_eq <;> rw [h_eq] at hxm <;> push_cast at hxm <;>
          constructor <;> nlinarith
      · rw [div_lt_iff₀ h3n1, pow_succ (3 : ℝ) n] at hxk
        rw [lt_div_iff₀ h3n1, pow_succ (3 : ℝ) n] at hxk2
        have hkq : k < m / 3 ∨ k = m / 3 ∨ m / 3 < k := by omega
        rcases hkq with hlt | rfl | hgt
        · have hle : (k : ℝ) + 1 ≤ ((m / 3 : ℕ) : ℝ) :=
            by exact_mod_cast (by omega : k + 1 ≤ m / 3)
          rcases hm_cases with h_eq | h_eq <;> rw [h_eq] at hxm <;> push_cast at hxm <;>
            nlinarith
        · rcases hm_cases with h_eq | h_eq <;> rw [h_eq] at hxm <;> push_cast at hxm <;>
            nlinarith
        · have hle : ((m / 3 : ℕ) : ℝ) + 1 ≤ (k : ℝ) :=
            by exact_mod_cast (by omega : m / 3 + 1 ≤ k)
          rcases hm_cases with h_eq | h_eq <;> rw [h_eq] at hxm <;> push_cast at hxm <;>
            nlinarith
    · rintro ⟨⟨q, hq_lt, hq, hxq⟩, hnotG⟩
      rw [div_le_iff₀ h3n, le_div_iff₀ h3n] at hxq
      have hnot_q : ¬ ((3 * (q : ℝ) + 1) / (3 : ℝ) ^ (n + 1) < x ∧
          x < (3 * (q : ℝ) + 2) / (3 : ℝ) ^ (n + 1)) := by
        rintro ⟨h1, h2⟩
        exact hnotG q hq_lt h1 h2
      rw [div_lt_iff₀ h3n1, lt_div_iff₀ h3n1, not_and_or, not_lt, not_lt] at hnot_q
      rcases hnot_q with hleft | hright
      · refine ⟨3 * q, by rw [pow_succ']; omega, ?_, ?_⟩
        · simp only [IsCantorTernaryCode, show 3 * q / 3 = q by omega]
          exact ⟨hq, by omega⟩
        · rw [div_le_iff₀ h3n1, le_div_iff₀ h3n1, pow_succ (3 : ℝ) n]
          rw [pow_succ (3 : ℝ) n] at hleft
          push_cast; exact ⟨by nlinarith, hleft⟩
      · refine ⟨3 * q + 2, by rw [pow_succ']; omega, ?_, ?_⟩
        · simp only [IsCantorTernaryCode, show (3 * q + 2) / 3 = q by omega]
          exact ⟨hq, by omega⟩
        · rw [div_le_iff₀ h3n1, le_div_iff₀ h3n1, pow_succ (3 : ℝ) n]
          rw [pow_succ (3 : ℝ) n] at hright
          push_cast; exact ⟨hright, by nlinarith⟩
  have hstage : ∀ n : ℕ, F3.stageSet n = Icc (0 : ℝ) 1 \ ⋃ r ∈ Finset.range n, G r := by
    intro n
    induction n with
    | zero => simp [F3, AffineIFS.stageSet_zero]
    | succ n ih =>
      rw [hstep n, ih, Finset.range_add_one, Finset.set_biUnion_insert, union_comm,
        Set.sdiff_sdiff]
  rw [middleThirdCantor_eq_qAryIFS_attractor, AffineIFS.attractor_def,
    middleThirdGapComplement_def]
  change (⋂ n, F3.stageSet n) = Icc (0 : ℝ) 1 \ ⋃ n, G n
  ext x
  simp only [hstage, mem_iInter, Set.mem_sdiff, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · intro hx
    refine ⟨(hx 0).1, ?_⟩
    rintro ⟨n, hxn⟩
    exact (hx (n + 1)).2 ⟨n, Nat.lt_succ_self n, hxn⟩
  · rintro ⟨hx0, hxG⟩ n
    exact ⟨hx0, fun ⟨r, _, hxr⟩ ↦ hxG ⟨r, hxr⟩⟩

/-- **Corollary (`\label{cormain}`, lines 385–396)**: the middle-third Cantor set $C$ has three
equivalent set-theoretic descriptions. -/
theorem middleThirdCantor_three_descriptions :
    middleThirdCantor = qArySet 3 ({0, 2} : Set ℕ) ∧
    middleThirdCantor = middleThirdGapComplement ∧
    middleThirdCantor = thickCantorSet (1 / 3 : ℝ) ∧
    (∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ (n + 1) →
      thickLeft (1 / 3 : ℝ) (n + 1) k =
        if Odd k then thickLeft (1 / 3 : ℝ) n ((k + 1) / 2)
        else thickLeft (1 / 3 : ℝ) n (k / 2) + 2 / (3 : ℝ) ^ (n + 1)) ∧
    (∀ n k : ℕ, 1 ≤ k → k ≤ 2 ^ (n + 1) →
      thickRight (1 / 3 : ℝ) (n + 1) k =
        if Odd k then thickRight (1 / 3 : ℝ) n ((k + 1) / 2) - 2 / (3 : ℝ) ^ (n + 1)
        else thickRight (1 / 3 : ℝ) n (k / 2)) := by
  refine ⟨middleThirdCantor_def, middleThirdCantor_eq_gapComplement,
    thickCantorSet_one_third_eq_middleThird.symm, ?_, ?_⟩
  · intro n k _ _
    rcases Nat.even_or_odd k with hev | hodd
    · rw [thickLeft_succ_even _ _ _ hev, thickDelta_one_third,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hev)]
    · rw [thickLeft_succ_odd _ _ _ hodd, ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
  · intro n k _ _
    rcases Nat.even_or_odd k with hev | hodd
    · rw [thickRight_succ_even _ _ _ hev,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hev)]
    · rw [thickRight_succ_odd _ _ _ hodd, thickDelta_one_third,
        ite_eq_left_iff.mpr fun h ↦ absurd hodd h]

/-- Canonical identification of Mathlib's `cantorSet` with the gap-complement and recursive
descriptions of Corollary `\label{cormain}`. -/
theorem cantorSet_three_descriptions :
    cantorSet = qArySet 3 ({0, 2} : Set ℕ) ∧
    cantorSet = middleThirdGapComplement ∧
    cantorSet = thickCantorSet (1 / 3 : ℝ) := by
  rw [← middleThirdCantor_eq_cantorSet]
  exact ⟨middleThirdCantor_def, middleThirdCantor_eq_gapComplement,
    thickCantorSet_one_third_eq_middleThird.symm⟩

/-- **Appendix B Example 1 (`\label{Appendix.B}`, lines 733–739)**: exact stage-2 endpoints
for the thin Cantor set ($p = 1, q = 3, \alpha = 1/3$):
`[0, 1/9], [2/9, 3/9], [6/9, 7/9], [8/9, 1]`. -/
theorem appendixB_example_thin :
    thickLeft (1 / 3 : ℝ) 2 1 = 0 ∧ thickRight (1 / 3 : ℝ) 2 1 = 1 / 9 ∧
    thickLeft (1 / 3 : ℝ) 2 2 = 2 / 9 ∧ thickRight (1 / 3 : ℝ) 2 2 = 3 / 9 ∧
    thickLeft (1 / 3 : ℝ) 2 3 = 6 / 9 ∧ thickRight (1 / 3 : ℝ) 2 3 = 7 / 9 ∧
    thickLeft (1 / 3 : ℝ) 2 4 = 8 / 9 ∧ thickRight (1 / 3 : ℝ) 2 4 = 1 := by
  have hodd1 : Odd 1 := ⟨0, rfl⟩; have hev2 : Even 2 := ⟨1, rfl⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩; have hev4 : Even 4 := ⟨2, rfl⟩
  have hl2 (k : ℕ) : thickLeft (1 / 3 : ℝ) 2 k = thickLeft (1 / 3 : ℝ) (1 + 1) k := rfl
  have hr2 (k : ℕ) : thickRight (1 / 3 : ℝ) 2 k = thickRight (1 / 3 : ℝ) (1 + 1) k := rfl
  have hl1 (k : ℕ) : thickLeft (1 / 3 : ℝ) 1 k = thickLeft (1 / 3 : ℝ) (0 + 1) k := rfl
  have hr1 (k : ℕ) : thickRight (1 / 3 : ℝ) 1 k = thickRight (1 / 3 : ℝ) (0 + 1) k := rfl
  rw [hl2 1, hl2 2, hl2 3, hl2 4, hr2 1, hr2 2, hr2 3, hr2 4,
    thickLeft_succ_odd _ _ 1 hodd1, thickLeft_succ_even _ _ 2 hev2,
    thickLeft_succ_odd _ _ 3 hodd3, thickLeft_succ_even _ _ 4 hev4,
    thickRight_succ_odd _ _ 1 hodd1, thickRight_succ_even _ _ 2 hev2,
    thickRight_succ_odd _ _ 3 hodd3, thickRight_succ_even _ _ 4 hev4,
    hl1 1, hl1 2, hr1 1, hr1 2,
    thickLeft_succ_odd _ _ 1 hodd1, thickLeft_succ_even _ _ 2 hev2,
    thickRight_succ_odd _ _ 1 hodd1, thickRight_succ_even _ _ 2 hev2,
    thickLeft_zero, thickRight_zero, thickDelta_def, thickDelta_def]
  norm_num

/-- **Appendix B Example 2 (`\label{Appendix.B}`, lines 742–748)**: exact stage-2 endpoints
for the thick Cantor set ($p = 1, q = 4, \alpha = 1/4$):
`[0, 5/32], [7/32, 12/32], [20/32, 25/32], [27/32, 1]`. -/
theorem appendixB_example_thick :
    thickLeft (1 / 4 : ℝ) 2 1 = 0 ∧ thickRight (1 / 4 : ℝ) 2 1 = 5 / 32 ∧
    thickLeft (1 / 4 : ℝ) 2 2 = 7 / 32 ∧ thickRight (1 / 4 : ℝ) 2 2 = 12 / 32 ∧
    thickLeft (1 / 4 : ℝ) 2 3 = 20 / 32 ∧ thickRight (1 / 4 : ℝ) 2 3 = 25 / 32 ∧
    thickLeft (1 / 4 : ℝ) 2 4 = 27 / 32 ∧ thickRight (1 / 4 : ℝ) 2 4 = 1 := by
  have hodd1 : Odd 1 := ⟨0, rfl⟩; have hev2 : Even 2 := ⟨1, rfl⟩
  have hodd3 : Odd 3 := ⟨1, rfl⟩; have hev4 : Even 4 := ⟨2, rfl⟩
  have hl2 (k : ℕ) : thickLeft (1 / 4 : ℝ) 2 k = thickLeft (1 / 4 : ℝ) (1 + 1) k := rfl
  have hr2 (k : ℕ) : thickRight (1 / 4 : ℝ) 2 k = thickRight (1 / 4 : ℝ) (1 + 1) k := rfl
  have hl1 (k : ℕ) : thickLeft (1 / 4 : ℝ) 1 k = thickLeft (1 / 4 : ℝ) (0 + 1) k := rfl
  have hr1 (k : ℕ) : thickRight (1 / 4 : ℝ) 1 k = thickRight (1 / 4 : ℝ) (0 + 1) k := rfl
  rw [hl2 1, hl2 2, hl2 3, hl2 4, hr2 1, hr2 2, hr2 3, hr2 4,
    thickLeft_succ_odd _ _ 1 hodd1, thickLeft_succ_even _ _ 2 hev2,
    thickLeft_succ_odd _ _ 3 hodd3, thickLeft_succ_even _ _ 4 hev4,
    thickRight_succ_odd _ _ 1 hodd1, thickRight_succ_even _ _ 2 hev2,
    thickRight_succ_odd _ _ 3 hodd3, thickRight_succ_even _ _ 4 hev4,
    hl1 1, hl1 2, hr1 1, hr1 2,
    thickLeft_succ_odd _ _ 1 hodd1, thickLeft_succ_even _ _ 2 hev2,
    thickRight_succ_odd _ _ 1 hodd1, thickRight_succ_even _ _ 2 hev2,
    thickLeft_zero, thickRight_zero, thickDelta_def, thickDelta_def]
  norm_num

end CorollaryAndAppendixB

end Papers.arxiv_2506_13103
