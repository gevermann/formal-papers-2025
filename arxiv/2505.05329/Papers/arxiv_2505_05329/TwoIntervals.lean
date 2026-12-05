module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Explicit sumset sizes
   in additive number theory", arXiv:2505.05329, https://arxiv.org/abs/2505.05329, DOI:
   https://doi.org/10.4153/S0008439525101549. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SumsetSizes
public import PaperLib.Combinatorics.Additive.IntegerSumset.Affine
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2505_05329.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sums of Two Intervals of Different Lengths (`arXiv:2505.05329`, Section 3)

Formalization of Section 3 (L635–856) of Melvyn B. Nathanson's *Explicit sumset sizes in additive
number theory* (`arXiv:2505.05329`), proved under standard Lean axioms.

## Main declarations

* Reflection and interval decomposition: `twoIntervals`, `twoIntervals_def`,
  `mem_twoIntervals_iff`, `card_twoIntervals`, `affineImage_neg_twoIntervals`,
  `card_pnatSumset_twoIntervals_symm`, `pnatSumset_twoIntervals_eq_biUnion`.
* Two-interval sumset size theorem counterexamples and sharp
  repair: `floor_ha_sub_b_div_eq_ediv`, `theorem_abc_counterexample`,
  `theorem_abc_counterexample_h3`, `theorem_abc_gt_int`, `theorem_abc_gt`,
  `theorem_abc_le_of_gt_hc_int`, `theorem_abc_le_of_gt_hc`, `theorem_abc_le_hc`,
  `theorem_abc_le_clamped`.
* Interval-plus-point and arithmetic-progression corollaries (`\label{explicit:corollary:ab}`,
  `ab2`, `ak`, `AP`): `corollary_ab_gt`, `even_mul_sub_add_one`, `corollary_ab_mem_nat`,
  `corollary_ab_mem`, `corollary_ab2`, `corollary_ak`, `corollary_AP`,
  `even_corollary_AP_upper`, `corollary_AP_upper_ratCast`, `corollary_AP_Icc`.

## Source correspondence

Corresponds to
`Explicit_sumset_sizes_in_additive_number_theory.tex`
(`arXiv:2505.05329`, Section 3, L635–856): L636–648 (reflection reduction), L658–758, L761–782,
L786–821, L824–836, and L839–855.

## Formalization Notes

In `\label{explicit:theorem:abc}`, formula `\label{explicit:c<ha,i0<}` is stated for all
$a < b \le ha$, whereas the proof assumes $i_0 + 1 \le h$ (equivalently $b > hc$). Whenever
$a < b \le hc$ ($i_0 \ge h$), consecutive intervals $L_0, \dots, L_h$ all overlap so
$hA = [0, h(b + c)]$ and $|hA| = h(b + c) + 1$, disagreeing with `\label{explicit:c<ha,i0<}`
(`theorem_abc_counterexample`, `theorem_abc_counterexample_h3`). Both the sharp three-case split
and the unified clamped formula ($m = \min(i_0, h - 1)$) are proved below. The corollaries take
$c = 0$ (so $b > hc = 0$) and hold as stated.
-/

public section

open scoped BigOperators Finset Pointwise

namespace Papers.arxiv_2505_05329

/-! ### 1. Two-interval sets and affine reflection symmetry -/

/-- Union of two integer intervals $A = [0, a] \cup [b, b + c]$. -/
def twoIntervals (a b c : ℤ) : Finset ℤ := Finset.Icc 0 a ∪ Finset.Icc b (b + c)

theorem twoIntervals_def (a b c : ℤ) :
    twoIntervals a b c = Finset.Icc 0 a ∪ Finset.Icc b (b + c) := by
  rfl

@[simp] theorem mem_twoIntervals_iff {a b c x : ℤ} :
    x ∈ twoIntervals a b c ↔ (0 ≤ x ∧ x ≤ a) ∨ (b ≤ x ∧ x ≤ b + c) := by
  simp [twoIntervals_def]

/-- Cardinality of $A = [0, a] \cup [b, b + c]$ when $0 \le a$, $0 \le c$, and $a < b$. -/
theorem card_twoIntervals {a b c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a < b) :
    (#(twoIntervals a b c) : ℤ) = a + c + 2 := by
  rw [twoIntervals_def, Finset.card_union_of_disjoint]
  · rw [Int.card_Icc, Int.card_Icc]; omega
  · rw [Finset.disjoint_left]
    intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2; omega

/-- Affine reflection $A' = (-1) * A + (b + c) = [0, c] \cup [b + c - a, b + c]$ swaps the
lengths of the two intervals. -/
theorem affineImage_neg_twoIntervals (a b c : ℤ) :
    affineImage (-1) (b + c) (twoIntervals a b c) = twoIntervals c (b + c - a) a := by
  ext x
  simp only [mem_affineImage, mem_twoIntervals_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [right; left] <;> omega
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨b + c - x, Or.inr ⟨by omega, by omega⟩, by ring⟩
    · exact ⟨b + c - x, Or.inl ⟨by omega, by omega⟩, by ring⟩

/-- By affine invariance, $|h([0, a] \cup [b, b + c])| = |h([0, c] \cup [b + c - a, b + c])|$,
reducing $a \neq c$ to $a > c$. -/
theorem card_pnatSumset_twoIntervals_symm (a b c : ℤ) (h : ℕ+) :
    #(Finset.pnatSumset h (twoIntervals a b c)) =
      #(Finset.pnatSumset h (twoIntervals c (b + c - a) a)) := by
  rw [← affineImage_neg_twoIntervals a b c, card_pnatSumset_affineImage (by norm_num)]

/-! ### 2. Decomposition of $hA$ into intervals $L_i$ -/

private lemma nsmul_union_eq_biUnion (U V : Finset ℤ) (n : ℕ) :
    n • (U ∪ V) = (Finset.Icc 0 n).biUnion fun i ↦ (n - i) • U + i • V := by
  induction n with
  | zero => ext x; simp [Finset.mem_zero]
  | succ n ih =>
    rw [succ_nsmul, ih]; ext x
    simp only [Finset.mem_add, Finset.mem_biUnion, Finset.mem_Icc, Nat.zero_le, true_and,
      Finset.mem_union]
    constructor
    · rintro ⟨_, ⟨i, hi, u, hu, v, hv, rfl⟩, w, hw | hw, rfl⟩
      · refine ⟨i, by omega, u + w, ?_, v, hv, by ring⟩
        rw [show n + 1 - i = (n - i) + 1 by omega, succ_nsmul]; exact Finset.add_mem_add hu hw
      · refine ⟨i + 1, by omega, u, ?_, v + w, ?_, by ring⟩
        · rwa [show n + 1 - (i + 1) = n - i by omega]
        · rw [succ_nsmul]; exact Finset.add_mem_add hv hw
    · rintro ⟨i, hi, u, hu, v, hv, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0
        simp only [Nat.sub_zero, zero_nsmul, Finset.mem_zero] at hu hv
        subst hv; rw [succ_nsmul] at hu
        obtain ⟨u₁, hu₁, w, hw, rfl⟩ := Finset.mem_add.mp hu
        exact ⟨u₁ + 0, ⟨0, Nat.zero_le _, u₁, hu₁, 0, by simp [Finset.mem_zero], rfl⟩,
          w, Or.inl hw, by ring⟩
      · rw [show i = (i - 1) + 1 by omega, succ_nsmul] at hv
        obtain ⟨v₁, hv₁, w, hw, rfl⟩ := Finset.mem_add.mp hv
        rw [show n + 1 - i = n - (i - 1) by omega] at hu
        exact ⟨u + v₁, ⟨i - 1, by omega, u, hu, v₁, hv₁, rfl⟩, w, Or.inr hw, by ring⟩

/-- Decomposition of the $h$-fold sumset of $A = [0, a] \cup [b, b + c]$ into the intervals
$L_i = [ib, ha + i(b - a + c)]$ for $0 \le i \le h$. -/
theorem pnatSumset_twoIntervals_eq_biUnion {a b c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : ℕ+) :
    Finset.pnatSumset h (twoIntervals a b c) =
      (Finset.Icc (0 : ℤ) (h : ℤ)).biUnion fun i ↦
        Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c)) := by
  rw [Finset.pnatSumset_eq_nsmul, twoIntervals_def, nsmul_union_eq_biUnion]
  ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, hx⟩
    rw [PaperLib.Finset.nsmul_Icc_int ha, PaperLib.Finset.nsmul_Icc_int (by omega : b ≤ b + c),
      PaperLib.Finset.Icc_add_Icc_int (by nlinarith) (by nlinarith), Finset.mem_Icc] at hx
    refine ⟨(i : ℤ), ⟨Int.natCast_nonneg i, by exact_mod_cast hi⟩, by linarith, ?_⟩
    rw [Int.ofNat_sub hi] at hx; linarith
  · rintro ⟨i, ⟨hi0, hih⟩, hx1, hx2⟩
    refine ⟨i.toNat, ⟨Nat.zero_le _, by omega⟩, ?_⟩
    rw [PaperLib.Finset.nsmul_Icc_int ha, PaperLib.Finset.nsmul_Icc_int (by omega : b ≤ b + c),
      PaperLib.Finset.Icc_add_Icc_int (by nlinarith) (by nlinarith), Finset.mem_Icc,
      Int.toNat_of_nonneg hi0, show (((h : ℕ) - i.toNat : ℕ) : ℤ) = (h : ℤ) - i by omega]
    constructor <;> linarith

/-! ### 3. Auxiliary summation, disjointness, and interval-merging lemmas -/

private lemma two_mul_sum_Icc_int {p q : ℤ} (hpq : p ≤ q + 1) :
    2 * ∑ i ∈ Finset.Icc p q, i = (q - p + 1) * (p + q) := by
  suffices hgen : ∀ (n : ℕ) (q : ℤ), p ≤ q + 1 → (q + 1 - p).toNat = n →
      2 * ∑ i ∈ Finset.Icc p q, i = (q - p + 1) * (p + q) from
    hgen (q + 1 - p).toNat q hpq rfl
  intro n
  induction n with
  | zero =>
    intro q hpq hn; have hqp : q = p - 1 := by omega
    subst hqp; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; ring
  | succ n ih =>
    intro q hpq hn
    have hIcc : Finset.Icc p q = insert q (Finset.Icc p (q - 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : q ∉ Finset.Icc p (q - 1) := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, mul_add, ih (q - 1) (by omega) (by omega)]; ring

private lemma sum_interval_cards {a b c p q : ℤ} {h : ℕ+} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ p) (hq : q ≤ (h : ℤ)) (hpq : p ≤ q + 1) :
    2 * ∑ i ∈ Finset.Icc p q,
        (#(Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))) : ℤ) =
      2 * (q - p + 1) * ((h : ℤ) * a + 1) - (q - p + 1) * (p + q) * (a - c) := by
  have hterm : ∀ i ∈ Finset.Icc p q,
      (#(Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))) : ℤ) =
        ((h : ℤ) * a + 1) - i * (a - c) := by
    intro i hi; rw [Finset.mem_Icc] at hi
    have h1 : 0 ≤ ((h : ℤ) - i) * a := mul_nonneg (by omega) ha
    have h2 : 0 ≤ i * c := mul_nonneg (by omega) hc
    have hle : 0 ≤ (h : ℤ) * a + i * (b - a + c) + 1 - i * b := by linarith
    rw [Int.card_Icc, Int.toNat_of_nonneg hle]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.sum_mul, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
  have hsum := two_mul_sum_Icc_int hpq
  calc
    2 * ((q + 1 - p) * ((h : ℤ) * a + 1) - (∑ i ∈ Finset.Icc p q, i) * (a - c))
        = 2 * (q + 1 - p) * ((h : ℤ) * a + 1) -
          (2 * ∑ i ∈ Finset.Icc p q, i) * (a - c) := by ring
    _ = 2 * (q - p + 1) * ((h : ℤ) * a + 1) - (q - p + 1) * (p + q) * (a - c) := by
          rw [hsum]; ring

private lemma pairwiseDisjoint_L {a b c p q : ℤ} {h : ℕ+} (hb : 0 ≤ b)
    (hgap : ∀ i ∈ Finset.Icc p q, (h : ℤ) * a - b < i * (a - c)) :
    ((Finset.Icc p q) : Set ℤ).PairwiseDisjoint
      (fun i ↦ Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))) := by
  intro i hi j hj hij
  rw [Finset.mem_coe] at hi hj; rw [Function.onFun, Finset.disjoint_left]
  intro x hx1 hx2; rw [Finset.mem_Icc] at hx1 hx2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have h1 := hgap i hi
    have h2 : (i + 1) * b ≤ j * b := mul_le_mul_of_nonneg_right (by omega) hb
    linarith
  · have h1 := hgap j hj
    have h2 : (j + 1) * b ≤ i * b := mul_le_mul_of_nonneg_right (by omega) hb
    linarith

private lemma biUnion_Icc_eq_Icc_of_overlap {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} {k : ℤ} (hk0 : 0 ≤ k) (hkh : k ≤ (h : ℤ))
    (hoverlap : ∀ i : ℤ, 0 ≤ i → i < k → (i + 1) * b ≤ (h : ℤ) * a + i * (b - a + c)) :
    (Finset.Icc (0 : ℤ) k).biUnion
        (fun i ↦ Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))) =
      Finset.Icc 0 ((h : ℤ) * a + k * (b - a + c)) := by
  suffices hgen : ∀ (n : ℕ) (k : ℤ), 0 ≤ k → k ≤ (h : ℤ) → k.toNat = n →
      (∀ i : ℤ, 0 ≤ i → i < k → (i + 1) * b ≤ (h : ℤ) * a + i * (b - a + c)) →
      (Finset.Icc (0 : ℤ) k).biUnion
          (fun i ↦ Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))) =
        Finset.Icc 0 ((h : ℤ) * a + k * (b - a + c)) from
    hgen k.toNat k hk0 hkh rfl hoverlap
  intro n
  induction n with
  | zero =>
    intro k hk0 _ hkn _; have hk : k = 0 := by omega
    subst hk; simp
  | succ n ih =>
    intro k hk0 hkh hkn hov
    have hIcc : Finset.Icc (0 : ℤ) k = Finset.Icc 0 (k - 1) ∪ {k} := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hIcc, Finset.union_biUnion, Finset.singleton_biUnion,
      ih (k - 1) (by omega) (by omega) (by omega) (fun i hi1 hi2 ↦ hov i hi1 (by omega))]
    have hstep := hov (k - 1) (by omega) (by omega)
    have hng : HasNoGap ((h : ℤ) * a + (k - 1) * (b - a + c)) (k * b) := by
      rw [hasNoGap_iff]; linarith
    rw [Icc_union_Icc_of_hasNoGap (mul_nonneg hk0 (by omega)) hng, max_eq_right]
    nlinarith

private lemma two_dvd_add_one_mul_sub_int (h i₀ : ℤ) : 2 ∣ (h + i₀ + 1) * (h - i₀) := by
  rcases Int.even_or_odd (h - i₀) with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨(h + i₀ + 1) * m, by rw [hm]; ring⟩
  · exact ⟨(m + i₀ + 1) * (h - i₀), by rw [show h + i₀ + 1 = 2 * (m + i₀ + 1) by linarith]; ring⟩

private lemma floor_ha_sub_b_bounds {a b c : ℤ} (hca : c < a) (h : ℕ+) :
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    i₀ * (a - c) ≤ (h : ℤ) * a - b ∧ (h : ℤ) * a - b < (i₀ + 1) * (a - c) := by
  dsimp only
  set i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
  have hpos_q : (0 : ℚ) < (a : ℚ) - (c : ℚ) := by exact_mod_cast (by omega : (0 : ℤ) < a - c)
  have hspec := Int.floor_eq_iff.mp (rfl : i₀ = ⌊(((h : ℚ) * a - b) / (a - c))⌋)
  have h1 : (i₀ : ℚ) * ((a : ℚ) - (c : ℚ)) ≤ (h : ℚ) * a - b := (le_div_iff₀ hpos_q).mp hspec.1
  have h2 : (h : ℚ) * a - b < ((i₀ : ℚ) + 1) * ((a : ℚ) - (c : ℚ)) :=
    (div_lt_iff₀ hpos_q).mp hspec.2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-! ### 4. Floor characterization and erratum counterexamples to Theorem 7 -/

/-- Exact integer-division characterization of $i_0 = \lfloor (ha - b) / (a - c) \rfloor$. -/
theorem floor_ha_sub_b_div_eq_ediv {a b c : ℤ} (hca : c < a) (h : ℕ+) :
    ⌊(((h : ℚ) * a - b) / (a - c))⌋ = ((h : ℤ) * a - b) / (a - c) := by
  set d : ℕ := (a - c).toNat
  have hd : (d : ℤ) = a - c := Int.toNat_of_nonneg (by omega)
  have hrat : (((h : ℚ) * a - b) / (a - c)) = ((((h : ℤ) * a - b : ℤ) : ℚ) / (d : ℚ)) := by
    have hdq : (d : ℚ) = (a : ℚ) - (c : ℚ) := by exact_mod_cast hd
    rw [hdq]; push_cast; rfl
  rw [hrat, Rat.floor_intCast_div_natCast, hd]

/-- Counterexample to the unguarded two-interval formula at $a = 4, b = 6, c = 3, h = 2$:
$0 \le c < a < b \le ha$, $i_0 = 2$, and $|2A| = 19$, while the unguarded formula gives $18$. -/
theorem theorem_abc_counterexample :
    let a : ℤ := 4
    let b : ℤ := 6
    let c : ℤ := 3
    let h : ℕ+ := 2
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    (0 ≤ c ∧ c < a ∧ a < b ∧ 2 ≤ (h : ℕ) ∧ b ≤ (h : ℤ) * a) ∧
      i₀ = 2 ∧
      ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) = 19 ∧
      ((i₀ : ℚ) + 1) * b + ((h : ℚ) - i₀) * ((h : ℚ) * a + 1) -
        ((h : ℚ) + i₀ + 1) * ((h : ℚ) - i₀) * (a - c) / 2 = 18 ∧
      ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) ≠
        ((i₀ : ℚ) + 1) * b + ((h : ℚ) - i₀) * ((h : ℚ) * a + 1) -
          ((h : ℚ) + i₀ + 1) * ((h : ℚ) - i₀) * (a - c) / 2 := by
  dsimp only
  have hi₀ : ⌊((((2 : ℕ+) : ℚ) * (4 : ℤ) - (6 : ℤ)) / ((4 : ℤ) - (3 : ℤ)))⌋ = 2 := by
    rw [floor_ha_sub_b_div_eq_ediv (by norm_num : (3 : ℤ) < 4)]; norm_num
  have hsum : Finset.pnatSumset 2 (twoIntervals 4 6 3) = Finset.Icc 0 18 := by
    rw [pnatSumset_twoIntervals_eq_biUnion (by norm_num) (by norm_num)]
    ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, PNat.val_ofNat, Nat.cast_ofNat]
    refine ⟨by rintro ⟨i, hi, hx⟩; omega, fun hx ↦ ?_⟩
    by_cases h1 : x ≤ 8
    · exact ⟨0, by omega, by omega, by omega⟩
    · by_cases h2 : x ≤ 13
      · exact ⟨1, by omega, by omega, by omega⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  have hcard : ((#(Finset.pnatSumset 2 (twoIntervals 4 6 3)) : ℕ) : ℚ) = 19 := by
    rw [hsum, Int.card_Icc]; norm_num
  refine ⟨by norm_num, hi₀, hcard, ?_, ?_⟩
  · rw [hi₀]; norm_num
  · rw [hcard, hi₀]; norm_num

/-- Counterexample to the unguarded two-interval formula at $a = 4, b = 6, c = 3, h = 3$:
$i_0 = 6 > h$ and $|3A| = 28$, while the unguarded formula gives $18$. -/
theorem theorem_abc_counterexample_h3 :
    let a : ℤ := 4
    let b : ℤ := 6
    let c : ℤ := 3
    let h : ℕ+ := 3
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    (0 ≤ c ∧ c < a ∧ a < b ∧ 2 ≤ (h : ℕ) ∧ b ≤ (h : ℤ) * a) ∧
      i₀ = 6 ∧
      ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) = 28 ∧
      ((i₀ : ℚ) + 1) * b + ((h : ℚ) - i₀) * ((h : ℚ) * a + 1) -
        ((h : ℚ) + i₀ + 1) * ((h : ℚ) - i₀) * (a - c) / 2 = 18 ∧
      ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) ≠
        ((i₀ : ℚ) + 1) * b + ((h : ℚ) - i₀) * ((h : ℚ) * a + 1) -
          ((h : ℚ) + i₀ + 1) * ((h : ℚ) - i₀) * (a - c) / 2 := by
  dsimp only
  have hi₀ : ⌊((((3 : ℕ+) : ℚ) * (4 : ℤ) - (6 : ℤ)) / ((4 : ℤ) - (3 : ℤ)))⌋ = 6 := by
    rw [floor_ha_sub_b_div_eq_ediv (by norm_num : (3 : ℤ) < 4)]; norm_num
  have hsum : Finset.pnatSumset 3 (twoIntervals 4 6 3) = Finset.Icc 0 27 := by
    rw [pnatSumset_twoIntervals_eq_biUnion (by norm_num) (by norm_num)]
    ext x; simp only [Finset.mem_biUnion, Finset.mem_Icc, PNat.val_ofNat, Nat.cast_ofNat]
    refine ⟨by rintro ⟨i, hi, hx⟩; omega, fun hx ↦ ?_⟩
    by_cases h1 : x ≤ 12
    · exact ⟨0, by omega, by omega, by omega⟩
    · by_cases h2 : x ≤ 17
      · exact ⟨1, by omega, by omega, by omega⟩
      · by_cases h3 : x ≤ 22
        · exact ⟨2, by omega, by omega, by omega⟩
        · exact ⟨3, by omega, by omega, by omega⟩
  have hcard : ((#(Finset.pnatSumset 3 (twoIntervals 4 6 3)) : ℕ) : ℚ) = 28 := by
    rw [hsum, Int.card_Icc]; norm_num
  refine ⟨by norm_num, hi₀, hcard, ?_, ?_⟩
  · rw [hi₀]; norm_num
  · rw [hcard, hi₀]; norm_num

/-! ### 5. Theorem 7 — sharp repaired cases -/

/-- Exact integer sumset-size formula for $A = [0, a] \cup [b, b + c]$ when $b > ha$:
all $h + 1$ intervals $L_i$ are pairwise disjoint and $|hA| = (h + 1) + (h + 1)h(a + c)/2$. -/
theorem theorem_abc_gt_int {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hgt : (h : ℤ) * a < b) :
    2 ∣ ((h : ℤ) + 1) * (h : ℤ) ∧
      (#(Finset.pnatSumset h (twoIntervals a b c)) : ℤ) =
        ((h : ℤ) + 1) + ((h : ℤ) + 1) * (h : ℤ) * (a + c) / 2 := by
  have hdvd : 2 ∣ ((h : ℤ) + 1) * (h : ℤ) := by
    simpa using two_dvd_add_one_mul_sub_int (h : ℤ) 0
  refine ⟨hdvd, ?_⟩
  have ha : 0 ≤ a := by omega
  have hdisj := pairwiseDisjoint_L (a := a) (b := b) (c := c) (p := 0) (q := (h : ℤ)) (h := h)
    (by omega) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have : 0 ≤ i * (a - c) := mul_nonneg hi.1 (by omega)
      linarith
  rw [pnatSumset_twoIntervals_eq_biUnion ha hc, Finset.card_biUnion hdisj]
  push_cast
  have hsum := sum_interval_cards (b := b) ha hc le_rfl le_rfl (by omega : (0 : ℤ) ≤ (h : ℤ) + 1)
  obtain ⟨m, hm⟩ := hdvd
  have hmul : ((h : ℤ) + 1) * (h : ℤ) * (a + c) = 2 * (m * (a + c)) := by rw [hm]; ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  linarith

/-- Rational sumset-size formula for $A = [0, a] \cup [b, b + c]$ when $b > ha$:
$|hA| = (h + 1)(1 + h(a + c)/2)$. -/
theorem theorem_abc_gt {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hgt : (h : ℤ) * a < b) :
    ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) =
      ((h : ℚ) + 1) * (1 + (h : ℚ) * (a + c) / 2) := by
  obtain ⟨⟨m, hm⟩, hint⟩ := theorem_abc_gt_int hc hca hab hh hgt
  have hmul : ((h : ℤ) + 1) * (h : ℤ) * (a + c) = 2 * (m * (a + c)) := by rw [hm]; ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)] at hint
  have hq := congrArg (Int.cast : ℤ → ℚ) hint
  have hmq := congrArg (Int.cast : ℤ → ℚ) hm
  push_cast at hq hmq
  linarith [congrArg (· * ((a : ℚ) + (c : ℚ))) hmq]

/-- Exact integer sumset-size formula for $A = [0, a] \cup [b, b + c]$ when $hc < b \le ha$:
$|hA| = (i_0 + 1)b + (h - i_0)(ha + 1) - (h + i_0 + 1)(h - i_0)(a - c)/2$. -/
theorem theorem_abc_le_of_gt_hc_int {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hlo : (h : ℤ) * c < b) (hle : b ≤ (h : ℤ) * a) :
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    2 ∣ ((h : ℤ) + i₀ + 1) * ((h : ℤ) - i₀) ∧
      (#(Finset.pnatSumset h (twoIntervals a b c)) : ℤ) =
        (i₀ + 1) * b + ((h : ℤ) - i₀) * ((h : ℤ) * a + 1) -
          ((h : ℤ) + i₀ + 1) * ((h : ℤ) - i₀) * (a - c) / 2 := by
  dsimp only
  set i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
  have hdvd : 2 ∣ ((h : ℤ) + i₀ + 1) * ((h : ℤ) - i₀) :=
    two_dvd_add_one_mul_sub_int (h : ℤ) i₀
  refine ⟨hdvd, ?_⟩
  have ha : 0 ≤ a := by omega
  obtain ⟨hi₀_le_mul, hi₀_lt_mul⟩ := floor_ha_sub_b_bounds (b := b) hca h
  have hi₀_nonneg : 0 ≤ i₀ := by nlinarith
  have hi₀_lt_h : i₀ < (h : ℤ) := by nlinarith
  let L : ℤ → Finset ℤ := fun i ↦ Finset.Icc (i * b) ((h : ℤ) * a + i * (b - a + c))
  have hsplit : Finset.Icc (0 : ℤ) (h : ℤ) =
      Finset.Icc 0 (i₀ + 1) ∪ Finset.Icc (i₀ + 2) (h : ℤ) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  rw [pnatSumset_twoIntervals_eq_biUnion ha hc, hsplit, Finset.union_biUnion]
  have hL0 : (Finset.Icc (0 : ℤ) (i₀ + 1)).biUnion L =
      Finset.Icc 0 ((h : ℤ) * a + (i₀ + 1) * (b - a + c)) := by
    refine biUnion_Icc_eq_Icc_of_overlap hc hca hab (by omega) (by omega) fun i hi0 hilt ↦ ?_
    have : i * (a - c) ≤ i₀ * (a - c) := mul_le_mul_of_nonneg_right (by omega) (by omega)
    linarith
  have hdisj_tail : ((Finset.Icc (i₀ + 2) (h : ℤ)) : Set ℤ).PairwiseDisjoint L :=
    pairwiseDisjoint_L (by omega) fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have : (i₀ + 1) * (a - c) ≤ i * (a - c) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
  have hdisj_head : Disjoint ((Finset.Icc (0 : ℤ) (i₀ + 1)).biUnion L)
      ((Finset.Icc (i₀ + 2) (h : ℤ)).biUnion L) := by
    rw [hL0, Finset.disjoint_left]
    intro x hx1 hx2; rw [Finset.mem_Icc] at hx1
    obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hx2
    rw [Finset.mem_Icc] at hj hxj
    have h2 : (i₀ + 2) * b ≤ j * b := mul_le_mul_of_nonneg_right hj.1 (by omega)
    linarith
  rw [Finset.card_union_of_disjoint hdisj_head, hL0, Finset.card_biUnion hdisj_tail]
  push_cast
  have hL0_card : (#(Finset.Icc 0 ((h : ℤ) * a + (i₀ + 1) * (b - a + c))) : ℤ) =
      (h : ℤ) * a + (i₀ + 1) * (b - a + c) + 1 := by
    have : 0 ≤ (i₀ + 1) * (b - a + c) := mul_nonneg (by omega) (by omega)
    have : 0 ≤ (h : ℤ) * a := mul_nonneg (by omega) ha
    rw [Int.card_Icc]; omega
  rw [hL0_card]
  have hsum := sum_interval_cards (a := a) (b := b) (c := c) (h := h) ha hc
    (by omega : 0 ≤ i₀ + 2) le_rfl (by omega : i₀ + 2 ≤ (h : ℤ) + 1)
  obtain ⟨m, hm⟩ := hdvd
  have hmul : ((h : ℤ) + i₀ + 1) * ((h : ℤ) - i₀) * (a - c) = 2 * (m * (a - c)) := by
    rw [hm]; ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hpoly : 2 * (((h : ℤ) * a + (i₀ + 1) * (b - a + c) + 1) +
      ∑ i ∈ Finset.Icc (i₀ + 2) (h : ℤ), (#(L i) : ℤ)) =
      2 * ((i₀ + 1) * b + ((h : ℤ) - i₀) * ((h : ℤ) * a + 1) - m * (a - c)) := by
    rw [mul_add, hsum]; linarith
  linarith

/-- Rational sumset-size formula for $A = [0, a] \cup [b, b + c]$ when $hc < b \le ha$:
$|hA| = (i_0 + 1)b + (h - i_0)(ha + 1) - (h + i_0 + 1)(h - i_0)(a - c)/2$. -/
theorem theorem_abc_le_of_gt_hc {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hlo : (h : ℤ) * c < b) (hle : b ≤ (h : ℤ) * a) :
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) =
      ((i₀ : ℚ) + 1) * b + ((h : ℚ) - i₀) * ((h : ℚ) * a + 1) -
        ((h : ℚ) + i₀ + 1) * ((h : ℚ) - i₀) * (a - c) / 2 := by
  dsimp only
  obtain ⟨⟨m, hm⟩, hint⟩ := theorem_abc_le_of_gt_hc_int hc hca hab hh hlo hle
  generalize ⌊(((h : ℚ) * a - b) / (a - c))⌋ = i₀ at hm hint ⊢
  have hmul : ((h : ℤ) + i₀ + 1) * ((h : ℤ) - i₀) * (a - c) = 2 * (m * (a - c)) := by
    rw [hm]; ring
  rw [hmul, Int.mul_ediv_cancel_left _ (by norm_num)] at hint
  have hq := congrArg (Int.cast : ℤ → ℚ) hint
  have hmq := congrArg (Int.cast : ℤ → ℚ) hm
  push_cast at hq hmq
  linarith [congrArg (· * ((a : ℚ) - (c : ℚ))) hmq]

/-- Boundary regime $b \le hc$ ($i_0 \ge h$): consecutive intervals $L_0, \dots, L_h$ all overlap,
so $hA = [0, h(b + c)]$ and $|hA| = h(b + c) + 1$. -/
theorem theorem_abc_le_hc {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hle : b ≤ (h : ℤ) * c) :
    Finset.pnatSumset h (twoIntervals a b c) = Finset.Icc 0 ((h : ℤ) * (b + c)) ∧
      (#(Finset.pnatSumset h (twoIntervals a b c)) : ℤ) = (h : ℤ) * (b + c) + 1 := by
  have ha : 0 ≤ a := by omega
  have hsum : Finset.pnatSumset h (twoIntervals a b c) = Finset.Icc 0 ((h : ℤ) * (b + c)) := by
    rw [pnatSumset_twoIntervals_eq_biUnion ha hc]
    have hmerge := biUnion_Icc_eq_Icc_of_overlap (h := h) hc hca hab
      (k := (h : ℤ)) (by omega) le_rfl fun i hi0 hih ↦ by
        have : i * (a - c) ≤ (h : ℤ) * (a - c) := mul_le_mul_of_nonneg_right (by omega) (by omega)
        linarith
    rw [hmerge]; congr 1; ring
  refine ⟨hsum, ?_⟩
  have hnonneg : 0 ≤ (h : ℤ) * (b + c) := mul_nonneg (by omega) (by omega)
  rw [hsum, Int.card_Icc]; omega

/-- Unified clamped formula covering all $a < b \le ha$: setting $m = \min(i_0, h - 1)$ recovers
both $hc < b \le ha$ and $b \le hc$ in a single expression. -/
theorem theorem_abc_le_clamped {a b c : ℤ} (hc : 0 ≤ c) (hca : c < a) (hab : a < b)
    {h : ℕ+} (hh : 2 ≤ (h : ℕ)) (hle : b ≤ (h : ℤ) * a) :
    let i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
    let m : ℤ := min i₀ ((h : ℤ) - 1)
    ((#(Finset.pnatSumset h (twoIntervals a b c)) : ℕ) : ℚ) =
      ((m : ℚ) + 1) * b + ((h : ℚ) - m) * ((h : ℚ) * a + 1) -
        ((h : ℚ) + m + 1) * ((h : ℚ) - m) * (a - c) / 2 := by
  dsimp only
  set i₀ : ℤ := ⌊(((h : ℚ) * a - b) / (a - c))⌋
  obtain ⟨hi₀_le_mul, hi₀_lt_mul⟩ := floor_ha_sub_b_bounds (b := b) hca h
  by_cases hlt : (h : ℤ) * c < b
  · have hi₀_lt : i₀ < (h : ℤ) := by nlinarith
    rw [min_eq_left (by omega : i₀ ≤ (h : ℤ) - 1)]
    exact theorem_abc_le_of_gt_hc hc hca hab hh hlt hle
  · push Not at hlt
    have hi₀_ge : (h : ℤ) ≤ i₀ := by nlinarith
    rw [min_eq_right (by omega : (h : ℤ) - 1 ≤ i₀)]
    have hcard := congrArg (Int.cast : ℤ → ℚ) (theorem_abc_le_hc hc hca hab hh hlt).2
    push_cast at hcard ⊢
    linarith

/-! ### 6. Corollary 4 -/

private lemma twoIntervals_zero_eq (a b : ℤ) :
    twoIntervals a b 0 = Finset.Icc 0 a ∪ {b} := by
  rw [twoIntervals_def, add_zero, Finset.Icc_self]

private lemma floor_cor_ab {h : ℕ+} {k i₀ r : ℕ} (hk : 3 ≤ k) (hi₀ : i₀ ≤ (h : ℕ))
    (hr : r ≤ k - 3) {b : ℤ}
    (hb : b = (((h : ℕ) - i₀ : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) - (r : ℤ)) :
    ⌊(((h : ℚ) * ((k - 2 : ℕ) : ℤ) - b) / (((k - 2 : ℕ) : ℤ) - ((0 : ℤ) : ℚ)))⌋ = (i₀ : ℤ) := by
  have ha : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := by omega
  rw [floor_ha_sub_b_div_eq_ediv ha, sub_zero]
  have hnum : (h : ℤ) * ((k - 2 : ℕ) : ℤ) - b = (r : ℤ) + ((k - 2 : ℕ) : ℤ) * (i₀ : ℤ) := by
    rw [hb, Int.ofNat_sub hi₀]; ring
  rw [hnum, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    zero_add]

/-- Large-$b$ sumset size for $A = [0, k - 2] \cup \{b\}$: if $b > h(k - 2)$, then
$|hA| = (h + 1)(1 + h(k - 2)/2)$. -/
theorem corollary_ab_gt {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) {b : ℤ}
    (hb : (h : ℤ) * ((k - 2 : ℕ) : ℤ) < b) :
    ((#(Finset.pnatSumset h (Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {b})) : ℕ) : ℚ) =
      ((h : ℚ) + 1) * (1 + (h : ℚ) * ((k - 2 : ℕ) : ℚ) / 2) := by
  rw [← twoIntervals_zero_eq]
  have ha : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := by omega
  simpa using theorem_abc_gt le_rfl ha (by nlinarith) hh hb

/-- Evenness of $(h + i_0 + 1)(h - i_0)$ in $\mathbb{N}$ for $i_0 \le h$. -/
theorem even_mul_sub_add_one {h i₀ : ℕ} (hi₀ : i₀ ≤ h) : Even ((h + i₀ + 1) * (h - i₀)) := by
  rcases Nat.even_or_odd (h - i₀) with he | ⟨m, hm⟩
  · exact he.mul_left _
  · exact Even.mul_right ⟨m + i₀ + 1, by omega⟩ _

/-- Exact natural-number sumset size for $A = [0, k - 2] \cup \{b\}$ with
$b = (h - i_0)(k - 2) - r$, $i_0 \in [0, h - 2]$, and $r \in [0, k - 3]$. -/
theorem corollary_ab_mem_nat {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k)
    {i₀ r : ℕ} (hi₀ : i₀ ≤ (h : ℕ) - 2) (hr : r ≤ k - 3) :
    let b : ℕ := ((h : ℕ) - i₀) * (k - 2) - r
    #(Finset.pnatSumset h (Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {(b : ℤ)})) =
      (i₀ + 1) * b + ((h : ℕ) - i₀) * ((h : ℕ) * (k - 2) + 1) -
        ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) * (k - 2) / 2 := by
  dsimp only
  set b : ℕ := ((h : ℕ) - i₀) * (k - 2) - r
  have h2mul : 2 * (k - 2) ≤ ((h : ℕ) - i₀) * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
  have hb_eq : (b : ℤ) = (((h : ℕ) - i₀ : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) - (r : ℤ) := by
    rw [Int.ofNat_sub (by omega)]; push_cast; rfl
  rw [← twoIntervals_zero_eq]
  have ha : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := by omega
  have hle : (b : ℤ) ≤ (h : ℤ) * ((k - 2 : ℕ) : ℤ) := by
    have : (((h : ℕ) - i₀ : ℕ) : ℤ) ≤ (h : ℤ) := by omega
    nlinarith
  have hint := (theorem_abc_le_of_gt_hc_int le_rfl ha (by omega) hh (by omega) hle).2
  rw [floor_cor_ab hk (by omega) hr hb_eq, sub_zero] at hint
  obtain ⟨m, hm⟩ := even_mul_sub_add_one (by omega : i₀ ≤ (h : ℕ))
  have hprod_nat : ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) * (k - 2) = 2 * (m * (k - 2)) := by
    rw [show ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) = 2 * m by omega]; ring
  have hsub_int : ((h : ℤ) - (i₀ : ℤ)) = (((h : ℕ) - i₀ : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by omega)]
  have hprod_int : ((h : ℤ) + (i₀ : ℤ) + 1) * ((h : ℤ) - (i₀ : ℤ)) * ((k - 2 : ℕ) : ℤ) =
      2 * ((m : ℤ) * ((k - 2 : ℕ) : ℤ)) := by
    rw [hsub_int]; exact_mod_cast hprod_nat
  rw [hprod_int, Int.mul_ediv_cancel_left _ (by norm_num), hsub_int] at hint
  rw [hprod_nat, Nat.mul_div_right _ (by norm_num)]
  have hcast : (#(Finset.pnatSumset h (twoIntervals ((k - 2 : ℕ) : ℤ) (b : ℤ) 0)) : ℤ) =
      (((i₀ + 1) * b + ((h : ℕ) - i₀) * ((h : ℕ) * (k - 2) + 1) : ℕ) : ℤ) -
        ((m * (k - 2) : ℕ) : ℤ) := by
    push_cast; linarith
  omega

/-- Unique parameterization $b = (h - i_0)(k - 2) - r$ ($i_0 \in [0, h - 2]$, $r \in [0, k - 3]$)
for $b \in [k - 1, h(k - 2)]$ and the resulting sumset size of $A = [0, k - 2] \cup \{b\}$. -/
theorem corollary_ab_mem {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) {b : ℤ}
    (hb_lo : ((k - 1 : ℕ) : ℤ) ≤ b) (hb_hi : b ≤ (h : ℤ) * ((k - 2 : ℕ) : ℤ)) :
    (∃! p : ℕ × ℕ,
      p.1 ≤ (h : ℕ) - 2 ∧ p.2 ≤ k - 3 ∧
        b = (((h : ℕ) - p.1 : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) - (p.2 : ℤ)) ∧
      ∀ i₀ r : ℕ, i₀ ≤ (h : ℕ) - 2 → r ≤ k - 3 →
        b = (((h : ℕ) - i₀ : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) - (r : ℤ) →
        ((#(Finset.pnatSumset h (Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {b})) : ℕ) : ℚ) =
          ((i₀ : ℚ) + 1) * b + (((h : ℕ) - i₀ : ℕ) : ℚ) * ((h : ℚ) * ((k - 2 : ℕ) : ℚ) + 1) -
            ((h : ℚ) + i₀ + 1) * (((h : ℕ) - i₀ : ℕ) : ℚ) * ((k - 2 : ℕ) : ℚ) / 2 := by
  constructor
  · set a : ℕ := k - 2
    have ha_pos : 0 < a := by omega
    set d : ℕ := ((h : ℤ) * (a : ℤ) - b).toNat
    have hd_eq : (d : ℤ) = (h : ℤ) * (a : ℤ) - b := Int.toNat_of_nonneg (by omega)
    refine ⟨(d / a, d % a), ?_, ?_⟩
    · have hd_lt : d < ((h : ℕ) - 1) * a := by
        have h1 : (d : ℤ) < (((h : ℕ) - 1 : ℕ) : ℤ) * (a : ℤ) := by
          rw [hd_eq, Int.ofNat_sub (by omega : 1 ≤ (h : ℕ)), Nat.cast_one]
          have : (a : ℤ) + 1 = ((k - 1 : ℕ) : ℤ) := by omega
          linarith
        exact_mod_cast h1
      have hdiv_lt : d / a < (h : ℕ) - 1 := (Nat.div_lt_iff_lt_mul ha_pos).mpr hd_lt
      have hmod_lt : d % a < a := Nat.mod_lt d ha_pos
      refine ⟨by omega, by omega, ?_⟩
      have hdm_z : (a : ℤ) * (d / a : ℕ) + (d % a : ℕ) = (h : ℤ) * (a : ℤ) - b := by
        rw [← hd_eq]; exact_mod_cast Nat.div_add_mod d a
      rw [Int.ofNat_sub (by omega : d / a ≤ (h : ℕ))]; linarith
    · rintro ⟨i₀, r⟩ ⟨hi₀, hr, hbe⟩
      have hmul : d = a * i₀ + r := by
        have h1 : (d : ℤ) = (a : ℤ) * (i₀ : ℤ) + (r : ℤ) := by
          rw [hd_eq, hbe, Int.ofNat_sub (by omega : i₀ ≤ (h : ℕ))]; ring
        exact_mod_cast h1
      have hr_lt : r < a := by omega
      ext
      · dsimp only; rw [hmul, Nat.mul_add_div ha_pos, Nat.div_eq_of_lt hr_lt, add_zero]
      · dsimp only; rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  · intro i₀ r hi₀ hr hbe
    rw [← twoIntervals_zero_eq]
    have ha : (0 : ℤ) < ((k - 2 : ℕ) : ℤ) := by omega
    have hth := theorem_abc_le_of_gt_hc le_rfl ha (by omega) hh (by omega) hb_hi
    dsimp only at hth
    rw [floor_cor_ab hk (by omega) hr hbe] at hth
    rw [hth, Nat.cast_sub (by omega : i₀ ≤ (h : ℕ))]; simp

/-! ### 7. Corollaries 5–7 (`\label{explicit:corollary:ab2}`, `ak`, `AP`) -/

private lemma card_Icc_union_singleton {k : ℕ} (hk : 3 ≤ k) {b : ℤ}
    (hb : ((k - 2 : ℕ) : ℤ) < b) :
    #(Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {b}) = k := by
  rw [← twoIntervals_zero_eq]
  have h := card_twoIntervals (a := ((k - 2 : ℕ) : ℤ)) (b := b) (c := 0) (by omega) le_rfl hb
  omega

/-- Explicit elements of $\mathcal{R}_{\mathbb{Z}}(h, 4)$ for all $h \ge 2$ from $4$-element
sets $A = [0, 2] \cup \{b\}$. -/
theorem corollary_ab2 {h : ℕ+} (hh : 2 ≤ (h : ℕ)) :
    ((h : ℕ) + 1) ^ 2 ∈ Finset.sumsetSizeSet ℤ h 4 ∧
      ∀ i₀ ∈ Set.Icc 0 ((h : ℕ) - 2), ∀ r ∈ Set.Icc 0 1,
        (i₀ + 1) * (2 * ((h : ℕ) - i₀) - r) + ((h : ℕ) - i₀) ^ 2 ∈
          Finset.sumsetSizeSet ℤ h 4 := by
  constructor
  · rw [Finset.mem_sumsetSizeSet_iff]
    set b : ℤ := 2 * (h : ℤ) + 1
    refine ⟨Finset.Icc 0 ((4 - 2 : ℕ) : ℤ) ∪ {b},
      card_Icc_union_singleton (by norm_num) (by omega), ?_⟩
    have hgt := corollary_ab_gt hh (k := 4) (by norm_num) (b := b) (by omega)
    have hq : ((#(Finset.pnatSumset h (Finset.Icc 0 ((4 - 2 : ℕ) : ℤ) ∪ {b})) : ℕ) : ℚ) =
        ((((h : ℕ) + 1) ^ 2 : ℕ) : ℚ) := by
      rw [hgt]; push_cast; ring
    exact_mod_cast hq
  · intro i₀ hi₀ r hr
    rw [Set.mem_Icc] at hi₀ hr; rw [Finset.mem_sumsetSizeSet_iff]
    set b : ℕ := ((h : ℕ) - i₀) * (4 - 2) - r
    have hb_eq : b = 2 * ((h : ℕ) - i₀) - r := by dsimp only [b]; ring_nf
    refine ⟨Finset.Icc 0 ((4 - 2 : ℕ) : ℤ) ∪ {(b : ℤ)},
      card_Icc_union_singleton (by norm_num) (by omega), ?_⟩
    have hnat := corollary_ab_mem_nat hh (k := 4) (by norm_num) hi₀.2 (by omega : r ≤ 4 - 3)
    change #(Finset.pnatSumset h (Finset.Icc 0 ((4 - 2 : ℕ) : ℤ) ∪ {(b : ℤ)})) =
      (i₀ + 1) * b + ((h : ℕ) - i₀) * ((h : ℕ) * (4 - 2) + 1) -
        ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) * (4 - 2) / 2 at hnat
    have hcalc : ((h : ℕ) - i₀) * ((h : ℕ) * (4 - 2) + 1) =
        ((h : ℕ) - i₀) ^ 2 + ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) := by
      zify [show i₀ ≤ (h : ℕ) by omega]; ring
    rw [hnat, show ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) * (4 - 2) / 2 =
        ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) by norm_num,
      hcalc, ← add_assoc, Nat.add_sub_cancel, hb_eq]

/-- For all $h \ge 2$ and $k \ge 3$, $hk \in \mathcal{R}_{\mathbb{Z}}(h, k)$, witnessed by
$A = [0, k - 2] \cup \{k\}$. -/
theorem corollary_ak {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    (h : ℕ) * k ∈ Finset.sumsetSizeSet ℤ h k := by
  rw [Finset.mem_sumsetSizeSet_iff]
  refine ⟨Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {(k : ℤ)},
    card_Icc_union_singleton hk (by omega), ?_⟩
  by_cases hk4 : 4 ≤ k
  · have hnat := corollary_ab_mem_nat hh hk (i₀ := (h : ℕ) - 2) (r := k - 4) le_rfl (by omega)
    dsimp only at hnat
    rw [show (h : ℕ) - ((h : ℕ) - 2) = 2 by omega] at hnat
    rw [show 2 * (k - 2) - (k - 4) = k by omega] at hnat
    rw [hnat, show ((h : ℕ) + ((h : ℕ) - 2) + 1) * 2 * (k - 2) / 2 =
        ((h : ℕ) + ((h : ℕ) - 2) + 1) * (k - 2) by
      rw [show ((h : ℕ) + ((h : ℕ) - 2) + 1) * 2 * (k - 2) =
          (((h : ℕ) + ((h : ℕ) - 2) + 1) * (k - 2)) * 2 by ring,
        Nat.mul_div_left _ (by norm_num)]]
    have hle_nat : ((h : ℕ) + ((h : ℕ) - 2) + 1) * (k - 2) ≤
        ((h : ℕ) - 2 + 1) * k + 2 * ((h : ℕ) * (k - 2) + 1) := by
      have h2 := Nat.mul_le_mul_right (k - 2) (show (h : ℕ) + ((h : ℕ) - 2) + 1 ≤ 2 * (h : ℕ) by
        omega)
      have h3 : 2 * (h : ℕ) * (k - 2) = 2 * ((h : ℕ) * (k - 2)) := by ring
      omega
    zify [hle_nat, show 2 ≤ (h : ℕ) by omega, show 2 ≤ k by omega]; ring
  · have hk3 : k = 3 := by omega
    subst hk3
    by_cases hh3 : 3 ≤ (h : ℕ)
    · have hnat := corollary_ab_mem_nat hh (k := 3) le_rfl (i₀ := (h : ℕ) - 3) (r := 0)
        (by omega) le_rfl
      dsimp only at hnat
      rw [show (h : ℕ) - ((h : ℕ) - 3) = 3 by omega] at hnat
      rw [hnat, show ((h : ℕ) + ((h : ℕ) - 3) + 1) * 3 * (3 - 2) / 2 = 3 * ((h : ℕ) - 1) by
        rw [show ((h : ℕ) + ((h : ℕ) - 3) + 1) * 3 * (3 - 2) = 2 * (3 * ((h : ℕ) - 1)) by omega,
          Nat.mul_div_right _ (by norm_num)]]
      omega
    · have hh2 : (h : ℕ) = 2 := by omega
      have hgt := corollary_ab_gt hh (k := 3) le_rfl (b := 3) (by omega)
      have hq : ((#(Finset.pnatSumset h (Finset.Icc 0 ((3 - 2 : ℕ) : ℤ) ∪ {(3 : ℤ)})) : ℕ) : ℚ) =
          (((h : ℕ) * 3 : ℕ) : ℚ) := by
        rw [hgt, hh2]; norm_num
      exact_mod_cast hq

/-- For each $i_0 \in [0, h - 2]$, $\mathcal{R}_{\mathbb{Z}}(h, k)$ contains an arithmetic
progression of step $i_0 + 1$ over $b \in [(h - i_0)(k - 2) - (k - 3), (h - i_0)(k - 2)]$. -/
theorem corollary_AP {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) {i₀ : ℕ}
    (hi₀ : i₀ ≤ (h : ℕ) - 2) :
    ∀ b ∈ Set.Icc (((h : ℕ) - i₀) * (k - 2) - (k - 3)) (((h : ℕ) - i₀) * (k - 2)),
      (i₀ + 1) * b + ((h : ℕ) - i₀) * ((h : ℕ) * (k - 2) + 1) -
        ((h : ℕ) + i₀ + 1) * ((h : ℕ) - i₀) * (k - 2) / 2 ∈ Finset.sumsetSizeSet ℤ h k := by
  intro b hb
  rw [Set.mem_Icc] at hb
  set r : ℕ := ((h : ℕ) - i₀) * (k - 2) - b
  have hmul_ge : 2 * (k - 2) ≤ ((h : ℕ) - i₀) * (k - 2) := Nat.mul_le_mul_right (k - 2) (by omega)
  have hr_le : r ≤ k - 3 := by omega
  have hb_eq : ((h : ℕ) - i₀) * (k - 2) - r = b := by omega
  rw [Finset.mem_sumsetSizeSet_iff]
  refine ⟨Finset.Icc 0 ((k - 2 : ℕ) : ℤ) ∪ {(b : ℤ)},
    card_Icc_union_singleton hk (by omega), ?_⟩
  have hnat := corollary_ab_mem_nat hh hk hi₀ hr_le
  dsimp only at hnat; rwa [hb_eq] at hnat

/-- Evenness of $h^2 (k - 2) + hk$ for $k \ge 2$, ensuring exact integer division by $2$. -/
theorem even_corollary_AP_upper (h : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    Even (h ^ 2 * (k - 2) + h * k) := by
  have heq : h ^ 2 * (k - 2) + h * k = h * (h + 1) * (k - 2) + 2 * h := by
    zify [hk]; ring
  rw [heq]
  exact ((Nat.even_mul_succ_self h).mul_right (k - 2)).add ⟨h, by ring⟩

/-- Exactness of the rational cast for $(h^2 (k - 2) + hk) / 2$ when $k \ge 2$. -/
theorem corollary_AP_upper_ratCast (h : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (((h ^ 2 * (k - 2) + h * k) / 2 : ℕ) : ℚ) =
      (h : ℚ) ^ 2 * ((k - 2 : ℕ) : ℚ) / 2 + (h : ℚ) * k / 2 := by
  obtain ⟨m, hm⟩ := even_corollary_AP_upper h hk
  have h2m : h ^ 2 * (k - 2) + h * k = 2 * m := by omega
  rw [h2m, Nat.mul_div_right _ (by norm_num)]
  have hq : (h : ℚ) ^ 2 * ((k - 2 : ℕ) : ℚ) + (h : ℚ) * k = 2 * (m : ℚ) := by exact_mod_cast h2m
  linarith

/-- For $h \ge 2$ and $k \ge 3$, $\mathcal{R}_{\mathbb{Z}}(h, k)$ contains the integer interval
$[\frac{h^2(k - 2) + hk}{2} - k + 3, \frac{h^2(k - 2) + hk}{2}]$. -/
theorem corollary_AP_Icc {h : ℕ+} (hh : 2 ≤ (h : ℕ)) {k : ℕ} (hk : 3 ≤ k) :
    Set.Icc (((h : ℕ) ^ 2 * (k - 2) + (h : ℕ) * k) / 2 + 3 - k)
      (((h : ℕ) ^ 2 * (k - 2) + (h : ℕ) * k) / 2) ⊆ Finset.sumsetSizeSet ℤ h k := by
  intro t ht; rw [Set.mem_Icc] at ht
  set U : ℕ := ((h : ℕ) ^ 2 * (k - 2) + (h : ℕ) * k) / 2
  obtain ⟨m, hm⟩ := even_corollary_AP_upper (h : ℕ) (by omega : 2 ≤ k)
  have h2U : 2 * U = (h : ℕ) ^ 2 * (k - 2) + (h : ℕ) * k := by omega
  have hU_ge : k ≤ U := by
    have h4 := Nat.mul_le_mul_right (k - 2) (show 4 ≤ (h : ℕ) ^ 2 by nlinarith)
    have h2 := Nat.mul_le_mul_right k hh
    omega
  obtain ⟨p, hp⟩ := even_mul_sub_add_one (h := (h : ℕ)) (i₀ := 0) (Nat.zero_le _)
  have h1 : 2 * (p * (k - 2)) = ((h : ℕ) + 1) * (h : ℕ) * (k - 2) := by
    have hp' : ((h : ℕ) + 1) * (h : ℕ) = 2 * p := by simp at hp; omega
    rw [← mul_assoc, ← hp']
  have h2p : ((h : ℕ) + 0 + 1) * ((h : ℕ) - 0) * (k - 2) / 2 = p * (k - 2) := by
    rw [show ((h : ℕ) + 0 + 1) * ((h : ℕ) - 0) * (k - 2) = 2 * (p * (k - 2)) by rw [h1]; simp,
      Nat.mul_div_right _ (by norm_num)]
  have hle_p : p * (k - 2) ≤ (h : ℕ) * ((h : ℕ) * (k - 2) + 1) := by
    have hmul := Nat.mul_le_mul_right (k - 2)
      (show ((h : ℕ) + 1) * (h : ℕ) ≤ 2 * ((h : ℕ) * (h : ℕ)) by nlinarith)
    have : 2 * (p * (k - 2)) ≤ 2 * ((h : ℕ) * ((h : ℕ) * (k - 2) + 1)) := by rw [h1]; linarith
    omega
  have hU_shift : U = (h : ℕ) * (k - 2) +
      ((h : ℕ) * ((h : ℕ) * (k - 2) + 1) - p * (k - 2)) := by
    have h2 : 2 * ((h : ℕ) * (k - 2) + ((h : ℕ) * ((h : ℕ) * (k - 2) + 1) - p * (k - 2))) =
        (h : ℕ) ^ 2 * (k - 2) + (h : ℕ) * k := by
      zify [hle_p]
      have h1z : (2 : ℤ) * ((p : ℤ) * ((k - 2 : ℕ) : ℤ)) =
          (((h : ℕ) : ℤ) + 1) * ((h : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) := by exact_mod_cast h1
      rw [show (k : ℤ) = ((k - 2 : ℕ) : ℤ) + 2 by omega]; linarith
    omega
  set b : ℕ := (h : ℕ) * (k - 2) - (U - t)
  have h2k : k - 3 ≤ (h : ℕ) * (k - 2) := by
    have := Nat.mul_le_mul_right (k - 2) hh; omega
  have hb_mem : b ∈ Set.Icc (((h : ℕ) - 0) * (k - 2) - (k - 3)) (((h : ℕ) - 0) * (k - 2)) := by
    rw [Set.mem_Icc, Nat.sub_zero]; constructor <;> omega
  have hAP := corollary_AP hh hk (i₀ := 0) (Nat.zero_le _) b hb_mem
  have hval : (0 + 1) * b + ((h : ℕ) - 0) * ((h : ℕ) * (k - 2) + 1) -
      ((h : ℕ) + 0 + 1) * ((h : ℕ) - 0) * (k - 2) / 2 = t := by
    rw [h2p, Nat.sub_zero, zero_add, one_mul]; omega
  rwa [hval] at hAP

end Papers.arxiv_2505_05329
