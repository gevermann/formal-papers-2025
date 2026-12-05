module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Castello, Paolo Santonastaso, Martin
   Scotti, "The maximum number of nonzero weights of linear rank-metric codes",
   arXiv:2512.13162 (v1), https://arxiv.org/abs/2512.13162. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13162.Systems

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Number of Nonzero Rank Weights in the Large-Length Regime ($n > m$)

This module formalizes under standard Lean axioms the complete solution in the large-length
regime $n > m$ (`k ≤ n ≤ k * m`) for the maximum number $L_{\mathrm{rk}}(n, m, k, q)$ of nonzero
rank weights of a nondegenerate $[n, k]_{q^m/q}$ linear rank-metric code from Castello,
Santonastaso, and Scotti, *The maximum number of nonzero weights of linear rank-metric codes*
(`arXiv:2512.13162v1`).

## Main declarations

* `largeLengthShiftSet`, `largeLengthShift`, `largeLengthShift_eq_sInf_rat`, `largeLengthShift_le`,
  `largeLengthShift_eq_zero_iff`, `div_two_pow_largeLengthShift_eq_one`:
  the shift set $H$ and minimal shift $z = \min H$ when $t + 2 \le a$, rational floor-free
  characterization, bound $z \le t$, criterion $z = 0 \iff 2^{t + 1} \le a$, and exact quotient
  $\lfloor (a - z) / 2^{t + 1 - z} \rfloor = 1$ for $0 < z$.
* `largeLengthTuple`, `sum_largeLengthTuple`, `one_le_largeLengthTuple`, `largeLengthTuple_le_deg`,
  `largeLengthCode`, `finrank_largeLengthCode`, `isNondegenerateRankCode_largeLengthCode`:
  the three-branch block-length partition $\mathbf{n} \in \mathbb{N}^k$ for $n > m$ and the
  associated nondegenerate $[n, k]$ block-diagonal power code $\mathcal{C}_{x, \mathbf{n}}$.
* `rankWeightSpectrum_largeLengthCode`, `ncard_rankWeightSpectrum_largeLengthCode`,
  `sub_largeLengthParam_le_maxCodeWeightSpectrumSize`, `sub_largeLengthParam_le_maxNumRankWeights`:
  exact consecutive rank-weight spectrum $\mathrm{WS}(\mathcal{C}_{x, \mathbf{n}}) = [h, m]$,
  lower bound $L_{\mathrm{rk}}(n, m, k, q) \ge m - h + 1$, and worked parameter examples.
* `exists_superIncreasing_largeLength`, `ncard_rankWeightSpectrum_le_sub_largeLengthParam`,
  `maxCodeWeightSpectrumSize_le_sub_largeLengthParam`, `maxNumRankWeights_le_sub_largeLengthParam`:
  super-increasing weight extraction in $\{1, \dots, m\}$ and trace-dual geometric upper bound
  $L_{\mathrm{rk}}(n, m, k, q) \le m - h + 1$.
* `maxCodeWeightSpectrumSize_eq_of_finrank_lt`, `maxNumRankWeights_eq_of_gt`,
  `isLRkOptimal_largeLengthCode`, `exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow`,
  `exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow_int`,
  `exists_isNondegenerate_and_isFWSRankCode_params_iff`,
  `minRankDist_le_largeLengthParam_of_isLRkOptimal`:
  exact evaluation $L_{\mathrm{rk}}(n, m, k, q) = m - h + 1$, $L_{\mathrm{rk}}$-optimality of
  $\mathcal{C}_{x, \mathbf{n}}$, FWS characterization $a < 2^{t + 2}$ (over a fixed extension and
  by parameter tuple), and minimum-distance bound $d(\mathcal{C}) \le h$ for
  $L_{\mathrm{rk}}$-optimal codes.

## Source correspondence

* `main.tex`, Section 4, Theorem 4.2 (`\label{thm:big_n}`,
  `lines 964–970`): `maxCodeWeightSpectrumSize_eq_of_finrank_lt`, `maxNumRankWeights_eq_of_gt`.
* `main.tex`, Section 4.2, Construction B
  (`\label{constr:casen>m}`, `lines 1093–1148`): `largeLengthShiftSet`, `largeLengthShift`,
  `largeLengthTuple`, `largeLengthCode`.
* `main.tex`, Section 4.2, Theorem 4.7,
  Corollary 4.8, and Example 4.9 (`lines 1152–1509`):
  `rankWeightSpectrum_largeLengthCode`, `ncard_rankWeightSpectrum_largeLengthCode`,
  `sub_largeLengthParam_le_maxCodeWeightSpectrumSize`, `sub_largeLengthParam_le_maxNumRankWeights`,
  `largeLengthExample_11_5_4`, `largeLengthExample_12_7_6`, `largeLengthExample_12_3_10`.
* `main.tex`, Section 4.2, Lemma 4.10 and Theorem 4.11 (`\label{th:boundcasen>m}`,
  `lines 1522–1593`): `exists_superIncreasing_largeLength`,
  `ncard_rankWeightSpectrum_le_sub_largeLengthParam`,
  `maxCodeWeightSpectrumSize_le_sub_largeLengthParam`, `maxNumRankWeights_le_sub_largeLengthParam`.
* `main.tex`, Section 4.2, Proposition 4.12, Example 4.13 (`lines 1601–1631`), Corollary 4.15
  (`\label{prop:existenceofLoptimal}`, `line 1775`), and Remark 4.18 (`\label{rmk:nlargeandsgeqd}`,
  `lines 1799–1812`): `isFWSRankCode_largeLengthCode_iff`,
  `exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow`,
  `exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow_int`,
  `exists_isNondegenerate_and_isFWSRankCode_params_iff`, `largeLengthFWSExample_10_6_4`,
  `largeLengthFWSExample_7_3_6`, `isLRkOptimal_largeLengthCode`,
  `minRankDist_le_largeLengthParam_of_isLRkOptimal`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2512_13162

/-! ### 1. Shift Parameter $z$, Block Partition $\mathbf{n}$, and Code Construction -/

/-- The bounded shift set
$H = \{ i \le t + 1 \mid 1 \le \lfloor (a - i) / 2^{t + 1 - i} \rfloor \}$ for the large-length
code construction when $t + 2 \le a$. -/
def largeLengthShiftSet (n m k : ℕ) : Set ℕ :=
  { i : ℕ | i ≤ largeLengthT n m k + 1 ∧
    1 ≤ (largeLengthA n m k - i) / 2 ^ (largeLengthT n m k + 1 - i) }

/-- The minimal shift $z = \min H$ for the large-length code construction when $t + 2 \le a$. -/
def largeLengthShift (n m k : ℕ) : ℕ := sInf (largeLengthShiftSet n m k)

/-- Unfolding characterization of `largeLengthShiftSet`. -/
theorem largeLengthShiftSet_def (n m k : ℕ) :
    largeLengthShiftSet n m k =
      { i : ℕ | i ≤ largeLengthT n m k + 1 ∧
        1 ≤ (largeLengthA n m k - i) / 2 ^ (largeLengthT n m k + 1 - i) } := by rfl

/-- Membership characterization for `largeLengthShiftSet`. -/
@[simp, grind =] theorem mem_largeLengthShiftSet_iff {n m k i : ℕ} :
    i ∈ largeLengthShiftSet n m k ↔
      i ≤ largeLengthT n m k + 1 ∧
        1 ≤ (largeLengthA n m k - i) / 2 ^ (largeLengthT n m k + 1 - i) := by rfl

/-- Unfolding characterization of `largeLengthShift`. -/
theorem largeLengthShift_def (n m k : ℕ) :
    largeLengthShift n m k = sInf (largeLengthShiftSet n m k) := by rfl

/-- Equivalence between the `ℕ`-quotient condition and the rational inequality
$1 \le (a - i) / 2^{t + 1 - i}$ for $i \le t + 1$. -/
theorem mem_largeLengthShiftSet_iff_rat {n m k i : ℕ} (hi : i ≤ largeLengthT n m k + 1) :
    i ∈ largeLengthShiftSet n m k ↔
      (1 : ℚ) ≤ ((largeLengthA n m k : ℚ) - (i : ℚ)) /
        (2 : ℚ) ^ (largeLengthT n m k + 1 - i) := by
  set a := largeLengthA n m k
  set d := largeLengthT n m k + 1 - i
  have hpos : (0 : ℚ) < (2 : ℚ) ^ d := by positivity
  have hp_pos : 0 < 2 ^ d := pow_pos two_pos d
  rw [mem_largeLengthShiftSet_iff, and_iff_right hi, Nat.le_div_iff_mul_le hp_pos, one_mul,
    le_div_iff₀ hpos, one_mul]
  refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hia : i ≤ a := by omega
    have hcast : ((2 ^ d : ℕ) : ℚ) ≤ ((a - i : ℕ) : ℚ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hia] at hcast
  · have h1 : (1 : ℚ) ≤ (2 : ℚ) ^ d := one_le_pow₀ (by norm_num)
    have hia_q : (i : ℚ) ≤ (a : ℚ) := by linarith
    have hia : i ≤ a := Nat.cast_le.mp hia_q
    have hcast : ((2 ^ d : ℕ) : ℚ) ≤ ((a - i : ℕ) : ℚ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hia]; exact hle
    exact Nat.cast_le.mp hcast

/-- When `t + 2 ≤ a`, `largeLengthT n m k ∈ largeLengthShiftSet n m k`. -/
theorem largeLengthT_mem_largeLengthShiftSet {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) :
    largeLengthT n m k ∈ largeLengthShiftSet n m k := by
  rw [mem_largeLengthShiftSet_iff]
  have hd : largeLengthT n m k + 1 - largeLengthT n m k = 1 := by omega
  rw [hd, pow_one]; omega

/-- When `t + 2 ≤ a`, `largeLengthShift n m k ∈ largeLengthShiftSet n m k`. -/
theorem largeLengthShift_mem {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) :
    largeLengthShift n m k ∈ largeLengthShiftSet n m k :=
  Nat.sInf_mem ⟨largeLengthT n m k, largeLengthT_mem_largeLengthShiftSet ht⟩

/-- Upper bound `largeLengthShift n m k ≤ largeLengthT n m k` for all `n, m, k`. -/
theorem largeLengthShift_le (n m k : ℕ) : largeLengthShift n m k ≤ largeLengthT n m k := by
  rcases (largeLengthShiftSet n m k).eq_empty_or_nonempty with hemp | hne
  · rw [largeLengthShift_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _
  · by_cases ht : largeLengthT n m k + 2 ≤ largeLengthA n m k
    · exact Nat.sInf_le (largeLengthT_mem_largeLengthShiftSet ht)
    · exfalso; obtain ⟨i, hi_le, hi_div⟩ := hne
      rw [Nat.le_div_iff_mul_le (pow_pos two_pos _), one_mul] at hi_div
      rcases eq_or_lt_of_le hi_le with rfl | hi_lt
      · simp only [Nat.sub_self, pow_zero] at hi_div; omega
      · have := Nat.lt_two_pow_self (n := largeLengthT n m k + 1 - i); omega

/-- Agreement of `largeLengthShift` with the unbounded rational-power infimum
$\min \{ i \in \mathbb{N} \mid 1 \le (a - i) / 2^{t + 1 - i} \}$ when $t + 2 \le a$. -/
theorem largeLengthShift_eq_sInf_rat {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) :
    largeLengthShift n m k =
      sInf { i : ℕ | (1 : ℚ) ≤ ((largeLengthA n m k : ℚ) - (i : ℚ)) /
        (2 : ℚ) ^ ((largeLengthT n m k : ℤ) + 1 - (i : ℤ)) } := by
  set Hq : Set ℕ := { i : ℕ | (1 : ℚ) ≤ ((largeLengthA n m k : ℚ) - (i : ℚ)) /
    (2 : ℚ) ^ ((largeLengthT n m k : ℤ) + 1 - (i : ℤ)) }
  have hzpow : ∀ {i : ℕ}, i ≤ largeLengthT n m k + 1 →
      (i ∈ largeLengthShiftSet n m k ↔ i ∈ Hq) := fun {i} hi ↦ by
    have hexp : (largeLengthT n m k : ℤ) + 1 - (i : ℤ) =
        ((largeLengthT n m k + 1 - i : ℕ) : ℤ) := by omega
    rw [mem_largeLengthShiftSet_iff_rat hi]; simp only [Hq, Set.mem_ofPred_eq, hexp, zpow_natCast]
  have hz₁_mem := largeLengthShift_mem ht
  have hz₁_hq : largeLengthShift n m k ∈ Hq := (hzpow hz₁_mem.1).mp hz₁_mem
  have hle₁ : sInf Hq ≤ largeLengthShift n m k := Nat.sInf_le hz₁_hq
  have hz₂_mem : sInf Hq ∈ Hq := Nat.sInf_mem ⟨largeLengthShift n m k, hz₁_hq⟩
  exact le_antisymm (Nat.sInf_le ((hzpow (hle₁.trans hz₁_mem.1)).mpr hz₂_mem)) hle₁

/-- Minimality characterization of `largeLengthShift` when `t + 2 ≤ a`. -/
theorem largeLengthShift_eq_iff {n m k z : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) :
    largeLengthShift n m k = z ↔
      z ∈ largeLengthShiftSet n m k ∧ ∀ i < z, i ∉ largeLengthShiftSet n m k := by
  refine ⟨fun h ↦ ?_, fun ⟨hz, hmin⟩ ↦ le_antisymm (Nat.sInf_le hz) ?_⟩
  · subst h; exact ⟨largeLengthShift_mem ht, fun i hi hmem ↦ (not_le_of_gt hi) (Nat.sInf_le hmem)⟩
  · exact le_csInf ⟨z, hz⟩ fun i hi ↦ not_lt.mp fun hlt ↦ hmin i hlt hi

/-- When `t + 2 ≤ a`, `largeLengthShift n m k = 0 ↔ 2 ^ (largeLengthT n m k + 1) ≤ a`. -/
theorem largeLengthShift_eq_zero_iff {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) :
    largeLengthShift n m k = 0 ↔ 2 ^ (largeLengthT n m k + 1) ≤ largeLengthA n m k := by
  rw [largeLengthShift_eq_iff ht]
  simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true,
    mem_largeLengthShiftSet_iff, Nat.zero_le, true_and, Nat.sub_zero,
    Nat.le_div_iff_mul_le (pow_pos two_pos _), one_mul]

/-- When `t + 2 ≤ a` and `0 < z`, `(a - z) / 2 ^ (t + 1 - z) = 1`. -/
theorem div_two_pow_largeLengthShift_eq_one {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) (hz : 0 < largeLengthShift n m k) :
    (largeLengthA n m k - largeLengthShift n m k) /
      2 ^ (largeLengthT n m k + 1 - largeLengthShift n m k) = 1 := by
  set z := largeLengthShift n m k; set a := largeLengthA n m k; set t := largeLengthT n m k
  obtain ⟨hz_le, hz_lo⟩ := largeLengthShift_mem ht
  refine le_antisymm ?_ hz_lo
  by_contra! hgt
  have hmul : 2 * 2 ^ (t + 1 - z) ≤ a - z :=
    (Nat.le_div_iff_mul_le (pow_pos two_pos _)).mp hgt
  have hpow : 2 ^ (t + 1 - (z - 1)) = 2 * 2 ^ (t + 1 - z) := by
    rw [show t + 1 - (z - 1) = (t + 1 - z) + 1 by omega, pow_succ']
  have hmem_pred : z - 1 ∈ largeLengthShiftSet n m k := by
    rw [mem_largeLengthShiftSet_iff]
    exact ⟨by omega, (Nat.le_div_iff_mul_le (pow_pos two_pos _)).mpr (by rw [one_mul, hpow]; omega)⟩
  have hle : z ≤ z - 1 := Nat.sInf_le hmem_pred; omega

/-- When `m < n ≤ k * m`, `largeLengthParam n m k ≤ m`. -/
theorem largeLengthParam_le_deg {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) :
    largeLengthParam n m k ≤ m := by
  obtain ⟨hm, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have ha := largeLengthA_le_two_mul hmn hn
  have hp : 2 ≤ 2 ^ (largeLengthT n m k + 1) := by
    simpa using Nat.pow_le_pow_right two_pos (Nat.succ_pos (largeLengthT n m k))
  rw [largeLengthParam_def, max_le_iff]
  exact ⟨(Nat.div_le_div_right ha).trans ((Nat.div_le_div_left hp two_pos).trans (by omega)), hm⟩

/-- Characterization `largeLengthParam n m k = 1 ↔ a < 2 ^ (t + 2)`. -/
theorem largeLengthParam_eq_one_iff (n m k : ℕ) :
    largeLengthParam n m k = 1 ↔ largeLengthA n m k < 2 ^ (largeLengthT n m k + 2) := by
  set p := 2 ^ (largeLengthT n m k + 1)
  have hp : 1 ≤ p := Nat.one_le_pow _ 2 two_pos
  rw [largeLengthParam_def, pow_succ' 2 (largeLengthT n m k + 1)]
  have hmax : max (largeLengthA n m k / p) 1 = 1 ↔ largeLengthA n m k / p ≤ 1 := by omega
  rw [hmax, Nat.div_le_iff_le_mul_add_pred hp]; omega

/-- Block-length tuple $\mathbf{n} \in \mathbb{N}^k$ for the large-length code construction
covering the three cases $t + 2 \le a \wedge z = 0$, $t + 2 \le a \wedge 0 < z$, and $a < t + 2$. -/
def largeLengthTuple (n m k : ℕ) : Fin k → ℕ :=
  let t := largeLengthT n m k; let a := largeLengthA n m k; let z := largeLengthShift n m k
  if t + 2 ≤ a then
    fun i : Fin k ↦
      if (i : ℕ) < k - t - 2 then m
      else if hi : (i : ℕ) - (k - t - 2) < t - z + 2 then
        psiPartition (a - z) (t - z + 2) ⟨(i : ℕ) - (k - t - 2), hi⟩ else 1
  else
    fun i : Fin k ↦
      if (i : ℕ) < (n - k) / (m - 1) then m
      else if (i : ℕ) = (n - k) / (m - 1) then (n - k) % (m - 1) + 1 else 1

/-- Unfolding characterization of `largeLengthTuple`. -/
theorem largeLengthTuple_def (n m k : ℕ) :
    largeLengthTuple n m k =
      let t := largeLengthT n m k; let a := largeLengthA n m k; let z := largeLengthShift n m k
      if t + 2 ≤ a then
        fun i : Fin k ↦
          if (i : ℕ) < k - t - 2 then m
          else if hi : (i : ℕ) - (k - t - 2) < t - z + 2 then
            psiPartition (a - z) (t - z + 2) ⟨(i : ℕ) - (k - t - 2), hi⟩ else 1
      else
        fun i : Fin k ↦
          if (i : ℕ) < (n - k) / (m - 1) then m
          else if (i : ℕ) = (n - k) / (m - 1) then (n - k) % (m - 1) + 1 else 1 := by rfl

/-- Explicit unfolding of `largeLengthTuple` when `t + 2 ≤ a` (including `0 < z`). -/
theorem largeLengthTuple_of_ge {n m k : ℕ}
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) (i : Fin k) :
    largeLengthTuple n m k i =
      if (i : ℕ) < k - largeLengthT n m k - 2 then m
      else if hi : (i : ℕ) - (k - largeLengthT n m k - 2) <
          largeLengthT n m k - largeLengthShift n m k + 2 then
        psiPartition (largeLengthA n m k - largeLengthShift n m k)
          (largeLengthT n m k - largeLengthShift n m k + 2)
          ⟨(i : ℕ) - (k - largeLengthT n m k - 2), hi⟩
      else 1 := by simp [largeLengthTuple, ht]

/-- Explicit unfolding of `largeLengthTuple` when `t + 2 ≤ a` and `z = 0`. -/
theorem largeLengthTuple_of_ge_of_shift_eq_zero {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m)
    (ht : largeLengthT n m k + 2 ≤ largeLengthA n m k) (hz : largeLengthShift n m k = 0)
    (i : Fin k) :
    largeLengthTuple n m k i =
      if hi : (i : ℕ) < k - largeLengthT n m k - 2 then m
      else psiPartition (largeLengthA n m k) (largeLengthT n m k + 2)
        ⟨(i : ℕ) - (k - largeLengthT n m k - 2), by
          have := largeLengthT_le_sub_two hmn hn
          have := (one_le_and_two_le_of_lt_of_le_mul hmn hn).2
          have := i.2; omega⟩ := by
  have ht_le := largeLengthT_le_sub_two hmn hn
  have hk2 := (one_le_and_two_le_of_lt_of_le_mul hmn hn).2
  rw [largeLengthTuple_of_ge ht i]; split_ifs with h1 h2
  · rfl
  · rw [psiPartition_apply, psiPartition_apply]; simp [hz]
  · exfalso; have := i.2; omega

/-- Explicit unfolding of `largeLengthTuple` when `a < t + 2`. -/
theorem largeLengthTuple_of_lt {n m k : ℕ}
    (ht : largeLengthA n m k < largeLengthT n m k + 2) (i : Fin k) :
    largeLengthTuple n m k i =
      if (i : ℕ) < (n - k) / (m - 1) then m
      else if (i : ℕ) = (n - k) / (m - 1) then (n - k) % (m - 1) + 1
      else 1 := by
  have hnot : ¬ (largeLengthT n m k + 2 ≤ largeLengthA n m k) := by omega
  simp [largeLengthTuple, hnot]

private lemma two_le_deg_and_deg_le_trailing_of_lt {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n)
    (hn : n ≤ k * m) (ht : largeLengthA n m k < largeLengthT n m k + 2) :
    2 ≤ m ∧ m ≤ k - (n - k) / (m - 1) - 1 := by
  obtain ⟨hm1, hk2⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have hm2 : 2 ≤ m := by
    by_contra! hm_lt; have hm_eq : m = 1 := by omega
    have hnk : n = k := by rw [hm_eq, mul_one] at hn; omega
    have ht0 : largeLengthT n m k = 0 := by rw [largeLengthT_def, hm_eq, hnk]; simp
    have ha2 : largeLengthA n m k = 2 := by rw [largeLengthA_def, ht0, hm_eq, hnk]; omega
    omega
  set r := (k * m - n) % m; set t := largeLengthT n m k
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hdiv : m * t + r = k * m - n := by
    rw [show t = (k * m - n) / m from largeLengthT_def n m k]; exact Nat.div_add_mod _ m
  have ha_eq := largeLengthA_eq_two_mul_sub_mod hmn hn
  have htr : 2 * m ≤ t + r + 1 := by omega
  have hquad : (n : ℤ) - (k : ℤ) < ((k : ℤ) - (m : ℤ)) * ((m : ℤ) - 1) := by
    have hdiv_z : (m : ℤ) * (t : ℤ) + (r : ℤ) = (k : ℤ) * (m : ℤ) - (n : ℤ) := by
      have h1 : ((k * m - n : ℕ) : ℤ) = (k : ℤ) * (m : ℤ) - (n : ℤ) := by
        rw [Nat.cast_sub hn, Nat.cast_mul]
      exact_mod_cast hdiv.trans (by omega)
    have hr_z : (0 : ℤ) ≤ (r : ℤ) ∧ (r : ℤ) ≤ (m : ℤ) - 1 := by omega
    have hm_z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
    have htr_z : 2 * (m : ℤ) - (r : ℤ) - 1 ≤ (t : ℤ) := by omega
    have hmt := mul_le_mul_of_nonneg_left htr_z (by linarith : (0 : ℤ) ≤ (m : ℤ))
    have hrm := mul_le_mul_of_nonneg_right hr_z.2 (by linarith : (0 : ℤ) ≤ (m : ℤ) - 1)
    nlinarith
  have hmk : m < k := by
    by_contra! hkm
    have hk_z : (k : ℤ) ≤ (m : ℤ) := by exact_mod_cast hkm
    have hm_z : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
    have hnk_z : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
    have hnp : ((k : ℤ) - (m : ℤ)) * ((m : ℤ) - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hnk_lt : n - k < (k - m) * (m - 1) := by
    have hcast : ((n - k : ℕ) : ℤ) < (((k - m) * (m - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_sub hkn, Nat.cast_mul, Nat.cast_sub hmk.le, Nat.cast_sub hm1, Nat.cast_one]
      exact hquad
    exact Nat.cast_lt.mp hcast
  have hβ_lt : (n - k) / (m - 1) < k - m := (Nat.div_lt_iff_lt_mul (by omega)).mpr hnk_lt
  exact ⟨hm2, by omega⟩

/-- The entries of `largeLengthTuple n m k` sum to `n` whenever `m < n`, `k ≤ n`, and
`n ≤ k * m`. -/
theorem sum_largeLengthTuple {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m) :
    ∑ i : Fin k, largeLengthTuple n m k i = n := by
  obtain ⟨hm1, hk2⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  set t := largeLengthT n m k; set a := largeLengthA n m k; set z := largeLengthShift n m k
  by_cases ht : t + 2 ≤ a
  · have ht_le := largeLengthT_le_sub_two hmn hn
    have hz_le := largeLengthShift_le n m k
    set c₁ := k - t - 2; set v := t - z + 2
    have hk_eq : c₁ + v + z = k := by omega
    let f : ℕ → ℕ := fun r ↦
      if r < c₁ then m else if hr : r - c₁ < v then psiPartition (a - z) v ⟨r - c₁, hr⟩ else 1
    simp_rw [fun i : Fin k ↦ (largeLengthTuple_of_ge ht i : largeLengthTuple n m k i = f (i : ℕ))]
    rw [Fin.sum_univ_eq_sum_range f k, ← hk_eq, Finset.sum_range_add, Finset.sum_range_add]
    have hs₁ : ∑ r ∈ Finset.range c₁, f r = c₁ * m := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ m) fun r hr ↦ by
        rw [Finset.mem_range] at hr; simp [f, hr],
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hs₂ : ∑ j ∈ Finset.range v, f (c₁ + j) = a - z := by
      let g : ℕ → ℕ := fun idx ↦ if hidx : idx < v then psiPartition (a - z) v ⟨idx, hidx⟩ else 0
      have hcongr : ∀ j ∈ Finset.range v, f (c₁ + j) = g j := fun j hj ↦ by
        rw [Finset.mem_range] at hj
        have hnot : ¬ (c₁ + j < c₁) := by omega
        have hsub : c₁ + j - c₁ = j := by omega
        simp [f, g, hnot, hsub, hj]
      rw [Finset.sum_congr rfl hcongr, ← Fin.sum_univ_eq_sum_range g v]
      simp_rw [fun j : Fin v ↦ (by simp [g, j.2] : g (j : ℕ) = psiPartition (a - z) v j)]
      exact sum_psiPartition (a - z) (by omega)
    have hs₃ : ∑ r ∈ Finset.range z, f (c₁ + v + r) = z := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun r _ ↦ by
        have h1 : ¬ (c₁ + v + r < c₁) := by omega
        have h2 : ¬ (c₁ + v + r - c₁ < v) := by omega
        simp [f, h1, h2], Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have han : c₁ * m + a = n := sub_largeLengthT_sub_two_mul_add_largeLengthA hmn hn
    rw [hs₁, hs₂, hs₃]; omega
  · push Not at ht
    obtain ⟨hm2, hm_trail⟩ := two_le_deg_and_deg_le_trailing_of_lt hmn hkn hn ht
    set β := (n - k) / (m - 1); set γ := (n - k) % (m - 1)
    have hk_eq : β + 1 + (k - β - 1) = k := by omega
    let f : ℕ → ℕ := fun r ↦ if r < β then m else if r = β then γ + 1 else 1
    simp_rw [fun i : Fin k ↦ (largeLengthTuple_of_lt ht i : largeLengthTuple n m k i = f (i : ℕ))]
    rw [Fin.sum_univ_eq_sum_range f k, ← hk_eq, Finset.sum_range_add, Finset.sum_range_add]
    have hs₁ : ∑ r ∈ Finset.range β, f r = β * m := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ m) fun r hr ↦ by
        rw [Finset.mem_range] at hr; simp [f, hr],
        Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hs₂ : ∑ j ∈ Finset.range 1, f (β + j) = γ + 1 := by
      rw [Finset.range_one, Finset.sum_singleton]; simp [f]
    have hs₃ : ∑ r ∈ Finset.range (k - β - 1), f (β + 1 + r) = k - β - 1 := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun r _ ↦ by
        have h1 : ¬ (β + 1 + r < β) := by omega
        have h2 : ¬ (β + 1 + r = β) := by omega
        simp [f, h1, h2], Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    have hdiv : (m - 1) * β + γ = n - k := Nat.div_add_mod (n - k) (m - 1)
    have hmul : (m - 1) * β + β = β * m := by have : (m - 1) + 1 = m := (by omega); nlinarith
    rw [hs₁, hs₂, hs₃]; omega

/-- Every coordinate of `largeLengthTuple n m k` is at least `1` when `m < n ≤ k * m`. -/
theorem one_le_largeLengthTuple {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m) (i : Fin k) :
    1 ≤ largeLengthTuple n m k i := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  by_cases ht : largeLengthT n m k + 2 ≤ largeLengthA n m k
  · rw [largeLengthTuple_of_ge ht]; split_ifs with h1 h2
    · exact hm1
    · have hz_le := largeLengthShift_le n m k
      have hz_mem := (largeLengthShift_mem ht).2
      have hexp : largeLengthT n m k - largeLengthShift n m k + 2 - 1 =
          largeLengthT n m k + 1 - largeLengthShift n m k := by omega
      exact one_le_psiPartition (by rwa [hexp]) _
    · exact le_rfl
  · push Not at ht; rw [largeLengthTuple_of_lt ht]; split_ifs <;> omega

/-- Every coordinate of `largeLengthTuple n m k` is at most `m` when `m < n`, `k ≤ n`, and
`n ≤ k * m`. -/
theorem largeLengthTuple_le_deg {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (i : Fin k) : largeLengthTuple n m k i ≤ m := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  by_cases ht : largeLengthT n m k + 2 ≤ largeLengthA n m k
  · rw [largeLengthTuple_of_ge ht]; split_ifs with h1 h2
    · exact le_rfl
    · have hz_le := largeLengthShift_le n m k
      have ha_le := largeLengthA_le_two_mul hmn hn
      exact psiPartition_le_of_le_two_mul (by omega) (by omega) _
    · exact hm1
  · push Not at ht
    obtain ⟨hm2, _⟩ := two_le_deg_and_deg_le_trailing_of_lt hmn hkn hn ht
    rw [largeLengthTuple_of_lt ht]; split_ifs with h1 h2
    · exact le_rfl
    · have := Nat.mod_lt (n - k) (by omega : 0 < m - 1); omega
    · exact hm1

/-- The large-length $[n, k]$ block-diagonal power code $\mathcal{C}_{x, \mathbf{n}}$ over $E$
for $m < n$, $k \le n$, and $n \le km$. -/
def largeLengthCode {E : Type*} [Field E] (x : E) {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n)
    (hn : n ≤ k * m) : TauCeti.LinearCode E (Fin n) :=
  blockPowerCode x (largeLengthTuple n m k) (sum_largeLengthTuple hmn hkn hn)

/-- Unfolding characterization of `largeLengthCode`. -/
theorem largeLengthCode_def {E : Type*} [Field E] (x : E) {n m k : ℕ} (hmn : m < n)
    (hkn : k ≤ n) (hn : n ≤ k * m) :
    largeLengthCode x hmn hkn hn =
      blockPowerCode x (largeLengthTuple n m k) (sum_largeLengthTuple hmn hkn hn) := by rfl

/-- `largeLengthCode x hmn hkn hn` has `E`-dimension `k`. -/
theorem finrank_largeLengthCode {E : Type*} [Field E] (x : E) {n m k : ℕ} (hmn : m < n)
    (hkn : k ≤ n) (hn : n ≤ k * m) :
    Module.finrank E (largeLengthCode x hmn hkn hn) = k :=
  finrank_blockPowerCode x (one_le_largeLengthTuple hmn hn) (sum_largeLengthTuple hmn hkn hn)

/-- When `x` generates `E / F` of degree `[E : F] = m`, `largeLengthCode x hmn hkn hn` is
nondegenerate over `F`. -/
theorem isNondegenerateRankCode_largeLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {x : E} {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hm : Module.finrank F E = m) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    IsNondegenerateRankCode F (largeLengthCode x hmn hkn hn) := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have _ : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by omega)
  exact isNondegenerateRankCode_blockPowerCode F hx (one_le_largeLengthTuple hmn hn)
    (fun i ↦ hm ▸ largeLengthTuple_le_deg hmn hkn hn i) (sum_largeLengthTuple hmn hkn hn)

/-! ### 2. Exact Weight Spectrum of $\mathcal{C}_{x, \mathbf{n}}$, Lower Bound, and Examples -/

private lemma map_mulLeft_powerSpan_one (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    (x c : E) :
    Submodule.map (LinearMap.mulLeft F c) (powerSpan F x 1) = Submodule.span F ({c} : Set E) := by
  have hrange : Set.range (powerVec x 1) = ({1} : Set E) := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨j, hj⟩ ↦ by fin_cases j; simpa using hj.symm, fun hy ↦ ⟨0, by simpa using hy.symm⟩⟩
  rw [powerSpan_def, entrySpan_def, hrange, LinearMap.map_span, Set.image_singleton,
    LinearMap.mulLeft_apply, mul_one]

private lemma powerSpan_sup_iSup_span_pow (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] (x : E) (u r : ℕ) :
    powerSpan F x u ⊔ (⨆ s : Fin r, Submodule.span F ({x ^ (u + (s : ℕ))} : Set E)) =
      powerSpan F x (u + r) := by
  refine le_antisymm (sup_le (powerSpan_mono F x (Nat.le_add_right u r)) (iSup_le fun s ↦ ?_)) ?_
  · rw [Submodule.span_singleton_le_iff_mem, powerSpan_def]
    simpa [powerVec_apply] using mem_entrySpan_self F (powerVec x (u + r)) ⟨u + (s : ℕ), by omega⟩
  · rw [powerSpan_def, entrySpan_def, Submodule.span_le]; rintro _ ⟨t, rfl⟩
    by_cases hlt : (t : ℕ) < u
    · refine Submodule.mem_sup_left ?_; rw [powerSpan_def]
      simpa [powerVec_apply] using mem_entrySpan_self F (powerVec x u) ⟨(t : ℕ), hlt⟩
    · refine Submodule.mem_sup_right ?_
      have hle := le_iSup (fun s : Fin r ↦ Submodule.span F ({x ^ (u + (s : ℕ))} : Set E))
        ⟨(t : ℕ) - u, by omega⟩
      rw [powerVec_apply, ← show u + ((t : ℕ) - u) = (t : ℕ) by omega]
      exact hle (Submodule.mem_span_singleton_self _)

/-- **Consecutive rank-weight spectrum of `largeLengthCode`**: for `m < n`, `k ≤ n`, `n ≤ k * m`,
`[E : F] = m`, and `F(x) = E`,
`rankWeightSpectrum F (largeLengthCode x hmn hkn hn) = Set.Icc (largeLengthParam n m k) m`. -/
theorem rankWeightSpectrum_largeLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {x : E} {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hm : Module.finrank F E = m) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    rankWeightSpectrum F (largeLengthCode x hmn hkn hn) =
      Set.Icc (largeLengthParam n m k) m := by
  obtain ⟨hm1, hk2⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have _ : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by omega)
  have hsum := sum_largeLengthTuple hmn hkn hn
  have hns_pos := one_le_largeLengthTuple hmn hn
  have hns_le : ∀ i, largeLengthTuple n m k i ≤ Module.finrank F E :=
    fun i ↦ hm ▸ largeLengthTuple_le_deg hmn hkn hn i
  by_cases ht : largeLengthT n m k + 2 ≤ largeLengthA n m k
  · rcases Nat.eq_zero_or_pos (largeLengthShift n m k) with hz0 | hz_pos
    · have ha_pow := (largeLengthShift_eq_zero_iff ht).mp hz0
      have hh_div : 1 ≤ largeLengthA n m k / 2 ^ (largeLengthT n m k + 1) :=
        (Nat.le_div_iff_mul_le (pow_pos two_pos _)).mpr (by simpa using ha_pow)
      have hh_eq : largeLengthParam n m k = largeLengthA n m k / 2 ^ (largeLengthT n m k + 1) := by
        rw [largeLengthParam_def]; exact max_eq_left hh_div
      have ht_le := largeLengthT_le_sub_two hmn hn
      have hpsi_le : ∀ j : Fin (largeLengthT n m k + 2),
          psiPartition (largeLengthA n m k) (largeLengthT n m k + 2) j ≤ Module.finrank F E :=
        fun j ↦ hm ▸ psiPartition_le_of_le_two_mul (by omega) (largeLengthA_le_two_mul hmn hn) j
      have hanti : Antitone (largeLengthTuple n m k) := by
        intro i₁ i₂ hi
        have hi_nat : (i₁ : ℕ) ≤ (i₂ : ℕ) := hi
        rw [largeLengthTuple_of_ge_of_shift_eq_zero hmn hn ht hz0 i₁,
          largeLengthTuple_of_ge_of_shift_eq_zero hmn hn ht hz0 i₂]
        split_ifs with h₂ h₁
        · exact le_rfl
        · omega
        · exact psiPartition_le_of_le_two_mul (by omega) (largeLengthA_le_two_mul hmn hn) _
        · exact antitone_psiPartition _ _ (Fin.le_def.mpr (by dsimp; omega))
      have hmin : minRankDist F (largeLengthCode x hmn hkn hn) = largeLengthParam n m k := by
        rw [largeLengthCode_def, minRankDist_blockPowerCode F hx (by omega) hns_pos hns_le hanti
          hsum, largeLengthTuple_of_ge_of_shift_eq_zero hmn hn ht hz0 ⟨k - 1, by omega⟩]
        split_ifs with hlt_k
        · exfalso; change k - 1 < k - largeLengthT n m k - 2 at hlt_k; omega
        · have hidx : (⟨(⟨k - 1, by omega⟩ : Fin k) - (k - largeLengthT n m k - 2), by omega⟩ :
              Fin (largeLengthT n m k + 2)) = ⟨largeLengthT n m k + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, psiPartition_apply]
          have hnot : ¬ (largeLengthT n m k + 1 + 1 < largeLengthT n m k + 2) := by omega
          have hsub2 : largeLengthT n m k + 2 - 1 = largeLengthT n m k + 1 := by omega
          simp only [hnot, ↓reduceIte, hsub2, hh_eq]
      refine Set.Subset.antisymm ?_ ?_
      · intro w hw; obtain ⟨c, hc, hne, rfl⟩ := (mem_rankWeightSpectrum_iff F).mp hw
        exact ⟨hmin ▸ minRankDist_le_rankWeight F hc hne, hm ▸ rankWeight_le_finrank F c⟩
      · have hn₁ := sum_psiPartition (largeLengthA n m k) (by omega : 1 ≤ largeLengthT n m k + 2)
        let f : Fin (largeLengthT n m k + 2) → Fin k :=
          fun j ↦ ⟨(k - largeLengthT n m k - 2) + (j : ℕ), by omega⟩
        have hf : Function.Injective f := fun j₁ j₂ heq ↦
          Fin.ext (by have := congrArg Fin.val heq; dsimp [f] at this; omega)
        have hcomp : ∀ j, largeLengthTuple n m k (f j) =
            psiPartition (largeLengthA n m k) (largeLengthT n m k + 2) j := fun j ↦ by
          rw [largeLengthTuple_of_ge_of_shift_eq_zero hmn hn ht hz0 (f j)]; split_ifs with hlt_k
          · exfalso; dsimp [f] at hlt_k; omega
          · congr 1; exact Fin.ext (by dsimp [f]; omega)
        have hsub := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F x hn₁ hsum hf
          hcomp
        have hma : m ≤ largeLengthA n m k := by have := add_one_le_largeLengthA hmn hn; omega
        have hsub2 : largeLengthT n m k + 2 - 1 = largeLengthT n m k + 1 := by omega
        rw [rankWeightSpectrum_blockPowerCode_psiPartition F hx (by omega)
          (by rw [hsub2]; exact hh_div) hpsi_le hn₁, hsub2, hm, min_eq_right hma, ← hh_eq] at hsub
        exact hsub
    · have hnot_pow : ¬ (2 ^ (largeLengthT n m k + 1) ≤ largeLengthA n m k) := fun hle ↦
        hz_pos.ne' ((largeLengthShift_eq_zero_iff ht).mpr hle)
      have hh1 : largeLengthParam n m k = 1 := by
        rw [largeLengthParam_eq_one_iff, pow_succ' 2 (largeLengthT n m k + 1)]; omega
      rw [hh1]
      refine Set.Subset.antisymm ?_ ?_
      · have hsub := rankWeightSpectrum_subset_Icc F (largeLengthCode x hmn hkn hn)
        rwa [hm, min_eq_left hmn.le] at hsub
      · have hz_le := largeLengthShift_le n m k
        have ht_le := largeLengthT_le_sub_two hmn hn
        let u := largeLengthA n m k - largeLengthShift n m k
        let v := largeLengthT n m k - largeLengthShift n m k + 2
        let c₁ := k - largeLengthT n m k - 2
        have hu_div : u / 2 ^ (v - 1) = 1 := by
          have hexp : v - 1 = largeLengthT n m k + 1 - largeLengthShift n m k := by
            dsimp [v]; omega
          dsimp [u]; rw [hexp]; exact div_two_pow_largeLengthShift_eq_one ht hz_pos
        have hpsi_le : ∀ j : Fin v, psiPartition u v j ≤ Module.finrank F E := fun j ↦ by
          rw [hm]; have ha_le := largeLengthA_le_two_mul hmn hn
          exact psiPartition_le_of_le_two_mul (by dsimp [v]; omega) (by dsimp [u]; omega) j
        have hn₁ : ∑ j : Fin v, psiPartition u v j = u := sum_psiPartition u (by dsimp [v]; omega)
        let f : Fin v → Fin k := fun j ↦ ⟨c₁ + (j : ℕ), by dsimp [c₁, v]; omega⟩
        have hf : Function.Injective f := fun j₁ j₂ heq ↦
          Fin.ext (by have := congrArg Fin.val heq; dsimp [f] at this; omega)
        have hcomp : ∀ j : Fin v, largeLengthTuple n m k (f j) = psiPartition u v j := fun j ↦ by
          rw [largeLengthTuple_of_ge ht (f j)]; split_ifs with h1 h2
          · exfalso; dsimp [f, c₁] at h1; omega
          · congr 1; exact Fin.ext (by dsimp [f, c₁]; omega)
          · exfalso; dsimp [f, c₁, v] at h2; omega
        have hsub_mid := rankWeightSpectrum_blockPowerCode_subset_of_comp_injective F x hn₁ hsum hf
          hcomp
        rw [rankWeightSpectrum_blockPowerCode_psiPartition F hx (by dsimp [v]; omega)
          (by omega) hpsi_le hn₁, hu_div, hm] at hsub_mid
        rintro w ⟨hw1, hwm⟩
        by_cases hwu : w ≤ u
        · exact hsub_mid ⟨hw1, le_min hwu hwm⟩
        · push Not at hwu
          have ha_ge := add_one_le_largeLengthA hmn hn
          let r := w - u
          have hr_le : r ≤ largeLengthShift n m k := by dsimp [r, u]; omega
          have hur : u + r = w := by dsimp [r]; omega
          obtain ⟨α₁, hα₁_span⟩ := exists_entrySpan_eq_powerSpan_of_psiPartition F x
            (by dsimp [v]; omega) hn₁ (by omega) le_rfl
          rw [entrySpan_vecMul_blockPowerMatrix] at hα₁_span
          let α : Fin k → E := fun i ↦
            if (i : ℕ) < c₁ then 0
            else if hj : (i : ℕ) - c₁ < v then α₁ ⟨(i : ℕ) - c₁, hj⟩
            else if (i : ℕ) - (c₁ + v) < r then x ^ (u + ((i : ℕ) - (c₁ + v))) else 0
          let cw := α ᵥ* blockPowerMatrix x (largeLengthTuple n m k) hsum
          have hspan : entrySpan F cw = powerSpan F x w := by
            rw [entrySpan_vecMul_blockPowerMatrix, ← hur, ← powerSpan_sup_iSup_span_pow F x u r,
              ← hα₁_span]
            refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (iSup_le fun j ↦ ?_)
              (iSup_le fun s ↦ ?_))
            · rw [largeLengthTuple_of_ge ht i]; dsimp only [α]; split_ifs with h1 h2 h3
              · simp
              · exact le_sup_of_le_left (le_iSup (fun j : Fin v ↦ Submodule.map
                  (LinearMap.mulLeft F (α₁ j)) (powerSpan F x (psiPartition u v j)))
                  ⟨(i : ℕ) - c₁, h2⟩)
              · rw [map_mulLeft_powerSpan_one]
                exact le_sup_of_le_right (le_iSup (fun s : Fin r ↦
                  Submodule.span F ({x ^ (u + (s : ℕ))} : Set E)) ⟨(i : ℕ) - (c₁ + v), h3⟩)
              · simp
            · let i : Fin k := ⟨c₁ + (j : ℕ), by dsimp [c₁, v]; omega⟩
              have hi_eq : Submodule.map (LinearMap.mulLeft F (α i))
                  (powerSpan F x (largeLengthTuple n m k i)) =
                  Submodule.map (LinearMap.mulLeft F (α₁ j))
                    (powerSpan F x (psiPartition u v j)) := by
                rw [largeLengthTuple_of_ge ht i]; dsimp only [α]; split_ifs with h1 h2 h3
                · exfalso; dsimp [i, c₁] at h1; omega
                · rw [show (⟨(i : ℕ) - c₁, h2⟩ : Fin v) = j from Fin.ext (by dsimp [i]; omega)]
                all_goals exfalso; dsimp [i, c₁] at h2; omega
              rw [← hi_eq]
              exact le_iSup (fun i : Fin k ↦ Submodule.map (LinearMap.mulLeft F (α i))
                (powerSpan F x (largeLengthTuple n m k i))) i
            · let i : Fin k := ⟨c₁ + v + (s : ℕ), by dsimp [c₁, v, r, u]; omega⟩
              have hi_eq : Submodule.map (LinearMap.mulLeft F (α i))
                  (powerSpan F x (largeLengthTuple n m k i)) =
                  Submodule.span F ({x ^ (u + (s : ℕ))} : Set E) := by
                rw [largeLengthTuple_of_ge ht i]; dsimp only [α]; split_ifs with h1 h2 h3
                · exfalso; dsimp [i, c₁] at h1; omega
                · exfalso; dsimp [i, c₁] at h2; omega
                · rw [map_mulLeft_powerSpan_one,
                    show (i : ℕ) - (c₁ + v) = (s : ℕ) by dsimp [i]; omega]
                · exfalso; dsimp [i] at h3; omega
              rw [← hi_eq]
              exact le_iSup (fun i : Fin k ↦ Submodule.map (LinearMap.mulLeft F (α i))
                (powerSpan F x (largeLengthTuple n m k i))) i
          have hwt : rankWeight F cw = w := by
            rw [rankWeight_def, hspan, finrank_powerSpan hx (hm ▸ hwm)]
          have hcw_mem : cw ∈ largeLengthCode x hmn hkn hn := by
            rw [largeLengthCode_def, blockPowerCode_def, Matrix.mem_generatedBy_iff]; exact ⟨α, rfl⟩
          exact (mem_rankWeightSpectrum_iff F).mpr
            ⟨cw, hcw_mem, by rw [← rankWeight_pos_iff F, hwt]; omega, hwt⟩
  · push Not at ht
    have hh1 : largeLengthParam n m k = 1 := by
      rw [largeLengthParam_eq_one_iff]; have := Nat.lt_two_pow_self (n := largeLengthT n m k + 2)
      omega
    rw [hh1]
    refine Set.Subset.antisymm ?_ ?_
    · have hsub := rankWeightSpectrum_subset_Icc F (largeLengthCode x hmn hkn hn)
      rwa [hm, min_eq_left hmn.le] at hsub
    · obtain ⟨hm2, hm_trail⟩ := two_le_deg_and_deg_le_trailing_of_lt hmn hkn hn ht
      let β := (n - k) / (m - 1)
      rintro w ⟨hw1, hwm⟩
      let α : Fin k → E := fun i ↦
        if β + 1 ≤ (i : ℕ) ∧ (i : ℕ) - (β + 1) < w then x ^ ((i : ℕ) - (β + 1)) else 0
      let cw := α ᵥ* blockPowerMatrix x (largeLengthTuple n m k) hsum
      have hspan : entrySpan F cw = powerSpan F x w := by
        have hp0 := powerSpan_sup_iSup_span_pow F x 0 w
        rw [powerSpan_zero, bot_sup_eq, zero_add] at hp0
        rw [entrySpan_vecMul_blockPowerMatrix, ← hp0]
        refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun s ↦ ?_)
        · dsimp only [α]; split_ifs with hi
          · have hns1 : largeLengthTuple n m k i = 1 := by
              rw [largeLengthTuple_of_lt ht i]; split_ifs with h1 h2
              · exfalso; dsimp [β] at hi; omega
              · exfalso; dsimp [β] at hi; omega
              · rfl
            rw [hns1, map_mulLeft_powerSpan_one]
            simpa [zero_add] using le_iSup
              (fun s : Fin w ↦ Submodule.span F ({x ^ (0 + (s : ℕ))} : Set E))
              ⟨(i : ℕ) - (β + 1), hi.2⟩
          · simp
        · let i : Fin k := ⟨β + 1 + (s : ℕ), by dsimp [β] at *; omega⟩
          have hns1 : largeLengthTuple n m k i = 1 := by
            rw [largeLengthTuple_of_lt ht i]; split_ifs with h1 h2
            · exfalso; dsimp [i, β] at h1; omega
            · exfalso; dsimp [i, β] at h2; omega
            · rfl
          have hi_eq : Submodule.map (LinearMap.mulLeft F (α i))
              (powerSpan F x (largeLengthTuple n m k i)) =
              Submodule.span F ({x ^ (0 + (s : ℕ))} : Set E) := by
            rw [hns1]; dsimp only [α]; split_ifs with hi_cond
            · rw [map_mulLeft_powerSpan_one, show (i : ℕ) - (β + 1) = (s : ℕ) by dsimp [i]; omega,
                zero_add]
            · exfalso; dsimp [i] at hi_cond; omega
          rw [← hi_eq]
          exact le_iSup (fun i : Fin k ↦ Submodule.map (LinearMap.mulLeft F (α i))
            (powerSpan F x (largeLengthTuple n m k i))) i
      have hwt : rankWeight F cw = w := by
        rw [rankWeight_def, hspan, finrank_powerSpan hx (hm ▸ hwm)]
      have hcw_mem : cw ∈ largeLengthCode x hmn hkn hn := by
        rw [largeLengthCode_def, blockPowerCode_def, Matrix.mem_generatedBy_iff]; exact ⟨α, rfl⟩
      exact (mem_rankWeightSpectrum_iff F).mpr
        ⟨cw, hcw_mem, by rw [← rankWeight_pos_iff F, hwt]; omega, hwt⟩

/-- Exact weight-spectrum size `(rankWeightSpectrum F (largeLengthCode ...)).ncard = m - h + 1`. -/
theorem ncard_rankWeightSpectrum_largeLengthCode (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {x : E} {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hm : Module.finrank F E = m) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    (rankWeightSpectrum F (largeLengthCode x hmn hkn hn)).ncard =
      m - largeLengthParam n m k + 1 := by
  have hh_le := largeLengthParam_le_deg hmn hn
  rw [rankWeightSpectrum_largeLengthCode F hmn hkn hn hm hx, ← Finset.coe_Icc,
    Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Lower bound `[E : F] - h + 1 ≤ maxCodeWeightSpectrumSize F E n k` for `[E : F] < n`,
`k ≤ n`, and `n ≤ k * [E : F]` over a finite field `E`. -/
theorem sub_largeLengthParam_le_maxCodeWeightSpectrumSize (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n k : ℕ} (hmn : Module.finrank F E < n) (hkn : k ≤ n)
    (hn : n ≤ k * Module.finrank F E) :
    Module.finrank F E - largeLengthParam n (Module.finrank F E) k + 1 ≤
      maxCodeWeightSpectrumSize F E n k := by
  obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
  have hnd := isNondegenerateRankCode_largeLengthCode F hmn hkn hn rfl hx
  have hfin := finrank_largeLengthCode x hmn hkn hn
  have hnc := ncard_rankWeightSpectrum_largeLengthCode F hmn hkn hn rfl hx
  exact hnc ▸ ncard_rankWeightSpectrum_le_maxCodeWeightSpectrumSize F hfin hnd

/-- Lower bound $m - h + 1 \le L_{\mathrm{rk}}(n, m, k, q)$ for `IsPrimePow q`, `m < n`, `k ≤ n`,
and `n ≤ k * m`. -/
theorem sub_largeLengthParam_le_maxNumRankWeights {n m k q : ℕ} (hq : IsPrimePow q)
    (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m) :
    m - largeLengthParam n m k + 1 ≤ maxNumRankWeights n m k q := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm1
  rw [maxNumRankWeights_eq_maxCodeWeightSpectrumSize F E hcard hdeg, ← hdeg]
  exact sub_largeLengthParam_le_maxCodeWeightSpectrumSize F E (hdeg ▸ hmn) hkn (hdeg ▸ hn)

/-- Concrete parameter evaluation and code weight spectrum for `(n, m, k) = (11, 5, 4)`
($t = 1$, $a = 6$, $h = 1$, $z = 0$, $\mathbf{n} = (5, 3, 2, 1)$, $\mathrm{WS} = [1, 5]$). -/
theorem largeLengthExample_11_5_4 (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hm : Module.finrank F E = 5) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    largeLengthT 11 5 4 = 1 ∧ largeLengthA 11 5 4 = 6 ∧ largeLengthParam 11 5 4 = 1 ∧
      largeLengthShift 11 5 4 = 0 ∧ largeLengthTuple 11 5 4 = ![5, 3, 2, 1] ∧
      rankWeightSpectrum F (largeLengthCode x (by decide : 5 < 11) (by decide : 4 ≤ 11)
        (by decide : 11 ≤ 4 * 5)) = Set.Icc 1 5 := by
  have ht : largeLengthT 11 5 4 = 1 := by rw [largeLengthT_def]
  have ha : largeLengthA 11 5 4 = 6 := by rw [largeLengthA_def, ht]
  have hh : largeLengthParam 11 5 4 = 1 := by rw [largeLengthParam_def, ha, ht]; decide
  have hz : largeLengthShift 11 5 4 = 0 :=
    (largeLengthShift_eq_zero_iff (by omega)).mpr (by rw [ht, ha]; decide)
  refine ⟨ht, ha, hh, hz, (by
    ext i; rw [largeLengthTuple_of_ge (by omega) i, ht, ha, hz]
    fin_cases i <;> simp [psiPartition_apply]),
    by rw [rankWeightSpectrum_largeLengthCode F _ _ _ hm hx, hh]⟩

/-- Concrete parameter evaluation and code weight spectrum for `(n, m, k) = (12, 7, 6)`
($t = 4$, $a = 12$, $h = 1$, $z = 2$, $\mathbf{n} = (5, 3, 1, 1, 1, 1)$, $\mathrm{WS} = [1, 7]$). -/
theorem largeLengthExample_12_7_6 (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hm : Module.finrank F E = 7) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    largeLengthT 12 7 6 = 4 ∧ largeLengthA 12 7 6 = 12 ∧ largeLengthParam 12 7 6 = 1 ∧
      largeLengthShift 12 7 6 = 2 ∧ largeLengthTuple 12 7 6 = ![5, 3, 1, 1, 1, 1] ∧
      rankWeightSpectrum F (largeLengthCode x (by decide : 7 < 12) (by decide : 6 ≤ 12)
        (by decide : 12 ≤ 6 * 7)) = Set.Icc 1 7 := by
  have ht : largeLengthT 12 7 6 = 4 := by rw [largeLengthT_def]
  have ha : largeLengthA 12 7 6 = 12 := by rw [largeLengthA_def, ht]
  have hh : largeLengthParam 12 7 6 = 1 := by rw [largeLengthParam_def, ha, ht]; decide
  have hz : largeLengthShift 12 7 6 = 2 := by
    rw [largeLengthShift_eq_iff (by omega)]; simp only [mem_largeLengthShiftSet_iff, ht, ha]; decide
  refine ⟨ht, ha, hh, hz, (by
    ext i; rw [largeLengthTuple_of_ge (by omega) i, ht, ha, hz]
    fin_cases i <;> simp [psiPartition_apply]),
    by rw [rankWeightSpectrum_largeLengthCode F _ _ _ hm hx, hh]⟩

/-- Concrete parameter evaluation and code weight spectrum for `(n, m, k) = (12, 3, 10)`
($t = 6$, $a = 6 < 8$, $h = 1$, $\mathbf{n} = (3, 1, 1, 1, 1, 1, 1, 1, 1, 1)$,
$\mathrm{WS} = [1, 3]$). -/
theorem largeLengthExample_12_3_10 (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hm : Module.finrank F E = 3) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    largeLengthT 12 3 10 = 6 ∧ largeLengthA 12 3 10 = 6 ∧ largeLengthParam 12 3 10 = 1 ∧
      largeLengthTuple 12 3 10 = ![3, 1, 1, 1, 1, 1, 1, 1, 1, 1] ∧
      rankWeightSpectrum F (largeLengthCode x (by decide : 3 < 12) (by decide : 10 ≤ 12)
        (by decide : 12 ≤ 10 * 3)) = Set.Icc 1 3 := by
  have ht : largeLengthT 12 3 10 = 6 := by rw [largeLengthT_def]
  have ha : largeLengthA 12 3 10 = 6 := by rw [largeLengthA_def, ht]
  have hh : largeLengthParam 12 3 10 = 1 := by rw [largeLengthParam_def, ha, ht]; decide
  refine ⟨ht, ha, hh, by ext i; rw [largeLengthTuple_of_lt (by omega) i]; fin_cases i <;> decide,
    by rw [rankWeightSpectrum_largeLengthCode F _ _ _ hm hx, hh]⟩

/-! ### 3. Super-Increasing Weight Extraction and Geometric Trace-Dual Upper Bound -/

private lemma sum_range_two_pow (r : ℕ) : ∑ i ∈ Finset.range r, 2 ^ i = 2 ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih, pow_succ']; have := Nat.one_le_pow r 2 two_pos; omega

private lemma two_pow_mul_largeLengthParam_le {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m)
    (hh : 1 < largeLengthParam n m k) :
    largeLengthParam n m k = largeLengthA n m k / 2 ^ (largeLengthT n m k + 1) ∧
      2 ^ largeLengthT n m k * largeLengthParam n m k ≤ m := by
  have hh_eq : largeLengthParam n m k = largeLengthA n m k / 2 ^ (largeLengthT n m k + 1) := by
    have := largeLengthParam_def n m k; omega
  have hmul : 2 ^ (largeLengthT n m k + 1) * largeLengthParam n m k ≤ largeLengthA n m k :=
    hh_eq ▸ Nat.mul_div_le _ _
  have ha_le := largeLengthA_le_two_mul hmn hn
  have hp : 2 ^ (largeLengthT n m k + 1) * largeLengthParam n m k =
      2 * (2 ^ largeLengthT n m k * largeLengthParam n m k) := by rw [pow_succ']; ring
  exact ⟨hh_eq, by omega⟩

/-- **Super-increasing weight extraction for `n > m`**: when `m < n`, `n ≤ k * m`,
`1 < largeLengthParam n m k`, and `S ⊆ Set.Icc 1 m` satisfies
`m - largeLengthParam n m k + 2 ≤ S.ncard`, there exists a strictly increasing sequence
`s : Fin (largeLengthT n m k + 2) → ℕ` in `S` satisfying both the dyadic interval bounds and the
super-increasing inequality `(∑ i < j, s i) < s j` for all `1 ≤ (j : ℕ)`. -/
theorem exists_superIncreasing_largeLength {n m k : ℕ} (hmn : m < n) (hn : n ≤ k * m)
    (hh : 1 < largeLengthParam n m k) {S : Set ℕ} (hS_sub : S ⊆ Set.Icc 1 m)
    (hS_card : m - largeLengthParam n m k + 2 ≤ S.ncard) :
    ∃ s : Fin (largeLengthT n m k + 2) → ℕ,
      StrictMono s ∧ (∀ i, s i ∈ S) ∧
      (∀ j : Fin (largeLengthT n m k + 2), 1 ≤ (j : ℕ) →
        (s 0 + (2 ^ ((j : ℕ) - 1) - 1) * largeLengthParam n m k + 1 ≤ s j ∧
          s j ≤ 2 ^ ((j : ℕ) - 1) * largeLengthParam n m k) ∧
        (∑ i : Fin (largeLengthT n m k + 2) with i < j, s i) < s j) := by
  obtain ⟨-, h2th_le⟩ := two_pow_mul_largeLengthParam_le hmn hn hh
  set t := largeLengthT n m k; set h := largeLengthParam n m k
  have hh_le_m := largeLengthParam_le_deg hmn hn
  have hS_fin : S.Finite := (Set.finite_Icc 1 m).subset hS_sub
  have hS_ne : S.Nonempty := by rw [← Set.ncard_pos hS_fin]; omega
  set s₀ := sInf S
  have hs₀_mem : s₀ ∈ S := Nat.sInf_mem hS_ne
  have hs₀_bounds : 1 ≤ s₀ ∧ s₀ ≤ m := hS_sub hs₀_mem
  have hS_sub_s₀ : S ⊆ Set.Icc s₀ m := fun x hx ↦ ⟨Nat.sInf_le hx, (hS_sub hx).2⟩
  have hIcc_fin : (Set.Icc s₀ m).Finite := Set.finite_Icc s₀ m
  have hdiff_add := Set.ncard_sdiff_add_ncard_of_subset hS_sub_s₀ hIcc_fin
  have hIcc_card : (Set.Icc s₀ m).ncard = m - s₀ + 1 := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have hs₀_lt_h : s₀ + 1 ≤ h := by omega
  have hdiff_le : (Set.Icc s₀ m \ S).ncard ≤ h - s₀ - 1 := by omega
  have hex_step : ∀ j : ℕ, 1 ≤ j → j ≤ t + 1 →
      ∃ x ∈ S, s₀ + (2 ^ (j - 1) - 1) * h + 1 ≤ x ∧ x ≤ 2 ^ (j - 1) * h := by
    intro j hj1 hjt
    have hp1 : 1 ≤ 2 ^ (j - 1) := Nat.one_le_pow _ 2 two_pos
    set M := (2 ^ (j - 1) - 1) * h; set L := s₀ + M + 1; set R := 2 ^ (j - 1) * h
    have hMR : M + h = R := by
      have : (2 ^ (j - 1) - 1) + 1 = 2 ^ (j - 1) := by omega
      dsimp [M, R]; nlinarith
    have hR_le_m : R ≤ m :=
      (Nat.mul_le_mul_right h (Nat.pow_le_pow_right two_pos (by omega))).trans h2th_le
    have hsub_Icc : Set.Icc L R ⊆ Set.Icc s₀ m := by
      rintro x ⟨hxL, hxR⟩; exact ⟨by omega, hxR.trans hR_le_m⟩
    have hcard_I : (Set.Icc L R).ncard = h - s₀ := by
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    by_contra! hdisj
    have hsub_diff : Set.Icc L R ⊆ Set.Icc s₀ m \ S := fun x hx ↦
      ⟨hsub_Icc hx, fun hxS ↦ (not_le_of_gt (hdisj x hxS hx.1)) hx.2⟩
    have := Set.ncard_le_ncard hsub_diff hIcc_fin.sdiff; omega
  let s : Fin (t + 2) → ℕ := fun j ↦
    if hj : (j : ℕ) = 0 then s₀ else (hex_step (j : ℕ) (by omega) (by have := j.2; omega)).choose
  have hs_zero : s 0 = s₀ := by simp [s]
  have hs_mem : ∀ j : Fin (t + 2), s j ∈ S := fun j ↦ by
    dsimp only [s]; split_ifs with hj
    · exact hs₀_mem
    · exact (hex_step (j : ℕ) (by omega) (by have := j.2; omega)).choose_spec.1
  have hs_ivl : ∀ j : Fin (t + 2), 1 ≤ (j : ℕ) →
      s₀ + (2 ^ ((j : ℕ) - 1) - 1) * h + 1 ≤ s j ∧ s j ≤ 2 ^ ((j : ℕ) - 1) * h := fun j hj1 ↦ by
    dsimp only [s]; split_ifs with hj
    · omega
    · exact (hex_step (j : ℕ) hj1 (by have := j.2; omega)).choose_spec.2
  have hs_super : ∀ j : Fin (t + 2), 1 ≤ (j : ℕ) →
      (∑ i : Fin (t + 2) with i < j, s i) < s j := fun j hj1 ↦ by
    let g : ℕ → ℕ := fun r ↦ if hr : r < t + 2 then s ⟨r, hr⟩ else 0
    have hbij : (∑ i : Fin (t + 2) with i < j, s i) = ∑ r ∈ Finset.range (j : ℕ), g r := by
      refine Finset.sum_bij (fun (i : Fin (t + 2)) _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
        exact Finset.mem_range.mpr hi
      · intro _ _ _ _ heq; exact Fin.ext heq
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨⟨r, by have := j.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
      · intro i _; simp [g, i.2]
    have hg0 : g 0 = s₀ := by
      simp only [g, show 0 < t + 2 by omega, ↓reduceDIte]; exact hs_zero
    have hg_succ : ∀ r ∈ Finset.range ((j : ℕ) - 1), g (r + 1) ≤ 2 ^ r * h := fun r hr ↦ by
      rw [Finset.mem_range] at hr; have hr_lt : r + 1 < t + 2 := by have := j.2; omega
      simp only [g, hr_lt, ↓reduceDIte]
      simpa using (hs_ivl ⟨r + 1, hr_lt⟩ (by dsimp; omega)).2
    have hsum_ub : ∑ r ∈ Finset.range (j : ℕ), g r ≤ (2 ^ ((j : ℕ) - 1) - 1) * h + s₀ := by
      rw [show (j : ℕ) = ((j : ℕ) - 1) + 1 by omega, Finset.sum_range_succ', hg0]
      refine Nat.add_le_add_right ?_ s₀
      calc ∑ r ∈ Finset.range ((j : ℕ) - 1), g (r + 1)
          ≤ ∑ r ∈ Finset.range ((j : ℕ) - 1), 2 ^ r * h := Finset.sum_le_sum hg_succ
        _ = (2 ^ ((j : ℕ) - 1) - 1) * h := by rw [← Finset.sum_mul, sum_range_two_pow]
    have := (hs_ivl j hj1).1; rw [hbij]; omega
  have hs_mono : StrictMono s := fun i j hij ↦
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩)).trans_lt
      (hs_super j (by have : (i : ℕ) < (j : ℕ) := hij; omega))
  exact ⟨s, hs_mono, hs_mem, fun j hj1 ↦ ⟨hs_zero ▸ hs_ivl j hj1, hs_super j hj1⟩⟩

private lemma linearIndependent_of_superIncreasing_rankWeight (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] {m' n : ℕ} {c : Fin m' → Fin n → E} {s : Fin m' → ℕ}
    (hc_ne : ∀ i, c i ≠ 0) (hwt : ∀ i, rankWeight F (c i) = s i)
    (hsuper : ∀ j : Fin m', 1 ≤ (j : ℕ) → (∑ i : Fin m' with i < j, s i) < s j) :
    LinearIndependent E c := by
  classical
  rw [Fintype.linearIndependent_iff]; intro α hα
  by_contra hne; push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
  let supp := Finset.univ.filter fun i : Fin m' ↦ α i ≠ 0
  have hsupp_ne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let j := supp.max' hsupp_ne
  have hαj : α j ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem supp hsupp_ne)).2
  have hgt_zero : ∀ i : Fin m', j < i → α i = 0 := fun i hji ↦ by
    by_contra hαi
    exact (not_le_of_gt hji)
      (Finset.le_max' supp i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hαi⟩))
  by_cases hj0 : (j : ℕ) = 0
  · have hsingle : ∑ i : Fin m', α i • c i = α j • c j :=
      Finset.sum_eq_single j (fun i _ hij ↦ by
        rw [hgt_zero i (Fin.lt_def.mpr (by have := Fin.val_ne_of_ne hij; omega)), zero_smul])
        (by simp)
    rw [hsingle, smul_eq_zero] at hα; exact hα.elim hαj (hc_ne j)
  · have hj1 : 1 ≤ (j : ℕ) := by omega
    let low := Finset.univ.filter fun i : Fin m' ↦ i < j
    have hsum_split : α j • c j + ∑ i ∈ low, α i • c i = 0 := by
      have hj_not : j ∉ low := by simp [low]
      refine ((Finset.sum_insert (f := fun i ↦ α i • c i) hj_not).symm.trans ?_).trans hα
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not ↦ ?_
      simp only [Finset.mem_insert, low, Finset.mem_filter, Finset.mem_univ, true_and,
        not_or] at hi_not
      have hji : j < i := Fin.lt_def.mpr (by
        have := Fin.val_ne_of_ne hi_not.1; have : ¬ ((i : ℕ) < (j : ℕ)) := hi_not.2; omega)
      rw [hgt_zero i hji, zero_smul]
    have heq_neg : α j • c j = - ∑ i ∈ low, α i • c i := eq_neg_of_add_eq_zero_left hsum_split
    have hwt_lhs : rankWeight F (α j • c j) = s j := by
      rw [rankWeight_smul_of_ne_zero F hαj, hwt j]
    have hwt_rhs : rankWeight F (- ∑ i ∈ low, α i • c i) ≤ ∑ i ∈ low, s i := by
      rw [rankWeight_neg]
      refine (rankWeight_sum_le F low (fun i ↦ α i • c i)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      by_cases hαi : α i = 0
      · simp [hαi]
      · rw [rankWeight_smul_of_ne_zero F hαi, hwt i]
    exact (not_le_of_gt (hsuper j hj1)) (by rw [← hwt_lhs, heq_neg]; exact hwt_rhs)

private lemma exists_sum_eq_of_mem_sup_span {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] {ι : Type*} (x : ι → V) (S₀ : Finset ι) {v : V}
    (hv : v ∈ S₀.sup fun i ↦ Submodule.span E ({x i} : Set V)) :
    ∃ f : ι → E, ∑ i ∈ S₀, f i • x i = v := by
  classical
  induction S₀ using Finset.induction_on generalizing v with
  | empty => simp only [Finset.sup_empty, Submodule.mem_bot] at hv; exact ⟨0, by simp [hv]⟩
  | insert a S₀ ha ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hv; obtain ⟨u, hu, w, hw, rfl⟩ := hv
    rw [Submodule.mem_span_singleton] at hu; obtain ⟨c, rfl⟩ := hu; obtain ⟨f, rfl⟩ := ih hw
    refine ⟨Function.update f a c, ?_⟩
    rw [Finset.sum_insert ha, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      have hia : i ≠ a := fun heq ↦ ha (heq ▸ hi); rw [Function.update_of_ne hia]

private lemma sum_finrank_le_of_disjoint_sup {F W : Type*} [Field F] [AddCommGroup W]
    [Module F W] [FiniteDimensional F W] {ι : Type*} [Fintype ι]
    (V : ι → Submodule F W) (U : Submodule F W) (hVU : ∀ i, V i ≤ U)
    (hdisj : ∀ (s : Finset ι) (a : ι), a ∉ s → Disjoint (V a) (s.sup V)) :
    ∑ i : ι, Module.finrank F (V i) ≤ Module.finrank F U := by
  classical
  have hsup_eq : ∀ s : Finset ι,
      Module.finrank F ↥(s.sup V) = ∑ i ∈ s, Module.finrank F (V i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha]
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
      have hinf : Module.finrank F ↥(V a ⊓ s.sup V) = 0 := by
        rw [(hdisj s a ha).eq_bot, finrank_bot]
      rw [hinf, add_zero, ih] at hgrass; exact hgrass
  rw [← hsup_eq Finset.univ]
  exact Submodule.finrank_mono (Finset.sup_le fun i _ ↦ hVU i)

/-- **Geometric trace-dual upper bound for nondegenerate `[n, k]` codes (`n > m`)**: over a finite
field `E` with `[E : F] = m < n`, every nondegenerate `k`-dimensional code `C` satisfies
`(rankWeightSpectrum F C).ncard ≤ m - largeLengthParam n m k + 1`. -/
theorem ncard_rankWeightSpectrum_le_sub_largeLengthParam (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hm : Module.finrank F E = m) (hk : Module.finrank E C = k) (hmn : m < n)
    (hC : IsNondegenerateRankCode F C) :
    (rankWeightSpectrum F C).ncard ≤ m - largeLengthParam n m k + 1 := by
  subst hk; set k := Module.finrank E C
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hn : n ≤ k * m := hm ▸ length_le_mul_finrank_of_isNondegenerateRankCode F hC
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  by_cases hh : largeLengthParam n m k ≤ 1
  · have hh1 := le_antisymm hh (one_le_largeLengthParam n m k)
    have hmin := ncard_rankWeightSpectrum_le_min F C
    rw [hm, min_eq_left hmn.le] at hmin; omega
  · push Not at hh
    obtain ⟨hh_eq, h2th_le⟩ := two_pow_mul_largeLengthParam_le hmn hn hh
    set t := largeLengthT n m k; set a := largeLengthA n m k; set h := largeLengthParam n m k
    by_contra! hgt
    have hS_sub : rankWeightSpectrum F C ⊆ Set.Icc 1 m := by
      have hsub := rankWeightSpectrum_subset_Icc F C; rwa [hm, min_eq_left hmn.le] at hsub
    obtain ⟨s, -, hs_mem, hs_props⟩ := exists_superIncreasing_largeLength hmn hn hh hS_sub hgt
    obtain ⟨G, hG, -⟩ := C.exists_isGeneratorMatrix
    have hG_eq : G.generatedBy = C := (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
    have hex_x : ∀ i : Fin (t + 2),
        ∃ v : Fin k → E, v ᵥ* G ≠ 0 ∧ rankWeight F (v ᵥ* G) = s i := fun i ↦ by
      obtain ⟨c, hc, hne, hwt⟩ := (mem_rankWeightSpectrum_iff F).mp (hs_mem i)
      rw [← hG_eq, Matrix.mem_generatedBy_iff] at hc; obtain ⟨v, rfl⟩ := hc; exact ⟨v, hne, hwt⟩
    let x : Fin (t + 2) → Fin k → E := fun i ↦ (hex_x i).choose
    have hxG_ne : ∀ i, x i ᵥ* G ≠ 0 := fun i ↦ (hex_x i).choose_spec.1
    have hxG_wt : ∀ i, rankWeight F (x i ᵥ* G) = s i := fun i ↦ (hex_x i).choose_spec.2
    have hx_ne : ∀ i, x i ≠ 0 := fun i h0 ↦ hxG_ne i (by simp [h0])
    have hli_x : LinearIndependent E x := LinearIndependent.of_comp G.vecMulLinear
      (linearIndependent_of_superIncreasing_rankWeight F hxG_ne hxG_wt fun j hj1 ↦
        (hs_props j hj1).2)
    set U := colSpanSubmodule F G
    let V : Fin (t + 2) → Submodule F (Fin k → E) := fun i ↦
      traceDualSubmodule F U ⊓ (Submodule.span E ({x i} : Set (Fin k → E))).restrictScalars F
    have hdisj : ∀ (S₀ : Finset (Fin (t + 2))) (j : Fin (t + 2)),
        j ∉ S₀ → Disjoint (V j) (S₀.sup V) := by
      intro S₀ j hj_not; rw [Submodule.disjoint_def]; intro v hvj hvs
      obtain ⟨cj, rfl⟩ := Submodule.mem_span_singleton.mp hvj.2
      have hsup_le : S₀.sup V ≤
          (S₀.sup fun i ↦ Submodule.span E ({x i} : Set (Fin k → E))).restrictScalars F :=
        Finset.sup_le fun i hi z hz ↦
          Finset.le_sup (f := fun i ↦ Submodule.span E ({x i} : Set (Fin k → E))) hi hz.2
      obtain ⟨f, hf_sum⟩ := exists_sum_eq_of_mem_sup_span x S₀ (hsup_le hvs)
      let β : Fin (t + 2) → E := fun i ↦ if i = j then -cj else if i ∈ S₀ then f i else 0
      have hsum_zero : ∑ i : Fin (t + 2), β i • x i = 0 := by
        have hsplit : ∑ i : Fin (t + 2), β i • x i = (-cj) • x j + ∑ i ∈ S₀, f i • x i := by
          rw [← Finset.sum_subset (Finset.subset_univ (insert j S₀)) (fun i _ hi ↦ by
            simp only [Finset.mem_insert, not_or] at hi; simp [β, hi.1, hi.2]),
            Finset.sum_insert hj_not]
          congr 1
          · simp [β]
          · exact Finset.sum_congr rfl fun i hi ↦ by
              have hij : i ≠ j := fun heq ↦ hj_not (heq ▸ hi); simp [β, hij, hi]
        rw [hsplit, hf_sum, neg_smul, neg_add_cancel]
      have hcj : cj = 0 := by
        simpa [β] using Fintype.linearIndependent_iff.mp hli_x β hsum_zero j
      rw [hcj, zero_smul]
    have hsum_le := sum_finrank_le_of_disjoint_sup V (traceDualSubmodule F U)
      (fun _ ↦ inf_le_left) hdisj
    have hdual_dim : Module.finrank F (traceDualSubmodule F U) = k * m - n := by
      rw [finrank_traceDualSubmodule F U, hm, (isNondegenerateRankCode_def F C).mp hC k G rfl hG]
    have hVi_dim : ∀ i : Fin (t + 2), Module.finrank F (V i) = m - s i := fun i ↦ by
      rw [finrank_traceDualSubmodule_inf_span_eq_sub_rankWeight F rfl hG hC (hx_ne i), hm, hxG_wt i]
    have hs0_le : s 0 + 1 ≤ h := by
      have h1 := (hs_props ⟨1, Nat.one_lt_succ_succ t⟩ le_rfl).1; simpa using h1.1.trans h1.2
    have hh_le_m := largeLengthParam_le_deg hmn hn
    have hterm0 : m + 1 ≤ Module.finrank F (V 0) + h := by rw [hVi_dim 0]; omega
    have hterm_succ : ∀ r : Fin (t + 1),
        m ≤ Module.finrank F (V r.succ) + 2 ^ (r : ℕ) * h := fun r ↦ by
      have hr_ub : s r.succ ≤ 2 ^ (r : ℕ) * h := by simpa using (hs_props r.succ (by simp)).1.2
      have hpow_le : 2 ^ (r : ℕ) * h ≤ m :=
        (Nat.mul_le_mul_right h (Nat.pow_le_pow_right two_pos (by have := r.2; omega))).trans
          h2th_le
      rw [hVi_dim r.succ]; omega
    have hsum_succ : (t + 1) * m ≤
        ∑ r : Fin (t + 1), (Module.finrank F (V r.succ) + 2 ^ (r : ℕ) * h) := by
      calc (t + 1) * m = ∑ _ : Fin (t + 1), m := by simp
        _ ≤ _ := Finset.sum_le_sum fun r _ ↦ hterm_succ r
    rw [Finset.sum_add_distrib, ← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun r : ℕ ↦ 2 ^ r) (t + 1), sum_range_two_pow] at hsum_succ
    have hgeom_h : h + (2 ^ (t + 1) - 1) * h = 2 ^ (t + 1) * h := by
      have hp : 1 ≤ 2 ^ (t + 1) := Nat.one_le_pow _ 2 two_pos
      have : 1 + (2 ^ (t + 1) - 1) = 2 ^ (t + 1) := by omega
      nlinarith
    have htotal : (t + 2) * m + 1 ≤
        (∑ i : Fin (t + 2), Module.finrank F (V i)) + 2 ^ (t + 1) * h := by
      rw [Fin.sum_univ_succ]; have := Nat.add_le_add hterm0 hsum_succ; linarith
    have hkmn : (t + 2) * m + 1 ≤ k * m - n + 2 ^ (t + 1) * h :=
      htotal.trans (Nat.add_le_add_right (hdual_dim ▸ hsum_le) _)
    have ht_le : t ≤ k - 2 := largeLengthT_le_sub_two hmn hn
    have han : (k - t - 2) * m + a = n := sub_largeLengthT_sub_two_mul_add_largeLengthA hmn hn
    have hkm_split : (k - t - 2) * m + (t + 2) * m = k * m := by
      have : (k - t - 2) + (t + 2) = k := by omega
      nlinarith
    have hmul_div : 2 ^ (t + 1) * h ≤ a := hh_eq ▸ Nat.mul_div_le a (2 ^ (t + 1))
    omega

/-- Upper bound `maxCodeWeightSpectrumSize F E n k ≤ [E : F] - h + 1` whenever `[E : F] < n`
over a finite field `E`. -/
theorem maxCodeWeightSpectrumSize_le_sub_largeLengthParam (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n k : ℕ} (hmn : Module.finrank F E < n) :
    maxCodeWeightSpectrumSize F E n k ≤
      Module.finrank F E - largeLengthParam n (Module.finrank F E) k + 1 := by
  rw [maxCodeWeightSpectrumSize_def]
  rcases (achievableCodeSpectrumSizes F E n k).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun s hs ↦ ?_
    rw [achievableCodeSpectrumSizes_def] at hs; rcases hs with ⟨C, hk, hnd, rfl⟩
    exact ncard_rankWeightSpectrum_le_sub_largeLengthParam F rfl hk hmn hnd

/-- Upper bound $L_{\mathrm{rk}}(n, m, k, q) \le m - h + 1$ whenever $m < n$. -/
theorem maxNumRankWeights_le_sub_largeLengthParam {n m k q : ℕ} (hmn : m < n) :
    maxNumRankWeights n m k q ≤ m - largeLengthParam n m k + 1 := by
  rw [maxNumRankWeights_def]
  rcases (achievableRankSpectrumSizes n m k q).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, csSup_empty]; exact Nat.zero_le _
  · refine csSup_le hne fun s hs ↦ ?_
    rw [achievableRankSpectrumSizes_def] at hs
    rcases hs with ⟨F, E, _, _, _, _, C, -, hm, hk, hnd, rfl⟩
    exact ncard_rankWeightSpectrum_le_sub_largeLengthParam F hm hk hmn hnd

/-! ### 4. Exact Formula for $L_{\mathrm{rk}}$, FWS Characterization, and Minimum Distance Bound -/

/-- **Exact maximum rank-weight spectrum size in the large-length regime (`[E : F] < n`)**:
for `[E : F] < n`, `k ≤ n`, and `n ≤ k * [E : F]` over a finite field `E`,
`maxCodeWeightSpectrumSize F E n k = [E : F] - largeLengthParam n [E : F] k + 1`. -/
theorem maxCodeWeightSpectrumSize_eq_of_finrank_lt (F E : Type*) [Field F] [Field E] [Algebra F E]
    [Finite E] {n k : ℕ} (hmn : Module.finrank F E < n) (hkn : k ≤ n)
    (hn : n ≤ k * Module.finrank F E) :
    maxCodeWeightSpectrumSize F E n k =
      Module.finrank F E - largeLengthParam n (Module.finrank F E) k + 1 :=
  le_antisymm (maxCodeWeightSpectrumSize_le_sub_largeLengthParam F E hmn)
    (sub_largeLengthParam_le_maxCodeWeightSpectrumSize F E hmn hkn hn)

/-- **Exact formula for $L_{\mathrm{rk}}(n, m, k, q)$ when $n > m$**: for `IsPrimePow q`,
`m < n`, `k ≤ n`, and `n ≤ k * m`, $L_{\mathrm{rk}}(n, m, k, q) = m - h + 1$. -/
theorem maxNumRankWeights_eq_of_gt {n m k q : ℕ} (hq : IsPrimePow q) (hmn : m < n)
    (hkn : k ≤ n) (hn : n ≤ k * m) :
    maxNumRankWeights n m k q = m - largeLengthParam n m k + 1 :=
  le_antisymm (maxNumRankWeights_le_sub_largeLengthParam hmn)
    (sub_largeLengthParam_le_maxNumRankWeights hq hmn hkn hn)

/-- Over a finite field `E` with `[E : F] = m` and primitive generator `x`,
`largeLengthCode x hmn hkn hn` is $L_{\mathrm{rk}}$-optimal. -/
theorem isLRkOptimal_largeLengthCode (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {x : E} {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hm : Module.finrank F E = m) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    IsLRkOptimal F (largeLengthCode x hmn hkn hn) := by
  rw [isLRkOptimal_def, finrank_largeLengthCode]
  refine ⟨isNondegenerateRankCode_largeLengthCode F hmn hkn hn hm hx, ?_⟩
  rw [ncard_rankWeightSpectrum_largeLengthCode F hmn hkn hn hm hx,
    maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (hm ▸ hmn) hkn (hm ▸ hn), hm]

/-- `largeLengthCode x hmn hkn hn` is FWS if and only if `a < 2 ^ (t + 2)`. -/
theorem isFWSRankCode_largeLengthCode_iff (F : Type*) {E : Type*} [Field F] [Field E]
    [Algebra F E] {x : E} {n m k : ℕ} (hmn : m < n) (hkn : k ≤ n) (hn : n ≤ k * m)
    (hm : Module.finrank F E = m) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    IsFWSRankCode F (largeLengthCode x hmn hkn hn) ↔
      largeLengthA n m k < 2 ^ (largeLengthT n m k + 2) := by
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have _ : FiniteDimensional F E := FiniteDimensional.of_finrank_pos (by omega)
  have hh_lo := one_le_largeLengthParam n m k
  have hh_hi := largeLengthParam_le_deg hmn hn
  rw [isFWSRankCode_iff_ncard_eq, hm, min_eq_left hmn.le,
    ncard_rankWeightSpectrum_largeLengthCode F hmn hkn hn hm hx,
    ← largeLengthParam_eq_one_iff]; omega

/-- **Existence characterization of nondegenerate FWS `[n, k]` codes when `n > m`**: over a finite
field `E` with `[E : F] = m < n`, `k ≤ n`, and `n ≤ k * m`, a nondegenerate FWS `[n, k]` code
exists if and only if `largeLengthA n m k < 2 ^ (largeLengthT n m k + 2)`; moreover, when this
holds, `largeLengthCode x hmn hkn hn` is an explicit FWS witness for any primitive generator
`x`. -/
theorem exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow (F E : Type*) [Field F] [Field E]
    [Algebra F E] [Finite E] {n m k : ℕ} (hm : Module.finrank F E = m) (hmn : m < n)
    (hkn : k ≤ n) (hn : n ≤ k * m) :
    (∃ C : TauCeti.LinearCode E (Fin n),
      Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧ IsFWSRankCode F C) ↔
        largeLengthA n m k < 2 ^ (largeLengthT n m k + 2) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  constructor
  · rintro ⟨C, hk, hnd, hfws⟩
    have hnc : (rankWeightSpectrum F C).ncard = m := by
      have h := (isFWSRankCode_iff_ncard_eq F C).mp hfws; rwa [hm, min_eq_left hmn.le] at h
    have hub := ncard_rankWeightSpectrum_le_sub_largeLengthParam F hm hk hmn hnd
    have hh_lo := one_le_largeLengthParam n m k
    have hh_hi := largeLengthParam_le_deg hmn hn
    rw [← largeLengthParam_eq_one_iff]; omega
  · intro hlt
    obtain ⟨x, hx⟩ := exists_primitiveElement_of_finite F E
    exact ⟨largeLengthCode x hmn hkn hn, finrank_largeLengthCode x hmn hkn hn,
      isNondegenerateRankCode_largeLengthCode F hmn hkn hn hm hx,
      (isFWSRankCode_largeLengthCode_iff F hmn hkn hn hm hx).mpr hlt⟩

/-- **Integer-formula existence characterization of nondegenerate FWS `[n, k]` codes when `n > m`**
(without assuming `n ≤ k * m`): over a finite field extension `E / F` with `[E : F] = m < n` and
`k ≤ n`, setting $t = \lfloor (km - n) / m \rfloor \in \mathbb{Z}$ and
$a = n - (k - t - 2)m \in \mathbb{Z}$, a nondegenerate FWS `[n, k]` code exists if and only if
$a < 2^{t + 2}$ in $\mathbb{Q}$. When `n > k * m`, both sides are false. -/
theorem exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow_int (F E : Type*) [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k : ℕ} (hm : Module.finrank F E = m) (hmn : m < n)
    (hkn : k ≤ n) :
    (∃ C : TauCeti.LinearCode E (Fin n),
      Module.finrank E C = k ∧ IsNondegenerateRankCode F C ∧ IsFWSRankCode F C) ↔
        let t : ℤ := ⌊((k : ℚ) * (m : ℚ) - (n : ℚ)) / (m : ℚ)⌋
        let a : ℤ := (n : ℤ) - ((k : ℤ) - t - 2) * (m : ℤ)
        (a : ℚ) < (2 : ℚ) ^ (t + 2) := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have hm1 : 1 ≤ m := hm ▸ Module.finrank_pos
  have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
  have hdiv : ((k : ℚ) * (m : ℚ) - (n : ℚ)) / (m : ℚ) = (k : ℚ) - (n : ℚ) / (m : ℚ) := by
    rw [sub_div, mul_div_cancel_right₀ _ hm_pos.ne']
  dsimp only
  by_cases hn : n ≤ k * m
  · rw [exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow F E hm hmn hkn hn, hdiv,
      ← coe_largeLengthA_eq hmn hn, ← coe_largeLengthT_eq_floor_sub hm1 hn]
    have hpow : (2 : ℚ) ^ ((largeLengthT n m k : ℤ) + 2) =
        ((2 ^ (largeLengthT n m k + 2) : ℕ) : ℚ) := by
      have hexp : (largeLengthT n m k : ℤ) + 2 = ((largeLengthT n m k + 2 : ℕ) : ℤ) := by
        push_cast; rfl
      rw [hexp, zpow_natCast]; push_cast; rfl
    rw [hpow, Int.cast_natCast, Nat.cast_lt]
  · push Not at hn
    constructor
    · rintro ⟨C, hk, hnd, -⟩
      have hle := length_le_mul_finrank_of_isNondegenerateRankCode F hnd
      rw [hk, hm] at hle; omega
    · intro hlt
      set x : ℚ := ((k : ℚ) * (m : ℚ) - (n : ℚ)) / (m : ℚ)
      set t : ℤ := ⌊x⌋
      set a : ℤ := (n : ℤ) - ((k : ℤ) - t - 2) * (m : ℤ)
      have hx_neg : x < 0 := div_neg_of_neg_of_pos (by
        have hkm : ((k * m : ℕ) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hn
        rw [Nat.cast_mul] at hkm; linarith) hm_pos
      have ht_neg : t < 0 := Int.floor_lt.mpr (by rwa [Int.cast_zero])
      have hlt_x : ((k : ℚ) * (m : ℚ) - (n : ℚ)) / (m : ℚ) < (t : ℚ) + 1 :=
        Int.lt_floor_add_one x
      have hmul : (k : ℚ) * (m : ℚ) - (n : ℚ) < ((t : ℚ) + 1) * (m : ℚ) :=
        (div_lt_iff₀ hm_pos).mp hlt_x
      have ha_cast : (a : ℚ) = (n : ℚ) - ((k : ℚ) - (t : ℚ) - 2) * (m : ℚ) := by
        simp only [a, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      have hlin : (a : ℚ) - (m : ℚ) =
          ((t : ℚ) + 1) * (m : ℚ) - ((k : ℚ) * (m : ℚ) - (n : ℚ)) := by
        rw [ha_cast]; ring
      have ha_gt : (m : ℚ) < (a : ℚ) := by linarith
      have ha_int : (m : ℤ) < a := by exact_mod_cast ha_gt
      have ha_ge : (2 : ℚ) ≤ (a : ℚ) := by
        have h2 : (2 : ℤ) ≤ a := by omega
        exact_mod_cast h2
      have hpow_le : (2 : ℚ) ^ (t + 2) ≤ 2 := by
        have h1 : (2 : ℚ) ^ (t + 2) ≤ (2 : ℚ) ^ (1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        rwa [zpow_one] at h1
      linarith

/-- **Parameter-tuple existence characterization of nondegenerate FWS `[n, k]_{q^m/q}` codes when
`n > m`**: for a prime power `q` and parameters `1 ≤ m < n`, `k ≤ n`, there exists a nondegenerate
FWS `[n, k]_{q^m/q}` code if and only if $a < 2^{t + 2}$ in $\mathbb{Q}$, where
$t = \lfloor (km - n) / m \rfloor \in \mathbb{Z}$ and $a = n - (k - t - 2)m \in \mathbb{Z}$. -/
theorem exists_isNondegenerate_and_isFWSRankCode_params_iff {n m k q : ℕ} (hq : IsPrimePow q)
    (hm : 1 ≤ m) (hmn : m < n) (hkn : k ≤ n) :
    (∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E) (_ : Finite E)
        (C : TauCeti.LinearCode E (Fin n)),
      Nat.card F = q ∧ Module.finrank F E = m ∧ Module.finrank E C = k ∧
        IsNondegenerateRankCode F C ∧ IsFWSRankCode F C) ↔
      let t : ℤ := ⌊((k : ℚ) * (m : ℚ) - (n : ℚ)) / (m : ℚ)⌋
      let a : ℤ := (n : ℤ) - ((k : ℤ) - t - 2) * (m : ℤ)
      (a : ℚ) < (2 : ℚ) ^ (t + 2) := by
  constructor
  · rintro ⟨F, E, _, _, _, _, C, -, hmE, hkC, hnd, hfws⟩
    exact (exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow_int F E hmE hmn hkn).mp
      ⟨C, hkC, hnd, hfws⟩
  · intro hlt
    obtain ⟨F, E, _, _, _, _, hcard, hdeg⟩ := exists_finiteField_extension hq hm
    obtain ⟨C, hkC, hnd, hfws⟩ :=
      (exists_isNondegenerate_and_isFWSRankCode_iff_lt_two_pow_int F E hdeg hmn hkn).mpr hlt
    exact ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, C, hcard, hdeg, hkC,
      hnd, hfws⟩

/-- Concrete FWS example for `(n, m, k) = (10, 6, 4)` ($t = 2$, $a = 10 < 16$, $z = 0$,
$\mathbf{n} = (5, 3, 1, 1)$, $\mathrm{WS} = [1, 6]$). -/
theorem largeLengthFWSExample_10_6_4 (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hm : Module.finrank F E = 6) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    largeLengthT 10 6 4 = 2 ∧ largeLengthA 10 6 4 = 10 ∧ largeLengthShift 10 6 4 = 0 ∧
      largeLengthTuple 10 6 4 = ![5, 3, 1, 1] ∧
      rankWeightSpectrum F (largeLengthCode x (by decide : 6 < 10) (by decide : 4 ≤ 10)
        (by decide : 10 ≤ 4 * 6)) = Set.Icc 1 6 ∧
      IsFWSRankCode F (largeLengthCode x (by decide : 6 < 10) (by decide : 4 ≤ 10)
        (by decide : 10 ≤ 4 * 6)) := by
  have ht : largeLengthT 10 6 4 = 2 := by rw [largeLengthT_def]
  have ha : largeLengthA 10 6 4 = 10 := by rw [largeLengthA_def, ht]
  have hh : largeLengthParam 10 6 4 = 1 := by rw [largeLengthParam_def, ha, ht]; decide
  have hz : largeLengthShift 10 6 4 = 0 :=
    (largeLengthShift_eq_zero_iff (by omega)).mpr (by rw [ht, ha]; decide)
  refine ⟨ht, ha, hz, (by
    ext i; rw [largeLengthTuple_of_ge (by omega) i, ht, ha, hz]
    fin_cases i <;> simp [psiPartition_apply]),
    by rw [rankWeightSpectrum_largeLengthCode F _ _ _ hm hx, hh],
    (isFWSRankCode_largeLengthCode_iff F _ _ _ hm hx).mpr (by rw [ha, ht]; decide)⟩

/-- Concrete FWS example for `(n, m, k) = (7, 3, 6)` ($t = 3$, $a = 4 < 5$,
$\mathbf{n} = (2, 1, 1, 1, 1, 1)$, $\mathrm{WS} = [1, 3]$). -/
theorem largeLengthFWSExample_7_3_6 (F : Type*) {E : Type*} [Field F] [Field E] [Algebra F E]
    {x : E} (hm : Module.finrank F E = 3) (hx : IntermediateField.adjoin F ({x} : Set E) = ⊤) :
    largeLengthT 7 3 6 = 3 ∧ largeLengthA 7 3 6 = 4 ∧
      largeLengthTuple 7 3 6 = ![2, 1, 1, 1, 1, 1] ∧
      rankWeightSpectrum F (largeLengthCode x (by decide : 3 < 7) (by decide : 6 ≤ 7)
        (by decide : 7 ≤ 6 * 3)) = Set.Icc 1 3 ∧
      IsFWSRankCode F (largeLengthCode x (by decide : 3 < 7) (by decide : 6 ≤ 7)
        (by decide : 7 ≤ 6 * 3)) := by
  have ht : largeLengthT 7 3 6 = 3 := by rw [largeLengthT_def]
  have ha : largeLengthA 7 3 6 = 4 := by rw [largeLengthA_def, ht]
  have hh : largeLengthParam 7 3 6 = 1 := by rw [largeLengthParam_def, ha, ht]; decide
  refine ⟨ht, ha, by ext i; rw [largeLengthTuple_of_lt (by omega) i]; fin_cases i <;> decide,
    by rw [rankWeightSpectrum_largeLengthCode F _ _ _ hm hx, hh],
    (isFWSRankCode_largeLengthCode_iff F _ _ _ hm hx).mpr (by rw [ha, ht]; decide)⟩

/-- **Minimum rank distance bound for $L_{\mathrm{rk}}$-optimal codes (`n > m`)**: for any
nondegenerate $L_{\mathrm{rk}}$-optimal `[n, k]` code `C` over `E / F` (`[Finite E]`,
`[E : F] = m < n`, `n ≤ k * m`), `minRankDist F C ≤ largeLengthParam n m k`. -/
theorem minRankDist_le_largeLengthParam_of_isLRkOptimal (F : Type*) {E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {n m k : ℕ} {C : TauCeti.LinearCode E (Fin n)}
    (hm : Module.finrank F E = m) (hk : Module.finrank E C = k) (hmn : m < n) (hn : n ≤ k * m)
    (hopt : IsLRkOptimal F C) :
    minRankDist F C ≤ largeLengthParam n m k := by
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  rw [isLRkOptimal_def] at hopt; obtain ⟨hnd, hopt_eq⟩ := hopt
  obtain ⟨hm1, _⟩ := one_le_and_two_le_of_lt_of_le_mul hmn hn
  have hkn : k ≤ n := hk ▸ (Submodule.finrank_le C).trans (Module.finrank_fin_fun E).le
  have hne_bot : C ≠ ⊥ := ne_bot_of_isNondegenerateRankCode F (by omega) hnd
  have hd_le_m : minRankDist F C ≤ m := by
    have hmem := rankWeightSpectrum_subset_Icc F C (minRankDist_mem_rankWeightSpectrum F hne_bot)
    rw [hm, min_eq_left hmn.le] at hmem; exact hmem.2
  have hh_le_m := largeLengthParam_le_deg hmn hn
  have hnc_le := ncard_rankWeightSpectrum_le_sub_minRankDist F hne_bot
  rw [hm, min_eq_left hmn.le] at hnc_le
  rw [hk, maxCodeWeightSpectrumSize_eq_of_finrank_lt F E (hm ▸ hmn) hkn (hm ▸ hn), hm] at hopt_eq
  omega

end Papers.arxiv_2512_13162
