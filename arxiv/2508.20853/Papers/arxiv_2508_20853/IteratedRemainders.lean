module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omkar Baraskar, Ingrid Vukusic, "Bounds for
   sets of remainders", arXiv:2508.20853 (v1), https://arxiv.org/abs/2508.20853v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2508_20853.PierceDefs
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Iterated Remainder Bounds and Pierce Chains (`arXiv:2508.20853`)

Formalization of Sections 5 and 6 and Theorem 3 of Omkar Baraskar and Ingrid Vukusic,
*Bounds for sets of remainders* (`arXiv:2508.20853v1`,
`main.tex`), under standard Lean axioms.

## Main declarations

- **Pierce chain correspondence and maximum length characterization**:
  - `Papers.arxiv_2508_20853.mem_iteratedRemainderSet_iff_exists_pierceChain`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_pierceChain_counterexample_two`:
    equivalence $r \in S_j(n) \iff \exists a \in [\lfloor n/2 \rfloor + 1, n],\, a_{j+1} = r$
    for $j \ge 1, n \ge 3$, together with the $(n, j, r) = (2, 1, 0)$ counterexample.
  - `Papers.arxiv_2508_20853.maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_eq_singleton_zero_iff_card`,
    `Papers.arxiv_2508_20853.maxPierceLength_thirty_five_iterated_counterexample`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_one`,
    `Papers.arxiv_2508_20853.maxPierceLength_one`,
    `Papers.arxiv_2508_20853.maxPierceLength_two`,
    `Papers.arxiv_2508_20853.iteratedRemainderSet_one_two`:
    characterization of $P(n) = t$ via $S_{t-1}(n) = \{0\}$ for $n \ge 3, t \ge 1$, cardinality
    equivalences, the $n = 35$ counterexample, and the $n = 1, 2$ boundary cases.
- **Upper and lower bounds for iterated remainder counts**:
  - `Papers.arxiv_2508_20853.iteratedRemainderCount_sub_one_le_sup`,
    `Papers.arxiv_2508_20853.sup_iteratedRemainderSet_mul_le`,
    `Papers.arxiv_2508_20853.sup_iteratedRemainderSet_le_div`,
    `Papers.arxiv_2508_20853.iteratedRemainderCount_sub_one_le_max'`,
    `Papers.arxiv_2508_20853.max'_iteratedRemainderSet_le_div`,
    `Papers.arxiv_2508_20853.limsup_iteratedRemainderCount_div_le`:
    upper bounds $s_j(n) - 1 \le \max S_j(n) \le n / (j + 2)$ and
    $\limsup_{n \to \infty} s_j(n) / n \le 1 / (j + 2)$.
  - `Papers.arxiv_2508_20853.exists_modEq_subset_iteratedRemainderSet`,
    `Papers.arxiv_2508_20853.zero_notMem_iteratedRemainderSet_zero`,
    `Papers.arxiv_2508_20853.one_div_factorial_le_liminf_iteratedRemainderCount_div`:
    residue-class lower bound inside $S_j(n)$ for $n \ge (j + 2)^2$ and
    $1 / (j + 2)! \le \liminf_{n \to \infty} s_j(n) / n$.
  - `Papers.arxiv_2508_20853.iteratedRemainderCount_liminf_le_limsup`:
    asymptotic interval $1 / (j + 2)! \le \liminf s_j(n)/n \le \limsup s_j(n)/n \le 1 / (j + 2)$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.20853v1`):
- Section 2 (`lines 243–251`, Theorem 3):
  `iteratedRemainderCount_liminf_le_limsup`.
- Section 5 (`lines 823–882`, Lemma 10 and
  the unnumbered lemma):
  `mem_iteratedRemainderSet_iff_exists_pierceChain`,
  `iteratedRemainderSet_pierceChain_counterexample_two`,
  `maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero`,
  `iteratedRemainderSet_eq_singleton_zero_iff_card`,
  `maxPierceLength_thirty_five_iterated_counterexample`,
  `iteratedRemainderSet_one`, `maxPierceLength_one`, `maxPierceLength_two`,
  `iteratedRemainderSet_one_two`.
- Section 6 (`lines 887–984`, Lemmas 12–13 and proof of Theorem 3):
  `iteratedRemainderCount_sub_one_le_sup`, `sup_iteratedRemainderSet_mul_le`,
  `sup_iteratedRemainderSet_le_div`, `iteratedRemainderCount_sub_one_le_max'`,
  `max'_iteratedRemainderSet_le_div`, `limsup_iteratedRemainderCount_div_le`,
  `exists_modEq_subset_iteratedRemainderSet`, `zero_notMem_iteratedRemainderSet_zero`,
  `one_div_factorial_le_liminf_iteratedRemainderCount_div`,
  `iteratedRemainderCount_liminf_le_limsup`.

## Formalization Notes

In `main.tex` (`arXiv:2508.20853v1`):
1. **Section 5, Lemma 10 (`\label{lem:S-chains}`, line 857)**: States for all $j \ge 1, n \ge 1$
   that $r \in S_j(n)$ iff there exists $\lfloor n/2 \rfloor + 1 \le a \le n$ with $a_{j+1} = r$.
   For $(n, j, r) = (2, 1, 0)$, we have $0 \in S_1(2)$ (from $2 \bmod 1 = 0$), whereas the sole
   $a \in [\lfloor 2/2 \rfloor + 1, 2] = \{2\}$ has $a_1 = 0$ and therefore no $a_2$
   (`iteratedRemainderSet_pierceChain_counterexample_two`). The equivalence holds for all
   $j \ge 1$ and $n \ge 3$ (`mem_iteratedRemainderSet_iff_exists_pierceChain`), and trivially
   for $n = 1$ where both sides are false.
2. **Section 5, unnumbered lemma (lines 865–872)**: States equivalence of (1) $P(n) = t$,
   (2) $S_{t+1}(n) = \{0\}$, and (3) $|S_{t+1}(n)| = 1$ with $|S_{t+1+j}(n)| = 0$ for all
   $j \ge 1$. Because $a_{j+1} \in S_j(n)$ shifts the chain index by $1$, $P(n) = t$ instead
   corresponds to $S_{t-1}(n) = \{0\}$ for $n \ge 3, t \ge 1$
   (`maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero`). At $n = 35$, where
   $P(35) = 7$, we have $S_8(35) = \emptyset \neq \{0\}$ while $S_6(35) = \{0\}$
   (`maxPierceLength_thirty_five_iterated_counterexample`). At the small boundaries, $P(1) = 1$
   with $S_k(1) = \emptyset$ for all $k$, and $P(2) = 1$ with $S_1(2) = \{0\}$.
3. **Section 6, Lemma 13 (`\label{lem:iter_lb}`, lines 936–951)**: Equation (12) writes
   $j \le r \le (n - j - 1)/(j + 2)$ and line 951 asserts
   $S_0(n) = \{0, 1, \dots, \lfloor n/2 \rfloor\}$, whereas by definition
   $S_0(n) = \{1, \dots, \lfloor n/2 \rfloor\}$ excludes $0$
   (`zero_notMem_iteratedRemainderSet_zero`). Replacing $j \le r$ with $\max(1, j) \le r$ makes
   the congruence inclusion hold for all $j \ge 0$ and $n \ge (j + 2)^2$
   (`exists_modEq_subset_iteratedRemainderSet`) and yields the $\liminf$ lower bound for all
   $j \ge 0$ (`one_div_factorial_le_liminf_iteratedRemainderCount_div`).
-/

public section

namespace Papers.arxiv_2508_20853

/-! ### Pierce remainder chains and iterated remainder sets -/

private lemma mem_iteratedRemainderSet_iff_exists_pierceChain_zero (j n r : ℕ) :
    r ∈ iteratedRemainderSet j n ↔
      ∃ k ∈ iteratedRemainderSet 0 n, pierceChain n k j = some r := by
  induction j generalizing r with
  | zero =>
    constructor
    · intro hr
      exact ⟨r, hr, by rw [pierceChain_zero]⟩
    · rintro ⟨k, hk, hchain⟩
      rw [pierceChain_zero, Option.some.injEq] at hchain
      exact hchain ▸ hk
  | succ j ih =>
    rw [mem_iteratedRemainderSet_succ_iff]
    constructor
    · rintro ⟨m, hm, hm0, rfl⟩
      obtain ⟨k, hk0, hchain⟩ := (ih m).mp hm
      refine ⟨k, hk0, ?_⟩
      rw [pierceChain_succ, hchain]
      simp [hm0]
    · rintro ⟨k, hk0, hchain⟩
      rw [pierceChain_succ] at hchain
      cases hprev : pierceChain n k j with
      | none => rw [hprev] at hchain; simp at hchain
      | some m =>
        rw [hprev] at hchain
        by_cases hm0 : m = 0
        · simp [hm0] at hchain
        · simp only [hm0, ↓reduceIte, Option.some.injEq] at hchain
          exact ⟨m, (ih m).mpr ⟨k, hk0, hprev⟩, hm0, hchain⟩

/-- For `1 ≤ j` and `3 ≤ n`, an integer `r` belongs to `iteratedRemainderSet j n` if and only
if some starting value `a` in `Finset.Icc (n / 2 + 1) n` has `pierceChain n a (j + 1) = some r`.
-/
theorem mem_iteratedRemainderSet_iff_exists_pierceChain {j n r : ℕ} (hj : 1 ≤ j) (hn : 3 ≤ n) :
    r ∈ iteratedRemainderSet j n ↔
      ∃ a ∈ Finset.Icc (n / 2 + 1) n, pierceChain n a (j + 1) = some r := by
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [mem_iteratedRemainderSet_iff_exists_pierceChain_zero]
  constructor
  · rintro ⟨k, hk0, hchain⟩
    obtain ⟨hk1, hk2⟩ := mem_iteratedRemainderSet_zero_iff.mp hk0
    by_cases hlt : k < (n + 1) / 2
    · refine ⟨n - k, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n k⟩, ?_⟩
      have hne : n - k ≠ 0 := by omega
      have hmod : n % (n - k) = k := by
        rw [Nat.mod_eq_sub_mod (Nat.sub_le n k), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [pierceChain_ne_zero_start_succ hne, hmod]
      exact hchain
    · have hhalf : k = n / 2 ∧ n % 2 = 0 := by omega
      have hk_ne : k ≠ 0 := by omega
      have hmodk : n % k = 0 := Nat.mod_eq_zero_of_dvd ⟨2, by omega⟩
      have hchain0 : pierceChain n 0 j' = some r := by
        rwa [pierceChain_ne_zero_start_succ hk_ne, hmodk] at hchain
      refine ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n 1⟩, ?_⟩
      have ha_ne : n - 1 ≠ 0 := by omega
      have hmod1 : n % (n - 1) = 1 := by
        rw [Nat.mod_eq_sub_mod (Nat.sub_le n 1), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [pierceChain_ne_zero_start_succ ha_ne, hmod1,
        pierceChain_ne_zero_start_succ (by decide), Nat.mod_one]
      exact hchain0
  · rintro ⟨a, ha, hchain⟩
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have ha_ne : a ≠ 0 := by omega
    rw [pierceChain_ne_zero_start_succ ha_ne] at hchain
    by_cases hmod0 : n % a = 0
    · rw [hmod0, pierceChain_zero_start_succ] at hchain
      simp at hchain
    · have hmod : n % a = n - a := by
        rw [Nat.mod_eq_sub_mod ha2, Nat.mod_eq_of_lt (by omega)]
      refine ⟨n % a, mem_iteratedRemainderSet_zero_iff.mpr ⟨?_, ?_⟩, hchain⟩
      · exact Nat.one_le_iff_ne_zero.mpr hmod0
      · rw [hmod]
        omega

/-- Counterexample showing that the Pierce chain characterization fails at `n = 2`, `j = 1`,
`r = 0`: `0 ∈ iteratedRemainderSet 1 2`, yet no `a ∈ Finset.Icc (2 / 2 + 1) 2` has
`pierceChain 2 a 2 = some 0`. -/
theorem iteratedRemainderSet_pierceChain_counterexample_two :
    0 ∈ iteratedRemainderSet 1 2 ∧
      ∀ a ∈ Finset.Icc (2 / 2 + 1) 2, pierceChain 2 a 2 ≠ some 0 := by
  constructor
  · rw [mem_iteratedRemainderSet_succ_iff]
    exact ⟨1, mem_iteratedRemainderSet_zero_iff.mpr ⟨le_rfl, by norm_num⟩, by norm_num,
      by norm_num⟩
  · intro a ha
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    have ha_eq : a = 2 := by omega
    subst ha_eq
    rw [pierceChain_ne_zero_start_succ (by norm_num), Nat.mod_self,
      pierceChain_zero_start_succ]
    simp

private lemma pierceLength_sub_eq_succ {n a : ℕ} (ha : 1 ≤ a) (hlt : a < (n + 1) / 2) :
    n / 2 + 1 ≤ n - a ∧ n - a ≤ n ∧ pierceLength n (n - a) = 1 + pierceLength n a := by
  have hne : n - a ≠ 0 := by omega
  have hle : n - a ≤ n := Nat.sub_le n a
  have hmod : n % (n - a) = a := by
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨by omega, hle, ?_⟩
  rw [pierceLength_of_ne_zero hne, hmod]

private lemma pierceLength_sub_one_eq_two {n : ℕ} (hn : 3 ≤ n) :
    pierceLength n (n - 1) = 2 := by
  have hne : n - 1 ≠ 0 := by omega
  have hmod : n % (n - 1) = 1 := by
    rw [Nat.mod_eq_sub_mod (Nat.sub_le n 1), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [pierceLength_of_ne_zero hne, hmod, pierceLength_of_ne_zero (by decide), Nat.mod_one,
    pierceLength_zero_right]

private lemma maxPierceLength_eq_iff_Icc_half {n t : ℕ} (hn : 3 ≤ n) :
    maxPierceLength n = t ↔
      (∀ a ∈ Finset.Icc (n / 2 + 1) n, pierceLength n a ≤ t) ∧
        ∃ a ∈ Finset.Icc (n / 2 + 1) n, pierceLength n a = t := by
  rw [maxPierceLength_eq_iff (by omega)]
  constructor
  · rintro ⟨hle, a, ha1, han, haeq⟩
    have h2 : 2 ≤ t := by
      have := hle (n - 1) (by omega) (Nat.sub_le n 1)
      rwa [pierceLength_sub_one_eq_two hn] at this
    refine ⟨fun b hb ↦ hle b (by have := (Finset.mem_Icc.mp hb).1; omega)
      (Finset.mem_Icc.mp hb).2, ?_⟩
    by_cases ha_hi : n / 2 + 1 ≤ a
    · exact ⟨a, Finset.mem_Icc.mpr ⟨ha_hi, han⟩, haeq⟩
    · have ha_lo : a ≤ n / 2 := by omega
      by_cases hlt : a < (n + 1) / 2
      · obtain ⟨hb1, hb2, hplen⟩ := pierceLength_sub_eq_succ ha1 hlt
        have hbad := hle (n - a) (by omega) hb2
        omega
      · have hhalf : a = n / 2 ∧ n % 2 = 0 := by omega
        have ha_ne : a ≠ 0 := by omega
        have hmod : n % a = 0 := Nat.mod_eq_zero_of_dvd ⟨2, by omega⟩
        have hpl1 : pierceLength n a = 1 := by
          rw [pierceLength_of_ne_zero ha_ne, hmod, pierceLength_zero_right]
        omega
  · rintro ⟨hle, a, ha, haeq⟩
    obtain ⟨ha1, han⟩ := Finset.mem_Icc.mp ha
    have h2 : 2 ≤ t := by
      have hmem : n - 1 ∈ Finset.Icc (n / 2 + 1) n := Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n 1⟩
      have := hle (n - 1) hmem
      rwa [pierceLength_sub_one_eq_two hn] at this
    refine ⟨fun b hb1 hbn ↦ ?_, a, by omega, han, haeq⟩
    by_cases hb_hi : n / 2 + 1 ≤ b
    · exact hle b (Finset.mem_Icc.mpr ⟨hb_hi, hbn⟩)
    · by_cases hlt : b < (n + 1) / 2
      · obtain ⟨hc1, hc2, hplen⟩ := pierceLength_sub_eq_succ hb1 hlt
        have := hle (n - b) (Finset.mem_Icc.mpr ⟨hc1, hc2⟩)
        omega
      · have hhalf : b = n / 2 ∧ n % 2 = 0 := by omega
        have hb_ne : b ≠ 0 := by omega
        have hmod : n % b = 0 := Nat.mod_eq_zero_of_dvd ⟨2, by omega⟩
        rw [pierceLength_of_ne_zero hb_ne, hmod, pierceLength_zero_right]
        omega

/-- For `3 ≤ n` and `1 ≤ t`, `maxPierceLength n = t` if and only if
`iteratedRemainderSet (t - 1) n = {0}`. -/
theorem maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero {n t : ℕ} (hn : 3 ≤ n)
    (ht : 1 ≤ t) :
    maxPierceLength n = t ↔ iteratedRemainderSet (t - 1) n = {0} := by
  by_cases ht1 : t = 1
  · subst ht1
    simp only [Nat.sub_self]
    constructor
    · intro hmax
      have h2 : 2 ≤ maxPierceLength n := by
        have hle := pierceLength_le_maxPierceLength (n := n) (a := n - 1) (by omega)
          (Nat.sub_le n 1)
        rwa [pierceLength_sub_one_eq_two hn] at hle
      omega
    · intro heq
      have h0 : 0 ∈ iteratedRemainderSet 0 n := by rw [heq]; simp
      rw [mem_iteratedRemainderSet_zero_iff] at h0
      omega
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    have hk1 : 1 ≤ k := by omega
    rw [Nat.add_sub_cancel, maxPierceLength_eq_iff_Icc_half hn]
    constructor
    · rintro ⟨hle, a, ha, haeq⟩
      ext r
      rw [mem_iteratedRemainderSet_iff_exists_pierceChain hk1 hn, Finset.mem_singleton]
      constructor
      · rintro ⟨b, hb, hchain⟩
        by_contra hr0
        have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
        have hlt := lt_pierceLength_of_pierceChain_eq_some_pos hr_pos hchain
        have hle_b := hle b hb
        omega
      · rintro rfl
        refine ⟨a, ha, ?_⟩
        rw [← haeq]
        have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
        exact pierceChain_pierceLength ha1
    · intro heq
      have h0 : 0 ∈ iteratedRemainderSet k n := by rw [heq]; simp
      rw [mem_iteratedRemainderSet_iff_exists_pierceChain hk1 hn] at h0
      obtain ⟨a, ha, hchain0⟩ := h0
      have ha1 : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
      have haeq : pierceLength n a = k + 1 := ((pierceChain_eq_some_zero_iff ha1).mp hchain0).symm
      refine ⟨fun b hb ↦ ?_, a, ha, haeq⟩
      by_contra hnot
      have hlt : k + 1 < pierceLength n b := Nat.lt_of_not_le hnot
      obtain ⟨r, hr_pos, hchain_r⟩ := exists_pos_pierceChain_of_lt_pierceLength hlt
      have hr_mem : r ∈ iteratedRemainderSet k n :=
        (mem_iteratedRemainderSet_iff_exists_pierceChain hk1 hn).mpr ⟨b, hb, hchain_r⟩
      rw [heq, Finset.mem_singleton] at hr_mem
      omega

private lemma iteratedRemainderSet_add_of_empty {k n : ℕ}
    (h : iteratedRemainderSet k n = ∅) (m : ℕ) :
    iteratedRemainderSet (k + m) n = ∅ := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [← Nat.add_assoc, iteratedRemainderSet_eq_empty_iff]
    exact Or.inl ih

/-- `iteratedRemainderSet k n = {0}` if and only if `iteratedRemainderCount k n = 1` and
`iteratedRemainderCount (k + j) n = 0` for all `j ≥ 1`. -/
theorem iteratedRemainderSet_eq_singleton_zero_iff_card {n k : ℕ} :
    iteratedRemainderSet k n = {0} ↔
      iteratedRemainderCount k n = 1 ∧
        ∀ j : ℕ, 1 ≤ j → iteratedRemainderCount (k + j) n = 0 := by
  constructor
  · intro heq
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [iteratedRemainderCount_def, heq, Finset.card_singleton]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      have hemp1 : iteratedRemainderSet (k + 1) n = ∅ :=
        iteratedRemainderSet_eq_empty_iff.mpr (Or.inr heq)
      have heq_add : iteratedRemainderSet (k + (m + 1)) n = ∅ := by
        have := iteratedRemainderSet_add_of_empty hemp1 m
        rwa [Nat.add_assoc, Nat.add_comm 1 m] at this
      exact iteratedRemainderCount_eq_zero_iff.mpr heq_add
  · rintro ⟨hcard, hzero⟩
    have hemp1 : iteratedRemainderSet (k + 1) n = ∅ :=
      iteratedRemainderCount_eq_zero_iff.mp (hzero 1 le_rfl)
    rcases iteratedRemainderSet_eq_empty_iff.mp hemp1 with hemp | h0
    · rw [iteratedRemainderCount_def, hemp, Finset.card_empty] at hcard
      omega
    · exact h0

/-- Counterexample showing that at `n = 35` (`maxPierceLength 35 = 7`), the `(t + 1)`-th
iterated remainder set `iteratedRemainderSet 8 35` is not `{0}` while
`iteratedRemainderSet (7 - 1) 35 = {0}`. -/
theorem maxPierceLength_thirty_five_iterated_counterexample :
    maxPierceLength 35 = 7 ∧
      iteratedRemainderSet (7 + 1) 35 ≠ {0} ∧
      iteratedRemainderSet (7 - 1) 35 = {0} := by
  have h6 : iteratedRemainderSet (7 - 1) 35 = {0} :=
    (maxPierceLength_eq_iff_iteratedRemainderSet_eq_singleton_zero
      (by norm_num) (by norm_num)).mp maxPierceLength_thirty_five
  have h8_count : iteratedRemainderCount (6 + 2) 35 = 0 :=
    (iteratedRemainderSet_eq_singleton_zero_iff_card.mp h6).2 2 (by norm_num)
  have h8_empty : iteratedRemainderSet (7 + 1) 35 = ∅ :=
    iteratedRemainderCount_eq_zero_iff.mp h8_count
  refine ⟨maxPierceLength_thirty_five, ?_, h6⟩
  rw [h8_empty]
  simp

/-- Boundary case `n = 1`: every iterated remainder set `iteratedRemainderSet k 1` is empty. -/
theorem iteratedRemainderSet_one (k : ℕ) : iteratedRemainderSet k 1 = ∅ := by
  induction k with
  | zero =>
    ext r
    simp only [mem_iteratedRemainderSet_zero_iff, Finset.notMem_empty, iff_false]
    omega
  | succ k ih =>
    exact iteratedRemainderSet_eq_empty_iff.mpr (Or.inl ih)

/-- Boundary case `n = 1`: `maxPierceLength 1 = 1`. -/
theorem maxPierceLength_one : maxPierceLength 1 = 1 := by
  rw [maxPierceLength_def]
  have h1 : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [h1, Finset.sup_singleton, pierceLength_of_ne_zero (by decide), Nat.mod_self,
    pierceLength_zero_right]

/-- Boundary case `n = 2`: `maxPierceLength 2 = 1`. -/
theorem maxPierceLength_two : maxPierceLength 2 = 1 := by
  rw [maxPierceLength_eq_iff (by norm_num)]
  refine ⟨fun a ha1 ha2 ↦ ?_, 1, le_rfl, by norm_num, ?_⟩
  · have ha_cases : a = 1 ∨ a = 2 := by omega
    rcases ha_cases with rfl | rfl
    · rw [pierceLength_of_ne_zero (by decide), Nat.mod_one, pierceLength_zero_right]
    · rw [pierceLength_of_ne_zero (by decide), Nat.mod_self, pierceLength_zero_right]
  · rw [pierceLength_of_ne_zero (by decide), Nat.mod_one, pierceLength_zero_right]

/-- Boundary case `n = 2`: `iteratedRemainderSet 1 2 = {0}`. -/
theorem iteratedRemainderSet_one_two : iteratedRemainderSet 1 2 = {0} := by
  ext r
  rw [mem_iteratedRemainderSet_succ_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨k, hk, _, rfl⟩
    obtain ⟨hk1, hk2⟩ := mem_iteratedRemainderSet_zero_iff.mp hk
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exact Nat.mod_one 2
  · rintro rfl
    exact ⟨1, mem_iteratedRemainderSet_zero_iff.mpr ⟨le_rfl, by norm_num⟩, by decide,
      Nat.mod_one 2⟩

/-! ### Upper bounds for iterated remainder sets -/

/-- The count `iteratedRemainderCount j n` minus one is bounded above by the supremum
`(iteratedRemainderSet j n).sup id`. -/
theorem iteratedRemainderCount_sub_one_le_sup (j n : ℕ) :
    (iteratedRemainderCount j n : ℤ) - 1 ≤ (((iteratedRemainderSet j n).sup id : ℕ) : ℤ) := by
  have hsub : iteratedRemainderSet j n ⊆ Finset.Icc 0 ((iteratedRemainderSet j n).sup id) := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le r, Finset.le_sup (f := id) hr⟩
  have hcard : iteratedRemainderCount j n ≤ (iteratedRemainderSet j n).sup id + 1 := by
    calc
      iteratedRemainderCount j n = (iteratedRemainderSet j n).card := iteratedRemainderCount_def j n
      _ ≤ (Finset.Icc 0 ((iteratedRemainderSet j n).sup id)).card := Finset.card_le_card hsub
      _ = (iteratedRemainderSet j n).sup id + 1 := by simp
  omega

private lemma mul_le_of_mem_iteratedRemainderSet (j n r : ℕ)
    (hr : r ∈ iteratedRemainderSet j n) : (j + 2) * r ≤ n := by
  induction j generalizing r with
  | zero =>
    obtain ⟨_, hr2⟩ := mem_iteratedRemainderSet_zero_iff.mp hr
    omega
  | succ j ih =>
    obtain ⟨k, hk, hk0, rfl⟩ := mem_iteratedRemainderSet_succ_iff.mp hr
    have hk_bound : (j + 2) * k ≤ n := ih k hk
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hrem : n % k < k := Nat.mod_lt n hk_pos
    have hdivmod : k * (n / k) + n % k = n := Nat.div_add_mod n k
    have hq : j + 2 ≤ n / k := by
      by_contra hq_lt
      have hq1 : n / k + 1 ≤ j + 2 := Nat.lt_of_not_ge hq_lt
      have hmul : k * (n / k + 1) ≤ k * (j + 2) := Nat.mul_le_mul_left k hq1
      nlinarith
    have hmul1 : (j + 2) * (n % k + 1) ≤ (j + 2) * k := Nat.mul_le_mul_left (j + 2) hrem
    have hmul2 : (j + 2) * k ≤ (n / k) * k := Nat.mul_le_mul_right k hq
    nlinarith

/-- Every `j` and `n` satisfy `(j + 2) * (iteratedRemainderSet j n).sup id ≤ n`. -/
theorem sup_iteratedRemainderSet_mul_le (j n : ℕ) :
    (j + 2) * (iteratedRemainderSet j n).sup id ≤ n := by
  by_cases hne : (iteratedRemainderSet j n).Nonempty
  · obtain ⟨r, hr, hsup⟩ := Finset.exists_mem_eq_sup (iteratedRemainderSet j n) hne id
    rw [show (iteratedRemainderSet j n).sup id = r from hsup]
    exact mul_le_of_mem_iteratedRemainderSet j n r hr
  · have hemp : iteratedRemainderSet j n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    simp [hemp]

/-- Every `j` and `n` satisfy `((iteratedRemainderSet j n).sup id : ℝ) ≤ n / (j + 2)`. -/
theorem sup_iteratedRemainderSet_le_div (j n : ℕ) :
    (((iteratedRemainderSet j n).sup id : ℕ) : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 2) := by
  have hmul : ((j : ℝ) + 2) * (((iteratedRemainderSet j n).sup id : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast sup_iteratedRemainderSet_mul_le j n
  have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
  exact (le_div_iff₀ hpos).mpr (by linarith)

private lemma max'_eq_sup_id_of_nonempty {s : Finset ℕ} (hne : s.Nonempty) :
    s.max' hne = s.sup id :=
  le_antisymm (Finset.le_sup (f := id) (Finset.max'_mem s hne))
    (Finset.sup_le fun r hr ↦ Finset.le_max' s r hr)

/-- When `iteratedRemainderSet j n` is nonempty, `iteratedRemainderCount j n - 1` is at most
`(iteratedRemainderSet j n).max' hne`. -/
theorem iteratedRemainderCount_sub_one_le_max' {j n : ℕ}
    (hne : (iteratedRemainderSet j n).Nonempty) :
    (iteratedRemainderCount j n : ℝ) - 1 ≤ ((iteratedRemainderSet j n).max' hne : ℝ) := by
  rw [max'_eq_sup_id_of_nonempty hne]
  exact_mod_cast iteratedRemainderCount_sub_one_le_sup j n

/-- When `iteratedRemainderSet j n` is nonempty, its maximum element is at most `n / (j + 2)`. -/
theorem max'_iteratedRemainderSet_le_div {j n : ℕ}
    (hne : (iteratedRemainderSet j n).Nonempty) :
    ((iteratedRemainderSet j n).max' hne : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 2) := by
  rw [max'_eq_sup_id_of_nonempty hne]
  exact sup_iteratedRemainderSet_le_div j n

private lemma iteratedRemainderCount_div_nonneg (j n : ℕ) :
    0 ≤ (iteratedRemainderCount j n : ℝ) / (n : ℝ) := by
  positivity

private lemma iteratedRemainderCount_div_le_one (j n : ℕ) :
    (iteratedRemainderCount j n : ℝ) / (n : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : (iteratedRemainderCount j n : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast iteratedRemainderCount_le j n
    exact div_le_one_of_le₀ hle (Nat.cast_nonneg n)

/-- Asymptotic upper bound `limsup_{n → ∞} s_j(n) / n ≤ 1 / (j + 2)`. -/
theorem limsup_iteratedRemainderCount_div_le (j : ℕ) :
    Filter.limsup (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ≤
      1 / ((j : ℝ) + 2) := by
  let f : ℕ → ℝ := fun n ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)
  let g : ℕ → ℝ := fun n ↦ 1 / ((j : ℝ) + 2) + 1 / (n : ℝ)
  have hle : ∀ᶠ n : ℕ in Filter.atTop, f n ≤ g n := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : (iteratedRemainderCount j n : ℝ) - 1 ≤
        (((iteratedRemainderSet j n).sup id : ℕ) : ℝ) := by
      exact_mod_cast iteratedRemainderCount_sub_one_le_sup j n
    have h2 : (((iteratedRemainderSet j n).sup id : ℕ) : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 2) :=
      sup_iteratedRemainderSet_le_div j n
    have h3 : (iteratedRemainderCount j n : ℝ) ≤ (n : ℝ) / ((j : ℝ) + 2) + 1 := by linarith
    calc
      f n = (iteratedRemainderCount j n : ℝ) / (n : ℝ) := rfl
      _ ≤ ((n : ℝ) / ((j : ℝ) + 2) + 1) / (n : ℝ) := div_le_div_of_nonneg_right h3 hn_pos.le
      _ = 1 / ((j : ℝ) + 2) + 1 / (n : ℝ) := by
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp
  have hg_lim : Filter.Tendsto g Filter.atTop (nhds (1 / ((j : ℝ) + 2))) := by
    simpa [g] using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  have hf_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ iteratedRemainderCount_div_nonneg j n⟩
  have hf_cobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop f := hf_ge.isCobounded_flip
  have hg_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop g := hg_lim.isBoundedUnder_le
  calc
    Filter.limsup f Filter.atTop ≤ Filter.limsup g Filter.atTop :=
      Filter.limsup_le_limsup hle hf_cobdd hg_bdd
    _ = 1 / ((j : ℝ) + 2) := hg_lim.limsup_eq

/-! ### Lower bounds for iterated remainder sets and Theorem 3 -/

/-- Zero never belongs to `iteratedRemainderSet 0 n`. -/
theorem zero_notMem_iteratedRemainderSet_zero (n : ℕ) : 0 ∉ iteratedRemainderSet 0 n := by
  simp [mem_iteratedRemainderSet_zero_iff]

/-- For `(j + 2)^2 ≤ n`, there exists an integer `x` such that every `r` in
`[max 1 j, (n - j - 1)/(j + 2)]` congruent to `x` modulo `(j + 1)!` belongs to
`iteratedRemainderSet j n`. -/
theorem exists_modEq_subset_iteratedRemainderSet (j : ℕ) {n : ℕ} (hn : (j + 2) ^ 2 ≤ n) :
    ∃ x : ℤ, ∀ r : ℕ, max 1 j ≤ r →
      (r : ℝ) ≤ ((n : ℝ) - (j : ℝ) - 1) / ((j : ℝ) + 2) →
      (r : ℤ) ≡ x [ZMOD ((j + 1).factorial : ℤ)] → r ∈ iteratedRemainderSet j n := by
  induction j with
  | zero =>
    refine ⟨0, fun r hr1 hr2 _ ↦ ?_⟩
    rw [mem_iteratedRemainderSet_zero_iff]
    simp only [Nat.cast_zero, sub_zero, zero_add] at hr2
    have hr_real : 2 * (r : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hr_nat : 2 * r ≤ n := by
      have : (2 * r : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨by omega, by omega⟩
  | succ j ih =>
    have hn_prev : (j + 2) ^ 2 ≤ n :=
      le_trans (Nat.pow_le_pow_left (by omega) 2) hn
    obtain ⟨x, hx⟩ := ih hn_prev
    refine ⟨(n : ℤ) - ((j : ℤ) + 2) * x, fun r hr1 hr2 hmod ↦ ?_⟩
    have hdvd : (((j + 1) + 1).factorial : ℤ) ∣ (r : ℤ) - ((n : ℤ) - ((j : ℤ) + 2) * x) :=
      Int.modEq_iff_dvd.mp hmod.symm
    obtain ⟨q, hq⟩ := hdvd
    have hfac : (((j + 1) + 1).factorial : ℤ) = ((j : ℤ) + 2) * ((j + 1).factorial : ℤ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac] at hq
    let kInt : ℤ := x - ((j + 1).factorial : ℤ) * q
    have hnr : (n : ℤ) - (r : ℤ) = ((j : ℤ) + 2) * kInt := by
      dsimp [kInt]
      linarith
    have hr_real : ((j : ℝ) + 3) * (r : ℝ) ≤ (n : ℝ) - (j : ℝ) - 2 := by
      have hpos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) + 2 := by positivity
      have hmul := (le_div_iff₀ hpos).mp hr2
      push_cast at hmul
      linarith
    have hr_int : ((j : ℤ) + 3) * (r : ℤ) ≤ (n : ℤ) - (j : ℤ) - 2 := by
      exact_mod_cast hr_real
    have hk_lower : ((max 1 j : ℕ) : ℤ) ≤ kInt := by
      have hprod : ((j : ℤ) + 3) * (((j : ℤ) + 2) * kInt) ≥
          ((j : ℤ) + 2) * (n : ℤ) + (j : ℤ) + 2 := by
        nlinarith
      have htarget : ((j : ℤ) + 3) * (((j : ℤ) + 2) * ((max 1 j : ℕ) : ℤ)) ≤
          ((j : ℤ) + 2) * (n : ℤ) + (j : ℤ) + 2 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hmax : ((max 1 0 : ℕ) : ℤ) = 1 := rfl
          have hn9 : (9 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
          rw [hmax]
          norm_num
          linarith
        · have hmax : max 1 j = j := max_eq_right hj
          rw [hmax]
          have hn_int : ((j : ℤ) + 3) ^ 2 ≤ (n : ℤ) := by exact_mod_cast hn
          nlinarith
      have hdiff : 0 ≤ ((j : ℤ) + 3) * ((j : ℤ) + 2) * (kInt - ((max 1 j : ℕ) : ℤ)) := by
        linarith
      have hpos12 : (0 : ℤ) < ((j : ℤ) + 3) * ((j : ℤ) + 2) := by positivity
      nlinarith
    have hk_nonneg : 0 ≤ kInt := le_trans (Int.natCast_nonneg _) hk_lower
    let k : ℕ := kInt.toNat
    have hk_cast : (k : ℤ) = kInt := Int.toNat_of_nonneg hk_nonneg
    have hk_ge : max 1 j ≤ k := by exact_mod_cast hk_cast ▸ hk_lower
    have hr_ge : j + 1 ≤ r := by
      have : max 1 (j + 1) = j + 1 := max_eq_right (by omega)
      omega
    have hk_le : (k : ℝ) ≤ ((n : ℝ) - (j : ℝ) - 1) / ((j : ℝ) + 2) := by
      have hpos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
      refine (le_div_iff₀ hpos).mpr ?_
      have hnr_real : (n : ℝ) - (r : ℝ) = ((j : ℝ) + 2) * (k : ℝ) := by
        exact_mod_cast hk_cast ▸ hnr
      have hr_ge_real : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hr_ge
      linarith
    have hk_mod : (k : ℤ) ≡ x [ZMOD ((j + 1).factorial : ℤ)] := by
      rw [Int.modEq_iff_dvd, hk_cast]
      exact ⟨q, by dsimp [kInt]; ring⟩
    have hk_mem : k ∈ iteratedRemainderSet j n := hx k hk_ge hk_le hk_mod
    have hk_ne : k ≠ 0 := by omega
    have hr_lt_k : r < k := by
      have hmul : ((j : ℤ) + 2) * ((r : ℤ) + 1) ≤ ((j : ℤ) + 2) * (k : ℤ) := by
        rw [hk_cast]
        nlinarith
      have hlt_int : (r : ℤ) < (k : ℤ) := by nlinarith
      exact_mod_cast hlt_int
    have hn_eq : n = k * (j + 2) + r := by
      have hnr_cast : (n : ℤ) - (r : ℤ) = ((j : ℤ) + 2) * (k : ℤ) := hk_cast ▸ hnr
      have hr_le_n : r ≤ n := by
        have : (r : ℤ) ≤ (n : ℤ) := by nlinarith
        exact_mod_cast this
      have hn_int : (n : ℤ) = (k : ℤ) * ((j : ℤ) + 2) + (r : ℤ) := by linarith
      exact_mod_cast hn_int
    have hmod_eq : n % k = r := by
      rw [hn_eq, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr_lt_k]
    exact mem_iteratedRemainderSet_succ_iff.mpr ⟨k, hk_mem, hk_ne, hmod_eq⟩

/-- Asymptotic lower bound `1 / (j + 2)! ≤ liminf_{n → ∞} s_j(n) / n`. -/
theorem one_div_factorial_le_liminf_iteratedRemainderCount_div (j : ℕ) :
    1 / ((j + 2).factorial : ℝ) ≤
      Filter.liminf (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop := by
  let L : ℕ := max 1 j
  let m : ℕ := (j + 1).factorial
  let C : ℝ := (j : ℝ) + 1 + ((j : ℝ) + 2) * ((m : ℝ) + (L : ℝ) + 1)
  let f : ℕ → ℝ := fun n ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)
  let h : ℕ → ℝ := fun n ↦ 1 / ((j + 2).factorial : ℝ) - (C / ((j + 2).factorial : ℝ)) / (n : ℝ)
  have hm_pos : 0 < m := Nat.factorial_pos (j + 1)
  have hfac_eq : (j + 2).factorial = (j + 2) * m := Nat.factorial_succ (j + 1)
  have hfac_pos : (0 : ℝ) < ((j + 2).factorial : ℝ) := by positivity
  have hle : ∀ᶠ n : ℕ in Filter.atTop, h n ≤ f n := by
    refine Filter.eventually_atTop.mpr ⟨(j + 2) ^ 2, fun n hn ↦ ?_⟩
    obtain ⟨x, hx⟩ := exists_modEq_subset_iteratedRemainderSet j hn
    let U : ℕ := (n - j - 1) / (j + 2)
    let b : ℕ := ((x - (L : ℤ)) % (m : ℤ)).toNat
    let r₀ : ℕ := L + b
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    have hb_nonneg : 0 ≤ (x - (L : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hm_int_pos.ne'
    have hb_lt_int : (x - (L : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hm_int_pos
    have hb_cast : (b : ℤ) = (x - (L : ℤ)) % (m : ℤ) := Int.toNat_of_nonneg hb_nonneg
    have hb_lt : b < m := by exact_mod_cast hb_cast ▸ hb_lt_int
    have hr₀_mod : (r₀ : ℤ) ≡ x [ZMOD (m : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(x - (L : ℤ)) / (m : ℤ), ?_⟩
      have hdiv := Int.mul_ediv_add_emod (x - (L : ℤ)) (m : ℤ)
      have hr₀_cast : (r₀ : ℤ) = (L : ℤ) + (b : ℤ) := by push_cast [r₀]; rfl
      calc
        x - (r₀ : ℤ) = x - (L : ℤ) - (x - (L : ℤ)) % (m : ℤ) := by rw [hr₀_cast, hb_cast]; ring
        _ = (m : ℤ) * ((x - (L : ℤ)) / (m : ℤ)) := by linarith
    have himg : (Finset.range ((U - L) / m)).image (fun t ↦ r₀ + m * t) ⊆
        iteratedRemainderSet j n := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_range] at ht
      have htm : m * (t + 1) ≤ U - L := by
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hm_pos).mp (Nat.succ_le_of_lt ht)
      have hUL : 1 ≤ U - L := by
        have : 1 ≤ m * (t + 1) := Nat.mul_pos hm_pos (Nat.succ_pos t)
        omega
      have hr_ge : L ≤ r₀ + m * t := by omega
      have hr_le_U : r₀ + m * t ≤ U := by
        have h1 : r₀ + m * t < L + m + m * t := by omega
        have h2 : L + m + m * t = L + m * (t + 1) := by ring
        omega
      have hnj : j + 1 ≤ n := by nlinarith
      have hr_le_real : ((r₀ + m * t : ℕ) : ℝ) ≤ ((n : ℝ) - (j : ℝ) - 1) / ((j : ℝ) + 2) := by
        have hU_mul : (j + 2) * U ≤ n - j - 1 := Nat.mul_div_le (n - j - 1) (j + 2)
        have hU_real : ((j : ℝ) + 2) * (U : ℝ) ≤ (n : ℝ) - (j : ℝ) - 1 := by
          have hsub : ((n - j - 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            ring
          rw [← hsub]
          exact_mod_cast hU_mul
        have hr_le_U_real : ((r₀ + m * t : ℕ) : ℝ) ≤ (U : ℝ) := by exact_mod_cast hr_le_U
        have hj2_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
        exact le_trans hr_le_U_real ((le_div_iff₀ hj2_pos).mpr (by linarith))
      have hr_mod : ((r₀ + m * t : ℕ) : ℤ) ≡ x [ZMOD (m : ℤ)] := by
        have hstep : ((r₀ + m * t : ℕ) : ℤ) ≡ (r₀ : ℤ) [ZMOD (m : ℤ)] := by
          rw [Int.modEq_iff_dvd]
          exact ⟨-(t : ℤ), by push_cast; ring⟩
        exact hstep.trans hr₀_mod
      exact hx (r₀ + m * t) hr_ge hr_le_real hr_mod
    have hinj : Function.Injective (fun t ↦ r₀ + m * t) := by
      intro t₁ t₂ heq
      dsimp only at heq
      exact mul_left_cancel₀ hm_pos.ne' (by omega : m * t₁ = m * t₂)
    have hcard : (U - L) / m ≤ iteratedRemainderCount j n := by
      calc
        (U - L) / m = (Finset.range ((U - L) / m)).card := (Finset.card_range _).symm
        _ = ((Finset.range ((U - L) / m)).image (fun t ↦ r₀ + m * t)).card :=
            (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (iteratedRemainderSet j n).card := Finset.card_le_card himg
        _ = iteratedRemainderCount j n := (iteratedRemainderCount_def j n).symm
    have hU_nat : n - j - 1 < (j + 2) * (U + 1) :=
      Nat.lt_mul_div_succ (n - j - 1) (by omega : 0 < j + 2)
    have hUL_nat : U - L < m * ((U - L) / m + 1) :=
      Nat.lt_mul_div_succ (U - L) hm_pos
    have hnj : j + 1 ≤ n := by nlinarith
    have hn_real : (n : ℝ) ≤ ((j + 2).factorial : ℝ) * (iteratedRemainderCount j n : ℝ) + C := by
      have h1 : (n : ℝ) - (j : ℝ) - 1 ≤ ((j : ℝ) + 2) * ((U : ℝ) + 1) := by
        have hsub : ((n - j - 1 : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          ring
        rw [← hsub]
        exact_mod_cast hU_nat.le
      have h2 : (U : ℝ) ≤ ((U - L : ℕ) : ℝ) + (L : ℝ) := by
        by_cases hLU : L ≤ U
        · have : ((U - L : ℕ) : ℝ) = (U : ℝ) - (L : ℝ) := by rw [Nat.cast_sub hLU]
          linarith
        · have h0 : U - L = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hLU)
          have hLU_real : (U : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.le_of_not_le hLU
          simp [h0]
          linarith
      have h3 : ((U - L : ℕ) : ℝ) ≤ (m : ℝ) * (((U - L) / m : ℕ) : ℝ) + (m : ℝ) := by
        exact_mod_cast hUL_nat.le
      have h4 : (((U - L) / m : ℕ) : ℝ) ≤ (iteratedRemainderCount j n : ℝ) := by
        exact_mod_cast hcard
      have hfac_real : ((j + 2).factorial : ℝ) = ((j : ℝ) + 2) * (m : ℝ) := by
        exact_mod_cast hfac_eq
      have hj2_nonneg : (0 : ℝ) ≤ (j : ℝ) + 2 := by positivity
      have h34 : ((U - L : ℕ) : ℝ) ≤ (m : ℝ) * (iteratedRemainderCount j n : ℝ) + (m : ℝ) := by
        nlinarith
      dsimp [C]
      nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by nlinarith
      positivity
    have hdiv : (n : ℝ) - C ≤ ((j + 2).factorial : ℝ) * (iteratedRemainderCount j n : ℝ) := by
      linarith
    have hdiv2 : ((n : ℝ) - C) / ((j + 2).factorial : ℝ) ≤ (iteratedRemainderCount j n : ℝ) :=
      (div_le_iff₀ hfac_pos).mpr (by linarith)
    have hdiv3 : (((n : ℝ) - C) / ((j + 2).factorial : ℝ)) / (n : ℝ) ≤ f n :=
      div_le_div_of_nonneg_right hdiv2 hn_pos.le
    have heq_h : (((n : ℝ) - C) / ((j + 2).factorial : ℝ)) / (n : ℝ) = h n := by
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hfac_ne : ((j + 2).factorial : ℝ) ≠ 0 := hfac_pos.ne'
      dsimp [h]
      field_simp
    linarith
  have hh_lim : Filter.Tendsto h Filter.atTop (nhds (1 / ((j + 2).factorial : ℝ))) := by
    simpa [h] using
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (C / ((j + 2).factorial : ℝ)))
  have hh_bdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop h := hh_lim.isBoundedUnder_ge
  have hf_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ iteratedRemainderCount_div_le_one j n⟩
  have hf_cobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f := hf_le.isCobounded_flip
  calc
    1 / ((j + 2).factorial : ℝ) = Filter.liminf h Filter.atTop := hh_lim.liminf_eq.symm
    _ ≤ Filter.liminf f Filter.atTop := Filter.liminf_le_liminf hle hh_bdd hf_cobdd

/-- Asymptotic bounds `1 / (j + 2)! ≤ liminf s_j(n)/n ≤ limsup s_j(n)/n ≤ 1 / (j + 2)` for all
`j ≥ 0`. -/
theorem iteratedRemainderCount_liminf_le_limsup (j : ℕ) :
    1 / ((j + 2).factorial : ℝ) ≤
        Filter.liminf (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ∧
      Filter.liminf (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ≤
        Filter.limsup (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ∧
      Filter.limsup (fun n : ℕ ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)) Filter.atTop ≤
        1 / ((j : ℝ) + 2) := by
  let f : ℕ → ℝ := fun n ↦ (iteratedRemainderCount j n : ℝ) / (n : ℝ)
  have hf_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨1, fun n ↦ iteratedRemainderCount_div_le_one j n⟩
  have hf_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop f :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ iteratedRemainderCount_div_nonneg j n⟩
  exact ⟨one_div_factorial_le_liminf_iteratedRemainderCount_div j,
    Filter.liminf_le_limsup hf_le hf_ge,
    limsup_iteratedRemainderCount_div_le j⟩

end Papers.arxiv_2508_20853
