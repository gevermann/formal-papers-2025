module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Burnham-Schmidt, Nicolle González,
   "Pinnacles for complex reflection groups", arXiv:2510.03580,
   https://arxiv.org/abs/2510.03580, DOI: https://doi.org/10.1016/j.disc.2026.115222. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_03580.BinomialFormula
public import Papers.arxiv_2510_03580.RecursiveCharacterization

/-!
# Enumeration of Admissible Pinnacle Sets for Generalized Symmetric Groups

Enumeration function $\mathfrak{p}_{m, n}(d) := \#\APS_d(m, n)$ (`pCount`), the $\pi_0$-slice
recursion for $m \ge 2$, alternating and positive closed binomial formulas, total enumeration of
$\APS(m, n)$ with degree-$\lfloor (n - 1)/2 \rfloor$ polynomial growth in $m$ and exponential
lower bound in $n$, Pascal-type recurrence in $n$, and verification of OEIS A119258, under standard
Lean axioms.

## Main declarations

- `pCount`, `card_apsFinset_recursion`, `pCount_recursion`,
  `source_erratum_recursion_m_one_counterexample`.
- `card_apsFinset_eq_apsPositiveSum`, `card_apsFinset_eq_apsAltSum`, `pCount_eq_apsPositiveSum`,
  `pCount_eq_apsAltSum`.
- `card_apsAllFinset_eq_apsPositiveSum`, `card_apsAllFinset_eq_apsAltSum`,
  `card_apsAllFinset_polynomial_growth`, `two_pow_le_card_apsAllFinset_of_pos`,
  `card_apsAllFinset_one_eq_choose_floor`, `card_apsAllFinset_two_eq`.
- `source_erratum_recursion2_odd_top_counterexample`, `card_apsFinset_pascal_recurrence`,
  `pCount_pascal_recurrence`, `card_apsFinset_one_pascal_recurrence`,
  `apsAltSum_two_oeis_a119258_recurrence`,
  `source_erratum_table1_card_apsAllFinset_eight_three`.

## Source correspondence

Corresponds to Section 2.2 of `Arxiv.tex` (`arXiv:2510.03580`,
lines 727–907; `\label{thm:recursion}`, Table 1, `\label{thm:pinn-formula}`,
`\label{cor:pinformula}`, `\label{cor:APS}`, `\label{thm:recursion2}`).
`\label{thm:recursion}` holds for `2 ≤ m` (`source_erratum_recursion_m_one_counterexample` at
`m = 1, n = 3, d = 1`), with `m = 1` given by `pCount_one`. Table 1 (`Arxiv.tex` line 790)
prints `32` for `#\APS(8, 3)` instead of `23`
(`source_erratum_table1_card_apsAllFinset_eight_three`). `\label{thm:recursion2}` requires
`2 * d + 2 ≤ n` (`d ≤ ⌊(n - 2)/2⌋`) for `m ≥ 2`, since at odd `n = 2r + 1` and `d = r`
(`(m, n, d) = (2, 3, 1)`), `#\APS_1(2, 3) = 5 ≠ 2 * 1 + 1 = 3`
(`source_erratum_recursion2_odd_top_counterexample`), while `apsAltSum 2 n d` satisfies the OEIS
A119258 recurrence for all `1 ≤ n, 1 ≤ d` (`apsAltSum_two_oeis_a119258_recurrence`).
-/

@[expose] public section

namespace Papers.arxiv_2510_03580

open ComplexReflectionGroup

section DefinitionAndBaseCases

/-- Enumeration function $\mathfrak{p}_{m, n}(d) := \#\APS_d(m, n)$ counting admissible pinnacle
sets of cardinality at most `d` in $\mathbb{Z}_m \wr S_n$. -/
noncomputable def pCount (m n d : ℕ) : ℕ :=
  (apsFinset m n d).card

theorem pCount_def (m n d : ℕ) : pCount m n d = (apsFinset m n d).card := rfl

/-- For `0 < m` and any `n : ℕ`, $\APS_0(m, n) = \{\emptyset\}$. -/
theorem apsFinset_zero_d {m : ℕ} (hm : 0 < m) (n : ℕ) :
    apsFinset m n 0 = {∅} := by
  ext P
  rw [mem_apsFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, hcard, _⟩ ↦ Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard),
    fun h ↦ h ▸ mem_apsFinset_iff.mp (empty_mem_apsFinset hm)⟩

/-- For `0 < m` and any `n : ℕ`, `#\APS_0(m, n) = 1`, witnessed uniquely by $\emptyset$. -/
theorem card_apsFinset_zero_d {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (apsFinset m n 0).card = 1 := by
  rw [apsFinset_zero_d hm n, Finset.card_singleton]

/-- Base value $\mathfrak{p}_{m, n}(0) = 1$ for `0 < m` and any `n : ℕ`. -/
theorem pCount_zero_d {m : ℕ} (hm : 0 < m) (n : ℕ) : pCount m n 0 = 1 := by
  rw [pCount_def, card_apsFinset_zero_d hm n]

/-- Type $A$ base value $\mathfrak{p}_{1, n}(d) = \binom{n - 1}{d}$ for `0 < n` and `d ≤ n / 2`
(in particular for every `d ≤ (n - 1) / 2`). -/
theorem pCount_one {n d : ℕ} (hn : 0 < n) (hd : d ≤ n / 2) :
    pCount 1 n d = (n - 1).choose d := by
  rw [pCount_def, card_apsFinset_one_eq_choose n d hn hd]

end DefinitionAndBaseCases

section FirstRecursion

private lemma card_filter_zeroSlice_eq {m n d : ℕ} (hm2 : 2 ≤ m) (hd : 2 * d + 1 ≤ n)
    (S : Finset (Fin n)) (hS : S.card ≤ d) :
    ((apsFinset m n d).filter fun P ↦ wNormSet (piSlice ⟨0, by omega⟩ P) = S).card =
      (apsFinset (m - 1) (n - S.card) (d - S.card)).card := by
  rw [← Fintype.card_coe, ← card_apsFinset_zeroSlice_eq hm2 hd S hS]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter)

/-- First recursion for admissible pinnacle sets (`\label{thm:recursion}`): for `2 ≤ m`, `0 < n`,
and `d ≤ (n - 1) / 2`, partitioning $\APS_d(m, n)$ by $|\pi_0(P)| \subseteq [n]$ yields
`#\APS_d(m, n) = ∑ i ∈ Finset.range (d + 1), n.choose i * #\APS_{d - i}(m - 1, n - i)`. -/
theorem card_apsFinset_recursion {m n d : ℕ} (hm2 : 2 ≤ m) (hn : 0 < n)
    (hd : d ≤ (n - 1) / 2) :
    (apsFinset m n d).card =
      ∑ i ∈ Finset.range (d + 1), n.choose i * (apsFinset (m - 1) (n - i) (d - i)).card := by
  have hm : 0 < m := by omega
  have h2d : 2 * d + 1 ≤ n := by omega
  let f : Finset (WreathElem m n) → Finset (Fin n) := fun P ↦ wNormSet (piSlice ⟨0, hm⟩ P)
  let t : Finset (Finset (Fin n)) :=
    (Finset.range (d + 1)).biUnion fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i
  have hf_mem : ∀ P ∈ apsFinset m n d, f P ∈ t := fun P hP ↦ by
    have hsub : piSlice ⟨0, hm⟩ P ⊆ P := fun _ hz ↦ (mem_piSlice_iff.mp hz).1
    have hcard : (f P).card ≤ d := by
      rw [card_wNormSet_piSlice]
      exact (Finset.card_le_card hsub).trans (mem_apsFinset_iff.mp hP).2.1
    exact Finset.mem_biUnion.mpr
      ⟨(f P).card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard),
        Finset.mem_powersetCard_univ.mpr rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun i ↦ (Finset.univ : Finset (Fin n)).powersetCard i) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj ↦ hij ?_
    rw [← (Finset.mem_powersetCard.mp hSi).2, (Finset.mem_powersetCard.mp hSj).2]
  rw [Finset.card_eq_sum_card_fiberwise hf_mem, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard i,
      ((apsFinset m n d).filter fun P ↦ f P = S).card =
        (apsFinset (m - 1) (n - i) (d - i)).card := fun S hS ↦ by
    have hScard : S.card = i := (Finset.mem_powersetCard.mp hS).2
    rw [card_filter_zeroSlice_eq hm2 h2d S (hScard ▸ hid), hScard]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- First recursion for $\mathfrak{p}_{m, n}(d)$ (`\label{thm:recursion}`): for `2 ≤ m`, `0 < n`,
and `d ≤ (n - 1) / 2`,
`pCount m n d = ∑ i ∈ Finset.range (d + 1), n.choose i * pCount (m - 1) (n - i) (d - i)`. -/
theorem pCount_recursion {m n d : ℕ} (hm2 : 2 ≤ m) (hn : 0 < n) (hd : d ≤ (n - 1) / 2) :
    pCount m n d =
      ∑ i ∈ Finset.range (d + 1), n.choose i * pCount (m - 1) (n - i) (d - i) := by
  rw [pCount_def, card_apsFinset_recursion hm2 hn hd]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pCount_def]

/-- Counterexample for `\label{thm:recursion}` at `m = 1` (`Arxiv.tex` lines 739–743): at
`m = 1, n = 3, d = 1`, all printed conditions `1 ≤ m`, `1 ≤ n`, and `d ≤ (n - 1) / 2` hold, yet
`#\APS_1(1, 3) = 2` whereas `∑ i ∈ Finset.range 2, 3.choose i * #\APS_{1 - i}(0, 3 - i) = 0`. -/
theorem source_erratum_recursion_m_one_counterexample :
    1 ≤ 1 ∧ 1 ≤ 3 ∧ 1 ≤ (3 - 1) / 2 ∧
      (apsFinset 1 3 1).card = 2 ∧
      (∑ i ∈ Finset.range (1 + 1), (3 : ℕ).choose i * (apsFinset (1 - 1) (3 - i) (1 - i)).card) =
        0 ∧
      (apsFinset 1 3 1).card ≠
        ∑ i ∈ Finset.range (1 + 1),
          (3 : ℕ).choose i * (apsFinset (1 - 1) (3 - i) (1 - i)).card := by
  have hm1 : (apsFinset 1 3 1).card = 2 := by
    rw [card_apsFinset_one_eq_choose 3 1 (by decide) (by decide)]
    decide
  have hzero : ∀ n d : ℕ, (apsFinset 0 n d).card = 0 := fun n d ↦ by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro P hP
    exact absurd (mem_apsFinset_iff.mp hP).1 (lt_irrefl 0)
  have hsum : (∑ i ∈ Finset.range (1 + 1),
      (3 : ℕ).choose i * (apsFinset (1 - 1) (3 - i) (1 - i)).card) = 0 := by
    simp [hzero]
  refine ⟨le_rfl, by decide, by decide, hm1, hsum, ?_⟩
  rw [hm1, hsum]
  decide

end FirstRecursion

section ClosedFormulas

/-- Positive closed binomial formula (`\label{cor:pinformula}`): for `0 < m`, `0 < n`, and
`d ≤ (n - 1) / 2`,
`#\APS_d(m, n) = ∑ k ∈ Finset.range (d + 1), (m - 1) ^ k * n.choose k * (n - k - 1).choose (d - k)`.
-/
theorem card_apsFinset_eq_apsPositiveSum {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ (n - 1) / 2) :
    (apsFinset m n d).card = apsPositiveSum m n d := by
  induction m generalizing n d with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      rw [card_apsFinset_one_eq_choose n d hn (by omega), apsPositiveSum_one]
    | succ k' =>
      rw [card_apsFinset_recursion (by omega : 2 ≤ k' + 1 + 1) hn hd,
        apsPositiveSum_succ_eq_sum (by omega : 1 ≤ k' + 1) n d]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2d : 2 * d + 1 ≤ n := by omega
      rw [Nat.add_sub_cancel, ih (Nat.succ_pos k') (by omega) (by omega)]

/-- Alternating closed binomial formula (`\label{thm:pinn-formula}`): for `0 < m`, `0 < n`, and
`d ≤ (n - 1) / 2`, `((apsFinset m n d).card : ℤ)` equals
`∑ i ∈ Finset.range (d + 1), (n.choose i : ℤ) * m ^ i * (-1) ^ (i + d)`. -/
theorem card_apsFinset_eq_apsAltSum {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ (n - 1) / 2) :
    ((apsFinset m n d).card : ℤ) = apsAltSum (m : ℤ) n d := by
  rw [card_apsFinset_eq_apsPositiveSum hm hn hd, apsPositiveSum_eq_apsAltSum hm (by omega)]

/-- Positive closed formula for $\mathfrak{p}_{m, n}(d)$ (`\label{cor:pinformula}`): for `0 < m`,
`0 < n`, and `d ≤ (n - 1) / 2`, `pCount m n d = apsPositiveSum m n d`. -/
theorem pCount_eq_apsPositiveSum {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ (n - 1) / 2) :
    pCount m n d = apsPositiveSum m n d := by
  rw [pCount_def, card_apsFinset_eq_apsPositiveSum hm hn hd]

/-- Alternating closed formula for $\mathfrak{p}_{m, n}(d)$ (`\label{thm:pinn-formula}`): for
`0 < m`, `0 < n`, and `d ≤ (n - 1) / 2`, `(pCount m n d : ℤ) = apsAltSum (m : ℤ) n d`. -/
theorem pCount_eq_apsAltSum {m n d : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hd : d ≤ (n - 1) / 2) :
    (pCount m n d : ℤ) = apsAltSum (m : ℤ) n d := by
  rw [pCount_def, card_apsFinset_eq_apsAltSum hm hn hd]

end ClosedFormulas

section TotalEnumerationAndGrowth

/-- Total admissible pinnacle count in positive binomial form (`\label{cor:APS}`): for `0 < m` and
`0 < n`, `#\APS(m, n) = apsPositiveSum m n ((n - 1) / 2)`. -/
theorem card_apsAllFinset_eq_apsPositiveSum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (apsAllFinset m n).card = apsPositiveSum m n ((n - 1) / 2) := by
  rw [← apsFinset_floor_eq_apsAllFinset, card_apsFinset_eq_apsPositiveSum hm hn le_rfl]

/-- Evaluation of `apsAltSum (m : ℤ) n ((n - 1) / 2)` equals `((apsAllFinset m n).card : ℤ)` for
`0 < m` and `0 < n`. -/
theorem apsAltSum_floor_eq_card_apsAllFinset {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    apsAltSum (m : ℤ) n ((n - 1) / 2) = ((apsAllFinset m n).card : ℤ) := by
  rw [← apsFinset_floor_eq_apsAllFinset, card_apsFinset_eq_apsAltSum hm hn le_rfl]

/-- Total admissible pinnacle count in factored alternating binomial form (`\label{cor:APS}`):
for `0 < m` and `0 < n`, `((apsAllFinset m n).card : ℤ)` equals
`(-1) ^ ((n - 1) / 2) * ∑ i ∈ Finset.range ((n - 1) / 2 + 1), (n.choose i : ℤ) * m ^ i * (-1) ^ i`.
-/
theorem card_apsAllFinset_eq_apsAltSum {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ((apsAllFinset m n).card : ℤ) =
      (-1 : ℤ) ^ ((n - 1) / 2) *
        ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
          (n.choose i : ℤ) * (m : ℤ) ^ i * (-1 : ℤ) ^ i := by
  rw [← apsAltSum_floor_eq_card_apsAllFinset hm hn, apsAltSum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add]
  ring

/-- Polynomial evaluation formula for `#\APS(m, n)` (`\label{cor:APS}`): for `0 < m` and `0 < n`,
evaluating `apsPolynomial n` at `(m : ℤ)` yields `((apsAllFinset m n).card : ℤ)`. -/
theorem eval_apsPolynomial_eq_card_apsAllFinset {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Polynomial.eval (m : ℤ) (apsPolynomial n) = ((apsAllFinset m n).card : ℤ) := by
  rw [eval_apsPolynomial_nat hm hn, card_apsAllFinset_eq_apsPositiveSum hm hn]

/-- Polynomial growth of `#\APS(m, n)` in `m` (`\label{cor:APS}`): for each fixed `0 < n`,
`apsPolynomial n` is a nonzero integer polynomial of degree `(n - 1) / 2` whose value at every
`0 < m` equals `#\APS(m, n)`. -/
theorem card_apsAllFinset_polynomial_growth {n : ℕ} (hn : 0 < n) :
    apsPolynomial n ≠ 0 ∧
      (apsPolynomial n).natDegree = (n - 1) / 2 ∧
      ∀ m : ℕ, 0 < m →
        Polynomial.eval (m : ℤ) (apsPolynomial n) = ((apsAllFinset m n).card : ℤ) :=
  ⟨apsPolynomial_ne_zero n, natDegree_apsPolynomial n,
    fun _ hm ↦ eval_apsPolynomial_eq_card_apsAllFinset hm hn⟩

/-- Exponential growth lower bound in `n` (`\label{cor:APS}`): for `2 ≤ m` and `0 < n`,
`2 ^ ((n - 1) / 2) ≤ #\APS(m, n)`. -/
theorem two_pow_le_card_apsAllFinset {m n : ℕ} (hm : 2 ≤ m) (hn : 0 < n) :
    2 ^ ((n - 1) / 2) ≤ (apsAllFinset m n).card := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by omega) hn]
  exact two_pow_le_apsPositiveSum hm n

private lemma two_pow_le_central_choose (r : ℕ) : 2 ^ r ≤ (2 * r).choose r := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hstep : (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ',
        Nat.choose_symm_half k, ← two_mul]
    have hmono : (2 * k).choose k ≤ (2 * k + 1).choose k := Nat.choose_le_choose k (by omega)
    rw [pow_succ', hstep]
    omega

/-- Exponential growth lower bound in `n` across all `0 < m` and `0 < n` (`\label{cor:APS}`):
`2 ^ ((n - 1) / 2) ≤ #\APS(m, n)`. -/
theorem two_pow_le_card_apsAllFinset_of_pos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    2 ^ ((n - 1) / 2) ≤ (apsAllFinset m n).card := by
  by_cases hm2 : 2 ≤ m
  · exact two_pow_le_card_apsAllFinset hm2 hn
  · obtain rfl : m = 1 := by omega
    rw [card_apsAllFinset_eq_apsPositiveSum Nat.one_pos hn, apsPositiveSum_one]
    exact (two_pow_le_central_choose ((n - 1) / 2)).trans
      (Nat.choose_le_choose ((n - 1) / 2) (by omega))

/-- Symmetric group specialization at `m = 1` (`Arxiv.tex` line 869): for `0 < n`, `#\APS(1, n)`
equals `(n - 1).choose ((n - 1) / 2)`, which coincides with `(n - 1).choose (n / 2)`. -/
theorem card_apsAllFinset_one_eq_choose_floor {n : ℕ} (hn : 0 < n) :
    (apsAllFinset 1 n).card = (n - 1).choose ((n - 1) / 2) ∧
      (n - 1).choose ((n - 1) / 2) = (n - 1).choose (n / 2) := by
  have hfloor : (apsAllFinset 1 n).card = (n - 1).choose ((n - 1) / 2) := by
    rw [card_apsAllFinset_eq_apsPositiveSum Nat.one_pos hn, apsPositiveSum_one]
  exact ⟨hfloor, hfloor.symm.trans (card_apsAllFinset_one_eq_choose n hn)⟩

/-- Signed permutation group specialization at `m = 2` (`Arxiv.tex` line 871): for `0 < n`,
`#\APS(2, n)` equals
`∑ k ∈ Finset.range ((n - 1) / 2 + 1), n.choose k * (n - k - 1).choose ((n - 1) / 2 - k)`.
(Summing up to `(n - 1) / 2` omits the `k = n / 2` term for even `n`, whose lower binomial index
is `-1` over `ℤ` and hence zero, avoiding `ℕ`-subtraction truncation.) -/
theorem card_apsAllFinset_two_eq {n : ℕ} (hn : 0 < n) :
    (apsAllFinset 2 n).card =
      ∑ k ∈ Finset.range ((n - 1) / 2 + 1),
        n.choose k * (n - k - 1).choose ((n - 1) / 2 - k) := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) hn, apsPositiveSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 - 1 = 1 from rfl, one_pow, one_mul]

end TotalEnumerationAndGrowth

section SecondRecursionAndErrata

/-- Concrete Table 1 / odd-top value `#\APS_1(2, 3) = 5`. -/
theorem card_apsFinset_two_three_one : (apsFinset 2 3 1).card = 5 := by
  rw [card_apsFinset_eq_apsPositiveSum (by decide) (by decide) (by decide)]
  decide

/-- Counterexample for `\label{thm:recursion2}` at the odd-length top boundary `(m, n, d) =
(2, 3, 1)` (`Arxiv.tex` lines 890–895): `1 ≤ (3 - 1) / 2`, yet `#\APS_1(2, 3) = 5` whereas
`#\APS_0(2, 2) = 1` and `#\APS_1(2, 2) = 1`, so `#\APS_1(2, 3) ≠ 2 * #\APS_0(2, 2) +
#\APS_1(2, 2)`. -/
theorem source_erratum_recursion2_odd_top_counterexample :
    (apsFinset 2 3 1).card = 5 ∧
      (apsFinset 2 2 0).card = 1 ∧
      (apsFinset 2 2 1).card = 1 ∧
      (apsFinset 2 3 1).card ≠ 2 * (apsFinset 2 2 0).card + (apsFinset 2 2 1).card := by
  have h20 : (apsFinset 2 2 0).card = 1 := card_apsFinset_zero_d (by decide) 2
  have h21 : (apsFinset 2 2 1).card = 1 := by
    rw [apsFinset_eq_apsAllFinset_of_le (by decide : (2 - 1) / 2 ≤ 1),
      ← apsFinset_floor_eq_apsAllFinset 2 2]
    exact h20
  refine ⟨card_apsFinset_two_three_one, h20, h21, ?_⟩
  rw [card_apsFinset_two_three_one, h20, h21]
  decide

/-- Sharp repaired second recursion (`\label{thm:recursion2}`): for `0 < m`, `1 ≤ d`, and
`2 * d + 2 ≤ n` (so that both `d - 1` and `d` lie at most `((n - 1) - 1) / 2`),
`#\APS_d(m, n) = m * #\APS_{d - 1}(m, n - 1) + #\APS_d(m, n - 1)`. -/
theorem card_apsFinset_pascal_recurrence {m n d : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hd2 : 2 * d + 2 ≤ n) :
    (apsFinset m n d).card =
      m * (apsFinset m (n - 1) (d - 1)).card + (apsFinset m (n - 1) d).card := by
  rw [card_apsFinset_eq_apsPositiveSum hm (by omega) (by omega),
    card_apsFinset_eq_apsPositiveSum hm (by omega) (by omega),
    card_apsFinset_eq_apsPositiveSum hm (by omega) (by omega)]
  exact apsPositiveSum_recurrence hm hd1 (by omega)

/-- Sharp repaired second recursion for $\mathfrak{p}_{m, n}(d)$ (`\label{thm:recursion2}`): for
`0 < m`, `1 ≤ d`, and `2 * d + 2 ≤ n`,
`pCount m n d = m * pCount m (n - 1) (d - 1) + pCount m (n - 1) d`. -/
theorem pCount_pascal_recurrence {m n d : ℕ} (hm : 0 < m) (hd1 : 1 ≤ d)
    (hd2 : 2 * d + 2 ≤ n) :
    pCount m n d = m * pCount m (n - 1) (d - 1) + pCount m (n - 1) d := by
  rw [pCount_def, pCount_def, pCount_def]
  exact card_apsFinset_pascal_recurrence hm hd1 hd2

/-- At `m = 1`, the Pascal recurrence holds up to the full bound `d ≤ (n - 1) / 2` for `2 ≤ n`
and `1 ≤ d` (including the odd-length top boundary `n = 2r + 1, d = r`, via central symmetry
`(2r - 1).choose r = (2r - 1).choose (r - 1)`). -/
theorem card_apsFinset_one_pascal_recurrence {n d : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd2 : d ≤ (n - 1) / 2) :
    (apsFinset 1 n d).card =
      1 * (apsFinset 1 (n - 1) (d - 1)).card + (apsFinset 1 (n - 1) d).card := by
  rw [one_mul, ← Nat.sub_add_cancel (by omega : 1 ≤ n)]
  exact card_apsFinset_one_succ_recurrence (n - 1) d (by omega) hd1 hd2

/-- OEIS A119258 recurrence and pinnacle count agreement at `m = 2` (`Arxiv.tex` line 894):
`apsAltSum 2 n d` satisfies `apsAltSum 2 n d = 2 * apsAltSum 2 (n - 1) (d - 1) +
apsAltSum 2 (n - 1) d` for all `1 ≤ n` and `1 ≤ d`, and coincides with `((apsFinset 2 n d).card :
ℤ)` throughout the admissible range `d ≤ (n - 1) / 2`. -/
theorem apsAltSum_two_oeis_a119258_recurrence {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    apsAltSum 2 n d = 2 * apsAltSum 2 (n - 1) (d - 1) + apsAltSum 2 (n - 1) d ∧
      (d ≤ (n - 1) / 2 → ((apsFinset 2 n d).card : ℤ) = apsAltSum 2 n d) :=
  ⟨apsAltSum_recurrence 2 hn hd,
    fun hd2 ↦ card_apsFinset_eq_apsAltSum (by decide : 0 < 2) (by omega) hd2⟩

end SecondRecursionAndErrata

section ConcreteWitnesses

/-- Concrete Table 1 check: `#\APS(2, 4) = 7`. -/
theorem card_apsAllFinset_two_four : (apsAllFinset 2 4).card = 7 := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) (by decide)]
  decide

/-- Concrete Table 1 check: `#\APS(2, 5) = 31`. -/
theorem card_apsAllFinset_two_five : (apsAllFinset 2 5).card = 31 := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) (by decide)]
  decide

/-- Concrete Table 1 check: `#\APS(2, 6) = 49`. -/
theorem card_apsAllFinset_two_six : (apsAllFinset 2 6).card = 49 := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) (by decide)]
  decide

/-- Concrete Table 1 check: `#\APS(3, 5) = 76`. -/
theorem card_apsAllFinset_three_five : (apsAllFinset 3 5).card = 76 := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) (by decide)]
  decide

/-- Table 1 erratum witness on the genuine pinnacle finset (`Arxiv.tex` line 790):
`#\APS(8, 3) = 23` whereas Table 1 prints `32`. -/
theorem source_erratum_table1_card_apsAllFinset_eight_three :
    (apsAllFinset 8 3).card = 23 ∧ (apsAllFinset 8 3).card ≠ 32 := by
  rw [card_apsAllFinset_eq_apsPositiveSum (by decide) (by decide)]
  decide

end ConcreteWitnesses

end Papers.arxiv_2510_03580
