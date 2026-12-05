module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Schneider, Andrew V. Sills, Hunter
   Waldron, "On the $q$-factorization of power series", arXiv:2501.18744v2,
   https://arxiv.org/abs/2501.18744, DOI: https://doi.org/10.1007/s11139-025-01140-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18744.PropositionOne
public import Papers.arxiv_2501_18744.BrokenDiamond
public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import PaperLib.Combinatorics.Overpartition.Basic
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.ColoredPartition
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.PlanePartition

/-!
# Partition Enumeration Applications of the Direct $q$-Factorization Formula

This module formalizes six partition enumeration applications of the direct partition-sum formula
for formal $q$-factorizations
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
over any field $K$ of characteristic zero, proved under standard Lean axioms:

1. **Unrestricted partitions** $p(n)$ ($a_n = 1$).
2. **Restricted partitions** $p_S(n)$ with parts in $S \subseteq \mathbb{Z}^+$
   ($a_n = \mathbf{1}_S(n)$).
3. **Overpartitions** $\overline{p}(n)$ ($a_n = 1$ for even $n$, $a_n = 2$ for odd $n$).
4. **$k$-color partitions** $p_k(n)$ ($a_n = k$).
5. **Plane partitions** $PL(n)$ ($a_n = n$).
6. **$k$-broken diamond partitions** $r_k(n)$ (`brokenDiamondCount k n` on the Andrews--Paule poset
   carrier `BrokenDiamondPartition k n`), including piecewise, finite-range, and topological
   infinite-product (`∏' j : ℕ`) formulas and counterexamples to the printed product formula.

## Main declarations

- `partitionSeries_eq_qProdSeries`, `card_partition_from_prop1`: unrestricted partitions $p(n)$.
- `weightedPartitionSeries_indicator_eq_qProdSeries`,
  `weightedPartitionCountOn_const_one_eq_card_filter`, `restricted_partition_from_prop1`:
  restricted partitions $p_S(n)$.
- `overpartitionExponent`, `overpartitionSeries_eq_qProdSeries`, `overpartitionCount_from_prop1`:
  overpartitions $\overline{p}(n)$.
- `kColorPartitionSeries_eq_qProdSeries`, `kColorPartition_from_prop1`: $k$-color partitions
  $p_k(n)$.
- `planePartitionSeries_eq_qProdSeries`, `planePartition_from_prop1`: plane partitions $PL(n)$.
- `brokenDiamond_from_prop1_piecewise`, `brokenDiamond_from_prop1_repaired`,
  `brokenDiamond_from_prop1_uncancelled`, `multipliable_brokenDiamond_repaired_factor`,
  `brokenDiamond_from_prop1_repaired_tprod`, `broken_diamond_source_formula_counterexample`,
  `broken_diamond_source_formula_counterexample_tprod`: $k$-broken diamond partition formulas and
  counterexamples on `brokenDiamondCount k n`.
- `witness_section_three_rat`: rational non-vacuity verification of initial partition counts.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (`arXiv:2501.18744v2`),
`PowerSeriesFactorizations-Revision-2.tex`, Section 3 (lines
153–246):
- Example 3.1 (lines 156–161): `partitionSeries_eq_qProdSeries`, `card_partition_from_prop1`.
- Example 3.2 (lines 163–178), `\eqref{restptn}`:
  `weightedPartitionSeries_indicator_eq_qProdSeries`,
  `weightedPartitionCountOn_const_one_eq_card_filter`, `restricted_partition_from_prop1`.
- Example 3.3 (lines 180–197), `\eqref{OPgf}`: `overpartitionExponent`,
  `overpartitionSeries_eq_qProdSeries`, `overpartitionCount_from_prop1`.
- Example 3.4 (lines 199–210), `\eqref{kColorGF}`: `kColorPartitionSeries_eq_qProdSeries`,
  `kColorPartition_from_prop1`.
- Example 3.5 (lines 212–223), `\eqref{PLGF}`: `planePartitionSeries_eq_qProdSeries`,
  `planePartition_from_prop1`.
- Example 3.6 (lines 225–246): `brokenDiamond_from_prop1_piecewise`,
  `brokenDiamond_from_prop1_repaired`, `brokenDiamond_from_prop1_uncancelled`,
  `multipliable_brokenDiamond_repaired_factor`, `brokenDiamond_from_prop1_repaired_tprod`,
  `broken_diamond_source_formula_counterexample`,
  `broken_diamond_source_formula_counterexample_tprod` (with `BrokenDiamondPartition`,
  `brokenDiamondCount`, `brokenDiamondExponent`, and `brokenDiamondSeries_eq_qProdSeries` in
  `BrokenDiamond`).

## Formalization Notes

1. In Example 3.2 (line 170 of `PowerSeriesFactorizations-Revision-2.tex`, `arXiv:2501.18744v2`),
   the prose writes `$(0)_m = 1$ when $m$ is a positive integer`, whereas $(0)_m = 0$ for all
   $m \ge 1$ (`ascPochhammer_eval_zero_div_factorial`), which is required for `\eqref{restptn}`.
2. In Example 3.6 (lines 239–243 of `PowerSeriesFactorizations-Revision-2.tex`,
   `arXiv:2501.18744v2`), the displayed infinite product omits the factor $(1 + m_{2j+1})$. At
   $k = 1, n = 1$ the printed formula converges to $3 / 2$ instead of $r_1(1) = 3$
   (`broken_diamond_source_formula_counterexample`,
   `broken_diamond_source_formula_counterexample_tprod`). The repaired finite and infinite products
   are proved in `brokenDiamond_from_prop1_repaired`, `brokenDiamond_from_prop1_repaired_tprod`,
   and `brokenDiamond_from_prop1_uncancelled`.
-/

public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators Finset PowerSeries

/-! ### Private rising-factorial evaluation helpers -/

section Helpers

private lemma ascPochhammer_eval_one_div_factorial {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (ascPochhammer K m).eval 1 / (m.factorial : K) = 1 := by
  rw [eval_ascPochhammer_div_factorial_eq_multichoose, Ring.multichoose_one]

private lemma ascPochhammer_eval_natCast_div_factorial {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    (ascPochhammer K m).eval (k : K) / (m.factorial : K) =
      (Nat.choose (k + m - 1) (k - 1) : K) := by
  rw [eval_ascPochhammer_div_factorial_eq_multichoose, Ring.multichoose_eq]
  have hsub : (k : K) + (m : K) - 1 = ((k + m - 1 : ℕ) : K) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have : c + 1 + m - 1 = c + m := by omega
    rw [this]
    push_cast
    ring
  rw [hsub, Ring.choose_natCast]
  congr 1
  rw [← Nat.choose_symm (by omega : m ≤ k + m - 1)]
  congr 1
  omega

private lemma ascPochhammer_eval_two_div_factorial {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (ascPochhammer K m).eval 2 / (m.factorial : K) = ((1 + m : ℕ) : K) := by
  have h2 : (2 : K) = ((2 : ℕ) : K) := by norm_num
  rw [h2, ascPochhammer_eval_natCast_div_factorial (by decide : 1 ≤ 2) m]
  have hch : Nat.choose (2 + m - 1) (2 - 1) = 1 + m := by
    have hsub : 2 + m - 1 = m + 1 := by omega
    rw [hsub, show 2 - 1 = 1 from rfl, Nat.choose_one_right]
    omega
  rw [hch]

private lemma ascPochhammer_eval_three_div_factorial {K : Type*} [Field K] [CharZero K] (m : ℕ) :
    (ascPochhammer K m).eval 3 / (m.factorial : K) =
      (((1 + m : ℕ) : K) * ((2 + m : ℕ) : K)) / 2 := by
  have h3 : (3 : K) = ((3 : ℕ) : K) := by norm_num
  rw [h3, ascPochhammer_eval_natCast_div_factorial (by decide : 1 ≤ 3) m]
  have hchoose : Nat.choose (3 + m - 1) (3 - 1) * 2 = (1 + m) * (2 + m) := by
    have hsub : 3 + m - 1 = m + 2 := by omega
    rw [hsub, show 3 - 1 = 2 from rfl, Nat.choose_two_right]
    have hdiv := Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 1)).two_dvd
    have hprod : (m + 2) * (m + 2 - 1) = (m + 1) * (m + 1 + 1) := by
      have : m + 2 - 1 = m + 1 := by omega
      rw [this]; ring
    rw [hprod, hdiv]; ring
  have hcast : (Nat.choose (3 + m - 1) (3 - 1) : K) * 2 =
      ((1 + m : ℕ) : K) * ((2 + m : ℕ) : K) := by
    exact_mod_cast hchoose
  linear_combination hcast / 2

private lemma qFactorSeries_of_zero_one {K : Type*} [Semiring K] (r : ℕ → ℕ) (hr0 : r 0 = 1) :
    qFactorSeries (fun n ↦ (r n : K)) = mk fun n ↦ (r n : K) := by
  ext n
  rw [coeff_qFactorSeries, coeff_mk]
  split_ifs with hn
  · subst hn; simp [hr0]
  · rfl

end Helpers

/-! ### Example 1: Unrestricted partitions -/

section UnrestrictedPartitions

/-- The generating series $\sum_{n=0}^{\infty} p(n) X^n$ of unrestricted integer partitions
equals the formal $q$-product $\prod_{n=1}^{\infty} (1 - X^n)^{-1}$ over any field $K$ of
characteristic zero. -/
theorem partitionSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    Nat.Partition.partitionSeries K = qProdSeries (fun _ ↦ (1 : K)) := by
  rw [← PowerSeries.weightedPartitionSeries_const_one K,
    PowerSeries.weightedPartitionSeries_eq_plethysticExp, qProdSeries_def]
  congr 1; ext m; simp

/-- Specializing the direct partition-sum formula to $a_n = 1$ expresses the unrestricted
partition number $p(n)$ as $\sum_{\lambda \vdash n} 1$. -/
theorem card_partition_from_prop1 (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Fintype.card n.Partition : K) = ∑ _p : n.Partition, (1 : K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hq : qFactorSeries (fun m ↦ (Fintype.card m.Partition : K)) =
        qProdSeries (fun _ ↦ (1 : K)) := by
      rw [qFactorSeries_of_zero_one _ (by simp), ← Nat.Partition.partitionSeries_def,
        partitionSeries_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_eq_one fun i _ ↦ ?_
    exact ascPochhammer_eval_one_div_factorial (p.parts.count i)

end UnrestrictedPartitions

/-! ### Example 2: Restricted partitions with parts in a subset -/

section RestrictedPartitions

/-- The generating series $\sum_{n=0}^{\infty} p_S(n) X^n$ of partitions with parts in
$S \subseteq \mathbb{N}$ equals $\prod_{n=1}^{\infty} (1 - X^n)^{-\mathbf{1}_S(n)}$ over any
field $K$ of characteristic zero. -/
theorem weightedPartitionSeries_indicator_eq_qProdSeries (K : Type*) [Field K] [CharZero K]
    (S : Set ℕ) [DecidablePred (· ∈ S)] :
    PowerSeries.weightedPartitionSeries K (S.indicator (fun _ ↦ 1)) =
      qProdSeries (fun n ↦ if n ∈ S then (1 : K) else 0) := by
  rw [PowerSeries.weightedPartitionSeries_eq_plethysticExp, qProdSeries_def]
  congr 1; ext m
  simp only [coeff_mk, coeff_qLogSeries, Set.indicator_apply]
  split_ifs <;> simp

/-- Specializing the direct partition-sum formula to $a_n = \mathbf{1}_S(n)$ expresses the
restricted partition count $p_S(n)$ as the sum over $\lambda \vdash n$ of the indicator that all
parts of $\lambda$ belong to $S$. -/
theorem restricted_partition_from_prop1 (K : Type*) [Field K] [CharZero K]
    (S : Set ℕ) [DecidablePred (· ∈ S)] (n : ℕ) :
    (Combinatorics.weightedPartitionCountOn S (fun _ ↦ 1) n : K) =
      ∑ p : n.Partition, if ∀ i ∈ p.parts, i ∈ S then (1 : K) else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Combinatorics.weightedPartitionCountOn_zero]
  · have hq : qFactorSeries (fun m ↦ (Combinatorics.weightedPartitionCountOn S (fun _ ↦ 1) m : K)) =
        qProdSeries (fun m ↦ if m ∈ S then (1 : K) else 0) := by
      simp_rw [Combinatorics.weightedPartitionCountOn_def]
      rw [qFactorSeries_of_zero_one _ (Combinatorics.weightedPartitionCount_zero _),
        ← PowerSeries.weightedPartitionSeries_def,
        weightedPartitionSeries_indicator_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hprod : (∏ i ∈ Finset.Icc 1 n,
        (ascPochhammer K (p.parts.count i)).eval (if i ∈ S then (1 : K) else 0) /
          ((p.parts.count i).factorial : K)) =
        ∏ i ∈ Finset.Icc 1 n, if p.parts.count i = 0 ∨ i ∈ S then (1 : K) else 0 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hiS : i ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hiS h,
          ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hiS) h]
        exact ascPochhammer_eval_one_div_factorial (p.parts.count i)
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hiS, ascPochhammer_eval_zero_div_factorial]
        by_cases hc : p.parts.count i = 0
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h,
            ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hc) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc,
            ite_eq_right_iff.mpr fun h ↦ h.elim (fun h1 ↦ absurd h1 hc) (fun h2 ↦ absurd h2 hiS)]
    rw [hprod]
    by_cases hp : ∀ i ∈ p.parts, i ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      by_cases hc : p.parts.count i = 0
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hc) h
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr (hp i (Multiset.count_ne_zero.mp hc))) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      push Not at hp
      obtain ⟨i, hip, hiS⟩ := hp
      have hi_mem : i ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨p.parts_pos hip, Nat.Partition.le_of_mem_parts hip⟩
      refine Finset.prod_eq_zero hi_mem ?_
      exact ite_eq_right_iff.mpr fun h ↦
        h.elim (fun hc0 ↦ absurd hip (Multiset.count_eq_zero.mp hc0)) (fun hiS' ↦ absurd hiS' hiS)

/-- The weighted partition count `Combinatorics.weightedPartitionCountOn S (fun _ ↦ 1) n`
coincides with the number of partitions of $n$ whose parts all lie in $S$. -/
theorem weightedPartitionCountOn_const_one_eq_card_filter (S : Set ℕ) [DecidablePred (· ∈ S)]
    (n : ℕ) :
    Combinatorics.weightedPartitionCountOn S (fun _ ↦ 1) n =
      #{p : n.Partition | ∀ i ∈ p.parts, i ∈ S} := by
  apply Nat.cast_injective (R := ℚ)
  rw [restricted_partition_from_prop1 ℚ S n, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

end RestrictedPartitions

/-! ### Example 3: Overpartitions -/

section Overpartitions

/-- Exponent sequence $a_n = 1$ for even $n$ and $a_n = 2$ for odd $n$ in the $q$-factorization
of the overpartition generating series $\sum_{n=0}^{\infty} \overline{p}(n) q^n =
\prod_{n=1}^{\infty} (1 + q^n)/(1 - q^n) = \prod_{n=1}^{\infty} (1 - q^n)^{-a_n}$. -/
@[expose] def overpartitionExponent {K : Type*} [Semiring K] (n : ℕ) : K :=
  if Even n then 1 else 2

/-- Unapplied definition lemma for `overpartitionExponent`. -/
theorem overpartitionExponent_def {K : Type*} [Semiring K] :
    (overpartitionExponent : ℕ → K) = fun n ↦ if Even n then (1 : K) else 2 := rfl

/-- Applied evaluation lemma for `overpartitionExponent`. -/
@[simp, grind =]
theorem overpartitionExponent_apply {K : Type*} [Semiring K] (n : ℕ) :
    overpartitionExponent n = (if Even n then (1 : K) else 2) := rfl

private lemma oddsSeries_eq_weightedPartitionSeries_odd (K : Type*) [CommRing K] :
    Nat.Partition.oddsSeries K =
      PowerSeries.weightedPartitionSeries K ({m : ℕ | Odd m}.indicator (fun _ ↦ 1)) := by
  ext n
  rw [Nat.Partition.coeff_oddsSeries, PowerSeries.coeff_weightedPartitionSeries,
    ← Combinatorics.weightedPartitionCountOn_def, weightedPartitionCountOn_const_one_eq_card_filter]
  congr 1
  rw [Nat.Partition.odds, Nat.Partition.restricted]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Nat.not_even_iff_odd]

/-- The overpartition generating series $\sum_{n=0}^{\infty} \overline{p}(n) X^n$ equals
$\prod_{n=1}^{\infty} (1 - X^n)^{-a_n}$ where $a_n = 1$ for even $n$ and $a_n = 2$ for odd $n$.
-/
theorem overpartitionSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    Nat.Partition.overpartitionSeries K = qProdSeries overpartitionExponent := by
  have hexp : (overpartitionExponent : ℕ → K) =
      (fun _ ↦ (1 : K)) + (fun n ↦ if n ∈ ({m : ℕ | Odd m} : Set ℕ) then (1 : K) else 0) := by
    ext n
    simp only [Pi.add_apply, overpartitionExponent_apply, Set.mem_ofPred_eq]
    by_cases he : Even n
    · have ho : ¬ Odd n := Nat.not_odd_iff_even.mpr he
      simp [he, ho]
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      simp only [he, ↓reduceIte, ho]
      norm_num
  have hodd_qprod := weightedPartitionSeries_indicator_eq_qProdSeries K {m : ℕ | Odd m}
  rw [hexp, qProdSeries_add, ← partitionSeries_eq_qProdSeries K, ← hodd_qprod,
    ← oddsSeries_eq_weightedPartitionSeries_odd K, Nat.Partition.oddsSeries_eq_distinctsSeries K,
    Nat.Partition.overpartitionSeries_eq_distinctsSeries_mul_partitionSeries K, mul_comm]

/-- Direct partition-sum identity for the overpartition function:
$$\overline{p}(n) = \sum_{\lambda \vdash n} \prod_{\substack{1 \le i \le n \\ i\text{ odd}}}
(m_i(\lambda) + 1).$$ -/
theorem overpartitionCount_from_prop1 (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Nat.Partition.overpartitionCount n : K) =
      ∑ p : n.Partition, ∏ i ∈ (Finset.Icc 1 n).filter Odd, ((p.parts.count i : K) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Nat.Partition.overpartitionCount_zero]
  · have hq : qFactorSeries (fun m ↦ (Nat.Partition.overpartitionCount m : K)) =
        qProdSeries overpartitionExponent := by
      rw [qFactorSeries_of_zero_one _ Nat.Partition.overpartitionCount_zero,
        ← Nat.Partition.overpartitionSeries_def, overpartitionSeries_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 n) Odd]
    have heven : (∏ i ∈ (Finset.Icc 1 n).filter (fun i ↦ ¬ Odd i),
        (ascPochhammer K (p.parts.count i)).eval (overpartitionExponent i) /
          ((p.parts.count i).factorial : K)) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      have he : Even i := Nat.not_odd_iff_even.mp hi.2
      simp only [overpartitionExponent_apply, he, ↓reduceIte]
      exact ascPochhammer_eval_one_div_factorial (p.parts.count i)
    rw [heven, mul_one]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    have hne : ¬ Even i := Nat.not_even_iff_odd.mpr hi.2
    simp only [overpartitionExponent_apply, hne, ↓reduceIte]
    rw [ascPochhammer_eval_two_div_factorial]
    push_cast
    ring

end Overpartitions

/-! ### Example 4: $k$-color partitions -/

section KColorPartitions

/-- The generating series $\sum_{n=0}^{\infty} p_k(n) X^n$ of $k$-color partitions equals
$\prod_{n=1}^{\infty} (1 - X^n)^{-k}$ over any field $K$ of characteristic zero. -/
theorem kColorPartitionSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] (k : ℕ) :
    PowerSeries.weightedPartitionSeries K (fun _ ↦ k) = qProdSeries (fun _ ↦ (k : K)) := by
  rw [PowerSeries.weightedPartitionSeries_eq_plethysticExp, qProdSeries_def, qLogSeries_def]

/-- Direct partition-sum identity for the $k$-color partition count ($k \ge 1$):
$$p_k(n) = \sum_{\lambda \vdash n} \prod_{i=1}^n \binom{k + m_i(\lambda) - 1}{k - 1}.$$ -/
theorem kColorPartition_from_prop1 (K : Type*) [Field K] [CharZero K]
    {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ k) n) : K) =
      ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
        (Nat.choose (k + p.parts.count i - 1) (k - 1) : K) := by
  simp_rw [Combinatorics.card_coloredPartition]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Combinatorics.weightedPartitionCount_zero]
  · have hq : qFactorSeries (fun m ↦ (Combinatorics.weightedPartitionCount (fun _ ↦ k) m : K)) =
        qProdSeries (fun _ ↦ (k : K)) := by
      rw [qFactorSeries_of_zero_one _ (Combinatorics.weightedPartitionCount_zero _),
        ← PowerSeries.weightedPartitionSeries_def, kColorPartitionSeries_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    exact ascPochhammer_eval_natCast_div_factorial hk (p.parts.count i)

end KColorPartitions

/-! ### Example 5: Plane partitions -/

section PlanePartitions

/-- MacMahon's generating series $\sum_{n=0}^{\infty} PL(n) X^n$ of plane partitions equals
$\prod_{n=1}^{\infty} (1 - X^n)^{-n}$ over any field $K$ of characteristic zero. -/
theorem planePartitionSeries_eq_qProdSeries (K : Type*) [Field K] [CharZero K] :
    PlanePartition.generatingSeries K = qProdSeries (fun n ↦ (n : K)) := by
  rw [PlanePartition.generatingSeries_eq_macMahonSeries K, qProdSeries_natCast_eq_macMahonSeries K]

/-- Direct partition-sum identity for the plane partition count:
$$PL(n) = \sum_{\lambda \vdash n} \prod_{i=2}^n \binom{m_i(\lambda) + i - 1}{i - 1}.$$ -/
theorem planePartition_from_prop1 (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Nat.card {π : PlanePartition // π.volume = n} : K) =
      ∑ p : n.Partition, ∏ i ∈ Finset.Icc 2 n,
        (Nat.choose (p.parts.count i + i - 1) (i - 1) : K) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [PlanePartition.natCard_volume_zero]
  · have hq : qFactorSeries (fun m ↦ (Nat.card {π : PlanePartition // π.volume = m} : K)) =
        qProdSeries (fun i ↦ (i : K)) := by
      rw [qFactorSeries_of_zero_one _ PlanePartition.natCard_volume_zero,
        ← PlanePartition.generatingSeries_def, planePartitionSeries_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsub : Finset.Icc 2 n ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_left (by decide)
    rw [← Finset.prod_subset hsub]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi1 : 1 ≤ i := by
        rw [Finset.mem_Icc] at hi
        omega
      rw [ascPochhammer_eval_natCast_div_factorial hi1, add_comm i (p.parts.count i)]
    · intro i hi hnot
      rw [Finset.mem_Icc] at hi hnot
      have hi1 : i = 1 := by omega
      subst hi1
      simp only [Nat.cast_one]
      exact ascPochhammer_eval_one_div_factorial (p.parts.count 1)

end PlanePartitions

/-! ### Example 6: $k$-broken diamond partitions -/

section BrokenDiamondPartitions

/-- Piecewise direct partition-sum identity for the $k$-broken diamond partition count $r_k(n)$
(`brokenDiamondCount k n`), evaluating $(2)_{m_i}/m_i! = 1 + m_i$ when $i$ is even or
$i \equiv 2k + 1 \pmod{4k + 2}$ and $(3)_{m_i}/m_i! = (1 + m_i)(2 + m_i)/2$ otherwise. -/
theorem brokenDiamond_from_prop1_piecewise (K : Type*) [Field K] [CharZero K] (k n : ℕ) :
    (brokenDiamondCount k n : K) =
      ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
        if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
          ((1 + p.parts.count i : ℕ) : K)
        else
          (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hq : qFactorSeries (fun m ↦ (brokenDiamondCount k m : K)) =
        qProdSeries (fun i ↦ (brokenDiamondExponent k i : K)) := by
      rw [qFactorSeries_of_zero_one _ (brokenDiamondCount_zero k),
        ← brokenDiamondSeries_def, brokenDiamondSeries_eq_qProdSeries]
    rw [proposition_one hq hn]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [brokenDiamondExponent_apply]
    split_ifs with hcond
    · simp only [Nat.cast_ofNat]
      exact ascPochhammer_eval_two_div_factorial (p.parts.count i)
    · simp only [Nat.cast_ofNat]
      exact ascPochhammer_eval_three_div_factorial (p.parts.count i)

private lemma count_eq_zero_of_gt {n i : ℕ} (p : n.Partition) (hi : n < i) :
    p.parts.count i = 0 :=
  Multiset.count_eq_zero.mpr fun hmem ↦ by have := Nat.Partition.le_of_mem_parts hmem; omega

private lemma prod_Icc_odd_brokenDiamond {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (p : n.Partition) :
    (∏ i ∈ (Finset.Icc 1 (2 * n)).filter (fun i ↦ ¬ Even i),
      if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count i : ℕ) : K)
      else
        (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2) =
      ∏ j ∈ Finset.range n,
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) := by
  have hbij : (∏ i ∈ (Finset.Icc 1 (2 * n)).filter (fun i ↦ ¬ Even i),
      if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count i : ℕ) : K)
      else
        (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2) =
      ∏ j ∈ Finset.range n,
        if (2 * j + 1) % (4 * k + 2) = 2 * k + 1 then
          ((1 + p.parts.count (2 * j + 1) : ℕ) : K)
        else
          (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
            ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) / 2 := by
    refine Finset.prod_nbij' (fun i ↦ (i - 1) / 2) (fun j ↦ 2 * j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one j)⟩
    · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
      have := Nat.not_even_iff.mp hi.2; omega
    · intro j _; omega
    · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi
      have hne := Nat.not_even_iff.mp hi.2
      rw [show 2 * ((i - 1) / 2) + 1 = i by omega]; simp [hi.2]
  rw [hbij, ← Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun j ↦ (2 * j + 1) % (4 * k + 2) = 2 * k + 1)]
  have hspec : (∏ j ∈ (Finset.range n).filter (fun j ↦ (2 * j + 1) % (4 * k + 2) = 2 * k + 1),
      if (2 * j + 1) % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count (2 * j + 1) : ℕ) : K)
      else
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) / 2) =
      (∏ j ∈ (Finset.range n).filter (fun j ↦ (2 * j + 1) % (4 * k + 2) = 2 * k + 1),
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) / 2) *
      ∏ j ∈ Finset.range n,
        (2 / ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K)) := by
    let S := (Finset.range n).filter (fun j ↦ (4 * k + 2) * j + (2 * k + 1) ≤ 2 * n)
    let T := (Finset.range n).filter (fun j ↦ (2 * j + 1) % (4 * k + 2) = 2 * k + 1)
    have htail : (∏ j ∈ Finset.range n,
        (2 / ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K))) =
        ∏ j ∈ S, (2 / ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K)) := by
      symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
      rw [Finset.mem_filter, not_and, not_le] at hnot
      rw [count_eq_zero_of_gt p (by have := hnot hj; omega)]; norm_num
    have hbij_tail : (∏ j ∈ S,
        (2 / ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K))) =
        ∏ m ∈ T, (2 / ((2 + p.parts.count (2 * m + 1) : ℕ) : K)) := by
      refine Finset.prod_nbij' (fun j ↦ (2 * k + 1) * j + k)
        (fun m ↦ (2 * m + 1) / (4 * k + 2)) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by nlinarith [hj.2], ?_⟩
        rw [show 2 * ((2 * k + 1) * j + k) + 1 = (4 * k + 2) * j + (2 * k + 1) by ring,
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
        rw [Finset.mem_filter, Finset.mem_range]
        have hdiv := Nat.div_add_mod (2 * m + 1) (4 * k + 2); rw [hm.2] at hdiv
        exact ⟨Nat.lt_of_mul_lt_mul_left (a := 4 * k + 2) (by nlinarith [hm.1]), by omega⟩
      · intro j _
        rw [show 2 * ((2 * k + 1) * j + k) + 1 = (4 * k + 2) * j + (2 * k + 1) by ring,
          Nat.mul_add_div (by omega : 0 < 4 * k + 2),
          Nat.div_eq_of_lt (by omega : 2 * k + 1 < 4 * k + 2), add_zero]
      · intro m hm; rw [Finset.mem_filter, Finset.mem_range] at hm
        have hdiv := Nat.div_add_mod (2 * m + 1) (4 * k + 2); rw [hm.2] at hdiv; nlinarith
      · intro j _; rw [show (4 * k + 2) * j + (2 * k + 1) = 2 * ((2 * k + 1) * j + k) + 1 by ring]
    change (∏ m ∈ T, _) = (∏ m ∈ T, _) * _
    rw [htail, hbij_tail, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm_mod : (2 * m + 1) % (4 * k + 2) = 2 * k + 1 := (Finset.mem_filter.mp hm).2
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mod h]
    have hne0 : ((2 + p.parts.count (2 * m + 1) : ℕ) : K) ≠ 0 := by
      exact_mod_cast (by omega : 2 + p.parts.count (2 * m + 1) ≠ 0)
    field_simp [hne0]
  rw [hspec, mul_right_comm]
  have hrest : (∏ j ∈ (Finset.range n).filter (fun j ↦ ¬ (2 * j + 1) % (4 * k + 2) = 2 * k + 1),
      if (2 * j + 1) % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count (2 * j + 1) : ℕ) : K)
      else
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) / 2) =
      ∏ j ∈ (Finset.range n).filter (fun j ↦ ¬ (2 * j + 1) % (4 * k + 2) = 2 * k + 1),
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K)) / 2 :=
    Finset.prod_congr rfl fun _ hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hj).2
  rw [hrest, Finset.prod_filter_mul_prod_filter_not (Finset.range n)
    (fun j ↦ (2 * j + 1) % (4 * k + 2) = 2 * k + 1), ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

private lemma prod_Icc_even_brokenDiamond {K : Type*} [Field K]
    (k n : ℕ) (p : n.Partition) :
    (∏ i ∈ (Finset.Icc 1 (2 * n)).filter Even,
      if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count i : ℕ) : K)
      else
        (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2) =
      ∏ j ∈ Finset.range n, ((1 + p.parts.count (2 * j + 2) : ℕ) : K) := by
  refine Finset.prod_nbij' (fun i ↦ i / 2 - 1) (fun j ↦ 2 * j + 2) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩,
      even_two_mul _ |> fun h ↦ by simpa [Nat.mul_add] using h.add even_two⟩
  · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi; obtain ⟨m, rfl⟩ := hi.2; omega
  · intro j _; omega
  · intro i hi; rw [Finset.mem_filter, Finset.mem_Icc] at hi; obtain ⟨m, rfl⟩ := hi.2
    rw [show 2 * ((m + m) / 2 - 1) + 2 = m + m by omega,
      ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl ⟨m, rfl⟩) h]

/-- Repaired finite-range product formula for the $k$-broken diamond partition count $r_k(n)$
(`brokenDiamondCount k n`) over any field $K$ of characteristic zero:
$$r_k(n) = \sum_{\lambda \vdash n} \prod_{j=0}^{n-1}
\frac{(1 + m_{2j+1}(\lambda))(2 + m_{2j+1}(\lambda))(1 + m_{2j+2}(\lambda))}
{2 + m_{(4k+2)j + (2k+1)}(\lambda)}.$$ -/
theorem brokenDiamond_from_prop1_repaired (K : Type*) [Field K] [CharZero K] (k n : ℕ) :
    (brokenDiamondCount k n : K) =
      ∑ p : n.Partition, ∏ j ∈ Finset.range n,
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) := by
  rw [brokenDiamond_from_prop1_piecewise K k n]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 * n) := Finset.Icc_subset_Icc_right (by omega)
  have hext : (∏ i ∈ Finset.Icc 1 n,
      if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
        ((1 + p.parts.count i : ℕ) : K)
      else
        (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2) =
      ∏ i ∈ Finset.Icc 1 (2 * n),
        if Even i ∨ i % (4 * k + 2) = 2 * k + 1 then
          ((1 + p.parts.count i : ℕ) : K)
        else
          (((1 + p.parts.count i : ℕ) : K) * ((2 + p.parts.count i : ℕ) : K)) / 2 := by
    refine Finset.prod_subset hsub fun i hi hnot ↦ ?_
    rw [Finset.mem_Icc] at hi hnot
    rw [count_eq_zero_of_gt p (by omega : n < i)]; split_ifs <;> norm_num
  rw [hext, ← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 (2 * n)) Even,
    prod_Icc_even_brokenDiamond, prod_Icc_odd_brokenDiamond, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Equivalent uncancelled form of the repaired $k$-broken diamond partition product formula
retaining $(1 + m_{(4k+2)j + (2k+1)})$ in both numerator and denominator. -/
theorem brokenDiamond_from_prop1_uncancelled (K : Type*) [Field K] [CharZero K] (k n : ℕ) :
    (brokenDiamondCount k n : K) =
      ∑ p : n.Partition, ∏ j ∈ Finset.range n,
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K)) /
          (((1 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) *
            ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K)) := by
  rw [brokenDiamond_from_prop1_repaired K k n]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have hne1 : ((1 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) ≠ 0 := by
    exact_mod_cast (by omega : 1 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) ≠ 0)
  have hne2 : ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) ≠ 0 := by
    exact_mod_cast (by omega : 2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) ≠ 0)
  field_simp [hne1, hne2]

private lemma brokenDiamond_repaired_factor_eq_one_of_notMem {K : Type*} [Field K] [CharZero K]
    (k n : ℕ) (p : n.Partition) (j : ℕ) (hj : j ∉ Finset.range n) :
    (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
      ((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
      ((1 + p.parts.count (2 * j + 2) : ℕ) : K)) /
      ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) = 1 := by
  have hge : n ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
  rw [count_eq_zero_of_gt p (by omega), count_eq_zero_of_gt p (by omega),
    count_eq_zero_of_gt p (by nlinarith)]
  norm_num

/-- Multipliability of the repaired infinite-product factors for $r_k(n)$: for every partition
$p$ of $n$ and every $j \ge n$, all part multiplicities vanish and the $j$-th factor equals $1$. -/
theorem multipliable_brokenDiamond_repaired_factor {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] (k n : ℕ) (p : n.Partition) :
    Multipliable fun j : ℕ ↦
      (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
        ((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
        ((1 + p.parts.count (2 * j + 2) : ℕ) : K)) /
        ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) :=
  multipliable_of_ne_finset_one (s := Finset.range n)
    (brokenDiamond_repaired_factor_eq_one_of_notMem k n p)

/-- Topological infinite-product (`∏' j : ℕ`) formulation of the repaired partition-sum formula for
the $k$-broken diamond partition count $r_k(n)$ over any Hausdorff topological field $K$ of
characteristic zero. -/
theorem brokenDiamond_from_prop1_repaired_tprod (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [T2Space K] (k n : ℕ) :
    (brokenDiamondCount k n : K) =
      ∑ p : n.Partition, ∏' j : ℕ,
        (((1 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * k + 2) * j + (2 * k + 1)) : ℕ) : K) := by
  rw [brokenDiamond_from_prop1_repaired K k n]
  exact Finset.sum_congr rfl fun p _ ↦
    (hasProd_prod_of_ne_finset_one (s := Finset.range n)
      (brokenDiamond_repaired_factor_eq_one_of_notMem k n p)).tprod_eq.symm

/-- Counterexample at $k = 1, n = 1$ to the printed product formula for $r_k(n)$ omitting the
factor $(1 + m_{2j+1})$: the finite-support product evaluates to $3 / 2$, whereas the true
$1$-broken diamond partition count is $r_1(1) = 3$. -/
theorem broken_diamond_source_formula_counterexample {K : Type*} [Field K] [CharZero K] :
    (∑ p : (1 : ℕ).Partition, ∏ j ∈ Finset.range 1,
      (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
        ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
        ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
        ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) = (3 / 2 : K) ∧
      (brokenDiamondCount 1 1 : K) = 3 ∧
      (∑ p : (1 : ℕ).Partition, ∏ j ∈ Finset.range 1,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) ≠
        (brokenDiamondCount 1 1 : K) := by
  have hprinted :
      (∑ p : (1 : ℕ).Partition, ∏ j ∈ Finset.range 1,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) = (3 / 2 : K) := by
    rw [Fintype.sum_unique, Finset.prod_range_one]
    have hc1 : (default : (1 : ℕ).Partition).parts.count 1 = 1 := rfl
    have hc2 : (default : (1 : ℕ).Partition).parts.count 2 = 0 := rfl
    have hc3 : (default : (1 : ℕ).Partition).parts.count 3 = 0 := rfl
    simp only [mul_zero, zero_add]; rw [hc1, hc2, hc3]; norm_num
  have htrue : (brokenDiamondCount 1 1 : K) = 3 := by simp
  refine ⟨hprinted, htrue, ?_⟩
  rw [hprinted, htrue]; norm_num

private lemma printed_factor_one_one_eq_one_of_notMem {K : Type*} [Field K] [CharZero K]
    (p : (1 : ℕ).Partition) (j : ℕ) (hj : j ∉ Finset.range 1) :
    (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
      ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
      ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
      ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K) = 1 := by
  have hge : 1 ≤ j := Nat.not_lt.mp (Finset.mem_range.not.mp hj)
  rw [count_eq_zero_of_gt p (by omega), count_eq_zero_of_gt p (by omega),
    count_eq_zero_of_gt p (by omega)]
  norm_num

/-- Topological infinite-product (`∏' j : ℕ`) counterexample at $k = 1, n = 1$: the printed infinite
product is multipliable and converges to $3 / 2$, whereas `(brokenDiamondCount 1 1 : K) = 3`. -/
theorem broken_diamond_source_formula_counterexample_tprod {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] [T2Space K] :
    (∀ p : (1 : ℕ).Partition,
      Multipliable fun j : ℕ ↦
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) ∧
      (∑ p : (1 : ℕ).Partition, ∏' j : ℕ,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) = (3 / 2 : K) ∧
      (brokenDiamondCount 1 1 : K) = 3 ∧
      (∑ p : (1 : ℕ).Partition, ∏' j : ℕ,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) ≠
        (brokenDiamondCount 1 1 : K) := by
  have hsum_eq :
      (∑ p : (1 : ℕ).Partition, ∏' j : ℕ,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) =
      ∑ p : (1 : ℕ).Partition, ∏ j ∈ Finset.range 1,
        (((2 + p.parts.count (2 * j + 1) : ℕ) : K) *
          ((1 + p.parts.count (2 * j + 2) : ℕ) : K) *
          ((1 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K)) /
          ((2 + p.parts.count ((4 * 1 + 2) * j + (2 * 1 + 1)) : ℕ) : K) :=
    Finset.sum_congr rfl fun p _ ↦
      (hasProd_prod_of_ne_finset_one (s := Finset.range 1)
        (printed_factor_one_one_eq_one_of_notMem p)).tprod_eq
  obtain ⟨hfin, hcnt, hne⟩ := broken_diamond_source_formula_counterexample (K := K)
  exact ⟨fun p ↦ multipliable_of_ne_finset_one (s := Finset.range 1)
      (printed_factor_one_one_eq_one_of_notMem p),
    hsum_eq.trans hfin, hcnt, hsum_eq ▸ hne⟩

end BrokenDiamondPartitions

/-! ### Non-vacuity witness over $\mathbb{Q}$ -/

section Witness

/-- Non-vacuity witness over $\mathbb{Q}$ verifying concrete initial partition counts across all
six examples: $p(3) = 3$, $p_{\mathrm{Odd}}(3) = 2$, $\overline{p}(2) = 4$, $p_2(2) = 5$,
$PL(2) = 3$, $r_1(1) = 3$, and $r_1(2) = 8$. -/
theorem witness_section_three_rat :
    (Fintype.card (3 : ℕ).Partition : ℚ) = 3 ∧
      (Combinatorics.weightedPartitionCountOn {m : ℕ | Odd m} (fun _ ↦ 1) 3 : ℚ) = 2 ∧
      (Nat.Partition.overpartitionCount 2 : ℚ) = 4 ∧
      (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 2) : ℚ) = 5 ∧
      (Nat.card {π : PlanePartition // π.volume = 2} : ℚ) = 3 ∧
      (brokenDiamondCount 1 1 : ℚ) = 3 ∧
      (brokenDiamondCount 1 2 : ℚ) = 8 := by
  have hp3 : (Fintype.card (3 : ℕ).Partition : ℚ) = 3 := by
    rw [← Combinatorics.weightedPartitionCount_const_one,
      ← Combinatorics.weightedPartitionCompute_eq]; decide
  have hodd3 : (Combinatorics.weightedPartitionCountOn {m : ℕ | Odd m} (fun _ ↦ 1) 3 : ℚ) = 2 := by
    have hcomp : Combinatorics.weightedPartitionCountOn {m : ℕ | Odd m} (fun _ ↦ 1) 3 =
        Combinatorics.weightedPartitionCompute (fun m ↦ if m % 2 = 1 then 1 else 0) 3 := by
      rw [Combinatorics.weightedPartitionCompute_eq, Combinatorics.weightedPartitionCountOn_def]
      exact Combinatorics.weightedPartitionCount_congr fun m _ _ ↦ by
        simp [Set.indicator, Nat.odd_iff]
    rw [hcomp]; decide
  have hop2 : (Nat.Partition.overpartitionCount 2 : ℚ) = 4 := by
    rw [Nat.Partition.overpartitionCount_two]; norm_num
  have hcol2 : (Fintype.card (Combinatorics.ColoredPartition (fun _ ↦ 2) 2) : ℚ) = 5 := by
    rw [Combinatorics.card_coloredPartition, Combinatorics.weightedPartitionCount_two]; norm_num
  have hpl2 : (Nat.card {π : PlanePartition // π.volume = 2} : ℚ) = 3 := by
    rw [PlanePartition.natCard_volume_two]; norm_num
  exact ⟨hp3, hodd3, hop2, hcol2, hpl2, by simp, by simp⟩

end Witness

end Papers.arxiv_2501_18744
