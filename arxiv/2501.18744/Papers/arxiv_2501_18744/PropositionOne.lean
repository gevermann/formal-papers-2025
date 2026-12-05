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

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Papers.arxiv_2501_18744.PowerSeriesProduct

/-!
# Fine's Partition-Product Theorem and Proposition 1.1

This module formalizes the sharp form of N. J. Fine's infinite-product partition expansion theorem,
a concrete counterexample demonstrating that the unit constant-term assumption is essential, and
the direct partition-sum formula for coefficients $r(n)$ of a formal $q$-factorization
$$1 + \sum_{n=1}^{\infty} r(n)\, q^n = \prod_{n=1}^{\infty} \frac{1}{(1 - q^n)^{a_n}}$$
in terms of rising factorials $(a_j)_k / k!$ and multichoose coefficients.

## Main declarations

- `Papers.arxiv_2501_18744.eval_ascPochhammer_eq_prod`,
  `Papers.arxiv_2501_18744.eval_ascPochhammer_div_factorial_eq_multichoose`,
  `Papers.arxiv_2501_18744.ascPochhammer_eval_zero_div_factorial`: rising-factorial evaluation,
  `Ring.multichoose` identification, and specialization at $a = 0$.
- `Papers.arxiv_2501_18744.prod_toFinsupp_parts_eq_prod_toFinset`,
  `Papers.arxiv_2501_18744.prod_toFinset_parts_eq_prod_Icc`,
  `Papers.arxiv_2501_18744.prod_toFinsupp_parts_eq_prod_Icc`: bridges between `Finsupp.prod` on
  `p.parts.toFinsupp`, finite products over `p.parts.toFinset`, and finite products over
  `Finset.Icc 1 n`.
- `Papers.arxiv_2501_18744.fine_theorem_counterexample_not_multipliable`,
  `Papers.arxiv_2501_18744.fine_theorem_counterexample_coeff_zero_ne`: counterexamples on
  $\mathbb{R}\llbracket X \rrbracket$ via $\psi_j(q) = 2$ showing that Fine's theorem fails
  without the unit constant-term hypothesis $C_j(0) = 1$.
- `Papers.arxiv_2501_18744.coeff_prod_expand_eq_coeff_genFun`,
  `Papers.arxiv_2501_18744.coeff_prod_expand_eq_sum_partition`,
  `Papers.arxiv_2501_18744.coeff_prod_expand_eq_sum_partition_toFinset`,
  `Papers.arxiv_2501_18744.hasProd_expand_eq_genFun`,
  `Papers.arxiv_2501_18744.multipliable_expand_of_constantCoeff_eq_one`,
  `Papers.arxiv_2501_18744.tprod_expand_eq_genFun`,
  `Papers.arxiv_2501_18744.coeff_tprod_expand_eq_sum_partition`: sharp algebraic finite-cutoff
  and topological forms of Fine's theorem under `∀ j, 1 ≤ j → constantCoeff (ψ j) = 1`.
- `Papers.arxiv_2501_18744.qProdSeries_eq_genFun`,
  `Papers.arxiv_2501_18744.coeff_qProdSeries_eq_sum_partition`,
  `Papers.arxiv_2501_18744.coeff_qProdSeries_eq_sum_partition_multichoose`,
  `Papers.arxiv_2501_18744.coeff_qFactorSeries_eq_sum_partition`,
  `Papers.arxiv_2501_18744.proposition_one`, `Papers.arxiv_2501_18744.proposition_one_div_prod`,
  `Papers.arxiv_2501_18744.proposition_one_of_mk`,
  `Papers.arxiv_2501_18744.proposition_one_toFinset`: direct partition-sum formulas expressing
  `r n` and `coeff n (qProdSeries a)` in terms of rising factorials and `Ring.multichoose`.
- `Papers.arxiv_2501_18744.witness_proposition_one_half_real`: non-vacuity witness over
  $\mathbb{R}$ with $a_n = 1/2$, verifying $r(1) = 1/2$ and $r(2) = 7/8$.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron,
*"On the $q$-factorization of power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`:
- Section 2, Theorem `[Fine]` (lines 142–146):
  `coeff_prod_expand_eq_coeff_genFun`, `coeff_prod_expand_eq_sum_partition`,
  `coeff_prod_expand_eq_sum_partition_toFinset`, `hasProd_expand_eq_genFun`,
  `multipliable_expand_of_constantCoeff_eq_one`, `tprod_expand_eq_genFun`,
  `coeff_tprod_expand_eq_sum_partition`.
- Section 1, Proposition `\label{thm1}`, Eq. `\eqref{RfromA}` (1.4, lines 118–126) and Section 2
  proof (lines 148–150): `qProdSeries_eq_genFun`, `coeff_qProdSeries_eq_sum_partition`,
  `coeff_qProdSeries_eq_sum_partition_multichoose`, `coeff_qFactorSeries_eq_sum_partition`,
  `proposition_one`, `proposition_one_div_prod`, `proposition_one_of_mk`,
  `proposition_one_toFinset`.

## Formalization Notes

In Section 2 (Theorem `[Fine]`, lines 142–146 of
`PowerSeriesFactorizations-Revision-2.tex`), the theorem statement omits the unit constant-term
hypothesis $C_j(0) = \psi_j(0) = 1$ for $j \ge 1$. Taking $\psi_j(q) = 2$ yields a non-multipliable
family (`fine_theorem_counterexample_not_multipliable`) and a degree-$0$ coefficient mismatch
$2^N \ne 1$ on every finite truncation $N \ge 1$ (`fine_theorem_counterexample_coeff_zero_ne`).
The sharp statements require `∀ j, 1 ≤ j → constantCoeff (ψ j) = 1`.
-/

@[expose] public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Rising factorials and partition-product bridges -/

section RisingFactorialAndPartition

/-- Rising factorial evaluation `(ascPochhammer R k).eval a` equals the product
$\prod_{i=0}^{k-1} (a + i)$. -/
theorem eval_ascPochhammer_eq_prod {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    (ascPochhammer R k).eval a = ∏ i ∈ Finset.range k, (a + (i : R)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-- Over a characteristic-zero division semiring $K$, $(a)_k / k! = \mathrm{multichoose}\; a\; k$.
-/
theorem eval_ascPochhammer_div_factorial_eq_multichoose {K : Type*} [DivisionSemiring K]
    [CharZero K] (a : K) (k : ℕ) :
    (ascPochhammer K k).eval a / (k.factorial : K) = Ring.multichoose a k := by
  have hk : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [div_eq_iff hk, ← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul,
    (Nat.cast_commute k.factorial (Ring.multichoose a k)).eq]

/-- Specialization of $(a)_k / k!$ at $a = 0$: equals `1` for $k = 0$ and `0` for $k \ge 1$. -/
theorem ascPochhammer_eval_zero_div_factorial {K : Type*} [DivisionSemiring K] (k : ℕ) :
    (ascPochhammer K k).eval 0 / (k.factorial : K) = if k = 0 then 1 else 0 := by
  rw [_root_.ascPochhammer_eval_zero]
  split_ifs with hk <;> simp [hk]

/-- `p.parts.toFinsupp.prod f` as a finite product over the distinct parts `p.parts.toFinset`. -/
theorem prod_toFinsupp_parts_eq_prod_toFinset {R : Type*} [CommMonoid R]
    {n : ℕ} (p : n.Partition) (f : ℕ → ℕ → R) :
    p.parts.toFinsupp.prod f = ∏ i ∈ p.parts.toFinset, f i (p.parts.count i) := by
  simp [Finsupp.prod]

/-- Extending the product over `p.parts.toFinset` to `Finset.Icc 1 n` when $f(i, 0) = 1$. -/
theorem prod_toFinset_parts_eq_prod_Icc {R : Type*} [CommMonoid R]
    {n : ℕ} (p : n.Partition) {f : ℕ → ℕ → R}
    (hf : ∀ i, 1 ≤ i → i ≤ n → f i 0 = 1) :
    ∏ i ∈ p.parts.toFinset, f i (p.parts.count i) =
      ∏ i ∈ Finset.Icc 1 n, f i (p.parts.count i) := by
  refine Finset.prod_subset ?_ fun i hi hnot ↦ ?_
  · intro i hi
    rw [Multiset.mem_toFinset] at hi
    exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩
  · rw [Multiset.mem_toFinset] at hnot
    rw [Finset.mem_Icc] at hi
    rw [Multiset.count_eq_zero_of_notMem hnot, hf i hi.1 hi.2]

/-- Extending `p.parts.toFinsupp.prod f` to `Finset.Icc 1 n` when $f(i, 0) = 1$. -/
theorem prod_toFinsupp_parts_eq_prod_Icc {R : Type*} [CommMonoid R]
    {n : ℕ} (p : n.Partition) {f : ℕ → ℕ → R}
    (hf : ∀ i, 1 ≤ i → i ≤ n → f i 0 = 1) :
    p.parts.toFinsupp.prod f = ∏ i ∈ Finset.Icc 1 n, f i (p.parts.count i) :=
  (prod_toFinsupp_parts_eq_prod_toFinset p f).trans (prod_toFinset_parts_eq_prod_Icc p hf)

end RisingFactorialAndPartition

/-! ### Section 2: Fine's Theorem and unit constant-term counterexamples -/

section FinesTheorem

/-- Counterexample to Fine's theorem without the unit constant-term hypothesis: for the constant
family $\psi_j(X) = 2 \in \mathbb{R}\llbracket X \rrbracket$, the product
$\prod_{j \ge 1} \psi_j(X^j)$ fails to be multipliable in the coefficientwise topology. -/
theorem fine_theorem_counterexample_not_multipliable :
    let ψ : ℕ → ℝ⟦X⟧ := fun _ ↦ C (2 : ℝ)
    ¬ Multipliable (fun j : ℕ ↦ expand (j + 1) j.succ_ne_zero (ψ (j + 1))) := by
  intro ψ hm
  have hconst :
      Multipliable (fun j : ℕ ↦ constantCoeff (expand (j + 1) j.succ_ne_zero (ψ (j + 1)))) :=
    hm.map (constantCoeff : ℝ⟦X⟧ →+* ℝ).toMonoidHom (WithPiTopology.continuous_constantCoeff ℝ)
  have htwo : Multipliable (fun _ : ℕ ↦ (2 : ℝ)) := by
    refine hconst.congr fun j ↦ ?_
    simp [ψ]
  have htend_nhds : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) Filter.atTop
      (nhds (∏' _ : ℕ, (2 : ℝ))) := by
    simpa [Finset.prod_const, Finset.card_range] using htwo.tendsto_prod_tprod_nat
  have htend_top : Filter.Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact not_tendsto_atTop_of_tendsto_nhds htend_nhds htend_top

/-- Counterexample to Fine's theorem without $C_j(0) = 1$: on any finite truncation $N \ge 1$ of
$\psi_j(X) = 2$, the degree-$0$ coefficient is $2^N$ while the partition generating series has
degree-$0$ coefficient $1$. -/
theorem fine_theorem_counterexample_coeff_zero_ne {N : ℕ} (hN : 1 ≤ N) :
    let ψ : ℕ → ℝ⟦X⟧ := fun _ ↦ C (2 : ℝ)
    coeff 0 (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) = (2 : ℝ) ^ N ∧
      coeff 0 (Nat.Partition.genFun (fun j k ↦ coeff k (ψ j))) = 1 ∧
      coeff 0 (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) ≠
        coeff 0 (Nat.Partition.genFun (fun j k ↦ coeff k (ψ j))) := by
  intro ψ
  have hlhs : coeff 0 (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      (2 : ℝ) ^ N := by
    simp [ψ, coeff_zero_eq_constantCoeff_apply]
  have hrhs : coeff 0 (Nat.Partition.genFun (fun j k ↦ coeff k (ψ j))) = 1 := by
    simp [Nat.Partition.coeff_genFun]
  have hne : (2 : ℝ) ^ N ≠ 1 := by
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
    linarith
  exact ⟨hlhs, hrhs, by rw [hlhs, hrhs]; exact hne⟩

private lemma expand_eq_one_add_tsum_genFun {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (ψ : ℕ → R⟦X⟧) (j : ℕ) (hψ : constantCoeff (ψ (j + 1)) = 1) :
    expand (j + 1) j.succ_ne_zero (ψ (j + 1)) =
      (1 : R⟦X⟧) + ∑' k : ℕ, coeff (k + 1) (ψ (j + 1)) • X ^ ((j + 1) * (k + 1)) := by
  ext m
  have hsum := Nat.Partition.summable_genFun_term (fun a b ↦ coeff b (ψ a)) j
  rw [coeff_expand, map_add, hsum.map_tsum _ (WithPiTopology.continuous_coeff R m)]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [dvd_zero, ite_true, Nat.zero_div]
    rw [coeff_zero_eq_constantCoeff_apply, hψ, coeff_zero_eq_constantCoeff_apply, map_one,
      tsum_congr fun k ↦ ?_, tsum_zero, add_zero]
    rw [map_smul, coeff_X_pow,
      ite_eq_right (Nat.mul_ne_zero j.succ_ne_zero k.succ_ne_zero).symm, smul_zero]
  · rw [coeff_one, ite_eq_right hm0, zero_add]
    split_ifs with hdvd
    · have hq0 : m / (j + 1) ≠ 0 := fun hq ↦ by
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left _ (Nat.succ_pos j)] at hq
        simp [hq] at hm0
      rw [tsum_eq_single (m / (j + 1) - 1)]
      · have hmul : (j + 1) * (m / (j + 1) - 1 + 1) = m := by
          rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0), Nat.mul_div_cancel' hdvd]
        rw [map_smul, coeff_X_pow, ite_eq_left hmul.symm, smul_eq_mul, mul_one,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hq0)]
      · intro k hk
        have hne : m ≠ (j + 1) * (k + 1) := fun heq ↦ hk <| by
          have : k + 1 = m / (j + 1) := by
            rw [heq, Nat.mul_div_cancel_left _ (Nat.succ_pos j)]
          omega
        rw [map_smul, coeff_X_pow, ite_eq_right hne, smul_zero]
    · rw [tsum_congr fun k ↦ ?_, tsum_zero]
      have hne : m ≠ (j + 1) * (k + 1) := fun heq ↦ hdvd ⟨k + 1, heq⟩
      rw [map_smul, coeff_X_pow, ite_eq_right hne, smul_zero]

/-- **Sharp algebraic Fine's theorem**: over any commutative ring $R$, if every $\psi_j$ ($j \ge 1$)
has unit constant term, then for $n \le N$ the $X^n$-coefficient of the finite product
$\prod_{j=1}^N \psi_j(X^j)$ agrees with the $X^n$-coefficient of `Nat.Partition.genFun`. -/
theorem coeff_prod_expand_eq_coeff_genFun {R : Type*} [CommRing R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      coeff n (Nat.Partition.genFun (fun j k ↦ coeff k (ψ j))) := by
  let topR : TopologicalSpace R := ⊥
  have hdisc : DiscreteTopology R := ⟨rfl⟩
  have ht2 : T2Space R := inferInstance
  let m : ℕ → ℕ+ := fun j ↦ ⟨j + 1, j.succ_pos⟩
  have hm : ∀ k : ℕ, {j : ℕ | (m j : ℕ) ≤ k}.Finite := fun k ↦
    (Finset.range k).finite_toSet.subset fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp [m] at hj
      omega
  have htprod_cutoff :
      coeff n (∏' j : ℕ, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
        coeff n (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) :=
    PowerSeries.coeff_tprod_expand hm (fun j ↦ hψ (j + 1) (Nat.succ_pos j))
      (s := Finset.range N) fun j hj ↦ Finset.mem_range.mpr (by dsimp [m] at hj; omega)
  have htprod_gen :
      (∏' j : ℕ, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
        Nat.Partition.genFun (fun j k ↦ coeff k (ψ j)) := by
    have hprod := Nat.Partition.hasProd_genFun (fun j k ↦ coeff k (ψ j))
    have hcongr : (fun j : ℕ ↦ expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
        fun j : ℕ ↦ (1 : R⟦X⟧) + ∑' k : ℕ, coeff (k + 1) (ψ (j + 1)) • X ^ ((j + 1) * (k + 1)) :=
      funext fun j ↦ expand_eq_one_add_tsum_genFun ψ j (hψ (j + 1) (Nat.succ_pos j))
    rw [hcongr]
    exact hprod.tprod_eq
  rw [← htprod_cutoff, htprod_gen]

/-- Finite-cutoff partition-sum form of Fine's theorem with products indexed over `Finset.Icc 1 n`.
-/
theorem coeff_prod_expand_eq_sum_partition {R : Type*} [CommRing R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n, coeff (p.parts.count i) (ψ i) := by
  rw [coeff_prod_expand_eq_coeff_genFun ψ hψ hn, Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ prod_toFinsupp_parts_eq_prod_Icc p fun i hi _ ↦ ?_
  rw [coeff_zero_eq_constantCoeff_apply, hψ i hi]

/-- Finite-cutoff partition-sum form of Fine's theorem with products indexed over the distinct parts
`p.parts.toFinset`. -/
theorem coeff_prod_expand_eq_sum_partition_toFinset {R : Type*} [CommRing R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1)
    {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ j ∈ Finset.range N, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      ∑ p : n.Partition, ∏ i ∈ p.parts.toFinset, coeff (p.parts.count i) (ψ i) := by
  rw [coeff_prod_expand_eq_coeff_genFun ψ hψ hn, Nat.Partition.coeff_genFun]
  exact Finset.sum_congr rfl fun p _ ↦ prod_toFinsupp_parts_eq_prod_toFinset p _

/-- Topological `HasProd` form of Fine's theorem over any topological commutative ring $R$
whenever `∀ j, 1 ≤ j → constantCoeff (ψ j) = 1`. -/
theorem hasProd_expand_eq_genFun {R : Type*} [CommRing R] [TopologicalSpace R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1) :
    HasProd (fun j : ℕ ↦ expand (j + 1) j.succ_ne_zero (ψ (j + 1)))
      (Nat.Partition.genFun (fun j k ↦ coeff k (ψ j))) := by
  let m : ℕ → ℕ+ := fun j ↦ ⟨j + 1, j.succ_pos⟩
  have hm : ∀ n : ℕ, {j : ℕ | (m j : ℕ) ≤ n}.Finite := fun n ↦
    (Finset.range n).finite_toSet.subset fun j hj ↦ by
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp [m] at hj
      omega
  have hprod :
      HasProd (fun j : ℕ ↦ expand (j + 1) j.succ_ne_zero (ψ (j + 1)))
        (mk fun n ↦ coeff n (∏ j ∈ (hm n).toFinset,
          expand (j + 1) j.succ_ne_zero (ψ (j + 1)))) :=
    PowerSeries.hasProd_expand hm (fun j ↦ hψ (j + 1) (Nat.succ_pos j))
  have hmk : (mk fun n ↦ coeff n (∏ j ∈ (hm n).toFinset,
      expand (j + 1) j.succ_ne_zero (ψ (j + 1)))) =
      Nat.Partition.genFun (fun j k ↦ coeff k (ψ j)) := by
    ext n
    rw [coeff_mk]
    have hfin : (hm n).toFinset = Finset.range n := by
      ext j
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_range]
      dsimp [m]
      omega
    rw [hfin]
    exact coeff_prod_expand_eq_coeff_genFun ψ hψ le_rfl
  rwa [hmk] at hprod

/-- Multipliability of `j ↦ expand (j + 1) _ (ψ (j + 1))` in `PowerSeries.WithPiTopology` under
unit constant terms. -/
theorem multipliable_expand_of_constantCoeff_eq_one {R : Type*} [CommRing R] [TopologicalSpace R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1) :
    Multipliable fun j : ℕ ↦ expand (j + 1) j.succ_ne_zero (ψ (j + 1)) :=
  (hasProd_expand_eq_genFun ψ hψ).multipliable

/-- Topological `tprod` form of Fine's theorem:
$\prod'_{j} \psi_{j+1}(X^{j+1}) = \mathrm{genFun}(C)$. -/
theorem tprod_expand_eq_genFun {R : Type*} [CommRing R] [TopologicalSpace R] [T2Space R]
    (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1) :
    (∏' j : ℕ, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      Nat.Partition.genFun (fun j k ↦ coeff k (ψ j)) :=
  (hasProd_expand_eq_genFun ψ hψ).tprod_eq

/-- Coefficientwise `tprod` partition-sum form of Fine's theorem. -/
theorem coeff_tprod_expand_eq_sum_partition {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (ψ : ℕ → R⟦X⟧) (hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1) (n : ℕ) :
    coeff n (∏' j : ℕ, expand (j + 1) j.succ_ne_zero (ψ (j + 1))) =
      ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n, coeff (p.parts.count i) (ψ i) := by
  rw [tprod_expand_eq_genFun ψ hψ, Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ prod_toFinsupp_parts_eq_prod_Icc p fun i hi _ ↦ ?_
  rw [coeff_zero_eq_constantCoeff_apply, hψ i hi]

end FinesTheorem

/-! ### Section 3: Proposition 1.1 (direct partition-sum formula for $q$-factorizations) -/

section PropositionOne

/-- Over any commutative $\mathbb{Q}$-algebra $A$, `qProdSeries a` equals the partition generating
series `Nat.Partition.genFun` with character $(j, k) \mapsto (k!)^{-1} (a_j)_k$. -/
theorem qProdSeries_eq_genFun {A : Type*} [CommRing A] [Algebra ℚ A] (a : ℕ → A) :
    qProdSeries a = Nat.Partition.genFun
      (fun j k ↦ algebraMap ℚ A (1 / (k.factorial : ℚ)) * (ascPochhammer A k).eval (a j)) := by
  let ψ : ℕ → A⟦X⟧ := fun j ↦ invOneSubXPowSeries (a j) 1 one_ne_zero
  have hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1 := fun j _ ↦
    constantCoeff_invOneSubXPowSeries (a j) 1 one_ne_zero
  ext n
  rw [coeff_qProdSeries_eq_coeff_prod a le_rfl]
  have hprod : (∏ m ∈ Finset.range n,
      invOneSubXPowSeries (a (m + 1)) (m + 1) (Nat.succ_ne_zero m)) =
      ∏ m ∈ Finset.range n, expand (m + 1) m.succ_ne_zero (ψ (m + 1)) :=
    Finset.prod_congr rfl fun m _ ↦ invOneSubXPowSeries_expand_one (a (m + 1)) (m + 1) _
  rw [hprod, coeff_prod_expand_eq_coeff_genFun ψ hψ le_rfl, Nat.Partition.coeff_genFun,
    Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [prod_toFinsupp_parts_eq_prod_toFinset, prod_toFinsupp_parts_eq_prod_toFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  dsimp only [ψ]
  rw [coeff_invOneSubXPowSeries_eq_ascPochhammer]
  simp only [one_dvd, ite_true, Nat.div_one, Polynomial.ascPochhammer_smeval_eq_eval]

/-- Direct partition-sum formula for `coeff n (qProdSeries a)` over any commutative
$\mathbb{Q}$-algebra $A$. -/
theorem coeff_qProdSeries_eq_sum_partition {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → A) (n : ℕ) :
    coeff n (qProdSeries a) = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      algebraMap ℚ A (1 / ((p.parts.count i).factorial : ℚ)) *
        (ascPochhammer A (p.parts.count i)).eval (a i) := by
  rw [qProdSeries_eq_genFun a, Nat.Partition.coeff_genFun]
  refine Finset.sum_congr rfl fun p _ ↦ prod_toFinsupp_parts_eq_prod_Icc p fun i _ _ ↦ ?_
  simp

/-- Direct partition-sum formula for `coeff n (qProdSeries a)` in terms of `Ring.multichoose`
when $A$ is a binomial ring. -/
theorem coeff_qProdSeries_eq_sum_partition_multichoose {A : Type*} [CommRing A] [Algebra ℚ A]
    [BinomialRing A] (a : ℕ → A) (n : ℕ) :
    coeff n (qProdSeries a) = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      Ring.multichoose (a i) (p.parts.count i) := by
  rw [coeff_qProdSeries_eq_sum_partition a n]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  have hc := coeff_invOneSubXPowSeries_eq_ascPochhammer (a i) 1 one_ne_zero (p.parts.count i)
  rw [coeff_invOneSubXPowSeries_one] at hc
  simp only [one_dvd, ite_true, Nat.div_one, Polynomial.ascPochhammer_smeval_eq_eval] at hc
  exact hc.symm

/-- Coefficient formula for `qFactorSeries r = qProdSeries a` over a characteristic-zero field $K$,
valid for all $n \in \mathbb{N}$. -/
theorem coeff_qFactorSeries_eq_sum_partition {K : Type*} [Field K] [CharZero K]
    {r a : ℕ → K} (h : qFactorSeries r = qProdSeries a) (n : ℕ) :
    coeff n (qFactorSeries r) = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      (ascPochhammer K (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : K) := by
  rw [h, coeff_qProdSeries_eq_sum_partition_multichoose]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  exact (eval_ascPochhammer_div_factorial_eq_multichoose (a i) (p.parts.count i)).symm

/-- Direct formula for $r(n)$ ($n \ge 1$) when
$1 + \sum_{n=1}^{\infty} r(n) X^n = \prod_{n=1}^{\infty} (1 - X^n)^{-a_n}$ over a
characteristic-zero field $K$:
$$r(n) = \sum_{\lambda \vdash n} \prod_{i=1}^n \frac{(a_i)_{m_i(\lambda)}}{m_i(\lambda)!}.$$ -/
theorem proposition_one {K : Type*} [Field K] [CharZero K]
    {r a : ℕ → K} (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    r n = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      (ascPochhammer K (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : K) := by
  have hc := coeff_qFactorSeries_eq_sum_partition h n
  rwa [coeff_qFactorSeries, ite_eq_right (Nat.pos_iff_ne_zero.mp hn)] at hc

/-- Single-fraction form of the direct formula for $r(n)$ ($n \ge 1$) over a characteristic-zero
field $K$, writing the inner summand as
$\bigl(\prod_{i=1}^n (a_i)_{m_i(\lambda)}\bigr) / \bigl(\prod_{i=1}^n m_i(\lambda)!\bigr)$. -/
theorem proposition_one_div_prod {K : Type*} [Field K] [CharZero K]
    {r a : ℕ → K} (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    r n = ∑ p : n.Partition,
      (∏ i ∈ Finset.Icc 1 n, (ascPochhammer K (p.parts.count i)).eval (a i)) /
        ∏ i ∈ Finset.Icc 1 n, ((p.parts.count i).factorial : K) := by
  rw [proposition_one h hn]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.prod_div_distrib _ _

/-- Direct formula for $r(n)$ when the formal relation is written as `mk r = qProdSeries a`, valid
for all $n \in \mathbb{N}$ (including $n = 0$). -/
theorem proposition_one_of_mk {K : Type*} [Field K] [CharZero K]
    {r a : ℕ → K} (h : mk r = qProdSeries a) (n : ℕ) :
    r n = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      (ascPochhammer K (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : K) := by
  have hr0 : r 0 = 1 := by
    have h0 := congrArg (coeff 0) h
    simpa [coeff_zero_eq_constantCoeff_apply] using h0
  have hmk : mk r = qFactorSeries r := by
    ext k
    rcases k with _ | k <;> simp [hr0]
  have hc := coeff_qFactorSeries_eq_sum_partition (hmk.symm.trans h) n
  rwa [← hmk, coeff_mk] at hc

/-- Distinct-parts product form of the direct formula for $r(n)$ ($n \ge 1$) over a
characteristic-zero field $K$, indexing the inner product over `p.parts.toFinset`. -/
theorem proposition_one_toFinset {K : Type*} [Field K] [CharZero K]
    {r a : ℕ → K} (h : qFactorSeries r = qProdSeries a) {n : ℕ} (hn : 1 ≤ n) :
    r n = ∑ p : n.Partition, ∏ i ∈ p.parts.toFinset,
      (ascPochhammer K (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : K) := by
  rw [proposition_one h hn]
  refine Finset.sum_congr rfl fun p _ ↦
    (prod_toFinset_parts_eq_prod_Icc p
      (f := fun i m ↦ (ascPochhammer K m).eval (a i) / (m.factorial : K))
      fun i _ _ ↦ by simp).symm

end PropositionOne

/-! ### Non-vacuity witness -/

section Witness

private lemma partition_two_univ :
    let p₁ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let p₂ : (2 : ℕ).Partition := ⟨{1, 1}, by simp, by decide⟩
    p₁ ≠ p₂ ∧ (Finset.univ : Finset (2 : ℕ).Partition) = {p₁, p₂} := by
  let p₁ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
  let p₂ : (2 : ℕ).Partition := ⟨{1, 1}, by simp, by decide⟩
  have hpne : p₁ ≠ p₂ := by
    intro heq
    have h2 : (2 : ℕ) ∈ p₁.parts := by simp [p₁]
    rw [heq] at h2
    simp [p₂] at h2
  refine ⟨hpne, ?_⟩
  ext p
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hsum : ∑ i ∈ Finset.Icc 1 2, p.parts.count i * i = 2 := by
    have hsub : p.parts.toFinset ⊆ Finset.Icc 1 2 := fun i hi ↦ by
      rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, Nat.Partition.le_of_mem_parts hi⟩
    calc ∑ i ∈ Finset.Icc 1 2, p.parts.count i * i
        = ∑ i ∈ p.parts.toFinset, p.parts.count i * i :=
          (Finset.sum_subset hsub fun i _ hi ↦ by
            rw [Multiset.mem_toFinset] at hi
            simp [Multiset.count_eq_zero_of_notMem hi]).symm
      _ = p.parts.sum := by
          simp_rw [← smul_eq_mul]
          rw [← Finset.sum_multiset_count]
      _ = 2 := p.parts_sum
  rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hsum
  have hc : p.parts.count 1 + p.parts.count 2 * 2 = 2 := by simpa using hsum
  have hc2 : p.parts.count 2 = 0 ∨ p.parts.count 2 = 1 := by omega
  rcases hc2 with h2 | h2
  · right
    have h1 : p.parts.count 1 = 2 := by omega
    ext x
    rcases eq_or_ne x 1 with rfl | hx1
    · simp [h1]
    · rcases eq_or_ne x 2 with rfl | hx2
      · simp [h2]
      · have hnot : x ∉ p.parts := fun hx ↦ by
          have hpos := p.parts_pos hx
          have hle := Nat.Partition.le_of_mem_parts hx
          omega
        simp [hx1, Multiset.count_eq_zero_of_notMem hnot]
  · left
    have h1 : p.parts.count 1 = 0 := by omega
    ext x
    rcases eq_or_ne x 2 with rfl | hx2
    · simp [h2]
    · rcases eq_or_ne x 1 with rfl | hx1
      · simp [h1]
      · have hnot : x ∉ p.parts := fun hx ↦ by
          have hpos := p.parts_pos hx
          have hle := Nat.Partition.le_of_mem_parts hx
          omega
        simp [hx2, Multiset.count_eq_zero_of_notMem hnot]

/-- Non-vacuity witness over $\mathbb{R}$ with $a_n = 1/2$: verifies
`qFactorSeries r = qProdSeries a` and explicitly evaluates `proposition_one` at $n = 1$
($r(1) = 1/2$) and $n = 2$ ($r(2) = 7/8$). -/
theorem witness_proposition_one_half_real :
    let a : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let r : ℕ → ℝ := fun n ↦ coeff n (qProdSeries a)
    qFactorSeries r = qProdSeries a ∧
      (∑ p : (1 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 1,
        (ascPochhammer ℝ (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : ℝ)) =
          1 / 2 ∧
      (∑ p : (2 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 2,
        (ascPochhammer ℝ (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : ℝ)) =
          7 / 8 ∧
      r 1 = 1 / 2 ∧ r 2 = 7 / 8 := by
  intro a r
  have hEq : qFactorSeries r = qProdSeries a := by
    ext n
    rcases n with _ | n <;> simp [r]
  have hsum1 :
      (∑ p : (1 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 1,
        (ascPochhammer ℝ (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : ℝ)) =
          1 / 2 := by
    rw [Fintype.sum_unique]
    simp [a, Finset.Icc_self]
  have hsum2 :
      (∑ p : (2 : ℕ).Partition, ∏ i ∈ Finset.Icc 1 2,
        (ascPochhammer ℝ (p.parts.count i)).eval (a i) / ((p.parts.count i).factorial : ℝ)) =
          7 / 8 := by
    obtain ⟨hpne, huniv⟩ := partition_two_univ
    let p₁ : (2 : ℕ).Partition := Nat.Partition.indiscrete 2
    let p₂ : (2 : ℕ).Partition := ⟨{1, 1}, by simp, by decide⟩
    change ∑ p ∈ (Finset.univ : Finset (2 : ℕ).Partition), _ = 7 / 8
    rw [huniv, Finset.sum_pair hpne]
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    have hc11 : p₁.parts.count 1 = 0 := by simp [p₁]
    have hc12 : p₁.parts.count 2 = 1 := by simp [p₁]
    have hc21 : p₂.parts.count 1 = 2 := by simp [p₂]
    have hc22 : p₂.parts.count 2 = 0 := by simp [p₂]
    rw [hc11, hc12, hc21, hc22]
    simp only [ascPochhammer_zero, ascPochhammer_succ_right,
      Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_natCast, Nat.cast_one, Nat.factorial_zero, Nat.factorial_one,
      Nat.factorial_two, a]
    norm_num
  have hr1 : r 1 = 1 / 2 := (proposition_one hEq le_rfl).trans hsum1
  have hr2 : r 2 = 7 / 8 := (proposition_one hEq (by norm_num : 1 ≤ 2)).trans hsum2
  exact ⟨hEq, hsum1, hsum2, hr1, hr2⟩

end Witness

end Papers.arxiv_2501_18744
