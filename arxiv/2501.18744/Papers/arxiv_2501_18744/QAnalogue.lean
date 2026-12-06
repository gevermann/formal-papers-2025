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
public import Papers.arxiv_2501_18744.AnalyticConvergence
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Analysis.QCalculus.QBinomial

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Topology.Algebra.Polynomial

/-!
# A $q$-Analogue of $r(n)$ and Its Infinite-Product Generating Function

This module formalizes the Gaussian-binomial $q$-analogue $r_q(n)$ of the partition-sum
coefficients $r(n)$ associated with nonnegative integer exponents $a_n \in \mathbb{N}$, its
$q \to 1$ limits recovering $(a_i)_{m_i} / m_i!$ and $r(n)$, its partition generating series, and
its formal and analytic infinite-product generating formula
$$\sum_{n=0}^{\infty} r_q(n)\, z^n = \prod_{n=1}^{\infty} \frac{1}{(z^n; q)_{a_n}}$$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_18744.qAnalogCoeff`, `Papers.arxiv_2501_18744.qAnalogCoeff_def`,
  `Papers.arxiv_2501_18744.qAnalogCoeff_zero`, `Papers.arxiv_2501_18744.qAnalogCoeff_of_pos`,
  `Papers.arxiv_2501_18744.qAnalogCoeff_eq_sum_partition`,
  `Papers.arxiv_2501_18744.qAnalogCoeff_eq_sum_partition_toFinset`,
  `Papers.arxiv_2501_18744.qBinom_sub_one_add_of_pos`,
  `Papers.arxiv_2501_18744.qAnalogCoeff_congr`, `Papers.arxiv_2501_18744.map_qAnalogCoeff`.
- `Papers.arxiv_2501_18744.tendsto_qBinom_nhds_one_choose`,
  `Papers.arxiv_2501_18744.tendsto_qBinom_nhds_one`,
  `Papers.arxiv_2501_18744.tendsto_qAnalogCoeff_nhds_one`,
  `Papers.arxiv_2501_18744.tendsto_qAnalogCoeff_nhds_one_of_qFactorSeries`.
- `Papers.arxiv_2501_18744.mk_qAnalogCoeff_eq_genFun`,
  `Papers.arxiv_2501_18744.tsum_qAnalogCoeff_mul_pow_eq_tsum_partition`,
  `Papers.arxiv_2501_18744.tsum_qAnalogCoeff_mul_pow_eq_tsum_sigma`.
- `Papers.arxiv_2501_18744.mk_qBinom_mul_qPochhammer_eq_one`,
  `Papers.arxiv_2501_18744.tprod_inv_qPochhammer_eq_mk_qAnalogCoeff`,
  `Papers.arxiv_2501_18744.theorem_six_one_complex`,
  `Papers.arxiv_2501_18744.theorem_six_one_real`,
  `Papers.arxiv_2501_18744.theorem_six_one_proof_subst_typo_counterexample`,
  `Papers.arxiv_2501_18744.witness_qAnalog_complex`,
  `Papers.arxiv_2501_18744.witness_qAnalog_two_complex`.

## Source correspondence

Anchored to Robert Schneider, Andrew V. Sills, and Hunter Waldron, *"On the $q$-factorization of
power series"* (arXiv:2501.18744v2),
`PowerSeriesFactorizations-Revision-2.tex`, Section 6 (lines
421–451): $q \to 1$ limits (`tendsto_qBinom_nhds_one`, `tendsto_qAnalogCoeff_nhds_one`), Eq. (6.1)
(`mk_qAnalogCoeff_eq_genFun`, `tsum_qAnalogCoeff_mul_pow_eq_tsum_sigma`), and Theorem 6.1 with Eq.
(6.2) (`mk_qBinom_mul_qPochhammer_eq_one`, `tprod_inv_qPochhammer_eq_mk_qAnalogCoeff`,
`theorem_six_one_complex`, `theorem_six_one_real`). Writing `a i + m_i - 1` agrees with
`a i - 1 + m_i` for $a_i \ge 1$ while avoiding $\mathbb{N}$-subtraction truncation at $a_i = 0$.

## Formalization Notes

1. In Section 6 (`PowerSeriesFactorizations-Revision-2.tex:423–443`, Theorem 6.1), the statement
   writes $a_n \ge 0$ while forming Gaussian binomial coefficients $\binom{a_i - 1 + m_i}{m_i}_q$
   and finite $q$-Pochhammer symbols $(z^n; q)_{a_n}$ (cf. Section 7, Question 5), and defines
   $r_q(n)$ for $|q| < 1$. Accordingly, `qAnalogCoeff` and Theorem 6.1 explicitly type the exponent
   sequence as `a : ℕ → ℕ` and state analytic convergence on
   $\lVert q \rVert < 1, \lVert z \rVert < 1$.
2. In the proof of Theorem 6.1 (`PowerSeriesFactorizations-Revision-2.tex:450`), the text prints
   the substitution $z \mapsto z^{a_n} q^{-1}$ into
   $\sum_{k=0}^{\infty} (qz)^k \binom{a - 1 + k}{k}_q = (qz; q)_a^{-1}$ instead of
   $z \mapsto z^n q^{-1}$: at $n = 1$, $a_1 = 2$, $q = z = 1/2$, the printed substitution produces
   $(z^{a_1}; q)_{a_1} = 21/32 \ne 3/8 = (z^1; q)_{a_1}$
   (`theorem_six_one_proof_subst_typo_counterexample`).
-/

public section

namespace Papers.arxiv_2501_18744

open PowerSeries

open scoped BigOperators PowerSeries PowerSeries.WithPiTopology

/-! ### Section 1: Definition and algebraic API of $r_q(n)$ -/

section Definition

/-- The Gaussian-binomial $q$-analogue $r_q(n)$ of the partition-sum coefficient $r(n)$ for a
nonnegative integer exponent sequence `a : ℕ → ℕ` over a commutative semiring `R`. -/
def qAnalogCoeff {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (q : R) (n : ℕ) : R :=
  if n = 0 then 1
  else ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
    QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i)

/-- Explicit unfolding of `qAnalogCoeff`. -/
theorem qAnalogCoeff_def {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (q : R) (n : ℕ) :
    qAnalogCoeff a q n =
      if n = 0 then 1
      else ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
        QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i) := by rfl

/-- At $n = 0$, the $q$-analogue coefficient satisfies $r_q(0) = 1$. -/
@[simp, grind =]
theorem qAnalogCoeff_zero {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (q : R) :
    qAnalogCoeff a q 0 = 1 := by rw [qAnalogCoeff_def]; simp

/-- For $n \ge 1$, $r_q(n)$ is the partition sum of Gaussian binomial products. -/
theorem qAnalogCoeff_of_pos {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (q : R) {n : ℕ} (hn : 1 ≤ n) :
    qAnalogCoeff a q n = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i) := by
  rw [qAnalogCoeff_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp hn)]

/-- Uniform partition-sum representation of $r_q(n)$, valid for all $n \in \mathbb{N}$. -/
theorem qAnalogCoeff_eq_sum_partition {R : Type*} [CommSemiring R] (a : ℕ → ℕ) (q : R) (n : ℕ) :
    qAnalogCoeff a q n = ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
      QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [qAnalogCoeff_zero, Fintype.sum_unique]; simp
  · exact qAnalogCoeff_of_pos a q (Nat.pos_of_ne_zero hn)

/-- Distinct-parts product form of $r_q(n)$ indexed over `p.parts.toFinset` for all $n$. -/
theorem qAnalogCoeff_eq_sum_partition_toFinset {R : Type*} [CommSemiring R] (a : ℕ → ℕ)
    (q : R) (n : ℕ) :
    qAnalogCoeff a q n = ∑ p : n.Partition, ∏ i ∈ p.parts.toFinset,
      QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i) := by
  rw [qAnalogCoeff_eq_sum_partition]
  exact Finset.sum_congr rfl fun p _ ↦
    (prod_toFinset_parts_eq_prod_Icc p (f := fun i m ↦ QAnalogue.qBinom q (a i + m - 1) m)
      fun i _ _ ↦ QAnalogue.qBinom_zero_right q _).symm

/-- For $c \ge 1$, `c - 1 + k` agrees with `c + k - 1` inside `QAnalogue.qBinom`. -/
theorem qBinom_sub_one_add_of_pos {R : Type*} [Semiring R] (q : R) {c : ℕ} (hc : 1 ≤ c) (k : ℕ) :
    QAnalogue.qBinom q (c - 1 + k) k = QAnalogue.qBinom q (c + k - 1) k := by
  rw [show c - 1 + k = c + k - 1 by omega]

/-- `qAnalogCoeff a q n` depends on `a` only at indices $1 \le i \le n$ (`a 0` is unused). -/
theorem qAnalogCoeff_congr {R : Type*} [CommSemiring R] {a₁ a₂ : ℕ → ℕ} (q : R) {n : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ n → a₁ i = a₂ i) :
    qAnalogCoeff a₁ q n = qAnalogCoeff a₂ q n := by
  rw [qAnalogCoeff_eq_sum_partition, qAnalogCoeff_eq_sum_partition]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [h i hi.1 hi.2]

/-- Ring homomorphisms commute with `qAnalogCoeff`. -/
@[simp]
theorem map_qAnalogCoeff {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (a : ℕ → ℕ) (q : R) (n : ℕ) :
    f (qAnalogCoeff a q n) = qAnalogCoeff a (f q) n := by
  rw [qAnalogCoeff_eq_sum_partition, qAnalogCoeff_eq_sum_partition, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ QAnalogue.map_qBinom f q _ _

end Definition

/-! ### Section 2: Continuity and $q \to 1$ limits -/

section LimitsAtOne

private lemma choose_add_sub_one_mul_factorial (c m : ℕ) :
    Nat.choose (c + m - 1) m * m.factorial = (ascPochhammer ℕ m).eval c := by
  rcases c with _ | d
  · rcases m with _ | k
    · simp
    · rw [show 0 + (k + 1) - 1 = k by omega, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
        zero_mul, _root_.ascPochhammer_eval_zero, ite_eq_right_iff.mpr (by omega)]
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [show d + 1 + m - 1 = d + m by omega] at ih
      calc Nat.choose (d + 1 + (m + 1) - 1) (m + 1) * (m + 1).factorial
          = ((d + m + 1).choose (m + 1) * (m + 1)) * m.factorial := by
            rw [show d + 1 + (m + 1) - 1 = d + m + 1 by omega, Nat.factorial_succ]; ring
        _ = (d + m + 1) * ((d + m).choose m * m.factorial) := by
            rw [← Nat.add_one_mul_choose_eq (d + m) m]; ring
        _ = (ascPochhammer ℕ (m + 1)).eval (d + 1) := by
            rw [ih, ascPochhammer_succ_eval]; simp only [Nat.cast_id]; ring

private lemma cast_choose_add_sub_one_mul_factorial {R : Type*} [CommSemiring R] (c m : ℕ) :
    (Nat.choose (c + m - 1) m : R) * (m.factorial : R) = (ascPochhammer R m).eval (c : R) := by
  have hnat := congrArg (Nat.cast (R := R)) (choose_add_sub_one_mul_factorial c m)
  rw [Nat.cast_mul, eval_ascPochhammer_eq_prod, Nat.cast_prod] at hnat
  rw [hnat, eval_ascPochhammer_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ Nat.cast_add c i

/-- Over a characteristic-zero field $K$, $\binom{c + m - 1}{m}_1 = (c)_m / m!$. -/
theorem qBinom_one_eq_ascPochhammer_div {K : Type*} [Field K] [CharZero K] (c m : ℕ) :
    QAnalogue.qBinom (1 : K) (c + m - 1) m =
      (ascPochhammer K m).eval (c : K) / (m.factorial : K) := by
  rw [QAnalogue.qBinom_one_left, eq_div_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  exact cast_choose_add_sub_one_mul_factorial c m

/-- Over a commutative $\mathbb{Q}$-algebra $A$, $r_1(n)$ equals `[X^n] qProdSeries a`. -/
theorem qAnalogCoeff_one_eq_coeff_qProdSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    (a : ℕ → ℕ) (n : ℕ) :
    qAnalogCoeff a (1 : A) n = coeff n (qProdSeries (fun i ↦ (a i : A))) := by
  rw [qAnalogCoeff_eq_sum_partition, coeff_qProdSeries_eq_sum_partition]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  set m := p.parts.count i
  rw [QAnalogue.qBinom_one_left, ← cast_choose_add_sub_one_mul_factorial (a i) m]
  have hfac : algebraMap ℚ A (1 / (m.factorial : ℚ)) * (m.factorial : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A) m.factorial, ← map_mul,
      one_div_mul_cancel (Nat.cast_ne_zero.mpr m.factorial_ne_zero), map_one]
  calc (Nat.choose (a i + m - 1) m : A)
      = (Nat.choose (a i + m - 1) m : A) *
          (algebraMap ℚ A (1 / (m.factorial : ℚ)) * (m.factorial : A)) := by rw [hfac, mul_one]
    _ = algebraMap ℚ A (1 / (m.factorial : ℚ)) *
          ((Nat.choose (a i + m - 1) m : A) * (m.factorial : A)) := by ring

/-- Continuity of $q \mapsto \binom{n}{k}_q$ on any topological commutative semiring $R$. -/
theorem continuous_qBinom {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (n k : ℕ) :
    Continuous (fun q : R ↦ QAnalogue.qBinom q n k) := by
  rw [show (fun q : R ↦ QAnalogue.qBinom q n k) = fun q ↦ (QAnalogue.polyQBinom R n k).eval q
    from funext fun q ↦ (QAnalogue.eval_polyQBinom q n k).symm]
  exact (QAnalogue.polyQBinom R n k).continuous

/-- Continuity of $q \mapsto r_q(n)$ on any topological commutative semiring $R$. -/
theorem continuous_qAnalogCoeff {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (a : ℕ → ℕ) (n : ℕ) :
    Continuous (fun q : R ↦ qAnalogCoeff a q n) := by
  have heq : (fun q : R ↦ qAnalogCoeff a q n) =
      fun q : R ↦ ∑ p : n.Partition, ∏ i ∈ Finset.Icc 1 n,
        (QAnalogue.polyQBinom R (a i + p.parts.count i - 1) (p.parts.count i)).eval q := by
    ext q; rw [qAnalogCoeff_eq_sum_partition]
    exact Finset.sum_congr rfl fun p _ ↦
      Finset.prod_congr rfl fun i _ ↦ (QAnalogue.eval_polyQBinom q _ _).symm
  rw [heq]; fun_prop

/-- Limit $\lim_{q \to 1} \binom{n}{k}_q = \binom{n}{k}$ over a topological commutative semiring. -/
theorem tendsto_qBinom_nhds_one_choose {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [IsTopologicalSemiring R] (n k : ℕ) :
    Filter.Tendsto (fun q : R ↦ QAnalogue.qBinom q n k) (nhds 1) (nhds (Nat.choose n k : R)) := by
  simpa [QAnalogue.qBinom_one_left] using (continuous_qBinom (R := R) n k).tendsto 1

/-- Limit $\lim_{q \to 1} \binom{c + m - 1}{m}_q = (c)_m / m!$ over any topological
characteristic-zero field $K$ (including $\mathbb{C}$ and $\mathbb{R}$) for all $c, m$. -/
theorem tendsto_qBinom_nhds_one {K : Type*} [Field K] [CharZero K] [TopologicalSpace K]
    [IsTopologicalSemiring K] (c m : ℕ) :
    Filter.Tendsto (fun q : K ↦ QAnalogue.qBinom q (c + m - 1) m) (nhds 1)
      (nhds ((ascPochhammer K m).eval (c : K) / (m.factorial : K))) := by
  rw [← qBinom_one_eq_ascPochhammer_div c m]
  exact (continuous_qBinom (R := K) (c + m - 1) m).tendsto 1

/-- Limit $\lim_{q \to 1} r_q(n) = [X^n] \prod_{m \ge 1} (1 - X^m)^{-a_m}$ over any topological
commutative $\mathbb{Q}$-algebra $A$ (including $\mathbb{C}$ and $\mathbb{R}$). -/
theorem tendsto_qAnalogCoeff_nhds_one {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [IsTopologicalSemiring A] (a : ℕ → ℕ) (n : ℕ) :
    Filter.Tendsto (fun q : A ↦ qAnalogCoeff a q n) (nhds 1)
      (nhds (coeff n (qProdSeries (fun i ↦ (a i : A))))) := by
  rw [← qAnalogCoeff_one_eq_coeff_qProdSeries a n]
  exact (continuous_qAnalogCoeff (R := A) a n).tendsto 1

/-- Limit $\lim_{q \to 1} r_q(n) = r(n)$ for $n \ge 1$ whenever
`qFactorSeries r = qProdSeries (fun i ↦ (a i : A))`. -/
theorem tendsto_qAnalogCoeff_nhds_one_of_qFactorSeries {A : Type*} [CommRing A] [Algebra ℚ A]
    [TopologicalSpace A] [IsTopologicalSemiring A] {r : ℕ → A} {a : ℕ → ℕ}
    (h : qFactorSeries r = qProdSeries (fun i ↦ (a i : A))) {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto (fun q : A ↦ qAnalogCoeff a q n) (nhds 1) (nhds (r n)) := by
  have hc : coeff n (qProdSeries (fun i ↦ (a i : A))) = r n := by
    rw [← h, coeff_qFactorSeries,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.pos_iff_ne_zero.mp hn)]
  simpa [hc] using tendsto_qAnalogCoeff_nhds_one (A := A) a n

end LimitsAtOne

/-! ### Section 3: Formal $q$-binomial series and infinite-product generating function -/

section FormalProduct

/-- Formal generating series of $r_q(n)$ identified with `Nat.Partition.genFun` weighted by
Gaussian binomial coefficients. -/
theorem mk_qAnalogCoeff_eq_genFun {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R) :
    mk (qAnalogCoeff a q) =
      Nat.Partition.genFun (fun j k ↦ QAnalogue.qBinom q (a j + k - 1) k) := by
  ext n; rw [coeff_mk, qAnalogCoeff_eq_sum_partition, Nat.Partition.coeff_genFun]
  exact Finset.sum_congr rfl fun p _ ↦
    (prod_toFinsupp_parts_eq_prod_Icc p fun i _ _ ↦ QAnalogue.qBinom_zero_right q _).symm

/-- Formal $q$-binomial reciprocal identity in $R\llbracket X \rrbracket$:
$\bigl(\sum_{k \ge 0} \binom{c + k - 1}{k}_q X^k\bigr) (X; q)_c = 1$ for $c \in \mathbb{N}$. -/
theorem mk_qBinom_mul_qPochhammer_eq_one {R : Type*} [CommRing R] (q : R) (c : ℕ) :
    (mk fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k) *
      QAnalogue.qPochhammer (X : R⟦X⟧) (C q) c = 1 := by
  induction c with
  | zero =>
    rw [QAnalogue.qPochhammer_zero, mul_one]; ext k; rcases k with _ | k
    · simp
    · rw [coeff_mk, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero k),
        show 0 + (k + 1) - 1 = k by omega]
      exact QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self k)
  | succ c ih =>
    have hstep : (mk fun k : ℕ ↦ QAnalogue.qBinom q (c + 1 + k - 1) k) *
        (1 - (X : R⟦X⟧) * C q ^ c) = mk fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k := by
      ext k
      rw [mul_sub, mul_one, ← map_pow, ← mul_assoc, map_sub (coeff k), coeff_mul_C]
      rcases k with _ | k
      · simp
      · rw [coeff_succ_mul_X, coeff_mk, coeff_mk, coeff_mk,
          show c + 1 + (k + 1) - 1 = (c + k) + 1 by omega, show c + 1 + k - 1 = c + k by omega,
          show c + (k + 1) - 1 = c + k by omega, QAnalogue.qBinom_succ_succ' q (c + k) k,
          Nat.add_sub_cancel]
        ring
    rw [QAnalogue.qPochhammer_succ_right,
      mul_comm (QAnalogue.qPochhammer (X : R⟦X⟧) (C q) c) _, ← mul_assoc, hstep, ih]

private lemma expand_mk_qBinom_eq_inverse_qPochhammer {R : Type*} [CommRing R] (q : R) (m c : ℕ) :
    expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k) =
      Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) c) := by
  have hmul := congrArg (expand (m + 1) m.succ_ne_zero) (mk_qBinom_mul_qPochhammer_eq_one q c)
  have hexp : expand (m + 1) m.succ_ne_zero (QAnalogue.qPochhammer (X : R⟦X⟧) (C q) c) =
      QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) c := by
    simp [QAnalogue.qPochhammer_def, expand_C]
  rw [map_mul, map_one, hexp] at hmul
  set u := expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k)
  set v := QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) c
  have hv : IsUnit v := ⟨⟨v, u, by rw [mul_comm, hmul], hmul⟩, rfl⟩
  calc u = u * (v * Ring.inverse v) := by rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = (u * v) * Ring.inverse v := (mul_assoc u v _).symm
    _ = Ring.inverse v := by rw [hmul, one_mul]

/-- Finite-cutoff product expansion for the formal $q$-binomial factors ($n \le N$). -/
theorem coeff_prod_expand_qBinom_eq_qAnalogCoeff {R : Type*} [CommRing R] (a : ℕ → ℕ)
    (q : R) {n N : ℕ} (hn : n ≤ N) :
    coeff n (∏ m ∈ Finset.range N,
      expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (a (m + 1) + k - 1) k)) =
      qAnalogCoeff a q n := by
  let ψ : ℕ → R⟦X⟧ := fun j ↦ mk fun k : ℕ ↦ QAnalogue.qBinom q (a j + k - 1) k
  have hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1 := fun j _ ↦ by
    simp [ψ, ← coeff_zero_eq_constantCoeff_apply]
  rw [coeff_prod_expand_eq_sum_partition ψ hψ hn, qAnalogCoeff_eq_sum_partition]
  exact Finset.sum_congr rfl fun p _ ↦ Finset.prod_congr rfl fun i _ ↦ by simp [ψ]

/-- Topological `HasProd` form of the formal $q$-binomial product expansion in `R⟦X⟧`. -/
theorem hasProd_expand_qBinom_eq_mk_qAnalogCoeff {R : Type*} [CommRing R] [TopologicalSpace R]
    (a : ℕ → ℕ) (q : R) :
    HasProd (fun m : ℕ ↦
      expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (a (m + 1) + k - 1) k))
      (mk (qAnalogCoeff a q)) := by
  let ψ : ℕ → R⟦X⟧ := fun j ↦ mk fun k : ℕ ↦ QAnalogue.qBinom q (a j + k - 1) k
  have hψ : ∀ j, 1 ≤ j → constantCoeff (ψ j) = 1 := fun j _ ↦ by
    simp [ψ, ← coeff_zero_eq_constantCoeff_apply]
  have hprod := hasProd_expand_eq_genFun ψ hψ
  have hgen : Nat.Partition.genFun (fun j k ↦ coeff k (ψ j)) = mk (qAnalogCoeff a q) := by
    rw [mk_qAnalogCoeff_eq_genFun]; congr 1; ext j k; simp [ψ]
  rwa [hgen] at hprod

/-- Topological `tprod` form of the formal $q$-binomial product expansion in `R⟦X⟧`. -/
theorem tprod_expand_qBinom_eq_mk_qAnalogCoeff {R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (a : ℕ → ℕ) (q : R) :
    (∏' m : ℕ,
      expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (a (m + 1) + k - 1) k)) =
      mk (qAnalogCoeff a q) :=
  (hasProd_expand_qBinom_eq_mk_qAnalogCoeff a q).tprod_eq

/-- Finite-cutoff reciprocal $q$-Pochhammer product formula for $r_q(n)$ ($n \le N$). -/
theorem coeff_mk_qAnalogCoeff_eq_coeff_prod {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R)
    {n N : ℕ} (hn : n ≤ N) :
    qAnalogCoeff a q n = coeff n (∏ m ∈ Finset.range N,
      Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) (a (m + 1)))) := by
  rw [← coeff_prod_expand_qBinom_eq_qAnalogCoeff a q hn]; congr 1
  exact Finset.prod_congr rfl fun m _ ↦ expand_mk_qBinom_eq_inverse_qPochhammer q m (a (m + 1))

/-- Topological `HasProd` reciprocal $q$-Pochhammer product formula for `mk (qAnalogCoeff a q)`. -/
theorem hasProd_inv_qPochhammer_eq_mk_qAnalogCoeff {R : Type*} [CommRing R]
    [TopologicalSpace R] (a : ℕ → ℕ) (q : R) :
    HasProd (fun m : ℕ ↦
      Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) (a (m + 1))))
      (mk (qAnalogCoeff a q)) :=
  (hasProd_expand_qBinom_eq_mk_qAnalogCoeff a q).congr_fun fun m ↦
    (expand_mk_qBinom_eq_inverse_qPochhammer q m (a (m + 1))).symm

/-- Topological `tprod` reciprocal $q$-Pochhammer product formula in $R\llbracket X \rrbracket$:
$\prod'_{m \ge 0} (X^{m+1}; q)_{a_{m+1}}^{-1} = \sum_{n \ge 0} r_q(n) X^n$. -/
theorem tprod_inv_qPochhammer_eq_mk_qAnalogCoeff {R : Type*} [CommRing R]
    [TopologicalSpace R] [T2Space R] (a : ℕ → ℕ) (q : R) :
    (∏' m : ℕ, Ring.inverse (QAnalogue.qPochhammer ((X : R⟦X⟧) ^ (m + 1)) (C q) (a (m + 1)))) =
      mk (qAnalogCoeff a q) :=
  (hasProd_inv_qPochhammer_eq_mk_qAnalogCoeff a q).tprod_eq

end FormalProduct

/-! ### Section 4: Analytic infinite-product generating formula on the open unit disc -/

section AnalyticProduct

private lemma qBinom_nonneg_real {σ : ℝ} (hσ : 0 ≤ σ) (n k : ℕ) : 0 ≤ QAnalogue.qBinom σ n k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih => rcases k with _ | k; · simp
                 rw [QAnalogue.qBinom_succ_succ]
                 exact add_nonneg (mul_nonneg (pow_nonneg hσ _) (ih (k + 1))) (ih k)

private lemma norm_qBinom_le_qBinom_norm {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (n k : ℕ) :
    ‖QAnalogue.qBinom q n k‖ ≤ QAnalogue.qBinom ‖q‖ n k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rcases k with _ | k; · simp
    rw [QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_succ_succ]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (k + 1)) (by positivity)) (ih k)

private lemma qAnalogCoeff_nonneg_real (a : ℕ → ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (n : ℕ) :
    0 ≤ qAnalogCoeff a σ n := by
  rw [qAnalogCoeff_eq_sum_partition]
  exact Finset.sum_nonneg fun p _ ↦ Finset.prod_nonneg fun i _ ↦ qBinom_nonneg_real hσ _ _

private lemma norm_qAnalogCoeff_le {𝕜 : Type*} [NormedField 𝕜] (a : ℕ → ℕ) (q : 𝕜) (n : ℕ) :
    ‖qAnalogCoeff a q n‖ ≤ qAnalogCoeff a ‖q‖ n := by
  rw [qAnalogCoeff_eq_sum_partition, qAnalogCoeff_eq_sum_partition]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_); rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_qBinom_le_qBinom_norm q _ _

/-- Identification of $\binom{c + k - 1}{k}_q$ with $(q^c; q)_k / (q; q)_k$ for
$\lVert q \rVert < 1$ and $c, k \in \mathbb{N}$. -/
theorem qBinom_eq_qPochhammer_pow_div {𝕜 : Type*} [NormedField 𝕜] (c k : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    QAnalogue.qBinom q (c + k - 1) k =
      TauCeti.qPochhammer (q ^ c) q k / TauCeti.qPochhammer q q k := by
  rcases c with _ | d
  · rcases k with _ | k; · simp
    rw [show 0 + (k + 1) - 1 = k by omega, QAnalogue.qBinom_eq_zero_of_lt q (Nat.lt_succ_self k),
      pow_zero, TauCeti.qPochhammer_one_left_succ, zero_div]
  · rw [show d + 1 + k - 1 = d + k by omega,
      QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (Nat.le_add_left k d),
      Nat.add_sub_cancel, TauCeti.qPochhammer_add q q d k, ← pow_succ' q d]
    have hqd_ne : TauCeti.qPochhammer q q d ≠ 0 :=
      TauCeti.qPochhammer_ne_zero_iff.mpr fun j _ h1 ↦ by
        have hlt : ‖q * q ^ j‖ < 1 := by
          rw [← pow_succ' q j, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq j.succ_ne_zero
        rw [h1, norm_one] at hlt; exact lt_irrefl 1 hlt
    rw [mul_comm (TauCeti.qPochhammer q q k) (TauCeti.qPochhammer q q d),
      mul_div_mul_left _ _ hqd_ne]

/-- Analytic $q$-binomial series (`HasSum` form) over a complete normed field `𝕜`: for
$\lVert q \rVert < 1$ and $\lVert w \rVert < 1$,
$\sum_{k=0}^{\infty} \binom{c + k - 1}{k}_q w^k = \frac{1}{(w; q)_c}$. -/
theorem hasSum_qBinom_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (c : ℕ)
    {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    HasSum (fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k * w ^ k)
      (1 / TauCeti.qPochhammer w q c) :=
  (QCalculus.hasSum_qBinomial_pow c hq hw).congr_fun fun k ↦ by
    rw [qBinom_eq_qPochhammer_pow_div c k hq]

/-- Analytic $q$-binomial series (`tsum` form) over a complete normed field `𝕜`. -/
theorem tsum_qBinom_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (c : ℕ)
    {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    (∑' k : ℕ, QAnalogue.qBinom q (c + k - 1) k * w ^ k) = 1 / TauCeti.qPochhammer w q c :=
  (hasSum_qBinom_mul_pow c hq hw).tsum_eq

private noncomputable def qExpandFactor {R : Type*} [CommRing R] (q : R) (c m : ℕ) : R⟦X⟧ :=
  expand (m + 1) m.succ_ne_zero (mk fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k)

private lemma coeff_qExpandFactor {R : Type*} [CommRing R] (q : R) (c m n : ℕ) :
    coeff n (qExpandFactor q c m) =
      if m + 1 ∣ n then QAnalogue.qBinom q (c + n / (m + 1) - 1) (n / (m + 1)) else 0 := by
  rw [qExpandFactor, coeff_expand]; split_ifs <;> simp

private lemma constantCoeff_qExpandFactor {R : Type*} [CommRing R] (q : R) (c m : ℕ) :
    constantCoeff (qExpandFactor q c m) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_qExpandFactor]; simp

private lemma coeff_qExpandFactor_nonneg_real {σ : ℝ} (hσ : 0 ≤ σ) (c m n : ℕ) :
    0 ≤ coeff n (qExpandFactor σ c m) := by
  rw [coeff_qExpandFactor]; split_ifs <;> [exact qBinom_nonneg_real hσ _ _; exact le_rfl]

private lemma norm_coeff_qExpandFactor_le {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) (c m n : ℕ) :
    ‖coeff n (qExpandFactor q c m)‖ ≤ coeff n (qExpandFactor ‖q‖ c m) := by
  rw [coeff_qExpandFactor, coeff_qExpandFactor]
  split_ifs <;> [exact norm_qBinom_le_qBinom_norm q _ _; simp]

private lemma hasSum_qExpandFactor {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (c m : ℕ)
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ coeff n (qExpandFactor q c m) * z ^ n)
      (1 / TauCeti.qPochhammer (z ^ (m + 1)) q c) := by
  have hzm : ‖z ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz m.succ_ne_zero
  rw [← (Function.Injective.hasSum_iff (mul_right_injective₀ m.succ_ne_zero)
      (f := fun n : ℕ ↦ coeff n (qExpandFactor q c m) * z ^ n) _)]
  · refine (hasSum_qBinom_mul_pow c hq hzm).congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, coeff_qExpandFactor, dvd_mul_right, ite_true,
      Nat.mul_div_cancel_left _ (Nat.succ_pos m), pow_mul]
  · intro n hn; simp [coeff_qExpandFactor, show ¬ m + 1 ∣ n from fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩]

private noncomputable def qProdFactor {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R) (N : ℕ) : R⟦X⟧ :=
  ∏ m ∈ Finset.range N, qExpandFactor q (a (m + 1)) m

private lemma coeff_qProdFactor_eq_qAnalogCoeff {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R)
    {n N : ℕ} (hn : n ≤ N) : coeff n (qProdFactor a q N) = qAnalogCoeff a q n :=
  coeff_prod_expand_qBinom_eq_qAnalogCoeff a q hn

private lemma qProdFactor_nonneg_real (a : ℕ → ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (N k : ℕ) :
    0 ≤ coeff k (qProdFactor a σ N) := by
  induction N generalizing k with
  | zero => simp only [qProdFactor, Finset.prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [qProdFactor, Finset.prod_range_succ, coeff_mul]
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (ih p.1) (coeff_qExpandFactor_nonneg_real hσ _ _ _)

private lemma qProdFactor_mono_real (a : ℕ → ℕ) {σ : ℝ} (hσ : 0 ≤ σ) {N M : ℕ} (hNM : N ≤ M)
    (k : ℕ) : coeff k (qProdFactor a σ N) ≤ coeff k (qProdFactor a σ M) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hNM
  induction d with
  | zero => simp
  | succ d ih =>
    refine (ih (Nat.le_add_right N d)).trans ?_
    conv_rhs => rw [← add_assoc, qProdFactor, Finset.prod_range_succ, coeff_mul]
    have hle := Finset.single_le_sum
      (f := fun p : ℕ × ℕ ↦ coeff p.1 (qProdFactor a σ (N + d)) *
        coeff p.2 (qExpandFactor σ (a (N + d + 1)) (N + d)))
      (fun p _ ↦ mul_nonneg (qProdFactor_nonneg_real a hσ (N + d) p.1)
        (coeff_qExpandFactor_nonneg_real hσ _ _ p.2))
      (show (k, 0) ∈ Finset.antidiagonal k from Finset.mem_antidiagonal.mpr (add_zero k))
    rwa [coeff_zero_eq_constantCoeff_apply, constantCoeff_qExpandFactor, mul_one] at hle

private lemma qProdFactor_le_qAnalogCoeff_real (a : ℕ → ℕ) {σ : ℝ} (hσ : 0 ≤ σ) (N k : ℕ) :
    coeff k (qProdFactor a σ N) ≤ qAnalogCoeff a σ k := by
  have hle := qProdFactor_mono_real a hσ (le_max_left N k) k
  rwa [coeff_qProdFactor_eq_qAnalogCoeff a σ (le_max_right N k)] at hle

private lemma norm_coeff_qProdFactor_le {𝕜 : Type*} [NormedField 𝕜] (a : ℕ → ℕ) (q : 𝕜) (N k : ℕ) :
    ‖coeff k (qProdFactor a q N)‖ ≤ coeff k (qProdFactor a ‖q‖ N) := by
  induction N generalizing k with
  | zero => simp only [qProdFactor, Finset.prod_range_zero, coeff_one]; split_ifs <;> norm_num
  | succ N ih =>
    rw [qProdFactor, qProdFactor, Finset.prod_range_succ, Finset.prod_range_succ,
      coeff_mul, coeff_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (ih p.1) (norm_coeff_qExpandFactor_le q _ _ p.2) (norm_nonneg _)
      (qProdFactor_nonneg_real a (norm_nonneg q) N p.1)

private lemma hasSum_prod_series_mul_pow {𝕜 : Type*} [NormedCommRing 𝕜] [NormOneClass 𝕜]
    [CompleteSpace 𝕜] (f : ℕ → 𝕜⟦X⟧) (v : ℕ → 𝕜) (z : 𝕜)
    (hf : ∀ m, HasSum (fun n ↦ coeff n (f m) * z ^ n) (v m) ∧
      Summable (fun n ↦ ‖coeff n (f m) * z ^ n‖)) (N : ℕ) :
    HasSum (fun n ↦ coeff n (∏ m ∈ Finset.range N, f m) * z ^ n) (∏ m ∈ Finset.range N, v m) ∧
    Summable (fun n ↦ ‖coeff n (∏ m ∈ Finset.range N, f m) * z ^ n‖) := by
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero]
    have h0 : (fun n : ℕ ↦ coeff n (1 : 𝕜⟦X⟧) * z ^ n) = Pi.single 0 1 := by
      ext n; simp only [coeff_one, Pi.single_apply]; split_ifs with hn <;> simp [hn]
    have h1 : (fun n : ℕ ↦ ‖coeff n (1 : 𝕜⟦X⟧) * z ^ n‖) = Pi.single 0 1 := by
      ext n; simp only [coeff_one, Pi.single_apply]; split_ifs with hn <;> simp [hn]
    exact ⟨h0 ▸ hasSum_pi_single 0 1, h1 ▸ (hasSum_pi_single 0 (1 : ℝ)).summable⟩
  | succ N ih =>
    have hcauchy := hasSum_sum_range_mul_of_summable_norm ih.2 (hf N).2
    rw [ih.1.tsum_eq, (hf N).1.tsum_eq, ← Finset.prod_range_succ] at hcauchy
    have heq : (fun n ↦ coeff n (∏ m ∈ Finset.range (N + 1), f m) * z ^ n) =
        fun n ↦ ∑ k ∈ Finset.range (n + 1), (coeff k (∏ m ∈ Finset.range N, f m) * z ^ k) *
          (coeff (n - k) (f N) * z ^ (n - k)) := by
      ext n
      rw [Finset.prod_range_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show z ^ n = z ^ k * z ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hk_le]]; ring
    refine ⟨by rw [heq]; exact hcauchy, ?_⟩
    simp_rw [congrFun heq]
    exact summable_norm_sum_mul_range_of_summable_norm
      (f := fun k ↦ coeff k (∏ m ∈ Finset.range N, f m) * z ^ k)
      (g := fun l ↦ coeff l (f N) * z ^ l) ih.2 (hf N).2

private lemma hasSum_qProdFactor {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a : ℕ → ℕ)
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) (N : ℕ) :
    HasSum (fun n ↦ coeff n (qProdFactor a q N) * z ^ n)
      (∏ m ∈ Finset.range N, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1))) := by
  refine (hasSum_prod_series_mul_pow (fun m ↦ qExpandFactor q (a (m + 1)) m)
    (fun m ↦ 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1))) z (fun m ↦ ?_) N).1
  refine ⟨hasSum_qExpandFactor (a (m + 1)) m hq hz, ?_⟩
  have hmaj := hasSum_qExpandFactor (a (m + 1)) m (q := ‖q‖) (z := ‖z‖)
    (by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq)
    (by simpa [Real.norm_of_nonneg (norm_nonneg z)] using hz)
  refine hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_coeff_qExpandFactor_le q _ _ n) (by positivity)

private lemma inv_qPochhammer_real_bounds {σ ρ w : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hρ1 : ρ < 1) (hw0 : 0 ≤ w) (hwρ : w ≤ ρ) (c : ℕ) :
    1 ≤ 1 / TauCeti.qPochhammer w σ c ∧
      1 / TauCeti.qPochhammer w σ c ≤ Real.exp (w / ((1 - ρ) * (1 - σ))) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hpos : 0 < TauCeti.qPochhammer w σ c :=
    TauCeti.qPochhammer_pos (hwρ.trans_lt hρ1) hσ0 hσ1.le c
  have hle1 : TauCeti.qPochhammer w σ c ≤ 1 := by
    rw [TauCeti.qPochhammer_def]; refine Finset.prod_le_one₀ (fun j _ ↦ ?_) fun j _ ↦ ?_
    · linarith [mul_le_of_le_one_right hw0 (pow_le_one₀ hσ0 hσ1.le (n := j))]
    · linarith [mul_nonneg hw0 (pow_nonneg hσ0 j)]
  refine ⟨one_le_one_div hpos hle1, ?_⟩
  rw [one_div, TauCeti.qPochhammer_def, ← Finset.prod_inv_distrib]
  refine (Finset.prod_le_prod₀ (s := Finset.range c)
    (g := fun j ↦ Real.exp (w * σ ^ j / (1 - ρ))) (fun j _ ↦ ?_) fun j _ ↦ ?_).trans ?_
  · exact inv_nonneg.mpr
      (by linarith [mul_le_of_le_one_right hw0 (pow_le_one₀ hσ0 hσ1.le (n := j))])
  · have hj_le : w * σ ^ j ≤ ρ := (mul_le_of_le_one_right hw0 (pow_le_one₀ hσ0 hσ1.le)).trans hwρ
    have hj_pos : 0 < 1 - w * σ ^ j := by linarith
    have hid : (1 - w * σ ^ j)⁻¹ = w * σ ^ j / (1 - w * σ ^ j) + 1 := by
      field_simp [hj_pos.ne']; ring
    have hdiv : w * σ ^ j / (1 - w * σ ^ j) ≤ w * σ ^ j / (1 - ρ) :=
      div_le_div_of_nonneg_left (mul_nonneg hw0 (pow_nonneg hσ0 j)) h1ρ (by linarith)
    rw [hid]; exact (add_le_add_left hdiv 1).trans (Real.add_one_le_exp _)
  · rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
    have hgeom := ((summable_geometric_of_lt_one hσ0 hσ1).sum_le_tsum (Finset.range c)
      fun j _ ↦ pow_nonneg hσ0 j).trans_eq (tsum_geometric_of_lt_one hσ0 hσ1)
    calc ∑ j ∈ Finset.range c, w * σ ^ j / (1 - ρ)
        = (w / (1 - ρ)) * ∑ j ∈ Finset.range c, σ ^ j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (w / (1 - ρ)) * (1 - σ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (div_nonneg hw0 h1ρ.le)
      _ = w / ((1 - ρ) * (1 - σ)) := by rw [← div_eq_mul_inv, div_div]

private lemma summable_qAnalogCoeff_majorant (a : ℕ → ℕ) {σ ρ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : Summable fun n : ℕ ↦ qAnalogCoeff a σ n * ρ ^ n := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hpow_le (m : ℕ) : ρ ^ (m + 1) ≤ ρ := by
    simpa only [pow_one] using pow_le_pow_of_le_one hρ0 hρ1.le (Nat.succ_pos m)
  refine summable_of_sum_range_le (c := Real.exp (ρ / ((1 - ρ) ^ 2 * (1 - σ))))
    (fun n ↦ mul_nonneg (qAnalogCoeff_nonneg_real a hσ0 n) (pow_nonneg hρ0 n)) fun K ↦ ?_
  rw [show ∑ n ∈ Finset.range K, qAnalogCoeff a σ n * ρ ^ n =
      ∑ n ∈ Finset.range K, coeff n (qProdFactor a σ K) * ρ ^ n from
    Finset.sum_congr rfl fun n hn ↦ by
      rw [coeff_qProdFactor_eq_qAnalogCoeff a σ (Finset.mem_range.mp hn).le]]
  have hK := hasSum_qProdFactor a (q := σ) (z := ρ)
    (by rwa [Real.norm_of_nonneg hσ0]) (by rwa [Real.norm_of_nonneg hρ0]) K
  have hle := (hK.summable.sum_le_tsum (Finset.range K) fun n _ ↦
    mul_nonneg (qProdFactor_nonneg_real a hσ0 K n) (pow_nonneg hρ0 n)).trans_eq hK.tsum_eq
  refine hle.trans ((Finset.prod_le_prod₀ (s := Finset.range K)
    (g := fun m ↦ Real.exp (ρ ^ (m + 1) / ((1 - ρ) * (1 - σ))))
    (fun m _ ↦ by
      linarith [(inv_qPochhammer_real_bounds hσ0 hσ1 hρ1 (pow_nonneg hρ0 _) (hpow_le m)
        (a (m + 1))).1])
    fun m _ ↦ (inv_qPochhammer_real_bounds hσ0 hσ1 hρ1 (pow_nonneg hρ0 _) (hpow_le m)
      (a (m + 1))).2).trans ?_)
  rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
  have hgeom := ((summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range K)
    fun m _ ↦ pow_nonneg hρ0 m).trans_eq (tsum_geometric_of_lt_one hρ0 hρ1)
  calc ∑ m ∈ Finset.range K, ρ ^ (m + 1) / ((1 - ρ) * (1 - σ))
      = (ρ / ((1 - ρ) * (1 - σ))) * ∑ m ∈ Finset.range K, ρ ^ m := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ]; ring
    _ ≤ (ρ / ((1 - ρ) * (1 - σ))) * (1 - ρ)⁻¹ := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = ρ / ((1 - ρ) ^ 2 * (1 - σ)) := by field_simp [h1ρ.ne', h1σ.ne']

private lemma norm_inv_qPochhammer_sub_one_le {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ) {q w : 𝕜} (hq : ‖q‖ < 1) (hw : ‖w‖ < 1) :
    ‖1 / TauCeti.qPochhammer w q c - 1‖ ≤ 1 / TauCeti.qPochhammer ‖w‖ ‖q‖ c - 1 := by
  have hqR : ‖(‖q‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg q)] using hq
  have hwR : ‖(‖w‖ : ℝ)‖ < 1 := by simpa [Real.norm_of_nonneg (norm_nonneg w)] using hw
  have hs1 := (hasSum_nat_add_iff' (f := fun k : ℕ ↦ QAnalogue.qBinom q (c + k - 1) k * w ^ k)
    1).mpr (hasSum_qBinom_mul_pow c hq hw)
  simp only [Finset.sum_range_one, QAnalogue.qBinom_zero_right, pow_zero, mul_one] at hs1
  have hs2 := (hasSum_nat_add_iff'
    (f := fun k : ℕ ↦ QAnalogue.qBinom ‖q‖ (c + k - 1) k * ‖w‖ ^ k) 1).mpr
    (hasSum_qBinom_mul_pow c hqR hwR)
  simp only [Finset.sum_range_one, QAnalogue.qBinom_zero_right, pow_zero, mul_one] at hs2
  have hnorm_le : ∀ k : ℕ, ‖QAnalogue.qBinom q (c + (k + 1) - 1) (k + 1) * w ^ (k + 1)‖ ≤
      QAnalogue.qBinom ‖q‖ (c + (k + 1) - 1) (k + 1) * ‖w‖ ^ (k + 1) := fun k ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_qBinom_le_qBinom_norm q _ _) (by positivity)
  have hnorm_sum := hs2.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le
  rw [← hs1.tsum_eq, ← hs2.tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hnorm_le hs2.summable)

/-- Absolute summability of $\sum_{n=0}^{\infty} r_q(n) z^n$ over a complete normed field `𝕜`
whenever $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$. -/
theorem summable_qAnalogCoeff_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ qAnalogCoeff a q n * z ^ n := by
  refine (summable_qAnalogCoeff_majorant a (norm_nonneg q) hq (norm_nonneg z) hz).of_norm_bounded
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_qAnalogCoeff_le a q n) (by positivity)

/-- Multipliability of $\prod_{m=0}^{\infty} \frac{1}{(z^{m+1}; q)_{a_{m+1}}}$ over a complete
normed field `𝕜` whenever $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$. -/
theorem multipliable_inv_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Multipliable fun m : ℕ ↦ 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) := by
  let f : ℕ → 𝕜 := fun m ↦ 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) - 1
  suffices hf : Summable fun m : ℕ ↦ ‖f m‖ from
    (multipliable_one_add_of_summable hf).congr fun m ↦ add_sub_cancel 1 _
  set C : ℝ := ((1 - ‖z‖) * (1 - ‖q‖))⁻¹
  have htend : Filter.Tendsto (fun m : ℕ ↦ C * ‖z‖ ^ (m + 1)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg z) hz).comp
      (Filter.tendsto_add_atTop_nat 1)).const_mul C
  refine ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left (2 * C * ‖z‖))
    |>.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [htend.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with m hm
  rw [norm_norm]
  have hzm : ‖z ^ (m + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg z) hz m.succ_ne_zero
  have hsub := norm_inv_qPochhammer_sub_one_le (a (m + 1)) hq hzm
  rw [norm_pow] at hsub
  have hpow_le : ‖z‖ ^ (m + 1) ≤ ‖z‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg z) hz.le (Nat.succ_pos m)
  have hexp_bound := (inv_qPochhammer_real_bounds (norm_nonneg q) hq hz
    (pow_nonneg (norm_nonneg z) _) hpow_le (a (m + 1))).2
  set x : ℝ := ‖z‖ ^ (m + 1) / ((1 - ‖z‖) * (1 - ‖q‖))
  have hx_eq : x = C * ‖z‖ ^ (m + 1) := by simp [x, C, div_eq_inv_mul]
  have hmul : (1 - x) * Real.exp x ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-x)] : 1 - x ≤ Real.exp (-x))
      (Real.exp_nonneg x)).trans_eq (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  have hexp_two : Real.exp x - 1 ≤ 2 * x := by
    have : 0 ≤ x := by rw [hx_eq]; positivity
    have : x ≤ 1 / 2 := by rwa [hx_eq]
    nlinarith
  calc ‖f m‖ ≤ 1 / TauCeti.qPochhammer (‖z‖ ^ (m + 1)) ‖q‖ (a (m + 1)) - 1 := hsub
    _ ≤ Real.exp x - 1 := sub_le_sub_right hexp_bound 1
    _ ≤ 2 * x := hexp_two
    _ = (2 * C * ‖z‖) * ‖z‖ ^ m := by rw [hx_eq, pow_succ]; ring

/-- Analytic infinite-product generating formula over a complete normed field `𝕜` on the open unit
bidisc $\lVert q \rVert < 1$, $\lVert z \rVert < 1$. -/
theorem tsum_qAnalogCoeff_mul_pow_eq_tprod {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
      ∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) := by
  have hmaj := summable_qAnalogCoeff_majorant a (norm_nonneg q) hq (norm_nonneg z) hz
  have htannery := tendsto_tsum_of_dominated_convergence (𝓕 := Filter.atTop)
    (f := fun N n ↦ coeff n (qProdFactor a q N) * z ^ n)
    (g := fun n ↦ qAnalogCoeff a q n * z ^ n) hmaj
    (fun n ↦ tendsto_atTop_of_eventually_const (i₀ := n) fun N hN ↦ by
      rw [coeff_qProdFactor_eq_qAnalogCoeff a q hN])
    (Filter.Eventually.of_forall fun N n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((norm_coeff_qProdFactor_le a q N n).trans
        (qProdFactor_le_qAnalogCoeff_real a (norm_nonneg q) N n)) (by positivity))
  exact tendsto_nhds_unique (htannery.congr fun N ↦ (hasSum_qProdFactor a hq hz N).tsum_eq)
    (multipliable_inv_qPochhammer a hq hz).tendsto_prod_tprod_nat

/-- `HasSum` form of the analytic infinite-product generating formula over `𝕜`. -/
theorem hasSum_qAnalogCoeff_mul_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (a : ℕ → ℕ) {q z : 𝕜} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ qAnalogCoeff a q n * z ^ n)
      (∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1))) :=
  (tsum_qAnalogCoeff_mul_pow_eq_tprod a hq hz) ▸ (summable_qAnalogCoeff_mul_pow a hq hz).hasSum

/-- Complex `HasSum` infinite-product generating formula on $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$. -/
theorem hasSum_qAnalogCoeff_mul_pow_complex (a : ℕ → ℕ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ qAnalogCoeff a q n * z ^ n)
      (∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1))) :=
  hasSum_qAnalogCoeff_mul_pow a hq hz

/-- Multipliability of $\prod_{m=0}^{\infty} \frac{1}{(z^{m+1}; q)_{a_{m+1}}}$ over $\mathbb{C}$
for $\lVert q \rVert < 1$ and $\lVert z \rVert < 1$. -/
theorem multipliable_inv_qPochhammer_complex (a : ℕ → ℕ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Multipliable fun m : ℕ ↦ 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  multipliable_inv_qPochhammer a hq hz

/-- Complex analytic infinite-product generating formula for $r_q(n)$ on $\lVert q \rVert < 1$,
$\lVert z \rVert < 1$:
$$\sum_{n=0}^{\infty} r_q(n)\, z^n = \prod_{m=0}^{\infty} \frac{1}{(z^{m+1}; q)_{a_{m+1}}}.$$ -/
theorem theorem_six_one_complex (a : ℕ → ℕ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
      ∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  tsum_qAnalogCoeff_mul_pow_eq_tprod a hq hz

/-- Combined complex $q$-analogue theorem linking `qFactorSeries r = qProdSeries a` with
$\lim_{q \to 1} r_q(n) = r(n)$ ($n \ge 1$) and the analytic infinite-product formula. -/
theorem theorem_six_one_of_qFactorSeries_complex {r : ℕ → ℂ} {a : ℕ → ℕ}
    (h : qFactorSeries r = qProdSeries (fun n ↦ (a n : ℂ))) {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    (∀ n, 1 ≤ n → Filter.Tendsto (fun w : ℂ ↦ qAnalogCoeff a w n) (nhds 1) (nhds (r n))) ∧
      (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
        ∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  ⟨fun _ hn ↦ tendsto_qAnalogCoeff_nhds_one_of_qFactorSeries h hn, theorem_six_one_complex a hq hz⟩

/-- Real `HasSum` infinite-product generating formula for $r_q(n)$ on $|q| < 1$, $|z| < 1$. -/
theorem hasSum_qAnalogCoeff_mul_pow_real (a : ℕ → ℕ) {q z : ℝ} (hq : |q| < 1) (hz : |z| < 1) :
    HasSum (fun n : ℕ ↦ qAnalogCoeff a q n * z ^ n)
      (∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1))) :=
  hasSum_qAnalogCoeff_mul_pow a (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])

/-- Multipliability of $\prod_{m=0}^{\infty} \frac{1}{(z^{m+1}; q)_{a_{m+1}}}$ over $\mathbb{R}$
for $|q| < 1$ and $|z| < 1$. -/
theorem multipliable_inv_qPochhammer_real (a : ℕ → ℕ) {q z : ℝ} (hq : |q| < 1) (hz : |z| < 1) :
    Multipliable fun m : ℕ ↦ 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  multipliable_inv_qPochhammer a (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])

/-- Real analytic infinite-product generating formula for $r_q(n)$ on $|q| < 1$, $|z| < 1$. -/
theorem theorem_six_one_real (a : ℕ → ℕ) {q z : ℝ} (hq : |q| < 1) (hz : |z| < 1) :
    (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
      ∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  tsum_qAnalogCoeff_mul_pow_eq_tprod a (by rwa [Real.norm_eq_abs]) (by rwa [Real.norm_eq_abs])

/-- Combined real $q$-analogue theorem linking `qFactorSeries r = qProdSeries a` with
$\lim_{q \to 1} r_q(n) = r(n)$ ($n \ge 1$) and the analytic infinite-product formula. -/
theorem theorem_six_one_of_qFactorSeries_real {r : ℕ → ℝ} {a : ℕ → ℕ}
    (h : qFactorSeries r = qProdSeries (fun n ↦ (a n : ℝ))) {q z : ℝ} (hq : |q| < 1)
    (hz : |z| < 1) :
    (∀ n, 1 ≤ n → Filter.Tendsto (fun w : ℝ ↦ qAnalogCoeff a w n) (nhds 1) (nhds (r n))) ∧
      (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
        ∏' m : ℕ, 1 / TauCeti.qPochhammer (z ^ (m + 1)) q (a (m + 1)) :=
  ⟨fun _ hn ↦ tendsto_qAnalogCoeff_nhds_one_of_qFactorSeries h hn, theorem_six_one_real a hq hz⟩

end AnalyticProduct

/-! ### Section 5: Analytic partition-sum generating series identities -/

section PartitionGeneratingSeries

/-- Iterated partition-sum expansion of $\sum_{n=0}^{\infty} r_q(n) z^n$ over $\mathbb{C}$. -/
theorem tsum_qAnalogCoeff_mul_pow_eq_tsum_partition (a : ℕ → ℕ) (q z : ℂ) :
    (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
      ∑' n : ℕ, ∑ p : n.Partition, z ^ n * ∏ i ∈ Finset.Icc 1 n,
        QAnalogue.qBinom q (a i + p.parts.count i - 1) (p.parts.count i) := by
  refine tsum_congr fun n ↦ ?_
  rw [qAnalogCoeff_eq_sum_partition, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ (z ^ n)

/-- Unconditional summability of the partition weight over the sigma type of all partitions
$\Sigma n : \mathbb{N}, n.\mathrm{Partition}$ when $\lVert q \rVert < 1$, $\lVert z \rVert < 1$. -/
theorem summable_partition_sigma_complex (a : ℕ → ℕ) {q z : ℂ} (hq : ‖q‖ < 1) (hz : ‖z‖ < 1) :
    Summable (fun x : Σ n : ℕ, n.Partition ↦ z ^ x.1 * ∏ i ∈ Finset.Icc 1 x.1,
      QAnalogue.qBinom q (a i + x.2.parts.count i - 1) (x.2.parts.count i)) := by
  let g : (Σ n : ℕ, n.Partition) → ℝ := fun x ↦ ‖z‖ ^ x.1 * ∏ i ∈ Finset.Icc 1 x.1,
    QAnalogue.qBinom ‖q‖ (a i + x.2.parts.count i - 1) (x.2.parts.count i)
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦ mul_nonneg (by positivity)
    (Finset.prod_nonneg fun i _ ↦ qBinom_nonneg_real (norm_nonneg q) _ _)
  have hg_sum : Summable g := by
    refine (summable_sigma_of_nonneg hg_nn).mpr ⟨fun n ↦ (hasSum_fintype _).summable, ?_⟩
    refine (summable_qAnalogCoeff_majorant a (norm_nonneg q) hq (norm_nonneg z) hz).congr fun n ↦ ?_
    rw [tsum_fintype, qAnalogCoeff_eq_sum_partition, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ mul_comm _ (‖z‖ ^ n)
  refine hg_sum.of_norm_bounded fun x ↦ ?_
  rw [norm_mul, norm_pow, norm_prod]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_qBinom_le_qBinom_norm q _ _)
    (by positivity)

/-- Generating series of $r_q(n)$ as an unconditional sum over all partitions
$\Sigma n : \mathbb{N}, n.\mathrm{Partition}$ when $\lVert q \rVert < 1$, $\lVert z \rVert < 1$. -/
theorem tsum_qAnalogCoeff_mul_pow_eq_tsum_sigma (a : ℕ → ℕ) {q z : ℂ} (hq : ‖q‖ < 1)
    (hz : ‖z‖ < 1) :
    (∑' n : ℕ, qAnalogCoeff a q n * z ^ n) =
      ∑' x : Σ n : ℕ, n.Partition, z ^ x.1 * ∏ i ∈ Finset.Icc 1 x.1,
        QAnalogue.qBinom q (a i + x.2.parts.count i - 1) (x.2.parts.count i) := by
  have hs := summable_partition_sigma_complex a hq hz
  rw [hs.tsum_sigma' fun n ↦ (hasSum_fintype _).summable,
    tsum_qAnalogCoeff_mul_pow_eq_tsum_partition]
  exact tsum_congr fun n ↦ (tsum_fintype _).symm

end PartitionGeneratingSeries

/-! ### Section 6: Explicit low-degree evaluations and non-vacuity witnesses -/

section Witnesses

/-- Closed-form evaluation $r_q(1) = [a_1]_q$ over any commutative ring $R$. -/
theorem qAnalogCoeff_one {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R) :
    qAnalogCoeff a q 1 = QAnalogue.qInt q (a 1) := by
  rw [← coeff_prod_expand_qBinom_eq_qAnalogCoeff a q (le_refl 1), Finset.prod_range_one,
    coeff_expand]
  simp [QAnalogue.qBinom_one_right]

/-- Closed-form evaluation $r_q(2) = \binom{a_1 + 1}{2}_q + [a_2]_q$ over a commutative ring $R$. -/
theorem qAnalogCoeff_two {R : Type*} [CommRing R] (a : ℕ → ℕ) (q : R) :
    qAnalogCoeff a q 2 = QAnalogue.qBinom q (a 1 + 1) 2 + QAnalogue.qInt q (a 2) := by
  rw [← coeff_prod_expand_qBinom_eq_qAnalogCoeff a q (le_refl 2), Finset.prod_range_succ,
    Finset.prod_range_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeff_expand,
    one_dvd, ite_true, Nat.div_one, coeff_mk]
  simp [show ¬ (2 : ℕ) ∣ 1 by decide, QAnalogue.qBinom_one_right, add_comm]

/-- Non-vacuity witness on $\mathbb{C}$ with unit exponents `a _ = 1`: evaluates $r_q(0) = 1$,
$r_q(1) = 1$, $r_q(2) = 2$ and verifies the infinite-product identity at $q = z = 1/2$. -/
theorem witness_qAnalog_complex :
    let a : ℕ → ℕ := fun _ ↦ 1
    (∀ q : ℂ, qAnalogCoeff a q 0 = 1 ∧ qAnalogCoeff a q 1 = 1 ∧ qAnalogCoeff a q 2 = 2) ∧
      (∑' n : ℕ, qAnalogCoeff a (1 / 2 : ℂ) n * (1 / 2 : ℂ) ^ n) =
        ∏' m : ℕ, 1 / TauCeti.qPochhammer ((1 / 2 : ℂ) ^ (m + 1)) (1 / 2 : ℂ) 1 := by
  intro a
  refine ⟨fun q ↦ ⟨qAnalogCoeff_zero a q, by rw [qAnalogCoeff_one]; simp [a],
    by rw [qAnalogCoeff_two]; simp [a]; norm_num⟩, ?_⟩
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  exact theorem_six_one_complex a hhalf hhalf

/-- Non-trivial $q$-dependence and zero-exponent witness on $\mathbb{C}$: for `a _ = 2`,
$r_q(0) = 1$, $r_q(1) = 1 + q$, $r_q(2) = 2 + 2 q + q^2 \to 5$; for `a 1 = 0`, $r_q(1) = 0$. -/
theorem witness_qAnalog_two_complex :
    let a : ℕ → ℕ := fun _ ↦ 2
    (∀ q : ℂ, qAnalogCoeff a q 0 = 1 ∧ qAnalogCoeff a q 1 = 1 + q ∧
      qAnalogCoeff a q 2 = 2 + 2 * q + q ^ 2) ∧
      qAnalogCoeff (fun i ↦ if i = 1 then 0 else 1) (1 / 2 : ℂ) 1 = 0 ∧
      Filter.Tendsto (fun q : ℂ ↦ qAnalogCoeff a q 2) (nhds 1) (nhds (5 : ℂ)) ∧
      (∑' n : ℕ, qAnalogCoeff a (1 / 2 : ℂ) n * (1 / 2 : ℂ) ^ n) =
        ∏' m : ℕ, 1 / TauCeti.qPochhammer ((1 / 2 : ℂ) ^ (m + 1)) (1 / 2 : ℂ) 2 := by
  intro a
  have hpoly : ∀ q : ℂ, qAnalogCoeff a q 0 = 1 ∧ qAnalogCoeff a q 1 = 1 + q ∧
      qAnalogCoeff a q 2 = 2 + 2 * q + q ^ 2 := fun q ↦ by
    have hq2 : QAnalogue.qInt q 2 = 1 + q := by
      rw [QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    refine ⟨qAnalogCoeff_zero a q, by rw [qAnalogCoeff_one, hq2], ?_⟩
    have hqb32 : QAnalogue.qBinom q 3 2 = 1 + q + q ^ 2 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, show (2 : ℕ) = 1 + 1 from rfl,
        QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self, QAnalogue.qBinom_one_right, hq2]; ring
    rw [qAnalogCoeff_two]; simp only [a, hq2, hqb32]; ring
  refine ⟨hpoly, by rw [qAnalogCoeff_one]; simp, ?_, ?_⟩
  · have h5 : coeff 2 (qProdSeries (fun i : ℕ ↦ ((a i : ℕ) : ℂ))) = 5 := by
      rw [← qAnalogCoeff_one_eq_coeff_qProdSeries a 2, (hpoly 1).2.2]; norm_num
    simpa [h5] using tendsto_qAnalogCoeff_nhds_one (A := ℂ) a 2
  · have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
    exact theorem_six_one_complex a hhalf hhalf

/-- Counterexample for the proof substitution $w \mapsto z^{a_n} q^{-1}$ into $(q w; q)_{a_n}$ at
$n = 1$, $a_1 = 2$, $q = z = 1/2$: the printed substitution yields
$(z^{a_1}; q)_{a_1} = 21/32$, whereas the required factor $(z^1; q)_{a_1}$ equals $3/8$. -/
theorem theorem_six_one_proof_subst_typo_counterexample {K : Type*} [Field K] [CharZero K] :
    TauCeti.qPochhammer ((1 / 2 : K) ^ 2) (1 / 2 : K) 2 = 21 / 32 ∧
      TauCeti.qPochhammer ((1 / 2 : K) ^ 1) (1 / 2 : K) 2 = 3 / 8 ∧
      TauCeti.qPochhammer ((1 / 2 : K) ^ 2) (1 / 2 : K) 2 ≠
        TauCeti.qPochhammer ((1 / 2 : K) ^ 1) (1 / 2 : K) 2 := by
  simp only [TauCeti.qPochhammer_def, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  norm_num

end Witnesses

end Papers.arxiv_2501_18744
