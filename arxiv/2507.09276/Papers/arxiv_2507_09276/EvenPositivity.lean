module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George E. Andrews, Mohamed El Bachraoui,
   "Certain positive $q$-series and inequalities for two-color partitions", arXiv:2507.09276 (v1),
   https://arxiv.org/abs/2507.09276v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09276.Partitions
public import Papers.arxiv_2507_09276.Transformations

import PaperLib.NumberTheory.QSeries.ThetaAsymptotics

/-!
# Even-Smallest-Part Positivity for $D'(2, 1, n)$, Triangular Numbers, and Conjectures

Positivity of $\sum_{n \ge 0} D'(2, 1, n)\, q^n$, the resulting two-color partition inequality
$D_1(2, 1, n) \le D_0(2, 1, n)$, the sum-of-two-triangular-numbers generating function and lattice
bound, concrete negative-coefficient verifications, and canonical formalizations of the positivity
conjectures and open problem from George E. Andrews and Mohamed El Bachraoui, *"Certain positive
$q$-series and inequalities for two-color partitions"* (`arXiv:2507.09276v1`), proved in Lean with
standard axioms.

Let $t_2(n)$ denote the number of representations of $n \in \mathbb{N}$ as an ordered sum
$\frac{x(x + 1)}{2} + \frac{y(y + 1)}{2}$ of two triangular numbers. Squaring Gauss's triangular
series $\sum_{n \ge 0} q^{n(n + 1)/2} = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty}$ on
$\lVert q \rVert < 1$ gives $\sum_{n \ge 0} t_2(n)\, q^n =
\frac{(q^2; q^2)_\infty^2}{(q; q^2)_\infty^2}$, and combining this with the $(k, m) = (2, 1)$
generating series yields the exact coefficient identity
$$D'(2, 1, N) = (N + 1) - \sum_{j = 0}^{\lfloor N / 2 \rfloor} t_2(N - 2j).$$
We prove the sharp lattice inequality $\sum_{j = 0}^{\lfloor N / 2 \rfloor} t_2(N - 2j) \le N + 1$
for every $N \in \mathbb{N}$ by an exact parity-injective halving compression followed by discrete
Cauchy--Schwarz, establishing $D'(2, 1, N) \ge 0$ and $D_1(2, 1, N) \le D_0(2, 1, N)$ for all $N$.
We also verify the concrete negative values $C'(0, 1, 7) = -1$ and
$D'(2, 3, 10) = D'(2, 3, 22) = -1$ and formulate the paper's five positivity conjectures and open
problem together with their partition-theoretic consequences.

## Main declarations

* `Papers.arxiv_2507_09276.triangular`, `Papers.arxiv_2507_09276.twoTriangularPairs`,
  `Papers.arxiv_2507_09276.twoTriangularCount`,
  `Papers.arxiv_2507_09276.triangular_add_triangular_eq_iff_sq`,
  `Papers.arxiv_2507_09276.tsum_pow_triangular_eq`,
  `Papers.arxiv_2507_09276.summable_norm_twoTriangularCount`,
  `Papers.arxiv_2507_09276.hasSum_twoTriangularCount`,
  `Papers.arxiv_2507_09276.tsum_twoTriangularCount_eq`: triangular numbers, representation count
  $t_2(n)$, odd-square equivalence $(2x + 1)^2 + (2y + 1)^2 = 8z + 2$, and analytic generating
  series on $\lVert q \rVert < 1$.
* `Papers.arxiv_2507_09276.tsum_coeffD_two_one_eq_div`,
  `Papers.arxiv_2507_09276.coeffD_two_eq_coeffC_sub_sum`,
  `Papers.arxiv_2507_09276.coeffD_two_one_eq`,
  `Papers.arxiv_2507_09276.sum_twoTriangularCount_step_two_le`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffD_two_one`,
  `Papers.arxiv_2507_09276.countD1_two_one_le_countD0`,
  `Papers.arxiv_2507_09276.coeffD_two_one_two_pos`: generating-function decomposition, exact
  $t_2$-sum formula, lattice bound $\sum_{j \le N/2} t_2(N - 2j) \le N + 1$, positivity of
  $D'(2, 1, n)$, partition inequality $D_1(2, 1, n) \le D_0(2, 1, n)$, and non-vacuity witness.
* `Papers.arxiv_2507_09276.PositiveSeriesCk1Conjecture`,
  `Papers.arxiv_2507_09276.coeffC_zero_one_seven`,
  `Papers.arxiv_2507_09276.not_isPositiveSeries_coeffC_zero_one`,
  `Papers.arxiv_2507_09276.not_unamended_conj_positiveCk1`,
  `Papers.arxiv_2507_09276.PositiveSeriesC24Conjecture`,
  `Papers.arxiv_2507_09276.PositiveSeriesD22Conjecture`,
  `Papers.arxiv_2507_09276.NegativeCoeffsD23Conjecture`,
  `Papers.arxiv_2507_09276.coeffD_two_three_ten_and_twentyTwo`,
  `Papers.arxiv_2507_09276.countD0_lt_countD1_two_three_ten_and_twentyTwo`,
  `Papers.arxiv_2507_09276.EventuallyPositiveDkmConjecture`,
  `Papers.arxiv_2507_09276.eventually_nonneg_coeffD_two_one`,
  `Papers.arxiv_2507_09276.ExistsPositiveSeriesC2mGtFourConjecture`: canonical `Prop` statements,
  conditional partition inequalities, and unconditional boundary/negative-coefficient verifications.

## Source correspondence

Corresponds to Sections 2, 3, 7, and 8 of `GEAMELp7positivity.tex`:
* Conjectures 1 and 2 (`\label{conj positiveCk1}`, lines 252--259):
  `PositiveSeriesCk1Conjecture`, `coeffC_zero_one_seven`, `not_isPositiveSeries_coeffC_zero_one`,
  `not_unamended_conj_positiveCk1`, `PositiveSeriesC24Conjecture`.
* Theorem 5 and Corollary 4 (`\label{thm positiveD21}`, lines 318--325) and
  Section 7 (`\eqref{t2-generating}`, `\eqref{D21 help1}`, `\eqref{key-sum}`, `\eqref{2squares}`,
  lines 563--666): `triangular`, `twoTriangularPairs`, `twoTriangularCount`,
  `triangular_add_triangular_eq_iff_sq`, `tsum_pow_triangular_eq`, `tsum_twoTriangularCount_eq`,
  `tsum_coeffD_two_one_eq_div`, `coeffD_two_one_eq`, `sum_twoTriangularCount_step_two_le`,
  `isPositiveSeries_coeffD_two_one`, `countD1_two_one_le_countD0`.
* Conjectures 3, 4, and 5 (`\label{conj positiveD22}`, lines 334--343):
  `PositiveSeriesD22Conjecture`,
  `NegativeCoeffsD23Conjecture`, `coeffD_two_three_ten_and_twentyTwo`,
  `countD0_lt_countD1_two_three_ten_and_twentyTwo`, `EventuallyPositiveDkmConjecture`,
  `eventually_nonneg_coeffD_two_one`.
* Open Problem 1 (`\label{Problem C2m}`, lines 676--678): `ExistsPositiveSeriesC2mGtFourConjecture`.

## Formalization notes

* In Conjecture 1 (`\label{conj positiveCk1}`, Section 2, line 253 of `arXiv:2507.09276v1`),
  "nonnegative integer $k$" is a minor wording slip for "positive integer $k$", matching the
  standing assumption $k \ge 1$ in Equations `\eqref{main series1}`--`\eqref{main series2}` (line
  126) and Definition 1 (line 157): substituting $k = 0$ into `\eqref{main series1}` annihilates the
  $n = 0$ summand via $(1; q^2)_\infty = 0$ and gives $C'(0, 1, 7) = -1 < 0$
  (`coeffC_zero_one_seven`, `not_isPositiveSeries_coeffC_zero_one`). `PositiveSeriesCk1Conjecture`
  therefore quantifies over $k > 0$.
* In Section 7 (lines 609 and 627 of `arXiv:2507.09276v1`), display `\eqref{eight-1}` lists $(5, 5)$
  twice in place of $(5, 3)$, and display `\eqref{sum-inequality}` omits a factor of $\pi$ on the
  radical term when simplifying $\frac{\pi \cdot 16\sqrt{2}\sqrt{16N + 2}}{32} =
  2\pi\sqrt{2N + 1/4}$. Both the target bound `\eqref{key-sum}`
  (`sum_twoTriangularCount_step_two_le`) and Theorem 5 (`isPositiveSeries_coeffD_two_one`) hold
  unconditionally for every $N \in \mathbb{N}$ and are proved directly here by elementary lattice
  compression and Cauchy--Schwarz.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_09276

/-! ### Triangular numbers and sums of two triangular numbers -/

/-- The $x$-th triangular number $x(x + 1) / 2$ for $x \in \mathbb{N}$. -/
def triangular (x : ℕ) : ℕ :=
  x * (x + 1) / 2

/-- Definitional unfolding of `triangular`. -/
theorem triangular_def (x : ℕ) :
    triangular x = x * (x + 1) / 2 :=
  rfl

/-- Exact doubling identity $2 \cdot \mathrm{triangular}(x) = x(x + 1)$. -/
theorem two_mul_triangular (x : ℕ) :
    2 * triangular x = x * (x + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self x))

/-- The $0$-th triangular number is $0$. -/
@[simp, grind =]
theorem triangular_zero : triangular 0 = 0 :=
  rfl

/-- The $1$-st triangular number is $1$. -/
@[simp, grind =]
theorem triangular_one : triangular 1 = 1 :=
  rfl

/-- The $2$-nd triangular number is $3$. -/
@[simp, grind =]
theorem triangular_two : triangular 2 = 3 :=
  rfl

/-- Step recurrence $\mathrm{triangular}(x + 1) = \mathrm{triangular}(x) + (x + 1)$. -/
theorem triangular_succ (x : ℕ) :
    triangular (x + 1) = triangular x + (x + 1) := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [Nat.mul_add, two_mul_triangular, two_mul_triangular]
  ring

/-- The sequence `triangular` is strictly monotone on $\mathbb{N}$. -/
theorem strictMono_triangular : StrictMono triangular :=
  strictMono_nat_of_lt_succ fun x ↦ by rw [triangular_succ]; omega

/-- The sequence `triangular` is monotone on $\mathbb{N}$. -/
theorem monotone_triangular : Monotone triangular :=
  strictMono_triangular.monotone

/-- The map `triangular : ℕ → ℕ` is injective. -/
theorem triangular_injective : Function.Injective triangular :=
  strictMono_triangular.injective

/-- Lower bound $x \le \mathrm{triangular}(x)$ for every $x \in \mathbb{N}$. -/
theorem le_triangular (x : ℕ) : x ≤ triangular x := by
  have h := two_mul_triangular x
  nlinarith

private lemma triangular_two_mul (b : ℕ) :
    triangular (2 * b) = 2 * b ^ 2 + b := by
  refine Nat.eq_of_mul_eq_mul_left two_pos ?_
  rw [two_mul_triangular]
  ring

/-- The finite set of ordered pairs $(x, y) \in \mathbb{N} \times \mathbb{N}$ whose triangular
numbers sum to $n$. -/
def twoTriangularPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun p ↦ triangular p.1 + triangular p.2 = n

/-- Definitional unfolding of `twoTriangularPairs`. -/
theorem twoTriangularPairs_def (n : ℕ) :
    twoTriangularPairs n =
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        fun p ↦ triangular p.1 + triangular p.2 = n :=
  rfl

/-- Membership in `twoTriangularPairs n` holds if and only if
$\mathrm{triangular}(p_1) + \mathrm{triangular}(p_2) = n$. -/
@[simp, grind =]
theorem mem_twoTriangularPairs_iff {n : ℕ} {p : ℕ × ℕ} :
    p ∈ twoTriangularPairs n ↔ triangular p.1 + triangular p.2 = n := by
  rw [twoTriangularPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩
  · have h1 := le_triangular p.1
    omega
  · have h2 := le_triangular p.2
    omega

/-- Number $t_2(n)$ of ordered pairs of nonnegative integers $(x, y)$ with
$\frac{x(x + 1)}{2} + \frac{y(y + 1)}{2} = n$. -/
def twoTriangularCount (n : ℕ) : ℕ :=
  (twoTriangularPairs n).card

/-- Definitional unfolding of `twoTriangularCount`. -/
theorem twoTriangularCount_def (n : ℕ) :
    twoTriangularCount n = (twoTriangularPairs n).card :=
  rfl

/-- At $n = 0$, $t_2(0) = 1$ via the unique representation $(0, 0)$. -/
@[simp, grind =]
theorem twoTriangularCount_zero : twoTriangularCount 0 = 1 := by
  decide

/-- At $n = 1$, $t_2(1) = 2$ via $(0, 1)$ and $(1, 0)$. -/
@[simp, grind =]
theorem twoTriangularCount_one : twoTriangularCount 1 = 2 := by
  decide

/-- Completing-the-square equivalence between sums of two triangular numbers and sums of two odd
squares: $\frac{x(x + 1)}{2} + \frac{y(y + 1)}{2} = z$ holds if and only if
$(2x + 1)^2 + (2y + 1)^2 = 8z + 2$. -/
theorem triangular_add_triangular_eq_iff_sq (x y z : ℕ) :
    triangular x + triangular y = z ↔ (2 * x + 1) ^ 2 + (2 * y + 1) ^ 2 = 8 * z + 2 := by
  have hident : (2 * x + 1) ^ 2 + (2 * y + 1) ^ 2 = 8 * (triangular x + triangular y) + 2 := by
    calc (2 * x + 1) ^ 2 + (2 * y + 1) ^ 2
        = 4 * (x * (x + 1)) + 4 * (y * (y + 1)) + 2 := by ring
      _ = 4 * (2 * triangular x) + 4 * (2 * triangular y) + 2 := by
          rw [two_mul_triangular, two_mul_triangular]
      _ = 8 * (triangular x + triangular y) + 2 := by ring
  rw [hident]
  omega

/-! ### Gauss's triangular series and generating function for `twoTriangularCount` -/

/-- Gauss's triangular-number product identity on the open unit disk: for $\lVert q \rVert < 1$,
$\sum_{n = 0}^\infty q^{n(n + 1)/2} = \frac{(q^2; q^2)_\infty}{(q; q^2)_\infty}$. -/
theorem tsum_pow_triangular_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ triangular n) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have hne : TauCeti.qPochhammerInf q (q ^ 2) ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq
  simp_rw [triangular_def]
  rw [QSeries.tsum_pow_tri_eq_qPochhammerInf hq]
  refine eq_div_of_mul_eq hne ?_
  calc TauCeti.qPochhammerInf (-q) q * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
          TauCeti.qPochhammerInf q (q ^ 2)
      = (TauCeti.qPochhammerInf q (q ^ 2) * TauCeti.qPochhammerInf (q ^ 2) (q ^ 2)) *
          TauCeti.qPochhammerInf (-q) q := by ring
    _ = TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-q) q := by
          rw [QSeries.qPochhammerInf_odd_mul_even hq]
    _ = TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
          (QSeries.qPochhammerInf_sq_eq_mul_neg hq).symm

private def triFilter (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun x ↦ triangular x = m

private lemma mem_triFilter_iff {m x : ℕ} :
    x ∈ triFilter m ↔ triangular x = m := by
  rw [triFilter, Finset.mem_filter, Finset.mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have hx := le_triangular x
  omega

private lemma card_triFilter_le_one (m : ℕ) : (triFilter m).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb ↦ triangular_injective ?_
  rw [mem_triFilter_iff.mp ha, mem_triFilter_iff.mp hb]

private lemma card_triFilter_triangular (x : ℕ) : (triFilter (triangular x)).card = 1 := by
  have hsub : triFilter (triangular x) = {x} := by
    ext y
    rw [mem_triFilter_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ triangular_injective h, fun h ↦ h ▸ rfl⟩
  rw [hsub, Finset.card_singleton]

private noncomputable def triSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m ↦ ((triFilter m).card : ℤ)

private lemma coeff_triSeries_sq (n : ℕ) :
    PowerSeries.coeff n (triSeries * triSeries) = (twoTriangularCount n : ℤ) := by
  rw [PowerSeries.coeff_mul, twoTriangularCount_def]
  have hmaps : ∀ p ∈ twoTriangularPairs n,
      (triangular p.1, triangular p.2) ∈ Finset.antidiagonal n := fun p hp ↦
    Finset.mem_antidiagonal.mpr (mem_twoTriangularPairs_iff.mp hp)
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ uv ∈ Finset.antidiagonal n,
      ((twoTriangularPairs n).filter
          fun p ↦ (triangular p.1, triangular p.2) = uv).card =
        (triFilter uv.1).card * (triFilter uv.2).card := fun uv huv ↦ by
    have huv_eq := Finset.mem_antidiagonal.mp huv
    have hset : ((twoTriangularPairs n).filter
        fun p ↦ (triangular p.1, triangular p.2) = uv) =
        triFilter uv.1 ×ˢ triFilter uv.2 := by
      ext ⟨x, y⟩
      rw [Finset.mem_filter, mem_twoTriangularPairs_iff, Finset.mem_product, mem_triFilter_iff,
        mem_triFilter_iff, Prod.mk.injEq]
      exact ⟨fun ⟨_, hx, hy⟩ ↦ ⟨hx, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨by omega, hx, hy⟩⟩
    rw [hset, Finset.card_product]
  rw [hcard, Nat.cast_sum]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  rw [hfib uv huv, Nat.cast_mul, triSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]

private lemma summable_norm_coeff_triSeries {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun m : ℕ ↦ ‖((PowerSeries.coeff m triSeries : ℤ) : ℂ) * q ^ m‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  rw [triSeries, PowerSeries.coeff_mk, norm_mul, norm_pow, Int.cast_natCast, Complex.norm_natCast]
  have hle : ((triFilter m).card : ℝ) ≤ 1 := by exact_mod_cast card_triFilter_le_one m
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg q) m) hle

private lemma hasSum_coeff_triSeries {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun m : ℕ ↦ ((PowerSeries.coeff m triSeries : ℤ) : ℂ) * q ^ m)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) := by
  have hs := (summable_norm_coeff_triSeries hq).of_norm.hasSum
  have hsup : ∀ m : ℕ, m ∉ Set.range triangular →
      ((PowerSeries.coeff m triSeries : ℤ) : ℂ) * q ^ m = 0 := fun m hm ↦ by
    have hempty : triFilter m = ∅ := by
      ext x
      simp only [mem_triFilter_iff, Finset.notMem_empty, iff_false]
      exact fun hx ↦ hm ⟨x, hx⟩
    rw [triSeries, PowerSeries.coeff_mk, hempty, Finset.card_empty, Nat.cast_zero, Int.cast_zero,
      zero_mul]
  have hpull := (triangular_injective.hasSum_iff hsup).mpr hs
  have hcongr : HasSum (fun x : ℕ ↦ q ^ triangular x)
      (∑' m : ℕ, ((PowerSeries.coeff m triSeries : ℤ) : ℂ) * q ^ m) := by
    refine hpull.congr_fun fun x ↦ ?_
    dsimp only [Function.comp_apply]
    rw [triSeries, PowerSeries.coeff_mk, card_triFilter_triangular, Nat.cast_one, Int.cast_one,
      one_mul]
  have heq : (∑' m : ℕ, ((PowerSeries.coeff m triSeries : ℤ) : ℂ) * q ^ m) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2) := by
    rw [← hcongr.tsum_eq, tsum_pow_triangular_eq hq]
  exact heq ▸ hs

/-- Absolute summability of $\sum_{n \ge 0} t_2(n)\, q^n$ on the open unit disk
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_twoTriangularCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n : ℕ ↦ ‖(twoTriangularCount n : ℂ) * q ^ n‖ := by
  have h := summable_norm_coeff_mul (summable_norm_coeff_triSeries hq)
    (summable_norm_coeff_triSeries hq)
  refine h.congr fun n ↦ ?_
  rw [coeff_triSeries_sq, Int.cast_natCast]

/-- Analytic generating-function evaluation for $t_2(n)$ on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty t_2(n)\, q^n = \frac{(q^2; q^2)_\infty^2}{(q; q^2)_\infty^2}$. -/
theorem hasSum_twoTriangularCount {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (twoTriangularCount n : ℂ) * q ^ n)
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
  have hmul := hasSum_coeff_mul (hasSum_coeff_triSeries hq) (hasSum_coeff_triSeries hq)
    (summable_norm_coeff_triSeries hq) (summable_norm_coeff_triSeries hq)
  have hval :
      (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) / TauCeti.qPochhammerInf q (q ^ 2)) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 := by ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [coeff_triSeries_sq, Int.cast_natCast]

/-- `tsum` form of `hasSum_twoTriangularCount` on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty t_2(n)\, q^n = \frac{(q^2; q^2)_\infty^2}{(q; q^2)_\infty^2}$. -/
theorem tsum_twoTriangularCount_eq {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (twoTriangularCount n : ℂ) * q ^ n) =
      TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 :=
  (hasSum_twoTriangularCount hq).tsum_eq

/-! ### Generating-function reduction and exact $t_2$-sum formula for $D'(2, m, N)$ -/

private lemma qPochhammerInf_two_mul_four_div_sq {q : ℂ} (hq : ‖q‖ < 1) :
    TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) /
        TauCeti.qPochhammerInf q (q ^ 2) ^ 2 =
      1 / (1 - q ^ 2) *
        (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
          TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    intro h
    have h1 : q ^ 2 = 1 := (sub_eq_zero.mp h).symm
    rw [h1, norm_one] at hq2
    exact lt_irrefl 1 hq2
  have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ 2) 1
  rw [TauCeti.qPochhammer_one, pow_one, show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hshift
  rw [hshift]
  field_simp [h1q2]

/-- Analytic generating-function decomposition for $D'(2, 1, n)$ on $\lVert q \rVert < 1$:
$\sum_{n \ge 0} D'(2, 1, n)\, q^n = \frac{1}{(1 - q)^2} -
\frac{1}{1 - q^2} \frac{(q^2; q^2)_\infty^2}{(q; q^2)_\infty^2}$. -/
theorem tsum_coeffD_two_one_eq_div {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD 2 1 n : ℂ) * q ^ n) =
      1 / (1 - q) ^ 2 -
        1 / (1 - q ^ 2) *
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
  rw [tsum_coeffD_two_one hq, qPochhammerInf_two_mul_four_div_sq hq]

private lemma coeff_mul_invOneSubPow (F : PowerSeries ℤ) {c : ℕ} (hc : 0 < c) (m : ℕ) :
    PowerSeries.coeff m (F * invOneSubPow c) =
      ∑ r ∈ Finset.range (m / c + 1), PowerSeries.coeff (m - c * r) F := by
  rw [PowerSeries.coeff_mul]
  let emb : ℕ → ℕ × ℕ := fun r ↦ (m - c * r, c * r)
  have hemb_mem : ∀ r ∈ Finset.range (m / c + 1), emb r ∈ Finset.antidiagonal m := fun r hr ↦ by
    have hle : c * r ≤ m := by
      have hr' : r ≤ m / c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact (Nat.mul_le_mul_left c hr').trans (Nat.mul_div_le m c)
    exact Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hle)
  have hemb_inj : Set.InjOn emb (Finset.range (m / c + 1)) := fun r₁ _ r₂ _ h ↦
    Nat.eq_of_mul_eq_mul_left hc (Prod.mk.inj h).2
  rw [← Finset.sum_subset (Finset.image_subset_iff.mpr hemb_mem)]
  · rw [Finset.sum_image hemb_inj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [emb]
    rw [coeff_invOneSubPow hc (c * r), ite_eq_left ⟨r, rfl⟩, mul_one]
  · intro uv huv hnot
    have huv_eq := Finset.mem_antidiagonal.mp huv
    have hndvd : ¬ c ∣ uv.2 := by
      rintro ⟨r, hr⟩
      refine hnot (Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr ?_, ?_⟩)
      · have hle : r * c ≤ m := by rw [mul_comm, ← hr]; omega
        exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hc).mpr hle)
      · dsimp only [emb]
        exact Prod.ext (by omega) hr.symm
    rw [coeff_invOneSubPow hc uv.2, ite_eq_right hndvd, mul_zero]

private lemma coeff_seriesCTerm_two_zero (m N : ℕ) :
    PowerSeries.coeff (N + m) (seriesCTerm 2 m 0) =
      ∑ j ∈ Finset.range (N / 2 + 1), (twoTriangularCount (N - 2 * j) : ℤ) := by
  let L : PowerSeries ℤ := evenStepProd 2 * evenStepProd 4 * invOddStepProdSq 0
  let R : PowerSeries ℤ := (triSeries * triSeries) * invOneSubPow 2
  have hLR : (fun d : ℕ ↦ PowerSeries.coeff d L) = fun d : ℕ ↦ PowerSeries.coeff d R := by
    have hL_eval : ∀ {q : ℂ}, ‖q‖ < 1 →
        (Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d L : ℤ) : ℂ) * q ^ d‖) ∧
          HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d L : ℤ) : ℂ) * q ^ d)
            (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ 4) (q ^ 2) /
              TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := fun {q} hq ↦ by
      have h2n := summable_norm_coeff_evenStepProd 2 hq
      have h2h := hasSum_coeff_evenStepProd 2 hq
      have h4n := summable_norm_coeff_evenStepProd 4 hq
      have h4h := hasSum_coeff_evenStepProd 4 hq
      have h0n := summable_norm_coeff_invOddStepProdSq 0 hq
      have h0h := hasSum_coeff_invOddStepProdSq 0 hq
      simp only [mul_zero, zero_add, pow_one] at h0h
      refine ⟨summable_norm_coeff_mul (summable_norm_coeff_mul h2n h4n) h0n, ?_⟩
      rw [div_eq_mul_inv]
      exact hasSum_coeff_mul (hasSum_coeff_mul h2h h4h h2n h4n) h0h
        (summable_norm_coeff_mul h2n h4n) h0n
    have hR_eval : ∀ {q : ℂ}, ‖q‖ < 1 →
        (Summable fun d : ℕ ↦ ‖((PowerSeries.coeff d R : ℤ) : ℂ) * q ^ d‖) ∧
          HasSum (fun d : ℕ ↦ ((PowerSeries.coeff d R : ℤ) : ℂ) * q ^ d)
            (1 / (1 - q ^ 2) *
              (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
                TauCeti.qPochhammerInf q (q ^ 2) ^ 2)) := fun {q} hq ↦ by
      have hTn : Summable fun d : ℕ ↦
          ‖((PowerSeries.coeff d (triSeries * triSeries) : ℤ) : ℂ) * q ^ d‖ :=
        summable_norm_coeff_mul (summable_norm_coeff_triSeries hq)
          (summable_norm_coeff_triSeries hq)
      have hTh : HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d (triSeries * triSeries) : ℤ) : ℂ) * q ^ d)
          (TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
            TauCeti.qPochhammerInf q (q ^ 2) ^ 2) := by
        refine (hasSum_twoTriangularCount hq).congr_fun fun d ↦ ?_
        rw [coeff_triSeries_sq, Int.cast_natCast]
      have hIn := summable_norm_coeff_invOneSubPow two_pos hq
      have hIh := hasSum_coeff_invOneSubPow two_pos hq
      refine ⟨summable_norm_coeff_mul hTn hIn, ?_⟩
      rw [one_div, mul_comm]
      exact hasSum_coeff_mul hTh hIh hTn hIn
    exact intCast_eq_of_tsum_pow_eq_on_unitBall
      (fun hq ↦ (hL_eval hq).1.of_norm)
      (fun hq ↦ (hR_eval hq).1.of_norm)
      (fun hq ↦ by rw [(hL_eval hq).2.tsum_eq, (hR_eval hq).2.tsum_eq,
        qPochhammerInf_two_mul_four_div_sq hq])
  have hterm0 : seriesCTerm 2 m 0 = (PowerSeries.X : PowerSeries ℤ) ^ m * L := by
    simp [seriesCTerm_def, L]
  rw [hterm0, PowerSeries.coeff_X_pow_mul, congrFun hLR N]
  dsimp only [R]
  rw [coeff_mul_invOneSubPow _ two_pos N]
  exact Finset.sum_congr rfl fun j _ ↦ coeff_triSeries_sq (N - 2 * j)

/-- Exact coefficient bridge for $D'(2, m, N)$ ($m > 0$):
$D'(2, m, N) = C'(2, m, N + m) - \sum_{j = 0}^{\lfloor N / 2 \rfloor} t_2(N - 2j)$. -/
theorem coeffD_two_eq_coeffC_sub_sum {m : ℕ} (hm : 0 < m) (N : ℕ) :
    coeffD 2 m N =
      coeffC 2 m (N + m) -
        ∑ j ∈ Finset.range (N / 2 + 1), (twoTriangularCount (N - 2 * j) : ℤ) := by
  rw [coeffD_eq_coeffC_add_sub hm 2 N, coeff_seriesCTerm_two_zero m N]

/-- Exact coefficient formula for $D'(2, 1, N)$: for every $N \in \mathbb{N}$,
$D'(2, 1, N) = (N + 1) - \sum_{j = 0}^{\lfloor N / 2 \rfloor} t_2(N - 2j)$. -/
theorem coeffD_two_one_eq (N : ℕ) :
    coeffD 2 1 N =
      (N + 1 : ℤ) -
        ∑ j ∈ Finset.range (N / 2 + 1), (twoTriangularCount (N - 2 * j) : ℤ) := by
  rw [coeffD_two_eq_coeffC_sub_sum one_pos N, coeffC_two_one, Nat.cast_add, Nat.cast_one]

/-! ### Lattice inequality $\sum_{j \le N/2} t_2(N - 2j) \le N + 1$ and positivity of $D'(2, 1)$ -/

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (s : Finset α) (g : α → ℤ) :
    (∑ i ∈ s, g i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, g i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (g i - g j) ^ 2) =
      2 * ((s.card : ℤ) * (∑ i ∈ s, g i ^ 2) - (∑ i ∈ s, g i) ^ 2) := by
    have hinner : ∀ i : α, (∑ j ∈ s, (g i - g j) ^ 2) =
        (s.card : ℤ) * g i ^ 2 - 2 * (g i * (∑ j ∈ s, g j)) + ∑ j ∈ s, g j ^ 2 := fun i ↦ by
      have h2 : ∀ j : α, (g i - g j) ^ 2 = g i ^ 2 - 2 * (g i * g j) + g j ^ 2 := fun _ ↦ by
        ring
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

private lemma three_mul_sum_two_mul_quad (B : ℕ) :
    3 * (∑ b ∈ Finset.range (B + 1), (2 * (2 * (b : ℤ) ^ 2 + (b : ℤ)))) =
      (B : ℤ) * ((B : ℤ) + 1) * (4 * (B : ℤ) + 5) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- Sharp step-two lattice bound on sums of two triangular numbers: for every $N \in \mathbb{N}$,
$\sum_{j = 0}^{\lfloor N / 2 \rfloor} t_2(N - 2j) \le N + 1$. -/
theorem sum_twoTriangularCount_step_two_le (N : ℕ) :
    (∑ j ∈ Finset.range (N / 2 + 1), twoTriangularCount (N - 2 * j)) ≤ N + 1 := by
  let P : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦
      triangular p.1 + triangular p.2 ≤ N ∧ (triangular p.1 + triangular p.2) % 2 = N % 2
  let Q : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun q ↦
      triangular q.1 + triangular (2 * q.2) ≤ N
  have hsum_eq_P : (∑ j ∈ Finset.range (N / 2 + 1), twoTriangularCount (N - 2 * j)) = P.card := by
    have hmaps : ∀ p ∈ P, (N - (triangular p.1 + triangular p.2)) / 2 ∈
        Finset.range (N / 2 + 1) := fun p hp ↦ by
      have hle := (Finset.mem_filter.mp hp).2.1
      rw [Finset.mem_range]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : 2 * j ≤ N := by
      have := Finset.mem_range.mp hj
      omega
    rw [twoTriangularCount_def]
    congr 1
    ext ⟨x, y⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      mem_twoTriangularPairs_iff]
    constructor
    · intro h
      have h1 := le_triangular x
      have h2 := le_triangular y
      omega
    · rintro ⟨⟨_, hs_le, hs_mod⟩, hdiv⟩
      omega
  have hP_le_Q : P.card ≤ Q.card := by
    refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ ↦ (p.1, p.2 / 2)) (fun ⟨x, y⟩ hp ↦ ?_)
      fun ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq ↦ ?_
    · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hx, hy⟩, hs_le, _⟩ := hp
      simp only [Finset.mem_coe, Q, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨hx, by omega⟩, ?_⟩
      have htri : triangular (2 * (y / 2)) ≤ triangular y := monotone_triangular (by omega)
      omega
    · obtain ⟨hx_eq, hb_eq⟩ := Prod.mk.inj heq
      dsimp only at hx_eq hb_eq
      subst hx_eq
      have hm₁ := (Finset.mem_filter.mp hp₁).2.2
      have hm₂ := (Finset.mem_filter.mp hp₂).2.2
      dsimp only at hm₁ hm₂
      let b : ℕ := y₁ / 2
      have hy₁ : y₁ = 2 * b ∨ y₁ = 2 * b + 1 := by omega
      have hy₂ : y₂ = 2 * b ∨ y₂ = 2 * b + 1 := by omega
      have ht_even : triangular (2 * b) = 2 * (b * b) + b := by
        rw [triangular_two_mul]; ring
      have ht_odd : triangular (2 * b + 1) = 2 * (b * b + b) + b + 1 := by
        rw [triangular_succ, triangular_two_mul]; ring
      rcases hy₁ with h₁ | h₁ <;> rcases hy₂ with h₂ | h₂
      · exact Prod.ext rfl (h₁.trans h₂.symm)
      · exfalso
        rw [h₁, ht_even] at hm₁
        rw [h₂, ht_odd] at hm₂
        omega
      · exfalso
        rw [h₁, ht_odd] at hm₁
        rw [h₂, ht_even] at hm₂
        omega
      · exact Prod.ext rfl (h₁.trans h₂.symm)
  suffices hQ_le : Q.card ≤ N + 1 from hsum_eq_P.trans_le (hP_le_Q.trans hQ_le)
  let Bset : Finset ℕ := (Finset.range (N + 1)).filter fun b ↦ 2 * b ^ 2 + b ≤ N
  have hBne : Bset.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simp⟩⟩
  let B : ℕ := Bset.max' hBne
  have hB_mem : B ∈ Bset := Finset.max'_mem Bset hBne
  have hB_quad : 2 * B ^ 2 + B ≤ N := (Finset.mem_filter.mp hB_mem).2
  have hle_B_of_quad : ∀ b : ℕ, 2 * b ^ 2 + b ≤ N → b ≤ B := fun b hb ↦
    Finset.le_max' Bset b (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hb⟩)
  let F : ℕ → Finset ℕ := fun b ↦
    (Finset.range (N + 1)).filter fun x ↦ triangular x + (2 * b ^ 2 + b) ≤ N
  let c : ℕ → ℕ := fun b ↦ (F b).card
  have hQ_sum : Q.card = ∑ b ∈ Finset.range (B + 1), c b := by
    have hmaps : ∀ q ∈ Q, q.2 ∈ Finset.range (B + 1) := fun q hq ↦ by
      have hle := (Finset.mem_filter.mp hq).2
      rw [triangular_two_mul] at hle
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle_B_of_quad q.2 (by omega)))
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_le_N : b < N + 1 := by
      have := Finset.mem_range.mp hb
      nlinarith
    dsimp only [c]
    refine Finset.card_bij (fun q _ ↦ q.1) (fun q hq ↦ ?_)
      (fun q₁ hq₁ q₂ hq₂ h ↦ Prod.ext h
        ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm))
      fun x hx ↦ ⟨(x, b), ?_, rfl⟩
    · obtain ⟨hq_mem, rfl⟩ := Finset.mem_filter.mp hq
      obtain ⟨hprod, htri⟩ := Finset.mem_filter.mp hq_mem
      rw [triangular_two_mul] at htri
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, htri⟩
    · obtain ⟨hx_range, htri⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hx_range, Finset.mem_range.mpr hb_le_N⟩, ?_⟩, rfl⟩
      rwa [triangular_two_mul]
  have hc_sq : ∀ b ∈ Finset.range (B + 1),
      (c b : ℤ) ^ 2 ≤ 2 * (N : ℤ) - 2 * (2 * (b : ℤ) ^ 2 + (b : ℤ)) + (c b : ℤ) :=
    fun b hb ↦ by
      have hb_le : b ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hb_quad : 2 * b ^ 2 + b ≤ N := by nlinarith
      have h0_mem : 0 ∈ F b :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos N), by simp [hb_quad]⟩
      have hc_pos : 1 ≤ c b := Finset.card_pos.mpr ⟨0, h0_mem⟩
      have hpred_mem : c b - 1 ∈ F b := by
        by_contra hnot
        have hsub : F b ⊆ Finset.range (c b - 1) := fun x hx ↦ by
          rw [Finset.mem_range]
          by_contra hge
          have hle_x : c b - 1 ≤ x := Nat.le_of_not_lt hge
          obtain ⟨hx_range, hx_tri⟩ := Finset.mem_filter.mp hx
          rw [Finset.mem_range] at hx_range
          have hm := monotone_triangular hle_x
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩)
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        change c b ≤ c b - 1 at hcard
        omega
      have htri_le : triangular (c b - 1) + (2 * b ^ 2 + b) ≤ N :=
        (Finset.mem_filter.mp hpred_mem).2
      have hsq_nat : c b ^ 2 = 2 * triangular (c b - 1) + c b := by
        have ht := two_mul_triangular (c b - 1)
        have h1 : c b - 1 + 1 = c b := Nat.sub_add_cancel hc_pos
        rw [h1] at ht
        nlinarith
      have hnat_ineq : c b ^ 2 + 2 * (2 * b ^ 2 + b) ≤ 2 * N + c b := by omega
      have hint : ((c b ^ 2 + 2 * (2 * b ^ 2 + b) : ℕ) : ℤ) ≤ ((2 * N + c b : ℕ) : ℤ) := by
        exact_mod_cast hnat_ineq
      push_cast at hint
      linarith
  set S : ℤ := (Q.card : ℤ)
  have hS_eq : S = ∑ b ∈ Finset.range (B + 1), (c b : ℤ) := by
    dsimp only [S]
    rw [hQ_sum, Nat.cast_sum]
  have hsum_sq_bound :
      3 * (∑ b ∈ Finset.range (B + 1), (c b : ℤ) ^ 2) ≤
        6 * ((B : ℤ) + 1) * (N : ℤ) -
          (B : ℤ) * ((B : ℤ) + 1) * (4 * (B : ℤ) + 5) + 3 * S := by
    have hsum := Finset.sum_le_sum hc_sq
    simp_rw [sub_add_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← hS_eq] at hsum
    have hmul3 : 3 * (∑ b ∈ Finset.range (B + 1), (c b : ℤ) ^ 2) ≤
        3 * (((B : ℤ) + 1) * (2 * (N : ℤ)) + S) -
          3 * (∑ b ∈ Finset.range (B + 1), 2 * (2 * (b : ℤ) ^ 2 + (b : ℤ))) := by
      push_cast at hsum
      linarith
    rw [three_mul_sum_two_mul_quad B] at hmul3
    linarith
  have hcs : S ^ 2 ≤ ((B : ℤ) + 1) * ∑ b ∈ Finset.range (B + 1), (c b : ℤ) ^ 2 := by
    rw [hS_eq]
    simpa [Finset.card_range] using sq_sum_le_card_mul_sum_sq (Finset.range (B + 1))
      (fun b ↦ (c b : ℤ))
  have hquad_S :
      3 * (S ^ 2 - ((B : ℤ) + 1) * S) ≤
        ((B : ℤ) + 1) *
          (6 * ((B : ℤ) + 1) * (N : ℤ) - (B : ℤ) * ((B : ℤ) + 1) * (4 * (B : ℤ) + 5)) := by
    have hB1_nn : (0 : ℤ) ≤ (B : ℤ) + 1 := by positivity
    have h1 : 3 * S ^ 2 ≤
        ((B : ℤ) + 1) * (3 * ∑ b ∈ Finset.range (B + 1), (c b : ℤ) ^ 2) := by linarith
    have h2 : ((B : ℤ) + 1) * (3 * ∑ b ∈ Finset.range (B + 1), (c b : ℤ) ^ 2) ≤
        ((B : ℤ) + 1) *
          (6 * ((B : ℤ) + 1) * (N : ℤ) -
            (B : ℤ) * ((B : ℤ) + 1) * (4 * (B : ℤ) + 5) + 3 * S) :=
      mul_le_mul_of_nonneg_left hsum_sq_bound hB1_nn
    linarith
  by_contra hgt
  have hS_ge : (N : ℤ) + 2 ≤ S := by
    dsimp only [S]
    omega
  have hB_le_N : (B : ℤ) ≤ (N : ℤ) := by
    exact_mod_cast (by nlinarith : B ≤ N)
  have hmono :
      ((N : ℤ) + 2) ^ 2 - ((B : ℤ) + 1) * ((N : ℤ) + 2) ≤ S ^ 2 - ((B : ℤ) + 1) * S := by
    have hdiff :
        (S ^ 2 - ((B : ℤ) + 1) * S) - (((N : ℤ) + 2) ^ 2 - ((B : ℤ) + 1) * ((N : ℤ) + 2)) =
          (S - ((N : ℤ) + 2)) * (S + ((N : ℤ) + 2) - ((B : ℤ) + 1)) := by ring
    have hpos1 : 0 ≤ S - ((N : ℤ) + 2) := by linarith
    have hpos2 : 0 ≤ S + ((N : ℤ) + 2) - ((B : ℤ) + 1) := by linarith
    linarith [mul_nonneg hpos1 hpos2]
  let bZ : ℤ := (B : ℤ)
  let t : ℤ := (N : ℤ) - (2 * bZ ^ 2 + bZ)
  have ht_nn : 0 ≤ t := by
    dsimp only [t, bZ]
    have hcast : ((2 * B ^ 2 + B : ℕ) : ℤ) ≤ (N : ℤ) := by exact_mod_cast hB_quad
    push_cast at hcast
    linarith
  have hN_sub : (N : ℤ) = 2 * bZ ^ 2 + bZ + t := by dsimp only [t]; ring
  have hpoly :
      3 * (((N : ℤ) + 2) ^ 2 - (bZ + 1) * ((N : ℤ) + 2)) -
          (bZ + 1) * (6 * (bZ + 1) * (N : ℤ) - bZ * (bZ + 1) * (4 * bZ + 5)) =
        3 * t ^ 2 + 3 * (bZ - 1) * (2 * bZ - 1) * t +
          (2 * bZ ^ 2 - 3 * bZ) ^ 2 + bZ ^ 2 * (bZ - 1) + 2 * bZ + 6 := by
    rw [hN_sub]
    ring
  have hle_zero :
      3 * (((N : ℤ) + 2) ^ 2 - (bZ + 1) * ((N : ℤ) + 2)) -
          (bZ + 1) * (6 * (bZ + 1) * (N : ℤ) - bZ * (bZ + 1) * (4 * bZ + 5)) ≤ 0 := by
    dsimp only [bZ]
    linarith
  have hpos_rhs :
      0 < 3 * t ^ 2 + 3 * (bZ - 1) * (2 * bZ - 1) * t +
          (2 * bZ ^ 2 - 3 * bZ) ^ 2 + bZ ^ 2 * (bZ - 1) + 2 * bZ + 6 := by
    rcases Nat.eq_zero_or_pos B with hB0 | hB_pos
    · have hb0 : bZ = 0 := by simp [bZ, hB0]
      rw [hb0]
      nlinarith [sq_nonneg t]
    · have hb1 : 1 ≤ bZ := by dsimp only [bZ]; exact_mod_cast hB_pos
      have ht1 : 0 ≤ 3 * (bZ - 1) * (2 * bZ - 1) * t :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) ht_nn
      have hb_term : 0 ≤ bZ ^ 2 * (bZ - 1) := mul_nonneg (sq_nonneg bZ) (by linarith)
      nlinarith [sq_nonneg t, sq_nonneg (2 * bZ ^ 2 - 3 * bZ)]
  linarith

/-- Positivity of the generating series $\sum_{n \ge 0} D'(2, 1, n)\, q^n$:
$0 \le D'(2, 1, n)$ for every $n \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffD_two_one : IsPositiveSeries (coeffD 2 1) := fun N ↦ by
  rw [coeffD_two_one_eq]
  have hle : (∑ j ∈ Finset.range (N / 2 + 1), (twoTriangularCount (N - 2 * j) : ℤ)) ≤
      (N + 1 : ℤ) := by
    exact_mod_cast sum_twoTriangularCount_step_two_le N
  linarith

/-- Two-color partition inequality $D_1(2, 1, n) \le D_0(2, 1, n)$ for every $n \in \mathbb{N}$:
among two-color partitions of $n$ whose smallest part $s(\pi)$ is even, occurs only in blue with
multiplicity $1$, has all larger even blue parts at least $s(\pi) + 4$, and has distinct larger even
parts of each color, at least as many have an even number of larger even parts as have an odd
number. -/
theorem countD1_two_one_le_countD0 (n : ℕ) : countD1 2 1 n ≤ countD0 2 1 n :=
  (isPositiveSeries_coeffD_iff_countD1_le_countD0 two_pos one_pos).mp
    isPositiveSeries_coeffD_two_one n

/-- Non-vacuity witness for $D'(2, 1)$: $D'(2, 1, 2) = 1$ and $D_0(2, 1, 2) > 0$. -/
theorem coeffD_two_one_two_pos : coeffD 2 1 2 = 1 ∧ 0 < countD0 2 1 2 := by
  have ht2 : twoTriangularCount 2 = 1 := by decide
  have hc : coeffD 2 1 2 = 1 := by
    rw [coeffD_two_one_eq 2]
    norm_num [Finset.sum_range_succ, ht2, twoTriangularCount_zero]
  refine ⟨hc, ?_⟩
  have hbridge := coeffD_eq_countD0_sub_countD1 two_pos one_pos 2
  omega

/-! ### Conjectures 1--5, Open Problem 1, and concrete negative-coefficient verifications -/

/-- Conjecture that for every positive integer $k$, the odd-smallest-part series
$\sum_{n \ge 0} C'(k, 1, n)\, q^n$ is positive. -/
def PositiveSeriesCk1Conjecture : Prop :=
  ∀ k : ℕ, 0 < k → IsPositiveSeries (coeffC k 1)

/-- Definitional unfolding of `PositiveSeriesCk1Conjecture`. -/
theorem positiveSeriesCk1Conjecture_def :
    PositiveSeriesCk1Conjecture = (∀ k : ℕ, 0 < k → IsPositiveSeries (coeffC k 1)) :=
  rfl

/-- Equivalence characterizing `PositiveSeriesCk1Conjecture`. -/
@[simp, grind =]
theorem positiveSeriesCk1Conjecture_iff :
    PositiveSeriesCk1Conjecture ↔ ∀ k : ℕ, 0 < k → IsPositiveSeries (coeffC k 1) :=
  Iff.rfl

/-- Conditional partition consequence of `PositiveSeriesCk1Conjecture`: for every $k > 0$ and
$n \in \mathbb{N}$, $C_1(k, 1, n) \le C_0(k, 1, n)$. -/
theorem countC1_le_countC0_of_positiveSeriesCk1Conjecture (h : PositiveSeriesCk1Conjecture)
    {k : ℕ} (hk : 0 < k) (n : ℕ) :
    countC1 k 1 n ≤ countC0 k 1 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 hk one_pos).mp (h k hk) n

private lemma coeff_evenStepProd_of_pos_lt {a d : ℕ} (hd : 0 < d) (hda : d < a) :
    PowerSeries.coeff d (evenStepProd a) = 0 := by
  have hq0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by simp
  have hp :=
    PowerSeries.hasProd_one_sub_mul_pow ((PowerSeries.X : PowerSeries ℤ) ^ (a + 2)) hq0
  have heq : (fun r : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2) *
      ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ r) =
      fun r : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1)) := by
    funext r
    rw [← pow_mul, ← pow_add, show a + 2 + 2 * r = a + 2 * (r + 1) by omega]
  rw [heq] at hp
  rw [evenStepProd_def, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hda), sub_zero, hp.tprod_eq, PowerSeries.coeff_mk]
  have h1 : PowerSeries.coeff d
      (∏ j ∈ Finset.range (d + 1),
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (j + 1)))) =
      PowerSeries.coeff d
        (∏ j ∈ (∅ : Finset ℕ),
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (j + 1)))) :=
    PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.empty_subset (Finset.range (d + 1))) fun j _ ↦ by
        rw [show (1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (j + 1)) - 1 =
          -((PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (j + 1))) by ring]
        exact dvd_neg.mpr (pow_dvd_pow _ (by omega))
  rw [h1, Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right hd.ne']

private lemma evenStepProd_eq_one_sub_X_pow_mul (a : ℕ) :
    evenStepProd a =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ a) * evenStepProd (a + 2) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · have hq_eq : ∀ {q : ℂ}, ‖q‖ < 1 →
        (Summable fun d : ℕ ↦
          ‖((PowerSeries.coeff d
              ((1 - (PowerSeries.X : PowerSeries ℤ) ^ a) * evenStepProd (a + 2)) : ℤ) : ℂ) *
            q ^ d‖) ∧
          HasSum (fun d : ℕ ↦
            ((PowerSeries.coeff d
                ((1 - (PowerSeries.X : PowerSeries ℤ) ^ a) * evenStepProd (a + 2)) : ℤ) : ℂ) *
              q ^ d)
            (TauCeti.qPochhammerInf (q ^ a) (q ^ 2)) := fun {q} hq ↦ by
      have h1n : Summable fun d : ℕ ↦
          ‖((PowerSeries.coeff d
              ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ a) : ℤ) : ℂ) * q ^ d‖ := by
        refine summable_of_ne_finset_zero (s := {0, a}) fun d hd ↦ ?_
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hd
        rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ite_eq_right hd.1,
          ite_eq_right hd.2, sub_zero, Int.cast_zero, zero_mul, norm_zero]
      have h1h : HasSum (fun d : ℕ ↦
          ((PowerSeries.coeff d
              ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ a) : ℤ) : ℂ) * q ^ d)
          (1 - q ^ a) := by
        have hc0 : HasSum (fun d : ℕ ↦
            ((PowerSeries.coeff d (1 : PowerSeries ℤ) : ℤ) : ℂ) * q ^ d) 1 := by
          refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun d ↦ ?_
          rw [PowerSeries.coeff_one]
          split_ifs with h0 <;> simp [h0]
        have hca : HasSum (fun d : ℕ ↦
            ((PowerSeries.coeff d ((PowerSeries.X : PowerSeries ℤ) ^ a) : ℤ) : ℂ) * q ^ d)
            (q ^ a) := by
          refine (hasSum_ite_eq a (q ^ a)).congr_fun fun d ↦ ?_
          rw [PowerSeries.coeff_X_pow]
          split_ifs with h0 <;> simp [h0]
        exact (hc0.sub hca).congr_fun fun d ↦ by rw [map_sub, Int.cast_sub, sub_mul]
      have h2n := summable_norm_coeff_evenStepProd (a + 2) hq
      have h2h := hasSum_coeff_evenStepProd (a + 2) hq
      have hq2 : ‖q ^ 2‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
      have hshift := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq2 (q ^ a) 1
      rw [TauCeti.qPochhammer_one, pow_one, ← pow_add] at hshift
      refine ⟨summable_norm_coeff_mul h1n h2n, ?_⟩
      rw [hshift]
      exact hasSum_coeff_mul h1h h2h h1n h2n
    have heq := intCast_eq_of_tsum_pow_eq_on_unitBall
      (fun hq ↦ (summable_norm_coeff_evenStepProd a hq).of_norm)
      (fun hq ↦ (hq_eq hq).1.of_norm)
      (fun hq ↦ by rw [tsum_coeff_evenStepProd a hq, (hq_eq hq).2.tsum_eq])
    ext d
    exact congrFun heq d

private lemma coeff_invOddStepProdSq_eq_zero_of_lt {n d : ℕ} (hd0 : 0 < d) (hd : d < 2 * n + 1) :
    PowerSeries.coeff d (invOddStepProdSq n) = 0 := by
  rw [coeff_invOddStepProdSq_eq, Int.natCast_eq_zero,
    ← Combinatorics.card_coloredPartition _ d, Fintype.card_eq_zero_iff]
  refine ⟨fun π ↦ ?_⟩
  have hne : π.parts ≠ 0 := fun h0 ↦ by
    have hs := π.parts_sum
    rw [h0, Multiset.map_zero, Multiset.sum_zero] at hs
    omega
  obtain ⟨⟨a, c⟩, hp⟩ := Multiset.exists_mem_of_ne_zero hne
  have hcol := π.parts_color hp
  have hle : a ≤ d := by
    rw [← π.parts_sum]
    exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
  dsimp only at hcol
  split_ifs at hcol with hcond
  · omega
  · omega

private lemma coeff_four_invOddStepProdSq_one :
    PowerSeries.coeff 4 (invOddStepProdSq 1) = 0 := by
  rw [coeff_invOddStepProdSq_eq, Int.natCast_eq_zero,
    ← Combinatorics.card_coloredPartition _ 4, Fintype.card_eq_zero_iff]
  refine ⟨fun π ↦ ?_⟩
  have hparts_eq_three : ∀ p ∈ π.parts, p.1 = 3 := fun p hp ↦ by
    have hcol := π.parts_color hp
    have hle : p.1 ≤ 4 := by
      rw [← π.parts_sum]
      exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem Prod.fst hp)
    split_ifs at hcol with hcond
    · obtain ⟨_, ⟨r, hr⟩⟩ := hcond
      omega
    · omega
  have hmap : π.parts.map Prod.fst = Multiset.replicate π.parts.card 3 := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hx
    exact hparts_eq_three p hp
  have hsum := π.parts_sum
  rw [hmap, Multiset.sum_replicate, smul_eq_mul] at hsum
  omega

/-- Boundary evaluation at $k = 0$: $C'(0, 1, 7) = -1$, showing that the standing hypothesis
$k \ge 1$ cannot be relaxed to $k \ge 0$. -/
theorem coeffC_zero_one_seven : coeffC 0 1 7 = -1 := by
  rw [coeffC_eq_sum_range one_pos 0 7]
  have hgt : ∀ j : ℕ, 4 ≤ j → PowerSeries.coeff 7 (seriesCTerm 0 1 j) = 0 := fun j hj ↦ by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have hj0 : PowerSeries.coeff 7 (seriesCTerm 0 1 0) = 0 := by
    simp [seriesCTerm_def]
  have hj3 : PowerSeries.coeff 7 (seriesCTerm 0 1 3) = 1 := by
    rw [seriesCTerm_def, show 1 * (2 * 3 + 1) = 7 by omega,
      show 2 * 3 + 2 = 8 by omega, show 2 * 3 + 2 * 0 = 6 by omega,
      PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_evenStepProd (by decide), constantCoeff_evenStepProd (by decide),
      constantCoeff_invOddStepProdSq, one_mul, one_mul]
  have hj2 : PowerSeries.coeff 7 (seriesCTerm 0 1 2) = 0 := by
    rw [seriesCTerm_def, show 1 * (2 * 2 + 1) = 5 by omega,
      show 2 * 2 + 2 = 6 by omega, show 2 * 2 + 2 * 0 = 4 by omega,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by decide), show 7 - 5 = 2 by rfl,
      PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    have huv_eq := Finset.mem_antidiagonal.mp huv
    rcases Nat.eq_zero_or_pos uv.2 with h20 | h2pos
    · have hu1 : uv.1 = 2 := by omega
      rw [hu1, PowerSeries.coeff_mul]
      have h0 : ∑ wz ∈ Finset.antidiagonal 2,
          PowerSeries.coeff wz.1 (evenStepProd 6) * PowerSeries.coeff wz.2 (evenStepProd 4) = 0 :=
        Finset.sum_eq_zero fun wz hwz ↦ by
          have hwz_eq := Finset.mem_antidiagonal.mp hwz
          rcases Nat.eq_zero_or_pos wz.1 with hw0 | hwpos
          · have hz2 : wz.2 = 2 := by omega
            rw [hz2, coeff_evenStepProd_of_pos_lt two_pos (by decide), mul_zero]
          · rw [coeff_evenStepProd_of_pos_lt hwpos (by omega), zero_mul]
      rw [h0, zero_mul]
    · rw [coeff_invOddStepProdSq_eq_zero_of_lt h2pos (by omega), mul_zero]
  have hj1 : PowerSeries.coeff 7 (seriesCTerm 0 1 1) = -2 := by
    rw [seriesCTerm_def, show 1 * (2 * 1 + 1) = 3 by omega,
      show 2 * 1 + 2 = 4 by omega, show 2 * 1 + 2 * 0 = 2 by omega,
      PowerSeries.coeff_X_pow_mul', ite_eq_left (by decide), show 7 - 3 = 4 by rfl]
    have hE4_0 : PowerSeries.coeff 0 (evenStepProd 4) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evenStepProd (by decide)]
    have hE4_1 : PowerSeries.coeff 1 (evenStepProd 4) = 0 :=
      coeff_evenStepProd_of_pos_lt one_pos (by decide)
    have hE4_2 : PowerSeries.coeff 2 (evenStepProd 4) = 0 :=
      coeff_evenStepProd_of_pos_lt two_pos (by decide)
    have hE4_3 : PowerSeries.coeff 3 (evenStepProd 4) = 0 :=
      coeff_evenStepProd_of_pos_lt (by decide) (by decide)
    have hE4_4 : PowerSeries.coeff 4 (evenStepProd 4) = -1 := by
      rw [evenStepProd_eq_one_sub_X_pow_mul 4, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        coeff_evenStepProd_of_pos_lt (by decide) (by decide),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evenStepProd (by decide)]
      norm_num
    have hE2_0 : PowerSeries.coeff 0 (evenStepProd 2) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_evenStepProd (by decide)]
    have hE2_1 : PowerSeries.coeff 1 (evenStepProd 2) = 0 :=
      coeff_evenStepProd_of_pos_lt one_pos (by decide)
    have hE2_4 : PowerSeries.coeff 4 (evenStepProd 2) = -1 := by
      rw [evenStepProd_eq_one_sub_X_pow_mul 2, show 2 + 2 = 4 by rfl, sub_mul, one_mul, map_sub,
        PowerSeries.coeff_X_pow_mul', ite_eq_left (by decide), show 4 - 2 = 2 by rfl, hE4_4, hE4_2,
        sub_zero]
    have hE42_1 : PowerSeries.coeff 1 (evenStepProd 4 * evenStepProd 2) = 0 := by
      rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide]
      simp [hE4_0, hE4_1, hE2_0, hE2_1]
    have hE42_4 : PowerSeries.coeff 4 (evenStepProd 4 * evenStepProd 2) = -2 := by
      rw [PowerSeries.coeff_mul,
        show Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} by decide]
      simp [hE4_0, hE4_1, hE4_2, hE4_3, hE4_4, hE2_0, hE2_1, hE2_4]
    have hI_1 : PowerSeries.coeff 1 (invOddStepProdSq 1) = 0 :=
      coeff_invOddStepProdSq_eq_zero_of_lt one_pos (by decide)
    have hI_2 : PowerSeries.coeff 2 (invOddStepProdSq 1) = 0 :=
      coeff_invOddStepProdSq_eq_zero_of_lt two_pos (by decide)
    have hI_0 : PowerSeries.coeff 0 (invOddStepProdSq 1) = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_invOddStepProdSq]
    rw [PowerSeries.coeff_mul,
      show Finset.antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} by decide]
    simp [coeff_four_invOddStepProdSq_one, hE42_1, hI_2, hI_1, hE42_4, hI_0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [hj0, hj1, hj2, hj3, hgt 4 (by decide), hgt 5 (by decide), hgt 6 (by decide),
    hgt 7 (by decide)]
  norm_num

/-- The boundary series $\sum_{n \ge 0} C'(0, 1, n)\, q^n$ is not positive. -/
theorem not_isPositiveSeries_coeffC_zero_one : ¬ IsPositiveSeries (coeffC 0 1) := by
  intro h
  have h7 := h 7
  rw [coeffC_zero_one_seven] at h7
  omega

/-- Direct disproof of the unamended nonnegative-integer formulation of Conjecture 1: $\sum_{n
\ge 0} C'(k, 1, n)\, q^n$ fails to be positive at $k = 0$
since $C'(0, 1, 7) = -1 < 0$. -/
theorem not_unamended_conj_positiveCk1 :
    ¬ (∀ k : ℕ, IsPositiveSeries (coeffC k 1)) :=
  fun h ↦ not_isPositiveSeries_coeffC_zero_one (h 0)

/-- Conjecture that the odd-smallest-part series $\sum_{n \ge 0} C'(2, 4, n)\, q^n$ is positive. -/
def PositiveSeriesC24Conjecture : Prop :=
  IsPositiveSeries (coeffC 2 4)

/-- Definitional unfolding of `PositiveSeriesC24Conjecture`. -/
theorem positiveSeriesC24Conjecture_def :
    PositiveSeriesC24Conjecture = IsPositiveSeries (coeffC 2 4) :=
  rfl

/-- Equivalence characterizing `PositiveSeriesC24Conjecture`. -/
@[simp, grind =]
theorem positiveSeriesC24Conjecture_iff :
    PositiveSeriesC24Conjecture ↔ IsPositiveSeries (coeffC 2 4) :=
  Iff.rfl

/-- Conditional partition consequence of `PositiveSeriesC24Conjecture`:
$C_1(2, 4, n) \le C_0(2, 4, n)$ for every $n \in \mathbb{N}$. -/
theorem countC1_two_four_le_countC0_of_conjecture (h : PositiveSeriesC24Conjecture) (n : ℕ) :
    countC1 2 4 n ≤ countC0 2 4 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 two_pos (by decide)).mp h n

/-- Conjecture that the even-smallest-part series $\sum_{n \ge 0} D'(2, 2, n)\, q^n$ is
positive. -/
def PositiveSeriesD22Conjecture : Prop :=
  IsPositiveSeries (coeffD 2 2)

/-- Definitional unfolding of `PositiveSeriesD22Conjecture`. -/
theorem positiveSeriesD22Conjecture_def :
    PositiveSeriesD22Conjecture = IsPositiveSeries (coeffD 2 2) :=
  rfl

/-- Equivalence characterizing `PositiveSeriesD22Conjecture`. -/
@[simp, grind =]
theorem positiveSeriesD22Conjecture_iff :
    PositiveSeriesD22Conjecture ↔ IsPositiveSeries (coeffD 2 2) :=
  Iff.rfl

/-- Conditional partition consequence of `PositiveSeriesD22Conjecture`:
$D_1(2, 2, n) \le D_0(2, 2, n)$ for every $n \in \mathbb{N}$. -/
theorem countD1_two_two_le_countD0_of_conjecture (h : PositiveSeriesD22Conjecture) (n : ℕ) :
    countD1 2 2 n ≤ countD0 2 2 n :=
  (isPositiveSeries_coeffD_iff_countD1_le_countD0 two_pos two_pos).mp h n

/-- Conjecture that the only negative coefficients of $\sum_{n \ge 0} D'(2, 3, n)\, q^n$ occur at
$n = 10$ and $n = 22$. -/
def NegativeCoeffsD23Conjecture : Prop :=
  ∀ n : ℕ, coeffD 2 3 n < 0 ↔ n = 10 ∨ n = 22

/-- Definitional unfolding of `NegativeCoeffsD23Conjecture`. -/
theorem negativeCoeffsD23Conjecture_def :
    NegativeCoeffsD23Conjecture = (∀ n : ℕ, coeffD 2 3 n < 0 ↔ n = 10 ∨ n = 22) :=
  rfl

/-- Equivalence characterizing `NegativeCoeffsD23Conjecture`. -/
@[simp, grind =]
theorem negativeCoeffsD23Conjecture_iff :
    NegativeCoeffsD23Conjecture ↔ ∀ n : ℕ, coeffD 2 3 n < 0 ↔ n = 10 ∨ n = 22 :=
  Iff.rfl

/-- Conditional partition consequence of `NegativeCoeffsD23Conjecture`: for every
$n \notin \{10, 22\}$, $D_1(2, 3, n) \le D_0(2, 3, n)$. -/
theorem countD1_two_three_le_countD0_of_conjecture (h : NegativeCoeffsD23Conjecture) {n : ℕ}
    (hn10 : n ≠ 10) (hn22 : n ≠ 22) :
    countD1 2 3 n ≤ countD0 2 3 n := by
  have hnot_lt : ¬ coeffD 2 3 n < 0 := by
    rw [h n]
    exact not_or.mpr ⟨hn10, hn22⟩
  exact (nonneg_coeffD_iff_countD1_le_countD0 two_pos (by decide) n).mp (not_lt.mp hnot_lt)

private def triInvCoeff (c₁ c₂ m : ℕ) : ℤ :=
  ∑ r₂ ∈ Finset.range (m / c₂ + 1), (((m - c₂ * r₂) / c₁ + 1 : ℕ) : ℤ)

private def core23Coeff (n d : ℕ) : ℤ :=
  let a := 2 * n + 2
  let b := 2 * n + 4
  let c₁ := 2 * n + 3
  let c₂ := 2 * n + 5
  triInvCoeff c₁ c₂ d -
    (if a ≤ d then triInvCoeff c₁ c₂ (d - a) else 0) -
    (if b ≤ d then triInvCoeff c₁ c₂ (d - b) else 0) +
    (if a + b ≤ d then triInvCoeff c₁ c₂ (d - (a + b)) else 0)

private lemma coeff_three_invs_eq_triInvCoeff {c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (m : ℕ) :
    PowerSeries.coeff m (invOneSubPow 1 * invOneSubPow c₁ * invOneSubPow c₂) =
      triInvCoeff c₁ c₂ m := by
  have htwo : ∀ k : ℕ, PowerSeries.coeff k (invOneSubPow 1 * invOneSubPow c₁) =
      (((k / c₁ + 1 : ℕ) : ℤ)) := fun k ↦ by
    rw [coeff_mul_invOneSubPow _ hc₁ k]
    have h1 : ∀ r ∈ Finset.range (k / c₁ + 1),
        PowerSeries.coeff (k - c₁ * r) (invOneSubPow 1) = 1 := fun r _ ↦ by
      rw [coeff_invOneSubPow one_pos, ite_eq_left (one_dvd _)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [coeff_mul_invOneSubPow _ hc₂ m, triInvCoeff]
  exact Finset.sum_congr rfl fun r₂ _ ↦ htwo (m - c₂ * r₂)

private lemma coeffC_two_three_add_three (N : ℕ) :
    coeffC 2 3 (N + 3) = ∑ n ∈ Finset.range (N + 1), core23Coeff n (N - n) := by
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp seriesC_two_three.1
    (N + 3)
  rw [coeffC_def, ← hcoeff.tsum_eq]
  have hvan : ∀ n : ℕ, n ∉ Finset.range (N + 1) →
      PowerSeries.coeff (N + 3)
        ((PowerSeries.X : PowerSeries ℤ) ^ (n + 3) *
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
            (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
            (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5)))) = 0 :=
    fun n hn ↦ by
      have hge : N + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [tsum_eq_sum hvan]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
    show N + 3 - (n + 3) = N - n by omega]
  set d := N - n
  set H := invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5)
  have hexp :
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) * H =
        H - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2) * H -
          (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4) * H +
          (PowerSeries.X : PowerSeries ℤ) ^ ((2 * n + 2) + (2 * n + 4)) * H := by
    rw [pow_add]
    ring
  rw [hexp, map_add, map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul']
  have hc₁ : 0 < 2 * n + 3 := by omega
  have hc₂ : 0 < 2 * n + 5 := by omega
  dsimp only [core23Coeff]
  simp only [H, coeff_three_invs_eq_triInvCoeff hc₁ hc₂]

private lemma twoTriangularCount_eq_card_seven {m : ℕ} (hm : m ≤ 22) :
    twoTriangularCount m =
      ((Finset.range 7 ×ˢ Finset.range 7).filter
        fun p ↦ triangular p.1 + triangular p.2 = m).card := by
  rw [twoTriangularCount_def]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, mem_twoTriangularPairs_iff]
  refine ⟨fun h ↦ ⟨⟨?_, ?_⟩, h⟩, And.right⟩
  · by_contra hx7
    have hge : triangular 7 ≤ triangular x := monotone_triangular (by omega)
    have ht7 : triangular 7 = 28 := rfl
    omega
  · by_contra hy7
    have hge : triangular 7 ≤ triangular y := monotone_triangular (by omega)
    have ht7 : triangular 7 = 28 := rfl
    omega

/-- Unconditional verification of the two negative values in `NegativeCoeffsD23Conjecture`:
$D'(2, 3, 10) = -1$ and $D'(2, 3, 22) = -1$. -/
theorem coeffD_two_three_ten_and_twentyTwo :
    coeffD 2 3 10 = -1 ∧ coeffD 2 3 22 = -1 := by
  have ht2 : twoTriangularCount 2 = 1 := by decide
  have ht4 : twoTriangularCount 4 = 2 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht6 : twoTriangularCount 6 = 3 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht8 : twoTriangularCount 8 = 0 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht10 : twoTriangularCount 10 = 2 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht12 : twoTriangularCount 12 = 1 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht14 : twoTriangularCount 14 = 0 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht16 : twoTriangularCount 16 = 4 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht18 : twoTriangularCount 18 = 2 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht20 : twoTriangularCount 20 = 1 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have ht22 : twoTriangularCount 22 = 2 := by
    rw [twoTriangularCount_eq_card_seven (by decide)]; decide
  have hC13 : coeffC 2 3 (10 + 3) = 8 := by
    rw [coeffC_two_three_add_three 10]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, core23Coeff, triInvCoeff]
    norm_num [Finset.sum_range_succ]
  have hC25 : coeffC 2 3 (22 + 3) = 18 := by
    rw [coeffC_two_three_add_three 22]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, core23Coeff, triInvCoeff]
    norm_num [Finset.sum_range_succ]
  have h10 : coeffD 2 3 10 = -1 := by
    rw [coeffD_two_eq_coeffC_sub_sum (by decide) 10, hC13]
    norm_num [Finset.sum_range_succ, twoTriangularCount_zero, ht2, ht4, ht6, ht8, ht10]
  have h22 : coeffD 2 3 22 = -1 := by
    rw [coeffD_two_eq_coeffC_sub_sum (by decide) 22, hC25]
    norm_num [Finset.sum_range_succ, twoTriangularCount_zero, ht2, ht4, ht6, ht8, ht10, ht12,
      ht14, ht16, ht18, ht20, ht22]
  exact ⟨h10, h22⟩

/-- Strict partition-count reversals witnessing the two negative coefficients of $D'(2, 3, n)$:
$D_0(2, 3, 10) < D_1(2, 3, 10)$ and $D_0(2, 3, 22) < D_1(2, 3, 22)$. -/
theorem countD0_lt_countD1_two_three_ten_and_twentyTwo :
    countD0 2 3 10 < countD1 2 3 10 ∧ countD0 2 3 22 < countD1 2 3 22 := by
  obtain ⟨h10, h22⟩ := coeffD_two_three_ten_and_twentyTwo
  have hb10 := coeffD_eq_countD0_sub_countD1 (k := 2) (m := 3) two_pos (by decide) 10
  have hb22 := coeffD_eq_countD0_sub_countD1 (k := 2) (m := 3) two_pos (by decide) 22
  exact ⟨by omega, by omega⟩

/-- Conjecture that whenever $0 < m < k$, the even-smallest-part series
$\sum_{n \ge 0} D'(k, m, n)\, q^n$ is eventually nonnegative ($0 \le D'(k, m, n)$ for all
sufficiently large $n$). -/
def EventuallyPositiveDkmConjecture : Prop :=
  ∀ k m : ℕ, 0 < m → m < k → ∀ᶠ n in Filter.atTop, 0 ≤ coeffD k m n

/-- Definitional unfolding of `EventuallyPositiveDkmConjecture`. -/
theorem eventuallyPositiveDkmConjecture_def :
    EventuallyPositiveDkmConjecture =
      (∀ k m : ℕ, 0 < m → m < k → ∀ᶠ n in Filter.atTop, 0 ≤ coeffD k m n) :=
  rfl

/-- Equivalence characterizing `EventuallyPositiveDkmConjecture`. -/
@[simp, grind =]
theorem eventuallyPositiveDkmConjecture_iff :
    EventuallyPositiveDkmConjecture ↔
      ∀ k m : ℕ, 0 < m → m < k → ∀ᶠ n in Filter.atTop, 0 ≤ coeffD k m n :=
  Iff.rfl

/-- Conditional partition consequence of `EventuallyPositiveDkmConjecture`: for $0 < m < k$,
$D_1(k, m, n) \le D_0(k, m, n)$ holds for all sufficiently large $n$. -/
theorem eventually_countD1_le_countD0_of_conjecture (h : EventuallyPositiveDkmConjecture)
    {k m : ℕ} (hm : 0 < m) (hmk : m < k) :
    ∀ᶠ n in Filter.atTop, countD1 k m n ≤ countD0 k m n := by
  filter_upwards [h k m hm hmk] with n hn
  exact (nonneg_coeffD_iff_countD1_le_countD0 (lt_trans hm hmk) hm n).mp hn

/-- Unconditional specialization of `EventuallyPositiveDkmConjecture` at $(k, m) = (2, 1)$:
$0 \le D'(2, 1, n)$ eventually (in fact for every $n \in \mathbb{N}$). -/
theorem eventually_nonneg_coeffD_two_one : ∀ᶠ n in Filter.atTop, 0 ≤ coeffD 2 1 n :=
  Eventually.of_forall isPositiveSeries_coeffD_two_one

/-- Open problem asking whether there exists an integer $m > 4$ for which the series
$\sum_{n \ge 0} C'(2, m, n)\, q^n$ is positive. -/
def ExistsPositiveSeriesC2mGtFourConjecture : Prop :=
  ∃ m : ℕ, 4 < m ∧ IsPositiveSeries (coeffC 2 m)

/-- Definitional unfolding of `ExistsPositiveSeriesC2mGtFourConjecture`. -/
theorem existsPositiveSeriesC2mGtFourConjecture_def :
    ExistsPositiveSeriesC2mGtFourConjecture =
      (∃ m : ℕ, 4 < m ∧ IsPositiveSeries (coeffC 2 m)) :=
  rfl

/-- Equivalence characterizing `ExistsPositiveSeriesC2mGtFourConjecture`. -/
@[simp, grind =]
theorem existsPositiveSeriesC2mGtFourConjecture_iff :
    ExistsPositiveSeriesC2mGtFourConjecture ↔
      ∃ m : ℕ, 4 < m ∧ IsPositiveSeries (coeffC 2 m) :=
  Iff.rfl

/-- Conditional partition consequence of `ExistsPositiveSeriesC2mGtFourConjecture`: if such an
$m > 4$ exists, then $C_1(2, m, n) \le C_0(2, m, n)$ holds for every $n \in \mathbb{N}$. -/
theorem exists_countC1_two_le_countC0_of_existsPositiveSeriesC2mGtFour
    (h : ExistsPositiveSeriesC2mGtFourConjecture) :
    ∃ m : ℕ, 4 < m ∧ ∀ n : ℕ, countC1 2 m n ≤ countC0 2 m n := by
  obtain ⟨m, hm4, hpos⟩ := h
  exact ⟨m, hm4,
    (isPositiveSeries_coeffC_iff_countC1_le_countC0 two_pos (by omega)).mp hpos⟩

end Papers.arxiv_2507_09276
