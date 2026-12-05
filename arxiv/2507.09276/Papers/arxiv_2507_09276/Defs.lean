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

public import PaperLib.Analysis.MacdonaldPolynomialsAt.QPochhammer
public import PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic
public import PaperLib.NumberTheory.QSeries.RamanujanTheta

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Positive $q$-Series Carriers, Shift Relations, and Analytic Convergence

Foundational formal and complex-analytic $q$-series definitions and convergence theorems for
George E. Andrews and Mohamed El Bachraoui, *"Certain positive $q$-series and inequalities for
two-color partitions"* (`arXiv:2507.09276v1`), proved under standard Lean axioms.

For positive integers $k, m$ and complex $q$ with $\lVert q \rVert < 1$, the paper studies the two
generating series
$$\sum_{n \ge 0} C'(k, m, n)\, q^n
  = \sum_{n \ge 0} q^{m(2n + 1)}
      \frac{(q^{2n + 2}, q^{2n + 2k}; q^2)_\infty}{(q^{2n + 1}; q^2)_\infty^2},$$
$$\sum_{n \ge 0} D'(k, m, n)\, q^n
  = \sum_{n \ge 0} q^{m(2n + 2)}
      \frac{(q^{2n + 4}, q^{2n + 2 + 2k}; q^2)_\infty}{(q^{2n + 3}; q^2)_\infty^2},$$
along with coefficientwise positivity ($\sum_{n \ge 0} a_n q^n$ is positive when $a_n \ge 0$ for
all $n \ge 0$) and the basic $q$-Pochhammer shift factorizations.

We construct the canonical formal power series `seriesC k m` and `seriesD k m` in
`PowerSeries ℤ` together with their integer coefficient sequences `coeffC k m n` and
`coeffD k m n`, establish their formal shift and finite-prefix identities in
`PowerSeries.WithPiTopology`, prove uniqueness of power-series coefficients from analytic sums on
the open unit disk $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$, and prove that the complex
power series $\sum_{n \ge 0} C'(k, m, n)\, q^n$ and $\sum_{n \ge 0} D'(k, m, n)\, q^n$ converge
absolutely on $\lVert q \rVert < 1$ to the corresponding analytic $q$-Pochhammer series.

## Main declarations

* `Papers.arxiv_2507_09276.IsPositiveSeries`,
  `Papers.arxiv_2507_09276.isPositiveSeries_def`,
  `Papers.arxiv_2507_09276.isPositiveSeries_iff`: coefficientwise nonnegativity predicate
  $\forall n \ge 0,\ 0 \le a_n$ for integer $q$-series.
* `Papers.arxiv_2507_09276.qPochhammer_add_eq`,
  `Papers.arxiv_2507_09276.qPochhammerInf_eq_mul_shift_pow`: finite and infinite $q$-Pochhammer
  shift factorizations $(a; q)_{n + m} = (a; q)_m (a q^m; q)_n$ and
  $(a; q)_\infty = (a; q)_n (a q^n; q)_\infty$.
* `Papers.arxiv_2507_09276.eq_of_hasSum_pow_eq_on_unitBall`,
  `Papers.arxiv_2507_09276.intCast_eq_of_tsum_pow_eq_on_unitBall`: coefficient uniqueness for
  complex and integer power series agreeing on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$.
* `Papers.arxiv_2507_09276.evenStepProd`, `Papers.arxiv_2507_09276.invOddStepProdSq`,
  `Papers.arxiv_2507_09276.seriesCTerm`, `Papers.arxiv_2507_09276.seriesDTerm`,
  `Papers.arxiv_2507_09276.seriesC`, `Papers.arxiv_2507_09276.seriesD`,
  `Papers.arxiv_2507_09276.coeffC`, `Papers.arxiv_2507_09276.coeffD`: formal $q$-series
  carriers in `PowerSeries ℤ` and integer coefficient sequences $C'(k, m, n)$ and $D'(k, m, n)$.
* `Papers.arxiv_2507_09276.X_pow_mul_seriesDTerm`,
  `Papers.arxiv_2507_09276.hasSum_seriesCTerm`,
  `Papers.arxiv_2507_09276.hasSum_seriesDTerm`,
  `Papers.arxiv_2507_09276.X_pow_mul_seriesD_add_zero`,
  `Papers.arxiv_2507_09276.coeffC_eq_sum_range`,
  `Papers.arxiv_2507_09276.coeffD_eq_sum_range`,
  `Papers.arxiv_2507_09276.coeffC_of_lt`,
  `Papers.arxiv_2507_09276.coeffD_of_lt`: formal shift relation
  $X^m D'(k, m; X) + \mathrm{seriesCTerm}(k, m, 0) = C'(k, m; X)$ and finite-prefix coefficient
  formulas.
* `Papers.arxiv_2507_09276.summable_norm_coeff_mul`,
  `Papers.arxiv_2507_09276.hasSum_coeff_mul`,
  `Papers.arxiv_2507_09276.hasSum_coeff_evenStepProd`,
  `Papers.arxiv_2507_09276.hasSum_coeff_invOddStepProdSq`: reusable Cauchy-product evaluation on
  $\mathbb{C}$ and analytic evaluations of $(X^a; X^2)_\infty$ and $(X^{2n+1}; X^2)_\infty^{-2}$ on
  $\lVert q \rVert < 1$.
* `Papers.arxiv_2507_09276.summable_norm_coeffC`,
  `Papers.arxiv_2507_09276.summable_seriesC_rhs`,
  `Papers.arxiv_2507_09276.hasSum_coeffC`, `Papers.arxiv_2507_09276.tsum_coeffC_eq`,
  `Papers.arxiv_2507_09276.summable_norm_coeffD`,
  `Papers.arxiv_2507_09276.summable_seriesD_rhs`,
  `Papers.arxiv_2507_09276.hasSum_coeffD`, `Papers.arxiv_2507_09276.tsum_coeffD_eq`: absolute
  convergence and exact analytic generating-function identities on $\lVert q \rVert < 1$.

## Source correspondence

Corresponds to Section 1 of `GEAMELp7positivity.tex`:
* Equation `\eqref{basic}` (lines 94--97): `qPochhammer_add_eq` and
  `qPochhammerInf_eq_mul_shift_pow`.
* Positivity of a power series (lines 111--112): `IsPositiveSeries`, `isPositiveSeries_def`,
  `isPositiveSeries_iff`.
* Equation `\eqref{main series1}` (lines 119--121): `seriesCTerm`, `seriesC`, `coeffC`,
  `summable_norm_coeffC`, `summable_seriesC_rhs`, `hasSum_coeffC`, `tsum_coeffC_eq`.
* Equation `\eqref{main series2}` (lines 123--126): `seriesDTerm`, `seriesD`, `coeffD`,
  `summable_norm_coeffD`, `summable_seriesD_rhs`, `hasSum_coeffD`, `tsum_coeffD_eq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_09276

/-! ### Positivity predicate and basic $q$-Pochhammer shift identities -/

/-- An integer-coefficient formal power series $\sum_{n \ge 0} a_n q^n$ is positive if $a_n \ge 0$
for every $n \in \mathbb{N}$. -/
def IsPositiveSeries (a : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 ≤ a n

/-- Definitional unfolding of `IsPositiveSeries`. -/
theorem isPositiveSeries_def (a : ℕ → ℤ) :
    IsPositiveSeries a = (∀ n : ℕ, 0 ≤ a n) :=
  rfl

/-- Equivalence characterizing `IsPositiveSeries a` by $0 \le a_n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem isPositiveSeries_iff (a : ℕ → ℤ) :
    IsPositiveSeries a ↔ ∀ n : ℕ, 0 ≤ a n :=
  Iff.rfl

/-- Finite $q$-Pochhammer shift factorization $(a; q)_{n + m} = (a; q)_m (a q^m; q)_n$ over any
commutative ring. -/
theorem qPochhammer_add_eq {R : Type*} [CommRing R] (a q : R) (m n : ℕ) :
    TauCeti.qPochhammer a q (n + m) =
      TauCeti.qPochhammer a q m * TauCeti.qPochhammer (a * q ^ m) q n := by
  rw [Nat.add_comm n m, TauCeti.qPochhammer_add]

/-- Infinite $q$-Pochhammer shift factorization $(a; q)_\infty = (a; q)_n (a q^n; q)_\infty$ for
$\lVert q \rVert < 1$ over any complete normed field. -/
theorem qPochhammerInf_eq_mul_shift_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] (a : 𝕜)
    {q : 𝕜} (hq : ‖q‖ < 1) (n : ℕ) :
    TauCeti.qPochhammerInf a q =
      TauCeti.qPochhammer a q n * TauCeti.qPochhammerInf (a * q ^ n) q :=
  TauCeti.qPochhammerInf_eq_qPochhammer_mul hq a n

/-! ### Uniqueness of power-series coefficients on the open unit disk -/

private lemma summable_norm_mul_half_pow_of_summable_three_fourths {d : ℕ → ℂ}
    (hd : Summable fun j : ℕ ↦ d j * (3 / 4 : ℂ) ^ j) :
    Summable fun j : ℕ ↦ ‖d j‖ * (1 / 2 : ℝ) ^ j := by
  have htend : Tendsto (fun j : ℕ ↦ ‖d j * (3 / 4 : ℂ) ^ j‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hd.tendsto_atTop_zero.norm
  have hev : ∀ᶠ j : ℕ in atTop, ‖d j * (3 / 4 : ℂ) ^ j‖ < 1 :=
    (tendsto_order.mp htend).2 1 one_pos
  have hgeom : Summable fun j : ℕ ↦ (2 / 3 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [hev] with j hj
  rw [norm_mul, norm_pow, show ‖(3 / 4 : ℂ)‖ = (3 / 4 : ℝ) by norm_num] at hj
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (by positivity))]
  calc ‖d j‖ * (1 / 2 : ℝ) ^ j
      = (‖d j‖ * (3 / 4 : ℝ) ^ j) * (2 / 3 : ℝ) ^ j := by
          rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ 1 * (2 / 3 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right hj.le (by positivity)
    _ = (2 / 3 : ℝ) ^ j := one_mul _

private lemma tendsto_inv_nat_add_three :
    Tendsto (fun m : ℕ ↦ ((m : ℂ) + 3)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hreal : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 3)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine hreal.congr fun m ↦ ?_
  have hpos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have heq : ‖((m : ℂ) + 3)‖ = (m : ℝ) + 3 := by
    rw [show ((m : ℂ) + 3) = (((m : ℝ) + 3 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [sub_zero, norm_inv, heq]

/-- Two complex power series $\sum_{n \ge 0} a_n q^n$ and $\sum_{n \ge 0} b_n q^n$ that converge to
the same function $f(q)$ at every point of the open unit disk
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ have identical coefficient sequences $a = b$. -/
theorem eq_of_hasSum_pow_eq_on_unitBall {a b : ℕ → ℂ} {f : ℂ → ℂ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ a n * q ^ n) (f q))
    (hb : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun n : ℕ ↦ b n * q ^ n) (f q)) :
    a = b := by
  let c : ℕ → ℂ := fun k ↦ a k - b k
  have hc_sum : ∀ {q : ℂ}, ‖q‖ < 1 → HasSum (fun k : ℕ ↦ c k * q ^ k) 0 := fun {q} hq ↦ by
    simpa only [c, sub_mul, sub_self] using (ha hq).sub (hb hq)
  have hc_zero : ∀ n : ℕ, c n = 0 := fun n ↦ by
    refine Nat.strong_induction_on n fun n ih ↦ ?_
    have hshift : ∀ {q : ℂ}, ‖q‖ < 1 → q ≠ 0 →
        (∑' j : ℕ, c (j + n) * q ^ j) = 0 := fun {q} hq hq0 ↦ by
      have hsup : ∀ k : ℕ, k ∉ Set.range (fun j : ℕ ↦ j + n) → c k * q ^ k = 0 := by
        intro k hk
        have hlt : k < n := by
          by_contra hge
          exact hk ⟨k - n, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
        rw [ih k hlt, zero_mul]
      have h1 : HasSum (fun j : ℕ ↦ c (j + n) * q ^ (j + n)) 0 :=
        ((add_left_injective n).hasSum_iff hsup).mpr (hc_sum hq)
      have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
      have h2 : HasSum (fun j : ℕ ↦ c (j + n) * q ^ j) 0 := by
        simpa only [zero_mul, pow_add, mul_assoc, mul_inv_cancel_right₀ hqn] using
          h1.mul_right (q ^ n)⁻¹
      exact h2.tsum_eq
    have h34 : Summable fun j : ℕ ↦ c (j + n) * (3 / 4 : ℂ) ^ j := by
      have hq34 : ‖(3 / 4 : ℂ)‖ < 1 := by norm_num
      have hne34 : (3 / 4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hs1 : Summable fun j : ℕ ↦ c (j + n) * (3 / 4 : ℂ) ^ (j + n) :=
        (summable_nat_add_iff n).mpr (hc_sum hq34).summable
      simpa only [pow_add, mul_assoc, mul_inv_cancel_right₀ hne34] using
        hs1.mul_right ((3 / 4 : ℂ) ^ n)⁻¹
    have hdom : Summable fun j : ℕ ↦ ‖c (j + n)‖ * (1 / 2 : ℝ) ^ j :=
      summable_norm_mul_half_pow_of_summable_three_fourths h34
    let qSeq : ℕ → ℂ := fun m ↦ ((m : ℂ) + 3)⁻¹
    have hqSeq_norm : ∀ m : ℕ, ‖qSeq m‖ ≤ 1 / 2 := fun m ↦ by
      have hpos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
      have heq : ‖((m : ℂ) + 3)‖ = (m : ℝ) + 3 := by
        rw [show ((m : ℂ) + 3) = (((m : ℝ) + 3 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg hpos.le]
      rw [show qSeq m = ((m : ℂ) + 3)⁻¹ from rfl, norm_inv, heq, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hqSeq_ne : ∀ m : ℕ, qSeq m ≠ 0 := fun m ↦
      inv_ne_zero <| by exact_mod_cast (by omega : m + 3 ≠ 0)
    have htend_lim : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, c (j + n) * qSeq m ^ j) atTop
        (𝓝 (∑' j : ℕ, if j = 0 then c n else 0)) := by
      refine tendsto_tsum_of_dominated_convergence hdom (fun j ↦ ?_) ?_
      · cases j with
        | zero =>
          simp only [zero_add, pow_zero, mul_one, ↓reduceIte]
          exact tendsto_const_nhds
        | succ j =>
          simp only [Nat.succ_ne_zero, ↓reduceIte]
          simpa only [zero_pow (Nat.succ_ne_zero j), mul_zero] using
            tendsto_const_nhds.mul (tendsto_inv_nat_add_three.pow (j + 1))
      · refine Eventually.of_forall fun m j ↦ ?_
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hqSeq_norm m) j) (norm_nonneg _)
    have htend_zero : Tendsto (fun m : ℕ ↦ ∑' j : ℕ, c (j + n) * qSeq m ^ j) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun m ↦
        (hshift ((hqSeq_norm m).trans_lt (by norm_num)) (hqSeq_ne m)).symm
    have hlim_eq := tendsto_nhds_unique htend_lim htend_zero
    rwa [(hasSum_ite_eq 0 (c n)).tsum_eq] at hlim_eq
  funext n
  exact sub_eq_zero.mp (hc_zero n)

/-- Two integer sequences $a, b : \mathbb{N} \to \mathbb{Z}$ whose associated complex power series
are summable and have equal `tsum` on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ are equal. -/
theorem intCast_eq_of_tsum_pow_eq_on_unitBall {a b : ℕ → ℤ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 → Summable (fun n : ℕ ↦ (a n : ℂ) * q ^ n))
    (hb : ∀ {q : ℂ}, ‖q‖ < 1 → Summable (fun n : ℕ ↦ (b n : ℂ) * q ^ n))
    (heq : ∀ {q : ℂ}, ‖q‖ < 1 → (∑' n : ℕ, (a n : ℂ) * q ^ n) = ∑' n : ℕ, (b n : ℂ) * q ^ n) :
    a = b := by
  have hcast : (fun n : ℕ ↦ (a n : ℂ)) = fun n : ℕ ↦ (b n : ℂ) :=
    eq_of_hasSum_pow_eq_on_unitBall (f := fun q ↦ ∑' n : ℕ, (a n : ℂ) * q ^ n)
      (fun hq ↦ (ha hq).hasSum) (fun hq ↦ heq hq ▸ (hb hq).hasSum)
  funext n
  exact Int.cast_injective (congrFun hcast n)

/-! ### Formal $q$-series carriers and majorants in `PowerSeries ℤ` -/

/-- The formal even-step infinite product
$(X^a; X^2)_\infty = (1 - X^a) \prod_{r = 0}^\infty (1 - X^{a + 2(r + 1)})$ in
`PowerSeries ℤ`. -/
noncomputable def evenStepProd (a : ℕ) : PowerSeries ℤ :=
  (1 - (PowerSeries.X : PowerSeries ℤ) ^ a) *
    ∏' r : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1)))

/-- Definitional unfolding of `evenStepProd`. -/
theorem evenStepProd_def (a : ℕ) :
    evenStepProd a =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ a) *
        ∏' r : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1))) :=
  rfl

/-- At $a = 0$, the leading factor $1 - X^0 = 0$ annihilates `evenStepProd 0`. -/
@[simp, grind =]
theorem evenStepProd_zero : evenStepProd 0 = 0 := by
  simp [evenStepProd_def]

private lemma hasProd_evenStepProd (a : ℕ) :
    HasProd (fun j : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j)) (evenStepProd a) := by
  have hq0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by simp
  have htail : HasProd (fun r : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1)))
      (∏' r : ℕ, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1)))) := by
    have hp := PowerSeries.multipliable_one_sub_mul_pow
      ((PowerSeries.X : PowerSeries ℤ) ^ (a + 2)) hq0
    have heq : (fun r : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2) *
        ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ r) =
        fun r : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * (r + 1)) := by
      funext r
      rw [← pow_mul, ← pow_add, show a + 2 + 2 * r = a + 2 * (r + 1) by omega]
    rw [heq] at hp
    exact hp.hasProd
  have h0 := HasProd.zero_mul (f := fun j : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))
    htail
  simpa only [mul_zero, add_zero, ← evenStepProd_def] using h0

private lemma coeff_evenStepProd_eq_coeff_prod_range (a : ℕ) {N M : ℕ} (hNM : N < M) :
    PowerSeries.coeff N (evenStepProd a) =
      PowerSeries.coeff N
        (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))) := by
  have hq0 : PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries ℤ) ^ 2) = 0 := by simp
  have hp : HasProd (fun j : ℕ ↦ 1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))
      (PowerSeries.mk fun n ↦ PowerSeries.coeff n
        (∏ j ∈ Finset.range (n + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j)))) := by
    simpa only [← pow_mul, ← pow_add] using
      PowerSeries.hasProd_one_sub_mul_pow ((PowerSeries.X : PowerSeries ℤ) ^ a) hq0
  rw [(hasProd_evenStepProd a).unique hp, PowerSeries.coeff_mk]
  refine (PowerSeries.coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
    (Finset.range_mono (Nat.succ_le_of_lt hNM)) fun j hj ↦ ?_).symm
  have hjge : N + 1 ≤ j := Nat.le_of_not_lt (Finset.mem_range.not.mp (Finset.mem_sdiff.mp hj).2)
  rw [sub_sub_cancel_left]
  exact dvd_neg.mpr (pow_dvd_pow (PowerSeries.X : PowerSeries ℤ) (by omega))

/-- For $a > 0$, the constant coefficient of `evenStepProd a` equals $1$. -/
theorem constantCoeff_evenStepProd {a : ℕ} (ha : 0 < a) :
    PowerSeries.constantCoeff (evenStepProd a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_evenStepProd_eq_coeff_prod_range a Nat.zero_lt_one, Finset.prod_range_one,
    mul_zero, add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, map_one,
    map_pow, PowerSeries.constantCoeff_X, zero_pow ha.ne', sub_zero]

/-- For $a > 0$, `evenStepProd a` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_evenStepProd {a : ℕ} (ha : 0 < a) : IsUnit (evenStepProd a) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_evenStepProd ha]
  exact isUnit_one

/-- For every $n \in \mathbb{N}$, `evenStepProd (2 * n + 1) ^ 2` is a unit in `PowerSeries ℤ`. -/
theorem isUnit_evenStepProd_sq_odd (n : ℕ) : IsUnit (evenStepProd (2 * n + 1) ^ 2) :=
  (isUnit_evenStepProd (Nat.succ_pos (2 * n))).pow 2

private def absDom (f g : PowerSeries ℤ) : Prop :=
  ∀ d : ℕ, |PowerSeries.coeff d f| ≤ PowerSeries.coeff d g

private lemma absDom_one_one : absDom 1 1 := fun d ↦ by
  rw [PowerSeries.coeff_one]
  split_ifs <;> simp

private lemma absDom_mul {f₁ g₁ f₂ g₂ : PowerSeries ℤ}
    (h₁ : absDom f₁ g₁) (h₂ : absDom f₂ g₂) : absDom (f₁ * f₂) (g₁ * g₂) := fun d ↦ by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun uv _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul (h₁ uv.1) (h₂ uv.2) (abs_nonneg _) ((abs_nonneg _).trans (h₁ uv.1))

private lemma absDom_prod {ι : Type*} (s : Finset ι) {f g : ι → PowerSeries ℤ}
    (h : ∀ i ∈ s, absDom (f i) (g i)) : absDom (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using absDom_one_one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact absDom_mul (h i (Finset.mem_insert_self i t))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma absDom_one_inv_oneSubXPowUnit {m : ℕ} (hm : m ≠ 0) :
    absDom 1 (((PowerSeries.oneSubXPowUnit ℤ m hm)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  intro d
  rw [PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_one, PowerSeries.coeff_expand]
  by_cases hd0 : d = 0
  · subst hd0
    simp
  · simp only [hd0, ↓reduceIte, abs_zero]
    split_ifs <;> simp

private lemma absDom_one_sub_X_pow_inv_oneSubXPowUnit {m : ℕ} (hm : m ≠ 0) :
    absDom (1 - (PowerSeries.X : PowerSeries ℤ) ^ m)
      (((PowerSeries.oneSubXPowUnit ℤ m hm)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  intro d
  rw [PowerSeries.val_inv_oneSubXPowUnit, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_expand]
  by_cases hd0 : d = 0
  · subst hd0
    simp [hm.symm]
  · by_cases hdm : d = m
    · subst hdm
      simp [hm]
    · simp only [hd0, hdm, ↓reduceIte, sub_zero, abs_zero]
      split_ifs <;> simp

private lemma abs_coeff_prod_one_sub_even_step_le {a : ℕ} (ha : 0 < a) (M N : ℕ) :
    |PowerSeries.coeff N
        (∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j)))| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) N : ℤ) := by
  let K : ℕ := max N (a + 2 * M)
  have hK : a + 2 * M ≤ K := le_max_right N (a + 2 * M)
  let f : ℕ → PowerSeries ℤ := fun m ↦
    if a ≤ m + 1 ∧ 2 ∣ (m + 1 - a) ∧ (m + 1 - a) / 2 < M then
      1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)
    else 1
  let g : ℕ → PowerSeries ℤ := fun m ↦
    (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^ (1 : ℕ) : (PowerSeries ℤ)ˣ) :
      PowerSeries ℤ)
  have hprod_eq : ∏ m ∈ Finset.range K, f m =
      ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j)) := by
    let emb : ℕ → ℕ := fun j ↦ a + 2 * j - 1
    have hemb_mem : ∀ j ∈ Finset.range M, emb j ∈ Finset.range K := fun j hj ↦ by
      rw [Finset.mem_range] at hj ⊢
      dsimp only [emb]
      omega
    have hemb_inj : Set.InjOn emb (Finset.range M) := fun j₁ _ j₂ _ h ↦ by
      dsimp only [emb] at h
      omega
    rw [← Finset.prod_subset (Finset.image_subset_iff.mpr hemb_mem)]
    · rw [Finset.prod_image hemb_inj]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have h1 : emb j + 1 = a + 2 * j := Nat.sub_add_cancel (by omega)
      have hcond : a ≤ emb j + 1 ∧ 2 ∣ (emb j + 1 - a) ∧ (emb j + 1 - a) / 2 < M := by
        rw [h1]
        exact ⟨by omega, ⟨j, by omega⟩, by omega⟩
      dsimp only [f]
      rw [ite_eq_left hcond, h1]
    · intro m _ hnot
      dsimp only [f]
      refine ite_eq_right fun ⟨h1, ⟨j, hj⟩, h3⟩ ↦ hnot ?_
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), ?_⟩
      dsimp only [emb]
      omega
  have hdom : absDom (∏ m ∈ Finset.range K, f m) (∏ m ∈ Finset.range K, g m) :=
    absDom_prod (Finset.range K) fun m _ ↦ by
      dsimp only [f, g]
      rw [pow_one]
      split_ifs
      · exact absDom_one_sub_X_pow_inv_oneSubXPowUnit m.succ_ne_zero
      · exact absDom_one_inv_oneSubXPowUnit m.succ_ne_zero
  have hcoeff_g : PowerSeries.coeff N (∏ m ∈ Finset.range K, g m) =
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) N : ℤ) := by
    rw [← PowerSeries.coeff_weightedPartitionSeries ℤ (fun _ ↦ 1) N]
    exact (PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ)
      (fun _ ↦ 1) (le_max_left N (a + 2 * M))).symm
  simpa only [hprod_eq, hcoeff_g] using hdom N

/-- Uniform coefficient bound on `evenStepProd a`: for all $a, N \in \mathbb{N}$,
$|[X^N] \mathrm{evenStepProd}(a)| \le p(N)$ independently of $a$. -/
theorem abs_coeff_evenStepProd_le (a N : ℕ) :
    |PowerSeries.coeff N (evenStepProd a)| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 1) N : ℤ) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [coeff_evenStepProd_eq_coeff_prod_range a (Nat.lt_succ_self N)]
    exact abs_coeff_prod_one_sub_even_step_le ha (N + 1) N

private lemma absDom_evenStepProd (a : ℕ) :
    absDom (evenStepProd a) (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1)) := fun N ↦ by
  simpa only [PowerSeries.coeff_weightedPartitionSeries] using abs_coeff_evenStepProd_le a N

/-- The formal reciprocal square $(X^{2n + 1}; X^2)_\infty^{-2}$ in `PowerSeries ℤ`, defined as the
multiplicative inverse of `evenStepProd (2 * n + 1) ^ 2`. -/
noncomputable def invOddStepProdSq (n : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (evenStepProd (2 * n + 1) ^ 2) 1

/-- Definitional unfolding of `invOddStepProdSq`. -/
theorem invOddStepProdSq_def (n : ℕ) :
    invOddStepProdSq n = PowerSeries.invOfUnit (evenStepProd (2 * n + 1) ^ 2) 1 :=
  rfl

/-- Right-inverse law `(X^{2n+1}; X^2)_∞^2 * invOddStepProdSq n = 1` in `PowerSeries ℤ`. -/
theorem evenStepProd_sq_mul_invOddStepProdSq (n : ℕ) :
    evenStepProd (2 * n + 1) ^ 2 * invOddStepProdSq n = 1 :=
  PowerSeries.mul_invOfUnit _ 1 <| by
    rw [map_pow, constantCoeff_evenStepProd (Nat.succ_pos (2 * n)), one_pow, Units.val_one]

/-- Left-inverse law `invOddStepProdSq n * (X^{2n+1}; X^2)_∞^2 = 1` in `PowerSeries ℤ`. -/
theorem invOddStepProdSq_mul_evenStepProd_sq (n : ℕ) :
    invOddStepProdSq n * evenStepProd (2 * n + 1) ^ 2 = 1 := by
  rw [mul_comm, evenStepProd_sq_mul_invOddStepProdSq]

/-- The constant coefficient of `invOddStepProdSq n` equals $1$. -/
@[simp, grind =]
theorem constantCoeff_invOddStepProdSq (n : ℕ) :
    PowerSeries.constantCoeff (invOddStepProdSq n) = 1 := by
  simp [invOddStepProdSq_def]

private def oddGeTwoWeight (n r : ℕ) : ℕ :=
  if 2 * n + 1 ≤ r ∧ Odd r then 2 else 0

private lemma invOddStepProdSq_eq_weightedPartitionSeries (n : ℕ) :
    invOddStepProdSq n = PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) := by
  suffices hmul :
      evenStepProd (2 * n + 1) ^ 2 *
        PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) = 1 by
    calc invOddStepProdSq n
        = invOddStepProdSq n *
            (evenStepProd (2 * n + 1) ^ 2 *
              PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n)) := by rw [hmul, mul_one]
      _ = (invOddStepProdSq n * evenStepProd (2 * n + 1) ^ 2) *
            PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) := by rw [mul_assoc]
      _ = PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) := by
            rw [invOddStepProdSq_mul_evenStepProd_sq, one_mul]
  ext N
  let M : ℕ := 2 * n + 1 + 2 * N
  let A : PowerSeries ℤ :=
    ∏ j ∈ Finset.range (N + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1 + 2 * j))
  let B : PowerSeries ℤ :=
    ∏ m ∈ Finset.range M,
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
        oddGeTwoWeight n (m + 1) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  have hdvdA : (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) ∣ evenStepProd (2 * n + 1) - A := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, coeff_evenStepProd_eq_coeff_prod_range (2 * n + 1) hd, sub_self]
  have hdvdB : (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) ∣
      PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) - B := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro d hd
    rw [map_sub, PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (oddGeTwoWeight n)
      (by omega : d ≤ M), sub_self]
  have hdvd_prod : (PowerSeries.X : PowerSeries ℤ) ^ (N + 1) ∣
      evenStepProd (2 * n + 1) ^ 2 *
        PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n) - A ^ 2 * B := by
    set E := evenStepProd (2 * n + 1)
    set W := PowerSeries.weightedPartitionSeries ℤ (oddGeTwoWeight n)
    rw [show E ^ 2 * W - A ^ 2 * B =
      (E - A) * ((E + A) * W) + A ^ 2 * (W - B) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hdvdA _) (dvd_mul_of_dvd_right hdvdB _)
  have hAB : A ^ 2 * B = 1 := by
    let f : ℕ → PowerSeries ℤ := fun m ↦
      if 2 * n + 1 ≤ m + 1 ∧ Odd (m + 1) then
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1)) ^ 2
      else 1
    have hf_eq : ∏ m ∈ Finset.range M, f m = A ^ 2 := by
      let emb : ℕ → ℕ := fun j ↦ 2 * n + 2 * j
      have hemb_mem : ∀ j ∈ Finset.range (N + 1), emb j ∈ Finset.range M := fun j hj ↦ by
        rw [Finset.mem_range] at hj ⊢
        dsimp only [emb, M]
        omega
      have hemb_inj : Set.InjOn emb (Finset.range (N + 1)) := fun j₁ _ j₂ _ h ↦ by
        dsimp only [emb] at h
        omega
      rw [← Finset.prod_subset (Finset.image_subset_iff.mpr hemb_mem)]
      · rw [Finset.prod_image hemb_inj, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 : emb j + 1 = 2 * n + 1 + 2 * j := by dsimp only [emb]; omega
        have hcond : 2 * n + 1 ≤ emb j + 1 ∧ Odd (emb j + 1) := by
          rw [h1]
          exact ⟨by omega, ⟨n + j, by ring⟩⟩
        dsimp only [f]
        rw [ite_eq_left hcond, h1]
      · intro m hm hnot
        rw [Finset.mem_range] at hm
        dsimp only [f]
        refine ite_eq_right fun ⟨hge, ⟨r, hr⟩⟩ ↦ hnot ?_
        have hjn : n ≤ r := by omega
        refine Finset.mem_image.mpr ⟨r - n, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [emb]
        omega
    rw [← hf_eq, show B = ∏ m ∈ Finset.range M,
      (((PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero)⁻¹ ^
        oddGeTwoWeight n (m + 1) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) from rfl,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun m _ ↦ ?_
    dsimp only [f, oddGeTwoWeight]
    by_cases hcond : 2 * n + 1 ≤ m + 1 ∧ Odd (m + 1)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      set u : (PowerSeries ℤ)ˣ := PowerSeries.oneSubXPowUnit ℤ (m + 1) m.succ_ne_zero
      have hu : (u : PowerSeries ℤ) = 1 - (PowerSeries.X : PowerSeries ℤ) ^ (m + 1) := rfl
      rw [← hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel,
        one_pow, Units.val_one]
    · rw [ite_eq_right hcond, ite_eq_right hcond, pow_zero, Units.val_one, one_mul]
  have hzero := PowerSeries.X_pow_dvd_iff.mp hdvd_prod N (Nat.lt_succ_self N)
  rwa [hAB, map_sub, sub_eq_zero] at hzero

/-- Exact combinatorial evaluation of the coefficients of `invOddStepProdSq n`: $[X^N]$ equals
the $2$-colored partition count into odd parts $\ge 2n + 1$. -/
theorem coeff_invOddStepProdSq_eq (n N : ℕ) :
    PowerSeries.coeff N (invOddStepProdSq n) =
      (Combinatorics.weightedPartitionCount
        (fun r ↦ if 2 * n + 1 ≤ r ∧ Odd r then 2 else 0) N : ℤ) := by
  rw [invOddStepProdSq_eq_weightedPartitionSeries, PowerSeries.coeff_weightedPartitionSeries]
  rfl

/-- Every coefficient of `invOddStepProdSq n` is nonnegative. -/
theorem coeff_invOddStepProdSq_nonneg (n N : ℕ) :
    0 ≤ PowerSeries.coeff N (invOddStepProdSq n) := by
  rw [coeff_invOddStepProdSq_eq]
  exact Int.natCast_nonneg _

/-- Uniform coefficient bound on `invOddStepProdSq n`: $|[X^N] \mathrm{invOddStepProdSq}(n)|$ is
bounded by the unrestricted $2$-color partition count `weightedPartitionCount (fun _ ↦ 2) N`
independently of $n$. -/
theorem abs_coeff_invOddStepProdSq_le (n N : ℕ) :
    |PowerSeries.coeff N (invOddStepProdSq n)| ≤
      (Combinatorics.weightedPartitionCount (fun _ ↦ 2) N : ℤ) := by
  rw [abs_of_nonneg (coeff_invOddStepProdSq_nonneg n N), coeff_invOddStepProdSq_eq]
  exact Int.ofNat_le.mpr <| Combinatorics.weightedPartitionCount_mono fun r _ _ ↦ by
    split_ifs <;> omega

private lemma absDom_invOddStepProdSq (n : ℕ) :
    absDom (invOddStepProdSq n) (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 2)) := fun N ↦ by
  simpa only [PowerSeries.coeff_weightedPartitionSeries] using abs_coeff_invOddStepProdSq_le n N

private lemma absDom_triple_core (a b r : ℕ) :
    absDom (evenStepProd a * evenStepProd b * invOddStepProdSq r)
      (PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 4)) := by
  have h12 : PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1) *
      PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 1) =
      PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 2) :=
    (PowerSeries.weightedPartitionSeries_add ℤ (fun _ ↦ 1) (fun _ ↦ 1)).symm
  have h24 : PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 2) *
      PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 2) =
      PowerSeries.weightedPartitionSeries ℤ (fun _ ↦ 4) :=
    (PowerSeries.weightedPartitionSeries_add ℤ (fun _ ↦ 2) (fun _ ↦ 2)).symm
  have hdom := absDom_mul (absDom_mul (absDom_evenStepProd a) (absDom_evenStepProd b))
    (absDom_invOddStepProdSq r)
  rwa [h12, h24] at hdom

/-! ### Formal series `seriesC`, `seriesD`, `coeffC`, `coeffD` and shift relations -/

/-- The $n$-th formal summand
$X^{m(2n + 1)} \frac{(X^{2n + 2}, X^{2n + 2k}; X^2)_\infty}{(X^{2n + 1}; X^2)_\infty^2}$ of
`seriesC k m` in `PowerSeries ℤ`. -/
noncomputable def seriesCTerm (k m n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * n + 1)) *
    (evenStepProd (2 * n + 2) * evenStepProd (2 * n + 2 * k) * invOddStepProdSq n)

/-- Definitional unfolding of `seriesCTerm`. -/
theorem seriesCTerm_def (k m n : ℕ) :
    seriesCTerm k m n =
      (PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * n + 1)) *
        (evenStepProd (2 * n + 2) * evenStepProd (2 * n + 2 * k) * invOddStepProdSq n) :=
  rfl

/-- The $n$-th formal summand
$X^{m(2n + 2)} \frac{(X^{2n + 4}, X^{2n + 2 + 2k}; X^2)_\infty}{(X^{2n + 3}; X^2)_\infty^2}$ of
`seriesD k m` in `PowerSeries ℤ`. -/
noncomputable def seriesDTerm (k m n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * n + 2)) *
    (evenStepProd (2 * n + 4) * evenStepProd (2 * n + 2 + 2 * k) * invOddStepProdSq (n + 1))

/-- Definitional unfolding of `seriesDTerm`. -/
theorem seriesDTerm_def (k m n : ℕ) :
    seriesDTerm k m n =
      (PowerSeries.X : PowerSeries ℤ) ^ (m * (2 * n + 2)) *
        (evenStepProd (2 * n + 4) * evenStepProd (2 * n + 2 + 2 * k) * invOddStepProdSq (n + 1)) :=
  rfl

/-- The formal generating series $\sum_{n \ge 0} C'(k, m, n) X^n$ in `PowerSeries ℤ`. -/
noncomputable def seriesC (k m : ℕ) : PowerSeries ℤ :=
  ∑' n : ℕ, seriesCTerm k m n

/-- Definitional unfolding of `seriesC`. -/
theorem seriesC_def (k m : ℕ) :
    seriesC k m = ∑' n : ℕ, seriesCTerm k m n :=
  rfl

/-- The formal generating series $\sum_{n \ge 0} D'(k, m, n) X^n$ in `PowerSeries ℤ`. -/
noncomputable def seriesD (k m : ℕ) : PowerSeries ℤ :=
  ∑' n : ℕ, seriesDTerm k m n

/-- Definitional unfolding of `seriesD`. -/
theorem seriesD_def (k m : ℕ) :
    seriesD k m = ∑' n : ℕ, seriesDTerm k m n :=
  rfl

/-- The integer coefficient $C'(k, m, n) = [X^n]\, \mathrm{seriesC}(k, m)$. -/
noncomputable def coeffC (k m n : ℕ) : ℤ :=
  PowerSeries.coeff n (seriesC k m)

/-- Definitional unfolding of `coeffC`. -/
theorem coeffC_def (k m n : ℕ) :
    coeffC k m n = PowerSeries.coeff n (seriesC k m) :=
  rfl

/-- The integer coefficient $D'(k, m, n) = [X^n]\, \mathrm{seriesD}(k, m)$. -/
noncomputable def coeffD (k m n : ℕ) : ℤ :=
  PowerSeries.coeff n (seriesD k m)

/-- Definitional unfolding of `coeffD`. -/
theorem coeffD_def (k m n : ℕ) :
    coeffD k m n = PowerSeries.coeff n (seriesD k m) :=
  rfl

/-- Termwise shift identity $X^m \cdot \mathrm{seriesDTerm}(k, m, n) =
\mathrm{seriesCTerm}(k, m, n + 1)$ in `PowerSeries ℤ`. -/
theorem X_pow_mul_seriesDTerm (k m n : ℕ) :
    (PowerSeries.X : PowerSeries ℤ) ^ m * seriesDTerm k m n = seriesCTerm k m (n + 1) := by
  rw [seriesDTerm_def, seriesCTerm_def, ← mul_assoc, ← pow_add,
    show m + m * (2 * n + 2) = m * (2 * (n + 1) + 1) by ring,
    show 2 * (n + 1) + 2 = 2 * n + 4 by omega,
    show 2 * (n + 1) + 2 * k = 2 * n + 2 + 2 * k by omega]

private lemma hasSum_shifted_series {s : ℕ → ℕ} (hs : ∀ n : ℕ, n + 1 ≤ s n)
    (core : ℕ → PowerSeries ℤ) :
    HasSum (fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n)
      (PowerSeries.mk fun N : ℕ ↦ ∑ j ∈ Finset.range (N + 1),
        PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ (s j) * core j)) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro N
  rw [PowerSeries.coeff_mk]
  refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
  have hge : N + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
  have hlt : N < s n := by have := hs n; omega
  rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]

/-- For $m > 0$, `seriesCTerm k m` converges unconditionally to `seriesC k m` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_seriesCTerm {m : ℕ} (hm : 0 < m) (k : ℕ) :
    HasSum (seriesCTerm k m) (seriesC k m) := by
  have hp := hasSum_shifted_series (s := fun n ↦ m * (2 * n + 1))
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 1).trans (Nat.le_mul_of_pos_left _ hm))
    (fun n ↦ evenStepProd (2 * n + 2) * evenStepProd (2 * n + 2 * k) * invOddStepProdSq n)
  rw [seriesC_def]
  exact hp.tsum_eq.symm ▸ hp

/-- For $m > 0$, `seriesDTerm k m` converges unconditionally to `seriesD k m` in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_seriesDTerm {m : ℕ} (hm : 0 < m) (k : ℕ) :
    HasSum (seriesDTerm k m) (seriesD k m) := by
  have hp := hasSum_shifted_series (s := fun n ↦ m * (2 * n + 2))
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 2).trans (Nat.le_mul_of_pos_left _ hm))
    (fun n ↦ evenStepProd (2 * n + 4) * evenStepProd (2 * n + 2 + 2 * k) *
      invOddStepProdSq (n + 1))
  rw [seriesD_def]
  exact hp.tsum_eq.symm ▸ hp

/-- Formal generating-series shift identity
$X^m \mathrm{seriesD}(k, m) + \mathrm{seriesCTerm}(k, m, 0) = \mathrm{seriesC}(k, m)$ for
$m > 0$. -/
theorem X_pow_mul_seriesD_add_zero {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (PowerSeries.X : PowerSeries ℤ) ^ m * seriesD k m + seriesCTerm k m 0 = seriesC k m := by
  have hmul : HasSum (fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ m * seriesDTerm k m n)
      ((PowerSeries.X : PowerSeries ℤ) ^ m * seriesD k m) :=
    (hasSum_seriesDTerm hm k).mul_left ((PowerSeries.X : PowerSeries ℤ) ^ m)
  simp_rw [X_pow_mul_seriesDTerm] at hmul
  rw [add_comm]
  exact hmul.zero_add.unique (hasSum_seriesCTerm hm k)

/-- Finite-prefix coefficient extraction for `coeffC`: for $m > 0$, only indices $j \le N$ can
contribute to $C'(k, m, N)$. -/
theorem coeffC_eq_sum_range {m : ℕ} (hm : 0 < m) (k N : ℕ) :
    coeffC k m N = ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff N (seriesCTerm k m j) := by
  have hp := hasSum_shifted_series (s := fun n ↦ m * (2 * n + 1))
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 1).trans (Nat.le_mul_of_pos_left _ hm))
    (fun n ↦ evenStepProd (2 * n + 2) * evenStepProd (2 * n + 2 * k) * invOddStepProdSq n)
  rw [coeffC_def, ((hasSum_seriesCTerm hm k).unique hp), PowerSeries.coeff_mk]
  rfl

/-- Finite-prefix coefficient extraction for `coeffD`: for $m > 0$, only indices $j \le N$ can
contribute to $D'(k, m, N)$. -/
theorem coeffD_eq_sum_range {m : ℕ} (hm : 0 < m) (k N : ℕ) :
    coeffD k m N = ∑ j ∈ Finset.range (N + 1), PowerSeries.coeff N (seriesDTerm k m j) := by
  have hp := hasSum_shifted_series (s := fun n ↦ m * (2 * n + 2))
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 2).trans (Nat.le_mul_of_pos_left _ hm))
    (fun n ↦ evenStepProd (2 * n + 4) * evenStepProd (2 * n + 2 + 2 * k) *
      invOddStepProdSq (n + 1))
  rw [coeffD_def, ((hasSum_seriesDTerm hm k).unique hp), PowerSeries.coeff_mk]
  rfl

/-- Low-degree vanishing $C'(k, m, N) = 0$ for $N < m$ (with $m > 0$). -/
theorem coeffC_of_lt {k m N : ℕ} (hm : 0 < m) (hN : N < m) : coeffC k m N = 0 := by
  rw [coeffC_eq_sum_range hm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlt : N < m * (2 * j + 1) := lt_of_lt_of_le hN (Nat.le_mul_of_pos_right m (Nat.succ_pos _))
  rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]

/-- Low-degree vanishing $D'(k, m, N) = 0$ for $N < 2m$ (with $m > 0$). -/
theorem coeffD_of_lt {k m N : ℕ} (hm : 0 < m) (hN : N < 2 * m) : coeffD k m N = 0 := by
  rw [coeffD_eq_sum_range hm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hlt : N < m * (2 * j + 2) := lt_of_lt_of_le hN (by nlinarith)
  rw [seriesDTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt)]

/-- Benchmark evaluation $C'(1, 1, 1) = 1$: the unique contributing term is $j = 0$ with leading
monomial $X^1$. -/
theorem coeffC_one_one_one : coeffC 1 1 1 = 1 := by
  rw [coeffC_eq_sum_range Nat.one_pos, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : PowerSeries.coeff 1 (seriesCTerm 1 1 0) = 1 := by
    rw [seriesCTerm_def, one_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_evenStepProd (a := 2) (by decide), constantCoeff_invOddStepProdSq,
      one_mul, one_mul]
  have h1 : PowerSeries.coeff 1 (seriesCTerm 1 1 1) = 0 := by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  rw [h0, h1, add_zero]

/-- Benchmark evaluation $D'(1, 1, 2) = 1$: the unique contributing term is $j = 0$ with leading
monomial $X^2$. -/
theorem coeffD_one_one_two : coeffD 1 1 2 = 1 := by
  rw [coeffD_eq_sum_range Nat.one_pos, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : PowerSeries.coeff 2 (seriesDTerm 1 1 0) = 1 := by
    rw [seriesDTerm_def, one_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_evenStepProd (a := 4) (by decide), constantCoeff_invOddStepProdSq,
      one_mul, one_mul]
  have h1 : PowerSeries.coeff 2 (seriesDTerm 1 1 1) = 0 := by
    rw [seriesDTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  have h2 : PowerSeries.coeff 2 (seriesDTerm 1 1 2) = 0 := by
    rw [seriesDTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  rw [h0, h1, h2, add_zero, add_zero]

/-! ### Complex analytic evaluation of formal integer power series on `‖q‖ < 1` -/

/-- Absolute summability at $q \in \mathbb{C}$ is preserved under Cauchy multiplication of formal
power series in `PowerSeries ℤ`. -/
theorem summable_norm_coeff_mul {F G : PowerSeries ℤ} {q : ℂ}
    (hF : Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N‖)
    (hG : Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N G : ℤ) : ℂ) * q ^ N‖) :
    Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N (F * G) : ℤ) : ℂ) * q ^ N‖ := by
  set u : ℕ → ℝ := fun N ↦ ‖((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N‖
  set v : ℕ → ℝ := fun N ↦ ‖((PowerSeries.coeff N G : ℤ) : ℂ) * q ^ N‖
  have hu : Summable fun N : ℕ ↦ ‖u N‖ :=
    hF.congr fun N ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hv : Summable fun N : ℕ ↦ ‖v N‖ :=
    hG.congr fun N ↦ (Real.norm_of_nonneg (norm_nonneg _)).symm
  have hcauchy := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hu hv)
  refine hcauchy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  have heq : ((PowerSeries.coeff N (F * G) : ℤ) : ℂ) * q ^ N =
      ∑ uv ∈ Finset.antidiagonal N,
        (((PowerSeries.coeff uv.1 F : ℤ) : ℂ) * q ^ uv.1) *
          (((PowerSeries.coeff uv.2 G : ℤ) : ℂ) * q ^ uv.2) := by
    rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp huv, pow_add, mul_mul_mul_comm]
  rw [heq]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun uv _ ↦ (norm_mul _ _).le)

/-- Cauchy-product `HasSum` evaluation for the product `F * G` of two formal power series in
`PowerSeries ℤ` with absolutely summable evaluations at $q \in \mathbb{C}$. -/
theorem hasSum_coeff_mul {F G : PowerSeries ℤ} {q A B : ℂ}
    (hF : HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N) A)
    (hG : HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N G : ℤ) : ℂ) * q ^ N) B)
    (hFn : Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N‖)
    (hGn : Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N G : ℤ) : ℂ) * q ^ N‖) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (F * G) : ℤ) : ℂ) * q ^ N) (A * B) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul
    (summable_mul_of_summable_norm hFn hGn)
  have htsum : A * B = ∑' N : ℕ, ∑ uv ∈ Finset.antidiagonal N,
      (((PowerSeries.coeff uv.1 F : ℤ) : ℂ) * q ^ uv.1) *
        (((PowerSeries.coeff uv.2 G : ℤ) : ℂ) * q ^ uv.2) := by
    rw [← hF.tsum_eq, ← hG.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hFn hGn
  rw [htsum]
  refine hsum.hasSum.congr_fun fun N ↦ ?_
  symm
  rw [PowerSeries.coeff_mul, Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uv huv ↦ ?_
  rw [Int.cast_mul, ← Finset.mem_antidiagonal.mp huv, pow_add, mul_mul_mul_comm]

private lemma summable_norm_of_absDom_weighted {F : PowerSeries ℤ} {α : ℕ → ℕ}
    (hα : Combinatorics.HasPolyWeightGrowth α)
    (hdom : absDom F (PowerSeries.weightedPartitionSeries ℤ α))
    {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N F : ℤ) : ℂ) * q ^ N‖ := by
  refine (Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow hα hq).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
  have hle : ((|PowerSeries.coeff N F| : ℤ) : ℝ) ≤
      (Combinatorics.weightedPartitionCount α N : ℝ) := by
    have h := hdom N
    rw [PowerSeries.coeff_weightedPartitionSeries] at h
    exact_mod_cast h
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private lemma summable_norm_coeff_one_sub_X_pow (m : ℕ) (q : ℂ) :
    Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) :
          ℂ) * q ^ N‖ := by
  refine summable_of_ne_finset_zero (s := {0, m}) fun N hN ↦ ?_
  rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hN
  rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow, ite_eq_right hN.1,
    ite_eq_right hN.2, sub_zero, Int.cast_zero, zero_mul, norm_zero]

private lemma hasSum_coeff_one_sub_X_pow (m : ℕ) (q : ℂ) :
    HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) :
            ℂ) * q ^ N)
      (1 - q ^ m) := by
  have h1 : HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (1 : PowerSeries ℤ) : ℤ) : ℂ) * q ^ N) 1 := by
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun N ↦ ?_
    rw [PowerSeries.coeff_one]
    split_ifs with h0
    · subst h0; simp
    · simp
  have hm : HasSum (fun N : ℕ ↦
      ((PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ m) : ℤ) : ℂ) * q ^ N) (q ^ m) := by
    refine (hasSum_ite_eq m (q ^ m)).congr_fun fun N ↦ ?_
    rw [PowerSeries.coeff_X_pow]
    split_ifs with h
    · subst h; simp
    · simp
  refine (h1.sub hm).congr_fun fun N ↦ ?_
  rw [map_sub, Int.cast_sub, sub_mul]

private lemma hasSum_coeff_prod_one_sub_even_step (a M : ℕ) (q : ℂ) :
    (Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N
          (∏ j ∈ Finset.range M,
            ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))) : ℤ) : ℂ) *
        q ^ N‖) ∧
      HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N
            (∏ j ∈ Finset.range M,
              ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))) : ℤ) : ℂ) *
          q ^ N)
        (TauCeti.qPochhammer (q ^ a) (q ^ 2) M) := by
  induction M with
  | zero =>
    simp only [Finset.prod_range_zero, TauCeti.qPochhammer_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun N hN ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hN
      rw [PowerSeries.coeff_one, ite_eq_right hN, Int.cast_zero, zero_mul, norm_zero]
    · refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun N ↦ ?_
      rw [PowerSeries.coeff_one]
      split_ifs with h0
      · subst h0; simp
      · simp
  | succ M ih =>
    simp_rw [Finset.prod_range_succ]
    rw [TauCeti.qPochhammer_succ]
    have hsn := summable_norm_coeff_one_sub_X_pow (a + 2 * M) q
    have hsh : HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N
          ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * M)) : ℤ) : ℂ) *
          q ^ N)
        (1 - q ^ a * (q ^ 2) ^ M) := by
      rw [← pow_mul, ← pow_add]
      exact hasSum_coeff_one_sub_X_pow (a + 2 * M) q
    exact ⟨summable_norm_coeff_mul ih.1 hsn, hasSum_coeff_mul ih.2 hsh ih.1 hsn⟩

/-- Absolute summability of $\sum_{N \ge 0} ([X^N]\, \mathrm{evenStepProd}(a))\, q^N$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_coeff_evenStepProd (a : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ ‖((PowerSeries.coeff N (evenStepProd a) : ℤ) : ℂ) * q ^ N‖) :=
  summable_norm_of_absDom_weighted Combinatorics.hasPolyWeightGrowth_const_one
    (absDom_evenStepProd a) hq

/-- Analytic evaluation of `evenStepProd a` on $\lVert q \rVert < 1$:
$\sum_{N \ge 0} ([X^N]\, \mathrm{evenStepProd}(a))\, q^N = (q^a; q^2)_\infty$. -/
theorem hasSum_coeff_evenStepProd (a : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (evenStepProd a) : ℤ) : ℂ) * q ^ N)
      (TauCeti.qPochhammerInf (q ^ a) (q ^ 2)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [evenStepProd_zero, map_zero, Int.cast_zero, zero_mul, pow_zero,
      TauCeti.qPochhammerInf_one_left]
    exact hasSum_zero
  · have hsum_g := (summable_norm_coeff_evenStepProd a hq).of_norm
    suffices htsum : (∑' N : ℕ, ((PowerSeries.coeff N (evenStepProd a) : ℤ) : ℂ) * q ^ N) =
        TauCeti.qPochhammerInf (q ^ a) (q ^ 2) by
      exact htsum ▸ hsum_g.hasSum
    let P : ℕ → PowerSeries ℤ := fun M ↦
      ∏ j ∈ Finset.range M, ((1 : PowerSeries ℤ) - (PowerSeries.X : PowerSeries ℤ) ^ (a + 2 * j))
    have hdom : Summable fun N : ℕ ↦
        ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 1) N : ℂ) * q ^ N‖ :=
      Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
        Combinatorics.hasPolyWeightGrowth_const_one hq
    have htend1 : Tendsto (fun M : ℕ ↦ ∑' N : ℕ, ((PowerSeries.coeff N (P M) : ℤ) : ℂ) * q ^ N)
        atTop (𝓝 (∑' N : ℕ, ((PowerSeries.coeff N (evenStepProd a) : ℤ) : ℂ) * q ^ N)) := by
      refine tendsto_tsum_of_dominated_convergence hdom (fun N ↦ ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop N] with M hM
        rw [coeff_evenStepProd_eq_coeff_prod_range a hM]
      · refine Eventually.of_forall fun M N ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
        have hle : ((|PowerSeries.coeff N (P M)| : ℤ) : ℝ) ≤
            (Combinatorics.weightedPartitionCount (fun _ ↦ 1) N : ℝ) := by
          exact_mod_cast abs_coeff_prod_one_sub_even_step_le ha M N
        exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hq2 : ‖q ^ 2‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    have htend2 : Tendsto (fun M : ℕ ↦ ∑' N : ℕ, ((PowerSeries.coeff N (P M) : ℤ) : ℂ) * q ^ N)
        atTop (𝓝 (TauCeti.qPochhammerInf (q ^ a) (q ^ 2))) :=
      (TauCeti.tendsto_qPochhammer hq2 (q ^ a)).congr fun M ↦
        (hasSum_coeff_prod_one_sub_even_step a M q).2.tsum_eq.symm
    exact tendsto_nhds_unique htend1 htend2

/-- `tsum` form of `hasSum_coeff_evenStepProd` on $\lVert q \rVert < 1$. -/
theorem tsum_coeff_evenStepProd (a : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, ((PowerSeries.coeff N (evenStepProd a) : ℤ) : ℂ) * q ^ N) =
      TauCeti.qPochhammerInf (q ^ a) (q ^ 2) :=
  (hasSum_coeff_evenStepProd a hq).tsum_eq

/-- Absolute summability of $\sum_{N \ge 0} ([X^N]\, \mathrm{invOddStepProdSq}(n))\, q^N$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_coeff_invOddStepProdSq (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ ↦ ‖((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N‖) :=
  summable_norm_of_absDom_weighted (Combinatorics.hasPolyWeightGrowth_const 2)
    (absDom_invOddStepProdSq n) hq

/-- Analytic evaluation of `invOddStepProdSq n` on $\lVert q \rVert < 1$:
$\sum_{N \ge 0} ([X^N]\, \mathrm{invOddStepProdSq}(n))\, q^N = ((q^{2n + 1}; q^2)_\infty^2)^{-1}$.
-/
theorem hasSum_coeff_invOddStepProdSq (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N)
      ((TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)⁻¹) := by
  set S : ℂ := ∑' N : ℕ, ((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N
  have hSn : Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N‖ :=
    summable_norm_coeff_invOddStepProdSq n hq
  have hSh : HasSum (fun N : ℕ ↦
      ((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N) S :=
    hSn.of_norm.hasSum
  have hEn := summable_norm_coeff_evenStepProd (2 * n + 1) hq
  have hEh := hasSum_coeff_evenStepProd (2 * n + 1) hq
  have hE2n : Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N (evenStepProd (2 * n + 1) ^ 2) : ℤ) : ℂ) * q ^ N‖ := by
    simp_rw [sq (evenStepProd (2 * n + 1))]
    exact summable_norm_coeff_mul hEn hEn
  have hE2h : HasSum (fun N : ℕ ↦
      ((PowerSeries.coeff N (evenStepProd (2 * n + 1) ^ 2) : ℤ) : ℂ) * q ^ N)
      (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) := by
    simp_rw [sq (evenStepProd (2 * n + 1)),
      sq (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2))]
    exact hasSum_coeff_mul hEh hEh hEn hEn
  have hprod := hasSum_coeff_mul hE2h hSh hE2n hSn
  simp_rw [evenStepProd_sq_mul_invOddStepProdSq] at hprod
  have hone :
      HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (1 : PowerSeries ℤ) : ℤ) : ℂ) * q ^ N) 1 := by
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun N ↦ ?_
    rw [PowerSeries.coeff_one]
    split_ifs with h0
    · subst h0; simp
    · simp
  have hmul_eq : TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2 * S = 1 :=
    hprod.unique hone
  have hS_eq : S = (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul_eq
  rwa [← hS_eq]

/-- `tsum` form of `hasSum_coeff_invOddStepProdSq` on $\lVert q \rVert < 1$. -/
theorem tsum_coeff_invOddStepProdSq (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, ((PowerSeries.coeff N (invOddStepProdSq n) : ℤ) : ℂ) * q ^ N) =
      (TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)⁻¹ :=
  (hasSum_coeff_invOddStepProdSq n hq).tsum_eq

/-! ### Double-series Fubini evaluation for `seriesC` and `seriesD` -/

private lemma analytic_shifted_triple_series {s a b r : ℕ → ℕ}
    (hs : ∀ n : ℕ, n + 1 ≤ s n) {q : ℂ} (hq : ‖q‖ < 1) :
    (Summable fun N : ℕ ↦
      ‖((∑ n ∈ Finset.range (N + 1),
          PowerSeries.coeff N
            ((PowerSeries.X : PowerSeries ℤ) ^ (s n) *
              (evenStepProd (a n) * evenStepProd (b n) * invOddStepProdSq (r n))) : ℤ) : ℂ) *
        q ^ N‖) ∧
      (Summable fun n : ℕ ↦
        q ^ (s n) *
          (TauCeti.qPochhammerInf (q ^ (a n)) (q ^ 2) *
            TauCeti.qPochhammerInf (q ^ (b n)) (q ^ 2) /
            TauCeti.qPochhammerInf (q ^ (2 * r n + 1)) (q ^ 2) ^ 2)) ∧
      HasSum (fun N : ℕ ↦
        ((∑ n ∈ Finset.range (N + 1),
            PowerSeries.coeff N
              ((PowerSeries.X : PowerSeries ℤ) ^ (s n) *
                (evenStepProd (a n) * evenStepProd (b n) * invOddStepProdSq (r n))) : ℤ) : ℂ) *
          q ^ N)
        (∑' n : ℕ,
          q ^ (s n) *
            (TauCeti.qPochhammerInf (q ^ (a n)) (q ^ 2) *
              TauCeti.qPochhammerInf (q ^ (b n)) (q ^ 2) /
              TauCeti.qPochhammerInf (q ^ (2 * r n + 1)) (q ^ 2) ^ 2)) := by
  let core : ℕ → PowerSeries ℤ := fun n ↦
    evenStepProd (a n) * evenStepProd (b n) * invOddStepProdSq (r n)
  let term : ℕ → PowerSeries ℤ := fun n ↦ (PowerSeries.X : PowerSeries ℤ) ^ (s n) * core n
  let coeffSeq : ℕ → ℤ := fun N ↦ ∑ n ∈ Finset.range (N + 1), PowerSeries.coeff N (term n)
  let rhs : ℕ → ℂ := fun n ↦
    q ^ (s n) *
      (TauCeti.qPochhammerInf (q ^ (a n)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (b n)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * r n + 1)) (q ^ 2) ^ 2)
  let F : ℕ → ℕ → ℂ := fun n N ↦ ((PowerSeries.coeff N (term n) : ℤ) : ℂ) * q ^ N
  have hW4 : Summable fun j : ℕ ↦
      ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 4) j : ℂ) * q ^ j‖ :=
    Combinatorics.summable_norm_complex_weightedPartitionCount_mul_pow
      (Combinatorics.hasPolyWeightGrowth_const 4) hq
  set Cq : ℝ := ∑' j : ℕ,
    ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 4) j : ℂ) * q ^ j‖
  have hrow_hasSum : ∀ n : ℕ, HasSum (F n) (rhs n) := fun n ↦ by
    have h1n := summable_norm_coeff_evenStepProd (a n) hq
    have h1h := hasSum_coeff_evenStepProd (a n) hq
    have h2n := summable_norm_coeff_evenStepProd (b n) hq
    have h2h := hasSum_coeff_evenStepProd (b n) hq
    have h3n := summable_norm_coeff_invOddStepProdSq (r n) hq
    have h3h := hasSum_coeff_invOddStepProdSq (r n) hq
    have hcore_h : HasSum (fun j : ℕ ↦ ((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j)
        (TauCeti.qPochhammerInf (q ^ (a n)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (b n)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * r n + 1)) (q ^ 2) ^ 2) := by
      rw [div_eq_mul_inv]
      exact hasSum_coeff_mul (hasSum_coeff_mul h1h h2h h1n h2n) h3h
        (summable_norm_coeff_mul h1n h2n) h3n
    have hmul_h := hcore_h.mul_left (q ^ (s n))
    have hsup : ∀ N : ℕ, N ∉ Set.range (fun j : ℕ ↦ j + s n) → F n N = 0 := fun N hN ↦ by
      have hlt : N < s n := by
        by_contra hge
        exact hN ⟨N - s n, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
      dsimp only [F, term]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero, zero_mul]
    rw [← (add_left_injective (s n)).hasSum_iff hsup]
    refine hmul_h.congr_fun fun j ↦ ?_
    dsimp only [Function.comp_apply, F, term]
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (s n) j),
      Nat.add_sub_cancel, pow_add]
    ring
  have hrow_norm : ∀ n : ℕ, (Summable fun N : ℕ ↦ ‖F n N‖) ∧
      (∑' N : ℕ, ‖F n N‖) ≤ ‖q‖ ^ (s n) * Cq := fun n ↦ by
    have hcore_le : ∀ j : ℕ, ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖ ≤
        ‖(Combinatorics.weightedPartitionCount (fun _ ↦ 4) j : ℂ) * q ^ j‖ := fun j ↦ by
      rw [norm_mul, norm_mul, Complex.norm_intCast, ← Int.cast_abs, Complex.norm_natCast]
      have hle : ((|PowerSeries.coeff j (core n)| : ℤ) : ℝ) ≤
          (Combinatorics.weightedPartitionCount (fun _ ↦ 4) j : ℝ) := by
        have h := absDom_triple_core (a n) (b n) (r n) j
        rw [PowerSeries.coeff_weightedPartitionSeries] at h
        exact_mod_cast h
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hcore_sum : Summable fun j : ℕ ↦
        ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖ :=
      hW4.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hcore_le
    have hsup : ∀ N : ℕ, N ∉ Set.range (fun j : ℕ ↦ j + s n) → ‖F n N‖ = 0 := fun N hN ↦ by
      have hlt : N < s n := by
        by_contra hge
        exact hN ⟨N - s n, Nat.sub_add_cancel (Nat.le_of_not_lt hge)⟩
      dsimp only [F, term]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero, zero_mul,
        norm_zero]
    have hshift_eq : ∀ j : ℕ, ‖F n (j + s n)‖ =
        ‖q‖ ^ (s n) * ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖ := fun j ↦ by
      dsimp only [F, term]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left (Nat.le_add_left (s n) j),
        Nat.add_sub_cancel,
        show ((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ (j + s n) =
          q ^ (s n) * (((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j) by rw [pow_add]; ring,
        norm_mul, norm_pow]
    have hhasSum_F : HasSum (fun N : ℕ ↦ ‖F n N‖)
        (‖q‖ ^ (s n) * ∑' j : ℕ, ‖((PowerSeries.coeff j (core n) : ℤ) : ℂ) * q ^ j‖) := by
      rw [← (add_left_injective (s n)).hasSum_iff hsup]
      refine (hcore_sum.hasSum.mul_left (‖q‖ ^ (s n))).congr_fun fun j ↦ ?_
      dsimp only [Function.comp_apply]
      exact hshift_eq j
    refine ⟨hhasSum_F.summable, ?_⟩
    rw [hhasSum_F.tsum_eq]
    exact mul_le_mul_of_nonneg_left (hcore_sum.tsum_le_tsum hcore_le hW4)
      (pow_nonneg (norm_nonneg q) _)
  have hCq_nn : 0 ≤ Cq := tsum_nonneg fun _ ↦ norm_nonneg _
  have hsum_rows : Summable fun n : ℕ ↦ ∑' N : ℕ, ‖F n N‖ := by
    have hgeom : Summable fun n : ℕ ↦ ‖q‖ ^ (n + 1) * Cq :=
      ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left ‖q‖).mul_right Cq |>
        Summable.congr <| fun n ↦ by rw [pow_succ']
    refine hgeom.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦
      (hrow_norm n).2.trans <| mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (hs n)) hCq_nn
  have hprod_norm : Summable fun p : ℕ × ℕ ↦ ‖F p.1 p.2‖ :=
    (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun n ↦ (hrow_norm n).1, hsum_rows⟩
  have hprod_F : Summable (Function.uncurry F) := hprod_norm.of_norm
  have hswap_norm := (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod_norm.prod_symm
  have hcol_eq : ∀ N : ℕ, (∑' n : ℕ, F n N) = (coeffSeq N : ℂ) * q ^ N := fun N ↦ by
    have hvan : ∀ n : ℕ, n ∉ Finset.range (N + 1) → F n N = 0 := fun n hn ↦ by
      have hge : N + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      have hlt : N < s n := by have := hs n; omega
      dsimp only [F, term]
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (not_le.mpr hlt), Int.cast_zero, zero_mul]
    rw [tsum_eq_sum hvan]
    dsimp only [coeffSeq, F]
    rw [Int.cast_sum, Finset.sum_mul]
  have hcol_norm_sum : Summable fun N : ℕ ↦ ‖(coeffSeq N : ℂ) * q ^ N‖ := by
    refine hswap_norm.2.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    rw [← hcol_eq N]
    exact norm_tsum_le_tsum_norm (hswap_norm.1 N)
  have hrhs_sum : Summable rhs := by
    refine hsum_rows.of_norm_bounded fun n ↦ ?_
    rw [← (hrow_hasSum n).tsum_eq]
    exact norm_tsum_le_tsum_norm (hrow_norm n).1
  have hcomm : (∑' N : ℕ, ∑' n : ℕ, F n N) = ∑' n : ℕ, ∑' N : ℕ, F n N :=
    hprod_F.tsum_comm' (fun n ↦ (hrow_norm n).1.of_norm) (fun N ↦ (hswap_norm.1 N).of_norm)
  have htsum_eq : (∑' N : ℕ, (coeffSeq N : ℂ) * q ^ N) = ∑' n : ℕ, rhs n := by
    simp_rw [← hcol_eq]
    rw [hcomm]
    exact tsum_congr fun n ↦ (hrow_hasSum n).tsum_eq
  exact ⟨hcol_norm_sum, hrhs_sum, htsum_eq ▸ hcol_norm_sum.of_norm.hasSum⟩

/-- Absolute summability of $\sum_{n \ge 0} C'(k, m, n)\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for $m > 0$. -/
theorem summable_norm_coeffC (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(coeffC k m n : ℂ) * q ^ n‖) := by
  have h := (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 1)) (a := fun n ↦ 2 * n + 2)
    (b := fun n ↦ 2 * n + 2 * k) (r := fun n ↦ n)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 1).trans (Nat.le_mul_of_pos_left _ hm)) hq).1
  refine h.congr fun N ↦ ?_
  rw [coeffC_eq_sum_range hm k N]
  rfl

/-- Summability of the analytic $q$-Pochhammer series for $C'(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for $m > 0$. -/
theorem summable_seriesC_rhs (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ q ^ (m * (2 * n + 1)) *
      (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)) :=
  (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 1)) (a := fun n ↦ 2 * n + 2)
    (b := fun n ↦ 2 * n + 2 * k) (r := fun n ↦ n)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 1).trans (Nat.le_mul_of_pos_left _ hm)) hq).2.1

/-- Analytic generating-function identity for $C'(k, m, n)$ on $\lVert q \rVert < 1$ ($m > 0$):
$\sum_{n \ge 0} C'(k, m, n)\, q^n = \sum_{n \ge 0} q^{m(2n + 1)}
\frac{(q^{2n + 2}, q^{2n + 2k}; q^2)_\infty}{(q^{2n + 1}; q^2)_\infty^2}$. -/
theorem hasSum_coeffC (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coeffC k m n : ℂ) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2)) := by
  have h := (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 1)) (a := fun n ↦ 2 * n + 2)
    (b := fun n ↦ 2 * n + 2 * k) (r := fun n ↦ n)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 1).trans (Nat.le_mul_of_pos_left _ hm)) hq).2.2
  refine h.congr_fun fun N ↦ ?_
  rw [coeffC_eq_sum_range hm k N]
  rfl

/-- `tsum` form of `hasSum_coeffC` on $\lVert q \rVert < 1$ for $m > 0$. -/
theorem tsum_coeffC_eq (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffC k m n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 1)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 2)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 1)) (q ^ 2) ^ 2) :=
  (hasSum_coeffC k hm hq).tsum_eq

/-- Absolute summability of $\sum_{n \ge 0} D'(k, m, n)\, q^n$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for $m > 0$. -/
theorem summable_norm_coeffD (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(coeffD k m n : ℂ) * q ^ n‖) := by
  have h := (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 2)) (a := fun n ↦ 2 * n + 4)
    (b := fun n ↦ 2 * n + 2 + 2 * k) (r := fun n ↦ n + 1)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 2).trans (Nat.le_mul_of_pos_left _ hm)) hq).1
  refine h.congr fun N ↦ ?_
  rw [coeffD_eq_sum_range hm k N]
  rfl

/-- Summability of the analytic $q$-Pochhammer series for $D'(k, m, n)$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$ for $m > 0$. -/
theorem summable_seriesD_rhs (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ q ^ (m * (2 * n + 2)) *
      (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)) := by
  have h := (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 2)) (a := fun n ↦ 2 * n + 4)
    (b := fun n ↦ 2 * n + 2 + 2 * k) (r := fun n ↦ n + 1)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 2).trans (Nat.le_mul_of_pos_left _ hm)) hq).2.1
  exact h.congr fun n ↦ by rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]

/-- Analytic generating-function identity for $D'(k, m, n)$ on $\lVert q \rVert < 1$ ($m > 0$):
$\sum_{n \ge 0} D'(k, m, n)\, q^n = \sum_{n \ge 0} q^{m(2n + 2)}
\frac{(q^{2n + 4}, q^{2n + 2 + 2k}; q^2)_\infty}{(q^{2n + 3}; q^2)_\infty^2}$. -/
theorem hasSum_coeffD (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (coeffD k m n : ℂ) * q ^ n)
      (∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2)) := by
  have h := (analytic_shifted_triple_series
    (s := fun n ↦ m * (2 * n + 2)) (a := fun n ↦ 2 * n + 4)
    (b := fun n ↦ 2 * n + 2 + 2 * k) (r := fun n ↦ n + 1)
    (fun n ↦ (by omega : n + 1 ≤ 2 * n + 2).trans (Nat.le_mul_of_pos_left _ hm)) hq).2.2
  have hrhs : (∑' n : ℕ, q ^ (m * (2 * n + 2)) *
      (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
        TauCeti.qPochhammerInf (q ^ (2 * (n + 1) + 1)) (q ^ 2) ^ 2)) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
    tsum_congr fun n ↦ by rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  rw [← hrhs]
  refine h.congr_fun fun N ↦ ?_
  rw [coeffD_eq_sum_range hm k N]
  rfl

/-- `tsum` form of `hasSum_coeffD` on $\lVert q \rVert < 1$ for $m > 0$. -/
theorem tsum_coeffD_eq (k : ℕ) {m : ℕ} (hm : 0 < m) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (coeffD k m n : ℂ) * q ^ n) =
      ∑' n : ℕ, q ^ (m * (2 * n + 2)) *
        (TauCeti.qPochhammerInf (q ^ (2 * n + 4)) (q ^ 2) *
          TauCeti.qPochhammerInf (q ^ (2 * n + 2 + 2 * k)) (q ^ 2) /
          TauCeti.qPochhammerInf (q ^ (2 * n + 3)) (q ^ 2) ^ 2) :=
  (hasSum_coeffD k hm hq).tsum_eq

end Papers.arxiv_2507_09276
