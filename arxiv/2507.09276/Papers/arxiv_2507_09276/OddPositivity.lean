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
public import Mathlib.Data.Rat.Floor

/-!
# Positivity and Partition Inequalities for Two-Color Partitions with Odd Smallest Part

Positivity theorems and two-color partition inequalities for the odd-smallest-part series
$\sum_{n \ge 0} C'(k, m, n)\, q^n$ and parity counts $C_0(k, m, n), C_1(k, m, n)$ from
George E. Andrews and Mohamed El Bachraoui, *"Certain positive $q$-series and inequalities for
two-color partitions"* (`arXiv:2507.09276v1`), proved under standard Lean axioms.

Starting from the Heine-transformed generating series and combinatorial parity bridge established
in `Partitions` and `Transformations`, we:
1. Deduce the small-parameter partition inequalities $C_1(k, m, n) \le C_0(k, m, n)$ for
   $(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1)\}$.
2. Develop the alternating-geometric series $\frac{1}{(1 + q)(1 - q^{2n + 3})}$ (`altGeomSeries`)
   and its monomial shifts $\frac{q^A}{(1 + q)(1 - q^{2n + 3})}$ (`shiftedAltGeomSeries`), derive
   the partial-fraction decomposition of
   $\frac{q^3(1 - q^{2n + 2})(1 - q^{2n + 4})}{(1 - q)(1 - q^{2n + 3})(1 - q^{2n + 5})}$, and
   establish positivity of $\sum_{n \ge 0} C'(2, 3, n)\, q^n$ together with
   $C_1(2, 3, n) \le C_0(2, 3, n)$.
3. Decompose $\frac{(1 - X^{2n + 3})(1 - X^{2n + 5})}{(1 - X)(1 - X^3)(1 - X^5)}$ according to the
   residue of $n \bmod 3$ to prove positivity of $\sum_{n \ge 0} C'(4, 1, n)\, q^n$,
   $C_1(4, 1, n) \le C_0(4, 1, n)$, and positivity of $\sum_{n \ge 0} C'(k, 1, n)\, q^n$ for all
   $1 \le k \le 4$, together with intended-domain non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2507_09276.countC1_one_one_le_countC0`,
  `Papers.arxiv_2507_09276.countC1_two_le_countC0`,
  `Papers.arxiv_2507_09276.countC1_three_one_le_countC0`: two-color partition inequalities
  $C_1(k, m, n) \le C_0(k, m, n)$ for $(k, m) \in \{(1, 1), (2, 1), (2, 2), (3, 1)\}$.
* `Papers.arxiv_2507_09276.invOneAddX`, `Papers.arxiv_2507_09276.altGeomSeries`,
  `Papers.arxiv_2507_09276.shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.hasSum_coeff_altGeomSeries`,
  `Papers.arxiv_2507_09276.coeff_altGeomSeries`,
  `Papers.arxiv_2507_09276.coeff_eq_of_hasSum_altGeomSeries`: formal and complex-analytic
  alternating-geometric series $\frac{1}{(1 + q)(1 - q^{2n + 3})}$ and exact floor-parity
  coefficient formulas.
* `Papers.arxiv_2507_09276.hasSum_coeff_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.coeff_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.ratCast_coeff_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.coeff_eq_of_hasSum_shiftedAltGeomSeries`,
  `Papers.arxiv_2507_09276.coeff_shiftedAltGeomSeries_of_le`,
  `Papers.arxiv_2507_09276.ratCast_coeff_shiftedAltGeomSeries_of_le`,
  `Papers.arxiv_2507_09276.coeff_eq_of_hasSum_shiftedAltGeomSeries_of_le`,
  `Papers.arxiv_2507_09276.counterexample_unamended_shiftedAltGeom_zero_five_zero`,
  `Papers.arxiv_2507_09276.not_unamended_cor1_C23`,
  `Papers.arxiv_2507_09276.not_unamended_cor1_C23_complex`: general shifted coefficient formulas,
  unamended specialization for $A \le 2n + 3$, low-degree counterexample at $(n, A, N) = (0, 5, 0)$,
  and direct rational and complex disproofs of the unamended statement of Corollary 5.
* `Papers.arxiv_2507_09276.c23Summand_eq_partialFractions`,
  `Papers.arxiv_2507_09276.c23CoreSeries`,
  `Papers.arxiv_2507_09276.c23CoreSeries_eq_partialFractions`,
  `Papers.arxiv_2507_09276.coeff_c23CoreSeries_nonneg`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_two_three`,
  `Papers.arxiv_2507_09276.countC1_two_three_le_countC0`: partial-fraction decomposition,
  summand nonnegativity, series positivity, and partition inequality for $(k, m) = (2, 3)$.
* `Papers.arxiv_2507_09276.c41CoreSeries`,
  `Papers.arxiv_2507_09276.coeff_c41CoreSeries_nonneg`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_four_one`,
  `Papers.arxiv_2507_09276.countC1_four_one_le_countC0`,
  `Papers.arxiv_2507_09276.isPositiveSeries_coeffC_one_of_le_four`: mod-$3$ decomposition,
  series positivity, and partition inequality for $(k, m) = (4, 1)$ and $1 \le k \le 4$.
* `Papers.arxiv_2507_09276.coeffC_two_three_three_eq_one`,
  `Papers.arxiv_2507_09276.countC0_two_three_three_pos`,
  `Papers.arxiv_2507_09276.coeffC_four_one_one_eq_one`,
  `Papers.arxiv_2507_09276.countC0_four_one_one_pos`: non-vacuity evaluations.

## Source correspondence

Corresponds to Section 2 (lines 225--251), Section 5 (lines 411--542), and Section 6
(lines 543--562) of `GEAMELp7positivity.tex`:
* Corollary 1 (`\label{cor ineqC1}`, lines 226--232): `countC1_one_one_le_countC0`,
  `countC1_two_le_countC0`, `countC1_three_one_le_countC0`.
* Lemma 1 (`\label{lem-1 C23}`, lines 422--461): `altGeomSeries`, `hasSum_coeff_altGeomSeries`,
  `tsum_coeff_altGeomSeries`, `coeff_altGeomSeries`, `coeff_eq_of_hasSum_altGeomSeries`.
* Corollary 5 (`\label{cor-1 C23}`, lines 463--475): `shiftedAltGeomSeries`,
  `hasSum_coeff_shiftedAltGeomSeries`, `tsum_coeff_shiftedAltGeomSeries`,
  `coeff_shiftedAltGeomSeries`, `ratCast_coeff_shiftedAltGeomSeries`,
  `coeff_eq_of_hasSum_shiftedAltGeomSeries`, `coeff_shiftedAltGeomSeries_of_le`,
  `ratCast_coeff_shiftedAltGeomSeries_of_le`, `coeff_eq_of_hasSum_shiftedAltGeomSeries_of_le`,
  `counterexample_unamended_shiftedAltGeom_zero_five_zero`, `not_unamended_cor1_C23`,
  `not_unamended_cor1_C23_complex`.
* Lemma 2 (`\label{lem-2 C23}`, lines 478--489), Theorem 2 (`\label{thm positiveC23}`,
  lines 235--237, 490--541), and Corollary 2 (`\label{cor ineqC23}`, lines 238--240):
  `c23Summand_eq_partialFractions`, `c23CoreSeries`, `c23CoreSeries_eq_partialFractions`,
  `coeff_c23CoreSeries_nonneg`, `isPositiveSeries_coeffC_two_three`,
  `countC1_two_three_le_countC0`.
* Theorem 3 (`\label{thm positiveC41}`, lines 243--245, 543--562) and Corollary 3
  (`\label{cor ineqC41}`, lines 247--249): `c41CoreSeries`, `coeff_c41CoreSeries_nonneg`,
  `isPositiveSeries_coeffC_four_one`, `countC1_four_one_le_countC0`,
  `isPositiveSeries_coeffC_one_of_le_four`.

## Formalization notes

In Section 5, Corollary `\label{cor-1 C23}` (`arXiv:2507.09276v1`, lines 463--475), shifting the
expansion of $\frac{1}{(1 + q)(1 - q^{2n + 3})}$ by $q^A$ requires the condition $N \ge A$ in the
nonzero branch when $A > 2n + 3$. For example, at $n = 0$, $A = 5$, and $N = 0$, the power series
$\frac{q^5}{(1 + q)(1 - q^3)}$ has constant term $a(0) = 0$, whereas
$\lfloor (0 - 5) / 3 \rfloor = -2 \equiv 0 \pmod{2}$ yields $(-1)^{0 - 5} = -1$ in the unamended
piecewise display (`counterexample_unamended_shiftedAltGeom_zero_five_zero`,
`not_unamended_cor1_C23`). We formalize the sharp general formula with $A \le N$ in
`coeff_shiftedAltGeomSeries` and `ratCast_coeff_shiftedAltGeomSeries`, and prove in
`coeff_shiftedAltGeomSeries_of_le` and `ratCast_coeff_shiftedAltGeomSeries_of_le` that the
unamended formula holds as written whenever $A \le 2n + 3$ (since for $N < A \le 2n + 3$ one has
$\lfloor (N - A) / (2n + 3) \rfloor = -1$, which is odd), including the specializations $A = 2$ and
$A = 3$ used in the proof of Theorem `\label{thm positiveC23}`.
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2507_09276

/-! ### Small-parameter two-color partition inequalities (`(1, 1)`, `(2, m)`, `(3, 1)`) -/

/-- For every nonnegative integer $n$, the parity counts of $\mathcal{C}(1, 1, n)$ satisfy
$C_1(1, 1, n) \le C_0(1, 1, n)$. -/
theorem countC1_one_one_le_countC0 (n : ℕ) : countC1 1 1 n ≤ countC0 1 1 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 Nat.one_pos Nat.one_pos).mp
    isPositiveSeries_coeffC_one_one n

/-- For $m \in \{1, 2\}$ and every nonnegative integer $n$, the parity counts of
$\mathcal{C}(2, m, n)$ satisfy $C_1(2, m, n) \le C_0(2, m, n)$. -/
theorem countC1_two_le_countC0 {m : ℕ} (hm : m = 1 ∨ m = 2) (n : ℕ) :
    countC1 2 m n ≤ countC0 2 m n := by
  rcases hm with rfl | rfl
  · exact (isPositiveSeries_coeffC_iff_countC1_le_countC0 Nat.two_pos Nat.one_pos).mp
      isPositiveSeries_coeffC_two_one n
  · exact (isPositiveSeries_coeffC_iff_countC1_le_countC0 Nat.two_pos Nat.two_pos).mp
      isPositiveSeries_coeffC_two_two n

/-- For every nonnegative integer $n$, the parity counts of $\mathcal{C}(3, 1, n)$ satisfy
$C_1(3, 1, n) \le C_0(3, 1, n)$. -/
theorem countC1_three_one_le_countC0 (n : ℕ) : countC1 3 1 n ≤ countC0 3 1 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 (by decide) Nat.one_pos).mp
    isPositiveSeries_coeffC_three_one n

/-! ### Alternating geometric series `invOneAddX`, `altGeomSeries`, and `shiftedAltGeomSeries` -/

/-- The formal alternating geometric series $\sum_{j = 0}^\infty (-1)^j X^j = (1 + X)^{-1}$ in
`PowerSeries ℤ`. -/
noncomputable def invOneAddX : PowerSeries ℤ :=
  PowerSeries.mk fun j ↦ (-1 : ℤ) ^ j

/-- Definitional unfolding of `invOneAddX`. -/
theorem invOneAddX_def : invOneAddX = PowerSeries.mk fun j ↦ (-1 : ℤ) ^ j :=
  rfl

/-- Coefficient evaluation $[X^j]\, \mathrm{invOneAddX} = (-1)^j$. -/
@[simp, grind =]
theorem coeff_invOneAddX (j : ℕ) : PowerSeries.coeff j invOneAddX = (-1 : ℤ) ^ j :=
  PowerSeries.coeff_mk j _

/-- Left-inverse identity $(1 + X) \cdot \mathrm{invOneAddX} = 1$ in `PowerSeries ℤ`. -/
theorem one_add_X_mul_invOneAddX :
    (1 + (PowerSeries.X : PowerSeries ℤ)) * invOneAddX = 1 := by
  ext j
  rw [← pow_one (PowerSeries.X : PowerSeries ℤ), add_mul, one_mul, map_add,
    PowerSeries.coeff_X_pow_mul', coeff_invOneAddX, PowerSeries.coeff_one]
  cases j with
  | zero => simp
  | succ d =>
    rw [ite_eq_left (by omega : 1 ≤ d + 1), Nat.add_sub_cancel, coeff_invOneAddX d,
      ite_eq_right (Nat.succ_ne_zero d), pow_succ]
    ring

/-- Right-inverse identity $\mathrm{invOneAddX} \cdot (1 + X) = 1$ in `PowerSeries ℤ`. -/
theorem invOneAddX_mul_one_add_X :
    invOneAddX * (1 + (PowerSeries.X : PowerSeries ℤ)) = 1 := by
  rw [mul_comm, one_add_X_mul_invOneAddX]

/-- Absolute summability of $\sum_{j \ge 0} ([X^j]\, \mathrm{invOneAddX})\, q^j$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_coeff_invOneAddX {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun j : ℕ ↦ ‖((PowerSeries.coeff j invOneAddX : ℤ) : ℂ) * q ^ j‖ := by
  refine (summable_geometric_of_lt_one (norm_nonneg q) hq).congr fun j ↦ ?_
  rw [coeff_invOneAddX, Int.cast_pow, Int.cast_neg, Int.cast_one, norm_mul, norm_pow,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Complex-analytic evaluation $\sum_{j \ge 0} (-1)^j q^j = (1 + q)^{-1}$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem hasSum_coeff_invOneAddX {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun j : ℕ ↦ ((PowerSeries.coeff j invOneAddX : ℤ) : ℂ) * q ^ j) ((1 + q)⁻¹) := by
  have hnq : ‖-q‖ < 1 := by rwa [norm_neg]
  have hg := hasSum_geometric_of_norm_lt_one hnq
  rw [sub_neg_eq_add] at hg
  refine hg.congr_fun fun j ↦ ?_
  rw [coeff_invOneAddX, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_pow, neg_one_mul]

/-- `tsum` form of `hasSum_coeff_invOneAddX` on $\lVert q \rVert < 1$. -/
theorem tsum_coeff_invOneAddX {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' j : ℕ, ((PowerSeries.coeff j invOneAddX : ℤ) : ℂ) * q ^ j) = (1 + q)⁻¹ :=
  (hasSum_coeff_invOneAddX hq).tsum_eq

/-- The formal alternating-geometric product series
$\frac{1}{(1 + X)(1 - X^{2n + 3})} = \mathrm{invOneAddX} \cdot \mathrm{invOneSubPow}(2n + 3)$ in
`PowerSeries ℤ`. -/
noncomputable def altGeomSeries (n : ℕ) : PowerSeries ℤ :=
  invOneAddX * invOneSubPow (2 * n + 3)

/-- Definitional unfolding of `altGeomSeries`. -/
theorem altGeomSeries_def (n : ℕ) :
    altGeomSeries n = invOneAddX * invOneSubPow (2 * n + 3) :=
  rfl

/-- The monomial-shifted formal alternating-geometric series
$\frac{X^A}{(1 + X)(1 - X^{2n + 3})} = X^A \cdot \mathrm{altGeomSeries}(n)$ in `PowerSeries ℤ`. -/
noncomputable def shiftedAltGeomSeries (n A : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ A * altGeomSeries n

/-- Definitional unfolding of `shiftedAltGeomSeries`. -/
theorem shiftedAltGeomSeries_def (n A : ℕ) :
    shiftedAltGeomSeries n A = (PowerSeries.X : PowerSeries ℤ) ^ A * altGeomSeries n :=
  rfl

/-- Absolute summability of $\sum_{N \ge 0} ([X^N]\, \mathrm{altGeomSeries}(n))\, q^N$ on
$\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_coeff_altGeomSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦ ‖((PowerSeries.coeff N (altGeomSeries n) : ℤ) : ℂ) * q ^ N‖ := by
  rw [altGeomSeries_def]
  exact summable_norm_coeff_mul (summable_norm_coeff_invOneAddX hq)
    (summable_norm_coeff_invOneSubPow (by omega) hq)

/-- Analytic generating-function evaluation for `altGeomSeries n` on $\lVert q \rVert < 1$:
$\sum_{N \ge 0} ([X^N]\, \mathrm{altGeomSeries}(n))\, q^N = \frac{1}{(1 + q)(1 - q^{2n + 3})}$. -/
theorem hasSum_coeff_altGeomSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (altGeomSeries n) : ℤ) : ℂ) * q ^ N)
      (1 / ((1 + q) * (1 - q ^ (2 * n + 3)))) := by
  rw [altGeomSeries_def, one_div, mul_inv]
  exact hasSum_coeff_mul (hasSum_coeff_invOneAddX hq)
    (hasSum_coeff_invOneSubPow (by omega) hq)
    (summable_norm_coeff_invOneAddX hq)
    (summable_norm_coeff_invOneSubPow (by omega) hq)

/-- `tsum` form of `hasSum_coeff_altGeomSeries` on $\lVert q \rVert < 1$. -/
theorem tsum_coeff_altGeomSeries (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, ((PowerSeries.coeff N (altGeomSeries n) : ℤ) : ℂ) * q ^ N) =
      1 / ((1 + q) * (1 - q ^ (2 * n + 3))) :=
  (hasSum_coeff_altGeomSeries n hq).tsum_eq

private lemma floor_natCast_div_natCast (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ⌊(N : ℚ) / (d : ℚ)⌋ = ((N / d : ℕ) : ℤ) := by
  have hdq : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  rw [Int.floor_eq_iff, Int.cast_natCast]
  refine ⟨(le_div_iff₀ hdq).mpr ?_, (div_lt_iff₀ hdq).mpr ?_⟩
  · exact_mod_cast Nat.div_mul_le_self N d
  · have hlt : N < (N / d + 1) * d := by
      have hmod := Nat.mod_lt N hd
      have hdiv := Nat.div_add_mod N d
      linarith [mul_comm d (N / d)]
    exact_mod_cast hlt

private lemma sum_range_succ_neg_one_pow (K : ℕ) :
    (∑ m ∈ Finset.range (K + 1), (-1 : ℤ) ^ m) = if Even K then 1 else 0 := by
  induction K with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd M with hev | hod
    · have hnot : ¬ Even (M + 1) := Nat.not_even_iff_odd.mpr (hev.add_one)
      rw [ite_eq_left hev, ite_eq_right hnot, (hev.add_one).neg_one_pow]
      omega
    · have hev1 : Even (M + 1) := hod.add_one
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hod), ite_eq_left hev1, hev1.neg_one_pow]
      omega

/-- Exact floor-parity formula for the coefficients of
$\mathrm{altGeomSeries}(n) = \frac{1}{(1 + X)(1 - X^{2n + 3})}$:
$[X^N]\, \mathrm{altGeomSeries}(n) = (-1)^N$ if $\lfloor N / (2n + 3) \rfloor$ is even, and $0$
otherwise. -/
theorem coeff_altGeomSeries (n N : ℕ) :
    PowerSeries.coeff N (altGeomSeries n) =
      if Even ⌊(N : ℚ) / (2 * n + 3 : ℚ)⌋ then (-1 : ℤ) ^ N else 0 := by
  let d : ℕ := 2 * n + 3
  have hd : 0 < d := by omega
  have hd_odd : Odd d := ⟨n + 1, by omega⟩
  have hcast : (2 * n + 3 : ℚ) = (d : ℚ) := by dsimp only [d]; push_cast; rfl
  rw [hcast, floor_natCast_div_natCast N hd, if_congr (Int.even_natCast (N / d)) rfl rfl,
    altGeomSeries_def, PowerSeries.coeff_mul]
  let S := (Finset.antidiagonal N).filter fun uv : ℕ × ℕ ↦ d ∣ uv.2
  have hfilt : (∑ uv ∈ Finset.antidiagonal N,
      PowerSeries.coeff uv.1 invOneAddX * PowerSeries.coeff uv.2 (invOneSubPow d)) =
      ∑ uv ∈ S, (-1 : ℤ) ^ uv.1 := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal N) (fun uv ↦ d ∣ uv.2)]
    have hzero : (∑ uv ∈ (Finset.antidiagonal N).filter (fun uv ↦ ¬ d ∣ uv.2),
        PowerSeries.coeff uv.1 invOneAddX * PowerSeries.coeff uv.2 (invOneSubPow d)) = 0 :=
      Finset.sum_eq_zero fun uv huv ↦ by
        rw [coeff_invOneSubPow hd, ite_eq_right (Finset.mem_filter.mp huv).2, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    rw [coeff_invOneAddX, coeff_invOneSubPow hd, ite_eq_left (Finset.mem_filter.mp huv).2, mul_one]
  rw [hfilt]
  have hbij : (∑ uv ∈ S, (-1 : ℤ) ^ uv.1) =
      ∑ m ∈ Finset.range (N / d + 1), (-1 : ℤ) ^ N * (-1 : ℤ) ^ m := by
    refine (Finset.sum_bij (fun m _ ↦ (N - m * d, m * d))
      (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ ?_) (fun uv huv ↦ ?_) (fun m hm ↦ ?_)).symm
    · have hm_le : m ≤ N / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmd : m * d ≤ N := (Nat.mul_le_mul_right d hm_le).trans (Nat.div_mul_le_self N d)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmd), ⟨m, mul_comm m d⟩⟩
    · exact Nat.eq_of_mul_eq_mul_right hd (Prod.mk.inj h).2
    · obtain ⟨hanti, ⟨m, hm_eq⟩⟩ := Finset.mem_filter.mp huv
      rw [Finset.mem_antidiagonal] at hanti
      have hmd_eq : uv.2 = m * d := by rw [hm_eq, mul_comm]
      have hmd_le : m * d ≤ N := by omega
      have hm_le : m ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr hmd_le
      refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
      ext <;> omega
    · have hm_le : m ≤ N / d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmd : m * d ≤ N := (Nat.mul_le_mul_right d hm_le).trans (Nat.div_mul_le_self N d)
      have hpow_d : (-1 : ℤ) ^ (m * d) = (-1 : ℤ) ^ m := by
        rw [mul_comm, pow_mul, hd_odd.neg_one_pow]
      have hN_split : (-1 : ℤ) ^ N = (-1 : ℤ) ^ (N - m * d) * (-1 : ℤ) ^ m := by
        conv_lhs => rw [← Nat.sub_add_cancel hmd, pow_add, hpow_d]
      rw [hN_split, mul_assoc, ← mul_pow, show (-1 : ℤ) * -1 = 1 by ring, one_pow, mul_one]
  rw [hbij, ← Finset.mul_sum, sum_range_succ_neg_one_pow]
  split_ifs <;> simp

/-- Direct `HasSum`-uniqueness form of Lemma 1: any sequence
$a : \mathbb{N} \to \mathbb{C}$ satisfying
$\sum_{N \ge 0} a(N)\, q^N = \frac{1}{(1 + q)(1 - q^{2n + 3})}$ on $\lVert q \rVert < 1$
satisfies $a(N) = (-1)^N$ if $\lfloor N / (2n + 3) \rfloor$ is even and $0$ otherwise. -/
theorem coeff_eq_of_hasSum_altGeomSeries (n : ℕ) {a : ℕ → ℂ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun N : ℕ ↦ a N * q ^ N) (1 / ((1 + q) * (1 - q ^ (2 * n + 3)))))
    (N : ℕ) :
    a N = if Even ⌊(N : ℚ) / (2 * n + 3 : ℚ)⌋ then (-1 : ℂ) ^ N else 0 := by
  have heq : a = fun M : ℕ ↦ ((PowerSeries.coeff M (altGeomSeries n) : ℤ) : ℂ) :=
    eq_of_hasSum_pow_eq_on_unitBall ha (hasSum_coeff_altGeomSeries n)
  rw [congrFun heq N, coeff_altGeomSeries n N]
  split_ifs <;> simp

/-! ### Shifted alternating-geometric series: general formula, `A ≤ 2n + 3`, and counterexample -/

private lemma summable_norm_coeff_X_pow_oddPos (A : ℕ) (q : ℂ) :
    Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ A) : ℤ) : ℂ) * q ^ N‖ := by
  refine summable_of_ne_finset_zero (s := {A}) fun N hN ↦ ?_
  rw [Finset.mem_singleton] at hN
  rw [PowerSeries.coeff_X_pow, ite_eq_right hN, Int.cast_zero, zero_mul, norm_zero]

private lemma hasSum_coeff_X_pow_oddPos (A : ℕ) (q : ℂ) :
    HasSum (fun N : ℕ ↦
        ((PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ A) : ℤ) : ℂ) * q ^ N)
      (q ^ A) := by
  refine (hasSum_ite_eq A (q ^ A)).congr_fun fun N ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  split_ifs with h
  · subst h; simp
  · simp

/-- Absolute summability of $\sum_{N \ge 0} ([X^N]\, \mathrm{shiftedAltGeomSeries}(n, A))\, q^N$
on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$. -/
theorem summable_norm_coeff_shiftedAltGeomSeries (n A : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun N : ℕ ↦
      ‖((PowerSeries.coeff N (shiftedAltGeomSeries n A) : ℤ) : ℂ) * q ^ N‖ := by
  rw [shiftedAltGeomSeries_def]
  exact summable_norm_coeff_mul (summable_norm_coeff_X_pow_oddPos A q)
    (summable_norm_coeff_altGeomSeries n hq)

/-- Analytic generating-function evaluation for `shiftedAltGeomSeries n A` on $\lVert q \rVert < 1$:
$\sum_{N \ge 0} ([X^N]\, \mathrm{shiftedAltGeomSeries}(n, A))\, q^N =
\frac{q^A}{(1 + q)(1 - q^{2n + 3})}$. -/
theorem hasSum_coeff_shiftedAltGeomSeries (n A : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun N : ℕ ↦ ((PowerSeries.coeff N (shiftedAltGeomSeries n A) : ℤ) : ℂ) * q ^ N)
      (q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3)))) := by
  rw [shiftedAltGeomSeries_def, div_eq_mul_one_div]
  exact hasSum_coeff_mul (hasSum_coeff_X_pow_oddPos A q)
    (hasSum_coeff_altGeomSeries n hq)
    (summable_norm_coeff_X_pow_oddPos A q)
    (summable_norm_coeff_altGeomSeries n hq)

/-- `tsum` form of `hasSum_coeff_shiftedAltGeomSeries` on $\lVert q \rVert < 1$. -/
theorem tsum_coeff_shiftedAltGeomSeries (n A : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' N : ℕ, ((PowerSeries.coeff N (shiftedAltGeomSeries n A) : ℤ) : ℂ) * q ^ N) =
      q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3))) :=
  (hasSum_coeff_shiftedAltGeomSeries n A hq).tsum_eq

/-- Sharp coefficient formula for $\mathrm{shiftedAltGeomSeries}(n, A) =
\frac{X^A}{(1 + X)(1 - X^{2n + 3})}$ valid for all $n, A, N \in \mathbb{N}$:
$[X^N]\, \mathrm{shiftedAltGeomSeries}(n, A) = (-1)^{N - A}$ when $A \le N$ and
$\lfloor (N - A) / (2n + 3) \rfloor$ is even, and $0$ otherwise. -/
theorem coeff_shiftedAltGeomSeries (n A N : ℕ) :
    PowerSeries.coeff N (shiftedAltGeomSeries n A) =
      if A ≤ N ∧ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℤ) ^ (N - A)
      else 0 := by
  rw [shiftedAltGeomSeries_def, PowerSeries.coeff_X_pow_mul']
  by_cases hAN : A ≤ N
  · rw [ite_eq_left hAN, coeff_altGeomSeries n (N - A), ← Nat.cast_sub hAN]
    by_cases hev : Even ⌊((N - A : ℕ) : ℚ) / (2 * n + 3 : ℚ)⌋
    · rw [ite_eq_left hev, ite_eq_left ⟨hAN, hev⟩]
    · rw [ite_eq_right hev, ite_eq_right (fun h ↦ hev h.2)]
  · rw [ite_eq_right hAN, ite_eq_right (fun h ↦ hAN h.1)]

/-- Rational-cast form of `coeff_shiftedAltGeomSeries` with integer exponent
$(-1)^{N - A} \in \mathbb{Q}$ valid for all $n, A, N \in \mathbb{N}$. -/
theorem ratCast_coeff_shiftedAltGeomSeries (n A N : ℕ) :
    ((PowerSeries.coeff N (shiftedAltGeomSeries n A) : ℤ) : ℚ) =
      if A ≤ N ∧ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℚ) ^ ((N : ℤ) - (A : ℤ))
      else 0 := by
  rw [coeff_shiftedAltGeomSeries]
  by_cases h : A ≤ N ∧ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋
  · rw [ite_eq_left h, ite_eq_left h, Int.cast_pow, Int.cast_neg, Int.cast_one,
      show (N : ℤ) - (A : ℤ) = ((N - A : ℕ) : ℤ) by omega, zpow_natCast]
  · rw [ite_eq_right h, ite_eq_right h, Int.cast_zero]

private lemma floor_sub_div_eq_neg_one_of_lt {n A N : ℕ} (hA : A ≤ 2 * n + 3) (hNA : N < A) :
    ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ = -1 := by
  have hd : (0 : ℚ) < (2 * n + 3 : ℚ) := by positivity
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩
  · have hA_q : (A : ℚ) ≤ (2 * n + 3 : ℚ) := by exact_mod_cast hA
    have hN_q : (0 : ℚ) ≤ (N : ℚ) := Nat.cast_nonneg N
    push_cast
    linarith
  · have hNA_q : (N : ℚ) < (A : ℚ) := Nat.cast_lt.mpr hNA
    push_cast
    linarith

/-- When $A \le 2n + 3$, the condition $A \le N$ is redundant in `coeff_shiftedAltGeomSeries`
because $N < A \le 2n + 3$ forces $\lfloor (N - A) / (2n + 3) \rfloor = -1$, which is odd. -/
theorem coeff_shiftedAltGeomSeries_of_le {n A : ℕ} (hA : A ≤ 2 * n + 3) (N : ℕ) :
    PowerSeries.coeff N (shiftedAltGeomSeries n A) =
      if Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℤ) ^ ((N : ℤ) - (A : ℤ)).natAbs
      else 0 := by
  rw [coeff_shiftedAltGeomSeries]
  by_cases hAN : A ≤ N
  · have hnat : ((N : ℤ) - (A : ℤ)).natAbs = N - A := by omega
    rw [hnat]
    by_cases hev : Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋
    · rw [ite_eq_left ⟨hAN, hev⟩, ite_eq_left hev]
    · rw [ite_eq_right (fun h ↦ hev h.2), ite_eq_right hev]
  · have hfloor := floor_sub_div_eq_neg_one_of_lt hA (Nat.lt_of_not_ge hAN)
    have hnot : ¬ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ := by
      rw [hfloor]; decide
    rw [ite_eq_right (fun h ↦ hAN h.1), ite_eq_right hnot]

/-- Rational-cast form of `coeff_shiftedAltGeomSeries_of_le` for $A \le 2n + 3$, matching the
unamended expression $(-1)^{N - A}$ for all $N \in \mathbb{N}$. -/
theorem ratCast_coeff_shiftedAltGeomSeries_of_le {n A : ℕ} (hA : A ≤ 2 * n + 3)
    (N : ℕ) :
    ((PowerSeries.coeff N (shiftedAltGeomSeries n A) : ℤ) : ℚ) =
      if Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℚ) ^ ((N : ℤ) - (A : ℤ))
      else 0 := by
  rw [ratCast_coeff_shiftedAltGeomSeries]
  by_cases hAN : A ≤ N
  · by_cases hev : Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋
    · rw [ite_eq_left ⟨hAN, hev⟩, ite_eq_left hev]
    · rw [ite_eq_right (fun h ↦ hev h.2), ite_eq_right hev]
  · have hfloor := floor_sub_div_eq_neg_one_of_lt hA (Nat.lt_of_not_ge hAN)
    have hnot : ¬ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ := by
      rw [hfloor]; decide
    rw [ite_eq_right (fun h ↦ hAN h.1), ite_eq_right hnot]

/-- Concrete witness at $(n, A, N) = (0, 5, 0)$ (with $A = 5 > 0$) showing that when
$A > 2n + 3$, $[X^0]\, \mathrm{shiftedAltGeomSeries}(0, 5) = 0$ whereas the unamended floor-parity
expression evaluates to $-1$ since $\lfloor (0 - 5) / 3 \rfloor = -2$ is even. -/
theorem counterexample_unamended_shiftedAltGeom_zero_five_zero :
    0 < (5 : ℕ) ∧
      ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℚ) = 0 ∧
      (if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
        (-1 : ℚ) ^ ((0 : ℤ) - (5 : ℤ))
      else 0) = -1 ∧
      ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℚ) ≠
        if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
          (-1 : ℚ) ^ ((0 : ℤ) - (5 : ℤ))
        else 0 := by
  have hc : ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℚ) = 0 := by
    rw [ratCast_coeff_shiftedAltGeomSeries, ite_eq_right (fun h ↦ absurd h.1 (by decide))]
  have hfl : ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ = -2 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hrhs : (if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
      (-1 : ℚ) ^ ((0 : ℤ) - (5 : ℤ)) else 0) = -1 := by
    rw [hfl, ite_eq_left (by decide : Even (-2 : ℤ))]
    norm_num
  exact ⟨by decide, hc, hrhs, by rw [hc, hrhs]; norm_num⟩

/-- Direct disproof of the unamended universal statement of Section 5, Corollary 5: under all
standing and local hypotheses ($n \in \mathbb{N}$, $A > 0$,
$\lVert q \rVert < 1$, and analytic expansion $\frac{q^A}{(1 + q)(1 - q^{2n + 3})} =
\sum_{N \ge 0} a(N)\, q^N$), the unamended floor-parity formula fails at $(n, A, N) = (0, 5, 0)$. -/
theorem not_unamended_cor1_C23 :
    ¬ (∀ (n A : ℕ), 0 < A →
        ∀ (a : ℕ → ℚ),
          (∀ q : ℂ, ‖q‖ < 1 →
            HasSum (fun N : ℕ ↦ (a N : ℂ) * q ^ N)
              (q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3))))) →
          ∀ N : ℕ, a N =
            if Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
              (-1 : ℚ) ^ ((N : ℤ) - (A : ℤ))
            else 0) := by
  intro h
  have h0 := h 0 5 (by decide)
    (fun N ↦ ((PowerSeries.coeff N (shiftedAltGeomSeries 0 5) : ℤ) : ℚ))
    (fun q hq ↦ by
      simpa only [Rat.cast_intCast] using hasSum_coeff_shiftedAltGeomSeries 0 5 hq) 0
  have h0' : ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℚ) =
      if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
        (-1 : ℚ) ^ ((0 : ℤ) - (5 : ℤ))
      else 0 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using h0
  exact counterexample_unamended_shiftedAltGeom_zero_five_zero.2.2.2 h0'

/-- Direct `HasSum`-uniqueness form of the sharp shifted coefficient formula for Corollary 5:
any sequence $a : \mathbb{N} \to \mathbb{C}$ satisfying
$\sum_{N \ge 0} a(N)\, q^N = \frac{q^A}{(1 + q)(1 - q^{2n + 3})}$ on $\lVert q \rVert < 1$
satisfies $a(N) = (-1)^{N - A}$ when $A \le N$ and $\lfloor (N - A) / (2n + 3) \rfloor$ is
even, and $0$ otherwise. -/
theorem coeff_eq_of_hasSum_shiftedAltGeomSeries (n A : ℕ) {a : ℕ → ℂ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun N : ℕ ↦ a N * q ^ N) (q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3)))))
    (N : ℕ) :
    a N =
      if A ≤ N ∧ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℂ) ^ (N - A)
      else 0 := by
  have heq : a = fun M : ℕ ↦ ((PowerSeries.coeff M (shiftedAltGeomSeries n A) : ℤ) : ℂ) :=
    eq_of_hasSum_pow_eq_on_unitBall ha (hasSum_coeff_shiftedAltGeomSeries n A)
  rw [congrFun heq N, coeff_shiftedAltGeomSeries n A N]
  split_ifs <;> simp

/-- Direct `HasSum`-uniqueness form of Corollary 5 when $A \le 2n + 3$:
any sequence $a : \mathbb{N} \to \mathbb{C}$ satisfying
$\sum_{N \ge 0} a(N)\, q^N = \frac{q^A}{(1 + q)(1 - q^{2n + 3})}$ on $\lVert q \rVert < 1$
satisfies $a(N) = (-1)^{N - A}$ if $\lfloor (N - A) / (2n + 3) \rfloor$ is even and $0$
otherwise. -/
theorem coeff_eq_of_hasSum_shiftedAltGeomSeries_of_le {n A : ℕ} (hA : A ≤ 2 * n + 3)
    {a : ℕ → ℂ}
    (ha : ∀ {q : ℂ}, ‖q‖ < 1 →
      HasSum (fun N : ℕ ↦ a N * q ^ N) (q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3)))))
    (N : ℕ) :
    a N =
      if Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
        (-1 : ℂ) ^ ((N : ℤ) - (A : ℤ))
      else 0 := by
  rw [coeff_eq_of_hasSum_shiftedAltGeomSeries n A ha N]
  by_cases hAN : A ≤ N
  · have hexp : (N : ℤ) - (A : ℤ) = ((N - A : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    by_cases hev : Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋
    · rw [ite_eq_left ⟨hAN, hev⟩, ite_eq_left hev]
    · rw [ite_eq_right (fun h ↦ hev h.2), ite_eq_right hev]
  · have hfloor := floor_sub_div_eq_neg_one_of_lt hA (Nat.lt_of_not_ge hAN)
    have hnot : ¬ Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ := by
      rw [hfloor]; decide
    rw [ite_eq_right (fun h ↦ hAN h.1), ite_eq_right hnot]

/-- Complex-sequence disproof of the unamended universal statement of Section 5, Corollary 5:
under all standing and local hypotheses ($n \in \mathbb{N}$, $A > 0$,
$\lVert q \rVert < 1$, and analytic expansion $\frac{q^A}{(1 + q)(1 - q^{2n + 3})} =
\sum_{N \ge 0} a(N)\, q^N$ with $a : \mathbb{N} \to \mathbb{C}$), the unamended floor-parity
formula fails at $(n, A, N) = (0, 5, 0)$. -/
theorem not_unamended_cor1_C23_complex :
    ¬ (∀ (n A : ℕ), 0 < A →
        ∀ (a : ℕ → ℂ),
          (∀ q : ℂ, ‖q‖ < 1 →
            HasSum (fun N : ℕ ↦ a N * q ^ N)
              (q ^ A / ((1 + q) * (1 - q ^ (2 * n + 3))))) →
          ∀ N : ℕ, a N =
            if Even ⌊((N : ℚ) - (A : ℚ)) / (2 * n + 3 : ℚ)⌋ then
              (-1 : ℂ) ^ ((N : ℤ) - (A : ℤ))
            else 0) := by
  intro h
  have h0 := h 0 5 (by decide)
    (fun N ↦ ((PowerSeries.coeff N (shiftedAltGeomSeries 0 5) : ℤ) : ℂ))
    (fun q hq ↦ hasSum_coeff_shiftedAltGeomSeries 0 5 hq) 0
  have hc : ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℂ) = 0 := by
    rw [coeff_shiftedAltGeomSeries, ite_eq_right (fun hle ↦ absurd hle.1 (by decide)),
      Int.cast_zero]
  have hfl : ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ = -2 := by
    rw [Int.floor_eq_iff]
    norm_num
  have hrhs : (if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
      (-1 : ℂ) ^ ((0 : ℤ) - (5 : ℤ)) else 0) = -1 := by
    rw [hfl, ite_eq_left (by decide : Even (-2 : ℤ))]
    norm_num
  have h0' : ((PowerSeries.coeff 0 (shiftedAltGeomSeries 0 5) : ℤ) : ℂ) =
      if Even ⌊((0 : ℚ) - (5 : ℚ)) / (2 * (0 : ℕ) + 3 : ℚ)⌋ then
        (-1 : ℂ) ^ ((0 : ℤ) - (5 : ℤ))
      else 0 := by
    simpa only [Nat.cast_zero, Nat.cast_ofNat] using h0
  rw [hc, hrhs] at h0'
  norm_num at h0'

/-! ### Partial-fraction decomposition and positivity for `(k, m) = (2, 3)` -/

/-- Complex-analytic partial-fraction identity on $\{q \in \mathbb{C} \mid \lVert q \rVert < 1\}$
for the $n$-th core factor of $\sum_{m \ge 0} C'(2, 3, m)\, q^m$. -/
theorem c23Summand_eq_partialFractions (n : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    q ^ 3 * (1 - q ^ (2 * n + 2)) * (1 - q ^ (2 * n + 4)) /
        ((1 - q) * (1 - q ^ (2 * n + 3)) * (1 - q ^ (2 * n + 5))) =
      q / (1 - q) - q ^ 2 / ((1 + q) * (1 - q ^ (2 * n + 3))) -
        q / (1 - q ^ (2 * n + 5)) - q ^ 3 / ((1 + q) * (1 - q ^ (2 * n + 5))) := by
  have h1q : 1 - q ≠ 0 := fun h ↦ by
    have hq1 : q = 1 := (sub_eq_zero.mp h).symm
    rw [hq1, norm_one] at hq
    exact lt_irrefl 1 hq
  have h1add : 1 + q ≠ 0 := fun h ↦ by
    have hq1 : q = -1 := eq_neg_of_add_eq_zero_right h
    rw [hq1, norm_neg, norm_one] at hq
    exact lt_irrefl 1 hq
  have h2n3 : 1 - q ^ (2 * n + 3) ≠ 0 := fun h ↦ by
    have hlt : ‖q ^ (2 * n + 3)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have h2n5 : 1 - q ^ (2 * n + 5) ≠ 0 := fun h ↦ by
    have hlt : ‖q ^ (2 * n + 5)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
    rw [(sub_eq_zero.mp h).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  field_simp [h1q, h1add, h2n3, h2n5]
  rw [pow_add q (2 * n) 2, pow_add q (2 * n) 3, pow_add q (2 * n) 4, pow_add q (2 * n) 5]
  ring

/-- The formal $n$-th core series
$\frac{X^3 (1 - X^{2n + 2})(1 - X^{2n + 4})}{(1 - X)(1 - X^{2n + 3})(1 - X^{2n + 5})}$ appearing
in the Heine-transformed expansion of `seriesC 2 3`. -/
noncomputable def c23CoreSeries (n : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ 3 *
    ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
      (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5)))

/-- Definitional unfolding of `c23CoreSeries`. -/
theorem c23CoreSeries_def (n : ℕ) :
    c23CoreSeries n =
      (PowerSeries.X : PowerSeries ℤ) ^ 3 *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 2)) *
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 4)) *
          (invOneSubPow 1 * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5))) :=
  rfl

/-- Formal partial-fraction decomposition of `c23CoreSeries n` in `PowerSeries ℤ`. -/
theorem c23CoreSeries_eq_partialFractions (n : ℕ) :
    c23CoreSeries n =
      (PowerSeries.X : PowerSeries ℤ) * invOneSubPow 1 -
        shiftedAltGeomSeries n 2 -
        (PowerSeries.X : PowerSeries ℤ) * invOneSubPow (2 * n + 5) -
        shiftedAltGeomSeries (n + 1) 3 := by
  set X : PowerSeries ℤ := PowerSeries.X
  set D : PowerSeries ℤ :=
    (1 - X) * (1 + X) * (1 - X ^ (2 * n + 3)) * (1 - X ^ (2 * n + 5))
  set I : PowerSeries ℤ :=
    invOneSubPow 1 * invOneAddX * invOneSubPow (2 * n + 3) * invOneSubPow (2 * n + 5)
  have h1 : invOneSubPow 1 * (1 - X) = 1 := by
    simpa only [pow_one] using invOneSubPow_mul_one_sub_X_pow one_pos
  have h1' : (1 - X) * invOneSubPow 1 = 1 := by rw [mul_comm, h1]
  have hadd : invOneAddX * (1 + X) = 1 := invOneAddX_mul_one_add_X
  have hadd' : (1 + X) * invOneAddX = 1 := one_add_X_mul_invOneAddX
  have h3 : invOneSubPow (2 * n + 3) * (1 - X ^ (2 * n + 3)) = 1 :=
    invOneSubPow_mul_one_sub_X_pow (by omega)
  have h3' : (1 - X ^ (2 * n + 3)) * invOneSubPow (2 * n + 3) = 1 := by rw [mul_comm, h3]
  have h5 : invOneSubPow (2 * n + 5) * (1 - X ^ (2 * n + 5)) = 1 :=
    invOneSubPow_mul_one_sub_X_pow (by omega)
  have h5' : (1 - X ^ (2 * n + 5)) * invOneSubPow (2 * n + 5) = 1 := by rw [mul_comm, h5]
  have hDI : D * I = 1 := by
    calc D * I
        = ((1 - X) * invOneSubPow 1) * ((1 + X) * invOneAddX) *
            ((1 - X ^ (2 * n + 3)) * invOneSubPow (2 * n + 3)) *
            ((1 - X ^ (2 * n + 5)) * invOneSubPow (2 * n + 5)) := by dsimp only [D, I]; ring
      _ = 1 := by rw [h1', hadd', h3', h5']; ring
  suffices hmul : c23CoreSeries n * D =
      (X * invOneSubPow 1 - shiftedAltGeomSeries n 2 -
        X * invOneSubPow (2 * n + 5) - shiftedAltGeomSeries (n + 1) 3) * D by
    calc c23CoreSeries n
        = c23CoreSeries n * (D * I) := by rw [hDI, mul_one]
      _ = (c23CoreSeries n * D) * I := by rw [← mul_assoc _ D I]
      _ = ((X * invOneSubPow 1 - shiftedAltGeomSeries n 2 -
            X * invOneSubPow (2 * n + 5) - shiftedAltGeomSeries (n + 1) 3) * D) * I := by
            rw [hmul]
      _ = (X * invOneSubPow 1 - shiftedAltGeomSeries n 2 -
            X * invOneSubPow (2 * n + 5) - shiftedAltGeomSeries (n + 1) 3) * (D * I) := by
            rw [mul_assoc _ D I]
      _ = X * invOneSubPow 1 - shiftedAltGeomSeries n 2 -
            X * invOneSubPow (2 * n + 5) - shiftedAltGeomSeries (n + 1) 3 := by rw [hDI, mul_one]
  have hlhs : c23CoreSeries n * D =
      X ^ 3 * (1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 4)) * (1 + X) := by
    calc c23CoreSeries n * D
        = X ^ 3 * (1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 4)) * (1 + X) *
            (invOneSubPow 1 * (1 - X)) *
            (invOneSubPow (2 * n + 3) * (1 - X ^ (2 * n + 3))) *
            (invOneSubPow (2 * n + 5) * (1 - X ^ (2 * n + 5))) := by
              rw [c23CoreSeries_def]; dsimp only [X, D]; ring
      _ = X ^ 3 * (1 - X ^ (2 * n + 2)) * (1 - X ^ (2 * n + 4)) * (1 + X) := by
            rw [h1, h3, h5]; ring
  have hr1 : X * invOneSubPow 1 * D =
      X * (1 + X) * (1 - X ^ (2 * n + 3)) * (1 - X ^ (2 * n + 5)) := by
    calc X * invOneSubPow 1 * D
        = X * (1 + X) * (1 - X ^ (2 * n + 3)) * (1 - X ^ (2 * n + 5)) *
            (invOneSubPow 1 * (1 - X)) := by dsimp only [D]; ring
      _ = X * (1 + X) * (1 - X ^ (2 * n + 3)) * (1 - X ^ (2 * n + 5)) := by rw [h1, mul_one]
  have hr2 : shiftedAltGeomSeries n 2 * D =
      X ^ 2 * (1 - X) * (1 - X ^ (2 * n + 5)) := by
    calc shiftedAltGeomSeries n 2 * D
        = X ^ 2 * (1 - X) * (1 - X ^ (2 * n + 5)) *
            (invOneAddX * (1 + X)) *
            (invOneSubPow (2 * n + 3) * (1 - X ^ (2 * n + 3))) := by
              rw [shiftedAltGeomSeries_def, altGeomSeries_def]; dsimp only [X, D]; ring
      _ = X ^ 2 * (1 - X) * (1 - X ^ (2 * n + 5)) := by rw [hadd, h3]; ring
  have hr3 : X * invOneSubPow (2 * n + 5) * D =
      X * (1 - X) * (1 + X) * (1 - X ^ (2 * n + 3)) := by
    calc X * invOneSubPow (2 * n + 5) * D
        = X * (1 - X) * (1 + X) * (1 - X ^ (2 * n + 3)) *
            (invOneSubPow (2 * n + 5) * (1 - X ^ (2 * n + 5))) := by dsimp only [D]; ring
      _ = X * (1 - X) * (1 + X) * (1 - X ^ (2 * n + 3)) := by rw [h5, mul_one]
  have hr4 : shiftedAltGeomSeries (n + 1) 3 * D =
      X ^ 3 * (1 - X) * (1 - X ^ (2 * n + 3)) := by
    calc shiftedAltGeomSeries (n + 1) 3 * D
        = X ^ 3 * (1 - X) * (1 - X ^ (2 * n + 3)) *
            (invOneAddX * (1 + X)) *
            (invOneSubPow (2 * n + 5) * (1 - X ^ (2 * n + 5))) := by
              rw [shiftedAltGeomSeries_def, altGeomSeries_def,
                show 2 * (n + 1) + 3 = 2 * n + 5 by omega]
              dsimp only [X, D]; ring
      _ = X ^ 3 * (1 - X) * (1 - X ^ (2 * n + 3)) := by rw [hadd, h5]; ring
  rw [hlhs, sub_mul, sub_mul, sub_mul, hr1, hr2, hr3, hr4,
    pow_add X (2 * n) 2, pow_add X (2 * n) 3, pow_add X (2 * n) 4, pow_add X (2 * n) 5]
  ring

private lemma neg_one_pow_natAbs_sub_two (N : ℕ) :
    (-1 : ℤ) ^ ((N : ℤ) - 2).natAbs = (-1 : ℤ) ^ N := by
  match N with
  | 0 => decide
  | 1 => decide
  | k + 2 =>
    have hnat : (((k + 2 : ℕ) : ℤ) - 2).natAbs = k := by omega
    rw [hnat, pow_add]
    ring

private lemma neg_one_pow_natAbs_sub_three (N : ℕ) :
    (-1 : ℤ) ^ ((N : ℤ) - 3).natAbs = -((-1 : ℤ) ^ N) := by
  match N with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | k + 3 =>
    have hnat : (((k + 3 : ℕ) : ℤ) - 3).natAbs = k := by omega
    rw [hnat, pow_add]
    ring

private lemma floor_mul_add_one_sub_three_div (n k : ℕ) :
    ⌊((((2 * n + 5) * k + 1 : ℕ) : ℚ) - 3) / (2 * n + 5 : ℚ)⌋ = (k : ℤ) - 1 := by
  have hd : (0 : ℚ) < (2 * n + 5 : ℚ) := by positivity
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩
  · have hn : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    push_cast
    linarith
  · push_cast
    linarith

/-- Every coefficient of `c23CoreSeries n` is nonnegative. -/
theorem coeff_c23CoreSeries_nonneg (n N : ℕ) :
    0 ≤ PowerSeries.coeff N (c23CoreSeries n) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [c23CoreSeries_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  · rw [c23CoreSeries_eq_partialFractions, map_sub, map_sub, map_sub]
    have h1N : 1 ≤ N := hN
    have hc0 : PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries ℤ) * invOneSubPow 1) = 1 := by
      rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul',
        ite_eq_left h1N, coeff_invOneSubPow one_pos, ite_eq_left (one_dvd _)]
    have hc3 : PowerSeries.coeff N
        ((PowerSeries.X : PowerSeries ℤ) * invOneSubPow (2 * n + 5)) =
        if (2 * n + 5) ∣ (N - 1) then 1 else 0 := by
      rw [← pow_one (PowerSeries.X : PowerSeries ℤ), PowerSeries.coeff_X_pow_mul',
        ite_eq_left h1N, coeff_invOneSubPow (by omega)]
    have hc1 : PowerSeries.coeff N (shiftedAltGeomSeries n 2) =
        if Even ⌊((N : ℚ) - 2) / (2 * n + 3 : ℚ)⌋ then (-1 : ℤ) ^ N else 0 := by
      simpa only [Nat.cast_ofNat, neg_one_pow_natAbs_sub_two] using
        coeff_shiftedAltGeomSeries_of_le (n := n) (A := 2) (by omega) N
    have hc2 : PowerSeries.coeff N (shiftedAltGeomSeries (n + 1) 3) =
        if Even ⌊((N : ℚ) - 3) / (2 * n + 5 : ℚ)⌋ then -((-1 : ℤ) ^ N) else 0 := by
      have h := coeff_shiftedAltGeomSeries_of_le (n := n + 1) (A := 3) (by omega) N
      have hden : (2 * ((n + 1 : ℕ) : ℚ) + 3) = (2 * (n : ℚ) + 5) := by push_cast; ring
      simpa only [Nat.cast_ofNat, hden, neg_one_pow_natAbs_sub_three] using h
    rw [hc0, hc1, hc3, hc2]
    set P₁ : Prop := Even ⌊((N : ℚ) - 2) / (2 * n + 3 : ℚ)⌋
    set P₂ : Prop := Even ⌊((N : ℚ) - 3) / (2 * n + 5 : ℚ)⌋
    by_cases hdvd : (2 * n + 5) ∣ (N - 1)
    · rw [ite_eq_left hdvd]
      rcases hdvd with ⟨k, hk⟩
      have hN_eq : N = (2 * n + 5) * k + 1 := by omega
      have hfl : ⌊((N : ℚ) - 3) / (2 * n + 5 : ℚ)⌋ = (k : ℤ) - 1 := by
        rw [hN_eq]; exact floor_mul_add_one_sub_three_div n k
      rcases Nat.even_or_odd N with hevN | hodN
      · have hod_k : Odd k := by
          rcases Nat.even_or_odd k with hk_even | hk_odd
          · have hod_N : Odd N := hN_eq ▸ (hk_even.mul_left (2 * n + 5)).add_one
            exact absurd hevN (Nat.not_even_iff_odd.mpr hod_N)
          · exact hk_odd
        have hP₂ : P₂ := by
          dsimp only [P₂]
          rw [hfl]
          rcases hod_k with ⟨j, rfl⟩
          exact ⟨j, by omega⟩
        rw [ite_eq_left hP₂, hevN.neg_one_pow]
        by_cases hP₁ : P₁
        · rw [ite_eq_left hP₁]; omega
        · rw [ite_eq_right hP₁]; omega
      · have hev_k : Even k := by
          rcases Nat.even_or_odd k with hk_even | hk_odd
          · exact hk_even
          · have hod_2n5 : Odd (2 * n + 5) := ⟨n + 2, by ring⟩
            have hev_N : Even N := hN_eq ▸ (hod_2n5.mul hk_odd).add_one
            exact absurd hev_N (Nat.not_even_iff_odd.mpr hodN)
        have hnP₂ : ¬ P₂ := by
          dsimp only [P₂]
          rw [hfl]
          rcases hev_k with ⟨j, rfl⟩
          rintro ⟨m, hm⟩
          omega
        rw [ite_eq_right hnP₂, hodN.neg_one_pow]
        by_cases hP₁ : P₁
        · rw [ite_eq_left hP₁]; omega
        · rw [ite_eq_right hP₁]; omega
    · rw [ite_eq_right hdvd]
      rcases Nat.even_or_odd N with hevN | hodN
      · rw [hevN.neg_one_pow]; split_ifs <;> omega
      · rw [hodN.neg_one_pow]; split_ifs <;> omega

/-- Positivity of the generating series $\sum_{n \ge 0} C'(2, 3, n)\, q^n$:
$C'(2, 3, N) \ge 0$ for every $N \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_two_three : IsPositiveSeries (coeffC 2 3) := by
  rw [isPositiveSeries_iff]
  intro N
  have hser : HasSum
      (fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ n * c23CoreSeries n)
      (seriesC 2 3) :=
    seriesC_two_three.1.congr_fun fun n ↦ by
      rw [c23CoreSeries_def, pow_add (PowerSeries.X : PowerSeries ℤ) n 3]; ring
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hser N
  rw [coeffC_def, ← hcoeff.tsum_eq]
  have hvan : ∀ n : ℕ, n ∉ Finset.range (N + 1) →
      PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ n * c23CoreSeries n) = 0 :=
    fun n hn ↦ by
      have hge : N + 1 ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [tsum_eq_sum hvan]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact coeff_c23CoreSeries_nonneg n (N - n)
  · exact le_rfl

/-- For every nonnegative integer $n$, the parity counts of $\mathcal{C}(2, 3, n)$ satisfy
$C_1(2, 3, n) \le C_0(2, 3, n)$. -/
theorem countC1_two_three_le_countC0 (n : ℕ) : countC1 2 3 n ≤ countC0 2 3 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 Nat.two_pos (by decide)).mp
    isPositiveSeries_coeffC_two_three n

/-! ### Mod-3 rational decomposition and positivity for `(k, m) = (4, 1)` -/

/-- The formal $n$-th core series
$\frac{(1 - X^{2n + 3})(1 - X^{2n + 5})}{(1 - X)(1 - X^3)(1 - X^5)}$ appearing in the
Heine-transformed expansion of `seriesC 4 1`. -/
noncomputable def c41CoreSeries (n : ℕ) : PowerSeries ℤ :=
  (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) *
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 5)) *
    (invOneSubPow 1 * invOneSubPow 3 * invOneSubPow 5)

/-- Definitional unfolding of `c41CoreSeries`. -/
theorem c41CoreSeries_def (n : ℕ) :
    c41CoreSeries n =
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 5)) *
        (invOneSubPow 1 * invOneSubPow 3 * invOneSubPow 5) :=
  rfl

private def HasNonnegCoeffs (F : PowerSeries ℤ) : Prop :=
  ∀ N : ℕ, 0 ≤ PowerSeries.coeff N F

private lemma hasNonnegCoeffs_add {F G : PowerSeries ℤ}
    (hF : HasNonnegCoeffs F) (hG : HasNonnegCoeffs G) : HasNonnegCoeffs (F + G) := fun N ↦ by
  rw [map_add]
  exact add_nonneg (hF N) (hG N)

private lemma hasNonnegCoeffs_mul {F G : PowerSeries ℤ}
    (hF : HasNonnegCoeffs F) (hG : HasNonnegCoeffs G) : HasNonnegCoeffs (F * G) := fun N ↦ by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (hF uv.1) (hG uv.2)

private lemma hasNonnegCoeffs_X_pow (m : ℕ) :
    HasNonnegCoeffs ((PowerSeries.X : PowerSeries ℤ) ^ m) := fun N ↦ by
  rw [PowerSeries.coeff_X_pow]
  split_ifs <;> omega

private lemma hasNonnegCoeffs_geomBlock (m : ℕ) : HasNonnegCoeffs (geomBlock m) := fun N ↦ by
  rw [coeff_geomBlock]
  split_ifs <;> omega

private lemma hasNonnegCoeffs_invOneSubPow {d : ℕ} (hd : 0 < d) :
    HasNonnegCoeffs (invOneSubPow d) := fun N ↦ by
  rw [coeff_invOneSubPow hd]
  split_ifs <;> omega

private lemma one_sub_X_pow_mul_invOneSubPow_one (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) * invOneSubPow 1 = geomBlock m := by
  calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ m) * invOneSubPow 1
      = ((1 - (PowerSeries.X : PowerSeries ℤ)) * geomBlock m) * invOneSubPow 1 := by
          rw [one_sub_X_mul_geomBlock]
    _ = geomBlock m * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 1) * invOneSubPow 1) := by
          rw [pow_one]; ring
    _ = geomBlock m := by rw [one_sub_X_pow_mul_invOneSubPow one_pos, mul_one]

private noncomputable def stepThreeBlock (m : ℕ) : PowerSeries ℤ :=
  ∑ j ∈ Finset.range m, (PowerSeries.X : PowerSeries ℤ) ^ (3 * j)

private lemma one_sub_X_cube_mul_stepThreeBlock (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * stepThreeBlock m =
      1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m) := by
  induction m with
  | zero => simp [stepThreeBlock]
  | succ m ih =>
    dsimp only [stepThreeBlock] at ih ⊢
    rw [Finset.sum_range_succ, mul_add, ih, show 3 * (m + 1) = 3 * m + 3 by omega,
      pow_add]
    ring

private lemma one_sub_X_pow_three_mul_invOneSubPow_three (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m)) * invOneSubPow 3 = stepThreeBlock m := by
  calc (1 - (PowerSeries.X : PowerSeries ℤ) ^ (3 * m)) * invOneSubPow 3
      = ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * stepThreeBlock m) * invOneSubPow 3 := by
          rw [one_sub_X_cube_mul_stepThreeBlock]
    _ = stepThreeBlock m * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 3) * invOneSubPow 3) := by
          ring
    _ = stepThreeBlock m := by rw [one_sub_X_pow_mul_invOneSubPow (by decide), mul_one]

private lemma hasNonnegCoeffs_stepThreeBlock (m : ℕ) : HasNonnegCoeffs (stepThreeBlock m) :=
  fun N ↦ by
    dsimp only [stepThreeBlock]
    rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ hasNonnegCoeffs_X_pow (3 * j) N

/-- Every coefficient of `c41CoreSeries n` is nonnegative. -/
theorem coeff_c41CoreSeries_nonneg (n N : ℕ) :
    0 ≤ PowerSeries.coeff N (c41CoreSeries n) := by
  suffices hnn : HasNonnegCoeffs (c41CoreSeries n) from hnn N
  set X : PowerSeries ℤ := PowerSeries.X
  by_cases h23 : 3 ∣ 2 * n + 3
  · rcases h23 with ⟨m, hm⟩
    have hfac : c41CoreSeries n =
        ((1 - X ^ (3 * m)) * invOneSubPow 3) *
          ((1 - X ^ (2 * n + 5)) * invOneSubPow 1) * invOneSubPow 5 := by
      rw [c41CoreSeries_def, hm]; dsimp only [X]; ring
    rw [hfac, one_sub_X_pow_three_mul_invOneSubPow_three, one_sub_X_pow_mul_invOneSubPow_one]
    exact hasNonnegCoeffs_mul
      (hasNonnegCoeffs_mul (hasNonnegCoeffs_stepThreeBlock m)
        (hasNonnegCoeffs_geomBlock (2 * n + 5)))
      (hasNonnegCoeffs_invOneSubPow (by decide))
  · by_cases h25 : 3 ∣ 2 * n + 5
    · rcases h25 with ⟨m, hm⟩
      have hfac : c41CoreSeries n =
          ((1 - X ^ (2 * n + 3)) * invOneSubPow 1) *
            ((1 - X ^ (3 * m)) * invOneSubPow 3) * invOneSubPow 5 := by
        rw [c41CoreSeries_def, hm]; dsimp only [X]; ring
      rw [hfac, one_sub_X_pow_mul_invOneSubPow_one, one_sub_X_pow_three_mul_invOneSubPow_three]
      exact hasNonnegCoeffs_mul
        (hasNonnegCoeffs_mul (hasNonnegCoeffs_geomBlock (2 * n + 3))
          (hasNonnegCoeffs_stepThreeBlock m))
        (hasNonnegCoeffs_invOneSubPow (by decide))
    · have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hdiv : 3 ∣ 2 * n - 2 := by
        rcases hmod with h0 | h1 | h2
        · exact absurd ⟨2 * (n / 3) + 1, by omega⟩ h23
        · exact ⟨2 * (n / 3), by omega⟩
        · exact absurd ⟨2 * (n / 3) + 3, by omega⟩ h25
      rcases hdiv with ⟨m, hm⟩
      have hn1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · exact absurd ⟨1, rfl⟩ h23
        · exact hpos
      have hexp : 2 * n + 3 = 3 * m + 5 := by omega
      have hsplit : c41CoreSeries n =
          ((1 - X ^ (2 * n + 5)) * invOneSubPow 1) * invOneSubPow 5 *
              ((1 - X ^ (3 * m)) * invOneSubPow 3) +
            X ^ (3 * m) *
              (((1 - X ^ (2 * n + 5)) * invOneSubPow 1) * invOneSubPow 3) *
              ((1 - X ^ 5) * invOneSubPow 5) := by
        rw [c41CoreSeries_def, hexp, pow_add X (3 * m) 5]; dsimp only [X]; ring
      rw [hsplit, one_sub_X_pow_mul_invOneSubPow_one, one_sub_X_pow_three_mul_invOneSubPow_three,
        one_sub_X_pow_mul_invOneSubPow (by decide), mul_one]
      exact hasNonnegCoeffs_add
        (hasNonnegCoeffs_mul
          (hasNonnegCoeffs_mul (hasNonnegCoeffs_geomBlock (2 * n + 5))
            (hasNonnegCoeffs_invOneSubPow (by decide)))
          (hasNonnegCoeffs_stepThreeBlock m))
        (hasNonnegCoeffs_mul (hasNonnegCoeffs_X_pow (3 * m))
          (hasNonnegCoeffs_mul (hasNonnegCoeffs_geomBlock (2 * n + 5))
            (hasNonnegCoeffs_invOneSubPow (by decide))))

/-- Positivity of the generating series $\sum_{n \ge 0} C'(4, 1, n)\, q^n$:
$C'(4, 1, N) \ge 0$ for every $N \in \mathbb{N}$. -/
theorem isPositiveSeries_coeffC_four_one : IsPositiveSeries (coeffC 4 1) := by
  rw [isPositiveSeries_iff]
  intro N
  have hser : HasSum
      (fun n : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * c41CoreSeries n)
      (seriesC 4 1) := seriesC_four_one.1
  have hcoeff := (PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℤ).mp hser N
  rw [coeffC_def, ← hcoeff.tsum_eq]
  have hvan : ∀ n : ℕ, n ∉ Finset.range N →
      PowerSeries.coeff N ((PowerSeries.X : PowerSeries ℤ) ^ (n + 1) * c41CoreSeries n) = 0 :=
    fun n hn ↦ by
      have hge : N ≤ n := Nat.le_of_not_lt (Finset.mem_range.not.mp hn)
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  rw [tsum_eq_sum hvan]
  refine Finset.sum_nonneg fun n _ ↦ ?_
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with hle
  · exact coeff_c41CoreSeries_nonneg n (N - (n + 1))
  · exact le_rfl

/-- For every nonnegative integer $n$, the parity counts of $\mathcal{C}(4, 1, n)$ satisfy
$C_1(4, 1, n) \le C_0(4, 1, n)$. -/
theorem countC1_four_one_le_countC0 (n : ℕ) : countC1 4 1 n ≤ countC0 4 1 n :=
  (isPositiveSeries_coeffC_iff_countC1_le_countC0 (by decide) Nat.one_pos).mp
    isPositiveSeries_coeffC_four_one n

/-- Unified positivity of $\sum_{n \ge 0} C'(k, 1, n)\, q^n$ across all proven parameter values
$1 \le k \le 4$. -/
theorem isPositiveSeries_coeffC_one_of_le_four {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
    IsPositiveSeries (coeffC k 1) := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl | rfl | rfl
  · exact isPositiveSeries_coeffC_one_one
  · exact isPositiveSeries_coeffC_two_one
  · exact isPositiveSeries_coeffC_three_one
  · exact isPositiveSeries_coeffC_four_one

/-! ### Intended-domain non-vacuity evaluations -/

/-- Non-vacuity benchmark evaluation $C'(2, 3, 3) = 1$. -/
theorem coeffC_two_three_three_eq_one : coeffC 2 3 3 = 1 := by
  rw [coeffC_eq_sum_range (by decide : 0 < 3) 2 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : PowerSeries.coeff 3 (seriesCTerm 2 3 0) = 1 := by
    rw [seriesCTerm_def, mul_zero, zero_add, mul_one, PowerSeries.coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, constantCoeff_evenStepProd (a := 2) (by decide),
      constantCoeff_evenStepProd (a := 4) (by decide), constantCoeff_invOddStepProdSq,
      one_mul, one_mul]
  have h1 : PowerSeries.coeff 3 (seriesCTerm 2 3 1) = 0 := by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  have h2 : PowerSeries.coeff 3 (seriesCTerm 2 3 2) = 0 := by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  have h3 : PowerSeries.coeff 3 (seriesCTerm 2 3 3) = 0 := by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  rw [h0, h1, h2, h3, add_zero, add_zero, add_zero]

/-- Non-vacuity witness $C_0(2, 3, 3) > 0$, showing $\mathcal{C}(2, 3, 3)$ is nonempty. -/
theorem countC0_two_three_three_pos : 0 < countC0 2 3 3 := by
  have h := coeffC_eq_countC0_sub_countC1 (by decide : 0 < 2) (by decide : 0 < 3) 3
  rw [coeffC_two_three_three_eq_one] at h
  omega

/-- Non-vacuity benchmark evaluation $C'(4, 1, 1) = 1$. -/
theorem coeffC_four_one_one_eq_one : coeffC 4 1 1 = 1 := by
  rw [coeffC_eq_sum_range Nat.one_pos 4 1, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : PowerSeries.coeff 1 (seriesCTerm 4 1 0) = 1 := by
    rw [seriesCTerm_def, one_mul, mul_zero, zero_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_mul, map_mul, constantCoeff_evenStepProd (a := 2) (by decide),
      constantCoeff_evenStepProd (a := 8) (by decide), constantCoeff_invOddStepProdSq,
      one_mul, one_mul]
  have h1 : PowerSeries.coeff 1 (seriesCTerm 4 1 1) = 0 := by
    rw [seriesCTerm_def, PowerSeries.coeff_X_pow_mul', ite_eq_right (by decide)]
  rw [h0, h1, add_zero]

/-- Non-vacuity witness $C_0(4, 1, 1) > 0$, showing $\mathcal{C}(4, 1, 1)$ is nonempty. -/
theorem countC0_four_one_one_pos : 0 < countC0 4 1 1 := by
  have h := coeffC_eq_countC0_sub_countC1 (by decide : 0 < 4) Nat.one_pos 1
  rw [coeffC_four_one_one_eq_one] at h
  omega

end Papers.arxiv_2507_09276
