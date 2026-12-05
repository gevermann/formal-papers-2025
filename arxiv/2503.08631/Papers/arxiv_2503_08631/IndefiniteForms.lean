module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Wolfdieter Lang, "On Positive Integer Descartes-Steiner Curvature Quintuplets",
   arXiv:2503.08631 (v1), https://arxiv.org/abs/2503.08631. Original paper copyright (c) 2025
   Wolfdieter Lang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Mathlib.NumberTheory.Pell
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2503_08631.Basic
public import Papers.arxiv_2503_08631.EqualCurvatures
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic
public import TauCeti.NumberTheory.BinaryQuadraticForm.Content
public import TauCeti.NumberTheory.BinaryQuadraticForm.IndefiniteReduction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import TauCeti.Data.Int.Sqrt

/-!
# Indefinite Binary Quadratic Forms, Discriminant-$8$ Reduction, and Chebyshev Powers

This module formalizes the indefinite binary quadratic form reductions, half-reduced right
neighbor transformations, discriminant-$8$ cycle and automorphic matrices, generalized Pell
recurrences, and Chebyshev $S$-polynomial matrix power formulas in Section 4 of Wolfdieter Lang,
*On Positive Integer Descartes-Steiner Curvature Quintuplets* (`arXiv:2503.08631v1`), under
standard Lean axioms.

## Main declarations

* `caseIForm`, `caseI_quad_iff`, `isDSTriple_caseI_iff`, `caseI_sq_bounds`,
  `caseI_real_bounds`, `gcd_eq_one_iff_coprime_of_caseI`, `isPrimitiveDSTriple_caseI_iff`:
  reduction of distinct-curvature $DS$-triples with $q = c_3$ to $x^2 + 6 x y + y^2 = s^2$ of
  discriminant $32$, interval bounds $2 \sqrt{2}\, x < s < 2 \sqrt{2}\, y$, benchmarks $[2, 3, 6]$
  and $[3, 10, 15]$, and equivalence of $\gcd(x, y, q) = 1$ with $\gcd(x, y) = 1$.
* `pellDiag_sub_two_mul_add_sq`, `pellNegSq_ne_zero`, `pellNegSq_emod_two`,
  `pellNegSq_even_add_sub`, `caseIPellEquiv`, `coprime_iff_gcd_pellDiag`,
  `pellNegSq_odd_of_isCoprime`, `pellNegSq_odd_iff_triangular`, `example_four_pell_seven`:
  diagonalization to $X^2 - 2 Y^2 = -s^2$ ($0 < X < Y$), parity invariance, explicit bijection
  with $(x, y)$, coprimality equivalence, triangular-number form
  $T(\widehat{X}) + T(\widehat{s}) = 2 T(\widehat{Y})$, and the $s = 7$ benchmark.
* `rightNeighborSL`, `rightNeighborForm`, `ceilSqrtDisc`, `indefHalfReducedStepParam`,
  `rightNeighborForm_indefHalfReducedStepParam`, `rightNeighborChain`,
  `exists_rightNeighborChain_isGaussReduced`:
  half-reduced right-neighbor transformations $\mathbf{R}(t) \in \mathrm{SL}(2, \mathbb{Z})$,
  ceiling/floor step formulas, identification with `TauCeti.BinaryQuadraticForm.reductionStep`,
  and finite termination at a Gauss-reduced form.
* `pellForm2`, `principalIndefForm2`, `partnerIndefForm2`, `matrixBSL`,
  `gaussReducedForms_eight`, `exists_rightNeighborChain_principalIndefForm2`,
  `matrixAutoSL`, `matrixAutoPrimeSL`:
  discriminant-$8$ Pell form $[1, 0, -2]$, two-step reduction via $\mathbf{B}$ to $[1, 2, -1]$,
  reduced $2$-cycle $\{[1, 2, -1], [-1, 2, 1]\}$, and automorphic matrices $\mathbf{Auto}$ and
  $\mathbf{Auto}'$.
* `pellAutoPrimeMatrix`, `pellAutoPrimeSL`, `coe_pellAutoPrimeSL_zpow_solution`,
  `pellAutoPrimeSL_zpow_step_pos`, `pellAutoPrimeSL_zpow_step_neg`, `conj_zpow_mulVec_eq`:
  generalized Pell automorphic matrices $\mathbf{Auto}'(D)$ and index step recurrences.
* `chebyshevS6`, `chebyshevS6_strictMono`, `coe_neg_matrixAutoSL_zpow`,
  `coe_neg_matrixBSL_mul_neg_matrixAutoSL_zpow`, `coe_matrixAutoPrimeSL_zpow`,
  `coe_matrixAutoPrimeSL_pow_one_ne_literal`, `coe_matrixAutoPrimeSL_zpow_ne_literal`:
  Chebyshev $S(n, 6)$ power formulas for $(-\mathbf{Auto})^n$, $(-\mathbf{B})(-\mathbf{Auto})^n$,
  and $(\mathbf{Auto}')^n$, together with the counterexample to the literal off-diagonal index.

## Source correspondence

`arXiv:2503.08631v1` (`DescartesSteiner.tex`, Section 4):

* Case i) setup, Equation (34), bounds, and Lemma 2 (lines 443–462): `caseIForm`,
  `caseI_quad_iff`, `lt_of_caseI_quad`, `isDSTriple_caseI_iff`, `caseI_sq_bounds`,
  `caseI_real_bounds`, `benchmark_caseI_2_3_6`, `benchmark_caseI_3_10_15`,
  `gcd_eq_one_iff_coprime_of_caseI`, `isPrimitiveDSTriple_caseI_iff`.
* Diagonalization, Equation (35), Lemmata 3–4, Equation (36), and Example 4 (lines 463–493):
  `pellDiag_sub_two_mul_add_sq`, `pellNegSq_ne_zero`, `pellNegSq_emod_two`,
  `pellNegSq_even_add_sub`, `caseIPellEquiv`, `coprime_iff_gcd_pellDiag`,
  `coprime_iff_isCoprime_pellDiag`, `pellNegSq_odd_of_isCoprime`,
  `pellNegSq_odd_iff_triangular`, `example_four_pell_seven`.
* Lemma 5 (lines 514–519) and Lemma 7 b) transport (lines 570–575): `rightNeighborSL`,
  `rightNeighborForm`, `eval_of_eval_rightNeighborForm`, `gcd_rightNeighbor_inv`, `ceilSqrtDisc`,
  `indefHalfReducedStepParam`, `rightNeighborForm_indefHalfReducedStepParam`,
  `rightNeighborChain`, `exists_rightNeighborChain_isGaussReduced`.
* Lemma 6 and Equations (37)–(38) (lines 520–547): `pellForm2`, `principalIndefForm2`,
  `partnerIndefForm2`, `matrixBSL`, `gaussReducedForms_eight`,
  `exists_rightNeighborChain_principalIndefForm2`, `matrixAutoSL`, `matrixAutoPrimeSL`,
  `pellForm2_eval_matrixAutoPrime`.
* Lemma 9 and Equations (40)–(41) (lines 602–614): `pellAutoPrimeMatrix`, `pellAutoPrimeSL`,
  `pellAutoPrime_quad_invariant`, `coe_pellAutoPrimeSL_zpow_solution`,
  `pellAutoPrimeSL_zpow_step_pos`, `pellAutoPrimeSL_zpow_step_neg`, `conj_zpow_mulVec_eq`.
* Lemma 10, Equations (42)–(43), and Corollary 2, Equation (44) (lines 615–634): `chebyshevS6`,
  `chebyshevS6_eq`, `chebyshevS6_neg`, `chebyshevS6_strictMono`, `coe_neg_matrixAutoSL_zpow`,
  `three_mul_chebyshevS6_sub_eq`, `coe_neg_matrixBSL_mul_neg_matrixAutoSL_zpow`,
  `coe_matrixAutoPrimeSL_zpow`, `coe_matrixAutoPrimeSL_pow_one_ne_literal`,
  `coe_matrixAutoPrimeSL_zpow_ne_literal`.

## Formalization Notes

* Section 4, Lemma 10, Equation (43) (`DescartesSteiner.tex`, line 620): the printed formula for
  $(\mathbf{Auto}')^n$ writes $4 S(n, 6)$ and $2 S(n, 6)$ in the off-diagonal entries rather than
  $4 S(n - 1, 6)$ and $2 S(n - 1, 6)$ (`coe_matrixAutoPrimeSL_zpow`). At $n = 1$, the literal
  matrix is $\begin{pmatrix} 3 & 24 \\ 12 & 3 \end{pmatrix}$ ($\det = -279 \ne 1$) rather than
  $\mathbf{Auto}' = \begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix}$, and differs from
  $(\mathbf{Auto}')^n$ for every $n \in \mathbb{Z}$ (`coe_matrixAutoPrimeSL_pow_one_ne_literal`,
  `coe_matrixAutoPrimeSL_zpow_ne_literal`).
-/

public section

namespace Papers.arxiv_2503_08631

open Matrix Polynomial TauCeti TauCeti.BinaryQuadraticForm
open scoped MatrixGroups

/-! ### Case i ($q = c_3$) quadratic reduction, range bounds, and coprimality -/

/-- The indefinite binary quadratic form $x^2 + 6 x y + y^2$ of discriminant $32$. -/
def caseIForm : BinaryQuadraticForm ℤ := ⟨1, 6, 1⟩

theorem caseIForm_def : caseIForm = ⟨1, 6, 1⟩ := by rfl

@[simp, grind =] theorem caseIForm_a : caseIForm.a = 1 := by rfl
@[simp, grind =] theorem caseIForm_b : caseIForm.b = 6 := by rfl
@[simp, grind =] theorem caseIForm_c : caseIForm.c = 1 := by rfl

@[simp, grind =]
theorem caseIForm_eval (x y : ℤ) : caseIForm.eval x y = x ^ 2 + 6 * x * y + y ^ 2 := by
  rw [caseIForm_def, eval_mk, one_mul, one_mul]

@[simp, grind =]
theorem discrim_caseIForm : caseIForm.discrim = 32 := by
  rw [caseIForm_def, discrim_def, _root_.discrim]; norm_num

theorem caseIForm_eval_swap (x y : ℤ) : caseIForm.eval y x = caseIForm.eval x y := by
  simp only [caseIForm_eval]; ring

theorem caseIForm_eval_neg (x y : ℤ) : caseIForm.eval (-x) (-y) = caseIForm.eval x y := by
  simp only [caseIForm_eval]; ring

/-- Equivalence of $x y + (x + y) q = q^2$ ($0 < x < y$, $0 < q$) with $x^2 + 6 x y + y^2 = s^2$
and $2 q = x + y + s$ ($0 < s$). -/
theorem caseI_quad_iff {x y q : ℕ} (hx : 0 < x) (hxy : x < y) (hq : 0 < q) :
    x * y + (x + y) * q = q ^ 2 ↔
      ∃ s : ℕ, 0 < s ∧ x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2 ∧ 2 * q = x + y + s := by
  constructor
  · intro heq
    have hxy_pos : 0 < x * y := Nat.mul_pos hx (hx.trans hxy)
    have hlt_q : x + y < q := by nlinarith
    refine ⟨2 * q - (x + y), by omega, ?_, by omega⟩
    have hsub : ((2 * q - (x + y) : ℕ) : ℤ) = 2 * (q : ℤ) - ((x : ℤ) + y) := by omega
    have heqZ : (x : ℤ) * y + (x + y) * q = (q : ℤ) ^ 2 := by exact_mod_cast heq
    have h4 : (2 * (q : ℤ) - ((x : ℤ) + y)) ^ 2 = (x : ℤ) ^ 2 + 6 * x * y + y ^ 2 := by
      linear_combination -4 * heqZ
    exact_mod_cast ((congrArg (· ^ 2) hsub).trans h4).symm
  · rintro ⟨s, _, hs, h2q⟩
    have hsZ : (x : ℤ) ^ 2 + 6 * x * y + y ^ 2 = (s : ℤ) ^ 2 := by exact_mod_cast hs
    have h2qZ : 2 * (q : ℤ) = (x : ℤ) + y + s := by exact_mod_cast h2q
    have hZ : 4 * ((x : ℤ) * y + (x + y) * q - (q : ℤ) ^ 2) = 0 := by
      linear_combination hsZ - (2 * (q : ℤ) - (x : ℤ) - y + s) * h2qZ
    exact_mod_cast (show (x : ℤ) * y + (x + y) * q = (q : ℤ) ^ 2 by linarith)

theorem lt_of_caseI_quad {x y s q : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2) (hq : 2 * q = x + y + s) : y < q := by
  have hdiff : (y - x) ^ 2 < s ^ 2 := by zify [hxy.le] at hs ⊢; nlinarith
  have : y - x < s := by nlinarith
  omega

theorem isDSTriple_caseI_iff {x y q : ℕ} (hx : 0 < x) (hxy : x < y) :
    (IsDSTriple x y q ∧ dsRoot x y q = q) ↔
      ∃ s : ℕ, 0 < s ∧ x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2 ∧ 2 * q = x + y + s := by
  constructor
  · rintro ⟨hds, hroot⟩
    have hq_sq : dsQuadSum x y q = q ^ 2 := by rw [← hds.dsRoot_sq, hroot]
    exact (caseI_quad_iff hx hxy hds.pos₃).mp (by rw [dsQuadSum_def] at hq_sq; linarith)
  · rintro ⟨s, hs_pos, hs, h2q⟩
    have hyq : y < q := lt_of_caseI_quad hx hxy hs h2q
    have hquad := (caseI_quad_iff hx hxy ((hx.trans hxy).trans hyq)).mpr ⟨s, hs_pos, hs, h2q⟩
    have hds_eq : dsQuadSum x y q = q ^ 2 := by rw [dsQuadSum_def]; linarith
    exact ⟨IsDSTriple.of_dsQuadSum_eq_sq hx hxy.le hyq.le hds_eq,
      dsRoot_eq_of_dsQuadSum_eq_sq hds_eq⟩

theorem caseI_sq_bounds {x y s : ℕ} (hx : 0 < x) (hxy : x < y)
    (hs : x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2) : 8 * x ^ 2 < s ^ 2 ∧ s ^ 2 < 8 * y ^ 2 :=
  ⟨by nlinarith, by nlinarith⟩

/-- Real interval bounds $2 \sqrt{2}\, x < s < 2 \sqrt{2}\, y$ for positive ordered solutions. -/
theorem caseI_real_bounds {x y s : ℕ} (hx : 0 < x) (hxy : x < y) (hs_pos : 0 < s)
    (hs : x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2) :
    2 * Real.sqrt 2 * (x : ℝ) < (s : ℝ) ∧ (s : ℝ) < 2 * Real.sqrt 2 * (y : ℝ) := by
  obtain ⟨h1, h2⟩ := caseI_sq_bounds hx hxy hs
  have h1R : 8 * (x : ℝ) ^ 2 < (s : ℝ) ^ 2 := by exact_mod_cast h1
  have h2R : (s : ℝ) ^ 2 < 8 * (y : ℝ) ^ 2 := by exact_mod_cast h2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx_nn : (0 : ℝ) ≤ 2 * Real.sqrt 2 * (x : ℝ) := by positivity
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hy_pos : (0 : ℝ) < 2 * Real.sqrt 2 * (y : ℝ) := by
    have : 0 < y := hx.trans hxy; positivity
  exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2]⟩

theorem benchmark_caseI_2_3_6 :
    IsPrimitiveDSTriple 2 3 6 ∧ dsRoot 2 3 6 = 6 ∧
      2 ^ 2 + 6 * 2 * 3 + 3 ^ 2 = 7 ^ 2 ∧ 2 * 6 = 2 + 3 + 7 ∧
      2 * Real.sqrt 2 * (2 : ℝ) < 7 ∧ (7 : ℝ) < 2 * Real.sqrt 2 * (3 : ℝ) ∧
      ∀ s : ℕ, 2 ^ 2 + 6 * 2 * 3 + 3 ^ 2 = s ^ 2 ↔ s = 7 := by
  have hb := caseI_real_bounds (x := 2) (y := 3) (s := 7) (by decide) (by decide) (by decide)
    (by decide)
  refine ⟨distinct_case_i_2_3_6.1, distinct_case_i_2_3_6.2.2.2, by decide, by decide,
    hb.1, hb.2, fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ by subst hs; rfl⟩⟩
  have : s ≤ 7 := by nlinarith
  interval_cases s <;> simp_all

theorem benchmark_caseI_3_10_15 :
    IsPrimitiveDSTriple 3 10 15 ∧ dsRoot 3 10 15 = 15 ∧
      3 ^ 2 + 6 * 3 * 10 + 10 ^ 2 = 17 ^ 2 ∧ 2 * 15 = 3 + 10 + 17 ∧
      9 < 17 ∧ 17 < 28 ∧
      2 * Real.sqrt 2 * (3 : ℝ) < 17 ∧ (17 : ℝ) < 2 * Real.sqrt 2 * (10 : ℝ) := by
  have hb := caseI_real_bounds (x := 3) (y := 10) (s := 17) (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨by decide, dsRoot_eq_of_dsQuadSum_eq_sq (by decide), by decide, by decide, by decide,
    by decide, hb.1, hb.2⟩

/-- Under $x^2 + 6 x y + y^2 = s^2$ and $2 q = x + y + s$, $\gcd(x, y, q) = 1 \iff \gcd(x, y) = 1$.
-/
theorem gcd_eq_one_iff_coprime_of_caseI {x y s q : ℕ}
    (hs : x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2) (hq : 2 * q = x + y + s) :
    (x.gcd y).gcd q = 1 ↔ x.Coprime y := by
  rw [Nat.Coprime]
  refine ⟨fun hgcd ↦ ?_, fun hcop ↦ by simp [hcop]⟩
  set g := x.gcd y
  rcases Nat.eq_zero_or_pos g with hg0 | hg_pos
  ·obtain ⟨rfl, rfl⟩ := Nat.gcd_eq_zero_iff.mp hg0
   have hs0 : s = 0 := by nlinarith
   subst hs0
   have hq0 : q = 0 := by omega
   subst hq0; simp [g] at hgcd
  · obtain ⟨xh, hxh⟩ := Nat.gcd_dvd_left x y
    obtain ⟨yh, hyh⟩ := Nat.gcd_dvd_right x y
    have hgs2 : g ^ 2 * (xh ^ 2 + 6 * xh * yh + yh ^ 2) = s ^ 2 := by
      calc g ^ 2 * (xh ^ 2 + 6 * xh * yh + yh ^ 2)
        _ = (g * xh) ^ 2 + 6 * (g * xh) * (g * yh) + (g * yh) ^ 2 := by ring
        _ = s ^ 2 := by rw [← hxh, ← hyh, hs]
    obtain ⟨sh, rfl⟩ :=
      (Nat.pow_dvd_pow_iff two_ne_zero).mp ⟨xh ^ 2 + 6 * xh * yh + yh ^ 2, hgs2.symm⟩
    have hsh2 : xh ^ 2 + 6 * xh * yh + yh ^ 2 = sh ^ 2 :=
      Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2) (hgs2.trans (by ring))
    have heven : 2 ∣ xh + yh + sh := by
      have hsh2Z : (xh : ℤ) ^ 2 + 6 * xh * yh + yh ^ 2 = (sh : ℤ) ^ 2 := by exact_mod_cast hsh2
      have hsqZ : ((xh : ℤ) + yh + sh) ^ 2 =
          2 * ((sh : ℤ) ^ 2 - 2 * xh * yh + xh * sh + yh * sh) := by
        linear_combination hsh2Z
      have hdvdZ : (2 : ℤ) ∣ (((xh + yh + sh) ^ 2 : ℕ) : ℤ) :=
        ⟨_, by push_cast; exact hsqZ⟩
      exact Nat.prime_two.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hdvdZ)
    obtain ⟨qh, hqh⟩ := heven
    change x = g * xh at hxh
    change y = g * yh at hyh
    have hq_eq : q = g * qh := by
      have : 2 * q = 2 * (g * qh) := by
        calc 2 * q = g * xh + g * yh + g * sh := by rw [hq, hxh, hyh]
          _ = g * (xh + yh + sh) := by ring
          _ = 2 * (g * qh) := by rw [hqh]; ring
      omega
    rwa [Nat.gcd_eq_left ⟨qh, hq_eq⟩] at hgcd

theorem isPrimitiveDSTriple_caseI_iff {x y q : ℕ} (hx : 0 < x) (hxy : x < y) :
    (IsPrimitiveDSTriple x y q ∧ dsRoot x y q = q) ↔
      x.Coprime y ∧ ∃ s : ℕ, 0 < s ∧ x ^ 2 + 6 * x * y + y ^ 2 = s ^ 2 ∧ 2 * q = x + y + s := by
  rw [isPrimitiveDSTriple_iff]
  constructor
  · rintro ⟨⟨hds, hgcd⟩, hroot⟩
    obtain ⟨s, hs_pos, hs, h2q⟩ := (isDSTriple_caseI_iff hx hxy).mp ⟨hds, hroot⟩
    exact ⟨(gcd_eq_one_iff_coprime_of_caseI hs h2q).mp hgcd, s, hs_pos, hs, h2q⟩
  · rintro ⟨hcop, s, hs_pos, hs, h2q⟩
    obtain ⟨hds, hroot⟩ := (isDSTriple_caseI_iff hx hxy).mpr ⟨s, hs_pos, hs, h2q⟩
    exact ⟨⟨hds, (gcd_eq_one_iff_coprime_of_caseI hs h2q).mpr hcop⟩, hroot⟩

/-! ### Diagonalization to $X^2 - 2 Y^2 = -s^2$, parity, coprimality, and triangular form -/

theorem pellDiag_sub_two_mul_add_sq (x y : ℤ) :
    (x - y) ^ 2 - 2 * (x + y) ^ 2 = -(x ^ 2 + 6 * x * y + y ^ 2) := by ring

theorem not_isSquare_two_int : ¬ IsSquare (2 : ℤ) := by
  rintro ⟨r, hr⟩
  have h1 : -1 ≤ r := by nlinarith
  have h2 : r ≤ 1 := by nlinarith
  interval_cases r <;> omega

theorem not_isSquare_eight_int : ¬ IsSquare (8 : ℤ) := by
  rintro ⟨r, hr⟩
  have h1 : -2 ≤ r := by nlinarith
  have h2 : r ≤ 2 := by nlinarith
  interval_cases r <;> omega

/-- Non-vanishing of both coordinates for any integer solution to $X^2 - 2 Y^2 = -s^2$ ($0 < s$).
-/
theorem pellNegSq_ne_zero {X Y : ℤ} {s : ℕ} (hs : 0 < s)
    (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) : X ≠ 0 ∧ Y ≠ 0 := by
  have hsZ : (0 : ℤ) < s := by exact_mod_cast hs
  refine ⟨?_, fun hY ↦ by subst hY; nlinarith⟩
  rintro rfl
  have hnat : 2 * Y.natAbs ^ 2 = s ^ 2 := by
    have hZ : ((2 * Y.natAbs ^ 2 : ℕ) : ℤ) = ((s ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; linarith
    exact_mod_cast hZ
  set g := Y.natAbs.gcd s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hs
  obtain ⟨b₀, hb⟩ := Nat.gcd_dvd_left Y.natAbs s
  obtain ⟨c₀, hc⟩ := Nat.gcd_dvd_right Y.natAbs s
  have hcop : b₀.Coprime c₀ := by
    have hgcd := Nat.gcd_mul_left g b₀ c₀
    rw [← hb, ← hc] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd.symm.trans (Nat.mul_one g).symm)
  have hbc : 2 * b₀ ^ 2 = c₀ ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg_pos 2)
    calc g ^ 2 * (2 * b₀ ^ 2) = 2 * (g * b₀) ^ 2 := by ring
      _ = (g * c₀) ^ 2 := by rw [← hb, hnat, ← hc]
      _ = g ^ 2 * c₀ ^ 2 := by ring
  obtain ⟨k, rfl⟩ := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨b₀ ^ 2, hbc.symm⟩
  have hdvd_b : 2 ∣ b₀ := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨k ^ 2, by nlinarith⟩
  have : 2 ∣ b₀.gcd (2 * k) := Nat.dvd_gcd hdvd_b ⟨k, rfl⟩
  rw [hcop] at this; omega

/-- Every integer solution of $X^2 - 2 Y^2 = -s^2$ shares the parity of $s$ in both coordinates. -/
theorem pellNegSq_emod_two {X Y : ℤ} {s : ℕ}
    (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    X % 2 = (s : ℤ) % 2 ∧ Y % 2 = (s : ℤ) % 2 := by
  set qX := X / 2; set qY := Y / 2; set qs := (s : ℤ) / 2
  rcases Int.emod_two_eq_zero_or_one X with hX0 | hX1 <;>
    rcases Int.emod_two_eq_zero_or_one Y with hY0 | hY1 <;>
    rcases Int.emod_two_eq_zero_or_one (s : ℤ) with hs0 | hs1
  · exact ⟨by omega, by omega⟩
  · have hX_eq : X = 2 * qX := by omega
    have hY_eq : Y = 2 * qY := by omega
    have hs_eq : (s : ℤ) = 2 * qs + 1 := by omega
    rw [hX_eq, hY_eq, hs_eq] at h
    have : 4 * (qX ^ 2 - 2 * qY ^ 2 + qs ^ 2 + qs) = -1 := by linarith
    omega
  · have hX_eq : X = 2 * qX := by omega
    have hY_eq : Y = 2 * qY + 1 := by omega
    have hs_eq : (s : ℤ) = 2 * qs := by omega
    rw [hX_eq, hY_eq, hs_eq] at h
    have : 4 * (qX ^ 2 - 2 * qY ^ 2 - 2 * qY + qs ^ 2) = 2 := by linarith
    omega
  · have hX_eq : X = 2 * qX := by omega
    have hs_eq : (s : ℤ) = 2 * qs + 1 := by omega
    rw [hX_eq, hs_eq] at h
    have : 2 * (2 * qX ^ 2 - Y ^ 2 + 2 * qs ^ 2 + 2 * qs) = -1 := by linarith
    omega
  · have hX_eq : X = 2 * qX + 1 := by omega
    have hs_eq : (s : ℤ) = 2 * qs := by omega
    rw [hX_eq, hs_eq] at h
    have : 2 * (2 * qX ^ 2 + 2 * qX - Y ^ 2 + 2 * qs ^ 2) = -1 := by linarith
    omega
  · obtain ⟨a, ha⟩ := Int.even_mul_succ_self qX
    obtain ⟨b, hb⟩ := Int.even_mul_succ_self qs
    have hX_eq : X = 2 * qX + 1 := by omega
    have hY_eq : Y = 2 * qY := by omega
    have hs_eq : (s : ℤ) = 2 * qs + 1 := by omega
    have h8 : 8 * (a + b - qY ^ 2) = -2 := by
      rw [hX_eq, hY_eq, hs_eq] at h
      linear_combination h - 4 * ha - 4 * hb
    omega
  · have hX_eq : X = 2 * qX + 1 := by omega
    have hs_eq : (s : ℤ) = 2 * qs := by omega
    rw [hX_eq, hs_eq] at h
    have : 2 * (2 * qX ^ 2 + 2 * qX - Y ^ 2 + 2 * qs ^ 2) = -1 := by linarith
    omega
  · exact ⟨by omega, by omega⟩

theorem pellNegSq_even_add_sub {X Y : ℤ} {s : ℕ}
    (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) : Even (X + Y) ∧ Even (Y - X) := by
  obtain ⟨hX, hY⟩ := pellNegSq_emod_two h
  rw [Int.even_iff, Int.even_iff]; omega

/-- Bijection between positive ordered natural solutions $0 < x < y$ of $x^2 + 6 x y + y^2 = s^2$
and positive ordered integer solutions $0 < X < Y$ of $X^2 - 2 Y^2 = -s^2$. -/
def caseIPellEquiv (s : ℕ) :
    {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ^ 2 + 6 * p.1 * p.2 + p.2 ^ 2 = s ^ 2} ≃
      {P : ℤ × ℤ // 0 < P.1 ∧ P.1 < P.2 ∧ P.1 ^ 2 - 2 * P.2 ^ 2 = -(s : ℤ) ^ 2} where
  toFun p :=
    ⟨((p.1.2 : ℤ) - p.1.1, (p.1.1 : ℤ) + p.1.2), by
      obtain ⟨⟨x, y⟩, hx, hxy, hs⟩ := p
      dsimp at hx hxy hs ⊢
      refine ⟨by omega, by omega, ?_⟩
      have hsZ : (x : ℤ) ^ 2 + 6 * x * y + y ^ 2 = (s : ℤ) ^ 2 := by exact_mod_cast hs
      linear_combination -hsZ⟩
  invFun P :=
    ⟨(((P.1.2 - P.1.1) / 2).toNat, ((P.1.2 + P.1.1) / 2).toNat), by
      obtain ⟨⟨X, Y⟩, hX, hXY, h⟩ := P
      dsimp at hX hXY h ⊢
      obtain ⟨hev_add, hev_sub⟩ := pellNegSq_even_add_sub h
      rw [Int.even_iff] at hev_add hev_sub
      set x := ((Y - X) / 2).toNat
      set y := ((Y + X) / 2).toNat
      have hxZ : (x : ℤ) = (Y - X) / 2 := Int.toNat_of_nonneg (by omega)
      have hyZ : (y : ℤ) = (Y + X) / 2 := Int.toNat_of_nonneg (by omega)
      have hX_eq : X = (y : ℤ) - x := by omega
      have hY_eq : Y = (x : ℤ) + y := by omega
      refine ⟨by omega, by omega, ?_⟩
      have hZ : (x : ℤ) ^ 2 + 6 * x * y + y ^ 2 = (s : ℤ) ^ 2 := by
        rw [hX_eq, hY_eq] at h; linear_combination -h
      exact_mod_cast hZ⟩
  left_inv p := by obtain ⟨⟨x, y⟩, hx, hxy, _⟩ := p; ext <;> dsimp at hx hxy ⊢ <;> omega
  right_inv P := by
    obtain ⟨⟨X, Y⟩, hX, hXY, h⟩ := P
    dsimp at hX hXY h
    obtain ⟨hev_add, hev_sub⟩ := pellNegSq_even_add_sub h
    rw [Int.even_iff] at hev_add hev_sub
    ext <;> dsimp <;> omega

@[simp, grind =]
theorem caseIPellEquiv_apply_fst (s : ℕ)
    (p : {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ^ 2 + 6 * p.1 * p.2 + p.2 ^ 2 = s ^ 2}) :
    (caseIPellEquiv s p).1.1 = (p.1.2 : ℤ) - p.1.1 := by rfl

@[simp, grind =]
theorem caseIPellEquiv_apply_snd (s : ℕ)
    (p : {p : ℕ × ℕ // 0 < p.1 ∧ p.1 < p.2 ∧ p.1 ^ 2 + 6 * p.1 * p.2 + p.2 ^ 2 = s ^ 2}) :
    (caseIPellEquiv s p).1.2 = (p.1.1 : ℤ) + p.1.2 := by rfl

@[simp, grind =]
theorem caseIPellEquiv_symm_apply_fst (s : ℕ)
    (P : {P : ℤ × ℤ // 0 < P.1 ∧ P.1 < P.2 ∧ P.1 ^ 2 - 2 * P.2 ^ 2 = -(s : ℤ) ^ 2}) :
    ((caseIPellEquiv s).symm P).1.1 = ((P.1.2 - P.1.1) / 2).toNat := by rfl

@[simp, grind =]
theorem caseIPellEquiv_symm_apply_snd (s : ℕ)
    (P : {P : ℤ × ℤ // 0 < P.1 ∧ P.1 < P.2 ∧ P.1 ^ 2 - 2 * P.2 ^ 2 = -(s : ℤ) ^ 2}) :
    ((caseIPellEquiv s).symm P).1.2 = ((P.1.2 + P.1.1) / 2).toNat := by rfl

/-- Under $X = y - x$, $Y = x + y$, and $X^2 - 2 Y^2 = -s^2$, $\gcd(x, y) = 1 \iff \gcd(X, Y) = 1$.
-/
theorem coprime_iff_gcd_pellDiag {x y s : ℕ} {X Y : ℤ} (hX : X = (y : ℤ) - x)
    (hY : Y = (x : ℤ) + y) (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    x.Coprime y ↔ Int.gcd X Y = 1 := by
  constructor
  · intro hcop
    set g := Int.gcd X Y
    have hY_pos : 0 < Y := by
      have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_contra! h0; rcases h0 with ⟨rfl, rfl⟩
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (dvd_zero 2) (dvd_zero 2) hcop
      omega
    have hg_pos : 0 < g := Int.gcd_pos_of_ne_zero_right X hY_pos.ne'
    have hdvdX : (g : ℤ) ∣ X := Int.gcd_dvd_left X Y
    have hdvdY : (g : ℤ) ∣ Y := Int.gcd_dvd_right X Y
    have hdvd2x : g ∣ 2 * x := Int.natCast_dvd_natCast.mp
      (by push_cast; rw [show 2 * (x : ℤ) = Y - X by omega]; exact dvd_sub hdvdY hdvdX)
    have hdvd2y : g ∣ 2 * y := Int.natCast_dvd_natCast.mp
      (by push_cast; rw [show 2 * (y : ℤ) = Y + X by omega]; exact dvd_add hdvdY hdvdX)
    have hdvd2 : g ∣ 2 := by
      have := Nat.dvd_gcd hdvd2x hdvd2y; rwa [Nat.gcd_mul_left, hcop, mul_one] at this
    have hg_le : g ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    rcases (by omega : g = 1 ∨ g = 2) with hg1 | hg2
    · exact hg1
    · exfalso
      rw [hg2] at hdvdX hdvdY
      obtain ⟨Xh, hXh⟩ := hdvdX; obtain ⟨Yh, hYh⟩ := hdvdY
      have hs_even : 2 ∣ s := by
        have hs2 : (4 : ℤ) ∣ (s : ℤ) ^ 2 :=
          ⟨2 * Yh ^ 2 - Xh ^ 2, by rw [hXh, hYh] at h; push_cast at h; linarith⟩
        exact (Nat.pow_dvd_pow_iff two_ne_zero).mp (by exact_mod_cast hs2 : 2 ^ 2 ∣ s ^ 2)
      obtain ⟨sh, rfl⟩ := hs_even
      have h_half : Xh ^ 2 - 2 * Yh ^ 2 = -(sh : ℤ) ^ 2 := by
        rw [hXh, hYh] at h; push_cast at h; linarith
      obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := pellNegSq_even_add_sub h_half
      have hx_ev : 2 ∣ x := Int.natCast_dvd_natCast.mp ⟨u, by push_cast at hXh hYh ⊢; omega⟩
      have hy_ev : 2 ∣ y := Int.natCast_dvd_natCast.mp ⟨v, by push_cast at hXh hYh ⊢; omega⟩
      have : 2 ∣ x.gcd y := Nat.dvd_gcd hx_ev hy_ev
      rw [hcop] at this; omega
  · intro hgcd
    rw [Nat.Coprime]
    set g := x.gcd y
    have hgx : (g : ℤ) ∣ (x : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x y)
    have hgy : (g : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right x y)
    have hg_dvd : g ∣ Int.gcd X Y := Int.natCast_dvd_natCast.mp
      (Int.dvd_coe_gcd (by rw [hX]; exact dvd_sub hgy hgx) (by rw [hY]; exact dvd_add hgx hgy))
    rw [hgcd] at hg_dvd
    exact Nat.eq_one_of_dvd_one hg_dvd

theorem coprime_iff_isCoprime_pellDiag {x y s : ℕ} {X Y : ℤ} (hX : X = (y : ℤ) - x)
    (hY : Y = (x : ℤ) + y) (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) :
    x.Coprime y ↔ IsCoprime X Y := by
  rw [Int.isCoprime_iff_gcd_eq_one, coprime_iff_gcd_pellDiag hX hY h]

theorem pellNegSq_odd_of_isCoprime {X Y : ℤ} {s : ℕ}
    (h : X ^ 2 - 2 * Y ^ 2 = -(s : ℤ) ^ 2) (hcop : IsCoprime X Y) :
    Odd s ∧ Odd X ∧ Odd Y := by
  obtain ⟨hX_mod, hY_mod⟩ := pellNegSq_emod_two h
  have hgcd : Int.gcd X Y = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  rcases Nat.even_or_odd s with ⟨k, rfl⟩ | hodd
  · exfalso
    have h2X : (2 : ℤ) ∣ X := by omega
    have h2Y : (2 : ℤ) ∣ Y := by omega
    have : 2 ∣ Int.gcd X Y := Int.natCast_dvd_natCast.mp (Int.dvd_coe_gcd h2X h2Y)
    omega
  · obtain ⟨k, hk⟩ := hodd
    exact ⟨⟨k, hk⟩, Int.odd_iff.mpr (by omega), Int.odd_iff.mpr (by omega)⟩

/-- Equivalence of $(2 \widehat{X} + 1)^2 - 2 (2 \widehat{Y} + 1)^2 = -(2 \widehat{s} + 1)^2$ with
$T(\widehat{X}) + T(\widehat{s}) = 2 T(\widehat{Y})$. -/
theorem pellNegSq_odd_iff_triangular (Xh Yh sh : ℕ) :
    (2 * (Xh : ℤ) + 1) ^ 2 - 2 * (2 * (Yh : ℤ) + 1) ^ 2 = -(2 * (sh : ℤ) + 1) ^ 2 ↔
      triangularNum Xh + triangularNum sh = 2 * triangularNum Yh := by
  have hX : 2 * (triangularNum Xh : ℤ) = (Xh : ℤ) * (Xh + 1) := by
    exact_mod_cast two_mul_triangularNum Xh
  have hY : 2 * (triangularNum Yh : ℤ) = (Yh : ℤ) * (Yh + 1) := by
    exact_mod_cast two_mul_triangularNum Yh
  have hs : 2 * (triangularNum sh : ℤ) = (sh : ℤ) * (sh + 1) := by
    exact_mod_cast two_mul_triangularNum sh
  have key : (2 * (Xh : ℤ) + 1) ^ 2 - 2 * (2 * (Yh : ℤ) + 1) ^ 2 + (2 * (sh : ℤ) + 1) ^ 2 =
      8 * ((triangularNum Xh : ℤ) + triangularNum sh - 2 * triangularNum Yh) := by
    linear_combination -4 * hX + 8 * hY - 4 * hs
  refine ⟨fun hpell ↦ ?_, fun htri ↦ ?_⟩
  · exact_mod_cast (show (triangularNum Xh : ℤ) + triangularNum sh = 2 * triangularNum Yh by
      linarith)
  · have htriZ : (triangularNum Xh : ℤ) + triangularNum sh = 2 * triangularNum Yh := by
      exact_mod_cast htri
    linarith

theorem example_four_pell_seven :
    (1 : ℤ) ^ 2 - 2 * 5 ^ 2 = -(7 : ℤ) ^ 2 ∧ Int.gcd 1 5 = 1 ∧ (1 : ℤ) < 5 ∧
      triangularNum 0 = 0 ∧ triangularNum 3 = 6 ∧ triangularNum 2 = 3 ∧
      triangularNum 0 + triangularNum 3 = 2 * triangularNum 2 ∧ Nat.gcd 0 2 = 2 ∧
      ((5 - 1 : ℤ) / 2, (5 + 1 : ℤ) / 2) = (2, 3) ∧
      (17 : ℤ) ^ 2 - 2 * 13 ^ 2 = -(7 : ℤ) ^ 2 ∧ Int.gcd 17 13 = 1 ∧ (13 : ℤ) < 17 ∧
      triangularNum 8 = 36 ∧ triangularNum 6 = 21 ∧
      triangularNum 8 + triangularNum 3 = 2 * triangularNum 6 ∧ Nat.gcd 8 6 = 2 ∧
      ((13 - 17 : ℤ) / 2, (13 + 17 : ℤ) / 2) = (-2, 15) ∧
      caseIForm.eval (-2) 15 = 7 ^ 2 ∧ caseIForm.eval 3 2 = 7 ^ 2 := by
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by norm_num, by norm_num, by decide, by decide, by decide, by decide,
    by decide, by decide, by norm_num, ?_, ?_⟩ <;> simp

/-! ### Half-reduced right neighbor transformations and discriminant-$8$ cycle -/

/-- Right-neighbor matrix $\mathbf{R}(t) = \begin{pmatrix} 0 & -1 \\ 1 & t \end{pmatrix}$ in
$\mathrm{SL}(2, \mathbb{Z})$. -/
def rightNeighborSL (t : ℤ) : SL(2, ℤ) :=
  ⟨Matrix.of ![![0, -1], ![1, t]], by simp [Matrix.det_fin_two]⟩

theorem rightNeighborSL_def (t : ℤ) :
    rightNeighborSL t = ⟨Matrix.of ![![0, -1], ![1, t]], by simp [Matrix.det_fin_two]⟩ := by rfl

@[simp, grind =]
theorem coe_rightNeighborSL (t : ℤ) :
    (rightNeighborSL t : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, t]] := by rfl

theorem rightNeighborSL_inv_eq (t : ℤ) :
    (rightNeighborSL t)⁻¹ =
      (⟨Matrix.of ![![t, 1], ![-1, 0]], by simp [Matrix.det_fin_two]⟩ : SL(2, ℤ)) := by
  ext i j
  rw [SpecialLinearGroup.coe_inv, coe_rightNeighborSL, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

@[grind =]
theorem coe_rightNeighborSL_inv (t : ℤ) :
    (((rightNeighborSL t)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![t, 1], ![-1, 0]] := by
  rw [rightNeighborSL_inv_eq]

/-- Right-neighbor transformation $\widetilde{F} = \mathbf{R}(t)^{-1} \bullet F$. -/
def rightNeighborForm (f : BinaryQuadraticForm ℤ) (t : ℤ) : BinaryQuadraticForm ℤ :=
  (rightNeighborSL t)⁻¹ • f

theorem rightNeighborForm_def (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    rightNeighborForm f t = (rightNeighborSL t)⁻¹ • f := by rfl

@[simp, grind =]
theorem rightNeighborForm_a (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).a = f.c := by
  rw [rightNeighborForm_def, smul_a, rightNeighborSL_inv_eq]; simp

@[simp, grind =]
theorem rightNeighborForm_b (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).b = -f.b + 2 * f.c * t := by
  rw [rightNeighborForm_def, smul_b, rightNeighborSL_inv_eq]; simp

@[simp, grind =]
theorem rightNeighborForm_c (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).c = f.a - f.b * t + f.c * t ^ 2 := by
  rw [rightNeighborForm_def, smul_c, rightNeighborSL_inv_eq]; simp

theorem rightNeighborForm_eq_mk (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    rightNeighborForm f t = ⟨f.c, -f.b + 2 * f.c * t, f.a - f.b * t + f.c * t ^ 2⟩ := by
  ext <;> simp

@[simp, grind =]
theorem discrim_rightNeighborForm (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).discrim = f.discrim := by
  rw [rightNeighborForm_def, discrim_smul]

@[simp, grind =]
theorem content_rightNeighborForm (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).content = f.content := by
  rw [rightNeighborForm_def, content_smul]

@[simp, grind =]
theorem isPrimitive_rightNeighborForm_iff (f : BinaryQuadraticForm ℤ) (t : ℤ) :
    (rightNeighborForm f t).IsPrimitive ↔ f.IsPrimitive := by
  rw [rightNeighborForm_def, isPrimitive_smul_iff]

@[simp, grind =]
theorem eval_rightNeighborForm (f : BinaryQuadraticForm ℤ) (t X Y : ℤ) :
    (rightNeighborForm f t).eval X Y = f.eval (-Y) (X + t * Y) := by
  rw [rightNeighborForm_eq_mk, eval_mk, eval_def]; ring

theorem eval_of_eval_rightNeighborForm (f : BinaryQuadraticForm ℤ) (t X Y : ℤ) :
    (rightNeighborForm f t).eval (t * X + Y) (-X) = f.eval X Y := by
  rw [eval_rightNeighborForm]; ring_nf

@[grind =]
theorem gcd_rightNeighbor_inv (t X Y : ℤ) :
    Int.gcd (t * X + Y) (-X) = Int.gcd X Y := by
  apply Nat.dvd_antisymm
  · rw [← Int.natCast_dvd_natCast]
    have h1 := Int.gcd_dvd_left (t * X + Y) (-X)
    have hX : ((Int.gcd (t * X + Y) (-X) : ℕ) : ℤ) ∣ X := dvd_neg.mp (Int.gcd_dvd_right _ _)
    exact Int.dvd_coe_gcd hX (by simpa using dvd_sub h1 (dvd_mul_of_dvd_right hX t))
  · rw [← Int.natCast_dvd_natCast]
    have hX := Int.gcd_dvd_left X Y
    have hY := Int.gcd_dvd_right X Y
    exact Int.dvd_coe_gcd (dvd_add (dvd_mul_of_dvd_right hX t) hY) (dvd_neg.mpr hX)

@[grind =]
theorem gcd_rightNeighbor_fwd (t X Y : ℤ) :
    Int.gcd (-Y) (X + t * Y) = Int.gcd X Y := by
  have h := gcd_rightNeighbor_inv t Y X
  rwa [Int.gcd_comm, add_comm (t * Y) X, Int.gcd_comm Y X] at h

private theorem int_sqrt_eight : Int.sqrt 8 = 2 := by
  have h1 : Int.sqrt 8 * Int.sqrt 8 ≤ 8 :=
    (Int.abs_le_sqrt (by norm_num)).1 (abs_of_nonneg (Int.sqrt_nonneg 8)).le
  have h2 := Int.lt_sqrt_add_one_mul_sqrt_add_one 8
  have h3 := Int.sqrt_nonneg 8
  nlinarith

/-- Ceiling square root $f(D) = \lceil \sqrt{D} \rceil$ of an integer discriminant $D$. -/
noncomputable def ceilSqrtDisc (D : ℤ) : ℤ := ⌈Real.sqrt (D : ℝ)⌉

theorem ceilSqrtDisc_def (D : ℤ) : ceilSqrtDisc D = ⌈Real.sqrt (D : ℝ)⌉ := by rfl

theorem ceilSqrtDisc_eq_sqrt_add_one {D : ℤ} (hpos : 0 < D) (hD : ¬ IsSquare D) :
    ceilSqrtDisc D = Int.sqrt D + 1 := by
  rw [ceilSqrtDisc_def, Int.ceil_eq_iff]
  set s := Int.sqrt D
  have hs_nn : 0 ≤ s := Int.sqrt_nonneg D
  have hs_ltR : (s : ℝ) ^ 2 < (D : ℝ) := by
    exact_mod_cast (show s ^ 2 < D by linarith [Int.sqrt_mul_sqrt_lt hD hpos.le])
  have hlt_s1R : (D : ℝ) < ((s : ℝ) + 1) ^ 2 := by
    exact_mod_cast (show D < (s + 1) ^ 2 by linarith [Int.lt_sqrt_add_one_mul_sqrt_add_one D])
  have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (D : ℝ) := Real.sqrt_nonneg _
  push_cast; constructor <;> nlinarith

@[simp, grind =]
theorem ceilSqrtDisc_eight : ceilSqrtDisc 8 = 3 := by
  rw [ceilSqrtDisc_eq_sqrt_add_one (by decide) not_isSquare_eight_int, int_sqrt_eight]; norm_num

/-- Half-reduced right-neighbor step parameter $t$ for $F = [a, b, c]$. -/
noncomputable def indefHalfReducedStepParam (f : BinaryQuadraticForm ℤ) : ℤ :=
  if 0 < f.c then
    ⌈((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * (f.c : ℝ)) - 1⌉
  else if f.c < 0 then
    ⌊1 - ((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * |(f.c : ℝ)|)⌋
  else 0

theorem indefHalfReducedStepParam_def (f : BinaryQuadraticForm ℤ) :
    indefHalfReducedStepParam f =
      if 0 < f.c then ⌈((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * (f.c : ℝ)) - 1⌉
      else if f.c < 0 then ⌊1 - ((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * |(f.c : ℝ)|)⌋
      else 0 := by rfl

theorem indefHalfReducedStepParam_of_pos {f : BinaryQuadraticForm ℤ} (hc : 0 < f.c) :
    indefHalfReducedStepParam f =
      ⌈((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * (f.c : ℝ)) - 1⌉ := by
  rw [indefHalfReducedStepParam_def, ite_eq_left_iff.mpr fun h ↦ (h hc).elim]

theorem indefHalfReducedStepParam_of_neg {f : BinaryQuadraticForm ℤ} (hc : f.c < 0) :
    indefHalfReducedStepParam f =
      ⌊1 - ((ceilSqrtDisc f.discrim + f.b : ℤ) : ℝ) / (2 * |(f.c : ℝ)|)⌋ := by
  rw [indefHalfReducedStepParam_def, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_left_iff.mpr fun h ↦ (h hc).elim]

theorem indefHalfReducedStepParam_eq_ediv {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim) :
    indefHalfReducedStepParam f = (Int.sqrt f.discrim + f.b) / (2 * f.c) := by
  have hc_ne : f.c ≠ 0 := c_ne_zero_of_not_isSquare_discrim hD
  have hceil := ceilSqrtDisc_eq_sqrt_add_one hpos hD
  set s := Int.sqrt f.discrim
  set q := (s + f.b) / (2 * f.c)
  set r := (s + f.b) % (2 * f.c)
  have hdiv := Int.mul_ediv_add_emod (s + f.b) (2 * f.c)
  have hr_nn : 0 ≤ r := Int.emod_nonneg (s + f.b) (by omega)
  have hr_abs := Int.emod_lt_abs (s + f.b) (show 2 * f.c ≠ 0 by omega)
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · rw [indefHalfReducedStepParam_of_neg hc_neg, hceil]
    set m : ℤ := -2 * f.c
    have hm_pos : 0 < m := by omega
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hr_lt : r < m := by
      have : r < -(2 * f.c) := by rwa [abs_of_neg (show 2 * f.c < 0 by omega)] at hr_abs
      omega
    have habs : 2 * |(f.c : ℝ)| = (m : ℝ) := by
      rw [abs_of_neg (by exact_mod_cast hc_neg : (f.c : ℝ) < 0)]; push_cast [m]; ring
    rw [habs, Int.floor_eq_iff]
    have hrel : (m : ℝ) * (1 - ((s + 1 + f.b : ℤ) : ℝ) / (m : ℝ)) =
        (m : ℝ) * (q : ℝ) + ((m : ℝ) - 1 - (r : ℝ)) := by
      have hdivR : (-(m : ℝ)) * (q : ℝ) + (r : ℝ) = (s : ℝ) + f.b := by
        exact_mod_cast (show (-m) * q + r = s + f.b by linarith)
      field_simp [hmR_pos.ne']; push_cast; linarith
    have hrR_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nn
    have hrR_le : (r : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (show r ≤ m - 1 by omega)
    exact ⟨(mul_le_mul_iff_right₀ hmR_pos).mp (by linarith),
      (mul_lt_mul_iff_right₀ hmR_pos).mp (by linarith)⟩
  · rw [indefHalfReducedStepParam_of_pos hc_pos, hceil, Int.ceil_eq_iff]
    set m : ℤ := 2 * f.c
    have hm_pos : 0 < m := by omega
    have hmR_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hr_lt : r < m := by rwa [abs_of_pos hm_pos] at hr_abs
    have h2c : 2 * (f.c : ℝ) = (m : ℝ) := by push_cast [m]; ring
    rw [h2c]
    have hrel : (m : ℝ) * (((s + 1 + f.b : ℤ) : ℝ) / (m : ℝ) - 1) =
        (m : ℝ) * (q : ℝ) + ((r : ℝ) + 1 - (m : ℝ)) := by
      have hdivR : (m : ℝ) * (q : ℝ) + (r : ℝ) = (s : ℝ) + f.b := by exact_mod_cast hdiv
      field_simp [hmR_pos.ne']; push_cast; linarith
    have hrR_nn : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_nn
    have hrR_le : (r : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast (show r ≤ m - 1 by omega)
    exact ⟨(mul_lt_mul_iff_right₀ hmR_pos).mp (by linarith),
      (mul_le_mul_iff_right₀ hmR_pos).mp (by linarith)⟩

theorem mem_Ioc_indefHalfReducedStepParam_iff {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim) (t : ℤ) :
    -f.b + 2 * f.c * t ∈ Set.Ioc (Int.sqrt f.discrim - 2 * |f.c|) (Int.sqrt f.discrim) ↔
      t = indefHalfReducedStepParam f := by
  have hc_ne : f.c ≠ 0 := c_ne_zero_of_not_isSquare_discrim hD
  rw [indefHalfReducedStepParam_eq_ediv hpos hD]
  set s := Int.sqrt f.discrim
  set q := (s + f.b) / (2 * f.c)
  have hdiv := Int.mul_ediv_add_emod (s + f.b) (2 * f.c)
  have hmem_q : -f.b + 2 * f.c * q ∈ Set.Ioc (s - 2 * |f.c|) s := by
    rw [show -f.b + 2 * f.c * q = s - (s + f.b) % (2 * f.c) by linarith, ← reductionStep_b]
    exact reductionStep_b_mem_Ioc hc_ne
  refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ hmem_q⟩
  rw [Set.mem_Ioc] at hmem hmem_q
  have hdiff : |2 * f.c * (t - q)| < 2 * |f.c| := abs_lt.mpr ⟨by linarith, by linarith⟩
  rw [mul_assoc, abs_mul, abs_mul, abs_two] at hdiff
  have hc_pos : 0 < |f.c| := abs_pos.mpr hc_ne
  have habs_tq : |t - q| < 1 := by nlinarith
  rw [abs_lt] at habs_tq
  omega

/-- Identification of the canonical half-reduced right neighbor with `f.reductionStep`. -/
theorem rightNeighborForm_indefHalfReducedStepParam {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim) :
    rightNeighborForm f (indefHalfReducedStepParam f) = f.reductionStep := by
  rw [indefHalfReducedStepParam_eq_ediv hpos hD]
  have hdiv := Int.mul_ediv_add_emod (Int.sqrt f.discrim + f.b) (2 * f.c)
  ext
  · rw [rightNeighborForm_a, reductionStep_a]
  · rw [rightNeighborForm_b, reductionStep_b]; linarith
  · rw [rightNeighborForm_c, reductionStep_c]; ring

/-- Iterated chain of right-neighbor transformations along a parameter list `ts`. -/
def rightNeighborChain (f : BinaryQuadraticForm ℤ) (ts : List ℤ) : BinaryQuadraticForm ℤ :=
  ts.foldl rightNeighborForm f

theorem rightNeighborChain_def (f : BinaryQuadraticForm ℤ) (ts : List ℤ) :
    rightNeighborChain f ts = ts.foldl rightNeighborForm f := by rfl

@[simp, grind =]
theorem rightNeighborChain_nil (f : BinaryQuadraticForm ℤ) : rightNeighborChain f [] = f := by rfl

@[simp, grind =]
theorem rightNeighborChain_cons (f : BinaryQuadraticForm ℤ) (t : ℤ) (ts : List ℤ) :
    rightNeighborChain f (t :: ts) = rightNeighborChain (rightNeighborForm f t) ts := by rfl

@[simp, grind =]
theorem rightNeighborChain_append (f : BinaryQuadraticForm ℤ) (ts₁ ts₂ : List ℤ) :
    rightNeighborChain f (ts₁ ++ ts₂) =
      rightNeighborChain (rightNeighborChain f ts₁) ts₂ := by
  rw [rightNeighborChain_def, rightNeighborChain_def, rightNeighborChain_def, List.foldl_append]

/-- Product $\mathbf{R}(t_1) \cdots \mathbf{R}(t_L) \in \mathrm{SL}(2, \mathbb{Z})$ along `ts`. -/
def rightNeighborProdSL (ts : List ℤ) : SL(2, ℤ) := (ts.map rightNeighborSL).prod

theorem rightNeighborProdSL_def (ts : List ℤ) :
    rightNeighborProdSL ts = (ts.map rightNeighborSL).prod := by rfl

@[simp, grind =] theorem rightNeighborProdSL_nil : rightNeighborProdSL [] = 1 := by rfl

@[simp, grind =]
theorem rightNeighborProdSL_cons (t : ℤ) (ts : List ℤ) :
    rightNeighborProdSL (t :: ts) = rightNeighborSL t * rightNeighborProdSL ts := by
  rw [rightNeighborProdSL_def, rightNeighborProdSL_def, List.map_cons, List.prod_cons]

@[simp, grind =]
theorem rightNeighborProdSL_append (ts₁ ts₂ : List ℤ) :
    rightNeighborProdSL (ts₁ ++ ts₂) = rightNeighborProdSL ts₁ * rightNeighborProdSL ts₂ := by
  rw [rightNeighborProdSL_def, rightNeighborProdSL_def, rightNeighborProdSL_def,
    List.map_append, List.prod_append]

theorem rightNeighborChain_eq_inv_smul (f : BinaryQuadraticForm ℤ) (ts : List ℤ) :
    rightNeighborChain f ts = (rightNeighborProdSL ts)⁻¹ • f := by
  induction ts generalizing f with
  | nil => simp
  | cons t ts ih =>
    rw [rightNeighborChain_cons, ih, rightNeighborProdSL_cons, mul_inv_rev, mul_smul,
      rightNeighborForm_def]

private theorem natAbs_reductionStep_c_lt {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim)
    (hnr : ¬ f.reductionStep.IsGaussReduced) :
    f.reductionStep.c.natAbs < f.c.natAbs := by
  have hc_ne : f.c ≠ 0 := c_ne_zero_of_not_isSquare_discrim hD
  have h4_le : f.discrim ≤ 4 * f.c ^ 2 := by
    by_contra! hlt; exact hnr (isGaussReduced_reductionStep_of_four_mul_sq_lt hD hlt)
  have h4_ne : f.discrim ≠ 4 * f.c ^ 2 := fun heq ↦ hD ⟨2 * f.c, by rw [heq]; ring⟩
  have h4_lt : f.discrim < 4 * |f.c| ^ 2 := by rw [sq_abs]; omega
  set s := Int.sqrt f.discrim
  have hs_nn : 0 ≤ s := Int.sqrt_nonneg f.discrim
  have hs_sq : s ^ 2 ≤ f.discrim := by linarith [Int.sqrt_mul_sqrt_lt hD hpos.le]
  obtain ⟨hb_gt, _⟩ := reductionStep_b_mem_Ioc hc_ne
  have hb_lt : s + f.reductionStep.b < 2 * |f.c| := by
    by_contra! hge; exact hnr ((isGaussReduced_reductionStep_iff hD).mpr hge)
  have habs_eq : 4 * |f.c| * |f.reductionStep.c| = |f.reductionStep.b ^ 2 - f.discrim| := by
    calc 4 * |f.c| * |f.reductionStep.c| = |4 * f.c * f.reductionStep.c| := by
          rw [abs_mul, abs_mul, abs_of_pos (by decide : (0 : ℤ) < 4)]
      _ = |f.reductionStep.b ^ 2 - f.discrim| := congrArg abs (four_mul_c_mul_reductionStep_c f)
  have hc_pos : 0 < |f.c| := abs_pos.mpr hc_ne
  have hprod_lt : 4 * |f.c| * |f.reductionStep.c| < 4 * |f.c| ^ 2 := by
    rw [habs_eq]
    rcases le_or_gt (f.reductionStep.b ^ 2) f.discrim with hle | hgt
    · rw [abs_of_nonpos (by linarith)]; nlinarith [sq_nonneg f.reductionStep.b]
    · rw [abs_of_pos (by linarith)]
      have : f.reductionStep.b ^ 2 < (2 * |f.c| - s) ^ 2 := by nlinarith
      nlinarith
  have habs_lt : |f.reductionStep.c| < |f.c| := by nlinarith
  zify; simpa only [Int.natCast_natAbs] using habs_lt

theorem exists_rightNeighborChain_isGaussReduced {f : BinaryQuadraticForm ℤ}
    (hpos : 0 < f.discrim) (hD : ¬ IsSquare f.discrim) :
    ∃ ts : List ℤ, (rightNeighborChain f ts).IsGaussReduced ∧ (¬ f.IsGaussReduced → ts ≠ []) := by
  suffices ∀ n : ℕ, ∀ g : BinaryQuadraticForm ℤ, g.c.natAbs ≤ n →
      0 < g.discrim → ¬ IsSquare g.discrim →
      ∃ ts : List ℤ, (rightNeighborChain g ts).IsGaussReduced ∧
        (¬ g.IsGaussReduced → ts ≠ []) from
    this f.c.natAbs f le_rfl hpos hD
  intro n; induction n with
  | zero =>
    intro g hg _ hDg
    exact (c_ne_zero_of_not_isSquare_discrim hDg (Int.natAbs_eq_zero.mp (Nat.le_zero.mp hg))).elim
  | succ n ih =>
    intro g hg hposg hDg
    by_cases hred : g.IsGaussReduced
    · exact ⟨[], hred, fun h ↦ (h hred).elim⟩
    · set t := indefHalfReducedStepParam g
      have hstep := rightNeighborForm_indefHalfReducedStepParam hposg hDg
      by_cases hred1 : g.reductionStep.IsGaussReduced
      · exact ⟨[t], by rw [rightNeighborChain_cons, rightNeighborChain_nil, hstep]; exact hred1,
          fun _ ↦ List.cons_ne_nil _ _⟩
      · have hlt := natAbs_reductionStep_c_lt hposg hDg hred1
        obtain ⟨ts, hts, _⟩ := ih g.reductionStep (by omega)
          (by rwa [discrim_reductionStep]) (by rwa [discrim_reductionStep])
        exact ⟨t :: ts, by rwa [rightNeighborChain_cons, hstep], fun _ ↦ List.cons_ne_nil _ _⟩

/-! ### Discriminant-$8$ Pell form, principal form, $2$-cycle, and automorphic matrices -/

/-- The Pell binary quadratic form $F_{\mathrm{Pell}} = [1, 0, -2] = X^2 - 2 Y^2$. -/
def pellForm2 : BinaryQuadraticForm ℤ := ⟨1, 0, -2⟩

theorem pellForm2_def : pellForm2 = ⟨1, 0, -2⟩ := by rfl

@[simp, grind =] theorem pellForm2_a : pellForm2.a = 1 := by rfl
@[simp, grind =] theorem pellForm2_b : pellForm2.b = 0 := by rfl
@[simp, grind =] theorem pellForm2_c : pellForm2.c = -2 := by rfl

@[simp, grind =]
theorem pellForm2_eval (X Y : ℤ) : pellForm2.eval X Y = X ^ 2 - 2 * Y ^ 2 := by
  rw [pellForm2_def, eval_mk]; ring

@[simp, grind =]
theorem discrim_pellForm2 : pellForm2.discrim = 8 := by
  rw [pellForm2_def, discrim_def, _root_.discrim]; norm_num

theorem isPrimitive_pellForm2 : pellForm2.IsPrimitive :=
  isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)

/-- The reduced principal indefinite form $F_p = [1, 2, -1]$ of discriminant $8$. -/
def principalIndefForm2 : BinaryQuadraticForm ℤ := ⟨1, 2, -1⟩

theorem principalIndefForm2_def : principalIndefForm2 = ⟨1, 2, -1⟩ := by rfl

@[simp, grind =] theorem principalIndefForm2_a : principalIndefForm2.a = 1 := by rfl
@[simp, grind =] theorem principalIndefForm2_b : principalIndefForm2.b = 2 := by rfl
@[simp, grind =] theorem principalIndefForm2_c : principalIndefForm2.c = -1 := by rfl

@[simp, grind =]
theorem principalIndefForm2_eval (X Y : ℤ) :
    principalIndefForm2.eval X Y = X ^ 2 + 2 * X * Y - Y ^ 2 := by
  rw [principalIndefForm2_def, eval_mk]; ring

@[simp, grind =]
theorem discrim_principalIndefForm2 : principalIndefForm2.discrim = 8 := by
  rw [principalIndefForm2_def, discrim_def, _root_.discrim]; norm_num

theorem isPrimitive_principalIndefForm2 : principalIndefForm2.IsPrimitive :=
  isPrimitive_of_linearCombination_eq_one _ 1 0 0 (by simp)

theorem isGaussReduced_principalIndefForm2 : principalIndefForm2.IsGaussReduced := by
  rw [isGaussReduced_iff]; simp

/-- The reduced partner form $F' = [-1, 2, 1]$ in the discriminant-$8$ $2$-cycle. -/
def partnerIndefForm2 : BinaryQuadraticForm ℤ := ⟨-1, 2, 1⟩

theorem partnerIndefForm2_def : partnerIndefForm2 = ⟨-1, 2, 1⟩ := by rfl

@[simp, grind =] theorem partnerIndefForm2_a : partnerIndefForm2.a = -1 := by rfl
@[simp, grind =] theorem partnerIndefForm2_b : partnerIndefForm2.b = 2 := by rfl
@[simp, grind =] theorem partnerIndefForm2_c : partnerIndefForm2.c = 1 := by rfl

@[simp, grind =]
theorem partnerIndefForm2_eval (X Y : ℤ) :
    partnerIndefForm2.eval X Y = -X ^ 2 + 2 * X * Y + Y ^ 2 := by
  rw [partnerIndefForm2_def, eval_mk]; ring

@[simp, grind =]
theorem discrim_partnerIndefForm2 : partnerIndefForm2.discrim = 8 := by
  rw [partnerIndefForm2_def, discrim_def, _root_.discrim]; norm_num

theorem isPrimitive_partnerIndefForm2 : partnerIndefForm2.IsPrimitive :=
  isPrimitive_of_linearCombination_eq_one _ 0 0 1 (by simp)

theorem isGaussReduced_partnerIndefForm2 : partnerIndefForm2.IsGaussReduced := by
  rw [isGaussReduced_iff]; simp

@[simp, grind =]
theorem indefHalfReducedStepParam_pellForm2 : indefHalfReducedStepParam pellForm2 = 0 := by
  rw [indefHalfReducedStepParam_eq_ediv (by simp) (by simpa using not_isSquare_eight_int),
    discrim_pellForm2, int_sqrt_eight]
  simp

@[simp, grind =]
theorem rightNeighborForm_pellForm2_zero : rightNeighborForm pellForm2 0 = ⟨-2, 0, 1⟩ := by
  ext <;> simp

@[simp, grind =]
theorem indefHalfReducedStepParam_neg_two_zero_one :
    indefHalfReducedStepParam ⟨-2, 0, 1⟩ = 1 := by
  have hd : (⟨-2, 0, 1⟩ : BinaryQuadraticForm ℤ).discrim = 8 := by
    rw [discrim_def, _root_.discrim]; norm_num
  rw [indefHalfReducedStepParam_eq_ediv (by omega) (by rw [hd]; exact not_isSquare_eight_int),
    hd, int_sqrt_eight]; norm_num

@[simp, grind =]
theorem rightNeighborForm_neg_two_zero_one_one :
    rightNeighborForm ⟨-2, 0, 1⟩ 1 = principalIndefForm2 := by ext <;> simp

/-- Transition matrix $\mathbf{B} = \mathbf{R}(0)\mathbf{R}(1) =
-\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{Z})$. -/
def matrixBSL : SL(2, ℤ) := rightNeighborSL 0 * rightNeighborSL 1

theorem matrixBSL_def : matrixBSL = rightNeighborSL 0 * rightNeighborSL 1 := by rfl

@[simp, grind =]
theorem coe_matrixBSL :
    (matrixBSL : Matrix (Fin 2) (Fin 2) ℤ) = -Matrix.of ![![1, 1], ![0, 1]] := by
  rw [matrixBSL_def, SpecialLinearGroup.coe_mul, coe_rightNeighborSL, coe_rightNeighborSL]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem coe_neg_matrixBSL :
    ((-matrixBSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 1], ![0, 1]] := by
  rw [SpecialLinearGroup.coe_neg, coe_matrixBSL, neg_neg]

@[grind =]
theorem coe_matrixBSL_inv :
    ((matrixBSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -Matrix.of ![![1, -1], ![0, 1]] := by
  rw [SpecialLinearGroup.coe_inv, coe_matrixBSL, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem matrixBSL_inv_smul_pellForm2 : matrixBSL⁻¹ • pellForm2 = principalIndefForm2 := by
  rw [matrixBSL_def, mul_inv_rev, mul_smul, ← rightNeighborForm_def pellForm2,
    rightNeighborForm_pellForm2_zero, ← rightNeighborForm_def,
    rightNeighborForm_neg_two_zero_one_one]

@[simp, grind =]
theorem matrixBSL_smul_principalIndefForm2 : matrixBSL • principalIndefForm2 = pellForm2 := by
  rw [← matrixBSL_inv_smul_pellForm2, smul_inv_smul]

@[simp, grind =]
theorem indefHalfReducedStepParam_principalIndefForm2 :
    indefHalfReducedStepParam principalIndefForm2 = -2 := by
  rw [indefHalfReducedStepParam_eq_ediv (by simp) (by simpa using not_isSquare_eight_int),
    discrim_principalIndefForm2, int_sqrt_eight]
  simp

@[simp, grind =]
theorem rightNeighborForm_principalIndefForm2 :
    rightNeighborForm principalIndefForm2 (-2) = partnerIndefForm2 := by ext <;> simp

@[simp, grind =]
theorem indefHalfReducedStepParam_partnerIndefForm2 :
    indefHalfReducedStepParam partnerIndefForm2 = 2 := by
  rw [indefHalfReducedStepParam_eq_ediv (by simp) (by simpa using not_isSquare_eight_int),
    discrim_partnerIndefForm2, int_sqrt_eight]
  simp

@[simp, grind =]
theorem rightNeighborForm_partnerIndefForm2 :
    rightNeighborForm partnerIndefForm2 2 = principalIndefForm2 := by ext <;> simp

/-- The Gauss-reduced forms of discriminant $8$ form the $2$-cycle $\{[1, 2, -1], [-1, 2, 1]\}$. -/
theorem gaussReducedForms_eight :
    gaussReducedForms 8 = {principalIndefForm2, partnerIndefForm2} := by
  ext f
  rw [mem_gaussReducedForms, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hred⟩
    rw [discrim_def, _root_.discrim] at hd
    rw [isGaussReduced_iff] at hred
    obtain ⟨hac, habs⟩ := hred
    have hb_pos : 0 < f.b := (abs_nonneg _).trans_lt habs
    have hb_sq : f.b ^ 2 ≤ 4 := by nlinarith [show f.a * f.c ≤ -1 by omega]
    have hb_le : f.b ≤ 2 := by nlinarith
    have hb2 : f.b = 2 := by
      rcases (by omega : f.b = 1 ∨ f.b = 2) with hb1 | hb2
      · rw [hb1] at hd
        have : 4 * (f.a * f.c) = -7 := by linarith
        omega
      · exact hb2
    have hac_eq : f.a * f.c = -1 := by rw [hb2] at hd; linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one hac_eq with ha1 | ha_neg1
    · left; ext
      · exact ha1
      · exact hb2
      · rw [ha1, one_mul] at hac_eq; exact hac_eq
    · right; ext
      · exact ha_neg1
      · exact hb2
      · rw [ha_neg1, neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at hac_eq; exact hac_eq
  · rintro (rfl | rfl)
    · exact ⟨discrim_principalIndefForm2, isGaussReduced_principalIndefForm2⟩
    · exact ⟨discrim_partnerIndefForm2, isGaussReduced_partnerIndefForm2⟩

theorem exists_rightNeighborChain_principalIndefForm2 {f : BinaryQuadraticForm ℤ}
    (hD : f.discrim = 8) :
    ∃ ts : List ℤ, rightNeighborChain f ts = principalIndefForm2 ∧
      (f ≠ principalIndefForm2 → ts ≠ []) := by
  obtain ⟨ts, hred, _⟩ := exists_rightNeighborChain_isGaussReduced
    (by omega : 0 < f.discrim) (by rw [hD]; exact not_isSquare_eight_int)
  have hdisc_ts : (rightNeighborChain f ts).discrim = 8 := by
    rw [rightNeighborChain_eq_inv_smul, discrim_smul, hD]
  have hmem : rightNeighborChain f ts ∈ gaussReducedForms 8 :=
    mem_gaussReducedForms.mpr ⟨hdisc_ts, hred⟩
  rw [gaussReducedForms_eight, Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with hp | hpart
  · exact ⟨ts, hp, fun hne_p hnil ↦ hne_p (by rwa [hnil, rightNeighborChain_nil] at hp)⟩
  · refine ⟨ts ++ [2], ?_, fun _ ↦ List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)⟩
    rw [rightNeighborChain_append, hpart, rightNeighborChain_cons, rightNeighborChain_nil,
      rightNeighborForm_partnerIndefForm2]

/-- Automorphic matrix $\mathbf{Auto} = \mathbf{R}(-2)\mathbf{R}(2) =
-\begin{pmatrix} 1 & 2 \\ 2 & 5 \end{pmatrix}$ of the discriminant-$8$ principal $2$-cycle. -/
def matrixAutoSL : SL(2, ℤ) := rightNeighborSL (-2) * rightNeighborSL 2

theorem matrixAutoSL_def : matrixAutoSL = rightNeighborSL (-2) * rightNeighborSL 2 := by rfl

@[simp, grind =]
theorem coe_matrixAutoSL :
    (matrixAutoSL : Matrix (Fin 2) (Fin 2) ℤ) = -Matrix.of ![![1, 2], ![2, 5]] := by
  rw [matrixAutoSL_def, SpecialLinearGroup.coe_mul, coe_rightNeighborSL, coe_rightNeighborSL]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem coe_neg_matrixAutoSL :
    ((-matrixAutoSL : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 2], ![2, 5]] := by
  rw [SpecialLinearGroup.coe_neg, coe_matrixAutoSL, neg_neg]

@[grind =]
theorem coe_matrixAutoSL_inv :
    ((matrixAutoSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      -Matrix.of ![![5, -2], ![-2, 1]] := by
  rw [SpecialLinearGroup.coe_inv, coe_matrixAutoSL, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem coe_neg_matrixAutoSL_inv :
    (((-matrixAutoSL)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![5, -2], ![-2, 1]] := by
  rw [SpecialLinearGroup.coe_inv, coe_neg_matrixAutoSL, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem matrixAutoSL_smul_principalIndefForm2 :
    matrixAutoSL • principalIndefForm2 = principalIndefForm2 := by
  have hinv : matrixAutoSL⁻¹ • principalIndefForm2 = principalIndefForm2 := by
    rw [matrixAutoSL_def, mul_inv_rev, mul_smul, ← rightNeighborForm_def principalIndefForm2,
      rightNeighborForm_principalIndefForm2, ← rightNeighborForm_def,
      rightNeighborForm_partnerIndefForm2]
  simpa using (congrArg (matrixAutoSL • ·) hinv).symm

@[simp, grind =]
theorem neg_matrixAutoSL_smul_principalIndefForm2 :
    (-matrixAutoSL) • principalIndefForm2 = principalIndefForm2 := by
  ext <;> simp [smul_a, smul_b, smul_c]

/-- Conjugated Pell automorphic matrix $\mathbf{Auto}' =
\mathbf{B}(-\mathbf{Auto})\mathbf{B}^{-1} = \begin{pmatrix} 3 & 4 \\ 2 & 3 \end{pmatrix}$. -/
def matrixAutoPrimeSL : SL(2, ℤ) := matrixBSL * (-matrixAutoSL) * matrixBSL⁻¹

theorem matrixAutoPrimeSL_def :
    matrixAutoPrimeSL = matrixBSL * (-matrixAutoSL) * matrixBSL⁻¹ := by rfl

@[simp, grind =]
theorem coe_matrixAutoPrimeSL :
    (matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![3, 4], ![2, 3]] := by
  rw [matrixAutoPrimeSL_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    coe_matrixBSL, coe_neg_matrixAutoSL, coe_matrixBSL_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

@[grind =]
theorem coe_matrixAutoPrimeSL_inv :
    ((matrixAutoPrimeSL⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![3, -4], ![-2, 3]] := by
  rw [SpecialLinearGroup.coe_inv, coe_matrixAutoPrimeSL, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem matrixAutoPrimeSL_smul_pellForm2 : matrixAutoPrimeSL • pellForm2 = pellForm2 := by
  rw [matrixAutoPrimeSL_def, mul_smul, mul_smul, matrixBSL_inv_smul_pellForm2,
    neg_matrixAutoSL_smul_principalIndefForm2, matrixBSL_smul_principalIndefForm2]

theorem pellForm2_eval_matrixAutoPrime (X Y : ℤ) :
    pellForm2.eval (((matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 0)
      (((matrixAutoPrimeSL : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![X, Y]) 1) = pellForm2.eval X Y ∧
      (3 * X + 4 * Y) ^ 2 - 2 * (2 * X + 3 * Y) ^ 2 = X ^ 2 - 2 * Y ^ 2 := by
  rw [coe_matrixAutoPrimeSL, pellForm2_eval, pellForm2_eval]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact ⟨by ring, by ring⟩

/-! ### Generalized Pell recurrences and Chebyshev $S(n, 6)$ matrix power formulas -/

/-- General $2 \times 2$ Pell automorphic matrix
$\begin{pmatrix} u_0 & D v_0 \\ v_0 & u_0 \end{pmatrix}$. -/
def pellAutoPrimeMatrix (D u₀ v₀ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![u₀, D * v₀], ![v₀, u₀]]

theorem pellAutoPrimeMatrix_def (D u₀ v₀ : ℤ) :
    pellAutoPrimeMatrix D u₀ v₀ = Matrix.of ![![u₀, D * v₀], ![v₀, u₀]] := by rfl

@[simp, grind =]
theorem pellAutoPrimeMatrix_apply_00 (D u₀ v₀ : ℤ) : pellAutoPrimeMatrix D u₀ v₀ 0 0 = u₀ := by rfl

@[simp, grind =]
theorem pellAutoPrimeMatrix_apply_01 (D u₀ v₀ : ℤ) :
    pellAutoPrimeMatrix D u₀ v₀ 0 1 = D * v₀ := by rfl

@[simp, grind =]
theorem pellAutoPrimeMatrix_apply_10 (D u₀ v₀ : ℤ) : pellAutoPrimeMatrix D u₀ v₀ 1 0 = v₀ := by rfl

@[simp, grind =]
theorem pellAutoPrimeMatrix_apply_11 (D u₀ v₀ : ℤ) : pellAutoPrimeMatrix D u₀ v₀ 1 1 = u₀ := by rfl

@[simp, grind =]
theorem det_pellAutoPrimeMatrix (D u₀ v₀ : ℤ) :
    (pellAutoPrimeMatrix D u₀ v₀).det = u₀ ^ 2 - D * v₀ ^ 2 := by
  rw [pellAutoPrimeMatrix_def, Matrix.det_fin_two]; simp; ring

theorem pellAutoPrimeMatrix_mul (D u₁ v₁ u₂ v₂ : ℤ) :
    pellAutoPrimeMatrix D u₁ v₁ * pellAutoPrimeMatrix D u₂ v₂ =
      pellAutoPrimeMatrix D (u₁ * u₂ + D * (v₁ * v₂)) (u₁ * v₂ + v₁ * u₂) := by
  rw [pellAutoPrimeMatrix_def, pellAutoPrimeMatrix_def, pellAutoPrimeMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- General Pell automorphic element $\mathbf{Auto}'(D) \in \mathrm{SL}(2, \mathbb{Z})$ attached to
a unit $(u_0, v_0)$ with $u_0^2 - D v_0^2 = 1$. -/
def pellAutoPrimeSL (D u₀ v₀ : ℤ) (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) : SL(2, ℤ) :=
  ⟨pellAutoPrimeMatrix D u₀ v₀, by rw [det_pellAutoPrimeMatrix, h]⟩

theorem pellAutoPrimeSL_def (D u₀ v₀ : ℤ) (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) :
    pellAutoPrimeSL D u₀ v₀ h =
      ⟨pellAutoPrimeMatrix D u₀ v₀, by rw [det_pellAutoPrimeMatrix, h]⟩ := by rfl

@[simp, grind =]
theorem coe_pellAutoPrimeSL (D u₀ v₀ : ℤ) (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) :
    (pellAutoPrimeSL D u₀ v₀ h : Matrix (Fin 2) (Fin 2) ℤ) = pellAutoPrimeMatrix D u₀ v₀ := by rfl

theorem pellAutoPrimeSL_inv_eq (D u₀ v₀ : ℤ) (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) :
    (pellAutoPrimeSL D u₀ v₀ h)⁻¹ = pellAutoPrimeSL D u₀ (-v₀) (by linear_combination h) := by
  ext i j
  rw [SpecialLinearGroup.coe_inv, coe_pellAutoPrimeSL, coe_pellAutoPrimeSL,
    pellAutoPrimeMatrix_def, pellAutoPrimeMatrix_def, Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp

@[grind =]
theorem coe_pellAutoPrimeSL_inv (D u₀ v₀ : ℤ) (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) :
    (((pellAutoPrimeSL D u₀ v₀ h)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      pellAutoPrimeMatrix D u₀ (-v₀) := by
  rw [pellAutoPrimeSL_inv_eq, coe_pellAutoPrimeSL]

theorem pellAutoPrime_quad_invariant {D u₀ v₀ : ℤ} (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) (X Y : ℤ) :
    (u₀ * X + D * v₀ * Y) ^ 2 - D * (v₀ * X + u₀ * Y) ^ 2 = X ^ 2 - D * Y ^ 2 := by
  linear_combination (X ^ 2 - D * Y ^ 2) * h

@[simp, grind =]
theorem pellAutoPrimeSL_smul {D u₀ v₀ : ℤ} (h : u₀ ^ 2 - D * v₀ ^ 2 = 1) :
    pellAutoPrimeSL D u₀ v₀ h • (⟨1, 0, -D⟩ : BinaryQuadraticForm ℤ) = ⟨1, 0, -D⟩ := by
  ext
  · simp only [smul_a]; change 1 * u₀ ^ 2 - 0 * v₀ * u₀ + -D * v₀ ^ 2 = 1; linarith
  · simp only [smul_b]
    change 0 * (u₀ * u₀ + D * v₀ * v₀) - 2 * 1 * (D * v₀) * u₀ - 2 * -D * u₀ * v₀ = 0; ring
  · simp only [smul_c]; change 1 * (D * v₀) ^ 2 - 0 * u₀ * (D * v₀) + -D * u₀ ^ 2 = -D
    linear_combination -D * h

theorem pellAutoPrimeSL_two_three_two :
    pellAutoPrimeSL 2 3 2 (by norm_num) = matrixAutoPrimeSL := by
  ext i j
  rw [coe_pellAutoPrimeSL, coe_matrixAutoPrimeSL, pellAutoPrimeMatrix_def]
  fin_cases i <;> fin_cases j <;> simp

theorem coe_pellAutoPrimeSL_zpow_solution {D : ℤ} (a : Pell.Solution₁ D) (n : ℤ) :
    ((pellAutoPrimeSL D a.x a.y a.prop ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      pellAutoPrimeMatrix D (a ^ n).x (a ^ n).y := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [zpow_add_one, zpow_add_one, SpecialLinearGroup.coe_mul, ih, coe_pellAutoPrimeSL,
      pellAutoPrimeMatrix_mul, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
    rw [hsub, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, SpecialLinearGroup.coe_mul, ih,
      coe_pellAutoPrimeSL_inv, pellAutoPrimeMatrix_mul, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul,
      Pell.Solution₁.x_inv, Pell.Solution₁.y_inv]

theorem pellAutoPrimeSL_zpow_step_pos {D u₀ v₀ : ℤ} (h : u₀ ^ 2 - D * v₀ ^ 2 = 1)
    (v₀_vec : Fin 2 → ℤ) (i : ℤ) :
    ((pellAutoPrimeSL D u₀ v₀ h ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v₀_vec =
      pellAutoPrimeMatrix D u₀ v₀ *ᵥ
        (((pellAutoPrimeSL D u₀ v₀ h ^ (i - 1) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
          v₀_vec) := by
  have hpow : pellAutoPrimeSL D u₀ v₀ h ^ i =
      pellAutoPrimeSL D u₀ v₀ h * pellAutoPrimeSL D u₀ v₀ h ^ (i - 1) := by
    conv_lhs => rw [show i = 1 + (i - 1) by ring, zpow_add, zpow_one]
  rw [hpow, SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec, coe_pellAutoPrimeSL]

theorem pellAutoPrimeSL_zpow_step_neg {D u₀ v₀ : ℤ} (h : u₀ ^ 2 - D * v₀ ^ 2 = 1)
    (v₀_vec : Fin 2 → ℤ) (m : ℤ) :
    ((pellAutoPrimeSL D u₀ v₀ h ^ (-m) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v₀_vec =
      pellAutoPrimeMatrix D u₀ (-v₀) *ᵥ
        (((pellAutoPrimeSL D u₀ v₀ h ^ (-(m - 1)) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
          v₀_vec) := by
  have hpow : pellAutoPrimeSL D u₀ v₀ h ^ (-m) =
      (pellAutoPrimeSL D u₀ v₀ h)⁻¹ * pellAutoPrimeSL D u₀ v₀ h ^ (-(m - 1)) := by
    conv_lhs => rw [show -m = -1 + -(m - 1) by ring, zpow_add, zpow_neg_one]
  rw [hpow, SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec, coe_pellAutoPrimeSL_inv]

theorem conj_zpow_mulVec_eq (B A : SL(2, ℤ)) (w : Fin 2 → ℤ) (i : ℤ) :
    ((B * (-A) ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w =
      (((B * (-A) * B⁻¹) ^ i : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
        ((B : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ w) := by
  have hconj : B * (-A) ^ i = (B * (-A) * B⁻¹) ^ i * B := by
    have h1 : (B * (-A) * B⁻¹) ^ i = B * (-A) ^ i * B⁻¹ := by
      simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj B) (-A) i).symm
    rw [h1, mul_assoc, inv_mul_cancel, mul_one]
  rw [hconj, SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Evaluation $S(n, 6)$ of the Chebyshev polynomial `Polynomial.Chebyshev.S ℤ n` at $x = 6$. -/
noncomputable def chebyshevS6 (n : ℤ) : ℤ := (Polynomial.Chebyshev.S ℤ n).eval 6

theorem chebyshevS6_def (n : ℤ) : chebyshevS6 n = (Polynomial.Chebyshev.S ℤ n).eval 6 := by rfl

@[simp, grind =]
theorem chebyshevS6_neg_two : chebyshevS6 (-2) = -1 := by
  rw [chebyshevS6_def, Polynomial.Chebyshev.S_neg_two]; simp

@[simp, grind =]
theorem chebyshevS6_neg_one : chebyshevS6 (-1) = 0 := by
  rw [chebyshevS6_def, Polynomial.Chebyshev.S_neg_one, Polynomial.eval_zero]

@[simp, grind =]
theorem chebyshevS6_zero : chebyshevS6 0 = 1 := by
  rw [chebyshevS6_def, Polynomial.Chebyshev.S_zero, Polynomial.eval_one]

@[simp, grind =]
theorem chebyshevS6_one : chebyshevS6 1 = 6 := by
  rw [chebyshevS6_def, Polynomial.Chebyshev.S_one, Polynomial.eval_X]

theorem chebyshevS6_two : chebyshevS6 2 = 35 := by
  rw [chebyshevS6_def, Polynomial.Chebyshev.S_two]; simp

theorem chebyshevS6_eq (n : ℤ) :
    chebyshevS6 n = 6 * chebyshevS6 (n - 1) - chebyshevS6 (n - 2) := by
  rw [chebyshevS6_def, chebyshevS6_def, chebyshevS6_def, Polynomial.Chebyshev.S_eq]; simp

theorem chebyshevS6_add_one (n : ℤ) :
    chebyshevS6 (n + 1) = 6 * chebyshevS6 n - chebyshevS6 (n - 1) := by
  have h1 : n + 1 - 1 = n := by ring
  have h2 : n + 1 - 2 = n - 1 := by ring
  simpa [h1, h2] using chebyshevS6_eq (n + 1)

theorem chebyshevS6_add_two (n : ℤ) :
    chebyshevS6 (n + 2) = 6 * chebyshevS6 (n + 1) - chebyshevS6 n := by
  rw [chebyshevS6_def, chebyshevS6_def, chebyshevS6_def, Polynomial.Chebyshev.S_add_two]; simp

theorem chebyshevS6_neg (n : ℤ) : chebyshevS6 (-n) = -chebyshevS6 (n - 2) := by
  rw [chebyshevS6_def, chebyshevS6_def, Polynomial.Chebyshev.S_neg, Polynomial.eval_neg]

private theorem chebyshevS6_nat_pos_and_step (k : ℕ) :
    0 < chebyshevS6 k ∧ 5 * chebyshevS6 k < chebyshevS6 ((k : ℤ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨hpos, hlt⟩ := ih
    have hpos1 : 0 < chebyshevS6 ((k : ℤ) + 1) := by linarith
    refine ⟨by simpa [Nat.cast_add, Nat.cast_one] using hpos1, ?_⟩
    have hrec := chebyshevS6_add_two k
    push_cast
    rw [show (k : ℤ) + 1 + 1 = (k : ℤ) + 2 by ring]
    linarith

theorem chebyshevS6_pos_of_nonneg {n : ℤ} (hn : 0 ≤ n) : 0 < chebyshevS6 n := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  exact (chebyshevS6_nat_pos_and_step k).1

/-- Strict monotonicity of $n \mapsto S(n, 6)$ across $\mathbb{Z}$. -/
theorem chebyshevS6_strictMono : StrictMono chebyshevS6 := by
  refine strictMono_int_of_lt_succ fun n ↦ ?_
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have ⟨hpos, hlt⟩ := chebyshevS6_nat_pos_and_step k; linarith
  · rcases eq_or_lt_of_le (by omega : n ≤ -1) with rfl | hn_lt
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
      have h1 : chebyshevS6 (-((k : ℤ) + 2)) = -chebyshevS6 k := by
        simpa [sub_eq_add_neg, add_assoc] using chebyshevS6_neg ((k : ℤ) + 2)
      have h2 : chebyshevS6 (-((k : ℤ) + 2) + 1) = -chebyshevS6 ((k : ℤ) - 1) := by
        have := chebyshevS6_neg ((k : ℤ) + 1)
        rwa [show -((k : ℤ) + 1) = -((k : ℤ) + 2) + 1 by ring,
          show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring] at this
      rw [h1, h2]
      rcases k with _ | k
      · simp
      · have ⟨hpos, hlt⟩ := chebyshevS6_nat_pos_and_step k
        rw [show ((k + 1 : ℕ) : ℤ) - 1 = k by omega]; push_cast; linarith

theorem chebyshevS6_ne_pred (n : ℤ) : chebyshevS6 n ≠ chebyshevS6 (n - 1) :=
  (chebyshevS6_strictMono (by omega : n - 1 < n)).ne'

/-- Closed-form Chebyshev expression for $(-\mathbf{Auto})^n$ for all $n \in \mathbb{Z}$. -/
theorem coe_neg_matrixAutoSL_zpow (n : ℤ) :
    (((-matrixAutoSL) ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![chebyshevS6 (n - 1) - chebyshevS6 (n - 2), 2 * chebyshevS6 (n - 1)],
        ![2 * chebyshevS6 (n - 1), chebyshevS6 n - chebyshevS6 (n - 1)]] := by
  induction n using Int.induction_on with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [zpow_add_one, SpecialLinearGroup.coe_mul, ih, coe_neg_matrixAutoSL]
    have hrec1 := chebyshevS6_eq k
    have hrec2 := chebyshevS6_add_one k
    rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 - 2 = (k : ℤ) - 1 by ring]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  | pred k ih =>
    have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
    rw [hsub, zpow_add, zpow_neg_one, SpecialLinearGroup.coe_mul, ih, coe_neg_matrixAutoSL_inv]
    have hrec1 := chebyshevS6_eq (-(k : ℤ))
    have hrec2 : chebyshevS6 (-(k : ℤ) - 1) =
        6 * chebyshevS6 (-(k : ℤ) - 2) - chebyshevS6 (-(k : ℤ) - 3) := by
      have h := chebyshevS6_eq (-(k : ℤ) - 1)
      rwa [show -(k : ℤ) - 1 - 1 = -(k : ℤ) - 2 by ring,
        show -(k : ℤ) - 1 - 2 = -(k : ℤ) - 3 by ring] at h
    rw [show -(k : ℤ) + -1 - 1 = -(k : ℤ) - 2 by ring,
      show -(k : ℤ) + -1 - 2 = -(k : ℤ) - 3 by ring,
      show -(k : ℤ) + -1 = -(k : ℤ) - 1 by ring]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

theorem three_mul_chebyshevS6_sub_eq (n : ℤ) :
    3 * chebyshevS6 (n - 1) - chebyshevS6 (n - 2) = chebyshevS6 n - 3 * chebyshevS6 (n - 1) := by
  linarith [chebyshevS6_eq n]

/-- Closed-form Chebyshev expression for $(-\mathbf{B})(-\mathbf{Auto})^n$ for all
$n \in \mathbb{Z}$. -/
theorem coe_neg_matrixBSL_mul_neg_matrixAutoSL_zpow (n : ℤ) :
    (((-matrixBSL) * (-matrixAutoSL) ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![3 * chebyshevS6 (n - 1) - chebyshevS6 (n - 2),
          chebyshevS6 (n - 1) + chebyshevS6 n],
        ![2 * chebyshevS6 (n - 1), chebyshevS6 n - chebyshevS6 (n - 1)]] := by
  rw [SpecialLinearGroup.coe_mul, coe_neg_matrixBSL, coe_neg_matrixAutoSL_zpow]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Repaired Chebyshev power formula for $(\mathbf{Auto}')^n$ for all $n \in \mathbb{Z}$, with
off-diagonal entries $4 S(n - 1, 6)$ and $2 S(n - 1, 6)$. -/
theorem coe_matrixAutoPrimeSL_zpow (n : ℤ) :
    ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![chebyshevS6 n - 3 * chebyshevS6 (n - 1), 4 * chebyshevS6 (n - 1)],
        ![2 * chebyshevS6 (n - 1), chebyshevS6 n - 3 * chebyshevS6 (n - 1)]] := by
  have hprime : matrixAutoPrimeSL = (-matrixBSL) * (-matrixAutoSL) * (-matrixBSL)⁻¹ := by
    have hinv : (-matrixBSL)⁻¹ = -matrixBSL⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])
    rw [matrixAutoPrimeSL_def, hinv]
    simp [mul_neg, neg_mul]
  have hconj : matrixAutoPrimeSL ^ n = (-matrixBSL) * (-matrixAutoSL) ^ n * (-matrixBSL)⁻¹ := by
    rw [hprime]
    simpa [MulAut.conj_apply] using (map_zpow (MulAut.conj (-matrixBSL)) (-matrixAutoSL) n).symm
  rw [hconj, SpecialLinearGroup.coe_mul, coe_neg_matrixBSL_mul_neg_matrixAutoSL_zpow,
    SpecialLinearGroup.coe_inv, coe_neg_matrixBSL, Matrix.adjugate_fin_two]
  have hrec := chebyshevS6_eq n
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- Counterexample at $n = 1$ to the literal off-diagonal index $n$ in $(\mathbf{Auto}')^n$. -/
theorem coe_matrixAutoPrimeSL_pow_one_ne_literal :
    let M_lit : Matrix (Fin 2) (Fin 2) ℤ :=
      Matrix.of ![![chebyshevS6 1 - 3 * chebyshevS6 0, 4 * chebyshevS6 1],
        ![2 * chebyshevS6 1, chebyshevS6 1 - 3 * chebyshevS6 0]]
    M_lit = Matrix.of ![![3, 24], ![12, 3]] ∧ M_lit.det = -279 ∧
      ((matrixAutoPrimeSL ^ (1 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠ M_lit := by
  dsimp only
  have hM : Matrix.of ![![chebyshevS6 1 - 3 * chebyshevS6 0, 4 * chebyshevS6 1],
      ![2 * chebyshevS6 1, chebyshevS6 1 - 3 * chebyshevS6 0]] =
      Matrix.of ![![3, 24], ![12, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨hM, by rw [hM, Matrix.det_fin_two]; norm_num, ?_⟩
  rw [hM, zpow_one, coe_matrixAutoPrimeSL]
  intro heq
  have := congr_fun (congr_fun heq 0) 1
  simp at this

theorem coe_matrixAutoPrimeSL_zpow_ne_literal (n : ℤ) :
    ((matrixAutoPrimeSL ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≠
      Matrix.of ![![chebyshevS6 n - 3 * chebyshevS6 (n - 1), 4 * chebyshevS6 n],
        ![2 * chebyshevS6 n, chebyshevS6 n - 3 * chebyshevS6 (n - 1)]] := by
  rw [coe_matrixAutoPrimeSL_zpow]
  intro heq
  have h10 := congr_fun (congr_fun heq 1) 0
  simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.cons_val_fin_one] at h10
  exact chebyshevS6_ne_pred n (by linarith)

end Papers.arxiv_2503_08631

end
