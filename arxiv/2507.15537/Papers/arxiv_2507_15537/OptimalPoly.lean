module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Sünderhauf, Zalán Németh, Adnaan
   Walayat, Andrew Patterson, Bjorn K. Berntson, "Matrix inversion polynomials for the quantum
   singular value transformation", arXiv:2507.15537, https://arxiv.org/abs/2507.15537. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2507_15537.BernsteinOptimality

import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Polynomial

/-!
# Optimal Matrix Inversion Polynomials for QSVT

Formalization of Theorem 1 (`thm:maintext`, Section 2.1), the degree formula and asymptotic
scaling (Eq. (8)), the numerically stable scaled recurrence (Eqs. (9)–(13)), and Propositions
A.1 (`thm:main`), A.3 (`prop:L1L2`), A.4 (`prop:ascheby`), and A.5 (`cor:Lna`) from
Sünderhauf, Németh, Walayat, Patterson, and Berntson, *Matrix inversion polynomials for the
quantum singular value transformation* (`arXiv:2507.15537`).

## Main definitions

* `Papers.arxiv_2507_15537.specAlpha`, `Papers.arxiv_2507_15537.specBeta`: the `N = 2`
  specialization `α₁ = (a² + 1) / (a² - 1)`, `α₂ = ∞`, `β₁ = (a - 1) / (a + 1)`, `β₂ = 0`.
* `Papers.arxiv_2507_15537.chebLPoly`: the Chebyshev polynomial combination
  `L_n(x; a) = 2^{-(n-1)} (T_n(x) + ((1 - a) / (1 + a)) T_{n-1}(x))`.
* `Papers.arxiv_2507_15537.alphaParam` and `Papers.arxiv_2507_15537.scaledLPoly`: the
  scaled recurrence polynomials `ℒ_n(x; a) = L_n(x; a) / α(a)^n`.
* `Papers.arxiv_2507_15537.optError`: the optimal uniform error
  `ε_{2n-1}(a) = (1 - a)^n / (a (1 + a)^{n-1})`.
* `Papers.arxiv_2507_15537.optInvPoly`: the optimal odd matrix inversion polynomial
  `P_{2n-1}(x; a) ∈ ℝ[X]` of degree `2n - 1`.

## Main results

* `Papers.arxiv_2507_15537.spec_bernsteinLPoly_eq_chebLPoly` and
  `Papers.arxiv_2507_15537.spec_bernsteinL_eq_chebLPoly`: Proposition A.4 (`prop:ascheby`).
* `Papers.arxiv_2507_15537.chebLPoly_one`, `Papers.arxiv_2507_15537.chebLPoly_two`,
  `Papers.arxiv_2507_15537.spec_bernsteinL_one`, and
  `Papers.arxiv_2507_15537.spec_bernsteinL_two`: Proposition A.3 (`prop:L1L2`).
* `Papers.arxiv_2507_15537.chebLPoly_eval_pole` and
  `Papers.arxiv_2507_15537.chebLPoly_eval_pole_eq_alphaParam`: Proposition A.5 (`cor:Lna`)
  and Eq. (13) (`eq:L denominator`).
* `Papers.arxiv_2507_15537.scaledLPoly_recurrence`, `Papers.arxiv_2507_15537.scaledLPoly_one`,
  `Papers.arxiv_2507_15537.scaledLPoly_two`, and
  `Papers.arxiv_2507_15537.optInvPoly_eval_via_scaledLPoly`: Section 2.1 Eqs. (9)–(12).
* `Papers.arxiv_2507_15537.optInvPoly_eval`, `Papers.arxiv_2507_15537.optInvPoly_comp_neg_X`,
  `Papers.arxiv_2507_15537.optInvPoly_natDegree`,
  `Papers.arxiv_2507_15537.optInvPoly_error_eq`,
  `Papers.arxiv_2507_15537.optInvPoly_min_le`,
  `Papers.arxiv_2507_15537.optInvPoly_unique`,
  `Papers.arxiv_2507_15537.optInvPoly_isLeast`, and
  `Papers.arxiv_2507_15537.optInvPoly_isLeast_odd`: Theorem 1 (`thm:maintext`) and
  Proposition A.1 (`thm:main`).
* `Papers.arxiv_2507_15537.optError_le_iff`, `Papers.arxiv_2507_15537.optDegree_ceiling_spec`,
  and `Papers.arxiv_2507_15537.tendsto_optDegree_div_half_kappa_log`: exact degree formula
  and asymptotic scaling (Section 2.1, Eq. (8)).
* `Papers.arxiv_2507_15537.supNormOn_le_inv_add_error`,
  `Papers.arxiv_2507_15537.optInvPoly_concrete_witness`, and
  `Papers.arxiv_2507_15537.bernstein_concrete_witness`: Section 3 amplitude bound and
  concrete non-degenerate witnesses.
-/

public section

namespace Papers.arxiv_2507_15537

open Polynomial

/-- The specialized pole parameters `α₁ = (a² + 1) / (a² - 1)` and `α₂ = ∞` for `N = 2`
(`main.tex`, Appendix A, L431). -/
@[expose] noncomputable def specAlpha (a : ℝ) : Fin 2 → WithTop ℝ :=
  fun j ↦ if j = 0 then (((a ^ 2 + 1) / (a ^ 2 - 1) : ℝ) : WithTop ℝ) else ⊤

/-- The specialized Joukowsky parameters `β₁ = (a - 1) / (a + 1)` and `β₂ = 0` for `N = 2`
(`main.tex`, Appendix A, L435). -/
@[expose] noncomputable def specBeta (a : ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then (a - 1) / (a + 1) else 0

/-- First specialized pole `α₁ = (a² + 1) / (a² - 1)`. -/
@[simp]
theorem specAlpha_zero (a : ℝ) :
    specAlpha a 0 = (((a ^ 2 + 1) / (a ^ 2 - 1) : ℝ) : WithTop ℝ) := rfl

/-- Second specialized pole `α₂ = ∞`. -/
@[simp]
theorem specAlpha_one (a : ℝ) : specAlpha a 1 = ⊤ := rfl

/-- First specialized Joukowsky parameter `β₁ = (a - 1) / (a + 1)`. -/
@[simp]
theorem specBeta_zero (a : ℝ) : specBeta a 0 = (a - 1) / (a + 1) := rfl

/-- Second specialized Joukowsky parameter `β₂ = 0`. -/
@[simp]
theorem specBeta_one (a : ℝ) : specBeta a 1 = 0 := rfl

/-- The quadratic change-of-variables polynomial `y(x) = (2x² - (1 + a²)) / (1 - a²)` mapping
`[a, 1]` onto `[-1, 1]` (`main.tex`, Section 2.1, Eq. (5); Appendix A, L458). -/
@[expose] noncomputable def quadMap (a : ℝ) : ℝ[X] :=
  C (2 / (1 - a ^ 2)) * X ^ 2 - C ((1 + a ^ 2) / (1 - a ^ 2))

/-- The explicit Chebyshev formula
`L_n(x; a) := 2^{-(n-1)} (T_n(x) + ((1 - a) / (1 + a)) T_{n-1}(x))`
(`main.tex`, Theorem 1, Eq. (6); Proposition A.4 `prop:ascheby`). -/
@[expose] noncomputable def chebLPoly (n : ℕ) (a : ℝ) : ℝ[X] :=
  C ((2 : ℝ) ^ (-(n : ℤ) + 1)) *
    (Polynomial.Chebyshev.T ℝ n +
      C ((1 - a) / (1 + a)) * Polynomial.Chebyshev.T ℝ ((n : ℤ) - 1))

/-- The scaling factor `α(a) := (1 + a) / (2 (1 - a))` for numerical stability
(`main.tex`, Section 2.1, Eq. (9)). -/
@[expose] noncomputable def alphaParam (a : ℝ) : ℝ :=
  (1 + a) / (2 * (1 - a))

/-- The scaled polynomial `ℒ_n(x; a) := L_n(x; a) / α(a)^n`
(`main.tex`, Section 2.1, Eq. (9)). -/
@[expose] noncomputable def scaledLPoly (n : ℕ) (a : ℝ) : ℝ[X] :=
  C ((alphaParam a) ^ (-(n : ℤ))) * chebLPoly n a

/-- The optimal uniform approximation error `ε_{2n-1}(a) := (1 - a)^n / (a (1 + a)^{n-1})`
(`main.tex`, Theorem 1, Eq. (7); Proposition A.1 `thm:main`). -/
@[expose] noncomputable def optError (n : ℕ) (a : ℝ) : ℝ :=
  (1 - a) ^ n / (a * (1 + a) ^ (n - 1))

/-- The optimal odd matrix inversion polynomial `P_{2n-1}(x; a) ∈ ℝ[X]` of degree `2n - 1`
(`main.tex`, Theorem 1, Eq. (5); Proposition A.1 `thm:main`). -/
noncomputable def optInvPoly (n : ℕ) (a : ℝ) : ℝ[X] :=
  (1 - C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
    (chebLPoly n a).comp (quadMap a)).divX

/-- The continuous real degree threshold
`(log(1/ε) + log(1/a) + log(1+a)) / (log(1+a) - log(1-a))` from `main.tex`, Section 2.1,
Eq. (8) (`eq: optimal poly degree`). -/
@[expose] noncomputable def optDegreeReal (a ε : ℝ) : ℝ :=
  (Real.log (1 / ε) + Real.log (1 / a) + Real.log (1 + a)) /
    (Real.log (1 + a) - Real.log (1 - a))

/-! ### Specialization parameters and Propositions A.3, A.4, A.5 -/

/-- The `N = 2` specialized parameters satisfy `BernsteinPair` for every `a ∈ (0, 1)`. -/
theorem spec_bernsteinPair {a : ℝ} (ha : a ∈ Set.Ioo 0 1) :
    ∀ j : Fin 2, BernsteinPair (specAlpha a j) (specBeta a j) := by
  intro j
  fin_cases j
  · change BernsteinPair (specAlpha a 0) (specBeta a 0)
    rw [specAlpha_zero, specBeta_zero, bernsteinPair_coe_iff]
    have ha1 : a + 1 ≠ 0 := by linarith [ha.1]
    have ha2 : a - 1 ≠ 0 := by linarith [ha.2]
    have ha3 : a ^ 2 - 1 ≠ 0 := by nlinarith [ha.1, ha.2]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Set.mem_Icc, not_and_or]
      left
      push Not
      have hneg : a ^ 2 - 1 < 0 := by nlinarith [ha.1, ha.2]
      rw [div_lt_iff_of_neg hneg]
      nlinarith [ha.1, ha.2]
    · rw [abs_div, abs_of_neg (by linarith [ha.2]), abs_of_pos (by linarith [ha.1]),
        div_le_one (by linarith [ha.1])]
      linarith [ha.1]
    · field_simp [ha1, ha2, ha3]
      ring
  · change BernsteinPair (specAlpha a 1) (specBeta a 1)
    rw [specAlpha_one, specBeta_one, bernsteinPair_top_iff]

/-- The finite-pole count of `specAlpha a` is `1`, so `deg w = 1 < 2n` for all `1 ≤ n`. -/
theorem spec_finite_count_lt {a : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter (fun j : Fin 2 ↦ specAlpha a j ≠ ⊤)).card < 2 * n := by
  have hcard : (Finset.univ.filter (fun j : Fin 2 ↦ specAlpha a j ≠ ⊤)).card = 1 := by
    have hset : Finset.univ.filter (fun j : Fin 2 ↦ specAlpha a j ≠ ⊤) = {0} := by
      ext j
      fin_cases j <;> simp [specAlpha]
    rw [hset, Finset.card_singleton]
  omega

/-- Evaluation of `quadMap a` at `x`. -/
theorem eval_quadMap (a x : ℝ) :
    (quadMap a).eval x = (2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2) := by
  unfold quadMap
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- `quadMap a` evaluates to `-(1 + a²) / (1 - a²)` at `x = 0`. -/
theorem eval_quadMap_zero (a : ℝ) :
    (quadMap a).eval 0 = -(1 + a ^ 2) / (1 - a ^ 2) := by
  rw [eval_quadMap]
  ring

/-- The weight polynomial composed with `quadMap a` satisfies `w(y(x)) = 2 x² / (1 + a²)`
(`main.tex`, Appendix A, L462). -/
theorem spec_bernsteinWeight_quadMap {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (x : ℝ) :
    bernsteinWeight (specAlpha a) ((quadMap a).eval x) = 2 * x ^ 2 / (1 + a ^ 2) := by
  rw [bernsteinWeight_fin_two, eval_quadMap, specAlpha_zero, specAlpha_one,
    bernsteinWeightFactor_coe, bernsteinWeightFactor_top, mul_one]
  have h1 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  have h2 : a ^ 2 - 1 ≠ 0 := by nlinarith [ha.1, ha.2]
  have h3 : a ^ 2 + 1 ≠ 0 := by positivity
  have h4 : 1 + a ^ 2 ≠ 0 := by positivity
  field_simp [h1, h2, h3, h4]
  ring

/-- Proposition A.4 (`prop:ascheby`, `main.tex:534–540`, polynomial form):
in our `N = 2` specialization, `bernsteinLPoly (specBeta a) n = chebLPoly n a`. -/
theorem spec_bernsteinLPoly_eq_chebLPoly (n : ℕ) (a : ℝ) :
    bernsteinLPoly (specBeta a) n = chebLPoly n a := by
  have hβ1 : specBeta a 1 = 0 := by simp [specBeta]
  rw [bernsteinLPoly_fin_two_of_snd_zero (specBeta a) hβ1 n]
  unfold chebLPoly
  congr 1
  have hβ0 : -specBeta a 0 = (1 - a) / (1 + a) := by
    simp only [specBeta, ↓reduceIte]
    ring
  rw [sub_eq_add_neg, ← neg_mul, ← map_neg, hβ0]

/-- Proposition A.4 (`prop:ascheby`, `main.tex:534–540`, analytic form on `[-1, 1]`):
for `a ∈ (0, 1)` and `x ∈ [-1, 1]`, `bernsteinL (specAlpha a) (specBeta a) n x = L_n(x; a)`. -/
theorem spec_bernsteinL_eq_chebLPoly {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    bernsteinL (specAlpha a) (specBeta a) n x = Complex.ofReal ((chebLPoly n a).eval x) := by
  rw [bernsteinL_eq_eval_bernsteinLPoly ⟨1, rfl⟩ (spec_bernsteinPair ha) n hx,
    spec_bernsteinLPoly_eq_chebLPoly]

/-- Proposition A.3 (`prop:L1L2`, `main.tex:506–512`, `n = 1`, polynomial form):
`L_1(x; a) = x - β₁`. -/
theorem chebLPoly_one (a : ℝ) :
    chebLPoly 1 a = X - C (specBeta a 0) := by
  unfold chebLPoly
  have hβ : (1 - a) / (1 + a) = -specBeta a 0 := by rw [specBeta_zero]; ring
  rw [hβ]
  simp [Polynomial.Chebyshev.T_one, Polynomial.Chebyshev.T_zero, sub_eq_add_neg]

/-- Proposition A.3 (`prop:L1L2`, `main.tex:506–512`, `n = 2`, polynomial form):
`L_2(x; a) = x² - (1/2) β₁ x - 1/2`. -/
theorem chebLPoly_two (a : ℝ) :
    chebLPoly 2 a = X ^ 2 - C ((1 / 2) * specBeta a 0) * X - C (1 / 2 : ℝ) := by
  unfold chebLPoly
  have h2 : (2 : ℝ) ^ (-((2 : ℕ) : ℤ) + 1) = 1 / 2 := by norm_num
  have hβ : (1 - a) / (1 + a) = -specBeta a 0 := by
    simp only [specBeta, ↓reduceIte]; ring
  have hsub : ((2 : ℕ) : ℤ) - 1 = 1 := by norm_num
  rw [h2, hsub, show ((2 : ℕ) : ℤ) = 2 from rfl,
    Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one, hβ]
  have hC2 : (C (1 / 2 : ℝ) : ℝ[X]) * 2 = 1 := by rw [← C_ofNat, ← C_mul]; norm_num
  have hCm : (C (1 / 2 : ℝ) : ℝ[X]) * C (-specBeta a 0) = -C ((1 / 2) * specBeta a 0) := by
    rw [← C_mul, ← C_neg]; congr 1; ring
  linear_combination X ^ 2 * hC2 + X * hCm

/-- Proposition A.3 (`prop:L1L2`, `main.tex:506–512`, `n = 1`, analytic form on `[-1, 1]`). -/
theorem spec_bernsteinL_one {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    bernsteinL (specAlpha a) (specBeta a) 1 x = Complex.ofReal (x - specBeta a 0) := by
  rw [spec_bernsteinL_eq_chebLPoly ha 1 hx, chebLPoly_one]
  simp

/-- Proposition A.3 (`prop:L1L2`, `main.tex:506–512`, `n = 2`, analytic form on `[-1, 1]`). -/
theorem spec_bernsteinL_two {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    bernsteinL (specAlpha a) (specBeta a) 2 x =
      Complex.ofReal (x ^ 2 - (1 / 2) * specBeta a 0 * x - 1 / 2) := by
  rw [spec_bernsteinL_eq_chebLPoly ha 2 hx, chebLPoly_two]
  simp

/-- Elementary Chebyshev identity `T_m((r + r⁻¹) / 2) = (r^m + r^{-m}) / 2` for `r ≠ 0`
and `m : ℤ` (`main.tex`, Appendix A, L554). -/
theorem chebyshev_T_eval_half_add_inv {r : ℝ} (hr : r ≠ 0) (m : ℤ) :
    (Polynomial.Chebyshev.T ℝ m).eval ((r + r⁻¹) / 2) = (r ^ m + r ^ (-m)) / 2 := by
  refine Polynomial.Chebyshev.induct'
    (motive := fun k ↦
      (Polynomial.Chebyshev.T ℝ k).eval ((r + r⁻¹) / 2) = (r ^ k + r ^ (-k)) / 2)
    ?_ ?_ ?_ ?_ m
  · simp [Polynomial.Chebyshev.T_zero]
  · simp [Polynomial.Chebyshev.T_one]
  · intro k ih1 ih0
    rw [Polynomial.Chebyshev.T_add_two, eval_sub, eval_mul, eval_mul, eval_ofNat, eval_X,
      ih1, ih0]
    have h1 : r ^ ((k : ℤ) + 2) = r ^ ((k : ℤ) + 1) * r := by
      have : (k : ℤ) + 2 = ((k : ℤ) + 1) + 1 := by omega
      rw [this, zpow_add_one₀ hr]
    have h2 : r ^ ((k : ℤ) + 1) = r ^ (k : ℤ) * r := zpow_add_one₀ hr (k : ℤ)
    have h3 : r ^ (-((k : ℤ) + 2)) = r ^ (-((k : ℤ) + 1)) * r⁻¹ := by
      have : -((k : ℤ) + 2) = (-((k : ℤ) + 1)) - 1 := by omega
      rw [this, zpow_sub_one₀ hr]
    have h4 : r ^ (-((k : ℤ) + 1)) = r ^ (-(k : ℤ)) * r⁻¹ := by
      have : -((k : ℤ) + 1) = (-(k : ℤ)) - 1 := by omega
      rw [this, zpow_sub_one₀ hr]
    rw [h1, h3, h2, h4]
    field_simp [hr]
    ring
  · intro k ih
    rw [Polynomial.Chebyshev.T_neg, ih, neg_neg, add_comm]

/-- Proposition A.5 (`cor:Lna`, `main.tex:545–550`): closed-form evaluation of the denominator
`L_n(-(1 + a²) / (1 - a²); a) = ((-1)^n / 2^{n-2}) * (a (1 + a)^{n-2} / (1 - a)^n)`. -/
theorem chebLPoly_eval_pole {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)) =
      ((-1 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℤ) - 2)) *
        (a * (1 + a) ^ ((n : ℤ) - 2) / (1 - a) ^ n) := by
  have ha1 : 1 + a ≠ 0 := by linarith [ha.1]
  have ha2 : 1 - a ≠ 0 := by linarith [ha.2]
  have ha3 : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
  set r : ℝ := -(1 - a) / (1 + a)
  have hr : r ≠ 0 := by
    simp only [r]
    exact div_ne_zero (neg_ne_zero.mpr ha2) ha1
  have hpole : -(1 + a ^ 2) / (1 - a ^ 2) = (r + r⁻¹) / 2 := by
    simp only [r]
    field_simp [ha1, ha2, ha3]
    ring
  unfold chebLPoly
  rw [eval_mul, eval_C, eval_add, eval_mul, eval_C, hpole,
    chebyshev_T_eval_half_add_inv hr (n : ℤ),
    chebyshev_T_eval_half_add_inv hr ((n : ℤ) - 1)]
  have hcoeff : (1 - a) / (1 + a) = -r := by simp only [r]; ring
  rw [hcoeff]
  have hr1 : r ^ ((n : ℤ) - 1) = r ^ (n : ℤ) * r⁻¹ := zpow_sub_one₀ hr (n : ℤ)
  have hr2 : r ^ (-((n : ℤ) - 1)) = r ^ (-(n : ℤ)) * r := by
    have : -((n : ℤ) - 1) = (-(n : ℤ)) + 1 := by omega
    rw [this, zpow_add_one₀ hr]
  rw [hr1, hr2]
  have hcancel :
      (r ^ (n : ℤ) + r ^ (-(n : ℤ))) / 2 + -r * ((r ^ (n : ℤ) * r⁻¹ + r ^ (-(n : ℤ)) * r) / 2) =
        r ^ (-(n : ℤ)) * (1 - r ^ 2) / 2 := by
    have hmul : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    linear_combination -(r ^ (n : ℤ) / 2) * hmul
  rw [hcancel]
  have h1r2 : 1 - r ^ 2 = 4 * a / (1 + a) ^ 2 := by
    simp only [r]
    field_simp [ha1]
    ring
  have hr_inv : r ^ (-(n : ℤ)) = (-1 : ℝ) ^ n * ((1 + a) ^ n / (1 - a) ^ n) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    have hrinv : r⁻¹ = (-1 : ℝ) * ((1 + a) / (1 - a)) := by
      simp only [r]
      field_simp [ha1, ha2]
    rw [hrinv, mul_pow, div_pow]
  rw [h1r2, hr_inv]
  have h2pow : (2 : ℝ) ^ (-(n : ℤ) + 1) * 4 / 2 = ((2 : ℝ) ^ ((n : ℤ) - 2))⁻¹ := by
    have h42 : (4 : ℝ) / 2 = 2 := by norm_num
    rw [mul_div_assoc, h42, ← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_neg]
    congr 1
    omega
  have h1apow : (1 + a) ^ n / (1 + a) ^ 2 = (1 + a) ^ ((n : ℤ) - 2) := by
    have hexp : (n : ℤ) - 2 = (n : ℤ) + (-2 : ℤ) := by omega
    rw [hexp, zpow_add₀ ha1, zpow_natCast, zpow_neg, show (1 + a) ^ (2 : ℤ) = (1 + a) ^ 2 from
      zpow_ofNat (1 + a) 2, div_eq_mul_inv]
  calc
    (2 : ℝ) ^ (-(n : ℤ) + 1) *
        ((-1 : ℝ) ^ n * ((1 + a) ^ n / (1 - a) ^ n) * (4 * a / (1 + a) ^ 2) / 2)
        = ((2 : ℝ) ^ (-(n : ℤ) + 1) * 4 / 2) * (-1 : ℝ) ^ n * a *
            ((1 + a) ^ n / (1 + a) ^ 2) / (1 - a) ^ n := by ring
    _ = ((2 : ℝ) ^ ((n : ℤ) - 2))⁻¹ * (-1 : ℝ) ^ n * a * (1 + a) ^ ((n : ℤ) - 2) / (1 - a) ^ n := by
        rw [h2pow, h1apow]
    _ = ((-1 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℤ) - 2)) *
          (a * (1 + a) ^ ((n : ℤ) - 2) / (1 - a) ^ n) := by ring

/-- Equation (11) (`eq:L denominator`, `main.tex:218`):
`L_n(-(1 + a²) / (1 - a²); a) = (-1)^n (4a / (1 + a)²) α(a)^n`. -/
theorem chebLPoly_eval_pole_eq_alphaParam {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)) =
      (-1 : ℝ) ^ n * (4 * a / (1 + a) ^ 2) * (alphaParam a) ^ n := by
  have ha1 : 1 + a ≠ 0 := by linarith [ha.1]
  have ha2 : 1 - a ≠ 0 := by linarith [ha.2]
  rw [chebLPoly_eval_pole ha n]
  unfold alphaParam
  rw [div_pow, mul_pow]
  have h2pow : ((2 : ℝ) ^ ((n : ℤ) - 2))⁻¹ = 4 / (2 : ℝ) ^ n := by
    have hexp : (n : ℤ) - 2 = (n : ℤ) + (-2 : ℤ) := by omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_neg,
      show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num, mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  have h1apow : (1 + a) ^ ((n : ℤ) - 2) = (1 + a) ^ n / (1 + a) ^ 2 := by
    have hexp : (n : ℤ) - 2 = (n : ℤ) + (-2 : ℤ) := by omega
    rw [hexp, zpow_add₀ ha1, zpow_natCast, zpow_neg,
      show (1 + a) ^ (2 : ℤ) = (1 + a) ^ 2 from zpow_ofNat (1 + a) 2, div_eq_mul_inv]
  rw [div_eq_mul_inv ((-1 : ℝ) ^ n), h2pow, h1apow]
  ring

/-- Nonvanishing of the denominator `L_n(-(1 + a²) / (1 - a²); a)` for `a ∈ (0, 1)`. -/
theorem chebLPoly_eval_pole_ne_zero {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)) ≠ 0 := by
  rw [chebLPoly_eval_pole_eq_alphaParam ha n]
  have ha1 : 0 < 1 + a := by linarith [ha.1]
  have ha2 : 0 < 1 - a := by linarith [ha.2]
  have halpha : 0 < alphaParam a := div_pos ha1 (by positivity)
  have h4a : 0 < 4 * a / (1 + a) ^ 2 := div_pos (by linarith [ha.1]) (by positivity)
  have hpow : (-1 : ℝ) ^ n ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero hpow (ne_of_gt h4a)) (pow_ne_zero n (ne_of_gt halpha))

/-! ### Numerically stable scaled recurrence (Section 2.1, Eqs. (7)–(10)) -/

/-- `alphaParam a` is strictly positive for `a ∈ (0, 1)`. -/
theorem alphaParam_pos {a : ℝ} (ha : a ∈ Set.Ioo 0 1) : 0 < alphaParam a := by
  unfold alphaParam
  exact div_pos (by linarith [ha.1]) (by linarith [ha.2])

/-- Recurrence relation for the scaled polynomials `ℒ_n(x; a)` (`main.tex`, Section 2.1, Eq. (9)):
`ℒ_{n+2}(x; a) = (x / α(a)) ℒ_{n+1}(x; a) - (1 / (4 α(a)²)) ℒ_n(x; a)`. -/
theorem scaledLPoly_recurrence {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    scaledLPoly (n + 2) a =
      C ((alphaParam a)⁻¹) * X * scaledLPoly (n + 1) a -
        C (1 / (4 * (alphaParam a) ^ 2)) * scaledLPoly n a := by
  have hrec : chebLPoly (n + 2) a =
      X * chebLPoly (n + 1) a - C (1 / 4 : ℝ) * chebLPoly n a := by
    have h := bernsteinLPoly_recurrence (specBeta a) (n := n + 1) (by omega)
    simpa only [spec_bernsteinLPoly_eq_chebLPoly, Nat.add_sub_cancel] using h
  have hα : alphaParam a ≠ 0 := ne_of_gt (alphaParam_pos ha)
  unfold scaledLPoly
  rw [hrec, mul_sub]
  have hpow1 : (alphaParam a) ^ (-((n + 2 : ℕ) : ℤ)) =
      (alphaParam a)⁻¹ * (alphaParam a) ^ (-((n + 1 : ℕ) : ℤ)) := by
    have hexp : -((n + 2 : ℕ) : ℤ) = (-1 : ℤ) + (-((n + 1 : ℕ) : ℤ)) := by omega
    rw [hexp, zpow_add₀ hα, zpow_neg_one]
  have hpow2 : (alphaParam a) ^ (-((n + 2 : ℕ) : ℤ)) * (1 / 4) =
      (1 / (4 * (alphaParam a) ^ 2)) * (alphaParam a) ^ (-(n : ℤ)) := by
    have hexp : -((n + 2 : ℕ) : ℤ) = (-2 : ℤ) + (-(n : ℤ)) := by omega
    rw [hexp, zpow_add₀ hα, zpow_neg, show (alphaParam a) ^ (2 : ℤ) = (alphaParam a) ^ 2 from
      zpow_ofNat _ 2]
    field_simp [hα]
  congr 1
  · rw [hpow1, map_mul]; ring
  · rw [← mul_assoc, ← C_mul, hpow2, map_mul, mul_assoc]

/-- Initial value `ℒ_1(x; a) = (x + (1 - a) / (1 + a)) / α(a)` (`main.tex`, Eq. (10)). -/
theorem scaledLPoly_one (a : ℝ) :
    scaledLPoly 1 a = C ((alphaParam a)⁻¹) * (X + C ((1 - a) / (1 + a))) := by
  unfold scaledLPoly
  rw [chebLPoly_one]
  have hβ : -specBeta a 0 = (1 - a) / (1 + a) := by rw [specBeta_zero]; ring
  have h1 : (alphaParam a) ^ (-((1 : ℕ) : ℤ)) = (alphaParam a)⁻¹ := by simp
  rw [h1, sub_eq_add_neg, ← map_neg, hβ]

/-- Initial value `ℒ_2(x; a) = (x² + ((1 - a) / (2(1 + a))) x - 1/2) / α(a)²`
(`main.tex`, Eq. (10)). -/
theorem scaledLPoly_two (a : ℝ) :
    scaledLPoly 2 a =
      C (((alphaParam a) ^ 2)⁻¹) *
        (X ^ 2 + C ((1 - a) / (2 * (1 + a))) * X - C (1 / 2 : ℝ)) := by
  unfold scaledLPoly
  rw [chebLPoly_two]
  have h2 : (alphaParam a) ^ (-((2 : ℕ) : ℤ)) = ((alphaParam a) ^ 2)⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  have hβ : -((1 / 2) * specBeta a 0) = (1 - a) / (2 * (1 + a)) := by
    rw [specBeta_zero]
    by_cases h : a + 1 = 0
    · have h' : 1 + a = 0 := by linarith
      simp [h, h']
    · have h' : 1 + a ≠ 0 := by intro h0; exact h (by linarith)
      field_simp [h, h']
      ring
  rw [h2]
  congr 1
  rw [sub_eq_add_neg (X ^ 2), ← neg_mul, ← map_neg, hβ]

/-! ### Exact properties of `optInvPoly` (Theorem 1 `thm:maintext` & Proposition A.1 `thm:main`) -/

/-- The un-divided numerator `R(X) = 1 - L_n(y(X); a) / L_n(y(0); a)` vanishes at `0` and
satisfies `X * optInvPoly n a = R`. -/
private lemma X_mul_optInvPoly {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    X * optInvPoly n a =
      1 - C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
        (chebLPoly n a).comp (quadMap a) := by
  set R : ℝ[X] :=
    1 - C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
      (chebLPoly n a).comp (quadMap a)
  have hR0 : R.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    simp only [R, eval_sub, eval_one, eval_mul, eval_C, eval_comp, eval_quadMap_zero]
    rw [inv_mul_cancel₀ (chebLPoly_eval_pole_ne_zero ha n), sub_self]
  have hdiv := X_mul_divX_add R
  rw [hR0, map_zero, add_zero] at hdiv
  exact hdiv

/-- `optInvPoly n a` is an odd polynomial (`P(-X) = -P(X)`). -/
theorem optInvPoly_comp_neg_X {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    (optInvPoly n a).comp (-X) = -optInvPoly n a := by
  have hq : (quadMap a).comp (-X) = quadMap a := by
    unfold quadMap
    simp [sub_comp, mul_comp, C_comp, pow_comp, X_comp]
  have hR : (X * optInvPoly n a).comp (-X) = X * optInvPoly n a := by
    rw [X_mul_optInvPoly ha n]
    simp only [sub_comp, one_comp, mul_comp, C_comp, comp_assoc, hq]
  have hX : (-X : ℝ[X]) * (optInvPoly n a).comp (-X) = X * optInvPoly n a := by
    simpa [mul_comp, X_comp] using hR
  have hsum : X * ((optInvPoly n a).comp (-X) + optInvPoly n a) = 0 := by
    linear_combination -hX
  have hzero : (optInvPoly n a).comp (-X) + optInvPoly n a = 0 :=
    (mul_eq_zero.mp hsum).resolve_left X_ne_zero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Oddness of `optInvPoly n a` evaluated pointwise: `P_{2n-1}(-x; a) = -P_{2n-1}(x; a)`. -/
theorem optInvPoly_eval_neg {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) (x : ℝ) :
    (optInvPoly n a).eval (-x) = -(optInvPoly n a).eval x := by
  have h := congrArg (eval x) (optInvPoly_comp_neg_X ha n)
  simpa [eval_comp] using h

/-- `optInvPoly n a` evaluates to `0` at `x = 0` (`main.tex`, Theorem 1, Eq. (4)). -/
theorem optInvPoly_eval_zero {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) :
    (optInvPoly n a).eval 0 = 0 := by
  have h := optInvPoly_eval_neg ha n 0
  rw [neg_zero] at h
  linarith

/-- For `x ≠ 0`, `optInvPoly n a` matches the explicit formula in Eq. (4) (`main.tex:150`). -/
theorem optInvPoly_eval_ne_zero {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (optInvPoly n a).eval x =
      1 / x -
        (chebLPoly n a).eval ((2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2)) /
          (x * (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))) := by
  have h := congrArg (eval x) (X_mul_optInvPoly ha n)
  simp only [eval_mul, eval_X, eval_sub, eval_one, eval_C, eval_comp, eval_quadMap] at h
  have h' : (optInvPoly n a).eval x =
      (1 - ((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹ *
        (chebLPoly n a).eval ((2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2))) / x := by
    rw [eq_div_iff hx, mul_comm]
    exact h
  rw [h']
  ring

/-- Piecewise evaluation matching Theorem 1, Eq. (4) (`main.tex:150–151`). -/
theorem optInvPoly_eval {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ) (x : ℝ) :
    (optInvPoly n a).eval x =
      if x = 0 then 0
      else 1 / x -
        (chebLPoly n a).eval ((2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2)) /
          (x * (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))) := by
  by_cases hx : x = 0
  · subst hx
    simp [optInvPoly_eval_zero ha n]
  · simp [hx, optInvPoly_eval_ne_zero ha n hx]

/-- Numerically stable formula for `P_{2n-1}(x; a)` via `ℒ_n` (`main.tex`, Section 2.1, Eq. (8)). -/
theorem optInvPoly_eval_via_scaledLPoly {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (n : ℕ)
    {x : ℝ} (hx : x ≠ 0) :
    (optInvPoly n a).eval x =
      (1 - (-1 : ℝ) ^ n * ((1 + a) ^ 2 / (4 * a)) *
        (scaledLPoly n a).eval ((2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2))) / x := by
  rw [optInvPoly_eval_ne_zero ha n hx, chebLPoly_eval_pole_eq_alphaParam ha n]
  unfold scaledLPoly
  rw [eval_mul, eval_C, zpow_neg, zpow_natCast]
  set y := (2 * x ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2)
  set Lval := (chebLPoly n a).eval y
  have ha1 : 1 + a ≠ 0 := by linarith [ha.1]
  have ha0 : a ≠ 0 := ne_of_gt ha.1
  have hα : alphaParam a ≠ 0 := ne_of_gt (alphaParam_pos ha)
  have hpow_ne : (-1 : ℝ) ^ n ≠ 0 := by positivity
  have hsq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  field_simp [hx, ha1, ha0, hα, hpow_ne]
  linear_combination Lval * (1 + a) ^ 2 * hsq

/-- Exact degree of `optInvPoly n a` is `2n - 1` for all `1 ≤ n` and `a ∈ (0, 1)`. -/
theorem optInvPoly_natDegree {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    (optInvPoly n a).natDegree = 2 * n - 1 := by
  have hLmon :=
    bernsteinLPoly_monic_and_natDegree hn (spec_bernsteinPair ha) (spec_finite_count_lt hn)
  rw [spec_bernsteinLPoly_eq_chebLPoly] at hLmon
  have hqdeg : (quadMap a).natDegree = 2 := by
    unfold quadMap
    have hc : 2 / (1 - a ^ 2) ≠ 0 := div_ne_zero (by norm_num) (by nlinarith [ha.1, ha.2])
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt]
    · rw [natDegree_C_mul hc, natDegree_X_pow]
    · rw [degree_neg, degree_C_mul hc, degree_X_pow]
      exact lt_of_le_of_lt degree_C_le (WithBot.coe_lt_coe.mpr (by norm_num))
  have hcomp_deg : ((chebLPoly n a).comp (quadMap a)).natDegree = 2 * n := by
    rw [natDegree_comp, hLmon.2, hqdeg, mul_comm]
  have hden_ne : ((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹ ≠ 0 :=
    inv_ne_zero (chebLPoly_eval_pole_ne_zero ha n)
  have hmul_deg :
      (C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
        (chebLPoly n a).comp (quadMap a)).natDegree = 2 * n := by
    rw [natDegree_C_mul hden_ne, hcomp_deg]
  have hRdeg : (X * optInvPoly n a).natDegree = 2 * n := by
    rw [X_mul_optInvPoly ha n, sub_eq_add_neg, add_comm, natDegree_add_eq_left_of_degree_lt]
    · rw [natDegree_neg, hmul_deg]
    · rw [degree_one, degree_neg, degree_eq_natDegree (by
        intro h; rw [h, natDegree_zero] at hmul_deg; omega), hmul_deg]
      exact Nat.cast_pos.mpr (by omega)
  have hPne : optInvPoly n a ≠ 0 := by
    intro h
    rw [h, mul_zero, natDegree_zero] at hRdeg
    omega
  rw [natDegree_X_mul hPne] at hRdeg
  omega

/-- Exact error expression connecting `optError n a` to Bernstein's `R_n` and
`L_n(-(1+a²)/(1-a²); a)` (`main.tex`, Appendix A, L476). -/
private lemma optError_eq_bernstein_ratio {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    optError n a =
      (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
        (bernsteinR (specBeta a) n /
          |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))|) := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 + a := by linarith [ha.1]
  have ha2 : 0 < 1 - a := by linarith [ha.2]
  have h1a2 : 0 < 1 + a ^ 2 := by positivity
  have hR : bernsteinR (specBeta a) n =
      (1 / (2 : ℝ) ^ (n - 1)) * (Real.sqrt (2 * (1 + a ^ 2)) / (1 + a)) := by
    rw [bernsteinR_fin_two, specBeta_zero, specBeta_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      mul_one]
    have hexp : -(n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast, ← one_div]
    congr 1
    have hsq : 1 + ((a - 1) / (a + 1)) ^ 2 = 2 * (1 + a ^ 2) / (1 + a) ^ 2 := by
      field_simp [ne_of_gt ha1]
      ring
    rw [hsq, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt ha1)]
  have hden : |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))| =
      (4 * a / (1 + a) ^ 2) * (alphaParam a) ^ n := by
    rw [chebLPoly_eval_pole_eq_alphaParam ha n, abs_mul, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (div_pos (by linarith [ha.1]) (by positivity)),
      abs_of_pos (pow_pos (alphaParam_pos ha) n)]
  rw [hR, hden]
  unfold optError alphaParam
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, mul_pow]
  have h2pow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have h1apow : (1 + a) ^ n = (1 + a) * (1 + a) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq1a : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1a2)
  rw [h2pow, h1apow]
  field_simp [ne_of_gt ha0, ne_of_gt ha1, ne_of_gt ha2, hsq1a]
  rw [hsq2]
  ring

/-- Change of variable connecting uniform norms on `[a, 1]` and `[-1, 1]` via `y = quadMap a`. -/
private lemma supNormOn_Icc_eq_weighted_quadMap {a : ℝ} (ha : a ∈ Set.Ioo 0 1) (q : ℝ[X]) :
    supNormOn (Set.Icc a 1) (fun x ↦ q.eval ((quadMap a).eval x) / x) =
      (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
        supNormOn (Set.Icc (-1) 1)
          (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) := by
  have h1a2 : 0 < 1 + a ^ 2 := by positivity
  have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hc_pos : 0 < Real.sqrt 2 / Real.sqrt (1 + a ^ 2) :=
    div_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr h1a2)
  have hcont_y :
      ContinuousOn (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y))
        (Set.Icc (-1) 1) := by
    refine ContinuousOn.div q.continuous.continuousOn
      ((continuous_bernsteinWeight (specAlpha a)).sqrt.continuousOn) fun y hy ↦ ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (bernsteinWeight_pos (spec_bernsteinPair ha) hy))
  have hbdd_y := bddAbove_abs_image_of_continuousOn isCompact_Icc hcont_y
  have hneIcc : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rw [← abs_of_pos hc_pos, ← supNormOn_const_mul _ hneIcc hbdd_y]
  -- Show the image sets of `|·|` are identical under `x ∈ [a, 1] ↔ y = quadMap a x ∈ [-1, 1]`.
  have hrel : ∀ x ∈ Set.Icc a 1,
      q.eval ((quadMap a).eval x) / x =
        (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
          (q.eval ((quadMap a).eval x) /
            Real.sqrt (bernsteinWeight (specAlpha a) ((quadMap a).eval x))) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha.1 hx.1
    rw [spec_bernsteinWeight_quadMap ha x, Real.sqrt_div (by positivity),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (le_of_lt hxpos)]
    have hsq2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have hsqa : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1a2)
    field_simp [ne_of_gt hxpos, hsq2, hsqa]
  have hmap : ∀ x ∈ Set.Icc a 1, (quadMap a).eval x ∈ Set.Icc (-1) 1 := by
    intro x hx
    rw [eval_quadMap]
    constructor
    · rw [le_div_iff₀ h1sub]; nlinarith [hx.1, hx.2, ha.1, ha.2]
    · rw [div_le_iff₀ h1sub]; nlinarith [hx.1, hx.2, ha.1, ha.2]
  have hsurj : ∀ y ∈ Set.Icc (-1) 1, ∃ x ∈ Set.Icc a 1, (quadMap a).eval x = y := by
    intro y hy
    set val := (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y
    have hval_ge : a ^ 2 ≤ val := by dsimp only [val]; nlinarith [hy.1, h1sub]
    have hval_le : val ≤ 1 := by dsimp only [val]; nlinarith [hy.2, h1sub]
    have hval_pos : 0 ≤ val := le_trans (sq_nonneg a) hval_ge
    refine ⟨Real.sqrt val, ⟨?_, ?_⟩, ?_⟩
    · rw [← Real.sqrt_sq (le_of_lt ha.1)]
      exact Real.sqrt_le_sqrt hval_ge
    · rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hval_le
    · rw [eval_quadMap, Real.sq_sqrt hval_pos]
      simp only [val]
      field_simp [ne_of_gt h1sub]
      ring
  have himg :
      (fun x ↦ |q.eval ((quadMap a).eval x) / x|) '' Set.Icc a 1 =
      (fun y ↦ |(Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
        (q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y))|) '' Set.Icc (-1) 1 := by
    ext t
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(quadMap a).eval x, hmap x hx, by rw [hrel x hx]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, hx, hxy⟩ := hsurj y hy
      exact ⟨x, hx, by rw [hrel x hx, hxy]⟩
  exact supNormOn_eq_of_abs_image_eq himg

/-- Coefficient formula `(p.comp (-X)).coeff m = (-1)^m * p.coeff m`. -/
private lemma coeff_comp_neg_X (p : ℝ[X]) (m : ℕ) :
    (p.comp (-X)).coeff m = (-1 : ℝ) ^ m * p.coeff m := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [add_comp, coeff_add, ihp, ihq, mul_add]
  | monomial k c =>
    have hmon : (monomial k c).comp (-X) = C c * (-X) ^ k := by
      rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
    have hneg : (-X : ℝ[X]) ^ k = C ((-1 : ℝ) ^ k) * X ^ k := by
      rw [neg_eq_neg_one_mul, mul_pow, ← C_1, ← C_neg, ← C_pow]
    rw [hmon, hneg, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : m = k
    · subst h; simp [mul_comm]
    · simp [h]

/-- Expressing an even polynomial of degree `≤ 2n` as `q.comp (quadMap a)` with
`q.natDegree ≤ n`. -/
private lemma exists_comp_quadMap_of_even {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ}
    {E : ℝ[X]} (heven : E.comp (-X) = E) (hdeg : E.natDegree ≤ 2 * n) :
    ∃ q : ℝ[X], q.natDegree ≤ n ∧ q.comp (quadMap a) = E := by
  let r : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (E.coeff (2 * k)) * X ^ k
  have hr_deg : r.natDegree ≤ n := by
    refine natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact le_trans (natDegree_C_mul_X_pow_le (E.coeff (2 * k)) k) hk'
  have hodd_zero : ∀ m : ℕ, Odd m → E.coeff m = 0 := by
    intro m hm
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff m) heven
    rw [coeff_comp_neg_X, hm.neg_one_pow] at hc
    linarith
  have hr_comp : r.comp (X ^ 2) = E := by
    ext m
    have hcomp_sum :
        r.comp (X ^ 2) = ∑ k ∈ Finset.range (n + 1), C (E.coeff (2 * k)) * X ^ (2 * k) := by
      simp only [r, sum_comp, mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_comm 2]
    rw [hcomp_sum]
    have hsum_coeff :
        (∑ k ∈ Finset.range (n + 1), C (E.coeff (2 * k)) * X ^ (2 * k)).coeff m =
          ∑ k ∈ Finset.range (n + 1), (C (E.coeff (2 * k)) * X ^ (2 * k)).coeff m := by
      change (lcoeff ℝ m) (∑ k ∈ Finset.range (n + 1), C (E.coeff (2 * k)) * X ^ (2 * k)) = _
      rw [map_sum]
      rfl
    rw [hsum_coeff]
    simp only [coeff_C_mul_X_pow]
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hodd
    · have hk2 : k + k = 2 * k := by omega
      rw [hk2]
      by_cases hkn : k < n + 1
      · rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hj
          have hne : 2 * k ≠ 2 * j := by omega
          simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr hkn) h
      · rw [Finset.sum_eq_zero]
        · symm; exact coeff_eq_zero_of_natDegree_lt (by omega)
        · intro j hj
          have hj' := Finset.mem_range.mp hj
          have hne : 2 * k ≠ 2 * j := by omega
          simp [hne]
    · rw [hodd_zero m hodd]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ 2 * j := by
        rintro rfl
        exact (Nat.not_odd_iff_even.mpr ⟨j, by omega⟩) hodd
      simp [hne]
  let invQ : ℝ[X] := C ((1 - a ^ 2) / 2) * X + C ((1 + a ^ 2) / 2)
  have hinvQ_deg : invQ.natDegree ≤ 1 := by
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (natDegree_C_mul_le _ _) (by simp [natDegree_X])
  have hinvQ_comp : invQ.comp (quadMap a) = X ^ 2 := by
    unfold invQ quadMap
    have h1sub : 1 - a ^ 2 ≠ 0 := by nlinarith [ha.1, ha.2]
    simp only [add_comp, mul_comp, C_comp, X_comp, mul_sub]
    have hc1 : (C ((1 - a ^ 2) / 2) : ℝ[X]) * C (2 / (1 - a ^ 2)) = 1 := by
      rw [← C_mul, ← C_1]; congr 1; field_simp [h1sub]
    have hc2 : (C ((1 - a ^ 2) / 2) : ℝ[X]) * C ((1 + a ^ 2) / (1 - a ^ 2)) =
        C ((1 + a ^ 2) / 2) := by
      rw [← C_mul]; congr 1; field_simp [h1sub]
    linear_combination X ^ 2 * hc1 - hc2
  refine ⟨r.comp invQ, ?_, ?_⟩
  · exact le_trans natDegree_comp_le (by nlinarith)
  · rw [comp_assoc, hinvQ_comp, hr_comp]

/-- Theorem 1 (`thm:maintext`, `main.tex:160–162`) and Proposition A.1 (`thm:main`,
`main.tex:451–453`): the uniform error of `P_{2n-1}(·; a)` on `S(a)` is exactly
`ε_{2n-1}(a) = (1 - a)^n / (a (1 + a)^{n-1})`. -/
theorem optInvPoly_error_eq {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    supNormOn (invDomain a) (fun x ↦ (optInvPoly n a).eval x - x⁻¹) = optError n a := by
  have hodd : ∀ x ∈ invDomain a,
      (optInvPoly n a).eval (-x) - (-x)⁻¹ = -((optInvPoly n a).eval x - x⁻¹) := by
    intro x _
    rw [optInvPoly_eval_neg ha n x, inv_neg]
    ring
  rw [supNormOn_invDomain_eq_Icc_of_odd hodd]
  set cL := ((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹
  set q := C cL * chebLPoly n a
  have hcongr : Set.EqOn (fun x ↦ (optInvPoly n a).eval x - x⁻¹)
      (fun x ↦ -(q.eval ((quadMap a).eval x) / x)) (Set.Icc a 1) := by
    intro x hx
    dsimp only
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha.1 hx.1)
    rw [optInvPoly_eval_ne_zero ha n hxne]
    simp only [q, cL, eval_mul, eval_C, eval_quadMap]
    ring
  rw [supNormOn_congr hcongr, supNormOn_neg, supNormOn_Icc_eq_weighted_quadMap ha q]
  have hcont_L :
      ContinuousOn (fun y ↦ (chebLPoly n a).eval y / Real.sqrt (bernsteinWeight (specAlpha a) y))
        (Set.Icc (-1) 1) := by
    refine ContinuousOn.div (chebLPoly n a).continuous.continuousOn
      ((continuous_bernsteinWeight (specAlpha a)).sqrt.continuousOn) fun y hy ↦ ?_
    exact ne_of_gt (Real.sqrt_pos.mpr (bernsteinWeight_pos (spec_bernsteinPair ha) hy))
  have hbdd_L := bddAbove_abs_image_of_continuousOn isCompact_Icc hcont_L
  have hq_norm :
      supNormOn (Set.Icc (-1) 1)
          (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) =
        |cL| * supNormOn (Set.Icc (-1) 1)
          (fun y ↦ (chebLPoly n a).eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) := by
    have hrew : Set.EqOn
        (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y))
        (fun y ↦ cL * ((chebLPoly n a).eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)))
        (Set.Icc (-1) 1) := by
      intro y _
      simp only [q, eval_mul, eval_C, mul_div_assoc]
    have hneIcc : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
    rw [supNormOn_congr hrew, supNormOn_const_mul cL hneIcc hbdd_L]
  rw [hq_norm, ← spec_bernsteinLPoly_eq_chebLPoly, bernstein_supNorm_eq (spec_bernsteinPair ha),
    optError_eq_bernstein_ratio ha hn]
  simp only [cL, abs_inv, div_eq_mul_inv]
  ring

/-- Theorem 1 (`thm:maintext`, `main.tex:140–163`) and Proposition A.1 (`thm:main`,
`main.tex:439–454`), optimality lower bound: EVERY polynomial `p : ℝ[X]` of degree `≤ 2n - 1`
(not necessarily odd, and even up to degree `2n`) has uniform error at least `ε_{2n-1}(a)` on
`S(a)`. -/
theorem optInvPoly_min_le {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n) :
    optError n a ≤ supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) := by
  have hcont_p : ContinuousOn (fun x ↦ p.eval x - x⁻¹) (invDomain a) := by
    refine p.continuous.continuousOn.sub (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ ?_)
    exact ne_zero_of_mem_invDomain ha.1 hx
  have hbdd_p := bddAbove_abs_image_of_continuousOn (isCompact_invDomain a) hcont_p
  let podd : ℝ[X] := C (1 / 2 : ℝ) * (p - p.comp (-X))
  have hpodd_eval : ∀ x : ℝ,
      podd.eval x - x⁻¹ = ((p.eval x - x⁻¹) - (p.eval (-x) - (-x)⁻¹)) / 2 := by
    intro x
    simp only [podd, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X, inv_neg]
    ring
  have hstep1 :
      supNormOn (invDomain a) (fun x ↦ podd.eval x - x⁻¹) ≤
        supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) := by
    rw [supNormOn_congr (fun x _ ↦ hpodd_eval x)]
    exact supNormOn_oddPart_le (le_of_lt ha.2) hbdd_p
  have hpodd_comp : podd.comp (-X) = -podd := by
    simp only [podd, mul_comp, C_comp, sub_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
    ring
  have hpodd_odd_eval : ∀ x ∈ invDomain a,
      podd.eval (-x) - (-x)⁻¹ = -(podd.eval x - x⁻¹) := by
    intro x _
    have h := congrArg (eval x) hpodd_comp
    simp only [eval_comp, eval_neg, eval_X] at h
    rw [h, inv_neg]
    ring
  have hpodd_deg : podd.natDegree ≤ 2 * n - 1 := by
    have hle : podd.natDegree ≤ 2 * n := by
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le hp ?_))
      exact le_trans natDegree_comp_le (by simpa [natDegree_neg, natDegree_X] using hp)
    by_cases hlt : podd.natDegree < 2 * n
    · omega
    · exfalso
      have heq : podd.natDegree = 2 * n := by omega
      have hne : podd.coeff (2 * n) ≠ 0 := by
        rw [← heq]
        intro h0
        have hp0 : podd = 0 := leadingCoeff_eq_zero.mp h0
        rw [hp0, natDegree_zero] at heq
        omega
      have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * n)) hpodd_comp
      rw [coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul, coeff_neg] at hc
      exact hne (by linarith)
  set E : ℝ[X] := 1 - X * podd
  have hE_even : E.comp (-X) = E := by
    simp only [E, sub_comp, one_comp, mul_comp, X_comp, hpodd_comp]
    ring
  have hE_deg : E.natDegree ≤ 2 * n := by
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
    by_cases h0 : podd = 0
    · simp [h0]
    · rw [natDegree_X_mul h0]; omega
  obtain ⟨q, hqdeg, hqcomp⟩ := exists_comp_quadMap_of_even ha hE_even hE_deg
  have hz0 : -(1 + a ^ 2) / (1 - a ^ 2) < -1 := by
    have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
    rw [div_lt_iff₀ h1sub]
    nlinarith [ha.1, ha.2]
  have hqz0 : q.eval (-(1 + a ^ 2) / (1 - a ^ 2)) = 1 := by
    rw [← eval_quadMap_zero, ← eval_comp, hqcomp]
    simp [E]
  obtain ⟨_, hpole_le, _⟩ :=
    bernstein_pole_optimality hn (spec_bernsteinPair ha) (spec_finite_count_lt hn) hz0
  have hbound := hpole_le q hqdeg
  rw [hqz0, abs_one, one_mul, spec_bernsteinLPoly_eq_chebLPoly] at hbound
  have hden_pos : 0 < |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))| :=
    abs_pos.mpr (chebLPoly_eval_pole_ne_zero ha n)
  have hq_ge :
      bernsteinR (specBeta a) n / |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))| ≤
        supNormOn (Set.Icc (-1) 1)
          (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) := by
    rw [div_le_iff₀ hden_pos, mul_comm]
    exact hbound
  have hc_nonneg : 0 ≤ Real.sqrt 2 / Real.sqrt (1 + a ^ 2) := by positivity
  have hE_norm :
      supNormOn (invDomain a) (fun x ↦ podd.eval x - x⁻¹) =
        supNormOn (Set.Icc a 1) (fun x ↦ q.eval ((quadMap a).eval x) / x) := by
    rw [supNormOn_invDomain_eq_Icc_of_odd hpodd_odd_eval]
    have hcongr : Set.EqOn (fun x ↦ podd.eval x - x⁻¹)
        (fun x ↦ -(q.eval ((quadMap a).eval x) / x)) (Set.Icc a 1) := by
      intro x hx
      dsimp only
      have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha.1 hx.1)
      have hev : q.eval ((quadMap a).eval x) = 1 - x * podd.eval x := by
        rw [← eval_comp, hqcomp]; simp [E]
      rw [hev]
      field_simp [hxne]
      ring
    rw [supNormOn_congr hcongr, supNormOn_neg]
  calc
    optError n a
        = (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
            (bernsteinR (specBeta a) n /
              |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))|) :=
          optError_eq_bernstein_ratio ha hn
    _ ≤ (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
          supNormOn (Set.Icc (-1) 1)
            (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) :=
          mul_le_mul_of_nonneg_left hq_ge hc_nonneg
    _ = supNormOn (Set.Icc a 1) (fun x ↦ q.eval ((quadMap a).eval x) / x) :=
          (supNormOn_Icc_eq_weighted_quadMap ha q).symm
    _ = supNormOn (invDomain a) (fun x ↦ podd.eval x - x⁻¹) := hE_norm.symm
    _ ≤ supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) := hstep1

/-- Uniqueness of the optimal matrix inversion polynomial among all polynomials of degree `≤ 2n`
(and in particular all polynomials of degree `≤ 2n - 1`):
`‖p - 1/·‖_{∞, S(a)} = ε_{2n-1}(a) ↔ p = P_{2n-1}(·; a)` (`main.tex`, Theorem 1 & Prop. A.1). -/
theorem optInvPoly_unique {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * n) :
    supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) = optError n a ↔
      p = optInvPoly n a := by
  constructor
  · intro heq
    have hcont_p : ContinuousOn (fun x ↦ p.eval x - x⁻¹) (invDomain a) := by
      refine p.continuous.continuousOn.sub (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ ?_)
      exact ne_zero_of_mem_invDomain ha.1 hx
    have hbdd_p := bddAbove_abs_image_of_continuousOn (isCompact_invDomain a) hcont_p
    let podd : ℝ[X] := C (1 / 2 : ℝ) * (p - p.comp (-X))
    let peven : ℝ[X] := C (1 / 2 : ℝ) * (p + p.comp (-X))
    have hp_split : p = podd + peven := by
      simp only [podd, peven]
      have h2 : (C (1 / 2 : ℝ) : ℝ[X]) + C (1 / 2 : ℝ) = 1 := by
        rw [← C_add, ← C_1]; norm_num
      linear_combination -p * h2
    have hpodd_eval : ∀ x : ℝ,
        podd.eval x - x⁻¹ = ((p.eval x - x⁻¹) - (p.eval (-x) - (-x)⁻¹)) / 2 := by
      intro x
      simp only [podd, eval_mul, eval_C, eval_sub, eval_comp, eval_neg, eval_X, inv_neg]
      ring
    have hpodd_comp : podd.comp (-X) = -podd := by
      simp only [podd, mul_comp, C_comp, sub_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
      ring
    have hpeven_comp : peven.comp (-X) = peven := by
      simp only [peven, mul_comp, C_comp, add_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X]
      ring
    have hpodd_deg : podd.natDegree ≤ 2 * n - 1 := by
      have hle : podd.natDegree ≤ 2 * n := by
        refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_sub_le _ _) (max_le hp ?_))
        exact le_trans natDegree_comp_le (by simpa [natDegree_neg, natDegree_X] using hp)
      by_cases hlt : podd.natDegree < 2 * n
      · omega
      · exfalso
        have hEq : podd.natDegree = 2 * n := by omega
        have hne : podd.coeff (2 * n) ≠ 0 := by
          rw [← hEq]
          intro h0
          have hp0 : podd = 0 := leadingCoeff_eq_zero.mp h0
          rw [hp0, natDegree_zero] at hEq
          omega
        have hc := congrArg (fun q : ℝ[X] ↦ q.coeff (2 * n)) hpodd_comp
        rw [coeff_comp_neg_X, pow_mul, neg_one_sq, one_pow, one_mul, coeff_neg] at hc
        exact hne (by linarith)
    -- Step 1: Prove `podd = optInvPoly n a` via `bernstein_pole_optimality`.
    have hpodd_err : supNormOn (invDomain a) (fun x ↦ podd.eval x - x⁻¹) = optError n a := by
      apply le_antisymm
      · rw [← heq, supNormOn_congr (fun x _ ↦ hpodd_eval x)]
        exact supNormOn_oddPart_le (le_of_lt ha.2) hbdd_p
      · exact optInvPoly_min_le ha hn (by omega)
    set E : ℝ[X] := 1 - X * podd
    have hE_even : E.comp (-X) = E := by
      simp only [E, sub_comp, one_comp, mul_comp, X_comp, hpodd_comp]; ring
    have hE_deg : E.natDegree ≤ 2 * n := by
      refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
      by_cases h0 : podd = 0
      · simp [h0]
      · rw [natDegree_X_mul h0]; omega
    obtain ⟨q, hqdeg, hqcomp⟩ := exists_comp_quadMap_of_even ha hE_even hE_deg
    have hz0 : -(1 + a ^ 2) / (1 - a ^ 2) < -1 := by
      have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      rw [div_lt_iff₀ h1sub]; nlinarith [ha.1, ha.2]
    have hqz0 : q.eval (-(1 + a ^ 2) / (1 - a ^ 2)) = 1 := by
      rw [← eval_quadMap_zero, ← eval_comp, hqcomp]; simp [E]
    have hpodd_odd_eval : ∀ x ∈ invDomain a,
        podd.eval (-x) - (-x)⁻¹ = -(podd.eval x - x⁻¹) := by
      intro x _
      have h := congrArg (eval x) hpodd_comp
      simp only [eval_comp, eval_neg, eval_X] at h
      rw [h, inv_neg]; ring
    have hq_norm :
        supNormOn (Set.Icc (-1) 1)
            (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) =
          bernsteinR (specBeta a) n /
            |(bernsteinLPoly (specBeta a) n).eval (-(1 + a ^ 2) / (1 - a ^ 2))| := by
      have hE_norm :
          supNormOn (invDomain a) (fun x ↦ podd.eval x - x⁻¹) =
            supNormOn (Set.Icc a 1) (fun x ↦ q.eval ((quadMap a).eval x) / x) := by
        rw [supNormOn_invDomain_eq_Icc_of_odd hpodd_odd_eval]
        have hcongr : Set.EqOn (fun x ↦ podd.eval x - x⁻¹)
            (fun x ↦ -(q.eval ((quadMap a).eval x) / x)) (Set.Icc a 1) := by
          intro x hx
          dsimp only
          have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha.1 hx.1)
          have hev : q.eval ((quadMap a).eval x) = 1 - x * podd.eval x := by
            rw [← eval_comp, hqcomp]; simp [E]
          rw [hev]; field_simp [hxne]; ring
        rw [supNormOn_congr hcongr, supNormOn_neg]
      have hc_ne : Real.sqrt 2 / Real.sqrt (1 + a ^ 2) ≠ 0 :=
        div_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
          (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))
      have hmul :
          (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
              supNormOn (Set.Icc (-1) 1)
                (fun y ↦ q.eval y / Real.sqrt (bernsteinWeight (specAlpha a) y)) =
            (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) *
              (bernsteinR (specBeta a) n /
                |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))|) := by
        rw [← supNormOn_Icc_eq_weighted_quadMap ha q, ← hE_norm, hpodd_err,
          optError_eq_bernstein_ratio ha hn]
      rw [spec_bernsteinLPoly_eq_chebLPoly]
      exact mul_left_cancel₀ hc_ne hmul
    obtain ⟨_, _, hpole_uniq⟩ :=
      bernstein_pole_optimality hn (spec_bernsteinPair ha) (spec_finite_count_lt hn) hz0
    have hq_eq := hpole_uniq q hqdeg hqz0 hq_norm
    rw [spec_bernsteinLPoly_eq_chebLPoly] at hq_eq
    have hpodd_eq : podd = optInvPoly n a := by
      have hX_eq : X * podd = X * optInvPoly n a := by
        rw [X_mul_optInvPoly ha n]
        have h1 : 1 - X * podd = C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
            (chebLPoly n a).comp (quadMap a) := by
          calc
            1 - X * podd = E := rfl
            _ = q.comp (quadMap a) := hqcomp.symm
            _ = (C (((chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))⁻¹) *
                  chebLPoly n a).comp (quadMap a) := by rw [hq_eq]
            _ = _ := by simp [mul_comp, C_comp]
        linear_combination -h1
      exact mul_left_cancel₀ X_ne_zero hX_eq
    -- Step 2: Prove `peven = 0` by evaluating at the `2n + 2` equioscillation points `±x_k`.
    obtain ⟨y, hy_anti, hymem, hyval⟩ :=
      bernstein_exists_equiosc_nodes (n := n) (spec_bernsteinPair ha)
    let xNode : Fin (n + 1) → ℝ :=
      fun k ↦ Real.sqrt ((1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y k)
    have hx_mem : ∀ k : Fin (n + 1), xNode k ∈ Set.Icc a 1 := by
      intro k
      have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have hge : a ^ 2 ≤ (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y k := by
        nlinarith [(hymem k).1, h1sub]
      have hle : (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y k ≤ 1 := by
        nlinarith [(hymem k).2, h1sub]
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq (le_of_lt ha.1)]; exact Real.sqrt_le_sqrt hge
      · rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle
    have hx_quad : ∀ k : Fin (n + 1), (quadMap a).eval (xNode k) = y k := by
      intro k
      have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have hge : 0 ≤ (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y k :=
        le_trans (sq_nonneg a) (by nlinarith [(hymem k).1, h1sub])
      rw [eval_quadMap, Real.sq_sqrt hge]
      field_simp [ne_of_gt h1sub]
      ring
    have hx_anti : StrictAnti xNode := by
      intro i j hij
      have h1sub : 0 < 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
      have hlt : (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y j <
          (1 + a ^ 2) / 2 + (1 - a ^ 2) / 2 * y i := by nlinarith [hy_anti hij, h1sub]
      exact Real.sqrt_lt_sqrt
        (le_trans (sq_nonneg a) (by nlinarith [(hymem j).1, h1sub])) hlt
    have hpeven_zero_at : ∀ k : Fin (n + 1), peven.eval (xNode k) = 0 := by
      intro k
      have hxk_pos : 0 < xNode k := lt_of_lt_of_le ha.1 (hx_mem k).1
      have hopt_abs : |(optInvPoly n a).eval (xNode k) - (xNode k)⁻¹| = optError n a := by
        rw [optInvPoly_eval_ne_zero ha n (ne_of_gt hxk_pos)]
        have hqeval : (2 * (xNode k) ^ 2 - (1 + a ^ 2)) / (1 - a ^ 2) = y k := by
          rw [← eval_quadMap, hx_quad k]
        rw [hqeval, optError_eq_bernstein_ratio ha hn]
        have hsub : 1 / xNode k -
            (chebLPoly n a).eval (y k) /
              (xNode k * (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))) - (xNode k)⁻¹ =
            -((chebLPoly n a).eval (y k) /
              (xNode k * (chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2)))) := by ring
        rw [hsub, abs_neg, abs_div, abs_mul, abs_of_pos hxk_pos]
        have hLk : |(chebLPoly n a).eval (y k)| =
            bernsteinR (specBeta a) n * Real.sqrt (bernsteinWeight (specAlpha a) (y k)) := by
          have hwpos : 0 < Real.sqrt (bernsteinWeight (specAlpha a) (y k)) :=
            Real.sqrt_pos.mpr (bernsteinWeight_pos (spec_bernsteinPair ha) (hymem k))
          have h1 := hyval k
          rw [spec_bernsteinLPoly_eq_chebLPoly, div_eq_iff (ne_of_gt hwpos)] at h1
          rw [h1, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_pos (bernsteinR_pos _ _), abs_of_pos hwpos]
        have hwk : Real.sqrt (bernsteinWeight (specAlpha a) (y k)) =
            (Real.sqrt 2 / Real.sqrt (1 + a ^ 2)) * xNode k := by
          rw [← hx_quad k, spec_bernsteinWeight_quadMap ha (xNode k),
            Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.sqrt_sq (le_of_lt hxk_pos)]
          ring
        rw [hLk, hwk]
        have hden_ne : |(chebLPoly n a).eval (-(1 + a ^ 2) / (1 - a ^ 2))| ≠ 0 :=
          abs_ne_zero.mpr (chebLPoly_eval_pole_ne_zero ha n)
        have hsqa : Real.sqrt (1 + a ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
        field_simp [ne_of_gt hxk_pos, hden_ne, hsqa]
      have hpos_le : |((optInvPoly n a).eval (xNode k) - (xNode k)⁻¹) + peven.eval (xNode k)| ≤
          optError n a := by
        have h1 := abs_le_supNormOn hbdd_p (Icc_subset_invDomain a (hx_mem k))
        rw [heq] at h1
        have hval : p.eval (xNode k) - (xNode k)⁻¹ =
            ((optInvPoly n a).eval (xNode k) - (xNode k)⁻¹) + peven.eval (xNode k) := by
          conv_lhs => rw [hp_split, hpodd_eq]
          simp only [eval_add]; ring
        rwa [hval] at h1
      have hneg_le : |-((optInvPoly n a).eval (xNode k) - (xNode k)⁻¹) + peven.eval (xNode k)| ≤
          optError n a := by
        have hmem_neg : -xNode k ∈ invDomain a :=
          neg_mem_invDomain_iff.mpr (Icc_subset_invDomain a (hx_mem k))
        have h1 := abs_le_supNormOn hbdd_p hmem_neg
        rw [heq] at h1
        have hev_neg : peven.eval (-xNode k) = peven.eval (xNode k) := by
          have h := congrArg (eval (xNode k)) hpeven_comp
          simpa [eval_comp] using h
        have hval : p.eval (-xNode k) - (-xNode k)⁻¹ =
            -((optInvPoly n a).eval (xNode k) - (xNode k)⁻¹) + peven.eval (xNode k) := by
          conv_lhs => rw [hp_split, hpodd_eq]
          simp only [eval_add, optInvPoly_eval_neg ha n, hev_neg, inv_neg]; ring
        rwa [hval] at h1
      set s := (optInvPoly n a).eval (xNode k) - (xNode k)⁻¹
      set e := peven.eval (xNode k)
      have hs_cases := eq_or_eq_neg_of_abs_eq hopt_abs
      have h1' := abs_le.mp hpos_le
      have h2' := abs_le.mp hneg_le
      rcases hs_cases with hs | hs <;> linarith
    -- `peven` is even and vanishes at `xNode k` for all `n + 1` points, so it vanishes at
    -- `±xNode k` (`2n + 2` distinct points), exceeding its degree `≤ 2n`.
    let Spos : Finset ℝ := Finset.univ.image xNode
    let Sneg : Finset ℝ := Finset.univ.image (fun k ↦ -xNode k)
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨j, _, hj⟩
      have h1 : 0 < xNode i := lt_of_lt_of_le ha.1 (hx_mem i).1
      have h2 : 0 < xNode j := lt_of_lt_of_le ha.1 (hx_mem j).1
      linarith
    have hcard_pos : Spos.card = n + 1 := by
      rw [Finset.card_image_of_injective _ hx_anti.injective, Finset.card_univ, Fintype.card_fin]
    have hcard_neg : Sneg.card = n + 1 := by
      have hinj_neg : Function.Injective (fun k : Fin (n + 1) ↦ -xNode k) :=
        neg_injective.comp hx_anti.injective
      rw [Finset.card_image_of_injective _ hinj_neg, Finset.card_univ, Fintype.card_fin]
    have hcard_union : (Spos ∪ Sneg).card = 2 * n + 2 := by
      rw [Finset.card_union_of_disjoint hdisj, hcard_pos, hcard_neg]; omega
    have hpeven_deg : peven.natDegree ≤ 2 * n := by
      refine le_trans (natDegree_C_mul_le _ _) (le_trans (natDegree_add_le _ _) (max_le hp ?_))
      exact le_trans natDegree_comp_le (by simpa [natDegree_neg, natDegree_X] using hp)
    have hpeven_zero : peven = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' peven (Spos ∪ Sneg) ?_ ?_
      · intro z hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · rcases Finset.mem_image.mp hz1 with ⟨k, _, rfl⟩
          exact hpeven_zero_at k
        · rcases Finset.mem_image.mp hz2 with ⟨k, _, rfl⟩
          have hev_neg : peven.eval (-xNode k) = peven.eval (xNode k) := by
            have h := congrArg (eval (xNode k)) hpeven_comp
            simpa [eval_comp] using h
          rw [hev_neg]
          exact hpeven_zero_at k
      · rw [hcard_union]; omega
    rw [hp_split, hpodd_eq, hpeven_zero, add_zero]
  · intro heq
    rw [heq]
    exact optInvPoly_error_eq ha hn

/-- Theorem 1 (`thm:maintext`, `main.tex:140–163`), `IsLeast` formulation over all polynomials
of degree `≤ 2n - 1`. -/
theorem optInvPoly_isLeast {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { ε : ℝ | ∃ p : ℝ[X], p.natDegree ≤ 2 * n - 1 ∧
        ε = supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) }
      (optError n a) := by
  refine ⟨⟨optInvPoly n a, le_of_eq (optInvPoly_natDegree ha hn),
    (optInvPoly_error_eq ha hn).symm⟩, ?_⟩
  rintro ε ⟨p, hp, rfl⟩
  exact optInvPoly_min_le ha hn (by omega)

/-- Proposition A.1 (`thm:main`, `main.tex:439–454`), `IsLeast` formulation over all odd
polynomials of exact degree `2n - 1`. -/
theorem optInvPoly_isLeast_odd {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {n : ℕ} (hn : 1 ≤ n) :
    IsLeast
      { ε : ℝ | ∃ p : ℝ[X], p.comp (-X) = -p ∧ p.natDegree = 2 * n - 1 ∧
        ε = supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) }
      (optError n a) := by
  refine ⟨⟨optInvPoly n a, optInvPoly_comp_neg_X ha n, optInvPoly_natDegree ha hn,
    (optInvPoly_error_eq ha hn).symm⟩, ?_⟩
  rintro ε ⟨p, _, hp, rfl⟩
  exact optInvPoly_min_le ha hn (by omega)

/-! ### Exact degree formula and asymptotic scaling (Section 2.1, Eq. (6)) -/

/-- Exact equivalence for achieving uniform error `≤ ε` (`main.tex`, Section 2.1, Eq. (6)):
for `a ∈ (0, 1)`, `ε > 0`, and `1 ≤ n`, `ε_{2n-1}(a) ≤ ε ↔ optDegreeReal a ε ≤ n`. -/
theorem optError_le_iff {a ε : ℝ} (ha : a ∈ Set.Ioo 0 1) (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    optError n a ≤ ε ↔ optDegreeReal a ε ≤ n := by
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 + a := by linarith [ha.1]
  have ha2 : 0 < 1 - a := by linarith [ha.2]
  have hden_pos : 0 < Real.log (1 + a) - Real.log (1 - a) :=
    sub_pos.mpr (Real.log_lt_log ha2 (by linarith [ha.1]))
  unfold optError optDegreeReal
  rw [div_le_iff₀ hden_pos]
  have hpow : (1 + a) ^ (n - 1) = (1 + a) ^ n / (1 + a) := by
    rw [eq_div_iff (ne_of_gt ha1)]
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  have hrew : (1 - a) ^ n / (a * ((1 + a) ^ n / (1 + a))) =
      ((1 - a) / (1 + a)) ^ n * ((1 + a) / a) := by
    rw [div_pow]
    field_simp [ne_of_gt ha0, ne_of_gt ha1]
  rw [hrew]
  have hpos_lhs : 0 < ((1 - a) / (1 + a)) ^ n * ((1 + a) / a) :=
    mul_pos (pow_pos (div_pos ha2 ha1) n) (div_pos ha1 ha0)
  rw [← Real.log_le_log_iff hpos_lhs hε,
    Real.log_mul (ne_of_gt (pow_pos (div_pos ha2 ha1) n)) (ne_of_gt (div_pos ha1 ha0)),
    Real.log_pow, Real.log_div (ne_of_gt ha2) (ne_of_gt ha1),
    Real.log_div (ne_of_gt ha1) (ne_of_gt ha0),
    Real.log_div one_ne_zero (ne_of_gt hε), Real.log_div one_ne_zero (ne_of_gt ha0),
    Real.log_one]
  constructor <;> intro h <;> nlinarith

/-- Minimal `n ≥ 1` achieving `optError n a ≤ ε` equals `⌈optDegreeReal a ε⌉₊` whenever
`optDegreeReal a ε > 0` (in particular whenever `ε < (1 + a) / a`), matching
`main.tex`, Section 2.1, Eq. (6) (`eq: optimal poly degree`). -/
theorem optDegree_ceiling_spec {a ε : ℝ} (ha : a ∈ Set.Ioo 0 1) (hε : 0 < ε)
    (hpos : 0 < optDegreeReal a ε) :
    let n₀ := Nat.ceil (optDegreeReal a ε)
    1 ≤ n₀ ∧ optError n₀ a ≤ ε ∧ ∀ n : ℕ, 1 ≤ n → optError n a ≤ ε → n₀ ≤ n := by
  intro n₀
  have hn0 : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
  refine ⟨hn0, (optError_le_iff ha hε hn0).mpr (Nat.le_ceil _), ?_⟩
  intro n hn herr
  exact Nat.ceil_le.mpr ((optError_le_iff ha hε hn).mp herr)

/-- Asymptotic scaling (`main.tex`, Section 2.1, Eq. (6)): for fixed `ε > 0`, as `κ → ∞`
with `a = 1 / κ`, `optDegreeReal (1 / κ) ε / ((1 / 2) * κ * log (κ / ε)) → 1`. -/
theorem tendsto_optDegree_div_half_kappa_log {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto
      (fun κ : ℝ ↦ optDegreeReal (1 / κ) ε / ((1 / 2) * κ * Real.log (κ / ε)))
      Filter.atTop (nhds 1) := by
  -- Step 1: `κ * (log(1 + κ⁻¹) - log(1 - κ⁻¹)) → 2` as `κ → ∞`.
  have hderiv : HasDerivAt Real.log 1 (1 : ℝ) := by
    simpa using Real.hasDerivAt_log (one_ne_zero : (1 : ℝ) ≠ 0)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hinv : Filter.Tendsto (fun κ : ℝ ↦ κ⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact inv_ne_zero (ne_of_gt hκ)
  have hneg_inv : Filter.Tendsto (fun κ : ℝ ↦ -κ⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).neg, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ hκ
    exact neg_ne_zero.mpr (inv_ne_zero (ne_of_gt hκ))
  have hlog_pos : Filter.Tendsto (fun κ : ℝ ↦ κ * Real.log (1 + κ⁻¹)) Filter.atTop (nhds 1) := by
    have h1 := hslope.comp hinv
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ _
    simp [Function.comp_apply, Real.log_one, smul_eq_mul]
  have hlog_neg : Filter.Tendsto (fun κ : ℝ ↦ -(κ * Real.log (1 - κ⁻¹))) Filter.atTop (nhds 1) := by
    have h1 := hslope.comp hneg_inv
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ _
    simp only [Function.comp_apply, Real.log_one, sub_zero, smul_eq_mul, inv_neg, inv_inv,
      ← sub_eq_add_neg]
    ring
  have hden :
      Filter.Tendsto (fun κ : ℝ ↦ κ * (Real.log (1 + 1 / κ) - Real.log (1 - 1 / κ)))
        Filter.atTop (nhds 2) := by
    have hsum := hlog_pos.add hlog_neg
    norm_num at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with κ _
    rw [one_div]
    ring
  -- Step 2: `(log(1/ε) + log κ + log(1 + 1/κ)) / log(κ / ε) → 1`.
  have hlog_inf : Filter.Tendsto (fun κ : ℝ ↦ Real.log (κ / ε)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.Tendsto.atTop_div_const hε Filter.tendsto_id)
  have hlog1 : Filter.Tendsto (fun κ : ℝ ↦ Real.log (1 + 1 / κ)) Filter.atTop (nhds 0) := by
    have hinvR : Filter.Tendsto (fun κ : ℝ ↦ (1 : ℝ) / κ) Filter.atTop (nhds 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
    have h1 : Filter.Tendsto (fun κ : ℝ ↦ 1 + 1 / κ) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hinvR
    have h2 : Filter.Tendsto (fun κ : ℝ ↦ Real.log (1 + 1 / κ)) Filter.atTop (nhds (Real.log 1)) :=
      (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h1
    simpa [Real.log_one] using h2
  have hnum :
      Filter.Tendsto
        (fun κ : ℝ ↦ (Real.log (1 / ε) + Real.log (1 / (1 / κ)) + Real.log (1 + 1 / κ)) /
          Real.log (κ / ε))
        Filter.atTop (nhds 1) := by
    have hzero : Filter.Tendsto (fun κ : ℝ ↦ Real.log (1 + 1 / κ) / Real.log (κ / ε))
        Filter.atTop (nhds 0) :=
      hlog1.div_atTop hlog_inf
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.add hzero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 1 (2 * ε))] with κ hκ
    have hκ0 : 0 < κ :=
      lt_of_lt_of_le (by norm_num) (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hκ))
    have hκe : 1 < κ / ε := by
      rw [one_lt_div hε]
      linarith [lt_of_le_of_lt (le_max_right (1 : ℝ) (2 * ε)) hκ]
    have hlog_ne : Real.log (κ / ε) ≠ 0 := ne_of_gt (Real.log_pos hκe)
    have hlog_eq : Real.log (1 / ε) + Real.log (1 / (1 / κ)) = Real.log (κ / ε) := by
      rw [one_div_one_div, Real.log_div one_ne_zero (ne_of_gt hε), Real.log_one,
        Real.log_div (ne_of_gt hκ0) (ne_of_gt hε)]
      ring
    rw [hlog_eq, add_div, div_self hlog_ne]
  -- Step 3: Combine numerator and denominator limits.
  have hcomb :
      Filter.Tendsto
        (fun κ : ℝ ↦
          ((Real.log (1 / ε) + Real.log (1 / (1 / κ)) + Real.log (1 + 1 / κ)) /
            Real.log (κ / ε)) /
          ((1 / 2) * (κ * (Real.log (1 + 1 / κ) - Real.log (1 - 1 / κ)))))
        Filter.atTop (nhds 1) := by
    have h := hnum.div (tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.mul hden) (by norm_num)
    have h1 : (1 : ℝ) / (1 / 2 * 2) = 1 := by norm_num
    rw [h1] at h
    exact h.congr (fun _ ↦ rfl)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 1 (2 * ε))] with κ hκ
  have hκ1 : 1 < κ := lt_of_le_of_lt (le_max_left _ _) hκ
  have hκe : 1 < κ / ε := by
    rw [one_lt_div hε]
    linarith [lt_of_le_of_lt (le_max_right (1 : ℝ) (2 * ε)) hκ]
  have hlog_ne : Real.log (κ / ε) ≠ 0 := ne_of_gt (Real.log_pos hκe)
  have hden_ne : Real.log (1 + 1 / κ) - Real.log (1 - 1 / κ) ≠ 0 := by
    have h1 : 0 < 1 - 1 / κ := by
      rw [sub_pos, div_lt_one (by linarith)]; exact hκ1
    have h2 : 1 - 1 / κ < 1 + 1 / κ := by
      have : 0 < 1 / κ := div_pos one_pos (by linarith); linarith
    exact ne_of_gt (sub_pos.mpr (Real.log_lt_log h1 h2))
  unfold optDegreeReal
  field_simp [ne_of_gt (by linarith : (0 : ℝ) < κ), hlog_ne, hden_ne]

/-! ### Section 3 amplitude bound and concrete non-degenerate witnesses -/

/-- Section 3 (`main.tex:326`): any `ε`-approximation `p` to `1 / x` on `S(a)` satisfies
`‖p‖_{∞, S(a)} ≤ 1 / a + ε`. -/
theorem supNormOn_le_inv_add_error {a ε : ℝ} (ha : a ∈ Set.Ioo 0 1) {p : ℝ[X]}
    (herr : supNormOn (invDomain a) (fun x ↦ p.eval x - x⁻¹) ≤ ε) :
    supNormOn (invDomain a) (fun x ↦ p.eval x) ≤ a⁻¹ + ε := by
  have hcont : ContinuousOn (fun x ↦ p.eval x - x⁻¹) (invDomain a) :=
    p.continuous.continuousOn.sub
      (ContinuousOn.inv₀ continuousOn_id fun x hx ↦ ne_zero_of_mem_invDomain ha.1 hx)
  have hbdd := bddAbove_abs_image_of_continuousOn (isCompact_invDomain a) hcont
  refine supNormOn_le_of_forall_abs_le (invDomain_nonempty (le_of_lt ha.2)) fun x hx ↦ ?_
  have habs_x : a ≤ |x| := ((mem_invDomain_iff_abs (le_of_lt ha.1)).mp hx).1
  have hinv_le : |x⁻¹| ≤ a⁻¹ := by
    rw [abs_inv]
    exact inv_anti₀ ha.1 habs_x
  have hd : |p.eval x - x⁻¹| ≤ ε := le_trans (abs_le_supNormOn hbdd hx) herr
  calc
    |p.eval x| = |(p.eval x - x⁻¹) + x⁻¹| := by ring_nf
    _ ≤ |p.eval x - x⁻¹| + |x⁻¹| := abs_add_le _ _
    _ ≤ ε + a⁻¹ := add_le_add hd hinv_le
    _ = a⁻¹ + ε := add_comm _ _

/-- Concrete non-degenerate intended-domain witness for Theorem 1 (`thm:maintext`) and
Proposition A.1 (`thm:main`) at `n = 2`, `a = 1/3` (`κ = 3`): `P_3(·; 1/3)` is odd of exact
degree `3`, vanishes at `0`, and attains exact optimal error `ε_3(1/3) = 1`. -/
theorem optInvPoly_concrete_witness :
    ((1 / 3 : ℝ) ∈ Set.Ioo 0 1) ∧
    (1 ≤ (2 : ℕ)) ∧
    (optInvPoly 2 (1 / 3)).natDegree = 3 ∧
    (optInvPoly 2 (1 / 3)).eval 0 = 0 ∧
    optError 2 (1 / 3) = 1 ∧
    supNormOn (invDomain (1 / 3)) (fun x ↦ (optInvPoly 2 (1 / 3)).eval x - x⁻¹) = 1 := by
  have ha : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have herr : optError 2 (1 / 3) = 1 := by
    unfold optError
    norm_num
  refine ⟨ha, by omega, optInvPoly_natDegree ha (by omega), optInvPoly_eval_zero ha 2, herr, ?_⟩
  rw [optInvPoly_error_eq ha (by omega), herr]

/-- Concrete non-degenerate intended-domain witness for the repaired Theorem 2 (`thm:bernstein`)
at `N = 2`, `n = 2`, `a = 1/3` (`α₁ = -5/4`, `α₂ = ∞`, `β₁ = -1/2`, `β₂ = 0`). -/
theorem bernstein_concrete_witness :
    Even (2 : ℕ) ∧ (1 ≤ (2 : ℕ)) ∧
    (∀ j : Fin 2, BernsteinPair (specAlpha (1 / 3) j) (specBeta (1 / 3) j)) ∧
    (Finset.univ.filter (fun j : Fin 2 ↦ specAlpha (1 / 3) j ≠ ⊤)).card < 2 * 2 ∧
    IsLeast
      { M : ℝ | ∃ c : Fin 2 → ℝ,
        M = supNormOn (Set.Icc (-1) 1)
          (fun x ↦ (monicPolyOfCoeffs c).eval x /
            Real.sqrt (bernsteinWeight (specAlpha (1 / 3)) x)) }
      (bernsteinR (specBeta (1 / 3)) 2) := by
  have ha : (1 / 3 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  exact ⟨⟨1, rfl⟩, by omega, spec_bernsteinPair ha, spec_finite_count_lt (by omega),
    bernstein_isLeast (by omega) (spec_bernsteinPair ha) (spec_finite_count_lt (by omega))⟩

end Papers.arxiv_2507_15537
