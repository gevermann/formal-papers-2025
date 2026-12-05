module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formal Counterexamples & Sharp Repairs for Source Discrepancies in `arXiv:2504.05130`

Machine-checked counterexamples (`¬ ...`) and sharp repaired inequalities under standard Lean
axioms corresponding to the four mathematical errata documented in
`README.md#formalization-notes` for `main.tex`:

1. **Eq. `(3.30)` (`\label{nsf:026}`, `main.tex` line 623)**:
   `erratum_eq_3_30_false_at_zero` disproves the literal $t = 0$ inequality
   $\int_{-1}^1 \Theta_x(x, 0)^2\,dx \le (\mathfrak{c}_1 + 1)\,\mathcal{E}(0)$ using the smooth
   Dirichlet-admissible family $\Theta_{0, k}(x) = \sin(k \pi x)^2 \ge 0$ ($\Theta_{0, k}(\pm 1)
   = 0$), whose $L^2$ gradient norm is $k^2 \pi^2 \to \infty$ while its initial energy stays
   bounded by $2$. Adding $+\|\Theta_x(0)\|_{L^2(-1, 1)}^2$ on the right-hand side restores
   validity (`LagrangianNSFSol.thetax_weighted_energy_bound`).
2. **Eq. `(3.36)` (`\label{nsf:032}`, `main.tex` line 667)**:
   `erratum_eq_3_36_pos_exp_unbounded` disproves uniform boundedness of
   $\int_0^t e^{+\mathfrak{c}_1 s / 2}\,ds$ on $[0, \infty)$ for $\mathfrak{c}_1 > 0$, and
   `erratum_eq_3_36_neg_exp_bounded` proves the sharp corrected bound
   $\int_0^t e^{-\mathfrak{c}_1 s / 2}\,ds < 2 / \mathfrak{c}_1$.
3. **Eq. `(3.25)` (`\label{def:nsf-energy}`, `main.tex` lines 564–565)**:
   `erratum_eq_3_25_missing_t_fails` proves that omitting $t$ in $e^{\mathfrak{c}_1}$ breaks both
   $\mathcal{E}(0) = \mathcal{E}_0$ and uniform domination of $e^{\mathfrak{c}_1 t}$ on
   $[0, \infty)$.
4. **Eqs. `(1.6)`, `(1.12)`, `(3.28)`–`(3.34)` (`main.tex` lines 113, 154, 606–617)**:
   `erratum_exponential_not_polynomial_bounded` proves that exponential-in-energy Grönwall factors
   $E_0\,e^{\alpha E_0}$ ($\alpha > 0$) cannot be bounded globally on $(0, \infty)$ by
   $C\,(E_0 + E_0^3)$ for any data-independent $C$, whereas
   `erratum_sublevel_exponential_polynomial_bounded` proves uniform polynomial domination on every
   bounded energy sublevel $E_0 \in [0, E_{\max}]$.
-/

open Filter MeasureTheory Real

namespace Papers.arxiv_2504_05130

public section

noncomputable section

/-- Smooth, non-negative, homogeneous-Dirichlet initial temperature profile
$\Theta_{0, k}(x) = \sin(k \pi x)^2$ on $[-1, 1]$ (`k : ℕ`, $k \ge 1$). -/
@[expose] def oscillatoryDirichletTemp (k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * Real.pi * x) ^ 2

/-- Spatial derivative $\partial_x \Theta_{0, k}(x) = k \pi \sin(2 k \pi x)$. -/
theorem hasDerivAt_oscillatoryDirichletTemp (k : ℕ) (x : ℝ) :
    HasDerivAt (oscillatoryDirichletTemp k)
      ((k : ℝ) * Real.pi * Real.sin (2 * (k : ℝ) * Real.pi * x)) x := by
  unfold oscillatoryDirichletTemp
  have hlin : HasDerivAt (fun z : ℝ ↦ (k : ℝ) * Real.pi * z) ((k : ℝ) * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
  have hsin := hlin.sin.pow 2
  convert hsin using 1
  have h2 : 2 * (k : ℝ) * Real.pi * x = 2 * ((k : ℝ) * Real.pi * x) := by ring
  rw [h2, Real.sin_two_mul]
  ring

/-- Boundary admissibility and non-negativity of $\Theta_{0, k}$ on $[-1, 1]$, together with exact
$L^2$ gradient identity $\int_{-1}^1 (\Theta_{0, k}'(x))^2\,dx = k^2 \pi^2$ and $L^2$ bound
$\int_{-1}^1 \Theta_{0, k}(x)^2\,dx \le 2$. -/
theorem oscillatoryDirichletTemp_properties {k : ℕ} (hk : 1 ≤ k) :
    oscillatoryDirichletTemp k (-1) = 0 ∧
    oscillatoryDirichletTemp k 1 = 0 ∧
    (∀ x : ℝ, 0 ≤ oscillatoryDirichletTemp k x) ∧
    (∫ x in (-1 : ℝ)..1, oscillatoryDirichletTemp k x ^ 2 ≤ 2) ∧
    (∫ x in (-1 : ℝ)..1,
      ((k : ℝ) * Real.pi * Real.sin (2 * (k : ℝ) * Real.pi * x)) ^ 2 =
      (k : ℝ) ^ 2 * Real.pi ^ 2) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨?_, ?_, fun _ ↦ sq_nonneg _, ?_, ?_⟩
  · unfold oscillatoryDirichletTemp
    have h1 : (k : ℝ) * Real.pi * (-1 : ℝ) = -((k : ℝ) * Real.pi) := by ring
    rw [h1, Real.sin_neg, ← Int.cast_natCast k, Real.sin_int_mul_pi]; ring
  · unfold oscillatoryDirichletTemp
    rw [mul_one, ← Int.cast_natCast k, Real.sin_int_mul_pi]; ring
  · have hc : Continuous (fun x : ℝ ↦ oscillatoryDirichletTemp k x ^ 2) := by
      unfold oscillatoryDirichletTemp; fun_prop
    have hm := intervalIntegral.integral_mono_on (f := fun x : ℝ ↦ oscillatoryDirichletTemp k x ^ 2)
      (g := fun _ : ℝ ↦ (1 : ℝ)) (by norm_num : (-1 : ℝ) ≤ 1)
      (hc.intervalIntegrable (-1) 1) (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun x _ ↦ by
        dsimp only [oscillatoryDirichletTemp]
        have hs : Real.sin ((k : ℝ) * Real.pi * x) ^ 2 ≤ 1 := Real.sin_sq_le_one _
        have hnn : 0 ≤ Real.sin ((k : ℝ) * Real.pi * x) ^ 2 := sq_nonneg _
        nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  · have hsin_int : ∫ x in (-1 : ℝ)..1, Real.sin (2 * (k : ℝ) * Real.pi * x) ^ 2 = 1 := by
      let ω : ℝ := 4 * (k : ℝ) * Real.pi
      have hω_ne : ω ≠ 0 := by dsimp only [ω]; positivity
      let P : ℝ → ℝ := fun x ↦ x / 2 - Real.sin (ω * x) / (2 * ω)
      have hprim : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
          HasDerivAt P (Real.sin (2 * (k : ℝ) * Real.pi * x) ^ 2) x := fun x _ ↦ by
        have hd1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2) x := by
          simpa using (hasDerivAt_id x).div_const 2
        have hd2 : HasDerivAt (fun z : ℝ ↦ Real.sin (ω * z) / (2 * ω))
            (Real.cos (ω * x) / 2) x := by
          have hl : HasDerivAt (fun z : ℝ ↦ ω * z) ω x := by
            simpa using (hasDerivAt_id x).const_mul ω
          convert hl.sin.div_const (2 * ω) using 1
          field_simp
        convert hd1.sub hd2 using 1
        have hcos : Real.cos (ω * x) = 1 - 2 * Real.sin (2 * (k : ℝ) * Real.pi * x) ^ 2 := by
          have h2 : ω * x = 2 * (2 * (k : ℝ) * Real.pi * x) := by dsimp only [ω]; ring
          rw [h2, Real.cos_two_mul, Real.cos_sq']
          ring
        rw [hcos]; ring
      have hc : Continuous (fun x : ℝ ↦ Real.sin (2 * (k : ℝ) * Real.pi * x) ^ 2) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc.intervalIntegrable (-1) 1)]
      dsimp only [P, ω]
      have hs1 : Real.sin (4 * (k : ℝ) * Real.pi * 1) = 0 := by
        have heq : 4 * (k : ℝ) * Real.pi * 1 = ((4 * k : ℕ) : ℤ) * Real.pi := by push_cast; ring
        rw [heq, Real.sin_int_mul_pi]
      have hs2 : Real.sin (4 * (k : ℝ) * Real.pi * (-1)) = 0 := by
        have heq : 4 * (k : ℝ) * Real.pi * (-1) = -(((4 * k : ℕ) : ℤ) * Real.pi) := by
          push_cast; ring
        rw [heq, Real.sin_neg, Real.sin_int_mul_pi, neg_zero]
      rw [hs1, hs2]; ring
    have hpull : (fun x : ℝ ↦ ((k : ℝ) * Real.pi * Real.sin (2 * (k : ℝ) * Real.pi * x)) ^ 2) =
        fun x ↦ ((k : ℝ) ^ 2 * Real.pi ^ 2) * Real.sin (2 * (k : ℝ) * Real.pi * x) ^ 2 := by
      ext x; ring
    rw [hpull, intervalIntegral.integral_const_mul, hsin_int, mul_one]

/-- **Counterexample to literal Eq. `(3.30)` at $t = 0$**: for every
$\mathfrak{c}_1 \ge 0$, it is false that all smooth non-negative Dirichlet-admissible initial
temperatures $\Theta_0$ on $[-1, 1]$ (with $\rho_0 \equiv 1$, $v_0 = v_t(0) = \Theta_t(0) \equiv
0$, so $\mathcal{E}(0) = \int_{-1}^1 \Theta_0^2\,dx$) satisfy
$\int_{-1}^1 (\Theta_0')^2\,dx \le (\mathfrak{c}_1 + 1)\,\int_{-1}^1 \Theta_0^2\,dx$. -/
theorem erratum_eq_3_30_false_at_zero (c₁ : ℝ) :
    ¬ (∀ (Θ₀ Θ₀' : ℝ → ℝ),
        Θ₀ (-1) = 0 → Θ₀ 1 = 0 →
        (∀ x : ℝ, 0 ≤ Θ₀ x) →
        (∀ x : ℝ, HasDerivAt Θ₀ (Θ₀' x) x) →
        (∫ x in (-1 : ℝ)..1, Θ₀' x ^ 2) ≤ (c₁ + 1) * ∫ x in (-1 : ℝ)..1, Θ₀ x ^ 2) := by
  intro hall
  obtain ⟨k, hk_gt⟩ := exists_nat_gt (max 1 (2 * |c₁ + 1| + 1))
  have hk1 : 1 ≤ k := by
    have h1 : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk_gt
    exact_mod_cast h1.le
  obtain ⟨hb_neg, hb_pos, hnn, hint_le2, hgrad_eq⟩ := oscillatoryDirichletTemp_properties hk1
  have hle := hall (oscillatoryDirichletTemp k)
    (fun x ↦ (k : ℝ) * Real.pi * Real.sin (2 * (k : ℝ) * Real.pi * x))
    hb_neg hb_pos hnn (hasDerivAt_oscillatoryDirichletTemp k)
  rw [hgrad_eq] at hle
  have hint_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, oscillatoryDirichletTemp k x ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have hrhs : (c₁ + 1) * ∫ x in (-1 : ℝ)..1, oscillatoryDirichletTemp k x ^ 2 ≤
      |c₁ + 1| * 2 := by
    calc
      (c₁ + 1) * ∫ x in (-1 : ℝ)..1, oscillatoryDirichletTemp k x ^ 2
          ≤ |c₁ + 1| * ∫ x in (-1 : ℝ)..1, oscillatoryDirichletTemp k x ^ 2 :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hint_nn
      _ ≤ |c₁ + 1| * 2 := mul_le_mul_of_nonneg_left hint_le2 (abs_nonneg _)
  have hk_ge : 2 * |c₁ + 1| + 1 < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith
  have hk_pos : (1 : ℝ) ≤ (k : ℝ) := by linarith [abs_nonneg (c₁ + 1)]
  have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
    linarith
  have hk_pi : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 * Real.pi ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hpi2 (sq_nonneg (k : ℝ))
  linarith

/-- **Counterexample to literal Eq. `(3.36)` sign typo**: for any
$\mathfrak{c}_1 > 0$ and any finite upper bound $B \in \mathbb{R}$, the integral
$\int_0^t e^{+\mathfrak{c}_1 s / 2}\,ds$ fails to remain bounded by $B$ for all $t \ge 0$. -/
theorem erratum_eq_3_36_pos_exp_unbounded {c₁ : ℝ} (hc₁ : 0 < c₁) (B : ℝ) :
    ¬ (∀ t : ℝ, 0 ≤ t → ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s / 2) ≤ B) := by
  intro hall
  let T : ℝ := max 0 B + 1
  have hT_pos : 0 ≤ T := by dsimp only [T]; positivity
  have hle := hall T hT_pos
  have hc : Continuous (fun s : ℝ ↦ Real.exp (c₁ * s / 2)) := by fun_prop
  have hge : T ≤ ∫ s in (0 : ℝ)..T, Real.exp (c₁ * s / 2) := by
    have hm := intervalIntegral.integral_mono_on (f := fun _ : ℝ ↦ (1 : ℝ))
      (g := fun s : ℝ ↦ Real.exp (c₁ * s / 2)) hT_pos
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      (hc.intervalIntegrable 0 T) fun s hs ↦ Real.one_le_exp (by
        exact div_nonneg (mul_nonneg hc₁.le hs.1) (by norm_num))
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
    linarith
  have hB_lt : B < T := by dsimp only [T]; linarith [le_max_right (0 : ℝ) B]
  linarith

/-- **Sharp corrected Eq. `(3.36)` bound**: with the negative exponent $-\mathfrak{c}_1 s / 2$,
$\int_0^t e^{-\mathfrak{c}_1 s / 2}\,ds < 2 / \mathfrak{c}_1$ holds uniformly for all $t \ge 0$. -/
theorem erratum_eq_3_36_neg_exp_bounded {c₁ : ℝ} (hc₁ : 0 < c₁) {t : ℝ} (_ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(c₁ * s / 2)) < 2 / c₁ := by
  have hc : Continuous (fun s : ℝ ↦ Real.exp (-(c₁ * s / 2))) := by fun_prop
  have hprim : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ -(2 / c₁) * Real.exp (-(c₁ * r / 2)))
        (Real.exp (-(c₁ * s / 2))) s := fun s _ ↦ by
    have hl : HasDerivAt (fun r : ℝ ↦ -(c₁ * r / 2)) (-(c₁ / 2)) s := by
      have hl0 : HasDerivAt (fun r : ℝ ↦ -(c₁ / 2) * r) (-(c₁ / 2)) s := by
        simpa using (hasDerivAt_id s).const_mul (-(c₁ / 2))
      exact hl0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by ring)
    convert hl.exp.const_mul (-(2 / c₁)) using 1
    have := hc₁.ne'; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hc.intervalIntegrable 0 t)]
  simp only [mul_zero, zero_div, neg_zero, Real.exp_zero]
  have hpos : 0 < (2 / c₁) * Real.exp (-(c₁ * t / 2)) := by positivity
  linarith

/-- **Counterexample to literal Eq. `(3.25)` missing-$t$ typo**: for
$\mathfrak{c}_1 > 0$ and $A > 0$, the constant weight $e^{\mathfrak{c}_1}\,A$ neither equals $A$
at $t = 0$ nor dominates $e^{\mathfrak{c}_1 t}\,A$ uniformly on $[0, \infty)$. -/
theorem erratum_eq_3_25_missing_t_fails {c₁ A : ℝ} (hc₁ : 0 < c₁) (hA : 0 < A) :
    Real.exp c₁ * A ≠ A ∧
    ¬ (∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (c₁ * t) * A ≤ C * (Real.exp c₁ * A)) := by
  refine ⟨?_, ?_⟩
  · have hgt : 1 < Real.exp c₁ := Real.one_lt_exp_iff.mpr hc₁
    nlinarith
  · rintro ⟨C, hC⟩
    let T : ℝ := (max 0 (C * Real.exp c₁) + 2) / c₁
    have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
    have hle := hC T hT_nn
    have hcT : c₁ * T = max 0 (C * Real.exp c₁) + 2 := by
      dsimp only [T]; have := hc₁.ne'; field_simp
    have hexp_ge : max 0 (C * Real.exp c₁) + 3 ≤ Real.exp (c₁ * T) := by
      rw [hcT]; linarith [Real.add_one_le_exp (max 0 (C * Real.exp c₁) + 2)]
    have hC_lt : C * Real.exp c₁ < Real.exp (c₁ * T) :=
      lt_of_le_of_lt (le_max_right 0 _) (by linarith)
    nlinarith

/-- **Counterexample to data-independent global constant in Eqs. `(1.6)` / `(1.12)`**: for any
$\alpha > 0$, no single constant $C \in \mathbb{R}$ satisfies
$E_0\,e^{\alpha E_0} \le C\,(E_0 + E_0^3)$ for all $E_0 > 0$. -/
theorem erratum_exponential_not_polynomial_bounded {α : ℝ} (hα : 0 < α) :
    ¬ (∃ C : ℝ, ∀ E₀ : ℝ, 0 < E₀ → E₀ * Real.exp (α * E₀) ≤ C * (E₀ + E₀ ^ 3)) := by
  rintro ⟨C, hC⟩
  let K : ℝ := max 1 (48 * (|C| + 1) / α ^ 4) + 1
  have hK_gt1 : 1 < K := by
    dsimp only [K]; linarith [le_max_left (1 : ℝ) (48 * (|C| + 1) / α ^ 4)]
  have hK_pos : 0 < K := by linarith
  have hle := hC K hK_pos
  have hexp_quartic : (α * K) ^ 4 / 24 ≤ Real.exp (α * K) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hα.le hK_pos.le) 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one] at hsum
    norm_num [Nat.factorial] at hsum
    have hnn1 : 0 ≤ α * K := mul_nonneg hα.le hK_pos.le
    have hnn2 : 0 ≤ (α * K) ^ 2 / 2 := by positivity
    have hnn3 : 0 ≤ (α * K) ^ 3 / 6 := by positivity
    linarith
  have hdiv : K * ((α * K) ^ 4 / 24) ≤ |C| * (2 * K ^ 3) := by
    have h1 : K * ((α * K) ^ 4 / 24) ≤ K * Real.exp (α * K) :=
      mul_le_mul_of_nonneg_left hexp_quartic hK_pos.le
    have hK_le_K3 : K ≤ K ^ 3 := by
      have : 0 ≤ K * (K - 1) * (K + 1) :=
        mul_nonneg (mul_nonneg hK_pos.le (by linarith)) (by linarith)
      linarith [show K ^ 3 - K = K * (K - 1) * (K + 1) by ring]
    have h2 : C * (K + K ^ 3) ≤ |C| * (K + K ^ 3) :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    have h3 : |C| * (K + K ^ 3) ≤ |C| * (2 * K ^ 3) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    linarith
  have hK2_le : α ^ 4 * K ^ 2 / 24 ≤ 2 * |C| := by
    have hK3_pos : 0 < K ^ 3 := pow_pos hK_pos 3
    have hrew : K * ((α * K) ^ 4 / 24) = (α ^ 4 * K ^ 2 / 24) * K ^ 3 := by ring
    have hrew2 : |C| * (2 * K ^ 3) = (2 * |C|) * K ^ 3 := by ring
    rw [hrew, hrew2] at hdiv
    exact le_of_mul_le_mul_right hdiv hK3_pos
  have hK_gt_bound : 48 * (|C| + 1) / α ^ 4 < K := by
    dsimp only [K]; linarith [le_max_right (1 : ℝ) (48 * (|C| + 1) / α ^ 4)]
  have hK_lt_K2 : K < K ^ 2 := by
    have : 0 < K * (K - 1) := mul_pos hK_pos (by linarith)
    linarith [show K ^ 2 - K = K * (K - 1) by ring]
  have hK2_gt : 48 * (|C| + 1) < α ^ 4 * K ^ 2 := by
    have h1 : 48 * (|C| + 1) / α ^ 4 < K ^ 2 := hK_gt_bound.trans hK_lt_K2
    linarith [(div_lt_iff₀ (pow_pos hα 4)).mp h1]
  linarith

/-- **Sharp sublevel repair for Eqs. `(1.6)` / `(1.12)`**: on every bounded sublevel set
$0 \le E_0 \le E_{\max}$ ($E_{\max} \ge 0$), the single uniform constant $C = e^{\alpha E_{\max}}
> 0$ (quantified *before* $E_0$ and free of division by $E_0$) satisfies
$E_0\,e^{\alpha E_0} \le C\,(E_0 + E_0^3)$ for all $E_0 \in [0, E_{\max}]$. -/
theorem erratum_sublevel_exponential_polynomial_bounded {α E_max : ℝ}
    (hα : 0 < α) (_hE_max : 0 ≤ E_max) :
    ∃ C : ℝ, 0 < C ∧ ∀ E₀ : ℝ, 0 ≤ E₀ → E₀ ≤ E_max →
      E₀ * Real.exp (α * E₀) ≤ C * (E₀ + E₀ ^ 3) := by
  refine ⟨Real.exp (α * E_max), Real.exp_pos _, fun E₀ hE₀_nn hE₀_le ↦ ?_⟩
  have hexp : Real.exp (α * E₀) ≤ Real.exp (α * E_max) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE₀_le hα.le)
  have h1 : E₀ * Real.exp (α * E₀) ≤ E₀ * Real.exp (α * E_max) :=
    mul_le_mul_of_nonneg_left hexp hE₀_nn
  have h2 : E₀ * Real.exp (α * E_max) ≤ Real.exp (α * E_max) * (E₀ + E₀ ^ 3) := by
    have hcube : 0 ≤ E₀ ^ 3 := pow_nonneg hE₀_nn 3
    nlinarith [Real.exp_pos (α * E_max)]
  exact h1.trans h2

end
end

end Papers.arxiv_2504_05130
